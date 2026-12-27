import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2449881 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 136904835899561) (lf 286727) (lf 286727)) (node (lf 6644129827) (lf 3391797) (lf 6644129827) (lf 6644129827)) (node (lf 103916399665325) (lf 15704965174) (lf 103916399665325) (lf 103916399665325)) (lf 5704933443)) (node (node (lf 270353) (lf 131407411994831) (lf 270353) (lf 270353)) (node (lf 89464347826477860678582280) (lf 3539287) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1153027620231151792) (lf 131956025983066) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 9150593986187843240136)) (node (node (lf 100615985488019) (lf 1925307) (lf 100615985488019) (lf 100615985488019)) (node (lf 12819226791) (lf 139269) (lf 12819226791) (lf 12819226791)) (lf 127008023060679) (lf 123710025195679)) (node (node (lf 12684861595) (lf 3178761) (lf 12684861595) (lf 12684861595)) (node (lf 11437260579666835947558) (lf 15435874321) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 7315497029) (lf 130307766132933))) (node (node (node (lf 1122437) (lf 131407411765419) (lf 1122437) (lf 1122437)) (node (lf 88255274378863047984037892) (lf 3277117) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 35738356211759) (lf 138550948364346) (lf 35738356211759) (lf 35738356211759)) (lf 1531274456545656852)) (node (node (lf 82814444134824463330082835) (lf 13577312605488510992464) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1342097980676988962) (lf 3375461) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 13356277955) (lf 17047519332) (lf 13356277955) (lf 13356277955)) (lf 12765561280206010400794)) (node (node (lf 10330428896601853558792) (lf 17249067247) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 132503030849709) (lf 15301910628) (lf 132503030849709) (lf 132503030849709)) (lf 12101532526851584983048) (lf 1843297)) (node (node (lf 4228112407) (lf 3490067) (lf 4228112407) (lf 4228112407)) (node (lf 35737953558553) (lf 123155503644696) (lf 35737953558553) (lf 35737953558553)) (lf 6376005711) (lf 13208337187768711561254))) (node (node (node (lf 79791760605864921497911300) (lf 139104127639781) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 30239321546787) (lf 3227973) (lf 30239321546787) (lf 30239321546787)) (node (lf 105015911309487) (lf 119860189937736) (lf 105015911309487) (lf 105015911309487)) (lf 1540282755446358038)) (node (node (lf 86321931657363) (lf 132507057660081) (lf 86321931657363) (lf 86321931657363)) (node (lf 7315267629) (lf 3285391) (lf 7315267629) (lf 7315267629)) (lf 112713432342723) (lf 68725987057741)) (node (node (lf 972865490711134344) (lf 141304358904001) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 3557187603) (lf 13422362631) (lf 3557187603) (lf 3557187603)) (lf 8560262142083443769540) (lf 141302345490641)) (node (node (lf 53328528793625) (lf 3162395) (lf 53328528793625) (lf 53328528793625)) (node (lf 1531963) (lf 123156577386536) (lf 1531963) (lf 1531963)) (lf 14966972615) (lf 57731273498697))) (node (node (node (lf 253969) (lf 9298240007367613317292) (lf 253969) (lf 253969)) (node (lf 127005338443943) (lf 3359055) (lf 127005338443943) (lf 127005338443943)) (node (lf 35738221944865) (lf 136353669906516) (lf 35738221944865) (lf 35738221944865)) (lf 123709622509769)) (node (node (lf 30238650343447) (lf 206716307046456) (lf 30238650343447) (lf 30238650343447)) (node (lf 3288719399) (lf 3408249) (lf 3288719399) (lf 3288719399)) (lf 47833655337027) (lf 9298167940976811344076)) (node (node (lf 120407194820755) (lf 9482761497348356702400) (lf 120407194820755) (lf 120407194820755)) (node (lf 11363464596172608782372) (lf 16912539772) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 120410416439491) (lf 6778806307)) (node (node (lf 123705863938201) (lf 3227943) (lf 123705863938201) (lf 123705863938201)) (node (lf 33539064504365) (lf 125356405981236) (lf 33539064504365) (lf 33539064504365)) (lf 123709085573325) (lf 62129453998121)))) (node (node (node (node (lf 9518817198302440767492) (lf 132506789159081) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11476983971) (lf 3522869) (lf 11476983971) (lf 11476983971)) (node (lf 139101174472885) (lf 17047142454) (lf 139101174472885) (lf 139101174472885)) (lf 5839151123)) (node (node (lf 1319057) (lf 9372026984762366017742) (lf 1319057) (lf 1319057)) (node (lf 128104447402149) (lf 3490139) (lf 128104447402149) (lf 128104447402149)) (node (lf 1153027620096835744) (lf 125359358771296) (lf 1153027620096835744) (lf 1153027620096835744)) (lf 9150593986187843141784)) (node (node (lf 6715326495144419672198) (lf 68726792364093) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1450033) (lf 12214255621) (lf 1450033) (lf 1450033)) (lf 127008023109831) (lf 140202833862863)) (node (node (lf 14832378013) (lf 3195149) (lf 14832378013) (lf 14832378013)) (node (lf 11437260579116744491030) (lf 16643981329) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 14832738507) (lf 129757943210180))) (node (node (node (lf 73735) (lf 62129722662989) (lf 73735) (lf 73735)) (node (lf 125905424130211) (lf 3326271) (lf 125905424130211) (lf 125905424130211)) (node (lf 11732417495893935570990) (lf 117660629778496) (lf 11732417495893935570990) (lf 11732417495893935570990)) (lf 121510330671253)) (node (node (lf 84672462880915) (lf 141303419363565) (lf 84672462880915) (lf 84672462880915)) (node (lf 102816082649251) (lf 3506533) (lf 102816082649251) (lf 102816082649251)) (node (lf 1613893) (lf 138553901154406) (lf 1613893) (lf 1613893)) (lf 53332555817045)) (node (node (lf 84122774184073) (lf 141304358887615) (lf 84122774184073) (lf 84122774184073)) (node (lf 106114751766697) (lf 16107044869) (lf 106114751766697) (lf 106114751766697)) (lf 119310502125765) (lf 53332555735073)) (node (node (lf 10805829787) (lf 3277077) (lf 10805829787) (lf 10805829787)) (node (lf 66524279136281) (lf 131951596797976) (lf 66524279136281) (lf 66524279136281)) (lf 7449731147) (lf 131407277777063))) (node (node (node (lf 7379454313395251101828) (lf 139104127639725) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 56628540153895) (lf 3342663) (lf 56628540153895) (lf 56628540153895)) (node (lf 140200551866527) (lf 15705112648) (lf 140200551866527) (lf 140200551866527)) (lf 122610110881943)) (node (node (lf 117108525670547) (lf 9445818464107209818288) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879686315) (lf 3441009) (lf 11879686315) (lf 11879686315)) (lf 125907840311491) (lf 105180088500219139439820828)) (node (node (lf 50029859676187) (lf 141304224751809) (lf 50029859676187) (lf 50029859676187)) (node (lf 3959840803) (lf 14630838362) (lf 3959840803) (lf 3959840803)) (lf 8560262142083443769480) (lf 123709890896033)) (node (node (lf 53330676293661) (lf 3490079) (lf 53330676293661) (lf 53330676293661)) (node (lf 33539064422427) (lf 131952670539816) (lf 33539064422427) (lf 33539064422427)) (lf 1712209) (lf 62129454243881))) (node (node (node (lf 385055) (lf 1648379043718479918) (lf 385055) (lf 385055)) (node (lf 127005875298467) (lf 3342673) (lf 127005875298467) (lf 127005875298467)) (node (lf 11806208974138999439392) (lf 123159664394326) (lf 11806208974138999439392) (lf 11806208974138999439392)) (lf 119311441666201)) (node (node (lf 47830836371475) (lf 17181909208) (lf 47830836371475) (lf 47830836371475)) (node (lf 4228243499) (lf 3506553) (lf 4228243499) (lf 4228243499)) (lf 56630687899719) (lf 9298154428528259072156)) (node (node (lf 1286173) (lf 3219847) (lf 1286173) (lf 1286173)) (node (lf 11363464596172608667668) (lf 11274616849) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 981897982156300482) (lf 1876069)) (node (node (lf 8264866511433774596240) (lf 3457321) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 68723570860061) (lf 136351522422836) (lf 68723570860061) (lf 68723570860061)) (lf 132506252353743) (lf 128108608659657)))) (node (node (node (node (lf 1335443) (lf 8855486620552901755048) (lf 1335443) (lf 1335443)) (node (lf 55528088969251) (lf 3473719) (lf 55528088969251) (lf 55528088969251)) (node (lf 9298023808194401697964) (lf 117660227125306) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 51132995625029)) (node (node (lf 1812111379) (lf 9372026984762097385646) (lf 1812111379) (lf 1812111379)) (node (lf 128104447385737) (lf 3375457) (lf 128104447385737) (lf 128104447385737)) (node (lf 5570601027) (lf 136354475212896) (lf 5570601027) (lf 5570601027)) (lf 52233044189259)) (node (node (lf 7896026205551422750854) (lf 1711436585126035516) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 35737416605737) (lf 13422362629) (lf 35737416605737) (lf 35737416605737)) (lf 8486466157489772093574) (lf 140202699579599)) (node (node (lf 1302559) (lf 3326221) (lf 1302559) (lf 1302559)) (node (lf 12282282134) (lf 98966247473176) (lf 12282282134) (lf 12282282134)) (lf 15906513101) (lf 1062977070777794724))) (node (node (node (lf 1122439) (lf 68726792429645) (lf 1122439) (lf 1122439)) (node (lf 99517413531813) (lf 3440961) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115691405487) (lf 126456722931776) (lf 106115691405487) (lf 106115691405487)) (lf 118761551593620)) (node (node (lf 46732801122323) (lf 132507192074449) (lf 46732801122323) (lf 46732801122323)) (node (lf 837765199746654370) (lf 3424615) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 55531042021443) (lf 16913350780) (lf 55531042021443) (lf 55531042021443)) (lf 51133398294605)) (node (node (lf 119307280507017) (lf 17114587327) (lf 119307280507017) (lf 119307280507017)) (node (lf 7084346957107568115856) (lf 16912449541) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 128107668906183) (lf 1585320401457250336)) (node (node (lf 10671579287) (lf 3227927) (lf 10671579287) (lf 10671579287)) (node (lf 31339638497305) (lf 98967321215016) (lf 31339638497305) (lf 31339638497305)) (lf 100949364644900102929465414) (lf 130857454854310))) (node (node (node (lf 368669) (lf 139104396091597) (lf 368669) (lf 368669)) (node (lf 56628540203047) (lf 3457353) (lf 56628540203047) (lf 56628540203047)) (node (lf 9371810785588751548590) (lf 17047289928) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 122060287959190)) (node (node (lf 117110136316053) (lf 811059) (lf 117110136316053) (lf 117110136316053)) (node (lf 12685025453) (lf 3359091) (lf 12685025453) (lf 12685025453)) (lf 125908377215173) (lf 121510733455565)) (node (node (lf 10404224882845128286226) (lf 141303956250849) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 31339638579237) (lf 15301927012) (lf 31339638579237) (lf 31339638579237)) (lf 50033081278531) (lf 9445746397716005191888)) (node (node (lf 87046201075363972919820304) (lf 3293473) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 11584825526706189451290) (lf 100067638165556) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 62128917192783) (lf 66528037642341))) (node (node (node (lf 1302663) (lf 132507192090831) (lf 1302663) (lf 1302663)) (node (lf 8486322021408760414342) (lf 3473749) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 106115691323553) (lf 131955757547606) (lf 106115691323553) (lf 106115691323553)) (lf 123709622493337)) (node (node (lf 84023517438318590189256710) (lf 2089213) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 7449600047) (lf 3375485) (lf 7449600047) (lf 7449600047)) (lf 98530627489893313900199942) (lf 53332690034719)) (node (node (lf 2214830101) (lf 3326211) (lf 2214830101) (lf 2214830101)) (node (lf 12148048020) (lf 12482723857) (lf 12148048020) (lf 12148048020)) (lf 1679437) (lf 55531981545509)) (node (node (lf 1335331) (lf 3244331) (lf 1335331) (lf 1335331)) (node (lf 68723839311917) (lf 105565330604086) (lf 68723839311917) (lf 68723839311917)) (lf 132506252353737) (lf 132506789404841)))) (node (node (node (node (lf 73733) (lf 16040960235) (lf 73733) (lf 73733)) (node (lf 55528357437477) (lf 3359035) (lf 55528357437477) (lf 55528357437477)) (node (lf 1564735) (lf 126456320278586) (lf 1564735) (lf 1564735)) (lf 1531274456545771588)) (node (node (lf 3422740499) (lf 62129856946225) (lf 3422740499) (lf 3422740499)) (node (lf 1044928033423917192) (lf 3490145) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 6644359235) (lf 15705342052) (lf 6644359235) (lf 6644359235)) (lf 12765570287955625001034)) (node (node (lf 18143619768329) (lf 17249050845) (lf 18143619768329) (lf 18143619768329)) (node (lf 91880723694654925561987088) (lf 14630821978) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 44535120453641) (lf 9371954918371161194654)) (node (node (lf 6375612447) (lf 3260687) (lf 6375612447) (lf 6375612447)) (node (lf 31339772813353) (lf 109961363914776) (lf 31339772813353) (lf 31339772813353)) (lf 8707854109071898132676) (lf 56631493189671))) (node (node (node (lf 1122313) (lf 132507057873125) (lf 1122313) (lf 1122313)) (node (lf 6641602578041397330052) (lf 3547567) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 106115691372703) (lf 138551351017536) (lf 106115691372703) (lf 106115691372703)) (lf 47834326425623)) (node (node (lf 46732801187861) (lf 141303419347177) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288703019) (lf 3309933) (lf 3288703019) (lf 3288703019)) (node (lf 55531042086981) (lf 17047617648) (lf 55531042086981) (lf 55531042086981)) (lf 68725718605853)) (node (node (lf 720660063086346376) (lf 141304358969585) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 8855301943827363070096) (lf 139271) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 128107132035269) (lf 123710025212065)) (node (node (lf 14966841503) (lf 3424537) (lf 14966841503) (lf 14966841503)) (node (lf 66524816023593) (lf 109962437656616) (lf 66524816023593) (lf 66524816023593)) (lf 16040730831) (lf 130857387475110))) (node (node (node (lf 1417373) (lf 9298240007368016167116) (lf 1417373) (lf 1417373)) (node (lf 96218610196643) (lf 3195211) (lf 96218610196643) (lf 96218610196643)) (node (lf 1581121) (lf 125358553464916) (lf 1581121) (lf 1581121)) (lf 123709622509781)) (node (node (lf 7822230220957683957892) (lf 25233924200) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 15906349229) (lf 3506547) (lf 15906349229) (lf 15906349229)) (lf 8412670170696942895236) (lf 139103322218701)) (node (node (lf 120407194837147) (lf 9482770506747171700960) (lf 120407194837147) (lf 120407194837147)) (node (lf 29140480991253) (lf 16107044871) (lf 29140480991253) (lf 29140480991253)) (lf 120410416455883) (lf 9445746397715736690848)) (node (node (lf 106113677910169) (lf 3309861) (lf 106113677910169) (lf 106113677910169)) (node (lf 35738222026805) (lf 116560312827956) (lf 35738222026805) (lf 35738222026805)) (lf 101553310987325458780586000) (lf 66527500738601))) (node (node (node (lf 1695903) (lf 132507192058031) (lf 1695903) (lf 1695903)) (node (lf 31338833158153) (lf 3408215) (lf 31338833158153) (lf 31338833158153)) (node (lf 141300197728433) (lf 123159932829786) (lf 141300197728433) (lf 141300197728433)) (lf 136904298930377)) (node (node (lf 118207768879251) (lf 2089195) (lf 118207768879251) (lf 118207768879251)) (node (lf 16040468655) (lf 3473789) (lf 16040468655) (lf 16040468655)) (lf 118210990497987) (lf 52232909938719)) (node (node (lf 6241361941) (lf 3482023) (lf 6241361941) (lf 6241361941)) (node (lf 31339772698647) (lf 14362001425) (lf 31339772698647) (lf 31339772698647)) (lf 5436448837) (lf 13134568226422340206660)) (node (node (lf 6644080675) (lf 3211569) (lf 6644080675) (lf 6644080675)) (node (lf 95507501207548606221221916) (lf 119858981978166) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 8855446076609906933904) (lf 136905372803301))))) (node (node (node (node (node (lf 286739) (lf 128108474212521) (lf 286739) (lf 286739)) (node (lf 87650737709102135901454371) (lf 3424565) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 103916399665309) (lf 131953610063926) (lf 103916399665309) (lf 103916399665309)) (lf 5704933395)) (node (node (lf 401425) (lf 131407411994799) (lf 401425) (lf 401425)) (node (lf 89464347826477860678565896) (lf 3359067) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1153027620231151776) (lf 136354072559706) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 8265118743802991411352)) (node (node (lf 118208171532435) (lf 1794235) (lf 118208171532435) (lf 118208171532435)) (node (lf 16040452263) (lf 10200743941) (lf 16040452263) (lf 16040452263)) (lf 118211393151171) (lf 123710025162959)) (node (node (lf 14832345243) (lf 3211529) (lf 14832345243) (lf 14832345243)) (node (lf 11437260579666835947542) (lf 1916945) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 7315628109) (lf 130307766132901))) (node (node (node (lf 1220741) (lf 1071986469458493610) (lf 1220741) (lf 1220741)) (node (lf 88255274414894044026257412) (lf 3162431) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 35738356211743) (lf 17047175226) (lf 35738356211743) (lf 35738356211743)) (lf 121510599237829)) (node (node (lf 10134659219) (lf 13577312605488510992432) (lf 10134659219) (lf 10134659219)) (node (lf 129204361732267) (lf 3391845) (lf 129204361732267) (lf 129204361732267)) (node (lf 13624713411) (lf 15705358438) (lf 13624713411) (lf 13624713411)) (lf 12765570287405265141786)) (node (node (lf 10330428900450345598984) (lf 17249067231) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 106114751783081) (lf 15435874309) (lf 106114751783081) (lf 106114751783081)) (lf 12101532530700077023240) (lf 53332690051153)) (node (node (lf 6375596055) (lf 3178773) (lf 6375596055) (lf 6375596055)) (node (lf 66524816023607) (lf 125354526933016) (lf 66524816023607) (lf 66524816023607)) (lf 7449747535) (lf 13208364209916567142438))) (node (node (node (lf 110512261243017) (lf 130307900350669) (lf 110512261243017) (lf 110512261243017)) (node (lf 56627600613411) (lf 3342661) (lf 56627600613411) (lf 56627600613411)) (node (lf 105015911309471) (lf 123158724870216) (lf 105015911309471) (lf 105015911309471)) (lf 1540278906820018198)) (node (node (lf 99516071190675) (lf 9445818464107210014928) (lf 99516071190675) (lf 99516071190675)) (node (lf 4094009381) (lf 3309935) (lf 4094009381) (lf 4094009381)) (lf 117111478853827) (lf 68725987057693)) (node (node (lf 972865490711117960) (lf 141304358772929) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 3959873587) (lf 14227767303) (lf 3959873587) (lf 3959873587)) (lf 7969930299079227113608) (lf 123710025113761)) (node (node (lf 53330676293663) (lf 3244315) (lf 53330676293663) (lf 53330676293663)) (node (lf 34638710399027) (lf 125355600674856) (lf 34638710399027) (lf 34638710399027)) (lf 16040714439) (lf 57731273498665))) (node (node (node (lf 385041) (lf 1957999) (lf 385041) (lf 385041)) (node (lf 127005875314855) (lf 3178833) (lf 127005875314855) (lf 127005875314855)) (node (lf 11806208975238779568176) (lf 138552693194836) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 136904298930391)) (node (node (lf 47830836387863) (lf 141303956185305) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228259887) (lf 3424633) (lf 4228259887) (lf 4228259887)) (lf 56629748359235) (lf 8265136760400524181660)) (node (node (lf 837756402579759250) (lf 3162371) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11363464596172608782356) (lf 2080775) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 129206509461699) (lf 6913024067)) (node (node (lf 123708011454621) (lf 3375401) (lf 123708011454621) (lf 123708011454621)) (node (lf 33539064504349) (lf 126455917625396) (lf 33539064504349) (lf 33539064504349)) (lf 132505178595533) (lf 66527500509225)))) (node (node (node (node (lf 1204359) (lf 136904835670185) (lf 1204359) (lf 1204359)) (node (lf 93469629776035) (lf 3359031) (lf 93469629776035) (lf 93469629776035)) (node (lf 139101174472877) (lf 105565599039546) (lf 139101174472877) (lf 139101174472877)) (lf 6107586627)) (node (node (lf 1450129) (lf 9372026984762366017710) (lf 1450129) (lf 1450129)) (node (lf 97318121824393) (lf 3277149) (lf 97318121824393) (lf 97318121824393)) (node (lf 1597507) (lf 126458870415456) (lf 1597507) (lf 1597507)) (lf 9150593986187708924056)) (node (node (lf 7895918115861830975622) (lf 208915598770268) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35737416622121) (lf 12214902838) (lf 35737416622121) (lf 35737416622121)) (lf 7896134315035445444742) (lf 140202833862815)) (node (node (lf 12684861589) (lf 3244301) (lf 12684861589) (lf 12684861589)) (node (lf 105015642742935) (lf 2080785) (lf 105015642742935) (lf 105015642742935)) (lf 15906480331) (lf 129757943210148))) (node (node (node (lf 188423) (lf 62129722662957) (lf 188423) (lf 188423)) (node (lf 99517413499043) (lf 3350935) (lf 99517413499043) (lf 99517413499043)) (node (lf 11732417495893935505438) (lf 119859653066816) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 120960776315076)) (node (node (lf 1220629) (lf 132507192107217) (lf 1220629) (lf 1220629)) (node (lf 129204361715875) (lf 3539301) (lf 129204361715875) (lf 129204361715875)) (node (lf 46734143692867) (lf 17047535718) (lf 46734143692867) (lf 46734143692867)) (lf 53332555817037)) (node (node (lf 119307280507029) (lf 141304358756543) (lf 119307280507029) (lf 119307280507029)) (node (lf 132503030833321) (lf 16107217008) (lf 132503030833321) (lf 132503030833321)) (lf 128106595147973) (lf 1585320401457348688)) (node (node (lf 10805829783) (lf 3326229) (lf 10805829783) (lf 10805829783)) (node (lf 35737953542185) (lf 136349643374616) (lf 35737953542185) (lf 35737953542185)) (lf 6375989319) (lf 128108608413863))) (node (node (node (lf 237585) (lf 139104396091621) (lf 237585) (lf 237585)) (node (lf 30239724199971) (lf 3375433) (lf 30239724199971) (lf 30239724199971)) (node (lf 140200551833775) (lf 131954818023496) (lf 140200551833775) (lf 140200551833775)) (lf 119311441649815)) (node (node (lf 117110136283283) (lf 9445818464106941382832) (lf 117110136283283) (lf 117110136283283)) (node (lf 11611234469) (lf 3457393) (lf 11611234469) (lf 11611234469)) (lf 125908377182403) (lf 123709890978005)) (node (node (lf 50031738724379) (lf 141304224686305) (lf 50031738724379) (lf 50031738724379)) (node (lf 3959840787) (lf 15033171975) (lf 3959840787) (lf 3959840787)) (lf 8560262142083443753096) (lf 141302345474209)) (node (node (lf 53330676293657) (lf 3178785) (lf 53330676293657) (lf 53330676293657)) (node (lf 11584834534455804051498) (lf 136350717116456) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 53331750412365) (lf 66527500755017))) (node (node (node (lf 647199) (lf 1648378493358686254) (lf 647199) (lf 647199)) (node (lf 127005875364007) (lf 3375445) (lf 127005875364007) (lf 127005875364007)) (node (lf 106115691421873) (lf 125358687682646) (lf 106115691421873) (lf 106115691421873)) (lf 136903762043033)) (node (node (lf 47832446984211) (lf 16712007896) (lf 47832446984211) (lf 47832446984211)) (node (lf 7449468971) (lf 3539321) (lf 7449468971) (lf 7449468971)) (lf 56630151012419) (lf 1826911)) (node (node (lf 1946378261) (lf 3227907) (lf 1946378261) (lf 1946378261)) (node (lf 103915996881045) (lf 12080021521) (lf 103915996881045) (lf 103915996881045)) (lf 1053955576194228418) (lf 57731139264549)) (node (node (lf 8265006124671624773776) (lf 3506473) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 35738221977645) (lf 138550545711156) (lf 35738221977645) (lf 35738221977645)) (lf 123709085556937) (lf 128108608659625)))) (node (node (node (node (lf 1597587) (lf 9150634525732254580904) (lf 1597587) (lf 1597587)) (node (lf 55528357404707) (lf 3506487) (lf 55528357404707) (lf 55528357404707)) (node (lf 9298023808194401697948) (lf 119859250413626) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 51132995624981)) (node (node (lf 3422724115) (lf 9372022478413690945710) (lf 3422724115) (lf 3422724115)) (node (lf 128104984289417) (lf 3408225) (lf 128104984289417) (lf 128104984289417)) (node (lf 6644342851) (lf 138553498501216) (lf 6644342851) (lf 6644342851)) (lf 52233044189211)) (node (node (lf 1253401) (lf 1711436585126035516) (lf 1253401) (lf 1253401)) (node (lf 62125695672361) (lf 14227767301) (lf 62125695672361) (lf 62125695672361)) (lf 8486466157489704943750) (lf 140202699579551)) (node (node (lf 2214846491) (lf 3162383) (lf 2214846491) (lf 2214846491)) (node (lf 104465886920854) (lf 100065759117336) (lf 104465886920854) (lf 104465886920854)) (lf 14832738501) (lf 1892455))) (node (node (node (lf 1237127) (lf 68726792429613) (lf 1237127) (lf 1237127)) (node (lf 125905692598437) (lf 3473729) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115691405471) (lf 15705047104) (lf 106115691405471) (lf 106115691405471)) (lf 120960574849172)) (node (node (lf 29139004497941) (lf 132507192074417) (lf 29139004497941) (lf 29139004497941)) (node (lf 1053937981860438178) (lf 3457383) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 46734412161093) (lf 2081002) (lf 46734412161093) (lf 46734412161093)) (lf 68725718605909)) (node (node (lf 88520954912905) (lf 1153061708313116862) (lf 88520954912905) (lf 88520954912905)) (node (lf 8855234388183685070992) (lf 16912523388) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 119310502125705) (lf 1585320401323032608)) (node (node (lf 12819095707) (lf 3277079) (lf 12819095707) (lf 12819095707)) (node (lf 66524279119913) (lf 100066832859176) (lf 66524279119913) (lf 66524279119913)) (lf 14027448523) (lf 1071984270166769830))) (node (node (node (lf 630813) (lf 139104396091565) (lf 630813) (lf 630813)) (node (lf 88858040197222780681601030) (lf 3490121) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 9371810785588751548574) (lf 117661971955796) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 118761685827734)) (node (node (lf 117110136348821) (lf 679987) (lf 117110136348821) (lf 117110136348821)) (node (lf 15906250925) (lf 3391859) (lf 15906250925) (lf 15906250925)) (lf 125908377247941) (lf 121510733455517)) (node (node (lf 10404368998033204142098) (lf 141303956250817) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 31339638579221) (lf 15435874311) (lf 31339638579221) (lf 31339638579221)) (lf 1486230763086635074) (lf 8302034753247350751392)) (node (node (lf 88521357631641) (lf 3391779) (lf 88521357631641) (lf 88521357631641)) (node (lf 11584834533905444192282) (lf 102266661453876) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 53331750395977) (lf 62129454227529))) (node (node (node (lf 1433735) (lf 132507192090799) (lf 1433735) (lf 1433735)) (node (lf 8486322024707295297670) (lf 3490133) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 141300197744817) (lf 136353804124246) (lf 141300197744817) (lf 141300197744817)) (lf 136903762026697)) (node (node (lf 84023517546408279781031942) (lf 2072811) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11879702699) (lf 3391869) (lf 11879702699) (lf 11879702699)) (lf 98531217785703672605851654) (lf 53332690001999)) (node (node (lf 4093911069) (lf 3350935) (lf 4093911069) (lf 4093911069)) (node (lf 103366241058964) (lf 12885426193) (lf 103366241058964) (lf 103366241058964)) (lf 5436448843) (lf 59930430971973)) (node (node (lf 2617548835) (lf 3260715) (lf 2617548835) (lf 2617548835)) (node (lf 68723839311901) (lf 109963377180726) (lf 68723839311901) (lf 68723839311901)) (lf 8265082710607389065360) (lf 136904835915977)))) (node (node (node (node (lf 172037) (lf 131407546245323) (lf 172037) (lf 172037)) (node (lf 55528894308389) (lf 3391803) (lf 55528894308389) (lf 55528894308389)) (node (lf 35738356244535) (lf 15704997946) (lf 35738356244535) (lf 35738356244535)) (lf 1531274456545771540)) (node (node (lf 5570224147) (lf 62129856716849) (lf 5570224147) (lf 5570224147)) (node (lf 1044931881915957384) (lf 3514795) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 5570650179) (lf 131956697071716) (lf 5570650179) (lf 5570650179)) (lf 104575551798932480008470554)) (node (node (lf 31337759301641) (lf 141304224653501) (lf 31337759301641) (lf 31337759301641)) (node (lf 91882494582086001678942224) (lf 15033171973) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 44535120437257) (lf 9371954918371161129118)) (node (node (lf 2080595991) (lf 3293455) (lf 2080595991) (lf 2080595991)) (node (lf 31339772813337) (lf 116558433779736) (lf 31339772813337) (lf 31339772813337)) (lf 1695823) (lf 61029808136231))) (node (node (node (lf 40134926082057) (lf 139104396091627) (lf 40134926082057) (lf 40134926082057)) (node (lf 8412490009117514285188) (lf 3457347) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 140200686117047) (lf 17047224384) (lf 140200686117047) (lf 140200686117047)) (lf 52232641372183)) (node (node (lf 83417800140907063963435012) (lf 132507057856721) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3020251173) (lf 3342701) (lf 3020251173) (lf 3020251173)) (node (lf 97926090784102505085681668) (lf 138555109113976) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 53332555767885)) (node (node (lf 7969714099905612644488) (lf 141304358969569) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 3691421747) (lf 12080021511) (lf 3691421747) (lf 3691421747)) (lf 128107668906181) (lf 123710025179345)) (node (node (lf 8191210140627843104918) (lf 3473689) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 66524816023577) (lf 116559507521576) (lf 66524816023577) (lf 66524816023577)) (lf 13893198023) (lf 1908841))) (node (node (node (lf 1679517) (lf 9298240007368016167084) (lf 1679517) (lf 1679517)) (node (lf 100616656707747) (lf 3244363) (lf 100616656707747) (lf 100616656707747)) (node (lf 35738356162593) (lf 126458065109076) (lf 35738356162593) (lf 35738356162593)) (lf 119311441764553)) (node (node (lf 1237015) (lf 206716307046456) (lf 1237015) (lf 1237015)) (node (lf 8707709976289488486564) (lf 3539315) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8412670172895966150788) (lf 139103322218653)) (node (node (lf 102814874558611) (lf 9482770506747171700928) (lf 102814874558611) (lf 102814874558611)) (node (lf 33538930286629) (lf 16107233392) (lf 33538930286629) (lf 33538930286629)) (lf 129206509478091) (lf 9445746396616225063072)) (node (node (lf 123705863954585) (lf 3326245) (lf 123705863954585) (lf 123705863954585)) (node (lf 35738222026797) (lf 117659824472116) (lf 35738222026797) (lf 35738222026797)) (lf 101553901283135817486237712) (lf 57731139051561))) (node (node (node (lf 1695919) (lf 140203907735759) (lf 1695919) (lf 1695919)) (node (lf 89464347826477860678582308) (lf 3424599) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 141300197728417) (lf 125358956118106) (lf 141300197728417) (lf 141300197728417)) (lf 123709622395033)) (node (node (lf 100615985504407) (lf 2089179) (lf 100615985504407) (lf 100615985504407)) (node (lf 11745452199) (lf 3506557) (lf 11745452199) (lf 11745452199)) (lf 127007083520195) (lf 12913153249393756454942)) (node (node (lf 6241624093) (lf 3514795) (lf 6241624093) (lf 6241624093)) (node (lf 30239992635415) (lf 14630469649) (lf 30239992635415) (lf 30239992635415)) (lf 6241787981) (lf 13134568226422340206628)) (node (node (lf 2886000675) (lf 3244337) (lf 2886000675) (lf 2886000675)) (node (lf 106115557187765) (lf 123157516910646) (lf 106115557187765) (lf 106115557187765)) (lf 8855446076609772716176) (lf 132506789388489))))) (node (node (node (node (node (lf 548883) (lf 136905372803273) (lf 548883) (lf 548883)) (node (lf 11208532131) (lf 3473717) (lf 11208532131) (lf 11208532131)) (node (lf 106115557138605) (lf 136351656640566) (lf 106115557138605) (lf 106115557138605)) (lf 6107619411)) (node (node (lf 663569) (lf 140203773452495) (lf 663569) (lf 663569)) (node (lf 97318121824421) (lf 3391835) (lf 97318121824421) (lf 97318121824421)) (node (lf 9445602264933595480224) (lf 138553095848026) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 9150593986187843240088)) (node (node (lf 118209782145171) (lf 1144052859522465978) (lf 118209782145171) (lf 118209782145171)) (node (lf 16040583343) (lf 11274616837) (lf 16040583343) (lf 16040583343)) (lf 127007486173379) (lf 140202833862871)) (node (node (lf 10805813397) (lf 3227913) (lf 10805813397) (lf 10805813397)) (node (lf 11437233557518980268054) (lf 1917073) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 14027432139) (lf 128108474179749))) (node (node (node (lf 1351813) (lf 1941613) (lf 1351813) (lf 1351813)) (node (lf 95119098552483) (lf 3277119) (lf 95119098552483) (lf 95119098552483)) (node (lf 34638576148527) (lf 109964048269376) (lf 34638576148527) (lf 34638576148527)) (lf 121510599237781)) (node (node (lf 10403094675) (lf 13577312605488242360368) (lf 10403094675) (lf 10403094675)) (node (lf 102815948431523) (lf 3424613) (lf 102815948431523) (lf 102815948431523)) (node (lf 13624729795) (lf 131956831289446) (lf 13624729795) (lf 13624729795)) (lf 999920078253801626)) (node (node (lf 10330428900450345582600) (lf 17249067199) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 132503030849705) (lf 1916933) (lf 132503030849705) (lf 132503030849705)) (lf 12101532530700077006856) (lf 53332690051105)) (node (node (lf 6375858207) (lf 3195157) (lf 6375858207) (lf 6375858207)) (node (lf 31339772715033) (lf 126454038577176) (lf 31339772715033) (lf 31339772715033)) (lf 5302214727) (lf 13208364209366475784230))) (node (node (node (lf 6198790635083801870468) (lf 130307900350637) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 30239724216359) (lf 3162439) (lf 30239724216359) (lf 30239724216359)) (node (lf 140200551866551) (lf 125357748158536) (lf 140200551866551) (lf 140200551866551)) (lf 1540282755446259734)) (node (node (lf 117108257235091) (lf 9445818464107210014896) (lf 117108257235091) (lf 117108257235091)) (node (lf 7315234853) (lf 3342703) (lf 7315234853) (lf 7315234853)) (lf 125907571876035) (lf 68725718556749)) (node (node (lf 1269787) (lf 141304224751857) (lf 1269787) (lf 1269787)) (node (lf 3691405347) (lf 14362001415) (lf 3691405347) (lf 3691405347)) (lf 8560226109437932765320) (lf 141302345490593)) (node (node (lf 35736342732825) (lf 3277083) (lf 35736342732825) (lf 35736342732825)) (node (lf 34638710399003) (lf 126455112319016) (lf 34638710399003) (lf 34638710399003)) (lf 16040845519) (lf 66528037642343))) (node (node (node (lf 647185) (lf 62129856897103) (lf 647185) (lf 647185)) (node (lf 100617059360931) (lf 3211601) (lf 100617059360931) (lf 100617059360931)) (node (lf 11806208975238779568160) (lf 17047388244) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 123709622509721)) (node (node (lf 47832447000599) (lf 140754200363224) (lf 47832447000599) (lf 47832447000599)) (node (lf 7449485359) (lf 3449251) (lf 7449485359) (lf 7449485359)) (lf 47834058006599) (lf 9298167940976811344028)) (node (node (lf 981871590655615122) (lf 3187075) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11363446580124630417428) (lf 2080903) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 129207314800843) (lf 6913024035)) (node (node (lf 123708011454617) (lf 3408169) (lf 123708011454617) (lf 123708011454617)) (node (lf 68723570860085) (lf 15704948788) (lf 68723570860085) (lf 68723570860085)) (lf 123709085573321) (lf 132506789404901)))) (node (node (node (node (lf 1335431) (lf 9150666052579048063176) (lf 1335431) (lf 1335431)) (node (lf 1351717) (lf 3408183) (lf 1351717) (lf 1351717)) (node (lf 139100905971885) (lf 109963645616186) (lf 139100905971885) (lf 139100905971885)) (lf 6107586579)) (node (node (lf 1712273) (lf 8855513644349823500462) (lf 1712273) (lf 1712273)) (node (lf 128104984289447) (lf 3318163) (lf 128104984289447) (lf 128104984289447)) (node (lf 4765294659) (lf 15705309280) (lf 4765294659) (lf 4765294659)) (lf 1794139)) (node (node (lf 7896026202252887867526) (lf 208915598770236) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 62125695688745) (lf 12482723845) (lf 62125695688745) (lf 62125695688745)) (lf 8486430125394151096454) (lf 122610245099727)) (node (node (lf 14832345237) (lf 3260685) (lf 14832345237) (lf 14832345237)) (node (lf 12752183462) (lf 2080913) (lf 12752183462) (lf 12752183462)) (lf 14027432133) (lf 127558718357668))) (node (node (node (lf 319495) (lf 68727060930637) (lf 319495) (lf 319495)) (node (lf 125905692565667) (lf 3375425) (lf 125905692565667) (lf 125905692565667)) (node (lf 11732417495893667069982) (lf 123158187999296) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 990910679573102740)) (node (node (lf 29138736029715) (lf 132507192107185) (lf 29138736029715) (lf 29138736029715)) (node (lf 129205167055019) (lf 3359079) (lf 129205167055019) (lf 129205167055019)) (node (lf 55530236715075) (lf 16108044400) (lf 55530236715075) (lf 55530236715075)) (lf 68725987057755)) (node (node (lf 88520954929289) (lf 17114718431) (lf 88520954929289) (lf 88520954929289)) (node (lf 132504104607917) (lf 16643981317) (lf 132504104607917) (lf 132504104607917)) (lf 119311039013063) (lf 1585320401457348640)) (node (node (lf 12819112095) (lf 3162391) (lf 12819112095) (lf 12819112095)) (node (lf 35737953542169) (lf 138548666662936) (lf 35737953542169) (lf 35737953542169)) (lf 7449731143) (lf 131407143297191))) (node (node (node (lf 368657) (lf 132507057823949) (lf 368657) (lf 368657)) (node (lf 56628003266595) (lf 3408201) (lf 56628003266595) (lf 56628003266595)) (node (lf 140200551833759) (lf 136352864600136) (lf 140200551833759) (lf 140200551833759)) (lf 122609976533143)) (node (node (lf 99516339658901) (lf 9445818463007429755056) (lf 99516339658901) (lf 99516339658901)) (node (lf 12684992683) (lf 3482023) (lf 12684992683) (lf 12684992683)) (lf 117111747322053) (lf 123709890977997)) (node (node (lf 50031738740763) (lf 141304224686273) (lf 50031738740763) (lf 50031738740763)) (node (lf 1482805) (lf 15033491552) (lf 1482805) (lf 1482805)) (lf 1663051) (lf 141302345441489)) (node (node (lf 87045020344130017658339344) (lf 3211553) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 11584834534455804051482) (lf 138549740404776) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 53331750412361) (lf 66527500754985))) (node (node (node (lf 647215) (lf 132507192090855) (lf 647215) (lf 647215)) (node (lf 6715398561535624495238) (lf 3391829) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 106115691421857) (lf 126458199326806) (lf 106115691421857) (lf 106115691421857)) (lf 123709622493385)) (node (node (lf 47832447049751) (lf 140754200363224) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228243495) (lf 3187075) (lf 4228243495) (lf 4228243495)) (lf 56630687883331) (lf 53332690034775)) (node (node (lf 4093878299) (lf 3260675) (lf 4093878299) (lf 4093878299)) (node (lf 12617949348) (lf 12214255633) (lf 12617949348) (lf 12617949348)) (lf 1053962173398221003) (lf 59930162520133)) (node (node (lf 8265006124671624741008) (lf 3522857) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 35738221977629) (lf 17047126068) (lf 35738221977629) (lf 35738221977629)) (lf 132505178579145) (lf 136905372803303)))) (node (node (node (node (lf 1597603) (lf 9150666052579047833768) (lf 1597603) (lf 1597603)) (node (lf 55528894275619) (lf 3522871) (lf 55528894275619) (lf 55528894275619)) (node (lf 9298023808194401632412) (lf 123157785346106) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 46734814781461)) (node (node (lf 5570207763) (lf 1974385) (lf 5570207763) (lf 5570207763)) (node (lf 792726454291169416) (lf 3440993) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 5033746499) (lf 17047486560) (lf 5033746499) (lf 5033746499)) (lf 51133398278219)) (node (node (lf 18143619768341) (lf 1711436585126035516) (lf 18143619768341) (lf 18143619768341)) (node (lf 62126769446957) (lf 14362001413) (lf 62126769446957) (lf 62126769446957)) (lf 1646665) (lf 9371954918371161194702)) (node (node (lf 2214846487) (lf 3211535) (lf 2214846487) (lf 2214846487)) (node (lf 104465886920854) (lf 102264782405656) (lf 104465886920854) (lf 104465886920854)) (lf 15906480325) (lf 57731273482311))) (node (node (node (lf 1368199) (lf 13429734148748914294828) (lf 1368199) (lf 1368199)) (node (lf 125906229469349) (lf 3506497) (lf 125906229469349) (lf 125906229469349)) (node (lf 140200686117051) (lf 131954281152576) (lf 140200686117051) (lf 140200686117051)) (lf 990910679573102740)) (node (node (lf 46731190542357) (lf 141303419363537) (lf 46731190542357) (lf 46731190542357)) (node (lf 1053944578930204834) (lf 3506535) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 55530505183301) (lf 136355548954736) (lf 55530505183301) (lf 55530505183301)) (lf 51133398294557)) (node (node (lf 119307817394325) (lf 141304359002361) (lf 119307817394325) (lf 119307817394325)) (node (lf 8855301943827497320592) (lf 2080773) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 128106595147913) (lf 123710025212113)) (node (node (lf 12819095703) (lf 3326231) (lf 12819095703) (lf 12819095703)) (node (lf 66524279119897) (lf 102265856147496) (lf 66524279119897) (lf 66524279119897)) (lf 14027448519) (lf 127558852591782))) (node (node (node (lf 630829) (lf 139104127590605) (lf 630829) (lf 630829)) (node (lf 88859811084653856798556166) (lf 3539273) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 9371810785588751483038) (lf 119860995244116) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 999917878962077846)) (node (node (lf 6641530511650192507012) (lf 203416228479026) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12684992677) (lf 3424627) (lf 12684992677) (lf 12684992677)) (lf 7822338331541218279556) (lf 123709890928845)) (node (node (lf 87421711769747) (lf 141303956119745) (lf 87421711769747) (lf 87421711769747)) (node (lf 33538661834789) (lf 1916935) (lf 33538661834789) (lf 33538661834789)) (lf 1486237360290627659) (lf 9445746397716005191840)) (node (node (lf 106113677910173) (lf 3178789) (lf 106113677910173) (lf 106113677910173)) (node (lf 855787295844155546) (lf 105565196386356) (lf 855787295844155546) (lf 855787295844155546)) (lf 62128917192781) (lf 62129454227497))) (node (node (node (lf 1695879) (lf 140203907735783) (lf 1695879) (lf 1695879)) (node (lf 1384489) (lf 3539285) (lf 1384489) (lf 1384489)) (node (lf 141300197744801) (lf 138552827412566) (lf 141300197744801) (lf 141300197744801)) (lf 119311307448473)) (node (node (lf 87421443301523) (lf 2072795) (lf 87421443301523) (lf 87421443301523)) (node (lf 11879702695) (lf 3416479) (lf 11879702695) (lf 11879702695)) (lf 98531217821735768159698950) (lf 53332690001951)) (node (node (lf 6241394717) (lf 3416479) (lf 6241394717) (lf 6241394717)) (node (lf 103366241058964) (lf 13422362641) (lf 103366241058964) (lf 103366241058964)) (lf 5167996997) (lf 57731139018789)) (node (node (lf 2885984291) (lf 3309867) (lf 2885984291) (lf 2885984291)) (node (lf 68723570810925) (lf 116560447045686) (lf 68723570810925) (lf 68723570810925)) (lf 8855378520966094717072) (lf 136904835915945)))) (node (node (node (node (lf 303109) (lf 15906726091) (lf 303109) (lf 303109)) (node (lf 55528894341157) (lf 3440955) (lf 55528894341157) (lf 55528894341157)) (node (lf 35738356244527) (lf 131953878499386) (lf 35738356244527) (lf 35738356244527)) (lf 1531270608053633044)) (node (node (lf 3422773267) (lf 62129722695761) (lf 3422773267) (lf 3422773267)) (node (lf 1044931881915941000) (lf 3539297) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 6644392003) (lf 136354743648356) (lf 6644392003) (lf 6644392003)) (lf 12765570287955625000986)) (node (node (lf 18143619751945) (lf 141304224522429) (lf 18143619751945) (lf 18143619751945)) (node (lf 91882494649641645491191824) (lf 15033475168) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 12101532530700077023300) (lf 9371954918370892693662)) (node (node (lf 4228112411) (lf 3326223) (lf 4228112411) (lf 4228112411)) (node (lf 66524279136309) (lf 117657945423896) (lf 66524279136309) (lf 66524279136309)) (lf 5436465227) (lf 13208364209916567371846))) (node (node (node (lf 79790579942186610048679940) (lf 132507057873101) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8412526040113556504708) (lf 3490115) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 140200686117039) (lf 116561655005256) (lf 140200686117039) (lf 140200686117039)) (lf 1540282755446358086)) (node (node (lf 83418980732527781374738436) (lf 141303419347153) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7315234859) (lf 3162479) (lf 7315234859) (lf 7315234859)) (node (lf 97926681079912863791333380) (lf 17047683192) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 68725987057749)) (node (node (lf 972865490711134356) (lf 141304358969537) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 3959857203) (lf 12214919222) (lf 3959857203) (lf 3959857203)) (lf 119310502109321) (lf 141302345490649)) (node (node (lf 1318945) (lf 3490073) (lf 1318945) (lf 1318945)) (node (lf 66524279021593) (lf 117659019165736) (lf 66524279021593) (lf 66524279021593)) (lf 14966972619) (lf 62129454243941))) (node (node (node (lf 1679533) (lf 9298240007368015970476) (lf 1679533) (lf 1679533)) (node (lf 127004935774371) (lf 3260747) (lf 127004935774371) (lf 127004935774371)) (node (lf 35738222010417) (lf 15705210964) (lf 35738222010417) (lf 35738222010417)) (lf 136903762043093)) (node (node (lf 30238247673875) (lf 25233924152) (lf 30238247673875) (lf 30238247673875)) (node (lf 1433647) (lf 3252619) (lf 1433647) (lf 1433647)) (lf 8412670172896167501956) (lf 139103053717709)) (node (node (lf 120407060603027) (lf 9482770506747171569856) (lf 120407060603027) (lf 120407060603027)) (node (lf 33538930286613) (lf 16643981319) (lf 33538930286613) (lf 33538930286613)) (lf 120410282221763) (lf 6913040483)) (node (node (lf 123708011454623) (lf 3162407) (lf 123708011454623) (lf 123708011454623)) (node (lf 35738222026781) (lf 119858847760436) (lf 35738222026781) (lf 35738222026781)) (lf 101553901350691461298487312) (lf 66528037642313))) (node (node (node (lf 927837191354318982) (lf 140203907735727) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 89464347790445215167578120) (lf 3473751) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 141300197630113) (lf 126458467762266) (lf 141300197630113) (lf 141300197630113)) (lf 136904298930329)) (node (node (lf 118208171548823) (lf 2089147) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819226795) (lf 3539325) (lf 12819226795) (lf 12819226795)) (lf 118211393167559) (lf 123710025195735)) (node (node (lf 10805813403) (lf 3547567) (lf 10805813403) (lf 10805813403)) (node (lf 34638307581975) (lf 15033171985) (lf 34638307581975) (lf 34638307581975)) (lf 7315529805) (lf 13134550210374361710628)) (node (node (lf 3422871587) (lf 3309873) (lf 3422871587) (lf 3422871587)) (node (lf 106115557187757) (lf 125356540198966) (lf 106115557187757) (lf 106115557187757)) (lf 5839167571) (lf 132506789388457))))) (node (node (node (node (node (lf 548899) (lf 136905372803241) (lf 548899) (lf 548899)) (node (lf 11476967587) (lf 3506485) (lf 11476967587) (lf 11476967587)) (node (lf 106115557138589) (lf 138550679928886) (lf 106115557138589) (lf 106115557138589)) (lf 5839151171)) (node (node (lf 1187977) (lf 140203773452463) (lf 1187977) (lf 1187977)) (node (lf 92919941079177) (lf 3440987) (lf 92919941079177) (lf 92919941079177)) (node (lf 1153027620231053472) (lf 17047437402) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 9150562459341049888920)) (node (node (lf 118209782210711) (lf 2072701) (lf 118209782210711) (lf 118209782210711)) (node (lf 8781505959783715651750) (lf 12080021509) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 127008023044291) (lf 123710025162911)) (node (node (lf 12684894365) (lf 3178765) (lf 12684894365) (lf 12684894365)) (node (lf 11437260579666835849238) (lf 16107044881) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 13758980293) (lf 130307497435301))) (node (node (node (lf 1613957) (lf 68727060930661) (lf 1613957) (lf 1613957)) (node (lf 99517145063587) (lf 3309887) (lf 99517145063587) (lf 99517145063587)) (node (lf 34638576148511) (lf 116561118134336) (lf 34638576148511) (lf 34638576148511)) (lf 119311307415701)) (node (node (lf 10403111059) (lf 13577312604388730732592) (lf 10403111059) (lf 10403111059)) (node (lf 129204227498147) (lf 3457381) (lf 129204227498147) (lf 129204227498147)) (node (lf 111063963566275) (lf 136354877866086) (lf 111063963566275) (lf 111063963566275)) (lf 1810525)) (node (node (lf 88520954929301) (lf 141304358887647) (lf 88520954929301) (lf 88520954929301)) (node (lf 132504104607919) (lf 1917061) (lf 132504104607919) (lf 132504104607919)) (lf 114912455614661) (lf 53332689952801)) (node (node (lf 86441664369572614550798358) (lf 3227925) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 66524279136297) (lf 15704719384) (lf 66524279136297) (lf 66524279136297)) (lf 6375989323) (lf 131407277777095))) (node (node (node (lf 7379382255801213173892) (lf 139104127639757) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 56628003282983) (lf 3211591) (lf 56628003282983) (lf 56628003282983)) (node (lf 140200551866543) (lf 126457259802696) (lf 140200551866543) (lf 140200551866543)) (lf 122610110881991)) (node (node (lf 99516339626131) (lf 8892402629997261095088) (lf 99516339626131) (lf 99516339626131)) (node (lf 7315365933) (lf 3408241) (lf 7315365933) (lf 7315365933)) (lf 117111747289283) (lf 68725718556701)) (node (node (lf 32437673631771) (lf 141304224751841) (lf 32437673631771) (lf 32437673631771)) (node (lf 3691405331) (lf 14630469639) (lf 3691405331) (lf 3691405331)) (lf 8560262138234951729288) (lf 141302345474257)) (node (node (lf 53328528777241) (lf 3408159) (lf 53328528777241) (lf 53328528777241)) (node (lf 33539064487963) (lf 15704850472) (lf 33539064487963) (lf 33539064487963)) (lf 8781650092566125297862) (lf 62129454243913))) (node (node (node (lf 253959) (lf 62129856897071) (lf 253959) (lf 253959)) (node (lf 127005338427555) (lf 3244369) (lf 127005338427555) (lf 127005338427555)) (node (lf 11806208975238511067168) (lf 119861129461846) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 136903762043081)) (node (node (lf 30238650327059) (lf 17181909224) (lf 30238650327059) (lf 30238650327059)) (node (lf 3154468903) (lf 3473785) (lf 3154468903) (lf 3154468903)) (lf 56630151028807) (lf 9298167940976811278492)) (node (node (lf 981886983952629915) (lf 3195139) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 11363464594523139899412) (lf 10200743953) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 129207314768067) (lf 13060754226330580041762)) (node (node (lf 7084274890716363292816) (lf 3424553) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 68723570860077) (lf 131953475846196) (lf 68723570860077) (lf 68723570860077)) (lf 132505178595529) (lf 136904835916005)))) (node (node (node (node (lf 1597575) (lf 9150666052579048063144) (lf 1597575) (lf 1597575)) (node (lf 29139809902627) (lf 3424567) (lf 29139809902627) (lf 29139809902627)) (node (lf 139100905971869) (lf 116560715481146) (lf 139100905971869) (lf 139100905971869)) (lf 1744981)) (node (node (lf 1543675923) (lf 9372026984762365821102) (lf 1543675923) (lf 1543675923)) (node (lf 128104984289445) (lf 3342687) (lf 128104984289445) (lf 128104984289445)) (node (lf 5033730115) (lf 131956428636256) (lf 5033730115) (lf 5033730115)) (lf 52233044189267)) (node (node (lf 7896026205551489900678) (lf 208915598639164) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 62126769446959) (lf 12885426181) (lf 62126769446959) (lf 62126769446959)) (lf 8486466154191170060422) (lf 122610245099679)) (node (node (lf 14832607389) (lf 3293453) (lf 14832607389) (lf 14832607389)) (node (lf 12752183446) (lf 92369177608216) (lf 12752183446) (lf 12752183446)) (lf 14832771277) (lf 129757741613220))) (node (node (node (lf 581639) (lf 68727060930605) (lf 581639) (lf 581639)) (node (lf 125906229436579) (lf 3408193) (lf 125906229436579) (lf 125906229436579)) (node (lf 106115691405495) (lf 125357211287616) (lf 106115691405495) (lf 106115691405495)) (lf 120960776315028)) (node (node (lf 46730922074131) (lf 141303419363561) (lf 46730922074131) (lf 46730922074131)) (node (lf 129205167022243) (lf 3408231) (lf 129205167022243) (lf 129205167022243)) (node (lf 46734412128323) (lf 16644915320) (lf 46734412128323) (lf 46734412128323)) (lf 53332555816989)) (node (node (lf 119307817394327) (lf 17114718399) (lf 119307817394327) (lf 119307817394327)) (node (lf 132504104607913) (lf 16644087928) (lf 132504104607913) (lf 132504104607913)) (lf 128107132035271) (lf 12986944728738600452128)) (node (node (lf 14966595743) (lf 3211543) (lf 14966595743) (lf 14966595743)) (node (lf 66524816023605) (lf 17046896664) (lf 66524816023605) (lf 66524816023605)) (lf 7449862223) (lf 130857454854342))) (node (node (node (lf 630801) (lf 132507057823917) (lf 630801) (lf 630801)) (node (lf 56628540137507) (lf 3424585) (lf 56628540137507) (lf 56628540137507)) (node (lf 7084410014100092207262) (lf 138551887888456) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 122060287959238)) (node (node (lf 117108525703317) (lf 811091) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879686309) (lf 3506545) (lf 11879686309) (lf 11879686309)) (lf 125907840344261) (lf 123709890977949)) (node (node (lf 50031738707987) (lf 141304224555201) (lf 50031738707987) (lf 50031738707987)) (node (lf 33538930286643) (lf 15301640199) (lf 33538930286643) (lf 33538930286643)) (lf 50033081294923) (lf 123709622460577)) (node (node (lf 87046200935750735069642768) (lf 3277089) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 11584834534455803985946) (lf 17047027752) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 62127843434569) (lf 57731273269289))) (node (node (node (lf 9961593105864873607174) (lf 140203907735787) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8486285992611741450374) (lf 3424597) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 141300197744829) (lf 15705227350) (lf 141300197744829) (lf 141300197744829)) (lf 136904298930389)) (node (node (lf 84022336846697872777953286) (lf 140754200363224) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 7449468967) (lf 3219847) (lf 7449468967) (lf 7449468967)) (lf 56630687948871) (lf 53332690034767)) (node (node (lf 6241361947) (lf 3285391) (lf 6241361947) (lf 6241361947)) (node (lf 12617949332) (lf 12215001142) (lf 12617949332) (lf 12617949332)) (lf 1053962173263995074) (lf 59930162520101)) (node (node (lf 8265006124671490523280) (lf 3162411) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 68723839311925) (lf 102266795671606) (lf 68723839311925) (lf 68723839311925)) (lf 132506252353741) (lf 132506789404873)))) (node (node (node (node (lf 873787397950718084) (lf 9150666052578913616040) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 29140078370853) (lf 3211577) (lf 29140078370853) (lf 29140078370853)) (node (lf 9298010295745849426076) (lf 125356808634426) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 51132995510293)) (node (node (lf 1812127763) (lf 62129856946257) (lf 1812127763) (lf 1812127763)) (node (lf 1044931881915957412) (lf 3473761) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 5570617411) (lf 126459138850916) (lf 5570617411) (lf 5570617411)) (lf 51133398278171)) (node (node (lf 13745439023113) (lf 17249050861) (lf 13745439023113) (lf 13745439023113)) (node (lf 62126769446953) (lf 14630469637) (lf 62126769446953) (lf 62126769446953)) (lf 44535120453701) (lf 8265145767599913156766)) (node (node (lf 4228128799) (lf 3244303) (lf 4228128799) (lf 4228128799)) (node (lf 35737953558581) (lf 105563317338136) (lf 35737953558581) (lf 35737953558581)) (lf 15906611405) (lf 61029808365639))) (node (node (node (lf 1630343) (lf 13429788191944442740780) (lf 1630343) (lf 1630343)) (node (lf 125906229502117) (lf 3522881) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115691372719) (lf 136352327729216) (lf 106115691372719) (lf 106115691372719)) (lf 1761367)) (node (node (lf 46732801155093) (lf 132507191877809) (lf 46732801155093) (lf 46732801155093)) (node (lf 1417261) (lf 3539303) (lf 1417261) (lf 1417261)) (node (lf 55531042054213) (lf 138554572243056) (lf 55531042054213) (lf 55531042054213)) (lf 68725718605901)) (node (node (lf 119307280490633) (lf 141304359002305) (lf 119307280490633) (lf 119307280490633)) (node (lf 8855301943827497287824) (lf 2080901) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 119311039013061) (lf 141302345490653)) (node (node (lf 14966579351) (lf 3408153) (lf 14966579351) (lf 14966579351)) (node (lf 35737953443865) (lf 105564391079976) (lf 35737953443865) (lf 35737953443865)) (lf 14966989007) (lf 1071984270166769830))) (node (node (node (lf 9887797121271134814212) (lf 139104127590573) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 88859811120685952352403462) (lf 3162443) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 9371806279240076607646) (lf 123159530176596) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 122060220711062)) (node (node (lf 7822122132367603810436) (lf 2039929) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 15906218149) (lf 3473779) (lf 15906218149) (lf 15906218149)) (lf 8412634141899923931268) (lf 123709890928797)) (node (node (lf 102815008792731) (lf 141303419248833) (lf 102815008792731) (lf 102815008792731)) (node (lf 33538661834773) (lf 1917063) (lf 33538661834773) (lf 33538661834773)) (lf 113813212455107) (lf 9445746397716005126304)) (node (node (lf 123705863954589) (lf 3227941) (lf 123705863954589) (lf 123705863954589)) (node (lf 1548349) (lf 109963242962996) (lf 1548349) (lf 1548349)) (lf 62128917192777) (lf 66527500738633))) (node (node (node (lf 1433759) (lf 132507192058063) (lf 1433759) (lf 1433759)) (node (lf 26940786663461) (lf 3359063) (lf 26940786663461) (lf 26940786663461)) (node (lf 106115557105825) (lf 17047404630) (lf 106115557105825) (lf 106115557105825)) (lf 136903762026649)) (node (node (lf 100615582834835) (lf 2072763) (lf 100615582834835) (lf 100615582834835)) (node (lf 12819243183) (lf 3441021) (lf 12819243183) (lf 12819243183)) (lf 113812943986883) (lf 52232909938767)) (node (node (lf 4093878293) (lf 3449251) (lf 4093878293) (lf 4093878293)) (node (lf 1499191) (lf 14227767313) (lf 1499191) (lf 1499191)) (lf 7315497035) (lf 59930162274341)) (node (node (lf 3422855203) (lf 3178801) (lf 3422855203) (lf 3422855203)) (node (lf 68723570810909) (lf 117659958689846) (lf 68723570810909) (lf 68723570810909)) (lf 8855446076609906966672) (lf 128108608430249)))) (node (node (node (node (lf 565253) (lf 15906726059) (lf 565253) (lf 565253)) (node (lf 88253503491431971867082756) (lf 3522875) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 35738356244511) (lf 136351925076026) (lf 35738356244511) (lf 35738356244511)) (lf 12544200348022960848916)) (node (node (lf 5570256915) (lf 62129722499121) (lf 5570256915) (lf 5570256915)) (node (lf 1400875) (lf 3195235) (lf 1400875) (lf 1400875)) (node (lf 97322144410151951708749891) (lf 138553766936676) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 12765570287955624935450)) (node (node (lf 10330428900450345598996) (lf 1153060608667254972) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 106114751783085) (lf 15301640197) (lf 106114751783085) (lf 106114751783085)) (lf 12101424440460528091144) (lf 9371950412022486253726)) (node (node (lf 6375596059) (lf 3391763) (lf 6375596059) (lf 6375596059)) (node (lf 35737953558569) (lf 119856968712216) (lf 35737953558569) (lf 35737953558569)) (lf 5436465223) (lf 13208364209916567371814))) (node (node (node (lf 79791760533807327459983364) (lf 132507057873069) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1368103) (lf 3178821) (lf 1368103) (lf 1368103)) (node (lf 140200686117023) (lf 117661166649416) (lf 140200686117023) (lf 140200686117023)) (lf 12617996332616565440534)) (node (node (lf 83418980840616371454885892) (lf 141303419347121) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 3288703013) (lf 3211631) (lf 3288703013) (lf 3288703013)) (node (lf 97926681115943859833552900) (lf 17047715964) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 53332555767837)) (node (node (lf 972861642219094152) (lf 141304358904033) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 3557187619) (lf 12885426183) (lf 3557187619) (lf 3557187619)) (lf 128106595131529) (lf 123710025179297)) (node (node (lf 35736342749209) (lf 3522841) (lf 35736342749209) (lf 35736342749209)) (node (lf 94298575369917379513745432) (lf 119858042454056) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (lf 16040714443) (lf 66527500755045))) (node (node (node (lf 918828892453732484) (lf 9298226494919463764140) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 100617059377319) (lf 3342667) (lf 100617059377319) (lf 100617059377319)) (node (lf 35738222010401) (lf 131955623329876) (lf 35738222010401) (lf 35738222010401)) (lf 119311441764505)) (node (node (lf 47830433718291) (lf 206716307046456) (lf 47830433718291) (lf 47830433718291)) (node (lf 3288719403) (lf 3375481) (lf 3288719403) (lf 3288719403)) (lf 1630279) (lf 139103053717661)) (node (node (lf 102815008776339) (lf 9482770506746634698944) (lf 102815008776339) (lf 102815008776339)) (node (lf 31339638464533) (lf 16644104312) (lf 31339638464533) (lf 31339638464533)) (lf 129206375243971) (lf 6778806339)) (node (node (lf 106113677893785) (lf 3211559) (lf 106113677893785) (lf 106113677893785)) (node (lf 68723839311931) (lf 123157382692916) (lf 68723839311931) (lf 68723839311931)) (lf 114912858317001) (lf 66528037642281))) (node (node (node (lf 139273) (lf 140203773485287) (lf 139273) (lf 139273)) (node (lf 89464347826474012186542088) (lf 3490135) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 869299194305052832) (lf 15705260122) (lf 869299194305052832) (lf 869299194305052832)) (lf 136903761928345)) (node (node (lf 118209782161559) (lf 1925339) (lf 118209782161559) (lf 118209782161559)) (node (lf 16040452267) (lf 3383707) (lf 16040452267) (lf 16040452267)) (lf 127007486189767) (lf 123710025195727)) (node (node (lf 10537361557) (lf 3383707) (lf 10537361557) (lf 10537361557)) (node (lf 93694038668630720082395158) (lf 15301640209) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 6241755205) (lf 13134568226422339960868)) (node (node (lf 6644097059) (lf 3375413) (lf 6644097059) (lf 6644097059)) (node (lf 106115557187741) (lf 126456051843126) (lf 106115557187741) (lf 106115557187741)) (lf 6107603027) (lf 136904835899593))))))
set_option maxRecDepth 524288 in
private def p2449881 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x13a431e4eb991b202dc75aceb515d13ade57d8eb59b06186a759c43b090d3ac61f7890e9d5f02dc1b14ead896e3aae3bc8aa70c31340e07f8d029d532bb452b44138946161c26d4411882601642084ea7840a0dc2752c3d7091137f62f78dfc9d47098c14d4ea18b2216343c44e9f90f2099c3d84e518a12394274ec59700be1b6c42f4e9b8b26135274cc5071d321ebc32b887910ee041c03e4e99802a141c3d787b510f209b274bc59309b53a167428e9717721f546224e978fc21f4c5e14e9590f2232a749cc6b0f7a31b2748cc510fb63282742ce8519353a3e1d88e8d80760492745cc770cba3192744c33b067a2fbc743c8fd18113a1662587db17913a0e7418c470fb62f12741c7c10f862ee2740c6510a5a195a73fc1ab036a121273ec87b0bce232a73dc1e5028139e633d87589cef10241b74e7589fe1eba739c8750f5d39c632f86529cdf1c0c3a84cd589a219d466a4e6d8a02194a735c7ef0f6139a611a83709ccf348c46c4e6584c20a6c17c87b092eb25d4731ca930e59398657088d89cbf06bc3284e5d844e396e12c82989cb3096c1c84e579ba22362528cacd14a139563818e5389fa1952728c8770f5d393e41287889c9b1d140a04e4b8dda1cb2724c4df0f71391e26886349c8b35d45704e4394e6236c4bd8ae89c8308fc3d84e3f89a218c271ec23f072138ee33588ea9c731d143284e378f761ffc3f98e249c6b38ac4f14e3395ea2792718c01d003209243e7827e9c5f2b9453d4d258f42349413f4e2d9a0e18f2715caff14ed38a618b82829c4f34f45504e259646358c58f4a2593322b045124e23846a1ff43c54dc79b8e2cd2710c4e90f39363600e801b0676363270fc9ad15da272a70ec32308fd382600f80190fba38226dbc01f003636da70dc3fb06d92676197847e92e701bc4b9899c9c330f941e64e178bae1cc270ac6050dda1a72709ca6d15ea2a4a708c977149d383e469861c9c1b12842864e0b86760d92704c5d70a49381e426805e9c0b09fc4f6c97d13d9279e57289e69c0737ec4874e019afa34ea6b1c01f003a358a6ffc4d10f1137f642688cc9bbb21446ee4dfb99c2280a6fccce114dd37de3ae879c9beb1d743d04df39b862c4a6f8c42f071d37be13187b09bdb2a8c4f24deb8a021eba6f4c59d0aa5379e180807c92ef25dc54a4de594e6243c4bd8afa9bc71fb44724de1945e280657a8a009bbf1f2c46f4aa395ea2a8a6eec85300bd376e67a89e29bb32ba44deca9b1379375e40288e49bab140432a4dd3899a18aa516ca0b15fe28b26e8c97715c5270657689c09b9f2b8c5728a309b9b202c4754dcb904e1ef469c4dc98aae129a6e3c8f91649371619784869b87007c00d8dbe9b83134c02f4dbf8bfa18726dec3df121d27a64bc89e89b7723544ff8aff15a136e6263862a90af215c02f4db78d7a18826dac93d1b671fd44734db1840e0aca6d7c8df1b5b243c6d5cae11b532bd45794da78d5a36964ba8af3121d368e32e88ea9b4319744744d9f84c60e426a4c01f003635226cec65d11c9366e3f388ea9b3324f44734d6f8cc635ba6cbc6591add365621d838e9aaf355c13f4d93865e12226c8c8630f6128264be8a089b1f36245364d8d86ca362e5008d8992ea361e57088dc9b0b237c5708af514020d926c1c97b14e536064a488e89aff1df46bec61d154f2a9c5668a709af70d946bcca731aef2a6c5034d7595ea29b26b9cd17140935c659888f1166935be38286509adb08d41b64d6b8f3a35a669e8ade9acf2b8c5728ac892df25bc0a94d658d5a243a6b1c75d0ef935865288acd15cd357e4b289ef0541278656e89e0943325fc50c4d5d92fe2b7c46f4d5b803a006c1b24d598a02351a6abcd5713d1294e4bd8a529aaf25e457388de9aab13bc31e85af0f39354e4a988e69aa314043da4d4f8c0a1bdc277863c9a9b18f46a5c4df0f6935262ff861c9a8f196c3294d459286198438287589a43237c4f9cd21140125be4e2896f13e60a826a1c6630fda35064a888e49a7f0cf41f283609a7b2bfc5564d3b896e1df269cc75d0ef534de33e88e89a6b032c3174d3389a6189c1b984071a63101402f4d2f8cba1942696c78d0f161654427805e9a571e343c5859509a9349e2e18d269a53221c2e1807c9a4f0c1403e4d25955a2bfc4f14d239546348657a8ae09a3f03b40758ce89a3b2e8405b8bde94232844559cacd1565346e055861a9a3308343c74d1792f22a9a68ac0e50705344e25b86189a2309241c04d0f81ca02dc320861b1a0f341c53b4d0d92ea28041b14d0b92ea29b430d4d098162186a683c97f14d534164bf8a770c7933ee004821d19f5340e3348652932b26544c4c05712d325a44c44d0192c6002267fc0b1017233f60048cfb80ae258c576898699f30e0467bcadf19eb2bfc5054cf38fa21dea424c849108e017a678c82719df0fbc4864ced8a02193a675c4b7188533a6127825119cf0024037896715de2652672c99500dd338e4858ce192ee2bda66fcad115fe2b7a66ec0ff0ca5336e3e288da99b3098c3da4cd78fa2236a66ac0d10c61334e1d188dc99a31f1446c4ccf846a1e32666cbe30f8a2f9a665c3af17e133265f883b91765331e62d87c518bd33166618bf1075e2f42661c39d07462f52660ccc1193a329c3de8cb49983330464b87c5193533063df87d11949) (ReplayFast.packedGroup 6 0x1512839c0430285352e11f8d4aa0e308cc14e4a0395ca280a571cae515c62372837c4cf0f212bce5798ae0a0db1814629506b907a20fc02f4993932601ba80fc4e9203d41a63848932a0cf148c292848d097d4196361906387ee243a830c2f105de0e0282fc0b307ee0d8a82ec17906c5263e02b8a8d131d416e302863ca0b3233c3bc5057904a1e3a82ac6ad18a9414e3a788cca0a323142c888ca95972b2c5668a96a09f36a453c504d8cc623a24fcc75d18b1259e4b3800892d30c6402b896913f1290656e8a40a0970b8c1708380a093202c47348ed901619fc4765047840e08f2822c0430271410e2d188a6a083137c3d7503f8d5a242a81ec0e517352bce57a8af3121940ee33f88eaa073093c3b2879e944b2194433806f144a10aa81bc58b10b940d62628788a06713e43275031847e0a5280fd01f0f3940be25485c90a8540b640088e6a0570f5c4865029904e4062813c80b1e69409640588eca047158c25350218c0a315280fc8cf0c8540764808c5ca037255c2f888caa033228c48690179b522b1a703c4cf0f11216e4278e0690b3216402e885a948b2bb4522501584c60e32809c7d51e1940461348394a01f13fc3da4453836a06e4697445188a601dc2284fad95ee2a543618fad121d403628585b50b86231a805c9f306c11b6e36f86dd00bd1b6636c86db00bd402637987310b3e18f2803c46f0719397e07f8e5f028214d43294e5f830a397c0f5500583721152801c7bf11b635a43d0500186e20db40c580d69fff10e47fec0fb071d3fee47d890318453fe664388fd18253fde60d83df186534ae69580270f193fd62c885f29d5b1d747564ff3873e0d0c7f8c41b07013fbe40388e69d5717fc7554fed95ea17fc569cad311a93fae28b872a9fd308a43c54de7806a379a7f3c4b718913f96192887d11953f8e2ff8d129fc3199c6eb4fdf867a0cec5f74fdd8cba18ba7edc1b50cad3f663ae8ca293272bb44c94fd7894615aa713c79d1c4e1de2536c8d514da18f255ecaed15793f5626f8fcc9fa701bc0778999158226ca7e8c33d06c13f3e30c8aa70ef93f3606d86429f97357431e4fc990561dea7e3c93911c9338e18b88a6954b1de46718aa49f8b2bdc4854fc38f7a1de2790c0b71e422bea7e0c827096e242c6fc861894df2b945374fbf8fa6242c7decce10ef53eee5728aa493732b944dc4fb9927a23a27dbc9531bc53ed64a988e89f570cec75883971f553ece469861a9f63148c57b8a4f95ca293a7d7c65b19d93eb60b9872c9f572bdc5078382942b28e450a4ebd8eba209c75e4fa9896e18827d3c5d71f4b072c3994fa389d218f43ce8d5d956629f2556cd5d15593e867c28a329f3f209c4858af715ca2b8c7cec7d111b13e6e6e888e09f3309743d84f979b7a3e566d588da9f2720944114f9187ae36b27c7c46f06d93e3620c838c9f171f9c3d84a7b95ca29ec31e4f898c0a3aea7c3c4a91efd3e165668aca9f0713a42eb851c9f031f747bfc8d91c8a18627bec7e91bfd3dee3fd8dfe9aef08d43f5878c94e729cc6bb83629ef32b8446f4f778ff623327bac37d0f45265e4cb806e970b2e145c64f739d8a23627b8c0e51edf13a43214d6b9ad623627b6cdab11b13dae3f2878894af2bb452b855292ef1f744bb8f2e9ed30ed446e4f6783961cb44bbc97711c12a6654d8a989ecb36ac48a4f6395c2336a7b0c4cb0f121e9c2534f5f81b619127aec6051e1d380e70183609eb72bdc487497f94ee25fc578890e9c6738cc5794f5987ca243a7abce2b15213d563dd88d89b1336245794f5399ae209c7624ee58eba3b927a8c90f04363d3e57e8a0906c13d3606881429e973b1446d4f4987de3d1e396890f1e8b36a45494f4386760d82784c4df1e113cfe0558f3e92f32b2c4bc8a970e5525ee4bd8a98970b23e45c24f4181fe39c279fc4a90c613cf610d8d389e7719ac4744f398fba3cbc4bb88d89e6f14043f986670a913cd633388ea9e6702dc1b24f3184921e7a797c5d70e55283e5728a0e95632b945584f2d9b1e186a795c0ff02813ca61dd88dc9e4f13a42eb863d14ee25fc548872a92f73bd44bd8ace942729fc54d8a1294db29e457a8ad292eb25d45364d078bfa13a425b863d1a0e1862792c3bb03962374396897792ee2b8a791c3d7121d3c864bd8a731e0938b67168f049e3f092478ec31705013c6e07281cb0c823c6653b897f15221cb278bc1cb0e593c561de8f109e2738ac56f4f118fc6237a787c0e50c813c1e78383629e1b0c5c4514f0b8bfa1862784c8630f393c1e71589fe9e0b17f430d4e679cce1dea781cd230ef5337e46a8cdf11bd3c0613487b89dff09a43da4a378396385a4bec97d146d3bf62fe86bd0c363bee6fc89129df30d0c1c14ce199c22a9277bc5d711413bd62eb88a69de71efc46c4ef189d21e82777c4b50ef13bb630389649dd70394774c41b07053b9e35384a90c653b9612487a09dc718043018cfc9dc31fb44a288e69dbf02ac1b84edd90c61eba76dc00913be259e57789669db307244cac99500dd3b5e26f86429dab03943214ed386760e0a768c1c30846119a767c0b306c536fe05b8dbe9d9b0f642324ecb875e0cf41ec83609d931fdc3d74ec784c60e524c3c98700ad3b166718ae29d8717f4760c0b70c353afe3eb8ebd896e1de2680cd7d0ef125964b28d009d77)) (q (ReplayFast.packedGroup 6 0xbc30c8f05096e02c486550d3839a43464b889cea19f07342a98a5d139d433601785a5219713cc0048a48a19323cc63f50c78d76431625c8618a1871d7453050c197ba1bb45ed50bf91e22f3285ecc57217731543768c52a173181432050b7a16e0ee41d78bb0a16f2edc1d98bd4a16b42d41d383b317a142d65d8839d17652b761ec8adca167325463b86ed190d42c61a18380a15f32443568c82a15b1c44389800ea15716dc2e08548a153106c1ef8462a14f17542e88994a14b14dc29d88c6a147034c203836ea1430394322509fa13e2ecc1de8b92a13f0ea41d38b8ea13b0ef401d8282a13732543568c86a13332843ec8bcea12f06bc0f4509584ce1ee2849c7ef0f5d42462e085bd094d423e01b80330ca5411e0db810ea01f1704288500d991a1ab463f4b33966632b2801cbaf192a2f3c6288ee58bae00ec2914e0d99422f3c6558ee518111c6638a85c50e3601dc0db88910f4e194a38ac71900f21c525b2c1b702152d86509838496bf13342a14b5b8986150a5abc7d50fbe3272043c08700412d465a88bb307422e3a5a8c3b7073e2e4a599c82719312b065608b3312152d365a486e70c552d26318818d0c552cf6082838e966724341f28bdf0d5a2f72542c0d1027901f603e86ad15092bd60088af4965f3d64485882717c12cae1f28827161637ec4864b21806e00d43dc4b1d94c21e8431cc63907092b4e1038ad296331f7c46d4b0b843634fa57fc7bd17892bd60658aef86e20dbc16a823a95832b044854aed8ce62b963f988ea95bb0cf41d5821b06c12b6e20d839f08c52b663398ad78ffe23aa56ac1cb076e11a2569c2cb04712b461a1841b073e09241c08acd945a118a560cc150d5a304a54fc2191a712a6e49d904c802f2cac00b4a8d96162a7a544cb3315352a1658e8a8c95072cbc5444a7f966e2a12515cb271505022e5908a7e80fb2c645154025804a3832018c2f3011500860108030808b008402240478042011a01fc07f007d00f603f803c808301fc020403f805200fa01ec029007901060148040801f003c03e400d801a01f2005c00b00f9005e5ad8016953f2cf400b4a9b96c2005a546cb4d002d2a265af8016950b2d9400b4a8396ae005a53fcb51002d28ae5a4801680e701cc00b407180e2005a01bc037002d00d601a801680eb01d400b40338066005a02bca2b00ad00265158008945328ac51449db9456276a4daca2b136926ae51589aa80df2a3403749d1951a27424c6cac1131925c6560897092db2b044b64a5d958229724b5cadd12d5275e56e89d693632b744d849a795ba269a4c2cadd13091d9e577876694b32bbc52c49a595de2692511caed144527be57689ee93bb2bb44ee49ad95da26b24e3cae5138d298657a8ad284072bd410140a195ea028251ecaf51509286e57a8a1a93432bfc4d045b195fe16c251ccaff1505287e51c8a1e937f28e44df499b9536266a0d3ca9b034d264654d899094772a6c54449d3953629fa24fcacd093d235656d88d493932b6446a49c795aa23524d0cad111a9267e56b88d48ecf2a7c3b345b194c216c224fca3b093d266e51e849e8407274c10141a79392069a4ccc9c7034d02864cf80a093232684050406f933601ba4c6c99900dd015e4c880569317262c02b4971931a015a004c971001125b64b6800892d725ac0044ff98f8a1eec3e68bc9046a1f2c6258d3389a21e323dbc3a90f6d009e0138d329f7f209c7df4e278eba389a756c7c11d593a660078e989a3f00ac68f4ce9805a33a27fac03720193af63e38ebc92c700744b14fd78eba400a79ec7e9201d3a6e3e18f3c9b1b0e746c64d29806e34a2078c02b01e10c76041831c8637020c18d41cd810207320e8c08103a1073e04081ce817b006c05e40bf803602fa18cc0830631088e00e8222843f007410f4221803a0882079c02b01e503be01580ee84ab00b412a4253805a094a12bc02d04ad13c601784f089eb00bc27a44f3805e13ca25ec01f097912ee00f84ba897f007c25f45d9810a176201fc019007d00f600c803c8bbb02142ee45db810a176a020c019008102ee00d80ba9d2f1ffc79a4e0d8596411a045c08b211d02360468ff48bf700dc70645f9804e3a6a2fbc0271d2d144e04685f88a2300dc289450b806e142a287c0370a1d143601b851089b300dc2864049804e1362018c031009117d604685fa8be702342f94339811a17da06ac08d0be9008e01180d481af008c06b40d980460362199c08b06650cc60458330866f022c19b41e781160ce2044c08903cd07b604481ec808b00c402241ef811207ba023c031008d07a604481e89a4f00dc693410980660422085c0330215043e019810e821b00cc086426d806a09b2088c0330221135601384d4866b022c19a41eb811207aa138c03504e109ce01a827284df00d413744db804e136a26bc02709ad137601384dc847b009411e423b804a08ea11cc02504713b5e2c38fd694ef3fec7fc4413804e104a505c80111d51ede07288dd15be2bfc5058a77070e0e0c11f88d31dae1eda4b1c75d0ec61d94004822112c62bb44ea508f85920cd2846c1cb075a1192845c043028142262ef8542a10f16d43d750858a121ee2841c7570ea2079434350818b8a16dc465507f918a16e4466507d8fae395a83dc0430a9141e61cd8d14a0ef2bcc46e5075850e) (ReplayFast.packedGroup 6 0x2f926ced1450ee62f3c8678c6522f62f3c8678c6521363d6457d8a9915ee37445278a03192a2c2c65088dd197a367447387ff0ff231448e7cf2f1971367637590b31e7619746ce864f0f761ffc3fc84df23ed433e84d8f5915f62a645788a3915ee29bc6438c95067a473c2ff83b307560ec44e38cbd175e47ec34c869d0296053424e872b0b3a433a8fecda91eb1433e30c872d0e5615e486751fb9e7642ca82ac6bd20a9147e4c4898b1482147a8fcc189028547be2a98a5f00ae2ce400445738ae61caa8bdc3b3076232f487c8bae8e470f9419e8363015645ec5c58b63166a3d6435386c11fba18bc3198c770cee19cc2548baf18a202b401d91d70c0e13843919135131e27d47e8820f067a0f341e591ef2011066e6c5819b1a4336247ac419b87ca0cf41b180ab226a31946908ca122f62e2c59a86a70d822b8c319898b143a13444d383cd11ba3144804809115d2066c0c980bd137a00ec09151f7a00632e28acd1f70a4613a48ac8caaa3ef1eec3c6477391fe32ca28fd1f719ca1734272851f0c7a148c3b98491097d147e2e684e50a3d47de0d286f319c947d63ae87c30ef947ce3538b8b16c62cd419e8fd1226a0d8c107898f015627d47ee862f0c6631dc33b867309522ebc62880ad0076475c30384e1151647cc1e88723943a293c717851f0e4618f28f9c19d201147c66c48f5920ca1a9c3608d8b07ca31946908ca1067a2b8c50e8b8b16c62cd47e8913506c6083c4c5898f0156269c4fa86330952134446e8c5115c22b9c3f18a5123e202f48eb803b0a42126424b8a60a3e302441e88a8b85d20a82364c6c912e22a2a8bdc33d07ca45ea6c6cd8d161147be03482a0a2f7419457b8af1140628648bd51ed95f62a6439651418d8245028f5c1f505760a828f4c8ff178d479e670890ca3cb023c3048640a3c70cb446651e18b9a1cc28efc65d0cee2e728eec8ff18011e462688790a3b7281c4de8120a3b3134431551d79fa244d48eac20f19f9474e30480970c814746265862aa0130cf489a836312e202444e2815293a323fc657442d885a06940cb872c885b3c1405c8f0b092634242fe833d085a0ba41e88153138627044d8896b139603bc3b081cd0c86145c399442d885a289c4e8806f039a40228e7c6bd1eb22bdc6e88a0314de2e2c5b18b35067a0f9446e8fd1230644d41b18b0b197a083410780b1016e32845d78f3b18ee17f478589c70952124c3c689650ffe261c8e6c4b318a1472e2da88c280a30cf457b8af11406271c50c83cd079608041508051042e054c8e4c0b106cd470619e8af715e2280c50c91c10799471e47f8c8ca38b02e41b351c38cd6452a8e0c33d23060d8c05881529a13180c68451bf9566267a8dec5ad0c7946ee89b8bbc895f264c2578ce4a37302d409251b783962e428dac7ef1bd512be4c384af12cd46ce28087b8a3631d843af8966a35f180430189668e53281c4de8d83140a294468b80b7007612dc8cf8e8f0e5214928d6c209056146ae26a878ea3130f648c451a98bfa31da8d3cc3b083630228d2c9a115421dea8d1c9c3138a25ac4b886bb095d39b63348e6ca34309a4284917ca33f12dc3ed8619233b233c69d519b85ca0bbc13d5199892629828cbc60301623cb2257c601095e18628cac619232712a43c7519198de3cec5d3518f896e1dfa878c66721e1463633f90f0a3171fe44735189816e42346f08362a30f17f4320518587b2070c2325183867a0f8c8c0c0b906c545fe0d78484a2fb003c0058034a2f70d8c0b583cca2f300ec140513d8f1a1e24102913ca2ef20e48b85175908a1e3a8b9c03b0a4945c63f2878aa2df23fc6584d2184361f646908fd0a2db086c3bf516b8a02340a8b4c76322cf1d9467351658d6243128b1c86d0f5d45864208cb2a2bf1afc35d8988a2bb0ecc89ac33d226918561b288cf0c2a1df28adc20f042e3b8a6bdc0b71af63b028acc7e70f19455e300860312c9344e2ff86a91a25455607f813ca2a718344b54b5397022d4c4ca51518fc631128a7c03b0396048a79fcaa314021df479f8364a29b197c8a5c0ff0ca145263058a60a28f091c1218ce6a28b43b465f51438d5645062e9872aa27f1e343c4913d85ae08e289dcea10be544e618b8462a26f03fc1c7513587c2085c1b0425785060a040f98256947f291451f5133862e2b52898c60d0c160534673512f8e5644b665685d7189144ae70986189a0b341456f512995d22a643955127895208343c651259eae3cba891c0b70d52186a890c3170756118a88fc5c30a1544764798caca23723cc65151198fce1eba88bc3171de9445626584a6a22716d42f9510fa21e327a888c30d1149443e4798c98a21b31d44798c6ea21704543965109817a25b44d451078fda239a882c5730aa544068808beaa207036c1c7510191e62f9287fc14f19f943f65e690fb91e62f1a87cc67711d143de4798ba6a1eb23cc61950f38ce643c63f988e4a1df02140408730a1db23cc6594a5d938a29742a950eb991243a663586ed18f5439e18b8ad0a1cb12f40048a42a1c712f486cca57147d145e24c859f0c36186405885170af24362870c8f121bf23e465850cd8eba1d8486650dd98c6436e4798c5ca1b312f451f8a4512ca1d9427950d7847e0a0286acc9311e6323270fc1950296053c0e68e1f01dd432e3b0875f0eba))) (q (q (ReplayFast.packedGroup 6 0x3a6c8b6877b06ce32ac254875f0ec202ac13c8c65096e12e48e480b9016231444c1896b0fe600fc4c592530626218c720827c84f319dc3184051979e066c65e8021075630ec4a98cb907320ec45d791c7010e31440288c650a3e09e2028c7e1192a175c6048baf033632f41f28b8b16c62cd419e86bd1eb2493457b8af915e22bec5378e2f1f0a286454c8733037a066491c90b318ee1a342fe86f31e0a271c05c842d243201448884279875630ec4a98cb9073230241d88baf0cee23ac3f38cab238e31443f08c950bae0f9419e822d1eb2493457b86eb149e45348f88c77015613a41b382790a4500865e7802119422c2c28fca0915fa3d64116ccb311fe426a010cbcf033632f41f28c95004228144ff8a07141228045288a191c5626f454c8afd145e3d64832890d0d4e325435e8c65245e314441283e5120e2f3c5c68b37067a147c5d78677238618ac06280cf0952132c2698a7f00be08b43c587bb0ff21f9c4af8cb9195611642eb8ab90a3a1bac26f84e90c9e31da28fc6a7192a1af4632922f18a21b041f28bcf17162d8c59a833d00761c8c7458d2122f62b5420e841f0622147a690c6a7192a1af4632922f18a22f3c01d811318762ae44a987251972048c3f0863b20051c8e3538c950d7a31949178c5123861c8c0558cb91d1e254c0e58c3a9573325435e8c65104a1b043538b8b166a30ec4a98cb9105e25c44c789cf13ea2ae45d78677238618ac8ec80c50996314453f85d703e21cc40e68069032e0a841e54ab98e4619cc4718c510f121f8491847238c56476491887e118a100865e7819b197a32543918c650d7a3d6457d8a9915ee283c19e83e5179e49645d791831a7e08345c58b63166a00843758ab91dd230ec8ad895319712ae6537833d06c602c48c18b8b16c62cd430c89c70952124c3c691d70ffe4732010cb35179e34fc10786bd1eb22bdc5379183171644d45b183e5067a0d8c05891a315fa25f457d8a991c5e283c92c8baf0156493493d8ab9038634842318021083a19fc25785cd18a134865788a3915ee29bc185845b095e47042ce85ff0d312ae65c58b351876254c65c926b21a2461c63b472395722f3c0cd8cbd1a7e08341f2833d1a423144043860f120e2e2c5b18b35192a1c8c61d895f0ff223ac33b8e8b175e1bb437a86f320be072c80486c10ba63d647a28732a01348cc8048ce5083a4822391c19b197a34fc10683e5067a0d8c0558d2118a2183c64a89531972175c3f091f10cee3a2c5d786ed00761c8c7ac8af7149e48c48ac4723867a417c69f820d07ca0d8c0558d2118a21f8435386c10c6648c45268da923e61c8a8f8cc95238618c47ac8af715f6293c54c92310e662ebc0de814295732f3c48391f11876257c44a8bcf033632f469f820d07ca0cf41b18d2118a2183c89a876917162d8c59a8c9524f219dc7458baf20be02b40e5927b0d82263c8eb8ab90c0e138431e8a791b5220d4486527ba3da3d6293cc0ab07ca2f3c5c58b63166a32548e18f59249a2bec57e85d30b9a2a644be92650e5a00844c481c3061633928f8c19b197a254c8f88cb8a4ef06f454c872ea3e3066c65e8d3f041a0f9419e83630156348462887e1192a175c3078b8b16c62cd492686a70d821b0c8e186771d1618cc5d79231015a292c8eb8e2b24cd470e353862e9a431ffc699419b8766348464a83b324521ab48f8819a9dd317f463b866b2386194460480db1dd126164c2898a80432f3c5c68ad508d22ebc0de8143238e008293ac97d153949ce922851ca4e31cac0cc8732a4df17542c088a0a2b7083c8ad91570baa272c9375193841a464a937c73303320732936c5ff0c3149ae22c8baf17162d8c59a8f2f21a21cb43958c51037a17543348971139e07340cb8383181203fc09e80ab06ca456c30d526991ea42ca933c4e124a949960e481790e59498e26892618cb618aa92fc08f01e148c625484d12462314292ec65f0c5d49461718280a42f485c0e7420184020a828e4c21b239246c28e3c67f15ad47168e390b285d736a4506406f8bae2ee2028c33d15e228641e582eb079a2bdc501925100de263467289f5138a014430191af02a6083c8e2525b8f161e3c3ff84d49bf737ec7ac525987623aba92bcdfb06c54956303863ca4a70c4c41788a2a4a3006c00e8366a49f1ab4926cf5924973d14395524991fe2e0a853c085214d491e55c8834a48b38ac525524391fe328a8c4c3ad2311490609f8141030a07aa91fc5fd0c7948f63f98deaa47719fc572523981fe19ac0a052378cce33b291aca39152148ce1d88ecf226a2622890c3d9224148c62eb9172a45f19cc8ec522d8b7615aa915c8390f1148a635e8d20a44f1afc05c8f04a43f175c90f52218d5e4882868c72d0e5606540e685d521a148961ec908ca447175c79781750e6148860a5869ca43f1f848b9521d847e392290dc03b0a4148660e69217931a273a90ac7310af61cb2909c26b0f7148462549172a41f036c090520d84ca0e32905c17f014a008a904c33d07b242341e69207943628ba864c8f5219133de3e6824911b633dc858505d867a4172902c7e91bd541761f1905c9d9f0cf41f18ecea3130cf48c44d9d9b3a2fb2901c3e7121a0af41e552018b9a139429151ff90662a7a8fdc0db0ca147de3e6824919f333e446d517b87be072c23250cf91fe) (ReplayFast.packedGroup 6 0x4fa6188821904f54f9e3e184e927cb12dc90d53cd80764f329f1c6b9121d4f86083839481670fdc0598368a7bf0bd424353dd8d663dfa941c21b2506234469d53db8356121a9ecc4ad0ebe1df228dc51b114d4f5e2e485449c7b036c71e53d5847e0a629e9c5e911854f460e5811ea79f260401e53cd89c614829e5c6bd26e6234c76053c98cde4f1e49d88e8a78b18143768640a7871af478553c19292239a9dfc7d911b14ef621d9014a7771af448753b98ec61d944b553b785ee0cd29dac0ff1be14ece0448758a7630c0413753af860609ba9d6c31707de40629d5c31708c624349d4cda9145d2bce57988daa74f07743a953a585da0b8423153a39426190a9d0c3470c0629824fdc9e113f54e7e2cf85dca73b1ccc2d085daa73712ac67e5329896e4ca475f539981ca461a9cbc6b3121d4e562ff86b30c354e4e18b93918bae22929c7c65f0c614e3635e8eb0a7171fc43d85389930a00f29c3c9d704414e165178da91d614e0e4798a2aa7030cec1cb842301da0e0a8eac21723a946061f69180a6ff23746e78464a6fb3c4c75d4ecd872e106c766537b835604429bcc7f511d54dde258896aa6eb1bb4787537387de02dc35e9372a3c31bcc8f04a73816e29cc761537386c6280c9b8caf71d611ca605b8728a6df198c3284a91870a33d45484dd792a6375a941c21b0fb64a0a9b6d25712194dae13687b8a6d30f5c353890ea6cf20c48b6857f12154d9604881509b3b0fd46ce40e181c20e0a9b1c8dd26c33c4c32150579b52415c4854775939223545308d8314122b8430e83650eea237a9afc75d14d94d76362890aa58309041504b378cfa4b02593cb27166d4d6e50a8384a6af17fc9ab535981da1902510ccf507090fe64b88a2107f14d5e05b92da964f23e4593535593422b7a8c2c41f23094d4e1da92a6a6a3412c452534f88ce05cc231534d8af215ec785534b82f605dc78253498cd219429a3c6ed1e5d4d161f29076a687097c21b8392a6833db4486533f843a0fac1b0533d9b521db448546178c2e0d9299dc86d23691db66ba8a610eda1862781c7d904363c0c46d5339865e0a7299bc66325314cd63d793338f6a21e4136533181fa07aa997c75f0ec22592394c21b0e520d92996c299053a0bd419a5283896e34ec1b288cf25054cae18b827aa653233c30e53278ebe1d8467e529ba5360482992c75711c61d4a8edd1db06c92b6e18b8ada9e0f17f405b8f071e1d4c8e10d87d5062e4bbc5188462a643050c09f81ab03d53c9e2fe8f26a63f12dc10d8fcea63b0fbc3998f4512292ae655c8f2ea63712e42588cfca63326845784d0f8bfa343a98bc83307e2245298ac6590c5d4c4e422884300bd4c461248763070a03ac4b5530f81a20dba986c05b00b2217a985c3d706e54c263218d5d9aba1e8222dc24901ca13a43e7803b1daa29f454089e9137e2854140812308b60e1a983c4ed09de339a207c40d081e017a982c5ff22454c0e41c88c2a603128428852ff8c0a271a686cd0d14194bf61c081a114494bee1ef90e6a5f3359c46d52f7846a1e2a97ac3170fbe2292979c3ef0756086c97752f187e6071423452ef9f76280c3bd92ed91a20d82975c1af011112ee2ba84baa5d312dc2ff927da4fa1de2973c235108a210c1b683710316017a972c761067e271a67dc21519f54b8e11f8f8ca5c30fd4419890ca5bf1d8419f8a60a5af00bc96b52dd8cba193a96bc98925ad4b6e1f286b31af30d8c6bc861aa5b324f479d52d78b564b560d28ce4a5a70e0c1768384a5a3181c2708642a59f02b41a08362a59b0fbc1d68a031f760da41b080b3015a234419f877b0efa20c441984ad19f94b2e4a9918a9b8318bc318818f1b8134c68518d30a5931e0c3c28598a58f1f6446d52c5899a4982961c00d001e00ca960c1e502854afe43687b09cdf17a473752bd8ca64aee2e085faa5731f3446d52b78cde23a295ac4d31ed54ace042807f0a4a2dd2958c5ef0eb54abe2ff869ca55b028c01152ab865a2322954c1e509054a9e05b8f69254b27cc1b152a38fa22f0a950c1f904414a7e3ee88d8a53b17f43208f1311b94a6e4df8a80a533255447449d193a2320a94bc82711414a562c19247931e491a8aac1e522a94a4e3538f58a5232bc451c8698943f287c57e4f9b8fc63e6a947cd8313914a361878462a51707943aa4eaf875a3aba944c52b250f128426b52858eaa1d6c2db80d4a50735e430e52818cc631ba93fc7070e0645f293ecd17133d49e604280831149215e42a8856a4d706540e85231830a1d6a917c1e50cca3caa904c02f0056190a8f9c981007d47c6141827f05c20c728e6c05714d147262e4875aa3830f5c241511da23a32da8d1c6652295460e1d983ab186d456e05b861c99db198467650f5a1ea30e28acc7ed11d54446747905f130e1b04416890aa0bf1b0c804c3e9121d400e25f8a4113153ba654a8fad2282261a747c3e71b3b20bc48641159c5e29bc8c381151e0934865378e2f15323c148859186971b1cac55ccf45121500860108bec93ff0b9417782808e470b14486451f87ce2432216c3b70396119a13ec249216109e63b282430f3d066e31580518946161c26b40219b3a0cf459a8b6317162f3c8a283e5033632f401083ab076230ec5d7895319720144650821b0faa209c4868af715f23eec4f38a031f0a)) (q (ReplayFast.packedGroup 6 0x3aea686cd0d1a2954ee28895398a8e15242c684daaa6f0bdc14d5535836a349aa99c043053954c6021829aaa5f0c0c8be552d820e1942a95cbf1256a2e4a8becb8522f92dbe5c28713215a00340058b6f2a5300d40198394a5b741544854517919e145a865c5fd21951ca61d887289e0f17fc96d488b86763c1a444cb8502fe017a372c88900f6222a370c6e100b61b92868d0ef21a14c8e1d59322a9af1f4ca6b52838fb64a0a394c7db0e51503e00e940e99f7007467d445b873e116a983c02f260d4b6e19e92daa28f00b48a35357867a4d5a9b9c3b31e053c1e1cd8f06a433020490c4b5396462d4a7b3c3bb1ecd4ad61d69372a19b213495a449d893a433284ec7e3213947fe3e191fea87f21e4a1f52d5810a4b5225dc48f0975080615e8200a35b0bec8d654b78b7652daa0ec2072839549e2a385b50a9554967e08bf29ceb39d4590cb850016003c0068b209bcf2e146f3517d801a45f2a91c9bf14e954861d78d891d61547e2688632aa3b0d0c1c24d8f9b1e1862a8dc0ab06dd5466008822f2001545e4dc89e7024638f413f4f43872e3d0aa8ac6ad1b793b660e18ed8aa2735d47855511815a0d92a87c03b076e0a0aa86c4450719542e07f8390aa1300440115507a0025224008945c9a432bdc6908afaaa0b0f949b6550387be2b6aa80c80129f553fe0688370a9fb0f9448654fb8cee23aaa7cc6391e1d53de9ad8ab6a9eb24f487c54f38bfa3f02a78c3df292253be9d48adaa9db036c9e254eb840e08eaa74c3d726814bce1f792f315ee2432a73c6750c5d41666ba8aa320b1539612d838ca9c7236478993c49df3106c77c54e18cea0344839431b88ca11a4171831a95a30f7c56854df904e242aa6ec011040a400282cd0590c31536e00a84daa9b30cec1c254d7896e1af4552544fa89e21aa76dcedb04a5535621d838ca9a702aca68c3d706dd39ae43a8e6a9f233e4446c4ddb870a376c13f5079867641e2a67c0130045533635e890aa9971fb43d754c98fb600ec1db81cb062e175c3988a95152e279c5278f85050645cc3bb8ef4a98f23cc4af54c58cee4562160c2c1058e11a2a61c75d0f3d4f2e1d693caa9830f5c106836ca97f081411d54bd87724b1aa5dc82b130d52e614e829b040a08f2a5bc4a509b134664128d18a96b05d423254b38ce23d32a58c5fd1efd52be363890ea95b1b142598618a9570e8c1c35255861e4952a54c82f062a228aa53ce490c8552963828752a9471f9c47354a1a67a12f2547c20d13ce0a0a37dc973151e1beaa4fc0b706d146f62d791bca93b08bc1b9549b8fc238a601d83b71c51526675894979bf24e52a4ac6b324d9524e106827ea8f351e4570549187be2432a47c3f108c516862d085af114133663f58cd8a91b0c5c234548b8fae12dca42548986e2028c80052a7876a4a9c707c0b71c1d521e1608462a90b2364691877ca90706fc23254819c8a2362a3fc9a7017551f69be88d8a39b47342ed547b94ca176a552c827154951e66d494778d66242aa3ace2b27d951ce9d48464a8e32be4485546f954629e2a36c50b0f5d51ae820863ca8d312a43c454678286050405181109c9f12a4727890aa8cb034431754638efa23441b253018a924c042a54db1885e01641b7817f030a0f5423f890105e636c41b6546187be2fbaa2fc32f118918e64698638a8bb0e449d8838ea8b706342fc94598026035aa28c37106da062ca28545786da5156200840300bd514e1b8836d0f161e340c5859528a30b6402f544f92e62b12a26c90b121e20b41f48986a897197431554498b2e063c02f51538c16454aa23c8770e06171aa22c91f288718cc3c38372a88317c43368750a87f1fc4a1ec2610f613bbe4188eee83ab254ca1e848303aa017aa1ec953065a1202a1dd1410e561cb42e68173132950e627d87b496df2dbc006800b001e2a32a1bc94d286b0cbc4664ff1987230847f88c06a86717c44ab875aa863007c00e877ea85f1ec43d784fb04d200daa16c76f25d94d7e19d935ea8570cec1cb8380a853072435f872ca84f2ec45f18bd117ce2f548738bd284fb31b413e8c108a7714ec2fc4d01896e340292ac315132934c62469254964f2c9c698440f964e103a93fcb2724fd4b0e59392c290af2c9c42b5313964e4c4a973cb2725cd37065938dc0a3432c9c8d0517d964e45f2039cb2700e501c6593807080672c9c0194075964e01d201acb270069423e593908e806f2c9c01b4b21964e2c8236dcb270db5216e593885a8db32c9c36c506b964e41aa800cb2720013a765938e9c9bbb2c9c6ee4d2d964e34b202fcb2700bd21265938848a84b161c2b4542385a20cd2a10c18102c5507e6e88cd0a83b0b2c158541b896e3dfaa0ac4092829506647888f708ad505e0c481e8a82b06141b7500b873a0cec80588daa5ab168496a541387de245267dc4b9096233eaa08c75d281e2a7c8cd9410a81b190c2d58640953f34e454f940ca823451c672827b058226228cdc24723361e7aa07c219281b084467e540b885e4052a04c215067e0d92a03c0e5023d5016722861ca80702dc6be54018cf2375a9ffc80711dd4ff64aa92b6a7f7201c6a04dfb9bf634fa9fcc03b22e64e7c29053f791561d5a9fac7f11bdd35f63ed84b71afa4a0a9f9c9470cf223929f8c3eb043a0da29f7c4e927db18149f5c6ed0c79) (ReplayFast.packedGroup 6 0xe54acc864d21295ade1c587b8ad6b287c1e656b38cb65682b58c9c102a15abe32d958a804718c45a48022ad5b42b4b55c25f07255a9e319812b0c551cf639e96a6ad531a9c31556a78e6e18aab52cdab29215a8e1918294ad431f5c4705627801e140cb1355df910a577a6a8c2631aa15a7e226969d81f60e4a9c5c87527155a6e05b8c0b1e0e30e2b4cc507006d5a5e083962eab335a541ca95992c5e5a3c0195695889a4f82b49c7eb0f695a460838439072959de2848439086e59dab47c5070f715a363ad870301a95a2e13187f12d1354d480a56879f5e196c2db8b5aad0b0bdc4645683a22a1e14a4456818a9a129ab3fc00b001e29fa8dcc1c5237159f60828656acf710e46f384372cf34b0c1c85677801a5972b3ac88311024b0ab39c87710f24b0ab38c8cb11860b4c198566f91f230cab36c9d7131559ae38981070f5a195ab34c85b118d599e47c8c8caccb0f5c6b2566391f231fab30c875128224cab2fc317203159762838509001600dab2dc269001a22148425659830e0222b2bc6570a122c82834c26b22fa2214834565584d6468432b5653811e03cab28c87b2a5d593e3568f46ac9b155c2e3858d094d592e20381e8ac931f7c5e2539f87be45ec6d38a2ea06714849cf852484cb4b0c0828265206600cab23c29b05320b3c19a564580be134c3155643a002035c02c823aac8336a481f4dd9877a00ec4708dd9024158fe4df8afc9aaf0ef401d8d56ac7b1ec41358e74a9a35344487563b859e0ccab1cc5b50a1558de1988ff4ac6b19c4ad2862eac6708bc1b856319b5636f2b17c885110e4b0ab16c4a9154958ae0438140ac5308dca28878eac4f42b432b562599562f3c5f68d771941588e6138c0f17ea316ca058bba93bb07cc17382bb13b9588617a8332a6c317f49b088d8ac3f03341b74e558cf6542c07f91371ffe39546f3561d8d661a82b0dc407080a017ab0cc5ff0d523cb24eec25513ba0882b0bc8e711d219fc4084de188c637841b0561592a63f82b09c80b2c2319cc475560fac1e2e5c1d18b92ac1f0eec1d48bf0ac1b2e9c1dd8c32a5d71d6c9758750ac1719cc4028fc6a2571aa425b912b2ab55826225960784d60e32b02c7f327813b4676890a6ac0708a43c656018dae41aaaffc317085957f6113836c9b772b743ae8dbaa23f1ec488f87b4abf708bc3c755f9808a150a6afc41b1abd57de155800cabeb09a412d881487fb0ffc1fe805eabe71fa473a55f1895218d2af7cbbd077230a2af6c4e914d9521e1639486abd757ac5e187cd192d57ae3df87d9178957a664f87d917992e1664886a9190507565c281d4a8932e14a245451970a5142a2bcb8528ad514e5c29452881f2e14207527f970a49fa42bcb8510ad4c4e5c29312a5cf2e149734dc1970a37028d0cb85234100365c2800c80172e14005400f970a003a856cb852159397e5c28e5e8db72e1436d485b970a216a36ccb850db141ae5c2906a9d332e1474c4e9d970a3a726eecb851bb9009e5c280269a532e146944d2d970a34b2022cb850089011e5c280469a4f2e14693405f970a017a424cb851091579e16383f8abcb17f49aa88dcabc71efc10e8d39058e0d82af0c7ef10ee577e27f87b2abbb21d473587af09fe379aaedc75d0f7e1de2aecc7370dc1575e5c286d30da2017aaeac371044e00caae9c187261d2c9e0688b26aba30b5411e55cf875a4b3aae6cb850db62172ae5cb85046a4bdc3c6859528a1572669e8cf52b3e23441c255c797f609246454d5f8746357aae2c7550eb2163c06a4d5f9abe236aa2acb8528a92c9e5c2930f06e22c9cae1c2d52b83063c20a55bf85b20b5c1ba55bda7525242addcb850fe615142a0867f008956e666995b78836357aadac64f0cae19a408453f791524fdaa9acb8507221ed4a9a87b0ab671bac79755b1a02e2282ad7c6512b5b028c08455ab89ce173429155a9860609b2ad3c0130022136c02e823cab4b2e1436a86d700bd568e4d289aeab432e1426891d90f121e345a4859705ae017aacfc2490f9e1e82acec95327fd566e2dd84a50ad135463fb8d50ab3304141ca55978026042aaa7c1b12a9d511e28485e9288d56560939593830a0222ac8c7e50f61563e3eb84b70a3956363f487b0ab1713f43275531901254c2ac4c3a917a1561e4ab945ea69f0c249a749dd93ba27527f6c3431fd95616124824f043d560e1f8831508c556060f287589abf2bac4be8adf19ea2b8450d8da907be0d0c6de94911d1e42c41e683cb0b0605bc4c393a503f6357a9b2c6a10d32067c9b2557f90122332abec32d091155ee0818070aaf32bdc5378f0aaaef20942e488c2aaeb03d4038557380422f4aab8c2c9066155be5c2874303c641ac464556d813a0542ab5c667296d55a612e8298aacf198c327556584d61ec2ab1c5c11bcd389e27487c11c4d55862fe8eacaabf0d0caaa555d97a60d0c5e8555b8dda1caaaacc75d0d7a209caabc5fd2aab4c644855553982e086c5da542797aa2f4c1ef9426aaa330744138c16aa9f029c0b1554d97aa2f445c88bd32a970e8420d917aa5872e1400592c2aa931d747e15547a0aa315c3598c78aa8b16cc2c28338aa8703f43285541839625d4760553f84be0e329e8c0b7075a4f420f6c1eb03da0614021813eaa7b10fc2248c3907b23082939c5fd0f7a13a425b85d724e6)))) (q (q (q (ReplayFast.packedGroup 6 0x2f9462e8ba70bfa500ac1ac3a717e960ce57098319b5260be7fb890cb05b2f6410d8bbaa7a32f9462e8c33191a4f445d3582ba7322e5ac14c5fd1d755d56baa8be4999333241d183a7176d609e2db85c51191603e5f38c7118be603c6018d0f175160961bd8c00af4b21f44a097a4951b00cc01a839d07262a32c11c5c10b8a1ee2c10ccab179e314463b8c091876116c5d757a7af4e2f32841c9572105603ec078c5eb03f5f845fb548d995a30cca468bc685530aa4006581d86863002c0dd7f70215605ec0b8cbeb03330cc6008ca321ce2f1ac0bcc23195632e45e78c3b25f63022c0acc97178a30c456e8be2a9e3209ca7858139862106c5ff5811af8a316abebd7d718e9603e65b86bd191d5f16be28ca8b01b243c65f4ff384923fcac05c90f2f062f4c7588c0aafcf5e0cbf38bd2b01344dca8358078ce25192c02c5c109b1358646c8d6122e5600e1ce8be4b003564c3aa57ff876a2e9abfec0a700655fee8d38c22aff3308460a86bd181d5c4e8d49712afef06dc0d886a4a35346a463257f58e861212bf9cbed075e30eabf8c3cb2fdf06740a957ed98da3c3c5d257cdaf9a31babf5cb9b177644cc61357e9986252345e24a8b87a22a2c1e657e787de302a437c86f12655f966ad8b06afc730445fb8c29083609f2bf0cbf31d762ffabefccaf11b22b846ba97dd996231bc64693c318b95f6e62d8c531d7630f2789c8d91e26461abecc0b728095f5e63486bd18a55cf6b9e8bd2943b283c50e57d5acda087abe9cc350836300abe3d7c717e95f46a0281791efd5f3e9aa88d8ae835d045e157cd9e1e2e9abe5c25101d64c1a952d2a511b55f260518032af8f106c61357c58d7a322abe1c39d076a2e4abe0c25904155efe63a8c6317d636fc5d657bd983a3d645f357bb82c201c2bdcc23106d95ede37e864eaf6b53f45ef57b38b7e3b5abd8c1dd28655ebe1f283d0a11f194c051908eaf5b31d46548ebb189d55767ef955caf574b0c1c757a990f20c9cb9c537b82862bd49bd813eaf4f086c5f557a5864e232267bcc2119762f346038c39074e106c67b554daa9a2f7abd1cf2f18495e863fc880509ad0bf617e82f705b55e7e62e8c6f296232babcec1b5258514ee311853aaf37509c5f557999b5a23628fbc3a723ed5e5e61e8c571e5e317abcacc9518ca2fb461d9541175d5e4e63185fd18e95e460c6818f06e55dd603c9774af1f2f947ac8c1aaf1b30440728b94af17586cb7c57899c863c2aac0c9432b015e1e1ef8c26af0b06d40d980a900e15e0e1f283df17a95e063ae8aa499ef30846038ca9197633dc5e6577f982e36f4617577dac360dbab42c3052d095dee4af88e8aef30f5cbbbc90f19615dd603d84569457003c0068a2aaedf5cfcbb7577395c236a4bb8cff7121d5dbe6d4890b19615db61d188daaed72ff41d48ba2aed332f4bab88daaecf243cbb2c6bd18b95d8e2c384a309a909f65fb827d17795d86b0d8372aebf031c054575d867a0f641e6575b80f6113aaa9d55317a55d6632c9750aeaf30241ce8becaeab0e7460057538e1a003c005908eaea3194432792c3020a140c01b574f8a565d36250850aa6d73fdcba4532387de4c8a665c7f526d5330e6618c05072e30da661ccc319955d2e6e888db195d28ae0058a2a82c702940b157499666243229cc5390b1a1372ba3c05b00ba1052024c52b09420122ba2cc2f07de2f82ba1c6470a155d0618b8c2e85530aa4105573f966632c2a5ecbcf297a30eab9ecc1f181e4d4c5ca573b91f632cab9cc95711915cdea488c3aae6b06e40d986a4ae671134225800c82c705fc0b14ef198ee32ac7788c50ae6300846114e19867a3862a02d40511b15cbe09f8141030a0362b96cc1d186a2f9c647918917515cae62f85fd18e1571eae38bc0ae53008460d5719ae3231dab93d61b06d95c9660885fd181d5c46b888c58ae4723ec3b957218efa2f9410d8bc6ae2732f465f8c652e263252b8fc8d9194d5c763d18c4909d231bab8dc4e918915c6664a8c5118ca32ac35e8f26ae2f3f6464c571598ee32549e18c64ae271af47bf57118d7a3222b87c77919315c36677890b184e5c2e35e8c2cae1333a41c0570799521acc63e4e738fda39cab82c4e90bfa147452989c8ae07016c02e8416ae03050c5058086adff086c1d5827eadfb255cac04aad8f7e2ab4a6156fb884a109c67256f9846a0dd2b7bc1c10e5a068c09156f591fe321ab79c7070e0659fe006967ea563255c95856f18b1a164c3ad56ef86465bb621b8486add70cbc3f8829aa9f329e450694f8add33c2c30c85ff18cd5b9e26085452dcb161425356e380be5b86b0d961eaad3089cab456df8b26586a73cc5f11cf15b763fe95caad7319b4b5c56db86962682b54c4a92d515b663d787b90fd609b2b6bc1030cad4be63ee83b9062e4be2b6ac65f2d96034431785930db6103cb69c23106e95b4632786510a1203f496153898392072c9c456cf930600f2b66c65f28c9258649988f112c15b2e068938ea5f34be477a56c991f23002b63c7eb0f6143fe0a590fead8b0ee489c56c3860209b2b60c4130a895aee38996baad7f3ebc6ac87130e224b0ab5ec1272b595aee388917c906f015c55d8836a42f065c90b56b98fd25682b4bc9332d2e0e54b35965496431c4c3888931125a4254590559997821f7c647509584d6) (ReplayFast.packedGroup 6 0x66861cb839b172d4ad695a8b94b33f535c4678fc0b32b30eccca8becae0b036c7d5496f814a0dbc1b8974712dd55de16a805e82ff17f43ae899f1a2e12dc3e0984d2e0a1de44319576814b02940bf80d6b33b283ccaa599b91a6666668d836eb32f0cf495a5995a56a2ebacc9c3b1175d66463ae84b7331165fe3e78bc2a31330446298c69185246245ce5949979230745f38c3532920eac19e997eb31f02dc5d3572dae5a317acc6c10528b9662e33f88e8b3134a3c30c59878832440acc2c39907622e4a566cacd2855660e8df8e20a063209c3ae827532262bdc57c8af11f762ac4c878a192862372cc539031067a085410e89c70c0e18244b5896713e2277c12987a10f3e13a42d682a116ea30944cb841f30f140c657b8fbb1b96083457c8f851562293c413875d17be2f5c2eb8ef509d2148c18487a1007240c2cc0c30104e565fe6388c5f14e62ea2adfc2372b7e1e3acbecdcb194165ee03b843932f309bc1c659778d9619bc315597584922f1acb9d7c915dd65c625b8c50b2df0b3c1688372ab6356c4485596d941a3fca76fc20d1dbd65ae5168ff2a6f7034433b937ab2d3274c4e44e01896e0dbc1b680ab041a3802cb3c2050069659600981089c87390c782596387322fa2cb0c0e5074a0e12cafc41b2311642605c9908aaaf1af4aab56b586860f7ca48841b2d6940a618788672051657611b878eb2b72b7ccacccf532a9653eca78c1ab2af329461a8c031fe62f22caacca3186630047f98bc6b2a732340e58ba6b2a330cc1d18c00b29f106c600575b80f25d6a4b7c2d50302017a16fc46308ca0b7c0c9896eb29b2fd45e88ec1172562a62bf98a8b2972f843ae8be2b29330d41ec8be6b28f170c2df84a700e9651603c807711192086410820ab2872dc41fc59419ffa5eaac9fcb1f16fe326c60b8c2f1abe2ff2c9ec1ad036a0502c9dd77f1216243caa8882707be30d2a6fcca5192e6044a6f572bae5664b46015939865211fac9bc343134164d643e9933887a24cac98c6bd18b564be13e8bbd074e2fdac96c34314c164ae43e92c2963b2b7c67a8ae715662b841d3824906862c72c94c3b31615649e5c098c916e96496c8d8c44b24718cc57783710456575ac90c7a106f62682c8fd7651961647656e8bbab237325c62c982918d55c9660c8c11181a5c9475d591980f201ec43d844f1265645ebb29770b22b078c3ab5913af062432c36c43d30d9644607c8032b21f2acc7c2886729860b84451590d9052261ca04836522ae1ddc30e590ba1a2461a938c867112e49c46725909816233eac83c8291dc564160ca81cea303234c8c059038eba34e467d8778b2030bec1048272b1ff0b541688294b1fb1d7473358fb98620ebc5f158f98d7a3e7ac7bd4cd18c963d67878c0886b30d643be58f3af72017ab6fd6cb31ba5b7c98758f184b25a8ac77c3af172163b60c2818706dd63ae5ca8b971b7a2eb2c74c6cd0bd61d42c73c8f7184563964808cb2b1c710dca9f58e195663832316ceb10d4e18b2c6fc94d123e12240ef8ddcb1bb19d4a3258db80be08c4b9358d983c662e2b6dd1572db62592c6bc4df1be945fe0dc917eaadf0c9c439956eabf31cfc0f295f890a7214c205891e8c2b2a8c500861514c1635600880d6b1a708c414a58d186b25012c67d4e5167a54a2c66cc11067a2f6ac65c08501021ccac64c08500fe2de42748522b18f16b42d1958eb18b3bbc46794acb1870d6430e50098d8e4022c60c32f12ae586c2404ee38c42186405c8ee288031004bdc451f9066147ac5fd491186562f67108c6eb1774b844c358b992ae364ac5bc1e5091162d660c8dbd186162ce4ab81dd1b2562c66de8c24b15f08fc1c645678ace6192c56c0810106119ac55c59f0f394da69b48756b153160c3bc54b595d625f45708da907e652d448758a7805e00b43d0548f8622523aa57c3f7295d53ae16594eab14b1b1c9a5890eb14712e44188778b1430724399589f92ae06a60f28e7882fb06a40be8088b13b17c43308750b137036c091589981b60e42c4bc4f9006d6256b3d838eac530174b1458938bde017ac48d4512e8e0db2c47c3b907762e3ac46c0cb0c65622e7c29889995a323489688a0b10f2f1c7868c32b10b2f1c6008f311945620e36386c5130d597e1ef965ea5cf08d4973878eb10303dc019587f8f06210ca28587d819a0dd2c3dc7630f3934665008da929fa346469f4f7589d23dd480f587392e629a4c39529582f24a52c3cc3e5067a0f2ac3bc99726231d94988587587660ef45c85251848e4942c39c5210a4615e42ee587198360f945f2504fa09e3ac2c37cc3d0d7a310ac36c87d064e0c1ac35cc4f09d231d2c34c87b1191619e43d89328bc7178c464586589f2129ac31c6a72f3161863a8847b0ea5617e2fe8f6eb0bb1994b7e585b87ea243ac2cc62b0c660344344431d932627dc18e5857a556017ac2ac8db15c235d462e8f0518dd614e7ff97aab0a3315c2eb8c3cb09f2eec1248bf4b09b1d74710584b806e00cc32a584987be308ac23cbc9196e326c60e8be71752086c1d88dfab08b30345dc8c4717e63fcc612584385fe0bec3dc584182c650841b747298e522faac1fc67728c960f6386870f001d1ca66278c63179a327c6498729175960ee5fd86bd17e95d96bb28c8cb0732f948b68bc6b06f32646248bc718de)) (q (ReplayFast.packedGroup 6 0x2a9c7e1582b985260ac5f84e839d0665fc622505392a2201c82999ab008d65fecbf8c96a80731d46318c9f189e2fac5e6940317596a1e00a913eb50b0dbc02f818509116a0ed4087890b16017ad40c78d05ae1e22d3fc33b072e495a809cc0717e2300c5d9983b20262452597cb2f2f7959e68be9678b4fb55142535a7b997269e64138ca0b4ef02dc1b35a45864e10dcd225a75964a2d545c18994b4e72c7c5a78b7f132965d6cba87a0b4e300dc0198656b4df0e6c7995a6d92a63fbad23c0ff348e44da192c32534d7097c14d59cfb39e308ad34cc15185a2fec7f98bc0b4bf32a464f875d34bd699e4038e3ab4cb0f5c6d25a63919a230c17c83308e53318c5d6872917d6327c5e68c4f11a64f52d30c1072585697e3e08d3aa7a34f4457b5995b32a2fb2d2ec057148612f2d2dc85b0f1169662a485470b1a0ce2cabd9571839695e6178bfd1fe62f0ad2ac80b1c75537ea6f8ca8b4a7309c5cd83a117e969464009a169da7309c7698bd8b49f0e446f3838eb39367246528bc50fc2311accac33b3329626ec4d8656a99332346568c49174e53245e353898e1a1c3c0069388b49b1104a9f5a4b872e0e7c5d84ed3872e3b4a72cc0ff1cb113762ca84dcb493199c8125a479bce0e42d22c4870902690e0c381e8a4af495c487528fa51e3b02d20c75d0f823802a66cc65192a325c6528ca93022209c7828df9299968fe33f8c48a6ef29bc4e38619068e0d149bb5a3d92723fbad1dd3a915a9523661999532919404e80b9012b4731ef43e98c468887110cd1bc101071d38b62fe8e2cb46b21347035a3380b6016442e5a318bfa1af478d5a2f80b208dc6965457a8aa515c1b78237019a017a9c8c7c7272168b64808cacb0f713b4c3d4ee589d23b92d15cc490f9e2f1ad14c33b138d504e41685d50d82228480b9412b44f1afcd12c1c70e596286c508988b44719fc6e657cb86764c62a15c4df0a814e061cb8a0f1c5e4e04a1583832f9618f2d10c48905ee120aaf6c75d2bd9687e40092f6b43b19e456b5a1b9002572a727c6bd1aea36a472793c2b37f09242fe83a501ca66fc5068384b433200cae55a17846a6704d0ac29d05320bd41394b6184920e940728b60abdb0d0caf65a138eca1d8c3ae88cf07be1af44878af715f629bc7178a992786370c78298292412461c395808f269a4392d08cba317fa683e7878a131dd53c8e6ba8da91e462982d06c6bd0bfa36f457b8afb14de38bc4e38a991b864f0c78292091a620d2c1a494290e5a25940e589a30175682e7a28f2ea077201481d5969868665a4787570ba9225c2c485559d846a52228b0d1611941414e829959c9d5f30ec7578baeb41330bc7578ba2b40f232c046c08d118968166fc890ab40719fc6eb5a019d862ebac7ad8f5175d67fe1d68b92a2130e5c7a18363042a4422cfec3d9067a3abc56e8b8eb3f725147f759f9900a19fc7e359039a12640acfbc591067167d630384ed14d967ce19482332a6567c633d81db0ea967be267805ea0f719ec2f8907ab3db02e435f861ab3d702e430d598d9056087469c4a9f8f862a7aa26ce8f28993dd63e58f7484cb041c132568389465a0aca1d53f3281343619d8d0caea70044cc653898e1e5d4a040c0812711425622590949aaf1f8c6ab584d8f826132b0ec8872ac936c62ff961c8807100c6d85709870603b40759708a8231f0ca08590d90566432a1dd0ef28752a7ea188a9ea0a7255c8294b1d8f9a2c72895c5fd22555a0e25096828a2f00bc28b4e5f8cfe397a566c397159956e61d195b8abf31d0cafc50298f7a40a2c87c7bd321d5c065869942863b020c18e538980324e2284ac887212937663f18dd8ab93471cb804b6f8e222dbaab7c2492b914f363e793cc849b1d9412647458e8a55bab43c4fd2d0d556e354955aabbb1fbcaee5505867a5412c69c32931a55ebe19e97aeb3d31efc46f51558cca4552cf3c705234557362cb95cca34309ac8d059b788b266da429c94d10a564d64a0993499870d3466157438b825d0ab79c7052de5516e314945aa84b128ca12544985b25122cf2c989130e33941268964b3c70cf435e93191eb149be93784bcb3c31bd4cefc1c30e590936433824d0f3d677643393a50f3d676e4328ce4a6ab1d749aa8ef2b3b30244545556ba632602a9e8c9b927a14f5e328956b0cad41be26f93d69237246c837840eafdb5fb45ff59d798a6309c5cd8eeb17e96756095945ca31346245ed59d3a44a28b483c59d1896e303281ed03d18a5284650887a2b39f30ec64a8baf2ff630245e7996b22f5665eccb8c64a06f1e2481b84a6b39b08d41b699cb88f20a72ce4d9c90f9e1f1c5e459c998961f245dc59c7b38208d414e8299064609cace2c3b70076545accbcc3b17da32fc6118c95332e2ebace1c95511cd3c8e791999a9ddb182477659c1845e514acdfc6bd1aea36a45308f0522221d8c3b280af12c966f62c987889e433c847ac4d0d816e0e6c68659bb8cfe41cacdcc67d11d566decd083a1172166d68938f0ab36708bc69559b1945a3baa0bfc5fd0eba05facd7c8fb194166b64aa99ab8cfa23ba775c34307423baacd4c93b11c9669e0d58088b34b23e465159a391f231baa01c5fd27ab0ec4a015053865e0a6c14e82052ba208f424482d720a546fe47c8c5c82ff46fc0bf52cd95624b346fa820d27a9) (ReplayFast.packedGroup 6 0x2f3c1b79723076e00ec2079455190e42cc65f8c230d5a1cb454a8a9d137225f4091998722f56e66b91866f192a183c74590a318766e5c5d780d300b6321c30282e1197e103c1b75b97aa02021cae9c0d30cee574c0a15b93b72a1e2403d82f93726230adcac78920fe2334dc9c53722756e463908c7721663c9adc7c5ff190d02065388d7514a22a4c29280810e654c9e10d8fcf1afa02c405c9326b71b202cae54ce98f8e33a2170c7210c6e321c85982e093f730ec390863711ee240c53b8cbf21661814170c6ad1e3509560f982e1057e09544fd831899f733ec30e538587de0c5c9c2846294e70eb41f786b314e56e2e26f8ed4a6eb18149ba5b89983e54145f45b87832e06541c15b8587522372dc1c7eb2b956e0601c8524b2e33194cb88ca0b6ff086c64c5b7dacbe2f1adbdc8f918356de65378f04b6ef1fac97b5b759f0a17246715b73976e0ef45cb535d905a4d72720ce4107016dc64129076af075e0c5e9550383b2121a95acc15256a2f4a9d4cc63181e2fd462f8bbb07be540c9d48910b6df003cd61437f88360e5c1bf53a398a6303c5fa903d2746675adb6c9d30c856dae50d975cb6d3318c62f8f9f18b16d9e3f287ae9da73b4c5fa5b6599523d645f1534981fa4d22d34da691915620e60e8c1718425fe47cf540d9d1e620ca264389868640e4c3d8eed281a2594128842501d60e22b95c75d1f3e5caa437c94110dd4d561a19354b6c708241365b4daa660814139491598ba32b46588c8d122a328c6689b4d15c15e7e5708cd09ee75cfc6608f72922b1af444a85fd2e7e330446c979f15c22b9c56f8aa31aea36a47158f05194624543798c01193205dc9ac990f1b9612e41619a74ad8f0e74b635b619316261c4b5940d01d64b4adafc0c31cd16d7611a891b06d96d6e16582b28de713bc3795279a4f2370c45188a1269a4952b63c33b2bc95a7e66c82632d8e5a7c6945b59841a09eab63c2632d8d50364c9896501d65032379c6f3247d6d5e3ee87df17716c960e58b98a54712dca024995896626525abcb57196a6c9464d4b5796ae4a8c5e55b55b5ea32d4d7bcc9b0fae312ad7adaf735ea3132675cc5719d63222da9c01336a56bde3e89af6b6a713e4ada5b519b526d3e6de8c32b69b393c6465b4b86864cf2da4cc8b0f8a323ada3cd2d0466017a9acc6f526b15b06aa296c0b68b1f9c2df54ef87be53bada1c02b1fa56d063fa943cb67f52446075b3d8902121c1fe961b05b2061c20b5a13b4266832d9dc7cb18916ce6d7f8c47366f1f5c64b5b35868629b2d72c7f735c96146c288c5eb6676c1c62387dd19496cc66458c57188660a46345b2f861211a2d96d5eb11b50c8613195de84b342dc46e42258642202412c8225052d6cae0218324b6530eb4a825a57b4ae305ad93c04326016c963ec8bc8b647209c5f35b21979a209c5e45b1f993632245d18bc32e822b546175b1d998633145f456039006580aac4d7c32b122e42d8dc7e935016c660e583a1280d6be6d7c8c18b62f07048535b158afe15e43955b1389f6129ad88cbe70fa22f82d87c0450a896c36179941ca2eb08dc8ba5afb994a3064d7d8bfeb3eb1d8ccfa57efafde0f42d85c8d307996c261ca823f1be94a2e338928ab60f1f143e58c4a99d313a40728ed525a2407c46788d30c1221943d08d15084633a2c4dc4df0a32626a838c32920e16c16195823105396c0e3539770b603021c09c5aff8f7e1f2c6224d239de6348caed5afd86560a7416b88c6b5f72c8c5c08c312b7232a2d7ccbe307ca32a2b07d60f11b96bde3ee8c44b5eb1f4c64e5af3996e1f4464f5af1a92230bad77cc2517e62b6c5dc57b5af6a3052d76c1d908fd6bae3eb87d917716ba613096c6b5cf13ec2a05ae584c21ecad71c1c908c96b860e58ba2b5bf12943d7588bb1162be2d6ec939220d6b2665b9ac918696b6e1319646b5b32cac5db5ad797c62f843de994b154a2f82d6ac3ab171d69fe1f79a7eb5a73eec6e55ad183d606140c4862eb59f1f545525537aeb6113c6f39536b59b03143185acb95ee36a471794f921416b265d48c03191e31c460e99b1b362552ad63cf570e61674e6108c391926301c5d68beb33a631d2d62d4f711a6116ac0ad8151831409633990249dcb1f2477254f789d209241d280e529ee567aa1ec88328796b0e28585beb58334ac89f823900ba1352b44c2632d11590eb218aeeb05760ac6135abf904a1e24b9f5abd983a42c46015abb98de647c7165ab9958e338ad5bd8ed03d56ad662b97eb18bd6ace44285050f5d5326a648c329d3f3a7c0064e119c223cbad58d1a935216abe2e085c50f5d6ab665c8ca10fa63142d55c2f905ea1ec2d54c73b0e82239217fc2fb05fe1ec2d53cc7717da302483c8baeb54b12dc10d8bb8b4033194d008c76b5471eb4463598fb31e2f92d50cc3b22722f3ad4fc5bf1bce349c3d85a9d860a223ad4dc035006e1ed2d4cc4ff2b756a5e4a48db2b52b463c6245a9397c20cec5fe5a9198ca31445f68bcf175e4f546505a8f8f6a1ebc181888eb51b23ac299829a8b7f1ed4a9787ae8b7716fc2dd87aeb5171ec42e187b49f7b5cfcb8b8fbd122967fecdb99feb51316d43ac4fbd9f7a3262b3cda4d2cf166ae4a88807335565fe6558c511d7b32e475e8ca09f8732ac65c8c3b18122fb45e783ef062e09245664aa78eba))) (q (q (ReplayFast.packedGroup 6 0x24666328cbd18ee42cc789484988fa202c40188090f7603d405380db008601e40da81d9036e41cc06695df09be14ac2978511094a212448c95811cb7319465e936118ed2466b9186e1081224642414849836a33840db87bb01b61d4cbfb85991092396c47c8858909323c44248cb2abbf06d467080ab2bbe5f2426096e50a85577e0da8ce1036e202c40188090f76036c00a943929c2577c2a185c92a8a163cbfb97dfa9ce5f7c46c8ae115be35d4715997d18a64f1462a597daa766ebc30d57df98c2320c63993c51eae556aaefd439002a036c20985f72fee57f41eb95deae27236465d553b8bfe17f463354e79922323c6498c892a8e3e7aa70c5eb0a8617dc3a95439844e10241b64e5b92b232f424188d907ae6eca23ec0f5014e010c23e807901fa03ec0ec99c729c2396c00a953a9cb711f405381d920e65f2402180f5019a50e42a384a500f203f498080fb342a08c402f858f2fee06d41b585eb133a0834a7099c701b6373472d88f12e25396e876997c88fb03d405380431cb641ccdd38e691b9a539c96184fd215613dc2e197df002203dc73b9a1504e6083414d832f08fa11c4499997ca9cf029cdd380f500860c8ca99829b044e097ca7380f909f21934d384e5b81ea029c02180d1018603340938e5b2f9250e42a384f709f24b0c088832334d5396e00a82273382396c00697df09fa54e2a1cd7c90982586c02f8329375903d605380430fee6f0407a92c309fe6e9c2a480c30b7237bc6f5811081eb1fdc0219569014e03d40da81d900e241cc27d80cd0a92151c2c68ce1ac3664e402f40a7808633843fb9569014e01e4dde9bbf2c35029e0218ce10fee6f04a1c812b025e19a433a867b0cfe4b0c27f80a72c366f0cddd8374b787586c3fb9bc1258613fcbc58ea30222004c73b84db091215142f38958814f33843fb8043014e6ed2de0c26106460a6addfc0f5374601c2ddec12b19c21fdc0219569025e0dd4dd592c301ea06d4038847f09f66eee14287b4b76b13fc852c5df0a89029e0958ce12f1650e43fb80432ad204bc33486750cf619fc26085950b2600ccdd280f7014e39dc1b784130fee0f5c1fd9bb50536098422b848712b259cc8525bb581b60cbc19195df25866abc352578bb76a5e2aa1ccce10fee19a433a812b0cf619fc06d88fb28720dd4a9983d70812586c19795df376b133c6bb55dfb7666eec64f8cb71f3a32eaa1cc67f0cd233843fb80432ad219d433d82352bbe0f5c2049bb506460a14a1c5bb591f61fdc06d829b04c26ed421f81b72cc223e46589bbbaa8e6ec457b8e2f376e6ee47cf8c8318e64f146485bb99902323c9e28c70b76f31ec64493c518d56ed6b178e74abbf04ac1b75439abbe4b0c07a943900e133860958ce106dd5c4e9dd95472e2632d46418ca7193a31cc6488dcb28de4f12b89c8f91ee54eee6548c9f1976318c63a8c93190a3bcc837c6a91cfb1bb48374e5d9282364a670ce5d11f604ac734812f0cd219d433d867f01b60f5c20483fb27760834b898ce1065e250473e95311b8a10fc6f34ce199826ecc46c971f196a31846418cbb193a372c6709396ae2723ec3dd828910125354dd988d92e3e32d46308cbb183e301464e8c731922209cb895bb395c22b7c6d48e2b376231d464993c519096ec6aa3890eae270d0c3ae9556a77704ac1b84e5d825639a433a867b0cfe3974b89837507ae10246608c65192a32f446c8ae11b524eec65f57138cfe04ac72e820d046a39dccbe4e5d825e010c19788092a6254cc1029bad2c36089c11a820d025619fcb8980333762130472e997cb76304ac73b4e5d808620242f68e5d0a895c4e11a820d0cd219d4095867b0cfe010c07b8e7732fa20242f68e5d2e2565f66608cbd11b22b845518cbf197265f46555713844e08d42a284a90b2a39dcb89832f118e0a6c1818272ae273304b895bafaa8e1aa46425badb7560a6c23f838b04e56eae03d807706460a6c6f3847eb74f010c83985490a8e077c2c699bbac365b4c02f4e5d808666ec07c84fd09f203f40198e5d258566ee02199bb053654cc10294e71ffe03dc12f92c309ee5f7aa73c27300f601dca7359bb89be036cdd5847d33766e9add5c0db11ce6e9e19795cb198232f463b936118ca4c3c23b94e0afbf00cc08896e7844e096c14c54e78a22004c0884e65aa8e32c253fc04306e25df473b9a23046a089c65e8ca1374e539c3fb9ba314fe6e94732967f0bbe5f7aa73da23197a0dc411a8ca1374e39dc65f8227041a0dbc1eb977d008632ac3ae9ba9065e20242f6829b047e6eac53f84c12dce152c26f84f90cf619d46fa91a9192a319455794e71e456eae4048043065e0a6c2f69bab04e60c0c46388251ccd6eae06180f7071e11b48225ba9997e32e441391e71b955f7e27f8e750a921514440867b0cea19a425497deb74f1eec3df87d70fa232ac6288cb9008650fcab49b052dc66e8c53f80c3374a59fc43b8e74b74b03d40ec9044b74713ecb735ba18616107421654e78d4e1af4a738c64aa230ed41a09510b73f1fa43c4506f95c22b7c5748d751c562a6478593ed0e5612a48375b9d8b7217143ac5b99812605dc67e5987b30e19cc2688b48b30f661cdcc5b9bb556231adccc0d311d60dc41b78785031e18d2cc3d0a318766e5c5d78c5101a6016c337865d192a072cdcc8c091cd2) (ReplayFast.packedGroup 6 0x3bcc6b48df4882717f420985fd0a721b966508ef3195514e65708d750c3632843df9810882723645708ae71aea2acc30d8ca11bea604201bc0a7001a14a429884df0cd219d433d867f0086030c09a847d199e1b94113836b006e13dc007891505360cbc20988fb12b232f463b8483087214e248ac285123209ca372c67f0cd219d433d8043053254cc11f832f0826330447d8cbd18ee2364a668ae7156637d4650400db432029c7328135018633844ba800d00f619a433a867b0cfe012402186e5122a0a6c2c89533040a36541b5803512b21222732cce112ea003403d80a70cd219d433d867f009239a482286e5122a164472bc38f1ca711b41b74ce1809203340ef904492eb6864024804303b204e403b80a70cd219d433d867f0dca2454a99859106d6246621c9aec922b0cbc31d484998ca32f463b8c9511b217f45708d750c361c5e35e8cbe8b23010cda6829a801b029c33486750cf619fc0248043001a030c0058e6933760c8c9a185910dcb202431dd7230825164614d952f0b2217b446385950a89164620988fb197a31dc29cc8ff12290036b91800c88fb0124021813906466eac1b59532801b029c33486750cf619fc00688031012104a006c043001a029c33486750cf619fc0248035082608d4ce3953326860db423597aa806b010cd82803500bd104ea738cc108fa236457085391aea65f485d403580860cbc2f695310a8a130401a40a78092010c09f8e7b28ce422c05580d1018606f40ec80a708261c5c00688490b221b94b91863a8dcb164438b804921160764021813f01a21fdcdc19bc1001e54e231dc63b2602151cd2c858d360a017a31dc8031012202c31d45918092010c09f80c30826422c0ec8717001a212405381bd01a202ac73d97230b22202c37245918092422c021813f018639eca3380d1014e104c38b81d9001a212401b84fb094a5c8c00793430646137c0de80ab2602685414d99c7046254bc17d805f0b2217b4411863b1b3242ccd5d8c649093195427c984a8e2f104c0248e5310925c8c38b4849a8ce010c3fb84ff0a92177c02f871d84620ca4a9947179b9a029c024908b037a010c09f80c301a202ac73d86e50e2e572c31d471780860cbc2f3829b2a66152410284f7006918eea738cc108fa18ec78946e58f76200c4048f1329ce11f431dc8d915c22b7c29c8d751c5665f46298c550c764fb223ecc61190631cc5c2997d0dda25d2209c0a70092422c0de8043027e03440558e7b0dd6104c85585c10b6e1eec40188090fee202cb918543095211f438894e70a722364b8f8cb518c232ec64e8b852f0114e65708ae91aea2a64cbe872d2a8e318a23eccbd18ca6e3ca0244138092422c0ec8043027e030c73d80f5001a625c02180492116076473d8412801b089cc78800c8827194c07ac71711f61c72053c0a70092010c09f80c328724e0c84581d909ee003c07a80f9887a43b207ac0492116010c09f80c328724e0c0ec84f7001e0c8c2048481126e43b2053c043009204fc061946728724e0c2048e7b31e613042a38543101269f2024c84901f203fc07e8049287200cc27c95b5014e03d4b91884928ce012407c9439006613e4478840901fa03fc021841325861c6c191894f316d104e03d85b704e6150cc6984c100bd012648c8049109203f407c80a728ce03fc021841308fa0c8c180829531a6089c02f80330982157cc32447d9202115a209c43d258613f4a7040499232029c23e880b01ea212440196df01fa03e4b9188090f76010c42c8ce10066395c11385390092104cc7892c329c232f437285c70e0623645708e652edd5386388864e99c3029ca33884901fe5b7c07a847d2e46200c021801509f233842a184c12c36017c11898d305fa09caa33c0cd2113077c8394ce18a72129c2c285b30ad9246642480fd01f2029c02189191cae13e42a196e5014e338483981df33753386066812719c1395e019822731e24b0c27e85430bbe5c9a48cc84901fa03fc07c80f50086246409381df1cae4b0ccdd84c10066089cc784e5780f6575400a84c104e62c5ec69805e92332124b6f847d10060124254880b01fe03f407c972310121eec053804320e602ac0668ce109825f240f8822731e24b0c48c8c65197a42244ac8c95090623641fd94053106395c56f88cf0bfe180457b8c85168e2dec58b8c812db64442844c70329c1246638895b4909311f440597230f76029c021884901f6519caef80ab019a049c84489192fee5f7c254952918ca32f4a9d9404afef17942f592c3086e3382befc043014e11f442494672bbe033409390891232202c3dd80db0a86137c72d9529ab0210ec3849942a1131024a1c836d2f9208c4147805f08fe1304b3d84f721112466aef8127019a02ac424946701ee11f440597231012200c3dd80a701b6010c48c97df08761724a7295293286338426084f70a85577ea33847d10165c8c40488030f76029c06d804320e639dc0de81e51e25519e053902e9093029c424902f81a218c4c6e85932ef9212623e880b2e46202440187bb014e036c021884928ce06f40f281271cee3c4ea738f1318a63184a718c549e27539c7898c8318e62e143768f1927893c4e46c8ae115be36a47159bb737723c4c63a882725b53c4e46c8ae915322b7c7158ae11aea4d849e284df190a551c9e1902f0e65)) (q (ReplayFast.packedGroup 6 0x2ebc01d81cb16a24e54a9181249d33040c3d6826d257a5b5a007c86d0fda1e24bd9887910ee4bdcd1784a1098a132400787b5010e017c13688eb31da46747b08e99020e4af60dc838ea33b03ec8ce41d381f6074c8cec0cd02713d867b084c50d0505860808161071e02a4b9a80c70b26017a8becfef11524bda8b7c80711d5456e3828750a1d33e742fd80792b5942ee12484e710ca1e8a852c25f29a941f66d09053926a43b2822c6a728953e7632e92bd1a5d008e31880230146004c69798050ca53abe33b9acc9ccb4bfc6434cff994233fc83e8cbc9c1f20a4a5d4cff8a2a65c46328ca114de33fc7078c951cca086c5e78eaf1f3a3192732ca6f1942319428a997119fe383c64a8e651f7634ec7488bcf1d5e3e762ff8f13ae46321a757c6190d7a67ec65f4e65919e186465986bd1c89383e67f851532e23194650834d1f76383c7328c3b1956414c3f68bcf335a086c748919d352133fe28a997118ca32845378fbb17162d8c59a8cb9355a43b465f98c5104e1de43bf88cf0ec21d7c10e8cff0c3939164798cbe9c1f391428a997118ca328422c8a031f76383ccd58bcf0756086c7488e7ba5da34ea707ca0314de2ebc7078eae9ccb31945378fbb0eba1f04b918d3b190e086c2ff8bcf3356456c5d74e4587de0f64c738cbe9ad32ac47178a0f19d1349e9f78c8699c348e423a9136970b32ac3e48c0904920e6419d8b8b16c6242cad88af7141e4bf45c24cd98ff223aa5c2cc0919560924a6c4a89949638ac9f74a83846e017a53fc205223d25d610d87d5104e4bba49bc6791b99246627184e719cd24563579a24917b123427848b5aa8e321464986a918c5212649596ac8b234cbc41a4291a61e43e4068867729fe23ac1448291071a401c2c881428e3b1c74656472591f2257a38ec8f9197118ee3fa96888b2364f4d5b45399dbe187229bc5bb0ad511f60db80f4826b67cccf740f998ca46a430e40d985360a64194823c814f37bc66c84391a4d022e5708cbd2eae237203ec4fb009313142a2403780be215c70340359f3a32f200bc0433782003419796eb2a6645f40ec801700b20b541199939091264f40da867502720364ad380350f5a14b4d7e40358a8a22d484940178086003419796eb2a66097400b81d900be08f401a996709f613142a280372a0612240da818b027100de45e9b9e806b0304dd2401780b601742f6823d099e216cd518544801b010c0248ce1001a1fdcde095690116017c00b832f2dd654cc01b917d03b204e4061803509f6659a01bc5ed376a21dc2ca88c6802f003402187f73782005c0619ba51cea010c00687f73782005c0619ba50016221453f4017806e3384045805f001a010c3fb95693782029c33d867f00fa133c2608075002d01f601b8ce10116017c00680430fee55a4de080a70cf619fc6bb9bb500fa005e038801711f659fa03ecce10116017c021800d0fee6e8a01bcce10116017c00680430fee55a4053803700fa39dc061938309f613042a2408b801a1fdc38e400d814e0124006808b1cee102409a847d064603e423f447d826a102429b847d026a10241b6828f283211fa29bc36d05120e42045c00d08123384053804301160ca4191805f1cee030c09a94392706104c23ed0ed126e10fc241408b801a39dc67095330462017c11380430536003420480a7018604d4cb39bab122a104a03ec4090cf614dc296954506de129c0619382806f102467080a70cea19ec197880911ea3774c6f94370b1e1b8a006c0a70cfe19a433a867b009200340558e69208a06f423e807d065e00dca98407d801a02ac02480a70cfe19ec33a8669008639a482281bd08fa01f48b793ba80fb00340558e69014e19fc660867b0cea01f447d8c65197a325446c86bd15c236a4d3d890a80fb00340558e69014e19fc660867b009219d43349045037a539c03e88d915d22a64045447d8f762024b9194e700fa23645748a990116318c63a8c850d52392a045d5470e5a42cc87496630dda3e7c638407da9ce32d46308c83197632746398827170a1bb48f6903e802f2a24541808b002e01f47cf44138982003c27b90a4806f0dbc00680ab006e0a141068049208a076467099bb1cd2029c33a867f0cd219ec1eb846d08f60e3c2c8807b060603d48288933198232f446c8ae11b52537cdd48ca0806f0124822837508ee54ca006da190092010c00681bd0272030c05386750cfe19a433d803709be104c23e8cc1109111f6670832f101254c401a9533002a659a209c00d037a029c33486750cf619fc02488fb1b2a11f41978809082511f666094e708fa32ec63188d91c8a65f223ed4e71982415423e88d915c235d4cbe8c5918b64074b958c0e88fb539c65a8c6119063274413997d1bf240fa01bc00d037a029c33a867f0cd219ec0248043006e23ec6ca863b08260cbc66094e7277611f482a8c61190614e4639463b8f762024a73847d18c2320c6398b850a731bb4716447d91b22b8456f8d751c5665f462993ed18a9104e23e8590806f19a433a867b0cfe104c11f80370a630cbca9840379982319465e8c77192a17f446c8ae115be35d4715861b0e4a48fa006c0a70cd219d433d867f0092003426f85310a5a00dc734863b065e54c411f84131b2a25047f285908827104c6398c6d0a7231aa209ccbd0826316462d85398f7e) (ReplayFast.packedGroup 6 0x33c0f0813aaf6717ac5af57ab8fd21ecabc6c8e911d6201c4af5781920232c2bb7c63122cf164c7ee4d35836e34d40854dd58cc2375268fc0eb1a3e1e8c3d0886722cd5d7e0c786e8ae6b16342c98756ae57009401882948e2f1c5c6324ff19fe230841a18c06aa6b681ca9a9670811b0584d55887901195c7e32681b70b7d5baed5785bf036e194ab72c0b50c355b5e1349530ab4f58ec23f53318cba574c06895a7027e050c4a49330ad5b48e489b81ad356d59ce4808c7eab7b56f48545669a23256a6ad487b49cdb39b48da80fd2ce5590e2c983732f2218a4371410f981231dc5d7810f1875577e3a88759294306240444f659eca2362924c0ab01a2186c6324591a4922dea002cda91aea17fc9cb890b0c320b1c0bb8581130e25c402b89a914862aecaef800501760d5c2c88a60800b001404994a0abbf35d42ff86190b0212dc41a45a7800a02446d892af0b4e154aaeac6ed29cd2a265448ee4ab6b0c5c3e385d70076072c3998a95152e279c5278f851e3a148c3cd9390ab4f19dcae997232d965194a9cc5930dcd4c8e4139322aa6b17cc02e833095eb2bd44db551391f2538647e9770a98b23e45d353bb996623ec63f4ee1a6661cb276fd37517450b86ad392bd00161fb46a9915935ba3b841708edf298a3254a7090b3197e38ec333804718ca30ec6438baf184617fc0e593bb1b795386d6e8772a98b6b74c724edf9dc20b843f695a7257a354c76f94c518ae309c6318c531c762e6c0e5872d152636a46de94cd98ba240460754c5b5ba4af464a87ed1aa6002cad3915935ba3b841708edf197e30ec63b8e3b0cce2ebccb881cb0e5a2a545498a6f1b5218646de85ff26df53846115333b2a630ca76fc00b1dc20b843f695a71dbe48ec9998c631fea3c2c5358e2b26de48fa999cedf247618dc00582e10fda6b74ad392bd1aa6639499954bbaa2629e276fdadd257a32543f68d5335ba30ecad39add1dc232fc76f872d03962ebaa36d5e1258550e61349421aa6a0e3276fdadd2b4e2a4c57acda928710b86d6e92bd192a0b84a6287ed22b219747709add257a354c57a90b3197e1a3463b8c3b18122ebca7094cc95eb0b848ac865d298a1fb47709add2b4e354c63b8cbf187630245d781cb0e5a2a5454989b91b526c64a69890e85c354e4d6e92bd192a1fb46a99add18761fb46a9800b257a569c8ac9add1dc25314576865d15ea0b848598bcf1d222ebc62883b7039600ec3968a951372545c76f812485c3325461d8c09197e31dc5d78c870c0a0b8257ad159298a1fb4d6e92bd001651b4a5d8af50cba2bb4ada87b10f5e659cba1850b06da01e41b889032842189435255b58cba00543d787b109421414ada80f515ea648c312890330821a92adacaf50cba01dc13695b50c4a648aa36d1590cba2bb43f695d535be16eca3655d5b5ba52eaad3dadd0ee6569aadad81b2e6a0e3aad3cee135ba4af4ab4d09b197d54ee6348c750d5a319aa9cc7ed2d1154c657780a32c8554a6c1d8c06a9cf47745fc54e19206321aa66d9b1184552ee4368cb2a8cf612461d5461802a447a99ac01509424cd2a1ccdbd286f639461153bb98ca2bdc57d8a6f1532186439999710b923cda9c1c901174d4dbe26f916319614ccecb88c3b18465c546fc8dbca35346a447d9020a5ff1acc63f52fd989e2eb45e68c0718c631d464f8ff500763b543ed9245a48a1482977cbf128c2301a95ec7ed12a2239a007c50b2c7201ec0075021a04254ec62951a79d321eba8ced0b12f1a0e1a8bed3950c3a3fd662784b7193d3a6643a8cb2821f683c61141038d663172007c8772ce1002e00587ed3381002e3f6800b0026441c4a88e99020623acb44800f22325644a178507094214141358683010e1e24db781d310b5003e8838951001622a400741038016043c283800b021e12840819158821f1fb4db3917d021d040e88389510fda002c7fa8e990d06004c6a98d770f12216c45480cd2b2209b403b811102054086a9d90209feb131427d8d77021d3a6600587ed345e4334265805f0f123a5606987ad8c6651241b74443973a31a478b8c28836730e43598c268303469c858400b8fda002c4734161b5563a52087d33336cd040e91d9ab73601002e08187ed3536686c005807900ee043c95e810104da1ec43da88a90a161e242949158821f002c03b80791272251408187ed3536686cd17885b00be1e2426785870a16458c3da826d08860584482400b82061fb4d4d9a1b345e354c0c0800b021e216c02f8789099e5d347fa807b0661002e3d89a8b10f2002a0c0db6710ee6d12087c7ed3536040c3d680c700b624e44a29a1b0fda68bc6a98d9b06de51540c095c1015206cc8e38e75021e0c04b0341b38a165d0c03d85bb0d4a0cc448288391fe9040e3f69a9b1ca206cc08185bf001654bc2809aab1d32216c06391590c960dbc0c080a89ec30f7c4884e99918e23144a8913a82071fb47289a1b345e354c03b810306623a648ce92bd240a44ecb3441b38fda6a6c6a987b10f6a21d443c85012cba040c1c8919d257a216c0d98f60a57b0554baf519d8e0e4dba7b0c7ed0f1214047288e3b343668bc6a9913b34c625148ac81030cba191c26a805b03de06ec0af896e8367040c71d9a1b08a2114c0dc81b311ee19440548663192a02ac1e08c51197e30ec53b8c65179e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6f3e329971f0c9d5916ad29644b79b59fcde5c7070ca26f260d58752b78f1e2c3c4823709a6017ade2c0d30dae18bad47c01509966a3ade1c7e9377d6f0616b823ab77f6abc2df481f903e31eaddec36f0156319445a8c870bfe186c5378af7107550c6a188b1e9df74e543598efab75f2204441967eb5ef016c02c8407019a5be44305a8fad321ebcca39a8eb5eb64f46f359cb91e232cac46c28f09115da65d783a918113f6e60183a91751211e32b86510a021a2a40fc7d119011ede0dc8fda853f5dac46e407380ea01cc4788847196501ce03a85950b2e62346bb807304ba089c105829f103e216214fc7f1065e0a5a039c07307ae01d42ca8d770b1601c4d89829f01a20dac02397690f6e1fc499c47b7904a216447c87b6aed31fd4ce588e69e6759ec80a47b7997a5da446c8ae11b52243465f407380ea16546bb85970b160dbc1b6930f0196089c0389b13094e1edc31584df0a0a5a643dd87f10fea0a3c42c868911f223fc799967f03ba11fc21c80729e67638c039ccbd11b22b7c7158baf190e302463b86051da901c603880728f6f0db4113836f01964c3c03a85951aee165c2c588253626129c31580470a0a5a64de0967f1e66216447c87b70cde23fc55cd0b31972314464a8cbf2ad22ae23dbc0750b2a35dc987858b3626165c315836f01960db411384a72d32011cde085052cfe3ccc34481dd0f6d62ce4e581d08f6f216447c9689103232f43d8828508fe10643db577d91b25da6d7a9af68f6f2ebc60487b718ed3cce17098b30d1101d685198da80e701d4039967e94432b846d4883b921632fa14fc36f2efa51242ca8632802f32f4dd4829f192a005c5108825107620f48358cbf1202308cbb48f3315c236a4a4894fd121630ec5f690a30e2d5da660483a92eae0e8c5d78c3b03be586c6c94f3391ba32f2510c017053e3254dd48c090fe221b465e945f118a30ec18483a311e632fc4808c3b1812308c1ef90a9145e36a447f8d65190d005e4798cbf053e257451088391942209464a8cbd002e3144d088ae11b5240fcb7a4a2db2e25c5200bc7f110da1ebc26f92bf047e6ea46048cbd3602005a510c7f1065e252c14f9ba9181221b465e88c71e6608fc3d784df0b6a17cc00bc017236a2ebc63b83a901ca23749b18adf11a628824a5c86d00ba20f44638585375d0a7e3f8886d197a5da4516829f107a17bc463429f997a5da4dd48c0912ae30ec4a58cbf07461fc495f823f053e2094dd98a1d83020baca48429f9296255c47f92bf047e21b43d78cbf18763024acd89011046308cbfd829f06860f7c0c08a1d07956eee35996e8945b255c5165baf92026ebc4114a2d90da1fc43d883093752302461d83a314596ee63598c64b76f1acca905bb39202308abb4c86d0fe21ec4dd48c09197a5da41978c3b07460c24516c23f187630244798901197e308c8548a2d03015da6dd48c090fe221b465e88c51196209441c883b20d617242f485f1194232fc62887d7287e59fc48087af1846137cdd98af7149e3744ac7976d2ed231948518c3ab7672434a4883d7316630eadd7d1ad257d6eb60f29bacb21b05ecc865bad8cf6422add4c2631e671fc495f4d73816e086c1cc833b1e6635cc9415ba78c6e254cdd38e8b11d16e9e6048343195632544a99723190e17fc3548fe125963144cc88ca0b74b3194db7c6b3190d6dae63086b319056d3643c88772cfd6d163ab87550be21a1ad8cd27f0cad6c0627f9092b5fb23ec6335a37983230c45ff8eeb174950be3dd8def35fa3a14a178e75089a68dad7ec7bb2c396b7e38887130a026b94b3f5acd98b21f4462f5ac585920cca9d9d15b1b2e1c1436b810727656aee315862f099a034c02f5ab78cda4762070c3431142228c2e7904b2df6038467256bd8cb224fc6cb87050eaa06acb5e5aa390ea46d2d4dc93f0e0a24cac24c67b00866122a50c5f1294148c691892eab52363b404454a18e0a6a448ad875900ee5282d48c5f111fa198438299190ca21d640d5967eb4fb034c9755a71840a09b2d35c0db1b2d695e2ff9554b44b59bc61d55d7abae6372593d4652d96164c5935a15987623ec615432188961134190967e83db010c8a580ff1e5606bc0f65a118fae2362d04c409090567f64008d98b3df200c6ff59c78bae1ab4ad84d4b8fc227a45288f1d1a961482cd5ccaf11f232f2ca9c89908d1650e226967eb05b0d341ec8361328667f4c165943b4123162c91ca0f138e1d74d2b58f398d630bcd088c16b1e323c487658df8b2a18aac69c4b717313c6e5d38c7f1802181478d5897a1566962c3bcf2f1c263f8aa87c827207d464ea87919322e547ce01d9872963b0e9c56f8cf5049242c42128427068638ac6a7987716393dd656f8cf504920e9c5738ab30f9a1e7c4688385070206843b187a304f238ac4f48f7501ca03ac983896523e649428cacd752329620e10a915314c10cd616983348aef1a842bb890ab097218c4114d7b8d5217fc6bd58498be220242a44d1f9a9e1f143028ebb09d23dbc37c8d1eb083274cc0dcae91de55f7e1978809203559febef967e933305340df841f0df2038cdb5899893230cf4302814f01be02b49678991140d36ee19e8dba9f973f2c3d158118d52601222ddac5119e116ac02c6ed1e355fde19d89a115e23ac26ebc6731bad5f7e47c8a2a8277) (ReplayFast.packedGroup 6 0x240c7ff8df101ee059236ccb8f03ca1b64b158487090658ace05c2d12afb58841c646d9971e0794b76957d0db219c4ad2832d0912121ca2484392cfe17a4c1387588db32e3c0f2957d08161b6402e805923d21ba236cc40b2c56120c0c7841711fa2f3a205c40b0db158ae21d8bceaafb0794b7690fb2afa59fc21c80fb0906121c168962b0cf6021c09c818b1be2105ab15c1e5286658aaabec1e50bd21d5c3848bce8817102cabe56ed864e5bb2e04c9a1154229ac69d835f86be1872e03c1e50cf61d6a0fec76514c207f43d058d3b1a62e6aad4d5a90f5d25ee4bd8fa6b80b4d1c5659392b62f1cb4d8b872ab807052c1e65c0191f22f92867d0cf21816ffe6d980470d0625549965bfd8dda3c9a996c23536ee0a74169932c9c7323ac473866312bd33863358f3b247203fc6708e392d5947e606691f8a65b08d49965bfbb12e193adfcc6670ffe3cdc28092050b726962cd9c01533656c96d928c24b7276e4c1678330b7eb0cc4463503da07a190adf9c0c700e1478638491e08d271a4c7d353938fc24e4adb6c67d1b3567ee0c293178906122417b8332a59b1fd471d51e18e1659fa84dc6e10b32144c03d85b91ff750744114d418b8206dcb3f46c3b6da272218dc66f1a810b8e4039bf3112a044c13a860f17162d8c59a99fb1fde584c65f895312a2314402388eb1876325474583ef03961b0c6508a07195613a4dfc8ffb14622a5457b908d08d24784cf0931705c6264c4fb831a9ff71f049664a07b75232ca361cfef12a2254c61d99fb0c1e201c4758e8b0226584c0239bf337ea325465f961318a23fec36186c1140d3fee1068dfb286d281e64a81cb197e0fbc5c58b63166a426c7fd8a071402280c54c8a2f15ee4784846846905c6240c611918529fa264c1608986b7f33fbc4a899fb37ef08b465f4ffb841a34fc7fd5bf5853a22fc3c55bf3876a0eb465e9a6d18756fc665f8c95190e55a481f98e79e8a4d1a8b0dbed18a2308c19e87690c1e282c5e79bf1104a458441c9313108a32fc65c8b4907ca53f43f084a915ee280c52799930c5e569464a85d731ce45cc5d759938156033ccc98362b7e339143079bf131ce2ebadf8cc2307ca1e2c1068a0b179e2394df68c51067a0d341d88361140a27a40109bef92a2255465c949b18756fb633995a0970b175c5c25b0d91d623a4402895e817f048c092808f017d509646188c50bd25094d868822b50f6a2c3da911f2e9a6a1acb3c0150022659c3d4878a90e721c4439967ea7e34fc41b2940906d20d041f6931ab7d708fc124950b18116436c78895ea54f3da45708a011aea02dc1da87d110566faca0292a711a66432df5c0b7076a50243bb951106d205ec98d5b5d835a06ac1ca5291a522242ac55c7bd10ca62ac4505085910242126f6cdcb1bda6d72a4fc3ef293d6e46067818f0c5d6d7618b87d504f56a3633b80d1027d639ea7d8c64af2b4e4c61d53f380f201ec22a5193862e1f846718825232549a6b919125b7223f263548c86928b44949f7410f9016043cb088c64821f23d4813880b021e4fcc8599795278230ea087c80b11ce043cb098c64821f251c8139269204e31dc4a38c950bfa183c4a48c3b128a32e4405810f2e4632ac64386a934462ebc0e59b5d0e5a328454a87bd14de3f2430c579588b25c8c40593f33446321c64a86a90c1e5e52087d23b204e23dc08782e12476202c6cf901504c652240da823108aa4edc1829a8d0f653f2625b8945126a32e43ae89351292251c6288a6f0bfe186c258801f1f922d8c4e3809312d60d24c734fc994de17fc307861b01562e2c25c801f1f761a346e6867f175e5e541b880b5041a3f244c55be986866642df3c8cf0bfe31e46408c851882535c63d5be5952a2a4c5378da922fa534c9cb5be391f232b2df0d027008d02064148080b0ef32946239877192d29766258fe319351676cf0872b02a2167452e5bdf98522f545f88d0f172d5e8e7608d7515265504bd15903954635d4c815795990e17fcbca5b318e2659fad37cc3d18aa315c6299021268e3d5c75d59c597ce2e445ef8bd51f4e2f5acbdcc9518763e9c65c56738cde591431791d10193032403853d1867669ba94dd29b230d40de6558c3b18122f3c7f98c228e5338bc5379021366265f4bed44a38b16245c25197230ada15bc03d801504de0e34492842f1209128eb9189170b16209445a856d2b3615bc03c807b0b7a004c00a84a304de51741c680db02162494327895d11c6199c81b913f0e524f4448550378b16514416b885f0f0e207400997230add20763c48825338208d4cbc945d046e083447588e7021601c433186670cba192cb9184a7122e20742c59037259624e4482945506de02ac6468c51179e5c8c482997b2ce61f3c6548c5b292e51dacbdc8b5187620ec5d781cb338a2bdacbcd45d00ee06d4cbc440f8cd61974a8c87e72e46238cba9950732f6517403882370f0a192c2539a8537be10ec2075bdf871a58842435a85b1da07a2207c42f2cf610dc2b185572c7624142079a84a73717fc9ca8619295a02d4057939ab7bb1ab4948903eb22b255cc8a5bdb91fe566c41151498ec64522decc43f087a59fab2cc46d2cb1580e2689602b7af13ecdeac4c30a810c1eb3f82672bee220c18353a78e0e4e9ade9c50737a3193c3819bce854b0174152945507a9)) (q (ReplayFast.packedGroup 6 0x303c5cd8c27273e315ae36c7c919c630eaddec7c919c52076480881d330e4c4ab8cd0b32e31207642088ff2626210c41c882530fe51444738787103a586c4aa9bbc903b32fcd0d88e712be6874475867d041a605c40e80c706de0f5c4868af713ce71ae5e78baf37de3142e34dbef175d5c1eb838c5aae5f1224b978482b8cf5fe4a48970b184d159e26285668e2f1c5c64a5c658f0e009c3175c63997e308c6328baf179e2fb41d880b72a0971867b48ba4b8bf2c4ca408dc282bb05740385c5db382716edf9836e9a0b17f468288dcb8b345845f64d8f8bfa363ad73c4c535cd651e0f2867b0ea511deb3f88811ce9028ee2c961b080a0e346ca847705ea58848f0901529ca0a14499973511f26514a97994701460dc2e2cc38d09020bd41b682852c751846467890b0c221de2e2ac6ed38a96a3691f8f0b0e5a1cac69881cd0b3e272cba9ca4509e55cbe17b963aa37b0e9c5738adf1eea2acc67a8e2b2ade567c07688cf11a24c448de9061132d55de0b9817b0e59450e0399b769fa71ab4376860515c22b7c5748dd11b5238ac54c8fad121e4d648a1872d07ce434a1bdc8d109d217fc53c8aaf3052353c3218e210f421be404c837b05de3f4a9bdc0ff010e5d4cb56972ea663255479d411181a2021cae981111d5e4dec269930f2aee0dc2757d3311e750446d4686771e9a06ac75796cb0221715ed168c1cb8ab5c8c6404271840a09c27a8c39f1ea1714e34e869902d6123c67e5c51871e050409f993d019e07aae27c43509053d461f7833b1ea165f662f8c81196e323c3568b8716b22ca46ba800532f94cc6335946526621d2c7a65c4d802a141cb3450118cd6452c66e9c4d167a4042e26c66b19ba14248a581b9348d712eb3b84390f6a6efc1c59654ad331eac1c65011ad3219348085c4983726a7a755c6a9096e1f6c7555c4781a24c82a30c6733619479e8f3877e81b3518406c59a1b3422e4c5e883ad17e157565fd95d517ed6a9e57b8a0f354d67fe33b9378a46f48dc6f5599791ea23ec48199969e9f33bc1f799ff1e9d505e2448481035a505a88bcc3b192a2f3c88b8c50b81f703c5fe5c458a0e1eba7abc7311eae3c3ae21cc4938834e4c5e35c3f997232fc6288fc1194170f63fc8fc6b8770eac67883ef12ea2bda4cac30d132a45cae10c20d1a555266aa39498b1a732546328c87175e70846044ec19d821864c698ba2b87301e40ee87072b8970de6408ba917ce4d5c60e5c358d664e12685d1b90d6a342c4db4eb7816e3adc7585c33997e31945d79b6f30162bdc5378ec117d96b56e198b9735aa2e42e19dc3307620eb45db5c3397aa0edc5d85c3197d62f349ea8c9eb85f13642da80792bbd48969129121171d70b63ae92e8b8572a5457b980b38455e0e45a8bdd17b267145f5978338533d149cb5c27975a3b046315c25984e3b045cb5c23996e30e45d68c931f4e313acafcc39175a301c5f58c9318c6657c610569b984e2e5c5ea969b1855708619d8d7a9f933f24632568dad1a1d52df0cd8313d5384e7098fa6b34366dccd08bd4b4a3200471d9be134a16926d248935021d707e62e8c8d174e31fc9828be4a2472e9463e8c8b22462f8ae0ec33d139135762748d5d1d757066cc88bd696cb0e3c1c69c1916c9706e0858303383300441374853973617fc5cf46e380ba01643718852b82f234c467860518822efc5cf8bf929ee31f2e0acc770c0a321ae09d71714c1704662c8c0f1776316c5ec8dbb184d703e5e88bb317ea2e4c9ea8bf2b72b181463f5b938cde23cc47b88f12e516e3e2ff8c5cb51f2f742ff8bd8815302a403850c197b62f7c8608bd5341e2e42d22c43f09090406611833d17d900ce0808032b2476e3c6325815aaba280cc919814b46b0c0c17a88c4ac576e54dc9878aa46f199c3f98501246e1714de7557d8cce2b926b7c8171ade32828ddc10701fe04141c5826b04d24684b3f807123761ebcdb396832c52129cb1085572c36017cc76847ea37742fc038967f369a58bc3d48881328e1714a299a8f0992193cb1d82372c36017c34581e308fd42fe038967f2be61314ca34f5583ca255c2444e1f80ee691269ac7fb34692a362cb82d720d6216c42f473988760e3439c91e11266598443d952f04de077410284872e4e541c45b86d50ead1ce621d8d95064e64d4b76920d09021c143a1873f030e1ce4bd28d3510b66f04a4446d991f22f1a157c327087a121a07bc6d917620ed45c7839d075e42dc85a962b177e03dc5da8021087646ec5e090bf0c0a1bb4356927b1eb22bdc5788e2f14724f1470f869c81ef58ac5df86d917822ec41da8b8f216e42d42179137177a1bb430280f711ee2f3435682ad14f27032156cda9147a243c34e83d7028a0f5207bc6d9178242d485b842f17620ed45c79137177a58ac5df957d01ee0ab4b038fff1be20e34b3f9b4d01b609a49e28a8d13a614145748f550f5d0ab61569c0f055e2f1ae07dc0f21690ab61568bc6b81f09bca868bce81ef03dc1c7562b8db258aa23cc8c708f2230aabec6d9216a42dc5d883b5171e55f4b15c8fb0042240c5da557dac5644dc5e08bbf177a1bb45d8962b381e55f45e688f1004223dc5da557d95ee2a54356872d121e3d640de83d72afa2ed2e07ce2f381b440c9e246d9976242dc85a83b50db2250c5e7557d88fe55f402c82c907aa) (ReplayFast.packedGroup 6 0x241c7de51bba0224dea7a7c34d1e9d432ebc992fca17f241ce334d0b816a342a207d337081d27ee4fd8c22a0031164c164d69874235a27b2c8d1262138ce6e190ca81af672406b4e298c6e5f82626c75d31552cf600d9b9895c7235cbbe4a9b87564e121bfc6bd1ec906061bb818084cb0eb4a4f4165867a0dfa065c7bd331901c6065807082b7056c038415582aa01c20afc15f00e1041608280708183030403840c5818a01c2061c0c300e1004e0098164802300440b2410980220422085c01102150436008810c81af2f145d28c47194a38a461840c7a356546447d823f018e1c1438987112d766a146f38e332c120bd4c04838f167a011410686490c9a01c4478892311fa23e44748487153613142a38543094e1fecaa240c7847e46ac47d80c71c66400410690bf071e041cb3f952f2c120bd447e893311e223e406b8265128224fc49c8a9b916a2a6c62698eb172e2bdcc478ae2989b32d46268bc51aae311a65acbcd1aae313a626cc4d178d329e7918ae0989b1f341de8d571b5e30341ef8c24953730dc6538bcb183e2eac6268cbb192236f40e583b70f9e00eca8b8af684cb46ac1c788f911e2041c13288f923562e9c8d588f123762a6c47c8cb4953723ecdb58a9b2a8d32d6ce495b5196a2f246258a9b127a00ec6479771186a2bdc0e583b72a2d56d6ada8caf15363232adad9c9195e24f4bb88af715f6279c54c8c331f4e2ee4995c3b7265546ee47d8cbb19522eb465b8bcd189e2a6c49e88b5192630e4251c3b72b690996ce488fb11b22b846d4826512866a1445a977908fd099646c8ae713d22b846d499a9300a5a345d640d7818e42fc1c781072a5e24cc59e88f911e259fcb0491ab2a3201c471988fb1d2e13e413284c50cc2129c45a84a30ada1e2402d87bb01ae0dbc1eb8caf11b22b8488ccda92eed42fe2268de6a0035224a83838f089a5952719c23504be5224ca1838e818f46aca8c807900f6031c27e967d217e400411a826e818f01ec03c823f2356546447d80c701b60414a448071041a08d447c850304de23c447e962f35664464db387bb237657d4055836f07ae66a46418c61179630dc5d58cb5189a32ec9cb8e331c5166a646c8ae115ce36a44f49719300b601465b8bcd187238a46275805aee2589ccd6988f04f6355cc02571997362e7c9cb8bacabeb57d446c8ae115ce36a44f497192ee2589cc4799ad04f666a418b8ba8b35b2efc3598bbab35309ec6ec9805862e312ab8ccbad179a3764627568daee2589c1ef8c130d66303ab13c1b3185557d661b8c1f19760f7cafa40c7a35601ec03c9519071e589c6ca9655088a517411a836d2a3201c473480c711e25d1c20a84d52c5157d66418c611976525ea4b9396a35744dc07f950b0876113422584452c4e379cb5d8651250a595433591ab04de6d7c03851ab845e58ccce095f511e20db4066885b2e8e46aa942c4fd0cd2195290bc229052a0a5c4018046a2c3336c46d87cd1791449635499de8d6317fc35884b31efd061636b9315030a5a32723c0cf0dae391a7e1d0df197d2ae66428c930dda31d2392c3fd1002368c1fe8801103a1c9433799a911111c961fe8781100223fc4208839104a1c946cc8ab88e4b0ff4816884110721c925c2c6ad166f1814c024889920271623c0c80137d90ff6175884111fe23e440e931302d220e44128cb9197e2fb464383fd0f02648c63286b31112242c57b8a6f272a02dc5d7866b0cfa5c62444cc87197e1acc6288bed195632e44858af715f629bc54c8889192a449479793050dd6452c5d74889997e242c57e897d15f23e1465c8cab179e1f245c58b630e424a6461d9c6d07de4eb41d58317270a168c4338eb7242e11a23c0cbed07fa3144420883911fe4c4c4128b370f022d24307888919712cde3078bed07fa31444208839197223fc41288eb111319bcdf88e8a87fb23fc6438841104a1ffc1fe8673120245821feccbf18ca1acc8e38e97340a6802175c84111fe23e440e882507fa222465f8ad905d522261fe8fc311f2210447f881d2626210c41c882511124a1465f82eb99562fb46438bcf18123194359833b0732242c1758d10911323e442088391f86116447f881d104a00845c28cbe87fb718c41c9c85010e10647e188f9103a2114989884303be66b41fe88890906062c59b973091132554b9843fd87fa11fc98b833305e6238c1ea88892b9166b67e188f9103a66b4e415c85a38e718ee4288f9103a2104412890138c5721656c8fc311f22074989884310724a14e41c9012e614a164aa86d70cde078c9424b8599722fb45e78c512ad22e1464a4fc3908223e441c881d1f8670d648097fa9f873f0c65f5169997245a465f8bed190e2f3c6048c3b18ca0e64e1a5169997e2d8c59a8b8b19562fb46438bcf181230ecc918c650d661f2419d9a7f08464eb42109555016221948b45c81985617fc61350ada15a193ae3fc8cf1e6171ee18b9c7ab8fb2bf4055897d2b9206f42345c7ba02e3bd2e3ccc931872072c5d64f0d9dee3c346125c7797824eb46165c75afce2442bf0d7ed2fc2190475d80e51731207647c881cace71b5cb3953a9a752309abe9c41b273d2d465a88b97176e0e945f84c81996e323c60e8ba9186a5f4c9cf8c80a5f72fdc63a8c6d18222ef497d8c28b8e76bbc6065c71845e082ae37cc6318aa))) (q (q (ReplayFast.packedGroup 6 0x23ec0104acd99662ccc5669a6d18652b3647d8c7f166624e440383e5067a0f04ca78acd18dd653ee649ccb075a2e9a566c8fb18fe359457b8b33104a18144e3971710ea4e2c46293f5047e0c24600994f1599732e599880739922e9c9ab8c5d0cba3f1c6595cc9b4ce2ccae63c907002657ac6d75cc59aa654d2e60c8fd196550d63dd94352bd5233621d8d9536b60e34a4487390bde0a1414488cca7a7255cda693d333a972fe21f9660b9736d34e228104b3ab6d34b3f832711893e3e2838509020e3a7c0824dad9b5a23727c3c6530c9e03f4ddf4ca7b69a231a5bfc0ff1b3d075664c883334e9004eb9f9cb9002604464a08cb280272f1c0098caf074e30040ea9cc7194e44dc637973f397204447ff96072cfe6d341c7838d04d2620428287af0f762dfc202961b297e155c65988fb2ffa31fca7f88b50c0a31747c384a6994f2f1c0098caf074e3004e5c85e3887632ca235d61b08d6178a088dcc7178e004c65783a7180272e40ea973f104a044489b950b276208147c7950b226e4ec41029cc101fe329c235836c994f41fcc139285102504460ea8cb1178e004c65783a7180272e4e6395eb1ffe5c5cb9f8c6f196623ec4a0843b1b2a31fc1c6860516fe1014a5f8ca72dda59fc43d97fd29fe551c0888c5c994f3654093837096ff120c2408127065a72fa095c67b2865044665388d88027731c6589cb903aa044cb9f9a0312a60b8479d8c492e2e3a0c0098c0102223174b918c7f0d6634dc1709723204204ac1a19a0107f63804ccd8b4f16fe31ac64b8d7506f504ae8109989139212dc4e99cc480270b847da972300266754e64812b1d4e53544825cc98026365448259d5b3aa2bbae63cbc739725cfc5f283b3195e254c8838cb103aa72e4b9f8bc717ca0ecc657895321f23174d018c491e765c5c741972318fe4084359931f193173168759924b987254c8835cc1acf644dae5fd4bf06e972e66588c99178e0754b9f8c3307720eac6578be505c240ec0438c4939723174990c0d10cee43e4ae98951264172e6651973f2e4631fc3599b95390f24e46595b959e7634dc6379c87191907565e38ba7076e30cce5c8c01174e2f1c1d88be5077a32bcb9f895311ce3ed488387bb100a5c5ce5e838d071e08fc06d81d5297e541c32e8ca318de6e5462441d580ba10140ea9cbab97b10bc21d9723120972ee4a982e100ba10141969727091208acd42945d27fa54c2dcac4e92e466e549845cb9978e0e945d35b5b92ae586c241848103c668d6196805eaffb47844995087928221d484388c288071fbc2f388c2841321d43f29171128206c6ac89a3534e1004e1fd8403085e37c41c6801107aa0bec1049b5b1c35004600981b10021004ebfe81b100253ace4a18eb2b8a71964e295a4583ba6912e5bd6fd396b5e948f0432b865655fa76cc72b0e5a15f476c58a190ca225cc509270b9674f146085cb18b26135ae57c4b70fae233ca428ebf0436087410a91571302261c2c1857d0c42149405b803cb95b23646d594aeb957199466e5ca98ce218d2e53c75d154636a45308dcb06aa2432e52c1e53947255c6e25ca187de4e5a30bc7710c2d727e05b9498b93b3e9c6a58a96a2cf67fc91d8110837f108c0df84669c2338448b94f4d86e20dbc16a8aed26f2366c11d80153932459c26b447b95da67fc33b90f901a253fc9878087027e0b54ae98f4d01f6017c23d81eb128e5d1ae4dc38d072206d4acb5c9984d27252e49d9772b4a24141159c92b92f0edc78e5c95871a0e440da810ab7fb1f846714239840a08e26a5c3b7007627a46a5912729354876140921d0a415ede06f80af2a471874a918120a3771404bdb4a918cd646ea16dc61b01560b6a19bc6a937f90b6eae49321027e06f40c380db0e66666c548420b854e0b6c10582f5066d724e153820ab92304147ce5c8fb3ee37fa78cc6ad1e317236a878f451f4d3c663768f1927dd02ce3e1875d15463bbc9ec80b2b91713a43028a4d14f2190c6a780e330e502ce5518a0123fe02cc9678cfcb91305244b94d218dda1acc690950eb90f1bb46834b7196e23082c00cc0d27de304206ac0d500f216dcc005c85842a185496f5c6d83ca121ae33c8091fc9718e382864eb8a714243275bed8bae3bdc45385a105ca264a3e9c7d3096e20ac18a9059158e3bd2dafdb5f18356e662ff8f80b6bf23cc6105a05aa16468c12f927e9da33e144be8ce325e23b4279bc6671b9a01148788f370fe61404dfd87412acd2dc658685ff0d52186c48781770c32242c2c08b71058e261c75489c10d32123c2ff869d0d32169c0a8806b0aa5680660d88f91845592e197894108763654cf28dc50356592acf2c43b0901677e32c8754b3531c1c07e8dd48d8f1b1c05a8f2c87d720ac1f5821d25da33cacc6c3af19ae36ac67858abaa1e3072c16c7eb014f029c80a40059aea00149ca41ed8cd207b2c04c34101620d9230ac8cf11a61852c02cbfd0fa2300abf0d313378d287e50f9878aefb23e465757799286701abbbc1dd0ead5a3603992f6acfb14043309bd0abeb08dc26796e2ab6b00ccaa2c1550151545e8e880c4a93f03542da87030c9d524e64b8c471952316ca6b8c8aa70b17fc01d8af715f629bc4dc89e715324e5430c96f7015602bc2558371228e524a9bdcc930bae32da988d8a733c94bf600d9c529f7b) (ReplayFast.packedGroup 6 0x2e9c599895708b2421c0359717164a11cc41285f1286a469c5e3801311b62b845738d751b5227a48e58309065a43bc62e93970d6617fc8948eb914c22f944668c0104920d0c140807f2bcd472ec9a89571a8659fc0ee93693489469e4ab832f215144a659990ef18ba05a402f80b50d8e17f49ca8c6f18fe1984c7450efab4a5102854c5f12afd418e35c9062a10f01ac6514f9b8d4e36ba720cb3312ae01ac0f2908718ba19c472081a91f364a2cb7e8c4900ba0cb435385e9366e42a48778dc5316e59ec1eb961b1802600c6d750ef80d63124d9b88d7166620944838013102636bc462994f07ae0c1424250a9920e421c62e8b3312ae390494581a900d63124d9b86712dfa17a43538f9b065a0794c9a967f087e69146e283d7002636ba720c1e51666255c46b806b104a32cc8f08327087a37147205095a5565692843cb33104a5cec7e985f10cf672dc6594fd3989201acd9b9ccb18fd3e6ead2928a9d33181466f4e41af4a21f42f888131189350e2f4986890f30cbc21d98e31d665ff41c681dd2ca11c2edca8ca282234dd4637406b99662ccc0359add195d01ae0888c0100d630cc65988fd1836106c0358c3316661c2c659887511fa306c0888c0106860e8c43c8a31141e3744bb687bb1c8121e64128b331866323449f88fb18fe21e447e8c1b07462c9423998ad290e26244e68d430f76236c5708adf1b5233d4bb889090d663be42328c5d01b664140728d9718dd350e599893f104a231418490a916df23f460d4879874652d41f986b92eda243c3dd8afd118a25f49a7470bb9820444600806b1866334c5708da92ee21ab49dd449b996623ec63f86ad29c101ae5998e9909362ccc0358c8d196615863859cbe80d7126c0358b33104a241c65988fb128272fc63f945f11861bac35680130b9244a446e449b80d62ccc4128cb31282421ccea4191918e179cb3f406bae7601ac3dd8b330fe2241c00987ef1892158446d8ae915322b7c71584590222300463f81912cfe21e465988751282598447e97fd0e26306c6468c6f21de126a43cc06b10f22cca0c8c06b1666064443cc6eb234d06460c88c8d120e1eec59987f100261fbc62488db15d22a6463f86ad319601ac56f8e2b08b204446008cb32cc223f43888c1b18de126e7ae8b251fa50646599887700d615844ab97fd1965039e2ff84b727b901aee6084190f762ccc3f88bc7120e004c2b088db15be33d45708a1b0222300460d834300d642c41228cb3193220cc20c847311f610fc63f967f0b3669d41f49c0280d732644198b251836106460084730322115c47d8c7f11b60534035834315c22b7c50d8a3d19ea0f341e990b1070624241f481fb01ce068c34f869d093647ba2b0c561087a32ca2b0ccb316660c9c43c89070fe2004c3dd8111104a23ec4a0966111fa5e9463f86eb0b921584d4d87430bde31bc242860507ae586c46f8be52aba2b845308a01285a32622b0cc8d0d5a44a446d4111822232ca239c83119310c2e3598e2c822311cc21d8c33120e20945999cb908961134b3f8561195e0444637859b088a106447d8c7f0c0a733c9fa8ae115be2f1c0098da91c560c2cbb886f9121219040ca937e8ac31fb449c91cb1ce511cee5c84730a2a2ccc412856116de1fb449c8e73118623142e09aa935564fd4e624b6f88e604446378907195e158437588fb18fe1814e5c8b3327ea2f1c00987e311be2b7c71591030c81158647d8c7f39722ccc499966111fa24fc49c8c8d195e1ab4bb99cce822372e42398b33120e044465988fb353631fc64686ad0ac232bc5b7966111fa5dc49fa8af7178e004c7cd4b6f86ee42545b7456192722c84499438b98fe4e5c62e430b95d625f45708da918665dc4a5a89090b060c2a088c1110a120e2ce68967e8717112c6594111b9720444b5b86570f72484cb5d8cb2822372e41c58c8d0222195c90996f282232ccce5c85e3178e11cc483838b191a004c6a18caf1e222ba44de8ae713d22b846d48f0139562e9c3f18111186600ec06d8107020a048c3dc9213047e49fcb3f82812eb2511c2308c5d0ac2453e9cb8c7e87172ccce5c838b299632ba1c5c1111866241c5999cb90bc6004c5e3847306ee1f8c46d8cb315d226f41c5865724262dba2f1c7f104c61eca1c5c0db01fe453c5d34111b9723c042398b33120e178c06d80ff020a2e9ce2293f50f721eec3f68bc7002608fc1c58caf0076237c5738ae913d226f41408123061206f408884868bc7178c1c747b790ee6c02239cc4908e61eda185c46306160752e68c44d196511ce26f8c4908e631bc4839cd10026734c6469cd9195e237456f8e2b27da4eeae6ccc8d16660b84e6b8be4a09f1814356904f0c79735e5669cd5b9826802e69cb330be21fbc4129cb9118624fc6595cb99d322ccab2ac6052775469eb308cb28f6f2ccc3f791a688e72ccc3f785011dfe11cc0839cb888e7241c4128b33071e1fbc2808eff0f6e6d343d9826b0716379c79a96553632100c2f3871112ba11cc4635cd196663a649fa8b32b99f241c46c88dd0f765a240095ccd966621ec6595ccb8d6617fc7bf84b719316cded7f9b36b0d32504c345cc980ea638c1c794e5020e0414b3f8503098e3722dbfc5ff2775653e462907f11252b364838acd00262f1c1f2833d329e31fc3569b7f1c05653e566834d0e42)) (q (ReplayFast.packedGroup 6 0x6a6c0ea84df0b92218c2d84d258d5a3232685c51500d600b46579b3700fe30cc6858c012e7631fc2ff8c5d086a36bc1ef9cd4886b00b4657851500fe30cc03583bb075e2e9c5f2914b086a5b2a685c06b005a32bc28a9b3700fe30ccbb68ae11b527304bb84ab7a8e6243a21ad2bb19b90a4602d85ef0b264baa016c291120e5c8c63f802d18de145403f8c33210e01ac5928b330cba19ac3318c5d174e3234aa385ff0396727c5f29be50e5a632c3778cb3347a2f1c0098e8311fa4e14c8b42919666721c474402da77600b4600908700fe30cc5998435191a25441488bc708b634dc5d3429185222cca21ac02d1802421c274806b2e2e2ccc9f68a7d1566567c5e38291b47a32ca016d08709d2145403f8c3300d65c5c599802d17ca10d4646972318fe18149f686ad1e3229e40e58f23174e31749908291010d173637693ba886b00b45f2908709d218dc28a807f186601acb8b84731666241c4a88d371fde23a45d38bc700263a0c337803b18ba5c8c810950718fe083468584350dee1be40ea82471a4910d635990871a0e3262016c02d39ae3232016c02d166602ce4a88fee805b421c28a806b120e2f1c0098e83086a00b412185cd174e326401d807f18660fbc84384e900d65c5c5928b33104a086c5c180b313ca293455782830a46388418485c910c6721c46445cd8c6e2ccc64c85cd390e43e22e6c06b0a2a3a0c5e3971718ba5c8c81092ff263d10d603585151d060d3484384e92e2e1e845578aa3086a17345d390f91932317425b97208b9b01ac28a8e83178e421c27497170f422adc4f6807f186600ecb7f8c98886b721c599407f8b9a01fc6578b33086a375c624443580fe32bc21a8a7d15663974795cd9919653976599890700fe32bc2e69087133a31bc274806b2e2e1eec40387a1178e08fc1248c01397a0e32566c95321f110d6599807f195e17344ce8c6f086a421cb2a8eba933b19747da45cd933a31242e68c98933b01fc6578b3312a61c2e40288e68b9b2e0c419870b191a01fc6578c5d2e4631fc2ff86b3086a2ccc4a99087164a11cc68384b71fc646445358a711aea29bc51c8a5115263ba47f786990e563aa45e385cd279a154a385c07f195e3174b918c7f0d6610d48438b3319324cdca008c6f1a0e3122242c8fd340110d6659807f195e23ec63f8435090a323437684e798de19747dc448580fe4f246574435966601fc65788fd11f631fc843806b2e2e317435985ff086a323464c940118921f0425b861914de2bdc9cb83d71c0261c221ac90711f631fc62e85ff0d662ccc03f8caf12a623f4d008435174e421c0358b2508e61bbc37886ed159a31bc5f28fe1347a3124df28bc700263a0cc65803b270a359482f83d703aa0db41b78247041a02ac13f9be122f910d647d8c7f00fe32bc599895300d653d4d018c9918ba3124359870a80ff421c599807f191a1214d7f88d915c236a42738ba7133a1bac72e8863196623ec4a08c7f1fa624cc3568c5d086a243c60d83d707ca4c3c5f24e5d933a1bac273806b2e2e421c2429aff189223645738ab31c421e7463784df19662e9c47d8fd318ba197c327499d9cba32ca273ccb300fe1214624908735fe323446c8ae715662ba454c8c9909ce20cc56f8cf515c236a40359717164a11cc59988fb128231fc80688b7121e31bc1eb8e5d0dd61bc447e8c1b20be2674d3a887b1266106421d8c01075209448584e5d88e62c94035971700fe323447d9087090a6bfc46c8c7f116e31bc5708da9201a243c1eb8b3312822ba454c8ae71566235c412872d0e5606f42e49129133a397443d88131185139e646908700d65c5c27385cd19661e7447d85af201a1caa740c0c5027d3906334804336563cac0ec914b215659fa242ccb300fe32340359717164a11cc599882511f6250463f86ad090a31bc37688b711b257aca1a832f0b92179c3959bd91526699424048b78dda1ab47204485966625040358825116e50d446c8825166601ac4a088b7286a121447e8c1b00fe323447d8c7f0d5a5c5c5708ae71b522acc4878f5907ae2f944ce96af18ba17fc791499d966664d44a0908700d65c5cdec967f1266218c3cf879d047e137cb488657180206ac798899d178d22de5998485326a01fc64688fb18fe1ab44a085e737b259fc49988b726923a045d381071cfe30041eb83a91b59121603f8c8d120e23ec63f86ad1666250403588250dd644a42e485b737b247046378f89064e21f446287bb1012004ce6388db07ae2ba493b8484a3831bac31b80f50e5606bc5498da92382243a894c6eb00fe323447d8c7f0d5a2ccc4a0806b2e2e2c942398825286a5e947c48c6f11b239065708adf15d236a47158a99121e0b1c7204f898e226cc2720ca3d0c0a1904abb872d3196298434e81950132261c1e396b080ff2ccc412807f1c8217c4e5a8cb29c8301fc624908735fe236456f8e2b19662336375908711f61c1463f8f8918dd01fe5998957210e01acb8b8825196623ecc9a8c7f00fe3124d7f88d915c22b9c6d48ab3119a350cb3f9bd903ba691449983d710c6243c9cb8e210d4e3174cef8c6e919b421c03f9aff120e39045d38c4911b22b9c55989e9166632ccc9a895700d65c5c184832f178e004c01d8281047e0924600843b126673341ca88632cfe041cc5e407f920e32cc47d8c7f1c82) (ReplayFast.packedGroup 6 0x31743598f0b096e528c64c470b957a43842e688f90cc619bc8d486790cfa24ec47d8b330e1635d46518c7f189231745d38c011b661acc76a8f0b09be12dc64c87e7336659a2385c67d11f22e9c506893b0cde19f433191a90b9a2ccc55e870b112a680447c8ca3180236ccbe68eeb0dd630cc4998887110a59fc199c1dd0906121c202833296670e34473838f01b652243208289040a1baca98893329464eba55ed0e10e1668042e688f90cc619bc8d486790cfa23ec55e8b3316df31245d38f7118012cf6359939a966729f45598a791b5235d45aa8b83164a31fc6248c5d174e1acc27487c703fa4e6c1f3882f12252af62e6879321c223e4331866f235219f449d88fb071a239c1c780db29120a24102997904de565c18197c912660dbc37583d70c82317453c8da9229d287e4788cb08e1723e465685cd11f219e4337893b11f663c43858cb1194631fc6248c5d0d66462c3d2cc99005a558239dcc97210e12dcabc89128e1724ec43a97fd12661fb439d81608d2b00b435995608b9b23e4940449b8fea37ba239ca1f1eb10b0603f8c0127fa354cd368fb50cba32cc148c7ed12a6387c21d8d95071a2d941378933021622cc9ed428b98ee32ac3dd838d071e08fc06d930903af5c8ce0a41d5954636a43bc890b0952411203fc6771f6a23ac81d8807010e4c845f28c33005a326433b88eb0f764bcc5e3402d996601ac6578b33127200b43858c4880d701fc619908700d65c5c5928473166622544838cb311f631fc7e981d7178e004caf5907b15c22b9c6d48a3d13d22accc5382c103aa317435985ff272e36f47bf8f2d14c20b1c4c389c1157a4d942478b3d03ee09e48cd85a910d10756148890700d6075c83d8adf1c563f4c65988fb18fe00b4624908708e62ccc1458c8d0be224fc336849b0d4e1d448ad91e118de0b746a7844703a9126e4838cb300d601fc0eb869520f5111e30286f901c61902148cfd3058201acb8b908703ae57ac483907b15ce2accc538ae1196623ec63f802d18922c945998895174e0cac62e867505210cae3598004858311cc030806300ca0752148c90700d601fc61981d720f62bac4be8ae11b52004c659802d18922ccc4128291191a17c449f832b17ca0fbc75886a70ea21d6c8f081bd10fa0b04234432b86561a9ca32432b920e01ac0eb95eb002636bc1eb930e85830c244644291920e01ac03f81d720f62b846d4849a83af0b04148807f196623ec63f81d7191a1ab41458ba7005a31240218b3310120cacd95844532865dc42f38af70a9238bc26f84fd27da31ba195c07f186632cc47d8c7f03ae32341458ba7052200b46248043327a2ccc404806b2e2e2c942398c012a6e334c22388b72cfe31bc2f384fd0a910b06148807f186632cc47d8c7f03ae3234356952117ca0a2c5d3802d18922ccc1608c010d2a334a160c04310126cacb738ffd2cfe0e3c2f3988109ee1522148c1d7191a0a2c1488ba6851732cc47d8c7f0d5a01fc6198f250de20a2a148c07f186632cc47d8c7f03ae32343569521005a312403597170cea19a462e8c6f0b9a68345b7428b996623ec63f86ad1fa601fc619802d164a11cc59988950776072c79288dd0dde2ba457581d5153225f40318733058247320ebcb33005a31244048cb311f631fc03f8c33104a17c449f8fe5065647848778c5d0d66075c33d8ba70d2a3ca20ebccb3166600b46248809127e17c47f291e1104a230c43d967f065643bc62e88fb18fe17fc43190a900fe30cc843806b2e2e1d640de81d703b606b40d5805f174e0a441dd8f290a9615045708ae715d200e414584df14c22acc4de8123072660943d24fd3996623ec63f807f18660fcc35c890f15ee374446e908722521efc599802d1892241c035807f186632cc47d83f318fe1ae44878af71ba241ec4048afb15320e8c1dd8c01174e6cac7e98c8d03921cb437590eb226e03fc9429942a25301fc6198cb311f60fcc63f86b92f3141ee0099b2c9fa700b4624807f18662ccc1d183af18022f947b3c0432dce17c433d907b0a96128472ec0c3310204fa685c4f937a9233638196ae886b1c1ca9641c58b86224a016ccb3086a1454035802d195e6cdc03f8c33210e5c5c2398b3311f631fc6858c8d127e397463788d909d22b9c56f97cf14a22acc71598c91c4235543478f6f1d762334431992101321be449981d5368610641f981c507764dfa72ecd0b191a10d428a806b005a32bcd9b807f18665c5c72e811307762384be78ae11b521c14599893f11f631fc03f88fd18365dc41a186a70d66300462e86591b2e18bc3aa81072b2539766858c8d086a1454035802d195e6cdc03f8c33174e679c600976d11fa2b8460d83433825342e47d8c7f0a2a01ac0168caf366e01fc35688d90d2b2b846d494e0886b1454035802d195e6cdc03f8c33210e5c5c23985b1086a23645708ae715d236a455989bd153232cc47d8c7f0bfe317432c865f191a2e9c3568fa51ece1bbc1dd81cb121e1bac37883f331360754347c7a105de1e722d8d65518dd10d65998d0b0d4e10d465988fb18fe17fc3568c5d191a5af43174435886a6dfc62e44359a16242435388d30a2a01ac0168caf366e01fc6198473166610d446d8ae115be286ce608c1b196623ec63f86b90d1e1ab434a8697191a0f34382893f0832107420f864f0ea2)))) (q (q (q (ReplayFast.packedGroup 6 0x4c54ad688eb0552204413596070e161ee2154c25f2a7e0bdc14a8231044e017c2638104854b142c65940318cc600c447541e79fce32e2018c9470cc66f143a580470a16079c39e863132ee18ac69795a5002200c421a82a91022714c28387ab2cfe0a94038844139250aa6bdc98ff04be096cbac4031b2ee1b54acd8663378a34bc00895a5128e142c94c80472b5e01e403b8453054a20445d784d9080208c400a9a0104e60a5418482a911220cd4018882285533024b9f8cbf18760e84ade42a5ab4a251c28585070f5601c41529c9283cf1eec4a3866325321d2c28584a92512128402e86d50b1a4c54b9180711c9a1c0c383864d09b2693c3fa87ab03ce0c1c48082a92e7e08346b7877f155627b42859c6a860f114418389049c9b198cde292991a5e669c992474b8cc639344748e3b21525194b6580d10e961cdc36a95c925124b72854c66311d2251c998850b2152282cdb68087239a605c07f838f2a164fccd7a51cd8a1663928e5c10318fd42a628598e5215144e665f8ca1195665c4643875d0d662a92854ce3b0f76198c47489470e3a142cd0090a910225c8c63290cb18120d0c65f8ca118a232ac64388273859432e72c9a04a153680433188e9128e38ec998871d0a161fd48088fe7997e30ec6508c0929e22f3a726ce4d0a1643b2726cfe71c9a4cc438e850b21521fd45f691392396302419d8cbf187632846288cab07de0e5c4138cef26da2bdc0558fbb19fe432caa451cb8cc610d48d187032cf144e62858cbf1c9a142c7f3933121521fd45f686630f765f9c89c8c09086a468c3819a46a273680438e833d187632846288cab0df60e5c413875d15ee4db47dd8cff01561de4865c4a9271d42a67f38e4d1022404438e850b21525fec65f8c3b19422fb49918bcea153142c72697810e3a30ec6508bed210f70ec5e74e4d9c9a3f9e33188ea9c9b198c5058087209a251c4aa8e4d01fe142c3f38fe69c9b39343284fe7b1ca605a6c8c6b91315332e382864f3512571249dc86733b51cee02f95a50ea21634315470b860a5e7237dc8272921142e28593c68b9b0774b3f450b91e223e43378c5d12761bec385850b087a478421f967f110a42a421d8fe711f24af4b9f85cd0cf236cc74286630cde46a433e873b01560dbc1b883d72cb2586c1069a710bc21ee43ab84df0d4e432c4898af7210e3eec7179a951daa2ff239dc8f919623f9c337866323521bec47c8679127642a46d988fb18fe45f45378af714e2345c5358e2b0e16142c21e843f2cfe221421d92bd2e7e173474286b3210e244c1eb836d041a69c4d4a87b937162ff2285c6fb21524af433c893b1b663f9c47c88fd0cc619bc8d4867d11f6142ce4c953115de0e44055823f186631fcb9f8e853402332c6318c3d1736317c5dd803b0e762794e4b4ccba2fa29bc57b8cb123826802285c93b0cc619bc33e86790e16106447e86fb11f24af46d98fe71b22137c2858ccb2eb6113c6f388870f7136465a88c332e7e680486583df195a1cec5e38a2f2271332e38580770df624ec8548db30cfa19bc665892f0f7269c41b6837103166352665c92f1995142e619975b353e01dc285892f0f5d142eb9f8e853402137c28590cb002a32b41368d9136f942a637d88f90e1619e433e866f0cc624ec854843b08961134b3f888509366b54a519836a1533f9c37d88f90cc619bc8d486790cfa24ec6d99087381e60dc1d2839b1761421e47c867d174d3f9e37d893b29451bee33199a311e21c2c843844b089a59fc8f0893b11f210ec47e84190cc619bc8d486790cfa23ec39086fb1fce17a443d96710f761fe4b8b90a918ba2e9c624802d2e2e326425b87791552360c52996e92e0e4f9ccd650a998c6313c5d68c9f38623804d4897472ebe1d5a7f3da01235223ec62e8cb11fce36a461991c118fd3f9e5178a7918660f7c6568fe7174a2f141db91389fcf42a447388112a32517406d971b0c851bee2cd9a01235240b4b8b9a3d2e7e472c53c86fb196230ccc928fe7194a3aec6254fe798ba524457b8fbb34723f9c3bc51cbae7e6804658873b9b5262fa37dc8fb149a29e45578c3319620f7c37d8c4718b65c1c39d46fb989246a4904971709d2190c0d18c990f823174c93868f0d2a1bea843d0872d9147063598dbca10f669484388fd34021c2c20c86630cde46a433c867d127623e41a18b6f174e2a040728a1507060e948168bc6a10f198c47e9a010cde46a433c867d210e311464b8bfd174613a41a18ed5229f472c53c50878cc623f4d00866f235219e433e88fb31e2453c3ae90871aea47048e68bf517f2301c25b9bbaa39b198c337867d0cf223f4d00914f210e46a41a191cb91f2704a8e0d92d17e5421e8d48a79210d453ec789a01235223ec6238c5b17fe5c1c25b8343331244a647c9716a10f23e45b7507b980223cc603470b91fa173447c866f0cf219f449d88fb34024384483870b20f6421c8548be3188e316c5d2970735f20ec439d902d178942a66248c7f18ba2af4359902d0f49421e62e8c7f17ca4d5c5d3507b8e164384d0088f90cde19f449d88fb1b662af2822d98517220e945e84fd397622efc5dd9357171d37be6208bd7187a4d5c5cc4b33aaca5ff255ecc7f18ba2e9c5f28bc707624d5a385cabd21c2173447c866f0cf224ec47d870b14f235d46518c7f1892) (ReplayFast.packedGroup 6 0x139c62e85ff066e31bc8c892d900762af47dc840f18020d0c72c8a9515ee3cbca2686f11325396652789c70f2e148a273ccb30a1632345e38c4929ea2e9c54484e68deb397c6568c4919621eecb9f971710225c8c13a8e5908b232cc5aa8b251706326463f850b191a4034a6b950f154a3efc62e84b50dea139a72cd7172e7e31246588efd243e32cc64c8c7f18662e9c2858c8d201a40fca6b8aa515ee31742548e2f21f24fbc72c8c6ea43f32c4624973f1dfa5c5c6558c9718fa30c45d2850b191a524c81f86ad21f22bec5528a9909524d1c6368e59a71e5b2c0558be534fe300472c80ff229a21240624efd9966142c6468c99201a31fce468c329cbf397c656447d8a163ee421d893d0cce24cc5b2838f00f611f272fc7ff2e7e1fcc658971710161eec6598c9919462f1c47d850b18fe3234a878af715fa3eec4be877b1d3608345f2921f1cbe3ee46ca86730cfe522272fc37101560db41eb880b178e30cc18b8ad5174e53fc62e8efd1cbe31ba90fc7f31946202c5e387ff193223ec63f950f15ee283c600921f32aa121290fcb83164a2d547dc88fd0ce6199c33f9a0118ba31bc5d38343337d4826c708ae6a3a31f9ce2650a98fce1e22801cc870cd62ebc65c865d0cce19ac3318ff1215231448e684a90bae3194cb89923096612dc5b586eb20062a5457b873332f6243c48581bd07ae20943c7878911c65cba801cbcf0fc200ec32e8c650bae19ac53789e7149e4c149ca852317da02ac26f951906de0dc410686572936041461d84a7081e101cd414b6b9e5e2a545498a6f149e36a451e890f12160b1c1eb801f0d3a1a640b6848f16d62ddc8014b6b8bae4c149ca80ab06de2dac5d8805700761f8452f85230b4a154a8e6cc650bfe18645388a51175e2f3c90f8cb8a21765ec62850d7b7ce186a854c66319293fc632e86631fe25d92847d67b210f581cb3f4ff18cc6197447f95469fcf1da446b90990f7e005c6554a0788b223647798cd3297a1f446558c09140e32e2391c3f50e464bb27abdb0728f93b46b3d967f3272097cc7f4e4d8fee3a8a6f6c0ff086a45349a187032cfd370621d81e538da702c2414d8b88125cbc1b64d6f8a2a2b8a679c371046e37041b74cc59142229c15f82e512d12cee3769a148deb175c57c8afb1f0a2a6445088a7057e0b944b48319244627dc37a9bec8c0f1f7446c8ae11b52183c7ac94fd1b3a209c41686070d726852303c33d11b22b7c7158ae714a22b8450d8a01161e2dcc4c3898b13de269c4eb8cc5167e2cec30381172f9d331619e88d915c228041b1836707660884b9181f918561814be74b3f817a000ccec4b3b867a2cfc58783b5259e0d844b281f92e463a64615411789c2124c96881170a412aae37b86f9132d27b626887ff0ce6152c2a385b5391d22462a9869890c3519498a91d1198a3964062473d841a47d236fc2ff2ae2231a2e5c8631136435c3dc440d8db610342e546d79bb238f46ab45cb8db608dc229837288b7132c3c744538db608dc36f88570c521e3a228cd8b06d11006376910b27890e1e4158cf286fb1ab4c2d43358dde1aac2e5872a85ef0234a9a4219b8022fb20dfcbd5037e2f445d89a4b05ee2f6c5f68b9117aa08645eb803b11f6142cd6e8bdd17be2f9c0e583170fc20cd432e8bd90d52671454a8a9d1372279c4be81231e3a0df4aff4335b5ba2f9c2858bdf11f62f746cd88e917c224d45f588270d5a25ea17bcbd117aa2e4410c8bd717da23ec2859add17ba2f7c5f386050dda072c2eb8f5684331fcc57688eb11ce2f64333867917b62f7c8678bed346224d45f541bf97222f445ea81bf17b25c8c5ee9a8f04320bdc5eb8e9717b668741c342f785ee11445ef42f797222f545d88be3037e2f6410c972317ba1aa42518be70ff20bdc4734219837e5c8cd478bdd17b22ec45e88be304922e445ea9a4b17c208645eb845b096e2f6c19a866317be1aa430c8bed14d629d447e8cf512fa63c4aa68ff084332f8c5c88bd117aa692c5d8840117b6199c10c4401837e5c8cd478bdd17b22f445c8840108a3142c5f6440197aa0e1ec088bde837f2ec45e88be317222f54d2581bf070e19cc10ccbe10f8609245838b3b11d623a44028be7062e2fb447d850b126a2f745ef8beb2a1e37b44138af915fa0864c878ed0870f2f445d88bd5349606fc5f18b9117ae116c5ed865d066b23ac474881105ef24e45f641bf97c609245c88b6b160e2cec56c8bd70f9e00ec22d8bdb0cba008c6d18f9d0ff2036c5f383171e3a278c4f48cf52ade28cc1c38385037e10841a3834512310a8e5e387c9062e3124e218ef510ca219c416882f34e908f6151882280631d2c3318031209a08f439b86d50dae34bc96e92ad250e18c211ec0310e96198ca259315047a128426b805b2a125f247ce9379006241344a3850b12aa0cd211ec74b00624c54a258051209a251c4aa86630a16559c32983070e061c1c02d8059031659fcad6886109ae005411e82f711d50cd65f682f9997e30ec650908719710bde055804705ee693412f829517da2ebcd00972b05f2208cb9f8cbf365230ea17bd20b01566b5440892133086220cd4e83d519625cfc17b9a00860f533ca84908e85ef54145f640318cc600c447442a9ab5a659426b86308063198cde2874b008e00c4ab386530e061c1c39b873d2cfe)) (q (ReplayFast.packedGroup 6 0x32fc210895518762fb45e783ab3402287c63280b71e0e5bd250fc4a9179e051c628803b0842255444a8cb303ce328447987e1099671643f397231956605ce48945d18ee705406d84e9248a190a1e7cc0918ee0f3c46788d329ed108695b904d028e34dc65981e7194223cc8d484211876287ca519820943f528c33ccbaf179e46a463b8c5118ca32fc655972309d2321c3598eb717da5464a83945d041a036ca4d8e350c8510868d48c77028e31446328d37175e2f3c65981e7194223cc65f842111ce1f9c655972309d2321c35985cb17da5464cbc945d2b2e036cbe4864306de699453c45cb8d660ec49ab8ec3340229ac6f88e2b1f9910868d4814718a234dc5d781e719422f3c3f083cf294632aa1e7cc771812039427482491daa4c2454088d1142a3caa166cc65197e5c8c64386b318a231dc65584e9181246a45e787e117162cd45b18c3b059a0f3c2108a0d0af335d46d4924929a11086468839f04923d9468884230842265c55588651f950f3eacf8f23155d0b366048bcf18760e7c44a8c65197e5c8c64386b3195646a463b8b8b166a2d8c5f6916934fe3ac4416882f01722bdc4c58a0f1eca287a0f3ccb31c8a051c62888270ed232ccc7281e718ca0b3463b94f305f31accb7a42cd912a051c3a58663028e65c4d00889518a22f3c3f08baf00764cdc61d83172922597c1db88eb15ee218c40889e7149e48720f3d8e53402051c44a8c51179e1f8441389070ed232cc33783cf095201449fe8c3b05f2079c1ef965f17da23ac8f388631022083423d8f4d06da034cba38415059a514441143cfb2ee19bcc729a01028e22546288bcf0fc2209c483876919664ff461d82f903ce5244b2f8bed11d623a457b8af910c620444f38f8508f671a4dfe8baf0c5608341db803b2b4a1b541b694510b96566c1668822854331944819b6f29e5051e3908bcf17162cd45b1851515ca32acd0e8ca10cf2251c4aa8951197e30ec65c8cb312020c5c41387c30eba68041ef94912cbe40a457b8af915e221947dd8f851432372c8ff8779114e08442bc85d914c629944f7899313120a8420f8147079d19e633c88e895cb19e45724acf9202680250fda29181124ae65c8ef7192916c63ff8da281c7038c06f8ce6854b25242048481091206b4a0a81e885473b9c56741ef854a0a8c0f78c6e854732cc1518a1f0b6224ac95d88fb191a4a64576954725a2688c6008f1b0dda2cdc5cf52d1943e24ac6da8c328c7f1cac2e495bb3532137cb3d91030c7d24ae49582a319663664619492b978e24ac2d8923b143d24ae4958cb311f64a648068c8d18022e9c59bc8fb166e31fa495d29908b2241c151892b12be239a495d299195a116448385b1143e0a8c431923b008a4b44222844b089a59fcaf984ff285e5cfc57688e7322e5b044958af936ea171a968ca1f0b62218c15187af0f62559473a84fb04d24af6019838ea5770c8480a5299b39632c293fd4bb247d49de9a38c489f8330fc63a8c531f8231aa2d8c1ef18de32cc4788cb1191a31244318cad143e32cc47d82a30b6231fc37686ad268e2a54717946a8b6307bc2d84a37987e2e7451b8c289dcf0edc01d87e10396175c4de8a53153204948b98fa701563b9a795cc7732c2302255ecabd340107be1518f2b31e2287c0f78d9b0cc60a8c71d8863240a011ca518da3195a257c47d88b511fa49dc6428c9318722eb46319c23189e17fc54a9c9d14de2f34e13932d2f0549de50f82a310c607bca518d9b0cc6257c47e8da311f622d471d9205195a5dc486bcafb12df2a646198c49191a3e9c5d341ef854623ac50f82a310c619ac331923d1b46239c0f79997196624d4b9f88b51cbe707a0f7ca1f0546239c43187af0c9648f4e2297430cd6198c3d88da329ba32cc47888fd12de02a40559bf303de23ec47888fd124a22d4b9f838f0376397cb2e826121ae4ea272fcd7514de2a4c57b890b3845287e6598a1f1946730465682a31966142c646927729f623ec71d88eb1cbe68fa93bccad174e32cc47d850b201a49dc646927f18663e9c624933318fe0a8c7fb96112ece2bf4399872d12fa226c3768ad518de409c5e35281ac26317293fccb30546366293bccb3054636646568cb30a16323447d8c7f152636a4a878c99153a25f45d3900d054630cc93b8be512162264e608ff715aa572c5e35277a01a3ac2911cc5f0d52652290fc60518dd46463f08313105e3bd229ccaa31aea14e43be4fbf97ca0f64c0c4a5d8d522972509cbdd17222f449ba8a131a290a8e65988f10545397e62e8c7f1cb30cdc63742a3ae760a8c3f3973f1cbe39646588c99195a31246598c7f0a163ee48068c8d12162bdc57d8a6f15323f8c9a38c5d0cba31ba77ed37517e5396615282a30fce5cfc3fa8e5f0f7632b46588c9918922f1c63f8c33191a71eca8746f598561ab461c44e78cee574ce2342a39cbe32c46568c490dea200465988fb0a16139c6468ca30bae021c5aa8b2517062f1c63f8c33201a128c5d382a317ca396462e85ff066e31bcb56866b18020e7c12482db14e235d45378f8515262bdcdde935d2ece0b1cc5042a3978e0c5c75883ef07562be457e8f8512fa11a40e481c30545396633b9b97388d139e37a8e5f195a32c4651880118921eec433886519662d545928b83178e31fc28588fd127a32348069a010bae) (ReplayFast.packedGroup 6 0x8b4269878534025c9c17ccf5917d90b360e583b702450aa610584df0cba2f3c5d78147192a142415498f11f6e0b843f68c3b17da3e3c0e586510dd632fc64a9c49072a09ac9c495691e910aa6628803b192a32e465987e111fe321c4798cbf05f2366c65041c789be19745e78c51175e00ec0a38c9528962d240e382a9197232cc47f8c8711e632fc3f086e705f2165c8548ca08553197431880ab28961a9c5e78c51175e00ec0a38c9531e226741708cbf18766b545f681cb024a58fc75841c78cba18c4055944b0d4e082c5e78c51175e00ec0a38c951b46008c0e3881131e2267465f8c3b03960edc57a8124838f19746288bcf19561f3c6d1944b0d4e2d2431884df0076051c64a8b8b166a2d8c3fc84532c5232e46599723197e017c2eb83fd190e15c4291878f14a2293c1178a97159265e4a2e8f2f0e66464432686f10dde071c4c4975105ba3392105c65d175e31445e78c09074a082c16684df084232ac12482a9169212bc3fc9a5a895f2f3c65587cf0076051c64a8cb91966175c1fe85230f1e29541068e048553108416682a921d23f72210c20b082319746cd42a98416134c26582cd09be2f3c32e82a928b61a9c254865d18a22ebc01d8cb919661f8448088f30a42680465f8a4d1b523d646798bec859b082c32e8147192a31445d78bcf25ba194c37581b72b5a3f7431886a709520b3465c87e10bae3842166c65d0ca64b740db95ad0c62134ccb282a9af4223aa105c65d04160aa496e8653036e56b4bb742a984162f3c7488ca1175e30241d2865d18a200ec0a38c9509be0aa4166944b0c621b7436880ab197e321c17c8cb9133a30ec0e58f51024a2fb44dd82e131c10be62eb8fb12a1d0b3626f865d192a31445d784a90b2614847ee8a5514a202ac87489bf152e048409280db0396194461d86eb1f6e473a154ccb311fe23ccab4420b84ca082c35392872895099632e92dd0ca606dc154420b979e3a445d78c09074a1974628803b028e325426f820b1972175c2918a4b14aa294469e89bf152e383428384d70c6202ac09080db2b661942105c20b0cba45646d192890045082ec788cbf179e2ebc60483a5028e26740f3c2e119566394ce7414783ce32e40a3866f12a223a20a3c1e7197225444748c6503ce32e4c788cbf12a2051c6288721179e198c33e8c7723522ebc1058cab2e461f3c1e78c870d6609945f688e70ff2541c6509971041a1d747e74265b1e232fc35984e90f9e00ec5c58b630b963b0c61d8a6b1aea29cc69e9c8b11a21a3a105cbcf028e314433e8baf0076198c8d48c7718ca079c65c98f1197e2e2c59a8b630fda0b845f69ab1016e0ec4d4382cd227a29d453784a9137e282457b97b72a4603946048d5304d230ecd6083ef23720994245820d23aa45c436288251225079e0a38c51179e32cc0f38ca111e632fc21089551876082c331866f0cfa238c8d48c65175e15e46a58a71059a287c3c484a905f21862166cc7717da6a1c6df84a92279082e2108955187632cc0f38ca111e632fc0a38c51179e1f841668015108a2fb41058411104a0ff442187e709aa44f49d688631f15104665989010416211416680151966079c650814708221f9c854878b0bf25d8c26a8ad3040a208c7509a873516220cde64411908a040444a8cb311e668041058c65197e10844aa8c3b17da0fbc5e783ab059a07c40a38b8b166a2d8c6559723190e648c359939738662a6c92b8dfb15ee1d2c20e841f016202e410b8a6f1c5e31dc6a784ae8417225465981e7194223cc65f842112aa30ec4228bed07de2f3c1d582cd062e10441fe820b041a08144808101302e3e346f0441199421f9c444420b99662404166842112aa079c650889519661e2c3f388f3302e21142088101340232fc61d8bed07de2f3c1d5814718a21f8410596452b4a18bc0679993175e2814500803b13d228bc78e92e322412116166842112aa30ec44a8cb303ce3284479814718a22f3c3f08a1f045e1e2c3f3963306da02ac1eb818b108a03444809645175e605c153803b076e71c411f8f1d13d627a44de8a3335421064907838e908b005492d89012e8d0b3665981e71942211450f8a8f11fe0b32547d9872c8a08dc67986798f1e132c03842cd990e225465981e7194223cc4228bcf0842255461d8317197e051c62887e118ca648c35988eb0fce0b345d7803b076e2404d0098172382541c5478af68af330ec33c9820859b32ac2108955112a32cc4798cbf028e31443a582cd18ee13a4a2e80db0c8615e453c4a1f8842255461d8cb303ce32844798cbf028e31445e7882507fa4c4c47f87e736da661c6438baf18ca1acc6a59470908b2f3c210895518760c5c65981e7194223cc65f814718a21f845f683ef143e20941fe9313108a1f9cb399ac1227e40642508edc943f32cc0f38ca111e610845e7895518760c5c5f683ab143e2cdc4808cbf12aa30ec5f683ef02025c8c6438b9f1d6271f492b4b9f8d4e1acc63284cb018a18ba59bc895028e079c6508cb311e632fc210895518762fb41f78bcf07560c5c62887e121521e3c106890134020404c0b8d191bc2279420c98af04f5287e65981e7194223cc65f842112aa30ec5f68bcf0756051c6288baf143e1e3c1069bef13ca34645674a1f975e32cc4808a1e95cb319448180b7292e321a50fccb311e6))) (q (q (ReplayFast.packedGroup 6 0x3284748871919561d741e7828b149634f4778823f07220e34e4d84390583042ccb9428b85d62fb45e78c51028e03cc03f82ed0ba63a445d7871919560f3c64a845321460ddc650875d18ee13a401d8ee50a46148465c85c9095263c44a98fb51aa632fc14582c12cf610e4835887108d672ec1b7805f0c4a156c2cc4453994232ac3ae8c5118ee31948d4997108a614e453c471985c232cc6288cb9194231dc47985cb197d174e5d78c51192a174c3f38d9b19661c6434145d398ee32ac9658cb919662a24b7a42ed85d62fb403f8baf028e325462880f318ee2f3c61d81cb21da32fc2e9884500161f9c65c8cb305da1c66cc397e08ba7051c8768cbf05d62fb403f8baf01e62f3c6508e910e3222241708cb9104e174a444c14701e643b465f807f175e30ec64a81cb18a231dc422ccab0e973c64789473d98a231dc65584e91a7a38ac7788e3d0c851c6665f8c7718a2325463291a9145a1c5c5359c3f1c560b8422942eb99660d3417546dd86620174ded45d398a232545e78c3b0546445a2e5c8270af323fcdf844d5a352319463b8c51192a32e465990ed197e1c5ce1f85cb08431354632407f81e631440a38c9500fe319421085791972174c26a457992a615e22e9d1a918ca31dc6288c95197232cc8768cbf0e2e70fc2e5c7e71c9e2a4c79788ff216515e663b8c51192a63c49658cbf145a29ac715910708a732acb918d26884330ec03f8c65022603cc6288147192a108465c845309ab49a46554453828e044c03f8c3b084232cc5e78e45192a314465c85d70fc230ec63289070d7a257ca518ca132e2209c82c9ab8884303cc6288147192a63c465f871703ce1fb41708bed07de3d6c5f680f318a2051c5378cff2e2a12a489e9a8683cf63c465f889518ca31dc5c58b3516c632acb918c8727de0cac53c407f810e051ca7d81e709ce1084c7887f9197e720c03f4421828e079cc8690f883cf43e4a7d867701e631dc628814712a6360465c8cbf03ce1f9c65088272e466fc20f3d0f912a653ec4088cb30cee051c4809731027f034467940f3828e021c079813f18ca3abcc729730827f03cc0a390ed03ce04fc79d8e3b0ff2257a09fc14701e643b40f38cbf0c1e19ac6288087192a2f3c5c58b3516c63cec71d8d9b12a61eec6559723197232cc643992307fa10846708c091202680409f834314d613544d0413f8c1e32fc38b866b2e46648c2298f3b12a632cc30c92490952572409f95bf0f1e077cc88805f0abe426a26ac7650ec629ac5388a6f1a7a28e47c28af721764644a06935d21fe12be75485531b61114e117963306da49241eb8de4884332cc175c1473905079e5e78e911942183c0a390ed0e2e32fc62881e719565c8c3ae8c8732464c7c7f18bed14de2bdc48783d71c01079e5e78e910c1e051c876871732e232cc6508cbf18a203cc5c58b3516c6404460488ff190e648c7f19c3f14e229bc1708d1715ee2fb49b392e107324c9a0e3c619020323fcc9140f3a1da071c07981470202302419d8c65175e02dc5e783a50e2e32fcc72812183ce6802079c10101e6071c6328147179e2fb43b99923024231449658953220e32847488cab374e1d74d0083fb1c0104860e38bed0ee6648c64380f3020230240a3871718ca32546288baf19664734e1f84a92a322404d0083430242474485488432626586ce2d412199662f3c65c87e118120e9401d8147192a32ac17582490f1e12bc10684df04fe376c4f580db153256cc32b4101838e051c38b8cbf01e6319464a8c51175e2f3c09084a932e212dc25992cb197232cc0808bed0ee65464643992320062dac4758d9b12021bacc3f950732f251743279a85020a52dc281909b2cfe59ecb0d838d05ea11fa080ccbf175e0d341d880b71202680408081e787ca495a090c1c7028e1c5c65f80f318ca2f3c6288baf0076079c4db812108422fb2090c3b1016e048431080db14de37c457b8f593401108607981c7028e1c5c6328c9518a22f3c3b98c873246473430c92cb12a6441c5388ca11956541c68b873c83cf35d46d48621015602dca688bec81e7071c6328147192a31445d78637179e2e2c59a8b6318761084c788cbf0e2e079c1bb845319423a44cb8822d01e5114e0a398f10e2e2f3c1db8c9503963194628803b0ff208b44db82cd024a036c05b8bed05c266cca2e41e7838e051c5e7842131e232fc5d78c3b076e32546328c0903ce6652210cbaf1876314465c8cb311e60bb618b87e1192a32fc38b84a312f632ac4138ca10fce7272079c3b7039600ec4db89e5145e293454991b9059a0494b7b852122e61cb404780f30b56174c4d789b3131226349f482ed291d08b6c788cbf18ca35d46d493cb1b7a2fb4d008903190e082e9cb94d32729071e5e78c51175e00ec0a38c950cba082c0e3865325ba036c375822d1876072c16689b9152a63c4dfb872c8553325470b8cb8845b4b74375865d0ca6041c0a38c9518a223a47da89491b4632e46598cbf0bae08b4b3a8d9b1e02484c6508105307a209cab48b8c845b051c64a8c511972175c3dd8cb30dd62f3c40883fd045a24043958a95149e45ccb9184a90e361c643c7807b0b7a3fea0e3c65d179e31445d7803b028e325426f81c709520aa46558f9d0f9e036c2908a4d14aa36a44df82cd187623a47da89491b4632cc65f88111202) (ReplayFast.packedGroup 6 0x217463287dd17162cd45b187890f1e0834c468bcf0076427429185ab132921766508b350c1e419c3c4878f007662345e742ef9942047c65c82ef37ee32fc65e8ec5014f236446e8cd10f761f7c6558bcf1aee029cbab446191b2359c453445d8f126a0442e42efb7ee32fc08f8cbd19723f14154c4a91ba20aa4268929f18a10aa66e88a6f18ca5c5494f862111b223746688c5101561f7c6558bcf2f163544bab411f997a32e461d90ed023e314415482ef19421174268871710762bdc6e888dd11b2334466983b90f7632ac6049689179d117665f8cbd192a1174570828b9b520a2a22ec8dd19a20ebc1dc962485df43b41548cbf187632f45038ae11b52524464a903f14ed0aa608f90ed197232cc65f8827105e20b44128c51187632f415488ff0e2e31946508cbf18762e2c59a8c87324654845f682ef0f761f7c97b8bce85df2364bcc8f7f15c20f7c1f98d75147a261c4c59395138229049b2848f09790aa665f8827194220bc4168825197a32545c58b3516c613447be99ef1bfe1e3c6558bcf0f765c8c1068cd107720c5c643956915ce2ba46d78f8513d22a641f9827b3142091c97a85d1214e1bc476c411fa1da30ec65e8cb9192a14543ee88d915c22ba46d48a99023e32841548825196611745f682ef2e461e3c643956908de12a479c910b07ae25ec8598baf18ca590cb6642ef992a1f7446c8ae713d23e1461d820d046a2f3c1dc83172f2a09ec17788ff197e20bc4168c950fba23645748a9917162cd45b18c872ad23ce4c5086f10dde513a22eccbd11b22b846d48cbf07de5c8c23742a9997a32548768cb90fba23645708da9051632fa08fcc95197a43b465c87dd11b22b846d48cbf0a2a1da461d85d715ce3e14413892b25f23bd41878315136e65c425a84a915d22a644de8b8b166a2d8c677890d1f3e2fb422e817b08c21a9c4c382a930b218ccdf696cb0156068c08f8bae936f209c3ee88d915ce29445708da9154614743bc95490efe16b43b0886b19de087c4ed8ac4931b247ca2280d310ad25ee3549b9891c71bc489248898ec221161a489a08c7f35d4c8390588ba725c44c589c512d6123c9b2454f8e5617448f7869888df55a4c06446bac0e650217cc2f91845114e16a818b00bd10a63af814f21fe46c42a78ce4854b0a942048d8b06da6a1403b963a87fb2ea461a8c031dd631c21e7c5eb028f133c2a540f3aaf6551203fccb311e603cc03f87ff19660f3c3c5820d028e2b645e78cbf0e2e0ff45f691c7175e0ec46fd8ace87fb32cc47f814700fe03cc56c8c650ffe0f3c3c484c5099e1e2c11b805f045e6fcc65f87170952648c30c8a6f15ee53421e7c14700fe03cc1e78cb315b21ffc64a882507fa210447f923b197e1c5cc91804525b66fe457b8afb18ee42cc5378e2f15325c54c7a84a911ce18fc4af43cf80fe03cc56c814700fe03cc1e78c3b31e2325438b9723238e2ebc74b822d839642cc1168e62879f1ffc6a942ed91fe55a20e0c1c12a1d03ce659814701e6720a0ebcd21190d03ce650807f028e2f3c5c58b3516c603cc3f9923b175e0bb463b81d72c0a354c65f8aed1972209c63287170faa242c57b8af914de3e147829715015602d40578aef03e2537498d87b110c6494a176d23b05830b8479b41d780fe03cc3f9814705c2643447340f381e630ec6508cab0eba01fc0a38c9503ae43b465f9461361a31948d497231f9219fc79190b3175e2a4c78b41d781e601fc0a3866721da6c32079c2c101e5069e2c7854281e7069c5e78147192a01fc65080f30cce3604b0a81d7008a32e46558773197e209c3ae87c3192a321cab4950f359e555457b84a932462ac43158b490f421b9c26f858f16bd069e5e78147192a01fc65080f30cce3604b0a81d7175e32e465f882719661164655875d0f86145416081a7155e36a40ea98f685d75c8c7e442c180fe03cc3338d81197e585465c88e9195632840a38c95179e08fc1248c090ee6401c643836d2a1e08340e0dad315ed069e31b8ca10eba2f3c3e187a1298616b443388ff197e1d7464a8b8b166a2d8c64395692a1e6b3c57b8afb091a3eec2788dcb148e29241088967145225cc1a5809d01320d1c21481c10de2069a0ebd6151972199c6c08cbf104e18dc655875d0f86145459a8b6337d65b7cb9182c118ca648c7e492db1a7a2684d678af70f42530c2588fbb0b5a372c278820d0422291c70d896706966802079cca1195601fc0a38c95179e31dc0799a03197232cc4798cbf058238ac0eb823f049230243b9839129da321a0ebc147192a01fc6508cab0eba03ccd018cb311e632fc65c88270582075c4698a391a7a31dc5e787c317162d8c3d094c309de13b44338773190e42ccab4950f37ba1a74d678af70aea02747dd8553153e722452f41d783ae2682160c82715e20a2e81f8f1281e701fc0a38ca1179e32ac3e1875d175e03cc60483a504920a2c3398dd71b0232e46598cbf11fe31dc64a8c8721666b2ca87428b98ee039464a8cab18ca46a4b918fc9261242cca7c8d7514c265a4ccd83fb340103ce63b8147192a328403f80f3071a0e3c06d8773190e4f1453c8da905165374a98428b990e32543398dd71b0232e4a878cbe81e710e40799597058103ce1c8945d29ba0814339836d08de23a203fc147179e3144079807f175e0bac5f682ed0ba6)) (q (ReplayFast.packedGroup 6 0x15849e9453b9422020c50083e50a7608347e888f90c4724fc6578623076a07945d34623869a32bc1d9839d01ee300421d8dc48a77284449f8623087e10f4b3f91e11a8617a443d832d08e2230c3ab87592b4a1fec3c7853b2ec612842e34623942224fc4838743326a21bc499887b14561e3c3c5893f03ba5cd447d88b3116269143ab87590c465d7a3a1ca11127e4784bd283270e86121a547c43b326a24cc43d985295131ff499c4a858d2e454c0fa97ae94230f946d48a11121d29d647d9662943f28041f2833d075e3b2ca1698828107020c50f8da929fa29ce47c802c86370b14b36862c8107020cb918a1f1b520f944838ca100fe53f423788271972201c18d4083ae4636a41f28083190e29569cb8c6481075c8c6d489070a16020a50fd723143d292ed579c48947f487c5304a1f947e36a41f28907143e321c23793970cde319250fcda907ca287a508c8fb142128fe4758da907ca200403f9723143f243c2858a1191f24032502cd11049228424f5c34d208a2ecc1cd8b8e8b2301a40a94083916a3d62035c06b171236a41f2972316f635945c5850b16f901ae50083e5067a020c055804f0096018c032804d00c21644d398367042a2ce45808a1b1b5253f4487806b0ede298447f8b7b0d2e454c042c9f11515020e500804f0096018c032804d00c21644d39992916d227ac5bb8083010a36a41f2833d140a2dec6b28b7d143e0e741d783b516da2dcc5b381e50ce245548398b7916ea18143eb8a610eba2e045c19ba9170e209c2304a1f87ca36a45028b7b1aca2df4500804f0096018c032804d00c21644d3989eb16ee0cf469f8a3f14c2181450f8b78947f1dbca7e4a298fe2517a502c5911b5253f447f806a8b2328142c84a1fa5264c52503c82529f928166d494fd13d62ddc41291fd0d4e1ab45be8a07075e28145b94a0793d62ddc5008d3f1a32083425484d10f161eec46d8ae714a24aca502c3b3073a0ed45b48b6d16ce28144a18b8a940b079494596ef23c22e2a4edca5113b527ae6d48f590d661642316c76f2541019e268866d0c6100ae1d883e5067a0d8c0558d3f041a49649678b0b1d9e09d41a6923323ae27345a18b4f13d600ac46f8f150f7634cc5a0402b9696019c015802f07622b9c5748a51137a048c4ed8b4109a20744336862c93d71c840108d6511f62d1a4edc7e30a4112462489198937f16042bf891293770c9c4ab81e51eaa121ca249684936f319465f86b317162cd45b18035112a001242ec05d00b21ba2249c4930d3248fc2ba849d0b4a12f451f84f28b5716ac03f8cbf195632f45e787cd0d4e21741eb8dae90bb5694c918c650b5632ac353885d18ee0dbc353818d0186017c2c98589136e619462849b780fe32f45e78f1115c235d4924485d80fe32f45e787cd2a36390a2d5c07f195632f45e787cd0b560f5c42e8f6d08dd21765e7807f197a0ecc5f683a718120ef45d789b718ee0ee461d85ab2c3616242c986d510ba31924dbd50b276244da42ec07f197a30245d78cab179e1f34a2e80db3102129c26f93608ba321cc65945ab979e01fc65e83b317da0ef45d78cab0f9a1a9c98799230b56520492445ab979e01fc65e83b306de2fb22b3c6a71e95153e46c8ae11aea34247bf99ed26351236c868db286af3e5c61d42f9b4da01fa090c8fb197e240c09042ef80fe2f3c1d98cbc855330241d38bce85170d5c7d941cd8ba21bbc39541c78cea2a120d3cfaf1ab206dc08440359972029c01a8ae1192a32fc65c88270515029e65e8cb919420bbc4128cb3039a029c7be8cab283e2094b9195691efa32ac268878f33de32fc57b81a70cb649845a486e700ba24ac1178100834f55a46438cbf197a325459a8c77216670547d68cd1150e1a7454a882f105a2b7c71588b70ec61d948e9854e8203196cb6592610c622d24022807100be13e40d340a7839a328465f82ef196632e4417882d104a047c65e8c9517162cd45b18c650e2e029c54a8ac915ee071c1548ae115ce35d455982f902021fa4b918cab190e648c23793950de218640bb898b1312290449d848c820331944128789095204047bf42f98f761f7c5e792f712550aa646c88dd19a21eec3ef8cab179e572c17c940b2ead029e6e882a9014d071e64a8cb9197a0bbc63287170b5635d465f8cb3039a20bc416882517162cd4395872d113a225c0de88d915ce3e14559885d17da159c5d79a27131629040e3848d8a2a3284254926f373e124c246879d1955159e6d48d75023e0bbc65f8cb3039a1c5c650882512b200342b384a90f1e5c8cb97897b87ae11ba2b3cc652e2a18643108669324602ac09e85672c66644242ecda9069a24aa2d5ca9315c21cac44e88d885db36a4a5741cd997a32546288cb9253e2b9c52885d70fba047c4ac82ef197e32cc17684a90a4a14745748a9915662b8451e8a01194220bc416882508b22e2c59a8b6310ba242479c87330b5606640b98987131625c4754899313ae273c0e6803b179e23fc643897b0f161fac655824d09c608848a989650aa65444350814f07f125ee6d482351257240417c485d996632e465e8c51253e2b846d488ff08dd0bb665f882f105a20941768c95197a314494f8ae915322b9c52889e915c236a42eb87dd194232fc22c8b8b166a3ce439981bd0332243c1eb8173131625c452089cf039a) (ReplayFast.packedGroup 6 0x4e409e867b010d07e60f280ad1ea904760238324815b17a483f88cb210251249fb409594020cf41f28367003600ac0358da929fa243c2c18179012a1da49238029010632f4500833d07ca36a44878a1b240602b4d3b860f023a3f440148907069a0ecc76580f703f22e9c47f971883f310640fc9ca5187507e635e8c94815b280419e83e506ce286c6d494fd057a0f4404881452406067420c8095121e05e4412811d01563f44483834d015a0ecc765839d076a03dc05e89a31382054c3468d6503f22fec5f89ca52f8507e60fc8b9b184e729445a41f98ffa0f043c587890452132c054988100662e845d38b9710e6255ca1240ad8052020c65e409594020cf41f283671b52243c0bc801b1fa200a404180ad0c2602540fc8323017907e66d483e5121e53f42c1802900d626a44b892e1194102b6500833d07ca0d9c6d4890f02f253f42c1801b1fa2020c0358a6103f20ed40568b5d193a4cbcc5d41f9867a28041f28367005232846d483e5121e05e4a7e8583003601ac50d833d25c24b7c4b8898f138a26a44fa8b3f15161acc0fc411d8e3a00ae014808300d6286c5008da907ca0cf4a7e890f1b3a160c08e860f05d21ae40158fd106ce006c4b8898f135227d459f8323876a32f2015c2e9143636a41f280830052367448794fd0b0601ac35c801d131e27d4015814f0d2e27644b889a9023a183c4138a01067a0d34530862d04ea32f40108b6305de32843ef91d706c62c6424c849101562cfc573806714a2486c62842e9823a183c6d483e50052243ca7e85831b3a01ac500834d0a760ba400e832304ea0ecc010905d0e421b22191c53b05d236a4a7e882707ca243c6ce8a1b064514ee04189d0823b020c08e80291979047608e80290a763192191c32302de5ebc01581f5270e27c2191c01d1b5253f441383e5121e160c6ce806b14360cf44b8898f063627144ec89f514c20884015809f064514ee174801d1b5253f441383e5121e160c6ce806b1436280419e94af281a263c4e089ef13b200ac0fc836307660884001832383ea5fc20fccda9295e0f9448794fd14360cf430980b114c2054c0ce81f885d336a41f28029121e53f42c18d9d00d6286c500833d069a3f441b383b3076a006c0bc80f712e2263c4c589c5135227d459f8613016229840fc841916c65d5c80a93b9195507e6c3c8e190b22080208ecda907ca00a452a41179b520f9448786b929fa160c0358a1b067a2a144ed40299b520f9447d890f005223e48e5402fa3d661e2014ca01067a36a447d8a110a76045c19186071ab60f94487905d00d653f42c18d3f058a015c55d898b0e42183c364802916b230d450f8834805336a41f2853b022e243c50088fb14220c8c303905d00d60cf46ad94fd0b0634fc162898f13ea286c014802b87ca0cf41e697af05d247aa014cda90a76045ca7e8a0111f6284419186071a7e0b141f2890f20ba286c19e8d5b0b0601ac4b889a9131e27d41b1860f167e209c39086c913b2015c521869714c218b40fc802f21fe12fc014802a805f0f945008da911f6284429d81170646181ca7e8d3f058a243c82e8a1b067a356c2c1806b12e226a44c789f506c6183c59f92cf005e276431687df11ba2bac4be8ae714a227a4413898913be02ac3b1849124362184adc8317224211a420e811d04ad21866178067184900be6d4853b022e53f450088fb14220c8c3038d3f058a0f94487905d0b0601ac19e8d5b131e2764316802f0932475a303c3e5121e1a9ca7e8825120e0d341d790b7076a30d4b138b97104e19c4617886133de30a43038c2493b70c6c5304117822e0c8e041977c822f23e450889db23c228041f2833d1b5214ec1918363015634fc6ad894311f601ac50d8cad18fe2d54ba494fd121e36742c186a720ba472c515898b00ce4b3c54293151892298463787dd11ba07e45738adf12d62944715811693b728041f2833d1b52284429d832306c602ac69f8d5b11f601ac50d82dd11f232b463f8b552e9253f44878d9d272e160c82e91cb12e2263c4c58067135227d45428c4923d62cfc53083d103f20c6c46e90ff00762b9c24c849113b52b3e4138c588647250c1a683b3076a03dc4878acf23c210f4191848703ca5312567c3b5128623ec47c8a2b8d4e472c9458ba68e47063c2dc87568a7736a4a7e88250a761c8a45dc2af23c11c8e041977d2cde22ec6d483e5121e53f42c1889500d6280419e83af14c2356c82e8723285a491a45dcda907ca243c3538a11127e23ec50d8907067a22ecb138c2b0c0a1a5c61483cd0e0a19646cb841922b61d54d4d85e9035664aa45dcda907ca243ca7e858314221c8447d808300d6286c500833d11766dac1d78ecb1ab60d8c82e82c50c261b244c58b43150922ee6d483e5121e1a9c508893f0c1e22ec38286591b2e1d540d59595262922ee508872111f6020c45d8da907ca243ca7e858300d6286c500833d075e3b2c6ad905d058a1b244c58605168a2a123a1c93f0e861964455915a9177320c3028c7290df1d746354743927e1c14d4d86591b2e51048ad864f0c5606d42f488bb353e17ea311c6652a8511c649f893337b2350c2f4832d08e256943ab453b942223ec041806b143628046d483e5067a14ec47c8caf005a31fc5aa8b251932188cc9489131a7e2f1c35b86b9043a262c5429c130fe2)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x264c2a981490de21a7a040c02f197200a464a807f04ea3194b918c871f92648c0a98cab141632843de80d9021e360462899711876175c7f18ead0fa6020206cc02f1972054c655802900fe03645058ca10f7a5c8c6329027227103660a98cab00fe036464a80292e463f246438c65005e32e45b18b8b18ee42cc09088ef084231440878cbf12be00345f68ad719421d743de950f03822a9457b990936f1054e03f802926f1036606c8bae824300bc65c8c9500fe200440587f5194231449398caa81b33254632802f197200a403f937911d6373450597230f7665c4c918fc9227218646c08d751526442a04ad16f00fd01a6068930f28ca5c8c3189b912a7100be03f880711d600a664a807f0052183c33b8e8b175e025461d80d917da01a4c7882e3197e00bc604406980d201fc6598095298e36ca06cc09500fe01a4170848c812b01fc03487f5005219cc32e809517da5a3438c4095812a0c24034807f0fea4f0465f802905f232e43398c510cee011c5d7860f1d16197464a834d02423284d5680d9104e3bd411f82631592302450780e506760e6c1c24121812a01a401482f9196601fc65c87f5278219cc628860f1d16197409090a90f16132c142911e824320942bc409580d200a4659807f0fea4f0465f86730cee011c5d7860f1d163a8c14e829b181208fc072809517da0cec1cd8385141a0004dd9409580d200a4339865d00fe08d438c406980fe01a4d368029196623cc65f8cb900fe19cc628860f1d1602545f69a1b0b96328204ac029196623cc65f8cab0ce6314465c87c7192a175c3078e8b09d201fc04a8ca110021c943c484a90a3a2404526809f8002308a04ac029196623cc65f867318a232e430785cb1d1501a68768029192a183c745867318a219dc5d78c3b039632ac3a58cbe8053325403f80690cce19fc0878baf0e2e00a461d9723045901ae170895f1b6500a6034867f0cce00a465082f900fe043c65f8baf192a32e463b8c652e46075a014c07f00d2043c65f8029371a2fb2034c06b012a19ac0344095a1da011c03f806b18ca32fc38b8095100200a481699cd17d9025665f8c51192a01fc6509a6d333e32e2035cc6500fe30ec04a8bed00d62a4c6d490ed197e1c5c6de890f18460f5c4818d6d190e648cdf240959876025457b90ed197e1c5c758409598a201fc67f8029228901ae628806b17da314464a8095022619ac63b9723190e3f249a3871d05c2079a04acc51175e011cb91807f17da319464a8c8732463f24cbd98f1100e0b846559a1719423f8c3e0875d14de380457b897a80d72fb46328c9500fe18ec6559723190e648c7e498f100d60f5c2378af714de3f8c68d8e69194101ae03f8bed348235b46504067992a321cab49346805f66c44fd40298052241c4008c650e2e00bc604833b00ce31dc0348c3b07de3ac41cb8af71c0629bccda406985f21352033cc090676241c38b8c65100238ec5d780b70736048464398d3272a0834537878b15ee209441d402f920e1c5c6328029069a20040178e3b175e5c8c05b99230c3629bc57b892b196500be8168c51192a20043418113005e257cb4481e6805f4b2c26a4029920e19cc333867f18ca1c5c63b8baf1e4250da000c083005232f40008a0107ca0cf41778363012a2f3c8ae9929003a00ac0358da929fa4a5448740018052020c65e834d04ea027c01780672fe60002017c09f04ea00a404a801d00d6286c6d483e5067a32546b294fd121e0b142c18971063627145308069005e000c0fa97ee80cf00a40158cb9065e027c0418cbd012a01ac50d833d069a255c03383b52eae2ebce52967b083207e4c3c8e192e4607d415d8c87029e054a033c02902de328450083e5067a0d8c0ce802b197202541068aa31b52020c65e8067008e2a220cec029005632e40b78ca10ffa0f945518da9012a08340418cbd14020cf41b1806718a202ac4ab832f013e09d400e806b143635d40f29ca503f20a5c20c8de730f206d40fa82bb027a0884338866513b231948d494ad131d05be01483e5154636a404a820d010632f40158cb914020cf41b1806718a206740488957065e027c035821d042a1f5c0a9816f175e72940fc8297083259ec11f8cf9181105be19e806b010600a404a802b1972027c10a8a0107ca0d8c0ce8091043a054c5518da9041a32f4033832f022605ba033c0ab065e469c40497df104a54cc4898baf0d4e02dc63280670cda328431a97b109526d34aed8caa833b28041f2833d06c602ac04f8029005632e40418cbd012a01ac50d8da915460f34bd7841903ea0aece528baf259e02dc6329ca303ba054c0ce91a72fbe019c3368825369a32844898cab0d4e57c4aed419d88327294197820d02df011c14e415384ea2d8c00e8aa30f765c8c3fe88090fe2321c6508c511956258c8a48eef19f9045e3369432813f00a40158cb9010632f450d8a011b520f9419e834d121e417c0b7905d192a0f341da97f3083272945d740699b520f944878095143661e470c81f50d2e00be04a8da929fa0b141f2890f0b0601ac00e898f13ea25c44e28a1b067a2a2c04f815300d206740174001867a01ac04a801d1b520f9448794fd0b060c6c53082c5131e27d43908a1b14020d8c30986c9022e1a5c0008a8a822f02546d494fd058a0f944878583003a01ac08b8d90857b) (ReplayFast.packedGroup 6 0x22ee8ee88ba93a34d2caf348bb949a287c4ef8c0713a222ec6044a4d943e19ec4ef8c0713a2071c5268daf07ae4c3c0f2800d14aa2174542958118112a162f88747262d295650f867b03ca1d544a18c08949b287c4ef8c0723ba2fe43598a2b17e9287e4ef8a1f0d4e6374a944a1f93be301c0e389d11b5e0f5c50f49d1801a2ecc3dd87d913a1287e4ef8c07038e4c3c5fa88dd15c235d454494e693bf10240e388f517f239dc98780ab17ea58645fd80638cf6018a0e3c9df074e071c33a8a55143e539a0e3c9df074e071c50f8a8517f1287e4ef83a7143e2fec9878bf50d5217fc5268c030fbe23645708d750c362a2455d4a4da61e2254025873913be0e9c5fa85ff143e2fec3548b09022629345708d750656186c55dcc07015639da544d51b27292a161d391dc949b277c1d38a4c838f277c1d38a1f17f60f5cb0d8409080a301c52a96df01a21334aeb81c72baa18d45fc81bd0d4e47b46b24a5593be0e9c2048c07143e0f5ca94890f15ee3744526c8d9277e1eec4e8c7df17fa24dc60141c793be0e9c2048c07080a0f5c50f8bfb2dbe071caeb8bf701b62fe44e893c4898319ec0f2836d06de08dc11780c32dc6130427c85eb094e16243a94a1f93be0e9c50f8c089457034498784052c69287e4ef83a70cf6018c60381e5001a23ec4a181a918061f7c45d95810eaa17acb0d930f13e122ee4a181e523c210f424183d72c3617acc3197788353250c0f288bb0351287624482d3262d27ee33d81e512ae50ccb7e89bb0906253c8f0977503721c7a4f8c85d262d1f4e0f287550fa6701c38185eb2cfe586cd10494f8be25bf44dd96f280c70794006894f00c6362a4efc00d0db22f3a4edd61b001a10245e6840707ae276c57b89df26262f1a4efcdd111b21eec70349db921e5c8ccd6412b83ca04aa4ecc675205d27466d38a78930b45fc3ac497b8e06714a4b1d9352cfd2556190838c92a33ffc4a3db4d2c7924de69a9a2f2dc524ae4a180611b8123be05b928290c33cec6d09506909310ec89b48358e22619a40ec5f10ff64c0a3e9c70733e11e066b687fd046a101c696474b8cb638fa39ec5c11092136239ccb5511f22d8a392c50b005116e63f485011bd615042dc9bce8e331fbc0b0467d996e2f9c4f59c368cc7314c3548c688c5b303c61093971825184e65497073169181e77e8c3e8b97433c5ef45918f761e246604587b40e16d4465457994be154a26ac4d5180d14ee3c684a11a55147631e927f14f238bc6758da9152a3cbc620950f18891356a928bfc891b3e24b68446f904e3222020c6c5218900660258019130a0102210c5e92cfd102e36a92b0879f250c6654367901217c47f291e12fbe469c197887b2cfe0774d2294490ead0c8e0008d8685f31acc78542ef83ca19ec4019bad008641cccf980fb079e017c0c5818d375659fc2f290ab328d0ba657099e885c7098c9c541af8bde255c157843f23c259fc3ab859730d106763fe8dfc80cb0344a7f82312c69018e205943280c31ce454791e103ca5bb2027c677229a48e40d79ad0809b17fcdf2404b80ca018c030804f009601340ce9a748577130c31542a182c239d213cc93500fd079e41c81e72455090e40c87b0845b23e401441e790da23fc41185872b36458a0ebc1072ce907563dc96750721067647c8b8a82df2b8477941539fce05263e88cb882431f2c46c410f80020ecc7bc40d984f2090c6fa85ad09e102ce9ce872c812b07743a488732e7102060008e6080cf019c35c86b7131d019e487890b07e620c44c7402f80be56946e9402980fe00bc49b8028805f00a403f802f00ce2004876808112a2255471c8cb3012a2fb4d0f881d11d66db4dff409580ce00a403f8801012a66e45d74095805202044aa8c3b21da32fc1f7802f18ca0eb45728c2326ae3c4a040c067205a01fa033c07f00ce1fd40148095010202cc65c4095928e239a040ccbf005e32844138081008e2ebc014807f00ce2254659863b18126d043fa8c5126f2670c3318c3b2c8e31dc1d0823f05422874611408180fe019c014867d26f1019e014808118ee198c04a8cb900ce23a2040c02900fe02cc6558c51005e3194b918c87194232e46598e450d66209cab040679942314465587c1005e5c8c6328029128e44e2017c0290cde23ac014808112aa30ec4a38cbf0ee6019c65c8c5100fe1eec40087f5194200c4655882718ee70540178bed021e2bdc06c8fbb175e372c068820d06e1043e0338cb919661becdd940d980ce00a403f8801006231dc62887731972020465087bb382a1fd4655875d12aa30ec59a8b8b15ee2bc46b4873d1811020695b802880cf00a433793fb00fd00be3ae84e9005201fc13a8b3516c6251c4aa8cbf1876729c67783ef155e2bdc8148df51f763994972877906760d042568eda805301fc0149379010200bc6598cb90052325403f8cab01b231dc0878ca110021c943c0878b0f12314411482330952132c26987c700be3e0c0648a510c5e2a5cb9186db00cd043e65988f3005e32e406c8c77010201fc65f88270ee66fc4b098c5081b332ac65988ff005e32e464a807f0102368c4058c510bae2004650875d20fa32fc41387bb005209d459a8b631716321cab4950f0382671c55281d515e2219c43284b5095a2b1c51c8ef501b21164bc640d9857e331418c89f71d52)) (q (ReplayFast.packedGroup 6 0x150c2d5836e8073083405996df01d65c8c45a81c7001a08bc1038205025204b4af5803909be09147c4986d11f2049a01cd5eb0072236c57081130dc500e67c4843d30da00e2096c6690a02194cc1187b901fa24b438d403991ae19a4af5880f11b604b4c4b8ae115ce11fc01c8aa31b5227a418494df05062f245e68dcb178504a611780b32dbe03acb9188b50cd2071c00681290c9e4d2428084fd11f257acb3f9935024d04a60598669038e003432784df0a020912093ccb12e7e3d2a008c127016619a432982cb01665c8c008827d0cd203f438d812921550b2e09381330165049e0599723002209f40758669038e003446b84df0a0213e427e82cb0926077c02f8651024e6444115837485971c6c32681d9037204f4241847f019a68d44ac427d84fa3e2421e82fd03be017c18f82ca825b19a4329812d312d0bf67c4843d0e2219a4b6f800d090611fc4a0831f0672017c066813d06ea19342a082fd0867670426285c485fb536c11d427d8cd25b7c327934936a6194427e99112cfe6704c9a84db0672152c094c12906dd00460598669001a235c17e81df03b2017c00884330c9e09f427e89628867077c02f8f89063e10f4165c9230901004607588d7002200d213ec27d0a0214acb14880e80230764b9180b3038e00343f787fb065a0044165871b0ee609f2165c66909fa09f421982d7304d00463fd87ef038e02ccb6f87bb11b62b84b9181d903be19a445d800d117211d4457885104fa1c6c2de84330596208cb8b891f0022306a48fc34332462982219c43306e900461ea80110ca521463fd87ef0ee7137c12242fd81d602cc33488d70ee613e427e85350b8a05040a180fd019a59fc02f831f045611fc24482fd087a22e44ac47738f765c8c07580b32dbe19a40e388db15c2193c08986e31f1210f449184828dc7235c4db8c868cab587c02f4493892617160619911027916ae0948652892767041224433824e194a13ec6690caa05ce093836e826719a432740eb91ea102405986692dbe23c4075894d0dc60dbcb7188510bda247c2c9813334125a14a0c81b92a8504ce33481d90266049c2a1865109fa1c6a075c173081202cc334800d11ae39dc1b68133024e09f403d84fd250a69c485585b70b8a150c3c280ea84fb05cc73b812703b202cc47886690e3619420b9c00d016623c42048669038e23dc1b7836d02e609f403b95432c7606e423f427d8cd21c6cda9864f0186137c280822f048b57ac90488da82e701ecbba95a681d71ee440740b3886623c40e388bb0866276447d800d02260d3422c8515092622d446e8ae11aea36a451e89d111fa1dcc2d58419087a10fcb3f80b31826305460886ed13bd02ce39c804b0b36225446e8ae915322b7c7158cf5204214541a190b1070608fcaf095c704fa4d6407582451326298c50f805302e602ca50fc04b0e72264c4d188dd15d22a6490c80bb0e5a3cb45264245848a09445e245ab80961ce422c811311f61dcc1eb8941112a2ba454c8ae1147a36a46ba88b5090612040de81d9064e59fc43d89330dd6277c2d5872d18ae31e458d800493f7030c1b749d191ba2b8451e8da91aea23ec22c997d13f6274447e89de85e70bccd6249d1809623745708da911f622d4810834d08b22ae44e88b1518a6319c6348f2d272e4b6c0bb935d2bcd274646e8ae11b5235d447d88b5069a1164526890f12164d744e849fb80962b846d48d75116a40841e083430ee6287c55c890b1d1e0fa44168a2b149a370c4fd4a4d98aa1bb462b4a2b809628aa50fc04b07821dcc1a18ae915322b7c7158ae11b5222d481085ab12163a3c1f4882d143e28ae58a8c5313f7015c52189fa943f35d43208df3009620b402b90d1148627ec62b477395c236a445a862d121e2ae42d5c04b0e722ba454c8adf1c562b8451e8d75116a40846428bcd18ea2cc463185ab1925124e025873911f62764810800d0a2a079433d894303521dcc46e8a1f15c22b7c1eb961b1b5228f471585eb0c5a5604bbc83430dd61a9c530890f190a2f3463a8b3118c62c7434e8d8f029e124a50fc8fb262e5cbc50e848310ba0bf48f087548ee70fece2744338ee610ca4fdcd750c324cf42488581097910ce21981c70226235c4ec8c8721da26dc6c349df9826303c5b88c148b5748849ac8b1d351910ce45d81c7001a14543b9806315a615c4219895714560d3422c88dd149a0f0465f9ba511ba2b846d48d75121e242c2d589df13a2287a4efcbbd0fbe31c24e8c04b1b8627422d5c04b166a32fc6328c77107627446d7443380c62b4c2f5805d0ee6079445d81c7001a1454e0386d508664c5c46e83fb149910ce0318ad30bd6701c2c485970daa1a9c33d81e52de21d6402e8773038e003421989fb07ae241469a85ab0f76277c41194eb06e202ac6d78ae48b57018c33d800d08f21504436900f002a16aa572cc751c86318a4efc873116606e4243443393be018c56985eb03ca19ec3ac9c070b2e1b5435381c707f6120c219967f0b8a230c3dd836f01562404c2a4ad38cf6586c987877303ca22ec0e3851515a650cc42e96e295a723745268abba8ae2a166438cbf14ab319465c8ca10d663d4a526cae118ee012c6d48b35190e32fc6328cb918461acc9cb935d1b1e3a3c7a9834307d21244d2e4a1f97761f7c62f49df8cf607942f889bb2865) (ReplayFast.packedGroup 6 0x715463849798bae25e477b4c7d98f63b7c5fe4affa1822f423f0c7e1176d1f5663e87d515fd31f65e487c3194931e6283911498cf03447344c55aa022b6402399cd20592e165d28c7d170a2ffa3f0cc250fc230d2620ceeb187d30ae11a93791aee189c1b84c13934e10c25fcc0d10cbe33ca541ca832e4d2f2e2259942973f19649d94b8d81a65d825c5c0d332ba017a3c8c23510061e425c4ce51369a5594b3f4b878ff61e425c1c1c3130d03a607485aa897f15d425f4b8197ae53f46064b7d80f659ec70e4b7b842e0fd480546c982f61b225bcc0e51bb12dde6c48b7096eb5d546574b73abd63d2a5b8c02d12152db665e8ca1155a32aa5b5c941087624ca5b4cc9118e632f437688fb19051a8e351869f123e1abc2184b67997642bc92b8be896c742d45e5996318092d7e21f97e72a792d76c888650903f234456f8cf5074e2aec40f90610a552d6656f8e2b15ce2acc5aad9210c8505b651e8da9116a242c487869d0d3220bc416816d092a16945a7c0570af12d2ed1b8c6c968f0dac14e49c58c5a27121f6c3ed35c52d165ed860517b927e64fc8c5a90df21bc6364b4397b62f5c0338b908503092401d83a514de279c558827f050240e415f8ad2968316ac19c40678f9e019a59fc4c10671019e274824901ca0e9476a9309150223449ad404b8096019a18dc04b06351ce602592468a9f1ce4025854e967b012c869463f80961ce431f45d38e72012c2e944298e72012c2144b3b8e72012ce574aab8e72012c555432b8e72012c19540e38e72012c071493b8e72012c49d499580961ce44ca437b8e72012c1bd4b398e72012c97e4b378e72012c8de40058e72012c0024b1d8e72012c9534b0b8096383a584c7390096640a580c739362d2bd6025873923a9246639c804b12312b96025873927e10386025873901c12b4e39c804b16792aee39c804b1ee92a7e02587391a3d2a1639c804b26352936025873919f528ae39c804b23e5289602597d487131ce40258388943f1ce40259b6093f71ce493c49f1809650324efc04b19d1276e025970893a3012cda149b78e723bb24cbc04b2701264e39c9108931f012c988498b8e7243924b4c04b12d120de025883693131ce49bb49878e72012c92a49738e725b6a4b8c04b0e7264224b6c739009649c21fcc04b07f10c7639c831c92d7012c39c987292cf012c39c8ee292cb012c39c96fa92c71ce402590fe929f1ce4997494d8096357a496c04b2b6d247e39c91529177012ca2648b98e7250ea457c7390096503a42ec04b0e725042428c73925a920ee0258739153d207e39c8f64901f012c77447d3809644423b9c04b260d1db602592d68e831ce48d747378e72455a39ac04b22bd1b2602586c88dc71ce490c464d8e72429a004c739001118b639c896c8b8b1ce44b345bd8e72012c89845b98e7225aa2d5c73912c9161639c804b19c914ae39c804b132d130602587391325124e39c804b12e511d602589708867012c4c740578096015a218c04b13150fee02589888673012c4c3431f8096451a184c7390096289217ecc2d167630a2179d88919461f1c62442cb89d238b2157d0bf12150ab6d759151178509f6411858937b5091643e9a9a838f1fbcb3e41338cf66c3a096d5a50cda6aea094d5a52629042e1c8838d089a042a093cbf917fa2fec5d98eab17e503aeb99838c816720242a04011816619a400880eb0a02718c031c0b3002219a407591bb00c61404cd481292dbe071c0939bc31509049e280813281d75c8c05980110252018c0e3800d01d60fec13e812d0d4e1cdc26089012bd6049a096c01100c602cc09480eb07f609f44a181e52dbe19a40e3800d025a17ac12293a70ea6236c375870315c259fc218847f190e32fcc919ba505e60ab2096c01100c602cc09480eb07f609f44a196df038e2aea094c1e50cd2253ca1940eb8166004403196df038e04a4b0d80eb025a130413e8943150909f603181e50cd25b7c00689f10fa504b633487350e821f4a075c01103ca02cc334800d025a1eecaf5843301d504b60e388bb01665b7c008806303ca351465f81292c36003446d827d025a1bacca3885d0ca909f613e8cbe8253004403180b303ca5b7c33488bb038e00342f58d45197e04a43a986eb048a236c096827db74a36ba122d5eb099e03aa096cae1147a2f3c6438c231956648cdd2869d06860f148fb4129838e02ccb6f801100c607942f58d45197e017446b8669001a1a9c2c980eb1b5e0f5c98b95d90982203ca15824481d719a43dd95eb3382150427c85c4802302cc33496df1176071c006851501d65c8c00883d72c360fec2b881290ed2133c2dc812d0022586c00681c7117602ccb6f80eb2e460fec0948d3501d602cc334800d038e22ecb6f97230022586c1fd8129099e16e44ed87df0f9a3292096c739116a236c6d78ae1190a2cc46318c93184232a4b0c85ff068645245308f7f025a1d9404790e482530f5c09482af11b62b846d4827d0c590abeacc881f2bd236246b2427d86860f5c45a88db1b5e2b846428c63193e36a42ff91190eda23e441d41299cda22d4af588db15c236a4487862d190a318c6548c9f068604a2096c8db15c22b7c6d48cf5121e0e145e68249195104a62ff90c280732504157401186da004402e80b30cd2003401c823b099e27ec27c84a70b0a))) (q (q (ReplayFast.packedGroup 6 0x68f447e9a010cce103c037863706ee23ec6c78ee9009a64d42258eb715e901360378667005268f474188f9005a5c5c47e9a01081e18dc1bb88fb1b1e3ba435e89071eb6166c43d8b6b15ea21841068b71009a2bdc57e8fbb137225f4619877b11c62e8c62289b117852bd6d6a8af49eb72f2cb3f93e1020e09bc32b801509b13d463bd8c449bf700a447d8d8f0bfe3ba435e860f1d8229bc57b92da881f00a43358fb901fe183c79d840f1522337439e914a881f00a479d89390e3a38ec3358fb900de688c47c802912721eec77486bd03de2dc40168af91f0a621a037c02900de4b646d8406f805223e40378029081e67f4619440f8c1e01bc6fd802911f630cc6cc88fd1f72103c55e406f9bf600a447d8d8f1dd21af47a88e971eb6686c494939715f62a6447c8ba703960edc399806f17913d6e3078e9708b237ec01488fb1b1e241c7ad9783393e53127a8cf511dd200a447d8d8f0c1e031ca86838d340210649cf94c49ea300a447e8f509eb700a447d8d8f0c1e24045f29c9f174d3d4622c8ee90d7a00a447d980b1e9b2bdc537860f1e9323e4e0f4dfb9a3e00a257ac60f1fa637bc483969b2fce17fc35e980b15ee2bec57e8a6f13722a644be8f491b6e1864a5688e30dde12ac4d88b911bf63424cf68af49e931af47a491b71e8d3d2619e85ff0d7a183ce5083ef2a82526457b8af11c062e3c5cc80b114de28e410b820f295a2ce430c4f378bfe2bdc5788afb14de28e454c861b0d3a3c5ca14809101753caeccc8bd49e4325e4624416b97ae02dc5cc4151812205ac0a84f11816e0caa786cbd11d622fc2783cda912022dc277ecd6d1aee133cb0d4ef197222f6c5e88e4f14f24e62776c60f2932363a774d66700513b8e47d8028952f17fc6ba8da9147a52b430c890f095605dc21883390b723aa42d3478387ae35b2140c60f127a3ee43418f3b11ce2254474840f29465c8c6c788f90f0629bc6a482808f073cec47388950c1e5c8c48386e11b1e1ffc57b939707ae144a140c89503de5c8c6c787ff0f76328c6008ba718920a045e34513a946239ca8c836f06da2a5c3c2972f046e6fccbe49a85212e017c03c93d70a261e0c2cc4a97a8b20164cfd4199912a1aa41bb8459083606645a88ee3273e3f0c4798a97177257fc51a8a9911e2442a54bc89503de1aa47d38a971f0a7102771c45907822e3c87b8fc329de63aa0ccc41b08b222541a183c10d520ddc2ff804707422c0c5cc82f50bae66845c883d91af202e4c788fc3385649340158ab714de06643778a2f295a3b8a1d0c3a108364e7c76f4e1397be2f9c5c88bd717b22f843548e131fc5214e5cc8b9b1746214c5d08ee78d526642772cceb1f850356918858d01a93b8e4c384629dbf63c47e14edd98c622d47f14edbb93665ca76cc49314d13b562ec805714d13b2e2e083910372379a361c85b1ef50bee17d9b6288fb11f447c843b127a142c3614ec5840a09ba761c505001d0b3601d82cc9d6f3cec1c78da1241a54c26f1c10932ca65ca323c93910ea378c49986471ce53abe47c973e9d573aac5d8965f17a93aae0158ac71c6a71da508cba9191e31c46018be726ea284453c4e91802a1414b6c4e8b909a66f263fc05f2c3606341b74b4198fe323a494c3df090914f611a87f511d64cb43c6853d026d126e4c38468872702c405c8b4082631fd449c961d04c64de495d9adb008e04c424d892907253a06acb97c89cef322c6938c6c9ccb2f046938bbc9c8b39146938c6f11fe23e48594d278dda00a447d8d8e936300ecdd089b11a4d398e47d8d8f0dda668a722d66723891b0ecc58d9920920a441c6838f328a706a2c3c32f0fe2161c3d743798d862abc1bc8df49c7f10fca8149db95c22b7c8a48cf513b538f63e68abb11bd38e6ac788971d7d38d67868ef71771387665e8c5119562ebc5e78c090492355a70dc5032045033e06790889b0b0ecc6c24e1790c637da708c04323f2711a707cc7518d631c463b950f35f926c64d8852a9c0f13fc2f385489b0b1f6410d8d848b1f010c2ef967f04be380402f84cd0a96163c3154e0581f6422a2efc0430bbe017ca9384c31c02096cc408e809c030a64167829a8bbf13342ef854a9bfb20247b3442d8fde21d438c967085e30edc78b8dfd25e210b41f883fb05e221426feda3b121937cecb5954a91df0ec44774de1904e4eaa6edd0032ef5375e49c80289ba768f40144dc1a09625a26dfc93d005104de11a8a0b05ea011c09b83709b63471c3358a0b010e013c5484d9191f207ba17ac23510020a6414e82f528460db26c7d66311ae00a46414d8bb58e3aea6c0c07b00ee03d2129c52b13c2094a5aac8d31a7a38ac5aa4a7f94fe1e2a3a7c7e503cd1d363a6874f2e5d35a697384d300e9359e1d28d109abf46b441187a9275d352ea8486329a7f048c2608171316524569109235122934de9758089294a256a699d1b51f5e35643f788772e3d349e0e583b7059a594c0924d1f9272462a68dcbf3173230fc62199b118493466ac981ad03560e3a67fc1ab08fd12fe247857521b212fa521c057148533f60dc956299f70414a2e4cf980e265e4acb4cf38cee04fa675c8f10051247606886db123a5b4a674c4470981339e38896ae99cb01ec43d9bf499c331146178adb1f424e4a669c22706e1332e038862e998b01ec03b9ac298ff) (ReplayFast.packedGroup 6 0x1bcc57b8af91c5e3e146d9918d11f623e449782f105ef1eec3f38e3485e3363c47287af0cd6137c9f58c6e812323f443a87ed39865d6c17b406f9dd200a447d8d8f0bfe1af430792db37ba2bdc5788afb092a29bc51c8a990c36186434e9429012215d42ce404d8052013449182f0809b00a4026806f11f6363c77488f9294646346d99add03de3a14016871d338e3122178c04d00de00a417888851d032f2c23542f180de01340148ee911fa6804178843b1d02528c8c6863b11f2239cd6e81ef005a1eec38e9b7d05e53a0657a82f09c6b00b471a4af5924a00a2178c02911fa013403790111c8a23ec6c785ff1dd21af4499893d0de611ac1c7838d15ee2bc41348a6f14721864c40869909521414b40406f809a00a40378b211d022bd4178893d12652bd63078029009a01bc28b863b0c6e0ddc47d8d8f1dd23a0447e9a01247a2bd2740c885110e59fcb3596948a2f58247c485171796221417845178c760e3c1c680c72dad0bc65e581938a1205ceb5b865680df01340148ee90d7a183c08a95130c1e00a4026806f022b3ee434187f31b3101be77486bd0c1e391457d8a990e561724026802900de1c7449c87ed1f8e68f4216868280df3ba435e8afb15323914221872b0b921cb40148af7009a175c47d8d8f0bfe29bc30c84a91c5e045491f8b9909be1fcc95d95ba809b0ddc01488fb1b1e17fc77486bd0c1e0134722806f02e61a0c23e82f11272145c7408af715f22bc457d8a6f1c5e28e454c861b0d3a1cb4221871d039a02440c98115230e27445d28ba3104e643a740c51700de0bc40148939009a05cc307868308fa3ba435e88fd3275145e0b9804d005223ec6c7860f1d6e546428b939707ae0dbc6b6945d32f23a0228bc76900de0bc40148939009a05cc307868308fa391447d8d8f1dd22bdc57d8a6f15321c7428b8a569d6f01bc014804d02e6183c341847d11f63ba435e8f4d0c9125fea3486188c9323f4c0542f1805201340b9860f00de1a0c23e8ee90d7a412447387bb0ffe2014178950715ae08343244173805205cc037867f078f23e4624417380de19fc0268e45005223ec6c78ee90d7a183c1e38173152e3a4c4bf9924952f1af4e148f2e8e5300a447d8d8f1dd21af449c939734161c720b9c06f0cfe0134722802911f63ba435e860f120e0f5c0b98939127a1c747978a950e5202ac1b78e1282e70f1c037867f009a391401488fb1b1e17fc77486bd0c1e241c0b9871d1e5e2a545498a6f1c5e2ac43948da91b6e646c96d816d205a0b1c91f99c9152e07f4636417387ae225447e9a0107ca0f7c7498c2f17c210ec6ca817309050f1e0268e45005223ec6c785ff1dd21af43b48fe314d629bc51c8af70d3a23f4d00890f078e44a44d0447d927a412423e4e939a3e1c7252bc5ff0d7a4e5c57b8af115f629bc51c8a990c321a640e69b151e5e027624790e280df0274014804d1f7201bc7748a5715ae384e47e97e695af0f5c47d8d8f12520db41068dfa94af00a47dc8e451dd21af452b8a930e3a3cbc47e9a0107be2b5c6124a579b52544a379c8f92ee1145e1eb8e45005223ec6c785ff1dd21af438e8f2f0a2e4c141f78b97238e309228bc5171e2e3caa28bc5171e0a02ac1b78bd7238e2e4204ec06f120e00a40268fb91c8a23ec6c78ee90d7a183c9cb8af715f62a6438e8f2f013a2b5c3948c251e8e02ac78b81bd2b922e6228bcb9d238e30fa207d23f1b86145caad409d80de00a438e9129005223ec6c7804d1c8a17fc77486bd00de3ee49cb8af114721a744d0809d081e0ddc37985ff0d7a4e5c5788a390d322bec54c8af714de186c30c81cd362a02ac2478371041a37ec79b8a5713451bce9cb8afb15322bdc71786bd17b62f545f08be3230e3484cf090290de62742207c02911f6363c0268e450bfe3ba435e806f272e2bc451c869d0d322bec54c8af71c5e29bc38e8f2f10c2678cd008445081d2186437923f1b86556c8e9849d0a2d103e1c780db0bfe1af49cb8f4715ee2bc457d8fbb14de38bc5588a39153236dc30c8d0933da4f1434c869d039a6c54247886f18da31ac74981930196263a037c28900510136014804d00de0a2649c88e880df00a40268fb9081e01bc47d8d8f1dd21af430782891b9a0bc447595070f7608344308dfb986a30bc0e08c3085e300a447d8d8f1dd20bc461a8c2f18622f545db821b03810bc6d6a802911f6363c2ff8ee90d7a37ec57b8af915f62bf45378f85153225f438e912305e20fbc9e59b1f12ea2e3a178c6bd17222ec45838be103961f2418b882700821ccc17888a29bf740fc4878eb136465d12144c029009a3ee4207806f11f6363c2ff8ee90d7a183c1798dfb0512384c7608df939410a26475802911f6363c2ff8ee90d7a24a49cb8af714de186c055837119a60a241c8838d020a2f2c2258503215937ee026806f102223aa430c9290c9323e47de42f38d7a30d4617999f184901360268029127a24e4333840f00de23ec6c78ee90d7a241c47c802d16e207bc72f8af914ba3e14179404d8cce103c0378029009a19246cc843b10220e3c1c68107051a6794d2184868c9301bc2078667005223e4016804d1bf607bcb8b88fd11f6363c2ff8ee90d7a183c4838e5f2f06297430d8b7111ce02ac57b87bb06e23eecce3820d1ea10136014804d0c9224c41c7404d8052)) (q (ReplayFast.packedGroup 6 0x2f445f18b0732962f84a8788272ab21ef457b8af915e26f747178989321e2d542d293590a5502e62ff86bd01722bdc5788afb14de38bc51c8a991b6e186c9e18d09278a1a6434e8f2f0e5a34c41658195138e678c0a8833f13890b2e91f8d09093a103a05cc6bd1d62543c64b8b1f066e02e20cccbf717b6383c43797ca812305b408a804d00de00a447d8d8f0bfe3ba435e871d033202445fb8c6b17b621bc614833b1342680c5358fe3187d02460cc81150e3a05b4026806f1c8a00a447d8d8f1dd21af4165809105da23e43d242ed8bfe1af45ff8c97067612dccc488f91fb102460488c47340630c2048c93911f6363c2ff82ed11da680c5db8c2f17e22c3c04842ed91f6363c2ff8c4517e62c44612809134da2ee2048c39901210b2e5f18be133f2341c5eb4199822a1c740b68113009a01bc01488fb1b1e17fc77486bd05960bb45f18b0733f206645eb42ed9dd201bc722802911f6363c2ff86bd1d620fbc776904f15ee2bc457d8f4714de38bc51c8a9903864f0c34c869d2ab63facd8a85a510c2176ccf18a6313820542165cbf717b621bcbfb416d82da099ecd1802882db04540378e45005223ec6c785ff1dd21af4307890704ce2c8c16591c7188e3cbc54a8a931c5e05b491f42cb9d2600a2133c1bf1dd204540898e45005223ec6c786bd04ce0b2c00d819884cf3ba43b48113009a00a447d8d8f0bfe1af4133871d33f21fe45f98b111b320cec6128eb106562bdc53c8a9314de1352133c769022600a447d8d8f1dd2099c05c91c7162102e62ff86bd017235d46d48a3d05da18646ce935d0d32123c52184bc817317fc35e8a79152602e430d8a6f15ee3eb46ce990a81731af45498a790172642c1fa8a5684cf0fbc52b41bfb80200a20ccd3ef066e0cac53c4115809a01bc722802911f6363c2ff8ee90d7a04540cc8bd117c62c1c5ed9a3127320394def8a79150235d451e8a150c36186434c80af091e15d40df876933fa2ec403383a50492262c1a28384837f00a447d8d8f1dd21af472285ff022a01340cc8bd117b64e6453c8a3d0d32183c6ba86190aea186c05a80af1b522a8cd189bdf160e01bc5f1890732962f8453099692a1e0d14c0785d334da47fc5d84199822a013401488fb1b1e06644f593570909066601488fb1b1e0454774930514d638ac722860f009a1af45378af71d6260accfe819918fa31aa0ccc02911f6363c08a8ee9260a29ac7158e45009a1af42ff806f2fda1d74744928e822b53140144091867667d43ae935f043629844cf88d51342662427789e514f22abc68b8a0914d612e49ac980933da2172037c09100de00a43078115033201bc30780911c8a013401488fb1dd21af447c8266833300a447c80290fce06fc6cc800b05ee01bc30780911c8a013447d8d8f0bfe3ba435e848d095218645358d751c562a4c0cc448d920e1af43c69abf045e242cad48afb09be2a6428e8442837f06fc014893d294506fe3b482f700de183c0488e45009a00a447d8d8f1dd21af448381bf37be0fbcd6e8a57301d0bde037860f01223914026802911f6363c2ff8ee90d7a1fd417b876933fa1234def8ef1393e3ac45c98b9d15ee2bec19d8a6f1c5e2a6426ac40f138d1236005853c85ef00a447c87f500de183c0488e45009a23ec77486bd1b32099e5b88af715f638bc54c8199b0563c6c2214091812201bc774802904ce23e40cc802d11f6363c48386bd1b6a6b7472f8b7121ae2972133d0f10cce1404327892735bd066604887f5246e024401499fd0fea01bc0239add265a23f402699a1005223ec6c78ee90c1e241cd00969b19025e0caae81992a55024604887e705ed0246014804d00de099c26a893d11fa23e402280910c1e1234473859d110a221c3d38f892cfe10fc32b9489035658ec243459d9f7224f402280910b3a191c7c48713087a1ee4d4293de8c8f24f44998657087e378a2cec5090a0e5d0cdec893289ab21d4323843f087a24c4739965d0212595a246c02d34023ba4307804d005223ec6c7890703de19f47428c01338e2e645eb839b1bdd0bde0148d9904cf241c014804d00de01140489add16a223ec77486bd11f223f4bb890d7190102463f990f10cce140449c9bfa80df48ec048802900de1c7449c88750fda191c6d98d9912666abc6c0953480df013401488fb1b1e17fc77486bd112a23f447c82671c8a13540378d991b665dc417b892115ee14f43d78e2f0b3a137c9f5426791f2225433592d9091a0bc444388e50f627114491826716b901be01488fd11f23ba447d8d8f0bfe1af426a8d992ee201bc6378af7294638bc490904127d5135644a81ef1dd21af43dd87e7005a44b4ad842f7912a1e4c2ff88fb0d7a00b45b882f705e61354dee8afb1e6e169424a8a9913463cbcba9406f8c1e391444a81ef1dd200a447d8d8f0bfe1af4483802d1d0a0bdc7e082f336fa01ba26ac60f0bfe23ec35e890705ee3f0426a84df06761ebc43f802d16e26f74aab8af715f616945378e2f153238cc207409180522494048459d9c8a00a449e8c29187e2f6c1f787288a3b393c53c923e85ef183c483851d1f810bc63fa87e703de2dc480b82f6812301340148ee90d7a46346d980910e3a364417892d911f23664a518e450f7600b479042f19dd200a4026918d1b66024438e8d9111fa23ec6c785ff0d7a) (ReplayFast.packedGroup 6 0xfe38e8b8f12ea2e8a004c09100126f8c0144009805223e40048ee9024e024401f806f009a00a447d8d8f0bfe1af40f78c49225a328c600999f193269440438bc7049202e4619939309460e7c5648ba714de19ac16d40b980de049c01f804d34a2002401492d90501002609380290cce3ee4b378029024e199c7dc8dcd1dd2024402686bd0426243c57e897d0012471c5a888f92919002677486bd005223ec6c785ff0426243c57b8a6f13ce00fc09386671f7200246e6809100de013430d80ab0172325c5fe974117861f241cf824936b20dc205cc6bd0bfe243c57b8a6f04ce2be47c28fbb104e1f540b6872701720dc41068d3917fe0e7c5e240b98d7a243c57c8f850bfe2bdc537826702da209c57e897d0c1e241c23497e9113602e48094267803e006c30f416d904e1f54671816c842724a401441f78aa64d92004c1bf001105b65d98bc501731d7405c409d9c6e2c42004da011dd2049c01f834d005223ec6c785ff0d7a183c004811325b238ec0b687bb1e5e1cac0e685d503ee4b6cdee8af715e23eec5378a391b6e186c30c869d2442123c0a780bb013a268c4d4894f0b5611d4109877a83ef3ba435e872b0baa3cbc01f8029024e4b64335834d00de013447d8d8f104e20bc44f81f7184a2c448e08f372852304a0fbd1c71b9a30bc64b8bfd15a22f0a004cee9024e024401f802911f6363c483860f0dc21af4004893d11f236647dc81ef0f76199c6248a9712f20f5c412802d343e144a004da011dd2024401f834d00de00a447d8d8f0bfe1af40b68f2f0e5607342ea81f715ee2bc45378a390c321a6404e85ff0d7a2bc451c869915ee29bc30c848f244236dc5a785ff0d7a2bc451c869d029e1a6457b8a6f0c32123c2bc87690d7a17fc5788a390d322bdc5378619091e36dc4d580091e6e084c6fd41f79dd217542e49a01024e024401f806f009a00a447d8d8f0d7a183c48391c10c26242c82f993b1d1e2fc45878c25113a225c1fd9a510686199c3ff8965008a2d445db854909be28120b6ca93026f36a437941279dd200a447d8d8f1c8a06fcd0086bd02da04dc0938c2908863d148e04127826e05b4774802911f6363c026806f012239140df871d340217fc09381f731e60b2c69083432ab22e920fbc03f1dd200a447d8d8f0122391438e87691ada0f5c52b412782da3ba4014804d00de06fc0934137826e05b44838ee9005223ec6c7804d00de024472281bf0e3a17fc35e867f238e3734c9d92fb15ee2bec5378e2f153207da09bc16d120e3ba401488fb1b1e0134037803f012239140df871d34020d34133813725f609fc6238c3107be2a5a13fc6bd1e4e684c61242678bfe1af4307890705e661dcd098fc082db099c0148fb902da19fc77488fb1b1e01bc048871d11f2312419b8ca282db00a47dc8d99127a3ba447d8d8f009a01bc04881bf0e3a6804307868320921ffc0b682cb04fe2e946908c9685972ff46908b9284ff0d0caac8ba317862d8463e41f7a78a186c39680db015606f409e41bf91fa00a20b6cbf718da2c54635886f0171024601488fd005202444028d99347a01bc0268ee9024f680447c86bd333a2bdcda74091805224e48c58091009a01bc7228029347a23ec6c78ee91d0607dc1169717005a049c242802d0bfe1af4637834314da67d44d089c909d22a8453589d3147631145dc98a31e0a4794910883a822b3c5c5d34091805223e401488fd340268f4037804d11f6363c2ff8ee90d7a0244b8b802d2abe049a048c02911fa680449c8f3b347a01bc02688fb1b1e3ba49658b5101222e94c09939f186102463fc92cb005270f449c8f3b11fa680431b9a3d112a01bc02688fb1b1e17fc77486bd2c56209408a8091041a1e34254861932b229aa08ac04d16a2680401488fb1b1e3ba435e890717e22ecc5c98bf325de5c2c0e5939f1e8e2bdc57e841f0dde26e44be89b081232d4408a815101222e646f98c2482a32e3cbe98bb6822b65644f140918f9e092413f8e3100762e5c195996c807f06fc08a8029007e67f404892d90c1e23e447d88fd157900fe08a8091009a00a447d8ee90d7a183c483803f387a23f433599a12d360bb49b8403f83ee0454048806f005223ec6c78ee905ee0b2c089866b0e3a282cce4816d007e0e5c1cc8bb6807f18dc35e8649067617fc35e8af715f229bc4f38a03141e271c7c297e50ec61d9401f8c25176e52b48c883930c3500fe19d86bd07de69fc05885c51306054454b8bb9007e3c7a165c2f703ee0454026802911f6363c2ff8ee90d7a183ccd082cb0676371c18d82ed15ed0c6e30785ff0d7a3ac4832890b184a30d45cb9c25104a20b42eb87c7251e35ec538820d06362944908878e85ef045474b809085db00a447d8d8f1dd229bc98294c485973c346fc994c83ef01bc0ccd9a5005105b602696c9005105464d786ef0de2161407892d2822b0454037804d005244a40a888fd1fbd054601488fb1b1e17fc77486bd138e2bdc47e9a0107ca29cc4894115812201bc026802911f6363c2ff8ee90d7a2f445f18b0732962f8405c8be7127223f47f0955d383102e62ff86bd2a1e209c3de81c115ee2be4aaa8aa503ee2ac47c2990f068e12c425c80090b8a313452f85850de2154cdee409180de013401488fb1b1e17fc77486bd120e391408a811302da024444a81990172)))) (q (q (q (ReplayFast.packedGroup 6 0x173e2e78865114121863c784a9280906960d081a5230d2176016949090af0d64a0248558be21984aef484b89824f3c4b5413f8ce204fa33ec03b017d0aee15d867c885b17c449f842c90830aec665419d865e067240dc5f10ff6230a40ccb5911bd1fe64ab85e90bde59fcb0d9935087a0c9cbfa47ed88726d6a3d3c83107f51e96dc381d08f1b3ebc6ac93150e0e56b2394d6f32b151c56b3d847f350a06acc4a446d80ea1b5419b895725621d4438a846d29ca1c9e6dc8cca8e2b01d419784812cf6637cc13440b83ca19c4205961b261d06be0d7961a8db7021c91746d3801a163e33a8e1131b9033e33a80cf0c3e163a1a2c67510120d1230fc1d91c0917561ad890c8b6719c46f64529865e3d52229ca6f138e0d4c7824449b45e698a1ead663190d0e6e0bb83f885ff200cad042b3a4ca187a121c7650b7108e6cd78c7a840f03b41c181a52539063e30e97d10175061e0608138814f24bc053410db34271bccaf80090219055e6318c612a42309a053c7e92b966ba4af987e90f5e00dc6f580a70086055c294993c82af1fa43d79ae92be606d40d6843f006e37ac22480a711e2471cd8e80432aba137c09c80ab0f1a08340a0867b02ae2fa45ed8bd90b9634120abc44911f62d7c2288b66814f1ebc26f88f1087e11248d488fb0832029c28593a3021a2fac63a8bad180e54f4686410db3425574bf3839b2e7a23745708da900024e5c5ee40a7b34271bc05380c980123f0a053d9a12d3622d4aae995f256a0e6ca908afe806f1fa46ff84d1104a5accad086730cea022c6bb9603006e21049898727030e0324a8f80a7083223e40c740a7830e1c9c3f48dff011600dc989810d107221042688d772b4219d433996b92d662094053895902ad061e3f48dff006e20e42689b131036090a0abd6030192547c0c4818f090670d2053c8f9006f022cb0184d10fd2568433996b9363637fc3b481872b9a547c0ab8207019223f401b80a6840f1fa4268808b030e1e3427d85b3050e5a4a0abc08b0fd237fc2689b1b030e5734a8f960302ae08e43f48a4b0832568433a84d1011635dc6ff9b1b030e5734a8f920b015619ccb5c96b3104a6a0c01b86a5120a24bc1909ae92be65b2421f820733a5090e04587e909a21e3427d85b3050e1eca11cc08b0fd237fc2689b1b030e5734a8f96030472055e02d9a33019223d40ab9b1284731fa4ad0867509a2022c6bb8dff3636061cae6951f015609d433996b92d661e3410688250a2a1da402f8037255a15c4763955d014e23ecb64820719762fac63a8bad192630846428ab92b12114430280e523b624541f08018840f081c57b8ac0840f38bc6e882072b1231cc6418c9126ea2eaa103c8dd3711063e3538a210baa6a9c48541878fd237fc045885b021a568433984d11aee212c86696030cea5accd8d8825047250fc0c3818f040e13ec06481552b6a547c054955d0d4e1b4c06d9047036a241443a95912d92598411f9b1d070a283450a8da915d671d42ea420781161fa4268878d1bfe6d9cb4988ab20e9063e4818157362603240ad80a9036a0f520c3db4d2be5055e2dd856c821b062ca24951e81171fa4ad086752d725acc268878d1bfe063c42d88390e4e090c1178207040a043473595e12e52240c0458e9f0e2a055c1ea81870375090e0c787e909a244fc6ff8e9510b508e617f82b2831f08e447887270fd256843398dff0472215c2689b1b0db618cc0698b6310aa1e341068243043223dcaae818e8487114c48b99fa84731fa42688dff0472090c74a97e08b675ae426887e91bfe01f4d8985b333ed090e3f484d10f1a08bcd8d8dff2b9a68cc3199a83362601c211cc7e92b4219d42689b1b0f1a37fc11c913f04865734d198d4a84871fa41218dfe831f02ac65e836513e60962045cf3d0fd26a7c0d6958d060a1ed427d8ad909a21e341068dff104a5ae4ad08819125e19d4447884b219a216c45488ad0e52063c3198453011612246d49a25197e33bc10c418f831e505cd128cbf0432184c19d8f4e8e53670403887ac8e4f1fa4a1084d136361fa43c68dff04c609a411c95a10cea01143d680d300e26e8c02f418580b619640c2471390da231a370c1b7379119f6315862f099a032402f4653865e252c03a46498d5a3ce2323d07701a64c2a2bbc6b70aed187e32687308c275b2460445df895a1de22edcd91338d175665d8c07370a2eb22e9c5032c9906c63f2917110ea06c22d2d5cb311e6dca2ced1e9177d15e62c087388aef2a1c57b857688cb2bac4be8adf19ea108cdc38464832f226449d8463032e11a229ed387086114769358dd88a2717a42f789573182586c6c981ad03c6379c58b449d8cc212720f3c1e710da1b7a26ac3bd22f1127628087ef1dfe6f4c0828652873730145d58c1f18c2320c5f4839b26ad123688d8ca88887316c00488f11951018643c8060874b0cec96942db95c2000416d8c1884671fec268866d0be20d1c2a5823300890e7e3539ab6868f19b4ad291d8868b177cd95967e866f17bc2f4967b36b50c6e19798b685ef11fc45f848285e74b8419c42edacde00a216dc90119450b2e0338c96850354c4c4a427f811e0e0a109d67f0e06577a0b6c18d0eb5049e0ed80fb028102e6b3f85e90e066172048c82d19590026392800880df086c9e8404d97b631ac5de9c3b1851) (ReplayFast.packedGroup 6 0x1c940df9a011f8622d40048c2707be36f457e897d11fe409c79a8805356923fe3928009037e68046138dbd15f62a645ac8b9b0396391439646a396b21ab43928e450a7e312c5cc8c251772240c93a8b168a7f2d6435689450e39145e068867729f61c9427381bf0a7e4c3c1b895c30c6911ee62d90bd34dd0bc60e48b82858343e448e983e82a31a8c355869e80d701ac565890280d73a1462485d7114a5324ba0400b99d6002c5ac8725037e68047e1800900d605446298c291c8a0a8c17083df173a31c451b8a93153a36a44be86fb226631ac6158bbc82a301ac39282c10fea021c0a896ad05e2145c590865d1b42193c492969885e301ac17082c10fea1c940a88fc300122d644ba895f11d236847f88c5f11fe0bc20a8c02900d60b043fa80870fce0b847e1800916b21c940df88fb07aa1ab40a884e70e3a316441393a882a323ec16087f507aa0b840a842c185c23f0c0048b590e4a06fcd008e3b08f60b046d98da312be309c5cd97c734a623ec9cf83d488f738ec170872511ce368c28b895e858338ec170802911f60f540a8d66f02633f0c5ac86ad16a2184c39281bf340232040a894ef1b7901fe7e180090e4a06fcd0097c738dd01ae91d82c11f8600240058aed18a5002e5ac8725037e680431b800b00fe0f54c788fc3116a00241708c2718be0f7c6de8af715f62bf45078a9912fa4d1c61e923b00d66ad409899d680ff23ec47a806b8e4a01ac03f400b9dc608b40df800b054711ec8b3400b87aa2d6446b800b142a18ec1708aed03de0a8c5cb871d171e2e64e0289270d5a4382151c1ef16b22a046178bc319363114151939295032d646938725299128560df8b591a4e184c1ea9a01174e1814d078c3280170f543028b591a4e18dc615800b01162bd430997cd07aa2d646938637037e680446b8a811c5e285454a83fd124e23c47e186ad12052bd63f3876916b2349c46b88e715ea0e3c06d93c514f238bc4938a9511e23f0c3568a7f0e5a072c6194b6795de33e4a2e410b8722042c76d4b61991a2d7e47c892696b31c947744131826236ca548c1bf2e6126e65958c888c7b1c944d58c691916310c5ef8e4509d223ec1ea8605037e680431e8a79137232324d5d9a513562f6c5ce81cb11f61c940df9a0131e23f0ca9d8e4524f526ae47d83d50dda26ac2748a91172263c48278fc2952323ec1ea81cb1e323b7a4d5c6ed037e68045eb8b9931e20f640e5964f1f8525aed6a82ed0c6e066401180830c252046166872535aa36c4548881129f5020e04188fb059a1c9454888f112d5020e0438725009e06fcd0082cd11f223c47e183df17ca020c4d54b4f80520b34df182ed169e2d5636c8028969f021c39296ad03320b3446b8b171732249c5a788f11f86364446b892711f60f5418b93911b4e2b1a5a7c1bf34022c761ef90e0962f0c5c0df9a0111ae2b541ef8abc937300044798fc29363669449342cdb1e23f0c00482cd137226c462d49b9b1e23f0c1db82cd1363197466c43b7801218dc39281bf3402309c62b8bbb2e4630f482a87cf1b7a2bdc57d8afd1372283c5278a9912fa3fcc3098a9117360edc01d95ab2dee26c2166d8f11f8600240438725037e680458b8c2718ae2eecb918c5b187a316482a8dbd15ee26e45018a0f15ba3fcc5ec86132d5a245c5cd80db05992c5e6eb8da0900f23fc1ea402391f22c5c6378c490cba3ee483e88070a1623ec1ea8c33191a3f0c3568fc303de2f1c0118b1d0f8e1c72011c1bf3402106c7e1865d06ee5cfcd28950100462f94b828f9c963b06fcd008f6115f23e1477b871c900f19747e38807178d2c5e47c90e1162e142c6464b1798de2c5c32e8b1d174e53d46194a7f837e68040008a7f17c92c760df9a0111f60f547f983df141a439cb20871d387a00b258bc65d037e68046f98fb918652bfeb9183d495a323f4c724ac1b11a5cba55ecfc311e2249a55cca7927dd2a5e00490e0950f2e146364a7f993233cc5d34a5dae7e22d40048c5f30a256c24b5cfc3116a00244b58c5a94af29fcd438a4b998a09b2521cf5d18d12886549890284cb19744e2863109ae128413249038e561cb42eb9b2484ff240c1ea40bd984e2f641cb8ed307da09fc84680bd2b4603c2211db8708462ada502cc270d5230b24f9cc6b268e31124f5c59731bd27962cb85891045278e7d59a24938b1974bb749ab945e52320f4c1ab03d1262e6d4903f1919262681f890d17be0fbc61649759bb63f0a4b6cfc3001231724b5cc271776317c62b8c3d09462e6a1b4c01b003a0da2498c6a918b924a620d8ecd240e5d72493c0291979248e1d7933e922f0e44a6e945c91ef0feca3d48e5a8fe10c213fc09304fd1c4689b8bcb01fe1c449424771919e1dc4a02418f88622a144d3818e917f13f4b3f48ab81b63be244ed2273215226e0b883629133193459e8730912f098c8428f328e6b1e7c3d1876309e114963df875d15c22a8c69d821b15ce29445008d75096e149401e83b52fb23b3c59d45258f7e1d745708aa31a76085410e8ebf15ce29446ba84b70a4a14842be84e312ce0e4c35f8b3b0c3918fe25b875d0f7e4a7c2eb948b1a462b84573821b043a0854528863f0a4a2c7439a96ce87eb1b8c39942bb8cea0aea1bfc3f5105e0dfa447c86512d921fe89b838f08fe041cd42486f9c3e3e22015c02b1ec5)) (q (ReplayFast.packedGroup 6 0x28c45378f48858300fc5768a9705810b367e188f100d50b0631d806a85130cf45ce8c29016e0f646bc415187b20cf45378a030c3240048938360813b00fc005891117b100fe005803f2c2602740a88bd7005208b65ac800b00d22f9c2eb8bdb0e4a172c5ea88fb07aa2d1429f8d8b1f86072c49a90f917210546034871d005200fc0a894fb0f76540487c809d2c260ddc0058b590e4a06fcd0088fb07aa24d47e18e450d5a68940008f5915262b1c57b89f31f761d748188d63104e2a9461f8ef50b9e12d42eb82f10e5d05460df9a01013a00fcb09806916b200a447d83d502a2239c81687bb045a0a2451b8a931b5233ac7074289867a18141608b99184a2c446228289075a266448a83d933ea1d74414882b161626445308a6d07f616ac55784ef049a1612160c6050bae4fbc6c589d315021d74e0e42898c0a0cf45cc8c25162231141d681cb133224541ec875d383a49f44e38a6d15326c5451884ef093508b67318b5882a32d6439281bf340223ec1ea89351f86391435680011441027601f88d70c7626c2045cb590e4a43e4cff8e77188e175c01481bf340223ec1ea8935009b493c7e1403f807e022c33b94fb21f2689403588fb07aa24d4cd28b591f861ab43928e45001606fcbf39a0100d21c746de8afd12fa0274c668bdb177a013418b83ab08d2495c0de80ab2b9102765ac86ad037e68046de8af114722be47c28af71f761eec302894524421a7434c809d029a053c0a8833d138e1d8c3b285b90b8a24eca0994a9086105465ac86ad00162ec45eb87ff17c26b5c0e08575091e22ba06fc96302a1022ed12800b0e4a06fc116957301162d64005822d1722072c0348be7176200fc5f187c9160e349cd6a81bf340223ec1ea863d168a245456c8be132960a245188a3513ce38bc5588a991a9e111c9f68641242a13b406f898f063e4fa2144c31716b206fcd008b1d15a908b65ac808b1a4e002cd6a803f00d206fcd00833d07b200a447d83d50c7a08b43028ad9160a2f145c78bc91786072c4cc875d383a271c5368915153228c42779215093508b6045800b007e01a40df9a0111f60f5431e860515b20a241168ca51b76326a144cba51b762e8a116cb59037e68041ec9133145e000476f408b807e01a40058b59037e680446b8bdb173a30a45de8c7107b2249c899863d14622b645018add18d500fe01f806b837e6804392800b004100fe034800b16b21c940df9a0111f60f54035923b21e6022cd6a89351f861c74bf38e450d5a2cbc0268af115fa181451c897d24426c7c01f9ad917a900fe0df9a0100d2002c5978afd12fa5f9c5ac803f176244cc5c8403f8e4a002c0df97e700d268045978afd12fa6c7c57d8a9915ee280cd6a8b59067a380c01f8d5b244a087420e8b0080d701ac3f388f90f7623c403481ef037e680400587251f861c74b9f8eaa80d753ec47c88f100d207bc47d83d500162d6439281bf34023f0c38e97e71c8a1ab4619806b12061da45498a9d14fe00044be9133176101a6034810bb5ba00a2034c02900d2582c144865d0cee002c5ac89ab344901a6c788fc30012002c39281bf3402235c5ec9723116a309c6de833d15ee280c493893900d22e6c1d6810b387a4ffc800410bb1e23f0c0048c270e4a002c5ec9723116a06fcd008dbd15ee280c46b892700d223fc49c86671fde0b32034c1bf340263c47e1800114f25c8c00480690cd619fc81090bd2fb501a649c98f11f8600240df9a01387a4ffcc8e8c5880172d6439281bf3402002c085822d31e240ec7e1806900125c8c45a8c5b187a309c6de83d515ee38bc9f78c5334ce0b32116c10b045a0b04c7885168583042c005822d3446471cb0b82f515d908b61168b5900d25c8c1ea893105810bd600490531f850b06034822d12da08b46248029001601a4b9183d502161c741168b590e4a24d42218f3b1cb211ea13cc22d189104560f78fc32e7e0024ce38c3c80d3042c39284e70cee021c1608068821708b45ac8725037e680413c8115021607bc17a972307aa00a4251907d1b463f0c75787bb18661ab4c458f60894708b44888c5c8217374c0854115822a00a217ac10b04f2011c17a4115821608b45ac872511f60f54d1e8c3311e23f0c72286ad34365cfcb208a930229042e13c800b16b233ac7e184a3059a00a447d810b0d462a1c61846a38e4a2d64005822d04f233ac7e184a3059a042c0df9a010c2600a447d83d50d5a23fc7228023382e38a4da88a78821708b46758fc3094600a468f800b04f22d6447d83d50d5a1c9416688ff16ce042c102836d07ae36945498e451dc1128e014800b334a33ac7e188fb07aa002c004822d04f23174475871d19d63f0c5ac86ad04f2002c11687250d46128c5a7896f1469128e6198c3f177a128c5ce46a399d63f0c13c86370d4523ae7e18b5911f60f543568725037e680430980230c6e349c68d8945359109e647587ff1236239c56c972304f2247248dc8eb0ffe584c8248d6d046a5c8c48d891c91d75c8c1ea88eb1223002477248eb801608b4b8b8b590e4a06fc3468acb15da19cc47488eb0f76201401489351f865cfc3568ad712222bdc57e8fbb12fa6c7c3bd8779041a12a41b6974716992bb61168c5c959708b49404a81b5c230ba50acc31184a6644617497587aa214c5d2407f9f8601fc0049a52923b) (ReplayFast.packedGroup 6 0x276034800b009e06fcd00803f0e4a23ec38e8b590c26692c20d83d52aba0f6404e918515b6118c5de8e6517862c1418a830f0c0a23c47e19b210d5a55acb5a92910ec210a204ec1bf340228bc00090e0810b6694041c0690016013c0df9a01007e1c9447d871d07aa01fc307861316b21e4c4788fc32f364becbf38e450d5a0004d1299b1128a28bc0988085238e6bba03fc2cd00d623ec04e83d4809f013c05e810d2e4600fc40098f11c7601fa027c10d009e020c00581bf007e01a4d0083b71f8623cc38e87931f7e30ca05ec0bd005204540df810d009e1e4cb9183d50106002c01f955d0e4a06646139c81140a28520ccc725001606fc01f955d3402043402787932e460f54309808312ea0e845ac40bd837e68040869723007e184c31b800b16b21c947e188b500125f9cdd897c717b2309c57b8afd072e69fc507897d230a02f208ac9351e75013e0cc80690382013c335871d00d6366c0e0808300d23a1447c8114813b002404e8c26822b23ec1ea810d010601a45ac88f10229013e00581c1007e0864d6a810d010606fcaae861300d22d643929a01009e106c1ec972d244a28c450190011e861f9c8e89c20809f002c0e0803f04320434041861300d2309c61a8c25172e2edc0048d731f8630bc47a804f07a90706014810d007e23ec47892cd00fd043617680830c6e00fc30980690e4a04343c9802320fa257c6d0410d833210440864165837e680401f8613072e0f6420d800b2aba01a45ac80010d5a5f4c55b8a0d145e69fc70184730e3a070c56d958303ea2774110816513aa26b492f410d801604345f181c1042f1fd46d141c180162f840348be7007e184cd258bb102a23f0c479800b17c9054601f8613037e680420d800b2fce3782086c10d02a22d520b5c6d9124d05465ac803f0c260e5c0df9a0107b2106c32e860f0106002caae88d720fa3f0c0008a2f22f60fb449388fb07aa1ab46b29a7f15ee2bc400d80ab140628644e2863104ca386426b99ff029e122c4c98c96821b01a438e803f0c2606fcd0083d90836020c0348b5911ae44845188a0315ba33846c88926810704340418da0810b00fc3098b590016692c0df9a010836557403497e70d5a3594a1389e3156e439cd3f8af71b8e023c0e48bc31406605430589928107002c042803f0c26020c086957d344a692c0df9a01083623ec1ea86672aba01a45ac89351f865e6cbf386ad24ae1c742d88a9b01562f145e186310faa1d74b16410d8106043454b8c26821b021404188fb07aa438404ec03f0c2606fcd00841b00d2002c5ac80090d5a317c5ec8a9b177502160df9a01010623ec1ea8637001600fcaae861316b269247e180092fce1ab46b28af715fa280c507897d2c265f1c5ec8c27072e0d8c21180bc8107002c39281bf34020084041880b1b45020e01f81bf2ff61c940059a0100426954b9198f1021900fe488803e809f2d64354806900123f0c47981ef0fce002c0278bd517ae2ec4e4e8b90809f2d6435485ff00166b543078069037e680419e8dc7009e2e5ce128c25176e1f8405b8d7b2f4629c42eb8d79042e1bbc3788f8514a222941f18994809f0cf430783d902a235e456480b702d64e4c5c7403f807e01a40058b590e4a06fcd00804f010602145ec8c2718b60cf41ec90110c7655f45cd9ad52fd62eec61e9851146228cc4f38a03149e3e148c99000810b00fc014808516424b7469785090a0e041c08291a101d50216014804f3349020e034871c809f01a438e80290106013c00587c7013a2f640428c26813b00fc47d83d500d22d6432e907d14163f0c75785da810b2d6402785d7007e1e4c28a80830052021447d8725037e68045cd809d126a3f0c45a800115263e9204ecb59007e1e4c0278515010600a40428b9b0396175c47d902d18b223c45ac87251f8622d4413931c810b03fc3358cdd22961cf4474408380161c940df9a010042013c28a8793007e002c408808305d9013e3c9803f00d2002c5ac8725037e680404e865d05123f0cbf382b3009e584cbc68bd7184a312c5888c4511f60f5419e800119e21d7481481c1104e1ab4ab58aaf158e2bc410a821d189a247c50c85bd0109013e00582890f260acc0df8fc32fce01a401f865d16b21c94b9888fb07aa1ab46b28af715fa2ac44be82c119ce2f2c0279b1f308e1d743de8aa509522d243188307255a137cd84404f807e1c94a7d804f0a6a3d02160c03f001630944088082856701a401f865d00161c940df9a01141636c402289ed12d60082144d07d007d02768df8c64807f01a40058725037e00fc16097232042027438e891118a642f41448c3d238e688ce08428998b65c8c1ea8b590e4a251486d88b4813b00a401f9723013a1c941788289141640b4341893512390a260df9a01007e0b04b9183d52042027419e8725051230c45cb8c27140a30bc3ae928e851300fc392972320420f5404e81bf34020acc5ce8c530cc60eb414442b3837e680404e83d9007e0b04b9183d520420cf40348b591a4e0c7c62f8b1318b62e6c4fc8c5903960eb44cc88d5133e271c3de8a0912fa345c5598a9506c6677406582b2863f00fc04e82c105e206fcd00972307aa408419e8b590e4a00243548fc32a8224d45d2904910a50bc654b8b5900165c8c1ea81bf00d2488cd008725184e2e6c5dd83d92266))) (q (q (ReplayFast.packedGroup 6 0xa600584a327fa235c493893d1b423912011c0230016128c46b8927127a3684cd140238062002428a802300521f3c00584a327fa235c31b8e45124e5c8c1ea860500ce3aec3098a7d29aa23e4559823f1b225c72027c4a30042002c4a48409081a2632011c023005300a400480310e3a002c25193fd11f60f5449e94f51f7223c46d08ba123be3f0c72286ad1289008e251800b0046013c01488fb07aa24f43028da11779013e011800b0042128c03480290062002c25193fd001223ec1ea893d11e218146d08c7118d254ec7078e453415008e08987930016008425193fd001214540278029127a36640118da10c262ef4a6a843b051a428c045406990023152027c0290c6e00c400584a327fa002447d83d5127a23c47e18e45009e1ab4034875d00fe40b44a28bc880ff1ab400584a327fa18dc72280310012251464d4069801213a400584a327fa18dc4788fc31c8a3aec53e8ab314f236643dd88fb07aa28f402786ad0d3207f40df9a010d3a05347d19b351aba1a3c2d48252809f002c25193fd0c6e39146cc87bb001200c45e099fd19121d746c88fa280635c8c01483d50016008417084a300122b344a98fef1aa64b2c4ce93fd0522184c027860500622e8c1658bc2809f002c25180090a2a0084566899d27fa354c4a98fef0522184c1708084806306fcd00800b09460084566899d27fa354c4a98fef0522184c1a182e11c8a4b2c018914f2fd900c600584a3001214540108acd133a4ff46a989531fde0a443098e4505c206fcd0095ed00450086392800b004201a40189a9715210086018802100fd00c6005893d11f600c403488e729461eec47c8d9121c200c401080090a2a241c52e404d84ee0952010c069001600846da802880430084018c10b00d1008638e800b27fa00c4005802117be2f041d88a9129ea2e82010c0090bae33ac010809d037e680446b8fc31c8a249c47d80c907a900c6010809d001206fcd0088d7009e19bc018804d1f86391449388fb07aa02f42eb80c98d5a492c59740bd93722f7a026db93009d00c63378021176200245e08e650bae16740df9a0121f60132010c00b0cba3ee404e80090a2a002c034865d1f6e00c40df9a01042e008204ec00b1b7e528c034cee300d101ae8df892680d3244457688d7124e23c41ea80691f861ab403587211c8a002400588d7124e53d40df9a01021a045404e80bd0bae2514064411580163664d1e8290821b235c493806b00121454309808500d6184c1ea80691f861ab43908e450016235c49394f5001214540df9a010c0a38a453c8e2f1b52000454a9b65268e2d0c5089a6d176103269268bda817b00240df9a0117ce31c40008ab8813b0f5403486ad001206fcd008be318da32940008a93268d01ae014865d00d501a6488800b11ae01a43928c570cba3ee449340698e4a01a464640839b7e002a034c72507aa00240df9a0117be322c63488f30c0a3f0c722800114f23aea004c02900d2002454b8c3c8013002c014893d0012184ccc5800b1b323ee43f9866708f9002605e800b005224f42858069013a202c3f98805019223c4b0b8fc30012391404140c9801600a43338fb8817b00a43ff809d9b32002a045c00b071e07a42434083ae4640840df9a0118a62e6c4fc996880ff3f0c0048c6480d73ee4005406984f219cc027c00b007f3ee40144019878e249a005c1bf3402235c3928b59001600fc309804f00d609d403f8bd518520bf404199a1172e03940348c250032309c812892711f60f5449a93c51f86000453c401981ca222c68780b70d760f841f18019253501a646b8069124d020e014806b00fe01a461288ed2c2624d40648c2680d323ec4788b59009e01fc0348c350bae1c9417e800b17aa06fcd008fc30dea493203fc06b009e00fc30988d7124e020c03f88f11f86002462999ff2c2602160118c6c80ff020c5ac80690016013c0df9a01007e1c9446b892711f61c741ea807f07b2184c20d806b173a462484681cb145e28d4494800115323f0c49a9025187e1a4c51b4083807e184c03f8397037e68041ec808314060da45078b590016235c49388fb07aa106caae8d2720f21814858808501162e941278996811702140df9a01007e184c20d807f072e020c50790b111ae249c47d83d50c0a01a4005804f0e3a01acaae809d138e1e642219613011502765ac8d2714f502160df9a01007e184c20d807f072e020c50790b1047e235c49388fb07aa18145ac8d271c5e01ac3fa8d4c8107235c49381bf16b201fcd0083d911f60f5457b8d6521c101fe035803f0c26002c04199b700fe2f84816950105ea2f62041c03f0c26002c0df9a010836020c5f080290016013c5ed806b037e00fcaae8b5911f6284ca80902d17b224d4064407f807e184c00599b70052002c0348be716b201acd118bd70bae013c5ed88fb00fe0f52041c00b00d22f9c0278bdb007e184c0df9a01083601acaae8b5911ae249c47d83d51426688c5eb85d700ff44ac5ec99ff045a2f8a035c06b00fe013c01f806900162d640df88fb07aa1c740418085013a1da401b87e729466a1c49a913d1f86132cbf386ad14ae2094b208a2f152671cc9a38bdb02ca30a204ec1bf340201a4005803f0e3a184c04e8bd5176e30bc1cc8b2b21c10276034800b007e1c743099a4b013a2f845d8815121c1) (ReplayFast.packedGroup 6 0x249a1aece09072d0b7e663806a853733341764299835a596207bc0f702d5049e37580db217100c6021867b024e00c2114db4d27e900c6131804309dd008685b847b097e0ebc1da8b97004230c40188c350092309494f8adf1c562dfc17e8b7f1852098c6198d9f01b603ecb3a8e490c89012602187f7096900c623d90b7097e0ebc0108c31375230ca010c4bf075e43d425f83af004230943e588d915c2000460588fd2fe500a635283d4804312fc1d783b5172e42dc23d81ed008630a417e80210f765c8c404880307aa30d4617860511b22b8456f8ae9154635d47158a990196190406d80290cea7142014cc2d161e309c502889c804342dc23d84bf075e0ed45cb81ed0092097c12d802101b603ec961988109ee30a40218793185a00a42f3854509ce13144e9981b185d00a661a8cd115be38ac9e29a14804312fc1d790b708f60ed45cb81ed1852010c616802900f2490433a8c27004230d46688c3b11f60f545028e7c804300a425f83af216e11ec1da8b9703da30a40218079248219d461382fd185a179c01882df0d7a0084254854509be48fc7168a7906ba3692010c4bf075e30b416f86bd185217f41da8b971efe0084bf940318bce0ebc1da8b9703da30a4021807905fa08a402192411de623646178031071d08a603c92410cea309c5708adf1aea38ac91f84df0a8a12a47858a05219100a625f83af08f600a41c7847a809312fc1d783b5172e11ec85b839105366cac021829903da1e4c06d80fb2586179c27389d315d201247798c2e8093010c114988109ee0122273c2fd1852461c2738675184d0a6e0218e01053607b417e8c29186a591c9db8cd100f65aac56f80db1c56461c3228c2709be19d4d2c44ef8fee367c25a832528d9139e02188090382152403c84df1ebe490225fcbe511f25fca25ac2631c9a38049db901489472b846d491c0893709fc5e9407f90126cac49f807e891f3dec26886751692216a16fcbeb063e0ebc61c41fb83f60b7a23ec8c711860c9c1a240c1b2220302004c00916e911ee0049b1c88e700245b1445f80122d5a22ac00916d9114e0048b68888b002469b44438012387208fc009023d00d6004803488530024423442380121642208c0093689005e004801688130024daa43f3801266aa1f8c0091cb50fb60048f7287b30024c2c43c78012420a1e0c00919ed0ede0048960875700248c143a180121a021ccc00912b50e5e0048b2c8717002461b437980121a121b4c00918090d8e0048958868b00244ae431f801232ea187c0090d110c1e0048c7285eb002434342f180121a2a176c00917d10b860048baa859b002440a42cb80122032160c00919390ace0048816854b002440942a380123302148c62b0952576a144c2272f81067e21b838e800b46a447d88b507aa22540cf800521bd067e00f8b1f16462c4c58a87bf296100160028c5b217a315c62989f905123162002c005191231a464587bf1de61d74bcc94b12f9e2b845738adf07be0fcc1f884b1097228f45598e2b067235544e08ea90aa6067a002c29121d61bb437781ef18da1efc77997991efe2b8457483f307e212e40028a9911ee3e92148d5211e4a0cac5498ae10e5a1cac46e845f121e2bdc5788f3714de28e44d196e90d323aa4d8a848f1bd1067e34c86a1033e55b2144cef304ee09e657088b72c8109de418964137ba2a4c2b94099a172181404c91d3139228ec34e41cb89da072cc3d426580e2332ce58863084ab093c81c8fd70b5a21a2116cc8b19521ab4c5a42218c5a26ca10bd491207e30520f7c7d7283500fe01f96cc83d332a46039355193d072e347886883871d7c3b08a1e83832024d93419b8eba181474c84e9033506fe2748818833729841bc4199982e2e8c5fe8bc30686359a06ac0d519250596658802d1311055e004974a82a300b483b413193162b8208ac8fb009e23745708da907150436004971281830304054410b90d2124c56240d5a78a31d2064c93f0ead02f61dd8bae813b21d42f1408bb53620d4042c87d2cfd020e382832f08763accc9a88350b9901fe021880911f617c433d91e1024e1d643a8854b0312164c1a286e880d3186430d80b51509013e0048cae807f5b2c2c9930f29fe5b54a2a95c28063002461b87cd176e00c46058445187500c60049a1917aa1eecd95867b185a19d46138c370782115401088f1245230e2014cbcb1875008e33a95a0804300241d78cc3216e008cc7d88fb185a23c461c86f50041008e3dd969f04c630bc3eb8955184900860048cc311f60f541d78c2d216e1f2c61281ed008630a417e8e13001218141d787cb184a241c4878f4715ee06f471793ed278a1e5406d8453028219d40ab400b8012256c06a400991ae2d7c01180831b66020c02780090a2a00fc01881ef2e460f540148e8500163f0cb9f86ad12f232b2005c021094606fc01182a30062002c9fe82a4809f5c8c0df80230016013c3f38d99120900fe251800b27fa3232011c02300fe0f52011c023091a008c0348c97007e31b40188ca50016128c9fe8c8b00121ab4c73950e80d3008c01f8c6d0c0a002c01084a327fa322c0048031194a175c014860f0a2a1da46798069009e2e94ce48bc51f8600ec3569347152a2a4c5278a3d22e6480425f869880ff008c921403f801600fc25140678336208a01fc65d007d)) (q (ReplayFast.packedGroup 6 0x15242e19300908f0774da64819881e59fa0cec9570339205e1938303119120563f293d2902717a437a8756902317c47bb480dac3617bcc2e415982b200a2252c4a52459060e3028f7081835b2c265865f2d9651942c986e72f22060c11780c08b6b6ddc3f291710b5221d43c4822f2d8609b4db385b53556231c293913a90171f9499a8788900356a42df81073129061e0ef81868f53133c262961b38ba2a0a3bbdb4d08fa597235fc24932c11a262658788881b292c88f41018cb6134493095fb16921034080805d0dcd051e2f681468ab31bfc2ac967e8cef0ec417045cd8d7e5b922d2c91f0861148651e8a1b2442052cd85449389da12c493f447f947a2984957834912c5112e4788eae876f02bc31643958d663e5a135c8f9032723c4344412790922dac4a0806110dd048ee0088f911e2049c5908193202a19dc89b892104d6013cb9f802d193e12d400988db35366a8cb308bcd189e2eb4e3c8ae715d200ec52889bd0246036c1ca8657047e137c2e687770a4109ae0c990151642209490283b7353616a43f285b52cc209acd17913b37e90ede9028193076e0e340c99137202a2c84412823f04d659fc0838d950cae1eac3c5820d0b4a013a1dbc193226e2c8403c807b0a12596c3dc87af0cae041406396832c9a25ecb14805f21460eda093c8f111f22094e00844b202a013c23f807900f6221434495f30b6a1ea43dc8cb118de08fc656880511b22b7c7158ae713d22b846d488fd14ea2f1c6248801174e124c1c78127126520064128d5709aa083444f878f09521972249ca75071e036c9e28c8d128604fc24947a980f201ec44295f3104a16d46378a750c0a137c80a880511b22b7c71591030c8516d644285b536cd11fe47c88f108fe1a2234dc93f2ff911fe4129c0108fe221cb3f87a90fd26e7c26284cf0f1608bc34d47a9b802112c23f88872cfe24844129015100223e4027838d1ffa221c80a8825047e1ea43c5820d2c7616949ed8d948b4b20142d288e115ce27a44064805b6ae2f243f18c4a88ff7004412844b202a200447c88f1009e201478092130f721ebc3dd87e911b22b845738da913d20e3cb3f8ffd0f7608fc478882514ea00cc0db81ab2d06129c499878f0ada0834b1d85890b9a202c1b5847f101b20345e48c4b1aae2ea2406cc33178e4cac5d3480b91fa23c453a836f0c660f5cba38d65272e250c62b4805a10e209480a8801100a5d34b4c9abe900b1fa4dcf958d09f6133c3c582690d3708dc34d480190ea16a4db387e52aca09a43c49a2f2cfe1284ba680330a4e3654dfa469b80be6fccada45b58b8216d4b30869a889723e40278bcb089a24bc492844b0876106447e88f111f22094e00868936ee57cc4008cad19623fdc6198bc718925b146e7929e90036d9c3f28ec283272f2c4428b2103251ffe5d093c517391a6edbb87e5345e3392344c02d196117363448bac89e723745708da90927040cbb840e98c0a27544eb84c11556190469880e8868f167c30284f3148e292452c89b501de474c882869a849b13c45238a490b8a0934249423384661734361423384660d1c4278b868feb3db49cb47f3a8f2236234ec6050d391f9e33283ce8fc32b7c3b18e2b1a7a2a7a3eac3b5340200045d647cf8bfe4c649cb47c381fe3374765914a8f7b1fbca1047a1914615f445247998fae4a8a39ec6612de6562cb3f4301aa160c0489b425383c21b343a940038f421a3c129800313a11cbeb7991a28387233c0e142778dda09da003c7c3000d1a9633086a483cf1f940f3461791a2185a392c4e9166d1c7ecf38b9e8e3717fc8be4663910a198a387c0650da51a36346871e8dcf1a34373470d8d1a2412380c68d0e351ba634686e88adf1a342b7456d8d1a15b22b4c68d0ad1059e346816687ab5eec1ea415d82ba0f52368c6d107a905660ac83d48abb15741ea46ff8e1e0f5237ec70107a91bd637f83d48d9f1bf41ea46cd8d9e0f52365c6cd07a91aee36583d48acb15941ea45598e1a0f52207c55907a9005600a85072b51070e46881c284ef1aa4207419b8d8209da06cc7c10335001e00380d88d4b24fca5043ed920e0fb20f4c1e9063d079e41c81e68d470e9c71e433380ee0cca34ec5151ead169e00f8ae48a1f1acc2d343f185460fc2007c00f0a1d023603d808c8d2b1a3476e41f992ae07e2349c7ef12a11a2e3b486948beb527c2fa4689996a0c7a1f5c3af07d51a1e32f8b26853f0a7c1604685b6d201aa341dafb13611a06c9783068cff64fc160467796425a5a339c47b1c1900be336802e8cdf1ff4da344d58fc61352335c3bd1d19199e3df98fc8cc701ec748439380360e4a32ec7e31ac104ce099854081c7371c07146459012390231edc61136118ee030964a826b200c09a462d803e2a12311c01d14490c86b799758814f0c8405346138fde381a305c7f72575178e3fb96888bb72504547436792820d9a030c93f00c1173e32d8d0a880721dc20145cd8cea391a2e5c7e935cd0c863fb832080fb1fa403e45bd8cda5eca09dc671027516c64049b2a8b5321d4ac843979b1a0e5a2cec7070c45164628a9b3682a7054c4934369b00a0da22badc5f072d15ce6ee8a8c802f23e400b453fb59a01aa29adb1105d9145eda48b608a176bcc18f44efb2a2013a273d757124d12feb06804e896b57a418f447ba132) (ReplayFast.packedGroup 6 0x5e9c61c97bf016e169a035d8f112ae24d418f82c105da01ac1708307016e17f44a4816b009e0ec46be886d00321edc84987ef0be259ec26f84fb257e5594461826908ee41ac019815503ba06ec375830b0df925264ab832f125208a249ac93537526ac44a2c86d0fde1edc84992bf2aca59ec27d8269257a11da49ad8f1126a011c49c940318ba0ab401688d9127b2b845518d750f8524e619787f11d4524d65f28c5d31e2178c0a78cb119322f1ccc7802d1e0623446c247758eea1b1c19f83410c59202e7458c7e8bf3202c2fc8f6a85431eecaf582ad369a17c41504775816e1dd2037c06f14022b84963427b842209ea498c9651a211c26af587088f37197c3cd40038df2000a3a0d7173672337a292c5250e82260a497c5ff1dcd24a60ee8439090d10a673f917f085124965bf80471d4523ce4798c888c0f181c5cc41df83be03340a1491981b64b4a482d67b053104465d381111801174e03a84e33992131cb3d90910ba50c061808ec52a1522feb3d846a81fb03fc68180fd268622fa471d7ff17c9235e5cd83b517b1215e05599ba90972fec5218ba08f873264624998f26511e8663686052fd91e6e3e19136829f61d407b40a1868617fc0a780dd015e02823b8c7df17691dae5c88bb127ca2f5a384c8df38262b822eccbd90bfa2f6a2e6c5ff20d912e63b284018b8a03c21d2c6f1370e1cb2078c9af0b0a03c41d243eb905212e4553890686cb0fac1a3c8dd15c235d41d58aa3068e4b7cbe783410c5a215a121d149048629821a3c8d111ba2b845008d75120e248c96f875f049b0e4c1b2876b0ee106564fc8a6082e31bbc46b41198e1247845e5953e80ab35246168c6919162f046478c151a9e0ee418b805502e2065408c89fa839317fc44481cd1aea1864258861b1a92241c7158a3d03de238c1a3875d12e629841a585c50b0a24ec3478919039209321a3cc6d0dda4fb49e2955b08020d1a1dbc5cd076d16be571890311b1087e53185d9043d0886436959081df0884077410b8b5e042a35acd570175180e0618370896712cc18085588c03180c3008ae715662b845518339115e291439b8d3b000d12cea8580ff047e635c32b42fd985a0ee417e93f5178111a68c099ec803b007c00d801d28c62c1a1cbc397160d11466e18b1488831efc5d1441d816e573c526845087b712cc25588450671068e0d1884a875b0ee495c43ab8bfe1ad4cf543a3874630220d2c6610fd206920e7d13708821cba08cd2f50f422444a4385d9083a3b6202ac86711ba2b7c7158d4f0f8a2bac4be8ae713d23e145708d75062e05c40ca84c11396298c1d5805507b6241423482c5039e0a0c99581190f364d821d5c33907562494dde43aba69a3b521c5c38b075a0eac17090cb02d5119e1d790cb216d0c56367864e83af0c540eb88832de5075e18a81d71ba90c56280921306290f7633087bb054606962809bd082e30f74234817102ea390a0cac1a5032a119a488c7a1122124962c085831e1511862809ae5062b5bcc676421f88c2338c18a821e92431d7c1c9491d954635d453098c31a75246e3ae984d09d238e248cc9871616228a48ac6fd2cfd244676a88a4920f17fc8b249058bb2261c45341958df2065494e489b867a0f8c44d45dfb00230622a8d3ef18ed13ae27585511335164620e928c839307243578e4a8a4335647d7850122d6041c7808ec90e020414022968688cb32243eb8c4288c716442ef43afb44a0eecc774287875e68920f5c38f07221134a5f81eb050e04e215ccae115be2bac50d8cf51c5625f42318b35194230246118c77192a054c1a184650796181447a85212f9e0ae40e1490388be182c15144e589ca1bdc82d48ff98762ebc6048c231dd631da47dcb9526ea304247bc72b11eb1bb463b48f3988a31ac9f78c9691e316342fa48ed8f761024ae5880491d732846918caa91d31c9c02f464b871e54fc083967f29ca1c9c03886270c9637220b3c05b19a618cc2638105319e02a4bc2816691cf30ec1dc8bce8e63096ce4a44ef8bae294c54c93470e621a9c0de8633027212a4dc0445391f213ba17ec45305fa0e8caea48e19f7637444e3877b06a2236a46bc6f10b09130e2619b1291ab1fa428095a88f8f5bac327416d80be5b8c1b782f502d9122636585c32c360cb441f809509110a5e14a82971012011a271d5fd00e107663599a56829b63b442d40fd83b203f20a5c7c7029a052c0a783fb086224ec81c85b90ec6138c3ce4669a07224643d141878cca5bcc0c38b5c8bab1de43bf87610586188a14ec043101252e416b829c89cf2a8c6d485d50efd0d7e5518d7506be463a1ffc5ff11b21aa475a42f790b6077c1ff82f681fb03f4334908a8013002427348b586520b64c5b489d91f2013a042c941065e517c83f8084830f1994de9400991f2002209ac043098a061c09a47c98f921f140b5488b869a0ecc07b487d876a2eba14dcae111b20a6c43e863c910b32b40158c1a90fb0ed46688ba88047200c01144498b72299a14cd60734c20e3a064cbcb053217a406443d59c4617c43fd844882bf0f540af870c90df1f94da693f536ce559473a974d0a0a58da429d67f369a484a422c84512e5213e02e80590dd11f6e3ed921a8bf73b143c744d98fca2e2222dc4d90bf6116c3188237299d09165e582448b871b2c366805e8a93))))) (q (q (q (q (ReplayFast.packedGroup 6 0x186430e86bd307634748b5971486b363c4610940b180d0bce10c847b31e2237457088d311a206f465f429d92ae0794b76872e83f30cbcbef895712520a5c12f87292a5d073e469835106a635fa01ec03d113a00f449341c1865e0a720decaa31aea36a4e428a6125c252bc1a0862d06b21872035c0ff26861cba01ec03d17b201ac62c8c5b31e2318c3df817986162362029c3f71b5e05e4952403db1e201ac01e8a7511f25c5c0298c9f005a0764082dc01067a23f460b405380d600f40299c0114ea17fcd9c88f925321acc75c810511fa2e9ccf380092aba1d02082ca75380223e494c86b32a4217fcd9c8eb9005a5c5c08281bd1d5a30940f281c10012222c1978eb2838329d447c9c01253217fcd9c86b31d720414a90802d2e2e06f47568c2503ca1d042d3833b065e3acc5f941bd8bfe311c63684b71a024ba41a99788820b2e645ce868b1749014e035803d14ea700402986b3020a57ac3df83672a4230c2082c03d11f2014c016806b380229d42ff86b31d726694a62859f11be2b846ba83ab1611014ec7890df007b328444a872100d62fb40829b3900a600f446c875d01626ce45708ae71546294471281f91b5252bc6ba8aa3390a4b7c004888b076a2cec8658b98807b2c8c62384b711b200f457088cf0ec21d7c5518d751b521e64c6292e10725014ec789b390e4222545988c4f1fea32a43ae803d91b2522c5708ae70436085410e8aa31aea247452888d316761cdc029898114c6259c819817b26a600f2058db39037a02c43ae9b3911b272b45708ae7154635d45288e2503f24b7c2fe8b3b187d02c66368b23188e17f425b88d9395a07bc3cc8ae10d8a02c46d4891d129e0bca0ded8f12f26313c7fa8ca90eba2474570810c820b01ac150806b17da04140de91450b3e32ac3ae8b3511b62b845518da900027214c5192e1295e308c19c873714c20cec0e78c08837b2fb4082859f0cf617c4035914509ea1eecaf587bf008661240e0854b0a9242ac27b84db2fbe17dc46e859518621d4c57588c707de06f44be9b2e8b3f0a1c445989f309214c467e9ca489eb2cd4655875d33d20c7e5709c8503f104165f6806b02090a863df8caa84b319842f8989d0eb61d14b794105b1e232fc59a8cab175e1efc1da88d915c236a49708d75395a72140fc88cf11a21d74020933d020a2e920fcc8d915c236a49708aa3395a628c19c87372f9e0d0431698d1290901be30a88d880d701ac44e892700d701bc47c8c5d00d601bc47c929938020c7c49f887511fa29d4359952104b2305c61780010ac22b8446f87bb05421ec41979ca503f2379a12cdc0114ea1acca908187063e23f447c85a70fe2081c57096a1184a15841979ca503f26a7a103c0011835061e49f887511f21fbc33d85f10e32232c46191e105a63a743a8406fb1e201bc5ec8c63063e06ea037c06f063e167c03582071cda061c15688df15c2096400080b700de0c7c03582071cda167c0c382ad11be2b8412c800114022a8c30b8e6d030e021c480922f181a554cbf38e7a84b363c45008d751546327c6278ff5390a09620c3c86d0fe250f47cc818684b363c45e697a7250645b469d919f27b24bb42c182c70725081e6508259228a01bc18f839711ba2b8456f8d751b5233d471592e1295e31dc8d48c0900820cecb638207038510761eb9b7084b301bc8a2831f04b2167c0359ba9055a237c5708d7508a2044c44a841c84b34514037831f0b3e01ac089889504b213d230bc113112a13d630b880684b3044c44a9ba9100e1acca90869304b22c3c30a406fb1e22fac583859f00d6044c44a84f500dd1dae2ea890c8b3f2f9418f859e8c2f23741cb861586562b8218fc31f050d167e64c929917ca01ac2cf85a7005a41dc1eb83ef0a5230ca2d3c02d055a237c5708aa3352a6a94c1c459f80d600b446e907715c20fbc6d48b710d4e04ac619431f80122524445406f97c2236446e93bf0fae2ec45eb85e3001101ae03588f9009e01ac47c8c5d14ea23f447c9c01253201bc1718009174e4d5c60d406fa532053c5d386b30bfe4d5c75c8c170fb22ed2035c92731e201bc0048bed00d6318c0ddc30b11b901aec788bed00de0c7c0358c9f17466a4c9a983e5016f240460b406b80d60c7c99d8bed00de002444a80b703762c0c5cc96a109eb2b8420ec32b100d02dec78933b175a313c05b96a115c235d438d8806863f01bc0358009253200b446e8ae1154635d46d494770d9e33b43e143078d9e33b2037d8f100d601bc1838b9b18c63da4185cae100025332183c49d060e6ea40a782ad11be2b8448098f10616305c0008c9e86172a8c18580012aa62ed45ca8c0d0c2a4f52185d8f1175a313c4778bcc860f12740aad299174e00b449e8f68820b055419c406fb1e201ac24e86370f261c8444a8beb17c22f645c88bd70fae12dc46c8ae115ce2a8c6ba8a51318a2f94dd4886d17621dac32e93f909be167c53187b924263c045229b1909ea122c082406b924e31946508bed00d632cc0048baf002e2f3c0378c08837702dc00488dd15c235d49ca880682ab23745708a011aea02dca0487370c3a185c3ba406b80d6249c63281bb17da6ea41d788dd15c228046d48d7502aa52bc61d8ca123522ebc1f7841c82ab63c40aa8c9e83772f941d788dd15c236a494c802d19de30ca0aad8f1175a) (ReplayFast.packedGroup 6 0x36a4684890f26ba0a2c2188239010b17fc1214031807a02c4151801d006202140658a750bfe1acc73082a3154636a496f8e2525c2242c2a78827191d032ec788034810b63c401e801d006202c41518b31192632dc0868ca90c7e2b84574875d189e2a8c6ba8da91532032c04280210012222c1da8bad01fa383cbc9922725be29841a0862d039d0216c788c93196e2cc41518084816363c401e879301622f6462c8c6318be14fccc6810507660e740409622820b63c40588c6318b22f6401e8c5f003a315c7a98cd70d5a2b840008a76816363c401e801d0162327cb888be12a4230bc0a498f105e502c601e801d006202c4082802102930024445940b34020004570816515c50416058803d003a00c40a48a75020905263598f531652323c46e96191e222b82082d8f1007a007401a40b1b1e200f400e80310162002444583b5175a2dfc2f181c0816363c401e801d0a1604345748a9915c2324c65b8b31006202160428a7500690216e428a3d140235d455185ff0d5258641d58907039a465c7bf854f12e212c41c392ed0b720f844e18a5b03ed00c6c788beb17be63e45f3401db1e200f400e8bd918c614fc0bc401d810a00745f098f1185e327cddb8238803b00f4042801d054600c453a9c01050e236c5708da901621acce508f53186902c6c7888db15c22a8c53a85ff196e32a461c80cb068d00c65f691451972663461d401d810a00f40188a7538020a1c058801d0d661f44a908c34816363c453a85ff0a1632dc61c88db15c22a8c5008364806300f40428031228a052400ec287003900c6c78803d010a2fac29a8be717aa209c0588009075e42dc1dc803116fe2f5c46c85d9096e07bc57097d10d8a2a8c6d4876a816363c45f5803d17ce209c0428f5319ae1acc5708da93226126a042d8f1007a021453a80b1193e06ec47c81052e2e5cfc0ec41bbb1e2327c53a86b3380223e447e978f15ee37440c588dc816363c40428943380200f40dd80b10012222c1da88f911fa10ec5d381e538da5bbc241832923c25ff420b81bd8e4622320ddc085380202c40c5c009277a222a058c08511f229d401e92990d663d4c65640859942062c0428bed007a02c40dd800911160ed40358bae831700f40428bed031606ec650418b807a02141518bed0012222c1da8baf0cf6079407e861f375a010c8398c7701b602ac2fe83f1280a137c25485430bca17acb3f8ed100be062c5be41bb854606ea042c08519410556403802c810b02145f6803d037a0024445940b0452225c5bf81548453102446c8ae103820004aa899d109cd0706c78840911b22b846278ff5196e5e4c1af8799123a4b7c414882b124106f601e808508122fb40ddc01d228902165f68165010a32820b2c0090bc6222a042cbed007a02148a283dd0039021601e88dd15c228046d48d75010a451400e92e106d21f440b296c718e1021601e88dd15c2451400e800108be1f44a058c1c807b0fccc78803d17b2318c62c8085187a0c2cd08403db1e200f40428895037a008400481bb163e327c5f0888b076a0704d9c806f047106ee01e81bd004200240428219111608a40e09b39076a02c446c9cad15c22b9c5518d7500022944712824d0d7a06ec99e8b3b181a4ed45cc424d97424ed460a41c1927207040234229b1e206f401e80850012008410c83b511162eb40e098f119521d7462787d7076a2eb46498ff5166268445708aa30162697c9da821506a230842929c088383098c11484392d3906f6c78803d0382327cb888c89037a2f820e0c03d010a08640e08a7511f217fc94c85a7049a0c7c1f78740863f21d44a08586849b23745708da9049a007423287d70d7a3ac4612424db1e223745738a5115c228046ba8aa31662313c7fa8c9318721f5c2349c8516761e64863891d11a21d7c49183928383021410c9145003a1f5c628401d91ba2b846ba8a011b524b840b28aa3003a0c7a0b2c8d104990216c788165001202145ec8c5918c6222c80e85e3181e316c000816e810b059401e802106a62f8444583b510120cbc5d181c11942250471f808486a700f40b280210012086444583b510120cbc1a988f9128210eccf294e52ba254cc5d34353807a059401080090432222c2f183b5228a32546558baf03761efc3ae864523525f3a0ddc6bd06a60d3c6f28fb282cb0594c788c6303762f620b2d8f1007a08640b282f3993e5c4464481bda452237460b8f0715c10596c78803d05e623745708da9037a29d447c8164837b00f417988dd15c228046d48d7504320d648a292e1037a5f94126831f0f7e322c9c68c3086b363c401e82f311ba2b845008da91aea08648a2970d25c200b499d8359049a579461497d71d610d6646e8ae11aea4cec22888d102a60c7a179c03d04320bcc1ac8a7511f25c5c94c802d03b20fbe47c81bd25310d6646e8ae11aea36a4500914525c206f4bf2824d05420c7a19fcb3d0e650c7e18f88dc837b63c446e8ae11b5252bc9708d7511a2234c19f8341037a18b43df97c50c310bce10c82f311f223f494c8207840e361a179d8f1007a086446e8ae11aea36a450082f3228a4b8412683592676647c5b8424d919e1d841264359b1e236a4af28a612fae17fc4038b70849b1d7c020824c85e700f446e8ae11b5235d410c88d3067a0cec19f834105e60d6497094af0c5a)) (q (ReplayFast.packedGroup 6 0x29c38c97fc8c7321d4db387e5127e5a7c599842d001e6acc5e541bf8f9606fa2a4c6ad18ad06363fd865b0e961344931818d0a9617b42a4461f8f963a6230ec4e9048d16966518b2518de30046249a2b178e1c9446f459d94ea17c42d28d351a8a078c29a40b98b3a02e230bc5db03ca00e48f0459f8b3e23e4027859f11f24a642cf8207b80223e447e82068c2b2b8456f80011c56177e2ef8c148b83022c32c843485ef23749a28ae12c82305217ac2f717b106263f29b4d2c7a5594db382f52cfe14142e096390ea21d64461818910b517de2a686988bb320947a5459fb1ca167a123ca2b0076091c4ff87a28b7735d478893948b6707744ab85f10e0e19843ac45a798321f2c60645a58cc217c44ab94330ea2078cb79885b064e20422cfd145124e2fb41918c228b0f255c3fe832f125210ba2bfc7cd0f962ee22bdc957102659ec243442f907206ea17bd0dd0002303a0adda2b32e9031621787fd05ee3fa43449881018a02a43c4815b09a619ba04fc09f15c1108649f8878842710841094229845210bc2bd8503319d045e33685f1022e5ec4095944103c6011434685c120d62d6c4ab866d288217c408b97b10256403c0f18873008a16f4c2b457b9be2638cd304573b1e21dda2b0d8f1109d057ec78815e818363c4060407fb1e201fa2a7d8f10e191526c7886e68a6b63c43744525b1e21f5223ed8f108f90016c788004845b63c411641e9b1e207a206ad8f101a9002ec78800a8a1763c434a44f5b1e2383a222d8f10889139ec78986a88bb63c422e4013b1e2004a26dd8f12b8512d6c788716893763c497d4485b1e24dea238d8f10d0d11a6c789af6836763c40d94465b1e21c6a231d8f11fe91156c7892ee882f63c4d9e4415b1e21a121f8d8f10d050fbec789abe87bb63c4ae043c1b1e26242086d8f102190ecec7897ac875f63c4bfc43abb1e25cfa1ced8f107810e66c7897dc872763c4ba34387b1e25c0a1c0d8f109690dfec78930c86d363c41cc4363b1e20d8a1a2d8f106890d96c788bac86c363c4627435fb1e2105a1aad8f108290d4ec78885e863363c442c41c190661e9a05bd8f1193e40fc6444083903e298201ad8f1006a327c5f088dd15c2326400080b6806b63c401a8083063229d40e08ca919161ab447c8b76838363c418c88f90f7e29d404188db15c207046584251a0c2094422a435186a22b821a0d3b5175d0ba641886c11e95085631c8fd68107020c00e803506327004cd287bf0e42183c1af88fd1ef21efc55180011c4a30743df8352810700d418c99a50f7e23e4041835f005a23f410a421d979617a438f4215afce2bca041d8f1063224fc47c801d006a7004cd287bf14ea0d7c016836106ce0cbc10e87050cb223f4041864f1d12137c10a8aaf1bea37dc11f886308e24c343a189eb10be15cc45a8296842b1d743df8aa31b5228040008f3f2292298471295db2bc6303410a860d09523bbc2d5862b06721a9c1fb8912843b6694174836106ce23e401699a50eba1efc53a8aa31b5200047128d392bb628fc10a821d11f200b453a834106aa244c4df86b9067216ac23188fd18190d8647c802d334a0ba455180011d3623f45da435fb1e2437c18c435991fa30621a9c75d11b62b846d492e11546209c7a99ca71b962434c54821502f616943644319a28a0c643df88db15c22fb41a8c001286d0d1e419890d05861dea18cc035195508a632c98e304510c2e2f897df1e1202ca172c01d04860cbc2d982d9052e52dc10680251f2634e216cc6590c9e5bcc3a296ee8487255c12c9601234d06ee4ab8873118623142f4803c82f317c484a825882931fc443a8561065e232ca1f8420816319b43f785f101620524ad282d905a6232cda681dd130905de19d8e0b02ee0d8201ac03511f2326401a9c010486335c57081bb02f1090e0bc824305ca00d2179c6ad049b23e45b84243806a6f8c01a817904861f5c12688f911fa00b46c48b81121a0d9cbf3424d82f200d412682e59b1229d447c802d207e23f4bda424d806a093422f82ad10ea24fc2f8842d05171c642b095dd0d3509360bc80350487700446d8ae1037700042424179b1e2437c01a404d90ea25045144035b1e21e4c00e8bed02f232fc650998d0fa2209c7a98cd718762b845738adf154636a40008f8519ea36744868c2307ee00d42bd857f26ce62a494b88a70efe2f3c46882e5009a502c18c8c0913ee0e04a6c8a23034210aa01ad8f1197e335c5708001184636a46ce8adf19ea2b9c7c28a0115462cd43e88895006a3d4c353998d1876209c3c9833903762f3ca058c090676086e10d8dc11145086e2198ac320c225a4821886a83772cd410d916d26e612a4468894f1b0a54440dd4239905a1adc7a54229ade6193a0fbc91f14c1073e32c81ce82fb1aec3a9817d0052201c2dd8ed70c5505e60bc8cb903b3005c65941cf8fe26f4c4369163287a3e64b2e96f32af619420e0c02d131505e65f6847b02f106ee5d780ab395105e6c788cbf179e32cc0879bb28293255c3f780b10be2478cad241058be21fbc36f40b18fde19b409597b1008a6d34309901b007b0c9cb3f40318be21fbc461401d803a2274493801db1e200f400e803118ae318c6328a750d5a1a12018d8f1007a02c4151801d00622c7c64f971119122f8464d8c9711b20dfce568ae11aea) (ReplayFast.packedGroup 6 0x14c83d833b0032008c445848d22c22b840108a75229243f4573911d15be33d4124838523ee2ba454c8f8514021f2486a845911fa18dc53a81a1220241ec19d80350ed2006488e8d7102266d7c89a806d0d5e05dc1f181cd041e4a94047840080db10946b8864d00da1aac19a83f480db10946b8883707f622642d0896480a70064011804f2202222c246916115be38ac86a802114ea10ec89b9c0d2219013e011801908b2013c239802114ea70040568b1b1916323c28b8bfb1782571c8b0823916f60cec8fb810f15c22b9c56f805322923e144f48ab319ea10cc02b8385144e29240d0830908562aec3d1806d209649442788519114902b622c8023009e0084e0080c5015a2f143ef810f06b102b622c8023009e044c0109c01018a29d4356847300321f248b08f4b1b5e08e45738adf15d220bc1fb83e51f0a2acc67a8e2b1532033c1cb843300ae0fec5138a49111e02b40e687c917ee2ef419d824923ee0e9439a842b20964e42067c0190046013c239916115d22a6456f8cf515ce2acc5708a3d08b2044c0109c0114ea1ab406287c91b5e0f941fb8f4b105e08e431b80cf072e073402b843107f6297c4478e87067640e48a483a5123e10042a985850d42025c96940cf803211cc8b08adf19ea2b9c5598f8515c21f24aae8bef161a2ed48a4843300ae09248fb8a2714920e140d0830908561e8c036904b272213c2062c02114ea1ab423980350ed200646528b2918062f248b087cd06762dec12491f715ce2b7c5748f4b00a62acc67a8a99070a036c0d080c516821cac2be8738818b2ca453a86ad022601bc62f865f1ce2194426f86eb1f121e8c396872b05ba168c371404f804600640109c0111fa013c60a8517021e2f02027c02300427004445843b14ea212446e8ae115be00047159c0d182100ae6528c1d17921f34087402388b2013c0048021380200ac83d88fd0032435488e848d19b62ba454c8adf19ea2b845008a75067645243e28d710226008cdaf8637018a43742ff86a9232e29840e683a50971031600c803521aa0cec88e8d7114ea09d4089865f05fe0d8424280c512ee073439983a50dd6226c32889190dc5031632f833b0ed21a9c82e86ab24ba031405581f1254a382c1f0853c8057008447e802a818b545c92e40ad8dda43449e2402b8042700453a804f0012044c00c8023015a322c60a802b191d02b631b955d380229d400480190d5a0e5c46e82f715c22b7c5748da9147a000467a8a9920c60df4bde8bef18320e940e6882d2292015c1fd8a5f0b0a03c42a992d30c1a025c350404f804229d4e00884911fa008e00c804f21aa1234daf911d221a0cf43e28cd10dda1814be78ae115be2ba434e875d1aea38ac54c8361221e09dc01190dc809f006402780c5015a322c60a8c8f00025e7a062c0193666185446c40ad8d5a1da400c88030086008c8d480ad11b20b7cd0080011eb2678c53c8a9315ee29bc13b8c710f8a31b2056cae105ea00048378c10809f0a8c46c8ae11b520004012cc1731563052010c0cb0033006444e8927003300642cf80092d16222ce00859f00320024b45888b17d900662cf801911f270040108287009d008601080193802167c00484210c2e03dc44586768043167c00c88f9004a00840274025803223e402780190b3e002421d894111f223f4e0083b511160cbccf28387082e2e9c00ec32f128221242ed8e3f304e03d200cc92717da00642cf83b511160a1c00e8ba50b3e222c143801d001200942c388e2804b167c1da888b050e00745d187bf1cc20ed49c18524803b255c197859f0012729418d81e52cf602b42f487fd003a19c4dce875b28925ce200cc92717da167c1da8baf1966006448081208033167c004801900420094659888b0a62096c3fe8043076a031444a91451956325463284b518ee46a408e827f019e23d453c8a93230e48fc47b80db09be172409a8544823b31dc59a91451846201c00099e300de23d453c8795247d033e6ba84510b750316062848f024100962cf888b076a00640108009003a033c012816e819f6ce446c8ae115be38ac8a28cab192a314463b800127de4dba012c809019d00662cf80090c7e0474176838b05da167c004829d05c20ec40b580190b0e013a00cc9b10582167c004829d05da0b841d8816b003a053c00c87c1157a013c2cf8009053a00741149a0100022abc0a780470049047608e8bec833b0fa49f1414f8cb217c412191a709f207e4059859505ae0d4a08ec59f0c7e119c4ab8009053a053c1978929112a0ed41b28ba516060a543fe819d0c8a047446b82d9008e2e6419290710f965bccb3f805f00de17a4366991485b317c433091a709f207e43c380b2823b1ff4119811d06410a562cf863f08ce002414e83b5174a053c00e8ba304521d743df8525155e0c14471859f0012119c14e8047029e00741148525155e68041da8ba517461efc1b2802592ae0cbc494887305b2137ca5b8df5047e0b9414a8d17004a2be45038822860b1964197895704865f7c8d388cd0616224c1828595082d119e23380088c7f18fc493466f89f2196c32798e30ab118fe5f6859f0c7e21f2322c25b242d13e627c84fd2cf6633a31fcbed0b3e002401093b511161914090d1451956308c0008ae1024231420b7cba3174a4e0c292816e814f21d449f842d0be2))) (q (q (ReplayFast.packedGroup 6 0x5bc7cb417587be36b483b816f8d6605520b5cca102d632aa057c2a32bd66ce4c7185b30e7901a62ff86b3272a2224057806882d7047439080070eba1efc46d8ae115be2a8c6ba8da91c4a0d1c6328c23026a209c65c8155053a17fc3598baf111229841a5806882cf000419b89571252059209ac75d0f7e236c5708aa331463d2c359813482cb2094016815190e6232209ac7bf11b62b84551875d1b520d1c56f8f4b121a576c1f486c909620ce43088844823b451465080f1023a57acd968ae1154638946d48d7515be001c31b8cab18ca32546118bcf096a47fc3ae98a320be11d430089a9111229847968f7f06960edc05d411d800e047446e8ae11b5204d40a887bf184612d41ab4151ae225dfa09acc8b326262d208ec12131c6001c46d8ae115ce2b7c5518d751b5229445598e25195631940658c951846328425a8895065e417c3ae8f4b16e20d1c41281c1157e047409a85ff2c3201bc44483b71efd04d625985590c9e195c1788107101221cc0c8411d8eba137c27c879d0d1e3144c638868813715942e34007800e4512044c95700021964de28435011259ec21b87031cde5d4439d86d504565c9a044c001066e1964de2838d36b601744f5873b102e5bca003c0892bd6001c32c88db15c22b9c56f8aa313d22acc67a8e25023a32ac81b8c09184632845e78673029e11641a1875d049247fc6888251070a3cc453084270b5a125c04d831d0a5609ec2dc411d80020224af588db15c22a8c7128da915d2001c32c9bc50e4210d4084811d1956308c6508bcf175e053c3ae91ff197204d461d8f972922217435386b90d6e2094439862f0c5610c402b84a914d247d4108891f14c20d2c457848b00e213ac2ee865d18a200bc26688cd054e15a441141358002196421a9bc512ae32cc8358873037605e4152411d8cb21aec317811d0c5502260449144812b000411882272b4a23a2044c121026a001c32c8c230112236c5708adf154636a450d8cf51c4a32ac6048ca106861d748a48347029e32e404a81811876093c1ef80211b79053e7a988270d4e0a4204ac00111b62b846d4840b065e025209ac001000e19646118089378a10d409a814f0f760a8cd9c802f0be2233411885cf2cfe0dc41128070829f03c413a88db15c22b7c5518da9143632ac650875d068e30ec1ef8dbd0d4e1ae435b862b09521df43118349111207d434b83d0826b000432c843531c601d4b79967f0daa059c32785e10a0661842714095826a18ac35395a51e962dc42028825012a62e209ac7bf11b62b84551832f0eba12a4aed877d104a00b410691a7052e014411f990130962ab2044c001000e1964de286bb0d9e601c09a82a3367217c407b875300ea6f2c044413591b62b8455186590d7618ac2548807005a5c5cb87411d8d9e10d418a81630052201c76b840f0949001e8a2800718463c4c0908ca111b62b845518e2515be33d45738ab3023a0f9c1f48cab1812032c64a875d06862254174825114c210c4219891f1586095207bc6d12589001e8a2800101ee0424af59b2d15c22a8c7128f13184604741eb83e907ce0db41b7820d015632845d78bcf000e1b5c62840078c1e14545738ab313d22b8451e8aa30c6e32ac64a8bcf0eba199c8cd86ad05d247d40e08431148e05c452080070976247c34c410980020c04a7f40f781ee6ce446d8ae11b520424611949107be00b408e88068213000407b9b391e2604741eb836f1876138c659800100ea131c70d967b399103de07b8c3b18460f7c084811d02430a84650411d9b5e043e3568c9482130f7c403815081ef0004369865b00ea428c27c866f099a351c3279261020e1c042db90970d4e02cc2a1854105460d8c1498ea51b5d03c61a6800187e608640008ede818b1acc8df400999722cd46288c0918461f744a6400195a2002414380011b0d008635b86b90672258c010409fb2a6065c0ba83fa804327bc545400980122274493800980420024e00818b001223e494c8207001100664a187050cb225ec3279c392cfe34a4c994009a28a006401080c500122fb465c816511163144a05809f253d033e37a85e5328d03165f6835111b902b64178313121a0b0c84e4083a0c24d42040d03f12161acc62b402b83560422011c7c50c3e1f8446f40219dbe008400c802b0012008c5f1888b076a2e940f28cab128623e421d8eb311fa4aa4b77832923c25ff40de835e8047086401187c500560024010888b076a020404180ad11fa2ebc63b8605018a328446c82ef15be31447158f6f01b637c2062c7c50eba209c4708af7121a0d3c1ad91a4815b23f41a0408380461f140008e60810309fc53a80230f8a0204611406d8df203b485c404f8b0a0c34488402b95a200ac10c40018002680201acb1919b62f12015c0230056006466d8ae1000200d4611402b86463062011c01917ce008cd16802a804700645f38021009e00241da8ba900da0bbcd99802280db00645f382a30047008c46c40538cda0bfa027c01917ce2374011cae10002715a010c02321c20082011c021009e7004011801911fa149414d404f80427004011804f05b618f2027c02111fa0064e00803591f22212011c0190046013c6b89101091a43f4445916115c22b7c67a8e2b00a641ec19d824923ee0e140d0802114ea00d488686051a9e020a01ac04f2202) (ReplayFast.packedGroup 6 0x6f642cd812f07ce10c44eb81c1191a350c3a196c9233a0d0c4ed95851a7231aa0e0d30f000104be0788c17068e0fe2047c00111f200b453a8061001634945b9400b8002365421d8061128218ec6e2801d00ea04bc4f54007a28a000404780071e2607046558b35184630ec0658cb919660f7c3e28cdb1f2e08e45708adf15d61a9c35c86b31b5238ac4be8c6529223a3c2c8813f104a0ce45d7810b0982002c0778d4f18ed002e000813f046a6864734878f0c4e002a0e0cf13011e001c6558c2318760f7c0fe81c118c907f60008b35112a1da4b6e8bcf0f9a0eb47cb8ae115ce1ab435b86b91b5227a464a9491027e08cc5d78c51038b00ec39c8311058a0a0a0e0c6b31b5906f600087bb0f9a1f14ae58bc88217107ca41408fa28a001c6558f13011e32e466d8ae11aea36a4085818198ca05069cb83d70301042e65980dd019503be0008659378a5f8410a81170599037600090a3042a2a0a047c0011e26308c59a8cab000e1da444a8781179e1f3406e8c650d66023c604810b12ae03bc63b88df0d461c944318cb3103a3142077cbcf1812092463285ff01de31440438ddf15c22b7c6ba8cf519661864a8e883909521e3c06d820d0282355c5d740ef838232ca047c0011e26037463285ff0d6632ac0038781179e1f3444a8c23166a1da41bb82190e4206f40e28c7718a25e247218ddf09d212ac5708ae715be27a45288ab31c5607f46a7905b30be1be4047824701dd037600080070f022f3c7898c23166a32ac1148c090686037463b82310466102c6288baf0e4a3c52118cc770c0a1f3459a8c9511b61a8cbe78adf0f2e51d206ec00119561e045e78c0904920d0c3e6889508b205d40d08045031a236c8fb8ae715be109421389e914a22acc67a80dd2a3908a60008cab000e1e045e787cd1e2600f40c88c9518ee07ec46d88f50c0a4df4628422792760e22112c0012c3635b20a0c1e50cca050206ecc5119562f3c60482490f9a2cd45d7844309aa037401d82bf063a19a42d685a30a45042e63283430f9a2cd464a84b511b647dc6d78f4b15ce2ba4212842707d20f9c5598a990e7215f42c0872b1efe042ce3f4219800231943e68b35096a236c6d78f4b15c20f5c1f483e71aea0dbc05585790c410856269805d108600bc107c001378e1e3c11a82cc82db058c01440598002016c02c81e3080e05b2103c4511625071600083370f021fec0fa8045038a016c2039c5d36b61314b3d84f70a890716000878103ea01143fd833712ae216c541881b1022133c19385452456071201ec00112ae0cdc851885b1506134c36a95fb0c66166403885570f1e59ec1b584830902077401e41fb8002428c36141f98f9a2f1a0bcc00109a6132c3c2817883bf00044ab805b03c61b34dad88132cf506ae00099c103be216c5418789099239720a3c7fb03ea0de40228147000207d402287fb2c362a0ce2e84c50a96549c0d5878883eb00043fd8936839715fc62387e3178901ae72a806b0db507063fd85b3085d06f60008781066e0a74a8c89172a0e33ec083854f107210bc43987852e72386c01e41bb8002016420398ed1ada4c5a0d5c8c10e29045e00084d124c6045c3a541a180021964de2964500ba2a0a0cbc00124c6165c080419180021e048518a8310b6017426995fb19f61a242a7855f1c36357cb3d838c831f35a4000418b800230643e687c5176a1e0460e4181951200020bcc0712ec105d65fc8000822f2e2c35385d8800f4514650811719561efc46d8ae115461d746d48347184630ec42e86fb1f2e62a456f8e2b15ce2acc0038c77166a201c02586051a9e1ae45618a611112072c19c816f869616aa08bc117228905ae1a180e511be2b845738adf14c22acc67a8e2b0c123454a8e92d3084e093c3b9879d0216428208bcca101e2045c0038cab166a31dc6118c090eba1efc1a188db15c22b7c5518da914c233d41a38605042a093c4db89d52b0a055469c4165800219b44204117994232ac0788c23000e1d743df88db15c22b9c56f8aa31aea36a45598e2b1c4a0d1c63b81172352319444489a1314640241a583390c5a35540c78ea9108a01a42aa84ed093d045e000800718ee1efc46d8ae11546389456f8e2b15ce2acc52889e91b521d7465980571e26045c65c8151904e04d66e594c1121904761eb836c822f00048518c7712ae0cdc205906b175e111c6a781171252054208bc00108162ebc4ab88950e4231dc197832d179e569408b861d18a1015e46d8cb3192a0ba413c8806800f328408e914500ae5fec0038cab18ca308c61d8c090eba1efc1ef83430f9e236c5708adf15d652d45518da914364e8467a897d068e0f2c1e681fb2161015e65080570e4204740038cab18ca2cd46118c090eba1efc09a834311b600b4413883115c22b9c65c93a114c229442ff86cf02d605bc6289971175e011ca45816502ea2f3a0b2c00112ae00b4197851309125ddc0b2417781e24e5c1cd939482eb08449e6844927f105be00086cf12ae079433284890ea905ae000802d12ae122412c40579942237456f8cf515ce2acc5708da9154604740038cab18ca032c64a8b35184630243ae87bf112a417c1748343068e015c19c825114c22b1412a8736823b4514003816b023a30bc60b817518b104760b5811d0e42001c6558c65166a308c61d87bf026a)) (q (ReplayFast.packedGroup 6 0x169a0d0c001343207e2047c00714ea362411640858116044404781bf0426237c56f8e2b15ce2acc52889e9000e23e401c81a10e42022c3b4889514ea021446f8dc715ce27a45708da918663e5ca4886b70d722f1c5d381c51891021660c8b95182230345da84e91a9e0212109c00711f200e40d0808b046608a400341bf8002023c01c808b000e084c49f8705037e08c432c864f043a6f14c8c885b08b65912118c007007223e4114ca75183630cc0818f96843b24fc10e85c084334bdc00041bf8e0a24fc0df86a4842700e400381a991f206860038a751a4a3fdcbcc40c1875e49b4607408f8116001c47c808f034203042d28001046a1ff469692f7083a61f2060c1a10182023c08980390116001c47c889514ea1c1433280b7042606a4cad88de8427000411a87fd0a76193a0d0c001000e0304089808b11f2225453a813f33ce237c5708d75040e01bc62e40c18002023c08980390116001c47c8a7511b62b8456f8d751b5233d4715822d0342084c0608c67191a5f8c9f798448343044c44a8a75016a04440a68207035201bc0adcc272a2a315a0a6c00129fe4c3c068822f09b6517431984cb31010446b6e8000816b000453a80c12355023e01c808b000e023c49f80a1800219ec2f887fb07aa34d4d17814d28a2195426d875a811f022c01c800714ea236c5708da900021fec69a9a2f338219541eb83dd272e359415d8c56807300e400388f9011e1f34651408f8002022c3c086d9000d00e600388f9194600040458781000e23e40478061022200e42d24085888e091a01cc0010222001c04780610072022c3c088f914ea068446f8ae115ce27a46e38c1b174e30041a18d75178e312462e82490d6617fc30d80a1295a02146ab84d5016a0afc21841118002001c04780610072022c3c088f90466167446f8adf19ea306c5d380f398022f1c63783430d7d023e01c808b000e23e4047815b01e6323446f8adf1c56001c0888a74831b2fbc47d8c1482b700e446f8ae11b52001c045808f11f229d460d8ba7191a40fc00088df15c236a40038a751aca417c6e38dd101161e043b488f9112a056c16388cf11a230045e3873923ee0f142bb415b8002237c5748a9915be33d45738ab313d22b846d4808b0f02116400388f9112a29d43568d65058e30045e3988502b631241a1824920c216b41d2831d09a903ce000808b0f0201140038a75031a237c5708da901e6209404040f380021fecd178d3500be1e0447c8a750f121e2c262822f04e215bcdf982b501e661b4b3f8f8910f613f42f385c6811f00044a0878111f210eca6a81271c3e08fc5b2826f11be2dacce08ae710c61fec559971c807300040458781000e23e404780610071023e000811301161e0400388f9011e004410981750b49084e00388f9112a29d446f8ae11aea31746a4806e83532c34109408f80021e0453a94d51092176c0fa86eb1b02237c1378ec515c22b7cb1994ff1aea38ac05585cd272a5f6a045c00711f200b4045808f043223e401681a8811f022c00388f9005a023c60c8c312d4a236a0dfc8550cc210d2047cf79011e001c47c808b037d084e0378c0e837f36a40168a7518363d2c064d4910365023e0479b2d000e23e4045802d306502de00080d129fe4c3c16a9634811f236c00388f9005a5c5c045808f0452225453a8ae115ce2a8c6d48ab31c4a093c02380b7019206fca48823117e106fe5f78c11181a046630281be819336a455188f9005a306c064820d1a726bc2064c001023224fc1b6837107ae0e4c0698d191226017c3539b0531fe1d5c064825f11621a6a05bc93f0e0a19646cb864f016e70bc0da850332ca0914109424f927e17c4e3391e10ace5102118cc2902d62e5a114c0010ce2159ca32408f805a001c53a808f035208663df8c19017302e461841a9982e30bc05cc3df20ed023e01688db1e962b843568da9185a217460a408b811657ac0039b3906ce023c10c8d868117001c47c8ca311be000400388f9005a023c114823100c25c5c53a8ae115be2a8c6ba82431c4a02e404585cd1342306c1a18b9317ea2ecc8ff80688117000400388f92e2e08c45708aa3017229d403082430116306c0d48343371e1c220d4cbf51d7e2fca045c0010e0a01844a085f10cc216cc6a295af1ca6022a05cc001000e018447c8039835216940f28039017108c600388df000206bc1b3832f00c223e4b8b8a7515c22b9c56f8aa3156638ac1218d39041a0a5c11f879f10c653741189981326a6a6c37585cd2e4a64dcc0f4243982e2ff47f68c5884630004a6e8272835f000419781e5394a06bc2944229811e001c47c802d14ea237c10ac21515c1086647c802d14ea08566d48080811f001c47c808f194507062388000824f00044a0843b29aa36540938107106a54ba0ccc3e9122502de382865935363c24327408f800203c422c800711f25c5c0168a75011e02dcaf59b2d16e62b8456f86a70d5a1adc35c8aa31b5233d4712890d025e0f9c21889d70382323420581992bb634e4254862b0cb25b240fed5852339070655183c314c245243068c99178e22bc69c40b78002001c04788f9005a29d40e09b390f7e0d9c00880b71b560a7a0e0c0f1065e001c047894108b223e4b8b802d14ea236c7a58ae115be1a9c35686b70d722a8c6d48cf51c4a24341eb84810832) (ReplayFast.packedGroup 6 0x2acc7c288271ea6372c626990f0d720ce41fd84310982275c2238bf712ca07f2102c659040907a65d18b9303d21d741a186591d322e720a1c0010ce203440f2814300ca021a015c001128629d464d8ca5183a300c625834301b231c432c8d97079e70e40e0802b32ca09920b5c0070072013c0e482a311b605ac5708da908b204bc7478a7504722a8c71288f92e2e04dc5b883e90d4e10c40b281f1123e607466f420595c22a8c47c814f193107a60a78ba2825f00e4151800714ea08e446d8ae1154638946d48c19182e55443ae8f53121a1ae4097416b8002013c336801100720a8c5708aa31c4a2b9c55980071286326c6528c1d18062ea43ae816b18e21c14466864f37b2137c70b893283930004151818d928610ec47c80a309020f5c09bc8db1b565d22027c04f02334384003404f800e29d40279667000d040660e8f971869013e356804f11ba04dc570404f809e00e40038a7502026ccc46d8ae115be35d46d48dc703d204646458c8f182a2e846218c571d1e1acc2ff86c71f020f6c3b28ad2823300e40809b3311b62b846d4800714ea07a4040804f05e22ba46e38a9915be38ac67a8ae714a235d408c876908b21ab46b28151058e05dc82f818d039a08e41fd8205048a08c479785d7268e1bac0e4864f09be148c01d86d8840b000401c81013666236c5708da9000e29d46b28783023107a60039667020200e4d9988db15c236a408c800714ea40fc6b2882507ae00046b6836d06de0b34117868900e1040600081190072001c53a810111ba2b845738adf15d235d46d48ab31c562a640408dc703d2082c62b41e9800228f46d48d750a2a1da422c8a750d5a35941eb82c71ada05dc82f8151031a1f4c0e6882d148a3aa41fd8431148208143e2888f03d261ec30286ed112108166ba8bff18b60d0c2ff8619092212f20f4c1cd111e1cd4c2785ff0c3222f425e87631ad506366ba8c5f0bfe15e430c4151800229d4a6a8d95018e036c10c4101800e599c08c88dd15c2001c0a88001000e29d4356804f007236a451e903f1aca209416387910202237456f8ae919ea38ac54c818d1b8e417c0d4882d039a0fec0e486050dda4fb470a88b70d325fb424a876512c507265fb89650d0106a65a08c7118063d745d44151800229d46ca9a192146036c541819711ba2b7c71593c53345046600380390546236c047cae11b522a8c041c0010106322c64781511911020e1798a74809f001c02790e080ab38ac88790f5091a1f1486a9b5f14ea015486e85ff0d5207a41bb87110391015600090d514ea0344369839d0e2253fc577910d040a62649e2404f8072001c0278055366606a202ac039009e0464041800714ea14540e2808f22c22b845738adf15d635d46d48f8519ea38ac4be8055043a69a202aca75016a06f4128805518ad094653a821d8d5a1bca027c1190106044c01c800714ea11640279b33059a236c5708ae715be2ba46ba8da914a233d47158a99043a02044128229045a08e44178177048a315c359824f8bfe25fa122c6ad20be0734118835d0bae1924119c7330de22cf2118cc4717e62c445dc834307f624c2116cb2900de317a0bbcb0d183a303c9ae8176845329d46ca80b501b623e410c8c8c843b00e40278083059a0464109c00101a20dc411b90a32dc66f1c26987ac809f000408c80830072001c53a85150022365405a80db11ba2b845738adf1aea36a47c28e2b038a081c8d482130432322c647851718ae2f04634935d1d1e1acc8049361253a3c8c6a783fb0f2e1be40274219800235949e283d71512314a109dcb31829071666a80008233020c0038a75365a2b846d481c5000e00e40419b2d15c236a453a81bf0342070408c81fb82b653520d0c00114ea0044a6a81c502b700040688ea715dd020e0008039000e29d40d09b3311b62b846ba8da9010606fc11a8c67055e20943c784a9018252540ad41bfb27600943568c8f185a1bec6444083800200e40d09b3311b62b846d4800714ea020c11a8c67010220943c784a90002001c53a80393666236c5708da90102209411a81bf03f6323c62b86b3373107ee000800714ea00e4d9988db15c236a43c18d64837f30f4c3785ff2329020e01c81a13666236c5708da90226001c53a81bf004a04640e0808103da020c0fcc46f191d020e46d8ae1154638945748a9915be33d45738f851b5235d401c800714ea1ab46b2905f082a0f9c2ff806f295a344c7bf83db1e5e175c1fd8bfd11a2020c0b841ed83da311208cdb3311b62b7c7158ae11b5223cc0f68119194a543c64541198eba07e4634811917f507e656f8e2b15c236a49f784f483db312ca878c42837f236c5708da914ea10ec6ca94e5310206fc0e2ca73010106fe0008075261e131c1eb8f9b2d4d06860008039000e29d400686d334320a8cd0088db15c236a4c9d86b302b500e600388f900724a6205cc50b06c1022e00090d510121b4c02190dd0bfe41bc0f481ed221902160fd81468073001c04580850342072c2d387bb007223e410c8825367602e20d0c1a1037e021401c808b000e29d411981c503f21f3460c8c3118b6128c46e41f9971e2eec5da8bb70d6658c479441c58222022a0dfc007011600e404281a1014324fc05081110395068604280390116001c47c8a7511ba2b846d4822d0f96323435681a13162)))) (q (q (q (ReplayFast.packedGroup 6 0x40fc616411990ea36545b59609036e3504ddf40238002001c0118119025e04ec46e8ae11aea36a41578825028e6ddc7b58135029f12a41cc414791ba2b846d48007029e645a09dc13b025f008c003803711ba2b846d4812f004604640a38007006e053e00b88dd18462b846d497fb192a328423d8c3b05d252441ef82b902a9051e69980068233008c1a28007023223745708da9055e2094c8b87ef10da6ea48b19565118a230c19885ed05926f6a09dc023000e4cec46e8ae11b52645a08cc023068a001c01b88dd15c236a408c812f805a60ba08cc0010fde21b4dd492bf22c6559413484fb2ce201c429685270c61045e068943915dd008e00080070fde008c08b88dd15c20464611812f1dfa04d46378c951c9e319209ac7ef10da1d3c8bb883924560beca0e97ab0a4e11f2097c8dd15c232546508c0918ca0bac8d49b4a823300040118007022e00443f78501267604649028efd1ca234d43da85bf2b52586ccb388a9115a10a208cc8dd15c236a425a8b70822f045c08c982d028d04660008693022e0de43f794392d1201143098280806700ccc4a41178fde50e42808d511ca22002011c001000e1fbc01b8023002234cc6e38c23175e31dc08b80e5192a328465988dd15c236a482f8adf19ea547411f8aa310da005c0a987b3179e0ba426f824126c626dc46783470671045e0038c090047000401b87ef00460f5cb0d90770bda2094016886d08f1008e00086930fde50e401b968906da1edc11d82cf0e29001e08c8023000e23745708d751b52000453a820b237d042e6ba82070656317a080c4590316303c0bb882f0fe503be0008943087653546ca81bb0146031ca448a831d6624a411a8ec5099e565c03d83030a2257e449940e383ca1f9a06bcbf50686065205fc6a716e1027e64d8ca5183a317c6018c4b0d6617fcdf4404f800207944a1843b01463aca01cc8f902062dc201ac18d000100ae0008011001a24aa011c04f0072001c53a802b022e00d4d9988db15c22b9c56f8aeb1b522acc67a8e2b12fa02fc06b816b047203bc5a58dc702023a3c08580231f2e52441ef892d013e16445c98bf71c42407cc3d8d4f0eca038a011cbf118520d0c011410b973230946208bf28203302c5ca8c0d17de277c60840ef800219646cb9bc52c8a01742fa88f92ee21a9c370844481af000405f8039005600d4d9988db15be38ac67a8117009e001c53a8c67059a021cc22995701ae03bc24d860507e23dbccaa80db02765f82077c001022e319c01c802b006a6ccc46d8ae11b52013cb6680ef3605035e01c802b006a6ccc46d8adf19ea02fccab9845022e013c60c8b0d18362fbc5da80ef0e4a126a05fc00101e200e401580353666236c575897d15d226f456f8e2b15ce27a47c28ae11b52045c3b4804f0e42001c53a813f020208e40978dc736f63a3c09a810b0d7202fc2188c31174a311c06b8bc513ae088c01d81f31e39042e01c802b006a6ccc46d8ae11b521bcc00340bf9d1e371c3078a750d720ce41fd8431139a269c05f949107be027c2c8814f021613046a799a2829f2e645c78b9d2d8a4bd4428869c817f03c45cb8c25176e30a401d844703a202fa09ac001046a39a439883c10cf104be000813f025e23e4d8141018002045c027813f000e00e401580353666236c575897d15be38ac5738ab314a227a45708da90e4229d46528c1d186a2ea4625810107be5244353810b104a04bc63884e91a9e091c5e482351cd21cc433c412f800219646cb81070c566f144788444806b045c015804f00a61344097803515c236a4d5b80010d4e56948ba9770825f000408b8039009e00ac6528c1d186a3fe41cf8f96822f001c53a803900560a8c46d8ae11b5264ec35c86b70d4e2a8c712804f01e6045c09a8e8f0672055c5708da9025e2bac4be8adf1c562a8c53a814f030630bc63583df0216353c2c884c083072b7c7158ae715663e145708da9104e1bec626990f19d230a20a7c65904d6053cd7841358002306460b95510269045e01c82a311b62b846d48117000d05ae60e8c3507fa300c4558d9682af325c37d8c30825f2e5c37d8ba2822f307461a826b292103cec03800081c300044a181bb15060174017402b8056013c01c800714ea03840799b330286236c5708adf1b5233d47158117047204bc74781571b8e05ac5d28bff18da1e841a1844701ca1bdc9698b5309821ae445d416b82866ccc070815714ea23e446d8adf1c5631bc3028b6e82af00040a189430e0a19646cb818538721cecad68237080a0dca097db7b000d045e0a1812f031e32b2079c04f005619b407987bb2b4103ce0008007009e00ac47c803900a6038400888db18362e9c08b8ca315be33d407941178002045c02e812c825f329460e8c0317522f241a182490d7e5474d358c7081c300044a1843b037623e40518a830902017426983d7005e6ccc0ab8af7121a2094107402b81e2001c01c804f03920a8c22c860f0e4229d446d8ae115ce2b7c5748aa31b523e1467a89bd1c4a05ac0158239025e3a3c0a18183192e2e945ff8c47104e3d4c1a1890d0d720fec21889cd01c2269c3d29061017e00ec2ea89690a35060e003804f02d6050c01c81c900560a8c46d8ae11b5211640978e8f14ea08e45518e2515be38ac67a8ae703d208140fe8bfd18d6060c62241fd81e2) (ReplayFast.packedGroup 6 0xe60118031000e178c22f8807006b3fdc09b4031800200d40038023006200dc3f48efd0072004447c8a7511ba2b8456f8d751b5238ac022806d017f040c485406d800229d42e6882507de31bc600878b095208bc08a95a91212137c30c903c808b000477e87e9006e29d4280920511aa1ed4cb388252cfa055a01cc0f10002048c21d960928a658ec53a88dd15c236a4486808107ae250c2404035806200d453a88dd15c236a401c4035800203c40038023006200d40088a7508b2011422f88db15c22b7c5748aa31b5233d471589bd017e045c390866d11f204b4016813716e20adca1886a70d721adc1fc8165180218bc218847503e20d0c055891f139e2984637806d03a2070ca038ba2822f236c56f8e2b19ea2b846d480250352371c7478239022e3d2c81f86b917f6212c5d08c6907f60d0c0c1411783f2209c5d18c6b26ea2ff205fc0010cb6069c42088f9017d01160008031008a04b402e8074808b23e40a3403581e229d40918903008a00d40ab404581e200043058123008a535413496091b2a240c53a96bf11f265cc261959700f215b402e94bf023a04da022d4d514ea00ac0ad81568063001c01880371e260114412811680633c4c02288250062045e46e8ae11b5205aa018c001006200447898045104a008c003807308be04ec7a586a70f1a061a018c0070046011418c8f13104a178c22f8f4b0d6631940188116827b1dc460e40cfaeca2dc2053cca10fa2061a022ccb3019e008c00380a7100e011409e81850b9a32e40c69b9f09522f3c63287df27b90636011845f030d06160008023000e29543f4878b045e235209ec001004623745708da9000e3bf465c9a7902d5011640380a7019e008c0038037027a011422f813b030a061e46d8adf1c5633d45708da9166a308c63b8ca119722ebc60486051ea608e407283431eba190c35c92d307063a3c3b64185800219b42808faf1ab223342de96f30e0e6f1401799650ad2220c11e413d800e04ec000866d0fee01d485186d5099a17ac39380950b3209744108f988277008c06540a78002001c06785e3022e201c05387e90f526e7a053c02308be029c65c41178002001c2f18045004600dc403810b019619b408b9c9902ca2bbcad286d500e218a4202972709f6150c3a387491581045e000866d006e50e40b28aef00e218a427d8546821735640eb8107375e1482067c0010046001c031800d1ffe22fc018810b022e117c016807d019d045e00087e9373e57d43c540cf8002018c00388bf004600c4006845f005a3d2c35380cf2ec9042e03d80070226008c8b59baf08ee2374af987bb15c2201c08580a7b4f201f6ddc8f4a8063000445f84ff1ffe003401b930f29fe117c1eb8405297e075409b4023800e1fbc01185f1027601f447c8875127e10b4053871908c200c4465860b030e478434d82d321de113c0d68e9d082101f609d807d104a41dc7fb807d104a045c46e8ae11b52242c082dbb9100d01f600381850276008c082854f00f903266d4802d18360324bb8407d8276001c09e88dd15be33d403e8023060e23fa09ec007004604ec0c281050fde04f40e38189b45e000209ec001004619ec0038e6d0276061408281170be21fbc0e38d351ed645c42e5805f095208bc0c485cd027a1a9c0c5c8dd15c235d46d48619121e5e1c607413d80020784061875303160cc44639b4d2aea04f20c5c07b00ee1a320c4c2530dfa1bd4da69b9b2cfd04162f887ef10da1c4c8b1810535561b720c2c13b030a209400b8194830b000409d800736ee005c0e3417d83661accd9f4017802e001a08bc007004604ec08b854f000217c43f7866d0d766f140b298070c5600bc115817d099a0db4a2886fd05a2329a08bc0010be21fbc08b8713025a0b44167836c822f00043369bc520d501f6000813b004617c400387ef093a062c08b8189008a23745708d751b5206340f39a2f1a6a01f44a387b700be15ac0ac85cd3772242c4128f6b095206120acc5c30dfa05620c6c13b000e008c46e8ae11b5206340e3c02d032b3fdc83b418d822e062c2f887ef10da458cab288073772242c4128713020a1b720c4c001000e04ec0c580230be21fbc33d8947287201dc0ed8ffd01f6401409e875301861a9c27d85cb22c600b423d8f4a822f062c336811703120114309854f0cda17c43f786bb02fa059437e8e9e8317098c3de4189800217c43f7866d37ae4afc4a3826902ca01c4ada95a520d665bc3894117800200dc3f785e3022d04ee01185f1000e255c09d88750515060e37b89651a2904ee0008007004604ec00885f103063bf4022807d00021fbcd178d3500be586ce2e41858c3231920c1c001000e008c09d801112ae02c446e8ae11b52060c0e3802d16e241dc35383d7030a01140c581030311062e3f79b4d27a6406c1bf8327065a017cb3f8595376906264ab81dd0dfa10420c2d7df108e62e20c1c957016221b44038031104a05aeddc890a816300040588073234d04ee01180070276054e00089570bc602c4349849d031234d43f6413b92ae178c0588945005a41dc1eb80010fde50e4349953106da6254de0840280470004003802314ea23e409d815302ae20942da802c82af085446e4153804623e40038037028f00b453a813111b904ee0788007004629d43f78123023204d66c4812f842e)) (q (ReplayFast.packedGroup 6 0x50c46f8ae1154650c457489bd15be33d439081390c1e116453a81371e96306c1eb817b0d6e0f9c01a8c01086211d41a189a7139e045a096c023007210240188a75002e04b209cc001007211640188017000e09d49de80750ae230040118409002e00b446f8ae1154650c456f8cf515ce3e140038793026e3d2c60d817b07ce0d0c10d8cac825b00b46928f4a823b1ae40cc40398002008c003803100e60ab4307845914ea005c01688db1e962b8456f8ae90d721ab435b8aa31b5233d44de9431183624341f383d7086211d401c89a7139e32342058c010686045e3d280f118922e9c33e8bc680e70004039804c822b54c4087c391071e195c21c91a081cf00b4c1840a7802e071a04bc00112ae3d540f28327065a204c241967f036a1bf409c83c7019a624a04ac001066e0f1c37e86f5211d019e4ab80150a6e17bc2c5875703ba4f4a025c0010d9e255c19b875703ba6d34025829936b6103ca23404bacee05ca01cc001261e00d6000836d06de08340558c49174e1b5c5e34031802e32ca010c6fb18b1005e47c80170046102446d8ae11b5200d40188c22802f00e401a88f9100e008c00b82ad11b62b845738adf1b52286c7158b35184630ec6508c5118ee3e5c1ef94910c0a20cc44480210ebe12b427092670d22127a010c6b90d6e0ce40b78020807300d447c8807004600e400b82ad008a30ec1ca8c64808b303460780e7182d00e6003803511f2201c01180392ff6011415688db15c22b7c5758da9143633d44be9a25166a308c6508bcf181252441ef883300960d0c85889f507964e949604045800223e443687f1039e394495f8f99388a0d14d038071050a0dc201cc03511f2201c011800737520ab446d8ae11b5200e46118c3b2a2a325201cc00110da19644bd9bc5086a41ac429850704ca57dc13e8066806b23e40228023007200d420488db021e201a01cc8f90002011401180350812236c5708da9100e00e465c9a79121a0f5c98781868073000401a8023012a0acc204800711b62b846d4943915de02ac0688cb934f224341eb803906d902560228023006a102446d8807012a23e4087409591f20004003804500fa00d44038cb9019632840538f530d4e601a03ec00100e63cccc718075110201742ad8823283a0ac4a7f8730808b23e401a8045000e01f401a80230566102446d8ae714a207040658cb90cb21f1c26f8ca118a22f3c5d78f532d521f6a03ec03500fa23e4022407d91f2008c01a8409000e032c65c807d0d4e69e47a5407d80021964de2809512f65b34315804711e24e9cb3f82612d4500d60008807004623e401a8825107a41acb0d809700fa63640ab4097800200d441e961b20d6015e069836e806b00d400388f9100e008c02b8097055a237c087cae11aea0416632997105f231da04bc86d0fe20cbcac3894b118e444c8b1405780ae00040118007020a0ab401a88f908b2201c46d8adf15d233d471589bd012e1c842058c2318a22f3c63b8c09175e18141a18f0f01ca111c01d86f71bb24b4c69f409791b62ba454c8adf1c5633d45708da91ba2201c64a8ca1207e1ab447a8fad05d22cd46118c77181220cc7ae872d06860e9459e4057800e041401a810b006a008c0038105055a23e440388db15c22b7c6e88da9147a38ac64a903f0d5a23d459a8ca118a231dc41990b9101e015c70a8097129d042e00090a310da255c205833739325ea49558aef0562017c038855f1045041600087f10ca501f6156807c806b201c47c8035004631942ff86b3194207bc62840518d66152201ac001000e23e44038023006a2094835883f00e6034c1568129021e3d2a01ac007004600d41568f95100e001c47c8023006a041402881c1055a225422c88db121e242c5708ae7058e27a46508dc7184631445e78c09175e20c41a183e9007610c421989fd23e21dbc10881f680a3008c00388f9100e1a9c3568c95000200d4436865912f64c54315805110460bec95f87b92d1e4a24038858d274e57da082c0010382008c044810f121e0f5c1b7836d015600e61068c51179e1b5c5d740358fe20cbc0e78e510e26252c2f94031987632e437d8ca08013002461d4023800e00c401a8037004629d447c84f2804732cc0038035006e00c440380230b9a23745708da93772242c4129b9f0952062a011c007006a008c0d280ca806b008c018803914ea042c01a853f0d6623746d5993a806b042c01a8105005a00e453a8023006204dc7a584550d6606cc5898116821704140118031022a000401a8105004600c4387810a806b008c01881050072240c01a4117981e253462f410591f200e601180310072041446e411588be00d2085d60f020b2b846d4936a80db0414c9d40398072008c022ca55100d00e600080310046011401c80d10cea1c3c22f88db15c236a48e1993a807300c401c960f15be33d447f4045800e00c401c97fb0046140432d8faf1ab21f1c06d81b70f766894dd7867f11b646cc5708adf047e36a467a94ab357a1bec5f74039808a00e40118031000e178c22f88db15c236a4ddc993a808b00c440381c6807300e42a78001000e008c01885e308be236c5708da932761a9c01c81bf02ca09a43368ae71f0a0da40858045121a0f5c9878cb900da1ec43dc84ff2e9e14bcd3e863480db218cdd788a136ba4722022c02334f5) (ReplayFast.packedGroup 6 0x6ddc2da893f0361002600a800911ba2b846d48f1318ca519c9cb401982fa242a004ccb3004600540048019000e005c01c880511b62b846d49737184500e600087eb046a191cbf04009803200540118009002a519c00080230032005c003882536ee201446d8039027e371c1bb8aeb12fa2b9c4f48ae11b523c4c00a8793121e160c35c8cb918462ebc4178431179e314461d89e100760c5c2c882568073006400a811e80333c4c00b8057000d005600c8015002e008c00388dd15c236a404a8a7511f202fc00080f114ea28f46d48d75104a048c0488c1b18026ddc1a188050206243c16383e9195a31245928bc718ba22ec21885ff272a465475489a714c23dfc287820d095600e204ac01911ba2b846d48095104a242cddc8f12814f3e1c11a853a812f6e0c00040958002006400a8459002e008c0039b77100a236c5708d751b523c4c63286b3272e3d2c1638177000203c40118017000e6ddc40288db15c236a480486b31e964e5c1638d750bfe099c56f8a3d197220b445d8ea908622f3c62889a71f024e548ca84ab07b6143c10680398b7207fc35a40339e2600c65708da91aea060200cc001000e00cc4128023002a005c8a1880511be2b846d48f4b121a1a9c1eb80190156510a00cc0010046005400b80072286201457f80310072025447c801900ee237c5708da9006620944868f4b0d721adc5d38ae9137a371c56f8cf515ce27a43908459012e5b2405383e7068611d44e787a5280e049461f803b1779029e0788c0d176a02b4b80409798962f245d48c7116f2300a04ac033002e2bfc00090a32626153a019c001012a008c00a8017000e450c402803111be2b846d48f4b121a1a9c1eb8033003201dc04b949d004e1a2420640978002034cde380970f0a0db204bc001228601dc4a195fb0f1e18ac03886632e5e077439f967f110e64ca03bc0011286045a019caff0a9e000404a80170062001c01180152286201446f8ae11b5200cc48683d700ee0dba04ac00101e2005c0188039000e008c00a9143100a237c56f8e2b19ea2b8457f87690f26025447c80190246306c6378c010c0a0d0c5308ba71eba039468a86f70c8654744b2849903fe1d9a04ac001002e00c40038023002a450c40288df196600cc00084d309522b9c4f4803900ee5d8465c820d179e31445d7865d113e427203bc00109a6586c2658071045e0db2019c0012bf61e243c791752b4a18cc315807117160dac2af8032807304fc0004027800218cc3178785004d00ce3a692c8806300040118015002e001c8a1880508b2236c5708ae91b5226f40188033104a3d2c81f890d0d4e1ae435b8bc1182a2c6c62183e708ea273c03b9c650c6500ce00080310046005400b80072286201446d8ae9137a2b846d48459007200cc7a5903f121a1a9c35c86b71782305458d8c4307ae0f9c23a89cf00ee52740bc863280ef000405580d1174214743354033800203c403b80310046005400b80072286201446d8ae915322b7c67a8ae11b52048c47c8c01191a1ab46b283d7058e024401995fb293a189c6e38c1b07d20d0c1fd912f0dd605c437692d323f631ba019c0f1000200540038023002e450c03b812311f2024440288db15c236a40188c8d1aca0b1c600803915d22a6456f8cf5143605e43c7820d012a18c404b8dc718360c3c01986ad06860fa416383fb225e1bbc0b8896525a642c406d82e7015205141e940978d5a05d438e927718dd02560788001000e005c01c81790f1e083401180152286201446d8ae11b5200c403b812311f232346b282c70d5a30045748a9915be38ac67a80d1171601c46e38c1b0ae200cc6378607268e06a2019c6ad06860e941f483fb091631e4283854d00661bac0b889190cad00ce1a183e90d5a28f434f80330d32037c1e488cf0496080a03bc015019500e6000801721466f1a019c8b90e5619346254031802a29d406540158002001c01180170fca00e4cd98067006200cc2a7801480972f3c3f18c50802b255c46e8adf1c560052019c001000e008c00b87e5007266cc03388dd15c235d4019805102ae3194412824e806700040118039000e005c3f299b300ce23745708da9006612d448540338002008c01c8007002e1f94cd9806711ba2b846ba8031104a1e24019814e8073001c01c8016802b00043f299b300ce023404381890b86012c00a8c77235201dc42d840703c6025c20886eb31e901de3f287892ec6029a033c001011a1f944a085a9023201da00ac08d0fca1b3c00a8067014e00a40ae885a8097012c04a4033800200cc3f287892ec666cc0468e51100200542fc913b0ae6057c37f8028806700043f28189101600043f287892ec666cc09b813900660dbc0528029355e03d409dc1b7312900ce00087e50f12586c75084c908f221dc0199b4c82733944e258298826f023404387e5035622fc72883a0814f1f943c4818912ae205437e81dd02b25cd402f408d80021f94ae5407784da01dc04687f902c1015e018854e80730004866961b0fca062402b805e80631f940c4874f235a088200bc0a70046005c0188039027229d420481368273000401c803114ea005c0168023000e04b415688df15c235d46d48c5d0d661194a698912826f00b40818f4a825b25040a4831e822f10eca6a833320d100e601180390812005c0168031025a))) (q (q (ReplayFast.packedGroup 6 0x46a463284e930be1d7475d8d550d1e068a05ec0070076018c865808c81670004003803b00c6019404640a5a1ea0ee487e4063800e00ec473914501660004031803b000e5b740529b390da630ec1dd84411749029600088d915c236a40528c952cca4c3a031c063016702cc0888120816700ec46c8ae11b52308c61d84b51b79029604680068133039c7304063800200ec00396dd00c6023605e8c3a80c700042c7930f36720f5c46c8ae11b52023201fc03f000100ee8a2800700c60aa4031800700ee000401d83370166018c05289570226102c0f285cd2dda026405f805910b62a0c02e8cab18ee314463286b3019e164c74595fb0562034c45989e51965034e000833712ae24a42e89738819f13a43ab86eb305249fc53c84a9147a17dc2cc40bf83960a946558c7719423144632810502fe35d41bd4099800202cc052803b081617340f2806312ae39e40fa812b0dd657ac3538cab166a308c5e78c77194231943ae8493017e033c2b880d307d20f9c23f833914f2211404c8aa11075034e3ae89131df62bdc5788fbb1c5e28e444491ff2bb6026459c40cf80020794b0d8535019a0af41ba80db041a42e4a37877a817f000400380cf081604ac2b086a703ca255c73c86eb0cf607d419b8825002620cc41880bf08fe5bc42c48a79230e48fc06d84df026622cc41191ad0721033e09581e512ae39e4b7689291eaa59fca249826817f0004205856118fd02ce03180070552018c01d8007013601da054cbc3077a2e8a04dc001066e255c0f296ed01361d5c36585c32c360cb47aa409b8dea2452031c00701365da400080a901361e0405280631956308c6048c7719423144058c34301b102a604d800701525da2056cba507522ffa054c0010136029401d895700c6102ce528529080e586c36585ef078e1bf422b80b12d09026e0008781065e029401d8957000e059c494809b015232ac6118c77194218140598c650d663ab40568c50816700045d78cab0f0232843df86050eba2cd419b8721112a11b485180750cda15c462884e9016661347138fa333062ad425686f706960d2452989d30b8a3dbc532811b0bba148a059c32f10c65ce4058d06b196502a6000809b0f0200ec1978167014a003420585cd1956328462880a918c9026e000878100760cbc0b380a5195631dc650809b016265c447540b180760cbc4ab8929015b1744bef409b80021efc3ae80ad065e255c49483370d7611b404d80750af61cfc62884e901622a8469e879d10c65ce42ca858b02da18ca058c7bf2bb634e4254820d0c660a5c0b1825f103200a2056c001065e0794294857b0d96586a052c007014a0aa4052803b000e01ac03b40a58076001c05280ad2ed102be5fa83a9173502b6000866503ca729429480ad0372115cb0d85ef13764ac2056c001101a14a2052c0010f020cbc01d89570112059c49480af31c61cf46558ca118ca65c4628875d0ef22aa46c180a50bfe02a63598eac814b0004c7180952de601ac04481df014a1a9c36588571f51029600081df065e15ec054840f00520294aa78e568153636c000403b800e00ec05482a8807700ec78980a9015a02140e588d915be38ac6288cab0aa23252056d5eb11b22b845748aa31532389464a88f50d5a59043958cab18ee32842be875d04f102a60008f1300761e046558b35192a31dc650875d11ea1814779819b04f1026e00080750da20cbc40484cd0c6618ac04d836b168e0a5c299825b00e21574253409b800201d436884cd0c66138c2ae98e3094e13dcc4a967b19fe59fa046c155121900ee003803b011a0aa2048cbc1074e2fea046c0010076308c00387812ed2044c0318f13367223645708da9033a015c0788aa31c4a36a46ba8cab194212d4604997118ca1d741a393a10c42628c472403b80022254003803b1e2602340c88051012201a4a8c8cfb0a9e20e404d81cb11b22b846d4890f07ae0dbc05583ff18c9026e3fd90348123000418081f506da072c7c8408dabd623645708aa31c4a01dc08981090656319203bcbaf077a2f3a034cbc1077a2e8201dc00118461e0401d9b3911b22b846ba8da91e26328464a806918a2344c63240698002638c04a87810d5a35945b883d710e2174c1b740578002197c03a94650b265b2a01dc00131c602543c0832f101213e407e803b00ee01445d780571916315c6448b1b1de62b8456f8d751b52147c0344057811a015c5b8408d811a024204ada61312902462f38871118d02364128057207d01de000865b00ea17b426680b28077000427c878131c619bc2ac8657020e59fc2f3803b019e015e57b8dd10dc900ee438809a80734ef403b401780021f940468067041266cc117885b109a2e32003c00721c2005a011ca750c0a098c80a8d9f089a036cb1794a6802f001c8a24015833e1564087400992ae02c2003cd89000e24340048015001f23e47fb400781e200040078007001229d400a8017004620940919b7711f230044028091183630cc20d834311b60f7c7cb94b515c22b7c5758da9143633d44be920307960f3485886971b8e4e944d0833913de0802007c007001229d400a80170072003c6c48018801f00040038017001200e443a9b670fca062400a8023219a017c069803b127e5694094863309966e0c007403b801229d400a8134807303c400088250246) (ReplayFast.packedGroup 6 0x29d45948c03191e31c45a086ad20be40fc6b286051c964d648a082c7167900760058009000e23e4b8b801d015a00ecbb587bf005a00049a094c11ccd0076000800b001229d400681c1003a6d7c887848d221a41ec0588360803b000400488f9005a0034d9c80cf14ea04c446c400b800200246ca800b003a567400488f900524a6200ec0010012002c31d843b29ca4ef4a6a8d95214601d400e8e693432572c02580710c4a0a34325830f2b2e250c494401d800201d402e90a30012002c31d94d5047e365406d93bd14ea0a8c00e8029221e1234886875d0c0a4c24273802f30820352014c009001600049de863b054610ec014894311f2028c1d594e933c900a6151808f11b10076000800908767322005c00101e20024003843b29ca365406d93bd06ee09d422c8a750226003407f9881077e285c005804f3666007446c8ae115be35d46d48e2b040e177c06a822d00a20204747890f105a0fa41fd401d8002365407f804f277a0034d9980db14ea319c46c8ae115be2a8c6d48e2b01060352005c001214a3ffcb3f800d0842002c3c0801d0bb613748484009800e00a400488e6808302cc6134033986a0ee45e44009800e00a40468007005202fc014800900662dfc0248263202a367c9f9870b0f725d34020914500020024dc1840911b22b846d4802900da039a020c00129fe4c3c26d96a68067000401480090066010411a8e6934320f040559b330f1e12a404490cb11b22b846ba80f8808300cc13a80091846319404490cb008100ce00080290012019408f4029800e00cc0148076812b2eec1de8b9a80b723646689648805300cc0038029055101665dc83a717e5011ec1a8bba8063300c1d38bc88053451402c807d00b6011c0198009012a22fc7ff808903ca029c01480b9100a00c446c40b98bc21fa427f84cf026500a636586f5081e00a2053c1632a9e0af204ac059008e00246558c65037a23645708d751b5232cc0a0880680fb0004b708a8280f306f4b24406b97520ef45e440598066002422f8047228a32846328cb9104e1fcc78940478066001c023807680a7065c07b40478066011c043808900020794a59404793b20002019c00700a65da40008047006609d4006809700b201ac8a2405980b24512035c0f1001210245718ae1154635d46d48c77194246a46328c5132e232e4c528827295a01e202cc001001a011c01980890cca01643f580a680b30004078800d008e09d40048409184632846328c5132e232e44138d6f26823e7c57083e90d8a2a8c2ea4047808e014e8a2800100a600240199b830bc62b8c5708d7500b232cc082880680b3225c6594053800200cc80a84391e66367cdc18089001225ec06790a300ea01f4398959700ba0eacbe4802f06de10241eb806a8067001c01991452ed200240198053012a0164d9980b911b22b845738adf1aea36a45598cf51c56081c6558c23181231dc8d48c6518a232e4c52985f295a27c474783fb01da089a05cc089012a32cc0008665046a079411288430f1e16342c984c90ea6180cb7982ab051102560008053006609d4004800718465da4632800d18a245146b78ae1154636a48048ebd01e235bc5708da915460a8c6528c9726ba12dc41380798baa4d02029c033008f022400380cf2ed100ce8a2800100a6011cd0c8009366600cc46c40538002011c6b6961b080e0f5c044800900a6037447684d3041e2094035d3412531011e04482750012308c0238c6500d6010663b914501e217f415188d915c236a46ba8aa315be62946558ca11972372c3ae8041068e2224311406bb1c6025403c873d228a0a8c63288d915c22a8ccbf4047a28a000400482a300ea022436a90a300ba00bc1658c2300d6011cb73872711b22b845518e2515be38ac5738ab31b52196463b8571175e32ac6598ca118a232e4403984d1d1e219c432819d088e2cfa035c001001a01ac0328c7718ca2b8c5708ae7154629445598cab1942314448d8cb881373e7c7ed40898012032a02cda190001012e26989eb041d00d61d48bf2801300240038035055100f687e83a720f500ee83d83a906c900d60ec803a802b02e488740098076001c004968b11cd0026000803b002a255c19b804b001200d43f2818902a6016402f885b1d16230c1e3887702766d3201ac0090076001c00a804b2d16451463b80772352319434988bf013621dc0828a6b1c5632cc01a82691e023f541c84035800222fc43b8337006a036cc4091870a0a158c37585c6806b000445f887703ca5a2c19b895707220af406680c30a0a1ebc83585632556357a004c0010076001c00a804b2d16002401e840b21460ab446c8ae11b5200d4835810a806b018c009902b0069012e000829d01120364482807910ee142438184d91e02045200ac03b000e0054b459145192a01dc349804b11b22b846ba8da901a604dc51640d380024c3c1eb961b121a359486688070025005601d8895000e034c06c890500f2136423d9145166a2f3c03b8c65077a03fc037801481b31fc46a8832f1249034eb45879b00ed018e87e83bd06c900ee003803b00c602fa067c065000102fe1d18c3a80c700ec003806311cd02f65e283b9186102ce1dc8bba80c700ec003808d000202f4059827500c622540898dfd02226ce465588d915be38ac5738ab314a21c8463b8ca118a2)) (q (ReplayFast.packedGroup 6 0x128404e9b392e2e064c9a08e67221d0016005800914ea182c002890311b22b845738adf15d236a47c28ab3153206fc02a911c800b0024305800b14ea0014daf910f011612343df810c800b00040218809360a5b9c004860b11f2064c2d886d3001629d4c8b802515ee29bc006939501560014000835500be0dd40f580fb08266202002c00101e200243888a750da6173402888f90016645c57b8a6f0c16064c012800d2e2e55549ca809306ee09d4089800702d202ec4d28a17000a0efa006cc5b0f7e3162005c001001229d4003800b001a018c84f843b29aa004400b894300c200e405181bb090e12041eb84050036201416699c104de0c0c499873f2c8a1fd404a401b81c203ba00bc001002200240058007001a427ca6a843b00c629d40348017003e428c00e8a83100a017446c962115c22b7c6d48e2b1aca006c1eb887e803f000407880070012002c006909f0022005c53a806300d21ab4a6a8095018e173400d8a7913a635d46d48ae90c3240fc46c84a9104a048c211401d8002001c006800b0012427c008801700d6428c01b8a8300a6006c4e98ae900b5006e003800b001a01a4004909f1b2a036c53a93c50ffe0ef45de4017800253544a081271c3e021400b951900ce09ba00bc00129aa428c541885b219a134c2fd4011800200240058007001a427c21d80630022250c47c80610146004c22f94e909010046003800b001a02a4004909f00c629d403486ad00223e7c035401194ea1ab46ca80db11f2049c5b88af71c5e37449e293bf17790036000800b001229d4003800d002243f401e8d95125602d406d90d5221a4f144e98ae9002e0d843f1810c802f43f40fa911d0fbe0432008c001001a002c0048a75000e006c00e8011008e01642ff86b3003e250c0f28017006220147c0979909520f5c50e972f0f1d005e00080070016006c00e8047002200240068113002d007e00080070016006c00e8047002201640048a750d6617fcd00800d0226116404880170062201494f8f810c92175c01297990d622ba400f86f1105e0fa454c833e802f29d435985ff112a005c0e58f7f003e01ba00ec00100360034005800912560074013880511b22b8456f8d751b5238ac1144027801a00247ff8d95004e5824b1795f2804f0074006800b004e06f403c8ca4804f000400580091256003400d88d915c22b7c6ba8da91c5623e40a88c8c803b000400580091256003405a8a7500360144a6a81f5026e176c0e58d811d8a3e441b6401b800200340058009000e0344b19801b2d920e9c36c401b800205d40e280d11b2a535403e82133102134c0138589094e1eac137807b0a190036000800b001229d4003800d070200f46ca892b01b603fc86a94e322190036000800700160034004801b1256011c0158a75055a23e400987f2803700040068113001611640048a75000e00740088091008e012415683ff112a006c037401d80120034089800b08b2007402485af15c236a40d0401d801200340058a75000e23e4009801d02321eec012401d801229d400595eb00490036000800b001207ec00881430002002c00481fb00220ab40038a7501221ab446c8ae11b520932005c001001229d4003800b003a003401d80af0bfe1acc0148235012e1e040568fdb0f8a33447bf8ae10952415a014c00914ea001c005800d0076007405786b32ed6026c00480291286001c006800b2ed629d401d801d015e1acc2ff88f902920d9c01680ad1d5a00d45cc40298002001c006800b2ed6002453a803b003a02bc3598f9f1fb623e44a0832f005a2dc40128af70f761efc53780ad272a013443a80ab06fe4144cdd400d801243840178097000200a40068009001600740178235009e012c071811314ea08b446c8ae11aea36a4080805709521e3c412846912164c4c081405791b22b7c7158ae715662b842e6805727ba35d41038bf518b6314c1a19149153d015e61e8c3f0d6652c2027c001046a00343dd9b33199e1e2c29d8d2b08d21654331961b00be16fc194843f35d9012e000800914ea0074028800d005200bc11a811308b2009411688d9104a20b44178ae115d21e3c6ba8da9153212a4060890f07ae0fa4b7c80ab272a2c4c62b985104665e5a017c00921c2000400680290812044c00e8459001200bc02488f9075653a40008943255262dc1b6843f087a0a141479a8b2cfd0126204800914ea68040288ae3045a009420a8f9f15c22ba4416882f03f22c7c6228da91532175c3249009046500be000800d0052102400e800b001229d4022802f01c623642e68ae101ae1acc47c83ec805f002453a8409013e01140288ae3004a10547cf8ae115ce2ba4416882f03f2325c5fe8b1f188a36a451e824315662a640a587d30ec6073425740298002003400e800b001229d447c812d035e1e040149b5f221e4374246907b06c243541a1892e80536ce40048a75005a009610a88d8803b0004005801d18ce063c0038025180100760058009000e007447c96c9004b0ea45d3401d8002002400e8073001609d422c8a750226003406880cf00ae102446c8adf15d238ac012911d221a0d8486a80d50dda036c2774025881223645748a9915be38ac5708da91546002453a802503da00a40178c6b19121bb4324402f800203c44138f9f2682047435386b707b212a42ea40298012) (q (ReplayFast.packedGroup 5 0x23e4003800b097e03c4000800b001229d40038003000a3324052800d00821acc0088033001e1eec09e80790fbe048c5db801907be2bdc77d8a6f01560dbc1c988f924da12a422e400f800e0014005800d001229d405280410d66003cbcc401181e2001c0058005001a00240018cc9002257bc02080a514ea004c00a81cb024618e443a801936ce2bdc26f8e2f27da0bf491f401580122254003800b000a00340018cc9002257bc53a80a50082044c2ba806e80270004003800b000a00340208003199202940048a750ff634d4ce09a2f0caa0f5c009939715ee38bc00b80a10029005e3db8e80802b001c0058005001a00240018cc9002257bc53a80bd28ba1f3406d93c51781004e0008005000e000c3fd800b1a6a68bc32a83d7001a002453a80a50fea0102008d1ab000100360788001000e002c00280a51992000c004814d038a53fc987813f17f2048c043823709b60f5c1aa934107b2074c476878710dd001600080030016002453a823518ce6864002800d21ba44741b08e69078217fc3ee80ab10c10036000800500066864633800914ea35b4dc183d736660314bcc40058222000e005800914ea001c0018cc9014a001400680410d6664ec57b8dd10b5d00360008003000a117c003800b014a53fc98784db01e6002c0048a751eda06fa002c005001223e4003800b0006029453a80c915c2003415688d8801b001c0058003000a010400488f9002633240528a750fe61eecaf589470f6e113423540058002001c001800911f2004c0058cc9014a29d406894ff261e02dc577822b297e0f5c097950b072203ac57b95ef01b621ec717860526824f1432082fd2bd5000e00380030016114c00440038002044c004800500ca432c008800315c62b845738adf154629445598e2b001a443c86e911d06c2443448d8023091900360058ae315c236a4204800914ea08b4022993b001a06ca001c001000a432c0328011001229d42e6837704ea044c47c82e32e2e6ce400a910f21ba0d84886848d08c613a429c8a79155e0ecc27280030c850056d9c800b0131004600080f1000a01940048a7521961734390800b0a2a182c03f82a3002235c4daf90f5221e4374086911d221a12343ae83eb15c22b9c56f8aa31f0a2acc71588891aaa112c6918d39321e12c40748845043d0046000800b0012001403f860b054601940898a7511b208b45708da9327600643598ace801b47040104005800a0034204800b001229d446c8ae11b5223e40df9298801b0014005800914ea23e400682e3367223645708d7501ce0052006c001001223e4002800b29fe4c3c01f820d07ae0e4c26d83d909ae) (ReplayFast.packedGroup 0 0x3f3000223f4c7280018012))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2449881 : (runProg 6 (evenMask 217) (s2449881,get4 s2449881 0) p2449881).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1556 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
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
  intro h44 h53 h58 h59 h63 h64 h92 h122 h125
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2449881 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z2688,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z811 1),Z3564,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1512,(R Z4072 u53 53),Z1512,Z1512⟩,(R u57 Z2072 57)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z2844,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z976,Z3724,Z976,Z976⟩,⟨(R Z1635 u92 92),Z4136,(R Z1635 u92 92),(R Z1635 u92 92)⟩,Z2270⟩,⟨⟨Z512,(R u125 (R u121 Z3149 121) 125),Z512,Z512⟩,⟨(R u71 Z1153 71),Z3899,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1780,Z2412⟩,⟨⟨(R u70 Z667 70),Z3351,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R Z1344 u59 59),Z4003,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u6 Z1924 6),Z2579⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2742,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z868,Z3602,Z868,Z868⟩,⟨Z1539,Z4088,Z1539,Z1539⟩,(R (R Z2143 u44 44) u58 58)⟩,⟨⟨Z391,(R Z2880 u64 64),Z391,Z391⟩,⟨(R (R Z1027 u5 5) u53 53),Z3775,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,⟨(R u65 Z1670 65),(R Z4152 u63 63),(R u65 Z1670 65),(R u65 Z1670 65)⟩,(R Z2301 u61 61)⟩,⟨⟨(R Z551 u44 44),(R u125 Z3239 125),(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1193,Z3926,Z1193,Z1193⟩,(R Z1823 u44 44),Z2435⟩,⟨⟨(R u7 Z703 7),Z3408,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1381,Z4024,Z1381,Z1381⟩,(R u7 Z1967 7),(R Z2618 u59 59)⟩⟩,⟨⟨⟨Z164,Z2784,Z164,Z164⟩,⟨Z900,Z3635,Z900,Z900⟩,⟨Z1571,Z4104,Z1571,Z1571⟩,(R (R Z2193 u44 44) u59 59)⟩,⟨⟨Z448,Z2901,Z448,Z448⟩,⟨(R u6 Z1073 6),Z3823,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1720,Z2343⟩,⟨⟨(R Z578 u92 92),Z3299,(R Z578 u92 92),(R Z578 u92 92)⟩,⟨(R u57 Z1226 57),Z3955,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1846,Z2469⟩,⟨⟨Z746,Z3441,Z746,Z746⟩,⟨Z1428,Z4040,Z1428,Z1428⟩,(R u71 Z2002 71),Z2650⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2805,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z931,Z3680,Z931,Z931⟩,⟨Z1601,Z4120,Z1601,Z1601⟩,Z2254⟩,⟨⟨Z480,(R (R (R Z3078 u44 44) u58 58) u64 64),Z480,Z480⟩,⟨(R u7 Z1116 7),Z3859,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1748,Z2376⟩,⟨⟨Z619,Z3316,Z619,Z619⟩,⟨(R Z1291 u58 58),Z3976,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1889,(R u57 Z2497 57)⟩,⟨⟨Z778,Z3501,Z778,Z778⟩,⟨Z1486,Z4056,Z1486,Z1486⟩,Z2039,Z2666⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2692,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z830 65),Z3570,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1520,(R Z4076 u63 63),Z1520,Z1520⟩,(R u57 Z2080 57)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z2853,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z981,Z3739,Z981,Z981⟩,⟨(R Z1639 u92 92),Z4140,(R Z1639 u92 92),(R Z1639 u92 92)⟩,Z2274⟩,⟨⟨Z521,Z3178,Z521,Z521⟩,⟨Z1163,Z3909,Z1163,Z1163⟩,Z1789,Z2416⟩,⟨⟨(R u70 Z674 70),Z3373,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R Z1348 u59 59),Z4009,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u70 Z1940 70),(R (R Z2588 u113 113) u122 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2765,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z875,Z3612,Z875,Z875⟩,⟨(R Z1556 u63 63),Z4092,(R Z1556 u63 63),(R Z1556 u63 63)⟩,Z2161⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z2887,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1041,Z3782,Z1041,Z1041⟩,⟨Z1693,Z4156,Z1693,Z1693⟩,Z2330⟩,⟨⟨Z555,Z3246,Z555,Z555⟩,⟨Z1200,Z3931,Z1200,Z1200⟩,Z1827,Z2450⟩,⟨⟨(R u71 Z714 71),Z3417,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1385,Z4028,Z1385,Z1385⟩,(R u7 Z1974 7),Z2627⟩⟩,⟨⟨⟨Z190,Z2788,Z190,Z190⟩,⟨Z907,Z3651,Z907,Z907⟩,⟨Z1576,(R Z4108 u53 53),Z1576,Z1576⟩,Z2203⟩,⟨⟨Z454,Z2909,Z454,Z454⟩,⟨(R u70 Z1086 70),Z3828,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1725,Z2351⟩,⟨⟨Z584,Z3303,Z584,Z584⟩,⟨(R u57 Z1234 57),Z3962,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1850,Z2476⟩,⟨⟨Z755,Z3465,Z755,Z755⟩,⟨Z1436,Z4044,Z1436,Z1436⟩,Z2011,Z2654⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R Z2830 u53 53) u63 63),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z939,Z3696,Z939,Z939⟩,⟨(R Z1613 u64 64),Z4124,(R Z1613 u64 64),(R Z1613 u64 64)⟩,Z2258⟩,⟨⟨Z487,(R (R (R Z3101 u92 92) u122 122) u123 123),Z487,Z487⟩,⟨(R u7 Z1124 7),Z3863,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1754,Z2380⟩,⟨⟨Z633,Z3320,Z633,Z633⟩,⟨(R Z1295 u58 58),Z3981,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R Z1900 u69 69),Z2541⟩,⟨⟨Z787,Z3512,Z787,Z787⟩,⟨Z1491,Z4060,Z1491,Z1491⟩,Z2045,Z2676⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2696,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z849,Z3577,Z849,Z849⟩,⟨Z1529,Z4080,Z1529,Z1529⟩,Z2122⟩,⟨⟨(R u1 Z373 1),Z2857,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z993,Z3758,Z993,Z993⟩,⟨(R u1 Z1649 1),Z4144,(R u1 Z1649 1),(R u1 Z1649 1)⟩,Z2278⟩,⟨⟨Z526,(R (R Z3182 u61 61) u64 64),Z526,Z526⟩,⟨Z1174,Z3915,Z1174,Z1174⟩,Z1797,Z2425⟩,⟨⟨Z686,Z3380,Z686,Z686⟩,⟨(R (R (R Z1372 u89 89) u92 92) u123 123),Z4016,(R (R (R Z1372 u89 89) u92 92) u123 123),(R (R (R Z1372 u89 89) u92 92) u123 123)⟩,(R u70 Z1947 70),(R Z2593 u122 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2770,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z882,Z3616,Z882,Z882⟩,⟨Z1562,Z4096,Z1562,Z1562⟩,(R (R Z2167 u105 105) u122 122)⟩,⟨⟨Z431,Z2891,Z431,Z431⟩,⟨(R Z1051 u69 69),Z3787,(R Z1051 u69 69),(R Z1051 u69 69)⟩,⟨Z1701,(R Z4160 u53 53),Z1701,Z1701⟩,Z2334⟩,⟨⟨Z562,(R u125 Z3253 125),Z562,Z562⟩,⟨Z1210,Z3935,Z1210,Z1210⟩,Z1833,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u71 Z723 71),Z3425,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1389,Z4032,Z1389,Z1389⟩,Z1979,(R (R Z2642 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2793,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z916,Z3656,Z916,Z916⟩,⟨Z1582,(R Z4112 u63 63),Z1582,Z1582⟩,(R (R Z2219 u105 105) u123 123)⟩,⟨⟨Z463,(R u57 Z2927 57),Z463,Z463⟩,⟨(R u70 Z1097 70),Z3833,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1733,Z2360⟩,⟨⟨(R Z601 u5 5),Z3307,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1271,Z3966,Z1271,Z1271⟩,Z1863,Z2482⟩,⟨⟨Z763,Z3473,Z763,Z763⟩,⟨(R Z1453 u61 61),Z4048,(R Z1453 u61 61),(R Z1453 u61 61)⟩,Z2019,Z2658⟩⟩,⟨⟨⟨(R u71 Z308 71),Z2835,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z948,Z3712,Z948,Z948⟩,⟨Z1621,Z4128,Z1621,Z1621⟩,Z2262⟩,⟨⟨Z496,(R u125 (R u121 Z3132 121) 125),Z496,Z496⟩,⟨(R u7 Z1130 7),Z3873,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1768,Z2386⟩,⟨⟨(R u6 Z644 6),Z3327,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R (R (R Z1319 u89 89) u92 92) u122 122),Z3987,(R (R (R Z1319 u89 89) u92 92) u122 122),(R (R (R Z1319 u89 89) u92 92) u122 122)⟩,Z1905,Z2551⟩,⟨⟨Z792,Z3521,Z792,Z792⟩,⟨Z1496,Z4064,Z1496,Z1496⟩,Z2054,Z2680⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u125 Z2728 125),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z858,Z3589,Z858,Z858⟩,⟨Z1534,Z4084,Z1534,Z1534⟩,(R (R Z2138 u44 44) u58 58)⟩,⟨⟨(R u1 Z382 1),Z2863,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R Z1001 u92 92),Z3762,(R Z1001 u92 92),(R Z1001 u92 92)⟩,⟨(R u1 Z1656 1),(R Z4148 u53 53),(R u1 Z1656 1),(R u1 Z1656 1)⟩,(R Z2297 u61 61)⟩,⟨⟨Z532,(R u125 Z3187 125),Z532,Z532⟩,⟨Z1184,Z3922,Z1184,Z1184⟩,Z1806,Z2431⟩,⟨⟨(R u7 Z695 7),Z3386,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1377,Z4020,Z1377,Z1377⟩,Z1952,Z2610⟩⟩,⟨⟨⟨Z141,Z2780,Z141,Z141⟩,⟨Z892,Z3620,Z892,Z892⟩,⟨Z1566,Z4100,Z1566,Z1566⟩,Z2185⟩,⟨⟨Z440,Z2896,Z440,Z440⟩,⟨(R u6 Z1060 6),Z3816,(R u6 Z1060 6),(R u6 Z1060 6)⟩,⟨Z1710,(R Z4164 u63 63),Z1710,Z1710⟩,Z2339⟩,⟨⟨(R Z574 u92 92),Z3295,(R Z574 u92 92),(R Z574 u92 92)⟩,⟨Z1215,Z3939,Z1215,Z1215⟩,Z1837,Z2465⟩,⟨⟨(R u71 Z732 71),Z3434,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1393,Z4036,Z1393,Z1393⟩,(R u71 Z1994 71),(R (R Z2646 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2800,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z925,Z3663,Z925,Z925⟩,⟨Z1587,Z4116,Z1587,Z1587⟩,Z2250⟩,⟨⟨Z472,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z472,Z472⟩,⟨(R u70 Z1103 70),Z3840,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1743,Z2369⟩,⟨⟨Z610,Z3311,Z610,Z610⟩,⟨Z1277,Z3971,Z1277,Z1277⟩,Z1880,Z2486⟩,⟨⟨Z771,Z3495,Z771,Z771⟩,⟨Z1482,Z4052,Z1482,Z1482⟩,Z2033,Z2662⟩⟩,⟨⟨⟨(R u71 Z312 71),Z2839,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z965,Z3718,Z965,Z965⟩,⟨Z1628,Z4132,Z1628,Z1628⟩,Z2266⟩,⟨⟨Z504,(R u125 (R u121 Z3142 121) 125),Z504,Z504⟩,⟨(R u71 Z1146 71),Z3877,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1774,Z2395⟩,⟨⟨(R u6 Z651 6),Z3335,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1330,Z3995,Z1330,Z1330⟩,(R u6 Z1918 6),(R Z2562 u58 58)⟩,⟨⟨(R u1 Z802 1),Z3546,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1502,Z4068,Z1502,Z1502⟩,Z2062,Z2684⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2689,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z814,Z3566,Z814,Z814⟩,⟨Z1513,Z4073,Z1513,Z1513⟩,(R u57 Z2074 57)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z2845,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z977,Z3733,Z977,Z977⟩,⟨(R Z1636 u92 92),Z4137,(R Z1636 u92 92),(R Z1636 u92 92)⟩,Z2271⟩,⟨⟨Z513,(R u125 (R u121 Z3150 121) 125),Z513,Z513⟩,⟨(R u71 Z1155 71),Z3903,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1783,Z2413⟩,⟨⟨(R u70 Z668 70),Z3352,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1345 u59 59),(R Z4005 u53 53),(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u6 Z1925 6),Z2580⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z2749 u113 113),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z870,Z3606,Z870,Z870⟩,⟨Z1540,(R Z4089 u63 63),Z1540,Z1540⟩,Z2154⟩,⟨⟨(R u65 Z396 65),(R Z2881 u64 64),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1034,Z3776,Z1034,Z1034⟩,⟨(R u65 Z1673 65),(R Z4153 u53 53),(R u65 Z1673 65),(R u65 Z1673 65)⟩,(R Z2302 u61 61)⟩,⟨⟨(R Z552 u44 44),(R u125 Z3240 125),(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1194,Z3927,Z1194,Z1194⟩,(R Z1824 u44 44),Z2437⟩,⟨⟨(R u7 Z704 7),Z3412,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1382,Z4025,Z1382,Z1382⟩,(R u7 Z1968 7),(R Z2619 u59 59)⟩⟩,⟨⟨⟨Z187,Z2785,Z187,Z187⟩,⟨Z902,Z3641,Z902,Z902⟩,⟨Z1572,Z4105,Z1572,Z1572⟩,(R (R Z2194 u44 44) u59 59)⟩,⟨⟨Z450,Z2906,Z450,Z450⟩,⟨(R u6 Z1074 6),Z3824,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1721,Z2345⟩,⟨⟨(R Z579 u92 92),Z3300,(R Z579 u92 92),(R Z579 u92 92)⟩,⟨(R u57 Z1229 57),Z3957,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1847,Z2470⟩,⟨⟨Z749,Z3445,Z749,Z749⟩,⟨Z1429,Z4041,Z1429,Z1429⟩,(R u71 Z2003 71),Z2651⟩⟩,⟨⟨⟨(R u7 Z286 7),Z2806,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z933,Z3689,Z933,Z933⟩,⟨(R Z1609 u64 64),Z4121,(R Z1609 u64 64),(R Z1609 u64 64)⟩,Z2255⟩,⟨⟨Z481,Z3095,Z481,Z481⟩,⟨(R u7 Z1118 7),Z3860,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1749,Z2377⟩,⟨⟨(R Z627 u69 69),Z3317,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1292 u58 58),(R Z3977 u63 63),(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1890,(R u57 Z2502 57)⟩,⟨⟨Z781,Z3508,Z781,Z781⟩,⟨Z1487,Z4057,Z1487,Z1487⟩,Z2040,Z2667⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2693,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z840 u89 89) u113 113),Z3572,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1522,Z4077,Z1522,Z1522⟩,(R u57 Z2081 57)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z2854,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z983,Z3746,Z983,Z983⟩,⟨Z1640,Z4141,Z1640,Z1640⟩,Z2275⟩,⟨⟨Z522,(R (R (R Z3179 u58 58) u61 61) u64 64),Z522,Z522⟩,⟨Z1168,Z3910,Z1168,Z1168⟩,Z1794,Z2418⟩,⟨⟨(R u70 Z676 70),Z3375,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1365,(R Z4013 u63 63),Z1365,Z1365⟩,(R u70 Z1941 70),(R (R Z2589 u113 113) u122 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2766,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z876,Z3613,Z876,Z876⟩,⟨(R Z1558 u63 63),Z4093,(R Z1558 u63 63),(R Z1558 u63 63)⟩,(R (R Z2164 u105 105) u122 122)⟩,⟨⟨Z421,Z2888,Z421,Z421⟩,⟨Z1043,Z3783,Z1043,Z1043⟩,⟨Z1695,(R Z4157 u63 63),Z1695,Z1695⟩,Z2331⟩,⟨⟨Z557,Z3247,Z557,Z557⟩,⟨Z1202,Z3932,Z1202,Z1202⟩,Z1828,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R u71 Z717 71),Z3420,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1386,Z4029,Z1386,Z1386⟩,(R u7 Z1976 7),Z2630⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2790,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z909,Z3652,Z909,Z909⟩,⟨Z1578,Z4109,Z1578,Z1578⟩,Z2205⟩,⟨⟨Z457,Z2910,Z457,Z457⟩,⟨(R u70 Z1089 70),Z3829,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1727,Z2356⟩,⟨⟨Z590,Z3304,Z590,Z590⟩,⟨(R u57 Z1235 57),Z3963,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1851,Z2477⟩,⟨⟨Z758,Z3469,Z758,Z758⟩,⟨(R Z1450 u61 61),Z4045,(R Z1450 u61 61),(R Z1450 u61 61)⟩,Z2013,Z2655⟩⟩,⟨⟨⟨(R u7 Z296 7),(R (R Z2832 u53 53) u63 63),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z942,Z3707,Z942,Z942⟩,⟨Z1615,Z4125,Z1615,Z1615⟩,Z2259⟩,⟨⟨Z490,(R (R (R Z3102 u92 92) u122 122) u123 123),Z490,Z490⟩,⟨(R u7 Z1126 7),Z3864,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1758,Z2382⟩,⟨⟨(R u6 Z638 6),Z3321,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1312,Z3983,Z1312,Z1312⟩,(R Z1901 u69 69),Z2545⟩,⟨⟨Z789,Z3514,Z789,Z789⟩,⟨Z1492,Z4061,Z1492,Z1492⟩,Z2048,Z2677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2697,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z852,Z3578,Z852,Z852⟩,⟨Z1530,Z4081,Z1530,Z1530⟩,Z2124⟩,⟨⟨(R u1 Z376 1),Z2858,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z996,Z3759,Z996,Z996⟩,⟨(R u1 Z1650 1),Z4145,(R u1 Z1650 1),(R u1 Z1650 1)⟩,Z2280⟩,⟨⟨Z527,(R (R Z3183 u58 58) u61 61),Z527,Z527⟩,⟨Z1176,Z3917,Z1176,Z1176⟩,Z1798,Z2427⟩,⟨⟨(R u7 Z688 7),Z3382,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R (R Z1373 u92 92) u123 123),Z4017,(R (R Z1373 u92 92) u123 123),(R (R Z1373 u92 92) u123 123)⟩,(R u70 Z1949 70),Z2594⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2771,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z884,Z3617,Z884,Z884⟩,⟨Z1563,(R Z4097 u53 53),Z1563,Z1563⟩,(R (R Z2168 u105 105) u122 122)⟩,⟨⟨Z433,Z2892,Z433,Z433⟩,⟨(R Z1053 u69 69),Z3789,(R Z1053 u69 69),(R Z1053 u69 69)⟩,⟨Z1704,(R (R Z4161 u53 53) u63 63),Z1704,Z1704⟩,Z2335⟩,⟨⟨Z564,(R Z3262 u123 123),Z564,Z564⟩,⟨Z1212,Z3936,Z1212,Z1212⟩,Z1834,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u71 Z726 71),Z3427,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1390,Z4033,Z1390,Z1390⟩,(R u71 Z1988 71),(R Z2643 u113 113)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2794,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z919,Z3658,Z919,Z919⟩,⟨Z1583,Z4113,Z1583,Z1583⟩,(R (R Z2220 u105 105) u123 123)⟩,⟨⟨Z466,(R u57 Z2928 57),Z466,Z466⟩,⟨(R u70 Z1099 70),Z3835,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1736,Z2362⟩,⟨⟨(R Z602 u5 5),Z3308,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1272,Z3967,Z1272,Z1272⟩,(R (R Z1875 u5 5) u53 53),Z2483⟩,⟨⟨Z766,Z3479,Z766,Z766⟩,⟨(R Z1454 u61 61),Z4049,(R Z1454 u61 61),(R Z1454 u61 61)⟩,Z2022,Z2659⟩⟩,⟨⟨⟨(R u71 Z309 71),Z2836,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z950,Z3713,Z950,Z950⟩,⟨Z1622,Z4129,Z1622,Z1622⟩,Z2263⟩,⟨⟨Z500,(R u125 (R u121 Z3136 121) 125),Z500,Z500⟩,⟨(R u71 Z1139 71),Z3874,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1769,Z2387⟩,⟨⟨(R u6 Z647 6),Z3328,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R (R Z1320 u89 89) u122 122),Z3989,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u6 Z1909 6),Z2553⟩,⟨⟨(R u1 Z795 1),Z3522,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1497,Z4065,Z1497,Z1497⟩,Z2059,Z2681⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2729,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z860,Z3591,Z860,Z860⟩,⟨Z1535,(R Z4085 u53 53),Z1535,Z1535⟩,(R (R Z2140 u44 44) u58 58)⟩,⟨⟨(R u1 Z383 1),Z2869,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R Z1002 u92 92),Z3763,(R Z1002 u92 92),(R Z1002 u92 92)⟩,⟨(R u1 Z1658 1),Z4149,(R u1 Z1658 1),(R u1 Z1658 1)⟩,Z2298⟩,⟨⟨Z535,Z3199,Z535,Z535⟩,⟨Z1186,Z3923,Z1186,Z1186⟩,Z1812,Z2432⟩,⟨⟨(R u7 Z697 7),Z3388,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1378,Z4021,Z1378,Z1378⟩,Z1958,Z2613⟩⟩,⟨⟨⟨Z161,Z2781,Z161,Z161⟩,⟨Z894,Z3627,Z894,Z894⟩,⟨Z1567,(R Z4101 u63 63),Z1567,Z1567⟩,Z2188⟩,⟨⟨Z442,Z2897,Z442,Z442⟩,⟨(R u6 Z1063 6),Z3817,(R u6 Z1063 6),(R u6 Z1063 6)⟩,⟨Z1715,Z4165,Z1715,Z1715⟩,Z2340⟩,⟨⟨Z575,Z3296,Z575,Z575⟩,⟨(R u57 Z1220 57),Z3947,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1839,Z2466⟩,⟨⟨Z735,Z3436,Z735,Z735⟩,⟨Z1394,Z4037,Z1394,Z1394⟩,(R u71 Z1997 71),Z2647⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2801,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z926,Z3665,Z926,Z926⟩,⟨Z1595,Z4117,Z1595,Z1595⟩,Z2251⟩,⟨⟨Z474,(R (R (R Z3074 u58 58) u59 59) u64 64),Z474,Z474⟩,⟨Z1105,Z3841,Z1105,Z1105⟩,Z1744,Z2371⟩,⟨⟨Z612,Z3312,Z612,Z612⟩,⟨Z1280,Z3972,Z1280,Z1280⟩,Z1881,Z2487⟩,⟨⟨Z772,Z3496,Z772,Z772⟩,⟨Z1483,Z4053,Z1483,Z1483⟩,Z2034,Z2663⟩⟩,⟨⟨⟨(R u71 Z313 71),Z2840,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z973,Z3719,Z973,Z973⟩,⟨Z1629,Z4133,Z1629,Z1629⟩,Z2267⟩,⟨⟨Z506,(R u125 (R u121 Z3143 121) 125),Z506,Z506⟩,⟨(R u71 Z1148 71),Z3878,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1775,(R Z2406 u63 63)⟩,⟨⟨(R u6 Z653 6),Z3337,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1336,Z3997,Z1336,Z1336⟩,(R u6 Z1920 6),(R Z2563 u58 58)⟩,⟨⟨(R u1 Z804 1),Z3547,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1508,Z4069,Z1508,Z1508⟩,Z2063,Z2685⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2690,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z821 65),Z3568,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1518,Z4074,Z1518,Z1518⟩,(R u57 Z2076 57)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z2849,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z978,Z3735,Z978,Z978⟩,⟨Z1637,Z4138,Z1637,Z1637⟩,Z2272⟩,⟨⟨Z516,(R u125 Z3155 125),Z516,Z516⟩,⟨(R u71 Z1156 71),Z3905,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1784,Z2414⟩,⟨⟨(R u70 Z670 70),Z3353,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1346 u59 59),(R Z4006 u53 53),(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u70 Z1935 70),Z2583⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2753,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z872,Z3610,Z872,Z872⟩,⟨Z1545,Z4090,Z1545,Z1545⟩,Z2156⟩,⟨⟨(R u65 Z399 65),(R Z2884 u64 64),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1035,Z3778,Z1035,Z1035⟩,⟨(R u65 Z1679 65),Z4154,(R u65 Z1679 65),(R u65 Z1679 65)⟩,(R Z2324 u105 105)⟩,⟨⟨(R Z553 u44 44),(R u125 Z3241 125),(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1196,(R Z3929 u53 53),Z1196,Z1196⟩,(R Z1825 u44 44),Z2439⟩,⟨⟨(R u7 Z706 7),Z3413,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1383,Z4026,Z1383,Z1383⟩,(R u7 Z1971 7),(R Z2620 u59 59)⟩⟩,⟨⟨⟨Z188,Z2786,Z188,Z188⟩,⟨Z903,Z3642,Z903,Z903⟩,⟨Z1573,Z4106,Z1573,Z1573⟩,(R (R Z2195 u44 44) u59 59)⟩,⟨⟨Z451,Z2907,Z451,Z451⟩,⟨(R u6 Z1076 6),Z3825,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1722,Z2346⟩,⟨⟨Z580,Z3301,Z580,Z580⟩,⟨(R u57 Z1231 57),Z3959,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1848,Z2471⟩,⟨⟨Z751,Z3446,Z751,Z751⟩,⟨Z1431,Z4042,Z1431,Z1431⟩,(R u71 Z2004 71),Z2652⟩⟩,⟨⟨⟨(R u7 Z287 7),Z2812,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z935,Z3690,Z935,Z935⟩,⟨(R Z1610 u64 64),(R Z4122 u63 63),(R Z1610 u64 64),(R Z1610 u64 64)⟩,Z2256⟩,⟨⟨Z484,(R (R Z3099 u122 122) u123 123),Z484,Z484⟩,⟨(R u7 Z1120 7),Z3861,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1751,Z2378⟩,⟨⟨(R Z628 u69 69),Z3318,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1293 u58 58),(R Z3978 u63 63),(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1892,(R u57 Z2503 57)⟩,⟨⟨Z784,Z3509,Z784,Z784⟩,⟨Z1488,(R Z4058 u53 53),Z1488,Z1488⟩,Z2042,Z2674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2694,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z845,Z3574,Z845,Z845⟩,⟨Z1525,Z4078,Z1525,Z1525⟩,(R u57 Z2083 57)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z2855,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z984,Z3756,Z984,Z984⟩,⟨(R u1 Z1644 1),(R Z4142 u53 53),(R u1 Z1644 1),(R u1 Z1644 1)⟩,Z2276⟩,⟨⟨Z524,(R (R (R Z3180 u58 58) u61 61) u64 64),Z524,Z524⟩,⟨Z1170,Z3911,Z1170,Z1170⟩,Z1795,Z2419⟩,⟨⟨(R u70 Z677 70),Z3376,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R (R (R Z1370 u89 89) u92 92) u123 123),(R Z4014 u63 63),(R (R (R Z1370 u89 89) u92 92) u123 123),(R (R (R Z1370 u89 89) u92 92) u123 123)⟩,(R u70 Z1944 70),(R (R Z2591 u113 113) u122 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2767,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z878,Z3614,Z878,Z878⟩,⟨(R Z1559 u63 63),Z4094,(R Z1559 u63 63),(R Z1559 u63 63)⟩,(R Z2165 u105 105)⟩,⟨⟨Z424,Z2889,Z424,Z424⟩,⟨Z1045,Z3784,Z1045,Z1045⟩,⟨Z1696,(R Z4158 u53 53),Z1696,Z1696⟩,Z2332⟩,⟨⟨Z558,(R u125 Z3251 125),Z558,Z558⟩,⟨Z1204,Z3933,Z1204,Z1204⟩,Z1830,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u71 Z720 71),Z3422,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1387,Z4030,Z1387,Z1387⟩,(R u7 Z1977 7),Z2639⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2791,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z911,Z3653,Z911,Z911⟩,⟨Z1579,Z4110,Z1579,Z1579⟩,Z2214⟩,⟨⟨Z459,Z2911,Z459,Z459⟩,⟨(R u70 Z1091 70),Z3830,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1730,Z2357⟩,⟨⟨Z596,Z3305,Z596,Z596⟩,⟨Z1269,Z3964,Z1269,Z1269⟩,Z1852,Z2478⟩,⟨⟨Z760,Z3470,Z760,Z760⟩,⟨(R Z1451 u61 61),Z4046,(R Z1451 u61 61),(R Z1451 u61 61)⟩,Z2016,Z2656⟩⟩,⟨⟨⟨(R u7 Z297 7),Z2833,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z945,Z3708,Z945,Z945⟩,⟨Z1616,Z4126,Z1616,Z1616⟩,Z2260⟩,⟨⟨Z493,(R (R Z3103 u92 92) u123 123),Z493,Z493⟩,⟨(R u7 Z1127 7),Z3866,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1760,Z2383⟩,⟨⟨(R u6 Z641 6),Z3323,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R (R (R Z1317 u89 89) u92 92) u122 122),Z3985,(R (R (R Z1317 u89 89) u92 92) u122 122),(R (R (R Z1317 u89 89) u92 92) u122 122)⟩,(R Z1902 u69 69),Z2547⟩,⟨⟨Z790,Z3515,Z790,Z790⟩,⟨Z1493,(R Z4062 u63 63),Z1493,Z1493⟩,Z2049,Z2678⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2698,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z854,Z3579,Z854,Z854⟩,⟨Z1531,Z4082,Z1531,Z1531⟩,Z2126⟩,⟨⟨(R u1 Z377 1),Z2859,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R Z998 u92 92),Z3760,(R Z998 u92 92),(R Z998 u92 92)⟩,⟨(R u1 Z1653 1),(R Z4146 u63 63),(R u1 Z1653 1),(R u1 Z1653 1)⟩,Z2281⟩,⟨⟨Z528,(R (R Z3184 u58 58) u64 64),Z528,Z528⟩,⟨Z1178,Z3919,Z1178,Z1178⟩,Z1799,Z2429⟩,⟨⟨(R u7 Z691 7),Z3384,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R (R Z1374 u89 89) u123 123),Z4018,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u70 Z1950 70),Z2597⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z2776 u53 53),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z886,Z3618,Z886,Z886⟩,⟨Z1564,Z4098,Z1564,Z1564⟩,(R Z2169 u122 122)⟩,⟨⟨Z434,Z2893,Z434,Z434⟩,⟨(R Z1055 u69 69),Z3791,(R Z1055 u69 69),(R Z1055 u69 69)⟩,⟨Z1705,Z4162,Z1705,Z1705⟩,Z2336⟩,⟨⟨Z566,Z3291,Z566,Z566⟩,⟨Z1213,(R Z3937 u63 63),Z1213,Z1213⟩,Z1835,Z2463⟩,⟨⟨(R u71 Z729 71),Z3430,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1391,Z4034,Z1391,Z1391⟩,(R u71 Z1991 71),(R (R Z2644 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2796,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z921,Z3660,Z921,Z921⟩,⟨Z1584,Z4114,Z1584,Z1584⟩,(R Z2221 u123 123)⟩,⟨⟨Z468,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z468,Z468⟩,⟨(R u70 Z1100 70),Z3837,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1741,Z2366⟩,⟨⟨Z607,Z3309,Z607,Z607⟩,⟨Z1274,(R Z3969 u53 53),Z1274,Z1274⟩,(R (R Z1876 u5 5) u53 53),Z2484⟩,⟨⟨Z768,Z3488,Z768,Z768⟩,⟨(R Z1475 u89 89),Z4050,(R Z1475 u89 89),(R Z1475 u89 89)⟩,Z2025,Z2660⟩⟩,⟨⟨⟨(R u71 Z310 71),Z2837,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z951,Z3715,Z951,Z951⟩,⟨Z1623,Z4130,Z1623,Z1623⟩,Z2264⟩,⟨⟨Z501,(R u125 (R u121 Z3137 121) 125),Z501,Z501⟩,⟨(R u71 Z1142 71),Z3875,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1772,Z2389⟩,⟨⟨(R u6 Z648 6),Z3331,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R (R Z1321 u92 92) u122 122),Z3991,(R (R Z1321 u92 92) u122 122),(R (R Z1321 u92 92) u122 122)⟩,(R u6 Z1912 6),Z2557⟩,⟨⟨(R u1 Z798 1),Z3524,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1499,Z4066,Z1499,Z1499⟩,Z2060,Z2682⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u125 Z2734 125),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z863,Z3593,Z863,Z863⟩,⟨Z1536,Z4086,Z1536,Z1536⟩,(R (R Z2141 u44 44) u58 58)⟩,⟨⟨(R u1 Z385 1),Z2871,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R Z1003 u92 92),Z3764,(R Z1003 u92 92),(R Z1003 u92 92)⟩,⟨(R u1 Z1659 1),Z4150,(R u1 Z1659 1),(R u1 Z1659 1)⟩,(R Z2299 u61 61)⟩,⟨⟨Z538,Z3200,Z538,Z538⟩,⟨Z1187,Z3924,Z1187,Z1187⟩,(R Z1820 u44 44),Z2433⟩,⟨⟨(R u7 Z700 7),Z3390,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1379,Z4022,Z1379,Z1379⟩,(R u7 Z1962 7),(R Z2615 u59 59)⟩⟩,⟨⟨⟨Z162,Z2782,Z162,Z162⟩,⟨Z896,Z3629,Z896,Z896⟩,⟨Z1569,Z4102,Z1569,Z1569⟩,(R (R Z2191 u44 44) u59 59)⟩,⟨⟨Z443,Z2899,Z443,Z443⟩,⟨(R u6 Z1067 6),Z3818,(R u6 Z1067 6),(R u6 Z1067 6)⟩,⟨Z1716,(R Z4166 u63 63),Z1716,Z1716⟩,Z2341⟩,⟨⟨(R Z576 u92 92),Z3297,(R Z576 u92 92),(R Z576 u92 92)⟩,⟨(R u57 Z1223 57),Z3950,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1840,Z2467⟩,⟨⟨Z739,Z3437,Z739,Z739⟩,⟨Z1395,Z4038,Z1395,Z1395⟩,(R u71 Z1999 71),Z2648⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2803,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z928,Z3666,Z928,Z928⟩,⟨Z1598,(R Z4118 u53 53),Z1598,Z1598⟩,Z2252⟩,⟨⟨Z477,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z477,Z477⟩,⟨Z1110,Z3854,Z1110,Z1110⟩,Z1745,Z2372⟩,⟨⟨Z613,Z3313,Z613,Z613⟩,⟨Z1281,Z3973,Z1281,Z1281⟩,Z1883,(R u57 Z2490 57)⟩,⟨⟨Z775,Z3498,Z775,Z775⟩,⟨Z1484,Z4054,Z1484,Z1484⟩,Z2035,Z2664⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z2841,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z974,Z3721,Z974,Z974⟩,⟨Z1633,Z4134,Z1633,Z1633⟩,Z2268⟩,⟨⟨Z507,(R u125 (R u121 Z3144 121) 125),Z507,Z507⟩,⟨(R u71 Z1150 71),Z3879,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1777,Z2409⟩,⟨⟨(R u70 Z661 70),Z3339,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1339,Z3999,Z1339,Z1339⟩,(R u6 Z1921 6),(R Z2565 u58 58)⟩,⟨⟨(R u1 Z806 1),Z3550,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1509,Z4070,Z1509,Z1509⟩,(R u57 Z2067 57),Z2686⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2691,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z824 65),Z3569,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1519,Z4075,Z1519,Z1519⟩,(R u57 Z2078 57)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z2850,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z980,Z3737,Z980,Z980⟩,⟨(R Z1638 u92 92),(R Z4139 u63 63),(R Z1638 u92 92),(R Z1638 u92 92)⟩,Z2273⟩,⟨⟨Z519,Z3158,Z519,Z519⟩,⟨Z1158,Z3907,Z1158,Z1158⟩,Z1786,Z2415⟩,⟨⟨(R u70 Z673 70),Z3372,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1347 u59 59),Z4007,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u70 Z1938 70),Z2586⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2764,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z873,Z3611,Z873,Z873⟩,⟨Z1546,Z4091,Z1546,Z1546⟩,Z2158⟩,⟨⟨(R u65 Z405 65),(R Z2885 u64 64),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1037,Z3780,Z1037,Z1037⟩,⟨(R (R Z1687 u105 105) u113 113),Z4155,(R (R Z1687 u105 105) u113 113),(R (R Z1687 u105 105) u113 113)⟩,Z2329⟩,⟨⟨Z554,Z3245,Z554,Z554⟩,⟨Z1198,(R Z3930 u53 53),Z1198,Z1198⟩,Z1826,Z2444⟩,⟨⟨Z709,Z3415,Z709,Z709⟩,⟨Z1384,(R Z4027 u53 53),Z1384,Z1384⟩,(R u7 Z1973 7),Z2626⟩⟩,⟨⟨⟨Z189,Z2787,Z189,Z189⟩,⟨Z905,Z3644,Z905,Z905⟩,⟨Z1575,Z4107,Z1575,Z1575⟩,Z2201⟩,⟨⟨Z453,Z2908,Z453,Z453⟩,⟨(R u6 Z1077 6),Z3827,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1724,Z2348⟩,⟨⟨Z583,Z3302,Z583,Z583⟩,⟨(R u57 Z1232 57),Z3961,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1849,Z2475⟩,⟨⟨Z752,Z3462,Z752,Z752⟩,⟨Z1434,(R Z4043 u53 53),Z1434,Z1434⟩,Z2005,Z2653⟩⟩,⟨⟨⟨(R u7 Z292 7),Z2813,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z937,Z3691,Z937,Z937⟩,⟨(R Z1612 u64 64),Z4123,(R Z1612 u64 64),(R Z1612 u64 64)⟩,Z2257⟩,⟨⟨Z486,(R (R (R Z3100 u92 92) u122 122) u123 123),Z486,Z486⟩,⟨(R u7 Z1122 7),Z3862,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1752,Z2379⟩,⟨⟨(R Z630 u69 69),Z3319,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R Z1294 u58 58),Z3979,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1895,(R Z2511 u53 53)⟩,⟨⟨Z786,Z3510,Z786,Z786⟩,⟨Z1490,Z4059,Z1490,Z1490⟩,Z2043,Z2675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2695,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z847,Z3575,Z847,Z847⟩,⟨Z1526,Z4079,Z1526,Z1526⟩,Z2117⟩,⟨⟨(R u1 Z370 1),Z2856,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z990,Z3757,Z990,Z990⟩,⟨(R u1 Z1647 1),Z4143,(R u1 Z1647 1),(R u1 Z1647 1)⟩,Z2277⟩,⟨⟨Z525,(R (R (R Z3181 u58 58) u61 61) u64 64),Z525,Z525⟩,⟨Z1172,Z3913,Z1172,Z1172⟩,Z1796,Z2421⟩,⟨⟨(R u70 Z679 70),Z3378,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R (R (R Z1371 u89 89) u92 92) u123 123),Z4015,(R (R (R Z1371 u89 89) u92 92) u123 123),(R (R (R Z1371 u89 89) u92 92) u123 123)⟩,(R u70 Z1946 70),(R (R Z2592 u113 113) u122 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2768,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z880,Z3615,Z880,Z880⟩,⟨Z1561,Z4095,Z1561,Z1561⟩,(R (R Z2166 u105 105) u122 122)⟩,⟨⟨Z425,Z2890,Z425,Z425⟩,⟨Z1048,Z3786,Z1048,Z1048⟩,⟨Z1698,(R Z4159 u53 53),Z1698,Z1698⟩,Z2333⟩,⟨⟨Z560,(R u125 Z3252 125),Z560,Z560⟩,⟨Z1207,Z3934,Z1207,Z1207⟩,Z1831,(R Z2459 u64 64)⟩,⟨⟨(R u71 Z721 71),Z3424,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1388,(R Z4031 u63 63),Z1388,Z1388⟩,(R u7 Z1978 7),(R (R Z2641 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2792,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z913,Z3654,Z913,Z913⟩,⟨Z1581,Z4111,Z1581,Z1581⟩,(R (R Z2217 u105 105) u123 123)⟩,⟨⟨Z460,(R u57 Z2926 57),Z460,Z460⟩,⟨(R u70 Z1095 70),Z3831,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1731,Z2359⟩,⟨⟨Z599,Z3306,Z599,Z599⟩,⟨Z1270,Z3965,Z1270,Z1270⟩,Z1854,Z2479⟩,⟨⟨Z761,Z3472,Z761,Z761⟩,⟨(R Z1452 u61 61),(R Z4047 u63 63),(R Z1452 u61 61),(R Z1452 u61 61)⟩,Z2017,Z2657⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z2834,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z947,Z3710,Z947,Z947⟩,⟨Z1617,(R Z4127 u53 53),Z1617,Z1617⟩,Z2261⟩,⟨⟨Z495,(R (R Z3104 u92 92) u122 122),Z495,Z495⟩,⟨(R u7 Z1129 7),Z3868,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1763,Z2384⟩,⟨⟨(R u6 Z642 6),Z3324,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R (R (R Z1318 u89 89) u92 92) u122 122),Z3986,(R (R (R Z1318 u89 89) u92 92) u122 122),(R (R (R Z1318 u89 89) u92 92) u122 122)⟩,(R Z1903 u69 69),Z2548⟩,⟨⟨Z791,Z3517,Z791,Z791⟩,⟨Z1494,Z4063,Z1494,Z1494⟩,Z2051,Z2679⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2699,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z856,Z3582,Z856,Z856⟩,⟨Z1532,Z4083,Z1532,Z1532⟩,Z2135⟩,⟨⟨(R u1 Z379 1),Z2862,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z999 u92 92),Z3761,(R Z999 u92 92),(R Z999 u92 92)⟩,⟨(R u1 Z1655 1),Z4147,(R u1 Z1655 1),(R u1 Z1655 1)⟩,Z2283⟩,⟨⟨Z529,(R u125 Z3186 125),Z529,Z529⟩,⟨Z1181,Z3921,Z1181,Z1181⟩,Z1800,Z2430⟩,⟨⟨(R u7 Z694 7),Z3385,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1376,Z4019,Z1376,Z1376⟩,(R u70 Z1951 70),Z2606⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z2778 u53 53),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z889,Z3619,Z889,Z889⟩,⟨Z1565,Z4099,Z1565,Z1565⟩,Z2170⟩,⟨⟨Z437,Z2895,Z437,Z437⟩,⟨Z1057,Z3792,Z1057,Z1057⟩,⟨Z1707,Z4163,Z1707,Z1707⟩,Z2337⟩,⟨⟨Z568,Z3294,Z568,Z568⟩,⟨Z1214,(R Z3938 u63 63),Z1214,Z1214⟩,Z1836,Z2464⟩,⟨⟨(R u71 Z730 71),Z3433,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1392,Z4035,Z1392,Z1392⟩,(R u71 Z1993 71),(R Z2645 u123 123)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2797,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z924,Z3661,Z924,Z924⟩,⟨Z1586,Z4115,Z1586,Z1586⟩,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨Z469,Z3052,Z469,Z469⟩,⟨(R u70 Z1102 70),Z3839,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1742,Z2368⟩,⟨⟨Z609,Z3310,Z609,Z609⟩,⟨Z1275,(R Z3970 u53 53),Z1275,Z1275⟩,Z1879,Z2485⟩,⟨⟨Z769,Z3491,Z769,Z769⟩,⟨Z1481,Z4051,Z1481,Z1481⟩,Z2028,Z2661⟩⟩,⟨⟨⟨(R u71 Z311 71),Z2838,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z952,Z3716,Z952,Z952⟩,⟨Z1627,(R Z4131 u63 63),Z1627,Z1627⟩,Z2265⟩,⟨⟨Z503,(R u125 (R u121 Z3138 121) 125),Z503,Z503⟩,⟨(R u71 Z1144 71),Z3876,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1773,Z2393⟩,⟨⟨(R u6 Z650 6),Z3333,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1322,Z3993,Z1322,Z1322⟩,(R u6 Z1915 6),Z2560⟩,⟨⟨(R u1 Z800 1),Z3545,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨Z1500,Z4067,Z1500,Z1500⟩,Z2061,Z2683⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u125 Z2735 125),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z866,Z3596,Z866,Z866⟩,⟨Z1537,Z4087,Z1537,Z1537⟩,(R Z2142 u58 58)⟩,⟨⟨(R u1 Z386 1),Z2875,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1004,Z3767,Z1004,Z1004⟩,⟨Z1661,Z4151,Z1661,Z1661⟩,(R Z2300 u61 61)⟩,⟨⟨(R Z550 u44 44),(R Z3210 u122 122),(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1191,Z3925,Z1191,Z1191⟩,(R Z1821 u44 44),Z2434⟩,⟨⟨(R u7 Z701 7),Z3403,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1380,Z4023,Z1380,Z1380⟩,(R u7 Z1965 7),(R Z2616 u59 59)⟩⟩,⟨⟨⟨Z163,Z2783,Z163,Z163⟩,⟨Z898,Z3632,Z898,Z898⟩,⟨Z1570,Z4103,Z1570,Z1570⟩,(R Z2192 u44 44)⟩,⟨⟨Z446,Z2900,Z446,Z446⟩,⟨(R u6 Z1069 6),Z3820,(R u6 Z1069 6),(R u6 Z1069 6)⟩,⟨Z1718,(R Z4167 u63 63),Z1718,Z1718⟩,Z2342⟩,⟨⟨(R Z577 u92 92),Z3298,(R Z577 u92 92),(R Z577 u92 92)⟩,⟨(R u57 Z1225 57),Z3953,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1841,Z2468⟩,⟨⟨Z745,Z3439,Z745,Z745⟩,⟨Z1396,Z4039,Z1396,Z1396⟩,(R u71 Z2000 71),Z2649⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2804,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z929,Z3670,Z929,Z929⟩,⟨Z1599,Z4119,Z1599,Z1599⟩,Z2253⟩,⟨⟨Z478,(R (R (R Z3076 u44 44) u58 58) u59 59),Z478,Z478⟩,⟨(R u7 Z1113 7),Z3858,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1746,Z2374⟩,⟨⟨Z618,Z3314,Z618,Z618⟩,⟨Z1283,Z3974,Z1283,Z1283⟩,Z1884,(R u57 Z2496 57)⟩,⟨⟨Z777,Z3500,Z777,Z777⟩,⟨Z1485,Z4055,Z1485,Z1485⟩,Z2038,Z2665⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z2843,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z975,Z3722,Z975,Z975⟩,⟨(R Z1634 u92 92),(R Z4135 u53 53),(R Z1634 u92 92),(R Z1634 u92 92)⟩,Z2269⟩,⟨⟨Z510,(R u125 (R u121 Z3148 121) 125),Z510,Z510⟩,⟨(R u71 Z1152 71),Z3881,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1778,Z2410⟩,⟨⟨(R u70 Z664 70),Z3341,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1343,Z4001,Z1343,Z1343⟩,(R u6 Z1923 6),(R Z2567 u58 58)⟩,⟨⟨(R u1 Z808 1),Z3563,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1510,Z4071,Z1510,Z1510⟩,(R u57 Z2070 57),Z2687⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2449881 ok2449881)
