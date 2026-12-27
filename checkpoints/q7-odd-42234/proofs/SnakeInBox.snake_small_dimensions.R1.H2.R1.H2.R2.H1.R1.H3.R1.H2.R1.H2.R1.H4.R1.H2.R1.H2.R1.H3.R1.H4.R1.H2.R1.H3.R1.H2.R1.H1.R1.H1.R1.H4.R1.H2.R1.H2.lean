import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2477701 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 138548666662936) (lf 1204357) (lf 1204357)) (lf 66524279136309) (lf 53332287332377) (lf 68726792364093)) (node (node (lf 99516071190675) (lf 139652607492186) (lf 99516071190675) (lf 99516071190675)) (lf 139101174472877) (lf 9298167940976811344076) (lf 3227927)) (node (lf 85837127663781805736280084) (lf 111063963566275) (lf 195720049893444) (lf 3342687)) (node (lf 1333122667527872520) (lf 15906513101) (lf 8523735143) (lf 12885991488))) (node (node (node (lf 145138219352073) (lf 105565196386356) (lf 145138219352073) (lf 145138219352073)) (lf 106115288719541) (lf 16711950553) (lf 115457101795695841518534718)) (node (lf 100615985504407) (lf 106115691405471) (lf 123710025195727) (lf 3309873)) (node (lf 4228112411) (lf 1630403) (lf 1071984270166769830) (lf 3359083)) (node (lf 8560118009301034107016) (lf 14966989007) (lf 7047094321) (lf 12886007872))) (node (node (node (lf 253969) (lf 136351656640566) (lf 253969) (lf 253969)) (lf 136902151184553) (lf 120960977551514) (lf 141304224751841)) (node (lf 101715631349911) (lf 9371810785588751548574) (lf 1843297) (lf 3211583)) (node (lf 53328528777241) (lf 15638143173) (lf 16712016103) (lf 3252619)) (node (lf 1369129474381381648) (lf 15101206733) (lf 2072757) (lf 12215001142))) (node (node (node (lf 401425) (lf 126456722931776) (lf 401425) (lf 401425)) (lf 68723570810909) (lf 68725718556749) (lf 3383707)) (node (lf 102814874558611) (lf 106115691323553) (lf 141302345490653) (lf 3162443)) (node (lf 99517413531813) (lf 119860593516738) (lf 8389501005) (lf 3539325)) (node (lf 1499191) (lf 14832836821) (lf 13872496543862660726840) (lf 16644186232)))) (node (node (node (node (lf 1597587) (lf 12483625000) (lf 1597587) (lf 1597587)) (lf 66524279136297) (lf 1777877) (lf 1711436585126035516)) (node (node (lf 117110136316053) (lf 138553498501216) (lf 117110136316053) (lf 117110136316053)) (lf 9298023808194401697948) (lf 9298154428528259072156) (lf 3490073)) (node (lf 14832345243) (lf 178127595208773) (lf 1062977070777794724) (lf 3490145)) (node (lf 92919941079177) (lf 8707854109071898132676) (lf 140203773452495) (lf 15301910628))) (node (node (node (lf 630801) (lf 125356405981236) (lf 630801) (lf 630801)) (lf 106115288719529) (lf 1794139) (lf 140203773386943)) (node (lf 12282159251) (lf 140200686117047) (lf 17114603743) (lf 3473717)) (node (lf 10805829787) (lf 1892551) (lf 66527500755045) (lf 3285391)) (node (lf 12684992677) (lf 16040714443) (lf 1657385142991847472) (lf 15301927012))) (node (node (node (lf 1433745) (lf 14228602964) (lf 1433745) (lf 1433745)) (lf 9150449853405299277976) (lf 68725987057755) (lf 1157564759124410592)) (node (lf 88520954912905) (lf 1581121) (lf 53332690018385) (lf 3375425)) (node (lf 87046201075363972919820304) (lf 1044949476048404616) (lf 136904835899561) (lf 3449251)) (node (lf 797232803100295312) (lf 48933972369477) (lf 1135043460841767092) (lf 12886089792))) (node (node (node (lf 1450129) (lf 119860995244116) (lf 1450129) (lf 1450129)) (lf 106115557187765) (lf 123709890977997) (lf 3195149)) (node (lf 120409073901723) (lf 141300197728441) (lf 123709890961569) (lf 3178833)) (node (lf 1026915284316102788) (lf 5436448837) (lf 139104127590605) (lf 3441023)) (node (lf 105015777091751) (lf 990910679573102740) (lf 17249018041) (lf 17046839422)))) (node (node (node (node (lf 1351813) (lf 123156577386536) (lf 1351813) (lf 1351813)) (lf 66524816023605) (lf 16711950553) (lf 1153060608667254972)) (node (node (lf 7822230220957885309060) (lf 138553766936676) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 35738356211743) (lf 69825498701915) (lf 3440925)) (node (lf 12684861589) (lf 125907840311491) (lf 1612353544764842054) (lf 3424613)) (node (lf 128105521160359) (lf 7449747535) (lf 131407076245678) (lf 17046741118))) (node (node (node (lf 1679505) (lf 139650057355316) (lf 1679505) (lf 1679505)) (lf 136901614297257) (lf 104576584816600607743361050) (lf 1153061708313116862)) (node (lf 84628054252200188107210772) (lf 105015911309471) (lf 14967070927) (lf 3408183)) (node (lf 10671579287) (lf 15503843527) (lf 66527500754985) (lf 3457393)) (node (lf 12819243183) (lf 8781650092566125297862) (lf 1007699) (lf 17046757502))) (node (node (node (lf 1695879) (lf 15436562534) (lf 1695879) (lf 1695879)) (lf 104466222637210) (lf 51133398294557) (lf 1157563659344150720)) (node (lf 7969714099905612644488) (lf 35738356162593) (lf 53332555735073) (lf 3522881)) (node (lf 106113677893785) (lf 1663051) (lf 7449976907) (lf 3187075)) (node (lf 1387141674337476628) (lf 46734814781461) (lf 8523800679) (lf 14630920282))) (node (node (node (lf 10403111059) (lf 136353669906516) (lf 10403111059) (lf 10403111059)) (lf 103916399665325) (lf 139103053766869) (lf 3326221)) (node (lf 981886983952629915) (lf 9445602264933595545776) (lf 9445746397716005191840) (lf 3424597)) (node (lf 127005338443943) (lf 7315497029) (lf 130307430383788) (lf 1106053)) (node (lf 104465954168982) (lf 14899937478) (lf 1153058409375531192) (lf 12483493912)))) (node (node (node (node (lf 1368199) (lf 138549740404776) (lf 1368199) (lf 1368199)) (lf 35737953443865) (lf 16711884953) (lf 14093884496544902529086)) (node (node (lf 152835740385303) (lf 139653412798566) (lf 152835740385303) (lf 152835740385303)) (lf 1432179870104207390) (lf 69825364451407) (lf 3408169)) (node (lf 1302559) (lf 8412670172895966150788) (lf 131407143297191) (lf 3408231)) (node (lf 8560118009301034123428) (lf 6375989319) (lf 7449976913) (lf 11275395112))) (node (node (node (lf 1417373) (lf 119858981978166) (lf 1417373) (lf 1417373)) (lf 101716973658265) (lf 122060556427466) (lf 141304359002305)) (node (lf 88520954929301) (lf 140200551833775) (lf 140202699612319) (lf 3178813)) (node (lf 14966579351) (lf 14027382921) (lf 8121032745) (lf 3391859)) (node (lf 16040583343) (lf 12396644407632502292496) (lf 2040021) (lf 11275477032))) (node (node (node (lf 927837191354318982) (lf 116561118134336) (lf 927837191354318982) (lf 927837191354318982)) (lf 1548349) (lf 68725987057749) (lf 3449251)) (node (lf 7969822190145161560200) (lf 11806208974138999439392) (lf 12986944728738600452128) (lf 3342661)) (node (lf 7084274890716363292816) (lf 120410282221763) (lf 1024109) (lf 3416479)) (node (lf 1387141674337476628) (lf 12544200349672429731908) (lf 66527500640313) (lf 15302008932))) (node (node (node (lf 46731190542357) (lf 125358956118106) (lf 46731190542357) (lf 46731190542357)) (lf 139100906021021) (lf 139103322218709) (lf 3260687)) (node (lf 6241394717) (lf 9445602263833815416992) (lf 1876069) (lf 3359067)) (node (lf 1035923583082487942) (lf 14832738507) (lf 1040495) (lf 11275378728)) (node (lf 1515577) (lf 122060287819926) (lf 1040507) (lf 123155503644696))))) (node (node (node (node (node (lf 1597573) (lf 139648178307096) (lf 1597573) (lf 1597573)) (lf 35737953558569) (lf 66526426865689) (lf 1711436586065690716)) (node (node (lf 117108257235091) (lf 125359358771296) (lf 117108257235091) (lf 117108257235091)) (lf 139101174472861) (lf 8265136760400524181660) (lf 3375385)) (node (lf 10805813403) (lf 1613893) (lf 195720318328900) (lf 3375457)) (node (lf 10920940896786848227336) (lf 14832738501) (lf 7449927759) (lf 14228168788))) (node (node (node (lf 11342651529) (lf 116560312827956) (lf 11342651529) (lf 11342651529)) (lf 101717107974313) (lf 15101272217) (lf 141304358887647)) (node (lf 10671562903) (lf 140200686117051) (lf 140202833862875) (lf 3375413)) (node (lf 4228112407) (lf 15503777987) (lf 130857387475110) (lf 3391851)) (node (lf 11879686309) (lf 16040730831) (lf 1657385143260479568) (lf 14228185172))) (node (node (node (lf 647185) (lf 138550679928886) (lf 647185) (lf 647185)) (lf 136902151184537) (lf 122060489179290) (lf 141304224751809)) (node (lf 119307817394327) (lf 9371810785588751483038) (lf 53332690051161) (lf 3277119)) (node (lf 53330676293661) (lf 15637979273) (lf 136904835915945) (lf 3375481)) (node (lf 106114751783085) (lf 1008921229322190992) (lf 1876181) (lf 1523729))) (node (node (node (lf 663569) (lf 136352327729216) (lf 663569) (lf 663569)) (lf 1423172670715232284) (lf 68725718556701) (lf 3178761)) (node (lf 120409073885339) (lf 141300197744817) (lf 123710025113761) (lf 3195211)) (node (lf 125905692598437) (lf 1679437) (lf 8389501029) (lf 3359103)) (node (lf 1396180759832100919) (lf 119311307415701) (lf 1693419987324829752) (lf 16912449553)))) (node (node (node (node (lf 106662426886276) (lf 105564391079976) (lf 106662426886276) (lf 106662426886276)) (lf 66524279136281) (lf 16711885013) (lf 17249050845)) (node (node (lf 6641530511650192507012) (lf 139653010145376) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 9298010295745849426076) (lf 9298167940976408625308) (lf 3522841)) (node (lf 10805813397) (lf 13758931139) (lf 1892455) (lf 3514795)) (node (lf 101716705222823) (lf 1695823) (lf 140203773452463) (lf 15436128358))) (node (node (node (lf 147339658625040) (lf 126455917625396) (lf 147339658625040) (lf 147339658625040)) (lf 106115288719513) (lf 51133398278219) (lf 140754603065566)) (node (lf 12282224791) (lf 140200686117039) (lf 15101321375) (lf 3506485)) (node (lf 10805829783) (lf 13893165251) (lf 57731273498665) (lf 3375473)) (node (lf 15906349229) (lf 14966972615) (lf 1657384043480219696) (lf 15436144742))) (node (node (node (lf 1695889) (lf 14631256154) (lf 1695889) (lf 1695889)) (lf 105016045559963) (lf 53332555816989) (lf 1157564759124410560)) (node (lf 101715094446217) (lf 35738356260921) (lf 53332689952801) (lf 3408193)) (node (lf 106113677910169) (lf 1044953874094915720) (lf 15638241449) (lf 3473785)) (node (lf 864788446912544912) (lf 48933972369429) (lf 8523817079) (lf 14227767313))) (node (node (node (lf 1712273) (lf 123159530176596) (lf 1712273) (lf 1712273)) (lf 106115557187757) (lf 139103322218715) (lf 3244301)) (node (lf 120409073868947) (lf 141300197728433) (lf 123709890896033) (lf 3244369)) (node (lf 1026919682362613892) (lf 6241787981) (lf 139104127590573) (lf 3473791)) (node (lf 101717107859607) (lf 14967054487) (lf 16712016089) (lf 92369177608216)))) (node (node (node (node (lf 1613957) (lf 125355600674856) (lf 1613957) (lf 1613957)) (lf 31339638497305) (lf 15101272217) (lf 2089087)) (node (node (lf 1237015) (lf 139653278580836) (lf 1237015) (lf 1237015)) (lf 69823350956087) (lf 53332690034719) (lf 3178785)) (node (lf 14832345237) (lf 14295867589) (lf 13208400242012188368966) (lf 3457381)) (node (lf 128104984289445) (lf 5302214727) (lf 139654017433774) (lf 1105937))) (node (node (node (lf 1286277) (lf 12483739702) (lf 1286277) (lf 1286277)) (lf 136901614297241) (lf 122610379350171) (lf 140203706269886)) (node (lf 84628054252196339615170568) (lf 140200551866551) (lf 17114587355) (lf 3424567)) (node (lf 12819095707) (lf 15637995717) (lf 8121032805) (lf 3482023)) (node (lf 16040468655) (lf 1712209) (lf 203417839386706) (lf 10200743953))) (node (node (node (lf 1433759) (lf 16644522104) (lf 1433759) (lf 1433759)) (lf 104466222637210) (lf 68725718605901) (lf 3219847)) (node (lf 7969822190145161576596) (lf 11806208975238779568176) (lf 53332287299617) (lf 3547567)) (node (lf 123705863938201) (lf 6107553867) (lf 1630370142700273738) (lf 3219847)) (node (lf 169328817668149) (lf 51133264076869) (lf 8523800631) (lf 15033171985))) (node (node (node (lf 84672462880915) (lf 138552693194836) (lf 84672462880915) (lf 84672462880915)) (lf 103916399665309) (lf 121510733455517) (lf 3162383)) (node (lf 2214830107) (lf 9445602264933595545760) (lf 9445746397716005126304) (lf 3473749)) (node (lf 127005875314855) (lf 7315628109) (lf 138554371571884) (lf 1089553)) (node (lf 101167352037526) (lf 122060287819926) (lf 8523849851) (lf 105563317338136)))) (node (node (node (node (lf 1630343) (lf 139649252048936) (lf 1630343) (lf 1630343)) (lf 66524816023593) (lf 15101272277) (lf 14093884496544902398014)) (node (node (lf 87421443301523) (lf 138555109113976) (lf 87421443301523) (lf 87421443301523)) (lf 1432213955031851038) (lf 69825364451359) (lf 3457321)) (node (lf 2214846491) (lf 1630279) (lf 130857454854342) (lf 3424615)) (node (lf 8560081976655523119240) (lf 7449862223) (lf 7449747505) (lf 12080701492))) (node (node (node (lf 1679517) (lf 123157516910646) (lf 1679517) (lf 1679517)) (lf 136901614280873) (lf 999920078253801626) (lf 141304358969569)) (node (lf 84122774184073) (lf 140200551833759) (lf 17114587343) (lf 3277117)) (node (lf 14966841503) (lf 15638143175) (lf 136904835916005) (lf 3424627)) (node (lf 1071961176731410598) (lf 14027448525) (lf 2039989) (lf 12080021521))) (node (node (node (lf 1187857) (lf 119859653066816) (lf 1187857) (lf 1187857)) (lf 35738221977629) (lf 53332555767837) (lf 3482023)) (node (lf 1269787) (lf 141300197744829) (lf 12986944728738332016672) (lf 3162439)) (node (lf 8264866511433774596240) (lf 120410416439491) (lf 893005) (lf 3441021)) (node (lf 103916265447573) (lf 12544200349672429731860) (lf 1693419988264484952) (lf 15435874321))) (node (node (node (lf 46732801155093) (lf 126458467762266) (lf 46732801155093) (lf 46732801155093)) (lf 106115557138605) (lf 139103322218701) (lf 3293455)) (node (lf 4093878293) (lf 13356277955) (lf 1603340847951945796) (lf 3391835)) (node (lf 1035927981531652230) (lf 15906480331) (lf 8523735143) (lf 12080685108)) (node (lf 35737953558581) (lf 14899789974) (lf 8523833435) (lf 125354526933016))))) (node (node (node (node (node (lf 1204359) (lf 98967321215016) (lf 1204359) (lf 1204359)) (lf 35737953558553) (lf 66526963769369) (lf 1711436586065690684)) (node (node (lf 99516339658901) (lf 126458870415456) (lf 99516339658901) (lf 99516339658901)) (lf 7084401006900703232156) (lf 9298167940976811344028) (lf 3408153)) (node (lf 10537361557) (lf 55531042086981) (lf 15906709733) (lf 3408225)) (node (lf 97318121824421) (lf 15906480325) (lf 8523735119) (lf 14630821978))) (node (node (node (lf 6198790635083801870468) (lf 119858847760436) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 101717107974297) (lf 136904298930329) (lf 141304358887615)) (node (lf 12282175639) (lf 106115691372719) (lf 123710025195679) (lf 3391797)) (node (lf 6375596055) (lf 1695943) (lf 1908841) (lf 3441003)) (node (lf 12685025453) (lf 13893198023) (lf 1657385143260479536) (lf 14630838362))) (node (node (node (lf 148439304486928) (lf 139650191573046) (lf 148439304486928) (lf 148439304486928)) (lf 136901614182553) (lf 1810525) (lf 141304224555201)) (node (lf 119307280507017) (lf 9371810785588483047582) (lf 53332690051153) (lf 3309887)) (node (lf 53330676293657) (lf 1044953874766020804) (lf 15638257833) (lf 3408249)) (node (lf 106114751783081) (lf 6107603027) (lf 1876149) (lf 1523857))) (node (node (node (lf 1187977) (lf 138551351017536) (lf 1187977) (lf 1187977)) (lf 1423205656265465884) (lf 105180088500219139439820828) (lf 3211529)) (node (lf 102815008776339) (lf 141300197744801) (lf 141302345490593) (lf 3293515)) (node (lf 125906229469349) (lf 5167996997) (lf 7315693645) (lf 3383707)) (node (lf 11437512784544570728470) (lf 14832804037) (lf 17249018089) (lf 16912621692)))) (node (node (node (node (lf 1122437) (lf 116559507521576) (lf 1122437) (lf 1122437)) (lf 35737953542185) (lf 14564368537) (lf 141304224653533)) (node (node (lf 7822122132367603810436) (lf 126459138850916) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 9298023808193998979228) (lf 1826911) (lf 3195163)) (node (lf 12684894365) (lf 14295802051) (lf 13208400242012188368966) (lf 3375461)) (node (lf 97318121824393) (lf 5436465223) (lf 139654017630414) (lf 16644087928))) (node (node (node (lf 1286289) (lf 136351522422836) (lf 1286289) (lf 1286289)) (lf 136902151184567) (lf 104576584825608357357961290) (lf 140754603065534)) (node (lf 6715326495144419672198) (lf 140200686117023) (lf 140202833862863) (lf 3522869)) (node (lf 12819112095) (lf 127007486173379) (lf 8121032807) (lf 3408241)) (node (lf 1062952877965025444) (lf 16040714439) (lf 1007735) (lf 16644104312))) (node (node (node (lf 1302663) (lf 15033909344) (lf 1302663) (lf 1302663)) (lf 104466222637210) (lf 51133398294605) (lf 1157564759124213952)) (node (lf 119309428007061) (lf 35738356260913) (lf 53332555800657) (lf 3440961)) (node (lf 123705863954585) (lf 1044953874766020744) (lf 16712016041) (lf 3506553)) (node (lf 864788446912512144) (lf 51132995625029) (lf 8121147495) (lf 14228267092))) (node (node (node (lf 10134659219) (lf 125358553464916) (lf 10134659219) (lf 10134659219)) (lf 106115557187741) (lf 123709890977949) (lf 3260685)) (node (lf 837756402579759250) (lf 141300197728417) (lf 9445746397716005191888) (lf 3375445)) (node (lf 1026919682631049348) (lf 7315529805) (lf 138554371768524) (lf 3506559)) (node (lf 105015642742935) (lf 14564253847) (lf 16712016057) (lf 98966247473176)))) (node (node (node (node (lf 1122439) (lf 126455112319016) (lf 1122439) (lf 1122439)) (lf 66524279119913) (lf 2040025) (lf 69826438225983)) (node (node (lf 30238650343447) (lf 136354877866086) (lf 30238650343447) (lf 30238650343447)) (lf 69823350956063) (lf 69825498701903) (lf 3211553)) (node (lf 14832607389) (lf 15369609413) (lf 1612353545167495238) (lf 3539301)) (node (lf 128105521225897) (lf 6375989323) (lf 1144045712428351662) (lf 1187975))) (node (node (node (lf 1417349) (lf 105565330604086) (lf 1417349) (lf 1417349)) (lf 106115288703145) (lf 121510733373595) (lf 141304359002361)) (node (lf 84628054252200188107210760) (lf 140200551866543) (lf 14967070879) (lf 3473719)) (node (lf 14966579355) (lf 13356277897) (lf 7047258153) (lf 3539313)) (node (lf 12819226791) (lf 6510223439) (lf 2072825) (lf 10201735192))) (node (node (node (lf 1695903) (lf 16912957564) (lf 1695903) (lf 1695903)) (lf 12617998490) (lf 68725718605853) (lf 3350935)) (node (lf 7969822186296669536392) (lf 11806208975238779568160) (lf 12986944728738600517712) (lf 3178821)) (node (lf 123708011454621) (lf 1486237360290627659) (lf 1941613) (lf 3375485)) (node (lf 1387141674337476628) (lf 51133264076821) (lf 7986798647) (lf 15033573472))) (node (node (node (lf 1220629) (lf 139652204838996) (lf 1220629) (lf 1220629)) (lf 139100906021045) (lf 139103053766861) (lf 3211535)) (node (lf 1946378261) (lf 9445602264933595480224) (lf 9445746397715736690848) (lf 3490133)) (node (lf 127005875364007) (lf 14027432139) (lf 1957999) (lf 1187973)) (node (lf 855785096552431766) (lf 14899937430) (lf 1024123) (lf 116558433779736)))) (node (node (node (node (lf 1122313) (lf 100067638165556) (lf 1122313) (lf 1122313)) (lf 66524816023577) (lf 16711885013) (lf 14093884496544365527102)) (node (node (lf 100615582834835) (lf 139654620758136) (lf 100615582834835) (lf 100615582834835)) (lf 106115691405495) (lf 12913153249393756454942) (lf 3522857)) (node (lf 4228128799) (lf 21878128711) (lf 130857454854310) (lf 3457383)) (node (lf 8560118005452542083208) (lf 14027448523) (lf 7315726417) (lf 12214919222))) (node (node (node (lf 1679533) (lf 125356540198966) (lf 1679533) (lf 1679533)) (lf 136901614280857) (lf 122060556427418) (lf 141304358969537)) (node (lf 101715094462613) (lf 7084410014100092207262) (lf 17114587295) (lf 3309885)) (node (lf 1318945) (lf 15637995657) (lf 15638257893) (lf 3473779)) (node (lf 1450033) (lf 123709085573325) (lf 2072805) (lf 12080783412))) (node (node (node (lf 139273) (lf 123158187999296) (lf 139273) (lf 139273)) (lf 68723839311925) (lf 68725987057741) (lf 3514795)) (node (lf 155033153011739) (lf 106115691389089) (lf 12986944727638820388896) (lf 3227975)) (node (lf 8265006124671624773776) (lf 113263389532354) (lf 8389501029) (lf 3473789)) (node (lf 103915996881045) (lf 12544200348022960848916) (lf 1693419988264484920) (lf 15436226662))) (node (node (node (lf 46732801187861) (lf 136354072559706) (lf 46732801187861) (lf 46732801187861)) (lf 106115557138589) (lf 139103322218653) (lf 3326223)) (node (lf 6241361941) (lf 13624713411) (lf 195720318353509) (lf 3277149)) (node (lf 1384489) (lf 14027432133) (lf 7449927759) (lf 12214902838)) (node (lf 31339772813353) (lf 1777753) (lf 1007707) (lf 126454038577176))))) (node (node (node (node (node (lf 1597575) (lf 100066832859176) (lf 1597575) (lf 1597575)) (lf 66524816023607) (lf 15101272277) (lf 1711436586065559612)) (node (node (lf 117108525703317) (lf 136354475212896) (lf 117108525703317) (lf 117108525703317)) (lf 9298023808194401697964) (lf 9298167940976811278492) (lf 3424537)) (node (lf 12684861595) (lf 178126521466949) (lf 15638241477) (lf 3440993)) (node (lf 101716168335525) (lf 15906611405) (lf 69826438291535) (lf 15033475168))) (node (node (node (lf 237585) (lf 123157382692916) (lf 237585) (lf 237585)) (lf 136901614297269) (lf 16711884953) (lf 141304358756543)) (node (lf 10671546515) (lf 106115691372703) (lf 15101321423) (lf 3424565)) (node (lf 6375858207) (lf 15503843527) (lf 7047274597) (lf 3457387)) (node (lf 15906250925) (lf 14966972619) (lf 1657385143260282928) (lf 15033491552))) (node (node (node (lf 1302673) (lf 12886425664) (lf 1302673) (lf 1302673)) (lf 9150418326558640242840) (lf 53332555817045) (lf 141303956119745)) (node (lf 119309428007063) (lf 9371806279240076607646) (lf 53332690051105) (lf 3350935)) (node (lf 87045020344130017658339344) (lf 972891882010476680) (lf 16712016101) (lf 3424633)) (node (lf 106114751766697) (lf 1744981) (lf 1745077) (lf 12885426193))) (node (node (node (lf 1319057) (lf 139650862661696) (lf 1319057) (lf 1319057)) (lf 1423205656064065564) (lf 123709890978005) (lf 3178765)) (node (lf 120407194820755) (lf 106115557171377) (lf 141302345474265) (lf 3342667)) (node (lf 810742502202318980) (lf 6241755211) (lf 8389501005) (lf 3408255)) (node (lf 1396180759429439510) (lf 121510330671253) (lf 17249018073) (lf 17046683665)))) (node (node (node (node (lf 1220741) (lf 119858042454056) (lf 1220741) (lf 1220741)) (lf 35737953542169) (lf 1843417) (lf 141304224522429)) (node (node (lf 7822230220957683957892) (lf 136354743648356) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1564735) (lf 53332690034767) (lf 3277083)) (node (lf 14832378013) (lf 15369543875) (lf 1612353545167503463) (lf 3391845)) (node (lf 101716168335497) (lf 6376005711) (lf 139654017630382) (lf 16912523388))) (node (node (node (lf 1417361) (lf 138550545711156) (lf 1417361) (lf 1417361)) (lf 101717107875993) (lf 104576584825608357357961242) (lf 140754602934462)) (node (lf 1253401) (lf 105015911309487) (lf 140202833862815) (lf 3359031)) (node (lf 14966595743) (lf 15503777987) (lf 7047274537) (lf 3441009)) (node (lf 11879702695) (lf 16040845519) (lf 974931) (lf 16912539772))) (node (node (node (lf 1433735) (lf 15302344804) (lf 1433735) (lf 1433735)) (lf 12752224443) (lf 68725718605909) (lf 1157564758855778496)) (node (lf 6789122479188201341064) (lf 35738356260897) (lf 53332555800609) (lf 3473729)) (node (lf 123708011454623) (lf 1044953874766004360) (lf 1117020816129425576) (lf 3539321)) (node (lf 1482805) (lf 51132995624981) (lf 8121147447) (lf 14630469649))) (node (node (node (lf 10403094675) (lf 126458065109076) (lf 10403094675) (lf 10403094675)) (lf 139101174472891) (lf 121510733455565) (lf 3293453)) (node (lf 981871590655615122) (lf 7121298999747529801888) (lf 8302034753247350751392) (lf 3391829)) (node (lf 100617059377319) (lf 6241755205) (lf 138554371768492) (lf 3539327)) (node (lf 104465954168998) (lf 14966907031) (lf 16711884985) (lf 100065759117336)))) (node (node (node (node (lf 1237127) (lf 136350717116456) (lf 1237127) (lf 1237127)) (lf 66524279119897) (lf 1777817) (lf 14093884496544902529118)) (node (node (lf 152834129723415) (lf 138553901154406) (lf 152834129723415) (lf 152834129723415)) (lf 69823216672799) (lf 69825498701855) (lf 3277089)) (node (lf 8117414157133615939732) (lf 15369674949) (lf 131407277777063) (lf 3359079)) (node (lf 6789194545579406164104) (lf 7449731147) (lf 7449976937) (lf 10201653272))) (node (node (node (lf 1679493) (lf 116560447045686) (lf 1679493) (lf 1679493)) (lf 106115288703129) (lf 122610245001371) (lf 141304359002337)) (node (lf 84628054252200188107194376) (lf 140200551866527) (lf 140202699612367) (lf 3522871)) (node (lf 12819095703) (lf 15638077639) (lf 66527500738601) (lf 3359091)) (node (lf 16040452263) (lf 6510223437) (lf 2040037) (lf 11274616849))) (node (node (node (lf 1695919) (lf 17047175294) (lf 1695919) (lf 1695919)) (lf 12752216218) (lf 53332555767885) (lf 3416479)) (node (lf 7969822190145161576584) (lf 11806208975238511067168) (lf 12986944728738600517664) (lf 3227973)) (node (lf 123708011454617) (lf 120410416455883) (lf 893029) (lf 3391869)) (node (lf 169328549208084) (lf 48933972254741) (lf 2039929) (lf 15301640209))) (node (node (node (lf 29139004497941) (lf 123159932829786) (lf 29139004497941) (lf 29139004497941)) (lf 139100906021037) (lf 139103053766813) (lf 3244303)) (node (lf 4093911069) (lf 9445602264933327044768) (lf 9445746396616225063072) (lf 3539285)) (node (lf 819750800968704134) (lf 13758980293) (lf 909415) (lf 10201636888)) (node (lf 104465886920854) (lf 14497136790) (lf 8389615707) (lf 119856968712216)))) (node (node (node (node (lf 145137145610249) (lf 12483723316) (lf 145137145610249) (lf 145137145610249)) (lf 66524279021593) (lf 14564368537) (lf 14093884494345342271550)) (node (node (lf 10268893331) (lf 139654889193596) (lf 10268893331) (lf 10268893331)) (lf 106115691405487) (lf 15101321435) (lf 3211569)) (node (lf 6375612447) (lf 13893165251) (lf 127558852591782) (lf 3539303)) (node (lf 8560118009301034123400) (lf 14027448519) (lf 7315726385) (lf 1523847))) (node (node (node (lf 918828892453732484) (lf 126456051843126) (lf 918828892453732484) (lf 918828892453732484)) (lf 106115288604825) (lf 999920078253801626) (lf 141304358772929)) (node (lf 88520954929289) (lf 9371810785588751548590) (lf 9371954918371161129118) (lf 3162431)) (node (lf 53330676293663) (lf 15638077637) (lf 128108608659625) (lf 3506547)) (node (lf 4362477609) (lf 15101206735) (lf 2072789) (lf 12214255633))) (node (node (node (lf 270353) (lf 125357211287616) (lf 270353) (lf 270353)) (lf 68723839311901) (lf 68725987057693) (lf 3547567)) (node (lf 155037179559963) (lf 141300197744825) (lf 123710025212121) (lf 3342663)) (node (lf 8265006124671624741008) (lf 119860593524939) (lf 7315693645) (lf 3506557)) (node (lf 846777897163456660) (lf 12544200349672429617172) (lf 1693419988264353848) (lf 16643981329))) (node (node (node (lf 86321931657363) (lf 138553095848026) (lf 86321931657363) (lf 86321931657363)) (lf 139101174472885) (lf 139103053717709) (lf 3162391)) (node (lf 6241624093) (lf 13624729795) (lf 1603340847951945796) (lf 3318163)) (node (lf 1333122668064800809) (lf 14832771277) (lf 8523735119) (lf 1523845)) (node (lf 31339772813337) (lf 66526963769429) (lf 2072701) (lf 136349643374616))))))
set_option maxRecDepth 524288 in
private def p2477701 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x283c4e885790fd1283e3b1828f0fc224244f3c9d10fd11c862de87d90b6a1f84034806705ea0bbc30586450c7207e43ea87e90bf2172c2ab85790bbe1d0c33087210ec6154c30b8351091a12444f349d793ae10243e64a0780d2019c0fc820114070bbc14e87c093af103c3ea87e50bea0ff4034806508b2275c2db85c50fc21ef450387c914061fa42e58a0d13ea177c2928201042a1f043dc89c50a5a1f72506c5f513f5282e32b8757141315643014a0784ba08440ec807b140b105c3da4a038fca103c3ea845913ae16dc3f085c50f7a17d420b87b5042e01ec0ec82590f8a2806151824e93ff1d6c4fec6590d4e07524fdc5591187230c3a349f985460bd24fbc19f02e61f024fac5e30bb6084410082150b9617343e487c10f721fa43ee89f3855227c60b989c093af275c4f7c4150fc127b603d83da93af1f943ec855d081e1f5422c85f50c061d5c3ad86570cb21d1438889d70fb20ff403580650bb6178c27d85cd06061f74194841706921ed44f5c545043e1ee24f4c2170bbd279e21c87d093cb0a3c12749e38e8a278632b870f09f9277e2ae84fc93bb1d0c4edc6610e6e16ca4ecc9d30f8127564ea874c93af14cc3ec49d58cba0f6a4e9c2a905ed274615187c4939f097430349cd80f607524e5c4fb11861c424e4c9c7126613f24e3c07b0426075a370c7510dc10a2617e837706310a1e1448039050d271611489c382e6067a49ec2831279270611481ee937f055423e84f0937b18ac31782ad119926ee1c183189373019c03587d5082213d2474c47711d126de154862e936b08fc0ab80d693670c9c28d49b1881a0fda4d7c8ff0bb526b60db819e93570c941fb49a98ed225842ed49a7894e0c941fc49a5926a1d124d1c2930c312686386857b0cc21d8c310499f8c06267649587549337174c149861a933324543864997808a0a64361c6790e521b0a1c8c38f07211c06194834c8cfb1c0432ac0450caa19f24cac6f70d5a07424c9c5d10b0e185a4c8c48d09b5263e07582568d3b197c34e498b92561c320ecc1d91316181a4c6c2a91289262e46086a69313230437849878af614324c2c29d03e1260e0b9851c93030acc128497f897625f62c4862a92f70ca428d49798c2e24ac3814977836a01624bac6590e0d23ae475876292e70c6c2864971892a136c1c8c3910c2d25be3ac86a492db127c1fa496b925618624b4c7590e1d259e05b874d0d131c2c34449658af6186228ac5810a29258e35787650d91258632c874692bf1d1c3a486cc92bb173c2ef495b8c360e6c30c4959897601624abc57f0c2d255613a82508a2323ec288469b8cb61a6a4a9c56b007d2546303894f8e8a25363ac87569297195c38c49498922186a4a3c48d07e9251611081f09287101c25483f49247248c34d4941896a0fea49fc46708791ab632f86ac927b0a0401f493b8e8a24e63ac86a503ad1bd611181f28cbb197437a46f38e261ccc379493783ae1bd438586aa926b1d64377493391de1aa2498c57b0bc624be30c892d8e8624ae3b287629253143448a8742924f1d1c3a4872e924b12cc1fd49238e661d2a490c3291235247e194851e8dbb1d0436e491d8442245a48dc40907ed246631f840f095213d247ec8fd0d49245e13f82f8922b1d9438b49138bfa0f142d9491188160fd2487c36506aa0c24486c6e10ea21b52466c3ad1199242e2c583ad00b124262e58618920f15742a949038eaa236e3b28720919b06e402c443f8faa1e9c3c385fd0bf221dc44588cd1206241c21f80eb087218cc46d88f8887f09544838903119a17e444585f5111217f443b87d50f4e1e1c13c8277007e242421f835711f218ca484c907120617e4445824b0c65241e2fe88770bf212cc44549058aee2212481c5f9111617f443b84b3119a17e444585fd10ee1f543d38903120a23e2481c8cd0bfa21dc4818905875210e2481c5f9111617d4444862f0c72217431a8887049e095c2fa888904ea209c10882590bf2222c2fe88770faa1e9c07480590b162214480c8e3116d23e615b82b500b123b6296850e919b17d444485fd10ee11d43ea878708ee00fc13b824f11f217d444485fd10ee11d43ea878708ee00fc13b85f911161e9c15182b7056a217402c88ed04aa03ac3d38787001617d444485f9111616b4305862b0b120eb42de85c10b6a0c044418827110e22841818557042213ec46688ff8e1e23f63ac87448d6b078c28786b511f71ccc38e48f98bea22242fe887708ea1f543c38477007e09dc21a825491ef0adc25e863291eb01d40eb48f381d610f2478c74b09f623be32d871291db12e425b805891d7198437648e988ea00fa473c6750ca700ac329866891cb15dc28748e38e8a238632b86a503a5237e0f1874311bb1d9435748db86b6002a46cc7430cc21c5c28748d7896610e246ac53309f9234e134825091a3158c467c25d0c0923362de88830b6a221c2ee85df0a520ff444288cb86520fc218fc31f11930d6c18048c78cea0112462c0db00ea01ca461c603118319643ad48bf8eca1d0a45ec22f01ad22ee18d8510917302941fb48b78a5a17342ee48b5865222ce0b9851e916314cc2ee48af8a5a176a456c52d105522ae1088834915320d410d8806914f14b443748a5914620d4108881c91470804103882091432284447852711292286299852d1119) (ReplayFast.packedGroup 6 0x2996578852500d6265457387d900ca14a45324af18fa21f942fb8ae70fb211142b18aef8c062bb63ad8aeb8e921c4427e4ae98aba180a573c02d006216f42e1848892ab2a744aa87c095b7151c56d4ae580d60194292852d14cb29941a64ae3851e011c01687c504a203bc03883f495c325cc1a34adf8e661cc256ec64109e92b6e18b806b00ca0d3a56cc5db134b26941ec4ad78c6e13d2567c7b904721ef24cac40f159d245e4ca83da922707e44ec89170f7919de33b80448e731d6439c89129187230c2ed4ad59252176a569cac9129e176a48ec21d0416085c3e487c1123a1ef2568c7b5043a1f22567c02d006210242414acd8b9e1c2c3e04975828a135c4ba85e28e27087c38987b88e1718e44db47098e161c2232bc6570eae2b22565c8cb0fb92b262fa8a08958f002407581da958b0c8c1804ac381260792560c2b3049d2afe0fd8abd890e2aa255dc43304a92ae62ac85a48cb3196435381d28cc3198435781e6956b2ad43dc4ab78f6a022411b80d8956b27143ee4ab38bea1f92558c5f5139d2abe2d88606955b1d1432b8757155717d43014aa98bea181a553c719154b195c39c85b2954715ec30b4aa191622a5e2b188c28ec324543aa44878ec21ab40e9427f890e09fc54b848d088a2a823b1c7630e571d943954aa18fd21f9454fc5f30ab229ae3018a6b0ea92a76033806503f2080410587bd0f6a103404480d8953726743034a99933a185a54bc487148e1fa254ac4d70c0e2a4e4a687049523019c03280a50466035a13fc27f0096011c2388479097d2a3e197800a951b164431649d380d2019c31c89d295170ca43ee8a898aee1432543c59909a9121e254827f005a00c425985bf090d2a162ab85aa950715dc2d44a818d5e1c5c0f1850f051e15d43164a7f80ce01940fc8207043a1f043da80a5081a035a53ec0a5136129ee46c85dc947b101451e4a7993c6177253bc303068d09fe018802d04fe12a4259848294eb10643da4a7387fe176a523c5cb0ba229843f0427f84fe1f543f48a470f9a123402580490b6a1f841ff85cb0b2629a43b186610e8629742ed87dd14e314944bd4a6f8bb629b63a18a6b8cc21d8c534c5f91409299e2aa84fa94cb0ca43ee4a6392ea176a530c7dd14bf01ac03283290a8210541a64a5d87fe22ba51cc401147109fe523827f0b6a1f824a5c5b30a1e252c39c4a5b8526266c52bc1e314ab1da4359c7490d65293628784e18ed2137e3a4871a84ff1fa424f87d10bf61f341e285cb13ba11143e687e9093e1f441e285fb04fe1ef426f84e10f9229343e0820114aa1ed42e58a570bb929660eb83d70a01295e03580650a4a0d3419483ef0fba26d429887b894ab172c201807b07b6294e4ed86ec949b172c2228955149a1ed4201807b146f28dc1ed4a4d80ce0194525c0a50456035a4eac40300f627542f0495580ce01940fc821714a513862e5849f0fa217ec3e683c509be12342228211149619843b18a0484ff127c3e887cd09c2137c52384450fd217ec1e2848d12aa09fc3e047378e86198439b891284ff245c2e5848d00d2019c52586610ec6266c30d87c9051e09fc17a4a4b8e862934525491780d2019c0fc8207122e1f22526c7430dda01ac03380650bba14941a6834f07de0c0c068807507b925562e583c500ce019448e87c912aa19843a18a4d149e294e3da8a51814a035a527c403043a177a526c1f9044a292e2ef84030f6925562e585fb0df21d8c217861b01b60a3c4aa4a49805a1dd405280a9011924760348067123925564aa87c4948f00c4016848b093e1222522c02f0eea059a521c0cd018e01ca377c6ef0cae1c1426b4a4180ce01940fc821d147f035c3da4a3d843a05142ef84d712eb25d43a34a3b86360d1a51cc14509ad28de37786570e8a177a517c1bf0b49289e12c81d2943f01a40328231138528162bc861693ef262c27e49ef93b61c3232dc23103e5024650283fd0122155c4f7865b0fd2172c29989af935e13f2389c06900ca07e410589f68cb714cc034806709fa1c3c32b87450bb6178c2e781f9043a1f043e482a905dd0f8e4f185e283bb155c27e85030a6e14a418181dc83b70d7422140918aae10543f08259015e01d41fe802d0eea076c3de8091042e0f8c0e886a90cb61c4c27e85370a5207763dc8a1f0fb9076e12c81dd03b61b4427e870f0e22195c32c87450eb6289c13f87c9043a28bc2f046d180d20194292853703421ee232fc65f0da123064608710946b01a40328231034128ce2e685290bb528be5178a318a66178a517c5cf0f8217343ee81f904361ee4516c06900ca05cc0cb4a2b851e274417a4a29891a10e2513c7e5144b17d4511c55d0c09157e2af830509f528862ab853309f5287e03580650a8a284a473c8e70089279e09f829105ad27660348067042208044ec87c893af17342f0472187fa275c39089e70f9128762e685e114371d0c33087171433160428749e78b6a1f842de87d90a6616f43ec8a170b821ef42da89e70fc1285e3a286570e1e28562ab84fc94270ca41a44a118aea143a507c5450a35279e10885e28e43275c39089d184de1f12333c66700551c8639089d6917f01ec0eb472187fa1c844f385bd0fb217043de85b50fc2283c45f89d093cf17e44f34a0f80d201944fa85250a6e14a43dc87dd138a1f04100895c93a3)) (q (ReplayFast.packedGroup 6 0x17543fa820b0bba1d143ac870f10da18e44ef887296b306f40e285a50aea256647b89590c652bde2488af696af1e8c3e6848d16ae2bdc02c84b510d12d5e24684b115ee21a25aac63910e618fc3e68b5304b22cf25a9c251169e0bba5a8c32107ed1b5620a863d0c8621d4439857b0be6158c1fa86d50e23123430b467390da02d420b802301ae052c5a9871110e62d2c4388999106e17543d187cd0ce621d431784bb16a223e410081c5104609a41784b53882e008c06b82ed049d2d462b18a78816b266441b85d5012602d42e288230b6e21c410086618bba19843a14a8b84de0bcc545812b01592b762f985630b4a18140de825905e11c4601184170f461f343c1826f05e20bcc0e281c702a2016401f832507760d1c18589bb070a1842339c999106e17542f9856313c62b74458886b0402055c411826905e502d64cc883710da02d4339871116a12b2e09582ed15952d464388b4d90ea266441b85d50fea082c2ee8b058e961ccc38e8b3895bb15ec2ea86d513c6185c2ed84c916991c5e5118b388e2321b43398999106e1c4454788728e2321d420b85d50f461e0c2f9856315b919ce4cc8837016a21c42ea87a30f9a19cc316862f095212ec259886b11f221a40d985fd05e209a4137882310e608042248aa08ce7266441b80b510e218e44398563133220dc2ea857713c619cc2ed46db896618ca339c63910e6158c31f886b09fa158c38787110eb21d24396875b0b46133455540b5812617540be87a30f961e0c2a684150be216ec31e86430c8e208c43a887310d615ec2f9856315ba1fd40ff86d50c32185c14b848d092a01141f8867306361d444c38b050cc61c5c26384c300421d9434180b48dab15ec3b4876b16a21d2439986d50e361cc43a889870b461b6c1c6831c95bb15ec011809f16a6185c2468add07e12d4e2bd87690ed61d2439987110e361cc427d89870b460c0c5a3c31b168d2d462bd87690ed61d2439987110e6213ec2d18369060d2d3e094810302b52d1e1d983469447278438c4a118be6288a4ccc7cd0f4608a44c281ef02de28444388b4710ea05cc4378783015602a402c899900152d3659c85a30e571cac38b4999865617442a684150be20fc432185b7074e21cc180886d0af6149c2b1830313312d2e2a685f0968f18f45a34a11845207bc0b7898514220ff43d187cd0f06029405580a90fea01640058405065621ac25383f0942308a40f78173114e08a40f7817310de1e8c3e6816f130a02ac02c85cd0bb61d2c399871d142221d4287822903de05cc5a4c58110dd284625d8a10968f18b43178b45875e04e402c4a11942218ca5a1c5a50c0a2d064a6872c967f07e410088230adf09a4177456d8ada00f42b74b3d8bea181259dc7510db52ce62e88a18966f1d842874b3582e607ba599c5570b9614cc4fb8a68966314d451742c1864e147a15fc2c100a60afa07bc75b0e0e117c30380f709ad2cbe15888cc965b16b4595c8e30bbd2ca623d847d007d2c9e17482db03dd0a1601d803d05092c962ac85a296470a9c05081f092ef00644bb49999332143a47cc05911f22c8625e862e926724cc27e47ab8f561e2c00549339266074a58fc2fd06b926664cc84fa963b18cc31582a30ca12c6e3748b198ea219cc02249138c7207e448989d30f812c5e15981f6962b18d43154ae98bea2ba2589c5f30c052c460df85aa961f149c27d4adb8eaa2b2220ec41d15b52c36301898907b11bc63a486f096171d243884a3f92721c624dcc2ff06b900c651f87e10b6a00c2343c7490d0d1ade0f286b70da61dbc5734031937228fc3f0802d0062102c208848a937328fc3f085b91371258e16a896303c926e613f8a3f0fc226e43e087e500d6019c0168031088a122c27a863b0c8e1fa43e485f30ba60a4c2bc86191613195c3b34aff939e07ec57f49b98fca28fc3f0899504fe111458484c108ce10444dc87cd152218ec32387b50fd21f242f985bb0f7a097403d820f13fe273a584ca3f0fc200b401885b909152c1e2958500960b17cc2b189870ec2180a581c40911952c0614e824e95870a3c5614aff8eb61acc0f24afd8da61ada57dc7b5014a1f0257cc53314292b9e2bc8ad38bf21862547c26f049d1e563ba8795001528fe3908a3e94cb28342f14a3f84fe11145728a650fca28fc1fa80a50f6a2a3c3ee85cd15ce1f342018ad295cf265422284670faa10145694ae3941a22da547ca3f04fe0fd405483f10eea1e545474a3f8f8228fc53287e515ca09fc22283f10f8228342e787750f2a177410587b5013e2b76190800a947f173c53287e515ca019c0328add0bba07e41058a3e95bb11145064ad78f822b4604981e6959702b4545c07104a1299613f899508d61f5423887cd15ca2994565874b0e661c7454583f0959b002403881da95170c6c5454acb8b9a2b2a532c3ff14e6178c2e585cf07ea1fa43e08acd014a2b424cac27f00d6019c032802d00621f444ca8ae70fb229943e68483091213d456b8add0c8a183c3f487e10f9214cc2fd85cb15c615e430c87690e921d1c52785dd0f6a07e41038a4101b229243e0468d8a66173445b85118a221d2a06ec0450cea1d4c34680dc95ef17ec2ed8af5925a185a532c5bf14c92bce2c087dc945701a40338a2a95e312445344a6595ce2bc45798a650fc12bce3ec852714c1) (q (ReplayFast.packedGroup 6 0x14cc38788708ce71ccc393418785d602d45ca8871030e063e299886c830f2e4c127826b0f9a1e0c136803f016a149418a867306520c5428f8187031e1a9e2848381069119ce339824f04d61f343c1826d007e2e4c05a852507820ca4353467385d60bdc5c9824f04da1e8c3e683290daa056c339812b07f523e61758b93172e1e8c3e685890b1623e247ac9590bbd0b0616085928d4f103c1a242eb933220dc127826904de0bb4175882311ea21c459f887304b217d42ac86050eb61d243538a2691eb093c137887304d2208c17582e904b202d429285b711e92e7620783f0973706dc48f4b99804603625cbc7cd0f0602d429287a31726147428d8171064e0c8c02c800b01ca095a5cac24116992e4e05a8b9190de229c2938871171f16dc4364a8184022a025c1c7490d4d2d563a287238eb21c8a5a2cb4506522d525bec10305e519d62f98b810b0a011433a87530cd22e0c5be4b8d861e0c024acc9590e892e2e09a82509713238c2ee4b87895a18c25c2c4a90c5d2e0e2b0802a9703117c5bfc2610c0d2df6302860304c211740154b7b852e2de624b861a96ef1c6c59c4b758eb62d8a337c02b0dfe19ba5b9c11309dd2dbe2fa8b638ab218125aec44910d12a062e288228e2307042d246a58922112454f466195d61cba05ac0b503f208d4411824110e2266441b823f0fea198454088750b9e17743a287590d4a289c3a387490ed22dbc437854506522d8c5b98b5d081e17e438883f096e7062c28f4b5d8f9a2d7417a4b718be618125b7cb63133220dc05a81f9048221c45b6c5cf16d617725b1c999106e02d40fc824110e208fc3fa866115022a1e2bc88749503173c3d187cd0c5a18bc25484bb10d623e4202858b0bc221bc3a187651501198605a824110e208fc3fa8999106e173c0fc85dd0e8a1d643ab87470e921c1c5b1886d0a962a1c3a587330e3a1984287886e8cc3152c194851f02e219825b5c74b16d31ccc38e8b1a96cf11245644a878aea2a1c43a858112f621ba543c5750c7218fc319887310d617d424684b3080a21a42248a870c052d9618e850c8cd700ac183866b0daf1d0436b4b63816a07e41208871133220dc2e78a170bb92d8601586690ea61a7c0e04b5f8a9a2d6e21385f096af01bc082808e96a7008c0674add84b2093a3b1c7630b492b2e2fb8a8b8892180a537c66b005523d64cc883710da1e0c31e88f510ea1fd42f9856303fe121c30249598eb21d5c30248f5804606842dd816d0352093a272c563135d02d64cc88370f461f3405a886f0652151427285c50b6e147c28d882310e205c42ba82010b9e198447a88750bba1d0c3b286af03ce024c1fb83fb07fa2d5a330c5cf0f461f342ee87430eca1abc0f3809307ee0fec1fe895916ae21d2272c7a3016a21bc1948545133220dc3e684e5169a23d443888750b9e19841fb83fb07fa1234537467385e20bdc136812f02b519862728b4d10e21f343d180b510de151447a8875133220dc2e7886d06521e0c33081c50ce61fd4545820b10e617743a2874b0eb21ccc3ab87310af22b72330c3290a8a0bc417b86d504d209b4135812b02b6103c0b683f10332129c0b8805889cb1e8c05a886f0652266441b87cd09ca07143308b5510e2173c1fb83fb07fa12342ed87470e921da44ac8a6910e9256631189588cc313940e280b510de15141948999106e1e8c3e68093168a21c42e786730fea082c33046738f461f3420b802301460d3402c83a107e1139643680b510de0ca44cc88370f461f3433988750ba61b543fa8acb16aa21c41058b530bba1d143ac875709c92d4e3e68b5289cb21d443986490be6158c207860507f2096427282ee96ab10541fb4acb8f9a1e8c05a886f0daa1fd44cc883710ea174c5a2887104162b2c2ee87450eb21d5c5aa4acb84de2b2a5aac8750f4621cc2b185f30c0a0964565cacb05dd2d162a28329082a147c28d83f102e22d1236ac5450652105c011819f069a05c41fb83f101460e8402c467390da02d44378999106e1e8c3e6863d0c7221c443985cf0ac619cc3fa820b0bba1d143ac875716a919ce2a28329082e008c0cf817112b2188c1f840b5933220dc3d187cd016a19cc2a585c50b6e208c43886d511ea21d410085d50bba1d2c399871d16b315ec58dc5d50a1d26b62aa850891eb18b43178b5b0976008c47c81c513591b562db8871133220dc2e28823040217542ee874b0e8e1ccc3a487310ed21b540de88f510ea15ec2d285a906da16f443a88710f9621cc32485f30982185c48483910772049c58d48f58f461f3431c8b590ab221ca36ac5c51046266441b85b710e208042ea85dd0e8a1d6435286d50e8e1d243b4875711ea16dc3e68b5f16a709bc3228b5296bf21d42bd87cd0f0621cc32485f3081e185c246824f04b209b4176826b0c0e00fc22283c109dd23d62db8871133220dc2e28823040217542ee87450eb21a943e6863f144e2d4a361c57d008a1b0c14d46d5882e008c47a80d48ce71e8c3e6886d0ce61b545a6887116b621d43fa8999106e082c2ea87cd0f0615ec2ee87450e961d6439987570e622b74439826f05e20bcc0de81c70b4a15543088b2916bb2d3c1284b5b8c5a18bc1d784bd095223e40e282f105ee09b40ad4b4d8a9a1c3e20a85f08dab19cc43680b5133220dc2ea86d510e22d344388999106e) (ReplayFast.packedGroup 6 0x3525f7caa703192f7624a8bdc97db15ec4154beb8652148a4a3c6b10ece079430d8093128d2fa60528be497cf2f841fd84b117a52f9620b8be386520fda5f0c33117a52f7e02e806103052eae0f28bab012d2f761c884d497b70ffc2ef4bd98f8223e43da4bd78af621825eac07d03a92f4e003800500312f461d3871c979f15ec4424bcd837a16a25e5c45b08ae194a1e8c3d10a012f26345871e978f0c6c3b2493780f624dc4f6c40113d92f161cb88e6978702944904bc18fb6239a5dfc40d177b02941fa4147828e13725ddcaf50bb92ee6581892112f60ebc09c84be976f08542ef4bb5814a07c25d9c1bf0f2d2ec6116885c975f160455287670c2d2eb6031805f09b51f463e88007000a1be25d5c6810ced2ea655287668d2f051c3368696974f115c18283d8974b2e9410d821110092e96405821510412e8e5d18209042a20725d1c8050402201a5d0c5fb10952e7e25d84bd000d2e5e1d083ab06992e5629a880a97270edc1da88e696f71d043ac87290ea626ec5bbc94f14492d7e5af8807043e1fba5afc20b04121faa5abc5db0b96173c4224b4f826a03ba5a2c8930a6e206a59fc3ab074e0c02597c01b002e0fda498c931164715744494b1f913229762bb8552926704d4076493189f6224a3d8c55d09f51ebe2f988568f5b0c341a347a98a6a14e444747a7910610143fd47a5815207c23d1c5f710951e8637c84490e911e7e007801307d11e7601d80ec8f37006c00c85228f3308340e94797828a086416c4793909a1124425478f8a5624ca3c2c52d12611dc62e68a5c8ecb149c54345158ba21452005c78300151d663c087588ea71df43a947518f1e1d423a4c7870e911d063c687408e7f1e4439f473d8ef61cf239dc7770e751ca63c487288dff1de437f46fb8efe1bea37cc7850df101663ba80588d8f1dcc3634015801a0052012c00d0049007e02e801e8043017401040598ee20162003c00700b10016002805880171e8c00547598f42002a3a9c79d00151d463d7800a8e931e9c00547418f5a002a39fc7b100151cf63cd800a8e771e5c00547298f52002a37fc79900151bee3cf800a8df31e9400546c78f26002a027c04f00150136026800a8037006c00540198032002a00ac01500150146028800a802f005c005402b8d8e00aa022c6ff00891b9637f86e48ce31ca4338466d8e5219b2340c7410d011b8e3a986e28d7f1d4435f467f8ea219fa33dc7490cf51b4e3ac86fa8d231d9437c468b8da61a2a2d9c73f0b6519ee39d85b28cf31cf42d941018d220402022c67b008919c633c8044805719c4015466d8cda00aa361c57b0d85296e2e98a5a92e3172c4b849318b9624c257bc5cb15ed275610b89d4937b006c4de4a918ba62dea543c5d1130d2a062e585dc94af09145af4a5580362cba513c22b1645287e29584fc937f19144df49d983f227624ddc20712b9242e00d890a828f017c0a3414980be05220e0c06103810ee603183b8933317cc46749598be62422483c5f5120d23e620c8a90919b150c50f4757802626ea1e1c06b0785022e007808a811b003c046408f801e023a0e4c0690391073603481cc82b3019c0ac415f80ce057a012c0150049056e033815a8e8f006c46640ad802e02b20bbc01902ed072e03481ca82bb019c0ae417b803205ea0bcc01902f10c66009831882db00440b64169802205a20b5c01102d5059e00881668e67019c5a74731801e2d5a38ec377163d0a2600982888e3710441f84711828a083c16a42e7822a122c01e828c85c7008c06b42dd94da177a05ac2e3016a0a7441b82a310ea174c3d187cd053e0a8402c82e703f2090411f82dd10e21fd438e886b0af21c443a487690e351c461df87108e3b174c20285df0e8e1d243b486af8af21c6a173c6af10e202d414e8837054621d42e9828f05ce21cc2bc85c11046080452b871b851e2b4a173c871016a0a7441b82a310ea0a3c164871d05ce21b454086688d5f1abc17185430e1d1c463a385df07fa129c27a46d5837a1692357c86f0daa21c405a82a310ea0a7441b828f0e2221cc38d86af10d91c6e05a82a310ea0a7441b828f11f11c4605a82a310ea15ec14e8837051e17cc48487690e921c6c3a388b7031a2a0443646d5972a0b8e05a871110e20a8c43a829d106e0a3c1718a810af219a62e981e314aa2b4a171c2e310d90b9e2b185f30a6605f43e5857912121d9c3b587590e661d5c39886030cd20dac2d142e38e2202d416f82e705c60a7441b82a310ea0a3c36a471d816a0a8c54346d590e2174c3d187cd0af22b4c3b487490e8e22c410586d50fe91c4617387a30f9a2d12334c5630c06181407f802b0cd21d4c34f871085cf02d414e8837054621d414782e710e21c7443688f9950221bc2e988a70af61774393c7270e8d1c7643780b5054621d42bd82e710e20a7441b85d3051e1c74393c7490ed22b4a38ec52916ed1abe2bd85290ba6170441182010bba1d2c3a387430e661d243b2871d0ed21abc4c3861f03ca0c6c24686a781260fea175ca170bb50b9e43780b5053a20dc15188750ba60a3c32188730af617cc30c87690e921c6c5c7818d8a4e2ce20c3c0550b2502d61278187038a09ac3e6878304da00fc5c98b97016a1494173886d11f206341d68592831b0c5428f818d030a1a9a173c187049e0b9c17580b50a4a)))) (q (q (ReplayFast.packedGroup 6 0x78a64fc001000632362df800a988b2a9435881e29427090c5094b2188c2180a1eac3fd0026003c0018001088a0f541f4800a9427003c0068c448dab323400080031642284c36a877d0c5a18fc31e87410966327a664c94f17b5327e3c3800100061d4401986f9169e1e842fb877f0b9e000c00088d304a21cf412c82010c0e2a843ad878912c2170c5ed878296431b545098639193d284e36a8c8d0c651b563be86d5055a3324509863f095e18ba509c00300022c843a085cf1425334e134877e94271e1c3bd82ad00aa000c01b8001097a18bc31c87510786284c2e385c50f061e241ff84e484c719b435d826299931df400180010daa2c843a085cf055a015401b820118ae12f431786390ea20f0c50985dd0e8a2534001803706ba336c5644a1380260034292852d14261e2a647c45915912c86156863d164127be29a89ee937b014c64746d58efa00cc001803700021b5402b82ab0b160d744de8cd30b8616f43c183c519921be421c8c570915338e47d874b116d33664ee85dc937b1df436a82ab0b1606cc0db8003006e015c1ae87890aae26f466c8003000217d43a88cdf0df533663be800300021e2466c87aa937b1e2400180010f5617542ba85b1137a188c664800b0b7216fc67187409993000c00083c51991338e2eb800300021eac3c485270baa0034008875119aa1de40cb81f9047e08d45508c770b9211143cf841b00661e1c0ad84cd05ea096447a4cd58baa082446c8c18937b00340018001002218bc31f86390c7a1d443a08cdb154207e41048cd48dab15d43be8003000201641d783ad075216243d586d5137a334e00180010f5600d401b8cd30ae61dfc66fc2a3151d334e0098003000200442848cd30b7a1d42669c5250baa17d466949bd8efa1754001800119be1d0429689bd0c7e18e43a88cdb166e2b224dec033000226f2670c2a30c5d337e01980010c7a26f236ac059075e1b5466f878c937b18bc4de82a301d9337e31e8c8d0c5d1b5602c800300021e242ab85890f56149c3be85d502f60ea41d78575191a1b543178003000218e43a885f519b13376134824e8dab00340018001002216c4317863f0c721d4466d8aa10c0607e4104875d0ef22b7c36a819699b7000c000844508721e824dec7750006000422186f9078a002c4de83fb081a02b266cc52719af17546694cd5832e1de2669c577129533460d981c8999f085c61c4ccd8c6e18aa665c41707e90b463a687090e962b7c2d482d109b9332625986f8998f162c02c4cc582de0a940fa4cc391be177a660c29303c529ee2948a7a997f0ab459043cb8a6e0f2a65ec5f3139d0f2e10a84fd0e1a1c5447789db0d5a1d2c0eb83cb0bc132ee0ab82f699732ce43d54cb783c61df265ac3290f1532ce29b8a78971704ec5c54cb1801e00340a68137019d32be257805892c7003c00680d901aa04f40498962992300cc007800d192132b601a800d002206740d081af039532ae20a8c068e5706fc2ea872b0a1d32a651f850e994f1a6c652c1bf02fd328e29286470c761e043c885f31943158c57688ce993f18b425e84bb0556016264ec00f001a2fc264dc49f087a31544b64c998a821e2a64bc789192b19843d54c938a6a06fc57586cd05a5324606c80d502560572603c013001a00dc1a58c07069d323e02a8590991b0a8c3bf4c8b8c7a18ba644c1bf0dfd321e2b18788990b276c3aa43a7874e1102641c00f001a052c05080ce990304bc0ae4c7f878a31f622389ec98f709740e94c798a4e287c3c7870d04ba245446e850f03ce078c09186c298ef168c49385dc98eb06fc29c85a898e714d42bc84fb18e32cc4637c9690e5927be4f78a1498db0d941834c6b93de13ea634c43f1099319e3ea80050e91318e21e8443022a0de401f46618ac6149c2e8857b0cc2288c28646618a4e158c33085f30af6174463186170732186409385271846195436f8c6587320c72631c52718c3158c4fb4c5f8ca6314a395c72b0b4926f64de83f098bb17544ed4c5b897631662c4863298af18fc5c24c55826202b2629c39918a3049c4634c4f82e608c40ce4c4d8a96312e011834a989314dc2ee4c47800e005a622c15701b1310e24c89929883126430b4c3f878a10ba61ec7450bb930ee0ea83d50bbd30e6201807b13d230de47e81d4986b14cc4094c3380f602ca5c7c5b9171d069617981af034a0722618c5630b4530be4b08a80939b083c4e6467d8a6a285224ec67d093930b637483b8985712ac2538bd298532884613c98b14d1308e03180610b51254e033806b006213ca2b4c56912a509fe611806700d609fc27b4c2582ae104c5254c2380ce01ac27a4c2188d6127c2784c1f8aae13ea226c44d07b1307610a820d10c5306e20788ca983314e42ee4c178432051416b4a63854e298a60ac41717792a4e54984d89827159c2d14c1184262732607c94d128d30360318b92981715044bd4c09882a232a603c39f078530161d2835c980710e409a84409803136c1b584d697ff05d42914bfd977a1ff2045c10500de022a5fdc53d12f52fe61b9865296bb0ff41ff8bbd0ffd298e1528692828f298c0a346938f7a0014003873c828f2f7458c8bf30d260db40a346fd88b22d72232c4650cda1bf25fbc40513d12fce3298bf3118d2fd62c0889497e712545ee839108ba1a5c26d4bf1814a) (q (ReplayFast.packedGroup 6 0x1dd458a46c98d7a0304019815d0daa1ddc3be878103f6073c01a800300021d44146825d0b3e1b241fe84190e82238c4dd46c98d7a1e0412e86d50eee1df40fd800f001a000c00080d101261b243a085cf11c20792364c6bd0f02097406087870efa16e43c18459157d0f560fd8486818300d401981cf0d7a327c14686c90f2212a436a877707aa167c3be80c10b9e17543c6878b0c7618ac3bac589198d167e0018001051e303a1eac413001e00340a680a301a1030600080030d921e4425486bd0f02327c3a8825d0daa1ddc209877d03f61dd44b18aff0bee1be44b683f10126028c06081e50d621acc57e894d12de1b343a781d505a60f54304859f0c561d1c5c2459f8006000431d87410b3e17721eac6bd0f021df422283d509e226ec31d878c95ff1df435e878103f600040018c9f0ea2097436a87770826258c3648791095233f404980c103ca2bfc3588afd088a25bc3a7879f09e21e0c31d8c3b0e8133f612e8413001e0034001800101a2250c4b6813d0f061be416a844f19631b2c4a689ce8d931af43c080010006327c3a8825d0daa1ddc209877d03f61dcc007800d0ba60a4c2f98cb103ca024c068813d05aa1b24495895b024a2eaa658c25d11c1327e65887910002000c67e849f0df217ec64f83c50d7a1e043be82930ba631160fd8c449a07024c1fa4cfd8d7a1e043be8cb10f220a4c2e986d50eee0004001841303f633f404981e515fa1d3c1f883290f5616d445b874099fb1b543bb841307e933e60dc82c499631b543bb80010006104c25486370c5618bc50981b90b6a1d046588cfd0182028c67c84f499fb104c3ba800f001a03441fc814d0e8d32c63be85cf03721b543bb80010006104c35e878103f6003c00680d51962024c02c81e50b122bf43d5874f116d284e019800300020a3c31786fb0946284a67bc4a3169d238647086b097ab096c5ea4c0f849e1bea36ac77d0d7a1e040fd800300021b543a085cf19ee1e1c607844519fa1d4461c800b1a03004c007840707d133f63be85bf0f0601ec35e878103f6000c00086d50e82173c67e4cff833a1de2607c00100061af43c0877d03f61b543a085cf181e1e0c03d8cfd9276293a61cc25d1871303e67b87870006000436a87410efa173c35e878103f6004c0078c0f0df216fc233875107d209741fe88e313d1303e67b8787039e303c35e87810efa0a4c3c8800100061bec14780af006a00cc4a185bf18aa0a341284cfb8b7e1d42607ccf70f0e1df400180010daa1d042e786bd0f0207ec67d87910bf6101c2df8751181e32f267dccf70f0e1df400180010daa1d042e786bd0f0216fc3a885f715fe024c4a14cf98746016267bc00300021b543a0877d0b9e1af43c081fb080a27a43a188dd03c600040018cf70ea21df435e87810df60a3c36a87410b9e07ec2df878315ba30e267bc00300021b543a084050efa173c35e878113d21d144b78ce583f631ea36ac77d0d7a1e040fd800300021b543c385b50ea2339467ac25d00f6116420081d50d562e0c32e875b07b616c44e74c9b8d7a1e043be80330006000414782930df61e4431a862f0966284e5a782568dab02bc0018001082216e43c186d5088a16d43a8844f19361be236ac6bd0f02000400185b50ea209743be81fb00f607545c1875b1426158c30446bd8006000435e878d0daa33c62da87508dab000400186bd0f1a1b54672c5b90015336e2a08c948dab1af43c686d5142716dc3c446d58d7a1e3436a879119b61ddc2138a13180e32663308c9899b71df400080030d7a1e342dd873d0daa1e442ae81ff00f6075c2f985d3000600043518b8311ba1d6c0f386030126116422787870df210444b649ff93fe181254bc41506951af63bf877d0daa1e442e9800f0006000400886bd0ef609a40ef85c503f208d43c486ff0a6e2a043a588fb152e28643d54cb982ee148a54bc6d50f22000400186bd0ef617043a88011001e1dfc13481df03f208d437f85c50f1214dc5408743125617cc127828f053e0a84484817700b215d44d6c3270a451af60018001135a1bfc29c877d0daa1e44001800104022a043a588fb197200443be86d50f22000c00089ad0dfe1af43c48013152e1d442e1878319b614f42844cdb840217cc5408743125623740928745129a1dcc00180010aaa180c2228461089e118c33386f919b616162c28b1899b7174c3b98003006e185c2468b1908720e2c1ae4b05960a2a0254bc00300021bfc67286bd952e14dc10085d30bba1d144b4896f03ae074c65980fb05921dcc132c2650d7a19bc1b88500824b174c14b81e5024a186a54bc53719b617cc1008a9699b7080429b8a810e8a25bc0e985d30c0232ca4d6c77d0daa1e4466d89ad19e1325e2e98297012a07924d6c003000233d420789ad0a8a152c64b49ad8402174c009800d00060004008834f06960ecc19487ab0cc215ec2968789135a31da67ac4450026003c00180010f0e11640058cf388120fa2678ccdb0daa1e443be85f30402174c55087890bfe00d400980370022152c2b985088ec31d8459c4a97952e2a02677c3d11549336e001800119b61d42676c74519d725bc45f4ce9804202da673c8bf0f051aee132866d8cda1aea66dc77d04021b543c885d319b622c4672c5bd0f11336e3be82010e8623743bf826f0efa1b543c885d313ca) (ReplayFast.packedGroup 6 0x149429b8cfe96ef000400185c7191633ec00080030e7a2ddc3c04c8b825a066c3c480c10bc628cc29b878b166a1de25bbc25d03362ddc3c44a13881a284a641c5bf0ea209745124b5b842e1ddc509cc9d01811df60cd878900060004321863d0ea219843c8412d94261d6c4b0877d0f1a04b45ad4c39987203025adc0010006284c3ad89610efa1e342dd873d09be066c3c4873b0426083c3bc8759181e2d6c68587aa989f06343d5412d8182313c661812c9873106464e412d8002000c0fc85bb0e7a0304019800f001a1e041068779025a30e2627c1f91a1d30e601a800d0022341c0cb4b5b81820aa400080030b761cf439d8213189e1de2509c001000607e4509878d0b761cf40608c390f222d6c3ac82a90c7a07c4641873b04261de464581390c5d320e06081f9000600045ad8759055207bc31e8c83191618b43bac7751935322e06081f9000600045ad8759055207bc31e816f0c5e18b41d7805896b7000400181f90b761cf4106820f0ef21ddc2a68c8d16b530e6000800303f2284c3c685bb0e7a0304019800f001a004461c8c8b0f02083410787790eee15340ce812d83da033c06a812d084a0572645cd051873000400181f914261e342dd873d018207c46458c390dfd322e0608a130f1a07e40cd87890006000459a87ab0cc233c2627c0c103f207bc0b781f10002000c2dd873d014a02ac39d8059041e12ec64587589873084c61c4c0f818200340088543189d1df60fc819b0f12030401a800d002228cc3c58c0f0efa1de40b98197033a06c429281cb19a6176a3becc0f03361e240608003000214dc10d85db0eb2172c3be4c0f8182066c3c48a330f1607e40018001166a07c437f821f1871284e0cd878903f2003c00180010022284c607877703f203046618d0f976a0302685c18d0f21334e06085cd0b961e2c3c88cb785522cd2607c1f9001e000c0008011043a085c607875894271e04108877b0b82077c5098750981f1dec66981de8337030400180010b8a16dc39e87410336303c0fc821703e230e60528776981f000c00085b70e82170c3c180c1001a30e420183ff0eee1e1c6128c0f0f0130e600180010b6e1d042de87511872177c3a2894d1a161e442f9819b000600042de87510ab232da685c003000216dc3a085bd0ea230e42ef8745129a2b242e187830002000c2de8751088a116422787870df2128c6854c0f806a00cc2e285bd05920a340cd80030002303a686c11d023e186a685c19b0c66000c01b84391a130ea41ae4c398336000c00085b70e8203042e685cb0f161e4461c81f701561dd429183ef0c6530e600080030b6e1d042e6878b0336172c3c88c5b018205d402c84bd015618cc0f4c51907f5066e00180010b6e1d04060819b0b9a172c3c5879105720aec02c8775066212ec29181ed07f5066e1478003000216dc3a085bd0ea2171439e8c391a0a1e04108825d03361bfc0df8c1912be0b4a0cdc0351a0e03040068011195a07a40cd4d078362072a61cc28f000600040608c3919861d6261cc525000600042db87410b7a1d442e187830b8a1cf4108825d0bba1d3c32f82d305aa06fc09e87791a0e30e439d4d078182003c00680a5045e033a682ccc3018132de65b860499fb08ac67bc0a5130925b6052841312d9331e2fa88ce99870a743bf4cb78002000c12c8c0e996b17e42e88618995f06d40bc4c9f828a01ec05840c3818610440ad4c9b836e05e2648c1bf04ba2d0a646c63d195932262ee8aff95fe1d2a5bdc17903ed2cae2ed8abf8e9623ec55f4aff91f6239255fc5770b9a143a3bec2a90f211af629989de81831af43be85cf0f1a03042dd877a9427096451246bd94261e1c00080030d7a2cac37d828f01821dec2e085bb0b8e17143a887410f060ffc56e8b7a94271af43c0877d16560a4c3c8800100062bfc060877b14261d046448637157e1d443a2874b129a2b7c2e287890ac614cc512800100061df435e87810df60a4c3c8828f0066096416682510b4a15d467b863299132cac3be86bd0f020a4c3c8828f1709284e3be86bd0f020a4c3c8863b14252cae57f8b2a987712b46574aff81821dec35e87810efa081c57f4b2b81821dec65b8afd0e9e2afc57fc5bb0f192afe060877b0b8a177429987889203113c2fb860691c70f1422783da8dab0ad4127412981d2095a060c6d50eee105c06086d50eee028c006800f01a204b409482570efd2386019800f001a10340688c8107e9167e22c8cbc8183167c3c885f90d7a1e043be859f0f220a4c06087870daa07ec47086bd0f021df42cf8791052603042e9803302ba1b543bb81fb001e0034068809303ca1acc3b4861b0c3212343c883f10b0232d2470c5d30eee1dcc001800107fa10643a085df0e8624ac46e8a9112b62eaa2cfc0010006167c25984bb00b200cc5a786fb056a095a364c5fd0cf5167e364877d11c2238c12c859f120216d43c649018b7e1e0c06087870efa1af43c081fb07fe330a471c77d0d92238435e80c1006605743c081fb00060004471828f193618cc3a0877512021eaa4b1c3990a19238e06086d50eee1df435e878103f6003c00680030002238c0f2809301a20ff420c8b2b0e81238e3c38781000600043598afd0d9a1d3c16988e30e82177c1ff8c8c91c71e040018001083232441228c8891c3173c2ea878d0f16))) (q (ReplayFast.packedGroup 6 0x8cc61c40c383361e2400883fd0006000406185b50ea204b42f88c990f2230ec37d412d83361e24323863b0f021e4429a8ca0818701640608003000208cc116873b0f0201ec0e880c30f5501660018001001601642dc878c80b300040018011001616fc3a883fd0f3e04b423386f90bee11140cd878900b2180c3ad89610a662a0445b87910f1609962548b0280b300040018059001504b6060800300021e1c2dc8741080a1ddc50980a50456238202cc19b0f12000c000855d19f500ce677893880230004001819b0f12030400880330eee08bc37f82330e8204b429b8037942e178a019c0330ef6170401b80330ef600040018011018204b4113874103361e2411186ff0a6e0f8a01bc001000601643a840338002000c01b800b04ca33ec0cd878904ba00cc3ad8a24806701644b080330f1604b40cd878900060004518878d181e1bfc29a8aea84cb0004001819b0f120304008812d0eb208b411487410dfe14dc2f1874512de074c0968003000200440608759045a1d040cd878904521bfc29b85e30e8a25bc0eb8077025a000c000801101821d64116874103361e2411486ff0a6e178c3a289690ee61aa413286ce8d770dc435d46cf833613f43c446a9825a000c0008011018208b43a0819b0f1208a437f85370bc61d144b4805909f900de0cd8789002204b40608003000201ec01b8759045a08a43a086ff0a6e24ec2f1403780661e2c01b82c90022073c057817d049207462a08013001a0ca454b4037825a1de467680030002030400882310e8204b40cd8a310f1100ce008812d03361e240608003000200cc118822f04461d0439d873d14661d144b78ce703361e2400180010182004401982310e8228cc3a2894d04461cf401b8c830f01030e0cd8789000600042da875104ba074435488ef0ac6287a019c19b0f12000c0008011018204b401b870f01861e440198787093e25b436782270e8228cc3a588fb0dfe14ac2e8840f0e230fc418d89868d9f000c000873b03361e2439e82490b7210443c183f100f60c6c51f403381861e442bd80c30f221744008819b0f12030400180010e22123401982270b821d043a88a330be62bd2019c7110066130401b8c8101861e442e88011025a0304007800d0d9e029420b80d08e23030c3c885d10182066c3c4800300021bfc2958037002204b438886cf044e1d0446c8a328e23305406046cf8002000c39e819b0f121bfc295873b049216e43c1807b1951030e387877f0182066c3c4800300021bfc29580370f02142c15984b3018618bc31985750eea07dc052873b16f61e1c367871104b22b02367c12d03361e2400180010d9a1b3c4b08adf0bc62cc43c685630c6a1d425bdc0370f02066c3c48003000218ec31b87410ea228cc2b189658e962b7c5984711800600045d986fe8e1f1dfc00080030df20304387828f05661e442fd85d10e2216e43c187850ece25923c2c3c515491c4600080030bf604b43c287408e1f0004019850b018603bc12b40c38182014c0558b7a80b3066c64340378006000400880c1045a1d04110873d04561cec0cd87890b9a08a437f812d196628cc3a2896f0aba000c00087510b7e339a01ac0ab03ed004638880c1000600040088791055207c40f7803501861d0402c80370c5a18bc09c8774806f0304154812d03361e24009800d000600dc000863f180e1eac0bc868d00ae0c6c3874c07980e004c006803707d618cc28c85890e1f0f0c1a440598e2203040088791055200d406181f103de066c2a781750a2e18cc09c8c5b00b1030e06082a903de18f4061854102f206dc31640c38c7a1c3a01ac0110f2200d43c6854d191a2d3201ac19b0f12000c0008711018200443c882a9166a1eac2938cd315fe322a008c19b0f12313c0968003000200d406187410b96177c3a588fb0022151464a40c383361e240018001181e325201acc4f03361e2438880c1006a000c00086610f16330c3c68c990df60a744c281ef02ea072406186471955330e00180010dfe066c3c48c4f0ac604b42e58cb2989f000c0008cc30ea100460cd8789018200340018001002206740b98c4e9a170a745474cc38e2203046618a8f0efd34164b485009947192417940c3806617c417b812b01851c463c0800300021c443a08ca3195a1bfc096819b0f1214cc2f1874b15be06fc0cd87890a66004c0068d0503361e24001800106360ca434687aa9a0b0d241d98a849a030c941a44cff893e10e2678c1450161328e096800300021c443a085250bc61d144b4819b142a1e22388c003000233c438887870002000c2dd873d0f02066c3c48cff0f2234046518cad194214d437f4d018f021c443c38cff0f22104400080030b761cf42f88525194317cc0cd8ca10f1133fe31d877f18770304159862d03de18bc0db8c3a947f28fc3b247118002000c6788001000616ec39e87110f061e040968c3919ea1cea388c5b903361e2400080030b8e1cf43c0812d0e821c44680844508f2119c3a886f90bee273c3ad896114612dde14a88e68e23000c000874114261cec3c0878716ee000400185c70e7a04b40cd8789018207c40f9828f0b7e1d4412e87110d9a25842f18a330a6e1e2c0b9877896ef1e1c001800114261cec2e3873d0f0204b40cd8789018200340088b77051e07b42df875104ba1c4436689610bc6) (q (ReplayFast.packedGroup 6 0x309424687d115ca1f0422783c511f20f7437686f112561d6c30b8c0f0aea15ec3ec8bfb0fb923e62e585f300b60124023804b03f208dc54086930e8a1d0c4a686d3125623740928607085a185c1308bc487bb01ac033806501b2035c03a83ef14ee0f722b0c24d0f9205943f28ca90fd217cc035806708c21584301875b0eaa1bc4495869111f20ff413f86470fc2172c01884ef091a29a247cc1650fca118465487e90be601e403580670092011c0258031082613bc246849f0fa20f14216836507b115860b285610fc9093603c841304991c0612f842588c6181a126cca90fd210943f085cb02ca1f9416485f300f20f1c035806700ca0124023802f005a012c0188c9909de1f44246844f078a23e4380899b0c361f0414780a5044a1f14068828d0e620932380c1650fca01e465487e90be610943f0806700d600c427780470092012c64c87d1089e0f1447c8a410b961da43b38961129a1c042ee89cf0fba14c456748f9891a0f1c035806700ca036406b807514920fbc3e0899b0ed20d1c378830307b9109665487e900f2109414988f90f81109665487e900f202bc21285d317b110960338079084a05943f28ca90fd200c403584ef091a17cc30d8767129a01e42128067006201ac27781650fca0124023804b093e313c3e84cab80ce019401680d901ae01b4047470199521fa42e5807900d601942098a410bba14943804ca980f2104c650c06b00ce00c425484ee993b1d145f0c55d13c1262603480650a4a14b429c8ab49187158c29988c280f305943f2806b00ce0124023804b006201e43f0841117c213bc31d848d093e1fa43e885f3089e297c3ee85d10af6254e584861681bb262447140798f6a100c03c87d901ba08743e489530fd2172c64e87450bb628cc29287130fb9254e31f8952993b2534607c1650fca17cc0188049008e012c2078c990fa2158c60740dd880605943f2805b0092011c0258ca1193a1234254849f0fd21f442e5844f078a177c51b87450e8624ac06e8616993b00c403580671939328601881650fca01ac0338049008e012c2fb8ca880f305943f285f50f6a3284201803102ca1f94035806700b60124023804b081e13bc24684a9093e1fa43e885cb089e0f142ef8a370e8a1d0c03c89350da624ac1ec8c3f085a185c30d8365195532b612e8cce995704845e24ca98fa2127c64e4ca18f6a085c2e287bc932b0e3c1cd85a282cb2ccc32087e10c6e019c4ca806b02ca123464ec40f09dd22ce29f88b29667103c13f41658c8a1f243f485cb02ca0a3c14987c10f8a2ccc5344c9980d6019c646c49f09dd2656235899496671da44b087e90b960124025859316662a5c3de4c8b8a7228ba599c2110bba22dc60c85250fba28b64c187b882cb1fa459987d90c8a1f24034806519161ed464a876909be258464681f9040e086c10887c10f721ef40b281a1145a149459c87dc992b172c5344c8d88262b945404c8b8c8a1f242e5806b00ce0124023804b0062103c277849f0fa217ec30d876912c2293c57dc5c30f9929061038a41043a2bea0eec74512d20772643c3fd135d30ee61d85da990717e430b4c8181d6095263cc5310a1d318e29987e09853172c6144c51889e2a7a627c44f15910bae29982ea988f1d144b48af89397158c4e54c3b9a0a1d12586c559161930e630b8c2b8ed2137c59c4c0f889e180a603c0eb08812f9e32b872c93f301a403389f8844f17541134be1882209fa4a9c4a912a52f4e17b82a305152ece2bc8618971330342d14b7b8e8a17e45524b5b80b6239a597c21503ad2ca60eb869295eb191433087e48adf01a4033856e952f09d41274a3f8aae154a50bcb3910ad284e0f98caf03e1261e1388273007d24f62998b56830f06e40c382c691d3249c2d24397896a039c21e40f5870e045401f40dd8da617ec2168c3f0c360e5c09080f501b9238658585008d7f0a6435f86668f3f18e44bf8791197e1e2a3cdc2ad0c5d1e4631c878d8b160aac316478b8f82001400387528f13256c68688c68f0f22c447f8a20874f0e9c21e473b8f6a001c002873a8f0707ec0f147818286116c26b40018002318a3bfc00118551df60008c468ad300042b4477b80022f823bcc00117a51dde0008be6809f0004027404d8002013200bc001002d014600080508033000400c477580022cba00dc00100351dce000879a8e1f000459446cf800224f2354c00111d100fe000803e89c704540848252844f07f463c41d1820e03b20cdc5390a661bfc0b28728825b0a7437d40c38402173c5c440c1871e314202cc25d0c11004e114829d16690046154800f845207d2006c0ab03e1000e1548c568003030400180010022004c3bd800d044e08943a0873b0806171c005400d80261dec00883fd0182003c0068003000216ec2e387410f06100c02c40138022004c061878d03f20ff400180010b7230e43c1873b025a084c10787870ef21d643238b4a818707e41fe8b5a80b32fc43bb401380220ff40608013001e0034001800100b2030c3a0840307fe1ddc3c380a501a2066c3c5832907f2138c1a3419b83361e24001800101861d04008805908061ddc06083fd193a08bc37f85370b9a17743a2896912720f5c58340c380b200441fe80c100060004096878701861de460782310f561534656877d0be104b606084010eee) (ReplayFast.packedGroup 6 0x1f7401887e900d61f54024804700961f9450387e10c7a1f242dd8693041e31ea503c4051465280e2e6852909c9274613489f892ab0a8c316493b8a4e277a389c5270a1d1b4633587dd0a4e2852335c06b0faa297c3f0866b0a8a1ee410f80770e8a25a457c87e08d7716b44d746b586062882335ca5f0fc201ac3ea8713188e01da321c6390579051e22c89ca80f30aa44e04077880a28c2018c049008e012c32187e10b961ad43498a2b0e8a1d0c4b788dd0062149429489d10da21f743e087b50e2622fc3e681e701262482018ca2b0e8a25bc0258049008e1ad434986430fc2172c03587d500b600c43da8405042e01e43dc8cb31876075c45f837100ee19aa03cc6430fc201ac3ea8a2b0e8624ac2e587c5028e1f942f98079081b12544ab407980621ed40a386430fc2012c02480470d6a1a4c03587d5080a085c5158745129a1f942f98b810e8623742e580790f92016c2b188c311ea117412c8653019e1f0464b88c6828f012c02480470d6a1a4c01887b5028e01ec2df87cc828f28ac0258049008e1ad434986430fc200c43da82171275033e034806704520a74177403180f21f240348067028e17cc3f287c504de00c43dc823f019e280a018c04b0092011c35a86930c861f840a387c500f21f242f987e504de281c51680310f9a28ac3a2896f0b96016c65981d303ae30ec03e86ba828f012c02480470d6a1a4c01887cd14561d144b789690c861f842e581470f82080467781d6819f190c3f0804b0092011c35a8693040201e43e48a2b0e8623743a2896f0b96033a0a3c0790f9208ac05289850f8900c62068030819f01a403380650186075c12c807505de2b0c0674031945a02bc515874311ba24ac3a2896f12d2012c02480470d6a1a4c32187e10b9601ac3ea80790f92019c032805b0062292c4aa87c10186075c03a80fb07d203442df830301261f9427f81e50be6180414b8146945b28ac3a2896f12d2012c02480470d6a1a4c32187e100d61f541fe83ff00621f344aa81d700ea0fa42df83030f621f92515c04b0092011c35a86930c861f842e5806b0faa2fdc3da86d10bb629cc2ee89eb87fa25543e646d18d6a190c3f080790f9213e401785370f7208fc0b686d093a3190c3f080790f9201a403285250a6e14a455a46b58c861f8429985c10fca157435a87cd00f21f2432187e113a2172c4d749d180d61f54033806507fa101455b46b58c861f8403587d507fe17043f284590c861f842e585f31185190e53080790f9219843f28643145616042e8806900ce1ad44e882f88d6b07e411682410f821ee429586b491f32a6c30c416588b22c4a03cc07915e6059403c88b58aea302a0b2c07902ca2bca3dec37306da13723cac06b0faa0ffc20287cd17861ed2390c48d160505963f08795148201e42e581650aea1c842b0874b0d3625ec2a28ca50f711e563f085cb02ca01e42ba87210ac21d2c34d897b082e15143da87b9043a3292390c5250a6e28b203cc16500f2149427c802f0e421e543f087bd0fba14ac3dc816d14691ef63ca8a5f0fc11e5629285370a521ee445a87dc8e43149403480650b761f8429b85290f721f7411189c280f3291c03587d502ca01e414787bd0fc215843a588fb0e8624ac3a6868905920124023804b0e42185c2f987e50b7e17043e6869307fe08443ca81f703e2143c3ee817317d209223cac06b0faa024c0528c9f0f691c8603587d50f8a1ef43f085610e9623ec0188049008e012c24684910fa210f4075850f0fba1e54197872107e11ef60b281e10b721f3403587d50092011c02585b50b761f943498bd9049b083c67a40798f7a1f8412687dd149a01e2466c44709ad01e603c8618849b059412687b9119a1f843dec7270ac317742ed83fd1481093656987690ece25844a6871f0fc215843f285f30aba233c126478188922ba22b0cad30ed225842b0471f843631222b0c06b0faa16fc2da87cd14e61f820b2c7c10ba605943dc82030af2165c3ee8a5f0fc2158462445978406174c295850f0e3e2bf466045618e8623741ee40918122033a20ec76909be06320b2c7c102ca174c3f0820711621d0c46e820707bb174c66041658b7205943da8245083216ec65541658b721f343e0829300d61f5402d8401028a08140b28495092e0f74366870705aa231c5e584dd1726096c12643dd8f8208145c188bf049b16ec3de4165840a01ac3ea8145080205943b4876d0d661c243c084db076e0ed464b8b5a82cb266c03cc5f30b6a1f92035c1650fca01e43e68b3300d61f8431d841d0fd21f643308a6080d701e43e68b3300ca09343f485c30fb201ac53f8a9d0f921f0457a8c250fba1ed44f5871280d701e43e685c30fb201ac18d83290d1a1f72035c0790f9a106c035824d0fd2170c3ec81650fca01941a3834d06061494540874512d21ec213fc0f905a9093603c87cd080e328203cc24d00f201ac0338049008e012c1e280310fa2104c646424d80f2104c1ee8561049a1f2465487e900f205943f2806b00ce01940248047009609fc32387e1006230942778c990f8212343e8844f0b2e0f6c03a80d9047e23e429c87b88b2f172c2f986ed126a1bc449587450eb6185c2ed859716250f762b0824d0f9205943f28ca90fd217cc03c806b00ce0194024804700960ff413f86470fc2172c01884ef1932))))) (q (q (q (ReplayFast.packedGroup 6 0x16d444b85b910de16ec415863b0c7a179c311888510c20fd41f8824d0ffa0c8404f87aa931316dc44685b5112e16e443785bb105616b4316863b0c7a17a4442886111a20974126875b0ffa2e0c5da8a41107d25de3fe824d10c125d629285f08d7f097435f42278ac6089a489c52f19ad1f262ab8c728b1f17443ea458d880a1f22242c58d00ae163a240c481007612123f4c5f317e51afe13086be8fcb083464947e18bea2c323eec53119a91f662008b5c8fab17e45d747cd842a32ca3e4c21d12e91f162e586168f83160465a40c180c603023dcc5fb18851ed61148cc48f2b01c462a4759907e19ae1598850873f0d2c1cf834e848700b400280070f55060e2dc884881a300b400280070eb1033e4e4880081230acc42a406b9366016a034c02d0b12242c023851e80b700b400280070ee5012e42185b51081012640b81731129011e0168976803f083400f81830d321a6c4b7874b0bc60ffc0e9825d008e01242df8be9112d01265f4886e808f1fd42df8800805b012c023804900d61f5401687d914921a4c02d85bd0b6e170c3f287e10f9a116410883ff0f2a1d6c51840678d161bda02dc02d0fb2016c523406588b224da02dc02d0fb22bec01687d900b61ee42a587c9009601240238a490d2601ac3ea806900ca0ffc04887e500ce07e41008913033e1f043f481731312172c3ee8a1b0bb5019e3e4805b0f7201ac3ea80910fca0ffc03387c1048608a44c487dd13a627aa033c06b0faa0ffc2e785df0e8a1d0c46e896f009601240238a490d2601a40338a7703ae074c3da807504b208fc5a98ac305dd024603587d507fe012c024804714921a4c033845901221d143a1894d12de237406880cf0f8228743da823f03ae01d45a985cf15a115be0bd819e819f012c024804714921a4c3e280cf04b2281a068c04b0092011c5248693078e0342048c06b0faa0ffc1e3804b0092011c5248693012203460fc856e8123177c4ae85cd0f82090c3ee405b809601240238a490d261f2403587d5042a016c4e287e501221f341ff80d10a7227d2068c06b0faa19ac2aa80910f9a11640be804b0092011c5248693005a1f6403380650e8a1d0c49a88dd148a14241818a7507b201d403d85af0f6a105c5258ad701a129165248a4494ef25bc50ec04b0092011c52488bf0d2527163e287c9138a00b43ec804b009228742c98bfa943b1fa43ee804b0092011c52486930a720854582405b809601240238a490d26085401687d90a4a14f43ee85cd18321d2c47d805b16721fa202dc02d0fb2012c024804714921a4c10a853d0fba173460c874311ba1f2450e87c103ce078c091874b11f6149402d86c30a1d287650e82a9005a1f6429e8049009618e45464a7592de012c024804714922ca2530c221055207ba52fc5311671292601685c50fb1291e2db87e0948307ec0e94a3582ee147a518c21104ba2cb44e74a1d8fca15643354a15856607ba503cb2d0c0d27e60528a1293d728743f449d9814a08940f9440d8b9610324ebc00901d9274620b834e938b18e413789f88cd700b43ec806b0faa02443e684590b6e17143358795123b1d6c555479580d61f5401687d90b6e1f841ff804b0092011c2e2869308b21bc44b085df12ba16bc2e687c113da1f745f487b48f07116458985cb19911b463ad8ac88cdb194c060466b83f2012c02480470d2602443f0856f842e1ed420b8caa848700b43ec806900ca14fc4e24239892a264a0eec2930f05024601685c30fb100c6477875d15d100b601685b900621f9401681dd0096012402380910d26155c33587b500d61f543e68cab08b2090c12287c90f72016429a8aec83bb00b43358a74812316ec01640318b6a00b633587b50fc207742e787c10b9a1f743ca80310fd200b411c86390f92318c04881f9045e178c3dc8ca70e95024633587b50fc207742e787c1014a019c032809101ad1586336826683bb00c43f4802d047218e43e487e118c607742b04239805a1f8433587b500d61f942b18651047207e411f822b0f721f042e78cb2847300b403586510fca158c63187e10cd61ed43e2856f13c608e22b7c5cf19ee1f0211cc04b0092011c11c869318c61f8403587d50bb622c453989ea847300b403586510cd61ed401887e9046e1f14151856e805b1f8429987e100621fa448e87e5005a08e44e887c484731b443e482390f72086c50346d180d61f541ff89d68d77024c49242398aba19ac3da82390da2285410387c114621d144a686bb13b128c633587b514661f74516c173145702940f94a158cd61ed43688a07993a178a4ecc06b0faa180c22c89d78b8e1f32016c7e50aba00c43f48049008e012c34989d9005a1f24017caeb0eb613f446788ef0b5a1d2c2ee402d80621fa40258049008e1a4c4ec87e50cd61ed4016822b0f822f842e78c3c805b01a4033802f005a2f4c17c491d8fc217042df87cd00960124023869300d61f5401887e913b20ffc01b46d1847201ac3ea806707fa0ffc5cc80890f9919ae48e87e50aba01ac3ea866b0fba1b44477874b140e1f843ae8a1513ae180a50ac91d1565275e22c85b90f99247650a86d111de1d2c33587dd00d61f542da87e1080a14a448e89d6942b1b44477874b0cd61f7401887e909f201ac3ea8a150c6a22843f084050b9a176a50ac6d111de1d2c38a86ad0cd6) (ReplayFast.packedGroup 6 0x4ec28e851b0756011a561c57910612ade12b881e956b1a4c15a881e95670a8c40f4a4994921a4a553c5f505192a36159881e8307232c0c14a49856e207a2f2c93b105516ce2dc85bb10460f1441284150966060a146cc850c050866427880910a21f0c11388328333110c21c810901d9060e2dc85b70b6a0fc41fa83610bca060c53a837f0b660e9417f834f051a18cc09b804704320cd40d881990bd3027c3ba4199805a0fc41fa83610bd217942dc85b70b6a16ec0128795033210f40b68379148300e4245428d8b6a0fc41fa8361030616cc17f83a50c7a16ec312828d00a61642146c35d007600f41bc828d087a093c4f5c07101d90d86016862f131218aa0c1c06707e20d842ac818286c30fc41d282ff06c1060e2db85b50ada060a19ac02d000a1df20c1c5bb00ce18f42d985b90bce29043aa80910b6e060c5c788790bee0f144ed4183830616ec033863d0b6616e42f38a410eb6137c2f2831b012216dc192832107860c641a789eb066a21ba520c6030bee209402c885a93d716e404880670bce2c2c52080230bea180c4f587549483137c033863d012216ec3d183358a4e2a220c1c5b90b6616d424083f50636290419083350306014c09b89778b2218ca37ec7a310dd060e016803b0b7616d431e803d051a16e403385e709020fd42f485b702ba0ce43ba8071000a05b40c183b307120c0c2fa86030eb6292437e8b0b161e1e8e415897711091bf643788690a4e17dc4e541838b72019c2f385e90c7a024437e82b51a0e011c3d181970c061d6c3aa8b0b149227ac0c14a7f8aee20aa4f5c9db078a27ac43d4a498b6e16ec53f88828dfb16e403385e70bd218f404885b70b7618cc1288575036606dc3d181970c061d6c3ae84df15be292437e8a7f9052217c3fd824d171d1bf637e88150a6a168a524c88511061bf6293850c8bcf1bf4435844f10ed0ce604f808f01b10cd619a8339071116ce1fa85e50b7216dc2da8a7506fe110c038834f06420052033c5b50b72033c2d98091112e019c2f285e7149221fc1bf85b714ea0d141a78a8d074a0bfc1fa8a9d14fe10f254ec37906b92a3622183f5064229fe038801486ff29dc221843902120dfc2454a77873a0dd41e14a758512110c21c81090706122a524c5b70b6a22442dc887307e20c6c1e285271491019e2db85b51122149c31e88650bce17a42f288890b7620bc2dc88730bae189c259887f078a019c1fb831b149317f45538a88948f10040a286ef13d9019e1e2844701260fbc5238801080227b4033815e948f0f142938bb50096155c2fe891318d620641818c4a938b05bc0f7415f80f6083c678410b82ba057c085802301a91f9609c8a1c8b6716dc2da8891019e22242dd882f0b7221cc04887e50c5e12cc43f85fd078a111c33c85b311de19744e289ed10011f962da8415148229143f2862a948b06e42c84a41897617ba4e2c67d14ae20623f2c13b07aa0ad442a43d5805a001c0028750819f18ec4e28b84812316d406783d5112e1754048884287ab0f5425d87e50c560eb420a83f08fcb12ec2f385ef864a0fc21eac0cf0bde0f5443082ad0556090a1eac5b7019e17bc44685b910de16ec415828f04ba0f5431d86270bca17a42f3888507ea09342b187e5026e1ff440a80470486008c0d8819e87ab16ec06785ef1056086441f825d0b7221bc2d689c5110a11641ea89ce938b00b420884a907ea18ac1f88989826e1d1a2f7c2190b7216ec2ea881d106e17bc3c58623856a20ca2f7c2ad026e12f441a83f5082210644e2883a843300b415d82b9008e001c00287750efa17bc0f940cf819e12ec31786330bce0eb41f840cf8b5e16e42db85b50b76175c4c485d5019e18ec31e85e90c4618cc5228a41111221cc417884310ca12cc4fa8bb510fe05bc40084471032086449b4a41805a175c2dd85b70b722624067863b0c7a17942f48a450c4618cc2f385ad148207c409c877902de156452388271052208c5da83ef0a4e116401289cb06060d2a523c5b90b6e2ed4523880b0fe6217c42c85271391291e2dc8a49148e2032524c5ad119e1d6c58585b7143e2e3c12e85ad119e1d6c5858b83143e30443fd4a47902209343f54a418baa20f440e8a411075068601181a0948b17540f7883d103a20ec0258a41906e20d422c856314630164503c75b161624ea311c0cf0bce17a42f2863d0c7617542d685b90b6e16d42dd85d70aea188c5038a1d03de20f440e883b009620dc3c588350a4e158c64881b3049a201c3f78023033d28760db8778940f281c4218a1b81560fd2503c3f50156028c40e883b106e20d44e2c24d0fdd1de60168778819f18bc31685d50b7216dc2da85bb13ea06dc4e2889110e620bc421852703de155c1188233019e20624fac02d097a2e7c002878b0032005c0fb49c58c5e12cc5c2862d0baa16b42dc85b70b7606dc2ac89c513a620ec441882703de23445d849d38dfa180a4e2c5590baa16e43ad875516161a444fa86fd13a6271442449f58b6e20ec44181ef143e08c440849d38eb61d543488b0b0ab2175422c89c513a527ae50f880e93a716dc4278833143e07bc1188808938b12342d785ad04ae093c06d8107085e2d3c41c807103ed26262d685b90b6a21bc44b8989170a18bc442848d0966116443d85590c061d543488c3f10a2036c12b49899312)) (q (ReplayFast.packedGroup 6 0x148c19780168efb02a40f6817518b61df267dc94d159533d60d181c899df1514290409d814a027266bc5890b160cd204eccef013a335c11281f303e205d415d8019008e0cb4678cb9f07f5257e4af85e299df173466b8225176a0aec15c8243097602944ec809d07f60cac00c409d99ae08942eb809d131a07cc0f882bb008e12ec5de83fb08260eb42e08ce78ca218aa66bccd70b96215a66bc5cd0b96335c5f4889899af08941598bb499ab20c42e2889299a70acc3194cc990b2212441b886f002620324bcc97909b133160d781c8998708ac4c24cc182e607ca513c423144d32fe2e585dd0bb629cc0fc83fd110632fc4098209043620f442f8a2793b202945da8a27134e011a65fc1f9004632fc42f8207107a29444ec80a5029a05bc4d38778997f008c4da815701462e640428cbf038a071c19a803f064a129c1df8347070613ba65fc023136a027c0ab8b99010a33040cb8cbf05de09a44274cc182c200fc39483c106420c2c1a34cbf804626d40518a63008d2fe620189e8933317745398201042e220c41e878992da1fea218c44f086109f613e827b007d03e612e85f30d9a1d6c3b482d51332273c3c480f917f132d620583f0996718dc5c24cab8b9a173c41f4ca999521fcc10387ee995308741058834994f17f44254ca184b226044284c9f8a7231da64cc9e7181930e62c08c38982f06fc60b4c938b1618b2646c26d04d600fa035c53d00d531ee13c8277007d31ce14e81ee87bb080c1ee40f581ea204c298888c81eb14a429b8814805b00b407a4001805a00023bfc02d0efd1df6016877c8ad300b42b4477b805a1dea3bbc02d0eed00160168004800f00b40034b9f805a2e7a52ac02d14a91c3e016870e8d9f00b436746a9805a1aa2485c02d1215009601680248e8f00b43a3403f805a00fa635cc63112216d44474c638b7a16dc44d48df8b9a14c446f85dc98ab0c9c2904c4b8a5213ea528c22f14a1310e10888b682db06a40b64c3d928612a420380a9015618cc1f883ad066a1b5412b8c11820e03ba607c22f1769302e01680070e812fce01684a9170a18ac15b874707e1261e016898697b311645744bd387e20fec20b80ac979700b401f86a906b210e25e2c02d000e1bfa4c4c02d03e6147c4c4851c8eb30ff445788610bae17fc5e58899081e2f14328875897970ff445785cb0bbe087420b87fc8eb30ff44578861137620fc3ac862f05760ae41214bc58eb20ff44578861137620fc2eb85ff097a12a41f582430ca20ae45e1c62d143a07da3acc4170eb12ec65a085a28eb312ec1fe88af10c2175c2ff87fd043a103c32887590c5d2e6e1d48b938886249421c895d821226ca457c5cd115d1d661fe895d116e1d625c7c83f10761dc44204b5d80da02b25adc1b702ed2d4e149861e969f2ccc44f85f711012cce2f985fb10fd29e62998a78959f00b400280070df5247e2a2891e956b02a40fb49eb8b1618ca4d9c13113d518863108743125616cc41689b31062172c35749b9887a0de44dc48cb8276232a515c44f162526ae2fc861a919704cc21e46218b6620b44d988310b962ad41fe89ab0bba149446587ed080a100c5a98827104618842e181b9105225ec294882a919728ac2d9882d136620c42e58ab51356177429283fd119622b2310c6930c422cca465c02d12f6232c5f281b902762d3a515cab507fa17bc2d9882d156a26cc41885cb1356177429283fd075e2e5c5678023105614c440249ab9456015402b89b316b60b142d9882d16a61fb41fe89aa96b716cc4168a2b16a61fb402b83fd136620c45ad8ba300460c941f88621172e209c2a5854507fe20a441588230cc216fc4174b5b853a207a4d5c0a513552d4e1fe8405104e298e25385ee945716cc4168a6307fa28ac09d8b33826e0fd2515c1f90d26011c51585b3105a2074451829f103d2ad62d9882d136620c42e5828f0bb62ad44138b330aea14cc41485c30b7a208c417895908b22c225a7c09f0ef92cce2d9882d136620c42e585db166622b2531c7ed043a082c4108a6310392cce2d9882d136620c42e58a710bb52ad62d9882d136620c42e58ab50bb52ca6105881c956b14942d9882d115a25ec20781b90c42232a4d9c9b309762ad2586c5fd15492ad64d9813b15692bee4138a8d87fe0baa4d9ca8d156620744d9874311ba16cc416828f114616cc41685cf03c526ce586862b0b6620b42e78b33105626cc4108b29137526ce31585b3105a18fc15682ab0d262bec2ed852513652cce2d9882d0b9e14b445b85db114618fc1558afa961b2acc5864b2d82ae13d2586c5b3105a20844518b0d116e26ec4158b2987fa232a586c1b90aea173c3a588fb103e0adc3498589160b20ac456850e95f7209c2d9882d07fa10141fa87ed07e2028c19286928f0b17d43c24af580460d1a579c0a700992ade56f85a4953317cc58985d3153127060b789c08c4312ac25386928bcb2a943b386208b6716cc57983af0bca12142c98541173517962d98af3075e16ec31480cf104e17942c58693026a2ada579caf3019e16cc2428af30842232a579c5b3030630242424183882a060a572c75b15af2c2c4ef45e58b7616d441785b7105216e4411845915d21d6c58585e48b67302c2dd85b5105e16dc414882b0cc220c4048855d0bea16e441180cf104e16cc22c828c959f) (q (ReplayFast.packedGroup 6 0x5a032c5af00c91bbe2d784a909662214377887a8d17173405287fd012621442e682490e16218420182b31966231444243eb9a3612f41f5467f800e0cac67843978b9a33b452187ab0b9a33b41248a47168a12f41fa840f110a0aec2e68ced023205f42e785af181e1e943fe8229080621840a2867f088a111c1cb887a8cff01ec4f686f70d1602c467480990cfe198a5a2c005064a0faa523c2b902de2ad2521c5cd049216bc19083f707f633c44928417081e12343da887b0ffa22144308447148d26962c48c54814302840fa458d865e006a1f6c0ab19ad0fae68d84bb000909d601a81f7156a335c6824035857600d2124c09d0b9620c42e688990b1a219c108827507d6029405580a9100609240ba81730ef61de4012873f07e2129c4d2888a84930fac2e585cd1132029413a858d013a175c194891f07e2148c1248d1903dd0fae2e585cd11322f8c13ac09d0b9616342e688990bae0fac19783ed1a3e34740ba877b0e7e2d140f8824904ea290a68ec3ed1a39347e2e585cd11320fac1f681731a3b07dc5a2c8570a430cc452a82af0562016a1f5c09d0b9620c42c688670a42024c05283eb10060ff410885cb0b9a2264581840f10ea222c462c15f19d61a12290c3fd013a172c418858d10ce08442e6889907f6231420b8921100621d4290881b168a271c47e85e28a4315140b985211a3207da462c5cb0b9a22645f488c492cb287428f48c58b96173444c88b310360ff404e88310b1a219c10888030a72178c3a2896f12421ad645f88748b1b172c2e688990d6a163405489208b1b172c2e688990d6a24842c685cb0b9a226435a896501561cfc68e817502e61de401288c49a3b259448f80251606102418688c50f5a0c0453b8375093e0d7a2c6c5cb0b9a163444c4965814a16344d846b58b9621d42e585cd11321ad4052880312ca206c676c173123d259629c8cec8d6b172c2e6889912ca206c29c8ced0d6a200a676c09d0b9620c410a840319da178a4b2c2291981251614e8250926f0a9c1528d12918b2c0c20483a10f591dde2ab89c88ddf111c49b46b59986215a2c6c32f0e7d09d60728856813b17342e5827511320ca42e582750d6a12342e68899013a200c2d787770efa231439f80a9156a0fdc4a281750efe0ff4433888b028a248443a858d000a04d425a8073110201d422386ef07b5163624684b1075e22045fd8447168a1632462c6b5118a04e42e585cd04ea22643bb877d103616b44b284a7000e05d40f785230a3e08842ba853d10ce224c2ab8b310e5e1cb45858b3f8e46288451f830306a20c024b2c6b50b9609d446283eb0272173444c809d10061ddc3be881b043e00944458405134a001c0ba851f0a7a17044b249a5880a172c2e688990b5e0e8425883af167e1eb44408bfb060621d44498447134a01da462c5cb0b9a09d444c87770efa1ad4246809d100616bc2d681f707ee25140ba83fd10ce1dfc4458145118a146c1d78007096a22044908875088e163426b8b450e0a0c3c369830106a210b2462c8031116123429285170b1a24841a08875167e111c02d84b511011dde2e5809d04ea1ad409d8d1d008e07b42e6889902ea1ddc44081731a320fdc28d85cb1006129c44584051036087c24685cd113216bc2d685250bc61d1449a86d312420d0443a8b3f088e1cfc1ed88c5085d34762e582750d6a34642e685231131346609d83af03722f6600280070e7d1ad62e582750b9a22641948bd90b96173413a8899013a200c68d8d1910ce087439f83fb07e204dc0f683fd0a46147c0dc85250a7a0cd42f1889307521d1418089690d69346e05483fa9a3309d42e58bd9053a215a64dc2a7008e0884152833503e52f662e585cd04ea22643be881b065217141f88b450b8e170443a889f07fa09d42e58893013a200c10f85e30e8a25342078bd91115259644f877d168a224c40d81ef0a4608842ba88670ab225942f1427584ea0aec05581f1044607dc25e80530c6607a40bc4b4186520fea0f4c4bd015607a23bec223166909d65a0827505720acc3be84a919360fec689c32f0662001400d4c9b8b9a21425a0c275056617345a08850970f088c6604b4184ea0ae43be8b410c4a189c02d833107f52d063be898d04ea0ae4147809d168207cc37a81f9170e18ac3a3858919e2319c00280d1178a257c39d4b8784ea0ae415984bb159d2d0602384bb19352ade0ba87790b122e1a13ac77d03e2088c0fc81f7131a027413a8ab702ea1de42568c9a956f17343fe8861102a12a44a18cb310de225c20186330aea14e40df85e30e96156455b42758efa07dc4c6809d0b9a2d042468d130ffa218444284b310f6051420285cd10a209d41274d1382ea316625d877896831df40f8822303ee2d040ba8c590ef1326e0ba877b07f53046328862e9683326c319477d8bae2d04689877d19ba304213ac5ad04b209d444b8d1588922a52608c0a91a2a12cc12b8c11158134563178a970ca11df62e6877d10a1305e29c881492bf101429c895f182d344e2e6877d0cd52d0620784a90bde17343be84a9066a0ae46598d0f112e205429c8d1510c206fc68c85750ab2344c5a085a49a33173468bccd310a13456110863f03de28743184d138b5a181412c86d510a1072e0cf819d0346072a688c32b00a1343e11189c48efb02a466b877d1a0b) (ReplayFast.packedGroup 6 0xa9417b4037874e1c74220401f803e173c2e58845195603cc03b8037160620da03bc4bb097a1e2a01bccab06520fc42e58845195600dc3cf88430b5a01dc41e85330ac6105c053892510721a0e2278aee814f172c4228cab006e1e7c4218077107a158c29985ad0f2a2bbc222844f087a20e203bc5cb108a32ac01b80f307f601dc05380f31956172c422879f108601dc15685ad002e238c2ba855918ae20ec22c830f15920c043ae83510ce6154a03bccd711c500de1f88037081e20ea01bc01f195600dc2a2897b003e32ac2e7832901e6172c42285890f1612f40538575106a16b43a98cf101461fbc6548683107a01dc3a28969167d1a0e2e585cf003e21140798cab065233c404989810a3220dc1ff85ad061e1714180881d06a2057c2a988db0d0526062ab8559107a16f442140a7814e0fea01bc5cf003e32ac2e5884501e6146441b8835100e260441e853907fe086c01b4981865214f451a48e38a46146c29f81768f3305840ef466b87e20fd4198862381460cd2079c5cf003e172c4228cab0b1603cc0b8862481e7188c2e585cf003e2114655858b01e620d4335867f895218fc318466b8b9e007c2e58845195603cc41a858b0c461b6c41c883b17f6173c00f85cb108a32ac3cf8843100e14e441e856315da2b2a079c5cf003e201c2e588451956162c31186db107219fc33586370c6620ec24688330b7e20dc1ff844701e62a5c40e468b8aae20f2335c66b0cff173c00f86230b9621146498caa8cd7173c00f82c90c46172c4228cab0b16175c32884a90c65188e2e585cf003e188c42246298a7e1472312c32919dd18060da81768b9b0a241a44551897a316228ccb03124212f425d833487db027c03942498cfa155c638401f803e09242e7809c84eb14e4408409d813a12ec1f6862704ea27d2269c58d0a4509d60ba827487db027425d84bd07da134631682b305722b3a1f6c09d0976162c31489f4813b13441f6809c89a3346c26882b90576344a268cd1b0c66146455a43ed89a218cc1f6858d07f5134615c82bb0c4a344c02d80510cfe046e0f68522813b25fc317806585660ae415d8ace803f173400f889709a6111408d809d1056019440a8215049216b429c866b09a2218400188850cba11242f1887b0e8a10e436d894d0e460d442ba85510c02154a2a8c5ad16c513462e6809d1056007c44b85ad04ba2dd404e85cd1056007c44b825d00ca154440a401f8b9a092433585cd02360924385886100ca20540df853909a6027441582150fb632cc31988850aea19742f187450e961d3c4b78adf0cbe31d41b584d105b2096c2df865310de19944e3801e89a7134c2e6811b0492238c44b870b10c21e64442865d013a20ac0328815042a14e40df85e30e9e197c3cb8c150ff9134e2e6811b0492238c44b84d310f602744158065102a085412c8ca110a2334c36a80e904860eb41d483fb08721a2c238886e91c7173408d8799110a197404e882b00ca205410a853914c91e6612485cd09a621ec08d809d1056019440a85ad000621843cc86a3112d1e66659846b199a232c15c84390752090a269c5cd09a622141248799112e19ac65947998b9a134c442809d0b9a20ac0328815049216b400188610d47097432bc9cf0eb615465c1879889a7046c04e85cd1056019440a82150cba134c3a2855089a7134c24986570b9a046c12488970e16218432e809d1056019440a8d17042a14e42f1874f0cbe1d2c56f81bf0aea31d426582d904b63032269c5cd0236197404e882b00ca205410a82490d461ff42a887450e9a134c384889709ae1c2c0a288608d47046c60a465d87fa10145fe411b813a17344158065102a085412485ad091a12a4259888510f6046c44b844909a61d1432e87fd0d46218412e8487139d1a8e0528cc310a1197620285518a72178a269c5af0b5a25343698607085e096442880db1301046e12485cd097612f412182b90952221404e882b00ca205410a8539023618e43168a1d085a1ff420285e30e8a25a433e85bd111910b6052822b03e9046e2e68249096621ec25488850cba173404e882b049212ec25e8243057221844718065102a06fc25488850a7212cc43d848d042a16bc2d680f302361b2c39682d90f32134c3518c7516221a442a8842c91c709641278850823712cc43d848d0b5e16b44b786d3085e036c650879881e714e410a85af0b5a178c3a2874d0da61c2421784d709aa03cc08d8c0c8ddf170c437465d888e1bba032c2490b9a33b432e8065097a12ec1218a470f55019632e85cd00ca33b4437840907ea02a43d548c5881217ba32ec5cd19da092433585cd19da092432e8861045223145cf816f142a2142462c5cd19da0194437832111c51976462865c91c710241f848c58b9a019467686ef8b7e21ba32ec2c919da1734124806510de19743fe8321013a20ac2eb85ad112e0974377848d095212cc442887b080a051468a46ef8c5e0fc420386508d5705bc0fb465d814a2efc1178b9f072f05bc0fa41d5895a3332032c09d00ca1734676882a80cb33b40328217042209242e688610ffa0aa46074065849217346768397014a1ff4377868b112e0754032888483ab17341248ced072e02943fe84030dde1a2c44b807b015216bc001886104ba0754355865d07b6238c222887b0872103c1f886f785fe)))) (q (q (ReplayFast.packedGroup 6 0x205c44a8863105a17d42ac8577192134ae4c3825498ab12cc66b48df8412237a60fc46d007d0576283815c965b21d43e0886e858f015416349d78152005a4afc21d12bd268631f8b2c82bb061c1f2815c933334e453d86030eb61d54585892b1a92186c00f82be858f015c16349139a72359a1a1c05502661c7422142bf911e272c44d415d830e0e0c181828906661d5c00483410686359448984430b6a12cc09d89d708ee11ac3548525037206d4291854f091a29940dc81b50a46189c0d88d1d051e057415f86cf035a05846978d310c361da45858501111e2664414415d891a06e40da813b0a46189c68e828f054a05745288d2f14d231543b48b0b0a021e9c4474913830e1d5c1998289060635a466b813b13ae12346a78445051e14946b7854d0a82215c4898d2b183e268444b4d2b9a72353c6b649139226174415288151a5622326b7c48d14f606d40dc8445051e149429186270ab235aa6b6c28f1ad7180c3ad8755161624ac6a484fb18e218626b4c0091aca12cc2214d6792d225343018c1e9acb042409980ec9ac7081c2ee4d61911e227444d86611129357e41e820b0ff5061e28381869ab723946acc4e10f81139647984e50871355e69f889d1aba17726a6cb39112d285e692874b11f6285c4284d3f803e34dc44e4d358b26016a693c57b10a1330e3a1892b0c32215a5f5c8e511092dd65d285dc91af227c2e88896857b1f04430428580ae0af20c3c28f060614941428d35030e00dc07585bf09ca10e446b829f053a0a8c690848d09622f6400383d50f161ca42e98b7491af0a140c3803701d6139421c85bf1a6a14945f588d7058a0c340274beb855e0acc2dc8303091a0a3c2588047066a302c0f9801f1ab5139638e82fd00a1061e14285bf050a34d42728d3f1a9a0b1c69385b9091a34d46a682c7036a061c14783030a4a2fac6a1898b1ab2330a5abc8ff16ad35366a68d351aad35361528d35068235326aec845040220c26adc1f919852dd62ae8b749ab3171c31082011065355e15284b1159d35562588d53800e00143ba4d4d87ea351e1f883350152344269fc4e5050a34d416182bf06660c3448d80a9009d34d602a8d3e9a4f015c38e84389a2b160444b44e589661392470c84f0f0e214a272c4390e3a0e941a083f0850f05ac14381ac850b0a14144843909ca345422080eb13ae238265cc543197117b622080eb0bda005c5094cdb8ea21cfc66d872889cb0a14144828f037206d414f82b5055e10e427285b51a4d345e2fc8c38915722ac42081fb10c522ae45188aa89cb0ccc181852509ca15042a68d3489cb348424684e49987348468b8d490c361da44b085dd19850a1614282891a2a351c3ce84b10871351e14484409a7712dc21c478390921e0c426479d800e00143ce831893af12c400348e186821dd2142c8e10b6a0a2422088e108720a1418189d69a3b17e442b4cf19126288444e49d7851e149442b884f10a617e468e4627803e22542e8889c850b014c15586270c221704142810713ae0c62470c2890872123414783030a4a12cc6a682a519e215046a188e099e30a946a7848d036a06e4199828f06061494272c4e514c92e7e44e8d3b106101be0378cf089cb123453d8559093e148c4c58d4309ca186c3b48b0b12c213ec6a344e59a86123444984e5173e24f26a6c289087212cc0da81b91a9a35462a08d059a0a21526a6c2bf1a9e0d04199828f0606148c2a78d4d0b91353e2fa8854983f307c4484d4d8a4a262c00f86f507e234bc68e8c55093e02943d34d4b803e21cc53988889a9324c444f4d4794e6220a6a2ccbf10d92c8e42f825d10511e3e4498831108a206c44c8867164607f412e878e9a87347c42285d5113135063b489611a4934fe09d81330e3a10ea69ec1bf10bd34ee00f8893108a08043c34d398ab2155c4484d37803e174c4204d35891a2384489cd21122523866908d291a5a186c47087689a6732a42ee4d318e8a1d0c4b4892b0a0231c430f4d27893e1104327824b0c21328600f889f1126328469347c9911e205c3e488629a5f224c68e889c9a5b2234615cc2b0f8134ae3e488609a53227c44c89310e1a24544724d218bea3482693c81b0e3e219a692cba30bb9348e3d78d218bf2227a489c9131a3f17442e9883e922716bc40d88991226211268ec01f091a140461d870d1256186c68cc4e510e9262e4c5889c9a2f1c34477892b0e96186c2ee889c9a2b04ec099843a9a0b215c427866110a133c608280ec89ff13fc4274cef9136206442188970aee1f72673c2a919cd335e1a0833307e12cfe59f886c9987223c3d8889a99571f0444b498b911e225444d87c113161ec2650c8ff1261315662a8c7118762fd2638c581111931665d285e298ab18643b48b0b12c214042ed888e97fb2274449801f18751f3600f87cc97b71f9c40d8893113220c41138844973f1d143a18969125629a449849a99352186a5bac61b131613ea5a2c66111092cfe22c888294f7227c44d8c29112129964368875185221c2523c67d1019290e2fa88cf919e180c42c845910b927d64fa882c946b007c432889104221e1a4fac01f103a20a44518786938f0dac23249818cc21ca23cfc897089e21ea2e7c01f14f5172e00f8bda89cb0ffc24f888a874f12ac2538bd881e70df41c184f6814f007c2724077838a) (q (ReplayFast.packedGroup 6 0x218c12e882c85fb007c44a85d510810b1639782bf89be2c6a144cb8509ce359a0d6c2f505e2055c12341099706339201bc01b002e0fe2018c031006e10cc1c18109093e12cc14485470a8206b42da8d04835b05ac15f86a882d7138c2454147991a094a018c4b3021200dc21980310d52051c1a082bf1a3a11ac14483830606149418782c50a8a0bf444e87c90d9e070c0d685c102d50bf62468a65003e0bf4186c7450e8625a44958a6919e10b162468a650c4e0b1417e87ab11390bf624685db14e634646148882858b189c3a2874312d224ac5028cf0857f09dc1294031828e00dc2468445060614942598d21061e34e415f8a7b0062007c5354289861a051e01b8109051210cc12b4037806e0bf40a385b5087212cc1628037028e0c3c6a84341896212d40034333875e164a162c2c5093e00dc0a38109061a0c3c2a683030a4a150456e8912858b152401b424b9076116441b41d18af22a620c8cc8d1ade00fa0a3ccd7006e0bf400481090b92051c2208c031266074408186110b7e141c2e084b30606300c220848d0a4a299424f864f0322151439e8d75111e205c3d5882d1a7e1ddc5f487fe832312142a7819109621e720ddc209106d051e259803705fa11042e480091266040c6a78c03091a04241818525061e34e453d81bb0c960d0419f830d09ee29942588007058a151431381470666092c46781651a1e209a162cd3919420b1400f87c8858b1eac16284ff87fe2132162c4ff0f5506ee0048933020600e40e882fb0376153c162864905ea334466285228377127c32481948323071417781910375172601b830b006e0bf422080e30b92042401f8277049d1eae44785570f55172601b830d06160c3c0848d890b9115262a48109049d1eae4478c2709f51cfe420829310c515261858c8c89cb22a41038209101500de14484e5006e16d41448549006d17b64188c39105515262598d2117a2301c2468cdb180e1cfc292853b0a9217b43d58d4318711ec62e88c388e7b227468c8bfc86671d6c3aa8b0b1256281449841f591361ec44474037806e0a2419981090a4a13942468bd1180e1d0439e87ab03ea007c259873f0b0217e45dd41f5802e00640fc820103ea1d4a01bc53d0512042401b80eb1a9223023b1ca690af21d8a460c30309ca12344604d8f8cfa201a6c6c04f00a2013469a4d8b8af2227a6bec861052620fa6bdc5f510c234b612e8b62944b34bc5d285dd06ef1d144a68b6e86670ccc144810906ed266641e885f052634b2460c7410e5230a439f437786263622199c28902120ccc1c18d8886670d04144810906ee301c2e08d8b066623042a08d671b09244e69c891309f623bc4b4875d0e5a289440c88971afa2192489cd39111a2244409885f167e17d42bb81bf122635ea460cd8b051204241bb8c07060614946c689988f631ec44608a2493331d0400587290e92007c4cc4ca1994222726c6c28902120ddc67f4d8b8512042418a8d8886ef0ddc6c4c987049d361e2bc82489b0b013c028804d062d360e330884e9b0305d40f74219843221520a3c893113e21d444587af028d35fe3d28b568433086440f4d7d8aee2cc26bdc72d0b4935e643787ef8fde225a144c507051135de40488510fba20ca6bacd1d003e215c404881f0af208545148bba817b07bc05e81f69ae708a43d2800e9ae3156442a4d3d90aa34f44264d279a4e185a0cacca3032a0bd26b7c1c30359003e00b8019001d35b6418821110cd35ae10d880896fb041c5be4bad975a1f4a69ec4591091315669e8812986f30dc2ee4981907a30a442047ef88b2221218cc201042e1fba18bc00507aa090c4c08bd885130c5c14480370666355448d4289862e0c64144833300760d0462a4d498966352227fc5db0e8a25a427f4d6582e2148a6aac071002d35263198cab087134a60368016968b198441e49f5915627d2162c49f19ad092e2468a6514f6189c162824b10a629cc5a2888299570ea438e4c55888226cc1fb42c5913a34641624c3b803e2eea5cfc847052620ca5abc01703e1262e0ba81f69147221c3ff840110e10ec645188ab103900c6449889f006235221a1c9df109d0b1644e8b571a91092e3a28969109e1ec442a41878b02173a076c00501d90576574884e821330ec1878c3b061a057461d834305f60bf41628187070611141818525067e15342a08109090a092c01c85b509160ec414782af13150ec600384a10761262e6a18d291a4234e44c5424b807e038c08a825482130ad41518b9f039a110c084824b007e06b42dd816a98770b142db8187062f0e0c1f28318858b0b141878316957706c40d64317830e0d0416282fb02ba0c5c354827715760fc218bc15d058a0d0c0c3834105f60c0c1f88317173f0ad425b8006946b20f4100882893330ffc61d4317827634842588d6f000d0b166b28317030e359462a838313320d040ae83030a4a0ccc2a282c5053a11c4222828f0b8e189c6908d39173e262e4898d6b0ece32aa162c471088a0a3c6aa82c50c4e348469c898b13ea35ac51a4d55855e35524cccd65062e061c6b28c55088a11c418185250a9e0a3c581848d1a422662162c98704aa03a4075804f05890d0e09d83429aab0ac46aa83f09ad312cc6b387470c55359e25983f09acb061c28387569ab704dc19a4d318c4e22746ad88949a5f) (ReplayFast.packedGroup 6 0x22342bd8525011a20a406b87fb042e17743a5874311f624ac4ac828f0cda2d6441e466d87e20c8411487a51b09035e414840f0be61f5c2608429047e055c011896d01b2035c41e8a3500ea028c2ee8c370e86096449588dd12b20494147849d05de0e2c0e28334811b14942e3886d011a1da44b08cbf0bb608d620187fa811b22342bd889112b20a3c336884f046a127c1348d2b04a2263c04681de8cdb2564093828f046a103c3eb84c10852055c01180d7109e028c1348251093a2fc41c5833480db02240008d610a9e189c03688970ac619b429288d3105629b469d85dc91a7103c24f88970be614942e3886f14da176c20187fd02ae25b42bc883f15321f14222876b09de2b7c1d985a28cdb225c2b185250cda176c2ee81f911a620ac69dc217040234ea469c40f091a225c2f985250b8e21bc20187fd02ae008c06b80a30af2234c3b3876b129a2b7c30185a3088a0ecc27748d38fb613042148959051e049c428849d04d20e2c4698bf1048519b644b85f30ac61f6c29287450e961d0c4a68adf1256180c5b8857901fe168c4ac836b0cd92fc60e2815700460364177829f00dd01b60008d610af601b420e84f58bf21f12036c66100023584313852500da35042ee85c7105e085c100880112da210a036c48d0cc202240008d610a9e189c2928cf11a82176c2ee83fd080607e440081570046036406b806d14822e72204c20103c902260008d610a9e189c29284f51aa22fc4446889110be15ec2f984090f8a2eec3b481f9043a081c10889610ff620f441487590111102644188910fae10246c885db0bba310c6b187a703f220a4044883c9b231d144a68c031b13159c6bfc45d16252fc62928bf1112e21844428d7f1b12176c2ee87591ac610140fc8211107e1ff4044882a9b1317cc2b187450e8625344958b13081a186c22e845f052a2f026bfc885112e1f6c2468d7f0bb6358c32e883e9aff158c3a2894d162611746014bf18cc221942bd8d7f0cc2222443285251a82176c2ee8d6307fa10140fc884310020226044802317e1354600086271ac213d46a84d7f9a9a20ba6a8cd510fdd35d649687c48fdf223444b886f110a1fbc2f98d6f87fe230a6a8cd510fae2244441885f10da2cfc2bd85f30ee21d143a1894d12562c4c3e285671805354629286611a82352a6a6c2110b9d13d624f84f49a9308443f64d418e9623ec0c64d3b8ffa25b441f4d3193660c840ed4d2f89da0cdc1f844f58c96103c1f8833706420cec27684f5025611b46508158811b038c0464d2b82c2172415e88f31b0933c6330887299b717e40fe8cda98cf001c6334cdb94ca00ce4b4803299af08d40b0819699a308440c34aa38bf22a8a1f6c08307d93316028835c998708fc0ab82f8994300dc04f83f48e93002c22c87489873343426c4c298be61d6c5bb80f8984f0ac4157873c983f33f440f4bc5800a2f121c6c38d0a192eb65d687cb07fe1f4a605c83b182a1fe2603c221064a0c8464d8d7e980717cc24a8497118e194c22f825f0c0d2ff61b984fa84ff1d3c32f8745129a097c13f8606884b09842124a678a4a0c0c533803096ef1c045bb4bd181260fe258fc39506a92ba646c8a8094f723ec3a58cbe94cb1c6459c434392d20d0a0c8c723129a2ba40c8890694830c8400d4a2586b2013a50bc21b043a1faa4cfcaff188500062de80008f3b1e743a249338e4610e41a885528d7f19cc3b5400180021afc42b43f3893e103c1f946bf8d7e000442946bf8b8a1afa498c99507321cbc26f8a86922724b4484433b87f60cec1fa48a9838216a235fc0010a961afa3e1c823040220da35fcd230c4e149442a88a903c215642bc87c310a2202440f8215116e31dc5dd8745198625340938b6315920dac35f48cf842a087c3f648c19012082441948a98c4e285a282c5050be6225c42188650af62d4a282c61b0c2e15ec6be40018a0a00023e4c26b049d1eae47288948f3b1c8c2a9473f8e7e22722f6c5491a7500062de86271a42000444e889f0bda1dde2e288308bdb22642bb85590fce14942f6894d0e462b245b18d2d163e03fc1b3866f0d42239447d84df0e961cbc2ee85a5042a07022f6c5250e8a177410a854b10350c7e4cf8618800317142a58000857b10f421c80e306b200fa0c8c44502cf0d4421c40018a4a000424686271a4228143b3894d02ce064444d8add16c50646502876909be15e45dd85ed042a239440a40018a4a059c094800082cf15e46908627057a1e72000c0010a4a059c2bc8d210c4e06a40c8879d049d064615e824e800300c42928777113634bc3ce8191000203ac07187ab0e81064601e803904ae0644075831f0e791e761478d308eef348431380310a4a1e743bb42ed89da0bb427747778af20af400087c90eed000600082508f9303ac071804f0f5700fc1ac832106011e7629286271a4215e415e8031007a00e43ce8191049e2dd412c874b11f63534313852514491e763138d210af20af43bbc25701d605e418f8243066a2f140fb87dd0f150c7e18f8050857b0a3c15e8619053a350239ec005181517262348c1e888303ac22088f28a930d6c028450786b6001a271c2591601121601e8a40857b2e945ba874312c224ac15e444188860de469542bd857a18645f687c10fb603e444b4433800e03a422140318062335a0fac1f50683))) (q (ReplayFast.packedGroup 6 0x10a40c385550cba20ac3fe82170bba1d143a189690e4624ac2bc84fb18ee17e451f8a6915a60da41c883550dc6030232ec5250c4e01b426581870aaa19742df89e315c119762928627000201b406b84cb0a9e061c32e87c10aaa278c51985dd18860ff410b87f30c8a127c69747c18b7e234a32ec42908e211ac32e882b0ffa21bc5fc874512de232a32ec65d12662eec533465d8af21eec41387ef104617e42ed87450e961d0c4b4872311f624ac2af8a3f0eca28143e0840d06aa1b8c62941878996035c03686270a4a00c432e818710561ff410b8b46830f189c0c385bf0c4e28a4570ca3307132bec5ac87f4830f15e42df88d317e2061c1e0838906a22b841378d1d147e1c8c5324ae19a822b820c3cc7b030e1fc25f8c6110c8a28a4570c5dd1886085c3f94a298af228a2469c8230fda155c20189ae8cbb000426580d700da153c313852508e211ac469865d05d5234e31388d315c22eec4244ae1904e2b8441148d38c4e234c49980b5177735045fc8b5994e61fe2499c933030f085c0c34afb880a100c435493399a21fca469c7ef05d5232e3fe821708e222fc43747ef904e10143f6460d903e085c3f844cb80da00042a786270a4a008c265823f122a24cc44a857b0bf2155c68b848d082e1fbc46587c1051e214c137860d08720d4453b8a3f0e4a2c2c26f88d28c1b1aa430681c705e11fbe49988950002153c31380310aae008c29284170fdd13862708764926701b42658627126615e448a8afb110928a62fc8a2895f717e42928afb0b7e21bc5398a298e8a1d0c391892b147e29a41a88a2895f711c4546886e9267189c000854f00da035c2658915004602bc20b89330a4a16fc5338ae19a8229ca533c0b5109124ce2bd8525104e155c53388cb0bba2a8c100848d18152456322815708463082265c4170996155c44a85790002153c011862711962a8c3e0848d177a1cfa465c5251229132e2bc80d70c4e149457d82591266232c4308885105608442fc85570bba31dc5dd874f091a132c32f8417177a35f416a48cb9266189c000854f01ae15e4011806d0aae2b8420b88ca95f715e406b86270a4a2bec430882b042217e42ee8bbb0e8612344958417177a35f45694afb8002153c292862701ae01b4499864f15f615542bc802315c2321c4654ae188e22d646a68ae096b31494411882714e6105c5334afb8c2211c457d8861105608445a3c55714f12bee5a38afb10452d1e6688ae190b22a3442e493380da11ac2bc80d70c4e14945708861105608442fc85570bba2eec3a2848d12652b862ab8ae0922b1da43b58b0b09be2b7c48a48cb8002153c01180d70c4e149453385dd03f20ec45da80a514a2232c0854ae18002108c2a7802301ae189c2928a670bba25b41d84a678af614943a2874b12d22b7c47d89158b460ecc469c5250af6299c57047ef8af613f43868969122a1cb42868b470b450afe43082111055065615f876882cf059c51f40d78b8201b2044c28f152d01b600086270a4a35840368893113e158c0ca87ef10620224401821714f10226036852500023584449889f032a222c2a780890fde22a443a841f01ae355c5de80a5096212d43da8bd887db03ac1f647ef9116224c44f8d610fde22a61ff80a6811301b40008893113e158c6b0862701121e266b68a78811301b40ca888b0002224c44f8d610c4e1494044874514e61fba0cac06d113e000444988991ac2189c29280d7032a1e246ab8d210ac6281c30284e310ad022604488988f13189c0008d6100da035c29285db0f12200c20187ef8b8e21d23c4c6270002358403680d70a4a176c0ca85dd03f20ff42a785c702ae008c68c80d9010208d652083f0832b14942ee88671ac60874422896d1005035e03680011126227c44c808d8e8a02264b4893a80db01b4000808d110602246b0854f0c4e149406b8829032a176c2ee83fd0f4e28d401187ee832b22442f9888d0af61f5c164817d0a4a1d143a58743129a2b7c4958b810c2e103424b8045181a1a8445440d780da000404688831ac2189c29280d714e6171c43640d78002023444885f3111a15ec0368649011235842a786270a4a1d2c3a188fb1256185c4ac848d051e035c427826904a21ccc0ca40d78af6105c5de80d6811b01b40008d610a9e189c2928235011a176c32e86610cdb222420288008cbb221420287fc811b023453687890af61984400882f042e173a11ac6270002153c6b0808900da023429284170cda197441782350bba08044218bbd014a12c425a87b507a908d631380010a9e3584044806d011a1494336865d112e15ec11a465d8cc222144158a6d0bb61774100883f0cba029425884b50f6a090a336c417091a2ef43368897105e210c2bd82010b9d19b633085f3110a20ac41f8495092e08043368aa08fdf2ef40528a4b025e12c41fb87b5000a2902046c08d0b8e14943f7857b0cc2352c11ac743125613d2046c08d046a1e2644b88850ffa17cc24a8497080a230c336c45d08be2f0211ac5250cc2222440084051a82176a046c0230b8e1fbc20b848d0a4a19846a587450e9625a447d8a670eca0dfc51d406d811200046b0854f0c4e01b404640d7963620f2046c8910be622342bd8525011a1f145dd876912c2176c06b8829146a085c3c440d78a4a171c6a2823510d90236207849f1122) (q (ReplayFast.packedGroup 6 0x9744e644b989720adc31741418282135a678cb8319e135be2bb8248921f243c52e4d6386360d1239ac5f30e6935460748d4d887a351617382549a770be40d882f2968b2d144214b9b973621d2699c5a90aca0ee2698c66110bd0b1629382c516610e5e1178396969709045a54d2f87020f0a0b1c1c702c60682695c423029a13c2692c315007d34661cd838f0b4d345e03e83da805f083401747b18bf21ec2679c52f06d1252600f894888630f142184cf1841e22fa673c1ff117d2dde2f98b76928f174c4a34cdb8baa336a017c537005d335e00f8cd898ef007c63b43cb803e0f2a514c22114512dd600f8b7499a317d46964ccf853e093a65fc01f1a6532b600f8d24986f007c61b4317800e0c5a64fc01f193d29e600f8a78935f007c4d748f5803e23d251bc01f146d2b6600f8ad899370a7c66e4c89803e358a4a4c5fb1291289e1128a26886317dc218415f8802057a0c1c0cf03052e4e2598b92987b0acc61e4b538ba62d4a175c01f05d51e1e00f87869187007c4614c87803e32b260cc01f183131c600f8cce9543007c55049d5803e275251ec01f1479102600f8408954717445514337895e0cda624c1c719ad2fe600f8bf880ef08a403b4bf7803e312238fc01f0e3d2ede00f8bf68ef705d43bd4b1f803e2eda539c01f14e5293e00f8a4e93d3007c4f445e1803e17822efc01f0bbd177600f85dc8bb7007c2ed48b1803e22c231dc49f0c750d961b28b1e9157073c45543a789520e9a1aac36506a900b60d5802c834308fc0d04c2180be018416c4c0b827e135a5fec57d118d28ee2da8a3a96b30dec2b84235882a08d41fa42199a8608644424a3b8b6e28ea39ac29303f62d6234ec69d0e692fc61428632947721545f8871b082228ec1fa463b88220fd431d871a9477214451d863b8c760d825f8c1831a092eee4448883110a19844454bb1884e008c53a837f069d2e6e678886c96b319ec07c4b4793fa03e2546c867106209344014219910621ac4458827102220ec2958cda811b02342da82188a8f155c414433b905220145988820843302342a38a8d011a0cec2a682188677023419d8415046b02a411a4af594762152570c57b113d2b362bd8892951b16ec0464a7b9762180a51dcd8310ad1b9600286e49453326c5ab49e38eb62dc24cfcc71112525de483884e92bb18ac4ae862e83fb07f4416495d867a291232ec43912ba110a046c08d10a50dbe15582ad0e79023604680010cba16f41b748cb90b2208445f87f28cbb3334235863708720ea4522862e86df02340a9c5bf02a50da62bb8b1a850b01541424153803e213c4268a8d1091035e1b78bfc811b215404680d706d2353c00085c50a4a054c4288809103e19742bb85591922211a3e0c3a90b211e761d683a9060201423cdc55914b9197631f89b688e7104c05643378c7e1e6a06bc08d0002035c2e1833d003e149419d83b1002e0c846b383fd0bb61d1442a8d4f129a1c8c56484451af210e42ac8336876301c4566844306f210f21b4c54b01190cf61d68b9a866f0d4452e40d78002035c046854b02a5059e1928d6682a735dc2bb885081af339c319408d80020234317862b0372197419d874717360cd2046c85501ae232c00f8525011a176c00f80010a9e02341fe885102a618cc2ba8d670a4a0c6c286871912d224ec427415387fa000431f8525003e17740fc80010cba359c1fa8167008e0cf419b81b10572054c0cb83b102c21722046c08d10a1059e00f83f5066a02ac0518d32811b02344274153887a13bc4d981530f29035e06b885481db0da40e040d78ada00c46a780ed1196153c00f852508e6035c446886f110a35e46b740d78aea353c69c837f01ae1c943ad8603088a059c59f40d7803e137c4b0850d0bb6035c18d83fd15e911ce32880010c660aac1568335067503b646580010ada00c4076893f0f82014c099897681db21542b680311a72353c465801f0002149407685750b22014c239843d087201bc1a883e907fa1e742ed44739a72353c00f8525088a11cc23786030eb625842ed83fd067634c46b340ed8ca2000407682ad0db503b6328856d0062232c00080ed087a01bc67940ed88e611bc07682ab0db5234e0e382ee9197234c46549338e46297248ac0231475234e1928b9c919734e46a7801f0002149419d832517260fc41d483fd082e18cc2ed8ce70e8a1e544a6843d088a180c17588908f83119c49f841b00de0fa23c4c37908851c5e1568ace8dcb001c39441db8a1e2232076c0ed000e076a35ac2b90c591976259813706750d0e1a1874482bb34f40ae44cb847e0bda1c4c4b30c55035e00f83890bb501b604f80168003035c000806d0c4e132c445865d0b7e21d232ec893151a2272265c0d7113a01b43138525099624542e088031062085c2ee874512de16fc35a44cb8002035c449889d00da189c2ab85c10f11035e03680010c4e149406b888d111e132c32e87a71655197629286270002035c446888f00da132c44184170b8219743b484df12c22a1c2ee831b117228d232ec5f90fae2a8c206848d092e2ef451a85dd0caa1d2c36f88fb18ca2a1a265c88d0a4a132c3fd85c11052085c64444cb8a4a245442f84cb133e20a2265c5250b8e21b453d88e486d31b9435040d781ae14942ab87171129061e38c818c81af132c06b86270a4a) (ReplayFast.packedGroup 6 0x2a761ea8a9d0d2535c66a78851115e1d143918d7114b931b60de8ab8921b31b448683549b2317d44614cb9914232e2478c8f1116136361a283470046153a6c2c5331051360e5b7882e9af718fc67047c18daa1f02625cc43164f253c6684a33964e2b0247fca3311fe312a6acc75b1a3725842ef42358966015c19885071a3608d26a8c891105e1f3440c4d4d865e1adc073801a9a8b16241bc890b0ee532e665c8d309a6b14cc4484d3185d6224268ac58b13d618ac155865092ef353c391897719e328fc4484cdb929e176a662c67d103132e650685da86f30de40034cb58ab2327a5aac6e50e7a0f544838b550bb531be12e8c3697e305c43144bb185d6217a37bc65d06ba1adc01d89b28a0f16245f842358332141c6624037806e12cc11a43ed857218ca01bc6f70966102c65a878f06420fb401b423d964608f2488c005000e005237bc4b31762244465a809f0dee19725d8c4b308161e3a0e5c1cb143a3642162cd39112e0b1444844b7896e25f258acc6f0b4518ee0b9823113122cd22f5cb4305fe2d42188c16b06220cb607482b704ad0c460b584b30c760c442f5832c862305b40b586a901d623cc00284430b120d5c58a83108d530ad44f5432d82d605b400c832d18d627ac003432d8b120cb428d463b8c7605aa173c6a905cd2a6e2f98a9b0c2d2b1e432829310851c6e1d583af0a3517ae2a0816c82d705b42a0816a8a77181c2b18b2282d714ec0b6896502d6014c635898f0b1905ae0b6853b02d612d469a453b896205ae0b68ac70b6a05ac29d856d00620de46c680eb0bd6365a0b5c16b02da2b1c5a1844301d61c6a563c16b02da134c38dc58d0e351e262bc889289a703ac3c488f28623122c08a8c8082d7134c02b816b02da2b1c14e831107522d0c1d28cb88623134c0b685b50872110c24280e301d600fc0288bb106220cb41804ac789a616d42dd85b7176203ac6a288f28f131e2456347a3906a210c12587a289a705ac0b684d305420a7c69a44d382da05ac2c98cdb01d203ac02384d299b716ec2da8d4c98d72d4402387470a39164e0dc85928d7f17e435f4bdb8af217e42ab86bf8aa61afc56940198032006c28f4bb182da363453a8379865a23220b5c16d0b6a263c2db8a75176236342c6830106f205aa0d0c00703412ec64798bdb176206825edc8f30b1a0fc42f589649763015c02a85070871259628f851b036e164a3b9c9650ee52e562bc888a96af08c459a4b518a3e287428d4b4387520e9428d465b95ea0cd432d4af5846227120b6c16d093e10444cc82350f1d2a364d18800886f10dc5464aa38a5e28ba54eccd101a12a36330886091f335ec41545c98be623e215ec04f0b920af251dc2bd009d1d8e2ac87628cb708c432d804703e10c7e2f9831e93471ff433087fa8eeb34c4430452b9a1a0b5221bc579134509264228b45107d089e0fd81d882db05b42598a3b082a359c1fa83250642089c19a82b5131e068211ecd391685089e4de88f682db05b41244219905620c44178661105105b611e85d7086e05b42da8775091a16cc2dd85b7043234846a182271a7214ac22c8a6b17b51dd620a85b507e20fd42db832506420ec46c2452b912e227c6358819108614ac66d44338fae239a18bc3870ae5068600d801707f505b62dd823d0b6a10dc2db8433096212d420a854d062e0a7c0e2816d131e1dd20b6c1a102da093a219c5b7047a16d421b84150a9a17bc1fa8bb10f2a095c150829f062d051e02a805301d201342198379028d10de11e829d045a26143d2823507de2d5c1278257191a10dc1858300942702941198d15176926661f885e987ea0c842f4497581560cd23bac775015a2d423c7c3f107ea3654192878e8f47210c4e7881c8e5710040a284db0b420b5a326c34d06960df41e14597917e207a11ec23d049316d442885b715e9072e3bc81ca847b10542da864d049216dc69c8bbb17361e8c2cb823d091a360c395423d87e20fd41928321047a1e3e3ca86b788862a7421e423d9332350c2dd823d0f1e25d435b47a38b6a16dc5cd8bbb0492193452b85bb0b661e8c2468a13151a227a509cd391a86360c5518865100233c43b447a387ea17bc1d88d50849316d4690864d0b7616dc5dd8b9b1ade284c11a848d172a34e42bc8d5904921164589875512561e8c2e886168493219412488189adf08c45a64b959132219c5ca88929ab32234409852f0f6222324e2c2af13892a1e6ac8a86900f155c59846b78af21adc403820310c2208466d880a840707ec1018804847b350c0fc823d0d6e22644338b959ade206a35bc579100e1adc430882110162e5466d4807906a092440346b785260fd404986b69b33183c12a4d7d83f60792551c9ab154635f26cbc3f107ea0ec41d284429b2b0fc41fa82ff1b271e542214d5187ea35440564d918366067a6c1cd430bfe05943aa892b0a09284e05282331425345602381f282b704340ad422790de1f2c05a882310da21cc4068227106d165e44f8d150b2d2f865988be10e590b164328843058a20625a1c88d10be204c448852f037e17d42bb8b42858b15dc162472b8e5622624ccc88d1126204c29789988b2f225c4328891113e20642cb884297372e6c4374d79807600e42b9472b90ce227c422881b0ab215dc297872a962f15640b2478b8ef20cd458b878a9aef)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12cc02a808d02ce0cf44ae86430db5059e09580550966059c192892507132f4c3ca88f30886182c1d4838882cf04ac20b81668a0f04ac62d83310b12249408d84b302560cc449284b70c7201542838509015a1e546cc88f28a130cc41bfc41707e10d6657d87f507fe1fe20c4c0a3199504ae259808d034204cc36d812b0b21061600f8ad4825704ac04ec1e1013904ae2598031011a0684099890306fe1b6c269812b030a2e4c4a08cab026210f429e8485062e147c1a481890a110616259808d1a9a0682095c4d3096623f404681a10266240c0188c111a9e1b6c2ba8329172625041a8812b014604c437b843d06b21114245878f022a044c3a285df05c607e45af81df05de061448f490b909e215469e88c2826704dc09981031249240e04686db0966164426981a112061bdc35b80e7924a039c2c64903811a1b6c25985910c5e068419789410262182c21e41a1800a0682269c08d0966134c48786db1216051e2c884b3011a134c48786db1822240c07481470879243e15b81a0921712cc04686db0b22240c129c0e904a618ba481c33512162492476c01f11d91f0669c88a119b6180a38ec5f50ab2243a2f6c60b0bd91c5e2c88cd28d77310c29688d881971644065873c8d572394415455f8c5e25f4151871689ff2e9c379855e88df05cc31443e1840e20ca1d8c7a9186a205a129c43d0c1e094a046c08d04ef12cc0188c0902d902360298057096600c4046888710e209dc44d83b1055627ac3178633112a28742fa8c8f0ab21d743398a5d06a20f845198ab503310f8638e88528763023413b84b318220ad44294277811a09dc42942c580121aaa143c86f10b220dc43685291911072e27f8848811b00c43e0808d09663454063c849109a21541f080c5929e323a046c05709661f0447e846f12ba18e404685db115e177c45085c5057d023625987c1011a0fb42ba846f003e1d2c47d88ed10a1023625980570f8223f4237895d0c720b140468b8f115e177c1038860811b1f0423782870966257431c808d003e21444238833040e1aea046c74b11f6257431c828f0c6615d4046801f00a6015c428883315121f7418d8809124a0fc41d880ad018a031c0e548fd87fa359c1fa83210ded1aee3a5874311f6237454481e506361aea237c7c100a6015c25989eb0b1606d423786f7065224923e0c277056a014c02b84b30db618bc50e865114661bd615a84b3131e1bd213bc2b509661b544c782768e3b015c26986f580a6013c355c32117a51976103885e8b9b14b444240c384ba030a13bc27904ee2f2c027451794ee1732237c0090a46119e17f8198886b1a4c37a8bc487cb1e2c56743e18ee221420e9c1d311fa177a086c2f105ee323413e81ab021a0a2a1bcc2111ab2273a1aec9610bb50c4e3b8852d15fd0b160188848850f14b4428423d8a66213a0fac2eb109d0736175886c8323220c33e881082b31d0c46e81e51065053607a85dc820b05cc4d241038cba110a065c2b70c6503262fa81d8817b158c40c408b83ce20f2037c8ab114a20b202dc2b90d5500de18c8b290fd900c601b819108ce128c20d893f0b8616fc21c856d00b60c0c1898cab0e3a00c402a8057077e0e9427684ef069a18fc0818159007e171c01181cd16860a1c4508d3919a627d4162823d14f207d202dc1910946119c21c8351006e170c2df8d39127e106c1f485c700ea0414045805b1a9e01bc4d98053029a0cdc196813309de18cc1e085751a1225dc1918745017a0324416889b068222ac4ff40bd817a07c428b80cb0695032645285dd0a4a147c1a5802302ed016e0c884670946106c21c83e9127e171c04580c900ea0d4401b85c30b7e34e4074805b1af622845df835d113622541a0857716c50d7645285dd0e8a253454e86d504b230dc6c140c9877e0e94064405b894624fc074841b08ce0fa42e3808b08721aa41bc805b06ba0efc19380c989de03241a3405b89461aa41ab83c11222016a0c4c18902ed06460c883e5032212cc21c88c50e3906462e18191006e214c01b846f08e211140c884b3144a02341f08a77086a19741a283fd197119761d289b887c311bc0c884b30cba0f841fa478f9a722534391860319e111be0c8803710a612cc21e85bf08720d440c88a25065a01bc1f483fd1ae10cb64de81330c650b8e2ed85df06323612135c23f05c506462e385c3096600dc1e3842904d6221c44785570b7e226c19688a1112a15dc0c8872d0b460ed4237844508720d445b182590f822c72237c5f51592272c3ae8673121a241a196c03711361aa458e85750b121cf4074843d088611141a88ac91206241a135c4b3006e09ac2378471147612cc13583e10f1e12cc135846f07c20f9401b8471163a0cb45aa891d122a16425aac5890786244251dc2b30c5e19446468ac0944b12cc581491d875a0e8c6c6491584d611142378471083e00dc4508057078634e448a891d161625842ee84fd146924564178843112e24541008ce2922b34e400f8d51112e2454544426b896600dc21c843d11e60d4407485bf163a0ea4655826b01160fa41fe8a3b0b22291436a862f0ca228946464a3b8aea00dc3548d450a4a2d52135c4b3087a03a401b85bf163a10e41d48cab14ee23cc20f89110b22291436a862f0ca209ac51d4b638bea154c4818b6292231aa44858911068d) (ReplayFast.packedGroup 6 0x4011823f01aa020452083f7000317041a581ed0a96027c2b68017082e0df4052809b03da1534000802306420cfc1a3830b04fa00fc0b08c49157605ea1bec23f010a0d7e0a88b98867f0cfc1808375073a0d7a1a5c09f082e008c1a5801706420d1c1be838986ea0c021bec417047e0df45cc815107110df611f808501720faa1a5c09f047e0d2c05c815107120c2c00b434b882e08fc5cc808507d60c2c69443278bee230a000c031000107b60f6841706ae0e2a0f6c09b082e08fc0118085017234a40f68321069507b6694830b04fa00fc0e381ec8137105c11f80230a8a0eec04d8335064e0d341d1897a8137151411f8023082e026c09b814b009a2e641918085069a0d2c1be83eb84fa234c01f43bb82e207140cf43a9864e0eec1a441ed874a067c17781ed02f50e9602b8053038a067c02382ee871708fc0118b99069a0d2c0a8837d071309f43cc803e86af027c1908016867b105c5cc43198aee2262118c3c51101089e113816b82d6215a113c23b106221d41188845048a200c03d824110ce22042da889f169e0974227822685c709740df8cb105a50b7e018884a85b7124442642bd85261c9c64442898b9a0ffc45342778416177a138c11d03c508162ab8a78833314b461d4133806212c41948964825717e452d41038bf230ea018c2770061038e10287fe818f069c0d582f4811b0cd43bc84348063031c01884b700aa02342518b850c5625746b483a9075a039c0814031818e00c4071819910a5038e071808d0c7e031c02a84a3074a03ac09540c78062031c39e81330972214a099c0c700621cf407180e910a504a63ae8adf0a4a28bc2a28816806302342518031025204cc19e862a826700c4063808d09462e1409981a082b30cdc56741298062031c04684a30972039c5c2862b03421d1c6b483a9020724942098d9281cf0acc3174031811a18fc09480c704e2211c071808d0c7e128c073832d03420e944b68031109217d43f88851149e040c3a240e781c6023431f84a302b2068409880e684e3023425180c701c603a40d080eb033204ae688812a83330234251819884a7202c10f87f2846b159c59041478a5a2afa094c0c7011a128c0948b850c5604cc0d08747075235a419e89250886104c15987948253031c04684a30c7e18dc09480e3065a0f5442a808d09460cb4075814703330acc66983a9075a0a2467f4147828e0c6c0954129811a18dc42a808d0c6e031c09480e301d203ac1ea8331025504a6046863709460acc669858902520f520b3c01f1549031e04684a3018e04265c281b90c55040e2ac8234818f031c429808d0c6e031c44d85590c7e218c018887109460ad435481090dea1b6c44a875b0eba25b42ba8b8315be1ffc36a8aa304b2205c68789cd1059038e04684a3087a040c27383f0818f023431b863f00a6128c06382b907da27ac2ba81b7156a038c027819908ce0d4442a808d09460fc46a787590e8a253439189770b8a1e6c47c40e3811a18dc06384a3057227ac1f68575036e28540fc8167156a17d42ac80e307fa29046b34167811a25b4251803110e6200444b84030a5a061418d8b9c818f023431b863f018e21540b38d4f003e1564428852d046a1c643a28a890eb20c6c6b34235811a25344998ac906a2111467f4167811a128c60d40c7811a18fc31b84a30d52014c15a898f02560c6c0a3801f018e14b45448719129a0422063c08d0c7e18dc25186a900a60ad44c7812b0636051c41f80c70daa09c415e40c790c220ac06388f8828f007c421889710ca14b42888c8882570234251892508e60fc2071c0e311e904265b780e384b21b52065c14b0995031e084875a811b00c4046816d09663022046c0c710a600c40638871110e0234259842901960acc66987d90c5e15d4071889b08b2134c1c58589075a194444a8925191e02943ad875d0ffe1bc426f8673158209a4416807b13da0f7c2d787130e39038e159862f19a6038c1d4860a81c7334c39e8717006b07a401a40cb819612cc58e812b00aa0ea41d680e2825712cc58e808d028d032e063808d0966032a071c44301d62f4a065c0cb124a0fc4071873d082e0e22071c2b704a5032e07183250195038e198832f0e7a03a435b40c7811a04ac07180c7064a0fac5c9415980aa0cc411a83571725031e018816701c6031c259850701c60564095833d011a238a0acc4b301c6059c6a78d390a0e0fc45c983fd06a2056445085db0e8a1c8c52e885082b304ac07184b3067a18ac1d2850707e20ff449280930db60b6c16f828f0062059c02a84170f2a2d7421e8445090a05640ef8a0f02d1056600f82e30e8a05644a68319159220ba173c873118621b2071c03102ce04ac25982e70566038c66942e78062059c09584b305ce0a8c36d80e3931e0ea421c844301c6122c1c1879c85cf12cc173844107e20ff4492809302ce3044018828f0b8a188445285df0e8a1d0c4a688dd0812210c2fa87a285cf04ac02a84b308820b9c151898f17a50b9e25984410062059c53a812b11920b9a220c16702560eb419586db05460b9e259803100a223cc242844105ce32021f5c3eb0a91141e192812a874b0cf414286da82cf04ac259808d0a0e059c284895d0c160e941f585ec8c17182c21c45098966059c09582b319a618bc1d484390c1e2b020b3c5070256)) (q (ReplayFast.packedGroup 6 0xca460483af01591c9e31e89548e3b09a4404471785560bda389c805042e1fac5d28ba303f22ed414e88088df726dc19b86fa8e03055c21184f68abb157428d46ff8c8a184237dc4ad00091bde4958ae6895f12b425746f585e60be40d881c8895f12bc00240a1845e02822bec20d12710e36293857d071a168a372c6190b921d9c227894d142221e236dc75b12c2177229ac229130905fe0df853502fd0b0e02a805705851b262dc88748b5f25fc2d786c7856e0ad400245af92fe18bc6498593897a001228ec3c50d9113d62488a98890b34845024359890a225a06ec0dd14550ab62ea8bea801f0ab4155800e83a30cbc094c3f1094e02b61fb85af07e10146054832907fa0fdc1f8848d027218ec24f84a70952014400280ad0c3e2ffc29285750b2636040fc822103a2223c438889d10fa218c2ab812910a628ac54b889a83a317743a1892b03a2100c27a887483a3200c3fb85fb187502a61ac88a280a30ff419483f107ee04e4054863b091a0144447887110fa21042e0889d1136158c22781d080a31b1c2a283fd06520fdc0548b5f0a4a0fc409c863b091a17742e08b4f1a721d0c4958745129a34fc534805110ea0f4c28e46d39a7229e2363c3fd0d270ca42b2463b8a7a187e38d8b508c3b14cc43c451d8c06227a150c2a10009064e0c982f8886300fc24181c719850b06160851c861b24f46af85de809f0bac43c404d809a013a028cd3f0619013e028804f00090f960ab842304d50f663c98ac887ab112442643a78c8a1b3c179439591362a6c44e437190f214d44074335912214d440c42cf8c7e1e3215dc4bb097a0ca46b28004857308945da409f87ea027c2c64285878a0a32082c2b905760414002410b80462ef40528a51025e042a121c2850c5a0ebc31741098c3e16b430e401b972e1932008c4a90211001e2ab886c800b00443728007000a003c121801b0a7a1dca139c53713bd074e03d8b2e8337264c2c38962801f1bd439e819b00162f1429885db0e9623ec0078bd900162f1437a8a5f0e7906862bb8aa2802b007c586400f80162f1437a873d0336003c00a40d1803e1d2c47d8c78801f0f943a588fb19e5002e003800500221b9400785c3001500460cd86f505d61cf2007c01117b2001c00286db000e0684349800f01a21bd439e820700222f6401887d1003e066c00285df0e8a1e142e08750834300445ec80310fa217f40088bd9001e034437a873d00621f440d083c5003e31120d0c01117b200c43e8800f01a21bd439e819b000e0014363828f03a60f542fb80150e8a24d44a686d30342002c1e2844f12021c0437d860307b209643c5837104a2199c14880db163230fc1ca843083431bd439e81d307aa00445ec8031001e0344003800500360cd44a189b118ce1e840d0873b091a28f20e9c007000a006c19a81d31236002a0e9c00f01a21bd439e801117b22b3c3c58207051e32cc0cd803104e6177c3a7865f0e9a1c243a2896f18ce1f445ea844703a60b3c1668c9909b9074e0088bd90062003c06886f50e7a2b3c3c58207051e066c0e98273800a1a4c12b80ef04e6093a096c01f042203e2008c6f70e8624ac37a873d003e2b9c00780d1000e001419a8779051e0a4c0fb8752801f001c002800f0b8a1ca41d38c670dea1cf40088bd90b820f542e3863a801f1bd439e8007000a1a4c0968201001e1d4a096c12d00222f6437a873d0336177c3a1892b003e17e430b848d034104b6008857917b1003e0038005025a003a0b0c5f91521023600f8af08023023437a873d0336176c0088745126a0cd401887d1074e319c37a819b000e001400d86ff0e76246c0058c7f0d2617042e281608dff0cd41f9c41704d5004619a877900220e9c09e874d0e1200c43e88c670336001c002801b066a2f4c48d848d119a002a1d3c6f50e7a066c003800500360cd43bc840f07e60fe43e8848d074e247c2fd854904851be63a588fb0a5a2ce237bc6f50e7a066c00a46f5882a354a36dc78b0df50d2e14981fb06951ade0bf869912d225bc52c419b87fa354a046c08d0486066c296873c8337023412185270b6e1b92046c525000e001400d87790a3d00562ef8015011a034200ac5db002a22bc12140158a4a07e40038005002a0cd43bc86b70dfe06740cd8693040233043a946b7800e001458f82090d2628a43a9408d800e00142ef89bb0436084404687528c872364621463b8be61304002800700161d24310c3ff1185183e207832907f1182e10385ca8bdb21d422c889e8b5f0fbc09c8b508b0710542b7c3290a8215961f8871b16a204e41fb455d96b6147a00cc8b3065e05cc29f8ab5003115262bd8d75115d0d4e1a985830aa514463238421169514264a885dc8a0f1f3c01887e689cf17dc269c845006220e2265caeb13c512e644f849110fd12de147824f173e215a259c8790aba21fa251c8390526216a245c865089e2162242cb4f113e2b8430b407982de01e2239cb9f0c31119e49d889888831594333416b82d6220221ac8451a86079a1f6c53515ad0fae5c189cd10e9050622581408717179c43f8889088e21ca1becbbd03e607c425584a7008d0d2e12e8b468693150c31d433f82c63492193c98311660a9c3a341ed86460c3c1a44001882e00020b0c7510e821ca437c87a1064d026e11f80230add005e33088788003) (q (ReplayFast.packedGroup 6 0x1e7624988bc8e8322743a085bd11251d0643387410b8220c20d4c1a9022200fa364c6610ac61e7c58944278cc221ea208cb4f0622348a1f5c99d14550df61e08315069d089e11387ae835f06bc177404d809a00fa118c87f10b6203c2b18c90844f0c445a7416b8b6a16e4213889f0b7605ac3ad8b0b0b2e21d43ce88810462113c1f586c90822227c2ac867d10361534113837d0d2619ee6a1828c87d7227c4188b0b100616dc449867d10361444433825d07d5109e2dc88b51036153444585bb106205ac3ad86f10b2e21d43ec8881046231fc40184270d2608cc6a1867a916b05ac3ad8b0b0cfa1b262db889282d71b2445a8559078e165c0b58602820b04143be48b58b6a227a3a4c559151505de45a8579063215d43a4817712a11d262bb85590af20c640678031120a165c2dc874901220a32482c905089215dc43d4635891a13620bbc63502ee10624afc577111925462bb889682d7113c0b5479795c2225a205c40b08221e742f347418aae084453c45858bf215e451f45618a8a270a2aec96516321614620444b8bf615fc24c8c3a87bb25442ed4203865214f42ae414197ca105c051863b07e1004640285b3105a00444158a7f028105de315862d056a164a0a0c7dd1039004640e8821100a278c1ee881f10421fb42d9882d13960044417880513ba080c3a58adf0d5220140a088f7000a05dc22541418aea0502225c5891359080e24684a9104e112451e4141837e14e455c40118bfe272c21485b3105a1fb440e8821040620143dd81bf0a7227ac00888270fde05144af8c5905221d2c3a6874f15be1c2432f87970ac203ec2258141091a2c0c4118741146d15862b08c0d0f7a2c42008c637196625fc0088a4893d7208440289e3103a0f761ee883093c716cc4168afd0e9e277440249cb8b6620b44028825006220c44e5882500622b0a4e5c61305f2272c484876912c227763f68821149e208c38f85c31051272e309879a809b013412a43ed8cc20fb440a49bb85262b9a39dc259049e1062268c1b91ab509ee316862b056a12ba0eac1d50e7613420e4c14f05e60bdc13d81c893731fdc03d8868936f164c4628189000926ce14a8b788a5712ac50d40d5852a14aa041c08301a904be09780048b2712ec2c949a788aa2dfa4d2c3c513a9267e2538b02932712d42588004931f0fdc1f880a30c3d262615c8caf13b10a9e15282a70009260e15482b892fb12bc31841318eb61d544b0892b0bbe186c43e8491110d03be6aa813101dd0526686814892f7176c4a7842492ef104c45c496d84020492096c2930259259624d82950c35244619489109147228c2ef4963993a17724aec17313e208a44c444198b0610624aac329093e0fc220cc5b70b721064428816d12aa212220cc84902da212c1e2884f0122019c06785b51a9e213433d841892ab212c1e288571742215c2e88bef109d05660ac85bd109e16d442985bf1092170440f88470422007c018884b078a24744a0caa50e8a22c20acc63702b218dc008477f82ae08ac17b4159895e0564659862b00aa1d1c5ce41598c6e056442884af001e16443184159895e25f40ac42df892a123c16f885687370e6c58c416f93b2243c0b7877e927f281c3c04939855208a4178460f8956028c307458d842222c44a788d088331d6c3c042338b7208cc2c68419014a2ed40b683f7177a0eac09d84be9267125c68684d6924b14fc193c32713e1247665380311a392456117810b882e042a489c533107924462078128921f104c5de409f813e0fc2372c5f30dc91cd62ea8734886f17cc21b4071806201c20aec5ff02b912163098484921717440cd434b8ba60d2a481c1cb12150af600f82bc865b347c69342e3841a0b8a09ac135065903ae072825681c300c461e404d81c20132072c0e5009901fe03f804c8107020c026408181020132047c0eb00990026004808e81df002407748fd901e113c40648f9889e212247ac325082e0fe2479cb4f113e2b843e8861891d70efc1928344919b12a432848bd888e302a25cc02311790d6646b84b906b1232642d824d0fed16be2d7886e8fa32b1c44f42f98fa220720d8c2f903620bca2f6c5ed111522fe44f8ae1122622ba304c885176e1ff221fc60516e218242f6843e914f055c37dc42309dd0e1e20789a683df07bc0d786fa834f16c430183cd09f5043e1c382f305e2043c0d3803e836306c467a48a3803e27721bec0a506f913d622484f48f4b17dc1e28c85120119660fd80f904ba19622c6c233083222e445187a50b19228e20c88b906622ef409d8a128d4704ec63545ad889216b43514581910a160444547d98b721e723e8c821052620c23d1c5430a8315044bd47a1893e306a3cec58302d9165e2cb80310b6a34823cdc5f91061165e65387990f0a165c3cd47858bea1e123cdc7990bea019a038c2b301ce18b41d789bd17862b0412b827900e203ba3ccc5f90bfa22023c9c71916351e3e254862a87db23441f6875a8f1b1dd4432478b951a200a3c2c5fd10fd1de62ab88828ee717544a54759917e209a2d7c7fd10f6221463e882a8b2f18d42d745518b2e1fc2199c55106651d4e4cf850e8ea311ec367474990f60f144374741904a0f14411473d94a631fa039c07300991cee316813b0c551ca647589ec846308c443a42c784aa0b1a2a0c4150a82) (ReplayFast.packedGroup 6 0x12a44d084f1078209f42e3823b89121bd205ec0010b8e203411d83fd07fe20440ab85c110320d7426d881b017a255440a86610a3d02f6000823b07fa171c40683ff1022055c1ae84db1036170440c85d9101e23f42fb850709de0ecc05e851f8b8a204a05ec819017a15e453d450780021c7400f80010b8e08ec1fe880d07fe20442e0881902ae0d7426d881b101e23f424685070bb208dc17781bd0ec5141e2fb828f1612186a02fc157046e13c402f8701094e0f04002827d1a75136e31f84a909e10d7611d80010b8e20341ff88110b82055c11b835d103600c448c863f09120f0413e86f486bb00042e08819088a2b6c00085c7101a08ec1ff88110b82206438e84450bb224ac5f380010b8220642f9823702ae15e4484828f18da0bba122c4a70956001211dc0010b8a0bac40941e980021c720c0c32917f614f42c4851f03d22d42041c4a91835018e2a28329082e263a030c26919c2333c2c9405f895634aa02ec84910aa240442540438a762c4a020c5930cd500a6473802780ba1f7c49081810f6e01743ef802704761eec12287b303f201843e3825d0d3a1b345c189cd0105009e02e87df0b721f2c02e87df06ba05b43e780270fa6111c03087c700be018c2da85b30fc609742fb89cf0e5e1d7c3f387090c6a060a013c4db00ba1f7c0208043004e00a41ae8bc1019e19043f387e30b6e198421944db80ba1f7c0c08b4d0f6d018602e87df03021edc12080610fce18f45a6406180c21f8c02e87df0082010c013802906ba24145e0435d80ba1f7c0c087a30f6d020e2dc87ca80c301742da87de80bb00a40208043004e01742198533010600a40208043004e017421985dd0e962b7c0308063150901760208043004e00a402e835d178101762e287bb0106017402f85c30f9612e43d9840313d201ec4b344b98652050221fc52d0aee31da1d5c5330aae31da1aec52d0106018403188b70e962b7c54142e19a361b32085c01f0af624bc45b40cb814a303c48d8bbf07560a9a041c0830f8e081c3df821d0f660d740fc818102161eda041c0830fc6032c31c87e705c210fc3df820104161eec28387b2887f1f6c45e874b0bb50b861ae87d303021edc1fe840511e21ecc3dd820100461efc52580a5177a22e40a587b507560012041c35d0fa607e40c087b705c21eec10b82010f661efc3ed843f07fa0ffc3e580a51172008c190808285c30d743e988f105c217143eb443f80c2018c21f42e18a661e7a065c92301960d743e981810f6e085c10087b30f7e22cc3ed84db07fa029460782e10971136e02f80630e0e136a065c0cb0f7e080449140cb81961ecc10b89238b821eea45ecadf0af2308a065cc1503021edc1ae80cb0fce22cc0fc8bb503021edc05287b513261f3c3e9828f054e25241d5876d14fa1c245d640cb85521c2c31680cb075e287421648b3891a3052397c5f300be018c24884491526181a1aec35d0f7e080410582070f761ecc3e38507830200043db435d8a0e018403188b30f6608743e388bd0fb616a41ae872e917b06043db8575117a15e43f348bd8c7e0aa403c897c9167141c0c087b711661eec10887c702ae1f6c2ed874b15be308c2ba85790fce18fc154807712f91f6e0c087b70a6614b43eb89250fb522ce0c0816f0f6d141e0c087b70a0e1f1c10e820704221ecc3df816f0f75141e0c087b70a0e1efc100820b0f7600043d9450783021edc28387b30b57008c6124507842e100c45e87ba8303141c3ef8181043e1ecc10485ab0f7d06060208043004e00a40c08bc10a0e22cc3ef45318a621772459c5311165141e28389218b6a1f8a283c0410086009c01481811782141c06789208a0f01040218027005206045e0850712431f9c482c6610b6e1f5a283c7d30c26141c22485f70082010c013802903022f0429780630b6e10cc2b1817714f51a7612e8c208b5707e40c0817d13f106060218029004e01040308063030210cc2c187df0a6e155c46a89690e5a16aa0c0c3290a7a06042a087de830314f429c806100ba146c2ba81810d3a308a21fc559087d1e7e03080630f3d23c61ff88bd8b8e1f2a45acb7d01dd22ce60c892317bd1c1e1ae8706913b222c1ff88748fb3071c01f47af880601ec51b4115822a0e8c279471b8c5a18ac15584ae8d471c6c351479f8ac610fa3bbc4550a11122601e803909111d062e281688db71b6c30145ed9166295400c44d5941a3062247c16b025d0ed60b5889c864f0ed424784d4825f2274445889f064e14cc2b1812f10ea119e1ff89ae825f171c02c8327025e1d0c46e8745113e158c44e888b106217b423387cd103517b644f856307d1119e44f8857113a007c2028803047e33dc4228d5d15a225a44908466825f2274299888b0bb622c453983fd080a21d440185c71062355c10a8bbf014a29f440d8325004629443da812e864f227c2ac889300b2222c2f6874110ea227c44e8aad14e6172c3b885250a72226440d85c5064e35722f6c5ed0e83170c449443f8bb6249c2d5405990ce1d043cf80590f5e224c44f889d0fb21d144a688570eee09742e1843e8fb3177c1088cd48f5f1d043cf805907d3227429989ae80b3227c44e888b07fa0ffc43a85c31126016418185c70a6635b447840598a66219c2e388311ada22c43a28c6f129a01d402c844507d11e7e3a08559113d)))) (q (q (ReplayFast.packedGroup 6 0xdc400b880f0cfa08c4477875d07b22dbc151873a86e316dc00b8370882b08b44c2829d116a2512205c57f028109060b585b710f216d443f84150ade109a00bc5b50b72148c43f838b002e21ec2a184e70482191c20585f089cf139c42d85b90a460e2c067801710f605ac43f88690b6e09741a48839094605dc2e986e4802f16e4291838b019e05ac43f85b7002d148e29185b910d1148e29187f714ae16d443f85b710f2158c29d887b0cc205ac31e885b146216ca29dc52300c61fda291c4e70b6e21e403d8523080221dc06785110b6a05ac42d887f05da20e41a484268a4702bc2da887f0a4614ec12c84190a821d6c28882410a9a18f4151855d85e61ccc128454d90fe089e1e38227141115062da887f0b6e21e4585854d0a8224ec43d453b8b6a21fc29185b710f214ec0ff8839069221ec6b7863d0cc205aa29dc5b510fe01ec4fe875b155e245a291c07b015e216c107825d13fa1d6c65e816b019e232443b44e78b762092196c5d30659136e2eb85b510f9133636786fe897b1b74097441d80561b621acc41d06b112762ab885e891312ec46241eb8aee2da2039c1eb00e5120608b8c2c88cb2094220ca9710950fbe29683ef072717e42bd85d11262185c3b4876709be1c8c286839314b90fbe2fc852d0af617441f7846514d2110439286730e4625843ae872d0bb6180c2d184c909cd11062968441024e05042fc8a5d0ec22dc430180ff06ce02f2232c52d0ed21d9c3b58961129a1c8c56f85db0c0629742d18367099a0ee21f7c52d0dd20fbc3d844418a5a30aa1f7cb3b022e049c18e8a8687d308042c385d10eb61d54359896112562edc4b68097825e079c340809687871d4c44643a181ea1b6a0fecba3102e07f4420439b837a32341784027804e1a5a096c02702590e2601389c68707009c2ae437f804e2ff21a5c02707350d160138996865b009c32c430b804e1102176c02706950b1e0138b60858b009c39a4289804e30a2131c027093908ee0138b76846f009c60140f9804e03e20f4c02704c5077e0138c528387009c62f41af804e11920c4c0270fd105a60138baa8283009c463412f804e19da08bc027163103c6013865481a7009c3384045804e0112062c0270cdd00ae013802a817f009c53740bd804e194a05dc0270ccd02e601386c2815b009c33a4085902a19844094081891a179202fc3e91125006e20b801b00be0ca402e84a907e1017600d841700be255419485c10b8e02f45a7808104b209f413483c100ba0bb42228383068a1494042405d92aa0ca425380ad0a4a0172040c01b082e017c4aa85c1169e0ca430785c7017a020424684a70c76001426d805f046e000405e801b02ae0ca44888525187615d42918601035d0206194837e80bf006c0ab841700be127c2f483f080bf006c2e080bd000202e4134805f0c7e2d3c05d84450b8a03d42eb80808177006c2e08237017209a402f863f169e055c2e380bd0002007c2e280f509b62e6c2ee87450e961d0c4a68adf125602ec45383b3090a02fc484879702161b2444640bf81ea122205dc48d090902e600d85c1017209f42e2805f0c7e341202fc5c102ae105c2e38001046e08ec02f40b9803624740ab8417017a000411b83c1123202ec277848d017202fc2ee40b981ea0c5405c40bf8e8624ac1968856817702f400d83c10bae105c00083830b8a153c6b181408173105c29285d90689006e2e380bd0b8204bc00d825904d2353c05c801b0a7207a205cc38b010b142442a405d80ba177200dc237010a077c29d8237010a077c00d841701720fdc05d828906160e241a34085803600f40008740810333bc69c86da803704bc20b80c50036020404280d3029612fc5cb80bf07ed034e040841707ee0214040812f018a006c2e085c70902105c0008237014612fc5cb83a101760d140ef80d3007e05a408b830f1aa9034e11b81df025e00e40d180ef058e0bba042c37f010304bc062801b0b82105c2eb8321064a328411b84bf029604ec651401b8312164c25e808502a2006c19083ef0daa03c404080728037105c1fb80bf003502162c982ab0976105c000823705de070c1e1803f010a034c0ef83ef068a05a418782888313105c0c482c51941031606280bd0a4a00042eb85dd0e86237432083290c69190620b801f15a20fda05cc1df01720fda31ac5c50a9d17a620b82370bb30c84144c08100da034a0a0c8510d1a213a097c12f06fe04bc20b85e8825f264c24680310b82171c05e85d91936175c018812f1a460a240a089028bb317042eb812f0b8e02f41948c9b1a460a26196876912c2177414485de8a770c84040451f84d2280202ec745129a0172283c5d707621782273c36b0771136e5a78881113e21d4449844f154112261478615179a0bba062c5c11086139c05e80c51542136a062c5c11086031441c844f0b8e20da062c0c500621222273c5f309cd031641d85c1108602f42e38837018a172a1aec3c5088e0ffc51b40bd817a08241ae85c110850d7605e82090b8e0d7441d85070e8a253464788368a0f02f4104835d107620dc29c8a728913108c2e089550b8a09221aec0bd041212242e0835d0b8a306c1244489817a08242e0884306ba211400f848d0b8e20dc24f88390912136e2e2883c8913113c2f9856314d50d7621185c102ae000411b80310c7e) (q (ReplayFast.packedGroup 6 0x130400f85970af21d143a1894d12562b24534848d09de055c1ac83c707120eac2b7435986b21fda0c5c18b10fe10fc44084eb0b2f005c43e8209116e1742275c43f1102005c43e801f0e8624ac275887b14d215ae2468c1a89d710fc440801710fa062c43f874b15be0ecc2bd852d164910fe23e867e83ab005c43e8209116e16bc60c81ad90f605c4407418b8c8a1c6c13c882503aa20e400b887d040211f4440818b0a46005c43e8645076616ec17a815509d600fc308856b0af20eac43c418b8766075400b887d035a09e441288390402191423e81c70e1e161c2dd85970c220e9c2aa818b0c5210fc43d458787821b3a0d6c279104a005c43e88390402191423e884b04de16f42cb81ac83ab191400b887d04f220942c387f7042e1754407853903aa220454085d78e8a25a42de867d10f1175623e822907820e9e32286cf074e0bc40aa87d88b0f191423e822b02ae0bcc291c26f109511f613c85230b0d10c6322847908fa1c3c23d82810861174643d80170baa21f22c3c58711020a3c2fc801710fa042c43d85d10e8617565408bfb0c39174600b887d003e1bda2ddc47b07021842150c29f054116be00b887d183222dc2ee880f10f618a430e45ad8ace00a22cbc1bd002e21f430e8a810e962b7c2bc85a88b0f0a8c425457d802e21f429b856f8b8621e213cc279039e0b242138881066e005c43e820915021d144a685790ab22dbc5648c7701fe0dac0f4454d932a098a19bc01710fa171430e42cf8c7e0b3c19b871b0b1200122a0c8b10e8a25a435e42798b8221fa104c523041209e229dc3c10e01082642585230a86148c104801710fa14ec3fb821d0416100c42d88390026280c43d453b8a4608242a085230a7605bc104c01710fa203c10d820910b60cd441c45418a8220e229dc5230a76150e2e288788a77005c43e84f90c3a14ea2a0c01710fa081c105885b00021fda29dc01710fa21dc29d88a910d114ee2e38523904a005c43e82170fee080441c821110b607e467b884a85230a440a04511895e1942273c01710fa14cc64e8c888037289c00d42798b8e21a2127c24f04ae09e407744cf8c6e09ec038862f0b1612ba263c877002e21f420289150fed130e2e18868890b0e6428a442f802e21f42ee80630a5a21ea213c0310843212c20ec2a318ad105643c8031112501366468163009901a629e86a317f601a409b8b40860314f419480ab13ae0c3c2f5830088231d34384822d17ba0d121f6cc93095d02060b58080809716e42eb883702d6012a1eccb0b127620fa13bc89b108609dc40042d98e7221c2129ca1704a50b4e3a2894d16790476169811d05b10d6600b887d10d2085c675433584d22c02170c20705260cd44cd84c709860b8416a43358ed21dbc4b0865f0bbe133c16a40458382011435042e3912e2214565875b12c22eda116c74d0e121d0c495893283f716e42db81fa844f090441b41fb819e05ac2ff8b9a830717444b287b9022d05b6004806c82d716dc20c85ff078e05b42dd8311002e113c21080cf082205ac0c185110b0608643c68cbd129a298c0fd82490a56196a0fdc29303f6251a0c1c16d084215bc2d983c70622005c22785ff02da033c208816b0982089c0c1878c844f05b432383c70622005c22783c50bfe033c2088227045a0a7420a81f104da03bc12b42278ab219ea0c1ccbd0eaa24ac3ae8adf010a06fc1f682e3111a2b3414a852f15461ee408b85a90ace30b20b6c2270062005c2fb816d08b2060c246859308320ad450482570eaa036c3488c3e8467050c0144121892224ac348861b047210bc0908344844f10640b6816b0bfe0f1c20884590622005c24883590bfe0f1c208816d066a089c3aa869102d60c4400b8491078a116421780db0eb61bc42d98c7f04660a7412b423382d6174400b85b30b760f642d682330b5e0d243f543d984661fca113c4590bfe089a1acc17712a50cd60b683c70bfe104422c833514161d9a19ac5831a8605b40b583c708320c4400b84910bfe12120b6c5b702d90cb620e830882db220c1e385ff0b0605b44428bbb002e179c1e28335107617542b1832c866b16ec2b18c69104e0d643ad88d1066a21721accb0b143e20440c1859315ea213219ac0e708310cb6634828c81cf1c9c31e822d01ce31cc4c283af0fc90906149832c83370f6c37886d0810316d4033c5b90b6e2244033889f010222242c1889702da0d62040c0670b72104443985b71122227c1ec8241078a066c040834911ae139a040c19b0a2216e4439806707b209041e28411113e210c3e885d3066a225c60d817701010cd644f88430ba6109a0cdc5b910e6019c1ec8241078a10442db889f066a066c42185d30b06225c3cb894a8337160c0f085b900ce16dc4488335103221cc1ec8241078a1304208889f11ae225c3cb8aa50e321cb43b3819b0c2e186424d8345022e2cc40df86e91a65139e5f7889687af2c1c1eb857c89c32ef445c848d0636138430b44db8276011a213cba911e50f663d0816c86e3149c3c940678b06019a1afcba110ad021e0438230826704cc58142738f0e224a118c23f06bd068e4b48272833b12f418e4061833a068c0cf4017802e136c43f40178b6e21e42b18371002e203c0bb806117c2216a030c2410462209420c863d00c108c60bb85970b6e21e412080cf0bfe) (ReplayFast.packedGroup 6 0x5c43e861d0aae04ec00b887d001621dc2338868836b04fc1194175864a001209dc12b0b8e2092095c01710fa013c42d8211040a04ac43d887911022fec00b887d009e216c108813b0e9a1a240058877109616242c58005056e03ac2e18869065e164c1fd80930146057c3fb413b801621dc00b887d0b96130a095c04f10b6005c43e8211028d03b62ff801710fa002c43b804f10b621a41c583ff06f1013e0058877002e21f40ba887b025621fc10480ed036a177c3a2894d0bea15644e985c3009d04e616e8495028103b60768281110103b6005812b166604ec09c8119091a005c43f817510f6053c412887710fa007c16e827901d90b763a28743129a24ac05686168277005c43e82dd10f21874095813a85bb002c14084bf075e05d443d805700d50a060ba887b0b26162c5fd8879002e04ac43f820910fa18744b1427987fa2f8a095c281025609e4425826f171509e60ba887b05020ad400584bf066218ea095c87902ea21ec14082b5110215e400b887d0a6605d443d8281056a220413c801710fa053c412801f14d2040c3b4820112c204ac41c42b58f22164a140c17510f6070444081b504f2005c43e801f05020b7213cc48d04f20a060ba887b029e209400b887d0402085410b8839101e1fdc0b980a5085a24dc1fd427982ea21ec2468b0302ea21ec24681b503821e6413c85bd10f109e6434801710fa053c41285df0e8a25bc0ba887b04f2203c0eb8063137109e600f85370065093e3a188dd0d4e10220e0c6390f22157a0dac00b10ee005c43e83ff160621a20bac01710fa002c43b817510d2007c189417582ea16fc43f41b3897a31920d6c3b7182505d600b887d0412051e0a388b682ab277c43f414f866e1704005801710fa21fc3c282090ab21b6c2e3838a8257005c43e800b10ee17745398bb7042a21a43fb80cb101d03b600b887d0412177a005c84b02aa03b400586a902561fdc20980408017005c43e800b10b605d44128155029e08442ee874311ba1d144a680ed003e06b441c812b0fee104c0d98cd110fd06ce6598ccd137a0a3c3a38bd11af904ae0ba8825002e21f4005885b109605540958c8710fe18dc2078bf2835b053c00b887d0016216c0958175104a08442ee8745078e03b4487835882ab055443d840f1102053c00b887d0016216c0ba8825042217743a588fb01da007c388418b8bba1d0c46e801f03b905d62e0815510f6005c43e800b10b603b443f82090b8a21e427386611072212c4408cd30aea173a0aac0ed1835053e076801708fa21f2095c12b10f6002c42d801710fa14b426188790276005c43e85c1104a08441b5413b90fe005c43e820912c504ae4348b0301db123400b887d003e09142548881025621fc5368209002e21f45408c19116e06b4076412b9096002c2548881048a04ec0958839029e093c0fb414f90b6005c43e801f02ea21ec232857b0d7504ae005885b002e21f42548881091a081c095413b891a002c42d801710fa09140da814f110203b409d8839040e0554617876882ab15e45a9414f848a0ad4425413b855e212a005c01710fa007c13c8825031615d4005848d0842220409d814f0c8a21fc59982090c2e30ec3b485390c3a258440785c310d22fe421787f6829f053c00b887d08422204005848d031615d412281b7036603b417b82f503f230ec1af826f169d053e00b887d084222040c5800b075e12342ba8279104a055c0a787f7143a085c0768c3b06be2a3c5a740ed802e21f429c852d101e247c43d40a1916e1d144b4874b11f62b7c391852d003e19f42ab87870aa616941c680ed06a9002e00584271101002e005887f0ab20702005c1550c8a10fc00b887d04f2209400581570fee085c09e847909d221a44dc8bf908061d343448d030161002e00b887d0016028440785d7183102860058645002e21f40c5857504f2209400f80a1088a11e4387843110d20a040e387f71372100c17a8bf9146e0a3c3a185b112d502863228155087d002e32281550c26062c13c8825002e21f41008215042e20e440787f700ee10c426684f3077a002c153859502e602820aac01710fa09e44128555038221fc322815509de085410b880f0fee055c218842309e105562aa81c110fe005c43e818b0aea0b2400f87450e961d0c275896915be24ac0aa856910f2187433e8a6915ce16944ca8127008913be2aa81c110fe005c43e8a810bbe18741fe89bf0ad113ae2aa81c110fe191400b887d031615d43a5874315be24ac27584f30766168c2de861c89d7191400b887d003e1c3c35780c68383005c43e818b0aea09e441282c9038211f62968c1b10f507062f98209002e21f436d85dd0e8a1d2c3a1894d15be24ac3028261038104ee0dc813b075e001221fc5230c210e26019874483ab049c1a2418b802e21f40ea887f0b7a21e42ab8a7903aa21fc322818b04f2209400b887d042a085c40787f708621c021b5c01710fa081443c41c18bfe2ccc00b887d04121f144ac81c1002e21f4230836b10d2168c2e1861c83ab005c43e820904f22094164801f0ab207542cb85790e8a1d2c3a1894d15be24ac5b78ac915ce29a413081c108c221a4222841b0711070609380bb017a045c34f80c11a32327c0e041d588fa220431f897d03aa1d144a68b6f15ba212a1c4c01710fa08240c58279104a))) (q (ReplayFast.packedGroup 6 0x23e047800a86b70d6c005447788ee002a074c0e9001511c6238800a88eb11d400544b5896a002a252c4a500151286250800a893f127c005446d88da002a235c46b001511a6234800a896312c400544ef8bfe03dc5c044eb8bfe03dc55044e9917e05aa1a0c5ff06810726170850480a7014c0e443838bf20e0a0c1c5fb030504ce0998bb888e70ba423944e791da05aa173c2e702d10a1e143816889b7240c00b44c79a6205aa261c2e914d112fe2fd8964897b11bc47144bb8c12053a19fc54b067d107e6a5816a854b0a944e04087883e021a082c545020912ce2a2895c821f00b40874333881e23aa0dbc1b706650d4e2fe835282c7152c0b141ed8a7a07b2251c22f145911f6336816a88f3244c0bc418f831e05a2233cd8502bd11962e681f68397072c00b42bf857e053a221cd3502d511063068016887f1fbc0af443b946a050a218c7c302d110be4608016884f35741da44219ada0ed213ac27503ed10663d38142881322b40af43ef8e2607ea1f4c30f18990ec60fc806f174a208410b8a2d0fe50186011854500c107ce60784db03e50dbe21d800a86d70dbc108821706d61fca1cbc443001501860b9856100c2341c59a43958a9608621c5c821043a1fb45d2806f03f20dbc4878245138a207a1b7c821043a1fb41b5cba5122a01ba1afc55907dd0d76417816b042221920f9c0a5045e07ca1acc0a5072d012e0258bf484ef012c13b42d980960b62037c04b00dd07f602581fc80b3012c02c405f8096017a1a5c04b0729014602580508153012c054434980961eaa1a0c04b0f810cde02583b0865f012c613431380960dba17ec04b05f90c46025873e85eb012c1a042e9809634da170c04b1a7d0b760258d5685ab012c45542b78096189a15ac04b1ac10a06025898084f3012c470404980960122133c04b1839091e02587a8840b012c32541fb8096205a0fbc04b110d077602588628363012c32741938096091a0bcc04b108105de025864882d7012c44d4169809621c20afc04b1059055602587fe829f012c44a41438096223a09cc04b0a9d04d602588a0826320bc2248826825f097c0a18a948257012c48a80a8820f087420285de81c7012c654884101c6218a076c04b0062214a02dc04b09be25842ee87aa806b012c07b889b111e221c572874880632b041598257006207dc01a805b02e614d409a80ed000a0ebc1d683fa806b00c4159825703ee00d4083805718b605e201ac135006a23da083c04b056607c40fb8a1d1786334c17488cc80630acc018406780f60d72018c2570062019a07bc78500623482077c123017103b6025862d0a2218ca073c21d10050396025886710c2218c432878d0be6042c2e288a4819f08141da40cd856a0702025c04b0831026631586b50b250206018800a809f064c0d8404b8b7202042db886d0b0621bc027804b02ee001c293809193c20dc2033c0ef020e2b02027c5b90b06013c2da806702d62034188800b0bee16cc048885903f609741c58656812316d4033816b0b6e039c5cd404f8b6a16dc033816b009e033c048404f80ce05ac2db886d0ac60c4400585f70716180c3ad84df009e02461a48b9a809f019c0b585b710da0acc5ab886f0a4e02441598b5710de2bd428785750b26334a017c13f052a0b5200bc41910a5002e0178879001621fc0a7882502aa1d144b4801715f221f2017c00b0b7a21fa005c5f501ee209404c887f01da013c42d825d002e21f4095800b10ee039406682e10b8620e443c84b3098e00bc40740cd801621dc00b887d080a1fdc07b8825013221fc076804f10b60974108812b139e14242be880f098e018c41c80cd07d221ea072c211003e0de42ef845f08ba1d0c49580bd136604e2066c0f7104a013c42d809910fe097400b887d0256002c43b801f1072128c17085c88133005c43e812b01ee20940aa80990df221ea04cc04f02560334251809917d21fda04cc12b009e216c066829302d2005c43e800b10ee007c07b882502aa1d0c49589b30e9a1c24344814512e204bc34081310132057a066c01710fa007c09580f7104a05543a1892b0e9a1a24425861b091a077441c80730fee2c0c027885b001621dc119886880e702945de83fb065e14845da81f7019a01cc072877a8467057c0498b4083bb04ac00b887d003e013c42d80f7104a05543a188dd03b905a60058877002e21f41ff813082ab005c43e804f10b6084400588770b9604c62df886881ef005c43e800b10ee013c42d81550fee101410e80f70e86177a07bc04f10b6002c43b81550fee051400b887d043a1014095801f125626cc098887f0bbe1d143a68961129a1c244b88117046603dc60080ba826324ac098828f088104c600b887d001621dc027885b003e04ac4d981550fee186c484813102d221fa098c04f10b6002c43b8145002e21f410e84050256007c2ef81310e9a1c24119c2370f7a35fa0b4c04f10b6002c43b8145002e21f410e8405039e17fc2ef874d0e9e1c2432f82d705aa0d2c35c826701fe166c26e41558256013c05781551072128c2e3801710fa013c42d82070256002c43b801f10d2182c3a1892b11ba26cc4ad816882ab17142e08233101e013c42d801710fa21e438f874512d214dc0aa42338016013c48a420980da26c209dc2b900ca029425d88f4825704ac412854309f2) (q (ReplayFast.packedGroup 6 0x152c19f83a5082e09ac1cf862281e705e401b81fd01e6018c0078179006e002441d806f03fa021c21883ff084e10ec49e874b11f6063441f40f382f200dc004883b00de07f4043843107fe003c213802303f2152c1d2807f107e026c296857b115e06f43a58adf0b520ecc20b826b069a028c0ba407f82f200dc03181fc80eb14b42bd88e9115d01b60fc81fd00de00dc011854b074a018c04d400f810205e401b8009107607f40368843001e0ffc0318837107e170c49f843a801f05e401b8009107602040368843089203dc037800f02a2052c0fe8023103a07e4461843b02c6152c2e1833f007e10c41b180750a5a20fc1dd852680eb0f1422488c312f60cb456c406d82f200dc007813d001220ec2de843b08f201b42df883680db02040bc806f07fe111c539874d0e12135c246811f038220fa007c179001220ec040800f00ea01b403f8431078a0ffc22383db126a1d1453985bd08f101fe2df806d8102002441d800f03fa210c03685c308761e043ad806307b101b641d80811086112403a817908620f141ff819a801f07f40fc833c801307f4011817900de07e40ab842300fe036400483c1074e003c422863f0a0a0bcc0e38111191a0a2a007c17900fe0efc00481fd004601bc21189b502ae07e4309806d00c6028c41f8005038a003a036c1fd004601bc21189b502f201fc1df81f900120f041d3862302e209240cb806c80ff00dc00481fd004601bc21189b502ae07e4079842700fe05ec0e2817105ee20fc0368645168a065e19083e882f7018c0bd407f80fe04de031883e81e700dc03782ab095e268203fc4230046055c06c800f038e013c5a2854b06fa0d341a7803f05f601fa027c6450e1e13da007c19f05ee152c3228b448013108c0fc81fd004601bc0ab80d9136a04dc031883f06ae003c48c834d068e0024213854b094e09145a28047038a1914079804e801f07f403781f907820efc002800f038a109c023804f833e065c2a581a9168a191402740098846008c453834d068e044c1f3854b00121d5a1abc1fd0046108c03783571369047e01b841703fa008c40e801f03f229cc1ff87450e961d3449a88fb0e12134c08f84dd07660e3c1db85d500fa278401585990dbe2d922eac3db07be0f141818081068e2f1c213411f94e61d34384874312561d2c47d8745126a0ffc01b801f03f204f408f80d900ea0f6c2d883c50102109c5ee819d0ec9134e1ff84d7027a036403a83db0b620f142a484d28ba71d0c495801f0ba31c8453445cf8a5e14b40fd45cd8ab2225a2ddc1cf042a0fba0ccc0f702d6225c1ae819888db360423645b980b61da2236c97503e111a6234846d007d16de12b80168b6b0a84179425181d209422d9cce502f116be0ff815485ff0bfc6024597848205e22cac2a1002d163e6468016836f0bf416c8792813318e438582a9013206dc216458384de005a2bec071002d15be0fb8a3903b9158624689988abf12e405442c182e60b022a7cce702a907b62ac816b03da16f40a1423788b208dc51c45438ab602ea290c3510015146e2468b40896307dc24883c50b1d10fe03980a513160fb2119c1f7046605521f6c4b50962001218acced03f5084e109815483db13e40f6420981d6170469c4015878a00520f6c5570285060631b8208826300c442a40eb830220a407581ed105e01a4026882102be02042e1813110462b243ad8961149e018c3f6420987da18ba0f6c1810b7a20a2075c0eb030220a42de8559105d03ae026880502be2e9460c894f030220a404085bd01ee20bc0758602830306040f68a7902bd07b627c8546802301a40f6804d02be13041b585250bba1d0c46e8545003e027440e801115a22f920f6c069009a057c260836b003e020419485fd03da1d1455283c5104614642c5851a83db057c2ef83fd131e10fa034c0690302057c415882914fe173a0c0c04d0716057a098c82f01d7113c2e1882280d320ac026815f081229fc2de881f071600c445b8b6b103901360af8521104e01341ff88230b86057c0c081310a42209c026843f07fe208c0348829081232b4011882b07fa007c53f854701d60c6c0f687ad041107b60af818102621484413804d087e0ffc4118069081202041d985a30b7e1cb467d882e81d7288c544406980c6170c19b8cac809b14840c0815f026222bc41585db0a4a119c288803703fa008c07581f9077601a4026881e81d70c3c0f68a7715890136011804d01d60c54293c3a90009148e031882a82631d144a685210102148c09841818a420602035c58900d50aae0fe863f0556071428241818552057c413818108ce20a429385db0a861772293c0810e8a148c4a68781105d06060af82a9030220ac20485270bb622dc2a1c43f03f22ed2293c0810e8a148c4a68131905e04c456445238b7a119c3a588fb02be007c06686aa8a432acc62b45118bbe057a282c1f9197600da055c5930156351a278c1cf08810db62d2836d0b5113a620782450bde0012267c01f13510ec641082170fe601bc1b584cf076221842968821042e1fcc5d2806f06d613a402b8359051e0194543886689d31fcc26dc245121d133e18d8976897b03dc27441ef844207ba21bc5d3086d04be22f812e85cf03dc173448381ee136a21ccbf109790ace15984ce885310a4241400b8872002a21ec43d0015) (ReplayFast.packedGroup 6 0x11d4037801719be12c42134137807a01bc01685830c21044632280a30ea2161c38040c18c2e030430c40f381e613644bc87050e0615fc4a6892b16262a442d640f389de117c549403d83fa00f40318056814719146618611038e1c3a01ec0a304b207f4004820101d620c4016805700de07e4415803d0876086407984311a8224f43b883fd104e055c32283e517321844089816c81e7002410080eb007a16fc10c403d807a03cc01f81fd00120804075883117da1024415801f005a015c037835f11b220bc2df85db08620ff411887710226133441340f383fa002410080eb10622fb4204882b003e015c1af88d9105e16fc2ed843107fa008c2a5877106fa209a051c0a303fa002410080eb00ae16fc03185c30431028e0fe8009040200b402b806f03f210c4079882f0222028c53985db104e0ff40ab83e5173205b4089803b0999028e02b81fd001208040514111801208040758ac303fa015c00482010e9623ec00f80631609043e322846b0c2103ce02b806f00120804079882702ae07f407585ff03f2108c1f28b9900c605b410c8395021b05ec02a40f383fa002410080eb106217cc218805707fe1164303875b12c2176c051c063081100b6016805681370a5c0c44057801200dc2d7815e805b015c016806f013602042b680cd05fa04d405180d98b7e05a2051c3c705b21c641a4404f82ae013c2b6409b884e015c016843b001207f404d85790aaa02460318091029d026e0fe802d00db018c09a4057805a00240fe820101d6015c031821880af00b4004820103fa03ac037879b00da209c0ab8423009f191402b85710702013a036c1fd00120804075883100c620ac08f85bf086100e63b48b0b11a900b6004802d040203ac56180390b8610c201cc1fd0a960024016820103fa0f1c01b803900de07e402a806302ae054441580f3104d015620b802307e601d406c800502da04441d2402d80aa0b84213800902be07fc0aa80390aaa07f403781f9013605ac01681f702ee01b40a58005038a15e427a80a30eaa24ac53486af091a0434087837b0015028e0b580f70c0a005c12c82a105e101b604d8055005a05dc0b580f70072155403781f900da1d9c4a68605002e09642da406d81360154016817703ee05ac17084270012155403781f90d5e0bcc5738017191a0dec2bc8a6909ea1234036402d813605ac02a80f705c2109c004815f03fe055401c855503fa01bc0fc8157014600140e281850ece00b435782ee805b005c02a809b084e15540b5802d03f201bc0af80f7001207fc0aa81570072028c00281fd038a06143b382e1026e32320c2c94d0c0a005c12c829f05dd028e02a809b084e15540b580a304b22dc43aa892b035600b4004815f03fe0554037815705c215cc09bca69070204da051c06f03fa002401c815f03fe055402a842705c2026c0b5859502ae15540fc88d3014600fc18b8381030a1d9c4a6801704a228ac0c6c5c302d106165348137891a1bea051cd79013700e404d859500dd026e037800902be07fc0aa856902a20a0c01c81fd03f20bbc0e2800500eb028c1f940558b7a01bc0fe800902be07fc0aa805502c615ca02ac1f900de07f401c800902be07fc0aa831300aa34bc1c2806b8046152c4e8405582ae18fc17b810f038a00142578d2a8073155400481fd00de00e4075820103fe05542de8055095a055c31f805700d601fc318406b895a0e8c18b84f280af071c0d58cc280ab0024075820102d603dc0fb808100ae01542e1843100d6111c1e282fd051900e600481fd00de00e40af81ff02aa16f403a40878046015c0318325082e026c5cc834d172e06f439883b3073a169c1b782d90e5901d62a5802302c615cc1c083851a0101b6147810f001500e601c803700de04dc0fe808708620ffc0a880090402109c2aa8d79050601b40de80750a4504de0048201006e109c0fe806f0ad220bc1af882b0a7e008c0b1833f075200fa01cc427001200e410088270b7a20bc09b835f133e20aa0bdc0230a960efc2118b99172e2dca09bc431001200e4100806f104e16f44178037084e0b846bc817b007a00fc18b83bd114d00f601b81fd02c601ba01cc2e1084e00240fe806f03f2057c0fb81ff02aa055c01c856902d615e42e1843102f600f401f8317077a1bea01ec2e10aaa00f40e38137063e1afc222844f0a4105ee2468c51094100e601d80390b7a15ca09bc28f0b1e0bba03fc2a3002d0116250800a801f125c24a8615008a16a2004c179006e07f409b807f02f200dc004883b001e109c037857b02f610ec01b81fd00de105c0798111046105ee28584f9049209bc419411f8af614b41ff81850a920e6424b819c80ff05e401b80091076003c21381fd004601bc03f813d02a2018c20b883f0a5a15ec0798249023e0c0c0c6843107fe061418d817b068d06360bc803703fa018c41f8009107601bc03f8151001e109c2bd80f30b7e092208fc00f02f200dc0fe8063001220ec037807f02a220fc213857b01e610ec296811e82f700dc20b83b30b7e10c41ff87710e9a1c244c883f082e31114005411f8d160a0451088ff09922c52079c52d006e105c0fe801f00de0cfc626831b0b8610c4494877080ff003c03f811f049203cc0bc803703fa008c03781f9082e09ac06c85bf02d9047e0798179006e07f4011806f03f2))))) (q (q (q (ReplayFast.packedGroup 6 0x2441ff8af70e8624ac3a588fb0e8a007c2fc89b3081a050407886e30dbe0284446831d15110286391896901b62882048c0190b7e2cb404481aa805f1d2c47d813517d500660178847014201b402c85bf0032040452780910b9617141b54091972a1fe40318be904ea0242080c86b020e12e43fa4019814200bc48e801f00da01642df87450e961d0c4b78adf125621344d9840d022e21242bc8473003220242e2821b1916207c5ea8542814300bc03685bf1092211c050876912c2293c4268a730c160cdc299847909461fea050c5bf00da00bc02c8849108e247442683ff02021d14050410180da0164423884d0e46037e48e840d003e15e457380df08e60a3c1b5821d05721fc2050c5db149e0cdc2bc80a081bf24744d981410dc629a4248884f04f2036e1aa8584805f16f401740d395e2209a017c01f00da01642df85c106d606ac1088779093a151c2e5874312c224ac01784450aae17e4534855b1366103424880d3036a10cc347825b00fa037c080402f8b7e01b40d882bd0b82084424e805903560dac3bc85cb0e9e197c3a1892b12c2151c00f861104b231ec01783630aae17e4534840d091a12440da8433087a116c03e80db02010af603685bf0aaa1704108c059042206ac15e806301510af61b5801f0bbe1d0c49582bd19da067a15ec36b00b20af400f8533045d0b0600f8032845f08bc3a242bf8e8a31a401942bd88ce26ba15dc21b0a610aae246810285470f142288d16853f14dc1c48bf681d303a4252843c851b081c422406d8b7a01b2141c0190506215a142c49f121d0a0e141826d10a10a0e0c281f3814a243c1c381f2850321bc4158c710ff909ee2bc89090ed225842ee85df1722100c08587fc84e7103c29e8129865204a2136c6f9116d095e60782af09b509466b58846846315e441b8b910579076e24f83f08383077410782d504ce07040aa41d18282045c05e830b060a2c3a0e0c06103f501b62df806d002e033e067885682df0ca40b740cf819e213c29988471092007c2bc840f0982155c0e0876912c22dd4458825700c606120e0c557003e207c573814b052a09420b7cd65048a306a067c84f0a66211c48e84c11092155c01c85570af2007c2398ae7051e0a5415c807504a1028623980610fe101b626085bf01420ed443a8893003e14cc2ab806d106210843e685dd04e6206c3a5830503a22b7c47d83191132168c286838d038101b60508867076a033c036821d040e200c0b78844819f033c44940a18b7e170411882b7026a15e405081ed0a8e052c2ee874b11f6155c0ed40a18b7e17041188135056e103c10880a103ba050c0af826d03f2083c16a8155138a136a136c5bf02d20adc2dc814f072617e40ee8579056e13045698a69052a098c1e28bee814306ac2bc81350142217c4468643105102862fc857904ae21841d880a1116e09ae1e28b7a84af17e42bc84c104ae1da44b085dd030a0afc270800884af17e42bc8ad3140a0a542468251030a2ef400442518bf231dc3c38391060a1202118c4c103a20cdc10881ed093a007c5ba874b0e862b7c49585f90af2155c2ad8ae718aa0a542d48391090108be2fc803284230cdc0ffc1ff03ba050c106cd8703f507fe00f8b75174a06ac3a2874b15be17e42bc833b0b4a00cc62a41d18652103c60d8545095609140e883f71aca35544eb8cf904ad070618e83b90dba1baa0dcc3c5060a113200cc53f08de00640dc82c0837b1c8c16c8a5d06a206ce24f846b001506ae003886d1046052c53c41a982822f5405e419f90be224c4dd883c833b1b1c2c4827a8337007c4a0419781d607e4004820d009228520c2c3b1043a3522030c22f00c105ee414854708ce13ea0a5c211076104f6203807f895201fa082c337020a04d209bc85f1026257c551888c8227222c42e858101230af441d404586b60112043c2eb112501fe1fa836107e101d610e87f080db219c10d881a80af0f84423404b8bf6124461d403d960614642c582ba80770ed415b814f0096143a016c44f0509002601e805703fa002407b816b005a0ed4040803b08620f14227806305fa07b41464055829601d201dc03d005a0ed402b81fd00de07e42e1803b02ae18fc4db81c50e2d00ee01e802d076a0204004816b03ee015c0fe843b00c624fc0a7402d807a002402b81fd0c2600b403182b4805b00f42bc81ed001205ac174805703fa01bc0fc81630a96170c218802d153e1164227803b03ed00b62a582e900c6105c0a7805503ee055c5cc802d022605b202acc8f092e12543ad84df0366145201dc15708d200b6043805480470bcc136816c801301bc016803b0d9e008c3088639084e05ec21d81fd00ae00f400481ed0af201b404840238b7e00ec03781fd00ae00b401e81f900fe008c213407f8d9e044404086390852054403f82f2804710c4037803d03fa015c016811103f20ba40c28477082e05b409e856103fa00b40378057004605ec031843b007a053c2bd8135082e0ba4222811103ee04dc2d8861712f21da41d98b0b0de2137c28083d10792175209bc2e9026d06160fb85fb09220f145d78063029d05ee01e85ff18c504de53485f9175100ee01e806f026e015c0fe81f9007616fc0b682e5151e005a0b6c41700460ce41f9413783fa015c031813700de07f402b802d022200f40a7847f0862) (ReplayFast.packedGroup 6 0x1c2df810f02221fec41481d31025044619b801f045e151c53c40f597da1f7441540c78b82006c2df80a90012177c3a287430e9a1c8c4958689018e130c426881f091a124442481110075031e2fc801b001216fc05485df000e02d407a87450e8624ac64a8495018e007c0a28ac310520eac05086e30181051600d85bf015200242ef87450e8624ac3a68007016a03d464a848d018e1a24391801f022204d4117811f823e2232088c009015215141948b4101261e541cb83510a2e00742c28c330ff503d600f8883104e14cc15f40c7815200242ef87431256007c57880c6807704d4427803b10a1031e05480090bbe1d144b7886b00121d643fc40a392560b6c261404f88e204fa00dc5bd009e03d41fe85bf10ea100c40180a31036001c00d88311126155c1e585fd018e2472051c111000d013e2de804f000e19140b880a302ae08ac0528387054e1dfc0d2842c814703d42df83fd009e05c405185fb066e078400382c9028a15e42e0819704f6112c0ea8c3a828b03d42df804f02e2001c0288d0b032e05120b8c0f507fa066c00382290c8a05c4276847b074e17bc153419b800e0a941224171800e08a41df83c102e1065e46783ee82e30a9c1d3404f809e0cdc07a85bf0b8200240a2800915021d144b483fd000e007c051826b021f05c443640c7800e09bc0ab864508d6043c29d87010ae20efc15080c6809f03d42df85c10012013c0a2418180c61fea0a2c01f109e09e442488b107922dea051c0070c8a11ac0d9849f03b613b41ba82fe809f0ff400f800704de02d42018145078a013c3fd8b7b1161013e003804f0145051600381b303b6043c1bd82fe81eb16f407a8145030103d600f82eb01ea04d4595888c81eb060407a8ced066d03d60c08007003e176c3a1892b14d203d424c801f14d22b9c09381e105920d120c0c1811126155c29985c100120f8a0c0c01f0b8200242ef874312560bac3c4884f15a60a3c547800682e302d45234111809e04420a2c0071a16215a07ac46b000e191400f81f5000e09bc07a413f94d21614246852081eb18445348ae7091a0a3c00587c916b1006625c8154800f16f400c85c10b7e060400380f503ee05a420080a9028607740758145026a05c434c813f122a07ec1338ca4827f053c0bc800905fa1cb438c86b1010204fc04b81ed071904fe38286cb088e124c09f89e709b2166c1b84171829e05a405481dd01d625a40b8891507ae07ea0b8c113010105160a181dd0382018c0fd8337037e1ada089c2fd05b103d6003814301ea0064040818103ee16fc0ee85c101d605c40898267041e0fbc48a8154822716fc00c80810b8203ac00381dd028606040fb80f502d2111c1e281970e0a05140fb8081088e0c9c0ee879d0226053a0cbc007028603d409a817f83da27820b8c14f02d2111c1e2800905fa051416c87050f3a0c9c089c1170176074437981b881eb006400381dd0b82142c07a8197002d03d600c8181000e16fc2e080eb02d203d43428705010207dc0b48447078a07740a28113066e018c0aa8233091a15ba0a2c07d04b6245a089c1f7010205a422383270f3a050c1e284ff005103d604081f7126a31fc0aa814312d207b427e8063066d001e0c080190b8216fc1b580070336037c095809d01ea17743a2874b0d36044c1ff886d02fe2032080c5fd0581001e0c08019010216fc003819b01be036c08083c502e1040600c85bf0302066c06d80810bfa037c003801f154a1d140808286800f17040c0836b003202040cd85fd028a06042df80a900c600642e080eb10da203400387cc8337006404085fd003202040ce85c103020f140cd419d8b7e07320cdc36b1145060600c819d0336006431b818100ff0ff403f4181803202040ce85fd03da17040758179001216fc0b483c5028607740c0814f05fa0b644ed86790d621bb433982a303720d4c05e829103c506060ce80190302005a0cec019033a0acc0ac419d833a0ff400c863700fd06760ce80190c6e32cc3c781ab048629120d5c01919660a3c31b878f095206742e080eb0296007c04085bf0d8e04d41d685e10e8a1ce41278836833b00640ac81818c6e06740c0419b8566005a0b8c13519121d2c47d836910dd05161e283ff0336220a089c96910d6209c441881107ae2212083c0db040e037a080cc890c16220c294888481b720dc1ff883a816f177c160874481132fa40aa406d82e6189201dcd4114e5008622b83b705a100662de801901b607b40a1813513ee16fc03680590032077406d816903ee15e40a1814f03da04d41c982b70bf22ecc04889b3002e045c044866302be361c0ff8021122a05540548145041e01ec05b8bc90075036e2de806d00b200642fc857903da16fc0b481f703ba050c06d87690ece1dac3b6876f16161c8c56f87090cbe154c403835103f613f403180a919da07740aa814501c60c4416b872b0b421234248817109b9036e00c806d00b215e4048814303ba33b4106409185c20c44569402f90ba22142328c89115e0aec048883a803316f400c806d0b7e04d401785db01b6037e42c83ff10b9036e09a85dd0bb6016410d80db14e608c4095880c81b7044c048c12b102100be03685bf005e216442e83ff176100be3a1892b0e8a1c8c03680590032007c01780df00da016400f8019005e15e43a1892b026a)) (q (ReplayFast.packedGroup 6 0x6c03b80c70296007c22180b2818f01dc06380f7801206142518ba4818f000c41784eb11621d144b480f680ef000c00d801f018e020403b88911a7200b203bc003018e18fc075810101fa07e400485bb042e00c415487f102ae1dfc03b82f3038e12bc4be828b022a164209ec42309522662098c0030261040606380eb01fa07e40048cb70b7503f606380810222000c22180ca818f000c00d8101026a03f400f813d0bba031c3a2874b0e862244449888d129a23ec4958425046a2b3408580bd0c2e077c289413d8006040407e8009023f16ec10b80550f15031e09a80c68227006c0a44101800603f408981011122224c08f883d00fa04f45408bf9028b060419b413d8006006c448801f0e8a1d0c4a6892b11ba08d44b680bd0866102c30b84990065047e08f840317d21fea08fc0031122177c3a2894d006634e45154113801212cc2dd410180660f140808111889e13aa080c01b0006007c2218cd881fb000c10c882901fa00241758403183e1fb207ec003105220bc275844f006503de17583d302f503d624b8495068903b600180ec81b31fe467e884c81a7224459f888313f6172a044c0a907fe018c044881080fb006c130846300fa0762066c01b04c2142407e8c368197006c04083c519ad00764a6801c818f006c05bc01f01670e242ee4099803602da046c01b1549022600d801f053d01fe24f83f480bf000c42a4039945600ce24f8c1a803b000c00d885f1a5a224200dc0f7000717042de8002800f0c045a040038036007c0018155003a006c00382b701320bf200ec007019a006c170801f0112000e00d801f01b2006c00f815f000607ec0a1833703da272200dc5bd0b7e017c0a1816900060cdc003801b0c8a00cc1da82cf0afa0072019c05f000607ec33e870d11b6006c2fc858506a200cc1e281b28067000c4f781fa803717042df85bd003605a40198081078a020400d8143000607ec2fe89ee8067006c0b4815f00fe05e40018009076a17e40f681fb028607dc19b85790cfa27dc0198a910e2a1cb435681d700fa2e2200ec05f02f202040a78577036d000e00e80030072023415b4039803a001c01c80cd05f9000e00e800700060334046cced05c1000e00382b700060bf200ec5c10b7a0234676808d00be007420780630652306c0b783f7094e1e5426885b6811b017c2df814f003a02341da85f903da050c0de8186811b001c3228081019a000c62b813d001205e4147831302261ac40f28093070d007602f8007003a337c00b408799fa005a03fc05f010d00762de805f076a01fc02f801d010f023400b401d80be050c1da85790b7e05a42fc815f001205e400e814f026a00cc1b8401d80be05a40a183b50bf207dc03185450652055403d8087003a12d430f401d81520ca45a080930f2a0e5c1a885170b0a007439286870165021e1e2873c80ff0ba467682b680e31514099405f8b82006e2de801b000e18e403f805f00e20564003801b0c72017c03f8071123a021c0758081013216fc19b85bb0152141c3a281cd078a0b04441886d0ff6111c4ea4087800e006c03f80030073001c3858639055218b41d78039137a16441ac81c500ee056c49c407f800e006c31c85bf00be021c03f80c6810f04d40048007010e17743a28969018e0ffc0878848818f006c00481350bba1d14040801f0e720732043c1350036020400f883b10d6221463483c5154a1c64156405f803600e60668006803716f400d803900be2274043405f8b8e16f401c801b1126031c44e805e818f034c0638039112620c400385570f9a032c40d405f8aae017a069c01b0072222c4018405010d031e01c88930a66311c16e40978b76307a027c7f9104e2694435403b854e11b201cc5bd0b82013c003803b007233f44274039809e00ec00f8579012e24742ab80391166185a02ac0a5018e01543da8174818f105c45c403b809e078400d801f000e0b242df803b11061fec414886d17f21d0c49585f914d22b9c20680a08077006c2df80a9009e001c29985db0e8a25bc01d8d0b018d00ee00d85bf000e013c06980f5011a00ea07ac17d015214cc2ed81e1003e0b24285801308823324117881e81a702a429985db0e8a25a40b840c7832e1544424403b80762122050c4970689025e027808d9a16001a027c04f0036054a027c007018e0174027883d0036220c3c480c7015e007c004808d066e32b40818743092e125446e8096811b006c44180af000e16fc05a85f90302047a027c0c70036001c027805d0a66001c0048cad0e8a25a40c8808d021e034c2fc80a11b1d034e3a1892b0e8a0024299801f0202034a046c533001232b43a28969078e19f40a2404f818e001c02e8533000e006c00f800911621d143a187231256023402780b501ea08bc40e40f5803622c43a2896902e202342fc80a191621d143a1892b081a2a44050404f803e013a046c8b10e8a25a43a1892b011a05c2078c0f51009031e088884f003604440638b5f11621d0c495884d0986125c248891d081a1d14050c0f10dce0282088c111018e2d7c19b801b003e001c0ce87890832178c3a1892b03362b4a0cec111000e031c5af801f11621d0c4958ae703370a3c66e41718ef223520a2c8b10e8624ac3a28723003e20442fc8a690b0a1e1c2068491121904460638337195a1d144b4896f16be) (q (ReplayFast.packedGroup 6 0xd40404133811204cc092819985ea07740af81ed090e331a099c089003a05cc0cc85250265066604481250286158c1da81f702be007400b819903f6132c12c82610af219f44fb896916021cb40bc8161171106660a18173002e04941da801305c231842e840ad82c202b46418117892a045a060c535054a25d200dc01b018100b600d802c8007000c0cc40f3803603ca118c0030b9908be00d89a6845b000c1ae42298036133a10cc0031a0904be00d812e842b000c23e4035800600d2018c0030061039600180e48423006c1164205800609da100c01b082107fe00d877283eb000c17141e580360e820efc01b0db5076e001848e8217006c08541d9803625b20eac01b0471074e00d89b283a3000c3cb41c9800625420e3c01b07b90716001878a8383000c25e41bd80061f420dcc0030f1906de001834a836b006c48541b3803614220d8c003091506ae00d8548834b000c273419d803608d20cdc01b06f1064600d8340830f000c26341858006110a0c1c003049106060018b9a82ff000c5dd417b803609fa0bbc01b084905d600181c882e7000c15a4171803625e20b7c01b18b905ae00d840c82cf006c51f415b8036335a0acc01b12b5054e00d83908293000c1024145800605da094c00310850496001816a8243000c432411f800620ba08ec0031001045600188728223000c44b410f80062222080c003113d0386001889081ab006c2a9408b80062062044c0430112223445b810101aa213c3a188dd003e00744a180e10126022a06ac0030112224402181010102223445b8745129a156406a410180060224448804301fb22341af889281ab000c4488acb1105034e00d8559129a1c8c504855308562a92065ccfd1005031e00d84490241018620382a500c1012e00d8a810e8624ac0c180bb04be1dda021c0030036010c04080891122012c441844901d6156450486db0eb625845db814480e3000c69c404b8086099400e40438086224c0018541113d010e00e804b00e2010c019408980061b4a025c3370bba174c00e40438092007c02180c70096022435288828113006c00f858d0a6613ac45880b3089211543a5874310ba2b7c49588dd109a02f400980891075012e00d83370bba1d144a689a70a82006c2ee874d0e121d0c49587450166007c44180bd089212440258cfb0816166461c40c78006010c22188891b16012a059c01b0ace114c36d4061848a0fc2021c01d0086151420d81288087006c02483370bba112c3a2874f129a197c05989a712c6018462a804310be2c8c08e8453086501862ee844b0592000c3a1892b003e34e45348ae700c202de24d83448167000c44883370bba1d144b48cc480ef217441d829301f10186001801b1122007c3a28743129a24ac46e89a70c0625b422984330932255a027c01f07050126001882f0a8220a201cc01b09d6158c4588745129a181407f8743125614cc00f844b08a607a405d84bf022d0076001801d028600e415a801b000605ac0b48081078a053c07682fd0cf223bc49d40398006006c00e814302d6158c01c816903ee1164301875b1706057c024833719da05e4031854e8093006c001801d02d6050c2b1803902d207dc22c8aee807300e400481f9003a057c024833702e607046398016809300e4024801d0382057a024c01d0012013c0a140398006006c00e814302d6158c0b4815f0072020422786030eb62e0c0248337059e07746bb815500c216ca024c003003600740a1816b0ac605a401c8683010100e6285801d00ee0cdc123803905c2012448f4039803a0ed40b4814300721d6c28e80328073000c0b58563007101de001801d076a050c0b5856300ee0bd426540998036035203bc01d028605a403b86b10e5a1d9c04c4089824a022204cc00300360ed40b5856302be013c1708179024a01f40448aed003608d405e40898036050420583911861013e044875b1616013a044c003003605ac2b1860509c6005a03bc01d02fe050a027c00313be05aa00ec01b0006007403b804f10d6208c4368873173616342b1808110b21f34224880d05ce13ac05480550011013e00d800300ee04d400e801f009e224459f888310520ffc539897b0e8a253411a87390102006c3a1892b003e224c116840d0865013e03b8135003a02cc044809906d600242dd80b701020f1422780c70e8a29cc02a804e818f006c0b340b78006047a04cc003016604d4088809901020ffc5dd4089800600740598077026a107c3a2808906d600242dd821700aa2002044c135016d01de00d80030a160224411886d10e6163403b800300360224439886d1046163442c801d11621d144b4810f09050226001801b003a02244488b3f110620a41ff837910be031c001801b01a50226001801d016602241b580c7801216ec00984828113007405980890a66026205bc01b058102ce001801b105e209c22c8620803b000c00d801d104621b4439858d0ac621643e68a67101901de10a820119910076001801b003e01dc05988911052217c591814b003a04d444685090bba118422787450e961d0c4b08415129a23ec49580f9121608ea00ec0b7066e00745fc8180816f177400ec01d0e8902ce03b80b3026a02dc075814b019502de001801b026a08640a580b6816701dc06380b30036000c0a5858d09d6122c01940b38006) (ReplayFast.packedGroup 6 0x2e42dd808b00d61d0c46e809b01a200c404b812881a3018408f80b90b7601ac065c74b11f604442968b39020102e6007809b083a01840e881110a5a003c2d5800916da04a204dc05f00c3026c0078061001220ac2dd82170b561ff204dc0b900d2026a05cc0610012003c10b80b906be107406540b980c2002400785bb0b5613c2030c06100d220ac04dc35f106101fe2bd809b19050186026800f00c201fc20e80b9107e22640688c17001e01fc05c80890b8621bc00880b10ff9034654080b3089603343a1892b11ba07645e040b9801e013420e807f00c2007c164852d116e02cc3a28743129a237411780b9086a211405e81e30d82048a05cc8b70e8a25341178743125614b4059801f0af6112c641849b005101fe030800f0982007c040807f107e226405c806b102a1d2c3a1853915be24ac46e81d90102226453482310a9902e603f80811132022400784c1003e0b240be80b90b861ff4140886f080601ec1308bf90e8a1d0c3a6894d12561a2405086650d2a044c67440b98112003c2e18010812b042c296857b0206049c45b874312561d2c47d809480ff22dc3a2800f093e0d7c04083190ab20352030c04d0112003c00f82c903c200c467e814711321ff403f80b110de018403588150af21d0c29c81031256112c24d834515cd02c61e2823880ff33f43fe80311132130400f82c90b8621bc5fc840300f61d143a1874d129a24ac344817701421a5408980b10126103c03f40a1833a05dc05e409b824e1b0414c409791be034407781e6812b06d4131406b983222dc40a404d828e214201bc5c30111004611f81570a9604340b6400f802200dc0948111001e0854457874b11f6044429681c9163500de0088131002204440078215115e1d2c47d852d1672076a008c00f003e0b240508037009a00444428465107620443fc88b711be1d2c3a188fb11ba079c04a80b91635004602680a100d6004440e80f1106101ae026800f014201ac04080f5001e0284026806b0102112401b8096809b003c0508037003e026c040804d01f62214232883b0ff222dc059874b0e86033447d88dd017a2c6c0f3809506fd03ee04d8081009a003c07a80a101360204224800f006e2b8a04dc00f014200dc00f81db01362fb42048ae91055026e0ed817d001e028401b801f0592026c5e7888508ca040c45b810b024e1d2c3a180cd15be24ac12585670166153204dc1db02fa003c05080370592026c12485df0e8a1d0c4a6892b09de05ac07d883f02c236245e040fb8bbe1d0c495874b15be007c296857b01b1026e0ed817d003e026c5db87450e961d0c428894d15be24ac296857b09de03660d6824a8143028406c804d001e00c427840d981420364018884c81b302840268081001e036407ac7fd0ab207d206cc0a10102112457140a183b60284062c35f105502860ed80c50142003c0cb808903b6078416480d910a21ff42028b0104b208d422c86ee81b3065c2e7857b021603d408140a183b6003c050821706be1ff2050c1db014203161af8884814302240f0800f003e0b241af87fd097610140f68851002b0a740608d7306b60902007c00f002a047c2dd8111116e1d2c47d801f0222173c4724015801e007c164801503fa01ac3098081009a028444284651076204445b80b311be1d0c06688dd018a079c36281228143003c00a806b010207f422480a109aa2052050c00f002a07f403580810892025e2e7818880d707f40ed806b179e221440880d1116d01ae00f806b17da102441588d9195901ae0fe806b107e205460c8539019a1d0c495816102d62f042b3845d03bd01ae0fe826c802b0054154822b176900560078097015e036467e81db001e07841648851101214bc2bd810b02060b7c050400f803e01540048089001e020400a8111116e1d1402f85c3049d0056007808100aa0024044806b01f6221445b8745002a091a127c739016903ee035800f0102015400480fb001209220c4c55903bd01ae0078055109a0204004806b01f7177c3a2894d16cd01ae04483ff0b862122007c0550012003c0e88111025214b45b6400f859202bc02a809b03b60024044817d03122fb420488271056040c540824902161d143a5893515be06b400783b3098a01ac11a85c3060607a407d83df1045062616480af00aa026c0a281db001208fc0be801f03122f3c442846502162a04147874b0e86033456f892b04960d8c1cd836c849702f4163801b0b51062602a81db059202bc04d80090492177c3a2894d09de1d34384874312560224057801f0592170c05a8459042206740c4424981120ffc123c5c30169026e40f809b00bd072e0858110813721340ed8009003e072c41985df10a21d2c3a1874d0a5a15ec0858adf12561c2406681ad0135072e00480890b86072a109c8cf0426057a107c20f03f6128c0aa42458b76307c0cb424382960e2a0cdc44910d5036e41a824b01b6066a120c321171908e622787ae83af2e0c4b081d70a210036158800c846b3564554423387d6320a113ca6501ab25343918aab01aa11142904201848220fa0d7c48504c504ae06681ae8247048c14d40df87fe037c0958823044e0452056c7450e86253449584ef1b1202b405d41ed8e8624ac224820112910186030829d01820cac6b940358266007401a8337007a04d201ac0890266)))) (q (q (ReplayFast.packedGroup 6 0x8c116811103a222dc29680030e96123447d840711760fc2011c01501890066296804b02550056007814b006d004615b800f03b60044092815f03ba0bd40a781730af600540bc8311058a0bb42e483cf031900560ed8011029e15ec0fb8173024a003c17a81dd02be0adc2e18169049a11640aa88b3036d00460ed82b7001e0dac00880210052005400c802f12c201da00cc1db001e0dac00880210052005406d802301be177c4b0812d00322182014c00f037a072a011c1db001e0dac0088021056e01ac3a2874312c22534495817501a201da010c00f10560be4085401180220054054800f06d6177c3a1892b0e8a25bc0ed82b70046047c090810f0222074408a81d303aa07042968bd5004200a2011c00f06d602a42ef87450e9a1c243a58adf129a1bf40118409104e20845f688230fda06b411b40238152003c1b5801910ba21ac64387f88033042c0d581270bbe1d144a68743125602e200ac00f06d600da008c015001e0dac0ed82b7006e004408f8121021e04440e881150b9614b4085800307fe1d140108295092a25bc0d44011801e0dac008840917da008a008c0190a72003c1b585dd0e8a1d2c4b0894d15be290c2b3801110ba2f3c4358c7502060e3c14440118bba1d144a68011004722cc0814011801e00445eb4019801e20544058811101a14b412e83ff08b2071a00ac00f122900462cf8b48801f00540088009001e008a00ac00f0022006410981fb00860044004800f002a01f400b4043801e0044004803581da05ca00ac00f002a004400480238032084c18a4019802200240078086802b00440048015001e03b200ac00f029e05cc15b800f0b8605a41da857b002200240af801503ee049422c808709220f140aa87291905005600b80110012003c67e8213002a07ea008c01100460b3c01180110102003c0af812503ee00d4224855915961d6c378804302d20f144f680188087170c01a402380460bf400780ed0021008e0088043001e008a021c00f0022020409281f70892010c0b483c500aa0492021c5c3008501562ac8aa68087003c00880350047107400b4011801e057c09283b50046004417082b700862fa40aa85c302d201ec2ac803301ba0ff429e86928087004415b82e10046003c1da8125003a050c4cf8563054e005c009833715ba132a013c02d02d100460088023001e0ed409280270af2034c3b3856b1905009e01180330023003c0a780110b9e010c0b483b50af6008c09282c9004e113c02a855904660c7c1c980b680ab0f141da857b03fd009e007857b024a127c2ac82268023009c007804302d2053c0b9802302be049400881550ab20ed42bd84c1024a01f402a8179093e035435887190ece325c0d78c8280ab0f141da812500fa05e402a849909360504050816f0ea901f62a580c1053a0ccc1878d728023003c02181730022008a02ac3c50faa0ed2021c00f007f170c0b94027801e005a011c00f03ee04940218169004604cc1da815f09720554054807b0ab200fc0b24023801e008c00b83b5029e15ec0a281f702be04940138155008605a422c807b00aa07840c980c90cd20964147855c80ab01ec0fb812508b205e458082590191009e00782b70046005c0a785cf076a04cc0fb815f024a33f40bc85c302d215ec526857b01962cdc0504023856e003c0a7813303ee0ed40af81250592010c0b4802302aa02a400b802702f2005463f83c5018e1bb2013c00f024a057c0fb845900f601f41da814f026613e4013819d007f075c3ad4027817a02fc06586d70ed21bc418483de804708fc00781f7024a010c0b48459076a053c2bd82b7028a04cc0b18017004e0d8c2b3803f063e05441478022804f003c092815f076a07dc0a782b7008605a402a8179013601f405782c9004e1d5449580bd0195009e03e84590af602840b280bb0b3a032c3b486b301b2009c08b817081b3125c13880f281970584065409b80fa05f42bd82c901361cb43b380d8813715ec4a680a101360654065c1d50281026e14b86688087170c0994007800e010a007c0cb03f20024122800f0136249400e899f0075032e007804304e6026a04ec5dd08961d143a1894d1256237405081d90281026e0778081001e027400480430136047c08780cb042a04741028745126a03d2077c09b013a003c0658093842a08143a188dd1256076c00480430252007c04940cb801e032c04ec09b021e047c007809d023a085c5db80430e8a24d4077808101eb31fc2e1811481df026c08f809d023a076c0078217008624940458539000f2fec00385750555027604d8cfd00bd026e04e80ef001e026c00480430102170c05485df0e8a25342ac80f195962aac227886a813b026c04e800e81df003c07780cb801203c204dc09b0196091400440cb801e010c06587431256003c021801f0136076c5fd857519061234003820281e312e4021401b8816006c65a40ef97d2003a068c4970171026e007809b0012004c25184408137003c02181db0136032e2ef85c30abd026e0078043003e1d0c49588dd0126026a05cc4ef016705ac0a08d890179024e5fd857503ce320c049851a81371d144a6800f124a20ec41985c3162e02d204bc44b016600a2030c0a1033a102c125400f801e026c20e8061012e0474088811f042e032c45b409780c2044408f801f0592) (q (ReplayFast.packedGroup 6 0x2d7c03e8025010207e402584491b220ff40548c07091200ec09c864c803300240008019085d000602f80008047008c2ed405f8006171402f80070006003c03c898d055202ac1fe820913e604d4008808100da18fc0f7806a80db00a40c8406b9272096404340198006260c007c019001e01d200cc0030b8a000c004800f0032038c036806780d606e410e81c480af11e4299865c8033003c02b84a300fd003e00c800f00cd0226406821f0fe9019e00480670fe1003e00c8009001e10ba042c1bb1019003e5f48019001d013603e89a3043e021200cc01900030004026401989660062043c2d30bb5020e0c1820b038901fe00185c504310006000800280db1df45c3806d0586134203ec08b043e047203dc121040e04a202bc057001101de146886680eb0944004407380ea216420187f280df1fec10e885e80d7039c43340698242086c0454067843e2022030c813043e1fea029c81b043e200a026c0090fe2082c419404b9022087c3fc40098012017a023c9f3008d0126001803d00c60142023c0030c7e08841548a6100a62ada014c44f0335002600185c5009a011c0148009066e000c0318051009100a60238081009a099401e83370051011e025804700c20044067815d03b6028c3aa40618ab2013401981db0f06012c0268b03091a130c3b48961047a1772025c0030022011c02680cf02ba2fa43ad80511a350126040855901060122023c003009a012c00880510bbe1d144a68047189e2122023c0030022012c2e28003009a0144019804680b70cdc0ef404b802a000c00083370bba012c3a2405591f22aaa025c8090346213a024c0230bbd011e2ef8745129a0572021c455003900fe1bb85dc806f28342ef402f8276000a014c55907aa077a011c745129a03c2010c94d167a007600381e880370e1c023401980be215c1af8850802b171400140118b8e000a007c989000500261a185dc800f073c001c00f0006001c0af81dd00220024133820e8023001c092800f0331001e001800f01ee001c001800f01d6012400885c3104614e440288311042047c6768bfb00c60be42ba87ed12b224b45274011800e17743a58adf00222014003800f104203ac08f85591586322a008c003000e003c0758049003e20c441085dd0e8624ac3a2894d023e004417c895902f605644d5857517e210e468981190166025c1314011800e000c00c881e800f004400a8115001e052c0448003000e0404040801b0a72022c0318273023a019c087401b8022005408a8007020202041e2800f0296056a003c0070022003c0a580890006184c00d85390116018c1398092803700440038129001e04840a5818a800f004400a8115001e000c0a5801f0036177400381010e6e020200dc53919da022a003c00f0296001a008c0110006003c0a580890a7a0ca459385df07fa159200cc5ed08dd0046007814b0112000c00885391016170c42c80190162018c3f94019801e02044338019106a052c04480030022170c42c85391016007c03180330fe621740568bf88033003c00180110a7233b44054011801e052c2ee8745129a005400c800f002220d40a585dd0e8a253400a885901421d0c46e892b0e962b7c066801f0102219c0ec801b00c10046007814b0bba1d144a68015002200660d88ac88023003c0a585dd0e8a211c00a896f0006232c039843f055e0fb2003c0070007003c001808100220bf400c812505ea00743d28168803b00742e18134803b000c03480110032049400781dd05fa01bc2ac8cc700b61d6a00cc003003a044400c8020803b0074010800f002201bc001806901020974011886f089e2af200cc01900d1007600780110039008e0018069189600860078861002220d4296806f116e07ac3a54011802203b4001401998861d2c47d811103920692008c0030062017c001803110a2000c0348c4b0006003c01888468007003c001812502be07741da859700060ed40a782b7002205a42bd8125001e07740af80190eb61d545c184df12562b4c1478a190b9e303c6bb81548033049400782f516dd004601f8003801e000c00881011062226443388450a5a030a008c00f000601bc00884c1004200a4011802f0006003c03780290042004426082b704020974007806f0af614b4621810b0032040c0d9874b08c2118c47d81c30a1900be007806f10c220d442c852d013a0252011c003001e0076037803680330974007806f0a5a310c0d98745129a00642b38cc68007003c00181011062226462588668007004415b800f0046007408881d1022a000c0078121023e310c3a588fb091a14b4017811d014a104c4b983f8805f003c090811f18861d2c47d8adf0e8a25bc116810b0a5a2f54017836d059a31c2017c1c31511007600782430046007400784091056208441185dd02161d143a58743129a23ec495819d008500760118011056e003c00e806b0e8a1d2c3a1874f12c2253456f892b0cbe00bc430886f102a03e412e8099033a02840df85390476102c0a985a8803b008c008800f0096177445b8b9110c2007452787fc8097008c00882b7001e00bc430885104ba095c140402f8e8a25343a1892b0e9623ec0f084c10a5a042c0178ab1198e0dcc00c8043836a08ea017c10b001e1d144a6874312562164050807e803b007400782570505008e00882b7001e) (ReplayFast.packedGroup 5 0xb2405a801916dd0076676800d803a003400580010ab200c45af814d0e8a1d2c4b48adf004213f409b402185921564006800b000200740188b5f029a1d144a68b3d010200840f2401d801a007c2ac80fd004a00fc0f2814d01fe1d143a5874312d21c8c56f892b09f6035c00e80bb0dc200a42bc8a69009e0d9448340299036068444c402580160134029402188a6010a006c00b0002004400680810036156401880e3197e077c3a5844f11f621bc1b48836803700bc000400d801600342ac806714f203f200ccac908c6118400e400d8592000400880b5001a012c0058b01010500362ac85dd03be1d1423184610041002e005800d001f00540c2400d802a01c4007800b001a01ec2ee874513c20382006c00b0002003c0188101004a2ed4147800d00d2042c5f48110801b003c0f989148017005400d841300020044005800d005201c401d8059089e00e400c403b80c600a201cc4a90d520102014c00b00220034038801b027a04d400781810306113c014400d801a006a005c01b0826127c04f800f003601c41428081026a060c005802983be081c0dc80768017006c1428081030600440c08135001e052424f80010826007c222800b09da0dd402a84b701ca32243a2874b0e8623ec49583c3086e00ea00dc01b0972004402880290072006c038805a80a3005401c801b00e2014402dc06300b3003c272805a80a3004459f8533088a003c04080590072007c02884e515021d143a18723125604fa028c063003500e65f4801b802a003c000801100720144018801a80a300a409a800f003e01640c0817f0eea12441ff85db045204bc0e382110596025a01cc011010206040bf845907fe0642003c0070071000e028800280bb2e1c00140578efa000a02ac9870005012e1348002808f088c0014025844a000a00dc559004a03c2006c001000608944ec8bb5014a003400d403b912625344b48559034e0232005c49f0015003e000800f005f147c0014019800e21d443680850071003e001800100ba002619a80028003000c2e280470012000400c806f001e14cc2b180730075003e001802f0002002400c806f001e038c0828071135d011e00c80010012048410e811c8077003c0408cdb00a900be1fe800900020064071825303f2003c001848900ca343c05581f08033000c2e280090002006403d800f00ae213c2b1813d00060024000807b001e02042e38107004500963ad8961003e00b41434019805e003a000c0030b8a000c0078001001200645af82a900fa00940fc803b0c7e011c0f78071066e04e4178825904fa021c1e083fd180e0d3201dc0030012000400c8061001e))) (q (ReplayFast.packedGroup 4 0x66007805d00ae0064198811b075e2c0a00ec00f000200440b4800903ba0c5400780030002050c1da8579100e1cb44a68033191e07da00cc00f00020cbc02b400f8002000c00e816900320bf42ac800f005a020200ec5c30002000c00c82fd028605cc2b18081003700440134019802a000401a40098002002400b40138ab2000a007c001002a05ca006c001000605a422c89e5063d002e20780470a56271427440078002005a001c1250003001c007801500020cdc0034001802a0004040800d000e002c00c8003031e113c00d8013006d0066000803d0019000600a800d000e002c00f8011000600040098ced0bbe1d0c4958533033d004e003800b0a6601ba000c0070022063c005800d00061494000801f0096004c18687450e862534391892b15921114227801d01d209540478323008a2d42006c015026a001e00a800b000e047400881150806061a003c559001600340088003000e00040408023059e00c407181df089e0732003c00d0016004400185db0e8a253400c8ac90042113c00340218016003400880030bb61d144a68ac90e8624ac391801f0066007622281db027e2cfa003c08910ea001c43640198016003400880030bb61d0c495801f003a00640cf800b001a004400180a68033002c00680110006176c3a2894d0002) (q (ReplayFast.packedGroup 3 0xca40058337001a00f402485890b1605a42c98005078a113c1fd8ac90fc22bcc3ae8303158a19cc1a88166802315d4005800d94e2003a005c0010006002400881690286113c5728ac880130204003c0010026000c004800705c2006a004c0150002000c009800705c20ed42bc8143001207741888091063e2f6c3b4876706ce2c2c4a68b6f04be00ac36c808d0a060f341834009801e0004009801700960ed400382e10af20044006803303ed001e00a80130006003c0008007076a15e400481dd003a007c02b828f003205a4515875512560424248800b03ed0066000800903ba007c00c8006803f00040a1820d0769) (ReplayFast.packedGroup 0 0x5400080070012000c00780110286)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477701 : (runProg 6 (evenMask 217) (s2477701,get4 s2477701 0) p2477701).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1693 := (m.sepC 33 (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h17 h21 h53 h56 h58 h64 h100 h107 h120 h122 h123
  have u17 := posOk (f:=f) (i:=17) ((cell (p:=z) (x:=16) (s:=0) (by decide) (by decide)).mpr h17)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u17 (R u1 Z6 1) 17)
  have u3 := (R u17 (R u1 Z10 1) 17)
  have u9 := (R u17 (R u1 Z15 1) 17)
  have u33 := (R u17 (R u1 Z17 1) 17)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u81 := (R u17 Z792 17)
  have u18 := (R u21 (R u17 (R u1 Z798 1) 17) 21)
  have u19 := (R u21 (R u17 (R u1 Z804 1) 17) 21)
  have u25 := (R u21 (R u17 (R u1 Z809 1) 17) 21)
  have u49 := (R u21 (R u17 (R u1 Z811 1) 17) 21)
  have u85 := (R u21 Z1004 21)
  have u22 := (R u53 (R u21 (R u17 Z1011 17) 21) 53)
  have u23 := (R u53 (R u21 (R u17 Z1017 17) 21) 53)
  have u29 := (R u53 (R u21 (R u17 Z1022 17) 21) 53)
  have u36 := (R u100 Z1799 100)
  have u43 := (R u107 Z2170 107)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2477701 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z4030,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1379,Z2236,Z3178⟩,⟨⟨Z450,Z4139,Z450,Z450⟩,Z1522,Z2376,Z3425⟩,⟨Z656,(R (R Z1687 u105 105) u113 113),(R (R (R Z2565 u18 18) u49 49) u58 58),Z3757⟩,⟨(R (R Z974 u18 18) u19 19),(R u70 Z1947 70),(R u53 Z2817 53),Z3914⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u36 36),Z4050,(R (R (R Z164 u2 2) u3 3) u36 36),(R (R (R Z164 u2 2) u3 3) u36 36)⟩,Z1402,(R u100 Z2266 100),Z3237⟩,⟨Z506,Z1563,Z2410,Z3550⟩,⟨(R u7 Z700 7),(R u107 (R u100 Z1774 100) 107),(R Z2645 u123 123),Z3801⟩,⟨Z1003,(R u71 Z1993 71),(R u56 Z2878 56),Z3954⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4074,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1419,(R (R Z2327 u105 105) u125 125),Z3302⟩,⟨Z559,Z1583,Z2435,Z3608⟩,⟨Z752,(R u100 Z1839 100),(R u100 Z2681 100),Z3854⟩,⟨(R (R Z1184 u22 22) u23 23),(R u100 Z2048 100),(R u122 (R u121 Z2979 121) 122),Z3986⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4096,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1500,Z2346,Z3341⟩,⟨Z612,Z1621,Z2464,Z3661⟩,⟨Z882,(R (R Z1904 u69 69) u117 117),(R u53 Z2761 53),Z3879⟩,⟨Z1322,(R u122 Z2155 122),(R Z3076 u58 58),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4034 u29 29),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1384,(R u107 (R u100 Z2251 100) 107),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z463,Z4145,Z463,Z463⟩,Z1530,Z2380,Z3437⟩,⟨(R u70 Z668 70),(R (R (R Z1716 u2 2) u33 33) u36 36),(R Z2590 u113 113),Z3762⟩,⟨Z980,Z1952,Z2849,Z3926⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4056,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1406,Z2276,Z3257⟩,⟨(R u107 Z516 107),Z1567,(R u107 Z2414 107),Z3568⟩,⟨(R u71 Z714 71),(R u107 (R u100 Z1780 100) 107),Z2649,Z3823⟩,⟨(R u70 Z1100 70),(R u71 Z2000 71),(R (R u56 Z2884 56) u64 64),Z3966⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z4079 u29 29),(R u71 Z302 71),(R u71 Z302 71)⟩,Z1427,Z2332,(R Z3311 u120 120)⟩,⟨Z564,Z1587,Z2440,Z3614⟩,⟨Z763,(R u100 Z1848 100),Z2688,Z3861⟩,⟨(R Z1212 u120 120),Z2119,(R u122 Z2998 122),Z3990⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z4114,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1508,Z2357,Z3373⟩,⟨Z622,Z1626,Z2474,Z3689⟩,⟨(R Z894 u81 81),(R u6 Z1918 6),Z2796,Z3883⟩,⟨Z1353,(R Z2165 u105 105),(R u122 Z3091 122),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4040,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1388,(R u107 Z2255 107),(R Z3208 u125 125)⟩,⟨⟨Z473,Z4151,Z473,Z473⟩,Z1540,Z2385,Z3454⟩,⟨(R u70 Z676 70),Z1725,(R (R Z2618 u19 19) u49 49),Z3778⟩,⟨Z986,(R u7 Z1968 7),(R (R Z2855 u117 117) u120 120),Z3938⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4062,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1410,Z2301,(R Z3262 u123 123)⟩,⟨Z550,Z1572,(R u107 Z2419 107),Z3574⟩,⟨(R u71 Z723 71),(R u107 Z1789 107),Z2656,Z3829⟩,⟨(R u71 Z1144 71),Z2005,(R u57 Z2924 57),Z3978⟩⟩,⟨⟨⟨(R u71 Z310 71),(R Z4084 u29 29),(R u71 Z310 71),(R u71 Z310 71)⟩,(R (R Z1477 u89 89) u125 125),Z2336,(R Z3316 u120 120)⟩,⟨Z575,Z1595,Z2450,Z3619⟩,⟨Z777,Z1852,(R u53 Z2703 53),Z3866⟩,⟨(R (R Z1290 u18 18) u25 25),Z2126,(R u57 Z3010 57),Z3998⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4120,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1512,Z2361,Z3380⟩,⟨(R Z630 u69 69),Z1635,Z2484,Z3710⟩,⟨Z931,(R u6 Z1924 6),(R (R Z2802 u117 117) u120 120),Z3898⟩,⟨(R (R Z1371 u89 89) u123 123),(R (R u107 (R Z2217 u105 105) 107) u123 123),(R Z3103 u123 123),(R Z4018 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4046,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1392,(R u107 Z2259 107),(R Z3233 u64 64)⟩,⟨⟨(R (R (R Z500 u3 3) u9 9) u43 43),Z4157,(R (R (R Z500 u3 3) u9 9) u43 43),(R (R (R Z500 u3 3) u9 9) u43 43)⟩,(R (R Z1555 u23 23) u29 29),Z2396,Z3509⟩,⟨Z686,Z1744,Z2639,Z3786⟩,⟨Z999,(R u7 Z1976 7),(R u56 Z2862 56),Z3946⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4068,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1415,(R (R Z2323 u105 105) u125 125),Z3294⟩,⟨Z554,Z1578,Z2424,Z3598⟩,⟨(R u71 Z730 71),(R u100 Z1832 100),(R u56 Z2665 56),Z3835⟩,⟨(R u71 Z1156 71),(R Z2033 u36 36),(R u122 (R u121 Z2975 121) 122),Z3982⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4091,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1481,Z2341,Z3333⟩,⟨Z579,(R Z1613 u64 64),(R Z2459 u64 64),Z3641⟩,⟨Z786,Z1883,(R u56 (R u53 Z2755 53) 56),Z3875⟩,⟨(R (R Z1295 u18 18) u58 58),(R Z2138 u58 58),Z3072,Z4002⟩⟩,⟨⟨⟨Z434,Z4133,Z434,Z434⟩,Z1517,Z2367,Z3386⟩,⟨(R u6 Z648 6),Z1639,Z2541,Z3733⟩,⟨(R Z947 u81 81),(R u70 Z1940 70),(R u56 (R u53 Z2808 53) 56),Z3906⟩,⟨Z1375,(R (R u107 Z2221 107) u123 123),(R u57 (R u53 Z3116 53) 57),Z4024⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4031,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1380,Z2239,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z451,Z4140,Z451,Z451⟩,Z1523,Z2377,Z3432⟩,⟨(R u70 Z661 70),Z1693,(R (R (R Z2566 u18 18) u49 49) u58 58),Z3758⟩,⟨(R Z977 u18 18),(R u70 Z1949 70),(R u53 Z2818 53),Z3918⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4052,(R u100 Z187 100),(R u100 Z187 100)⟩,Z1403,(R u100 Z2267 100),Z3245⟩,⟨(R u107 Z507 107),Z1564,Z2411,Z3563⟩,⟨(R u7 Z703 7),(R u100 Z1775 100),(R (R Z2646 u113 113) u123 123),Z3803⟩,⟨(R u70 Z1095 70),(R u71 Z1994 71),(R (R u56 Z2880 56) u64 64),Z3958⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4075,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1420,(R (R Z2328 u105 105) u125 125),Z3303⟩,⟨Z560,Z1584,Z2436,Z3610⟩,⟨Z755,(R u100 Z1841 100),Z2682,Z3858⟩,⟨Z1191,(R Z2061 u120 120),(R u122 (R u121 Z2980 121) 122),(R Z3987 u29 29)⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4099,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R (R Z1502 u22 22) u29 29),Z2348,Z3351⟩,⟨Z616,Z1622,Z2470,Z3663⟩,⟨Z884,Z1905,(R u56 Z2764 56),Z3880⟩,⟨(R (R Z1344 u19 19) u25 25),Z2158,(R (R Z3078 u58 58) u64 64),Z4011⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4035,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z1385,(R u107 Z2252 107),(R u122 Z3196 122)⟩,⟨⟨Z468,Z4146,Z468,Z468⟩,Z1532,Z2381,Z3439⟩,⟨(R u70 Z670 70),(R u100 Z1720 100),Z2594,Z3763⟩,⟨Z982,Z1958,Z2850,Z3928⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22),Z4057,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22)⟩,Z1407,Z2281,(R (R Z3258 u123 123) u125 125)⟩,⟨(R u107 Z519 107),Z1569,(R u107 Z2415 107),Z3569⟩,⟨(R u71 Z717 71),(R u107 Z1783 107),Z2651,Z3826⟩,⟨(R u70 Z1103 70),(R u71 Z2002 71),(R (R u56 Z2885 56) u64 64),Z3968⟩⟩,⟨⟨⟨(R u71 Z303 71),(R Z4081 u29 29),(R u71 Z303 71),(R u71 Z303 71)⟩,Z1457,Z2333,(R Z3312 u120 120)⟩,⟨Z567,Z1588,Z2444,Z3615⟩,⟨Z771,(R u100 Z1849 100),(R u100 Z2689 100),Z3862⟩,⟨(R Z1213 u120 120),Z2121,(R u57 Z3000 57),Z3993⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z4115,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1509,Z2358,Z3375⟩,⟨Z625,Z1628,Z2476,Z3691⟩,⟨(R Z895 u81 81),(R u6 Z1920 6),Z2797,Z3884⟩,⟨Z1356,(R u107 Z2203 107),(R u122 Z3092 122),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4041,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1389,(R u107 Z2256 107),Z3211⟩,⟨⟨Z474,Z4152,Z474,Z474⟩,Z1541,Z2386,Z3469⟩,⟨(R u70 Z677 70),(R u100 Z1730 100),(R Z2619 u19 19),Z3780⟩,⟨Z990,(R u7 Z1971 7),(R (R Z2856 u117 117) u120 120),Z3941⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z4063 u29 29),(R u70 Z274 70),(R u70 Z274 70)⟩,Z1411,Z2306,(R (R Z3263 u123 123) u125 125)⟩,⟨Z551,Z1573,(R u107 Z2420 107),Z3575⟩,⟨(R u71 Z726 71),(R u100 Z1828 100),(R u56 Z2658 56),Z3830⟩,⟨(R u71 Z1146 71),Z2011,(R (R u57 (R (R Z2929 u25 25) u49 49) 57) u58 58),Z3979⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z4087 u29 29),(R u71 Z311 71),(R u71 Z311 71)⟩,(R (R Z1478 u85 85) u125 125),Z2337,Z3320⟩,⟨Z576,(R Z1609 u64 64),Z2453,Z3620⟩,⟨Z778,(R u53 Z1866 53),(R u53 (R Z2721 u49 49) 53),Z3868⟩,⟨(R (R (R Z1291 u18 18) u25 25) u58 58),Z2128,(R u57 Z3012 57),Z3999⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z4121,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1513,Z2362,Z3382⟩,⟨(R u6 Z635 6),Z1636,Z2485,Z3712⟩,⟨Z933,(R u6 Z1925 6),(R (R Z2803 u117 117) u120 120),Z3901⟩,⟨(R (R Z1372 u89 89) u123 123),(R u107 (R Z2218 u105 105) 107),(R u57 Z3106 57),Z4019⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4047,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1393,(R u100 Z2260 100),(R Z3234 u64 64)⟩,⟨⟨Z501,Z4165,Z501,Z501⟩,(R (R Z1558 u23 23) u29 29),Z2398,Z3512⟩,⟨(R u7 Z688 7),Z1746,(R (R Z2641 u113 113) u123 123),Z3787⟩,⟨Z1000,(R u7 Z1978 7),(R u56 Z2869 56),Z3948⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4069,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1416,(R Z2324 u105 105),Z3296⟩,⟨Z555,Z1579,(R u107 Z2425 107),Z3602⟩,⟨(R u71 Z732 71),(R u100 Z1833 100),Z2675,Z3837⟩,⟨(R Z1158 u85 85),(R u100 Z2038 100),(R u122 (R u121 Z2976 121) 122),Z3983⟩⟩,⟨⟨⟨Z315,Z4093,Z315,Z315⟩,Z1493,Z2342,Z3335⟩,⟨Z580,Z1617,(R Z2460 u64 64),Z3642⟩,⟨Z787,Z1889,(R u56 (R u53 Z2756 53) 56),Z3876⟩,⟨Z1307,(R Z2140 u58 58),(R (R Z3073 u58 58) u64 64),Z4003⟩⟩,⟨⟨⟨Z437,Z4134,Z437,Z437⟩,Z1518,Z2369,Z3388⟩,⟨(R u6 Z650 6),(R u65 Z1670 65),(R (R Z2562 u49 49) u58 58),Z3735⟩,⟨(R Z950 u81 81),(R u70 Z1941 70),(R u56 Z2811 56),Z3908⟩,⟨Z1376,(R (R u107 (R Z2222 u105 105) 107) u123 123),(R u57 Z3117 57),Z4025⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4032,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1381,Z2242,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z459,Z4141,Z459,Z459⟩,Z1528,Z2378,Z3433⟩,⟨(R u70 Z664 70),Z1710,(R u122 Z2578 122),Z3759⟩,⟨Z978,(R u70 Z1950 70),(R u53 Z2820 53),Z3922⟩⟩,⟨⟨⟨Z188,Z4054,Z188,Z188⟩,Z1404,Z2268,Z3246⟩,⟨(R u107 Z510 107),Z1565,Z2412,Z3564⟩,⟨(R u7 Z704 7),(R u107 (R u100 Z1777 100) 107),Z2647,Z3805⟩,⟨(R u70 Z1097 70),(R u71 Z1997 71),(R (R u56 Z2881 56) u64 64),Z3962⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23),Z4076,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23)⟩,Z1421,Z2329,Z3306⟩,⟨Z562,Z1585,Z2437,Z3611⟩,⟨Z758,(R u100 Z1846 100),(R u100 Z2683 100),Z3859⟩,⟨Z1194,(R u57 Z2070 57),(R u122 (R u121 Z2981 121) 122),(R Z3988 u29 29)⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z4100,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R (R Z1505 u22 22) u29 29),Z2351,Z3352⟩,⟨Z618,Z1623,Z2471,Z3668⟩,⟨Z886,(R u6 Z1912 6),(R u56 Z2765 56),Z3881⟩,⟨(R Z1345 u25 25),(R u122 Z2160 122),(R u122 Z3089 122),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4037,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1386,(R u107 Z2253 107),Z3198⟩,⟨⟨Z469,Z4147,Z469,Z469⟩,Z1533,Z2382,Z3443⟩,⟨(R u70 Z673 70),(R u100 Z1721 100),(R Z2615 u49 49),Z3775⟩,⟨Z983,(R u7 Z1965 7),(R (R Z2853 u117 117) u120 120),Z3934⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4060,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1408,Z2297,(R (R Z3259 u123 123) u125 125)⟩,⟨Z521,Z1570,Z2416,Z3570⟩,⟨(R u71 Z720 71),Z1784,(R u56 Z2652 56),Z3827⟩,⟨(R Z1105 u85 85),(R u71 Z2003 71),(R u57 Z2919 57),Z3974⟩⟩,⟨⟨⟨(R u71 Z308 71),(R Z4082 u29 29),(R u71 Z308 71),(R u71 Z308 71)⟩,(R (R Z1475 u85 85) u89 89),Z2334,(R Z3314 u120 120)⟩,⟨Z569,Z1589,Z2446,Z3616⟩,⟨Z772,(R u100 Z1850 100),(R u100 Z2693 100),Z3863⟩,⟨(R Z1214 u120 120),Z2122,(R u57 Z3001 57),Z3994⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4116,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1510,Z2359,Z3376⟩,⟨(R Z627 u69 69),Z1629,Z2482,Z3707⟩,⟨(R Z896 u81 81),(R u6 Z1921 6),(R (R Z2800 u117 117) u120 120),Z3885⟩,⟨Z1365,(R u107 Z2205 107),(R u122 Z3093 122),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4042,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1390,(R u107 (R u100 Z2257 100) 107),Z3231⟩,⟨⟨Z480,Z4155,Z480,Z480⟩,Z1544,Z2390,Z3470⟩,⟨(R u70 Z679 70),(R u100 Z1731 100),(R (R Z2620 u19 19) u49 49),Z3783⟩,⟨Z995,(R u7 Z1973 7),(R Z2857 u120 120),Z3942⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4064,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1412,Z2311,Z3291⟩,⟨Z552,Z1575,(R u107 Z2421 107),Z3577⟩,⟨(R u71 Z727 71),(R u100 Z1829 100),(R u56 Z2660 56),Z3832⟩,⟨(R u71 Z1153 71),(R u56 Z2019 56),(R u122 (R u121 Z2973 121) 122),Z3980⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z4088 u29 29),(R u71 Z312 71),(R u71 Z312 71)⟩,(R (R (R Z1479 u85 85) u89 89) u125 125),Z2339,Z3328⟩,⟨Z577,(R Z1610 u64 64),(R Z2456 u64 64),Z3632⟩,⟨Z781,(R (R Z1874 u5 5) u33 33),Z2753,Z3873⟩,⟨(R (R Z1292 u25 25) u58 58),Z2130,(R u57 Z3014 57),Z4000⟩⟩,⟨⟨⟨Z421,Z4122,Z421,Z421⟩,Z1514,Z2363,Z3384⟩,⟨(R u6 Z638 6),Z1637,Z2486,Z3713⟩,⟨Z942,(R u70 Z1935 70),Z2806,Z3902⟩,⟨(R Z1373 u123 123),(R (R u107 (R Z2219 u105 105) 107) u123 123),(R u57 (R u53 Z3110 53) 57),Z4021⟩⟩⟩,⟨⟨⟨⟨Z141,Z4048,Z141,Z141⟩,Z1394,(R u100 Z2263 100),(R Z3235 u64 64)⟩,⟨⟨Z503,Z4166,Z503,Z503⟩,Z1561,(R Z2404 u43 43),Z3515⟩,⟨(R u7 Z694 7),(R (R (R (R Z1768 u3 3) u33 33) u36 36) u43 43),(R (R Z2642 u113 113) u123 123),Z3789⟩,⟨Z1001,(R u71 Z1988 71),(R u56 Z2871 56),Z3950⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4070,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1417,(R (R Z2325 u105 105) u125 125),Z3297⟩,⟨Z556,Z1581,(R u107 Z2427 107),Z3603⟩,⟨Z739,(R u100 Z1835 100),(R u100 Z2676 100),Z3839⟩,⟨Z1163,Z2039,(R u122 (R u121 Z2977 121) 122),Z3984⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4094,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1494,Z2343,Z3337⟩,⟨(R (R (R Z601 u5 5) u9 9) u29 29),Z1619,(R Z2461 u64 64),Z3645⟩,⟨Z789,(R (R Z1901 u69 69) u117 117),(R u53 Z2758 53),Z3877⟩,⟨Z1312,(R Z2142 u58 58),(R (R Z3074 u58 58) u64 64),Z4004⟩⟩,⟨⟨⟨Z440,Z4137,Z440,Z440⟩,Z1519,Z2371,Z3390⟩,⟨(R u6 Z651 6),(R u65 Z1673 65),(R (R (R Z2563 u18 18) u49 49) u58 58),Z3746⟩,⟨Z951,(R u70 Z1944 70),(R u56 Z2812 56),Z3910⟩,⟨Z1377,Z2223,(R u57 (R u53 Z3122 53) 57),Z4026⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z4033,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1382,(R u107 Z2250 107),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z460,Z4144,Z460,Z460⟩,Z1529,Z2379,Z3434⟩,⟨(R u70 Z667 70),(R (R (R Z1715 u2 2) u33 33) u36 36),(R u122 Z2581 122),Z3760⟩,⟨Z979,(R u70 Z1951 70),Z2823,Z3924⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4055,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1405,(R u100 Z2269 100),Z3247⟩,⟨(R u107 Z513 107),Z1566,(R u107 Z2413 107),Z3566⟩,⟨(R u7 Z706 7),(R u100 Z1778 100),(R u56 Z2648 56),Z3806⟩,⟨(R u70 Z1099 70),(R u71 Z1999 71),(R (R u56 Z2883 56) u64 64),Z3964⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z4077 u29 29),(R u71 Z301 71),(R u71 Z301 71)⟩,Z1425,Z2330,Z3309⟩,⟨Z563,Z1586,Z2439,Z3613⟩,⟨Z760,(R u100 Z1847 100),(R u100 Z2687 100),Z3860⟩,⟨Z1200,Z2117,(R u122 (R u121 Z2982 121) 122),Z3989⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z4101,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R (R Z1506 u22 22) u29 29),Z2356,Z3372⟩,⟨Z619,Z1624,Z2473,Z3670⟩,⟨(R Z892 u81 81),(R u6 Z1914 6),(R u56 Z2767 56),Z3882⟩,⟨(R (R Z1346 u19 19) u25 25),Z2161,(R u122 Z3090 122),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4039,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1387,(R u107 (R u100 Z2254 100) 107),Z3200⟩,⟨⟨Z472,Z4150,Z472,Z472⟩,Z1534,Z2384,Z3446⟩,⟨(R u70 Z674 70),(R u100 Z1722 100),(R (R Z2616 u19 19) u49 49),Z3776⟩,⟨Z985,(R u7 Z1967 7),(R (R Z2854 u117 117) u120 120),Z3936⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4061,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1409,Z2299,(R (R Z3260 u123 123) u125 125)⟩,⟨Z527,Z1571,Z2418,Z3572⟩,⟨(R u71 Z721 71),(R u107 Z1786 107),(R u56 Z2654 56),Z3828⟩,⟨(R u71 Z1142 71),(R u71 Z2004 71),(R u57 Z2921 57),Z3976⟩⟩,⟨⟨⟨(R u71 Z309 71),(R Z4083 u29 29),(R u71 Z309 71),(R u71 Z309 71)⟩,(R (R (R Z1476 u85 85) u89 89) u125 125),Z2335,(R Z3315 u120 120)⟩,⟨Z574,Z1590,Z2448,Z3617⟩,⟨Z775,(R u100 Z1851 100),(R Z2695 u120 120),Z3864⟩,⟨Z1269,Z2124,(R u57 Z3003 57),Z3997⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4117,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1511,Z2360,Z3378⟩,⟨(R Z628 u69 69),Z1634,Z2483,Z3708⟩,⟨Z929,(R u6 Z1923 6),(R (R Z2801 u117 117) u120 120),Z3886⟩,⟨(R (R Z1370 u89 89) u123 123),(R u107 Z2214 107),(R u122 Z3094 122),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4045,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1391,(R u107 (R u100 Z2258 100) 107),(R Z3232 u64 64)⟩,⟨⟨(R (R (R Z496 u3 3) u9 9) u43 43),Z4156,(R (R (R Z496 u3 3) u9 9) u43 43),(R (R (R Z496 u3 3) u9 9) u43 43)⟩,Z1553,Z2392,Z3472⟩,⟨Z682,(R u100 Z1733 100),Z2627,Z3784⟩,⟨Z998,(R u7 Z1974 7),(R u56 Z2860 56),Z3944⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4066,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1413,Z2317,Z3293⟩,⟨Z553,Z1576,Z2422,Z3579⟩,⟨(R u71 Z729 71),(R u100 Z1831 100),Z2662,Z3833⟩,⟨(R u71 Z1155 71),(R u56 Z2025 56),(R u122 (R u121 Z2974 121) 122),Z3981⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z4089 u29 29),(R u71 Z313 71),(R u71 Z313 71)⟩,(R (R (R Z1480 u85 85) u89 89) u125 125),Z2340,Z3331⟩,⟨Z578,(R Z1612 u64 64),(R Z2458 u64 64),Z3635⟩,⟨Z784,Z1880,(R u56 (R u53 Z2754 53) 56),Z3874⟩,⟨(R (R (R Z1293 u18 18) u25 25) u58 58),Z2132,Z3052,Z4001⟩⟩,⟨⟨⟨Z433,Z4132,Z433,Z433⟩,Z1516,Z2365,Z3385⟩,⟨(R u6 Z647 6),Z1638,Z2487,Z3715⟩,⟨(R Z945 u81 81),(R u70 Z1938 70),(R u56 (R u53 Z2807 53) 56),Z3904⟩,⟨(R (R Z1374 u89 89) u123 123),(R (R u107 (R Z2220 u105 105) 107) u123 123),(R u57 Z3111 57),Z4023⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u36 36),(R Z4049 u29 29),(R (R (R Z163 u2 2) u3 3) u36 36),(R (R (R Z163 u2 2) u3 3) u36 36)⟩,Z1395,(R u100 Z2264 100),(R Z3236 u64 64)⟩,⟨⟨(R u107 Z504 107),Z4167,(R u107 Z504 107),(R u107 Z504 107)⟩,Z1562,(R u107 Z2409 107),Z3546⟩,⟨(R u7 Z695 7),(R u100 Z1773 100),(R (R Z2644 u113 113) u123 123),Z3792⟩,⟨Z1002,(R u71 Z1991 71),(R u56 Z2872 56),(R Z3952 u29 29)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4071,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1418,(R Z2326 u125 125),Z3300⟩,⟨Z558,Z1582,Z2432,Z3606⟩,⟨Z749,(R u100 Z1837 100),Z2677,Z3840⟩,⟨(R u56 Z1181 56),(R u100 Z2042 100),(R u122 (R u121 Z2978 121) 122),Z3985⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4095,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1497,Z2345,Z3339⟩,⟨(R (R (R Z606 u5 5) u9 9) u29 29),Z1620,Z2462,Z3651⟩,⟨Z790,(R (R Z1902 u69 69) u117 117),(R u53 Z2759 53),Z3878⟩,⟨(R Z1316 u89 89),(R Z2143 u58 58),(R (R Z3075 u58 58) u64 64),Z4009⟩⟩,⟨⟨⟨Z448,Z4138,Z448,Z448⟩,Z1520,Z2372,Z3422⟩,⟨(R u6 Z653 6),(R u65 Z1679 65),(R (R Z2564 u18 18) u49 49),Z3756⟩,⟨(R (R Z973 u18 18) u19 19),(R u70 Z1946 70),(R u56 Z2814 56),(R Z3912 u29 29)⟩,⟨Z1378,Z2235,Z3158,Z4029⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477701 ok2477701)
