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
private def s2465757 : Store4 := (node (node (node (node (node (lf 1204357) (lf 139100905971869) (lf 9445746396616225063072) (lf 11275477032)) (node (lf 117108525670547) (lf 1044953874766020804) (lf 1657385143260282928) (lf 16912449590)) (node (lf 10805829787) (lf 51133264076869) (lf 3227927) (lf 10805829787)) (node (lf 169328549208084) (lf 123709890978005) (lf 3457387) (lf 169328549208084))) (node (node (lf 11342651529) (lf 1581121) (lf 196819964199015) (lf 1187960)) (node (lf 18143619768341) (lf 5436448837) (lf 1007707) (lf 12885884992)) (node (lf 106113677893785) (lf 1777815) (lf 3178813) (lf 106113677893785)) (node (lf 35737953558569) (lf 9298167940976811344076) (lf 3506553) (lf 35737953558569))) (node (node (lf 647185) (lf 9445602264933595480224) (lf 1630370142700273738) (lf 10201579544)) (node (lf 7969822190145161576584) (lf 8707854109071898132676) (lf 1153060608667254972) (lf 125359358771296)) (node (lf 1333122668064743432) (lf 1777817) (lf 3162443) (lf 1333122668064743432)) (node (lf 105565532881048) (lf 123710025195679) (lf 10201636888) (lf 105565532881048))) (node (node (lf 663569) (lf 14295867589) (lf 909415) (lf 116560312827956)) (node (lf 10537361557) (lf 8781650092566125297862) (lf 3547567) (lf 10537361557)) (node (lf 1062952877965025444) (lf 120960977551514) (lf 3440993) (lf 1062952877965025444)) (node (lf 1423205656064065564) (lf 12986944728738600452128) (lf 11275395112) (lf 1423205656064065564)))) (node (node (node (lf 1597587) (lf 1564735) (lf 1603340847951945796) (lf 1187894)) (node (lf 117110136316053) (lf 1044953874766020744) (lf 24831279186) (lf 14631256154)) (node (lf 14966579355) (lf 12544200348022960848916) (lf 3457321) (lf 14966579355)) (node (lf 103366442524820) (lf 121510733455565) (lf 3441009) (lf 103366442524820))) (node (node (lf 630813) (lf 11806208974138999439392) (lf 7047274597) (lf 92369177608216)) (node (lf 84122774184073) (lf 7315497029) (lf 1711436586065690684) (lf 123159530176596)) (node (lf 8264866511433774596240) (lf 1630359) (lf 3350935) (lf 8264866511433774596240)) (node (lf 66524279136281) (lf 9298167940976408625308) (lf 3375485) (lf 66524279136281))) (node (node (lf 1695889) (lf 13624713411) (lf 8389501029) (lf 105564391079976)) (node (lf 120409073901723) (lf 6376005711) (lf 1720444884831944766) (lf 15033417824)) (node (lf 128104447385737) (lf 15101272217) (lf 3178833) (lf 128104447385737)) (node (lf 12752224443) (lf 14967070879) (lf 1523845) (lf 12752224443))) (node (node (lf 1712273) (lf 8412670172895966150788) (lf 8523735119) (lf 12080431156)) (node (lf 12684894365) (lf 12396644407632502292496) (lf 3178765) (lf 12684894365)) (node (lf 1071961176731410598) (lf 53332555817037) (lf 3391845) (lf 1071961176731410598)) (node (lf 139101174472891) (lf 123710025212113) (lf 12886007872) (lf 139101174472891)))) (node (node (node (lf 1351813) (lf 69823216672799) (lf 128108474179749) (lf 14228267092)) (node (lf 7822230220957683957892) (lf 120410282221763) (lf 206716306915384) (lf 1523832)) (node (lf 53330676293661) (lf 121510330671253) (lf 3375413) (lf 53330676293661)) (node (lf 170428463513655) (lf 139103053766813) (lf 3391859) (lf 170428463513655))) (node (node (lf 1679505) (lf 141300197744825) (lf 7047274537) (lf 105563317338136)) (node (lf 88520954912905) (lf 14832738507) (lf 141304224653501) (lf 138552693194836)) (node (lf 125906229469349) (lf 53332287332377) (lf 3547567) (lf 125906229469349)) (node (lf 66524816023593) (lf 53332690034719) (lf 3473789) (lf 66524816023593))) (node (node (lf 1433759) (lf 178126521466949) (lf 8389501005) (lf 125355600674856)) (node (lf 1286173) (lf 7449731147) (lf 17249042656) (lf 15301853284)) (node (lf 8560118009301034123400) (lf 104576584825608357357961290) (lf 3359067) (lf 8560118009301034123400)) (node (lf 12752216218) (lf 53332690051153) (lf 15033475168) (lf 12752216218))) (node (node (lf 84672462880915) (lf 1630403) (lf 1958094) (lf 1523766)) (node (lf 14832607389) (lf 15101206733) (lf 3293453) (lf 14832607389)) (node (lf 97318524526761) (lf 68725718605853) (lf 3359079) (lf 97318524526761)) (node (lf 139100906021037) (lf 141302345474265) (lf 15301927012) (lf 139100906021037)))) (node (node (node (lf 1368199) (lf 105565935583406) (lf 1062977070777794724) (lf 15302008932)) (node (lf 10268893331) (lf 1679437) (lf 1024123) (lf 119859653066816)) (node (lf 87046201075363972919820304) (lf 118761551593620) (lf 3359031) (lf 87046201075363972919820304)) (node (lf 35737953558581) (lf 139103322218701) (lf 3408249) (lf 35737953558581))) (node (node (lf 1679517) (lf 141300197728417) (lf 66527500738601) (lf 125354526933016)) (node (lf 6789122479188201341064) (lf 15906513101) (lf 140754468831420) (lf 14630568026)) (node (lf 1026919682631049348) (lf 1777877) (lf 3162439) (lf 1026919682631049348)) (node (lf 106115288703129) (lf 69825364451359) (lf 3441023) (lf 106115288703129))) (node (node (lf 1187857) (lf 15369543875) (lf 138554371768492) (lf 11275321384)) (node (lf 4093878293) (lf 14027448519) (lf 3350935) (lf 16912449656)) (node (lf 15906250925) (lf 122610245001371) (lf 3318163) (lf 15906250925)) (node (lf 68723839311901) (lf 53332555800657) (lf 16912523388) (lf 68723839311901))) (node (node (lf 46732801187861) (lf 15638077637) (lf 7449747505) (lf 15033172022)) (node (lf 4228112411) (lf 48933972369429) (lf 3244303) (lf 4228112411)) (node (lf 797232803100295312) (lf 68725987057693) (lf 3539303) (lf 797232803100295312)) (node (lf 139101174472885) (lf 8302034753247350751392) (lf 1106046) (lf 139101174472885))))) (node (node (node (node (lf 1597573) (lf 7084401006900703232156) (lf 1876069) (lf 12080021521)) (node (lf 117110136283283) (lf 972891882010476680) (lf 1657385142991847472) (lf 1032246)) (node (lf 14966595743) (lf 12544200349672429731908) (lf 3490073) (lf 14966595743)) (node (lf 1387141674337476628) (lf 123709890977997) (lf 3285391) (lf 1387141674337476628))) (node (node (lf 6198790635083801870468) (lf 11806208975238779568176) (lf 196819561537606) (lf 16912621692)) (node (lf 48929945346057) (lf 6241787981) (lf 2072701) (lf 138551351017536)) (node (lf 123708011454621) (lf 1827015) (lf 3195197) (lf 123708011454621)) (node (lf 35737953558553) (lf 8265136760400524181660) (lf 3539321) (lf 35737953558553))) (node (node (lf 148439304486928) (lf 9445602264933327044768) (lf 1941613) (lf 98967321215016)) (node (lf 7969822190145161560200) (lf 1695823) (lf 69826438225983) (lf 15033221216)) (node (lf 10920940896786848227336) (lf 15101272277) (lf 3195211) (lf 10920940896786848227336)) (node (lf 101716906541208) (lf 15101321423) (lf 11275378728) (lf 101716906541208))) (node (node (lf 1187977) (lf 15369609413) (lf 1040495) (lf 119858847760436)) (node (lf 12684861595) (lf 1712209) (lf 3383707) (lf 12684861595)) (node (lf 11879702695) (lf 122060489179290) (lf 3490145) (lf 11879702695)) (node (lf 106115557187765) (lf 12986944728738332016672) (lf 12080701492) (lf 106115557187765)))) (node (node (node (lf 106662426886276) (lf 35738356211743) (lf 195720049893444) (lf 1523857)) (node (lf 117110136348821) (lf 1044953874766004360) (lf 66527500640313) (lf 15033909344)) (node (lf 12819095703) (lf 12544200349672429617172) (lf 3522857) (lf 12819095703)) (node (lf 101167217803412) (lf 139103053766869) (lf 3457393) (lf 101167217803412))) (node (node (lf 147339658625040) (lf 106115691421881) (lf 66527500755045) (lf 98966247473176)) (node (lf 101715094462613) (lf 7315628109) (lf 1711436586065559612) (lf 125358553464916)) (node (lf 8265006124671624773776) (lf 122060287819926) (lf 3375425) (lf 8265006124671624773776)) (node (lf 66524816023605) (lf 1826911) (lf 3391869) (lf 66524816023605))) (node (node (lf 1302663) (lf 111063963566275) (lf 8389501005) (lf 116559507521576)) (node (lf 120409073868947) (lf 7449747535) (lf 14093884496544365527102) (lf 15301656676)) (node (lf 128105521225897) (lf 1794139) (lf 3375445) (lf 128105521225897)) (node (lf 104466222637210) (lf 1008928926708908190) (lf 12885991488) (lf 104466222637210))) (node (node (lf 10134659219) (lf 1630279) (lf 8523735143) (lf 12080578612)) (node (lf 14832378013) (lf 14027448525) (lf 3195149) (lf 14832378013)) (node (lf 1450033) (lf 68725987057755) (lf 3424613) (lf 1450033)) (node (lf 103916399665325) (lf 141302345490653) (lf 14228185172) (lf 103916399665325)))) (node (node (node (lf 1613957) (lf 1432213955031851038) (lf 130307497435301) (lf 14630920282)) (node (lf 1237015) (lf 120410416439491) (lf 1693419987324829752) (lf 16912957564)) (node (lf 53330676293657) (lf 120960776315076) (lf 3391797) (lf 53330676293657)) (node (lf 1396149973103861782) (lf 123709890928845) (lf 3424627) (lf 1396149973103861782))) (node (node (lf 1417349) (lf 141300197744817) (lf 66527500754985) (lf 116558433779736)) (node (lf 101715631349909) (lf 15906480331) (lf 141304224522429) (lf 14228111444)) (node (lf 125906229502117) (lf 66526426865689) (lf 3178821) (lf 125906229502117)) (node (lf 66524816023577) (lf 69825498701903) (lf 3359103) (lf 66524816023577))) (node (node (lf 1695903) (lf 178127595208773) (lf 139104127590605) (lf 11275124776)) (node (lf 4093878299) (lf 6375989319) (lf 17249042624) (lf 983142)) (node (lf 8560118009301034107016) (lf 104576584825608357357961242) (lf 3391835) (lf 8560118009301034107016)) (node (lf 1548349) (lf 53332690051105) (lf 15301910628) (lf 1548349))) (node (node (lf 1220629) (lf 1695943) (lf 1958062) (lf 12885426230)) (node (lf 8117414157133615939732) (lf 1008921229322190992) (lf 3326221) (lf 8117414157133615939732)) (node (lf 106114751783085) (lf 68725987057749) (lf 3408231) (lf 106114751783085)) (node (lf 139100906021021) (lf 141302345474257) (lf 1106022) (lf 139100906021021)))) (node (node (node (lf 1630343) (lf 105565935583390) (lf 127558718357668) (lf 835601)) (node (lf 10671562903) (lf 5167996997) (lf 8389615707) (lf 123158187999296)) (node (lf 106113677910169) (lf 120960574849172) (lf 3408183) (lf 106113677910169)) (node (lf 31339772813353) (lf 139103322218653) (lf 3424633) (lf 31339772813353))) (node (node (lf 1679533) (lf 7121298999747529801888) (lf 8121032745) (lf 10201382936)) (node (lf 7969714099905612644488) (lf 14832738501) (lf 140754468700348) (lf 14630715482)) (node (lf 11678310534) (lf 14564368537) (lf 3211591) (lf 11678310534)) (node (lf 101716973658265) (lf 12913153249393756454942) (lf 3473791) (lf 101716973658265))) (node (node (lf 139273) (lf 117111747289283) (lf 130307430383788) (lf 12080037940)) (node (lf 6241361941) (lf 14966989007) (lf 3416479) (lf 1032312)) (node (lf 12684992677) (lf 122060556427466) (lf 3342687) (lf 12684992677)) (node (lf 68723570810909) (lf 53332555800609) (lf 1089662) (lf 68723570810909))) (node (node (lf 86321931657363) (lf 15638143173) (lf 7315726417) (lf 15301640246)) (node (lf 4228112407) (lf 51132995625029) (lf 3260687) (lf 4228112407)) (node (lf 1482805) (lf 68725718556749) (lf 3359083) (lf 1482805)) (node (lf 139101174472877) (lf 9445746397716005191840) (lf 10200743953) (lf 139101174472877))))) (node (node (node (node (lf 1204359) (lf 9298023808194401632412) (lf 1603340847951945796) (lf 12080783412)) (node (lf 99516339658901) (lf 1044949476048404616) (lf 1657384043480219696) (lf 12886425664)) (node (lf 10671579287) (lf 12544200349672429731860) (lf 3211553) (lf 10671579287)) (node (lf 103915996881045) (lf 139103322218715) (lf 3375473) (lf 103915996881045))) (node (node (lf 237585) (lf 11806208975238779568160) (lf 196819964190790) (lf 1032209)) (node (lf 84628054252200188107194376) (lf 7315529805) (lf 68726792364093) (lf 12885934144)) (node (lf 123708011454617) (lf 14966907031) (lf 3277117) (lf 123708011454617)) (node (lf 66524816023607) (lf 9298167940976811344028) (lf 3187075) (lf 66524816023607))) (node (node (lf 1302673) (lf 9445602263833815416992) (lf 893029) (lf 11274731560)) (node (lf 1269787) (lf 5436465227) (lf 1720444884832075870) (lf 15033368672)) (node (lf 128104447402149) (lf 123709622493337) (lf 3293515) (lf 128104447402149)) (node (lf 105565532782744) (lf 15101321375) (lf 12080685108) (lf 105565532782744))) (node (node (lf 1319057) (lf 15369674949) (lf 8523735143) (lf 123157382692916)) (node (lf 14832345243) (lf 6510223439) (lf 3211529) (lf 14832345243)) (node (lf 12819243183) (lf 1810525) (lf 3514795) (lf 12819243183)) (node (lf 106115557187757) (lf 12986944727638820388896) (lf 1105974) (lf 106115557187757)))) (node (node (node (lf 1122437) (lf 69823350956087) (lf 130307766132933) (lf 12885426193)) (node (lf 6641530511650192507012) (lf 1663051) (lf 206716307046488) (lf 15302344804)) (node (lf 14966841503) (lf 121510599237829) (lf 3211569) (lf 14966841503)) (node (lf 103366241058964) (lf 121510733455517) (lf 3482023) (lf 103366241058964))) (node (node (lf 1286289) (lf 141300197744829) (lf 57731273498665) (lf 10200989720)) (node (lf 88520954929289) (lf 14027432139) (lf 1711436585126035516) (lf 14227914836)) (node (lf 99517413531813) (lf 1777753) (lf 3440961) (lf 99517413531813)) (node (lf 66524279119913) (lf 53332690034767) (lf 3416479) (lf 66524279119913))) (node (node (lf 1433735) (lf 1613893) (lf 8389501029) (lf 119858042454056)) (node (lf 837756402579759250) (lf 5302214727) (lf 1720444884026638398) (lf 15301804132)) (node (lf 6789194545579406164104) (lf 52233044189267) (lf 3391829) (lf 6789194545579406164104)) (node (lf 104466222637210) (lf 1843297) (lf 14228168788) (lf 104466222637210))) (node (node (lf 10403094675) (lf 21878128711) (lf 8523735119) (lf 138550545711156)) (node (lf 12684861589) (lf 123709085573325) (lf 3244301) (lf 12684861589)) (node (lf 4362477609) (lf 68725718605909) (lf 3457381) (lf 4362477609)) (node (lf 103916399665309) (lf 141302345490649) (lf 14630838362) (lf 103916399665309)))) (node (node (node (lf 1122439) (lf 106115691405487) (lf 129757943210180) (lf 15033573472)) (node (lf 30238650343447) (lf 113263389532354) (lf 1693419987324829752) (lf 1523838)) (node (lf 87045020344130017658339344) (lf 990910679573102740) (lf 3424565) (lf 87045020344130017658339344)) (node (lf 170428060852246) (lf 139103322218709) (lf 3252619) (lf 170428060852246))) (node (node (lf 1679493) (lf 141300197744801) (lf 8121032805) (lf 119856968712216)) (node (lf 101715094446217) (lf 14027432133) (lf 139104127525053) (lf 123159932829786)) (node (lf 810742502202318980) (lf 66526963769369) (lf 3195205) (lf 810742502202318980)) (node (lf 66524279021593) (lf 69825498701855) (lf 3383707) (lf 66524279021593))) (node (node (lf 1695919) (lf 13758931139) (lf 139104127590573) (lf 11275272232)) (node (lf 4093911069) (lf 7449862223) (lf 17248813248) (lf 16912449638)) (node (lf 11879686309) (lf 122610379350171) (lf 3440987) (lf 11879686309)) (node (lf 35738221977629) (lf 53332690018385) (lf 1089638) (lf 35738221977629))) (node (node (lf 46731190542357) (lf 15637995717) (lf 7449976937) (lf 14227767350)) (node (lf 4228128799) (lf 6107603027) (lf 3162383) (lf 4228128799)) (node (lf 106114751783081) (lf 53332555767837) (lf 3424615) (lf 106114751783081)) (node (lf 106115557138605) (lf 123709890896033) (lf 1106040) (lf 106115557138605)))) (node (node (node (lf 145137145610249) (lf 105565935485086) (lf 129757741613220) (lf 1187942)) (node (lf 711652314142883974) (lf 6241755211) (lf 1040507) (lf 125357211287616)) (node (lf 123705863954585) (lf 1827033) (lf 3424567) (lf 123705863954585)) (node (lf 31339772813337) (lf 139103053717709) (lf 3449251) (lf 31339772813337))) (node (node (lf 918828892453732484) (lf 9445602264933595545776) (lf 15638241449) (lf 10201530392)) (node (lf 7969822190145161576596) (lf 15906480325) (lf 1153060608667254972) (lf 138553095848026)) (node (lf 1384489) (lf 1843417) (lf 3227975) (lf 1384489)) (node (lf 106115288604825) (lf 15101321435) (lf 3539327) (lf 106115288604825))) (node (node (lf 270353) (lf 125907840311491) (lf 138554371571884) (lf 12483723316)) (node (lf 6241624093) (lf 14966972619) (lf 3449251) (lf 16912466044)) (node (lf 15906218149) (lf 999920078253801626) (lf 3375457) (lf 15906218149)) (node (lf 1423172670715232284) (lf 12986944728738600517712) (lf 1187975) (lf 1423172670715232284))) (node (node (lf 99516071190675) (lf 15637979273) (lf 1657385143260479568) (lf 835638)) (node (lf 6375596055) (lf 51132995624981) (lf 3293455) (lf 6375596055)) (node (lf 169328817668149) (lf 68725718556701) (lf 3391851) (lf 169328817668149)) (node (lf 139101174472861) (lf 9445746397716005126304) (lf 10201735192) (lf 139101174472861))))) (node (node (node (node (lf 1597575) (lf 9298010295745849426076) (lf 195720318353509) (lf 442385)) (node (lf 117108525703317) (lf 1044953874094915720) (lf 1007699) (lf 14228602964)) (node (lf 12819095707) (lf 12544182333624451366932) (lf 3277089) (lf 12819095707)) (node (lf 103366442524836) (lf 123709890977949) (lf 3408241) (lf 103366442524836))) (node (node (lf 630801) (lf 11806208975238511067168) (lf 1908841) (lf 1187966)) (node (lf 88520954929301) (lf 6241755205) (lf 1711436586065690716) (lf 119860995244116)) (node (lf 7084274890716363292816) (lf 1826967) (lf 3211583) (lf 7084274890716363292816)) (node (lf 66524279136297) (lf 9298154428528259072156) (lf 3219847) (lf 66524279136297))) (node (node (lf 1433745) (lf 13356277955) (lf 1024109) (lf 12483625000)) (node (lf 120409073885339) (lf 5436465223) (lf 1720444884832075838) (lf 138553498501216)) (node (lf 128104984289445) (lf 14564368537) (lf 3342667) (lf 128104984289445)) (node (lf 105016045559963) (lf 14967070927) (lf 1089590) (lf 105016045559963))) (node (node (lf 1450129) (lf 125908377247941) (lf 7449927759) (lf 125356405981236)) (node (lf 10805813397) (lf 6510223437) (lf 3227913) (lf 10805813397)) (node (lf 12819226791) (lf 53332555817045) (lf 3375461) (lf 12819226791)) (node (lf 106115557187741) (lf 123710025212121) (lf 1523847) (lf 106115557187741)))) (node (node (node (lf 1220741) (lf 69823350956063) (lf 130307766132901) (lf 12886089792)) (node (lf 7822122132367603810436) (lf 1486237360290627659) (lf 206716307046456) (lf 1523814)) (node (lf 1318945) (lf 119311307415701) (lf 3309873) (lf 1318945)) (node (lf 846777897163456660) (lf 139103053766861) (lf 3359091) (lf 846777897163456660))) (node (node (lf 1417361) (lf 106115691389089) (lf 8121032807) (lf 12483493912)) (node (lf 119307817394327) (lf 13758980293) (lf 141304224653533) (lf 14228062292)) (node (lf 125905692598437) (lf 66526963769429) (lf 3522881) (lf 125905692598437)) (node (lf 66524279119897) (lf 69825498701915) (lf 3441021) (lf 66524279119897))) (node (node (lf 1695879) (lf 55531042086981) (lf 7315693645) (lf 123156577386536)) (node (lf 981871590655615122) (lf 6375989323) (lf 141304224555201) (lf 138553766936676)) (node (lf 8560118005452542083208) (lf 52233044189259) (lf 3424597) (lf 8560118005452542083208)) (node (lf 12617998490) (lf 53332690051161) (lf 14630821978) (lf 12617998490))) (node (node (lf 10403111059) (lf 13893165251) (lf 69826438291535) (lf 12080627764)) (node (lf 14832345237) (lf 15101206735) (lf 3260685) (lf 14832345237)) (node (lf 1369129474381381648) (lf 68725718605901) (lf 3539301) (lf 1369129474381381648)) (node (lf 139100906021045) (lf 141302345490641) (lf 15033491552) (lf 139100906021045)))) (node (node (node (lf 1237127) (lf 106115691405471) (lf 129757943210148) (lf 15301640209)) (node (lf 152834129723415) (lf 119860593524939) (lf 8523849851) (lf 116561118134336)) (node (lf 87046200935750735069642768) (lf 120960776315028) (lf 3522869) (lf 87046200935750735069642768)) (node (lf 1515577) (lf 123709890928797) (lf 3375481) (lf 1515577))) (node (node (lf 1417373) (lf 106115557105825) (lf 7047258153) (lf 123155503644696)) (node (lf 119309428007061) (lf 14832771277) (lf 140754468831452) (lf 125358956118106)) (node (lf 1026915284316102788) (lf 15101272277) (lf 3227973) (lf 1026915284316102788)) (node (lf 106115288703145) (lf 69825364451407) (lf 3408255) (lf 106115288703145))) (node (node (lf 927837191354318982) (lf 14295802051) (lf 138554371768524) (lf 138549740404776)) (node (lf 6241394717) (lf 14027448523) (lf 3219847) (lf 1032294)) (node (lf 12685025453) (lf 121510733373595) (lf 3277149) (lf 12685025453)) (node (lf 68723839311925) (lf 53332689952801) (lf 1089656) (lf 68723839311925))) (node (node (lf 46732801155093) (lf 15638077639) (lf 7449976913) (lf 14630469686)) (node (lf 6375612447) (lf 1744981) (lf 3211535) (lf 6375612447)) (node (lf 106114751766697) (lf 68725987057741) (lf 3457383) (lf 106114751766697)) (node (lf 106115557138589) (lf 9445746397716005191888) (lf 16912539772) (lf 106115557138589)))) (node (node (node (lf 145138219352073) (lf 105015844126878) (lf 1612349146718330950) (lf 983057)) (node (lf 1253401) (lf 7315497035) (lf 8523833435) (lf 12885737536)) (node (lf 123708011454623) (lf 1777863) (lf 3522871) (lf 123708011454623)) (node (lf 66524279136309) (lf 139103053717661) (lf 3473785) (lf 66524279136309))) (node (node (lf 253969) (lf 9445602264933595545760) (lf 15638233256) (lf 138548666662936)) (node (lf 7969822186296669536392) (lf 15906611405) (lf 139104060407996) (lf 14630764634)) (node (lf 1333122668064800809) (lf 15101272217) (lf 3342663) (lf 1333122668064800809)) (node (lf 105565532881064) (lf 123710025195727) (lf 1187973) (lf 105565532881064))) (node (node (lf 401425) (lf 125908377182403) (lf 1135037413527748780) (lf 105565196386356)) (node (lf 10805813403) (lf 14966972615) (lf 3482023) (lf 10805813403)) (node (lf 15906349229) (lf 122060556427418) (lf 3408225) (lf 15906349229)) (node (lf 1423205656265465884) (lf 12986944728738600517664) (lf 10201653272) (lf 1423205656265465884))) (node (node (lf 117108257235091) (lf 15638143185) (lf 1657385143260479536) (lf 983094)) (node (lf 6375858207) (lf 46734814781461) (lf 3326223) (lf 6375858207)) (node (lf 1387141674337476628) (lf 105180088500219139439820828) (lf 3441003) (lf 1387141674337476628)) (node (lf 139100905971885) (lf 9445746397715736690848) (lf 11274616849) (lf 139100905971885))))))
set_option maxRecDepth 524288 in
private def p2465757 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x133c308860f05ea20cc4188835087a187430084650362131c41bc73d091d20d6419806900ca018c145824d0c3a119441383330bfa131c2dc859d0a9e166c18486f900e6065c0614833885e1872416c6270e4a184c01680310c2a0e8c4148427105a1872418c20d0c1120be392861307ce01a4032802d00620ffc1d18829084e1874034806507fe1854313882d88ca01a4031849f075e13142dc859d0aea09943b4c769050520ae2c6858a9053099403480630515209e24687850605208630081bb0c091c9619e882089f313e402145918b5a164439246fd8dfa1232412c7390919208e0d48608904300b40188339074515960f781ce8ac715942b144db89b616ac3d4481f86ca1ea624c87a88f7f002406587be903b024c0c9481b888e11fa26ec4dd0a2a05f2271c4e30a32065240cc5fd011206e4061481789b616ac40ac499094d204e24c84aa902315cc407c4db0b221222406c4650989202e37b844d0df9202639885a887cf0f9c1d58365101116ce2d985858b6a1612404c6270c46201e24b84470fd7129c3f585a8900b099430c480380ca018c0cb819f035218142fe833b0112030a3bfc77f095520063bf84c48fff1d342af43e787ce0124022838b072a0f2a3fec461083d1fee23084828ff3020c0c647f7834a18223fac70b091d1dae19a876a8fe71e7424747f1849a0a0a3f2c32f09190f9e1f387e50c291fbe24687ed8b2e1fae27185b30fd312743e447e58c4e18441d5849d0fc91f9e22184048fcb187423284c50b66138c2cb86210fc70cbc37943e787ce18823a5c48908421d2c2c847e183221f7e2dc851d8b3a1472265c4cb0fbb10843ebc5b90e6716742ba43e78c4e0ef4309849f0c220bd438483650c22189c1de861305ea127c399860507ce1f5c3078609033e1f742fe848f00d2018c2138289064a18743c584330c011f761998077060a1f662c7854a8f9f1f3c18247d7877a184c24f861105ea0f9c1d5836503561f6427185b30f911cce1de86130c220fac1f387d706ca189c24f82f50c121ccc1d5806700ca1f6427185b30efa1324307820903f209023ecc5970fba1f62399c06700ca065c0d287330c1d1f762cb854b00d20194031848f084e0a241458325049a02ec03983088fb70ccc0d984908fb3124419985fc8faf00c401683a9077a0e9a3eac0c10bf91dae0d9811309220f7c3b5859a8fa7074c25547d184d60a0a3e7c54d09b6166424847cd82da11fa3e5c1d302f91f2623184c48f8f1dcc20347c58f0e101a3e1c79d09291f061c284ba8f7f0a541b1452f80ce018c213843902a61802270c4e10a5d1bee37d856a8f7b10ac24647bb87560d6a3dcc499089212a23dbc445086a101227bc4f700851ed624e846b0f051ece23584208ad3166426d85690f63111420344e989d200aa3d7c07703011eb60cf86088f5712643d247a9888e129a3d3c4dd0a2a05fa3d2c4470dfb1bf42cd47a380ee0c123d0c1af09211e7e10481c88f3b16643cdc4db0ad2101a3ccc449080d1e5e19e83a88e13165c2c7c4e30b1e12222bdc1d709550b1622484050ace15a42b584e309b613742bd85870b5e1ca423e84a7053a0b1438445418b4a15023cac249055e09a23a4c1fd0e911e463c887938732114c25b47918ea612dc25c839b0e91117e15f803d0736117a3c7c2bb04d11e363c6845308aa1c5401e81fd09751e3625b84b903f61c561c887148f1706f409280c08f1307e40c447878e4212323c2c7430b311e0e10684c68f03129c3bfc73b0b511df610684c88ef705b40a145238b4e148a165c2c90595156e0f1818689ff156c26cc04309b213fa3bcc46f09891dde06581d08eeb07e425d450b89c2142a3b9c73b0acd060e0c184ab0df614523b8c465083d1dbe262873b0ab91db60b380568ed713742b0476984d6107a3b3c3b307c60b2e16584c48a2716b428947658b5a15a2281c5650a051d8e23284c68ec311ac212475f89ba166a3aec4c905aa131a3adc46909891d660c2841c8eaf1c7421145098e3a108226fc4df0a111d5612d83128ea7115401e475189561d3e2cc874d8b5a16aa3a5c4db0ae51cd639a85088a2f138428b474983f600f23a3c5990e8b16b428981808e8716b42a6474188ca125439fc4c70e7b165c39dc5b50b651ce620f87310b2d1cde2cd859d0b111cd62c6859e8a7b165429e471f8e3e144a399c1f904891cc62da85708e5f0aec01e472d83ea00f2392c4a105ea1222295c2b10e4914462d985b909c61374288852b0a3a05fc11280a103251cae2a085a50a651ca622484408e4f12743644725856612da391c42f08411c862b4871f8b5a166238ec58d0aed1c6e03981808e33032c1af47178b3e10142b6c4df0ad91c561c7803c89ef13dc26bc02b09ae13aa389c46108411c462cc84db0a2605f2387c1910b2e1c362da85188e17165c271857108411c2614782e90a8216942a44707886a101a382c1e303951c0e226870183ae12a2137c26f0526092a37fc4f700851bf625386fb89ba16ba37cc42f091d1bde21a848e8deb022418c46f3885e1232378c13108351bbe21786688dcb1b9437146e7835619ca372c6e50dce04c4376c6730dd706c432246e9885e1ab2373c6e5034e069409886488dcb065c0c386e38dc219cc0d5865a8dc3067c0d2865e8dbf1b7c36684290da51b7e21a842f0d95) (ReplayFast.packedGroup 6 0x178e21b843b0d99178636083350c71177e18c80ef0625176601c80cc8b9f133c3c845cd885e1d022e0c4290ee1002e2e6800a8b6b172c2ef45ad8b8e16d22d3c5d90b5916762e885a68b2b175c2ce45938bb616522c1c5c50b2515662e085828aa7174c2ac45518b86154a294c5c90aa1015e2e78528802b003400a4023801a008a00ec05b0039007e02d801e800f001c02b4005800a015a005c5eb0015177e2f4800a8b6b179400545ad8bee002a2d3c5ef001516762fa800a8b2b17e400545938bc6002a2c1c5df001515662f8800a8aa7178400545518bce002a294c5ed00150136026800a8097012c005401b8036002a00ac0150015013e027800a802f005c005402b8a5200aa021c559008515162ac854489e7160c27944ef8b0613ba280c5950a01139e2ca84e68a87169c2a144898b3a122227ec5ad0aa513ee2da85508913164c244404389fa010a279c4fb008500ae279802a89df13bc0154511833a144208ac05d0229046602e8118822f017408b416f80be05ba174c06105d1223624b87008f2f125c263472989321ca23c7c1b70f2d0bce009878e82f301a4179408d801e0232047c00f011d024600780908277019c0bc412780ca049a011c015004504a60328128813b005c04e412b80ca04aa00cc019027509a600982688273004409c4137802204da09ac0110269219e032886690df003c437484d855e21323cac0130f2921ce01080c08aeb118c44644bd8d5e1ab443986ab097a1acc23286af0412127426385b90b3a15d2448c46304121eaa439c4bd0d6619d41048872911f118c3efc1910fbe1eaa439c8730d5a1ba4232848f0b37166c2ce888d8b721eaa2bac42b0ae915a62b4848c8b1b10a43d945818b1a16022d5c5ab0921222e3af84909113008406144bd897a221e37486ae910b15041474873832e067c43945158b3a14522bec5ad0af916ae2d585988e231c44247488386f222060ed84aa90ff084443ec3b5099115d62ba87b289e300ac2ac84f090f703bc1fc4879893221de22384a890eb0dac35348738f2e198241fc83f0b1112f625e86ac90e3125c25444bd90e212f40cb87f50d5d21c623186b28a6f09b420f450d8b2a14da275c02b09d6169c286816e8a6b169c29a486f80da0384048486d804202e2435c1d3039116ce2d9847e9097126c1b584a689db13b401547ef83a616ae2d685ab0951169622687c4897b12f4356458587561fba25ec675097a1e5c33086af0d66067c2c545338886106225ec4bd0b49138e1d7884a897b1aac27183410042030408d8585097a1ac435785330d6516161a08021018208e40e444e38cea024c2c287970cc21abc0cf848f09c6165a3cbc1310ab512f601083410bd618442e681e9047a08fc0ba81770242015c01e827305d60a0c12a878f057a12f2299c675092e11343ce85330dee1aa40cf81250cc2078c11f45a58d5e1acc33a86330352162e24785778b3e16342bb87b28b0b1aac2c587970d6114ce23285330f3a131424683d50b09162e359856b889a14e643187b28a6711942dc85bb0ad616742c685330aea162c2d2877108fa14e4163826c90d309ac432456b88ca16e42dd859d0b1a15ac2c5840508fa0a8412848678202037c094486585c60a0a431c79b0ae516163d9847d0ae316142b8486188fe12a422cc74d0b0d115e22b803b08b1217e24c84a890bb169429c485b9012108242cc7c70fd1215e01c803708b5086e1ad815f01c614ac01e42198436014410c45618b5e15841bc84ab01aa0f7a42ac39f073a00f2429c399073600f2101c0390076080a428c44708f91db600c876c909f003c00983188be717cc2ea800a909b092414a453b89ae14ea27ac5a509ea010a41ec4991079210624b84a6890b05b424248318b521ea22a7c59d0a9d20762ce856a858b0b14310454d89b616da216c42d081514c6104881c8a3f14c428f42c5858a0ce439286110a9a0e1430a861d0c4e1f8c416c59f0b1a15dc2328722900710d43d847d588c61eae24e84c68f2f07a40e445dd826205322dfc5bf0bba002a2a6c2c5005a00c43cb42c58c3a0b1430445198412064a162c7ab0a32188c4198725069601a403180590652189c24b84650a9a123c40181a70c2218043f282830512093421e82c50c311eae28c862310660194031854d091e065c0d487d48a9b0d943d5451990661c941f383850716185430887e50b3e16342bb86270a320cac13587710c391466049862706ca1c941c286150716184419788330fca166c2ce85970b6a14642dc85990b5a1534304861d08ca0654033806500c6065c0d281a9033e183c2fe860503f2030c11d807304120c1424384c68e4b0f9c0348065005a00c43098725105a186442083a3074e0ffc26786270c42183c21a849f1062118c26385b90b3a166c3fb848e9083184c42083950c2a188442686268eaf10d437c87570b3d213624f83af0c3a119426285b90b3a166c41a86f89097127c24688498e7a131241bc8370991211e235861c908b0ebc3f448418c4221044168619108710ac30e48418c26188c24d882d0c320d9422684a70b5e20fe2ce856b080d20f622484a690771d3c247482d8e4a20b40168031074e188c1b28621105e20d43d5848e9073166c2ce85b90f6920d64018608905f109c414482d905e1884392861306ca189c24f882d072a)) (q (ReplayFast.packedGroup 6 0x448b472d80021cb2432c0011231218600088fe8ea700043a9421b8002086a42ac001115d0136000804c8097000402540178002005a027c001009d006e000801a90a7000442a484f8002214a22fc00108bd1e36000878c8b9f00042e7474980021d2238ac0010e2900f6000803c9073239c2cf429585660a523edc34701751d8e112888b0a591d1607180cc812b14a400087db0e8a164c2ca84cf0b3a07e42df855b031202542dc875f107212fc0e780e10ea61d8a41cc001009603bc41c80cf039d20e600085bf0e2a0e2c099800b126e154a3edc74503f208c40e485288ec71d8c2a9474583f216543ba874509711c460cf87108bbb06dc2ee4785859224223b1c4630886100c22b8763093a118c26385ad041a14a42da81e900691d8e0008435003600542dc85bb103a1d7c4158405091a11f4126832d10c91d1600084b5057e110c2df87450ea600f42a9815d086a061c0cb87f28e8b12d407281cf0a5112b60eb84ac860f1e14183470185fe1d120efc2a903bd179e2db87628baf0bd440745d38eca102a2e5c4d1047d172613982848b8f0ef41ad45c5841e13da2e1c0f501ee1322299c4990e01047e0b681d710c103f6001848e80231234001c0030b3d003608f83f880071c7438940018b8e000c0008595001a0cb400884910b2e1c342e48190801f07bc0c6400d801a172c2e38533001e00462e985c5032e179a007c9230a3e168c2eb800f0022174c2e2818b001a172c0018001091e03f42e181bb0ab21f6c427800a8e1f0db424d84aa8bb70bd41b683048bab0b4c20f45d3801a172c2e385db0002000c0cc85950be624bc41c848e8ba31c3c24745c9801a172c2e38533841a176a006c5d70b92003c008800d0b8a078c0c6400d8006000400685510876171c2ed80030002067c247859f0e3a2492236c46d09e903f621985d4812b118c01ac79f0f5500ce108819301fa1322006c5c70bb624cc00680328027084404a8192801b000c0008035067a003421e891e801b067c009800d00060004008828b05c617cc41f8465085e174c2998914806b0d94009800f000600042e8837300160ce418a40339266176c2e38497033e202c2e984a30066004c01a8011087a117420c480990121eca17fc2ff101d24ce00180011266169a292c38b063502962cc85130f5d007e00f80a483bf077c27785249267171c0cf893f1266123a49fc5c7033e165c38685c903d2171c3cf8190927b0dec253493b831608ac0c649398e9e22b249bc4350fc924d6277852503b924ce21785d492630dcc3d4492f80260044213842b0836174a496c1a70e162362495c45d083924a60f181c891eb06bc47a4927899e12ea2b7c20d0321145e21587f485f310e40d684070ace15bc2b6858f0a2e167c0c082f9092524963d985f2924706442e3492188721fca09fc4df027d15c60b685710841247e2e9883f0be5231e14388c7051524762c785a885bb0b741b0491b866e0c5a48cc1ff040200f2397c4b9096e07fc100872e922f07c40f98855007a0af425b47a385ea0d9c3d1491588fa1cdc24749118262105a093c7650b0d040e081812684a30a6c12848e38c2a00142ce483f889a10a4232883f10c6107a41fc429089a20fc24b84651222131416984c701fe10a447184d90a7e244e169826c922310a422687c6921f135c48545718ae211fa486c1b90ab50276082809c92170b4c484c0ff0dfd1cb63a0872c920f10f4482c021050d240e20784110581240613088d291ff001c00b48fd876e1de247dc24d062523e61db84c491ef0bd41a948f5866601dc3d0871f8e3e05fa479c4350ca123c62d484fb06a113fe1c08316886f10dc3d843bb89fe0eea477c39b097523b62a482e891d71edc474c7730fd1239e415847c91c7018402f84828ea7114c3a943e791c6019403483e7080123961ca831691c7019403483fe91c30e141de83fa91bf16dc3f448dd888a101246dc33d072a22d246cc43b091d235e13284148fff1ffc1f048d584ca234e19c831291a30cec18b48cf87160c5a466c38b1169232e228847c9193099418c479180c21e42463c2d902f12316135824a89e70d6c0848360822b0454279850687c70f8c15183de91870384036808c91830aac26b48bf868e22d243ac605000a001c2c1455786e621d21bfc37f09de155a45ec3350f4122e626b88b90dfd22ee23586d291730ecc1ee82cb06ee197c1f148b784ca106245ac265062522ce12f8312902320442c643dd87660f72458c4650cd122be25d84b908aa1c520a1c01d0281016e02d805f0285225e0c98897012d0f7616583dc915b0cbc248444f889e0b9c23e48ab8a2a1d7c0bf849100e60cb418b421b897612dc10d835e91530b7442648a788ca1b0a452c16b09050bfe17f840a914709ac2e047a386621e8a168c2d109ed228630d84f6913f2124247489d82da088a44dc36706092266235880f0b6e1312309c613000e001402b48978a0213e232fc11509de141a0d8c65f036206ac321465f8c9206b432f4895912a069c0d6865a912b190c0cf864491270b6c16f82888f230b9c17284f68e83022c0fb81888bf317e432281b50c5917e60d481a70c5117be2f784490da117de36b85f588c211022f8c109019917be20286d08bdb112420245eb8d0a1df433845e988461b5a2f3c011001e062a2f2c4970d29) (q (ReplayFast.packedGroup 6 0x77c30c80750c2a17f419a802f105e12342cc874d00621e64189403183be2012017c0750c2a17f419a81df0c320164098802f061e062c0c6819703a625b42d5402f83be186402c8131094600bc018892a906701640ef8619094600bc01680310012097c162831306360cec04681311255206603a86150f3216bc3af88bc8f330d94211c8410c4d016630080590c3a10cc31040598c02188430e8609034e123c2cf871d084601d430a8609034e123c2cb873b0b321d3402c8627092e210443f837706f2135c3cc84c512161e5a3ccc05908de1bfa2b6c56d0b6220f23adc1ef097d1c9603a8615065a0cbc16289410c2114be0e9871083bf077c31342d188521e620efc621108601d430a852f0b2e1cec30582d10c46125c0ef82ff87661d6a0efc1df0bfa0b443108049008e0114392887500ea185419a81af0a5e16643a68623092e220c2cb870d00b203e41bb84d70c12004c37f42d185a2183c201802f00620b140f4845b097d077e168860f03be18040de88350c11077e0248047008a1c9443a862105fe0b4424b87ad10662064308852f0b32144c02c892102fa06042e9807903bd0bfe0248047008a1c9443a88190c2214bc2cc85130eca1884304819f05fe060241ac6210092011c022872510ea067c168860f0a5e165c38685990a2620d240cc33b103120d6033806500c61c440c081d300e608ec29880b8903314bc2cc85130092011c022872510ea18841628818906714bc2cc85130092011c022872510ea188403a8615065a0cbc1628611103320d40c08073062d14be0248047008a1c9443a862100ea185445e85fd0a5e1f9424788350c2114be392862105a2183c201802f087218040de81390a5d1fde1a380c28e4b188421a87250c4611243fb861105a2183c31087c500ea18540328063065a0cd440c47f78c4201d430a832f0e4a188c1b98621092e03e23f8c32f0ad11cbe0dc89088e4b0b4430781f9058a12fc201872e88131d94204454b8efe131a27dc373108111d615582a507c90f9e272801c864b1f7426642d18c12118c1688620860716e4399858c85a3083403a86150442069437b843509aa165c2d1873b09c21e5c2668623058a12dc25d844303a624541eb822480eb188403a8611106a01d4308834305a222d430c830304d61d5c30e430380ea18441a182d100d222d430c83e70c46018c1418289049a109c24785990eca17b2168c0750c220e04392407585a201d40348065008e011402482f5058a184c19f896885a301d419f832506061fdc307862700ea0f9c311806900ca018c02380450092188416283f912d618241d5861306da11d41828073018606f4168843b0c0111d624b854b0e86153c39d85990b5e1314246847510810c9618187f70c1e0f9c3118627092e01d40348065008e0114024832d0c420b141fc896b0756184c419860906da0bd416883250a961cec42384c485a3125c02c8047008a01240cb81b9091e21d42cc85970e9a13f439d870d006612ac1a884c503b60b42192c06900ca018c06180c100e60c943f8830886070f9c3118627092e01a4032837b12de129c2d785a90a9e1cec27d8303065a0b141fc83ab0fd10c0e1f3862306f6189c24b807500d20194023804500920b1419f83f907560ef430982f506a20a6c181496f87ce112c31147f780ea0cfc3fb494f83b220861be84aa8fef189c1f38623092e01a403282c507f20eac3fb877d0c111fde1f3862300ea189c24b862100ca01a416283f9008a011c024896b0c260db417a894f0fee16e42db875f0e9a123c2bd861d086620824a7c3ab00d2019403180c3018201cc19286090efa16e4141854f049a0c22411c06500c600b406180c100d6024207cc44d086a1bf203ac6210bfa0ccc03a86190c4e03e42cc87bd0c3903e63a683e70c46125c1628047008a012419e896b0c2611344a7407587ce188c24c85fd1046181419982c507ce188c034806500b2011c0228049067a0fe41d583bd0c4e184c1b682f509221f3c2cc859700ea1d0c27e873b060623dc1a884c509920a6c07c82d0904717f4199882312de25c41f384470c4525c60e983e70b56188a4b7c3e70c4625b624b86269047208c2fe4965811e0632302c5fd032e06bc0da86050c0204c40c3496385920b5423e43e787ce1884032896500d2258c1d5833d07f10f9e19e83e692d701a40328969877a0fe24b3c0770bf925961c2872492c7189c267860f0fd216e43af87f71066123a4b0c32d0f89226e17a889a8ba7174c246495f87161c924aec49d0989256e06581ce8bbb019c03180470c1200640d381a5033e180430785dd0c092566098843d02a5255e219842092ab0db44034569886a15a2401c5990eca200a2e9c5d30b31254e26289518b721ccc3d9494f86da129a4a6c35b0c25252e065836089b7136c2c3494988c6131a4a3c599093a203a4a2c1ad0301250e0c088749283022418b493f83de072249bc445088124be0c5818701da24ba499c18703db07ac0f6803c925f057c01e4925886a123239bc73708fd248e15f80f10079247e06f80cc923307c425c4763903a102a1e9c609000a001c2d643cf87a60f3c3b149178eba170c37f49098112062247fc6f70e421eda16ec2dd06bd15662fe8007000a1562473c19903210dd6088837507bd1cbe017803108b50006000872e915f) (ReplayFast.packedGroup 6 0x92a4b9c03d03ea2302381c1ab10761c0a4b8c2bb03e9250619d894092df0cec4b38089062e0aec429886512db04b40c7496b813616d24b4c4450cf5259e044889892bf10ec3274959897607f43a949538f5e1aca4a6c005000e164a4a1c43b0ca524e601e8267062524ce426831a925f055409d49178266242c20e476f8ede0f82460c08503111e86247848d0fca0cb436087a10ca2069c33d47a1832e1e8434e888d834a19ea3d0c0210f16049404d8889010a1e840ba81770b6a00f413983c305de0a0c15d83f88f4300843c58099024a2224042888d029a1e8411d81e30d192236096803d0aa60bc4138825505051e86010878b013601140b3827305de087c1448145121914b619987a083ef123c0cf867a83eb07dc0fa803c81af075c24b852d0b5e16e4112888d0af6245c06b88c0925b24b431881a50c5924b60d981a90ce5040e200810307ed24ae23589529247073c08380ce9243079c0f2803c923f07cc0f8803c923b12ec25b81f30ea5244603f88d0887310e432884330d9510e621584390ca500b60168922921700b449748fd805a24ca000c02d000122be01688ae90cb00b44324753805a1d4a10dc02d043521560168854800b00b40024007805a001a429c02d10a5213e016884e88bf00b422f478d805a1e322e7c02d0b9d1d2601687488e2b00b438a4023805a008a01ec02d0079174621985d091af10ac20248b987d606fa455c02d071a0e2401e489986760c62445c1ab0df121b638486f8831702240c5413982b604e2430c02d10ca12e4423c15d0319210e01680070b2920be016885308b91cb601681311222106c15e892e83db00b40f6418b805a24240c5872d040b056c07882049053057c0ae818e904700b4003855090331ea422cc45908f9200633e86790fc619fa1cbc02d07260e5c01e47f787120d823f9c7ad0dba126c35f47ad892e127c35e4799886a1fca3c2c02d04ca22d420a841b0bbe0afc0ae803c8edb10ac197846509c516fe08285be8e4b0db44204627893a1322311c209014918860d4865a8c3b128440746198fe2199230ac6690dde1082308c4990bad183e082806f123d182624b880110811806231866e8bfb247425345dd806e0ea22dfc06f019916d6016800510c1155e2ab86a906da1ad2298c0990122030a239c47106c60d6c07282b7075111c616b82ad02f10e963ca836306b6039415d83a8874300b400380050b4d0c7e1438289056a09a216cc24d050d0b16010815283bf16bc40e82d0838311c402a8472837f0e8401c83a4827f125c45c4115886624b205dc49d1131017602e8114814b11ac3d5409d80c21e1203ac49f11f901a619b88e480cf01bc04e4063850e0b641454049805a001400385f2808f00b400280070b6901163b6802d80ce088416281df0c3200b4213843d0c4218040d8861d02da1be409f859e805b018c0168611068201a2016c0670092011c02282c510ea18240cc862100c60cb424885990a2600b431181df0c3209944af87f680d3019c16285fd0092011c02288750c1206643108063065a0196052849080c7077c30c882900d2018c14581bf0c12019c0248047008a0b1443a81990c4201d430a8611065e12442cc851304b20884032884303820c7c38d80ba863f02642df41bf80ce01240238045058a21d430481990c4201d430a8611065e12442cc8221037e0c7c4118966805b019c0248047008a0b1443a80750c2a00b40eb84430e4a184430481991032144c2cc85dc80cf019c310417d83d212ea033c067105e1842033c049008e011416288750f5a183c31386010c1201d430a832f092216642cb870d0a2601240238045058a21d403380650f3206040be85fd00e6074c0de886d0a6208ea421c1df0c3210f40338063008e20ce00c81508f33144c0248047008a0b143d788748e4b077c46b86188c4f189c30e8049008e01141628875087606b42c5431f8a260124023804512860b1631082c50f320b140cb81df0c32019c0318958858b187423082c50c42109c39284950b3e1c74210861c858b188439282c5063e189c30e84910b2e1cec419483588661eca419c0750c2a011c0228049109a119421787e909c60eac4a6431f80d2018c18f482f858a077c46a8618863f0a2c18f82848e4b188403a8615066a1c942fe4819833205f2402c86b09551fde38d831a8c170d0414546058b5e2052211c3731272210202cc5af0f5100b63108059005a184403a861506e6077c30c806900c60cbc21185af0a9e1d7c30587f700e60c2c126848d084e0a2c20d8341030a18123fbc19703be18640c581310f3318040d386088c1701d445686148bbb22b431045ab89ae1e12211c0750c2a00b430883730845016602c81970092011c0228875005a18840d785fd0682208a02cc621005a184403a8615065e0dcc24c84a7005f222c2d7402d8c4201d430a8047008a00b4024802f10ea01642fe83350f4220642cc85970e9a1cec42586130b560234461896d0952074c305871903960eac10484c90c4d16ae0228047009201642fe802f10ea077c30c881904ca0c6a187c3b30ef10166419805903be18642df807f0bba16ac0de830f0c1d16ae41985bf00fe019403187f6861f01240238045005e21d40eb830f0b5e0b14455430f8f322342017c05903be1864098802f006302240dd818a805f)))) (q (q (ReplayFast.packedGroup 6 0x16bc2d8881d0b02101436584990be900060008259014103360b28160814304e413c8001048e092406680a1045607041178215000e0f1c170422f8e2a07c41c284d5097108ae09c83650412093421389bd135e275c20586d50bce1b72078c67b033e199a033c32f0ba5000600082650272000415d827b019a0934213827501e20e2c1b2820900ce26bc4de89a50816275c2db899c81e30e2c1b2820901e226bc4de87731302275c4c140f183da073c06480cb009a0872033c8ab03ca1cbc0e7835500ce0caa050c10d0455000609c827b019a0aec21382f3082209f413a8279087a00041c283650412028407887a4823f047c36c40a1870a07b447e89d9031a08bc269878d03890006179824d00020d9410487a5136e1c540f8885509aa08d410a8217046226d441385990b3e165c2d080930e861c7439d856301820cac4c889d507560f1c197830b07be02842ac48278f4a22544da859f0b2e1c7439d870d132227541978827090e26cc0c984c7138311ac33e49b784121e941b280f1935e03c44d047a58db60ea64a886d281e31e944da4001857603c447e83a9000208c426a411f8caa1b4c350866b0932111c230811e8f1b02cc1ff45d183da073a119c1a70ba108661c3803c819b0334132878d0272033420882bb087a26dc38a8233043126de1d58209084e27644e089b693b30ef407883a893ab1acc05286ac81e303bc078818c935b014c4d6478d8f1a0994066478d827209ec13a89d907222752119c78d0e9208cc0b0422f845e08c41ff49d993b20e1c4ea49d985760ea4072832b02160d8c10f8055109903364ec83ab027203341c589b106ca08241268427137a262425385af0b52207439d84c90bdd276609c80cd061a0e3413a89d5899a0cac426810b135b015410f44cd865616fc1b1440b937a2752115c053020e21341b140cd82720aec126879505e6002406689d906c604341158715084e10fc1d58165139a082410c874902c204b44d684cd099216e440e840b0d9a276e0fb866693b304e412689d913620eac4c483650412109c22389d693b304e43ca82f3001203341b149d7894e16bc2d4881d0e7617bc202899b098d27563b2874d094e2372066c0e5020e03324ccc1ed031924ee0d2848e925724ac1af422d8d9a1b6c36c883f0da5071e33d81a90c7104e609c8411133208b40e3893b097e07a410e493b8272099449d49d38b2625442f947d78fae029249dc139082208b40e389990412109c4d7891107560ef41e3894d000e00142648595001616743b1c5b90ebe1f920e3c05502ca21344a58361009a071c063825d0ec5244638c891106b508b610c893b045a12da4e8c6db138e123a3fcc1f50ff126fe3d986d49277266410f8055109a086409c841104120d6c1b083ab132624ec4df49c1936227024dfc9b1084e10f44df49a988ca1a3a4c8c7130d851d8e0b0803c82730824126842713321d8c4bb80cb038e12fc488835b027208544d783ab078e253400383a11322154a09cc1390ec625dc0658999043a095c0264911909a09240274763827226643b18977132609ec46747638272266410f89a9077a0eac4cc821f13620824126842704ae01344888762938f1a0c0cf866e932311244c8499980a626624d4c055135124ae4c9892a935321341ad492b84f60c5a477c68d11fe1a422ecc1bb031104e609c879504120d841ad81c7097e1762373c49d12551b86370867f03321a82370c6e10dcd17661268427135e0eac477413982721e544d489c70bb20f1c1ad49c78f2a0d822ecc007000a1764134422b878e001a09cc16702ca09f44e38219087e08b43ba84c1027208ac0a6422d845a12fa4e7c0e30b7d273624e869493971b443db86da938f1e541ad89b107560824126842711df23bc4c349a58db6265c337499380da2692477c3ab1312111c1de877311de13242dc881d0ebe10144e348ef87561b4447789931249269e4d3869291bb237436749c98d621f9436345ef8bde1b724e3c7e50d8127163d086aa938716e43af89b49383165c39d84c90d2926fe4d984c90e7a26da4ccc10d020e21341ae49978da21a0c0cf88fe8ec71dcc4cb84c9133216e43b185e0932f1b244cb83350c8126f622384450d9d26ee496848e899b16642cb87650e76102c4cd84cc93731b443528683034a23fa4d6c6d1135a1b6a4a8c951014926be24c89ae936f1a444dac895091d26ce32c86db0cde06b432c86d70db6174434149b18bca26be24e86dc935b0eac20585d30ace1cec26489ab91de1aca3b9c7730db526a6086810706b9269e34a868d107e1a3a4d2c0e10199268e3b2840b0d190c1e183848c93431b6432b86810daa267e2308114933b029436a47738d9a1b4c36c80a50ee617b24ccc9991336174c45d499b88d61b2a4ccc4c70b7220743af840b091a1b324cbc6db0ba61b424cac17702c1264e2cc85970eca1cec3f485ee932313243b98404931f12fc25b81e909a9263641f86c29317061c0c681bb011d262636e86d911d61b3a4c3c6ab0d6623ac3574985886e192a4c0c9810cd5260e35186cf035623fa4c0c65b0cce1b8447f497f907e154a4bec6d506da1ae2477c32f077a1b222e7c4cf11de173a4bdc3c5078625324bcc2b5057610024bbc2dd109a0d82499c38b10aa12dc3a980e301da0b744998360850b09541428975855a) (q (ReplayFast.packedGroup 6 0x12fc0f9803d05220ff42ca413586ae0054000841d064e04d44c7871502b621544ad84d502e2165209ac327070a12fc0f8813486af0054000841d064e109c1ab812f0e2a12dc4c784bf03a607cc01e829106c60ff61de871886c717b42c142918ba20a441f7890286af0054000841d064e118c09a815b097e21544ad838509aa1d140b8c13502b6256c1378171042e085400343278eb604cc38a4171826a056c0e44015935e005436e86db02e219bc000841d026226720c2c0030dad05c636b8461088e189421381710e9a15f43d488770f7217dc06e829d09e2143c389871d0e66167c2c4848f08fe06b40b74171884e166424781ad087a1962033c781098d00561fe8463135e109c03383ab0f9216e42db87330ebe1d3400a80a188421b4a00ac001083a04cc4d78001084e123419680a10626005406581cf030a0c9c0384015800205c40e78361002a07b20b8c001018e0d6401e82c104ee0bc412585f300161f8c2ce40a186ca0d544558219039e1f4c4e4406787fa000420e8133135e109c1b186d9088e1b640b885950ba205c42ca836501420d5c253824b0b5e09ac399806686c704cc23189af084e177410484c70b721d7c0b8836309191efe455831a86c70cb41b1835f06b6031c01e801585220ab400d801505050d8e19680a106ae0d8a2eec1310eee04cc23185dd06be0d6c063803d05221d162a885f3022a16b22eec777084e0d9405083570bba1234196836386c609222eec9af0b321d3440289a087fb10f41fe45d186be0d6c06382910079102e1b2828d06b50e963898652861b118c4d7830d07490ff61fe8427026a118c4d7815b08160e940e4440b861a0722137c26f009d0ff6000841c874b08243d2436384e2092a13fc3fd04fe0fea186c2091386131a170c1b912e50a4e002884284330e0c10c427b87020c4a0e0c133133105c606580a10e31052e1498006828b00ec2ee40a186c60ac42e840678ee21b4a000c30d01421e54033814b074a0e44000827504f61332000c30d01421e5403382bb04d2052c1d283630e2a09e413a800103e2032421f81c105c2001c0b88144874b019c18680a102960e941c3879504f609d420584cc8be31a840eb866a8817019c15d830d01421e54134814b074a0e1c01e89af06c6032413c827506ca00041268427045a10fc0e0840b05c21664003848f02e205140f589210dc5174e34a85938d1e1a143da867083a3219405b40a183a2096405041d18296019c000827504f207042c982e106ae07422c9c06702960aec3df825904f609222b6c241047a04940e1430d84ae0c32279c6a30daa1ed4340430d8296019c18680010142074406582498036005c195414b8002019c1aa84f30e2a052c2b689cd070a0924126842704b20eac4c385930ba621ac36d45d3875612343f289ab11d61b022c9c5990b2e1d9439d87c9139515b60f881cc89e7052c03383ab06ca093421389af04b226f44c487eb0ad9092612b814b80ce0004050835503a1037e33c83730ce9019e033824906b6019c12480090b26037c1b084f30e8a12fa06fc06704920d842c980090be2037c2798001049a109c12c814b09a609ec13c82570802174a474c32f0d15052e00485f101be1d1421f83bd09a2052a2c9c06704aa019c1248361018e164c01e81f1097d21ae36684450d9a23a4202459387560004126842713d221ac2c949e984b2019a4f3c67f041a1a820a2c14502c11bb637689e5834a069c3244593935e164c23184c50b7216dc40e874d10ee23722f6c7110b59164e36885ed0db9019e0508067084e24441d588a9129616542c185f313c2164c235c46b13c7127444f49e1833e16b22d9c7e908c616ca0b4c4370c8905160a2816893bf1a7c106867c8f73075c43b431d8b321d3443c406780ce0284000831c8df7078c397431d84c22772033c0a10002019c15d89dc855f0c741ad40b7831a02dc0c3406793be028400082af1296093421389e100cd17b62f686fb0f71019e2ca800b0aa6019c2ce49e18142000415785c692cb078c486896493bf0284000826313b90abe15789dd83da072209cc04d009e012c09c49d98f1a25dc42689d780a6264a2f3c5e70da90286050843d0d22273e34a89b78c8e1a3c23281150ce126ce3dd889e935307d44d2c1b7030d268e13c827504f60ef41fc832b024616fc1af499d8db6263636b8659133e1a0a4c1c9a90989052e2e5814b0481260633781ab0d491c7e1de85ef86be273c195422f8e3e123a050c0a1045e17bc1de80a1045e17bc1268427139a0eac25b84bf09aa07e44d28463098a16e439984210d1d25fe33d88eb0cfd179e1b986c2871b067c0d7862c827300141d0804912fe2532037c06f002d02864de89b1049a109c09c836504f60bcc1c6856d04ea118c20585b7098a0eac266828d0d26028442041398bce09ec09c492b825a061a035c06b002d233e41f867a8bcf0934213879506b60ef42e9c3ab130e26242f385d30d221f944c686c0827304e44bb8109062d179e36d89ab0bcd209e342820d0ce11e361ad810906c11e1e4bb88cf021304244c945ef86b604e43ca43318d8a18f419886ae8adb1b4436e856d0bdd1dce13d827907ed179e36d87870bdd174e2cc87650d1a17b434944119346166213ec46b0a2d08be1c582f284570e04179413986b624ac029884c8143) (ReplayFast.packedGroup 6 0x18fa181c6c3066a18ea180c015087e08b408180c10602109c2c585ab0cda0c0c381848e8607005421f822d0206030418084270b1616ac36a8465060516ae41f87728b17162c36a866d0d0211940cf85168b1720fc24b86c30cd219f41d983b5033e162c4054301884e06dc18085ab06720b0c30d86d50d8e18fc2328335091a16642cb87650e761cf42628313136207ac455461b867220fc24b844d0d8618ec19a848d01f216641b2874d062e0c4c438808b04c2074c2e6c92b007916ae21385cd08ca20fc4e483038b2e1cec4ae430186020c0c36a86c30c76125c1d983b5066a03e42c5c37706f22282181c427107e1b1c31f833504ee1232180c021058617341a083ab084e20fc4e485990b3e1d9438e873d0b8211cc3e842c392ce25044b8872e8183040c00a822d087e0c0c36784970d96119421380c1098a227c2dc875f091a03c41de84270ba227142d586aa81831b3c3658465084e0c0433380c10c7206bc2c540c18cce0cf424b8617079a0d2c0de81250042030c060867b01e201cc04d848f045e165c0e9873b0e1a1e5c0198209077608ec16181750b690c061de84270ba21aac18085b90ebe1e8424685ab866618e2180c6cb08ca1b3c3cb82090b561a340db83bd03c604e40e587770602063a2d5c79701fe08240db833d0c2e0f341a5812500420304346809b03c6072c1dd8719058616d2181c103002a08b421f83030daa11342d584270c361dce33487ed0e0b1c14247461b867a0ef436a8497084e174435687ed091a0ccc31d812508c6182426283650b760fe441582e308f916ae36a844d084e16ac246848f032e186c3348705833e19f230dc33d07561b5424b84270ba21ab4199863b024a0084060809b08c6186c2db85bb0e9a20ac253847d06ca0b8c1fc461b8c360f341a58797041203fc34783bb03c60b0c3828719009116ae36a8497089a186c21385990b3e165c3a6882b0e76129c438846301ba11f43cb82a30b551c660ba81250042030c11d821513250c0e232871906062572381c19f0d01174638185d08e330eac41f8103002a08b421f842704ee123c340819f0cda06dc34981390ab51c0e130827a8ba30e044d4827b0272268a081c015045a109c08185d10d961b3c34e8465092e1c0c446889e8e071b0436786170e0624ec33d47038b321d343c0860f88a2179e1bb88408ba3109c2e886d50d3e1b0c2f3860f092e11342cc85970e9a1cec42082ff09920ddc1bc820f1141179e36186d50c36179c307c93b0cf9179e22685990e9a21041bb87808ba320fc351842704ee24ec34045cd8d961b5435686c30bce125c0fbc32f01f1040e2698015045a109c0fb85d10756040c2e684270c1e1b3c34e866708ca125c0d5889e8c1f109c41f86a30cda11940d589e282070d0c1c082af09fe0c4c0458279020517461c0877304f508660d5851683ef0ef400a822d084e08640fb85cd8d961b54334869f092e1c0a0fbc219002a08b42e684270c2e1b3c34e866703ee06ac3af80d7041a19ea2e6c219084e0054116827704ff1b8c24742778b3e1c742c6421989a60054116843f04321b2c36a869f092e09fc1b282770e320cf409c835f1052031c0f6898a84ff202c0d2867c8433005410c868d043220fc3494277867a09fc1fb82770a5e183c1af421989a60054116843f04321a7435586cf092e0cf409c882911fa065c0dd867b0c72083419985cc84330054213822d087e134c10c89bd0f890c06063808e843313cc213832d0602123c0cb882911fa04e609682190ba21c6409c482987060bc41fb44f3907e1ac2180c5990eca165c39d874d137a235c180884109e5208e41480009043001c47147018eca1c02406c1b7025a0532402c1ab04f91fbe24e880c83d707ac49547e7837a049412247d380160dcc2ce47bf800a208a163c2c7083d1ee643284be8f4b16842b185990eca044c19a847507ca0a8446b4781892e0ecc1da86ff09ae0de40ec84aa85570aac202474583b6208213dc34304f51cf6213824d0fce00022e2c94f0b891b96167828e8bef1c742cf87a08be715cc3d9440b8afa1d3441e840b0e5117b6138801a8bbb00ec48b4015802a10f44ce45898006222a206c1330e2a12fa00ac0150d22005420645838676230a08fc7491329005608f80150ea6031c0f981ce89e316042dd411f823e13c434a452f877a0cf419544f189e2047c34844f1823e103621e89b687fb258c16985890e661dc21b1c16f09050d5e330819f0ce90c9e04587be855f0e044a0426f8c8e069c338411f823e0054207840d084e10f41378327026a1e92137c26f08ba00e415982bf12960abc4b2426f83c606c44ad8209042e08544e9826f000d0c9e4d78443064e117415982bf13422674231835b07561fa444f85b70fde1b92193c9af0076245c0f58197039208244ce848f061b1cf44a442af855e0c4a08fc015084e047c21e89af133a0c340d8845d05660afc1ad83ab0f9216e4399875f136a0a4638986d2836307940e4411f802a10f44d784270522118c193845d05660afc08f81b113650c9e148830d02be0722148c6db130205c60c2848e826b279c36d4015826a1b6c00a8001084e1074193866f02e204bc38a84bf0a5e1a0a0b8c1350db60054000841d064e19bc36b84270cb206b407e4135802a000420e8357026a04bc38a84b7131e))) (q (ReplayFast.packedGroup 6 0x1b6c34a86d1088a0e140f781390c8206cc3cc413983760c8a000c445084e00041688461070a1d6c3dc84bf139a0bc4160828d126e15fc399875f0ffa1ef4135832d0e3d03f613e828e8023030400a842703be1b2c36680fd027217840084139884e00540ef86cb0d9a10fc06080fd0d8204e40b382af0b721d7c4ed42af893a185c3f782ff076a03c424784d90b3e14fc38e89130ee104e600a81df0d961b3434e81390cce222c2cb873b0f6a19ea09cc0150182077c366813901fb1b2c21382af0c720c0c33381af01f90c0e18181f90aed0c0e34e81b301f90abe21383d70d3a0abc2c48666855f109c15786ab0bee1c4a13ec5450a1d077e0ef8427088a14e436942198ae616320efc427002a03040ef8219087e09f41818463061a110c3ce838d091d0c362ad85d1068613fc13d88c312ed09f610c81df0182109c000830d04fa19a431d81af0e3109f613e88d3096a1ef42d285ab0c6512d623184b48ba30a8425a848c84fb118c13d855b097e09f417882c1051a17440f489cd126e15f42f945d184ee174213ec91f04fa18ba2e8c48f111606bc318455b8cc218ac22283330f890c3600a821903be030421f842706070e2c1c2830d060615a2186c30d0ab61744343455b8cca1794330430d861a156c25e85d184ee14b42d5c7e50c6d156e2ad827d835e09f22d2c33506661aa22adc8050c610c362b482a18cca0cd431542198182005421f8427004208640de83d7061a1b4c232849d088a1b9c1d583410ab60a8405282090d2207a42d5835b051a11c449b857f103a1ccc2d245ab8e2a12bc0bb823c8ab70c343698015087e00042228021084e0d042ad430d802a10fc060821903be16ac334846307ae1b0c0de84270ba20c3438284b5893a174a186c49d07161c5425a84af0d5a05dc11e87e504120c322e8c49d084e00042e888d30d5a1f942e9c5990b2e15f439d89370fd20a343dd45d187161fc435645ab802a10fc06081df043217bc22183d70042109c1a085ab0ba218643f285d311a61cf42b387310b1917be00a843f0182077c10c800107ae008421383410b56186425f81e911a6174c3f2859f0b2e1c7439d85c10fd209ac1d585ee8c33109c1c585d30bcb09dc3f245d3897a1a1a2d5c4270cca11142e8848f033e19e21ebc4cf024a0d2447042198682086422286d308c6005421f8021054204d405242a1884e16aa10cc46303be109c2e981d30542086434f86c30cd206ac24e8445091e245444f85a307ae13844ef82248433174c2138015087e008410c844302be215c01e82bd0bc9086615084d5002a10fc0ef8463004203042228219096d0a8621381df08c60d2c1e6861b0d3e19a40d5849d088a0a822e9c46303be109c2e9869f0cd206ac24785970e76277c3d545d3802a10fc0ef80c10ba6135430c844308c6008425d821987161dcc10c87028ee7109c33086650fca0d042e8461989820e2c30c869f0cd21da60d58719888a1e6230cc7190c32198238cc8050e071a5c3f8869a8ba7109c0ef846306960f3438184430ba61a7c33481ab093a0a8647f848f122a227c2cc82a1059215f41748441110a15222e9c4430ba51c0e0608385097d186e22285d28b5716e42dd881d0e6620ac2d545e592c2156a2e9c015069210fc01081df084e09fc2e8c465084e16642cf876510561c742d5c47d05c6169621384650e7a1da22adc465080e159c3b287310b0e107c434847c83bf030400a843f084e077c2e881f9036e169425f88570b56156c34845d183be109c22286d3026a1f1c05245ab893a110c0968407007a159c159873b0f761f22191c5c7056624ac22d41df8182005421f81df03f216940a4c4bf10ae06dc0c38443084e05244b0832282cf07e40108167097e215c01081b70682061c191c12d007a0ae415e82b305060c8c1ad4167836e07e438a812d02ee203400c8167047a12bc0b045a5836e07e449587148aef133c3e041df8182077c09c421b87160ce44698317097607bc4ec41398182109c10d849d1376165c39d81391291086e06084d5002a10fc0dd8021068215dc10d84b709760f2442b81ef10ca04ac295878d018515de0dd838f0e2a219449541df870a171c24e81de86c704b401e41df88c60a3449b85810b76131c09cc5d30207082449f40c18182109c00a81030272077c1b189d083bf1b2436886dd045a15dc35982c303bd15de19785a48273030400a86d10dba1134116813905a326043cc41398182040c36480150da21b7411684270272077e32083350b4904e606081030d92005436886dd045a10fc0dd8427027216643f286b312ce250404485aa8207030421383630206274209cc2d10dad040e00a822d01820d8c213848d0aee10fc081864106661acc1de85d08207005411680c106c6109c2468577091e1b7421f82af1356040c2f281391219040e0cb832d0da21b7422686d703be0494253810306ca04b41fc82f112e515de21386a512761a0a1b1c0c1002a1b44180c6dd0dae1664168c76505a1040e25481d3030d0306060801506021b04081822d087e109c2bb866713b61b3c24b86cb08ca185c110813d084e16642cf85970e9a20ac39d8883098a0bfc1da80430f22143c1b145778182005418086c1020608b42138577091a1f942f082c30d5515de00a83010d96109c2bb45ab904622aa2c5c6c7066a) (q (ReplayFast.packedGroup 6 0xcbc31981630c950dd631b81630c9d061636486b3030a1f92172c3ab05ca0dd41f6832f06ae113e23189e287db1ec43938665033e227a1bac58505cb06144e8425f88c21b5a103c0fd0756081c36e89af0fd216e43af868104be10bc36a425f8dba118c44f848d033e06a419682650cda1bd431f420781fa081c1d5825f085e19f43f488cd0b720cb41a3875f0c7606a4248425f8fda0b942464015871607e400a84bf04ce097c20987f90129081e07e82e5040e1b5a172c32d11990b7607a81908407099438d852481fb079410183bd0db60eac110834b0d8a118c366849d0fd216dc2be89370b7620ac2dc8733088a1b7c36985b3089e11f42fb816f05ca03f2101c3ab04061b7436787e105b9080e1de82030dbe0eac1f683750da10fb610186df10b1080e1c586df0756080c1f6849d0fd216e43af85d1091a25042f043ed84061b7c1d582dc86eb1b0435583258ec61fa216ec7770fd1080e1c586830da21c644e381a9128219020f2c1e504061b641de84d5054e1a42101c1e50756080c36e89af0d021a8c36a8463034a10bc44f42038756080c217867d0dae1a7c31381a50b721d7c1de84d510ee24cc45686ac84070ef41d584d5054e0b741f641e587561b7c0f286db026a1b4c230832483cb0eac47483bd0dbe0eac10181e50d0619e433a87630c4d079636f83ab03ca189c2dc875f113a24ec3f2869a83cb0eac36b86b30c4a1a9436886c9137226ac3f18461104a079412785a105ca158c13683750a75080e26a838b0406086c25d8805123e13fc292852b0b061fda1f6c6e307da123a42cc3ab088a21644d5856891d71d7c45645d18d9a1b4415580f1113d0fb62cb873b0fd21a52101c5d104060fb426a42038716080a474c6dd0db226bc34086a30fc20694231889e8347068c31e48e382b2057c12048e188a224f2467c5a50c660cbc31b46fd937a1b7c37e4801892212344428800915f031c3a948ab834a19c22f1c5e311e6195244ec6ad0d2e19d4355842b1275223647486868e9f1d3c4984885833e1bba0b1c02102c521de21786c290e7075c38846eb834a1baa103c8610de503a611e8243124207d40af80e9040d21ae2b486c090d306ac017857a90c310bc0014855885e1a3a423c5690d19210e36084370c9d20f621c848e8fb700843ed44118822123a41cc347120920be24c81829053113432b462b805a211a310c4f30dc619aa1c6c38d0c4218aa411c1bd10e5206e1b288d28e8f109c3a3848e8e5705ac40d425184a21cac14747bd886a1c5e38b86f6882f1d4c01e84bf02b6105a390c7bd0e42235a406c1bb0e59080e25b84bb0436080a402c8af09751fc649684908fc310d436747d78ad21b3a0f2c445107212320b9c1e502e608ea3e6c1d7045d04ae2b4869c8223044411240e78256039c0758316824f049c23e47c1856e05e23bfc4970efe13123ddc6a3041a1a023dac6a5113a1962278c49d088213c43d5414b80aa014c0a5835a8f63118c36447a18f2e18fa3c1c7830f411e9e21887cc8f4320fc34f454b892e152a3cec4470b65106e20d8415056600f2033c49700cd1e5e31d883f0c7118c6318869e8837106c0ae84148f07118c3c147938d061b8433e478d8cd219bc336883f0ccd1e1e15f845c856b0a2414382b502f11dc63eb87708eef16e440e87b08c4f189c3f789de8ee71f8426343d787ae1ab23acc039006e117239ec08f039d15c623084310ae11c7e2fb86288e0b07b447e81890266021401e456f833215ba153c855054e247a381c26b05010c9e24b83268dcb09140b2823e8dc3233c34043d787ae1aca318c83f0d39186e21e872c82c704c40a7c153029e058c00c4619830e04cc1704617857205e2162c177025e0b1208ec349023a0fea14ac2630079005614a80148ba30e2c2e845f788621c4a2f7c1bb12dd173e26785cf0f261d222e2c19d0f5d0fc624b85c484570fc411545d3842a07222e8c78709fd16ae01d8860852b0a5416e4589842a24a22adc03b13b915160bb880c8a730afc41744ff87160c4a14dc29b0dc913ce0bd86e0851f0a6c147402d82be00b2162c1bd058912d6159845a87e704c40a9814f02ea0062193c20d03320c9a115c3f305160a24123822a88b31b1c36086c3107e1b221ebc4f30d550c9e24480d686471e9c06b408f80da038404742038406057c22d430d888a199a181c38f0e2a21940ae84b885bb2154153886485a309c412442c188ca1b720abc15502ae0632157c459094d0aae4cd86d0854f114c1c784b68337066c33542958e2a12bc13ec1330839005618d80150ea61d6425f40e381c600f213dc2a70555077e158835e82cf05141af414984fa05ba09cc1770475030615f835a811b10843654015806e0c9a008c099002d000600880150da21b6c06080010d92059c359838b027219bc0a4885703be19040d788ff049a0c6c461808d05ba0d84004829483bf0d1c189824d132d052600880c1002a000436481670d660e2c4c78694827303040088015087e0004364813902ce1acc1c586d10db607e40a441678da21fc436d41398022000436480150da21b6c06084d5088a0b4436886db04361fc43594001802a004436886db0182109c1c2800107ae133c3ba86410cde06bc24785990eca144c39e827b12a5000600a80110da21b5c36d80c1087e111400082d10d4a) (ReplayFast.packedGroup 6 0xc8c364461d8a2a171230dc6c3117a18ea2c1c4310c36195229cc12509bb0d241fc42fb83f21dd425c80ef06061d4c0ae82bf08be14e41d14159890e129c17d840481d70afc11f823d01d6056401e416582ca24ba1b5c36b0b050a5e14b89088333066406b81d709b9185e24e866e8c27074c0e64609923a214c22a89188bfb127425086be8bdb15cc21045d58c621a8a2e8c7a10c81173622286c08b971ebc33245b5875e1fba2d9c2ab084116b61cc87488b4f193417a864a85271f643d1407180e2012a0c2c1850d6503860e789ac80db07bc00781cf00da038414945a583c6191a2cec49b0e9a13f4255835303a603140e640e5857e00b4072459b824a0d24200459589fa237a2c2c4cf09810806100858488cf0ebc373413b847e09140b2813a858f23c4253421d8852119c163847c820f073c0e481070439161642b84b88b070ebc30440e5839606c4072803c810302040254559935e1f22006c3c50019155e1cb89388107020c0254331919e0cc22a9c9bd0f31154621a86b68a8b129c36e4217842e072229dc2170009051e0a38244838f00f41d181770fcd013649281c70921012e025804c809f06dc3a081f50b990136027804d000914a6092834910451496359836d0d7d13fe21f87c1051511ae2678749047d113e1a188b4889718742db44258d3e10cc324440b81120fce1a288e487a70bd42fe43a1887a20321b1c395097507ce0a78753073607cc25d42b5857a0c4a149c1ef124624fa124c893056904a60f784b909761d4c07281ce812b07fc25c4057888a1aaa024c37b08962102002c0050091011e03b8944806b1de423785d4800b0a4c12480050f7e10cc246859f0e3a253400287bf106a0a4a00dc4610f4d002e2cf871d12ad0016002894c800f06ac06b400587a6165c39d87d50016011c0038005041a16b2005c2930492001c002801b1042253401a809507420d8c2cc85290f1e154c00583ab075e0fcc20580568017001c00280350a521e3c2a981e3084a006c4108293129a092404a83a106c6165c39d8497036e132400582090e8204a42e54425802e00d61498007000a21d44f088750526092424885990a261f2c1f98007000a253414982490922165c39d80350a510fce231894c87db127443f433d8682208a00dc2930492001c002801b0b6a0cf4297832b0c260eac4bd849f064201221e9c29304920d8a096c20d033204b2124c29307a6001400383ed065a09241d5804908d625321e9c007000a0f4c02381a50b590f4e003800507e615441e981a9033e156400b887487e7001c00281a70b590fb6024842f05250d8e379804883ef1c2c445400b892e0f34002800700161f4c0fb4329834a22b2191c6b306e61b72190c46510921bca18fc1b70e590c1e3a8848e83d706dc0f542eb81be1a0216fc20903920b66413869485a319dc1068698853f1a8c1b68696852f07b4130896681a7125c42084ab053e034c49a42958d1a17043474285904e131a13cc1950d05080e40e875f11ae1234126832d062507c62ab86bd0d8e0d9c358414f897212dc0f8884e815f01f4057412d83ae0c8a07cc26b05b102fe1628294802f0d0400b4099837a00844194017802e06f401080bf00fa0264057c2d10655026604c8017004206f405f808900e61e2c057889305be0b6c213843d00020a0c126822d07ae1164197830705ea1afc35e86b9107e1ada057c017004206f405f807d0bda00840de80171046046c3c58279015e026401081bd002e02fc03e80890f16002c2ce85a706e604b421e80010aa6165402b832f01f104b61f9831e815f0f2c000814f050a0d8a04cc017004206f405f807d011209e43c581f9012a09c404c803d025a262a04cc25505060bac035c617056e12fa00bc1bd00420d040578001013209e403581f9002e09c40c3812d007a0954101828280d701ac057843d0132115c00b834104f202bc000802104e2080c141825503ea00f40968545019a006213cc1bd010a08de0908888840709e412582ad05ae0a5a035c09906820084035801704e20a0c4ba8341037a08dc4448121040508de0de8085014e0c82035c099037a01ac05381210406095400b406b868206f444480850642095403540f9893603e2057c0af068206f40108085014e01ac11b8271050d08de035825503ea00f40bb8236864307d409c803c846f20cc103c05500a205d40a880450475080e0fa896d0079079604c8271002d02be0de8021031202bc0a88237017102be0f281bd004204940578341017d02be01080af0032015419482b483cb06f405cc02101720c84444418585ea1afa0b1c38b072a1a2407ec3af0d150286106859b127500560f280fd02c619fc36c80150142109c35786db07561fa42dc87330cfe061436d83ab0fd216e439985150b9e118c36985f70caa0f1c10185c50c79080e1a08021056a09ac21241858cd607e436985f706ea1952050c3ab0db6118c3f485b90e66028200ac3ab0db2005433586db0fd216e428a86d9119a0d1c31e819d0405058e1de83ab040e058c36e86c70d621fa42dc875f0fc61b520b1c20701fa07940b1843b085e06140fc865306eb04c44d2418582c60614192c87705cb0cbc374418582c610bc36b83ab0dd21fb440041638756058c3418679064a19d20b1c3ab05ca06142c28001089e16940cb81a706ea))))) (q (q (q (ReplayFast.packedGroup 6 0xbae13783bd089109be07c826f06ca2504175426f81f21a04226807b085a0c1c0e9826e889b125c341442d802e0b1e21d864484df19e407c868100f61cbc33a874f115903e60fc807b037203e433b87890e5e01cc33a826f074e19e2137c2f506ce0cbc3e740f983f215dc33c872f089a0cbc33a407b868201ec0d382c7002e09bc07c842d0cee19e43978675065e06e422684d10ec511360dc8789030e0214206848a885b1cbc03d81a70cea0bd4163867906ce0cbc0dc844d0b321d0c30883050d0201cc3c440f9837201ec0d384850d021e2403982c70cf209bc3978675065e10ec24685990e8603e444d867681f301ec0d382c70cf209bc3978675065e10ec246859f0e3a16643b281b9090a1a040c387890162048434180010cfa103433d85c101f210b2206c7530819122e2b4867a890b09bc03d81a70e5e0b1c33c844d0b321d344988674889b01ec0d382c70cf2113433a426f802e09ba226c43b0fc911260928349081e07d41d383550f25103e178838307f10b1e03d81a7074e1e4c163801704de0d561a481250372061c0c4813300fa0b8412a827105e2092c15883f8858f01ec0d383a70d021a0c24b83ab058619d41de867705ea0db41aa867b058e074c4e0877e858f06e40c3818902660b8403e826304e2092c1468447058d0d561b68497089a1faa137c1e304dd0abe0e8813a80f7005c0dc83550c9601ec196832f0c9e04941d38657081e196415783bd0ca60fe441f82f10ca207d430c42af802e01ec19683550c960cbc3278125081e19641d38657091606e43268631093611241fc82e305e207d415786190ca10abe32b882908c60aba224c0170b4a005c1aa807b0c960cbc32783a70cae049432c864d0c620eac224848b037208ec0b5879c8893126c104854d0991047609281b907f604742cd83c305e200140fa86e4881f005c32c801700f60d54325832f0c9e0e9c32b83651062005c1aa864b00f60cbc32783a70cae16941b2848b0e76136c00b83a70cae125c0dc812508c6131c104872b04750f161e183c500090e9e09280170372133c3ba407b802e01ec2b4865080f7005c1ac83550c9606e40c3818900e6021403e83a70b32167c3a1871d04de194c03d84490002103c32685a70bb60c1432b83650eb5112612c841b118a1ff21d3c6f30ca50d6600b85a486ab005c37d8646823b0f1408e4323916e04bc429405b8a6a11241294051884e105436f404180a2041a01fc1f90971009e27b80258c3e00fc0208025004e016c4504315867209942ef414f868a160a030c1ff0636099c432818c80bf10d4222891480b710bc02d805f00c21be42cf882b0ff5039626781e9029e039425d430388ca1cfc37c405b8c0e067c0d481a50c0617ec306805b002e17fa02dc61f00b6069c303405b807e010401280271142016c30f43018866123a02dc43300b50b0612b831280b7236439a805a852f1b2419786b2852b05dc01e421b866601dc3e7420186e20c1a0e8c03b006e0e9a0ddc83b094d052e48888a906c105160a2814a8317003c0c583010db610d4364848d0fca0cd43598641058627420c5c6dd088e062c36e86db135e129c2d786d704be1ccc391418b86461b4440d818b04ca0c8a0c5c6dd0db61814132875f0d920a54359400f8db61b2400781bb03160744368820104ca1acc191821b0b5e1d7c14ac7e30dad086e36e84990a89080636e86db040216643a6881506ca234c19142018de61b5a0e8c00f0376062c36d84350f89062e36e86db0d920cb419a832f0c821acc0e886d104020934130821b12821ef40cb82970315086e21a89810e2d080621a86a512ce19bc4c086f70b321f343a68073095a0d9418a41d18d4a099444c89670dae01cc3378981085e1f320ddc00f088e1b72047c08b0ea5003e34a86c909aa1b6c00786d1054e182409485fd0d6606144c087091159003e3528403086a1da433781ef040212e425d82bf007a057431588fd00da24fc0e781970436082424788ff011e168c00781bb09c21ed2007c1d3001e1acc1c584ba82b7056c076803c816f20fc226897d108102d61788263051502ae16086d4812b167c38e82950bd1003e00787690cdd003e20182f7049a08840e98695001e0e1438a838f09aa02542d583031216073c1aa808f03a206ec05a80ab0c4e13fa007c22103a612ec26a85c70806074c25f82210976135417b8445086a1a5415984b502ba1da433788fd001e073c49f8197011e02dc1ac82090dee06ec24286588eef127423189368eeb07e43b1c165030d11b61f884f508da23e220ec49f08d20edc44f439f81060c5a0ffc85303fe214c099818d10a604cc1cf8753062210723a8c0770c751d06107887c8e5b09c412b88388e370dc444046f587920f1c00245c38b5e16a43af873b0922132435d83af0d8904160378105019d04662e181188067067c0194007841a001a1f8c3b9041e132216ac2d509e901264a7804909d20fc423684c68dd30ed42e183de8c931ebc317463386721e122c1c8e5072a22cc03f434f8bea0d3c25340cb892e1e0a03dc42f0b05012e03d804a80ff01fc025407d80fa012a048c0cb009500260048090819f002406746318c9a0db4325462784e60d0419544858b4613842cf882b02da121411382e3021e0fe2122c7bb0db905961228165047d1896104823e8647) (ReplayFast.packedGroup 6 0xf6c112404382de010c28742a78ea6021c18c42a38b42158c2cb873b0dd10a7609b8674850f0fc403a80ac850300240084137841a04da13ec4290bd909d6223849b0afe16bc1a7426f8866002c249425d810e08de0de823684af0c4c12b807e84ab0924136406d80da1a22125c7490b09092629e80ae846b111434e41c9887a0722115c43d11aa072618a87530645041e0fc8926819b041c06681c883eb150c058408b811609f401e41df815a23b20e8c663037f24fc344419b866e1b1a0c7c42f031e066624e846507fa13142dc85b70e6615f420f82cd0be9063e24e842f08ca063c0cd87e9033215fc2c0857d0ebe16c42c3848d094e11f41ea82a2833310bc0cc80ff016212742fa880910e2129c06e829d0109066e21785b90b6e16ec3af874d0afa20ac24684a70bea11f414e83d905d1063e2178549031e1b9a0ccc42f12a1063e42e80ad01fe09b43b84187833e11bc2d785a90a3a1d7c39d88bd0066061605781950a02025a0a5c5b30d95024621c81ba8003000415384b10966247c20a814b04ba02420b3c8950caa066c33f406f80de0c5a088c1d5022105564ac84b681a715542d7835301a60d420a2c16b124208f2012c0250cbd001e0128006827f0094236413b804a0b5209bc025033101260128048825b009409640d3804a034a08ec02509d504360128326820b00941dd40f9804a1e0206bc02501ad03ce012893481c3009448740c1804a0dfa05ec025027d02de01288968163009437f40af804a13e2056c02509e902a601284d8808700940214095804a13ba015c0250055024e01284ec810b009426b4083804a13a203dc653107e1942037c31304ae020a00ac397123500360dc8015024a0d041618017001a0ef4000840f03ea0d5412a852f0312061c0548165050e08ac3ca85c6801b00541d3807b002e01bc0f180ad0fe600341b283eb06aa10e4042400d802a0e9c0dc806f024a0b0c1a0807b002e025417880af001a0fe424783ab078616642cb80050e76085404986bf0dba0614292859c812b00541d381b900de078c3f98125058601ec00b870508720bac1eb848f0b32167c2cb874d10561cec049853905c6156404a84c701560c0c05b86ca812b10e4137409387561562037c015074e024c0fa806f012a0d544d340ad874e04941a082c3002e06e4157811c812b0d041f483ef023901be00a81250682005c0dc8095087202b4037409580f60b0c00a83a7139a024c0fa81b9091e02541d5853903a20bea049c015139a04941a0807b002e06e4178809307f20eac0578095091d02be21c826300dd02562cb873b13061a52049c07b058600541d389cd024a0bc4349803b0682005c0dc8365057601bc18381d3027622e41aa843f0e060302037c341084e09241404015858601ec00a809500de074c0f189b1012601bc21d8358812707c4183869280df06e40c3806f007600541a08017037204dc131842d04e2092c1568283031202c42688164810b26844de81ba80df02541a081b9012603e4037811b0796224c058818880df03e404a8341037201bc05e8085030e00f40aa823b046a043406780e1079501be07c80af012a024c00a82c3037e0d0400b81b901360f2c44982db01520a040c78105007a04dc079825900dd04160dc818f012a00dc0aa810501c208ea07cc0af012a024c1a0807b002e06e41958189030e0b8404280a9026604141438439039e093420840af837209c421640ad84b208d2049c093024200f42138095002a01ec00b81b90fe6123c2cb873b0316134405683ab099208240c38155047902b605682750bba10fa049c341037209242138095002a0d0407c807b0372123c2cb873b0e1a02bc1958093030e0b840aa8519047502be0dc83ab0fe6062c2688625099102560dc809503be07d41a0801504aa0ac411a8145000a174c16180af02cd0bee460803c82cf0ac40fa81b903120b844c98166828b0b0c1e3814505c10ac604d83c9065509561a081b90491077e04a80150682005c0dc803b09a202bc09d81e303be0926138823580fa004405e41df80720cac26685bf03bd064e12a801081831a3c3ab868c815b0d0419580a70311025608d8015058602bc23980ad04e602542c48004815b0d041958001015a0a2204ac1b9002a025405781210002269c0c481f504c6106c0608414815f1bd41d5801503160b0c03d85891362260c2dc875f091e0c942484095868202c4053800103260d040574015868201ec00b81b903f20ac400a81210f1202c4053800104920cac0c3826b05f6103411a843903920252124c34103271134124401583721e240fc80f900f606e40428015030e10340c984bf06b6057425a419383f206e41a08187002e0214206871502aa08ec03e820904e20cac21c8093091e165c3868192802b128c00a4095812a123a158c2b1002e06e40fc8789030e02140ae8753026d0ac616181f9037212fc3c4808507460aec1588449089b09c403e4449849601f2216c07d03110a8e15182e885d71fcc35f86dd0d661b441b6880a84df082426188a5047503e613780f9077a112207cc6770892009407c8681089a10b403d82eb060e074c397867505ea123c2cc84fd0e9a05ec11083ab06a20d4c0698682889309bc07c8681089a10b403d82eb060e074c40583550cf50bae07c868105d619dc1b682c30ce9)) (q (ReplayFast.packedGroup 6 0x24a43358167032a171404b43878caa10c436940a58da602942dc873303450e1633f86a103421dca0e4c1c90703111c36c41c987020d64366849d0d8a110c34881e9097e0c941d787c90b721ccc0e481a2870713543044381888e1b641ac86cd09aa1824348437f931e1a421aec32706b90d8631083a103410d7e146835286bb0c8c01e435b8d8a0ebc17a80ba82130d4c084803e84b722a442689d706a101fe19d88d10626096c03f435988060d5e22286cc86ab218c3fe434b892219aa0d0c6eb0cfe068432a42a588fe0a94241424984922372067c34b019d00fe1b0803e86a70d6c01f435186be00fa1a7c389007d0c9e1c8803e818f031c01f40c9819200fa192c38b007d0c8e1c7803e86370f0401f4315877e00fa170c3bd007d0b561c3803e85a30e1401f42c5870600fa161c381007d0b0625189af1105080e2158202857f128c37e413f893a04fa154c20513210a1e24f8286842f1f5c36c404983fe012208fc03b023d016e154805a8083085c02042bb893e0fc205fc43d017d09761a3825c81d700b407542b5887a0b120b9c21502e50ac62c586d8855f0e7448042a190ee1b1212cc88d0d2109263f086d881e303c4366423386ae1aba113c9c70db508964c086da840b257c36241fb8bc21b320f8c6ef0cd5078644a8654837f096448341af86ba00fa0d5c43d0f19063e223818e83471b4c32a84310521061e24784910856186c1504031806225020b7c92d0cfe068c35041658e661d7c247829082ab0934204414f83661902018c967057607ec01885ef03da08120a4c6a50d3e19cc35086a30baa125c181892d0dc60e844f241478db6123c21586d68277190436e86db027619bc4e381130da2053c00781e9045201cc0438753097e0c443a3841482771bec205800e82271c6436d410183fe12ea07cc14702c9039e3cd827c80e30afc15a40018db60ebc01f83ab000212fc457835e807f17f401f40618e5a01fc00887db00e2040407340498636018413384130f7100fe024866301f21af40a4869903ae1aec35f803f0d6a044c0b78676822700fc35a86bb0092198c07c86bd02921a6435f857b0cee044c0c386b88227012433181490d3203e435e81d70d761afc01f86b50cee0b440b7854a81f31aec35f80490cc603e441686b881f31aec0a48699035600fc35a88ad091e1a9c170864d04561542024c6bb007e1ad40a48699009218d419a81b301f2165c24840f982921a6401f86b5009218d408986bb03660cd435f873b0e8204ec35e84910b3216843af874d0ac61d9c05680f90ac20f8c041413b8e7604ec10481be827700fc35a81490d321afc3a080490c6a1324263815502761af20aac1490d3200fc35a81130d7606cc19a86bf0922170c2d0856301f303e423a85e68277052434c803f0d6a044c35d81b3066a05ec25184910b42168c2b184e1044e089409d852103c2037423c83e480931a2435f86bb02921a6404f867705a201240f7815503f6193411986b882ab1aec0a48699034a1afc01f86b50d4e0ca42cb873b0e1a1d043ae80b680931aec0a486990cee069435f82d1007e1ad435e81550d4e07c419783290b860a8c2cb873b0eba01220aac6bb007e1ad40a486990d7e0b4435e8677034a1a244a08967057607b40fd864d05c206bc0aa85990e9a183c07c42298672232210ec273000907ee04485d882931ae433b86bb0292198c35f8465085e067c3fa41d18492244a0e3c2e71195069e43086f88293052401f86b50d7605ec11081c70d7a1fcc0d38447035e06ec2cc837906ee1d340798878838f00fc35a817b03f20b5435f81c70b2e1cec3ea820903a1071e24686ba835f1aec0d3848e807f1ae433b84610d7610bc01f8699034a1fd2040c2c10101055635d87ad106d052615886ba82471be42cc87650b3e1c74415857d085e10dc22288ff088211fc10e8149051d00fe35d81550d7a173c35b84450f32055435e84cf024600fc33186bb035a06bc3268635038e166a0aac6bf088e1aec0c786b88247048c35d81a70585048e35c86bf0d76048c35e859f10560b8c232842f10a1048e01f86630cee1aec0cf81fb0d7e055415786bb099e0b8c180824102460fd401e84c108aa118c02f86b682ab0b8c35d8315007e198c33b819f099e05dc427815504510c661788748862b00fc33186bb0cee067c26781fb0d1207a42e782290ad90a56267874908d608f40918294855f07a434441fb807e0abc18a41c7899e0e541cd884f073207ec0e343158d7e082424e86bb06061ae2180c3990572130217dc2150a7509be2288026845305ac35d8551091e167c4158463090500fe01f86b880db258c082403f8d761afc01f81a708ca20fc35b86890f1e08a4137864c807f1af403686bd05f6133c01f810702ba117a17dc4cf02521a22175c2f10b350ba63aa839e85c310ec35d41a78d760b8432681a70ced0b8615786770d7606940d48699002e18d2157c6630d76067c33b420b841602c2114c78f0c9a0abc31a86fb04521a9a157c6bb06660abc353859911aa1d3440f42d58d760cbc19a86a70e5e18d2166c2d30ec10b0e24782b1885e1ae2114c6bb0666003431a408186260c5c13080810079088e2c886ae81eb088c07a82288467083411942af836a0c0208bc117045105be0d2820d02de0f3c3be416f8b7216f43af84e10922) (q (ReplayFast.packedGroup 6 0x26401684d10db226bc00c84430c42065c01b85b70e9a12a434881d3072100de04c802d09a21b1436c8227088618840cb8891047e1f5434889210566118c3f4836b075600da016c0990db226bc11380090cd6067431e80190886059c3108197024a018c0028175017216dc0168891047500b63488099044e110c36c802d032e188433589af0012067431e81250032018c002816702ea02e42db809b124102e63a684a90d22074c10a823a80c7026411384430db2018c0e988710b521cec0af802d001219ac0ce863d0c42049422e809b8fd20ae405c40638c42059c00480190cd6067431e822701321b641c281250886065c09c809b007a1e1c15c82bd01ee16dc3a68691071e1c9403186ae81ef1fa405cc3ab09b9026e3ac8099803202641c2862081331884004866b033a18f43a9812103fa00640b38197047605d4002806b81360cf2000c49d098a00043484053804210f4305404582ee057c3f34019888600240b38621032e089c00c866b033a18f421e806b008a1d4c231812100a612bc02ac02100aa09cc1a0809911120a24449816b10de0b8c16b8481035e088c2c34053824207f402a8053047e087c48e80a781de02e2022c43d00420ad422e82b9057a172201bc20901d60d4a00cc037071a1884053816704ba08cc19781210012067c11384430eb207f400c816b008a19a2053c009033e089c3a980a6806f089c0048621006e067c33285cf014f19b40c78668810f008421e82ef06922224449887a80870e340b382b50c4100de113800902ce18840cb866b0d8a067431e8125006e1d4c36c846306ae08cc0438043007a1e1c17684dc8087110c01d81770086019c278836506da0d7a043c3ab12aa0c52031c345062500de3628621007200dc2e7845c808708241ac823a802b155c043801480230ed41d984c30086120a004c67d001219fc1c680110cf2089c310846500c603c41c681670c420d0402580ed046d01ae1a3878480c7100c3c981e90ce100ae232842f065e209419082d3076a0952004c67f071a004433c822702ce0084310800902420d0433e842f08ca012c3c9802b00c609340538233065e2094135806b0505029e031824d005619fc1c681670cfa004433c8621001204841138465009603c43c9842f06820084157896902f21f441aa40638cfe0e3400886790c420024090867d044e119402580f1085e018a035c06b02f100ae33f838d02ce004433c86210012048433e822708ca012c078842f0682008413980f7050611c416d832b014e2264119876d00560d941a940f78cfe0e3400886790c420024090867d044e119402580f1085e0934031c96912fe1edc39083d5024d012e217838d0682059c0108621056a10f405f8907007a0a2c13582b711aa08cc39c87e28013018c3c9867d009619fc1c68167004218840cb83411046030c004828111a6214c09c82090cfe089c232842f071a004433c88d3064a12741d784ca8013065c33f838d02ce00841a080c30c42208c03180f10cfa012c1138193007a04e41048009062225a41018574801300241344063809619fc1c68167004218840cb843d017e081c1a0882300c625aa025c04b0cfe0e3400886790c42059c12e8233065e089c07889250b3e1c742c6867c809719fc1c680110cf218840b3825d04660cbc1138021032e10f4103867d013210bc23286f302d6167c415848305c60d04411828901360872022c42f08ca1cdc3794019832e059c310838d004210f410380988023059c010862106921e2c33f8019032e011417882950f2603dc0084019871a01140b380210c420d243c58125032e089c025801902ea090c33e8011099e1b8407bc271037d012e33e83490042049406180f702ee03e4370843d016a0a24145803d048e012a07cc4cf109e100207bc151048610f426786e0808b0d240cb81670042188409280c30f16042c33e80f7029a0a24141810f044e10f41e183c50dc201140ba84cf12f203e20a6c1670c42065c17882ef000a05d4113804501f305440a6843d02b61b8426780f8821f0d24010853905120a0c0778311087a002417940f782ce00841a4862103ca1e2a015c38d0682059c010865b032e1f9419785990b3e16843a1871d0ac60e6407b83e505c60b24173810f00f21e6c01584770a7e14da087c30b049a0a0c451822681ef1f942d085630b2e1cec2cf871d0b321d0c197838d032e043c07b80c300e60c14243822707ba09542e04399865e0f7c08780c300e60c1424383210d050e5e218842f0ca90e06161844e83c3111c36a41ad82f606b40f04357887a18ca16ac1650b7107ce0f9869083930b1416a803c812f025c0e483570b9e0e021c8c2fb047d0e3e06481ca839319fc0e48621026a223c36d41c98886025c34881c907020b443ad41c983921abc1c786db026a1f5417a844a871f111c36c80970b9e0d5a1c5c19d0c790e2609b867e870b0bec348435992421a420e4c357012e111c46d86d8812f025c36d41c583d21a420c4c189031a04c40e2409783920d643668443070a1a4404b838109aa0e1a04bc44306b21b340e48097070a1a441c081e9097e0c9c191803d025e047a1c2c6d306b61aba04bc8bb093a025c09a8384870f247425c8323123d025e34886d303921abc362867f014a082410883870dce1ecc1d985730af202bc289851f0a02) (ReplayFast.packedGroup 6 0xfc21e81010d661b5c37c85990b220b4417080cf06a2031c20d8263082d040623181a70cfa277c3ef40a183de00fc1d0873d0311023612f87230dad01f62318675110e0282016c07d0d221a5434689cd088a00b4231828480fb01f435286db011a03e60d28682811b044c368407d80fa1b7c23180f9012e1884247859f0e3a111404640f9807e01f436f80f90d9a19ac279803f0d5e0b543698199093a1a8423183cd0f561fa4107810505ea204207cc05708c61b7c07c869d0d9607dc33340f9893a118c07c869f0c42048c37c82f5128d03e61e680f90b721d7c13f40f988c61eac1078621093a245447f82cb049e077a07bc49d0e0101f636f846300fa025c11a80a112d101f623186df00fa040c1d4407d80fa1a74050867a80fb040c01687d4808307bc42782d10c56010403e873c81e315f411185f5051a033e17082d106a5015e02b86ab0c421e6202ac7530962031c0e5403f80aa00fc34840c38db616d42dc851d0d4204d4473867e80d309941a382a6807f01a41c1803e80ab030c0348621007e003c26a860908c61a3c345842f13c6018c1d5816300a90186189839d118d00fe01f8695007e1a44061803f0c4201842dc875f091e1a34215868e80c301a401f806101fa127c2f54061867200fc19280e2807f030c03484a300c219bc36d86a5044a1b443648147027600fc067836501e21daa067c069055e033a078c5a309c21b6c36883b1075a1b5c21580f101ee1a0c105871103aa0212030c06900c21b1406186a1007e0ebc07c85b90a3a19ac350856f0cfd03e624e877d0cfd01860618621020203e42dc875f09220cd406180690c42123c213883d00c2061c31c40618672018207cc0f9108a040603486c10d8610ac07540f980d200fe061832501f20ce4469803f062d03e603f80cf923e033a07bc111004d03c61b487a481d30c4c13088c301d103b6063875280d301a41a2839504ae0fca034c0c3072a01a446180c311aa234c12682af001223bc074c91f039d00fe461803e8187030c157886481c703b418b40c380de03a419280f101c6030c00786df08c6018c07540f189aa0402037c39500dd03b6084825b062503ae364869b0f62028433c408f8ad21b42024c08f009101be1a1806e81c7038c36d40e9867201ba071c67f0d4208343ea85b90a3a030c0c840cf89aa12ea020c1cf0082033a061c16f032e029c05a819702de029c34840b591561a12053c1ef121101ae0d086ed0d41018e24f83af113d00ee01d8063024a01ac19f80f880d7133c0e2830080c71b1403183af00d5018e24e846300c613142db822300d70c8c04b806b0b722074348898f08a61b3436f840680d71b6c19187e907560d4c159837e80c70e7403f4055896e12ec0af835306a214ac071401986da0f4a004c0090db6002400c822d0012118c04b80190db2018c0b38621032e0ad421e8357046601ac403837306da0154362406b887a0d04369806b0d8a0494444803701de039a035c931076a0ecc2d7873303a21d8202ac125039200de02a8036807308fc0f380e68033089c00c80f10012025c23186df00d5006631080390012059c03180190086065c15a803d0242029c1bf40398186188405a806302ce00640cb8039055e039c11c84be81cf0d040108531067902d605a80c38c42059c031801900860024369839d04660c8c1ad8226816b00243108019038a1302021c4cf008616b418c859a813b131404e84c68137026c1f0876f0abe1574234874d0e76210443f826e81370b041bc87fe8087133c3f384c102ee213a004c09b03a6059c004819f0cde00640318621032e19a402180f10f1a039c1198277124a1f8c1968665024a133c2948889098203bc1404043808602d401e81670012067c33788b103e219a400c80630c42063c385866d01861234119832d046e1f8c077824b0cc902d60b38009033e19bc45881f10cd2018c0c7870b0cda030c2468233065a008421e87e3016a199201fc351115200fa04dc09b01cf059c004819f01860d5c3c640c382ce00240cf866f0032188411582af01e219a418680c3072a0c94332802d0b69030e3a484be8137059c004819f0032018c31081970466026c33680c301ce1f942468665065a04942948889050203bc01c824a81cf221400440c38012067c3008009033e167c38e86148173133c16884c08137018c3108009033e026c332812502ce128c0cb83490a522224140878d0356021e0438036813700240cf866f092e08cc1978373095616bc3af81f10919006600c806280e3084405e406380120e341c5866a809701c43a44045824a011422b4019844e012c00c80f100c6118c04cc44300d7039c369406380321b7a025c0190012067c3c680190012067c0b386210c2e012c332812506920116267804508b60ae407c404b8012067c337801901e2110c01687e9075e0d04334858d005615cc1198765064a23ec3db402d8b7220743834019801200b40cf860102ce00641ab82328033059c21e8009005a067c0b382f7071a00643108197006e049409086690096199201bc34100420cf403580c3000a0a040768206805b089c004866b033a18f400c844302ce18840cb80990db200b436284d1006e046c002817508c60dac03185a90e761fa444883ab01d203ac159835280c71b644d784a90d22074c17d823c806f)))) (q (q (ReplayFast.packedGroup 6 0xeac00484910b2e1cec42285990a260084015812f06ba017c3248686805701040228043066201341d580090922165c39d88450b3e20ac2cc874308c604f4010802d0442019434389cd0216004417383d1087a01fc20c824d00561d44185407f805a0884221875308fe034408e4065805a032402f84af023e0d7202fc02d03d20d4407684be809b00243f68490808b010433286370012010c19880650d51010e115802180421a34022802d001a0084022804100121bdc2cb873b0d161fa41d780430d0e0cbc4234043864a0cec0714021805a011400680430cf6010436082ab008a027c00480210bc626d44f18597076a0ecc38681848043010436082ab005a013401084bd093a043a010c02d037a07a419284bf004201fc22d817702ba054c084842705a9013636086df00c5010e0228041005a010c0068435005a00244da85990eca210c026810700be1274054816880bf165c39d8599001210d408d8110809b10d400489b50b321d9417b843700bd010e022802d001a10d4016804100121bdc2cc85970afa1cec0268043097a020407b865a8103010437b85990eca0204026849d01531bdc2cc85970e760bfc43f80a8809b1bdc2cc87650b2e1cec4228080808f01343214045808e1a340208047008a17e437b85970e761a2c3f483b5075e273417f8599015302a42a38102808f011c02285f90bc6010401680fd055607ec24a85970e7602e43d540fd808e00b402285f90dee165c39d80e98faa02e6104892881031734383405f8dee165c39d85990afa193c24e87e90eee23fc17f83af04a1011e02285e3136a16643b285130bf200b402f8107010218e433380470ca102062f180f7061a1e6202fc0450bc626d42cc87650b2e1cec2be80411086178c02f82ab03f6138c05c405f8082210c4228042809b22c408a8668808b017c020804506620134346859f0e3a10d43d9868e80bf00b402f81b7008a012a02fc041008a017c34580e90d0d017e24e8041001201141988491005a12f407e85990b2e1cec3f483b30102048c300866700be040c2a1809c8247010402283310012124401684bd01fa1b7c07b810f80561b2a07ec6c10cca10d408740818662002424885970e76211404040e98dbe1a342f2868e81030cc400484910b32144c35480090b9618da025c02d03f21cf43c440458082011419681fb01ca002437b85970e760204192804b01c5020602080090dbe118c0c388450b3e14243614045808a0204192833901c5020604080e5805a0abc0274081808a010400484910b2e1cec07e87e8808b00b402281eb10a60ce40404045808a02e6192804a808b010400486df0089012e19c80e9062d0116231806310d5010e1928126808300b42e78041008a0cb402586b3066619040218659005a003433786d1088a0be425080b91399010e021802c808300b42e786df008a0cb401684cf08c6012c07280410012123c2cf859710561cec091812513c604ac1d585ad07f5048e004848f0b321d9409c8107066618ec31481150c590106072804b0082273a072c045065a00b4021812300121b7c022804b091e165c39d802d027212f419980e50c4618ea091c02d03f206dc091892b109d04e634383330c5d012e022832d009504ae23187e90faa0eac10483ff04820b8c4524107820e1aaa05cc02d03d2049426782d101720bac2cd845b05de0bec471404b872a00b42678363009612da022c02d0b9e01143688445086a01bc09580090f8504ae0208694808b01bc0228009092216642b486ab0d1a12742eb802d03d2133c16884ba820f12f44c2404580de0104346806f0082041c49285990d0e0bd4083849f101d010601684cf008205f2021c0450085041e01682d1020d049e3f4877707560d7a084c7e90faa0eac1048353036212d2020c39b005a133c020810880df236c1ca83370626093401684cf02fa01bc00488ee8247041c01640cf89421aa406786c28237128438040c38ae21b4a03ec6ad133e192a02bc675065e19e201fc8ad06c21fc2016c03f0da600b426a80570d2200b436281290192030c3354057807e025c36686df0f8e00b4007803f08c604d43d5403f805a00fc02b80eb00fa1a5c3f1869e80fb00fc016805701d601f4443842f065219f203ec03f005a015c03e40eb8d360a8449d867880af165c39d8057005a003c23184d501d6211406489cd050903ae016859f0e3a0a844c84057805a00fc36f8057091a03ac089c697065e1a6a075c6df00fb003c07587e500f9015e016803f00ae1a5c34d832f0255015e2cb873b005a003c2c9802d001e046c23185970e761b7c02b832f09c6165c39d859f0e3a166424e874105fe02c405485430a7e040c365826d0ff9040e2be876502261eda02bc03f13aa040c02b411b8b3e1c7436f899082270a3c3bb4111908a199207bc0f70b31043e2cc87270e0104260f784b8819324741c383270ea50286064831b06a100b601686d3026a1b6c01f8097093a1f5407885b680d71ab433488f50c7500b605082d900d600b434a8009139a0c0c347406b85b21a5403589cd08c6131c2dc875f0df20422016c02d0142273416c803f074205bc34a810b88c6131c2dc875f091e12444438333060618ea084c65313be1cfc46c4101905a1be2067c2f510d9028601680cf0012028403540cf819e04044c640cf805a) (q (ReplayFast.packedGroup 6 0x88404f802302160024025813d017a22c40f886650cd2278c2478071021216642cf87431056071c00882e307a2014c0178357049a03cc06c830b0cc102f6110809f0046029c0858009037a04f405e88a70d860a84084848f0412167c2cb802d10561cec0108299028a0a92010c085023a008424140bd8216088404f8023001201c424885990e9a0b042d085630b2e1cec025809f04420d5c25e8373022e03b405e407180960cbc1ab84bc80471974038802281bf042403f40718d16042c00480df0ce21244347859f0b2e16842178465021220ac39d8563005a071c03840df8012012c1ab825880af19cc06f805701d104de1b6821a825f14543af8181069500be0178812825717cc034c74d0afa2054034836506bd04a609b867c824f0b3408240c1805a030207dc0fb0425044e19781130cc20a74040412390ce0732056c04b019d02761d980ac8043008404e40198042006204dc0210135000600081e0823f008438d411b80020ac208cc0010291045e01082a2822b00843a540d38042034a048c02101210446000819a821f00840dd410b8002062a084c021060500ce0108032820f008418740ab800202aa081c0010ba103f6000824481ef00042ea4035804200d207ac021060d03c6000829e81df008419040ed80422382074c02110d1039601082be81c7000410b40db80021e4a06bc00107ad0356000845881a300843a240cf800208b2064c0210edd0316010858e817f008417f40b980421d72057c021091102a600084d2814f000426840a580021a0204cc0010db1025e00086a2811f0004336408d800218fa040c0010d6101fe00086d480fb0004363407980021b72037c0010d9d01a6010844080cb000432b406381ea045a025c00100961b3c030c6cb031e1b4202fc0010d9e212c3604055800226fa028c021091e165c39d828701060764100404d800226f2025c0010aa501162cc85970eca15f439d80010d9e09243bb87e90faa0b3c14d80ff03e9010e010845106de06ea020c69b0cf2083406b403b8042046201bc02103b60df403c8182805b00840ed830701b608ba015c021101d008e0008692804326bc000c02d0002173c01d400180020084022802280430084348802100461abc36280010db6159406280370056019201bc49d06ce0ebc2ca88f68047008404b86cd00021b6c34880230bc600b43e380e8800300ec01086db006e1b14011865508c601043f48001075e0c92020c5b90e6617dc369403b8042008c32a86cd0bc610dc2b38731052100de010866b0db60024357867f0046195404b86d3034602941cb81990ae615e410880af0a26142c27385c50285008e01180e5004200b401181b7002e012c3484023804200b401184cf03e6008401b86d300461b6c24e80970d9a03c410c403780de008e01180210db6118c04b866b005a010c21e8041037a00ec1a082b5007a048411b80ef006d0106010869100421b1436d849d0d5e19fc31e804100be0eac3f4861d0b71010e1ab802380421b3436d846300461abc24e866b00121b4c36f870104f9010617a82928047008436686db08c600b436f82af0e92008c1928099097d008e36984670d89008601080230cb2014402082970876013424640238042010c01680230f1e1a52028c043008a008a021c0410042010c14b808e808700840168023008619040dc80508087008402080430d9101460538694809b167c38e804c80470084004804100460a5c248859f0e3a0232011c0210046027c34a84a30275008e010866f00821b2432088bd0b3e1c740118659009b17dc36b402380820084364866f0c8222f42cc85130d06008c2e286b280470d5c0114043866a023a011c0210da210d440189d08043008c010800d005900ae01681b90e0a114c191898e8043002402680210056010c2dc875f11b21244197864a808700844e7802b009a01040108023005a088402883650086015c197807c80870024248859f0e3a012402a804300bb10ec217865280ab190c2fb86688087124424e82a305fe167c38e85990a26027c02183a480a30104028404380861e4403c8944808716842b185990a260f9402e807901aa05fa015c02b00430024026804300460084020802d00aa0ad41ae80610b721d7c24882e5091d01863f483ab06820d441a9886f08e208dc05f805280a3010c028802080ab002402180230042010401682b506ba01542cb873b0d160146028898e80ab1be4361405181921f541048054809b010c0108023064a22fa021c04300120134231884500c616e44758886809b00240218041019d010e02180090056008c010806904ca118c02880628057010410289b50b3e1c7415440238042010401585f900460cc4248859f0b2e1c7439d804d00c2273c032c02d03f204a402582310396031c2ad875306ba263a030c8450551013602080230056118c024804d008f011c32d404d866217e4248859f0e3a1664289804d0e4619f2026c5c50e3e18ea024c07d0ce9008e0108023008b07fc01681f9009212fa011c02100460c9446a40238056008c0108041008a16e43af82650672018421389b4808b118c42286790c9e0454361402b804200b401581f906e900ae00480210082011402183310922165c39d8845009a0eac02f865d10aa00aa02fc05f00ca04bc1ae402b808201140218331009a) (ReplayFast.packedGroup 6 0x1de378800080eb24a400040738e0a0002027c04f000101c618f800080db055c000406b93320002034c1ed0001016e3c7800080b30634000405783c60002029c13300010146098800080630004044800d00622344376836501210056000833f0112259c00a82670381012e212820d13be10cc32240298c9610cc3564007800e16643a687250e1e0bd41b687430b2e1cec3af869f0096034c03a8029077202c429181dc8097001c34b869f01e60bd403a80d301b20ee4184805b016100ae368874d0eca111c0ac802a808f0b841a9400d801a000201cc03501ee06cc08140178072005c4e7402580821e5c0da807a802f005c012404381b606a40814017802e0002020c065036a023201dc097034a029201cc0b500a500de07c86a4806b053c35240338c7606cc34f403180620002016c659036a1902012c0530c5e06a4338400585760012011c77b010a0f9a010c31d091d007e0008089068e232200cc74d10be004600380f28017109c3194009869e2402003c17b0003000400380990cd61a841c486da800f000400380790cde1b5c3528683085e21ca003c0010c42001c1e680230016004400c80010c42002c0118007079a04a40eb80010c421194217888b021200244f180f50b3e0dec1be871d01c2107a00cc0010c421a7c3398697085e007c01a401185ee0004310800b0046012c00383cd0022002433e812d00e608a2004c1d700021884217888b01ea16643a6800908a214ca008c0010c4200440054009885e0022008c18f0d3d002602880c0800f00040858007013219ac35085f10da6119433f8135021a04b43d5854b00e60bf428883650d5e234431e40078216000431080230016001c075875f0081001e08580010c42008c005800900ae044c248875f000e004434f400b800203f406f40098012002a008c10901de03fc24885990e9a165c39d801080130004310804680030024000401380321aba000c0010da6004c1cb802d0d5e1b6c012802105ea1b6c232811480430004232809905c2111c0954013800200b435786d3004a19ac04c80210c7a111c36d8465079a0264019867f05c201a428d85730b6e004c093895c80670bd436d809900660edc1dc80b1010e03142d44021800200b40678021004900ce17a80bb0db500b600080cf0da6009436d809900660e5c1c0802d02ca0162019c00106ae033a017c02d10b61ea2016c6e7069a02bc13a4027888e0daa012c001004a1a4436d86d308ca029c362866b0132009c31e802d0d5e0dcc03b867f038620bc3ef81d30412048c11f402d804e000434886db0da61194056867f0fbe0824000866b013208a413280731186234c1b28613105d009e00080250da60e5c36d8465015a1b1433580990cfe1f7c10880270d5e11943ee8465005e216c043402780021b4c1cb80010cd6026411488bf00e60d9441781db0f22111c40c40258002009c35780250c7a0cc433f8001013219ac362837300ee00dc36d86d3015a100c01680ed025e16ba016c085012600bc28685b90a9e094c1854025837a00043628099004e1abc1b986db0da6119405380ad056a1a44012829908a200f40338121041200e2012c001013219ac36d86c50da6009c357867f005a00dc04f8221004a16a439d8085005d009601b837308ca021c27d808308f600bc2dc851d0066009404e80c880670ed416e809a805f0fb4019402d806e04f42328221005a161c2db802e805b11943a68087005a1f74019c107016100b610887de804f0d5c056401f891e10742cc85970e9a1cec3868087006602c2008c2c1017e02c43078084800b1074021802680030004055807f085e00243fa400180120004334818f0cdd000600080050cfa1b5c00f894300220004002804b06ae1ab4010808f0c75007e2478043083a00b42cb873b0e1a00cc45040058002088421786f9008616642cb874d0e1a047c00282790d0602140c8852701f5001637c85990e9a047c2cb873b085e010c232841d12ba0ee4013400180220f34050867d0dae001403886530b3e165c21d882b0e761c3401986d70fd20004036400581421b5c0258011079a088409e8005070218ec03586ad066601dc0ed852d0b32165c2d0874d0e76140c04384e50a0a00ec00f400580a6012c00881bd067e00140104035821210bc23289e301fe1be42cb873b0b3e1c7401a40a18df2166400882e1031e097c2238068811f0bd409b408781da03440424035806a0412038c8d90df2194a029c1a70d1d011e1ab804a804306f4092843d010e039a002c2e1024a0b0c00a80a107f20d4c0b982d700090046010807f0022046c379859f0e3a01fc21780ab084100860058011071a042c0108023916207c43fa86688043042c09e8011071a088401188a70d860a844f186f9021203fc2cf8597005a20ac39d802108a2010c0364023821604f4008838d0442008c03884910b32165c3a6873b058202fc023867d07da183c45040478922165c39d859f105610bc232802e8047042c09e8023117a16642cf85970d1e1d34415873b085e1194160802f838e0082008c011005e023c0d6807f0df2167c38e807f072e1c4a017c0110017059c085802f114e1b0c327800b0df100be0238167005e19f432988d9087600b42cb873b07da02fc450845106ee043a017c167020100460048011015601fc21787f48023))) (q (ReplayFast.packedGroup 5 0xd5c00488d3045200041b284430346205c2b940078006001435783730f3e019a002c0990007002c003800300ba005c0288005001a01a439e806a801b000c213826300ed002e003800b0005001e36f8003800e01e4002808d00fe000c04b81b301fa0422001c007000a000c00b805b0082019403c808d014a01542bc871d0a16147c2cf848d032a028c0a04007800e00140b780070006005c002805b0bf1001e0b8848f0b2e1cec3ea800704120032003c18f13bd000e0028007011a000c040833301c5000e003806f001e01fc002808d012e06cc00186f6801f001c00a80790156003c1e681110022013c1c98084802b001c0028079003200540328041008a236200cc00700f2001408d804509190056161804f010a0cb40714011800e0014020807f0a2e01ba007c007000a046c271807c801b01d400b4007800e111c030800d0042024441e80dd0b32167c2cb87650afa20ac39d840504f600440418541001e118c3f4813f05361ca2007c65900361b5a006c005004a00b2003c005000e111c01c879900c1001e1108017000e12f4006800500850036223848f021e16641be837b0031001e2238007001a0182003c447000a013c02180070011003600287c5065a003401a856b00650036087848f06ca16640aa8312800f043c24783650b3202143b2874d066e101c02f4005800a01fc002800d01fa01e401d8108800b007c002807b00b9001600b800f003e001400a800d00561bb4087848f06ca16643a6885f03a6001c1b68048800f0cfc1708029008e0d4405483fb0566031c039803d0166014c02c40058056017400b800d001e007c2218029013e005401586ed006203d4247859f09be008c228800703b2024c273801d000a1dec32c4005891e165c39d8004800f003400386a480471a5c32581d908a2008a018c00d0dda003c1e6809f06da0dbc1b880f1094a19d43258887127605b42d1809509c2141c031402b80f6007a014c0a900520b140e4806900a60332014c2e1067e011c1a883fb07ee031c156806900e600f4059805300da058200fc01f0062013436f800d01ae036c1b68028803f003402686df01b6007c014c10f034a03dc01b401f801e036c01880d70dbe003405482e1002e0cfc1b2804707ee0ab403482df023224ec2cc859f0b2e1c7439d814b019600aa007c08b003e003400786ed0052123c2cf80490e3a0aa4223842280530224006800f0116007c150804b00521094163832f007e0dcc2cb81170e761c3405c8086811701ec044401f803e022601880d701aa0dcc19780e4810f027c0d2820d016d00c602680308003022c000408585d2000203dc3a10001) (q (ReplayFast.packedGroup 2 0xc06740018006001436986db08ca033c0008007072e00ba003c003000a111c1ab80128003000c00086d3019e0b840038009087a01c2004c003000a1b6c23283970255001e22380048003001400186d30db61194362802700061b1436986db000200140018465088e1a4402b80068003000c00280cf04ca) (ReplayFast.packedGroup 1 0x1400186d308c2111c00386af00021b6c09a806709e20d941b9836d051a011c36240078006001c00483570ca900260028003088e000406186a0800f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2465757 : (runProg 6 (evenMask 217) (s2465757,get4 s2465757 0) p2465757).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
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
  intro h17 h21 h53 h56 h58 h64 h100 h107 h120 h123
  have u17 := posOk (f:=f) (i:=17) ((cell (p:=z) (x:=16) (s:=0) (by decide) (by decide)).mpr h17)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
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
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u124 := (R u123 (R u121 (R u107 Z3028 107) 121) 123)
  have u127 := (R u123 (R u121 (R u107 Z3037 107) 121) 123)
  have u115 := (R u123 (R u121 (R u107 Z3039 107) 121) 123)
  have u91 := (R u123 (R u121 (R u107 Z3041 107) 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2465757 := ⟨⟨⟨⟨⟨(R u65 Z21 65),Z1526,Z2487,Z3982⟩,⟨Z454,(R u100 Z1846 100),(R (R u56 Z2883 56) u64 64),(R Z4075 u91 91)⟩,⟨(R u71 Z714 71),Z2128,Z3425,(R u71 Z714 71)⟩,⟨(R (R (R Z1293 u18 18) u25 25) u58 58),Z2356,Z3806,(R (R (R Z1293 u18 18) u25 25) u58 58)⟩⟩,⟨⟨(R u100 Z187 100),Z1587,(R (R (R Z2616 u19 19) u49 49) u59 59),(R Z4010 u124 124)⟩,⟨Z528,(R u6 Z1918 6),(R u57 (R u53 Z3122 53) 57),(R Z4099 u124 124)⟩,⟨Z777,(R u123 (R u107 Z2206 107) 123),Z3598,Z777⟩,⟨Z1380,Z2376,Z3863,Z1380⟩⟩,⟨⟨(R u7 Z287 7),Z1637,(R u53 (R Z2721 u49 49) 53),(R Z4031 u127 127)⟩,⟨Z578,Z1952,(R Z3210 u122 122),Z4140⟩,⟨(R (R Z975 u18 18) u19 19),(R u107 (R u100 Z2258 100) 107),Z3661,(R (R Z975 u18 18) u19 19)⟩,⟨(R (R Z1424 u91 91) u124 124),Z2412,Z3904,(R (R Z1424 u91 91) u124 124)⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u100 Z1730 100),(R u56 (R u53 Z2807 53) 56),Z4052⟩,⟨(R u70 Z664 70),Z2005,Z3339,(R u70 Z664 70)⟩,⟨(R Z1105 u85 85),(R (R Z2327 u105 105) u125 125),Z3760,(R Z1105 u85 85)⟩,⟨(R (R Z1506 u22 22) u29 29),(R Z2459 u64 64),Z3946,(R (R Z1506 u22 22) u29 29)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1534,(R (R Z2564 u18 18) u49 49),(R Z3986 u91 91)⟩,⟨Z463,(R u100 Z1850 100),(R (R (R u57 (R (R Z2929 u25 25) u49 49) 57) u58 58) u59 59),(R Z4081 u29 29)⟩,⟨(R u71 Z727 71),(R Z2142 u58 58),Z3512,(R u71 Z727 71)⟩,⟨(R (R Z1318 u89 89) u122 122),Z2360,Z3828,(R (R Z1318 u89 89) u122 122)⟩⟩,⟨⟨(R u6 Z262 6),(R Z1613 u64 64),(R u56 Z2648 56),Z4015⟩,⟨Z555,(R u6 Z1924 6),(R (R Z3180 u58 58) u64 64),Z4115⟩,⟨Z787,(R u123 (R u107 Z2216 107) 123),Z3613,Z787⟩,⟨Z1385,Z2381,Z3873,Z1385⟩⟩,⟨⟨(R u71 Z303 71),(R u65 Z1673 65),(R u53 Z2758 53),Z4035⟩,⟨Z622,(R u7 Z1967 7),(R (R Z3234 u59 59) u64 64),(R Z4146 u127 127)⟩,⟨Z993,(R u100 Z2267 100),Z3689,Z993⟩,⟨(R (R (R Z1476 u85 85) u89 89) u125 125),(R u107 Z2421 107),(R Z3912 u29 29),(R (R (R Z1476 u85 85) u89 89) u125 125)⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z1744,(R u56 Z2814 56),(R Z4057 u115 115)⟩,⟨(R u70 Z673 70),(R Z2033 u36 36),Z3372,(R u70 Z673 70)⟩,⟨(R Z1158 u85 85),Z2331,Z3776,(R Z1158 u85 85)⟩,⟨Z1511,Z2463,Z3954,Z1511⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z1553,Z2583,Z3994⟩,⟨Z472,Z1883,(R (R (R Z3075 u58 58) u59 59) u64 64),(R (R Z4087 u29 29) u124 124)⟩,⟨Z755,Z2161,Z3563,Z755⟩,⟨(R (R (R Z1344 u19 19) u25 25) u59 59),Z2365,Z3835,(R (R (R Z1344 u19 19) u25 25) u59 59)⟩⟩,⟨⟨(R u70 Z273 70),Z1620,(R u56 Z2654 56),Z4019⟩,⟨Z564,(R u70 Z1940 70),Z3199,Z4121⟩,⟨Z886,Z2236,Z3620,Z886⟩,⟨Z1393,Z2386,Z3877,Z1393⟩⟩,⟨⟨(R u71 Z311 71),(R (R (R Z1715 u2 2) u33 33) u36 36),(R u56 Z2767 56),Z4041⟩,⟨Z633,(R u7 Z1974 7),(R (R (R Z3311 u120 120) u124 124) u127 127),(R Z4152 u127 127)⟩,⟨Z1002,Z2297,Z3733,Z1002⟩,⟨(R (R (R Z1480 u85 85) u89 89) u125 125),Z2437,Z3924,(R (R (R Z1480 u85 85) u89 89) u125 125)⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R u107 (R u100 Z1774 100) 107),(R (R (R (R Z2853 u115 115) u117 117) u120 120) u127 127),(R (R Z4063 u29 29) u91 91)⟩,⟨(R u70 Z679 70),(R u100 Z2048 100),Z3378,(R u70 Z679 70)⟩,⟨Z1190,Z2339,Z3784,Z1190⟩,⟨Z1516,Z2473,Z3966,Z1516⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z1582 u91 91) u127 127),(R Z2590 u113 113),Z4002⟩,⟨(R u107 Z504 107),Z1905,(R u57 (R u53 Z3110 53) 57),Z4093⟩,⟨Z763,(R (R Z2167 u105 105) u122 122),Z3572,Z763⟩,⟨Z1376,Z2369,Z3859,Z1376⟩⟩,⟨⟨(R u70 Z278 70),Z1629,Z2662,Z4025⟩,⟨Z574,(R u70 Z1947 70),(R (R Z3206 u122 122) u125 125),(R Z4134 u115 115)⟩,⟨(R Z896 u81 81),(R u107 (R u100 Z2251 100) 107),Z3642,(R Z896 u81 81)⟩,⟨Z1413,Z2398,Z3883,Z1413⟩⟩,⟨⟨Z315,(R u100 Z1722 100),(R (R Z2801 u117 117) u120 120),(R Z4047 u127 127)⟩,⟨(R u6 Z650 6),(R u71 Z1991 71),Z3328,(R Z4165 u124 124)⟩,⟨(R u70 Z1099 70),Z2317,Z3756,(R u70 Z1099 70)⟩,⟨Z1497,Z2446,Z3936,Z1497⟩⟩,⟨⟨Z440,(R u100 Z1837 100),(R u56 Z2869 56),(R Z4069 u91 91)⟩,⟨(R u7 Z700 7),Z2121,Z3385,(R u7 Z700 7)⟩,⟨(R Z1212 u120 120),Z2345,Z3792,(R Z1212 u120 120)⟩,⟨Z1520,Z2483,(R Z3978 u127 127),Z1520⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1528,Z2541,Z3983⟩,⟨Z457,(R u100 Z1847 100),(R (R u56 Z2884 56) u64 64),(R (R Z4076 u91 91) u127 127)⟩,⟨(R u71 Z721 71),(R Z2138 u58 58),Z3437,(R u71 Z721 71)⟩,⟨(R (R Z1295 u18 18) u58 58),Z2357,Z3823,(R (R Z1295 u18 18) u58 58)⟩⟩,⟨⟨Z188,(R Z1609 u64 64),(R (R (R Z2618 u19 19) u49 49) u59 59),Z4012⟩,⟨Z536,(R u6 Z1920 6),Z3158,Z4100⟩,⟨Z781,(R u123 (R u107 Z2213 107) 123),Z3599,Z781⟩,⟨Z1381,Z2377,Z3864,Z1381⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23),Z1638,Z2753,Z4032⟩,⟨Z579,Z1958,Z3231,(R Z4141 u115 115)⟩,⟨(R Z977 u18 18),(R u100 Z2260 100),Z3663,(R Z977 u18 18)⟩,⟨(R (R Z1425 u91 91) u124 124),(R u107 Z2413 107),Z3906,(R (R Z1425 u91 91) u124 124)⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u100 Z1731 100),(R u56 (R u53 Z2808 53) 56),Z4054⟩,⟨(R u70 Z667 70),Z2011,Z3341,(R u70 Z667 70)⟩,⟨(R u71 Z1142 71),(R (R Z2328 u105 105) u125 125),Z3762,(R u71 Z1142 71)⟩,⟨Z1508,(R Z2460 u64 64),Z3948,Z1508⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z1540,(R (R (R Z2565 u18 18) u49 49) u58 58),(R Z3988 u29 29)⟩,⟨Z466,(R u100 Z1851 100),Z3072,(R Z4082 u29 29)⟩,⟨(R u71 Z729 71),(R Z2143 u58 58),Z3515,(R u71 Z729 71)⟩,⟨(R (R Z1319 u89 89) u122 122),Z2361,Z3829,(R (R Z1319 u89 89) u122 122)⟩⟩,⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22),Z1614,Z2649,Z4016⟩,⟨Z556,(R u6 Z1925 6),(R (R Z3181 u58 58) u64 64),Z4116⟩,⟨Z789,(R u107 (R Z2218 u105 105) 107),Z3614,Z789⟩,⟨Z1388,Z2382,Z3874,Z1388⟩⟩,⟨⟨(R u71 Z308 71),(R (R Z1687 u105 105) u113 113),(R u53 Z2761 53),Z4037⟩,⟨Z625,(R u7 Z1968 7),(R Z3235 u64 64),(R Z4147 u115 115)⟩,⟨Z995,Z2276,Z3707,Z995⟩,⟨(R (R Z1477 u89 89) u125 125),(R Z2432 u127 127),Z3914,(R (R Z1477 u89 89) u125 125)⟩⟩,⟨⟨(R u65 Z396 65),Z1746,(R u53 Z2817 53),(R Z4060 u124 124)⟩,⟨(R u70 Z674 70),(R u100 Z2038 100),Z3373,(R u70 Z674 70)⟩,⟨Z1163,Z2332,Z3778,Z1163⟩,⟨Z1512,Z2464,Z3958,Z1512⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z1558 u23 23) u29 29),Z2586,Z3998⟩,⟨Z474,Z1889,(R (R Z3076 u58 58) u59 59),(R Z4088 u29 29)⟩,⟨Z758,(R (R Z2164 u105 105) u122 122),Z3564,Z758⟩,⟨(R (R Z1345 u25 25) u59 59),Z2366,Z3837,(R (R Z1345 u25 25) u59 59)⟩⟩,⟨⟨(R u70 Z275 70),Z1622,Z2656,Z4021⟩,⟨Z565,(R u70 Z1941 70),Z3200,(R Z4122 u127 127)⟩,⟨Z889,Z2239,Z3632,Z889⟩,⟨Z1394,Z2390,Z3880,Z1394⟩⟩,⟨⟨(R u71 Z312 71),(R (R (R Z1716 u2 2) u33 33) u36 36),Z2796,(R Z4042 u115 115)⟩,⟨(R u6 Z641 6),(R u7 Z1976 7),(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R Z4155 u115 115) u124 124)⟩,⟨Z1003,Z2299,Z3735,Z1003⟩,⟨Z1481,Z2439,Z3926,Z1481⟩⟩,⟨⟨Z421,(R u107 (R u100 Z1777 100) 107),(R (R (R (R Z2854 u115 115) u117 117) u120 120) u127 127),(R Z4064 u91 91)⟩,⟨Z682,(R Z2061 u120 120),Z3380,Z682⟩,⟨Z1191,Z2341,Z3786,Z1191⟩,⟨Z1517,Z2475,(R Z3968 u115 115),Z1517⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z1583 u91 91) u127 127),(R (R Z2591 u113 113) u122 122),(R Z4003 u115 115)⟩,⟨(R u107 Z507 107),(R u6 Z1912 6),(R u57 Z3111 57),Z4094⟩,⟨Z771,(R (R Z2168 u105 105) u122 122),Z3574,Z771⟩,⟨Z1377,Z2371,Z3860,Z1377⟩⟩,⟨⟨(R u70 Z279 70),Z1634,(R u56 Z2665 56),(R Z4026 u115 115)⟩,⟨Z575,(R u70 Z1949 70),(R (R Z3207 u122 122) u125 125),(R Z4137 u124 124)⟩,⟨(R (R (R Z950 u81 81) u91 91) u115 115),(R u107 Z2253 107),Z3644,(R (R (R Z950 u81 81) u91 91) u115 115)⟩,⟨Z1415,(R Z2404 u43 43),Z3884,Z1415⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1724,(R (R Z2802 u117 117) u120 120),(R Z4048 u91 91)⟩,⟨(R u6 Z651 6),(R u71 Z1993 71),Z3331,(R (R Z4166 u124 124) u127 127)⟩,⟨(R u70 Z1100 70),(R (R Z2323 u105 105) u125 125),Z3757,(R u70 Z1100 70)⟩,⟨Z1500,Z2448,(R Z3938 u127 127),Z1500⟩⟩,⟨⟨Z448,(R u100 Z1839 100),(R u56 Z2871 56),(R Z4070 u91 91)⟩,⟨(R u7 Z703 7),Z2122,Z3386,(R u7 Z703 7)⟩,⟨Z1269,Z2346,Z3801,Z1269⟩,⟨Z1522,Z2484,Z3979,Z1522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1531,(R (R Z2562 u49 49) u58 58),Z3984⟩,⟨Z459,(R u100 Z1848 100),(R (R u56 Z2885 56) u64 64),(R Z4077 u29 29)⟩,⟨(R u71 Z723 71),(R Z2140 u58 58),Z3470,(R u71 Z723 71)⟩,⟨Z1312,Z2358,Z3826,Z1312⟩⟩,⟨⟨(R u6 Z255 6),(R Z1610 u64 64),(R (R (R Z2620 u19 19) u49 49) u59 59),(R Z4013 u127 127)⟩,⟨Z553,(R u6 Z1921 6),Z3178,(R Z4101 u127 127)⟩,⟨Z784,(R u107 Z2214 107),Z3602,Z784⟩,⟨Z1382,Z2378,Z3866,Z1382⟩⟩,⟨⟨(R u71 Z301 71),Z1639,(R u56 (R u53 Z2754 53) 56),(R Z4033 u91 91)⟩,⟨Z580,(R u7 Z1962 7),(R (R Z3232 u59 59) u64 64),(R Z4144 u124 124)⟩,⟨Z981,Z2262,Z3668,Z981⟩,⟨(R (R Z1426 u91 91) u124 124),(R u107 Z2415 107),Z3908,(R (R Z1426 u91 91) u124 124)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u100 Z1733 100),(R u56 Z2811 56),Z4055⟩,⟨(R u70 Z668 70),(R u56 Z2019 56),Z3352,(R u70 Z668 70)⟩,⟨(R u71 Z1144 71),Z2329,Z3763,(R u71 Z1144 71)⟩,⟨Z1509,(R Z2461 u64 64),(R Z3950 u91 91),Z1509⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z1541,Z2579,Z3989⟩,⟨Z468,Z1852,(R (R (R Z3073 u58 58) u59 59) u64 64),(R Z4083 u29 29)⟩,⟨(R u71 Z732 71),Z2154,Z3546,(R u71 Z732 71)⟩,⟨(R (R Z1320 u89 89) u122 122),Z2362,Z3830,(R (R Z1320 u89 89) u122 122)⟩⟩,⟨⟨(R u70 Z271 70),Z1617,Z2651,(R Z4017 u91 91)⟩,⟨Z558,(R u70 Z1935 70),(R (R Z3184 u58 58) u64 64),(R Z4117 u115 115)⟩,⟨Z882,Z2223,Z3616,Z882⟩,⟨Z1390,Z2384,Z3875,Z1390⟩⟩,⟨⟨(R u71 Z309 71),Z1693,(R u56 Z2764 56),Z4039⟩,⟨(R Z627 u69 69),(R u7 Z1971 7),(R (R Z3236 u59 59) u64 64),(R Z4150 u124 124)⟩,⟨Z998,Z2277,Z3708,Z998⟩,⟨(R (R Z1478 u85 85) u125 125),Z2435,Z3918,(R (R Z1478 u85 85) u125 125)⟩⟩,⟨⟨(R u65 Z399 65),(R (R (R (R Z1768 u3 3) u33 33) u36 36) u43 43),(R u53 Z2820 53),Z4061⟩,⟨(R u70 Z676 70),Z2039,Z3375,(R u70 Z676 70)⟩,⟨(R u56 Z1181 56),Z2335,Z3780,(R u56 Z1181 56)⟩,⟨Z1513,Z2467,Z3962,Z1513⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z1562,(R (R Z2588 u113 113) u122 122),Z4000⟩,⟨Z480,(R (R Z1901 u69 69) u117 117),(R (R Z3078 u58 58) u64 64),(R (R Z4089 u29 29) u127 127)⟩,⟨Z760,(R Z2165 u105 105),Z3566,Z760⟩,⟨(R (R (R Z1346 u19 19) u25 25) u59 59),Z2367,Z3854,(R (R (R Z1346 u19 19) u25 25) u59 59)⟩⟩,⟨⟨(R u70 Z276 70),Z1623,(R u56 Z2658 56),Z4023⟩,⟨Z567,(R u70 Z1944 70),Z3204,Z4132⟩,⟨(R Z892 u81 81),Z2242,Z3633,(R Z892 u81 81)⟩,⟨Z1395,Z2392,Z3881,Z1395⟩⟩,⟨⟨(R u71 Z313 71),(R u100 Z1720 100),Z2797,(R Z4045 u124 124)⟩,⟨(R u6 Z647 6),(R u7 Z1978 7),(R (R (R Z3315 u120 120) u124 124) u127 127),(R Z4156 u115 115)⟩,⟨(R u70 Z1095 70),Z2306,Z3737,(R u70 Z1095 70)⟩,⟨Z1493,Z2440,(R Z3928 u115 115),Z1493⟩⟩,⟨⟨Z434,(R u100 Z1828 100),(R u56 Z2860 56),(R Z4066 u91 91)⟩,⟨(R u7 Z694 7),(R u57 Z2070 57),Z3382,(R u7 Z694 7)⟩,⟨Z1194,Z2342,Z3787,Z1194⟩,⟨Z1518,Z2476,(R Z3974 u124 124),Z1518⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u36 36),(R (R Z1585 u91 91) u127 127),(R (R Z2592 u113 113) u122 122),(R Z4004 u115 115)⟩,⟨(R Z521 u91 91),(R u6 Z1914 6),(R u57 (R u53 Z3116 53) 57),Z4095⟩,⟨Z772,(R u123 (R u107 Z2202 107) 123),Z3575,Z772⟩,⟨Z1378,Z2372,Z3861,Z1378⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1635,(R u100 Z2689 100),(R Z4029 u124 124)⟩,⟨Z576,(R u70 Z1950 70),(R Z3208 u125 125),Z4138⟩,⟨Z951,(R u107 (R u100 Z2254 100) 107),Z3645,Z951⟩,⟨Z1418,(R u107 Z2409 107),Z3886,Z1418⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1725,(R (R Z2803 u117 117) u120 120),(R Z4049 u29 29)⟩,⟨(R u6 Z653 6),(R u71 Z1999 71),Z3333,(R Z4167 u127 127)⟩,⟨(R u70 Z1102 70),(R Z2324 u105 105),Z3758,(R u70 Z1102 70)⟩,⟨(R (R Z1502 u22 22) u29 29),(R Z2456 u64 64),Z3942,(R (R Z1502 u22 22) u29 29)⟩⟩,⟨⟨Z450,(R u100 Z1841 100),(R (R u56 Z2880 56) u64 64),(R (R Z4071 u91 91) u115 115)⟩,⟨(R u7 Z704 7),Z2124,Z3388,(R u7 Z704 7)⟩,⟨(R (R (R Z1291 u18 18) u25 25) u58 58),Z2348,Z3803,(R (R (R Z1291 u18 18) u25 25) u58 58)⟩,⟨Z1523,Z2485,Z3980,Z1523⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z1532,(R (R (R Z2563 u18 18) u49 49) u58 58),(R Z3985 u91 91)⟩,⟨Z460,(R u100 Z1849 100),(R u57 Z2924 57),(R Z4079 u29 29)⟩,⟨(R u71 Z726 71),(R Z2141 u58 58),Z3472,(R u71 Z726 71)⟩,⟨(R (R Z1317 u89 89) u122 122),Z2359,Z3827,(R (R Z1317 u89 89) u122 122)⟩⟩,⟨⟨(R u6 Z257 6),(R Z1612 u64 64),Z2647,(R Z4014 u127 127)⟩,⟨Z554,(R u6 Z1923 6),(R (R Z3179 u58 58) u64 64),Z4114⟩,⟨Z786,(R u123 (R u107 Z2215 107) 123),Z3608,Z786⟩,⟨Z1384,Z2380,Z3868,Z1384⟩⟩,⟨⟨(R u71 Z302 71),(R u65 Z1670 65),(R u56 (R u53 Z2755 53) 56),(R Z4034 u29 29)⟩,⟨Z616,(R u7 Z1965 7),(R (R Z3233 u59 59) u64 64),Z4145⟩,⟨Z990,(R u100 Z2264 100),Z3670,Z990⟩,⟨Z1457,(R u107 Z2419 107),(R Z3910 u91 91),Z1457⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1736,(R u56 Z2812 56),Z4056⟩,⟨(R u70 Z670 70),(R u56 Z2025 56),Z3353,(R u70 Z670 70)⟩,⟨(R u71 Z1153 71),Z2330,Z3775,(R u71 Z1153 71)⟩,⟨Z1510,Z2462,(R Z3952 u29 29),Z1510⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z1544,Z2580,Z3990⟩,⟨Z469,(R (R Z1874 u5 5) u33 33),(R (R (R Z3074 u58 58) u59 59) u64 64),(R (R Z4084 u29 29) u115 115)⟩,⟨Z739,Z2158,Z3550,Z739⟩,⟨(R Z1321 u122 122),Z2363,Z3833,(R Z1321 u122 122)⟩⟩,⟨⟨(R u70 Z272 70),Z1619,(R u56 Z2652 56),(R Z4018 u29 29)⟩,⟨Z560,(R u70 Z1938 70),Z3198,(R Z4120 u124 124)⟩,⟨Z884,Z2235,Z3619,Z884⟩,⟨Z1391,Z2385,Z3876,Z1391⟩⟩,⟨⟨(R u71 Z310 71),Z1710,(R u56 Z2765 56),Z4040⟩,⟨(R Z628 u69 69),(R u7 Z1973 7),Z3306,Z4151⟩,⟨Z1001,Z2278,Z3710,Z1001⟩,⟨(R (R (R Z1479 u85 85) u89 89) u125 125),Z2436,Z3922,(R (R (R Z1479 u85 85) u89 89) u125 125)⟩⟩,⟨⟨(R u65 Z405 65),(R u100 Z1773 100),Z2823,(R Z4062 u127 127)⟩,⟨(R u70 Z677 70),(R u100 Z2042 100),Z3376,(R u70 Z677 70)⟩,⟨(R (R Z1184 u22 22) u23 23),Z2337,Z3783,(R (R Z1184 u22 22) u23 23)⟩,⟨Z1514,Z2469,Z3964,Z1514⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z1563,(R (R Z2589 u113 113) u122 122),Z4001⟩,⟨(R (R (R Z496 u3 3) u9 9) u43 43),(R (R Z1902 u69 69) u117 117),(R u57 Z3106 57),Z4091⟩,⟨Z761,(R (R Z2166 u105 105) u122 122),Z3570,Z761⟩,⟨Z1375,Z2368,Z3858,Z1375⟩⟩,⟨⟨(R u70 Z277 70),Z1627,(R u56 Z2660 56),Z4024⟩,⟨Z569,(R u70 Z1946 70),(R (R Z3205 u122 122) u125 125),Z4133⟩,⟨(R Z894 u81 81),(R u107 Z2250 107),Z3635,(R Z894 u81 81)⟩,⟨Z1412,Z2396,Z3882,Z1412⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u100 Z1721 100),(R (R Z2800 u117 117) u120 120),Z4046⟩,⟨(R u6 Z648 6),(R u71 Z1988 71),Z3320,(R (R Z4157 u115 115) u127 127)⟩,⟨(R u70 Z1097 70),Z2311,Z3746,(R u70 Z1097 70)⟩,⟨Z1494,Z2444,(R Z3934 u124 124),Z1494⟩⟩,⟨⟨Z437,(R u100 Z1831 100),(R u56 Z2862 56),(R Z4068 u91 91)⟩,⟨(R u7 Z695 7),Z2117,Z3384,(R u7 Z695 7)⟩,⟨Z1200,Z2343,Z3789,Z1200⟩,⟨Z1519,Z2482,Z3976,Z1519⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u36 36),(R (R Z1586 u91 91) u127 127),(R (R Z2615 u49 49) u59 59),(R Z4009 u124 124)⟩,⟨Z527,(R u6 Z1915 6),(R u57 Z3117 57),(R Z4096 u115 115)⟩,⟨Z775,(R u123 (R u107 Z2204 107) 123),Z3579,Z775⟩,⟨Z1379,Z2374,Z3862,Z1379⟩⟩,⟨⟨(R u7 Z285 7),Z1636,(R (R (R Z2695 u115 115) u120 120) u124 124),Z4030⟩,⟨Z577,(R u70 Z1951 70),(R (R Z3209 u122 122) u125 125),(R Z4139 u127 127)⟩,⟨(R (R Z973 u18 18) u19 19),(R u107 Z2256 107),Z3651,(R (R Z973 u18 18) u19 19)⟩,⟨(R (R Z1423 u91 91) u124 124),Z2410,Z3902,(R (R Z1423 u91 91) u124 124)⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z1727,(R Z2804 u117 117),Z4050⟩,⟨(R u70 Z661 70),(R u71 Z2002 71),Z3335,(R u70 Z661 70)⟩,⟨(R u70 Z1103 70),(R (R Z2325 u105 105) u125 125),Z3759,(R u70 Z1103 70)⟩,⟨(R (R Z1505 u22 22) u29 29),(R Z2458 u64 64),Z3944,(R (R Z1505 u22 22) u29 29)⟩⟩,⟨⟨Z451,(R u100 Z1842 100),(R (R u56 Z2881 56) u64 64),(R (R Z4074 u91 91) u124 124)⟩,⟨(R u7 Z706 7),Z2126,Z3390,(R u7 Z706 7)⟩,⟨(R (R Z1292 u25 25) u58 58),Z2351,Z3805,(R (R Z1292 u25 25) u58 58)⟩,⟨Z1525,Z2486,Z3981,Z1525⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2465757 ok2465757)
