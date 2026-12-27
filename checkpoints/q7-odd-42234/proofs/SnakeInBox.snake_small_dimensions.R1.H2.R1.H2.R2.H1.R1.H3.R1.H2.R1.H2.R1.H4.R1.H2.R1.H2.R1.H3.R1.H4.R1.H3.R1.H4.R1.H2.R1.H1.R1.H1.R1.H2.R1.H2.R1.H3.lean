import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2314775 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3424599) (lf 155653) (lf 155653)) (node (lf 7315267629) (lf 138553095848026) (lf 7315267629) (lf 7315267629)) (lf 1679437) (lf 13282196221107966115880)) (node (node (lf 1187857) (lf 3408255) (lf 1187857) (lf 1187857)) (lf 1396149973103861782) (lf 1744981) (lf 140203773485231)) (node (node (lf 1269787) (lf 15435874311) (lf 1269787) (lf 1269787)) (lf 69823350956063) (lf 122060556427418) (lf 140754602934462)) (node (node (lf 864779649745649808) (lf 136350717116456) (lf 864779649745649808) (lf 864779649745649808)) (lf 125907840311491) (lf 6376005665) (lf 3391779))) (node (node (node (lf 1613957) (lf 3539297) (lf 1613957) (lf 1613957)) (node (lf 3288719403) (lf 139654889193596) (lf 3288719403) (lf 3288719403)) (lf 15906513101) (lf 130857723322538)) (node (node (lf 46732801122323) (lf 425989) (lf 46732801122323) (lf 46732801122323)) (lf 35737953542169) (lf 1761367) (lf 1007715)) (node (node (lf 6241361941) (lf 442385) (lf 6241361941) (lf 6241361941)) (lf 35738356162593) (lf 8389369933) (lf 3227907)) (node (node (lf 88255274378863047984037892) (lf 13422362678) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 56630687948871) (lf 7181459491) (lf 3309873))) (node (node (node (lf 368657) (lf 3375473) (lf 368657) (lf 368657)) (lf 16040452267) (lf 100949364644900102929465414) (lf 68726792429613)) (node (node (lf 47832447000599) (lf 15435874309) (lf 47832447000599) (lf 47832447000599)) (lf 1564861) (lf 122060220711062) (lf 8523833435)) (node (node (lf 4228128799) (lf 15704342545) (lf 4228128799) (lf 4228128799)) (lf 7121298999747529801888) (lf 1135028616360984732) (lf 3244301)) (node (node (lf 1384489) (lf 128655746220096) (lf 1384489) (lf 1384489)) (lf 8486466157489704943750) (lf 6913024039) (lf 3375425))) (node (node (node (lf 385041) (lf 3449251) (lf 385041) (lf 385041)) (lf 797232803100295312) (lf 663629) (lf 7449960527)) (node (node (lf 88520954929301) (lf 425991) (lf 88520954929301) (lf 88520954929301)) (lf 68723570810909) (lf 1794139) (lf 139104060407996)) (node (node (lf 14966579351) (lf 125354526933016) (lf 14966579351) (lf 14966579351)) (lf 13624713411) (lf 69825364418639) (lf 3211543)) (node (node (lf 828755251310133384) (lf 126458065109076) (lf 828755251310133384) (lf 828755251310133384)) (lf 58829979639883) (lf 6913040425) (lf 3424585)))) (node (node (node (node (lf 9518817198302440767492) (lf 3359067) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 90673421238059478307651620) (lf 136354743648356) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 7315497035) (lf 58830516477995)) (node (node (lf 663569) (lf 3539327) (lf 663569) (lf 663569)) (lf 1515577) (lf 1531270608053633044) (lf 1144045712696787118)) (node (node (lf 14698127515) (lf 16643981319) (lf 14698127515) (lf 14698127515)) (lf 11732696719620923834398) (lf 1810525) (lf 141304359002305)) (node (node (lf 2885984291) (lf 12885426228) (lf 2885984291) (lf 2885984291)) (lf 125908377215173) (lf 193520355475488) (lf 3309861))) (node (node (node (lf 581639) (lf 3457381) (lf 581639) (lf 581639)) (lf 3154468903) (lf 8707854109071898132676) (lf 1941613)) (node (node (lf 46732801187861) (lf 12885426181) (lf 46732801187861) (lf 46732801187861)) (lf 66524279119897) (lf 1540282755446358086) (lf 2039929)) (node (node (lf 12684861595) (lf 13422362641) (lf 12684861595) (lf 12684861595)) (lf 11806208975238779502624) (lf 105181121517887267174711324) (lf 3350935)) (node (node (lf 1368103) (lf 15301640246) (lf 1368103) (lf 1368103)) (lf 118210990497987) (lf 59930162520133) (lf 3506485))) (node (node (node (lf 9887797121271134814212) (lf 3506545) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 8781505959783715651750) (lf 16040730831) (lf 139104127639757)) (node (node (lf 84023517438318590189256710) (lf 16643981317) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1564843) (lf 136903762043081) (lf 1711436586065690716)) (node (node (lf 6375596059) (lf 16912449553) (lf 6375596059) (lf 6375596059)) (lf 9445602264933327044768) (lf 8523604059) (lf 3162383)) (node (node (lf 89462576903014139050622984) (lf 116561655005256) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 4899528713) (lf 61029808136231) (lf 3522881))) (node (node (node (lf 647215) (lf 3187075) (lf 647215) (lf 647215)) (lf 31339638464533) (lf 114912791167120) (lf 7449927727)) (node (node (lf 119307280507017) (lf 12885426183) (lf 119307280507017) (lf 119307280507017)) (lf 12953559197) (lf 104576584825608357357961290) (lf 1720444884832075870)) (node (node (lf 2214846493) (lf 138548666662936) (lf 2214846493) (lf 2214846493)) (lf 46734143692867) (lf 122610245099679) (lf 3408153)) (node (node (lf 25841543503907) (lf 139652204838996) (lf 25841543503907) (lf 25841543503907)) (lf 113813212455107) (lf 8121016393) (lf 3260747)))) (node (node (node (node (lf 1089541) (lf 3342685) (lf 1089541) (lf 1089541)) (node (lf 15906218155) (lf 136354877866086) (lf 15906218155) (lf 15906218155)) (lf 7315497029) (lf 109412288176133265261412394)) (node (node (lf 1712273) (lf 1106053) (lf 1712273) (lf 1712273)) (lf 66524279136309) (lf 119311307415701) (lf 7449976881)) (node (node (lf 2214830107) (lf 17046683655) (lf 2214830107) (lf 2214830107)) (lf 17114341567) (lf 6241869853) (lf 1157564759124410560)) (node (node (lf 10699552938607316860963) (lf 14630469684) (lf 10699552938607316860963) (lf 10699552938607316860963)) (lf 8412670172895966150788) (lf 6913040483) (lf 3309863))) (node (node (node (lf 1630343) (lf 3457383) (lf 1630343) (lf 1630343)) (lf 7449600047) (lf 6376005711) (lf 7315742765)) (node (node (lf 85772108734596) (lf 14227767301) (lf 85772108734596) (lf 85772108734596)) (lf 106115288604825) (lf 1540282755446259734) (lf 17181909176)) (node (node (lf 14832378013) (lf 14362001425) (lf 14832378013) (lf 14832378013)) (lf 141300197744825) (lf 139103053766861) (lf 3514795)) (node (node (lf 30239724199971) (lf 16912449590) (lf 30239724199971) (lf 30239724199971)) (lf 127008023060679) (lf 130307497435301) (lf 3424567))) (node (node (node (lf 1286277) (lf 3424627) (lf 1286277) (lf 1286277)) (lf 4362477615) (lf 14966972615) (lf 1135037413930598604)) (node (node (lf 117658348609670) (lf 17046683653) (lf 117658348609670) (lf 117658348609670)) (lf 104466222497946) (lf 119311307448473) (lf 1711436585126035516)) (node (node (lf 10805829787) (lf 92369177608216) (lf 10805829787) (lf 10805829787)) (lf 5033730115) (lf 6376054815) (lf 3293455)) (node (node (lf 101716705222823) (lf 126457259802696) (lf 101716705222823) (lf 101716705222823)) (lf 972891882211819716) (lf 15973802150) (lf 3227973))) (node (node (node (lf 1695889) (lf 3391869) (lf 1695889) (lf 1695889)) (lf 1387141674337476628) (lf 5704933443) (lf 69826438324303)) (node (node (lf 119307280490633) (lf 14227767303) (lf 119307280490633) (lf 119307280490633)) (lf 139101174472877) (lf 104576584816600607743361050) (lf 1720444884026638398)) (node (node (lf 2214830105) (lf 105564391079976) (lf 2214830105) (lf 2214830105)) (lf 55530505183301) (lf 140202699579551) (lf 3522841)) (node (node (lf 15772000427) (lf 128657222615126) (lf 15772000427) (lf 15772000427)) (lf 129207314784459) (lf 827465) (lf 3375445)))) (node (node (node (node (lf 565253) (lf 3440993) (lf 565253) (lf 565253)) (node (lf 12684992677) (lf 138554169589866) (lf 12684992677) (lf 12684992677)) (lf 14832738507) (lf 131407546245291)) (node (node (lf 1812127763) (lf 10200743941) (lf 1812127763) (lf 1812127763)) (lf 31339772715033) (lf 120960776315028) (lf 892977)) (node (node (lf 2214830101) (lf 11274616849) (lf 2214830101) (lf 2214830101)) (lf 17114325151) (lf 68725718605853) (lf 3162371)) (node (node (lf 55528894275619) (lf 16643981364) (lf 55528894275619) (lf 55528894275619)) (lf 47834058006599) (lf 7181492323) (lf 3309867))) (node (node (node (lf 6198790635083801870468) (lf 3391851) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12819243183) (lf 7449731147) (lf 8389501029)) (node (node (lf 30238247673875) (lf 14630469637) (lf 30238247673875) (lf 30238247673875)) (lf 105565532782744) (lf 122060287959238) (lf 8523849851)) (node (node (lf 8117414157133615939732) (lf 15301640209) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 141300197728441) (lf 1135028616763703500) (lf 3211529)) (node (node (lf 88859811084653856798556166) (lf 117660629778496) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 127008023109831) (lf 15369535652) (lf 3244351))) (node (node (node (lf 1679517) (lf 3252619) (lf 1679517) (lf 1679517)) (lf 97318524526761) (lf 1712209) (lf 1135037413527748780)) (node (node (lf 10330428900450345598996) (lf 10200743943) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 68723839311925) (lf 977398781112287384) (lf 139104127525053)) (node (node (lf 10671579287) (lf 109961363914776) (lf 10671579287) (lf 10671579287)) (lf 5570617411) (lf 69825364451415) (lf 3195157)) (node (node (lf 101716168319113) (lf 139651399532616) (lf 101716168319113) (lf 101716168319113)) (lf 972891882211819656) (lf 130857387475110) (lf 3227975))) (node (node (node (lf 1433759) (lf 3506557) (lf 1433759) (lf 1433759)) (lf 34638441930775) (lf 5839151123) (lf 140203773485287)) (node (node (lf 7969822190145161576596) (lf 14630469639) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 35738356211759) (lf 121510733373595) (lf 141304358756543)) (node (node (lf 106113677910173) (lf 119858042454056) (lf 106113677910173) (lf 106113677910173)) (lf 97926681079912863791333380) (lf 1144036915530023070) (lf 3277083)) (node (node (lf 3288703019) (lf 125358956118106) (lf 3288703019) (lf 3288703019)) (lf 129207314768067) (lf 991305) (lf 3490133))))) (node (node (node (node (node (lf 286739) (lf 3473751) (lf 286739) (lf 286739)) (node (lf 4094009381) (lf 139652607492186) (lf 4094009381) (lf 4094009381)) (lf 5436448843) (lf 1925227)) (node (node (lf 139273) (lf 3441023) (lf 139273) (lf 139273)) (lf 1396146674501730326) (lf 51132995624981) (lf 140203773452495)) (node (node (lf 1270031589472165906) (lf 15436144742) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 69823216672815) (lf 999920078253801626) (lf 1153061708313116862)) (node (node (lf 864779649745617040) (lf 138549740404776) (lf 864779649745617040) (lf 864779649745617040)) (lf 125908377182403) (lf 6241787937) (lf 3424547))) (node (node (node (lf 73735) (lf 3375461) (lf 73735) (lf 73735)) (lf 3288719399) (lf 14832738501) (lf 1071986469458493610)) (node (node (lf 29139004497941) (lf 1089588) (lf 29139004497941) (lf 29139004497941)) (lf 66524816023605) (lf 52232641470535) (lf 1007699)) (node (node (lf 6241624093) (lf 1187894) (lf 6241624093) (lf 6241624093)) (lf 35738221944865) (lf 8389369885) (lf 3260675)) (node (node (lf 125905692598437) (lf 14227767350) (lf 125905692598437) (lf 125905692598437)) (lf 98530627489893313900199942) (lf 1876069) (lf 3375413))) (node (node (node (lf 630801) (lf 3408241) (lf 630801) (lf 630801)) (lf 12819226791) (lf 14027448523) (lf 139104127639781)) (node (node (lf 47832446984211) (lf 15436128358) (lf 47832446984211) (lf 47832446984211)) (lf 12819341467) (lf 119311441764553) (lf 8255266907)) (node (node (lf 6375612447) (lf 15704662122) (lf 6375612447) (lf 6375612447)) (lf 9445602264933595545776) (lf 1826911) (lf 3260685)) (node (node (lf 26940786663461) (lf 136352327729216) (lf 26940786663461) (lf 26940786663461)) (lf 1646665) (lf 6912794663) (lf 3408193))) (node (node (node (lf 647185) (lf 3473785) (lf 647185) (lf 647185)) (lf 864788446912544912) (lf 663625) (lf 7449960495)) (node (node (lf 84122774184073) (lf 1105972) (lf 84122774184073) (lf 84122774184073)) (lf 11658630518499183001628) (lf 52233044189259) (lf 1153060608667254972)) (node (node (lf 14966841503) (lf 126454038577176) (lf 14966841503) (lf 14966841503)) (lf 13624729795) (lf 69825364418591) (lf 3227927)) (node (node (lf 828759099802173576) (lf 128657088397396) (lf 828759099802173576) (lf 828759099802173576)) (lf 58829979607107) (lf 991335) (lf 3457353)))) (node (node (node (node (lf 1597573) (lf 3391835) (lf 1597573) (lf 1597573)) (node (lf 11879686315) (lf 138553766936676) (lf 11879686315) (lf 11879686315)) (lf 5436448837) (lf 109412288176133265261609034)) (node (node (lf 1187977) (lf 57349) (lf 1187977) (lf 1187977)) (lf 35737953558581) (lf 12544200348022960848916) (lf 1144045712428351662)) (node (node (lf 14698143899) (lf 16644104312) (lf 14698143899) (lf 14698143899)) (lf 11732696719070564040734) (lf 6241869909) (lf 141304358969537)) (node (node (lf 6644080675) (lf 13422362676) (lf 6644080675) (lf 6644080675)) (lf 125908377247941) (lf 1585318752055590944) (lf 3162407))) (node (node (node (lf 1122439) (lf 3539301) (lf 1122439) (lf 1122439)) (lf 4228243499) (lf 1695823) (lf 7315742821)) (node (node (lf 83417800140907063963435012) (lf 12885991488) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 35737953443865) (lf 12617996332616565440534) (lf 25233924152)) (node (node (lf 14832345243) (lf 13422960712) (lf 14832345243) (lf 14832345243)) (lf 11806208975238511067168) (lf 121510733455565) (lf 3416479)) (node (node (lf 30239321546787) (lf 15435874358) (lf 30239321546787) (lf 30239321546787)) (lf 127007083520195) (lf 59930162520101) (lf 3522869))) (node (node (node (lf 1286289) (lf 3539313) (lf 1286289) (lf 1286289)) (lf 1450033) (lf 13893198023) (lf 139104127639725)) (node (node (lf 118208171548823) (lf 16644087928) (lf 118208171548823) (lf 118208171548823)) (lf 1564827) (lf 119311441666201) (lf 1711436586065690684)) (node (node (lf 4228112407) (lf 16912621692) (lf 4228112407) (lf 4228112407)) (lf 9445602263833815416992) (lf 6376087583) (lf 3211535)) (node (node (lf 97318121824421) (lf 117661166649416) (lf 97318121824421) (lf 97318121824421)) (lf 12101424440460528091144) (lf 13208364209366475784230) (lf 3547567))) (node (node (node (lf 9961593105864873607174) (lf 3219847) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 33538661720085) (lf 114912656949392) (lf 8523735119)) (node (node (lf 119309428007063) (lf 12886007872) (lf 119309428007063) (lf 119309428007063)) (lf 16980123837) (lf 104575551798932480008470554) (lf 1720444884832075838)) (node (node (lf 2214846489) (lf 139648178307096) (lf 2214846489) (lf 2214846489)) (lf 46734412128323) (lf 140202699612367) (lf 3424537)) (node (node (lf 1342097980676988962) (lf 119861129461846) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 129206509478091) (lf 8121016361) (lf 3342667)))) (node (node (node (node (lf 73733) (lf 3318163) (lf 73733) (lf 73733)) (node (lf 11879686309) (lf 138553901154406) (lf 11879686309) (lf 11879686309)) (lf 7315628109) (lf 109412288167125515646877738)) (node (node (lf 1543675923) (lf 1187845) (lf 1543675923) (lf 1543675923)) (lf 35737953558569) (lf 121510330671253) (lf 909393)) (node (node (lf 1946378261) (lf 17046757502) (lf 1946378261) (lf 1946378261)) (lf 140200686117039) (lf 51133398294605) (lf 141304291885248)) (node (node (lf 1351717) (lf 15301640244) (lf 1351717) (lf 1351717)) (lf 8412670172896167501956) (lf 7181475939) (lf 3408169))) (node (node (node (lf 1122313) (lf 3178857) (lf 1122313) (lf 1122313)) (lf 91277957943850287122169894) (lf 7449747535) (lf 68726792478821)) (node (node (lf 116558434312324) (lf 14228168788) (lf 116558434312324) (lf 116558434312324)) (lf 136902151184553) (lf 12617996332616565440534) (lf 140754200232120)) (node (node (lf 12684861589) (lf 14362484822) (lf 12684861589) (lf 12684861589)) (lf 141300197744817) (lf 139103053766813) (lf 3547567)) (node (node (lf 56628540137507) (lf 17046683702) (lf 56628540137507) (lf 56628540137507)) (lf 118211393151171) (lf 15839568068) (lf 3506487))) (node (node (node (lf 1417349) (lf 3473779) (lf 1417349) (lf 1417349)) (lf 4362477613) (lf 16040714439) (lf 1135037413930598572)) (node (node (lf 1253401) (lf 17046741118) (lf 1253401) (lf 1253401)) (lf 1548349) (lf 136903762026649) (lf 141304224653533)) (node (node (lf 10805829783) (lf 10200973336) (lf 10805829783) (lf 10805829783)) (lf 5570601027) (lf 8523604047) (lf 3326223)) (node (node (lf 97318121824393) (lf 128656283091016) (lf 97318121824393) (lf 97318121824393)) (lf 7969930299079227113608) (lf 130857387475110) (lf 3342661))) (node (node (node (lf 1302663) (lf 3416479) (lf 1302663) (lf 1302663)) (lf 1387139475112755220) (lf 5704933395) (lf 69826438324271)) (node (node (lf 119309428007061) (lf 14228185172) (lf 119309428007061) (lf 119309428007061)) (lf 139101174472861) (lf 104576584825607806998102042) (lf 14093884496544365527102)) (node (node (lf 4362346525) (lf 109962437656616) (lf 4362346525) (lf 4362346525)) (lf 55531042054213) (lf 1144036915530088654) (lf 3162395)) (node (node (lf 15772016811) (lf 136353804124246) (lf 15772016811) (lf 15772016811)) (lf 120410416439491) (lf 827433) (lf 3391829)))) (node (node (node (node (lf 1122437) (lf 3473761) (lf 1122437) (lf 1122437)) (node (lf 15906218149) (lf 139653681234026) (lf 15906218149) (lf 15906218149)) (lf 15906480331) (lf 130307900137643)) (node (node (lf 10109185061857406386195) (lf 10201636888) (lf 10109185061857406386195) (lf 10109185061857406386195)) (lf 66524279136297) (lf 118761551593620) (lf 7315529777)) (node (node (lf 4093911069) (lf 11275477032) (lf 4093911069) (lf 4093911069)) (lf 1144019871287591070) (lf 6241820749) (lf 3187075)) (node (node (lf 29140078370853) (lf 16912449588) (lf 29140078370853) (lf 29140078370853)) (lf 56630687899719) (lf 6913024067) (lf 3457325))) (node (node (node (lf 7379382255801213173892) (lf 3441003) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 16040468655) (lf 6375989319) (lf 8389501005)) (node (node (lf 47830433718291) (lf 14630821978) (lf 47830433718291) (lf 47830433718291)) (lf 136352328261800) (lf 122060287959190) (lf 8389615723)) (node (node (lf 1302559) (lf 15302008932) (lf 1302559) (lf 1302559)) (lf 141300197728433) (lf 995415378645057692) (lf 3326217)) (node (node (lf 127005338443943) (lf 119859653066816) (lf 127005338443943) (lf 127005338443943)) (lf 7896134315035445444742) (lf 129757741613220) (lf 3277119))) (node (node (node (lf 1679533) (lf 3375481) (lf 1679533) (lf 1679533)) (lf 106114751783085) (lf 5436465225) (lf 1957999)) (node (node (lf 10330428896601853558792) (lf 10201653272) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 68723839311917) (lf 1117012018962530456) (lf 140754468831452)) (node (node (lf 12819095707) (lf 116558433779736) (lf 12819095707) (lf 12819095707)) (lf 6644359235) (lf 52232909938719) (lf 3227925)) (node (node (lf 6789194545579406164104) (lf 117661971955796) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 972891882211803272) (lf 843877) (lf 3342663))) (node (node (node (lf 1695903) (lf 3539325) (lf 1695903) (lf 1695903)) (lf 34638307581975) (lf 6107586627) (lf 131407411994831)) (node (node (lf 7969822186296669536392) (lf 14630838362) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 35738356211743) (lf 122610245001371) (lf 140203773386943)) (node (node (lf 106113677910169) (lf 125355600674856) (lf 106113677910169) (lf 106113677910169)) (lf 117111478853827) (lf 1144036915261587614) (lf 3178785)) (node (node (lf 3020251173) (lf 126458467762266) (lf 3020251173) (lf 3020251173)) (lf 981897982156300482) (lf 991273) (lf 3539285))))) (node (node (node (node (node (lf 548883) (lf 3490135) (lf 548883) (lf 548883)) (node (lf 7315234853) (lf 126459138850916) (lf 7315234853) (lf 7315234853)) (lf 5167996997) (lf 61030211084363)) (node (node (lf 270353) (lf 3473791) (lf 270353) (lf 270353)) (lf 11437260579666835849238) (lf 1531274456545771588) (lf 140203773452463)) (node (node (lf 10671595675) (lf 15704342535) (lf 10671595675) (lf 10671595675)) (lf 69823216672799) (lf 120960977551514) (lf 140203706269886)) (node (node (lf 864779649611399312) (lf 139649252048936) (lf 864779649611399312) (lf 864779649611399312)) (lf 117111747322053) (lf 193520355475536) (lf 3178789))) (node (node (node (lf 188423) (lf 3391845) (lf 188423) (lf 188423)) (lf 4228259887) (lf 15906480325) (lf 129758144315562)) (node (node (lf 46731190542357) (lf 442373) (lf 46731190542357) (lf 46731190542357)) (lf 31339638497305) (lf 47834326425623) (lf 811091)) (node (node (lf 10805813403) (lf 12885426193) (lf 10805813403) (lf 10805813403)) (lf 11806208975238779568176) (lf 68725718556749) (lf 3293443)) (node (node (lf 94569275629700) (lf 14362001462) (lf 94569275629700) (lf 94569275629700)) (lf 98531217785703672605851654) (lf 6778806341) (lf 3391797))) (node (node (node (lf 368669) (lf 3457393) (lf 368669) (lf 368669)) (lf 16040452263) (lf 14027448519) (lf 130307900350669)) (node (node (lf 47832447049751) (lf 15704342533) (lf 47832447049751) (lf 47832447049751)) (lf 1548459) (lf 136903762043093) (lf 13946306041455445885018)) (node (node (lf 2080595991) (lf 16643981329) (lf 2080595991) (lf 2080595991)) (lf 9445602264933595545760) (lf 6376087639) (lf 3293453)) (node (node (lf 2751782949) (lf 138551351017536) (lf 2751782949) (lf 2751782949)) (lf 44535120453701) (lf 61029808365639) (lf 3440961))) (node (node (node (lf 253959) (lf 3506553) (lf 253959) (lf 253959)) (lf 33538930286629) (lf 114912858317001) (lf 8523735143)) (node (node (lf 101715094462613) (lf 442375) (lf 101715094462613) (lf 101715094462613)) (lf 11658900736126696652828) (lf 51133398278219) (lf 2089087)) (node (node (lf 8191210140627843104918) (lf 128653061865496) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 111063963566275) (lf 122610245099727) (lf 3277079)) (node (node (lf 828759099802157192) (lf 136353669906516) (lf 828759099802157192) (lf 828759099802157192)) (lf 12175256455500821782594) (lf 843849) (lf 3162443)))) (node (node (node (node (lf 1597575) (lf 3440987) (lf 1597575) (lf 1597575)) (node (lf 11611234469) (lf 139653278580836) (lf 11611234469) (lf 11611234469)) (lf 6241787981) (lf 109412288176133265261609002)) (node (node (lf 1319057) (lf 1105925) (lf 1319057) (lf 1319057)) (lf 31339772813353) (lf 1531274456545656852) (lf 909421)) (node (node (lf 119857371906203) (lf 16912449543) (lf 119857371906203) (lf 119857371906203)) (lf 12953575599) (lf 6241869901) (lf 141304224751809)) (node (node (lf 2886000675) (lf 14227767348) (lf 2886000675) (lf 2886000675)) (lf 7822338331541218279556) (lf 193520355377184) (lf 3211559))) (node (node (node (lf 1237127) (lf 3408231) (lf 1237127) (lf 1237127)) (lf 4228243495) (lf 5436465227) (lf 8389501035)) (node (node (lf 83418980732527781374738436) (lf 13422362629) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 66524816023577) (lf 1540282755446358038) (lf 141303956054201)) (node (node (lf 10805813397) (lf 14227767313) (lf 10805813397) (lf 10805813397)) (lf 11806208974138999439392) (lf 139103053766869) (lf 3449251)) (node (node (lf 30239724216359) (lf 15704342582) (lf 30239724216359) (lf 30239724216359)) (lf 118211393167559) (lf 6778560549) (lf 3359031))) (node (node (node (lf 1417361) (lf 3359091) (lf 1417361) (lf 1417361)) (lf 3288719405) (lf 14966972619) (lf 139104127590605)) (node (node (lf 86871620378758) (lf 16912449541) (lf 86871620378758) (lf 86871620378758)) (lf 12819194011) (lf 136903762043033) (lf 1711436586065559612)) (node (node (lf 6375596055) (lf 17046683665) (lf 6375596055) (lf 6375596055)) (lf 1597507) (lf 6376054863) (lf 3244303)) (node (node (lf 101716168335525) (lf 119860189937736) (lf 101716168335525) (lf 101716168335525)) (lf 119310502125765) (lf 131407143297191) (lf 3178821))) (node (node (node (lf 1302673) (lf 3342715) (lf 1302673) (lf 1302673)) (lf 11363464596172608667668) (lf 5839167571) (lf 8523735087)) (node (node (lf 119307817394325) (lf 13422362631) (lf 119307817394325) (lf 119307817394325)) (lf 16980091053) (lf 104576584825608357357961242) (lf 1720444884831944766)) (node (node (lf 4362346527) (lf 11274715176) (lf 4362346527) (lf 4362346527)) (lf 55531042021443) (lf 140202699612319) (lf 3473689)) (node (node (lf 1342130966160048171) (lf 125358687682646) (lf 1342130966160048171) (lf 1342130966160048171)) (lf 120410282221763) (lf 6912811049) (lf 3490127)))) (node (node (node (node (lf 172037) (lf 3375457) (lf 172037) (lf 172037)) (node (lf 12685025453) (lf 139653412798566) (lf 12685025453) (lf 12685025453)) (lf 14027432139) (lf 109412288176132714901618730)) (node (node (lf 1812111379) (lf 1089553) (lf 1812111379) (lf 1812111379)) (lf 35737953558553) (lf 120960776315076) (lf 7449747505)) (node (node (lf 4093878299) (lf 10200743953) (lf 4093878299) (lf 4093878299)) (lf 140200686117023) (lf 68725718605909) (lf 141304291852480)) (node (node (lf 29139809902627) (lf 15435874356) (lf 29139809902627) (lf 29139809902627)) (lf 1630279) (lf 6778806339) (lf 3162411))) (node (node (node (lf 79791760605864921497911300) (lf 3211625) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 11879702699) (lf 5302214727) (lf 68726792478797)) (node (node (lf 116558702747780) (lf 14362001413) (lf 116558702747780) (lf 116558702747780)) (lf 136902151184537) (lf 122610110881991) (lf 16711876792)) (node (node (lf 14832345237) (lf 14630469649) (lf 14832345237) (lf 14832345237)) (lf 141300197744801) (lf 139103053717709) (lf 3383707)) (node (node (lf 56628540203047) (lf 109964048269376) (lf 56628540203047) (lf 56628540203047)) (lf 127007486173379) (lf 15839568036) (lf 3522871))) (node (node (node (lf 1679493) (lf 3506547) (lf 1679493) (lf 1679493)) (lf 4362477609) (lf 16040845519) (lf 1067481769849749676)) (node (node (lf 18143619768341) (lf 1187847) (lf 18143619768341) (lf 18143619768341)) (lf 35738221977645) (lf 136903761928345) (lf 141304224653501)) (node (node (lf 12819112095) (lf 10200989720) (lf 12819112095) (lf 12819112095)) (lf 6644342851) (lf 8523603999) (lf 3391763)) (node (node (lf 101716168335497) (lf 136352864600136) (lf 101716168335497) (lf 101716168335497)) (lf 936859236700815496) (lf 15503769766) (lf 3162439))) (node (node (node (lf 1433735) (lf 3441021) (lf 1433735) (lf 1433735)) (lf 1387141674136010772) (lf 6107619411) (lf 69826438291535)) (node (node (lf 6789122479188201341064) (lf 14362001415) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1135012671898615964) (lf 122610379350219) (lf 141304358887647)) (node (node (lf 4362346521) (lf 116559507521576) (lf 4362346521) (lf 4362346521)) (lf 55531042086981) (lf 1004422578034032798) (lf 3195163)) (node (node (lf 128654538801323) (lf 138552827412566) (lf 128654538801323) (lf 128654538801323)) (lf 129206509461699) (lf 8121000009) (lf 3424597)))) (node (node (node (node (lf 1220741) (lf 3490145) (lf 1220741) (lf 1220741)) (node (lf 15906349229) (lf 138555109113976) (lf 15906349229) (lf 15906349229)) (lf 14027432133) (lf 131407411765419)) (node (node (lf 1220629) (lf 11274616837) (lf 1220629) (lf 1220629)) (lf 66524279136281) (lf 120960574849172) (lf 663601)) (node (node (lf 6241394717) (lf 426001) (lf 6241394717) (lf 6241394717)) (lf 1581121) (lf 8389369941) (lf 3195139)) (node (node (lf 55528894308389) (lf 17046683700) (lf 55528894308389) (lf 55528894308389)) (lf 47834057990211) (lf 6913024035) (lf 3522863))) (node (node (node (lf 7379454313395251101828) (lf 3457387) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11745452199) (lf 7449731143) (lf 8389500973)) (node (node (lf 30238650343447) (lf 15301640197) (lf 30238650343447) (lf 30238650343447)) (lf 136352328261784) (lf 118761685827734) (lf 8389615707)) (node (node (lf 2214846491) (lf 15435874321) (lf 2214846491) (lf 2214846491)) (lf 141300197695665) (lf 1135028616763703452) (lf 3178765)) (node (node (lf 95668787273862) (lf 125357211287616) (lf 95668787273862) (lf 95668787273862)) (lf 8486430125394151096454) (lf 1892455) (lf 3309887))) (node (node (node (lf 918828892453732484) (lf 3408249) (lf 918828892453732484) (lf 918828892453732484)) (lf 106114751783081) (lf 663631) (lf 7449960551)) (node (node (lf 10330428900450345598984) (lf 11274616839) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 68723839311901) (lf 1117012018962432152) (lf 140754468831420)) (node (node (lf 14966579355) (lf 117657945423896) (lf 14966579355) (lf 14966579355)) (lf 6644392003) (lf 69825364451407) (lf 3277077)) (node (node (lf 828759099802173604) (lf 119860995244116) (lf 828759099802173604) (lf 828759099802173604)) (lf 1663051) (lf 8121016421) (lf 3375433))) (node (node (node (lf 1695919) (lf 3359103) (lf 1695919) (lf 1695919)) (lf 11437260579666835849238) (lf 6107586579) (lf 131407411994799)) (node (node (lf 7969822190145161576584) (lf 15301640199) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 69823350956087) (lf 122060556427466) (lf 140754603065566)) (node (node (lf 106113677893785) (lf 126455112319016) (lf 106113677893785) (lf 106113677893785)) (lf 125907571876035) (lf 6376104017) (lf 3211553)) (node (node (lf 3288703013) (lf 128657491050586) (lf 3288703013) (lf 3288703013)) (lf 1053955576194228418) (lf 598057) (lf 3359063))))) (node (node (node (node (node (lf 548899) (lf 3539287) (lf 548899) (lf 548899)) (node (lf 7315365933) (lf 128658162139236) (lf 7315365933) (lf 7315365933)) (lf 6241755211) (lf 61030076801099)) (node (node (lf 401425) (lf 3506559) (lf 401425) (lf 401425)) (lf 1396149973036613654) (lf 1531274456545771540) (lf 1076488969238724782)) (node (node (lf 120407194837147) (lf 15704580202) (lf 120407194837147) (lf 120407194837147)) (lf 11732417495893667069982) (lf 122060489179290) (lf 141304359002361)) (node (node (lf 2617548835) (lf 442420) (lf 2617548835) (lf 2617548835)) (lf 125907840344261) (lf 1585318752055590944) (lf 3227941))) (node (node (node (lf 319495) (lf 3424613) (lf 319495) (lf 319495)) (lf 7449485359) (lf 15906611405) (lf 130857655943338)) (node (node (lf 46732801155093) (lf 1089590) (lf 46732801155093) (lf 46732801155093)) (lf 66524279119913) (lf 52232641372183) (lf 203417839222866)) (node (node (lf 10537361557) (lf 12886089792) (lf 10537361557) (lf 10537361557)) (lf 11806208975238779568160) (lf 68725718556701) (lf 3326211)) (node (node (lf 125355869642884) (lf 14630469686) (lf 125355869642884) (lf 125355869642884)) (lf 113812943986883) (lf 6778806309) (lf 3424565))) (node (node (node (lf 630829) (lf 3482023) (lf 630829) (lf 630829)) (lf 16040583343) (lf 14966989007) (lf 130307900350637)) (node (node (lf 84022336846697872777953286) (lf 15704563818) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1548443) (lf 119311441764505) (lf 2072701)) (node (node (lf 4228112411) (lf 16644186232) (lf 4228112411) (lf 4228112411)) (lf 9445602264933595480224) (lf 6376087631) (lf 3326221)) (node (node (lf 3288670245) (lf 139650862661696) (lf 3288670245) (lf 3288670245)) (lf 4899528773) (lf 61029808365607) (lf 3473729))) (node (node (node (lf 385055) (lf 3539321) (lf 385055) (lf 385055)) (lf 33538930286613) (lf 114912791199888) (lf 7449927759)) (node (node (lf 101715094462601) (lf 1105974) (lf 101715094462601) (lf 101715094462601)) (lf 12953559213) (lf 52232909905995) (lf 69826438225983)) (node (node (lf 1318945) (lf 136349643374616) (lf 1318945) (lf 1318945)) (lf 1613893) (lf 140202699612375) (lf 3375385)) (node (node (lf 1400875) (lf 138552693194836) (lf 1400875) (lf 1400875)) (lf 12175328513094859710530) (lf 843817) (lf 3195211)))) (node (node (node (node (lf 13020217476) (lf 3490139) (lf 13020217476) (lf 13020217476)) (node (lf 12684992683) (lf 128658296356966) (lf 12684992683) (lf 12684992683)) (lf 6241755205) (lf 109411845445267746617638954)) (node (node (lf 1450129) (lf 1089543) (lf 1450129) (lf 1450129)) (lf 31339772813337) (lf 121510599237829) (lf 7449976913)) (node (node (lf 1286173) (lf 16912539772) (lf 1286173) (lf 1286173)) (lf 12953575583) (lf 8389369947) (lf 141304291885304)) (node (node (lf 6644097059) (lf 14362001460) (lf 6644097059) (lf 6644097059)) (lf 8412634141899923931268) (lf 193520221159456) (lf 3227943))) (node (node (node (lf 1368199) (lf 3424615) (lf 1368199) (lf 1368199)) (lf 7449468967) (lf 5436465223) (lf 7315742797)) (node (node (lf 117108525703317) (lf 13422862408) (lf 117108525703317) (lf 117108525703317)) (lf 66524279021593) (lf 1540278906820018198) (lf 17181909208)) (node (node (lf 12684894365) (lf 14228267092) (lf 12684894365) (lf 12684894365)) (lf 106115691421873) (lf 121510733455517) (lf 3482023)) (node (node (lf 56628540153895) (lf 16643981366) (lf 56628540153895) (lf 56628540153895)) (lf 127007486189767) (lf 13134568224772871192612) (lf 3408183))) (node (node (node (lf 1679505) (lf 3391859) (lf 1679505) (lf 1679505)) (lf 3288719401) (lf 16040714443) (lf 139104127590573)) (node (node (lf 117657945956486) (lf 16912523388) (lf 117657945956486) (lf 117657945956486)) (lf 1400987) (lf 136903762026697) (lf 14020088513050138345532)) (node (node (lf 6375858207) (lf 17046839422) (lf 6375858207) (lf 6375858207)) (lf 4765294659) (lf 8523604055) (lf 3260687)) (node (node (lf 92919941079177) (lf 125357748158536) (lf 92919941079177) (lf 92919941079177)) (lf 119310502125705) (lf 15973802182) (lf 3195205))) (node (node (node (lf 1433745) (lf 3375485) (lf 1433745) (lf 1433745)) (lf 1387141674337476644) (lf 6107603027) (lf 69826438324327)) (node (node (lf 101715094446217) (lf 13422878792) (lf 101715094446217) (lf 101715094446217)) (lf 16980091037) (lf 104576584825608357357895706) (lf 14093884496544365527102)) (node (node (lf 35736342732825) (lf 11274731560) (lf 35736342732825) (lf 35736342732825)) (lf 46734412161093) (lf 140202699579599) (lf 3490073)) (node (node (lf 11745468587) (lf 126458199326806) (lf 11745468587) (lf 11745468587)) (lf 129206375243971) (lf 991333) (lf 3277139)))) (node (node (node (node (lf 303109) (lf 3408225) (lf 303109) (lf 303109)) (node (lf 15906250925) (lf 136355146301546) (lf 15906250925) (lf 15906250925)) (lf 13758980293) (lf 131407546245323)) (node (node (lf 5570207763) (lf 1187973) (lf 5570207763) (lf 5570207763)) (lf 66524816023607) (lf 990910679573102740) (lf 893009)) (node (node (lf 6241361947) (lf 10201735192) (lf 6241361947) (lf 6241361947)) (lf 17114325167) (lf 51133398294557) (lf 141304157634752)) (node (node (lf 29140078338083) (lf 15704342580) (lf 29140078338083) (lf 29140078338083)) (lf 47833655337027) (lf 6778806307) (lf 3244331))) (node (node (node (lf 110512261243017) (lf 3359083) (lf 110512261243017) (lf 110512261243017)) (lf 11879702695) (lf 6375989323) (lf 68726792478765)) (node (node (lf 1237015) (lf 14362386518) (lf 1237015) (lf 1237015)) (lf 136901614182553) (lf 122609976533143) (lf 140754200232120)) (node (node (lf 14832607389) (lf 14630920282) (lf 14832607389) (lf 14832607389)) (lf 106115557171377) (lf 139103053717661) (lf 3178761)) (node (node (lf 88858040197222780681601030) (lf 116561118134336) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 127008023044291) (lf 129757741613220) (lf 3277117))) (node (node (node (lf 1417373) (lf 3539315) (lf 1417373) (lf 1417373)) (lf 91880723694654925561987088) (lf 8781650092566125297862) (lf 1135037413930401964)) (node (node (lf 31338296188951) (lf 1187975) (lf 31338296188951) (lf 31338296188951)) (lf 35738221977629) (lf 1117012018962530504) (lf 141304224522429)) (node (node (lf 14966595743) (lf 105563317338136) (lf 14966595743) (lf 14966595743)) (lf 5033746499) (lf 52232909938767) (lf 3178773)) (node (node (lf 101716705222821) (lf 138551887888456) (lf 101716705222821) (lf 101716705222821)) (lf 972888033719779464) (lf 130857387475110) (lf 3211591))) (node (node (node (lf 1695879) (lf 3473789) (lf 1695879) (lf 1695879)) (lf 11363464596172608667668) (lf 5839151171) (lf 69826438291503)) (node (node (lf 7969714099905612644488) (lf 14362402902) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1564735) (lf 122610379350171) (lf 141304358887615)) (node (node (lf 87045020344130017658339344) (lf 117659019165736) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 97926090784102505085681668) (lf 1144036915530088606) (lf 3244315)) (node (node (lf 1417261) (lf 139652339056726) (lf 1417261) (lf 1417261)) (lf 129207314800843) (lf 6778593321) (lf 3473749)))) (node (node (node (node (lf 1351813) (lf 3514795) (lf 1351813) (lf 1351813)) (node (lf 1433647) (lf 139654620758136) (lf 1433647) (lf 1433647)) (lf 14832771277) (lf 130857723322570)) (node (node (lf 29138736029715) (lf 11275378728) (lf 29138736029715) (lf 29138736029715)) (lf 35737953542185) (lf 990910679573102740) (lf 1657385143260282928)) (node (node (lf 4093878293) (lf 1187892) (lf 4093878293) (lf 4093878293)) (lf 35738356260897) (lf 6241820701) (lf 3219847)) (node (node (lf 55528894341157) (lf 12885426230) (lf 55528894341157) (lf 55528894341157)) (lf 56630687883331) (lf 7181459523) (lf 3211569))) (node (node (node (lf 237585) (lf 3285391) (lf 237585) (lf 237585)) (lf 12819226795) (lf 7449862223) (lf 68726792429645)) (node (node (lf 47830836387863) (lf 15301910628) (lf 47830836387863) (lf 47830836387863)) (lf 136351858360472) (lf 999917878962077846) (lf 8523833451)) (node (node (lf 2214846487) (lf 15436226662) (lf 2214846487) (lf 2214846487)) (lf 141300197630113) (lf 1135028616763637916) (lf 3195149)) (node (node (lf 126455515504774) (lf 126456722931776) (lf 126455515504774) (lf 126455515504774)) (lf 8486466157489772093574) (lf 7449927779) (lf 3350935))) (node (node (node (lf 253969) (lf 3424633) (lf 253969) (lf 253969)) (lf 106114751766697) (lf 5436448841) (lf 8523735147)) (node (node (lf 10330428900450345582600) (lf 11275395112) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 68723570810925) (lf 1117012018828214424) (lf 140754468700348)) (node (node (lf 12819095703) (lf 119856968712216) (lf 12819095703) (lf 12819095703)) (lf 13356277955) (lf 69825364451359) (lf 3162391)) (node (node (lf 792726454291169416) (lf 125358553464916) (lf 792726454291169416) (lf 792726454291169416)) (lf 58829979623499) (lf 6913040457) (lf 3408201))) (node (node (node (lf 927837191354318982) (lf 3383707) (lf 927837191354318982) (lf 927837191354318982)) (lf 1396149973103861798) (lf 102157552558725185994768402) (lf 140203773485263)) (node (node (lf 7969822190145161560200) (lf 15301927012) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 69823350956079) (lf 999920078253801626) (lf 140754603065534)) (node (node (lf 725166411895472272) (lf 128654135607336) (lf 725166411895472272) (lf 725166411895472272)) (lf 117111747289283) (lf 6376103969) (lf 3277089)) (node (node (lf 4094042157) (lf 136354072559706) (lf 4094042157) (lf 4094042157)) (lf 1053962173398221003) (lf 8120770601) (lf 3408215))))))
set_option maxRecDepth 524288 in
private def p2314775 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x35c35588c8886710c4219475380320054561472980d61ca43a940d795a2035a574c6f106562b2634a858c8fbf118c2c6472f88ea151427640d7916a035c3978b3d11491cbe3518019002e005439784c515d11cbe3578ad31152005c00a801302ea2b2206bc8b50e5e035c3ef87e185121ac23efc7e1098a132445888ad163a1f7c4544b1d8032005438688cd0a3a118c57acb5109192ad63f9888d90e6205a3f0c2890d691f7e14a88a48e5f22d400c801500261cbc55a84c511621f7c17b888d115205d45b880df0fc223423efc4c511621f7c454888d8032005444685090a3a233456ec2eb0dbd2ad639786ae8fc31da439587f3091a142c57a88b88fbf006400a801302ea037c3b4876b0e561cb43f987c5091a0c9c284851d05a61b7c466476d86be0ef2397c8b5016e006400a80130e5e1db426284c9116222b43f088a90e1a1f7c46647e180320054009817501be1da439587f3091a1474466870716e223423b6c8b5016e006400a876d11521c3446687e111621474446c48d0ff21cc43d48ac48fc300640098aab097a150c1ca8ab5115a118c1e587e10e5a20642c28509092a0d7c4464ab5897a0ec45a288c08edb22d405b8019002a004c3b688d10e0e23340ba80df0ed21dac395872d0fe6206455a8aab11622b0e28e848c956b150c2b385890a1e22e23b6cb710e5d19d633a86e88e5f22d405b8019002a004c39788a90e1a1c2c46688d10eda131426488b1115a1f7e28e8463091a1fcc39587df102e0f2c56e85848edb006400a80130eda22b42318ab51162147424687f30e561f7c40b83cb0b0a0e542a184be956b118c00c8013155612f42a1839507962c743ee476d8032005c00a876d1162147424687f90e621ea4561476d9556150c37688830e5a1ec455a88a48e5f22d405b8019002a004c59284c9115a05d406f876b0eda1cb439788190fc6118c2c683cb15bb150c56e4b25802a004c59788d10e0e23340ba8b2501bd2cbe45a80b7165d2dd62a1858c965f0054009817501be2cbc3b34b7382ea037a446c88d0022003a5b8c2fd11492d162f38b44956b2ad413f427784ee2dbe51c86cc96db21f439a87a304e52dae2a986f096d30ec425e4b67871216ca51cca390f4d2d9651c87f496c72c6c4584b618a9e1bb25afc56f16bb1a0c37e4b5b8762173a5acc6e916af2b6440a4b55968e1da25a9c24300fd2d463fa858f169f1cb440c4b4d94da21f25a5c50f0b112d265a387c2886710cc3744b4790e61e92564c0df15921da2412c87310492ad655a83b1118206bc5a2c89d16870acc35a4b4181be219459fc81f0edd2cf614788a0967719bc2e54b3991061cb43d8827e966f0e1424a4b358f5a21fc3e04b338e5a217a3b9c8690ee52cc61d4800e965f1cd443e8afd0dd92cb6376843f0dd52cae2848b2985a61b7a593c2fd04fd2c963b5872d0f8a0c9c16c88a08eeb21ac3ba4b2387f21412590c4a9087a1ba258fc66b0dd12c7639a887d0dd92c6e00c8015163311b42444b17891222c258ac6a70f4621fc4264b138aca0fdc2834b118c9e0172587c70b161b0acc3584b0b90ba2c264398870960f131435a4ab78032005455b4b05898a1aba581c017002a09cc13f8b01949e1e8a57fc5490dd92bf62a184ba95f715a42604af987f2141a57bc7330f552bd62b3870095e70bc402e4af195b61aaa577c85d10e62bb63d2827295d71cc43fc48298e1a1aca3fbc829108e1fda569c70b0e1a2b4a574c8b111421224573c27315cb1fe4571c81f0f512b8643987f295bf0e0c24a4add872a130256dc85b15b321fc43e4ac98e562b2256bc56709812b5628786cc95a7234435c88cc8f1f21643c74ad181822292567c7090db52b361d88ab495970e241ed4ac98f4a2b0a563c06b0e961c7e38f877502052b1600b8015158709cc4504ac18c861b7255fc4cf0d5d2af6400886111052aee1d885d48fb321643ec4ab9872a175255bc46f09112ad626184bc95132a243d24ab388de22c2558c59b08ee1a9a557c1370a7e10642138624955b1b0c23786a6952310645484aab898a12ea554c87d11061cd439687a30f821ec4138832701aa0a02553c351080a0f941bc87e510d21f32552c5b90b6a10941c64a9788a62a5a551c68508a601fa550c5930c56183254fc5930c66182a54ec86f153721fc41b4a99889e2a5e123807e952b1b6c20d8a93858e1412548c41b0db52a3e1638500951b07bc1684a8b890a0e541b38364951321cc42e4a87818a030c5424831908e20c2542c1b3036a28f651e8008950709bc0c985ba95030c642b8870494ff02741394a7d81820a0253dc6a314f30dcc2424a77835e09fa53aca6d0ff929ce213861e94e3186437a86dc94df15b42b5807e94db1cd43f84a558012067c52a4a6b8a620172534c2ef1495299e176805c94cb0fe40074a638a661412530c74b14bf012452ec71f0e7d296e38c800894b30fe43124a5780122956024871910d21cf2529c8690e31294642d8a4f90fe1eb2526c7070dfd292e325864900b929262b584fc948f18e4522c2d90d95290e1d884b894830e9c51fc3f306c928f6035871d10d61d2a51dc74b00d528e63968874946f0d8430f4a358bc62652519c2a3133d28c62f189e0945f28b44cf82a3130d28b61488297131128ae5128a299412289e2ed8a10944b17bc511c5e31409) (q (ReplayFast.packedGroup 6 0x21cc4274c0788da0e6c1b984a914ea1212602c2ad02ea2d3e3558589169e217a600cc01126624bc2a18509011a022c0258897180a301a59ecb3d17a5301648f846d1809301e48b80b501ed30160538bd318071fc439a87fd17d1300603688d701a12ffe597885a97fb16cc49d4bfb818212b25fcc3d912552fde3f880c10e6a1ff42564bf5974a09c25f9c65b0dd12fc628e848497df11b42424bcf88c621362a285848fef2fbc5f1884d0a86135448b8371124603043fb86b10e020a2417b891f04e62c0414047f7928618ac38387f712952e9659787a2909b2f8c267892f174a2fbc1b889430b26168c027804d0caa213435d894b0e0e1b7436d82d30a12247c5e98ae504e92136236884d0e6a1fc45e985090a3a252c5e786da97df2f8c267892f1286253c35f854f174a2fb632f86e8974b11b4048808b10fa220c39a872d0fe220045d24beb8a8a2fa625680c112452f9e39a884d909a1a9a5f2c2d30dc11fde4a1859306e21aec3fb851d17c91fde3fb89330d9221d439687f517a62f9649784cf17c717c44954bd388da121a3fbc4c517a624bc2d7851d0fee12323e4c1750fbd1cce39987c897b70ff42824bcf8e0e253c32f8a6d8a9e1ba21b8c19317c62f3c4938bdb128e0dc439587af128629b448f4aad82ea0362536c6ad0512064c2c9808f0116067448d82b703be248c48b81a9050609fc06082f705fa24cc4a784c517a624bc38080a70ace24dc2378aad091229b44264bcf97b6251c5f282b3179d2f960c98be3979e023c04581e497b70dc4395885d17b52f8614b892297bf0bdc5eec2eb068d2f6e0c98bcf011e022c0f282890d552f5e35d8bd697b311dc52d4bd78c661b2a5eac47108e6295a1b8c371179f246c0ce891e8e631eb443f87668e371c1c36d4371909e064c4a185930b462354449808f01160204027804d0bde251c0ef81e503520a2435682b3056e248c493891f122e06640cf8655179e0d9c5e9893301821cc4141835308da11e43d6892f00121cd426787190ece24ac38d816f06e22eb25e9c4c9098a24ac1b9892e8e63245c048808b0942030414186a70f661aec3618731129624dc40286db095e14b45e8c39507aa13625e7c7f30be224ac26784c9125e2c644994bcd85fa2f2e13f87b10e5a220c3754bc98cb6173a0b7c16f014603625e3c0090f1a1c76435871c96eb2dd43824a6194c201aa5e2c0c1095d2f0e10181fd06592f060608282977f0bac36e4bbd8a5a15d25d7c08f011601bc46b8bae97770bec062828097731854306840907c92ede0b682fb06552ed616c891e9633029c58c4bb392462ec6148891e975f06fc0ef4bad8e7a01225d5c4c909aa24cc48b8ba988da2e9e0538486974b12a4244839506ce0f5252dc71b14b52e8e1cd84a897430a444914b9f86220d1a5cec2d90d992e6e1ea892a8fcb21a43f24b9986c2105c1c84af385e62bca5cbc421083a16ca5caca090be228ac1d889d497272a441fd4b918dfa1c0418a8a96971f108c1c64b8d971a25cc2f989ce971b17f42f8897a971727b45c4c5db13dd2e16178864d0c9e2e125c3c01f004222bc2fb85b9117d2e16367805d14d70bcc36f42f18db61b7417886ce906f27dc26289e88d9f14cc53544e78d9e21bc39a8837109a182c27386a697070ebc2e74b8185461aaa5bfc017002a09ca5bec6c116e11f8e42387e2962f2c5c0e488a105222292592c3ab001d2c5e0e488a11607005c00a8aef95de1aaa561c6290b651f861db800e8f4b06a413f479395c2217213bc21900b9072646481c905121ac4464827703922b4c4548b251141072613b88c901ae22640e486a30032005c00a88a104e61ea439886af0ff21e4a0e4c2770d46232406b88990032005c00a81c9114209cc3d487310ff21ad43c9c4d3162d0726464827715a622a406b8899002e005415b88a1114a227413987a30f4a1cd4395887d0f261f0c0e488d105fa2c0c0d481af118217542e8865b0bfa1bc4456854f076222d213bc8c904ee2b0c3f04b7b8e6a1ff42544ac384ee2324450828901ae226459288a90e1a1c2c46688d116f62b0c45a4b7b8512035c44c8b79899a1ad25b1caed0d912c9614588a495db2b644374277919209dc06b889911422bb445a8017002a09cc3d487310ff21abc2698b6295db035c44c8ad5899a1aba568c5b30da6125213dc6290d3d09de4648ad504f6035c44c827711521c3438588cd11a22b0e2a78b250d6909de45080d71132005c00a8ac309a6135445888ad16362bb413b87f90e56233439888170e0e1ea4468826d08c62b442a7831f0b192b0e35a827b9142035c44c8017002a0ad415b88a51152227413987a30f4a1cd4395887d0f261f0c0e488d105fa2c0c37581a9035e196c2e888c08393005c0098255039209ec3838ac306492dde2a78b7095ab232406b8899116a133456a86b495db005c00a8aec84ef0b6428e8017002a09da56ac0d71132133445080b7002e005415a88a5115209cc3d187a70e6a1cb443e88750976150c5b888d10e0e159c46688b905b22b525b8c2fd0dd92d4655e84a8968b21844004b3d94ea12a2597c87f0ff92c9626984d5116222b458d851d163b118c3fa8b4f0b092b4626988b116362d345b047bb80d60c1c3a7883f0f75035e06b88a095870b6446640d781ae23241548017002a09cc3d2872b10ba) (ReplayFast.packedGroup 6 0x3040538bd30502293c3f84c7b85022a1c13f474d8e9a01aa5f5c11302052fa649b804b009e14ec5f484d109a631ea5f4c509122e2fac4a384cf098a24ac499854508ea118c2c2881910c220045f44c6b86221c025f5c91718fe2fac635893299030c444934beb90b621fc3fe847517d531fe63a891e98fb1ff443f8815185931ee4958c798bf2251a63bcb570b1131d615486aa86e30dc43804a8b903e2072395c04f00961cac29f472d8d7618b4364472b92960dc44918311124e0bdc388850911ae013c02588970a82003c165891f0a0e0b6414583f906c2250c35d86cd10e221d4395872d0f8621743d3832704e205d404e89170936134c355894686e3013c026804b15161c1c385894b124e14fc2a08c750cae250c316850911ae225c0078923123e0a2c16c86d110ea1cb43d3827104de027439a893b06e2126c1bd8be298eb252c388850911ae013c0268897001e248c5d8891f051618a432c82d907061b4443a872d0f4e31b61378c19832616e25deca9d0c192a2e4a387110e0a2a2c36988d7112e003c5de8be18bde24ea5dec5b306fa31a25dac0b705012ec61fc8a59059e141a545c04f00961504545867918792a2e46b8897001e013c02686570bde24ec39ac3830b651c464918be115162ed44a38bbd18da1c4449985430a1201c40368bb10dea15d427a892712960244046808b123e0b641458c1910de21c443a87350e561cb43fe88170f4e16142c4827108c605d404e892b122e133c1ec80f7072a02dc2584c1998321b325d8c71112662f844938bb5128e2a2c5de894b0a86142435784d318ea245c35181750b12205c3958871176131d62698917189705d45fd8c730b112f8663683110e2224cc6368bb5128e248c385808f011a0d241a3828905660ad4169891f1236245c0608be110de21d439a872d0f5a1e9c14181c504dd2f861698bbd1296142436686d10d761af43148943126e13d41628624976b2ed44938c6d0a122ef44a5891f17c2217439588710622216c39a87fd0e22023c046807100da15d42fc84f51256248c62586a30d921b34314862d05a6250c1a386f50c3d312e38889331516150c048808d011612b42548bfb016e0e5448b84d1189603da5f0cba10d552ed65da88710e5621745f04bb58a122ef44a58a8b0a8617e4602892b122e31d45da86d098eb1344048808b0c722b2c49d4c198da21aec3148c1898e72cbc40a4c71835e0a0a60ecc1d10e12ef63888a8b00e201b45de4c6f8e56213c3534a538012294c3bd4c6d8e2201c4036857a8e231c445458b05128e318c635c4c318d317e44954c638bde318c49d4c678cca1ba2632c383001d318e048808b18c317e4565892a98bf18e43644c5d9106316639687b10505313603688d701ca0332512c87b15ee09ba388ca25189a2a2c2a185090e22251c2628c58908321f443f884098b3253c4a586b918b21ad41598c5d10fa1cd443786c90c5218e449d8c0d0b69317603788d70dd2196c332893f037a174262dc68b0c3d3166491894f0d72249c5b8887d0e6a21bc5d8cbb50d991c46512807100da15e427b84f5124631344a5894f0a86142435487111762316419883390d561ae4037804d10b6217439a872b10fa21c437486c90cb618a4168861f03e931664918bb1144a31344a5894f0a86142435586b9011e023442d885d0e6a1cac43e88710dda1b3417b82d30681315e57686cc98ab1b24629caed0dd131462c486cd189f2c2440b4c4d951601c4036852d0af1312e24983d2944b2a2c025804f0ace14fc62589470bf224ac545804b009e159c29f8c4b128e024404584c307b60f641c483b11449312e3838b04989301b446b80cc988f04042764b3186221bfa545c04f00962a2c59885670a752f7e047808d17be1bc25f0cbe10d5530ce3788c1385fa248a598c04f009614ec27a8a8b18021424598892297db1afc5f64b31929e24bc2a18c330d461afc4a18c13128e2cc44958c2d102e1cac3f9848506ce0dcc622c93b1887190c2d94b3191ae225c2648b31187f024404583d8982717e44958c130bc630fc620c3b1127d304e2fc892b18661a8c42e872b0fe612141b38c13187b178c49f4c1391ae225c1d88c12986730cc49f8c3d128e17e449583b1187e216c39a887d17921ba261fc09101161aac14e83d90996245a61ecc33127e023c0468c3b125630b440a873510fa2dc4376892705ee1c345ee4c3b8122022c61cc3b109920f62619c6650dd221f439a8815185a24ac61985e3128e30de26486b498671994374887d0e6a2054616892b1866247a61ac1750b1130ce14486650dd221f439a87a3011e022c2f1894709921abc3868927167206a40d7891b056e077c48b8c31832630be0538272985b118c2c24b3985fa2ce45b84c2b910630a643087b0905f21844174c27910e2bac2424c258c86187a611c643177d30860538c1f890e1fcc60ec72b183721743554c198c3e250a60bc2ad0d553006027804b0a812a2e038806d0af6013c025854100da01c42ba84f5125e24cc6008543182e248c48f89470a86142446b889705221aac007846d10b6217439a872b0ffa1fcc54584a8982f14246018c158e0e1ac2609c365001d300e6018c1189aa0adc4958c0f8bfa246a606c04d112e0692601c92f1266245c26c891f08da300c5d54c0b900a207c3d94c098ffe))) (q (q (ReplayFast.packedGroup 6 0x1a9c60484a897bf0074010849c97571c1437e83110e2d235e1b88be1128d1ff60cd87f985aa09ba3f9c06b018e1d3c41f876486e30dc449f87f318051fd616585068fe71fcc5fe8be90ffa14b4497846d06e224fc25080910116235c03885090ff224ac1cd87f5129e2fe42a78c8e8feb1fcc3fe87111936327a3f9c7fd0e221fcc383870119022fa43fe87f30e0e1c4438082f706e224fc2848bfd0a5a24bc6008bab0fea21845ef8c038bb624ea5efc7c50e0e190c36e82d3187e1ac25d5cbe90ffa2ff4284852d125e11b4242871117fa0dc449f87fd17d214b4497850918020d9c2ed8c448fe714243888bfd06e21ff45f4852d125e3004236806f112e01c4027894f0d16153c5d586d30e1a249c5ef888310fa1fcc430887f06ce28dc1c687f51002205424684d5095a162406a891697bf0dc449f866517fa153c6194bab86e224fc4a7866517d21ff45fe854f0a1214b44978c03124e2f7c5d5891e98072ff43fe8be90a5a24bc284891f18062eae441887d10c221fc3fa881517562fe44954c0397fa0dc449f894f0a9e19946194c0188da24fc037807112861a1c32e8a6d129e1afc2a786e9110621f4430887f0fea200440a84ad17f2162449584d5122e2e6e06a8bd294db1c1c37e4a658d7618cc364488d8d7229b240ec6b90d911ff65fe84a106e230043fe893f0bca304c49547fd98020dc449f84cf19411fe61ed83d906fa0f023f9c0910116220c43e886110fe200440a84a9185a0e545cd437197d22994296881d0ff22ff425087110a121fcc1fc850717620b2c369837118061aba3f9c93b125e11b4250889711ae01c402783911246247c3fe892b07760dcc2e784850cf21fcc4468bf88ffb11b4048808b07b60f5426a8bab072a245c3f880c110fe1ff42574a65903a1fe45f48711112e235c007804d009e19645d8481d8ff22fa45fe889711ae142440e894b0a5a190c49785b308da0d9c24287f310e6205c532867917f224ac634c37d001d20763fc8be917fa1c44025889711ae013c28486c70a823354495881d18d2253a40ec6b90a9e30b440b881d10e6207c43888870d921ba4314865b14c933562678aca99a318e41b98cbb8d92320e5b28484982321843fa4bf9929e153c61647f98ff21abc4a187f917f22ff4284872b129618b435d894f0a9e2d8c5f64bf997fa2fa4048808b0a1214b449786af08da1c1c4a7865f0d7e153c374888310fa218443f8801102a12a4616839517f1209e43088268ff3013c02687f90cae012c2a0848f099e16cc49585f11275300e358894f0a9e300a3fccbfd17d214b4497846d128601bc03887f90e0e253c344854f0cbe1afc2e786e9072a2d423fcc5090e222ff45f4852d125e32ec49d86b1051212840378071123e304448b84d9014e2eac3fc881f0f5233442dc83cd0b9e1a2438082f71906248a668c19304e532ee35885a30fee247c053891709aa30f615b8b8c97fb1c4403688d7126630f44a38bfd099a32ec499889711ae003c1db893f126630f44a38bfd099232825fecc3d128e33445f489330e22225c46b84b917fa1c1c38082cb19b2003a3b5c8610ed52ff64a7871117d224cc61e894719a212e425d852d011a022c036804b112e235c4918cd5124e0bf466b86d317fa033405a80fe99b30d8c2834bfd929e248c05b806f112e235c038828905021ed43e5888917fa24fc345866514ca1bac35f894297fb225c0278c3b076e24ac1c685f117f9335e61e86af128d335603688d70e1a335a668ccd519a1335e35982b50199335661e89471266012c02784c50a8133464a58c0119a2247a669c70b0d6533462848be912461c4449984bb016e12e4047808d112e235c007836306be141c24d82c7059631341b88341129e249c35c8ccf85fa331a666c2b90d69331e5ce828b198d332e2618a429993218442f86aa976b0bdc5da4cc790ea33166148280987b30f44994cc38f961ed2532ca650c3d31a63958cb898931afc3754c4185ee248c047808d05fa249c175834101d6312261ecc3d0e221304620806d11ae03342658c6886e31c441b84c3d912e235c3f08c3c9983029c2464cbf8d2a0caa65ec3b7197703342604cb98cf21bf265bc2b1068132d63848c6a9967118c630c1750b1d31062fc8c4112552fa6025804f0a76318449d8be9196317bc4a34cad84622b1a652c8311005304e048808b11ae01c41ec83db06f60f025f4cc1317d21aba61fc289064e0c940ba8255122e0adc48d4c1398c224ec5f48711112e013c609893315561ad425c85db127e30ec1db838f189a126a609ccad126e1c1c4a785490e1a249c5f4850908ea32c4609888310c22004616892b194a30fa609c9370d82304a658c6c1103a207c4438c1398262d82657c5db127d32b6025804f0a7d32ae07b891698c3012c0278c610a7d32a61db8ca7912e235c0074c418122022c2f18c4107b12b2e048808b159532961ca84a89947211c4224ca18bca24aa632c3610b6531865f4804b112e235c0278c61128e326c2d98c650a75327e38386dd193b0b043804c9b8da61aba630cbe90122022c025804f18c214ea3c9c793090932663848bbe992f225c46b8c64992b11d42a28c93873632466168c8f98e612a2646c48715c71fe4571827099170d9c2424c898cca0e6c643cb510dd13216060829517f60bf460582809907) (ReplayFast.packedGroup 6 0x23cc49788b318d233f43a4868919ce073461947498c8e1864322867b0e920b42634c2451a4d30ce63485b8956333f455885b890bf072c6934801934620044f285ef13be33bc479892f11661aac42f8861110630cc4f4870f19fa190c326864f0da6278c02e8bed0a8615244ee81090a0130ce4d1880113ca33bc355885d10e621c41e7833d11e624bc38486830cf21a144f389e300fe1cb4284850f13ba042c61948018e161c344f389e90672268c1e782b30d6a20044c64d1f806e03fa400c4c909aa276c4ad854f111a0304147888310c21ec4400828309622ae60d48ab8879f0f3c68f8d4c9a6b068c0f24d1f9346278419c82b30e161c344f489e7186e276c4c6854f111a220c43087b110021ad426a895b051e030425885c305050cf619e8d1f1a6a27226bbc5f913c935ce32285b69ae327944ed8d6595e2223268fc33d11e622cc68f83ce8e9301fc082805c879f28c468d433d879e1d2419e4ab1870e195a41cc85b0e7b2b645f6433d879e0cec6b989e9067a097c1258339125a22c44f08a310bca176c4f289c913be1c3461b89e713b6263435c888d11062204442886110e6211c4288871107221145588d7113c618b42cc8cd70e5a359434f860b08ea148439e845d0fca0f926b8c8f3125e22cc690805d19fa18a436485090a1e277408482d10c3614121e7c3cf13ca35c43a54d7584de1e9e43087a69ae335c445988f31a3d35c61e78d4d94622792687c873107121f654486aa879f0ce4479892f11661c2c38689e913ce1ae41e789c90bca17c44f089df1a9a173c16982e905ce017469089e30c5a1b2c437887f10fa22343f089da879f23cc45983cf13be176c68743cf8e1627a438689e705661ae419c892f116630dc4ed888d110221cc43883cf05a60ba417386cb00ba18a467843cf8566263461b89db13460d040b383ce867323cc459865b06722c346b84d398396174269ac5f91a372c344f2474b8bf2272239fc6b91ad219c4035874b10d61cfc6b286370c6a0122687cd1f13c10ce632d83391ae627a4332874913c129be1be83648e9323cc45985d10b9e072c59289c90be2277c007835f0b710ce6346865b134624bc4598d3905a60bac17482e7131a279c02e8a6f13d2197c35c89e30d9621d443087a7067217e42f78cef04de27244ef81930c8a343a19ccd3905d6279c346898d05a6196c53789e90d721b2c437887f10fa197c4f1866b0cda268c174892f11660b9c02e8339125a23c46b1806b0e9221a44198d1b0be2277c690c6450c3e105c2d94d1b8cca27940e089c90c0234d42d18d2113b529be4d188f3125e1c2c4f28a3119de1c142e881bb14de277435586bd1a36217269cc65b1ae627a4332865f13c2278c6b988f3116635344f2870f0bf217bc4e48d3913bd3536479892f11660acc1a085d10b9e06ec59286b5001e0edc1da8d4c9ae723cc459870b1ae3279451885f91a3e27226b7ca4b0db9300e601806a9adb08440fa4d6b8a861c026b4c5231acf0b843664d658d961b2417082df0a420122117c231045e09fa6b1c3051ac315543764d5f81460b841384d5d860629826adc4fd13b9356631486e08e8b012440987449aaf15646aac4750951354e35d8d518c5a1b2a6a7c50f13b9353603f817b09b1352e060828f0506302c2584d4996121ffa6a3c4cd0d6535165f68d4395da1cb2681c0b7050533e60f183410376003c67c83b70b9e13040ab8d029a8314843644d3f83a2175269ec6b90d951c7638e80089a77142427e4d398c8633f252ec50f0e591e7e12b804914ba1e7a3e8c8590fa134de0dd85d49a6b196c3328b5b13c134ce112822304fd34c604e82708f9f21ac3e74d2f8c56278a35bc4d50d6d34ae32d86e71a5534b609380b49a5712c41ca85d29a5300dc07a4d27964a1752692c65b0f6b0e542e747ad806e135407e476f8d7a194e28786c88baf07940f18193035209bc5808282879f0f0c0e0892d116223c4385870d0d6a27a44f384d512b603041478653050606a40f18033079e03743b7881f110e223432d86650bae2782329c0c10a9e1ae43d687b510fe1f2c40a87671112163406e888d19c2117401a866d0ca5348e060895a9a43268c4ef870b1a3227a44ad86b90c72030414786cb10ea21843d387b104de0a0c0c981a903b9347e0078d1d8756173a68dc87310e21b2a68cc4d50d69345e33c87049a2b0d0c1a482e902ae05fa689c1f505a134461d884cb006e078c1ec81bb097a12e4065844700fd343e1c385b69a1b106c32b4d0b83260792684c66f0dd1341e0f882d09a0b08340d34d0388aa01fa680c3a9097933fe0c9826e99fb003c67dc37d0b6533e60a980cc99ef159c382412582a204940bf4cf587ea0d92679c47513b933c61c385b299df0a444c6465380d6300c39b44a7894e0a0a328c65100b6194a676c29113451f5643487d499d7016402b865499d313f410e812915220172673c3af0ba933960af81631555338e43a88190a461b3408d858899c30c1466fc5630dd933763558a8904dd336e29b853500b907660ec83da99b315342c6842f0951335e2cc86a6954b2a94650c0210b712d4e0178b52993f0c5c37f4c9b803a008424d4a7988de29e2640c4c509313116485807e987f057c2604c3394de1402604c5910b26283a601c8690e9130061b083fc97f327fc26789cc97c3)) (q (ReplayFast.packedGroup 6 0x23ac007484791ce003a41fc90f001d207e485800e9027244c007480f920e003a405c8ef001d2026471800e900b236c00747ef9206003a3f6c8ff001d1fa646f800e8f7f23ec007407580ea003a039c073001d00c6018800e805f00bc007402b8056003a03bc077001d00b6016800e80931efc02440098f7e002239dc7bf0e7501ae409806a8e4b204c3924743907e1d0a393c83f0e4d1c8e41f87228fcf20fc3f4472190b21c823c3c8590f0d1d8e42c87628eb721643ad47cb90d61f9a3acc86b0eb11e5643487948f1721a43c5475f90d21d7a3a8c8610ea11d1e4308746832321cc0c8409b90e6026a3cec87310151e6e43f880884671f2c11947718f961dc2220c81f08811e0e40f880e8f03207c4024209908e0822362c86d0d891a9e42b86a68eab2154353475190a21a9a3a7c8530d4d11fe3f7847e88831fb422042338f3a08ca104c79b041106463c081908e8f1e0c0c8409b8eaa026a035c75100d51d0e3a7806a80931d1c02447418e820122393c7430091002639380088e4b1c9400447238e460022390c7210011139e35d84e695530a3c5544a87804a2a1a542c027150930ce0068cbc972300c45c84719802e1c620b7c2a102dd2cee2cc8b3a8f5b0adc3d64b0385222c0a612c2970d552a8e0188aa2819300940644177810a05da056c0150159095e04382568343005c0d040c7804a031a0dcc027037106de01381b6874700a41d143a580520e921bcc01906f12a9e00c8aa686ef00641bb4035802600d2055c0150155300635c8a44977f1ae43754a9f8d762a7a5ccc70d177d217e047885e8edb00c43b64b8f80422e3a234c09108d10f0601883c0877700c41dd43bf80620efa1dec031077900f6015803c88d7024423544678122119a058c01d016102ce00e80b2816b007405a4261811e09820c1c08d030500e60158038830b02340c2403b805600ea0bfc08d02fd2a5e0188a96819b00b406640cf805a033a0dec02f0379034601680d0871b00841c64263811e098a0c0c08d030106fe01781be872300841c8438f80420e3a1c9c0210725069e00f81a6834b007c0d24125811a0492592c01d1a59298e20b8c0090e300845cc47198b22166c2ce800903421c64434878490bf082c13147e182ea0a8419347b1826e150402d82f4866f00dc07e4331866227943f0833713460c444f488f3125e0c34187807f05ee217c4f38871131a0a44531888310c21ec413f81a90bf2339c4e44a6385ee24bc45986eb18921b044f189dd0cf60fdc30f862714960b34531485f93ca1f8419b89a3062227a4479892f061a0c3c03f82f7164a33bc6b883b910bd2c9619b87e1134621c617b8cef10e12a6642086ea909f21cc4278cd694a30fdc30f47e1866235323a5cced13190cc61988b0c8e93176c4ef4331866e1d244f28331062223cc497830d061e01fc4d182f70fc233bc3a548718cb617440d4827f108b2944355474b93ca27a4387884510be0ebc3a5485f8b9e175433d81a913c609fc6158c48908b196c32f8bc913c6112c61247e18fc2277a400c3f709f91f863a485ef13c91eae1fb867b0c3d1d261988337062227a4479892f061a0c3c03f82f711661c344f386b90f561bac440887310e21d24479892f0b9e2a6422a867b13c61cb4284850f1ab51eae19b88f3125e0c34187807f066222cc5e48749876a003a198c3311a9917361d684b8867b07c4312433193c20cdc19889a3062227a417b870d13ce199435c86eb110621843d886b5131a0cf41e7c5e513910cf661b84d50677276c4ad8339851e29f219bc8f3125e22cc19c833d066e27242f289e1079e092c12e85f90be227944ef82b30d621ad419d870d0e16279c4f484630b9a276c4468885108e211434f86290b6616d40e5800f0baf0d7c2ea45cd899a173403d86890e9216d40e587e10ba9173603f8455197a003a1e7c337139235dc5868337139235dc19b89c90bca27842f889df067a0ce44d188f3125e22cc159870d0e16279c4f4898d0d720f3c16982e905ce01742e689db111a220443988710d9618a42d98381001d173635a88f3125e22cc266895b00760a3c0f281e30bae064c2e680b704de13043d585430f96222437443cf8e1a279c38589e9066e272415986b508c617944f0833911e624bc459834102ce0f3c4ed854f111a2d5c2c643cf8566133401d8cf8866f217c6198337131a0bac4f389a305ce24bc45982e900ba20041e783391a2a277c35889e5164a0a444f48d11070e17540e981cb18d1345640085ef1a3520f6423883c9867200458689e5186633f62f789de986720041e78b0d164a27a442f82e7125e22cc174805d05d6279c4c683391866268c4f2829119fa34461d88d7099fb0e1c2ea81cd03aa31a62db842107a930ce4008349079e2c3459289e910be26344d189e505220bac4f382e9067223cc4978d71076234440bf8d1502a61302592c85f131a268c4f2829105d6279c16983cf18d20cf242fc8b311e60f3c42f8c33164a34fa619c92f11e60cf41e78801068e33f45868c3310bd33f63428cfc9a4f0ec4260485f867a0f3c40083450686097458689e50bde277c12f885f125e22cc36e86df170a1934098853a90bf23cc49788b310bd33f6341807f02ae1c02634c67913c61aec3168ab1983a1b2a42fc85f19fa1d245584c3393ca17bc4ef83cf067a) (ReplayFast.packedGroup 6 0x2d146088b9b1bd13a6e1b38bee9c7b30445a28a8b17a638f46f44e99989e1b2274bc50917c93a56155817506553a4e3218e5b9cb61882748c361082e0e3a747ce4b09393a36627858a9d17313c2c74e899516162a743c3890b713a1639988209d0711bc2424e818b3e1c821cbc3971ce539fe1c48e7d8986125273dc093019129fe0c98a7e9cf3131c24c4e778a5a126273ac7a704e128e651c82709ce711dc2544e7181123452737c0b71bd139b623684a89cd70d6c1d24a438992290a734c16b14c1399e22284669ccb133c7134e6388960ff2728ce5109f939863ad80ac9cbf16ec72ec85f0c49396e42f85b49cb311842c24e57942e164c5044d858b12161409f817708c2361272ac463185a04742c64e539c961412728c15d0a09393e0bb87430efd39362c6840d0b11392e09380b09c93049c24e4e478c861b82722c41314bd390e32185ba9c8313447134e3f923e00344044e3d81aa16226a7c51d1a9d38ee6cf8dfd0b1235e660181191af138e61c4849a9c6f053c2a68a3a96072c0c4524e3590f22a2c2c4445f8a42117a719c09308f212b2219ca5f086628ea718c66f142138be04e8c809c5b1314269895c8867154c6fe84330a42361c2c640d7802a004c06b80da9c570e242db4e298f522cfc06d4e2787121252712c479013212b223fc003000e11fa711c1410b11388623980a1090d2c862b08b209c3f10f42544e1d8ac22d4433a4dfd8aa637f21b5cc0306d628ea70dc593132d386633289949c2f197c4cb4e158dbe1b7432786ce86d72eb41b5871c9c27165c2ca871c9c23153c6f44e0f9bb62e9c706c47108e61c72705c3670b7138262e783b715492bf63d7888105021bb405b8afc94d729ac52582f09c0f11b44fb4ae395c62f4a5b4c4cb16d13806355885d15c23802702c35518dd380e6018a3b175a376c1ba848c9c03300c3a68a3b175a376c1b587211bff11cc0508c1e86d711c41b584849bfb10cc2c24dfb89921aba6fcc665137d37de32f8a069beb197c4e04df38b2627c26f8c373091929ae2998a6a9a8f0ad46a34def89aa1aba6f6cd9f1b0e16226f5c4710b3e1d425a4c0a70fc22d241384de988da12b26f3c46d0ea1379605482709bc7055c1a34de1801a00ba6efc60d08121852408c6470b7514a602488110a5133a636f86db19d214026eec44d14c5376e28f851b14bd2f560ca819b17a93766572848c9baf1d443ce860709d12b9e0538ae7174d3756238847314b5374e23e87209ba324f44808a609b9f05d406e4dcd8b3e372e23d8c6e9b93143422fc45f0b09371e6658acd16b611540b085789b8b16e42d9821b0349370e3ea87cc9b8309544304b938c862e4c66d86da9b7f118c4e94b938c9e1b7410c820f0b7618843128383089e2e4a6c6c46d1106221c6088b451b1a1d426decab509092dee5bd885a9b7719946dccb59185936de24482731b6b0d9c60c4db38c861b6c36e85b3084636c609b853a8ecb1c8c3b24daf957a1ba26d6c50b090d36ae5b087e10e6622226d4c5990cde369e63788810dd136963ab80ac9b47114c1dd4da187060d926ccc4d31b31367e04480850b1936766c785370a6a292c57986dc9b2b1e746ca84e89b3727b42a289f8926f24dc00687be9b1b2a2c25483c50b0900261bc80090fa50f161ad842f090e121405083c5081636326cbcb1b08da365a6ccc2b50d65365e28584e9086a36026cac4a91b2231ba6c9c13f013204440814d918b22165c6c14d8f8db61b7c1798a4a9b1b0de43e687d514b616741d24d8b98de22026c4ca9106ca109421186da9b03165c2ca8591005212145e98373014236026c3c1771b0b1c9c3bf4d83805210d46c0c3a500121f6a6bfc51b06ea12126bec9910a8a263a6bdc9dd0a8a276a6bcc77b02ed35de51d8d718f960f9a6adc47509590a6e6ad829b054e261a6adc96d052225ba69fcd3f1a9b15242a789ea9a7f27dc2a28a029a5b143c4ff4d1b8ade15c40064447888e11441ec4d1588c211745304d1193e227bc35d865d0c192f5e40f88510fda211c4078c2516162f5a682c0c109610abe682896f055e2552682c29d0536254267cc9ad0c6626a2677c50f140533b60ab817e99cf1144226836499af00c401684bc997b258c2f28958994305d42c54c6988a20f02489c6bd0d7627f2487c50f13f9242e50d86331419241e32e860a9207007c65048ff88aa1a2c2bbc0790af515ce2bb807b0ae523ee03b80730af523de35184ad11e7302c14148ef870a0f4a475c37b07a5239e0b080d091c717cc2fd8a08807b022c01e48df8c5a18e450348cb9196251c02e48db8a1e27e2467c95f0182269a45dc89f0a7e125244fc49b026a1252439c7110a5621ca44bc36106fe21fa448c031005e1762252c4a5050521fe30f88690cb121ce27a852f10d20172436c3f906c921ae26786b490d3187c108862690c305d4155832c90bf08340d24859966a0c92007c8b7001d214e459885290a322ac4284847914e211a41fc8cf107d207e465881e9027234c409480f918e203a405c8af101520264518808900b226c40247ef91861fba3f6c8bf0fd91fa644f87e88f7f22ec3df407f912e01fa015c01b0055215e00f8d0490ab08d442f403d803600f201cc01b007100ee00d803a806b020c011803480ff224403f400d801a01fa007c8f7001d214e479800e90a3)))) (q (q (ReplayFast.packedGroup 6 0x2daa461c32b02360c92206c40b081a2fba091c123064e047408c8bd28247048c08f8bd2917f132c25d48b7833209ca453c66b0aa61ba2124c561190d004612e82488017002c008881f0bde229a3fcc19f0ff122ce181822f0dd522be0f98620915714b424e45a996121b245708c6f0b521212453c903117d228e175834491371ae45ce4895847a06fa02ac16302ba0b42008c00b0022240c45f85f11016132402a4053899a014615b86b28043033403d83bc803f08f40de401d88da029c5fa8bfa803735d43e28324802322dc0288021003a006c00580110a12225441f8e99003e014c359849b0e1a22cc45588091de6226c07f80fb02a60602029c01f116e014c469800b112a20fc74c80110a12228c459846d170e230c64988af185a20646088b4509520e5448188a714f622fa649ce990a12002c68c88050d621c344558ef310112e1e00588b31d322c7440584d5170d2c762368c929147134c45148a79d32173c32d8db8914722dc0058011112a20fc29687bf08ea014c4698805003e3a6400588a7190a214403fc70d0d61007e45b805311a6002c44a883f1d32004400f852d1936133c26987bf100a1b0423a8903117e202403f87ff100e31bc66185910b26230c4078b1d072a0eec33d85d10352228a58ec2890baa06a45e088a680ff002c5fd8846803f3a642848021003e22cc236807f0da61ab42dd88bf00aa2c7445740558042006c02a8e6787ae399c1ed4ef382ea2ea4778cab50b1101fe4598e990a12002c03f8b87900a002c4048eed114d2c761b985df963a121203fc6af00162e1a029c8b70016225441f8e9900221424028801d0036015438380531012229c4738ef10bbe22cc29d8eed0ad615b444d807f056a0c5c77486ff01ee1a1426a87ef120622bc60388be8bbf3bc414488b7114e00440058895107e014c3838e990a5a326c26784d30f7e22bc4028475120603045fd88bf100e330c141828103520bdc37f8455077617542ef4ef18016225460a883e9ddf19e437f40538e0e1c04536824700a6008402a801f06320b0403f86dd0cfe16e432a4e998016150c2a7854511a61efc3838a6d0e02091c18c82cb00fe113c28348958022142445b80510016015436385411936133c26988af100a240c45f88950a86153c469800b101218e423188c7115638ee0ba8c9d85b2163c62786d0918f0c443858700912b0044284805100aa1b1c29f85411936133c00584d3100a22bc48188bf112a177e2ef87ee912b22bc45b889511a6231c32d888d17bf221c5458c2c918f22dc00585d10b9e06a41ca88091147352c4534895915e002c44a85cf077615ac22587f50e09225633c88c711be1aec74c8c2c911f30b440c8817168a2c2425486a30d9100465ef800b193a20fc45b88a7114622ac40488b30a3a240c45f863908da2254447801105160b643688875182235d45e984851c42067c0cc80a917b70dd41b68a569147229c5ef88b30016327441f851d116e223c010801f063a228c38588d30d722f6c36486290c7216ec45f4bdb8a9e1ae428e846d10ea21bc43c8c11168a2b645458bd317f63384446866d1c75228e5ed88a29abb2f9c4374bdb97be22cc0058c9d107e3bbc16988a70a3a22dc16382c11aba234c3808bdb0a860ad477688049abb147435c854f0d9a3bb443a889b168a39bc6ae4bdb914e2f7c45988b7003a006c00580550e021bfc2a188e708aa3bb444d80f502f601fc2ba868117b53bbe453851d116e007400d800b10123bbc46983110e021bfc2a188e708aa3bb444d82b501ea0d0c0bd823b00fd3bbe45b854f114e1474776889b056a35740688153061e0d12776c46d17f629d45d34d5d8a9e1ae428e846d112a223c00e801b00220ad435980f509aa059c45785891032205c40a8c11168a2c2456c848509521b343648d6916c2358c1b78399040e357264ecc9d1b2f1c3456e4c9d8016202464e88d3116e2f7c45988a708da153c4558c85113601440058d970f7e3bbc77688e701a205642804eef8302054477485009b2f153c236888f00221b042858b771b1a220c4408c11168a1d443ce8d9709513bae2268504993b1c1c36f88b717be22cc23680510016229c17588ab193a0b0438088e71dd23bb440280c102ea2fec77588069ddb007400d800b01ee03d45c3c4d5056e2e1c3f44c9d8e0e1b7c2a18c9c9dd70a543b880d9014e228a774c15703013b9e16d86d09dcb191c322805c9dc70e7c1d08a3c84ef1b7436d85b5026e09da770c2ed05de336c02e84250db53b7e29686df0db60bb4177842500b93b7608485049db7027424c4ed988ea1d4276bc54d1a093b56060896a9da70b6414f819d1ae93b461408ec305f6300a767c5970ea129560cc8a548c830b7c32086ca9d9b165c6374ecb898a12e2764c56f0d061c12763c70b1a8d3b160ac80cc9d870a0411682829d83027c1384ebf806e0f5a75ec00d00593aee25e84510ed93ae62ac89ec9d6f11bc2764a89814e31d45448270990f19ac1cc8c869d6b17bc4bd4eb383160682714c0a701b5004e00a801303922dfc71488989d631dc44034eaf90de1e6c2744ead95d61d52755c5930ea13aa63748bed0cca283a753c09d09113a9633686ea962319345884ea3805200942574ea18a26121274fc5210c761b22734c463185a117c2c685231cd13a7631e86ca9737) (q (ReplayFast.packedGroup 6 0x2b6443a86e90d1a20727f9c2dd1fe3149c3664fef8a4a0dbc2424fed811a022c0258feb816a03fa7f4c8d50102224c76fc2511dbd3f7e27486c907ba3f7a7f3c295014e0b645808fd69cb7196c32f8e5b12853f963368303177d3f8e16d863d15613f8605f85630959387e21f8e1e96432cbc56c8b209fbf18a430f4fdd910622046088b09090a3f6e3648ac386ce2b0a7eccb651e3d3f5e17e8a7c9fab0fe427e4fd395e22fb27e8c25506593f3e058849c9f9b293c53e469b8d361632544c2a915113f2e0b585888d231a441944fc985fa253a5f4c52d17d13f1e048808b07120f5265dc62d19753f162a185451f593f0e35681e29f831c6c4a5426d85a609b27dfcf2b064d3ef60ba8c769f7714743964ef58e0e253a5cfc08f011a2e7a655c4751b163cea631c07100de01b42508fb91c7e0a24046808b1dea02dc07b809d1956318c4974cab8d5621745708b47195609cc1b385ad032616e449d4fb9811a022c0368fa89deb024404582890bde17e449d892b15960f64497839508da3bd27dbc3030cda1bc2127cb2f15b23c3c33586a30dd108ce181866d049e06b41194fb588da3ece3da84a89f630d9c2d94faf8a9e2fb2655c08d011611b4244809d014e32aa7d6c4fd126d3eae1bd8ca69f53034407e4fa78c8a0e0430f845306c93e960e583409f470bcc5254fa18c56182a21ec54f0dd212a421e83a49f3f1a043824225844a3a927cec2e91f37042409c4f998f06221a7cbc4c509293e56213813700b9374e23d8dd2995b1e7436084e91d6e1bb421c8147012a044c6564ac785da1b7208bc4f309d2051c08b8ac69f2706ec2e8445b88be16142c4845b023629827c8c3150e013e3e3848f8d8d0a0c4c37f4f8b924600344234f8999962b34596c1610199089e3758b2d1e5a089c51d4f8787de1892775ceeb0a013e160548f7d156a2f4a3f3c3e70fce1de27c1c917001a20127c0c28b04fd3dfe230851b1eb53df60b9851f0b113dee32e89969dbf094c5304e73869e39ca005c00b1dbd3b860058ee09d7b002c75e4b1180162c42772c00b1dc935be0058d6e9b3b002c6ce4277801609da674c00b19d138560058e1494d7002c53542f180160bc26f0c00b1bc1363e0058d8e9727002c5c94075801601d247dc00b11f521ce005887280e7002c039402d801600b203bc00b00ed00be005802e99af002c66b4031801600c2448c00b1121336e0058cda970b002c5c24af380162bca367c00b0d9d0176005805c9497002c5254a69801629a27bcc8d50102224c707c0a702ea22dc7a780df1c1e1ce401a47118a0a1c4428348cb86c60d7c1ca871100da01340258071009e150c1d583b7125615d44998505058e0b3c7bc894b0dbe1c1c4654f799ef218a4312862d12853de6026804b009e223c28e892f093a125405884d3119717e44654f77826e04ac16846ef801600bc01885d50fde1bbc7bac5db0fd93dce24e8f71826602c27b5c425071d1bbe00586ef1eda207c732880b005e00c42ea85e50fdd3da636085590dd13d9e1c28f63892a127426880b08ddf3dc437786d31ec63d9655f880a9ec7002c3778ca719b6193c2f887ec8ddf3dc453386ef001d299e0058f668ddf002c377853500ee119c018802b14ce202c26783d894cf002c377852d0f7e151423a8509005e00c46168819168a2e8c7b146ef801600b401886db0dc20bac4288f6b0f7e3dc438388131ed23d747b286c109821524377800f110611d45a28a6710163dcc2544a678016329c2678499092a04cc1c28a669ee7002c017803107363d8a7b8cf6d103d3dbe20b83fa9edb002c01780310bc63d8a7b5c00b0dc22a3c36d82eb1ed21c1c37a881f1122178c3f74f69801601cc03b87150af63d9e2628cd69ecb0bf44234f5d80163d727b1c5d50fdd3d86098817e9ebf19e42ec4f5d8cb6199444887ee9eb7153c2c24f5985b21b4252ac37506da29527abc4af087612b20a1c0bf095a050c06c4f55818203627a9c67d115d3d462ac8bec9e9f0b540cf826c9e9b11d47a5c54509513d261de84c09e8f0bdc3804f4188ea3d027a2c45907a93d0e1d683d49e8315642564f3f85aa09447384f3d8602298279dc6c10ab21bb279cc4750a8a12b279bc51d17dd3cd623684ae9e6713f4798c4550c3d3cbe33f856b0e093cb60a081430dd93cae58487c29e531aec366422d8a122072111c22d04453c9e0c3826e8447088c1924f2588e631ba52bc09314ad1a6e34d832c9e471aec4274f218a2a1af43664f1f88de14542434bc7978e06e278ec2d504de07f60fe83249e370b541384f198f862c245ce4f17831e1e3c0dc4f15848e0c6a789c2d905fa0a2c44188890f4e30a4399826f04fe070c788c2d906492eee1458bba9bcb0b5c6f24f0f8ac20e642544f0d8cbe3122585cb0b18493c2e36185990ea93c262a28bfa9e0f0b64053851d04e21ea43d38aeb10ea121c3518b9c97ef11bc5d4855917ed3c1606d873105053c0e52788149e0328e43654eff837a174277ec67118053bee1828281029a1bb277cc09502053a7616f8e9c9def0c1405e82809deb1aac5ff84ae9a5706a46954e9985ca1c9c3db4e238a4a1b22580cb0104e10f961a883e49aeb1f641d24c9b8aa2388a649c0c50959321e527828285c71c9c3db82e297eb2f9c42d4b87847609825b5c2f71207150c38248d38cd6) (ReplayFast.packedGroup 6 0x232c74d870d1296012c31689430c4a0b1416485b5034a0acc1a048cb90460d7c465806f00e2318c5d24e9b872224ec63c804d0b6a2c340d24ba58d122e7e2e78ba4919731e44118e9b06c21c2c026804f173e3f1c63188cb0cad3f1e1b88acf0c4a252c4a18fc18c5a012a5cfc2c5173d3a6e63c870b161a246c03781bd1046013c1e1838d00e22c141dd8e9a9f73152428785849e0f173c49f4ca995c22fba60ac2a305b23372411cc7910462e962f2893e9047208c499804d009e0e4449d85b318c6195c2dc8ba5195230525d2c3911b8a24ea411c5e5127e0e4449d85b918f2013402785b318c6195c0c9806f00da01c471f8dc5124630541ca8fc1125e208c2368917014e0a3c5e28ba504e5305603780710baa173c0e68c150d11318e1c8893b0c52190c6314e3d94fe1272631c04b1295240e26583da89af2174570807100de01b471f8ba9122e21745708bef06ce128424086a90122022c2f1893f194e318c26b83ab07a9232e38482eb173d1cae43a8e3d10f10f0635c8b7680971cac497851d009e012c363854100de01b40388903128e38fc653892305221aac42e885b15c22c2459786c90ede207435186bb126e253c242894307f213f41b383650ace232c1e04c0d814e0a3c1384903920630341c8893b123601bc2dc8ca7037a0df41af892b1d3717542f6893e9af33a6c2dc4c1386c613f2481c72b125e1474027804b0d8e1504047808b00de01b40388e3f194e240c6098927056607940c986c910ea1e9c6bc8823122d35e66178caf851e248a609c07100de01b471f872b125e0b6452288750f4e304c14482b71e0e245a609c08f011607940c9900104dd208e02580b5011a022c03682b71fda208c07a490380e201bc0368e3f0a3a1ae435d86bd129e250c49b83f90e2213f449182cf0a86159c31389330dea3bb435882b7122d1cae1c8893b0e56251c1b88fb90e56251c6bc8902923f0bf45548b708ceb154c33a472b994e0e4449d804b07061cac2508bfd1f8d1cae1c8893b0706403465790151826134448b891f0e56405e43a8b3318e91cae28486c7103a3d64368894f124e0b4c3958b9ea02b32bc49f85e9125532be4818caf12563f0463c500d80e201bc0368391127638fc2dc8193093a0274491829115dd3f1e24a849d098e02c27e2c2d914493f061c8893b06e235e47dccc97093935e60258d791f5b134c0584d7980961ad415b80b09a2b134c658c2b70d6932be1c88cb11275240e1c8893b1236240c49f8caf128e17fc4958cb19f8e0eac6534caf92360e4449d8cd50bfa24aa626c3710a86153c4998c81098a1ad46268aaa99370bf47c04903872224ec2f585ed128e335449544a5894a2fea46bc70b1b31208e26680d08723168c02681a71f7232c41c88917011e022c15b81e487230e4465747f7920616221e0c93308da0e54037806d00e224cc1e084a906c63f121c8c91f1a2a24bc2f8892b1046326c4a787f70cf20e444a38c3b1266173c236892311ae03041418c0b1af10e4664d894f0fee19e468a85f11256034c2d186a90122022c02785cf16b60eac26d839107b51fde68a892f014e17c44958cb10b460244045804f187624cc3fb900d07b53eae1bd8fce9a2b3eac4a385f11256208c49188d71a2a211642282829f5717c449584cf0122022c7d583da98b3316443a4be385d61b8a411cbe31246208c0d480c1157624ca6bcc395076212bc49948d7851e247a411c1a9104632c44978c9b129e168c46b804d009e30ec49985d10baa11b433c83951286195425785930ffe31bc35d8fc09047208c0c9808f0116077c7dc48239936253c2d188d70122022c037806d00e2013c2f789471876133c49986af07b6174437a870706ce0dec33c894b12860ff431c85930b5e208c5978f391f59345605b80c1159a24ca64dccb117c6326c4978d15124e21ac1598fb89937345449388d50102176c49f901512961ae431c851d103a21d44378879104e304456c8a8b202e24ac61d89330a9e2d844468bd30b1237f464d8231173635e280bc08f01160dcc24286a50b5e064c2fb891b0566079280acd15124e1c345868fb8a0270bac1a5501198ae1baa807c51d103940361ec835f0721402e2a7846d0a3a12a46a4881ca0130a8478350058a921ba268acd151f7317cc48d4b7d8a922df21dec36307793de60d48b269a2b32c42d190051f72345448b82b7099a3fb268acfb90b464014497892305fa2354040889302ea0a5480485530aaa3de43e28819064e0cac0ff82511476376c2c78d1505ae247a7bcc923052a17c43d3876b182207047bc891ea0130a540ba82fd2012220c443888918522a2c3998f7d0b1a0cac230845d1dee3fa2804c2fd0de2196c332893f1952173a574c2fd100e2d14399881911062ba27dcc5a3200a24bc49189330a9e11b47dc8c85122d401e5a2888316ed3ee615b8fb909aa2f8a802c923200a24ac23190071266402448b84d3056e3ee2804c54f05fa05d414a8fcd102a1632803c371009e3e5c2628c81071e0d7c25e8c4d0d6940161b8892305fa0244045806f00da012c03884cf1c7e0f6435a828b072a0adc48b9003126602c464050038a9e29f46058d04a0030a2c4914fff85b209c244bc383112d3ff634586209ff71bb47fcc14b09593fde037806d00e21aac49182911c7d3fd635c87f11822))) (q (q (ReplayFast.packedGroup 6 0x1bc0368e3f0bbe24ac1c8893b011e023404589230516013c4a3826d0d562174431885b10ca219c5708b471946293c5978a8b0e66245c4978de506e2132c499846d177602441b383cd09122fbc04e85090a36135c2da8629010209ac388857f0b0637a405b80f50576077c0d48f8106421a7c2f1865b1e0d1c460268cd91fd20cb2040c07100de01b471f804d05161aac42d8a4f177611b442e8b4710ca2a2c59788d5011e022c040889304de0b542fd8ddb1236077c0d48f8105f20c7c66c8a3a89af01c4037806d1c7e0e4449d81930b621c42048c07100de01b471f8923009a0a2c027894704da1aac42d8a4f0bbe24ac48b892f06e2132c4998bbb08da21745a38de510ce1ccc597839112762354048808b0102224c2dc83d503260e5413784d709520b5428d8ddb0a9a15fc7f48a3b05f20caa48bc04d00e201bc0368e3f12460a2c02789470d5621745a3804b1296177c495839112760e245f48e3d0b710dc6026831d009e0af448b807100de01b471f89230516251c355885d168e0e4449d808f0116029c61781930b7207941b38b9f123509b61c8893b0bbe24ac048808b04d9013e2ef892b072224ec66a8371122e13547f682b71236013c2f3893e809f0dc448b83911276177c4958cd509aa3fb415b8923009e064c2da8c630096252c038806f0d5e1c1c3448efe86e30e4449d8923009e064c2dc836700e201bc0368e3f0bbe24ac66a892f009a0a2c053817506e21324499846d01821224493c0d911971dc43fd4371872224ec491804b1296177c4958cd5125e0134038806f00da38fc14583711266232c77a86ae86e3034c491804f032601342ef892b063a30dc61d8baf0571013e02683911276012c4a5807100de01b471f85df12563354497828b0122022c0278917014e05d461787a9167e03640608933099209b61ed837d194d013e026804f11060e4449d85df1256335426a8fed056e246c2f3893f18761abc4998707129e0bf42a78faf0de2250c6318e5a809f01c4037806d1c7e0e4449d85df125633544978371009a0a2c046808b0f4e30a438d8273185e0b4c04e891709aa03dc36f80b70e0e3f24140404b809a01c4037806d1c7e0e4449d804b05b218a45f285b50b6624bc0c983670a3a248c38d87a90f4e2bac43a86cd0d461212026c07100de01b471f804d009e32bc48b404f809a0a242ef892b009e34644a3404d80e201bc0368e3f072224ec2ef892b009e251c66a892f124e013415a8917014e09b44a5804b0a3a18a42da85b303260d9c6ec8c2e84db013c4a3892706e2365a026c26d009e251c493808f011a01344a5870d202501361c8893b009a012c3148acb834a16d2136c3911276177c495804f128e33544978927056630dc499846d011e022c0f2819300e201bc0368e3f161a1c3468c894b122e1474573404f924e01c4037806d1c7e177c4958391127601340278ba1125e0e245658ae909a22f942dc8933122e318c0c982a91286195c63f8be910ba216c5a38ad91f5e253c24e8709013a09b436f4ba180e201bc0368e3f17422eca5dac6a10dd12ece49385fb12362ecc4a5807100de01b471f808f011602044498bb50a12146c28f86ab10ba216c5a38ad917fa064c0f282b1122e2a24620c2031d312ff6038806f00da38fc1c8893b0bbe24ac240808d04e609bc617809d05a6245c36f8e4705623fb438489431a52253c32f8c4118912ed64918391127601c4037806d1c7e023c04586ab10ba216c5708a4f176a064c0f285b905620d9c6608916976b2d1c038806f00da38fc2ef892b011e02345fe827304de245c04e82d3056234a45da83409767177c495807100de01b471f808f011a022c025851d0c523fdc42e885b15c22d1c5278bb31246320c48b82b103ca078c0c981a904e602746818d28990701c4037806d1c7e0e4449d80a7185e31e62468193189b0d9c2db4c0f837e078a5fecb4700e201bc0368c2f1c7d2f962ef892b07222d9c49d4bd5871212725cfcb4715c201c4037806d1c7e235404088930912123428d851f17aa09ca574c4a117fa177c49583911cfe24ea465c0c102ea153c5748e1090470b6438dc28b04dd175e2eb838c8e232f9413745df872224ec4118c971046013c1e1838d06c224bc38d894f0bbe232c231836700de01b40388b9f126e303c4a18fc1129631341638710989b1b8436e83710e29303e036806f00e2208c1b384630e36253c49785df009e0f0c1c68361173e24dc31282cf0e212e7e2a4846f0a1636f42c2471b8bbe232c493882306ce0f0c037806d00e2013c5cf89430bf2251c1b8871b1296303c497838d0a3a0d8431282cf0a0a38fc49b82d908de320c7904c0f90460e4464b893a973f177c7e0894b18f21c6e1b8871a8bbf31e4631804d009e195c41183c300de01c42ef87070d122e7c026804f18c6195c2ef8707129e0e4449d882318c6250c35f85b11196249c047808b00de01b40388e3f124631341458b390352077c60745df86e201340278c630cae0e4449d88231d361b7c64b882300e2318c531836700de01b449782c70582141438089370a86142c23785de9d37318c0278823078601bc03886891d362e7e1c6835f173d3a6e631806f00e21a241c8893b10460f0c1c18b0507762e7a465c8cb194d2e965ab8f5a91970e4449d8c791046023c046804d06c2) (ReplayFast.packedGroup 6 0x278a85bc4c10972133476250b588d6115a859c68900d942c670b899ca15f105c1b0838ca15b27542f28a10a157035c44c50a98c5a286a853c9b50bca26fa852c4fd2147298c1b08076a14326cc148899c94670d7c1dd4a2d945a26bc14589c2945b28b4519509f941a42762f889d8a0bf279450e89f308da417a84dc9bd05b2264a84cc2d91561425e4eb85e91425425612a89bca127237c505862b143142168359084a1231bb4375866520ed08fe123823f0c4142168428a20a11f2654846c5e5131503ee07d80fd025a02d2845c9e30b322782838d07113ed422657986e0a10f14744ef50858d721afc50c4e319c62285a841ca070cde2812839d07313ad4206502907f8bca273a83eca0b142617844c1507b9442153c4fa50798a9e27b283bc54f13dd41d650685db142941ce2f28a12a0e327644f48a150a3a2c72837c9d90bca2852836cc09140e16645025069a0d227da835c6b90d76286a834cf3713d1417e50b905f13c9419e2a789f2a0cb1b8436d82eb0e29418e4f990618bde27b282fc51d1125417652286c90a3a26da82dc99920b317bc4c95057950a09fa82ac15901a1414e509851513f512963ff87af094941467758a630a09413e24e809d10fa09c2826c52d1c2a1b6c3218b11025204cc775850514c61272825cbef090a11bc4f5504995361d9a823c67916b5411634185cea08712e425d83b901962ff2185c7bd061541061d885d28487090c0de503f90e20f5281dc571207540f66658acd0ae215bc5fe503b8ade24ea81ccacf0dbe0bcc58850378a162e9a2e6c4c30b9940d624d889f016140ce16c8326a063250c2ea502f8fb21d02816c3b70bb140ae0068812a0531e1c3a05027876e00c2812c00d001d35662848d58a0471c5c380421383c607841098262a04319fc382501f8d061a145fe501d9a361302209c187045207ec2094b5996b2162a74cceed018230bc00e851d0a3e146c556819f1d31406e2368be09e23109c3868f11068e0d0c09882b500ba084409282d09e23109c10b805d1eee08d41304efd85660d0c1a2825f02620172722c6731df9361618a86fe980332047cb8133084a01722e3c50109fa04241f8805c83870b64111832504de3c740e18413837236140d042278d720bf42e3859b0825080616c86b90f8a21d44418f11064e30045ce8201044e04747224c7b98521d442cd8c7a9b7b0ab44ab829712a90ab6156829d133d295e28583731b7a2132209c2d905161bac441888111121e9c6148b090e6609fc1408b9d148a3c741388f270242104c52b50198e1a367274ac2551d29368e2e88da30ba9405634286fea0270ba4173805ca01b0bbc800c2ed00b93fde36f86db05de2c427f6c3df14c13e8e1cd8be083fb080c0fe404b80963e8a7cac04b1f29002e025800a9dc3012c7704b1180962c42772c04b1dc935be0258d6e9b3b012c6ce4277809609da674c04b19d138560258e1494d7012c53542f180960bc26c7c04b1b1d2e4e0258b92801b012c0064d1b8096346a66dc04b19b52e160258b849723012c5c84af380962bca367c04b0d9d2a8e0258aa28073012c01c403b809600ea54bc04b152d0176025805c9497012c5254a69809629a2171c20705c53fa62368bf597ea1aaa7ebc47108e62a127e4c04b0a5e14ac02e4fc788ea15145d14fc1898e126a7d3c219034d3b061508ec0988b012c6224fa1809615ac2b68c449ef7012c68d881e9e0f012c66d86569df3012c1ea83d109aa00e277ac04b14961882281c4b90982132c06642c380960bbc17682c300ba1b3c1f885029dc7012c00687e89d7b26ac2f189ae9d3717542e782450379396e29585049c9f0bf43784c858d46153c6424e3d9c12288435e8a029c131ae43608a008eb31d643b04de180960e2471385b30b72227c213821b00b93766225836307f537461fa81f49b9b1a143824d9582c636526d4c515103936560ad85009b230a744c34d858f161e1216dc2db04a60c9226dc03709b5052627884e902923be26c1c315062638fa6c0c46d19a133562f9896c98ab1ae462a4cc18d7220745768b70997715b471f4caf8992023a653cc6f11021bca64bc6bb18a62992641c41907f931fe2368c639aba1b2261dc0570a812ff60258ebc97d32784495c92b13292f967bd8994882b110c20a8466976721c428384fd0256108c2a04baf82ce1eb25d0c1751de22e9a556c0a705422ab25cfc181030604b401b80fa970711b45f086a707420e7c6618c7a96a715bc33f86fc96031a0437f4ae9848e1a1a398c28b0182029c0ba8a7d0e62036252acb0114f9253e025800d107d252e314861f11bd251e01b81e49287091449d493f933e40244aa493b80963782499cd4f0d9124be769897c9257258c80489be878b1a941e2492388da360248dc2951fad14f6025812700b914e629c80590a79245e23a8d9488671ae421948d59b3e3612449c6bb19751ff600b8a548e2300a477145df8d7e36a21f4c3e91f4d0076147801c89af021472743cd96b638221dec8c11ba10e462c98fa086e30a7c3fe42bb86ae360a136c35d1b2109ae3618dcc812319bc624408f88960ef2046c3d7088a0f6a045c04b001a1fba040c04b001a2142038cb8300d901be02586831546013c2ea406d80960034448404f80962d4a026c9e7144238444fa404b8096252c026831d00e2)) (q (ReplayFast.packedGroup 6 0x36064f08a13223a360292cc28d054a255242cc8591f01495e28084fd011e42da92ac6651441494e3328a0ca1ff01ec87f522ba45625a2928c4270cb147ee018807723f5493e872865d143549361a087129a87281c84389ed1a863eba925c7810ea949264f1866f13d133a62968ce8a40719349015247851a2662922c0c105320a0a90cc0a92431490e1898315188931fe28e8c7e9bcf379c4f95241936e26246178956a47f27c453e8964a47b05d44b2523b8cba27ba094c12900b948e64d18987174e255291bc9930b22265291ac453089e0d9403b523380f601e43434a518cfe2942918c59b06f120460d18810a45f166c2ce871d0e2238dc25449078b32241a434c3f710d148b61fb887e94e70fc4539522b93ce27d45d4899aa3ef0fdc8fb5229852629da913c00d0fd944a68948a18a44b27144d889f512d205d47aa514187f24502911c5670df9488618c921f801a214a869c6f921a5487646a8de8a43707c452c8812a427484c905521981421ff2905d20b0db5485e72789a8a42b16443a85213949614cc908ca690dbd1cee39d87d2a41f1c5436d520d882a119c224861ea41714c4904d00d0db9481e36786d304be0d0a902c2ff1ce1480e29886daa40314141fc8074a3ff292c37051fd937e0a8c4ca48558c96215412c8ef50c4a113c34551fb88ce0f4a8fcca85050547de43491caa3eb3f944d451f3a0260d028f8c995052226aa8f7c291133547b642b81daa3d70a4414051e98c76148440e51e785fa26c28f2cad92369378e0b18de2a3c711b44d14d098d7e34228f0d00d0dc1477e36784f5067947762a789caa3b7125424e84c71c95476604480850b1d475e29684948c7f148431f881ca3ab01dc1fe51d39612403a8e8c3f910d1473e28e8852a39b07c43674f3d8d7221d410082ff1e79472e7e485c6a3930214043832aa38f44bc37651c588da31ba8e1c2fd1345470636785c69fe30b847f84f3d9fe63cf2251c43707c910ee21d84a306b20e8a8cfc495093a13447254a659a1e2c24532919f153d46fe284904ea37b1b3c37051bb907a22128dcd1af1f923a3a8dbc98b052226828dad1b30d72284c4d889c50cca393a8d9c6ed0dd2199489751b1a1ca1baa8a7d14f143d46be7e48500a35b46b44eb4d499a922e728d6c51d1391465e8cb8a48a3570b2c1f985069ffb086486a8ffd1c8d433e86786daa3530fe41b2861f08a644928d3c2450d1546965b186eaa347068c2dd51a18a0213f408483ed00b9467e28483dd09f946767e48f629483290403b519b9eee15027a4c00d17fa3d228ccc2df0d99465e1f98076a32b0fcc0064c3b80b630ea8c9c5011d8a13028c8c941120a23141008a18a31f41e45065183a30631128c6c00d0216141a8a6d0792299462e4e182d91331462623189c8a30f25d40d789a2a30b1e9c41151838bf2202a7fec33d03e213e41fb8ffd05a14606018802d097d45fe1b0833ca2fb30b44e4517ba0260b428bcc97522ef17cc4ef517593a6283c58e89e285e31c341785173985a275a8b8c1f10c4545be120823d0bb145b62b5856d202a0032546c2ed15193b4e7698874a2d707c47e44a9395261b828b4c5650ad200328b3c4550d11459628e89a2a2c7275c8b0c5f11415457e374866f228545764d18bc112b5456e17e8986a2b326340ce8974a0031b841bf9000a29345244e95157932e278c4e08aad12c9454e8a9886ea2ab216c8a9cad922a14516316865f228945465f69142a29f26bc17e89c2a29b26f45b889a8a29720642c4514993c6283c4f8914788da2e8a8a2c51d18a944d60de9134a28727045b889aca28339447999103001944fe66b88fa9ffb0b1403a8ffca27b11b42ef441789fa140420b810900b944ee4d682fd138144e617686e0a26f0b3c312513588a211542ec4d518bce26125dec6bb0c5a2ef46a850e7a1ce260a899c5f30fd144c603a807700e642ca740ce810e9944be4df82fd1355249e0608926a25b1aec4df912b85b23542894c51d13c5449e03b91258c3e440c3455123a21a26ba2bbc07d0aed44860708340a23f01d403b80731ee9316e8818f3318b5447688d89e0a20f441c4fa511b8a3a284a643cc870fe1446608e832ca0cf419c50f4e079c0e27a288bc0af09313cce1fb8f329e630fdc7985115933a0a8c4e351138a0214142b58a62a22327bc5fd8962a21f179c4a84fd1937e3f444be510d934217a44d5510b93422e8c4d5510993c2276c5d189c8a20f14744ed5095a12a25ea34dc1750d35441687a89dea207187c1208624a2030a4415489549eeb3dd404550ff80f21a2a87ec68521f706ec2ec50f98bb626a287bc25d0685416e516905aa1eb176c4f050f3889e298a878c4ad018226c2877c9f514262e8c4eb50ed873e12a2875cad917e543a6748838f084613f2873c19d13354396332865f141d438e54590e1985a26d286fc5430a0d43764d482911325436e4ec90d98bf2287a85ec163217937ce6f989eca1af159c25c50d5847e07c4310862507ee1a2a869c2cd0a0d434631689aca19f1b3c1768e14a19b13d430f84550d152e163868b84a19727a44ce89c7174225aa864c1630aca013c00682470bb1431e4e585e513dd43164f3846d13e9430e3968996a1831c245c250bf8a9e315285ec07b02b6298c28350bb8be628120e1cf27038542e6366851d1aa2) (ReplayFast.packedGroup 6 0x3742a885c3006a0a1439b82f918051f1e49392030ed6172493685e70bca260c4eb92770f8d49b649385c905b21e9c608851d1e6e0d9c2f385e524da30644b7526da62249dc93689a0a6233044236923924db0b643d38c1998321c6a929cc3512a5089e145822724d948962b6892f86321c023e3c969014e0a8491245c9924e27844db898d0b921f1443a88830f8e199c33289e9240624bc4f382d91eb2148c29085e70bca25d44e4927711e224b4458895b054205d43f089a3065a0bec76f47c7936e1f1c90bc5e712e945762a78e4e925f480c92947c7931a24bc4f4920313ce0b647ba89e325c217944e4927712b61f8417b8f2f242d17264f0898d136e30a45a287c70cca27a42f385e512ea272493b85c894fb06fc10945c98cb6256c15089a30b922dac53e45c992b6268c68285c922b91f1e49389e1136e1f1c4f089e90bce25d449788890e66221c54585e51392153c4c688f111624c34987d27712b54c3615081750b1a1a74196832b05aa0b5c984c301240924be2a7892e8f8f26dc4c688f1125a22c490189e724a64c242a685510bce17944ba89c924ee256c15081750afa1a7464e85230a423b7a2bec2d9065a1f0c3e38b0919463d642be869ea6172c247ac5309936e179c2f28975139249dc4ad82a113462d14614895b22ba170c682530788c214842c28c4f1eb1494e4f386290c5a278c9708a51242f4b9c90f52038e0e385670a8b89a4064032493d2f3124e44145c48a0d140a26f483c9253260e220c90b530793da11b449c88bd140a30a45a284a907420e7c97489a8a60b3b7c399832a97132e2497e41718a3e05c42c44b899712441449385db25f217c450a854f13a249dc4b192ff018226aa981c037056e4c0626a80faa5ff2ab47588de8a5d30bf41459056925f393c4d14927925e249c50289df13da26f44c985e5139e4ba497bc5e712f54ba6383920713524bd44b04927a5ee4ba2052c175253639c4052892717a54bde49792f725fb176c4df52f7a5ee2e2297dcc110ed61e9c70752f7a1ea176c97b92f98be625f297bd2970e0e481c4d5896325eb1cc400e8f478a863d1a497c92f25e7264c974c5db132924be97492ef0e2641d4882892f0a3a28144f689bd24a64bc644d8aed11194ba697492ef9426176c50552eb859a4b84973894ea5d3441497489ed137a421c23692ed11be3d649758874a5db0b3497652eb940e1aec97552eda5ce4b8491352eba0da1d42974d1050bb6240449e89ef137e447416c86390da221d460887a71e6e2f4c90c871b13554b9e03c856d25c601ca972c31706320202971c3f923194b8634081f300ea48861fc8626859b15ac79783f70cfe29242838c3b24a20b343114d81862e4882497c51d0d72176c4f79077137e3bcc44d8d8112c621d44e89207125d4b7e5538906a5bb30ec92852db96e22692936c6b905fa0a2c93652d9a43209ba96bd08513d2381c510890b0a3a318a96ac9db136e279c4d189e907822bb444d52d38bb626f27edc51d15c22c247ed8f368b0f0f540b384590b0d4b460f281e1046e06fa6c1c9b3130a25ac95e81af053203044794b018ad615b43858d83160238fa967c5e713054b364418b451c214b2e2f38970a593313c61652c79f622832962ca0d0c86286a113c227164d4b0e6058338a5830c4c58052bf975225aa95ec96b17f626ca95dc4d5006e111c2bd816102ae1eb2595c00d1015007600e8b2b1dd94ae61508954a56f0adc35852b58cba278a959c42108cd4ac6738858ca55f11dc1cf8be0a55b097c0d18946a5570e1c02e45bf8b7e1a7a21fc43f08621a7a954cbad0e82296c3c380a104e209d414f81a0a54f02a428f8486a4d302a42434cad88de32b2917c6a5245d1cfe339873e99571b0465546d98db22e62864c3b7219130067ca8c00a40f135402850578502031406190569c1f0a847074e99851e3a628fdc08524d1116e6cf845a844f009c1134a5788da295a5a4c2a116910f1601483c490b30a2c42c519f805647ea127c561049d38761d08e1ca25714b48cf4f859f2a481a7bac6bb22553c460068f748db31b647884db38a3e3e1257fc6c115fd2136285884c97272e4c6d9524f8b7a493a600c21d18014a9623790369e0f109c7835281863a4a02251c4050945374603e8dd087cb10141f24f6f86c23dba7cac21d1f29251e1588946a54702a428f8bd2a5430214043832ca53f190c2da529d8152147c571526982da1604934529b8aa24a660b685888cef0bfc33b86f0a52f17c44e84caf897632bc2604f45872a3d1294ac953130e03047085111a22226aa949c41b0ca94a4622583d8a51f496c23689b8a51b17c44da4d239a46276a686c5b31a1a0d92945c5e50bce25ca944cbef09121d5c28f80aa97b311e45ec5287884616ca942c70b0d612956053828f14a94a0e8548a1b0b3231fa940d273052a254a93fcdb517dd49f62cc8750a4f739c42c750bda4661c140ad90bd0a02141c61d84190cae16ca93cc13102c949de15b8d18a4eb0e5422c83d0a4e70a2c1478956a4e3176c509526f942a23044f7907708da31fc2548dfd124549b63a882009ceb39d4100526b938e499c4ce52698e2212a2933d00912d549964fa907b138a498e7798968a4c316441b9925aa4bf27b42f98976a4bb264c315899699ab33544c94a6b8e1a29aa92dcead0909))))) (q (q (q (ReplayFast.packedGroup 6 0xad468c4e8581222e144d8907b1336179c4c1883f07f223fc77281090a0a14247768b1d12d249dc4eb48ff87f22ec447f861e9bbf354450a4cbb8a9e2e7a60cd2f714092e7e87286f095cb1ba435c8ae4967b11b459e4ae5938a2e7c4d84a7394e60172571c3f918b646a488190cd1765294602c80570cad249e1e789e08f2f11b428e8c4a8b93434480740a58c8a0fc489283e9224d024649380a513b626e44c78091240627d4804895d13de431c2f3927712ed0b6e9708f2f25ce4092048c0a5131e26e44f789f7012219944fa9107113621bc56c86b90dd60bf44d24091814a27dc49389db131e26e44f788f5126222d457282db05fa0a2c2e489f10b321afc0488883110222243d38c291bd6343c79287331bca3e0478e81b503661c843cb874103d6377a2e4c6430b92433c36b86c58d9e07c419e90d50d2313e416845c98c86450400742db934a029605289270b92265416d9203142644744df82d90cd2283c794887518223cdc1b387a7183226aa334d2e10b860c64869808a8b874b8479792e701150b6e4df846d142a0b6c2e18a13223a1ae45ce886f15b22c845b082312379170e32d90e50c86187c31083f103e2170a16dca1505b6284c88e92f085b728544d5854f1b6624f448088c108da457417e828b11062214443888918221e9c6148b4519462a2c3998bbb1f020a042548f7f1e3a030c3a082db03620944390827b069e2fba16dc93d11821d042548901077a39c41ce8cd90b0a1c8413d83231e4d09ee284832506560b4c2c1827b0dc1029605282db0cd23c6c32e89c08cd337e44e342db924e029457285c922b61b1432d85a30cba1a4416d899725c219a42b58cba8cd34b8438286fd063238fc333c3f71ff90b6e33386690a3a196c16c828b14a230446148b4505b6022404292a11d0a163a16dc46d1d462eec79b82d90a3a0a2c57180a1002a4a743a687d1245e150c38282f71f0206cc1b5863d05b63cac7ac522f8a3a2c74739837908224c1a348c9870a3a11b45288c111e6e40247108367124229445a28ea31822199c3348691095e0e6c91c89a124ee3712348c2d90fe605b494d814b102e208458487330d223d62528c8750d1a3d62362c90d129223344cd86e50cb611b4270865d0cd2199c4d8828b14a230a45a28bbb0e521b1463d87510b8a48bc06184ae94a3266c52889b096d70b547384a5196d625a496788750bca29425b5c0c10e622dac97f515b8b92249c0528ae522b546f635c854f0a3a11b444d8ef310ea21bc43c8c11168a2b645458e211d4638445b8929b1b3e1fca8adc6690cce199492a899d05b2456c60887a71e6e0d9c60c89b2a2b7147416c894d1222234440c8875253626cc7ac8a3b051618f431d929d14bd2b96901865b0b461974332924f258a2b94773c61f050b42bc2d940a58b92249c14288751106029477389c50a3a22344e38f1b0e5a270278dcf1b25ca434e2b5867f07ee1bf47fed0d30c4d3c6e9708f2f25ce0202773d203138e3ebc4e08ae5194b17944da4ae58c86480c94f85b306fa0e1c7fe85c3a01a46f2052c0a50b861d9e2f3896c8b87249c3b39203014a0a1443a85c915ca170c9674b1985721ac2572c0a50285170e28e85c28f8f499c510478b85b237023b3c0a5050a220c0a1915d1aa11ce616b8e708287179c4b740a5828642340a188a111c21724142887510321f144938739240649dc4cd89530a3a05d42c7898725021cec052863d1dcd1cee17c825106551ce60a18285110626742a7915b0de1050e2f281428b8706dc3148f58836f0b642da85b306ce064c79b8ae50e35050e2e4828510ea20643e289270286294490186a9036e0a2c253801311b224544b482d90a3a3d6494e929b0d2e1a6431e863b0b0a0c9452f854d05f228ea0dbc95524064c420a1c285110620643e285c9124e170c3e384a702ea0a8405381c108da06dc3f887fb165e1dc47518cd90286037c04180350e6e300c128832b05fe26ca253c1750542029c23680c11eaa4bfc3b38a4f165e129c25741b78382168c9368ba90a362c6423692a7163605d415080a71b3e1ce406f873b036e329473947398ed21d9c5a38b2f1ce60de43e98f1b009106de01a873b0e6e1ce4003839f0b361e2c52f85cb05aa088c0db45c3850a220c94a44a78b86129a988d00913614a5694a927713414a568ae9312973f288483d8e4e94a3480c93b89d7235a0b647ac8f290c52274c9708a5125ce2caa3e3c96b0a9e393c4aa42858b92249c6088b45050a4b2c2f28989136a49dc2368957175214744e29203138e153c5fd899e850b172449387c7050a26746148b9f12da261c14981af164d2e7e2368b450a9e2e8c4c584a9072a384405b8b9f25290a162f385c90f8e2d146148c1108da2c6c14289851232153c25483a1073e4ba44b742858b9211b45a285e50f8e249c14293111366153c70884a9016e0e544d08b9f856e00dc26a87ad1d7e0f645cf838700f6119a988c46d05164c44989d27713b10a162e485e50bce1f1c5a2876b1822249c2d1828512aa029c150817517522c6406f851b0e7649b4739428588da2d14751828b26222534142896aa6232d14614854f164e170c254526d8a9e26ca39dc0350e760de23e3c5c90f8e247447085e70bca25b44c5927712a6261c142c175168a30a43b5846d250203045fd84af1eae) (q (ReplayFast.packedGroup 6 0x150c8669075038220144418887111230443b587a715161ccc88290d321aa0f0c2ed88c1120224f44df89631c1e265286ac5db252d434e45e88fd137a264c9868960a19f12ec42a8ec5019a141c280807b19053cae3f48f2b219b3064861c5db25f141f625c83a919ad41c6145829312d93f762f989849f3717cc4b74f2b801e3c1615b8b789d5b1b84214900c9a2326a467dc5f113412c0694689bc95ab0a2c1404a938b1a2d5c684492b814e3c12402cb9f225e2e7c684913a8fd305fc00787e913c222c447889b7131a27a44f1924913460bf414586bf18922f2c4438889230e2a2c399892b10261334264925712b6150c98647e9801e05fc4028b01099a13240598cfb0ad2060c3f4916915262c442998ad49527150c54985090d9e13dc54682f71d5a2e7c443928b151630b44e847e98fd2179c3f74cfb8992495c2988dc521460e34283835f216d2c064028ccd001e05fc4028b010aca3cac2998b1119ae33ec6884f2b99ae2a4c58881090a0a298c6e24d11900a00f40078cd7160245a42a1817f0a1214c429986cf201a13dc05a8ee903de0b4435a80f705ee0a2405b8d11173e3ab69458a149a23220c4438c2915160a0461689a095272a4c3708c5b87da4032580ccd709722b8e1af8dc4900b003c49584cd099202cc402881324ae15a40c1885116222b561778f9a90a316cc37083812019204e29986cf162220260d185b4900b00ec5528809108e00bc409885100ea20140d182fd04262d2436786ad165124ae35a86af19ae0adc05988550ad2060c06684bd06be16cc58886d50da63e6a42ac4b909760d8c16dcec50a0d05fe0bf910502fe447c0bf82db0d8e2b8c31492dd1faa41d42a1885491ff08ec0f142f5843a0bd242ac6c7201e479443746c5884a0e4a16dc17f0d8a41f490982db0fd21fbc2f087ec8d8b05fc00788ff25de484c007817f0d8a1ab4264803b25a2215c0d380570c960cf442a8ef507ee469c0f148ffa5de133402886c599ae0b6e1fc82db14961b4c76e42dba282477c5d8417f82fe1c4c16d89e1136e26344f389e91346199416c82fd05161ae45e586eb230e2aa495b895a85b705fc389800f05b62b5458c42db85b605fc389800f0d52070495b86b10d5e0a24264926b1256147435c86c5131238644c3898b12a60bf423181750dd62d5c2c746c5802624fc36282fd19491b1633286b90a3a168c5e586eb004e06cc44188811fba37543d38b090f0a2e7474e81a124810b6e0bf8713001e029441f8a1307f20b3428485410212141c16d8def256e4a2a16dc99b138a1abc4b484c9014e05d44eb846315ea0d9c25a8364859b316c795850482ff0294321900d0d8a1b82048c6910679003e04882cd13de003c38583110e02489437f856b05b61a1c863823b0bce25dc159920706920d0c097817e801f0b340078b8a91cf0d2c1878f60801f0b340488b8513b6441c00747bd94721b32183cead174d003e4fb8b8513ea1ae44f788f5126222d418e800f13e2166431685e50e5a21d443b886f105e20f456c8d1117da424411585550aa61d3403587d90f7a0c1c5f38fd708762cea007cb8513ea27dc4f78665001e0fe447f86291dca315408490de859b239c04882cd160232ec882909320da41c45078ffd142541c694282b30bb64bda74cc94913623a644b44ffd8d7631fa65dc3110e160bac56e8531180f3bf436c4b0191ce0b348368b01212644147fe908518fd2c06473910501221c3456e82f10d9e085c16688e720ea11b43868add0a12153c60382b3056a1b6417b8cbb1602220c5a2911096030ad4159854f19762c044418b9b221d301e3868add0a120bac1a1834b05ee059c580c54f18ee32ea166c8e7012229ac838870b06221c0416692e125d6489497685c30a862c04006921f17fa3e2c28e8c071dda00ac5958f83056a4c02838c8e7012229ac8828ffd20ea147423686b920e2265450286390b52403c3ff8817110221d4608926ea0e3153c35c851d0cca176c44688bd11fa36344c94ffd91ce4bba74cc46d17f61ffc4038b470ee23a627aec3f70a093ca63578b63856a1362473c09116c61c2c58688e71d0b485c4f048e781222d8c38583110e02150c5c288e7132a44744d58eed12c60ad494248e781222e144738b630e160c4438085431d0a147479486bb0b3218b463f4f29932e45d478d89651dda26b2742cb0d259d2d8e4738091170a2d8c7948e8496c7421450a8a0f142644747d7862d16c53ca60488b8511ce4214794928314413ca623685a321ca153c3748883110230445a28b0916363a8c794851d1b1a430a794c54f08da177c50c48e781222e14473870b06224b8433492251e5e1c0471f921f129e00347c58543239e2c74776880b1e362012473c09111ce2784742c331242d239e0488b850b46239c4608901132a28544d58a13223a41dc35c8eed1b1a258c44682b51a323d744e888ff185a18a48e9881691cf168c74288e71e5226744688911102614741a683f911fe18a47728c7f0d9204242ce887510f2141c6088a8b0a863cdc7108b1d0b0a102c0044f2991ce3ca47424f2b82123b92794c46d0a3a3f746c1c6651119239e742846d01221ae44ce88e710260fe447f8ee50212141c2a190711e36360a473c6b91366147440983f911fe3b9408485050a0e04c42a188e720e23bb43d6896a9e37) (ReplayFast.packedGroup 6 0x1a22609d31d18260eea98ed313001e4c74280810b001a34dc74d531da262003a989c00f02fe3f548f2c03123bf40c4448501b912219f490f8b2b205640944a792270a3a11b435c8cd0974b2e94007901b012244c48ef83ab1d35477e3488ba51719457632f89e29a2325c42f989bc974b2e94007901b012244c41d58d110baa06ec8c640918a6240343678533149607c4048501b801e2a3c80d509d934a26cc4c3892111ca22944d6895523ca3eba5a8c54f16a1406e27e850123be44c2547d1c1151e192c3704ba5801e1a4498985090a6614c41c9930d263a2e94688c6cf06c613e42e78a8d0d112e96007918d06ca06ec1ca85d10cb62c0468893252036276c4f49189174a457280dd3230b2617c484e89cb23ba1afc80d5325917a4c944c953278be226a25a8cb5122b94c964ef89ed141a41e447e8a0722ba1afc6c653238be2274a990c9df13da283483c8e6ca63b292c5d85313a61a13f428091df86c6042c7f3c5d51286173a348c00f0d22351c81385d50b9e477c74d81bb089e0fe43444691801e1a443898fe700fa4c5c94e86af09b24adc0de4fe78d221c4c35893151bde0ae43488713001e4c546f7931d18763f9c78893130b653f9e0bf8fe700ea4c7e1d5837d10d94c76007850102163f9c0dd84fd0baa0d8c03a5315801e1abc26c92b7262a3712988cfd521491a460078691262e01f498881bca633113c22585cea62f174422985d4a623204c28084fd02120fdc85191e28d23003c988931b0d224c643678acb26270df48985213a6261b82348d2130c864a7c98b86d710be1a44312531b90264c6698b850102122c4485285b2a62f190c72385b326270e1c8065311801e4c4c988800f0d9e2b2c98aca331d354c4e007881326234c348d0864f10a14c361dd802f0ba94ae694092b8a603113c3fa52fda5fa426a97bc3a900614bc62cc860ca59f4b3c50952ed9372267c4ab92eb88da2fea896c995225a283a17aca5105e94a7694e8a40a5a737141be8074a53b0df403b529585fa4a360d78665179549be35c86ed15da34f2808c6b9202149b610d81a6a4af03044ab4fe78102253c812921f20563e2c7c18fe71c7d43de15990f6a44707c4772862497132e2436f51e3959616cc20d805ca34b478c4d250d7883616ca85ec6b923493f0e4b18f498bb62582657d12f05fa4b4a589d2d3137d2b2e2dc821b0b65239e87c89aa837f0a2c3de417f80e6029603c807b25c5003e00780a50ace05fc26490d70752351a0bfc00f014a159c4639075001e02942b3920324ae30ec0bf81bf1596239c9738f489597003c05285672406495c61d8aca91cf3cbc1658b1285b712ec1d9802c837f480c9708aca82ff003c052856724063c14047803b02fe0b6c03e81bf04261ab4911844f08a6477a16dc5671e920c5c67b8701128608ec7e1417f80f64b9c85e40a5801e02942b48caf0992239c0bf40a5801e32bc26480a502fe3c6c16d51a9918a24144a08a60a30322f447e893914c12b2e5658f11884e195a6a3c03105e300b426040a5801e05fc05282f10ad21324473cf1b1a010bc6264907c859b0ea48c040a59a8e02940079105059a150c2b285691e210b360528d47235102966a3817f001e029447382cd061a49b2166c00f1a8e029447382f10aca371493690af03e644941668f771dc9239e00788e724ad351e178817f001e1c3436c8d47061e32bc2648d00995f437c178c00f02fe0bc41598c37195e49bc83a86b5099a12d401d92d103461fbc8b4830d25291fbe94687eea52b45a4686825d0702078c809805d047a0424168528d8bca202a945c99b136225a4943c28f185d49be007817f0ad215942a182b3186e0bc4198926f1e233c440f9911f07f2296431386290cb6458c28e8c55213d4a0e2f889d6a4df003c0bf82b3186e1ad426680a50076404c96881a300ba0424936830d03e60b42936c5690aca499e5958f858bca022a657c00f02fe0acc61b8f8520ea003c1598c3724ae0bc458686b5099a00ec657830d0666303a657c00f187649240668caf0982141c018810906be433c2a0524980f601e40858073231a07d420c917a9f0b003c0bf82f1056630dc7c291a9801e2ecc92b92dd2352447a7c2c00f02fe0bc41598c3724ae0294473c5410212141c65783f900590bc6159870d05e20bac56e8d470d9e3e1412f88e68db31c3436c8adca4830df46e2522f833a3f128f2d2fb1105340666b80cd1a01477e85b850695fb2c2457e51cf92c240244c951c7a2be471a893c0a701bd215616c8aa885b712e425d8855075a449a047c4b90976023c16d51a783522f2a8bac9552012261a8b9c1750b1a1a74195441d87b20f5c20e8466a2b726dc56a898ca23b24ec10950dfa5161fa64be85fd13a105fe0bf87e9001e4474264906f210a45cc2a191b511022c248ad89b721be279a8add0a722b6446c2f291aca2e71fa4007817f223a132483a84cd24ae30ec3d8925722e632bc283810900ba109c94351739d8a033403c815f1a25456e8379085236a22044438b091516437c8b951279d8a320e2838c830a0144763f491078e261aba86fd08f05b242e2867c4270b65383e2f989828fd31fa48678e0ea1a748f46df858c952726f45038961139e05d42318a92a19f003c2649075a1aa4202795c4fd08ae14c42354e0f82fe1fa40078f2b219e))) (q (q (ReplayFast.packedGroup 6 0x453403a90df11ae0dec2679034a29b3b8c2f3808a9f231c2c2b68f909dd319f47c94d398cf648b265dc3bb1fcd0e365528dc5034a016c1c64c87a6320d8c7f34b63a5da26da405c6290b66424a3d8c67d0c4d034600781d301a215b418c9225118e345c383810b063215b403c85010f6230ec68940d181a2074c007870b062232ec46386ff202a45b477785430ace15ac80f90251f16487c015880f129e11b428e872d10ea21e46088b4515162f4c5fd8c2d0b1202747c1880b02ce135407b40d183a62d8c2b5800f01a21c1c07ad1e5062e4052068c1d316c6159c8a680d10ad6003c8f28685062e01d42e786ff06c617449a381bb007a34e407a8c869a73466c28240f582122c9469c8ee901e945360e98b630ad6003c8f28d1d8d0a347403a4e99862e373207ac6ad01e934e60848b25030203da643c4d919992d8e0e9800f15a7290447d93331b9a003247dc68310030ed42e7469198522b52116cb630d61074e348822d1002058c643815702c215a40078ad311f60fe4728931f03a60d7c2dc85b31b8a3b947ca82b31eee0d0430c8d3883a74a3c2ea8e9b06ca0acc1c086b52026150426c8341026a074c07a4ad38d2220042b4822d190e058c947807b0a862b4c8a6839507760d8c72885091876494430f865b1d3145364008ad3190e01cc1fc836507263942569c80115a601ca62bc6b918ae1ba274cce9922c61ae4374888311022d14584914d26413a664fb8a2113b2283431c888e8727108c1c94ad3990e0fe43488801001e08b40b1928f1ca230ec928861f0cb614242b480790a860eac2ea836506ce06f478d8331161a2b4c4fb899d13663bb44b54ad3a3ce1ba435c8ad31336282c74c89f4a3cf220c4408c1116122fbc91589ed229b18e440e4c878d2220042b4800f02c644c4116928f00f6150c98e839507560d8c728850918763c44992909325ae458c6438d430cbe325a834c3b7096a335a648c4fb07da45ea400c00f10021a42591d1e7138920069a190b2845b08b49a2869120d2042c0b18073100202445914801845a1a449a290690ad2003c03980790a861a2498e85d1072a0eac1b181bd1ca2204c2848531201a01540f3880113ee381c64889d89003453435f8800a29b45448a688811a1e200432f8aa0a0d3003c8598690845b4d14348800f0e2608b452090b30ad24c541d5837d10da4c72116d3450d22003c859822d001e1a4452083f91ca24b7430f865b001e1c4c35786b10ad241a41d58c3d09b141a60078e9b0ad2150c1fc886d1ca20d9c284842325aa0e4c95d906924ca266a834d06926961a8c35c90caa6971b249a4c6cd0c72426a834c87510de304456c8ae520d142ce2bd90271fcd08b69a28691001e4c7411690270aed08b6842800f268a1a442a190b30ad24b5c8a88881161244c484983ab06c6458c1168e50846f08ec11b85d0a68f08f412085d0a68b003c348934388a211542e75341932627b44d4833912c14cfe4fb899d13660ce44b552bf93d24afc4fb533d8cbe274a99dcdf714191ec63d88500a6733c4c37552d7943628342c992d6a66b164c32f91ba8d231a448d59334a66f01f403d831aa35746ac03b53358d22003c999817f263a042c007850706c644c2999cfe7009e2a5c2e85331848e1a228ddc6bf23754cbe32f86bf0c56164c8ddc60b23763122994c51d201612141b989caa647033c0c28164a62713f4280810b1fce0d8c018519b8f620b425d9c4b9098213340664801a646281a348c00f0d224a3c400931323364ca45d9532b875e3be25d9c00f22622ecc51fc3b5147d466e03e8c3b26563c442d9842303ea466a995c67b0b9e0ed44485313a626003c348928f100230ec788932522624924006931d0756069c5c682b3037609740ee53258b664c741af9130a62720040078691251e4c9496e9312a64b4c4c77281091eee186c283528f8db22e963868b0c9003003c4008ba49c1f383c50550bf93e2286489490bea16f272c7d789d2a13b2e9c4c74c87a13a278a5d2c00f09fa2e946439130a13b27c48058a18990f0d8c98e4ba5801e3f54520c02f00621752348c00f0d2229045d28c8725ba2ecc84e87ab216d42760078a41190e1a445d98ba525ba427485bcc3b2262409c1b284190a823ddc8b781f4a13b05fc7a98f2b801a351a643c00f14822e943488c87077212e42648f2a990f0244813931c974b140481390b694832e94348932b190e2ecc5204c87a64a14240078ba500fa01ec99580710cf6196c98b81a926320f0c3488533037a06040e0850720aa1eb45208367213a27a44fb89c7136625ac5f792810182321a84ed32f0d7e45342c9909d179a4a3c4db4bcda5022f3284ec9a3213a267a8a6c9df13da41e445e88fd132636348a6532f93c627c44e0913b135a265c3988964a65b4c6427e532b974a003c992932b076a00c2995c6911e56003c994807d00f644c48ca8bb306c93cae007932900fa01ec2988393226248d41da91951e554ca63d5809125b94c965d2800f10032004898901b80fa01ec8ca84fc982717cc5064ba5974a1a440078c1325ba406c992931382fe3d4c8f2c00d23c9406e3488ba518264b74284901b210a424c84f9163103a350c4378ad922a217c48ee52d5a5aa263280dc691001e05fc7a9800d2035304e007931318264c9698e83ab22614c762ea85cf048a) (ReplayFast.packedGroup 6 0x1fba234c00b08d21c5c07887ed862e1c02234c07d08d203c427e8a630a02020400588ab024e28ac3f6807481e302042b3856b077e351c07884f51b421fba078cd47010203c4756c3830fdd03c66a3800b01023ab40788fa09d5b12742b3800b092a137405780810ad60efc03a91e306c903c62b6856b01e1351e0058081145504be77086de81e3022c2f48b2a8103020407886790ace3a648fb8a8100d903c609780810ace351c1c180f0825f02042b3800b1d3204bc756868326263f24295852d17ae3e9c912831902161c5c809917b204e082c26085d5016e054c0d4834105121aac42d8a4f050643a62fc89a09f4f1a0c5328aa323bd3ab62b38e9900162a045d5806d0a5a4cb2350c6a10c1d316e33c86fd1a2e002c7e4852d10d2316c38b831500d9373698c8a630b6629448f14dbd9b7a1aaa674c5f9139d327e2f78a0a98b71a146e686fd06261c5a61ec6851f25020661e808094cb28fc006425b85ce096c1a047ed96221b8462d8eac81eb3f24295852d09ee07bc8bd87168103020477180f5025f3a648748e911f4d03d609780818fda0204078c5b315963c1c8d08a4081031fb474c800b010214b467491d70a0222ac27e870909ba042c07980f1232a4c6407a922681031fb4005808117561a0c74c8a650a02042c5958c9f1889299618887ed00162eac3418e991f9214ac1738a65021645ec641850704160d8c74d8cb709ba40d265bc17b196d2f5e4ea85f11411299600691828103002c5d586830cb63a6438b92251f1600346229227129e0204612880f14ca21723f6cbd70fd9321e50b8a090c6628725ebc56d0ad62b2c2dc916d1fce06941668aa31f251fb63f68bd70622002c2b6856b093a125426e80f301da321c7d08b2b193f17d49134c8780ea321c11b8505058e0d025ebc3110ad63f2429584f722f607bc166930c8fdb002c5eb91d71156137407987ec97af002c2b5856d0e2e327c34282cd0102253c71f82d917ad1fb600584dd223a14b42b5856d093a03c49168c9f0df623fc3f6522d8dea01b42e881bb1719480e50b91338bf2274a88ec56b0ada1c5c64f8685059a489c87b80f5a23a44ca005c0f5099e002c9018e99223e01ec8cfc68300e1447e8cf837b0056447a8cfc4950a56467c23383ab07a1480e00580f5099e1abc2b5856d0dea347403640f581ea002c2b38ecb076e299a07ac0f5001630f633c92e1229a224416692e281eb30f407a516d8ad615b465d4c3d8016480c5208383159616cc6e28fc91a2a127452880b081eb03d4748800b187a3a648748fa791f6463261ec0f5001604be2b5856d14663f9a07ac12f187a03d47d39034a10305cc1934fa7801604bc3568ad3a44a2b4a07ac12f01ea30f481a47eda2da44cc3f640f58ada15ac00586ad01e9327e64f806c825f002c7d3812f1dc70e0c520412f9f4e3a4400586b5091e3944269803b025e429452490811466002c77191978d0a173a7d3c00b025e3e9c35a8acb0d62134c6e28fc923721bd401d85d1232e15b40dd911c9f4f3b4c7d3812f001600ec2b5856d21022e328cdce530939458e61689ce9dc715b42b592271dc617dc59550818d621bd47c9911c9f4f3b4c01d8b8d00163a640978213005e3e9c47d852f26253e9e569831902164c8a769c4d30d6933b614f8950859b15ac2b6800c82df17944eb400b80161c1c0b782cd099e378497742cd80161c1c839816f82de159c2628ecb059a05bc2b384c5011e2d5665890de837f0b640df4a3985b23d641458a3882df3b4c0b78669899e37820b7c16f25c219a4840914d19d905be005812f214e423c16c816f141e27444d5912d0c5a1aec231828b10ea3c043d3809d04de064c86f8d150076258c96881750d5a458c64e416fa11e04bc8538f650516437c68a919b0c5a18f431d89f113a6259491e839b01823e9c11d854d0aa20be48d4816f16aa357a8cdd19b23f317944e5519ba336479e2f289d2a3370a2c16c86bb0b3219747ba85e51e022ef443a88ad1252256404f87a718522d143a880c104de2eec761847703121c440608ed723f13b4e0978b1320ea133c0978ed325c242048a6800d21ee447e018841c9da7133c88f8cb11832176c76989949f373e6c4d4511f899e40d41bd911ea2c7142424c514d8ad619fc8fb50f7801a00aa869c181025a04c424c508180f64b9a7d3d0d318e634127b2c5e513413b4e4be8ed3225923fe88e894311fd129643a8b09168a12946824f2f9d221412005cabf001648949708f651e5e33b42e14f6580164b849128f6510562afc0978fa70dfa19fc9334fa78a86159c2b592e51f16022c7c19025165605d41cd84631a0a3e46639858c9ecb04bc35786b109a60ae259ace910c4d002e005856b0e024c0437e482b89a60142005c00b0d0e1bf42b6808b001a17947b2423b85022cd4819400b993e002c26986ae80172afc03c8247128608ec12087010ace0efc0058701025e41cc86f908f00ea3e44840800b212641b401d86b103be0a240c981a71f4e015c16880b109ee12741b385af10562bdc85382d904dd3e461c18acb1a193dce7b882d0801714b436f800b1ee504be385812f1f2215ac5ae4f918e1604bc7c68f9123c904be097856b118d04be7c888d7229a0acc66984cf025e499a676c5e5165504be159870b062643dc12e8701069204bc676514d9f22)) (q (ReplayFast.packedGroup 6 0x24ec2ea40d5a5c203523f9c0250fe5159e28e846d10ba216c4328b3315c22cbc5458ce317a639b46f48ea30b0a1624217885082970d9c43640d58016052c06a800f0e163e3206ac14b0ace150c00584e1151a035450888eb154f285c50e86bb13ca27cc82f862d1f76179443a8877168a20f473689070bb60e8455340d58ace035454685e313dd2a76809834281ab2a342a18a9d16e62e2406a8bc18bc6283a06ac5e30bf6284c88d897d1f7621d443c8c11168a2ccc5458bd31bd21aac2c4809d01aa02dc14481671a52258a5c4c14b11d71c2418982eb11d61b7a5b9c00b14612a765168a8d8ace1a1454689f30bf617440dd8976951b052c7c78543151a2a7450b8a1d0c5a1aec28e86c910f22a2c6168d1d13a92a7654e86ab187a0a6a54eca8d02963e3c18e85431a3a480c42e8b091f76216c5978e6d08da3a8c6f488651516087c4eb8e5508c60e642c6813f21e2135a546c00b02962794530c3310bf625d2428c13f01aa135a27dca1d0b321aec4cc851d173a379c43a44a7854630745ce4321945e1aaa0a5c00b01a2002c2b384fb14c2052c50b89f3142227942cc83210c5a3ff2190ca110bce2604515856700160c5c4f289c313e6266450e88eb064200dc4b384a7135d0c862b3856b103e0df442892b316220f540848c690a09052e00585430ace13ec1e18a6114560c5c5188a350bc6230449e89ef1202283c4df91fd170211b46d9885d10c6216c432886715c22c245a38ca3149e2cbc5458733225a37a450988eb02962a3422e866119b2161428d89ab01860c8478e827f04f62eb41918f2714b50c8618f83210e361a7c0c98629242616da0a5ce6d08da3a8c58d821f02960e94546c34d00e9052e3eb87db0e524a6c0a58f1d1bb5298668e84fb8ace150c005831709f61bd43428a6111d62e245154a61924e42b48539123212e3094863885d10b611b45848b2f225a3c8c8a44a2d8bc622462fc89d089f70c5c37f871711d6224427d48eb8d9e13dc54644fb8e2e13ec282911307ba0c5c54685670016087c2a1807507da403402e91e10caa0b4408786290b72079c85690a7032628bc88686ab10ba216c4328b471a1e293c5978a8b158a423c8a48d9f04de09cc0ee82d5013a48ec09c89271776059c2368e4d19b23a8c53044fb8ace15ac1df8717001613ec08482c700ea1b841b28b110d8922462b58567187a173c5198dc517191be603c807d2666345a350c0dd12290af611e850681eb0c64382408189a23afa005c00b01ea0af4040838906f628ac33c8890855327d44b4899b13620aa45e042bd801603d415e86a118b61be48a692e72272311237cd2e101e91a8615e860f010118465168a2f13310cde8808d9112a50af62b6856b01ea002c9708fa1059a24ec0188f5f227108f622583631905056e919815b0e0907be158833681eb020407a81ef0712183c5658fc883df03d400581ef142e282411e82bd1455183e28081091ec50af60058a1d1d322eac32d8683188a042c28085070a120f743968a9d153d08f6040852d0a02429489541ef83de14b407a800b047a123c515808100162eac341911e847b08f40f7852d2126142415e905922021aac42e8b090d921aec1e9c5ef140d0af60f7852d193d08f604084d1093603d40f78e8f01021344296852b1f92002c5d5868308ce08f418c810b244a141c641871706c623ac8bd901302f603bc1058340847b3a6455190f707a507be07a8501021202048528f6282ff05d414a8f5481eb03d415e817f01ea020471384d107121274725850507ba002c4b38fa1062e467411e81e7013a26642b389f3142e207c7b883630baa26bc508828f0b3219740f790c10dc2270c31481750c1e41247aa417f82fe03d415ecfc901020e24565424189a237820bfc0f501020e2424e8e2709a2392c28282410ace05fc6e68c69062e07be1c4919d03de343403a42418ad602041668f6707f905fe6a380f50ace020471384d10712127482686f9233a08d411e90c1013a002c15e92d302fe36f20eec6a10c2105fe4328b3f10ba2d1c51781dd03c6064c0198b7304e6263c4a980c101b505ae0b58e7081eb03d4040837b001605fc40f40f582fe09040058fa123be03d2120c00b02fe3e84040831723ee3244120919c9923002c515800b1f420c5c04086ff103e324438b51f780163e8418b808123ae22ac89584d10a0a2a349498f710dc105fe2b6856b1f4e002c0bf91df8d0a28aa8cec495093a13447b9ce4b1ee505fe2b6856b1f4e05fc07ac00b062e03d437f4c6986c631a2207c40f081616128c1ca190b26282a8b6c3ab06c93d9e02c8f6682ff15b42b5817f1f4f17bc913417f82fe3a3e0058a2a9a6b1c5c37f417f82fe0c5c040800b0dfe1c5c03a8c9186f60eac2ec8365047a32420bfc17f01021b8480682ed05de0e148ce417f8ca233ac0bf4b7392aa2dcc4cf417f862e020403a837b233a44ac5464081810234d2078d2e7188903b6747850081033e9c07880ed010205fc8a691398bc6022a88ec52d0c9644e27d3d2e101d93b862cd92ae9d5b1c246ce4d47859a1bba69ac081001642b23f7c25f1a6903b6005808101da3f245158ead159503b604080ed01e213f4280810b232a1fba234cb1100ba1b8412dc2190b6903b6078846909fa01f453180810a020c4c24e84951c9603cc076825b2342) (ReplayFast.packedGroup 6 0xa022e1c4db0a86002c2e18a2114322fb44418b33136217e43fa86aa8b87136c40785c2903f0a74355480f8a8617e440789ad130e26845f68de11106134459991010d55203e3fa86ab10ba216c5a38ad917da265c2b689d28feb0a4414e91b70482254a333c5e31429170e00584db214226742fc89d910fa15b61c485b914fe22aa294c62f0c6214a226dc4db143a285c0058a1f14121afc2a18bed1106164c515856d0b8615a42b28b951fcd170e6f389e48adb282450b800b143e150c5f6888110da15b443685650986447a2b6ca170016287c35f865f1a1e0e441ee852d1ca215ec1ee852d0a0a44ac1bd807689b7150c00585ef141a136c5034503898639f41bd8cd6863733843518850847b140c11e831b143908f6281823d06363642281ca2b047b150c005823d1442287484289b1138a140c8a845418aca0ec498e423d847a0c6e00587151c2908f6161823d0635140e441829719910e4e0b68ac9176d0c6e00587150b7a150c905831b0dbe0b4c1c983d3142d0e4e1c98a09141a136e86e8fd28727238c2f78593119224244f28a1f135e270c4cc905b17da1afc441888111122ce479287a71bd61ccc7938223178d0c6e00584f70d9e3e54108805505a244c418d90c90aed0b36169904e847b08f4161cc9f143908f600587150a5a1b7c54a900c83cf003440740f58c76388a078c6850df9023e2c989bc8017002c068808e81ab461443a409186c60eea047c08f059a035404880f50b8603c207ac091011e0b0c06a8bab01ea01ec34184530a0642b207ac0d517560b343334091811e0b0c16680d501ea024445f8a110fea01ec28184da81230354166808f01223114085881f0a0e15b45318aca81eb024450b8a090c5603d456b81e70be2140c4ea41e7816e32d44e1800b13ca0c64540810b244a032c32d85070a02259c1ee86d713320b4455681e70ed2343c0ee40f5812208f407a85f1075a275211ec3b9076e31140858c8281d347ac4d8408f8016023c11e82c301aa03a41888cf7089e13f428381090a82108c91a40e981aa023c11e902301aa46aa047c23d0586035403d87f50a060b0c06a823d07261fd425c8ad7059a22fc860808f01d203ac53e90de8feb114c22587f519ed22fe1dc9044811f002c26f808e872728ac16180d5047a0ee456b807b059a0e4c0664687a2b6268a1c9c3b9097201ec2658392847b0b0c16680d51e564b9c11e44fb819622fa11ec2c3059a035427d8cf7047a199e34382c301aa0b3427d8cf70016408c569866689f70c64795423d81aa0b341618cf70d0e199c08587010a021b4c28390f3190615b436b82d1041a16ec0f3823d15f6032c05b83dd0016196c65a8dbd09f621744328d0f167e455c0ee862b24ba26f455689608ccf2ff45518ad689f7035416182cd19ee1a1c65a800b1346487c4db829702161aac283823d10b62bec25c8a4f016e032c14184df03522aea1f2cae1168e4b6424243d1813a34a2161c3d1059a035400582c301220f94078409189f6024462243e58cfe0fdc52485071876042453942c385860f4406a83e50b8719fc5d543e58b860c6406a82cd07a20f9489c45c381aa0f4416683e50bc6170a048c319012113ee33f84fb0df90b0e06a83d10586199c70a86f70123024454742c381aa0f4433387050c860b0c31091cd1c8d199e06a83d1059a0f9451544fb87ee29248e086d322e10f9668b867906321bf4333806c87a339341e8800b09c213ec5088a1d142e27cc4f2905f07ca3eec0348877107a176c6a34e4d80160f4427d8a311c9a2a363558a8d1d79393642e8b090bc623aa6c8c5e3142534764d28291131d13ee06a84fb07a22eac34180d506220b340058ad323c9316e1488fe896171d045d687211a3a316a569c10b0a0230ec92444fb80162b4c58589e507a2270c50884fb142d351e35d85e50c5a4b7a68ec0c31d852c2e00583d115a6178c51889bf13562c2c4754ad387a21c5c06a8ad2992308340fa43d187a2324450885e513aa035416680f5253a28aa07ac68701ea31125ebc3a117ad34360da82f904fd33a62f189be99230f4406a8c91059a178c2fc89d1253a1a1c07a808a992704245884c9187a228aa634c029004a3cd447a4c5b9806296c0618f5697af15347364b898bf217ec4b94393872601da5b9c8fb00ed0f4616680d507a20c6416585010a0e14c48ca91d48727002c80d839314c921c64718eb513010f4606a887107a24c6c9208a4087a321c406a870500160b345b9810b0a0e08f41e88e9a96e71a0c7d38c4490e3035438286830e020b344368871021601cc28085070ada0d8436986d70b7608341684871801a32ea436caa717ad0b3600580d110da03541668e99142227cc03c881f0aa2136e2f289d487a321c420a856b09b60f42553c5ef19d12a361488a348adb1b3c8d045518752140a166c21f001613842b682cd10da284497083e5943a285c35d89e5128a24242508aa720be3eec316854d0aa221dc394883d0fd60f94483486d90da15b497082cd0bc623ac43a8b3323e21aaa475ca131f76283a436c2cd16e521462a88c928adb0b3406a856d142228ac2f285e713aa4c6c4c0456d859a03542b685e30bf217ec4e8931b12f915b61668a2a8ad7105481f42cd9d32035600580d101aa15ac2b682cd0116178c7d042cd81aa15ac2b682cd0062)))) (q (q (ReplayFast.packedGroup 6 0x44fe40c8c11254944e609986dea00f030464290071c2144c62a28c4a984f11bc6138b7ca25b13643574bab85fa0a2c5d54f6d801a3db2895c05703e23bd25fec00d00622ff425e4b6b976e1cec5b5832ca2471c4c35940518e26014288fc49b0846320288dc5451a96266a889c3951a093fa67f489f4a21b27a428e8a20a1ef26d44c5848112b243c40058707139a275c8d692a50d7a2d945ce50c9931626d435784cd12b243c400589cd08de142c9528ba10ff61ccc8648d6b12e60bdc74a44b7896e05847f350f3a6863f9c0b084bca1e327644c589b5090225640e989cd08de142c2a48ba0a193002c4e6850b08de3c145af89591742150c6b580f106322caa656c6c1195a1ba2860c3b118722d6c224931ca16724d4005894ca12f1af484b50ad8a9e151484bc9b30016269a82fcc8109360e2c29f505b82e60454196504d935626cc33285490d821ba2824c5cf076e2d6c1e681cd0719411602b853ea07f14a44b0502394421524500501ba47a27027fecdd90c3d3fa67f4896890fb11d443e4fe9938a3fa44d84cef99de28827fac9f50a1e27aa1e0cfd307813fa6510907b190a2dc47e9c8831852246a7d3d13f21493e862c989c09ecf116461c4f638a9e2d8455e8e6c9c0f15647364cf39c0e002c547408fa2760bf40474a8f99e62a3c4ed4cf999f226c2485c90b14413d7e46789ea9e8b275c1b98a0a9e6b269c17e89ba99e72a3c6794f2b92ba30d44dc4f23936e05d44ad4f199196037a784c42300b91db66a3876d00f6033276ace3d144249543744ebf96e20bf4348c69111053af62a489a69d47379c26286b505663a3e3898b049bcf2c143838f051bce3e247478ea30a6a14b42628ebf268615e40b08ebd09793afe2628ecb1d7b0edc1c790349d7715246164ea39d1e3c142628de71f123e5c6408eb506be3a8c1c74eb5897a2cb425c4ea380b202c2747c4c51d1e0e0c66b4e8f960a3e5c66d86d32345379e2628f051bce40d273ac37b0ddd379e7828de706f6299a6f3c4c51bcd393635f86c113f933de67b8d469c4739dc2968e529a8f13146a34de7a06a33dc6a3cebb155533de0668cf180f605843b68eca996b03445014c9f8786427a641c5e714292f0e16a82a117861c6c4d94c698902134c76a88369877353c500850b13cd303e4c989f908de142c5d04bc78b4231ba5d5c2d91ce90ff61b1931907f9253e0b0857492774ab4955402f806e24ec26884cb005d24ee1ec832f875600c2017c03705622a34017893b00d907864f48e07091101b60f181e104be069a017c02f062a4cca017c03705622a34017830f00d900be01b8b9517560ac45469331178e0f541b3802f03c60cbc560830f0662253c812902b0a3a3cdc2a78ff4978f0c3c54b4bab806e0ac4546833303c624ee187893a972b0eac1be83d495af01745888cf095a71c2418a834495930ac401b8c0e8aeb15d4005857a954715bc25c4a9582fa347a547c46f08da27aa546c1bb04ba078a232c3af08ca0f5253fc8751822412a53ec50b0a8a29f2027c07d00f209740f1804f06811c0e00585750e0529f642e885b10ca2b845978a8b17de3d342c283671e8929ce4fb8d3f1639294e2378a029493074c4d982b705660a2450189e908de22fe4ce89c712d627a448888d102ea142c95290cb15ce1fec570854b15ee1ccc40b8de50e762f0c93d487d8942280c69f88398a1e312a2a6c1b90f1a1e4438e806b08ee15341ce84a88b870b6412a8f19064915b615082fd1236150661482008a5311d478444db8dea1bdc0b24441805a12f211ec23d09b6170c4d78a1d088227944d785411332002c50f8543142e2fb44438a8b110a328c441882f18521e9c32f86bf128a2424464831d0a5228442cc85e71bce26042b48565188a087c12e856d12ce0a3c6068ef7185e0b4c10181711ce220e46ac8584907339c42c2869f0a361e7a2b6c4cb006e0ac420e81e3072a06a42e5454193ca002c50f8543142e2fb44438a8b11060c744ea85e508c630b4508858d0a3e150400585690aca42ca2a0ca1f142e1afc6f58b451852242446485430aee27cc8b3846d1bd229245fd8751018605dc2d08a528a53002c50f8543142e2fb44418b450a8215dc43e89f28883002c50f8543142e2fb444187a7143a0c74240852d133220e422084d112ce0a3c2b644418016287c2a18a1717da221c54588851946220468788831852197c4a288c909c227542f28463142216142c6811d0a521a7c45f857713e613748b380d3149211040bb824d04421df452f840703b9292609d8305018a15ec143845111c706a42e948bf8016159425a931c888327544848543001627cc26e80d309ae10ac1cc857b08820f7472848398a5a002c8eb8e7720a241940938b10901f47bc35545c38b86136c2a1800b0bc617e440789b3135a268c4d589a117da15044418577134a2d1443e480f8bc617e44078543117e283c41c8a8c917f150c47185a30a8229244f1899705221aac42d8b2f117d292635f8bed1106221c6088b4516662a2c355874b05220a7468e8c69114211b47088f7f01861d446f585a114b6002494448e3a36e3f4c4e9480f8016285400589d921421aac42d8b2f101d22fe2a1800b0a8215dc4f8887da2ce3ed2407c00b0a8615042bb8e0713ee459c7d94541801615023face0710a227da09fc141027e) (q (ReplayFast.packedGroup 6 0x34be4d3898712aa11bc5d04c0f981e34bc8784c0f92c2303c4de4d2f9de234bc4c84ef186e640547788d2f13754056644895e9de3029c0ba8ef1091937e66c483cf152e4b442848df90d621abc15b84d89bf3481c4aa899f130e3bcc4d24d89a56e36241e78a9725a2034429c85091bf237ec80a908f219211bc876c9cd0bca27ea864cba715c2205c5d090e0a02b257c4ac846f185a20645458c110e7229e45c989609bf336241e78a9725a2034429c8509151e37e480a895312ba255c4af889911b243b48648a74a1db2df436085db1b194326068853911b2245444c895f12ba14246fc86b105124b8c17b92ed2192259282bc7af0ffe43b482b52ed8d8616645c152e381a214e42848df90e021bfc22a8575246643268c28f4894e329c402a5015a192263c5d089b89bf326544b18eed13dd36261e78a9725a2034428485bd0d621abc15b901509b237e497192ed0dfe1c0434185750a7201cc1d585d51b12075429d900d08ce2e5467586dca5db0c6418b808b0d062d74973c4510b9d4b8e33c8cb91dd23bbc0b18070a2fb1e746378eb706aa040c3bb87d10e423b341bc50c9803a312c4c44df981a22a3c86592d90d8237e45b888831102221c5a2879d15163adc7958e251f0a12a280ac0d10d620adc1e78a9725a214246fd8fa3202a432479a82fd136a26244ab913f185943268be92d90d821bb44438a8b185a432296cc99113762e844af517d8d4611bc3768bdf13994056501846f21953e8e5af8d811e170c6418b808a9b032d7c7d143cf952e4b440688509136e277478583cf0d621abc15b89a309b245f440a8ad916fa27a45af8d811f471c0480a857101150f3e0688a9725a226dc785850913c20f3c4d18fa325a727244ee89db151e2f3c6398ba29f47034454b92d1136e3c2c4ee850922fa205456c8b7d13d22d4c6c087010dfe3cfe34091cc879f034454b92d1136e278484583ce9e1714249038dfb12b63c2c4d143cf93c6268c4ee86c3079e256c90380531392276c5478fa2879f14241e78dfb1e17276c5478c4a9e070b5c76f4a9781a2150c54b89dd0a9215144f489db0e0236046fd8b5f124d2a5e2a192d101a2142496986fd0e02091c17b831901162a5c341867f1e062a3c6be8f0b256e257c2a2895c9e17034c3588289014e2e9c97087f10ff62b840ba8a4f0ee21ccc40b80d9235642ac0a687e10b1e0cac16b8f3e9e07150c6fd80531e1611bc2608991137627344d3895f016e4ae46598f0305013c2e96c87fb15c22bac3b88733102e4b7c0ff873992be258c785896483ff4b8495c8aad02ea32cc8558025029a268419587e10b1e1cec0ff8738a5c326fc4dd89c10b321b0c18352df92a62624659898aa5b3423c96bcba719794b4e96880d11a7e4b4c501899d00a625ac9528ae1102e37ec4ec850912d64b5665989c6a5a7034496885090a9234fc4c885550aa626ec75e828b1e6a37ec4e689bb11f224d445c84630d620adc4af80a702ea2d246308af505ae20841b79304a5a303445d28538a28f262c8a3898e980f404c3868c06a577152462a4efd85d6365c5cc870d0db2192477e52af95be01d2829c00f13c227ec5fb85091b2e414a7eacfd500e94aae16c92fca53b42147544ed59daa284a949c9e913ba46247dc52899fb236a2933c50f1d5f3abc3b74dcb8b36372a47fc21300f223fa932c153027112de25e84b7097149564b5865f12c944d689a808aa4934d0c7f352138836376490952418d92288291ac67b0cfa022a916c30f0115489e2e79235263948962e893170d11487e28589a68977130425d83b109bd30fe0b18c3e80ef17bc4fc407580e601dc03a808aa427185c2e7520ba0260c3c1a34a7599e627dc95f8a752579480e2ac8a00a3fb0ec487e903ca3ef287462b8a1ea3df27e42f98978a3cb15bc2b883b121f6022a799c20b04c134e674884fd1ca215d479984251a7147862a48d632346116a7d0cfa11379477e79d8abd1e8147564e3800b137537e64db850b0d8226e423689570a9e475444386e90cb637e42e783951cda1ffc5708ba7131147564dc854f0f022d8a8e6c5710ade022a8e0c383206946b602b80b0a3570094013828311c9468e37482310dd9467618886d8a32b26cc7b489a48baf16d42d981cd091e108c2eb51858c8645c636d915b8b6609de2118276a29b109424a502b86e62562812cab5090d3e2e4b289fd135a11d46254f859efa142c426929b09da13a4217810306ae1ddc3ec8bcf07493e0e4b187c913a13db624a8499084a14f272fc52d03a538fe26283b1199636be223841c9a5f142c644cc2d188b2ad453c4bfd8c721dba595cd2f13bd18de31b82df1a7918d631a881c95cf103c242484f8d86213a520c6431cbd214e10b8262908f1b0c637483f854608023dfcdfd0b8f135c2c441e78a1611bc573408b801a3db462240319e8215646d7402b88ea1b042ac8c88801b2ff4812808b001624dc2a28f8516560034018802b083a13542678f8310a6142c71f8eed108d022e006902b1482022c3328bfd0aea40ac0068f85165629040f390250a9e00c401586e9110610745a284d50b8e3e0c5fd8f8a8b8f2ff4812800d006200ac2368853099e10720f3c00d0d721b0435f883f0f7e079c007852d223a171a7c2cf85001a0f0c5fe930ca293150c6354bfd97fa132459591e51f09) (ReplayFast.packedGroup 6 0x262a966c701062a022a815d02b12b505ae2c4816b0b0935f64c78d7d0a9e002c4ce4a41a59a3eba12dca4104b54c063838deea5fb151458e52e99b5e12e261cc4c918720ec45ad8449083936c636d8db10db94b66005853aa5a306f45c252c79b8a1ac415c8def1d360e341da8a32a58b1c1c38092338dfe48cc958c4550ae921064208bec9817302c2944239868a0d2c11c826084b7190c56086db026e096c02e529b8c4a217c80680bd1c8d397694f8643201a16cc37090af017a3972520c6490db62a442118a40a4f716cc929c38100e948565108a0319de1dbc6278bcea3833dbc227862090fb28348ca8a0d0c06120468a82b312d626cc4e38075070647042d98837258a3b94510887d0a5e0fe476e51959b8a45f61c1807490fb21f45014b85a62e17545198dc494eb1284240870d14ea08b611686ae94eb2e1450185450a1612842408f1b14ea2672870c621089e189280ac6210c4e106c1fd4fc79b162dc27c2c4a9095e15144674f6787724d0c7654f0389a639d615a86b49bf30ad44144a7394e6303e2858a02978731f47e341d383a627a426786b5133a074c4f489b3099e1abc38689c71bce0adc4b58bc31cea475a5e1c17513ee0304145891111a2280c69f84750a52312c3ff8807168a14445a38cc30e6620647618bbb17864ac20e9c4811492074a5a4c0d11a7d074e24081d3090230dc6798d3f169201fc4e34b49863a2d2207dc4d5006e03ea5a4c4811a32432c2858cb49587164423786c10ea11d962f889f88a7326444cd92df08de1af440c881718222c242428ac312650f3e4e785db13a102f606885090a724b441e78707017a26444c4899d0d82152406f881515b22dc44c340df985a262c93b9252817b02f41f280d10a720f3c38386d325a214246fc88bf01be1d944dd895f25b205d43518589102a2b645a4476581a2142429c92d1079e1b4c1f280bd1bf21c1c45f80df08de1b046978ba712ae1d946078ef19f6212123b2c46f174e236444c86c1094230dc144923916923afc441888116721d443ce818f09d213b41ae814501321d940644d2f8fe22b8456c8817185a43dc37491b30cb62d6a5a4cb711a5d22fe4e38a0312d611bc15088bf1365037e2a185491376257c15080a7169227ec06f848d06ce290c87b8df10b6627e206fc1750ff62b843b8881701be32cc2c780331ece27325a4c0a70a9226ec150817511f224d445c85550aa6199475e8f3516920b5c16a8ef1090e1fec5708733102e1cec93d4ef18d463f5c5e54df99e0a0f925d7c9d11912281253dd21513a102f61f28f0501a2277429c83cf0e0e27a496889b70a1229ec4ad82a102ea152436088b1125a23c4650846108ba268c17e8b7d1d7e222405e87330fc23c0c1954a7b81a227744db881515b22df44d143e581a214e41e7870725a2142469f8a8f07ca432c5d78a7b136e276c4ad8c4b134529ee69f92d914f640544dc4a7b8d8237e44418881110e30445a2879d15162ea471084a912ae3e142ef8a7a9bf33cec77882fd1b112ebe4c689531312263c803898687cb03445478539079e1c1c69f92d10a120f944c88989131e26745d78b7d130d2ebe4418887168a2a2c2568c2d0b1202dc5d7898a87cb0adc0688539079e1c1c69f850907ca34646fc89db13d227245ef8fae9bf3034429c83cf0e0e34fc36992d10a1243846fc87e793d61f9c5ef89ca9bf345f46fc89b4a2fb30b440c881518222b642f88bef17da4b1a870c9a7134a26cc4d090e1185937e647688ad139a26846fc89d8a1c32d5c7a8502f937226d458e89be991f19947b443e581a214e41e787071a7e4b4428483e5136e27744d189e916fa221c5458c2d24ee27221f2c0d10a720f3c3838a8f1a7e1b4c968850907ca267c4d389a5136626b453d904d232a196c30f85cf0832376253dc6c11b66220c440888718222d143ce8a8b17de3884739842d9d6e13a47bf842c87cb034428492d1079e14e43838a8f056e34fc36983e5117224d44dd89eb14060a2c6d982fd191e2b845a38bef06ce29ec4418887111230a45a28a8b0e6612a47398c2d1efe161478e842f25d240bc1d24a7b856e323c5708b771a3216cc4e68a7b13f1323e40b8c2d1a3227321f2c0d10a124b441e785390e0e2a3c0698d3f07ca1ffc40b88810fce12b42c480b702ce1eb48708b7d185a27623f3c9b916fa27da1f2c0d10a720f3c3838a8f1a7e4b44284879d07ca22d447a89b913ee0a2c3608ebf18de3adc2748b3901320514064835d031e1d921f2c79d15c2034428492d1079e14e43838a8f1a7e1b4c58d8bef1c424a9c1b383e511d2271c4e086c109d20f74202861f0cb616cc01889bd018a0dcc8be43e581a214241e785390e0e2a3c5708bef06ce4a9c7108b1b0f3a34fc36987e70d82253450d83e505aa323c275929b02061de43938d7f0b66283294dc7f518e64a6a647c40506a22eb43f283e708ba10d4647884c87cb2534488828b15c2121c5a383e50e362834976c193253d1f9e1458ae1254e38845f78b1b0f3a31bc75b84e906aa1014216881918522d145dd91ab0952040c8be83990fcd10b694d8585020610b43f352e3931e40565d0895c9bf31b045be8c271d7e220c4408d8d06da030c5a28373122d36264dc8989133e3bb44ab4a979f7a2df21e7ca9725a2034428483cf1b1237e40298ef1933e))) (q (q (ReplayFast.packedGroup 6 0x153c06084a505061cfc614888319c119ce26280e30016295433987af18522c2444182d912161b2c5b882fd232218cc83c467385062c9c634467197a226c44d98cf9114a239449089ad12aa261c4d489a1134a267c7b085930ce619c40ba8a4505b221d443c887b24de1e9c5a28a8b0e660c04760839708be16241968e450e9a148c5d68721033e07e43a34bd19a5e25544c382a1133d2f36071800b098a29545e689b119f2261c4cf8f6117a229125e6c4c50016038c52a8bcd1442242c6348c58979b2f344e289571372030462e888c9ee3262417e899c8783254c1e0898e9ec342b44d24e538d5e1ad415980e31b2b002c389490b938e26744858a4497a321bc56c8ae512d627dc25289b29527141c8519034944b414424a48ab865e173a25bc4b716b51eb652282d9257228922bdc34b068605547b043fd939617c44f640e381c603420c0cbd11ec503b61db85ce81c714b40058d9701c603b48eb88ab09a6133c72580b1214e141402c83fd244d03b62968d9701c6414408492d7137a17c472f89b481c714b400580e3098a134c0c088ab01da392c2bb8eeb0af636540588f7100ae344a0c0c0e3099e134c2628e530a5a365c0058a5520a2042408592d71d2213f42a185770aea459c22885cf1d52221c5458f8321aa2a4a071c52d1b2e125473b90510212042c725818125ae3e9c07190cd0f5a41d2071ce770a5a12548288e4b01c603940858d97021206045bc8fa89f4f14b424a90510216002c8528fa706be4922729c52d0016394c24a8e7720a2392c65889850bfa276472fc37b00e9394e005852d09a6133c4ec85e51ca6285252aca550016034472f84d3099e48f48f386bf20dd479e8f38a0e9cbf295400590851cbe034424a8e7720a2042472592d719624c4450385f312fd4c4635f8c139826261296bc38b08d14b564e086bf138d48fe4cb86bf133948f652a800b01a2421472f8e5380ea394c1af90a3262239449244e5380ea002c455922706c6394a52ac6a30d52393481d870726ca295472e80f10a8648f44c889bb13d64b5c95b86af134e257c97a817513ba4d7c2318bf8a47b393481d870714aa03c42a18e5d26ca1a8c3618997138227c491f8965247a26b435792f526be278c2678dbea47f393481d87070d8637bc95b92d4981727c44b28c0b247d03c63808b5d01e20c64045535f8b1a31cc5fd52f58e0e4bd296bc97925ae17cc4fc52d79cba4d943838ac7258d40ee48992d71431295652a8a0f0bce25fc52a8e4d141e1c1c9af89e326ca27044fe936313e2014c81d535f9c9a1c1c55f91e694ab29543618e4d13f61c1c9b04a559c9a1b0c38389a7132227ec4ee935f07ca27e405e86df0be20b4c4e68dfb240e27ac962895f05ee29529b2c70715ba2e641888427180d4d8e3618e4d0e0e142c2a292b71f152b1e7fb8cdb0c9e2b1a9b0cabf0e710f960ff83e51fed4d7e361935d8bce25e2726ce4d14361b0c5015353939a4c162fe8978a5ab274c917c5fd12fd44fe4dd89c7137e142c2a488598d8236ea0e2ca2113b23344506401b85fa095414682d90036071442c401b85fa006a523c29f245e291a846c9e9140625ac607913f25a940ae846902b2192255a815d2c917393f666a78fd9173933b64f48a0303ce25aa53bcba7090a40ac4b042ab8be6264a152c2a512ae33b44a942a585560a94150897085572624155896c83fb30a43d38c1118764a6c56a91ab14ee4b8416c871b04e24c145ce80930ea221ec38c873303f94c1635e895f174e2772970c969174e279a96bc6c314014a6e4db8ba712ad4a064e289691966275a887c2d9173a21d460887a70e3648e2846c969133643244f350378cfe1a040454f47a60a264a680d03713c5303e60789e894cf443c4b14381898a40d41c18a6683ff379c7828075177207fc321929f0b660e041b0929a977313241d484b9097a058468041ff9bce10a44938de71e0a2e94214800f24e607fc2f29352917f06345dc41ff9e0a379c5d28429001e49cc0ff908d117e257c28592d6917f4a9439c41ff9e0a379c5d28429001e49cc0ff87398bca27320ffcaeb08523c146f3800f0e722e942148f0515c2205c28592df0ff61ccc3b88de7001e40ec45f92e1196643248788f4703fd49ce4df896313f627849aa89d11a6e142c55acab5196534be9409273131134262a48d08917f142c36188bf0a9234ba45fcde70e0e22fa86bcdfb0e0e074a81dc9c1203625944fe899708de142c9528ba115c2152440b8a1b0b1e1c1c6fd8dbea06f25944fe92a5132d34de4b189fb206e2652214c0751cba379c05e8f05076e173c25b85d51a6e10a481d4e5d8e0e3e8a214ce5d0c860e045cb90d7085140ee81d868900f630ca81dd03b22cd3fb61f08feca6b71dac06e535989020dcc81589cd254a262a9abc54913b94d564fd846f13c14d4e4e6846f13914d464bc846f12e94d3e4ad846f12bd2cb659684bca69b25e42f689faa697269423a89a6a68b27dc23a8a02a6630bdc36c532d8ffe14a2613c50b184d4c960ce81e6a647264479d898e9c37386c4c95321872a238a98dc6ff02c61bf2529ca5313d1414e8298962a62b26b44e08b7d13f94c4e4f7855913f53ae675c89f884ef09dc36d44b789920ec45218455096d407e2648dfb07621c4c37a86b5097e407c06582b8a61b1c2c59853058be2) (ReplayFast.packedGroup 6 0x166c6088c2903fa2a2c2a585471c424a6c8d591d90e420be43a6444198763c1471e86c910ea21e46088a8b08820acc61b92931772267450192a512d52ee68e190ed1e3e029c70c8f82888330ec71e86c910f22a2c3898dfb25be4a4c878908d227e32cc8e1402b977201d2010d3610cd200ac78284c5206a0e0c6a38021088100ae9b08d1500554dc669f90ed0a1e1dbc437887915b22a2c2c2846313a2319c4ec402b8cd20e4c321862900564dcc9b890eca6e727d44c78ff5139625744dc84631c754dc623a854525162d1440c86932572275a349c54508c62f3c2c6850f257500ae321839326c219a41599285005634fc71e862921da143c3b7887510de21e45a28ad91516161434989f7268a4af2349c6930dd14aae4c88987131e26249558952805728845098a0113ae00ac4fa51c392b2470c616536f8902485441b528d92f24a344fd536d9a6e27829b5c66513f52c8e5918a20a6d33dc44c35367937611bc4db502f8ede2d9494d4a7f987640bc53f523da47a26e29b1cf590ede26428a3c9ef0bce25da06ac9911402269c4dd80d51eb129fe509899513c226fc53f8f58a05f30ec969931f209640bc3f88c11165e21d47ac91469a37346c25c5361a5ae437a497d1cd125e0032999c70b25824c445a9857100194c7e5098a0113ea4bf44eb53118e164b0437e87010cfe0c5400652d79b8a4b1e1be8074a47b26ec91e89b6a57727140ba8968a57327344ac89a1136a4aae2879130a52302bc26980f6a517444488584ad174603044ac523d8a8a40ba900c559134a0bf44dc51d38a9225e28e1c54912bd469e28e8ba69f3b30443d3848d1b6a4a1a0d3c6b5034e1aba69ecdef16f73c6c3894a619dd24352517cc7512c5191e2368b7b0d550e4e1c98f9d01a10e4e00591a70a8618a41c98f9d0c8e287c4f2900f0a3a1ae4437887915b22a2c61689d50016287c374866514224c7c03a46479f3a0e4c00586430e1e469c2a186471dca19143148a61145e34f493786d110ea45a659992269a7b002c2a186291a7a428435c86ed23a6220269ec109021e18a469e816322d23d74900808aa2d313d42848543001601d416491c30c4e091c8b44d3d85a6150c005862905a207cc30d80750a0a45a428491c2945f19147728647234e150c321800b0e1e0e4c7ce8a610212043c31482f71a7a0b4c168861b00ea14142848a2f238607cc8b451c38d56217442d886515c22c245978a8b103a26744d989f70fea17e416c85e31dda4292517c289215a28ba69ec64300160e4c7ce86290da221d459991c29883310437446d19a7a443436851c38c8a3b9432391a70a86190c005870f07263e7453086290a8648f469e886f10f22b6454591c2a47b002c913d0a10d55470e35c86e90a3a3106349858494c3002c314898d13d21ae46208a6105ee489c69e887510de2ccc56c86e90cb6189c0f982f7001627a463a895b247a470c4db523da0260cc40be8261068d489e08482d305b20b444db81f3066214141308131068d298600589e9131a49bc16c8a61136d3e7677281090c8e3e721c9c643234e3b940848647143a0e4c4f38f9d9f92376e2828c4187f201d21c9c949121a002c510899b119a150c087922713620a44355885d10b621944338b4715b2293c54587331f6e48f4284851b18820bf416a8e4f11a6376c1c98a3a98832524466810f138a31044cd89b105224a2c139809d1f3948f62c48585027e117473882d504064a1c26b52278a8626c44a4890d00162884466810f0522489c54486ab138a25a442e885b10ca2d1c56c8a4f151609c47db809d1f3a14242c48585027e117426b522785461aac433873310b6293c56c885d168e0bf438d8fb71f02234c1938f1d030e05b470051a79dca042457c8074a32311b4590479388da1e4c35550d5811619ec03850ad884e0d141a18131042e0172117c303045e1bc2852ce6d17de16242c28e7302ee10bc3bd90a38faa0e922b3c85b0ace2b648d15075840e361a7cec17d1f39407e32d930c84b7096c52a4fc58e0e2b1a7d3c0af0a5e12627b5ce911ed53e0e28792ba9ed7225c7b5861e833b0a4c0ce45418a823e027a3cec105da29a466d86da9d831b7c29b8d6e9ca71b047e3449f96ce0e243698b11015e127a2e3c54f0fe22b846088ad91642205c6718ce12346171a722c3110689316635792b709a64b1a0cec19d18b12dbe5b7826e9a5f2e745d58cf98a1238ba657c3b71d3531667e28b9c979b37ec5ad8707203d242e1d88b5b0baa196c8d3474782c64cca339cfc9092a126482883850a7919c6071806d001619c415980d10e262afc83a467181a201b435a84cf20e9129665792ab24dd0f067488a63088600dc94841a785661c4a036c0d11ca6133c68a803b034e0acc03681a90016427c262800b099e29547a384a50be225644e589a1216e0a3c1e044a592c24cec4f6907913520a3c37483c18182317211bc9610be225620d3c0d11a2a394c26784c501c629541e0803b046e077c0d3805700163fa42e88da30baa196c1af80b1093a142484f90930d9221bc56c90b715ca09662f89078846f096411b826284b3002c12c92248783394c0688d150352133c26280e3001629545e88bcd0ce23fa4252898907822672252c00b01c613147f48a55099e2f445e686710d52004c33989c711d224944e089571372)) (q (ReplayFast.packedGroup 6 0x14848d48d631359250632f8c0b14321b9485892550cd619b452a894122ba44a40538fcb135a0a3c3de8b9b05c20b7c31d91a897374a2406889fc92831b9432f894112fe00e45cd85f326752e6e32f897f21ca44c42fe933c92831b9485892551aee37d432f8c0b1432250446289050cd619b4872865b14aa0acc751886b13e24cf42a78e691d3a21d42e789ad168a444a347c54f1eb616243478b9b10ea403a6bbc6e518160c74389865f143242c4804915d160a27c464289ac9817197c37280e3181637d46bb932524aa1b9498a89ad22762224642873313e23a54751897ea64b038c9de90e51aee15246058df50cbe196c52a8ed3051226b49bb8b389aef302c6fa80e3277a19ac336865f14aa457499289f10a1615242378941120a4c544d6913b110622044438c2723be2d143ce8a8b081e39cc0628d7709d14c968ae80e3277a439428585491816197c32d8b5b262a2f7c99e4c0b81c64ef432f90e50dca196c386807f161a0a2415a90b112fe4954605915d277e27c499281e71bee064c1e653bf935a2fdc998c5091b2d302e38689ad00fe0ad41448b0d01c64ef4582933118154ef632f89fca777270432e89bea56b4ad44f052c3a58614a29dcc99712fe27f44d6828d18154ede66d8f95042e15ea9dac65d256a27f491e89f0a76714a44d053b19376143c4e2524fa49e28529d7c9d10cba274a9d6ca130cba28629d5c44d0c4d4ea62fe8974a74f17f44c24d4f898a03446a753a5984a26ca907c6bf0cbe0e428eacd6d05a140d68be9034888b15142a791d487af0e2426783db07ae111490753a3873634129d0c3830b7546662879198a73f0ec474d503192de17f44d04b6996d2132c818539d96d2132c1d8903196b6032c25c845520614e6e6578074a7331bf437f831723994e5e2f58994a72b4e344cc85fb12d94e4e1db8cd6a71b262415c898712da254c9c69386a72305d49c7c46326bd4e3643586b50d622634264898f190a35f44ce87970e0e266a9c5c6c125294e2681384c0a70f17f44c5538392da179c4ca4e358d8e40ec9c285e71c6a4e0a9c2c5e712fd4e0e31685990bce4d4463153818346077a9bfca4712f94df61af8074a6f714249575295931226544b6898720e24a529bcc5e7141d496692c89530532261a65dd2d100fa01e465d8ae31fcd4dde0d485d0a6eb257c05389dca6e721d44418d630e7d181e287847524ce181c631455b88ea156c05f84aca6e347342e684fb01153efe1d683d89ac30c046b04d679f7e1b3228cc5191acd2c5658a8c0c9a270414689536381da01d26a4c4750a1e3524254531f8ad21594045476d8eda40d2984c77902914c1e0538f189ff712f425c80cb2491158e2b18ffaa5fb0564086529d85223bea41fc2fd107d157e2af83010dd94a6616c8f20a527029c7ec528b9fb6205a939cc3718720acc01c52639fb6205c7ad5049a0921742898c4cf07120f5c1ed83af241d21866398528893f2afc269849e909711d4898484984aa05d4424884b15161ccc2c688611d2a0b5498448cb8912232c06d4b1f8ac22c7a91ec50b25f9486e0c99286a41f4acc5b34fd3989e32ca642cc851fa62dda8e1cc8f15872b0c441472b8a8a14543958bfc9bf313546fc51898a5a4224907431b965e2b6418d513f8d56217458485250f26104440e4cdf8602337a17fc66d05fe1baa796c5551e5a16227e5c5551f95443e05082728f231e440dc50f18bde26a2740c4c31bc1184e0ee86130cc6198474050c785761684306509d9ce60de278ccf19090d1506145854095cb1b9457249239636248a846c4a1251540be372929ca057002c90d45c3853e170a0adc15d02b5301e6038d9697632ec403a4ed58cf2187a535ca6b01c538d64bc851512e9319e1d684cb097d2ee617b8d3496d7152c28592988883190c06f8d91143907f61c4889e829b156c0628de881bf18a4321839326c200840a68c3b03fa037c5b58441132228044fd89eb127e49dc4e68bb91639110635e899b263e27d44e28a7f08812dae4f386bd13b9037e0fe8c3b01be279c4f089dd136e276c364854510f24b4c5459277186a256a06fcc3b01be29fc364887518222dac93b90c7177315148764b6b951e35f45d3895d1afa2e9c2a2895e94ff28042a289f481bf07f461d80df0d92266c98f89f5138a110693b926281bf30ec54788751822037c4cd931f24ee4b8206fc1fd10f22a2c43a8b451876168c6168a7f24ee2d8c22080de94ff2d146088c3b247a272c53f898b115a2744476930718fe3884739859d001107f615992851c7a30ec0fe8b6b13ce4c7c68c896896d74dc43648d1910de258c4af895d12d62b6464741fd9a7e38f461d8a8f01a62dac364886f15b207f44f48c6713c12dae9158b4d1da907f669f88751c6a30445cd909c829b00849b083931dca043c3218f0503fa30ec466890d1292266c50089e712d211bc95287f10ff62b8456c87710e66205c29c9333138a4aec1508aad1742163c0a6854708c226c476f8b6a8a73408c76a4441888226ec9b3902e88834d8c43a8c112012257c9a786bd221e064c64585b883fb4d8478286290c860e4c0108441266600ac61d86a924e607f44c6895b136e462471d41fd97a230ec29c8013127e07f44ac9009136924fe4dd900912bd07f661d8bd1127e11bc3b786bd18c621d443c902b0b3a) (ReplayFast.packedGroup 6 0x2afc582896b130a27dc9a28d3f257a304c4038cc3170a06a470b469594361a5466884bf94e6074c25f8dde94e712fc50a89d9213e29cc0ff8d50897f286c3038a551a76283425f89d91e5207fc9d34f2988c612046078a5314062534468891113ee34fc53a8bcf138e206440b881b18222d143ce8ca320962f4c27484ed06ce0dbc1f081130b6618a434f83c71dbe0514255438d995e0e3225fc4811a7628340e98f291e82135468c8fb316b630e41d880e7263a115425f4fb38902303c4fb8d3f1b8a3a6c1b383950fe93d066078a530072432c61c8d3e9e5329d46fc927313ed34ee2f889d903a63f72668cfbb14411a5650d8fbb0d2932a62e88bc503792f961ca84b2978b01f403c85751d311a5600580e31441181e303869516eb196c45547f59cda32a43ff469394da1d1c5264661939627d44ed8cd113d9181e330865b0d2a2f943fa8d3b00162dd430389a5131e272c23189b91fea27d44f88a5518160b64145887916de3ca4545819313b616144498cd11c16366a303cb750cb61a545f287f51a76002c349860713ae29fc2e7839510c312a45008b45103217f45e789831a2a30ea303c7f50016295443089d3139a18b42a2860690c3196c34a86610fea002c5f28d3b16ea1a4c4308a5513fa3d043168c3b13ba224c668836713f216e40c980d490c315142878bcf10322d147d9469396ea198432d869517ca1fd469d800b198a4ae45e289bb133e255c4308692978b2dd433087f500162f9432d86951a762f14662c9d7136229fc4b492bb271d2f165ba86610cb61a545f287f51a76002c52a92b9178a302c9554bc5801621e4545869310ea2d143b589a712be3d7c5e2829502ea0f2406e4b758cc2196c34a8be50fea34ec005801b19e64d2c79484751376273450089fd08c63d044af8f5f052a05d47da887510f2331454582f716e93ed67ba89909e83273468a93049e5327c44e589f51fea26e43968879151617f465989771a2a257269dca6d149a058c9a185748f932fe44af87c91375194e31686528feb006c4ec93a70fea006c4ec8be508c619844e38d1512d605d44d98e9501c634ea74ac9f7268a34fc9af47f5803627645f289f70d2a196c4f487f501c6280c69f8c0f179e20645a28fb48feb1fd43308be50d2a006c84f81a70e26316426c47f5803638d2330cbe500363a5433087f51c6937de2fe89d88feb1c2c79492848cc3006c1598df7056601fc5f28e95003633cc18e8a55250a1ad44d98a1b1222276488689e913ee288485884d90cc61984231872d1fb6034c43a87ff102e30443fa858f254e135a74ac01b1e063a5458782b313b225ac03f8d3b933a006c51090a917ca27dc34a865b14aa485433885cf0ba237341ca89b3035203046a5828f0506150c3d78b091a753a5600d901f1c6939d62288a6c9c6b4e9c4ec4d3b9a761b2270bc9f7248a26ca6fbd285213d375e5708c11102e21d4364928097cb35dc34ac01b0cb6493c34a93ad0e0e4e646eb8be50cba006c927865b0d2a4eb452682f70e0e1ac400589f11bee0acc9dc4df797ca19746eb801b249e002c4fe865b0d2a4eb453685430e0e1abc9dd8df7099e4ad42858f8a9bef006c9278be50cba375c80d800b13fa11d44b2865b0d2a4eb453685431b7e4d7c4d64dd797ca006c9278695275a1c1c357800b099a134c26a93b5275d2f9600d924f0cb61a549d68a6d0a861c1c357800b14aa283c4fd8be509a6135495a9355275e142c61688191bae205a5f2c9630036493c00589fb0cb61a549d68a4d05ee1c1c5f2939913564b0c4f746958036493c32d8df7261a1a526fbc65d0036493c0058e170cb629549868df712ca38d476982b7270938d652a865b0036493c986800b1c2e19746fb89651c6a39d493b89d29ceb196c00d924f261a002c71a865d14aa385c6fb89651e0a4ed234ad3bb0036493c0058e17141e27ec73a89630d2a27bc42589aa9ceb4eec00d924f0016385c52a8be5173a39d443c82b715163a5493b93ae9d2b006c927800b13f6283c70b8bcf16f248ea73ac97d141e19843318901127a4eec00d924f0016385c32d8a5505b22e742e1829f10ea21bc43d82f70f4e1e6c3998fd102e605b43a6897d120224f4460800b13f626ac38d8371032a1c147f68dd30a8613a234ac65d12c6006c927800b0d2a27ea70bc90f0a1e19744fd4c0b973a3dd448746958cb61a549b18be48d2b29542878df70cba196c396887510f221ec6088a8b0e664a9434a89bf136e13146058c2d0a861c1425c83b925c91a5615086949bef265c4e08b9d054221e443d8a8b0e661a52605c0d30cb637dc5f2898b199647946054df7960e0a2432e80d30cb61cb443c887b15161ccc15c8695137e26d48f28cca8d2b196c16c817520660cb417b86950e0a150c2c54d778cb64d8a66fc70d0571302e01c8e3e92831fc45978f4080371b9460589410036457476984d30d5e0ad4389401b8cbe006c4f88cdf0d6a197c6058a19090235dc4a08e1701a24ef428a897f14aa0ad46fa913b0b85006e32f8d7712fe25046058a190dca133485889ad003639d46fa4d7792820adc5bc8941056e197c4f886b519bf12044a0865f1816286452a84d5267a44a423185f11eb64a2c6fb4b9b99be2af47f049418dca197c6058a190cd619b452a90b11282205c40a8b0915b235a474e868d0d92)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3fc435192a6918728344618c8b1442287c913885d1612325a67fc5f913b1322e8868a0d11861424677849521b227642688b670726305420d919a98db39442ba84fc982b16cc56586569187230c8be910c91870d9c5108a1f22d221d436486a322fa27a42428ae110ba489a368ca1f138e230c86c89d9182a322c50686d107124434636887516664e92636c9e914421dbc9208a0320d60e4c63646d19442287c9d2885d1612267415182d91eb246fc3684c978ede1b24501906b072616ca645c5ef143d30564618a210c72283431489c7143e16d40c98c15133931b64e3899d222a0b6425386ab0d46337442e819315c2322c2db4c138c522d9a5cdc3930b69242e32d93769187287c42f88c314361c5450f8ff715820b4c806899d222a1aac211885d1c862d1c67f48c38e2a230c4e38a1f129a234448886030bde283470a8ac7140639344f48a53133a44543558dff183e217442d80a915c21e74242890b05aa09ac5f385a10aee1c8c202930892172b1c4f48e1514a64454355885d15c212141b38b4718da2672461ca1f0a123fdc42fc5ef1419212690886da8aef1c9c3a087790e420d440a442a58266017200dc01b2126350c64b90be84671ba411986ea84f73ae44b089a925d627b212dceb90bb64c4a0c0c18101ce0ae438986b08467480479a41819a7a039e1c380d10302217c52a823304b6039c94a827b12fa474c9a885df12fd09ee0738a55078609ec2bb937881cf039c61b427b986e0a244db89a305fa179c48589e084b70ae461b4233870e034442f801b14aa060469f823304b609ec28589eb13fa3d7c520427b854a2a3c4db89e3116223c44ba898d13b6256c4ee8bed04aa05d45cd8511110e22244248a8b0e6616346e0827b05aa4812119c0d11a7e0e1c42f801b14aa06041e19151110a222465187330466230c4db89a312ea263417e828d04aa09ea461c50b12f227f42bb899084670344119885fa53e190c42f85b323821892119c4d501a234fc0c0838714aa45444418881110e222460887a718522d143ce8a8b0e66230c5a6898f13d625dc4f88233228d2d365f783670b0a49d473648c3951e26dc4d1892d13c622c44788975131a276c4ee82fd051a3e045dd825509d20dc40d688c31fd90cee4418c111636363212dcd3f151e00e43748b4d0dd2220c4438b4515163cac2c48585095211641ca83d506ce1214791418181a20e1c3868b990db20bac6cb918504b637ec3278b1105ee0c3418785090262006c5478d3f0de6022c11c8883110e0ad46088c29151648e42c2845903020cec4c641818072412c1b383db265606048a34387982638d425f8f630b6a16cc1be83871e82217c0688c689ec738d460984bf1e8218a49b08643072634f45108a531c7a00e44998c3910ea27dc69f8b4525793d065398f298c862d9a70bc9b312d627dc4f4910d16923bb26fbc32f1d35377e8be85b294eb126424a80af1496400252bc2eb1add071667989e913ee27642318a571442443440281c51fb6205c5a48c2c94af29d45358a0d14ae280a596c4c5165a3b2a66bc87d0d6933468a0807499074b1c2dc4c698c42189422783fa98cf4b2c4df4b7b8cb6006c7fe85ce900b034471e473d89aa3782304c2fd1eea2bb462445778382038c25f860714aa15dc3868609139a26ec14f89a71e6a2f2c94681a90baa242c1ca8f6313d518262bb870d0a1612fc2a481c10b46181c52a8609046623b445689b513422df46c689cb195e133466b46098a16152423788051106220444487a70f3a1ccc274884f118224f448089ab225e26fc1468bcb04aa06b45db8f1d1bca3fb2119c4d50a1612fc2a4846f0382181c52a86b50512039c374888311022224608879d1b8a13b4274836717de08cc4d240e78762430498e80e72686319a119cc2923561ccc3d381c10ea21824119939f158a24c44dc825520b60dc45db8fec8d2b15242ef4577897e038c34a85490aee1cf43f846959bde27322bbc5a30d5e142c25f854914aa13542668ab7216e23b46c689ca897f15dc07184be8aef267434a8879151621d46088b7b13b217f44c281a70aee27a48868c2d169213344b592a5196915de5bd86070d2a21dc6518a1b144218b44ec909f0bfa26142f28a15034e118c34f824b133a21d46148ea31a2a4dbc4b5803b136631a414782830352368c0ef92250e6a068c2bb8f1123412dee34a886f143629545bd898519063a8c5398a0d0ce2164c9a28be699072dec4c2899d0d2a21d4608910d24ee4afc5248c3696f7267434a8875182217cc5068a73221a27a45108b7b138e1c4c8048def12d52dee78d92bf0bce49cc50a4a73957e2dec6a844bf897e29ca34ac69513d229cc6418cd11aa2286c510862d14aa1b242848cef20de3734771919a9aa32afc4358713056600e41eb4cd18d2a29cc5108a0d17fa280c3388fdc9907320c4c28df70d2a29cc4f48abf1e061c4a641c6951a2a27a2539ca73142a320c66889849a770e2458380ef1f8133460e985e513b129ce53989e8817f02fc05d8a3c94e7038c5398cd1268a3a8c69d8b0499a3271c66881d31d4634544ec89f71a7e25ac231817526be26ca69dcb07098a261415c85f3096e283401e8caf15a23d9c016838b098a2aac2bc815701ee4a44249846899a326142f98a0d1c6a21ac24f82b894e7038c3868f03161a) (q (ReplayFast.packedGroup 6 0x1ed468a86b5122a2924060828f26b620623dac6a1128a24b4571891b1262021c4a4893d0d72021404485150ab221345ac88190cb62d143da8d56927324f448d8931010e2524350894518da246404282fd051640cc11d87c101822b6448a8f3b1a2a2b8a11dc28b0475246e49e808712921b9463689190d42251448d892505662c1c490892d129a292426684c91032205c48a89290f4e2c2480786290be224e42da921b12392536350894518da246448d8b431249246e49e808712921ae43508945010a246c490891d05fa0a2c65a82d90f8a359c3d385090a3a3544496491b92921a844a284cd098a245449690091239021e48e86a1128a021c03f892512360a2c490491b8d422514043807f124a24f40428089123624c46e0858d10421ccc8e482fd1241246e63689190d422514031806100be010c01f804103fe30dc8c085f11251021e49e8c6d12321a844a280870106021414482b70566247448a892512420bf419587c50ed630a448d89311bce449c496493d98da24643508945010a02244a690b3127a252438392b70d62245448e82891a72248458289311b8211d49af493da166143c35e893d124a0214044858f102e2c245ce891c927b2534350894518da2c3c48c46a18082010c02f806100c600fc5a091810bba24f42fa89291a9e020c0428e1712620ec43558c0f10ca150c59f84b90982132c3504b4180c6018402f8043007e01045a085e307792d065a085f912512d0675c891d1a9e020c0428b67125a3a5448a8c75014e2d0274ad39d1d293ae66a78087011218a42f1893d0bf224a4355886319461a7c32d8b5b1d293ace57886e883fb130c0fe4e959262385e6e08c0f9a9e02140448c0e8d4302dc3504dc18a8a153c8594d8f8d7e1bb26a7c91d0522248269cc083010a24b4237850b260d33be3838f4699af15247544cb585b24a8264fc25700e931b60e085fd0be624a496b893898bf0dec24a4c0f8b1a332440c4ae381a224d2524c94d1b3e47642a78d4f126121f6584876e84af2b8c74d4225844a095a41bca011aae27d225fc1c50fc90e1e0848dda84273f2463641d3838a428450f41c5870e071425f82131a2a1ad466b86af12d63a8c4d982b30b46271c389817503a627642318e9523ae3a4471147c78042377a26cc5910c7231fa109c1c5070e292435a41c5933a0714269896b181e271c0ba87c7099e27642628387097e118c10986ad13663a5410d8f47144221f469c8e1684271f1c1c384bf1dd2071426789d908c6134c4b58c0f138e267415081750076120441b84c50d62084c38989b30352030474a82830f6644748e58a8b09b1303e0e284cf213e303c3e381c5097e0e1c159807f099e27642408837098a317c2d985b50706072c6d14c5f8c520e4c90a4c0f8f8e071425f8387056601fc26789d909a600ec4b58481106e13140f281e31366064c0d480c1133a0a3c14187af0f662d1c545827319de027410d849d1dc634e23e3cdc1038913662a187de838b0e1c26c81d3221a201451084d512d6132467989e9038a28344ce91a7182221d462f41c5870e13640e981c51441136626c83870f8e1c3425f80bd1b1d1f1e1c38a21213e07160e2899c89b3267426c84cd0f8e20644fb89d913d2118c4268cb48f8f27644f483871822327c0e28a21097e03443218c0f1f62412a26cc9c713b227a41c384d9193e07fc3e34e17893a392c6ed4cef940633bc5e74dc1899e41ba43ec1c50d8e168c38984bf10fa1ac2676d17d0939071670b86c713d2201488689b319da27dc0e289c705b22e74145887516de304493f4ced93661b1c886880513d23c144b580a7051e37045018ced1e3e064c60885b510ea18a49204e178d8e133c26484d51c2d38162c889ec947b24244648a3c8e8f081481485aa8e074d0c3a34261868e09845c3807d00f21c0a6e1d25912de0a3c4a84d518d6a12641448d308b5716ac7594c13801623e21a9c3531c0910161aa84e91cda1014136843517370de46e183a48437002c1c380d11a2a086a409d1d100e9086e005896b053a2834068852d144218e4284821b138e1c4c0ba8abf133a27642318c9c84370a7400583870ce203447e482b304be21ac01d81e5043640aa367c0750baf0dec058849a853b002c14e85d714410a7600581a7053a1b3c00784bf17363f22367c00b0d8e1f9214ec00b0d8e0e1c3f241a780160a740d386d08baf1b3c6098aca834f002c1c3881314421c4c25f81a70d624adc1c985d724d6133c4f4429d80163ae414e852d1f921f946a88387056600ec3f7429d80163ae44b585091b821b3c2998b1114d640ac14e4dc18016370275cc00b1d720e1c50f89858bf6261275cc00b1d7214b468a87e49d73002c4098dc181a21f925cdc1a31735350e24080d09827002c40983870016287c409898500ea0df42ff89d8918711742a38584853b0a744f480a713390a7650f89b3053a1aac42d8a4f10ba2b8406987e513d21b1c5e9848713ee294c11e84bb016e3b140668283057a01ec03c81a90d1217623f2ca1f0bde283446190db1826288446190a9143e45a440688191b82489c42e8a210c524434570854313d218f4316863b129a23444ce8c8b175a1dcc3f28bb11a8538d696385b29b83230c88686970b09350e4f48a21140638f45298f1f0a8e05242428c9786a20f9a645cae11612) (ReplayFast.packedGroup 6 0x4a9c488854f079620544378065111600a448688050a3a3cdc80591a71eb61b342c4840b20e9009e42288f51222153c01380291e0623646a588e48797211447a8027004a2394470828b05061ecc3c08025005212c479c854f1239008e1e5802311b234542fe88dc8047008c488884511ea153c3f140238796211447a8023004a00a400588f908ea151425588070ee217f446e8d15161e238446c88e90542373a3f1c845124a23d21e5c3cb12551f762558e110a8a24721e5c83111b20f2c47482b508c623f21e5c803120220c446c8845063a316447a88f10046009401484630fba0f2c1b385b30fc624443898a410c8624123f1c803120200a442288f511e2118c011883111b231643ee83cb06ce16cc314846d0786002c38388f918761a842a2888e8fbb00943ee87e3165e206c708884d123b304c48848fd91e2211447a807f250a243440289110a3a498a465c8170b0920c6465883111c1232e42288f511e2247447e88e108da008c01280a701b6232c3b48367168e30c42dc491d908a23d4478846d004600941b9891d1195211642288fd1006240425b85f111d924ae2f888fc92533c6c939484590062404422890d085223744948dfb125524a6422890d125223e447280250e0e1c3448888e90d82152475f88e0908b24a447c88450512200c48088e1126a24448d587af0f662c245a38a8b127223a415a927311da143c75d49398d7a2e7494c8fff0a1238bc47849359006240449a870b161a3b1c939892b11b924d649a88e5125223e435e88e10d8e21141448803120223a45ce82d9037e21d45b7809d0f4e064c2da8fa30d5a24e446e8f05008623645288c0d20be23c249cc803120207045e6892b8bfa23b2494c8031202002c48888e101a201d44948256923b029c4704845960e211406888f8908b2de446c8b0711e2008c01289390ff61dc447080a701b620c614788e49007200c47a884510622c1447880270046009435886af0512133446c88e512562382422c90911ca247401388e5004a211249ec91d004a009c141491d85222382418c8e11062242448e893d1236216a49ec8310d562422418c8310bb623f2418c8310bce237249ac00b0a1e23e2418c8e1100623d40ff890d1062244435c85bd125223c400788f90a2a24d447482b3186e15246dd88ec926b07fc48686b9004a333c472492983fe243435c8025098a2c1c5a1828911ca46ac4748ccf0f5e0b642848b471aa120c640188f51e0a23640ff890d00460094005870b11f223a435e850f02ea23845ce82a126b621d2401c025005220c447c847510062444494854509661ffc58489350e0e1c2c48688e90d7a143c5ce88e0926b20c447c8475004a00a449485450966201c661893492734a9447049358d6224c614491aa925b38ac0d18cda9253178c4844803805220c447c8475004a156440184b292432384355891d85222392418c00b1222153c48e880390062d1441888831241249647280270052352c4704921804e00a43328bb50b95247600589110a9e009401484b09237293c8d549198a16276a48ad3b3139523de2d98a2a91e707c403a810507de0172430ce210186250213dcbfd04f51ed690189f4810f1fac1f3408581a208ca030c85724da1882021c0610cf20adc7748b0f00861b9468a8cf300c6002c61d85cf072a34640428d211bb23b54314869303261a8404380d48d4327d453f886113ad1a4e2dc835f1549021e0058679161e3ba402180611a2a018c61d82b71a32021469085cf1bb23b5431480870dca33cc1ca86bd0d9221d45a28f4a810f26e44d289eb13b6263c35e876f05160b6443a8b6f1822064c705904a810b1b94679800b187619e42e78395010e02143728cf30cf2173c1ca800b01f6150c68b831916e6022a07dc4a90ffe2d145848819185a2734044cbfd139d021e61d89f514fe279c7a287f4810b27ac35e866080c319e403185d1008606a42e783950016021403089f51402446c4d84061810a19e458785cf072a17440d48043001601844dd89eb1ebe269c4c881751a9608ec2a182f71a2d01860428679161e173c1ca85d10352010c031800b00c2021c9a58f61133e143c0ba8589102e2c243ce84e907ba1dbc3148ed4810f021433c8b0f0ba2010c0d485cf072a021c4dc80831311021e0428679161e173c1ca85d103523ba4021806300160184287884b010e3cac2a18d171966272c18c90d4810f143c425881716122e744c740858cf22c3c2e783950ba206a40218063001601844ab895d12be25a42a28d4912a50186030895f0d7a25a2030c0850d7a01844dd8295134d02164fa89c514fe26c4060829511ed020e2a28d4a80c7173c73a869280c31a8c35e89eb1ebe269c4798f8480bf28044e289b112d2212c4fa40438cf24d8a020d1cd208500fe0418085010e2524859891b1262017c030804100c600fc02183bd1b82367c40a8ad91b05021607d891b1262021404484750f6903ee48a80fb0d4225146368d1512311ed66e0935f124103ee48e86a1128a020c0078935125a017c030804100c600fc02183bd123624c4636891901121ed40538915056e3704426923d103224a45a28e6f01f51ed635089450106003c49a891b151e24b449880890a1640944264083923a248448d8931010e252449e86e518da246435089450106021449c89250566))) (q (q (ReplayFast.packedGroup 6 0x82c00580e902a6150c0e2908501e6304c2698fe9054a3944284915318f50a96052807500f613d4531849d235a0a92105c079021602940748153001607140798c1300f6140428385090a5e298c105805111be0af4269818502ca0bdc30390bc857b002c8428c7b10de2b640e2849b013a0af47b0844516ee296a15ec00b22a20712028c1c5143241ec4cd8fe9164627144d88a0b1b1e0a2c269888309361e9c04e827300a2439a105c0cf09a603ac8914153a63e0af476540e9814a03cc609810b00f2054c98f8501057a1424005908515f602dc065820b1b7a217442d8b09149e31ec4cd8b2301d1082e4d78a1d138626648a78cc6814b01d405283f91ca23f240f8833d043a01520a9c00b182603cc0a98611210a042c09d820b0a8641ec280850905cf307463d420b82a6421417388df04150b9e4cd8b23138a28843768adb1701082e0a98611210a2bc4105899d2132271a105c611210a2b948a18d8f26d21aac558885d05b22c24454873e82a7287c4a28a1d190e453c8c5926e81e7304c085800b061e32b40798501235e0af4284852d0a560b9c8bd820b07da05ec0a98a930982175c1a18b4f0e1d32d650b8997052226b25a7c4cf0ce22e322ebc1670512175c15984cf1719175e84285d718f621d443c8b3315161aac4a285888baf287483d8b4e87db0c3c08580f30a0214ac8bd91af041632b4005852d00f6141c53182e702ca482c1a080eb196a2a4a075c0eb01ca126a079ccad061e01d408581570bae394482883ed093a1254152901322f6015c10580b101e60d022ebc00b00ea055c187810b182614b47e4852f0a560b9c8bd820b24160d042eb8cb58d5a1c3a2ebc157068232d415a82b30bae2e3265ac00b0e1d32b6187807502160fe47288e5b1f92323e0f8917a98f7237c3644c6d8cbe285a618ca5922d64502152c0791f9207d4728849d00aa0fb41524c13821601e46098fc9235e39448be849d00e60fb41fc805d03ea04cc02a4c13a2fa2b2a607d10119b91b5670a86d524f64032601c8030dd925164f990670a8a002c4ff48998536260492389ae8eb72a2c5a64397990a26f203fc481099e134c4ac88990a1e01fc3ff8b451612206444186cd2332251203fc50f17b211d41cb8f0f1e72214403f8881110e2c245458d69233237246f6407f81862d848d1807f04f21d343d3875b0e42062c137827305c202b203fc81900fd2f6e43084751c3a3b845ec85c70ea616742c888030e4233848d1874c97b311d46558c6f0ea20c143ff8817110214a403f40878f3a2c2461d872d0d921b3427684e90c7a18ec08a8357086a01240434bad8d52071469f91b3110630a45a28a8f18221f9c25681c9016e1d444438a8b175a44242548bb50a162f3c461898b110630444918802976b27ec5d189cc975b4c0c0c08c190b224be23f3cd3f038a27ac4f789db1372263c952850b05fa2b542f3895d0fce02dc98189768f671ecc4e54bab86ba2e0e391877896e70b5c8404b41931e11d44c84b0b9c0a27ba571c28b040230a41134aa591b2206a543c84510352a169c5899094bf370c52f89590bda254252fc0c114be16443538c6f19861ffc14193a3035e25ca52fc97b0bda273a52dc8b513ea24d44c74a4992fa176c4bd4a3d93de27ec4b180c1006100fe01f8a3c8e8f00fc3a34577807e361a011c023007e15da41fc023007e20fa19dc023067502fe011803f017d28ee011803f26e5184e01f80230c25253601f80231fd91eee011803f0f751506011803f0a81171e01185c69293008c01f8d2e928b008c8f0416b804605aa4a0c03f20ad24f6011803f195924e6011803f17b51536011803f0a9924d6011803f175515b601f80230ad924c6011803f16151fce01f87f29257008c5ec4925804600fc9544009804600223cfc03f0f3d2486011803f25f5089e011803f044d2476011803f1dbd246e01f802324312446011803f1e79080601f802304012436011803f18f5242601f802317050b8e01f82e2920b00fc7eb4117804600fc08b49018046374a22dc02308b51ff6011803f0ff923f601f80231da11c4601f871091f3008c01f8e6891eb008c70648f180463752476c0231c2523a6011803f1c01239601f80231c0510ce011803f0865135e01184d686d7008c01f836a91c3008c73848dd804600fc71b472580461c92391c0230e451c76011871c8e43008c39048d98046296a445c023007e28ea3a6c023007e1d32422c03f0046300a394c023007e1ca23a1c023007e1d0a035c023007e01aa393c03f0e4d1d1601f8744809300fc0244741807e1d02418c03f14bd206e01f8bac9007008c6c6471980461c6239fc03f00461cfa3f1c03f150d1f7601f8a848f7f32144a94445888a26e235bc6b711051ece4da8c8512b11ade5a293a31e91159e4d485910d82362c64744ab8c4e113480a43cba5fa12f211ac2351e6501fe01191a319c61efa032c5fb12ed00a635c9096804f11bc2858c1e804b1ae42b34023804a216c52788e5004624f44844025804624844844023804a00a442288f5004e2cbc01188f108da1f72011c02311da21ac144891b004f0f2c47487f1004623b4013800b0e1623e44708abf11e24a9446c82b50d6d009e470884511ea24442a783cb11d200a401388f11cda201c6618065126201fa032c03f11e21fc442288f508da) (ReplayFast.packedGroup 6 0x2a405082f905f630446518a8b06d623842c2843f0c5216d201ec4cd19622b3c7e0905f007a0e0c0169290812f025c00e8295038a1c1c50082d9134e077c43a87a70e36064c608823b1af2277211dc01d052a07143838a0105b2269c0ef88750f4e1c6c0c980dd12be34547439352812f077c43a87a701ba257c4d3801d052a07143838a011172148461d851d0a4634544bc8371012d077e06e895f003a0a540e2870714020b6436685091a7630ea04bc7270eba0a2c16c87a718522d147ff871b177602b40ca8005012e24c206ec9a7003a0a540e2870714020b6445c80d302ea40244ee83c913d63d7c11d82f905f603743668e9d148a35a429088e10c5220c45b388dd111627342c6839910322d1476b40dd852a07140ba828b003a1c1c50082d910ea21ec3b587a718521ccc06e871b05061e2c1968033032606a44bc824b03bd0f2614a81c5003a1c1c50089a72012277414582d9098a0f24545842910ea1e9c7ff871b013a064c24c8e870a1232cc4e64429898a0b649bd86cc87930a2c16c88790f521b3467c8ffe852b0a5418e83c9140222e432d866513f617444c881a9134e3cd42a04295852a25e41e48a010dca38f418e8991134e3cd499c429593220a544ee83c914021b9471e84291e0a27ac5478c3b1a7e2e744378ad91642468c8de4429852a0f2450088b926ea24d44d342959a2a0f2450086e51c7a26444af89a7052a0c7479a88b90ada27ac2628afd12910f261e481ff08511a460ff8ccf03010f261e489fb0d22196c3038d210c862dea348c3c913f61b9469f89eb132210a43488d15151e0c744d38f350516393c5a88883072a30a43d285d48d23257c24fcc85134d10a6372831d12f217f44e6818107ae127c01c43c9a6ba269c33285bd0dca34fc4f58c851c9e257c44192771a2a2d145478bb4803b1aa400e89bb079207144d382fd0e6210a44fd87391b0a4d7433281ff0dd63d7c34889908e730f240e2801d1376280471e842913f6269c398895f05fa19943758855132110a6398895f134e0f240e2801d137610a464289ea885337ec4e6873908524c1239cc01d160a2774398895f1376280480489908e63007439c873113f51ce695b935c8e63233c35743c98f9227ec39c801d13761f24586895f02ea0f2438082f713d6269c7af899104761cc45008ac713b92c3695b8def21bd233e2668c588f9303c41e4c9a7161a1abc35882890e06150c00e89bb0d5236044f58c59119e257c0ba899125fe27745fc87c910321dac5a280dd07923412586c54313f64d7439c89eb003a26ec35492b70d5e257c7af899125fe17945fc89dc8e7337ec39c492f8d0224ba1c6c6fd0e0219fc18c87ec803b2e1400e838d18d61c0c5868f8d1b024b425c2c01d139a2c349a6401d871a2c344bc8abf1bde37ec4ee895f13d626444d38b85003a179c2a189fb16ba1c045c883151fcd2e164ee8c3b22923bb21c6cb0d12f20e342f389fa871b1aa44ff86b1056a26444d3895f061e0e3455f8dfb13ba30ec4f58d3f1dd90e3671e8b0d038a1ac414482b512be269c4c8838d160a27ac69f8f5f170a06a46a58283072a30a42e7888317e50e36586838d04590c3e4ff93651732365c4c881c5084e301c17b89a7061e27f47868883185237244e685fd161a25e26e4c9ff1bf2257c19c8dfb13d50c3e6cb8b99084e301c186830f01162e4c80c89f9017a25e42f081bd13f619ec2e84ba39f222e8a6c2c9ff14aa2e4c4248f47017a47ba598c9910522269a513c36500e9098603e80790ae9084638486dd0dbe08447c78dc9128a27cc5138b311622193c29b813113ca26bc6c286fb215a09841588999003a259a6c2cd8525ce15d2598c7090422289c7c78dc91b9e1b7c36e84270caa085c6f192b11661289e5ae8a269b932d7c7bd8a27a4861c02108cdcf0e121b7c36e8311144d056e108815a944f266438490ad001627fc50b86c30a12289c5048b110a6e27942378a110b32179c6e4415b801645ec0ad810c9b9f1c2436f86dd1ade0c447bb86190dfd372618389810562259a6e0c7091b3f0c447774d8f858a40347c380749b1b1e743ff4d878a8613fc69f4d838fb21d326a7c0730115351e02487d299e333c46a34d3b89a64aba549ca9307cd34e60f88cda9a5f01542bc4ccf9bce0f5c567803895d34b1438387ed15d24c6a496c4c30971173629b85cc83fb39fc0fe85cd962224b22b7c56f0b99331e0d783ec995b016c822439788c60e5a643c67b0c4d31b63699117149530ae03e81bd262d304e4fc903f13511efe3df8988969f296c03a4b23898e010257dc34d00e91efe4c387bf131d1fb62ba87ed011513d627a8970959f34ec1eb4397937a0e5c0ba81c526be002c6cd4a938f96222a531c9bd072e212c0e2800b13f1296e1db8da0944b02dc143466fa2fa126a2ebc96313f626ac287884a89eb17f44da43ed96fa30ac59341d98712109c20f81d91c550af610b9380854b0e246e2423d965e3d32105c709159e1b7429a8af282a702bc09c40f982da247207bc3851cf903a63038c6c814b2344460866f11890146052810b00a21b1c29680e3047a1402028c0a501e601d4609810b00f2002c07481530416150c0ab8161054a0af44408b09144a42142848c7b1fd201441bd849301ee03e415b803c857b002c0e2908522a10a96052810b00f2)) (q (ReplayFast.packedGroup 6 0xfe464387b123190a7e2ed90770dca34fc03685f30df9096614f82590a8a00f2194c6790df23bfa14fc29f0652096469f84e30cf2451a271c6c704b23fd469f83290dfa00f435e84450a861c1417b85c31af90a7e12c803d0a1e1e64316844506521bf412a86070e5a21dc651869f0b0235f412a829f0af9104e31686bd107621d448384e30d910ca612c803d0a8a096401e86bd088a1b1c7fa83291afa2e7443a87a710463d82194c2590f52366c20981930f5a1e64316825908261ea46cd81930f5a1e64303803d0a8e152c39286bd088a0ca46058d7c865322d40e086bd10ee21ec41e8733120e4bc40c485e507be07ec4e581a124ee1e143c4895d108a1d140ba825104560b7419447ad81be16d23d4c4130bb61c92209c2591a7e3d8402187990c0e16f40e0803d0d7a11146be862d05b2302c43a88770f4e30a441e828b10463ffc5bf87a90722182c0ee84130b3e16840fd82830342024c46c87848f53064c3cc82590c0e00f422286c707c2138c1f184e70b2616846cd85b90b6a2944212805d03ee06843c288d9012623f23d2c91d06591e4605080a91549096612c86c71b291e2e7718a6500e91c963c589ee8dfb1e2c4bb438d8e4a1e4212cc38d088a150c37e800b01a2071435784cf23ba1e943cc91cb1faa123c56582588f4b1bf400581c51ec2197c3048d7c8dfb150c69f80f10e021bf418c87ed0cfe1e6401e86bd0f16143c4f785990f4a2a3c63147a5957e47e23ccc78b13e10e36314862d071a1e2e2a78545038a002c01e438d8a8627c45d8838d1a7d1d960788d3e870f14b41c391fe8ebb0e2c827456da03215b4436475b9b3a3ab42638c6d0eb6336c29a852d0dae07c419e8c691bb20fd469784b88eb736746368ead203241921d9c3b319e91ce6057849e8e63332c1d8856924911a3e83385ef231d15b675690190c864a7c2d9838b07062bcc8c48c691c8e083466d449f85622a5221fcc5f00e910de2c881598c72318a0a8c05114c103f60a8815901f907ae223894f0aea055c07e41b79dd615d20cac66b111500f600e803d23dd03566088b450eb500f60ca81c5036e273493b895f086e00f44dd80d513ba269c80389eb099230dc1d884bd25d212e40b081d50af211548204195832a06dc4e6927712be00f44dd80d513ba1b9486b89eb13224bd44d3403d832a4cc401e419581aa30ec01e40d581aa07ac0ca8990879333dc7cb4195803a10fc4fd819513d627e424f89bb056617c41e4449f934e00744fc80d3007a22e464281c50e0e010c5008a5513fa237c60585210a461eb42c98875033e06643a8892b1035065601e85091bce13146408a01013a065421bc43f13f5065645c86b5134e0a2415989bb126a3ffc0e287a7008621d452a8c0a807b06544ee803d03d72afc0db89cc807b06544ee803d1402379c383870d13d607144dd849f01ab34544af403d832a27744c8803d10f22a2c06a89bb05661c2c1e48b071a7e30b206ac19513ba264400e843f13f600f443d873310f22a2c43b883d10ea1e9c68a895f13f218e436388b9063a0b6415081750e261f84196804304a2094c4fe8607134e03542c98bbd153e0bec0cc81eb1abe23843cc8ca1086e01aa21fc01d0bb627e2214c4190c3d0f263548bf90d690c3e2628f97113e14fa0efcad916ed06560ca895f036e49dc4e641b7803a1d920cac991014e00744fc81b7139a37c45708817032a32cc4dd4195803a27e405381b7139a37c40ef81951401077e354870d061d06de0db8a01174a06dc50080a7003a27e44dd82a103be1fc43fd8ae1149e1dc457b8733102e3d3c1e489eb134e0a840538f5506720c7c60643c993760a8445c90d71f9605d44d38f350e76163c5b988e083bf26ec15081b714020f0c053801d13f2070445c8ba9090e27ac35190d7124205d479a87c51032220c2c78cbf0dd506de05381951752121c4f586a3186e0a2415987bd05b226ea0cacc1110ea00f600e89f90c7220747ac81c5161e26ea00ec5a3003a00f44dd870b0e1a071471e8a01032a277461d81df056626440db8f1b186e257c4f58d3f17520cec3748ae1052b205c34741b7807a26ec0ef8991003a1c340ca8c3b13ba28043858e3d038a22e40db8f0512be4dd44d3828f0f7a0b8416f8f9d103221d44418fcb01ea37f440d884504770c0c75241dfa5ae4d4a0dbc01d007a26ec3858d3f13d61c340ca8c3b13ba280471e89cd251630b20cac01d007a26ec386870b14e6065426290ed038a27ac3568f030076257c4c89195151a06dc4d38f5f13fa48941478faf035231720dbc01d007a26ec386870b14e6065426290ed232a1ab4781803b151a26442b989eb12be071403a89a7019e0e0c14785b31dca484c5138395076a400c04582f7020a05e40b24195807a26ec06ecb43232900f64c8801d052a07143838a01063a00f452a80dd13ba30ec49f819524ee010c78289cd13f6037c4f58b1d036e3d820cac295038a0c7401e8a55260a27349b08bcd0cf232a206ec295038a00f452a9195012f010c3e3403d803a0a540e2870714020b644d3828b01ba257c04b89eb099a32c44bc8255032a10a443a887b0f4e1ccc7ff832d013a059c01e4195803a0a540e280dd12be025c4f584cd196225e412a89a705161c1c50082d91172277461d8b9d16de06fc2e1887510ee21e40c981950336) (ReplayFast.packedGroup 6 0x16541d2932881131474440888716122a2c616808881ab181c6298c7a80bf033c0b2401b80be006c06a41df930e2e744cf41af9aba3c8206ac1c50902003c01e85490d8e201428e86a925ae239c97980d501a6292414690bb0bb619940d78cc718aa22f462b86e9179618f431d82e1110e0c0c182857711c23a2206ac54908de14747e18dc3014e2e9c00981e725121ef43f88ae1040a0b8456c88170f51006e363873703be017c0e286c70902201414f801b01a23a6c1d783ab01aa1ba432d83d70ba1035624081c503be034401e829f0a3a220413d8b0909aa2ff406a89ec83bf4b5c02fc1df0f8e071424080d1007a152402f86c7100a49dc13d8b750dd1006e28e84810d8e006a0efc7c7038a1204068803d0a9211bc395805f0d8e201428e81df063a239c5c58bf717b6171c7e18a0509aa1a842d488171699077e3e3872b24ee077a3e3c48101a200f4395805f0f8e1fb44418c11254a49dc7e147ed8f8e071424080d1007a152436391b5056630da3e4c30712ad1f1e36387368e571204068927700be00f43e382b3186e254c4c7872b132509ee4418881168a2c2413d47c7807a49dc0e2851d052b15244a98987152e26220efc6c7090220140e2851d053e077a02fd2770d8e120440281c50a3a017c3898dfb053e1efc0efcd89173a40248ba886f03be257202fd277038a1b1c240880500be132414f831d052a1ed64a9898f130e3f6c3ff92ea852b168c28e87b512aa269419d8fdb052a22323dac5a30a3a1ed405380a912ba0cec7ed888d1ac6468c40b866b09ae16223dac51d0f6a257423685c717a51ed628e8eed051e3e7445a87bd1032220c67182df0f53468c0b547998086125a3c5cb8302051be6068803c8a73254c4c5898d1326142c55a8a78830b25644ad8961269e142c93040dd825a0612026c9a10bca26aa01ac7f10f4636da00ec0dd006a279c0268a0b003a288437c87371426003c29c8ac300791cde49487131bf51be601a80d1003a28844fa8035218a037440289e7009a282c01e87b51876470c50989b10d4220dc975839512d22f2426a80d50dd11a863ff8b4515c2220c49e848681ab220c06a88868b8722043ce88831822145c243811309d9157e2af80efa346222a06ec03501a2007401e89d7006a013450589e718763114077403581ba00d426285c327262cb201ac04d14161a844c18035056621ac941403581ba00d2350c04d0be6282a2e1c04d25dd0a8626b858c82df025427640dd89a61abc781801d0e25013602680dd003a3fa402680dd003a05bc509871318b101360269073136200741508e3d007a288406e89f5009a275c2be80ef1e0625a44cd8529051e030440380311986196c9bb82828afb206440a8b4515b2355c6928f68854303440b78a131e06013401d82a105662a341adc0f30f150a868ca80d082df01340b740dd81ba034402689d701ba0a847828969003a279c01e80ef10323044952899a854301341ad40ef9876408c61640dd898a0374262801d220d013600e804d1bf6132402f8712809b007433489b113ea4b5c93b8969018201343ff8ae101a230ec915405f96864b5a01acfe9003b002c01e801d01de26c401a8a7f13ea11d4150805f24ee2c3c4b48c4b13890a862848e65187500d6077801d0992378400e8dfb0e162714264805f196225a495d80351335017e02f92ce81df282c938805f803a017c93b849714aa286470780ef0541125e00586790ba2173c1d783ab07af007c80a40ef803a03bc707405f87ae1c2c95d8969138a00744cd805f010600d45e6408387623b2c81e8e3f0dea43ec01c405f92d227d402f86790105017e00e800b00be30ec267803d13ea11d44b48a55136214a46f087ff230631ba041c99b001600f42e885cf03520e5404189b080bf002c1eb870b00bd0f5e00e800b157e37ec61d89e714fe27d424b896907ae26c224bcdef00390f5e776899a878f19e49864097812e3dac6789036812f002c1878f9700b61064928861f220619fc8e6808b01962aaa00ec9d7012e260c00e916086b7260c04bc5fd13ad007604b8f0512d200744f3800b18762c3c01e899b254a2b8440b9280812f002c01e801d13ce11bc4eb8c3b14fe025c63e90ee812f27d4005803d003a279c4eb8c3b00862f3c40c8c1117de0d9c1ad401d961e025c0218dcd0039025e005803d078e27d423a8a7f21de284c3ff8097109e28621e3c4c51a2a40d21adc80b078d0a86005803d13ce11bc61d89831336233478d89b1138a0a345e68a7f13ea36cc6e283672096496c3fa87f10ff60d6c2d08a4f165e1e6c57b8bbb09d20f7c1b8893081df2d9c1c4886b07ae133c565803901de3c4424b4035854207041e1800b007a30ec4f3846f1742029c95285470a963c643fd80350e661cdc4d8873b10890f1e005803d133629544eb85fd0bca260c5098b0f1b9a007461d89e708de0f1c7828dd725c10f1e005803d08de275c2fe8983161e29fc4fa8c2d219220644b48c1117de0f1c350401d8016007468a8b4f13ea11d4662441784c21c1214fc29f169209642a188c6853f09642a1829f118e34fa14fc259053e0acc271867110d6345401d87ef1f92150c20b91b8853f002c0e284e3232a0a7c83c44e384b2150c9888d3f038a138c1c98bb089c741e43728d3f0a8603448e581f109c6176c83b44e380ea)))) (q (q (ReplayFast.packedGroup 6 0x14740ac40418072006c005803d0d7a0a7c02080d3010e2e2c07d899509b2264a07dc6bd08de147407d887510de21e46088b450f362a2c3a984e9185a1d4409ece6d1c4209b41e240fb8d7a14745ce8bfd140a22f491e813c810f021c4c7803900820a7c00d800b007a03ec4dc82d909aa272c116d27726c103ee01c801b1e362c3c86f40878b46010401c829f0036002c01e86bd08de147424086c701f608b44608329137e3c6c4e88c2d1032205c5a280871cd908b607d8041053e006c005803d247a168c069801b001600f4194813d11523c6c456413d8d7a11bc28e813d15c22c243ce8c8b090a3a7407a84e906a206766a38378827b1af4237851d0ffe205c09e84871822051e43a8ce31d3a487209ec51d102e1ffc054921d05be04f207dc0410072006c005803d132a48f44c592772705010601c829f0036147402080fb130e26544c7879725d603046c4880719862c3c4b6829918e103ee020848100720a7c00d800b007a1af4237851d014e4a943f887fb18222cbc3cd8af710ea44442748b9d07ba2d8c38580fb261a31ac958819d25d625bc0a385e1135106764d28c0d05a6378c11a8054828f002c01e846f25d62cf4885839514de01ca07dc01b001600f402092a50fe22cbc14f84810a3a1af46088875173a2c3c5b14089982627b2020c0390036002c01e86bd08de258c02089610b221d4443a8bfc808301044a98039053e006c005803d0d7a14745878bd11b122e7416c8b6f028e16a2020ca670073006c005803d0d7a1474240804101120a7c07d8039045a4e346c491cf252625540ce8950845b006c385822d0072006c3cc88df01f601042408089053e002c01e86bd08de1474499887510f230445a28a8b090a16141b384591df20e547c2895d254a263a116c0890082120489640398112105c240801b0e1608b402080fb00720a7c005803d0a3a10d457088170b0a1164255cb9500e910d635e87b50b4611bc28e8485254a0d9c4ae85b31fb618a43ff8817078a31fa20bc5a301f60104044829f0036002c01e851d271a3624194c2d9027903ee020848101120a7c00d800b007a1af4237851d01f6168c5878d890f6a4a4c5ce895d10ea21e46088b4515160f143a840fb8036010c020848101120a7c005803d0d7a11bc28e80fb1b12473c63d887510f230443d38a8b090e121491c8c3512a6246c41140fb961e006a044c0410036002c01e86bd08de022402180fb11be0854587851d0d8e375c580848526b2473a10acdfb09920ec425c86f523c903ee044801b161e010c020800b007a11bc28e84810d8e373403a80ed076e0d943428367203a121405b87fb18221dc443a8fbb22ad022600d80890e163e8a044c089003603ec33c8329096a173a07dc041007230e407d84f521ee1474231922f1f7621e454585fd18c2254207dcfa300350226666804180824e7402092770082006c37c86050d061a140458e9b075601ca020c01b0df2002c02080430cf2345c2e8808901da47349a384aa8113105c0de40418036085438585bd001600f435e846f0a3a12040208f05053e022429c8fdb0ffe205c61688ad136a262c4e98b9d1fb218b4449886f1c6631fc3cd8404811316f435e846f0016147446f8c7b01f62c04330926710f2022421a835715161d5c61690a280831be424080410df62de48248b8c8df7006c302c4171dfd010600d86850c0a006c26680408c0b4b445c642158df2006c37f92b71b021c0495881570c0a0ad41a48345042a2e1a330c4810d7a11bc005851d0d8e03ec33083950b9e19e446f8c7b24ce31fc43a8879086a30445a28a8b12460f1237cc01b0df21bdc39592770df51cae00d86f90dee002c01e86bd08de14743958f05053e173c1ca80fb0a723f6c3ff8f4a8a730a7c00d870b1372272c4c782d90a7103ee24086c701f61982395c01b0df21bdc37dc2430ba11be600d80f100361bec98692b71bde006c7d1860598b22e322d4c6bd08de120443a8c1117d249f468045398036002c01e84d58a3a4b24790413d8d7a11bc28e8f2118a221d4437887918221e6c5458487090a13a4276840f185a0d4409e83790f9a1dcc13d43c59cda2c6c1e2884c886f1af416c909b086e26fa204c6bd26921dba1ebc5391311051e0c987ac811311bc43a886f10f230443cd8a8b090e13b461a8f7d012a02aa00dc4810df214740e2808911022c2440e86c7090220142a4846f0f3a13a420486cd040e13b408a88871516006c2d1814700320d4402487d3185a0de20a3c089110630442378bf08113006c044846f0a3a051c3148ef0828f07142a486c7090220148d186e90dda11bc28e876f24ce21bc21c879b09da051c4458775090e09ee04a8bea811307142a4846f0d8e1204402851d0fe230443cd8875103a1b3410384ed022a18a4274840907ba1bb437491a3028e196c30284390c3e46a200dc01b1a8600f404481c50a9211bc3638481100a14741eb8883110e3044545827b22c50f5e0e285490d8e120440286e90a3a15243328bae84f729e453d40899a8600f400d81c50a921b1c240880501121ba48d1827b0a3a1b3440e82070cd62ff407a89a91326358c6b4918084f707142a486c70902201404491a30dd21bb428e85bd08de21d4437887918221e6c54584ed185a19ac0a389cf13161d342f9863914ee1f644b98c631e0a) (q (ReplayFast.packedGroup 6 0xc0412787330f49013637c8955001e002c0218b0f134e43444cf850f1c7500ae00786f912aa00ac4d9800b0086085458789a71342267c0ba8463009a26c4868850f193a261a026c00f005626cc10a89a103fe4c9a015c6e51d46268c00d89b100562e944cf402b8dca261c37c895502ea3a8c4d1801b136207fc4d480a70056268423183730df62bd2015c9a3003626c40ff89a9001e070437c8955114a0f0c26483b1124212e440c85430df630d2007c04d017e142400786f903be0c3c55f84cf1cca261c1d089b10cc200aa1d0c5091cca26944d5870713660e844d3934b0acd0e8626786f901c6388c73b83f71c9614040288574861f1be44aa81df134a3d844cf8175135626842318ba30e561634351800b102a26cc56c91b283bf02fc284800f0df2379c18783c8817f02fc1d081de861f003c26289b10df221ac4c3802b00161984713838903b20c3a1d0c3a1001e1be4159867710d63d844d289a118fa42321d0c0bf136200a400789ab07420acc43589a10cee3d849a58dbb001626ca33bc2b3160e003a1d0c0bf03bf26c400783a1053e131433b89a1133e02fc4d880290df225547e981de8cef267c014800f0df221ac144898700560b6433087bd013a38e21d0c6f912aa267c0ba80bf136200a462882d9130d02fe00786f912aa379c7b080bf0d464d2c0058a6b1366267c7de91b2817f02fc026c00f056621ac02640bf930e1be44aa800f1bce26947b089ab114a267c5e881750b12206440a87a7168a2b6484684ad09522afc26783a1073e1c1c4d9904d0cee00f433480bf1cee26a404e88b6801f1be44aa89a3001e006c4d389b108de487c39b899f0ece26844c38ba10a92435c7b047679346003c4d3921f0e6e267c23786f912aa32cc40c8c1124711cde4d1801b174a26c2395cf61134a4d2c5d146f98df2134c39b86b48df31be44d1801b136234644d0872b0e0e26cc3b38b79134a03444d3921f0afa2f3a3b3c9b3134626ac00789a7243e3af442c472b8d621be64d1801b13621be43838def0e551be64d1801b13620adc4b786f91342039c3b347378e6e0adc7cd47678be626a239bc2b725ae1cae15b90308df7034490f46f98bfa25ba330c99f12aa05d400589a70a1e006c4d189a917fa21e454588e7157e020c7b085888c6b28744d8881f12d106764f2846f109d0006002800103391816559890085bb0b7488c45e1852e21745a3827110ce1ccc42d8a4f1e3a47ac3f08741012639822d4c539140a002c4fd89e10b52142c00d872514262ebc3839207218516a64f0801b14261c1c29c8a0500a6430a29cc9bf001614e44f093550036284c38385a912c64adc98090de8b53006c50987070b5237ec0ff87e88b53002c4fd850b0e4a2e844ca4539937e16a44b18fc5001627ec509850f0a7116a668a873d21bd14e650981750036278429c858919660a7c4e884c51bc114e600589fb0d7a205c5848b9d132913d62a2858889b32c44057849a896b284c80b876e886f0f7c28984e8886b2194545885b15b23cb2015c1c50d721b1c01082d90036448c1448435005610dc2a1829f0eda12e221bc01b00420b640e286b9086a10dc44188810f4e2c2444d85091a62126221bc01b00420b640e286b9086a2dc44aa817518a214242878499092a00f4725917d1e5d10d6007895b13464d5c48f402b838a1ae4010802b053e10fc284889b10de21e456c8a8b16e230d44aa4417834638aa204c5210c69008658989bf0d8e10244e3800b007a4ec4010801b136e133c26289b5053e2f0c4dc40218d8e10244e3800b276200f44df801b136e105c14f89b9178626d4732838916ce2b2c0108f10882f10244e38417137e006c4db83891949105e00d89b700161b1c24a90cf061d1026363801b136e26fc3728b1314e63292194cabd1aad08b676d893482b311b44c740fb932e029c4b24091a6320242043c09305010106030861f10a6079201cc98f13da25dc52389b8803700e400d89950082021c2668cb10ecd021e020802b003600e4847401b808200e400d80870e162c3c6fd90de810f010401c822d010e13345aa4087845a03ec043801b001600f435e846f0a3a12040ac8409065221d2204c6bd0a3a2e74652422d81f6021c02080390036002c01e86bd08de14742408c37051208b415c81c102b20ca443a8b9d1ad21b244548957060e079c31d8746865300e400d800b007a1af4237851d090230443d38751254a4a6c411859903261eb44b2415983be2d9491c40fb810e010401c80fb137e40244b184cd19624d8207dc0410072006c005803d08de1b1c76393331a6e304443a88ea810f006c005803d0072010425080fb02b21c2c20486bd08de147419489ab137e10dc14580870b4e2dba194c01b001600f401c8041094203ec0ac870b06521022043c01b0016021c01e44098d7a11bc28e8a05117a26a44de8409051606fc804887510de21ec0508c290ea21e6c399859b0b3a1c743908777082e13b413d813f05f640ca20bc7610a8e152c14cc88b01923b0a0acc01b001600f414c841702b241fa20bcdfb00810d465a9892f27310ca600d800b007a0566237851d0b221af40ac4299808203ec01c801b001600f435e846f0a3a28145fe85f10c7221d44e88c63182241b469b9333240e4dfc4df40fb8072006c005803d246e264c043c6bd08de) (ReplayFast.packedGroup 6 0x16ca15fc72313f61fb415f803d13fe10740e68a030ae21aac42d8a4f13d6055c0b185430cf2173c2e883950352191c26489dd05623b8c69085b920263e9215fc6e50ae6072c7048543007a1c8c4fd89ff057e216c56c86e90cb62d6c3e342bf807a1c8c4fd899113fe31d42a0939d12bd07360e685790e464d0c4fd41cd8e4627ec0e6803d13fe47343428f9316b625e42ff89cc839b4ac40e68574846b0d9c51341cd88a21c8c2e789fa83971c8c4fd87a90ba627ac3f68805046a055c0b1807b0f560bac03a83b70baa4c7494f81cb039a0d0211ac7a9100a055c0b1872313f6174c4f5803d13fe0bac02a823500ea0afc1db8b690f8d201639189fb0f52174c4f587ab0af20ee492447f58bf625e23f6c9f90f7700f42f789fe8f573e3c8e645d3807a27fc03b87a9094215cc39187090ba60bdc37f92b1027600f44ff8991134e0a4435588651516216c597885d15c21eac18e81d50eda277428492eb25461eea2e9c5d30fd300f42fd89fe8ba71ea425085731322269c01e89ff05221aac42d8a4f23d63d7c38489790562174c37f92b102f60bac56945d38e4627ec2508573134e00f44ff899105221aac42d8a4f04fe06a418a86690aea11442e947a9934e00f44ff87a900ee1c8c4fd803d13fe1f360e787c78bf227323d4c7ab007a27fc4c8872313f60a44355885b15b21eb45018bed13fa219454587a913d60c6c597885d15c20bac18e89dd25d64a8c2f789f91c8e14243ddc5f921491ed62bb858c846b08d41a047ab883a1c8c4fd85430f5a34fc3d58ccb0a811eae39189fb0a861eb469f8a030f5627f472689a713ba00f44ff89910d56216c5278ad910ba2d1c57085530aaa22e4459888b0e9a1d8c3da86a50b42167c95388e90e3a0284887820304e11ed63e589dd1a1e2d1c2a985550a9e150c45c8f2518de11c447a87b501a6032414082830dce22fa3dac9dd0e4627ec4c8803d12be12ec94380b7030e0a0a3d6c7091f1e2d7496647ab8a861c8c4fd87ad0f56280a3d6c70919711eae6a685430f53269c39189fb007a27fc4c890270522130405b86ab10b6293c14187a5835217523ccc311246631aa3cbc2eb0e120c4463586ff14e24ac20adc2eb1d5a1c241888add0dba336c29a853702b51dfe6c1843a8edb1c2481c47679ac6269a2a8c4d70b1d00b62a8802c8e6f134421f472b85be15da391c03d0bc627fa37dc92b0f091be620e84108cef115487f85788a83273401e85f913fd070e16c81c30a8119a622a824702c6022a330c47918dd183e02c838b1f9d15f60f981f111e6022c6e880748acf3f944d3455b861a48b2292c63b150d13264d38f5f0505107601e8b3113fd104601e86ab13fd0f2617d888a87431c5c77743918e461dfa1c3c52505461e4c3558411261621721b9c9f900162832156c6ab10b61ae4590913f150d069e0e789e9055a069c6798372834f069c5ad83b10baa091498f919286e726cc4b589f70182267405381c5143e0cdc01a8a4f165e0dca156c99d039e25ac0e28a1f066e280c52982ac86e70a0c55c84ae855b073c4f481c5143e142c610406f855a0c6403742ad9f260c6403842a5803600720e7c07507120a942dc83ab055a073c2ea41d7868a075c1a3435b90ea21bc6148ad90dda4cfa187c5431a7e3f24307430ba68e07d2156c38916ce2e548b68443256508ae3558bff1e9905464328a8b086a37f43dd414383e6022a014c00f135e00a40a184d10986255405d885b02a102ee7b0800b269626944aa89a7135a1b0c00789af017626c432988751666054205dc955001e26bc00589a7165e3ce405d855b1e9a2a6c1e189ad0d861b94452830f0e12267c1568dbd02ea301443288670a1214442868a8b0e66336448e832b065a0b4c37086290616198c11592f1218e0772185c06b06150c3e00589a7135a1b0c5f389ad0b2626a41c48b6715963c1c588913917a9077e70f8663111507563848ac6805300a42688142809b19e42e74029809a26ac7b2804d1356002c4aa89a703aa217458490f900522d9a0eac00f02a226ba026c955009a25bc00589a7001e26bc33c814323fa26942e783951e9a1e04432815198ea261a0a1c00f21d226ba05fd17d1505013600785fb135d00a631486430ede26c2007c0291356003c0a1402b90d6337c55f4029801e37dc818800f801e01344d080bf10d6133c0148a6100f60cbc20e81d50ba900a601489b1009a268405f8abf0e0e26cc00786f912aa00ac4d28ba502a2269c360934b099e37844d48f610b7a22944d6860722a200c4441888101762d147678d0f1aae0aec1c8415182a2038a05fc987134600a44d88ba5133e00ac4d28f610df2255437d8ef2809b1be44aa802913622e944cf817500563d84231858d1032304402689a3234a1bec91c404d80563d8437c8955134a118c007802913622e944cf81750b1a205456c9327009a1c1c4d9857d1f5e00f44d686d5070d013601489b1158e4c9a014c029135233ec00d89a30d8e1be44358abf0566198438940298036268c0148669134100a600d89a3001e261c37c802b134a3d841e18463007601344d9802905662a340ef8c2d0afa02fc01e41df8a1e0d6c01e40f39dc628fc03a40bf902a2b6444680f30c0e022c1c987aa8053118c4c3802912aa22944cf8bd102ea0b642c68c511b56205441085210a46))) (q (q (ReplayFast.packedGroup 6 0x1884312868b07ba0d8c2748475168226e414587a507d9143667781c50d821bb44438a8b11021e744418c290f4e0d3400791ff1c8e04e40a9809d17a214343df827104e6080c39186270cb6100c795472387ba13a423a8f2a8e23055486984d303051436087813902a602745e89341158a0a043df850d04e222dc13982030e821c8406180b912b90d6e16486f70cc2000400e86bd06b6189c312865b0d0618a418c81c5046621f4440435b80ea0b2437b866100020bdc1f7836107ea0c5c45d81c5003a1af426984e317a21bb41ad88870ede2a2c31486210a1e1efc32d8f2b2332100a18bc319062e003237cc1bf00411bde03a8311038a406400e855b0cc200041fa82c90c4e189432d86291f051b56262911e8d0740dc78a46618cc219a62ad8f5d07ee3f24283866910d11986028800b1e2a376c4098fc88807152423a86c11ed2221c3c184e909da2a2c441876b006242ac2c485850222364c201877310350bd66b682f505a117fe4f689db123232244e5432986523cea2f0c46f0a162e844b18a05175e17cc93b897c864f05b418083268ba712547d6849c8b7714246cb88490db61b7c600800f09c2181c35480ef0d8208cc4418c29157e10fc5c692b72682159e2f887b2887f0bf458042a39fee0a8c07785490002150c36a86e119261402151c76d0e0e270a0b1c91d05160cb439d82d5150d03be0e28a1e80ef0f8c1ef8aa4807b336c21f4001800207d472681631402264403b885d168e03bc4dd803d13fe0a8c3dd89f90c861c548328ac105a6403413784230a83064c721441d85461fe20fac1f50fd9104616b827083eb058c50081f50c861c8c2e989fa83eb07d439189fa859b1b84169875d201907d601e89ff02c628043f4897903ea19343278b11201a17e44e6806f059a1a0c3428d13126d0b367c98d6d05a201d40828801011507d607789bb007a27fc4c8816314021fa44bc807710ba2d1c15185b30b6a064c0d1826f03ea0b4c2f08f090dc1058e4c880010d8e38f4489841d007a27fc07789bb11720b6435582cd0a3a148c29081630d8e0b3461d850901de26ec16c841d007a27fc355885d168e09c404e89fb007a27fc2f485dd139a2f544fc42cd859a000401e89ff0d8e38f448986790bc627ea166c0ef13760b64000841d007a27fc66e86ab10ba2c247ac82050c522d1c13888670e66216c5278ae10d8e38f445c82cd08220bdc18c903316e60c943f089a7126e05b46998f81010e10ac793836b108a3692208c00101de00f43638d351c790b3600088af122502fe3308710800303bc000899100ee216c56c80bf1e6a1baa05fc00126d600040778f35134e000407789bb132201dc42d8ad90dda150c5b089eb149e2b5405b938880ef00f44ff80ef170226ea000c991007a27fc00085a300ed0006501872313f602fc5008567059a27e401e89ff0f9a27e4588810f0c8627f401e89ff01de26ec151841110ba2d1c4d380010e36064c2fc8c83139911ce382865b0d3d000601e89ff13ba03bc4dd82a308222194545885b149e218c65189a705aa0004230851b0b1e0c7c1918f8112161a7a000c9dd007a27fc07789bb0546104442d8a4f10ba2b844d388b9103601d41a6800111b22f1c54783b708e625e42ea90fd0352340c80e4473807a27fc0e085f9273e2732000c0a108e612242fc8000859b00f44ff80ef13760a8c39189fb13f2280c05f8a01082221745a388b90bfe100416689dd0dee0b542a085ba8def00f44ff80ef13760a8c208885d168e269c38d81930b690b3602d8cdb07160b3437045ff81de26ec01e89ff054610442e981f510ba2d1c80686e10bc21f3496c45e18dc21b747bb83170dee178403a45678e4627ec4fc8a03017e280431485670ba627f4318862f0b7703bc4dd803d13fe174c151841110ba2d1c0fa85bb00ea17845e28f9316b62e222f0c5cf10020d7c0458a8306320b4c02a87048b7727f401e89ff01de26ec151841110ca2cfc42e8b4711721a0c342808b00e60d3439a89dd1bca1d043908bc7151e0edc8e684c1016e032c556895e83eb17840fa85bb00b6015c17686830dc2022c96c873500e517865e28e9920d245ba2ddc5cf03ea08349be85ba8ba719e476a85cf1a4237622b3c6290ace27f433c8ed500ea0d8c2e7456793f218a407789bb007a27fc15188b90c6218bc208885d168e15046ef89dc8a83001400182a31bca37fc74b8924857f3d1c36982be89931b8415fcd390c41058e33c89a71772178205fc16301de26ec16c803d13fe0a8c37c885d16122d1c5228629017e01da0e5cb091ee9058e363803d13fe03bc4dd8c3b094d03be01e89ff0e4627ec0e58a01083a1aac42e8b0901de27f4489862d0bf224cc4e681cf00ed03be39189fb02c607340e58e3d140200f44ff841d0d5621745848e9f01de280c2aa81cb1402264401e89ff083a1aac42e8b091c7a3a7442d8ad9114e35a445c88310ace222a077c1cb007a27fc20e86ab1c7a280c42d8ad90ece00f40e58a0113fe38f420e86ab10b62b6450191a3132221745848e9d1ad2219454588b901de238441885210b0907361888d1681df072c01e89ff083a1aac42d8ad9140638f445380ee82c700f44ff87f50e4627ec0e58a01007a27fc20e81cd0d56217458487ed02c6057403c82bf13fa244c3168d5312660b4c1688ee31ada) (ReplayFast.packedGroup 6 0x1dbc380886f038a2b64572409780761ab40f28b8c80bf010430b8039059e016c32d823f001e015c76e805f020a00042699037038a34fc32c86c120321ba44418b450ace022201cc041047e01d401c861905a208747ca8a69012e0dfc1c18658812f127424a81331f5900e611f80750072025c06e849b093a037c26980ce81bf037c7a340dd86fe037402e40cf899e30c4000801d0d7a016c27180cf0082196c11f8509091e14fc2d983ef2206289c22983bf0cf20714070816718ee1ba204bc23f008201d4618800100720d3402d800f013a02c426980eb003a138c04b86bd025a07c430e805d08020dfc51384950b66142408a867911ae1be49794115872a196c78181c5001e11d400e86bd0d522b94441888118aa315c5a287510f3a081c84d84b309da165c0e480c3022a2a92096c2d10c4a2abc1b08494812f016c4c7823f09a603ac00e8041001e00047fa80970d7a19e446b86f881d73d1c53a80df8dae341c66d409780020714360805b1a7e010432d823f003a3fd462b86e905a622041688b0903e22ff402e89ed06fe16ca01cc23f008201d402d8039026604d4057812d05a2334437080cf03e6187404b837b0706124406f40e5964e0a0c92b89b881bf037c070c01d09c6000435e865b001e07142b98165001a19ec3748a3d17161adc1e74097847e010402d8a27113e114c26783bf011619e41d34039847e010403a803906c218747bb849c8073015c11f804100ea016c007862522060d6c1628001012e133c269803b01c233bc76a90370cfe00741df86bd09c636841b28857091e04e40ab81790e02098c35681e50071038602d823f008201d404b84d3019e18941ad8001058a440c32d800f038a15cc69f80e10dc204e424e801d02ce0e0c072817915ca096c44340e5803a071436084d30cb600340c1867b063a2e2c03fc07f006103862478131144e0594229800c812f08fc02080750c4a0d6c000910300ae016c32d889f093219bc1bd850919b604c400e84e30d7a025c06f81c50ae60594006867b0dd22f7c1e740dfa06e136c357409780b6033c68a8b8c80b7010404b805b00ea131444f836106be2cb488184bd09723e9c68d80cb08aa15e202dc075012e016c02e86d501be01041bf83ef144e0ecc8818e5b01620edc04580cb15563cfc33b40df80ea0fbc89b405b812e131402d849501bb45fc03a405b847e131404b80dd05da07c402d807514b214fa06ec1f105a201d419e8a5906c60f2a04bc4c5008208fc00780dd0c32185c600807505a2017c02e8a4b1dca085c00e80df0a120384513849b07520edc04e8e4b012e32b40e292f309ee1ae455586f901d64482070c4c506be12e427b8cac81bf131424a8c8106be392c25e84b901ca038479f924d0d65017e02b8f771ed9010616581f100ea0104262805f01ba017444f837b07060d7c59680af1cf2336c7b540dd884e453202fc61f146e0fbc44f805c80830b2c16782c500ea08fc1ad81f303e21434020861f146e16cc1f7836307ea018402e800d113e133c26980cf09920074271805f0ae60594098812d0939017e000801d0d7a00ec00786ff0d5a098c0f285cf007300e49ca84750042297c2eb404185960b3c03a823f06b607cc06f800d00820d7c06e8a4d057e292c2b9849d03b604b402f40dd80ea01041af82cb03e6037c006850d059e08fc1ad81f1076a127424a84cf09a60efc06780b101ba059402c85730086095c32c43b580ea01041af82cb03e6037c00682cf047e0d6c0f884270852017426784d302620efc06781650ae6010c12b925080830b2c30d80751b420d941bd80411ed50e9e2b9816484b72a2c5a5404180ea0b2c30d8da103e20d941bf805d06f607cc06f800d0a1a0b3c11f835b149a3d1c15f857303b6033c01d8165025a126435680411d3643320edc4d314e9037e06f86290a1a01d416581f1047e003c0ed835f08a20ed424e87050a12336c0e2801d09c6330401041db8596186c03a823f06b636841b2837b06fe076c3638f6a83b7007452685732169037e165861b0a1a01d411f835b03e607c406f8a4d1e8e0afc3218a4b0c92098c2b98061015e076c1b2845706f611aa0edc3a706be0ed401d8495112a1ab40ed90cc81bf0b2c30d86290a1a01d411f835b001e007444b8ce7144e1c141da81c501be096c25292f28a1b0b2c1678075047e0d6c0f99019261a15cc28684d3019e188c24880b100b204b40b2808b07ea187c51383b501be21fa311c23f059607c41ad80750a1a134c067930d0ae60b3c0f98623093a198430f83ef07ea017493c800c8cc308fc311849d059607c41ad80750a1a134c067930d0ae6406416781f30c36109c513805d0262059404583b501be4942311c0752032225a286d019112e10a624a88bb084e10a203fc6bd018201fc4a9441988ea492c256435b83e607c40288fc901160b3c77542cb8596488403a42cb86b60b2c11f80750c4e0d8424a84d31ee50d6e11f8f7708321884525853e85970d6c1658419884e106431142cb847e0d6c7bb82ca86b7126424e84cf22fa2cd2165c0751dea225c29f849c847f0b2c11f42c1931617f44b6423f8cc21bdc03a82c9047e3394341862706c60fd476583170af108fe03a82c905821bdc330800105ee003c1ad8f4719de34fc0e293370d821bb4440879d0e22143428486d3047e)) (q (ReplayFast.packedGroup 6 0x6fc43a886f10f221ec5b78c29105e1e6c545873300862784686810d010e0bdc05685430a8e1c143a6888b0cb61f643ba827b01260454352847b0fba172c2f2843a822b1d44278818b06ba1c82049cc2905161af423e80930ea2170414140ad815a11f40b740ad851604940568ca102ea118422e8162815b0454056412582e6162c34e832c822b1d5c4618844810f26dc4c6828b0d0e2dcc04387e1015a1d64064410d827e0bec6b340438326010c33c9159079a277a06ec113012a062c1ae872111b21ddc3ab827b015a0bec3f0405f801a007400d8039136e22c406880010d7a30ec0078a8f09c6276c4c68b9d05b20a2c0df887510de2dbc61487510f362eec0c584ed09d202545d5827a80b7003400e801b007226dc06880010d7a30ec00781c526ae2dc44408b09173a2632006c03901a2000402d810d038a1b0406e800d1732017c09286e1017a04544418887151601d465780d1185200040e286c1001e1aa494a812d26ce26fc6168751136a16443488c18825b00040758c9b08de461c9aa4125801a363a08ad1b30dd23d4c32d8075037a40b2086c70706a1017e3548543021a017c077410d807203442a4800081bb016c250800d173200e40688001001e142404b86e110920b4c177900d0e0e10040e286c105fa0374375865b058a3bd206ec09711121ccc4418c290f4e0bf4288850b11622634343828b1e3a2aa4138832710621d8473d405b801a2e6401c80d10002003c06e805b0a121b8442482d30e0e0714360809705fa2dc44448733021a41c419282550a1625d2086c1c1000224640078a8f038a1b0404b8b7111062d1461484ad0186031435481c911121ccc3d3850b131a1c6c1458e53193601040c582230a99025e28589b680b7037401c80d1151e00345cc800100b602f43708849201a1c1c0e286c101c202148d9865b012e187a070c0d1151e000400786a9110e2a2c07080eb052a30b493b898a81c326dc6c48c2d24ee26d204bc6c1001e0f741f783eb09d21e74440808516e22f244db8d8924ee0eea02dc0dd001a2e6401c80d1001e025c070870700b63b545488db081c3038406e803901a22a3c000800f0d520714075803901a200040e286c1001e038404b80dd151e00345cc89b7137226fc4b88861021a1ffc4408e071a4a0212086c8a90d822b846378bef06ce0d542d989bd0bee1a8448b40eb8d820a2c5b88ebf1ca62ce444188810392063c3d3879d09da13a404c814506ba1c843bb827b0822040a070c0dd00720344547800d17320004301800f131a26244c7939512da038438381c51ee21b04991832923be309c44088870b86030c1a7879d151610b2070cdef270d025e06e803901a200345cc809681bb00e406885431a7e017e536870700be1c0204bc0410e0e025a020c5bd0002071402086c11b9622048d940978b7a2e4c866405b93c227bc4ca85a91dda258a006ca4b001a2124095864314d2016c30c82d1048e017c04b80dd00f611542298bb281bb186430b8075007203443458d2f01c1025e01c80d10002016c525800d109204ac534861905a2017c0e286c1048e0bdc30b865b00ea0d3409880bd0a12192c32186a9151e34fc04b86f30cf6220c44088870ab630a45a28a8b19aa03ac6f780dd0bfe0e5419440eb8f3a13b45e88f2b2682004c6168e25122d025e0688d3f151e00040e286c10cb6003c35480410d1608e415a842b194e1bcc1448b0b246e220c009890d20a5017e33f831680b701d41a6800d109200e405e80d100be016c04b80410dfe29b416493ab062d025e03a86d90592156c1fa862680b7017c03a8a690072003442480bd149604ac04b864301a217641b1862705924a3c526805a80bf01d45348039001a212405e8a4b0256025c9cc902d00bd025e00f824305a1017e03a8039001a212405e86b100be0d8c31386af0592133477e82b880bf190c01c80d1012e033c61f805e819f15e45d940978072190c068807507ea189c164805f9dfa017a006c09700ea0d3401c80d10e0e1c343218a690c2e18640678d2f001a017c070c3b714861b141b2400d80720344383870d00ea0d3406786190c2e196c00081c50d821b4c5348a4b0c8634fc02080850cfa220c0068b45020a0b440aa8139016603741ca83ab1aae17fa06ec3650d8a49dc74d40cf80f61154229867b1766010204bc643007201d4386870701a2016c076805f800207142a480010d82003c8d98883220a304400086c108de1d4491b805f140a4db42f98f0512f9017e00086c10b2226f414585c11671016e1a681c5000234fc020800f0b9e0e541d585ff087e0ca2020cd3f151e00040e286c1001e2eb48d98bd1110630443b58c29168a4db485587e701ca12b470e87e2807301d401c823f059e017c312836100823ddc724404180720b3c02f862506c20fbc1ee8c310202174c000805b0082196c284853f19de071469f86c109de3e64374405f847e00e4167805f1eee292c213862900b6010432d801d0a12138c29f8c550435017e01c805f093a12540938fac80bf18a41bf837b070649b402f8a4b00ba085c04b8499013a02c43578f030072040402d8041001e00742718713001607d433c86bd0ede21bc3cd850f09da1be45a04097803a00e4163805b0082196c11f84d309c6049404b8347019e01449588fd4819f0074000810d02ba) (ReplayFast.packedGroup 6 0x2e340158f0324be335423a8d1101d601b4006804301c634fc52a8607038a1ba444180010026003c2848d9724be11d43a8808f171a07140068607003e2954007886b05122f2c0d4832f0ba9010e00f800d0086133c03f800b0ce634f4041c0570d9d01fe00f8043157e01b400e829f001a181c52a800100fe1c2c0e280d50dd23fd448788db110611d4755407f8002007c021886b051201b400e829f001a004c2408a55001e497c3b7850f10fa11d443a886f0f86499c3d3879b19aa13b45bf87511a220b6451c80dd104501e672581b680db12dc021cb8d0027007c68a800d00260c745d282b3161e2c1c43586b5038a00ec0218dcd0fde016c079821280b7003452a801d053e181c37488811612000402d89f11fea1cb202dc00d14aa01fc0074043803e004c1598b07161e07140068a55174a007414f86070dd2220458486b5063a3454007806d18f6000403f8ff48027004c021805b1d1e007a02dc01f00862c14009801d1a2a003452a800f001607d4041805b11be1dbc43c8a8b00f2021404e850f037e2c02042c4c50daa126c1c7835f165901e628792de8087003403c806d008501e6009801d003e01e412c8abf1a2a003452a800f010e07148a88085110227c44c781cb1371021e00f800d178a03c47718703268615d42d9815d05e9021601d8bd10dca45444418c29168a03940d485d5244a368c39a839504c20af46ab8f112342000203cc0131b2a016c021c01f1a2a004c0068a55001e007400088df0ede21e4545887504b2010a031c00113122d044c7883912a5010e5a280010a1e02247958b450085016e009801f1a2a003477185b3182a109c3074013803e34545e8800d14aa003c0718de70c0e004c38381c50466220c61480e5035200e40e785d10baa4c5c01d8a3311fe1ab45684039801e2f4438381c5001a181c0718a550466220c61487bf01ca222439988811a1e2d143d38001011200e4021c4750a521d442c9896480732dfc4f889b912ba2a8490782fd1e3a2dcc77b82291299004e00680e30002007c6f38d1517a2003c5638abf0072010c07883fd08ea004c4c4898b2722254a009c01f1a2a1aa400780130dca379c00680e3000207042de8a55046e03042948419100e1dc4661806300ea0a04761828325620d340c7813b03721e343c7871d0f72027c0bf830880872b1c00680e30002181c52a800f038a16ec11987b3110e2a2c5e78f2a8073150c3b2401f803e006c00e803926ca397438380f10a86010c05e83e50d624adc36f828905a60344000800d14aa003c2858d890002142c23792e318963e2c4a989610b261a9c92d8af70b5a09ba021c039003e006c00e87071cba4d9402d8b191bde2e3201cc01f0036007401c8043251e30ac2ad40438072071400f801b003a0344000800d14aa010c4b880970a9217cc8a889bd110e039c8714043803e00e400781c501a2000423786a90a161524075896d058206041554039838a003400f801b003a181c068800114aa2e9401c81ff010a34fc28580e08073007c00d801d174a0034068800108de295401c89891382025c58089bd24ee164c3e44039803e006c00e8ba501a2003452a8607001e0bf437588871516000423786a90a16152461a80e101d63c144a9401f81a200040068a55001e22c44f1801f136e00e400e8607131a0a2c02181c505fa4d5c5be83ed1106220444481a90f4e343c3998f1d16e601e404389df1656164c99a8aa11ca60f7c0c686050e81021e0ff85d5151e276c1ca8b5080f325d48bc92d70bfa2722021c039003a007c72e8707008645e402dcc591631010e0078039003a39744ed870701a235ec00689e3000229541f292b713be348c2c984188073003c4c6803912ea1b1c00f89b7001a278c06880010d52181c7ba860910ea21bc43c80ef0f4e2a2c4118c3b0326010c4ef85b9258e27245e78cb313b63c144ad4043801a278c0688a550b2617c44e48215151e2f9a01cc98d0382007c4db800d13c6295400780390c66456441187a710ea417201cc01f136e0b6400782930d8e003445880d114aa277c61d8b9d16de21dc43d81930336071c65187330b6a2edc19683250c5205cc17c860711c21a7a00fc01f1252272419893a8803f0cc400f89750be64b5c4ef401f866225d465d9176801b00e4006801d0036007c3a4800d003a006c01c80430662007c2de9360803f003400e801b0072010c19880d1000227841e381c500b63a6c00f865b1f0618a49be85b2803f1744690801f1bb2189a02dc039001a007400d89e100860f1c01c800d003a006c4f089df00860cc40438079037a024c4ed84e301a22a3c4ba800f131a0a348ac831d00021af461d81c516de0b7c170805b1e36174432d84028127010c01c800d003a03440009333038a01d4816865b0c723e0a043c00d003a006c01c804306620344043933300ea0edc0678bb300fa44d2043c00d003a006c01c80871392010c19880d100021af461d8a8f09c6276c04981f31ea61ec431483dd1d5d024e04581bd0cf617641ca844b1296223a043c03901a2435402fc1f31ea6484c3d8405b93b622c435e89c917b2165c2ca805b06060c1422d881716122ff202dc6bd0dda477c4418881018a30a45a28b090c7e24c2021c039001a007400d805b00be12844db88b101a2000435e8c3b001e26345ce82d90516))))) (q (q (q (ReplayFast.packedGroup 6 0x3f0c5bf80c10e820a0c0d58720808700ec00e800d14aa007c009802b0072071414f8ea911022c2400d8887151603546168d4514e6274a01dc02b0042003c0208013003e003452a80e31b2e1c349b286d90c0e000428481c51a7e0bdc3798883110e30446148b451516451c23a833914ce329c6cc908b18120f12015c0210056004c63340218056004c00f802101a2000401d8445136e025c6c49277214d00ee01080bd0662365c15240218056004c00f800d0086134c267803b00a6007401082b30072071402d80510ce21fbc8be8fc9093a01e48dc40538086133c269802b0026429c159870d1b2e4edc5cc4043801e00ac009801f001a2954029801d01c6000403189b9088a27044df859900da0adc021895680db003407180010056007c03189b908ea004c4df89c1088a1acc38385df0389018e159882880a700ac0098b43004101060158989001a181c00f8013001e00e40e2804101c600044c7908f1ed237e44418953168a14a2020c0390081006e00d800d14aa03444f1865313b9010600e801b00264bcc4c68a73211d00e600f8013001a1c2c3cc402b80a600e402080d1000200ac2d1801f00261c942f0899480a7176c0154039808200e401540418056176c015801325f2004c01592970d520104077800b0026007c4f784cf157e32c438380628083004c00f802b13de003c64285f312c634544be402b863a004c354802b01de014c02040638bae0072029c0530d5200ac077800b063a007c009806d003a01fc03191470bca021c4e54063863a1aa401580ef001607d4029806d003a01fc00f829f001a295400780851a2a021c23a831d25720e6c6a48062810f133c732886b0712076445d40858d5200ac077800b03ea0c74029806d003a01fc00f829f001e143c4258bc30bce25cc39e895080ff007c00789ed11b6179453189cf12c2179c2678cb112f501b600581f5063a007c0078707158e27b423a85e712f62afc41589cf072e2582029c6a9005603bc005831d003e004c0068a55001e0104029801b003a4b1417b806d20da22f44f689931b360a2c484406d8036007400f800b001a004c96282f715d210ac3838a8f001e0f9483885e7003e003452a800f0dfa25dc4bf889d0b3231bc4a0405380260c74354802b01de01044ef80530e0e0f9490b4053803e002c6bd89db151e003c61d85e725a6312c9878974808314e4502402b863a004c00f800d14aa003c37282fd0056007407190911a7e220c6088c29168a014c54787e7095a2eb40208d371a45014e00f8013001a2954015800f05fa007484888890e66220c61480e30dca34fc0008607063a1aa40298f8115aa0724145806d13de27c48a38d0d036616645b98d1512ba1f8477b817501720b4c16a807711c246ec6ac8b5880db003c18e802b003a014c00f8013001a295417e9091110630a407186e51a7e00043548475067203ac284806d002628144b18e651a2a437a036c6a9001e003452a802b003a038c0008013003e0bf484888810dca34fc23a831d00a603ac284884f140e39948f34053801a038c009908f150a264c2e68e648057003c17e831d001a29540158883110222243d38c2916121ccc0368053173a0a2c16c8f131f022dfc4118f1d0386142455481b3044e068411686fb1c5901b600d800f003e004c06888b113c22a3c113898c80a7003c17e831d003e004c4ca92290f7e34544b6402b8026007c0068a55053e471a00fc0130056007c866402b803e00ac00992f2805700ac6f3801d003e003446f84c50c0e19c400080530566334c7c181c480a7007c006802b1bce0074007801311be131452a802105160b64780809d0936014c782808480a7397c015c02b003e277c01cc01321e900ae06880010026003400f906d14aa11bc01589970a160c1c78289648057006c00e80bd1b2e0344000801f002600ac50289bf132a17c42f089d10a92435a015c01b003a02f46cb80d10002004c006801f20da2954007802b0dca1c1c86b80530dbe0b4c1eb800108de2c540c2402b81a2000423786950389007e00f803900560cc40ff82a4805700e4015801f01a20004009800d14aa181c036846f003600748ce86d9038a0bdc2a486f311062204608936d109e3402036c01f00263a1201cc06d007201fa036c039003e004c0ff801d0036249a01cc02b003e03440008013001a29540078c37051200e40ff801d003622c44f1908b131a26dc4ad82d9187642e45b786f902ea181c43c80a31ace2ef43168a8b05f60be40fd84e711c2328201ccc37057200ae01c802b010e007201cc01f099a32c4009806d0071021e2668cb1003e01b403fc01321bd01b698080e68073007400d8e8480571334658801b003e25d44e48013003617b44f0401f80ea0e0c1c08d151b89004e01586290026377c00f4013807200ac3148013001a003c35488df003a038c5cc86e10dba497400085090e0e07142a4806d24be11d40758d1080730034015807f11be0074314801f201a14d436d800f0e0e071452a860701c600040098b990a921ba4444873311061e9c92e82d3010e00e47698d1105120bf4192909504aa18ac4bf4087898a354203fc02b0c52004c2da8219034900ae009801f232a00aa021c0c1083100ae009801f008600ac3838abf171900ae006804301c600040368013003e003c35481c51a7e) (q (ReplayFast.packedGroup 6 0xd562a481cf1b7202f21a8c2e3019e0bbc04286e5067303745634317853e0c5a196c6310c5e206a194c179014603bc0738bed0a120cea193c54302a90c5e14a805c8613152423785de85eb12040448155016e2ab2145c2930516022a178c4d1166d010615b8075075201020b6c17302da2a1a177c5a301ae18ac04242e38c5a035a167c9f5019e191c4f3423d8a860b1204ac09500da023c0c2801b059e263c23a86ab10ba08f44cb8e1b108d0b3e04a81c7059e262c03681850036411c1d889971c361b0c160885d18de11bc4c69197207908f60e382cf131601b40c2801b0cf2411c16085cf131e216c1ca823c812b006c0e3808f00da2624167898b039e26340c286ab0a16219454582e3186a254c177846f10ba2b84242840f0f3a009c2d18497132e1b0c1358bc7012a13b2177d39d006e29f44c742e3859e262c0e3808f00da0614355885b149e150c6be83b10baa261c0d48283016e349a167c5f9011d0b2e205816d0b06160444584e90f96325a164c0f70986403401e864b09910b1628a846f16121e747ef40538c42014c30f42c380e62982036c08f00da17e44c585e3132a07fc1608337030600dc03a88fb172a047e5cb846682371f5c061871c812b0254004406d8586266c010885d1612006c03686cd0ede18a4162899310ca2a2c57082c9023e046c78f858f131a118c5b3898a8593006c161806d13362174584876f0c760084366831d11420b8a162c01b10ba0b0c5848bfd13350b0e0ff87090586308c4cb42c380361b0c0ea898d08de023c3b6850910ba2b84243848510b62cbc3ce88a117ce213c4ca87ad003a150c4c785f91c661012160c6ab011d06be23781ae80b71a9402d40238a8a008a12bc55904ad00962a78024845b1b0c11642bd80ae488a15cc4e10a750ade27083fe856b13841fd40018a0a0002159c4fd00010aae280800085530fcc00042a58a5e000214fc53300010a7627c8000820f041c000410982120002085c10b00010a6e2968000852b14c400042938ad20002146c3f700010a2e2b2800084e30fe4000426387e20002130c6c7004235a212dc6c700421b3212cc6c700422e72011c50b0789005600a802284af11d4350425585fa2b8a007c6bb001d091e14888b284871b042af423f8d7a3aba11cc7311b8d08de35e919884670aa4067422d88de10da113c0150f21088e517808680631b040184019803224e2004c0190011086e2688738802f005c3a342199f2a42b210ac50b14f1084e58180e281ef14d407b406580ca028a102c2050b55084687880d4840f33f404841ffa0b2023a0facd1d0145076e8db80bc83b3437404241cb8e9602420e4ca310121071e51a808e838b0a6c07241b989fe00020dbc507000106ae043819d8bca02f20cdcd91019d00360068e30831f003431a418b801a06720c3c00d1969061600686108307003444c4181801a1a3a0bcc00d128905be006821082bb00343684155801a12ea01fc00d007d052e00688f6828b003472b4131801a47da096c00d10d904960068870822b0034921410d801a453a07cc00d231503ce0068a2881e3003483140e7801a4192072c00d1301038e00688c881c300344e140dd801a1c5206bc00d142d035600689ae81a3003438740cf801a2872062c00d0e2d02f600689d4815b003426e40a3801a27ca049c00d09bd024600689e4811f00344cc4089801a259a043c00d142102160068a0880ff0034515407988da14743668c5110ea21bc0ba816d18222d1456c8b21090e12b47198b7123461fca036c50f1335018e04885ce80bf11d4631405b8b2a165c4984053950207cc04591cd00a5002e006800b03ea27cc23a89450042287469684e880a70fd422582f080a300dc0f5404186f60d9201cc0a7004d0086010903b00164212010c00d0042000435e8a1d1c7a00e433c8d908073003401080010d7a287401c8041141601d430f83630bba173c50940438c4215f430f40418072188416480211c7a1c1401080390c3e11347b785b28073008471e80010d7a01042208039039a017c00689b1143a47342e789f5072a3d343c08865101d00e60108e3d00021af40208441001a28742fc85fb13ae260c03780388083003401080010d7a0b0a01cc00d1a6900ae00683a0804301d4006800b0fca003401080410d720b0a010c00b00ea008435c80ef07f2141414e885e80430fe42828043007227d4284802100a200ac4f3402195f24ac443980210ae900e61fc804300722be42b4931f03e6440c3138f950d060b42021c03b0083042c08483f90726488c881805d07d2022a01dc00d058500e66ed80391f9219a42958c8e807301d46ed850913ce0fe457c80210ab600e498f802b13e900e60f99103084e45ea015c00d143a01d44cd89b115f20a442a186470f260e540a5402195f23cc41c992dc803f45f47e0401d8f561eb200dc00b03e9004e0b980f8801f220c51d888c801b007c0108013228e00ec00e802b0072003452a801f0026071414f8ea911022c240208d690036220c0078e9d00861424290805314e633b404e805b1e0632f202dcb4518521e9c3b580d301820a3c06b8d05211a0a0c139874106b211e40c3872080a700ec00e800d14aa007c009802b0072071414f8ea911022c240208e9d0036220c61487a70042003c8368a490ea23c0c146847908ee) (ReplayFast.packedGroup 6 0x47340f48091098e0b6c55141e988c6143c3b78879151621d4608887708de30b49538f1f090a38847f7858f0a9609a4133836909ae05dc2bb877b049a23640f4820886970e6c04a8291051e02240c2801b00fa01ec2d181830482072c8cf850b08de00dc3b78879151621dc6518875168a304403e80871592318c12580230b7e028c22c83ad09960f62095cb1105e605ba08fc5a30c520e6c0c181850512074c08f808f051e022409580bd0482072c1a586431622061c074817d0d7e0ee436981b9014605e47d7846d14820cec4418881178e02dc061851b182237ac69480091d4d06e601b807d273a0eb426580871592347c1ec844704962c9422c84430d3e06e40c58842877305f417985a3068a0bdc7fb8509026a0dfc2658d1e869700dc95686290042033c068851d201e21bc56c834b0cae0e8421084251e850d2e772817d06961bb417b82e906890d2e2a181790a92132c1468d1f026a0aca095c39b023e023c14781d30c5206141a58ee50c86008406783b90a86152414681b702560aca1dcc463021e10ac18e83b90cda0f2c40e886f10f22b645458d6309ae162a1e5c5090a1e0a341ac43b99f063154146850906b10d2e08f84630736023c14780e303a618a40c181c1030a0c74144818701d21afc0fc80cf01a2179404383cb1a8a148c1a583b8879718a41cd81d31f06047c047828f01120614144854302f20f2c98c84c70396147485e83cf85ee086415943b98d7e2fb46a28881110a14845848ca31d3a1e7c34f434b88c6038c03383030dd642f44418881110e14846148b0915160ebc74e81790f6907e635f84630112038c215862903820c74588864d05e6043c0be83cf078e1bac4418885110e30a45a28ca315161a7c2f2824b010e0d2c36982a303f21a942d083af01460a847ad88510b1a12b412685770442030c2038612875f0ee498b93430352289426042a18146214415041f9879e043c35f80e3063a0ebc1ee860d03f208843cf83df06b10f1e58882f30c9a18a418e82f7078e0d1412586d30d3e0a8c42043cf907a343c44288431e1a1a7c12583c6875f1afc8dd860b078e343c12588430d3d047e1538337030600dc1cd82910bc626541d7811f258e0f521e6c28d05650f2e1dc8ffa878f0bdc8f943c58196042c0b243bf82120aaa1cdc0d507360a9a0a9c10902a50eee13182b2876b0bcc56b43b38a120aca1cdc21101aa0e6c1d4c5e313550e9e146861e8737035419b8183006e047c25543938bde07621acc1090001047e08f82a78bf2076a08fc5e30bde07648f892c7082a45b403a4071806e2a341b38e6d072a0f5408f807b089201c2111c4750d823da48d18563087a387c6c142178bce178c07241c5805205fc0e78bc103361aac42d8ad90bc6285483b86bf1d51066e15381c482ff073c1ac8029839e0e2474082410336173424a8bd5013a16e40c982170446035c0478089014605e4014876d01de1afc5b68ea88053038419c801b08ea00a45fd8eb102fd088e10b819b0b9a2f541c485b9032602740e78aef038d085e12083370482023c044828f01a9066e0e78e810482085c5ea8e4b072612fc010838916ce202c60a841b1b0e3aa40cd888116121b242878000842f14241c981cf1d0209041c484bf0742085c20b8223097e216c56c830f205d088e0e385e30445085e28484bf074203443148f111f2a085c1cd86ab030a0a242bd43a181ae033c0bc8d44873712fc42e885b16122b6440e907b205d0e4e00d81cf012a066c1c9839b039e090450789630c5a12d21cdc5e307250e5e4278c1a8727073c74082410336006c01080d7010e0224051859908ea0354060884f0ea21ffc2098d5a86cb0edc1b243638ab60d121aac30310890bbe1478088834b0d8c73141138c520bbc04281a502260d5405e838f8712052a1c0c79b0f450d560d283508227069408981aa86a31794043434f85d605ba114cc3501c1044e1e1835101de0bbc00d80d7034a021c318862f0122062c41686c30b3211bc3a8883b0eaa1e0c5f387f10a161974071925b090e09dc2a5854706aa001400383e3069e13c430a85cb022608a41b5435581c60de43e980490152023a13bc46f0d8613a475b83e306f2044c6a341a586a203bc17180cf05de021431481a510120c2c2d98809258e09dc3708cdb171e108c47d805d1e163dda13bd2532019069606a835101de0b8c067808f05de021400d862906aa073c2d980910b6a0d9c13b846f0a16064c24287090ff6038457b871b05a606943704355817a17f40724351811e0e041aa83510122035c35f86e505de18a417180cf27360ca20d2c5b50b66108c15c805703490e06177808506aa18a417185b306ce202406786e506a2024406b835f1e1a220c60880e70a12108c02e8e83053d0d7e04288090b6a16cc37282f7258e0d7c03e8c9101ce3ddc784435f810a16cc372838106be2e3c07343818dca4c721bfc0e3014605e4601436185160aaa1aac35105de18a41aa8091001a02141b0837f019e147437280f9021a40421bfc6e501ba0d721aac62905de02141a8835906c20d5417586e1053e0a54404805c86c3035c043830901210d767fb86dd052a40321adc0a302f244f21a8c35106ab0b8c067435186a20bbc04280d70d7e18a417586e10a12336c14d80e906aa0d640d193a100e90d6604385e701c9))) (q (q (ReplayFast.packedGroup 6 0x154c03587a1044a081434f85e5025a196c07485b7010e187c77190ae840b2b6411d85530e9a1e1c3a18549032618e4102808503422f9c23f8c4d091909e606780e301a60c7413c857f0aaa154c26b866d060642f431d863d0aed09e6067802101a60c74134824f910e2a2c12742698476358c374866b09ad093e05e8463025a093c2c2424d817a038c2a7812d049a30b4127c51d1bbe0242126c54f049a205c40a8b0915b2093c18d8e9d04762234445868d1a8220c2126ce55189e0982125c67b074d082630f826300b907fe263880919b64aba0edc5f903b60e6c148804b1c6a07fa025c04b03dd017e02f80a283eb0e6425841ef87360cdc177808e8257156423a8603019e00843648c5518c608fc437865b0cda19ac2ca83dd15b221fc6708401152501c606780bd02f2118c287806190fa232a025c071025a01c40c2806100961944095801d00fd0586579816e8257018400d804b030e1b0c0958071028a194414481850306028c0bc84750ea22f9c63788190fe21ffc0b0816703de072c285858883df05bc5798f9505e1058600d8475006e041c04884d102de07bc57980b708422f94477410788ea142c6f48487016e0f42025c289030a018408387091496012c0be8e44820f04ac1448185030601c4030801b0786023c07181d90c5200840678bfd0a1e21d4437887918222d143cd8a8b020e058426884cb03960596051800b02f204f463f41078042033c00d850f020e2ff443c8a8b02ce05ec19a90370fed058600d803703de05940518fa908ea0c540b08be71a2e16440434165a73a176c04341078036367c043859118c611bc23a809101464b049b8409b8b2219946d34061830a060c1cd807103b204ac0e98061051201fc9ce816501361afc36080d7020e292a04dc18300e201fc9ce81790146074c1cd81d9030a0a2404d8ae118de05142d28a4b009605f410d81cb17de1224284809d1a52415409c4165814600dc236847501220a6c10d84d1092a292c0f583c10565026e3ff888117da2d8406b82791496384410d809080c300dc1e1808f01c618a41448021019e1944079939d014605e404d8c7f012213440f188810dd2196c03081e504be1964210816483c731fc4128b0918de1904365863f04c211dc02482650fa604061bb85ae813705e405185db0786038c14486a50b2a165c2d281e315c22c2443e8f370c822074365863f04c202443a0850904ce134439081eb0556030c080809a83c71a943ff8881163e358c5b08fb70e9a09e43ec8e6b0965059621283da825701c41c94107853e01f6084807504e20002038c1830736041c1488095133a01c470c833700fa0a9c08ac037256612aa038c18300e2072c08a81650052076a08ac0710396041c19b8183030a3b9410d82a680e30e6c0838291012a0cdc3148185051201c43228ee50c8605f44cd811505ee404c0688344822b025408a899c80e301c40b2812b03b505962fc810682570e6c0838291066e04ac0fa939d146904ae083839b052202544ce82791482061a038c1830736041c1488095247e061c4ce833700fa06141448f0d110630446148b450bf2076c01b812b0d4a16644ca8a8d01161a240bd8071016e01cc14383ab11c501c69ce898f1a5235f404e8071091104ae1cd82910bf2076c19b875108da07d49ce81c6816b132c01b811f01fe022c05a8133009d045628e90bc820f04540e9839b011e0a3c044807d0c52060c0c282890256033c068810702f605f40458ee504ba061c0748f8302ca21bc56c8bed0ab6150c54e821908360aca0b2c0cf00421b2c169855b0685041e095811501a2033c010807d0c520614144810711022c2436582d306c5041e095811501a2033c01081d300fa18a40c181850512059412e808b0ab608641a2810705d2404c772841b030e03a45f68f830a860f3a083cf0d0dda035c2a18549020e3b920b2c55b0691041e08382aa825701f4095855b030904ae08a81d30c86061c35f81850736023c1478089162205f407482f301c601f42d1818303820c74144834506821b4c125825d011604ac23180bd0052072c0b2888311022d146f5811f01460d6c708846d0c02030c5e388d91065047e065811e82cb1afc15186e882571afc314869f078e2a6208fc4cb03dd04560c2812b019e061403e801b0736023c14780890c52060c959850f0ede21e4545811f022a150c8e6825d185a02f44a385b1041104560f18629051206140c1807d0736023c1478089022a047c067801b0ede21dc65192b3049a092c12f825d067e022c065816504d2109410480bd08c611ca134c6570a7a345c69481aa849b18a40c2818300fa0e6c047828f0112045408f824d04d2022c61e80871f3e195c2f292ad017909a60bd8cb7019608740948164849b18a40c1807d0736023c1478089023e4acc20d8425041202f42f28087187a0d946a74209806e240a0f1c629051206140c1807d0736023c1478089022a047c38080cf0c52006c3b788791516143c08a8543239a15c412e834902ce162c9cc8463128602f401b81e2823f033c00d876f10f22a2c43a8b451822143c010839b011e0a3c04485a301462f3c23a80bd18c6090401181ca80fb18a41cd8185023e0254148812b0736025414880cf00420a3c04480e3030a006c215807d063a1dbc43c8a8b0696143c05e8bcf0146) (ReplayFast.packedGroup 6 0x1afc49689f0825f17bc99d412985361b9406e86df05a601ac2a186ed030a04bc424904f247d01ae36d86df043a0acc1558a910251017e14d855b061a017c05684991c960aac226800080bf0a6c14582b3055201d202cd1e318ca016430b82b680a702240f781e7011d012e07783b10baa2d6c122865b01ae044c64886bf00a6033c0258883037a1ba462481a30a920bdc0868ad705d60424168404ba73a012c0444053a73a0224807887500971e9c0c980d5250e023a021d0f3097100be0ed804b03de060c0c28043005e0084067806b01de006c02f81cb08de1454098939d023e051c63180530225051e043859901ae014e81b8052823f05ec08f4131805e0a240c2818303de010c0ed806b01de017c00d80cf03961454010808f01c6034c18e80a302f203f478f82670d9a314458481670ffe041a07ec7f115c230445978817028d017e02181ef09a237840ed806b01de006c01780cf03de010c02581d90c722ff4437879b04ea006c067850f0042017c00581450b220f7476a808680d7076c01780cf0042010c1e1808f01c607bc035811301d203f40ec80f3028a4e74051888d03c6220207ec1db00d603a40898187005e033c01081ef0306010c1cd8029039645140bc83c301c64e7404380b58b323eec28e85550aa621d485e8c63120a20bc181877f167502360dc80b480d7076c01780cf0086012c046806b16ce14740e5406b80d6076c0f780fd0085023603581db008607bc04680fd81fa03ca046c06b005e010c0ed804b03de0e6c0c1818516ce072c04680fda73a05e2046cb67255a168c06786e5004200dc1e1808f01c60a24043866501fa1bac17b80d102f2152426580ff02fa24ec02e808d04c6449207fc34505d2089207ec883110220bc5848e9d1fe203d4366881b0e82099c3ea87d101be10ec35288f10366172a035c60303b600bc06786e50042010c1e1839b011e038c0f7806b09424e7426580f3010e168c6f0866503961ba44418881105e2c2474e8ff101ea206c3a087950faa1f4428e813104ce099406f86a508e223c40d981910b9607b403483a281bf30443a89231091501ae0ed80a3005e033c0f78183008600dc1cd804b030a0a2406f84d1048207640798639151a07ac07e812b18aa196c03540fd8a12143c12582ab01fa022a06fc1db014600bc0678021011e07bc069839b030a0c740e5846d0a3a171c24392a704ce31443668aed04d1026e237809a805f0614025815f15e61b840f78183008606140178cdb04be037c106894681bf06140c181ef008600bc10d816f03b2057c0ed828901fe05ec06f8591028a3bd491a808681bf076c0c281ef0096010c017820b03a60a6c2a486c10a1205bc13a80a308ea32ac3a881e905ee203462380de81ff134401b80ff0926399a017c15f030a076c0b081d3039605bc0ec818502be076c0c181ef00860a2412b81ef008605bc0178275a73a01fa017c1850306057c14f805d04be05bc57981ef0096010c01b81db0512028c0bc846d03d200bc13a8279a1c2093a017c037151a092c906808b005e32da12bc5090d82152423782b9013605f409a80871a524e7405b80a304ae3ce20b7c18502be2bcc0ed818303de012c021808f01a60e6c18e82890b464ab4120816f00ba072c0e9810f02fa039c284829f026a1b042a48d1f1a52132c05b80a31e720cec5a28269229507a60ed8187028a2fb435f8d8a82bf07a40c2815f00961c240734275912a47b2112c4cb006e3faa0f4c18502be1c240e981db0096010c2848535052a107c21181cb08de1b042a481e9010e026c2d9808483d3076c2a481cb03de060c01b939d07aa028c1ca82571cd9057e0ed8185030607bc0218037051207a42848535083e108c0e58225273a2a341ea8465014605e41ca808b167a05ec04e8d2902be228a112c1e900b2089452b8184844b076c043853503960a540258185030e326418481d283d306140258be2808707a4021804b01ce010c0ed82250122012c0c18cdb101204b2112c1e903a6076c02180bd00960e6c0c1824d044a0a7c14a805d0be22024042424f83e20cf42ad829d22f50936360854908de142c6168819102e2054608879d15b212142748bed0dd204641b78369087235c2112c04303d2012c07342058a3e146c17287270f6d07a6021804b19320612021c1db017a010c1a8404583e61a043104043830a010c18881db0096060c61e8045022619e476a8d17239a018a022c0430036076c06781850a1e060c61e80bd011e038c0f780d3063a01c43b78b2310f2072c54588c303d1010e02581db019e010c28e80911bbe04b2021c1850096076c04780cf03a6060c1cd81ef004209340518289008a010c2a48543017a118c2f28087032a061c745872c832b3d4c035867b0ab6022c0bd83c482d3196c074806b8c3e09c403a4043817a118c067802101c601ac08885090a42143c0b488311d3a21bc56c8bed0dd2035c32d8665010e3d4c021836082d3033c010824f023104763368194823308ec6b181950dd10446035858b16b2205c40a866d0cd62c2456c8e9d103a358c292406b84c2148c746404581a2033c01081c1063a059c13c804505c209840b4811d0222046443a887710de30443d38ca315b21e6c13a806b02621bb432d80e905ee0d1430f901307ba13bc131406b83262b6411d80bd08c6)) (q (ReplayFast.packedGroup 6 0x3542368d0f0d7e038c64280c3178e0aec305859f0e3a1c8400488d9106a1d0424487570c020dc40554013910e2a2c4428ca308c6092434f80130b1908860ae805701ae003404880e101c6051404285f1017a02bc44188810be608849ce80891242023a121c0e1011205d45e8810d065645cc34e85430a920ecc2c742218d7e02448e280a2815f015c06b815d01d2095a02bc32110b62b64057815d00ae037413a81df8d82335a057c07f00af03740578ff722b603740578ff70a12015c0ae800d16220a7c0ef815d0d820614355885b15b208846fa9004844311bc0c286ab10ba2b8424288651516216c56c879d02ba1b0417f85491bfa2fb42c482cb0b09077e4db85490bf230144e4939d12b5015e06e815d03be0a1c360846f015e3fdc28481850d56307c42e885b10ca1e7456c8a8b200a015c57f82210dce37fc05483011bfa090c38f8eb6850f037405782759fee099e1ae829f162108860ae8df525aa111437440af805e1aac42d8ad90bde02ba0efc15d001a278c4ed8faf11062ccc19041dd88de145c934417f87c600fa0a6c1df029a05fc1f085571eae13cc061878a82ff0be41338190829b1aac42e8b471bca1b0c5e3885b165e05344338733149e218c6518d0f0f3a2b848f5817f1e3a030c31783df045a144c20681dd0aae0dac110869e83bf198c70f81df04cf1d3438e87d9018639ac257426596b601fa131c42f0862191a040c46d01c2038c08680d515aa3e042f98fc70186020212bc10d1891031e3af884505f2031a125c67d0cf6042e045810b0555091623783751d410826525820883eb0ebc349931c83c705cc37082c7055505fe36186ab10ce1ccc42d8b2f149e21745a3814d178e09ac78e893082e70efc58840af937a281c50681e31351003600681f5015e3ca40bf40af83ea00340b980af0c8606ac031c67926c6018a057c1f5017a02bc1a842319dc616ca112c0ef1a122224399888318521e9c07080e3021a03547c08b7303663c7403b41f5801a07d4794800d03ea00a40e7821d8bc617ec4be420d8712134426c41f5801a05cc0c281f5015e083405785e9112108362f189d0815f00346ef8173001a2b1c36980ae83eb025410681f52329083632182cc83eb190c00d8cdb0a6a07c415e881121c20e0c15a40af9622193400d8075070623ec56f849d056e02bc1b280ac81b32bc4802409f813e02e406c417386720032040c595071901065f080a2801b0034040812d098601047a382c90dea41f2020c0f70ade010400d408182e60034096807f010a07b406b814500361b0c051847502f2035420c8be10be603041ca80e50112397c040417382e641820b6c5890b0a230c230816c83db0cbc026417380fe003400d81ed0d860614355885b165e11d40b984a9072a01341e941ed80fe0614355885b165e003400d847502e612a41ca8095025a3ce44328a8b149e21741e185bd009a2c5c2f789bd140e05bc23a879d13522eec06181e9978e09ac15d872109e61ddc0814173801a006c2a2906082df05cc28884f4822f09c40b740bf8a6e1b3a006c15d03ea0032052c6e90cb61322006c12d017e029407080d7028a045c2a481e9110622243d38c290e66152406b86bf0226023c07080e3005e043406a8b731d7e326c7e38f1d016e11f45668087001a06cc03b91ba83d31afc0a7cb7101a9045e261829b03d207b205fc1f5014a028c09680d7028a1afc05f88831db2028c070829b03d2022464280d4817f035c35f8179041902960c28af1043a152409680a509861b04374865b22a20afc01e40a5844a0872002c2310dce2cbc56c879d0d8211d46ab814f16421d343ec8005087a16f42e29083014a3b3405f4005800a0d5c08b4225830a1aac42d8ad915fe1b0480282310dce2cbc42e879d025a0f0c1228475164207d4360915f044a450a122d2db137108963608475044600141f18116843b04b414d81f503d2087426181ed9cfa07b424c421d825a07d410e822483d30bc480681e8844b0614355885b15b2089435f913b024d08960c291550d55087614d81e905da40341c2830e841b043437641f581ba3d1a0f7c0ad1c96000424a41338212000424e8495015e02b2058c0b1149604cc7604057931e26747a88996807b015c176803c80af47fc02b803c83db392c00041eb95be1bba058cceb016100060008ddd055507a606e86de83cf0d9415b807b089a30ca0f1c2fd1e19076e056849880c73b5433c806283b3150c26080cd9d8a499406641d38bde26f20e5c56103e9053e0a78ff8837b16cc404838b19b642220dcc54b1115064617c83c88317195402e8cdb093204cc3704183830615240c841838d7e021c30190e503061ba4440818b03230a5400d80e70c9a01fa0c1c0870a6a060a0c3cd0901dd060e178819c82bf14d40af82f1017905ee0778d8b1f5d057e09785f1010904be29a81d50c9a039a094c34f01dd049e57f812905d62bfc37281270de2057c0b08b9f039e04ba0b7c37b22d9058614d816082bf049c57f829b02be05868ff835904e21bba0afc6f1026317e499e412795fe0a6c37085430a9e0acc1558131024e051c0af81091621057e14d82ab05663a448ed41479e1a27c2093c29b23fe391c0938e91093904c614d86e105560acc098810923fd04c620d83dd034a04c48d881cf199641e499789f08263) (ReplayFast.packedGroup 6 0x5bc0a689ad11861b0c1358c6f0b421c7446c888b065a094433185f90d3e1184004414d804e0284355885d10ca2a2c42d8b2f149e168c09d814c82df310c00c414d8d562174570846f10ca2a2c013885b165e16f42d180fb02ba27c42fc939d13a504ee5b5850b15c24a9455b846f0d8609ac5e38c6f0e3a1c8401187610eee032476180dd00d1016e23786ab10ba2f1c1358c6f15c22adc0ee885b165e1e742fc814c80b3003400980191346016402d40ed8032004c00686430cf23b545ad828480b3006c03a88fb076e17e407689c906fa0164513409f82ea027c39d87210e3a1d3406e845d0b19016e0098095001a26dc45881850d562194545885b165e293c42e879d0b7a006c3728cf313b615140b785f917763ce425480c3072a173c33c89e30d8607a200cc07f005e004c02d800d012a024400c87690ffe205c2de801b0122142c04280e1025a04942f8813b273a022417a8543045104ee237850b01aa053c4618b6b01c6028c0bc92eb109a3ce4254808908b211840618395006e0f541b38bef0fe21fec3cd8af702761d0440d87d90ee60e941ab810309d5053e05482d71919006600d850b08de02140708ae103ba08547108485017a02145a3801b08de035409d80191d9a1b0c0f680d680b7004c006805b00fe006c0a7846f040d053e0c282070d562174570801b0cf216f44328a8b10b62cbc2f7815d029e27b20aec50b118612142a28f4d179e39cc0358b9a829f0994096405b80fe004c00d805b0d860f4a02dc0130036016c0a784a1012a11bc0c286ab024621746378fa10d562194545885b149e2174570846f02ba281c4d4850b004e4a945b5826b178e230c6ff87210e3a1d343b08e7b1d850576355885d08de31bc5a38ae10b2e1654122841d044e009a0a7c00d19f9016e2de81850026025400d86e5001a33cc0a7805b0d86142c46289c1140e27c42fa8c1f0f2637fc355854501520dd41b687fd10ca191c66e8a8b05aa21343a082631ae9016e0068013003602540c286e519e6053c0ae8df3030a1aac091885d10b621945708b47149e2cbc54581dd0046164c12289ad1382214420e805a82bb003400986e519e606145fa414f93c6277c361859317e904ee0cf82d50e3503ae1b3854081bb151c0dc40ab93c217ac4ba4081872a3552035c51b15cd01a62378ae10f3a121c13d8eb680af02dc0aa4013801a057406e801300ae038404880690c861b6c047850904ea11bc2a480eb01a901a602b8069010e0034048815d010a01ac04086c10135020600980dd015604ec8068081053e0d6430b86e282770a54424406b802605742a1854900d6020414f83be8103403400980dd1add01ae14a83ba80d3004c06e91850026003402b809101c203740ae80850102023c441876b00d61b040c3867d246a084c02b80e301c202140408883168a00340518091110e2a2c0e985f1021a1e9c4448733011e00bc78e81f50faa39b42de813b00d22bec1d2413b83a6015c070800d012202044438a8b01c6004c0ae806b01ba061c4418b45014604343d388890e66023c0178f1d03ea30a406a8c9b1cda1a8c0428c111afe3df491a813b11c221142c2839d0a1224c45948f2680d702044418c1100ae023c042800d01220574104850b042a4a94035814e84130204441876b00ae023c042800d0122038400980dd041202ac33e923504270a2c10982f48413074c04088890e66221c5458883168a30a43d38057010a003404880e1002605740518f7d1efe08240869235027611b404780e301aa00bc7e38f1d00b5074e04088830ed6015c04780850026003404880e10a8605e417a8213246a074a109c4fb041f17c405e41d382ba1524104408180ae02040ae81d3021a1bc20e9c013010203740ae85430a92074c375818704960a7c14a8a4b2411074e02b810c829f0244237854911021e742748eb71106304410a8b4501c6028c6ab8e2504da1d42040c057010a004c06e815d0cb6199433681d3029e220c608815d01ba004c02b8087030e023c00680910102082410a8b5b0179082600980dd0155020661480a308da3b3c040414f82ba0374009865b030e074c02b815d029e03820e9c65b0a9202aa02bc0dd0026461402b41378c861b6c56081370c42187c1078a9100b9015e02b807e830f1b040554057802603748c2805703a502be1348588815744ac104829f1091015e055815d00ae17bc0c286ab10b6293c0968abb1ef226a202bc05702ba17bc4d490791c9d015e0ae865b00ae216c0578a4f0bde26a44c98c9b03524104096412384262282057c15d0cda19ac057885d10b621944338ae1168e2a2c39985ef135227b417e829706363dfc09191811e3a264a057c00d040d02ae4418b3300af3094108401380ae004c043811302ba037406b80ab015e1afc4408d0f120e003404885991e4a061a0facf7d1036146c72c418784ea023c0178224815f061c13a40ab802601fa035c0bd273a0222009c05701aa04340ae80dd0442004c057888318522214651806b11121ccc4438a8b0f4e003407080ab16b60ec49ce931d089e090a055c0e9022602f4231869f0b1a07d419181930e36023a035c5430a92099c0354013815e221c5458883168a1e9c60888810442168c2de815d00ae035c35f80e90226003404880e101c6028c0bc846d14823dfc7be84a90026)))) (q (q (ReplayFast.packedGroup 6 0x1ca410187850fd608140d0848d0b420624251861481671b4c0b940458026000401780050052011435540a58c9e3c1c0f540698c86000c5b3856c800300bc0028013000201a4355885b15b2077c04c8543013f078c04f81a3062d027e13a81e30da616d204cc02f0d562194545885b149e2b6442e8b470132000a034c001000a07f45164001802600bc00180690d56217442d8865168e2b645278a8b0002152404cc07d06610006034802f0d562194545885b149e2b6442e8b47000a004c001800103460c5c04c898d05d6039c03a807d162202cc1db81d8813300143558001032621745a3826f04e60b4c04e86e1162219340668155052649240d28358800316d42dc864f16220c5c084800080d30014009802f0d56216c56c812705ee01a40d1830b0346336c00181bd162216c4179849d1c960b42034cee30b71004e0028643005e000c2d98809037a4a7c0c986ab10b6219456c8a8b0026303c1698e470a12108c02e829f0d8215246204013805e1aac4c3898d00b200fa002c0690bde00140178a0701a61aac42d8ad917da41e42fc8013144501a609285ef13520014017803f000601a419880590d5501a636080030eb627b406c86ab0bc6196c336866b10b6219456c8b2f06362a2c0344083a72e25b2034c6c10a92000c17580d3063a1d6c05282bf1496043c03a873709ae0d343ef822313950136145804c80b3216c56c885d0a92011e360850b1ac604643ba8068800b049402c8005005e1aac4328a8b10b6293c56c885d168e000c198807d03024164002802f0d5621745a3885b15b2293c4328a8b00b2000c198807d0a862a9c0238b3f1a1e01fc01783b102aa02dc76281b707ba15ac0198083241e38a44b0408392ca03ec06d407d824600bc001831d0d8e2fb44d68965132e08bc5448c2f02e2080c03bc20502d501ce6938a611d8a01cc13881b680b300140018331008e00fa026c3cd0215011e01786ab10b62b6442e86c10a16152421a80690dd21dd408e404590b62b642fc90b6807f00f4001829f052a292c02e81f104f100f600182eb00fa47fa002c12d007a001414d80e719d63eac03a4005805e1aac42d8ad910ba0f0c360803f200a2bfc00280f0807f130c07b8083031500f600182eb02c200bc355885b165e2b6409686c1007a401457f865b0dce22ac33289ef08ea444201ec4c3017e00f200cc00305d60582009c961273a273a006c1591319000e03b80190c86004c04a801b001a0164048846f01aa0384017850b029e038c0228003191a029c050808901321ebc3e187ff102e2dac461803f008e07dc1298163064a059c17b82f903221dd43e58103009a03b48e690210e021c1404580cb09b606ac0828ad6809b011c00d850b1186180c06a846f01c6028c0bc884d1cda0e54026808723f60e7c0cb83e70e360e04275403f80b20384009801b001a024428588c316d60254237814f0032168c06384a101da021c686874d0ec600fc06481b305050266009801b001a0164048846f01c2006404a8ae1168e1214075871a800701dc017805901aa027c3d787c30ffe205c02c80e10026006c00680910a16230c5b5809505aa11bc0a780e30032168c0a58003000e031c25080ed0132021c23087dd0b1e0c7c7c0414b80b20384009801b001a02442858019012a0b5401f8e210ff62bdc976910e807f0164070801300360034048850b11862dac00c809508de053c2d180c701da021c03a8d0d069a00fa063c50b11862dac23780e3014605e46258f39179e21340fa816d018e1184686827f106206b441a8600813f004c02c807700360034048846f0a162b84242836702dd01de02c8013012a006c006809101aa0384017807700310266001883102c61d840c8888b02ea03240d8827c80ef035c361846f0a16038c2d18077191a029c05080990b3e1684390871d0eee052c3d7881716d6230c13d81870942027a0a5c46f15c22d1c2428db50e35027e28580e3014605e439781c9101a1ffc40b8c1100450266237850b01ae01dc64680a10d86044c071874f0ea21a9c0a6883d0f8a206457b8b6b11861c6c78e81fb032e0be40bf861280ef1b0c237850b029e038c16a814d0b3e16840f484a100ee1da43d787c3102e2dac461809f029638843f887fb0f362bdc887820908c20f7c2c784f1063e0264140420990621d140c8888b0f1209fc0d681a080ef1b0c2378ae10f3a3884243872100ee1ddc0a441e988de142c0a780e3014605e40f48b6b18e621420f4c50b08de07243d787ff102e24c4230884c83932b840348e2117050536361846f0a16053c07187510eaa1a9c92d8307101a20645758cc316d6230c7108487027612840c3877510620f7c0a4413b8a1611bc24380e3014605e45e7806b04ed016609d805919d1052e38e81868277004c04a81850d562174570801b029a11bc285848506ce016400c85a30276190c0a5413b8d56217401380a110ca2a2c42d8b2f149e178c507813b1355053602c800d039101660068013003602540c286ab10ba2b8402c8ab708de2194545885b165e293c2de80190b46053404b899f254a37fc242815d11860d9c0b789c10d862f1c135871d03a7061c0dcc54b027e16220c3c76105310536009801b012a0614355885d15c2016455b81dd08de21945458863194600642d180270a162dac050848506ce) (q (ReplayFast.packedGroup 6 0xfa019c001041e0212002c00100060d3c002800101de00f407480d70226023c001802f0066012c04385e5017a013c158818309964ab402e817d093e04d4046404f800203bc35f80870b32024406a808900d6038c001831d0d8e027c2a1828b17da087c4418881110e1e9c6878a8b250e3034978817103f601da025c0010122013c0258c82809f000400180bd0086034c1589027000203542d180ef01ae1afc07480030baa4c740d481f906be2f2a021c0932726010a019c001000a00a405e8351000a00f401984c7014a07fa019c005005200f4001812f00fa0a6c0de84690c9e0c2c001805f021245ea002c001010a00f406b804f0be202f40a2808f005e01fc0008091010a03bc35f939d07620224053806b000a0ec40aa80b71d8a06dc1ee856b241e00cc41d876b01b501ae237850b060d013e03f804f273a04b2027c001007a051407780e901ae044c027829b0a0604b2027c00101de1afc2a48bed1106220444387511a1e2a2c30584e5185a3e2405e403d8002013c04880ef01aa01ac04c8643007a093471a80bc813300040778087010a00fc3608549013501ae0278001011e000406a809101de01ac9ce8083817a093401f406b8002035404880ef011200fc032c6c10a92093495280bd0fe243ac5ad404f80d201fc034801d847204b2000c00300021c2404a806503360074027876d0a1207542d1801b063a02ac01380a9014e0284355885d10b621945708a4f165e2a2c635854300d625bc2f589aa80d7230c23784850bf201ac04c40658002013c001876d03aa1b940328cf3005e007428485a3012a006c355885d10b621945708a4f165e2a2c04180b10a8a27c41cb89ee8163161423085f911860c7419892a503ba12147108099135a0e5c4d540998b1206e426b81771d861dec3be875f0f9e427406440838f2e000a032c00300021c2401786ab18d6000c0008709009e1db48e6831304ba150c28488651516000c2c4816717b9007601786ab0002006c001804f03aa1db4284801d0dca33cc3d685430106219454588c3024617e442d8b2f10ba2b8404c85bd0b4602c40ae80648163268c4ed89e30952356c3618bc704d6046c1d24099805e000c00087ad0a86013c0ea86e5003a33cc7c7876d0a121c2400d87032686022c0ab809904323e541a381d703a216e42ea8367072a1aac42e885b15c22cbc2428d5513b50266001870922e1020e00187090cf204da027c12500fe013c01780010006006c37285bd003a33cc355885d10b621945708b2f151617bc103815d13d901466e08002809f0004001815b0002000c00e87ad0a86013c158808309a20142041c00100061c2404185ef139d020e01786ab10ca2a2c0018c2d0a122b72027c02f0002000c00e8ead0d56216c02780f101762cbc00d85290bde2582027c02f0002000c00e801b0d562194545885b165e1eb42a1820b0e12013c61685090162076a027c91512b100a6034802880030004027898480b309d400182eb16221b4c0be81090271013e00086670006026402c804f01064ab456b83b5062e1b8408a8359089a078a041c00119fd016604c80d30002016450d899d136600bc02785a30166020c4c240b38d8623444f4846f004e142c35580a110ba216c4328ae104d62f1c6378a4f165e2a2c38e80231186074a04cc001130a00044ce896b18ea21745a38ae11366013c04189e9250e064c333896b133a27a405381a701261a4c2dc804306ce0782041c059009e00040148cfe80fb000c77181bd0c9a079c03a4059809e190c000802f00d227a401e86ab10ba2b84237850b1de1013e000885e802701cc1d8800585264922000c02f15e2013c009800504ea00043698e348003000402c8013000a039c03e85fb12fd013e5c4800180260004001800501064ab418b80370562016401782eb04ea039c58886ab02fa042442e885b009e04e45a38ad9013a01f44cb82730326079419991d48107004c002827501060c5c3698808810700bc355885b15b20164009800501ce44cc03ec27517da150c05940598026001401ec643007a000a009c07d002600bc2a486ab10b62b645f689ad00b2278a03ec0050c8638d42a4802f000a190c00986c10d56216c56c86e90cb63b9a009c013000200145c481cf041a0e3a009c02f0a92001403480290d8204c475940018026000415786ab10ca2a2c42d8a4f15b221745a3809900fa020c2a780648107004c00082af0d5621745a3885b15b2293c4328a8b013201f42a180bf000a032c13a81e30a121b4c0558083055e1aac42e8b4715c20ea453380a718f24a1a03ecbed00fa278a065c0130002031e03a83b7273e024c75a40bf8132000415786ab10b62b642a485fb17da25fa04cc0050006190c04c803d807a0c5c14a824f051a0af204cc00500020abc355885b15b21b042a486e90cb63a4a009c001055e00140098099018e1aac56d80be818f073c0e281c6817f02640098001055e1aac056885b165e02fc14d81ef093102fe36090050cbe49544d6852913e10266000800501320a6c73f8b88813302640098001055e2bc40ef409980020014022c1cf1711004e03480048003070400285a300060c74363802f0002048c00980450d56217442d8ae1168e343c56c80990a92153c2aa85531ec235f44f8895d13b6051c18186bf0cbe029c6069287108a) (ReplayFast.packedGroup 6 0x3c42f189ab1fca03148f483bc8117058c79c8d9309e901ae10e809b00d601b400d802f00f2143c09186ab10ba21945848a8b02ba1dbc11b8a5d118618ec02487270fd61de4013808b0661009e355885d0f3a2b842378027090a03dc09c83e680d7026c0e3831d01a601a401781230d56217442d886516122b64545826100d604041988025201e14744d2863b029e03647f28432820300bc03c808b848228b2035ca2d005e1aac42e8b0904c22194545885b15b2048c03c80d3063a00dc2658de1023e0cc428e806b029e0b7c07a84330aee087c2c7808b08b23efa04dc5e3013503464cf9165023502163d38b3304e60b02035cc1d04b5017e28a811a807b26dc458803c80971574061404790ba216c5848ad904c218dc204806b1035010642d8ad90a92143c57f812702950076000801b00f20214058804117fa21bc092812d00fe47f4051847503da012a007c509025d000603c80ef011e021405880e30082120400e80a3025a18e42f880d500be035c0a280011f5e057c00785210a46220423b882716120344024881b0fa6011c080405f81e6035405180ef00be02c404286390a1e04aa00ec07900820074079416b903a1dbc284804c802306ec33e830d03e60042035c0c50e7e030c05f855306a9000e001806a80b7000c02d40fd800603f206fc00301bd059e001823a82cb000c13441198006046205ac003016904460018110800300041d0416380061cba095c001025501c6000807082c3000c1bf415f800605ea0aec0030a31056e00181ae82b3000c162415780020b3a005c001001500ae000802a82a3000c123414f800610d20a6c001031d052e00181508293000c58f4147800212d20a1c00318a104e60018352802b000c00a413780064a7209ac003067504ce00186748263000c6b0412f80062dba094c00305fd049e00191a281eb000c07a411d8006316a08dc003094d045e00187bc822b000c0df411380062f2a087c0011b99042e0018c7e820f000c7f84105800246d2081c00120f503ee0018b5881ef000c0a440f18006229a076c00318c503ae0018ff281cf000c7f140db80063bea06cc0031d3903460018640819f000c55840cd80062912065c003100503160018d628187000c37440bf80061baa05dc001143102ce00080d08163000406740af80022712055c001133502a600080c4814b00044b4409f8002279a04dc001142502660008a20812700044eb408d800227d2041c001130501f654081430c4101e603f803b8076006c2f780790cf204b42e78b5b072a08ac4f640798002000c01d801b0bde282c28782e680ef00045308319005500ee01d8069800212fa01dc00320b2010401d85ef117a04b411c806913da1aac6b2885d10b62ccc3468b0915b2338c40e8e9d04221484418811880d3150c665907880bf045c03a405985fa070a028c00113ea26c44b4823326423412023c0030332169c4958c6e8083011c079802f0002000c0238091010a033c31c851d0d9221d4608808f0082006c952808910f22a2c437879b168a17c405e80e3273a0592020c001008e024406780850be202f4047805101c203e48048089273a0102028c0010006011c0778085019e18e4048851d0d9221e4545886f15b221d43d38c110be202f404780e3063a03546b1823b0066013c9ce8089014e4a1c6fe819f11c9013e0008003019e024428e8179007e02ba025c003028a2f9a023c07f040e17bc4c9802f0002000c5059087094e26f4355885d1612322c74e80f518f6011c5068373039a19e411e40478002000c505885b15b2229c21a91f5230100ee000803a8083000400180ef019e05e403c80a2807f0004067851d02f23bb4051403d907e268a01ac001136100ce00182e10a4e02a43de4031800631ba014c0030d56216c5978ad90ac60ab2010c019137220fc4d2401980062cbc5278ad908da44fc8c88563106224444458247133d000e01080018002000c07280190bce021a00cc0190006327a00cc0030249001605184751b5a0242001c003000204a400c8005000200a401880d701aa023c01786bf0002028c048846d0dca168c07181791f5e290456c8803018200d42858089013a01641944031800200a404880190c8616cc06a92c7010500a600c80050002000c18e80690052044c06b80e901aa00bc01980a30ab211d435f80bd1f5e118c01882491106221444380c118522d146518a8b0d3e395469982a08067006400280690052000c14d81bd02662c4200cc07f0002000c0948001010a00cc00c811301ae051401e83c301aa0014051800301d21afc7d788831102209c6148b451a1e483c306803f056200dc0af84d10436399c02e836704be342c2d7403f800a05e42de80a301c602240608bfb1a0a11e415d802f031a0a0a01ec001000a05e40518003012211b401e80ef0036025428586c300820c1c637875524b60e5404487ff102e2bac1b382b1006e161c083403d812211b437286bf02f50066019800101aa000c02880ef007a006401b815f09a2399c1bd82c28033001405180890182006400280a316ea00c201ec051000203bc01983c301aa00140bc808501460244236803d1c224bac25480c301120e5401b856b007e0e5400080e30d82142c023823524b5011e360826d11da13a47cc8118807b0014000809102f21ffc5a28883008e))) (q (q (ReplayFast.packedGroup 6 0x21c0518c95017a00ee051801b016209045b380890c52035443e932c8023009402040018002168c01280ef011e038c058831d00ba024400881790076035408c803301ee313c027403b814602c4025808e8023009400880e500ba00ec0638025273a17f405e402d814e147408b4011804a02c402e80910a3a00042d180ef011e038c18e8011014605e406a803f02c200cc0658303060a0594088814305be2382008c03b004a02c402e80910166023c06a80331aee0044021808f01de02445ad8abb03760134344916700f600b40aa404d811203545308065052601ca008c025016203bc28e831d01a64e7405e8463049a0044171900f18aa42f443c85550aa60c0c545855080230ac4008804d05160654314821905ee42f202ec025000200ec0e780bd08c603bc04780e301620c7402e80a302f20354033888d110622044438c29168a2c24545826101b2163422f813f0aee03040e58ec311f1019e0128001007601740bc80ef014603540e780bd0cb603a4690901300ce022405680c126f630b440c881518522d147e68d2b0505019e012808f016203bc23180e3063a034c0338c2d0222205c40a8b0915b209840b2406781d202c4284850f02d23b940be815280bb073c05e846301de02c46bb805d0a923ee45ab80c280bb01d402ac10f169d00ee01280870076085a028c5091c8100ee01280ef010e199400085a3011e02c401d80a302f2179444680bd009602440e28b670c523b947c182e902120a941ac82ab051a186c02a85748097147409a403b8382009401d809100a2022406a8025010e1794058808f0a3a029c08b82df006603bc04386650002168c071804b0c7603d462a90bd10ea15542a98303182220bc0428729234e388438c87db087624142e5404b90621d0402587d11106304406f848d08e20de2028c025010e06741588025016200ec048851d01de021c33280b300024ab402884010c76017485e817d05ee03fa028c0250162038c04780ef0002021c01d809101aa199495683c300660ac4069851d01660c74028886f15b2030c05f804b05ee20c407f863d05be05f405a812f00ba24ec06b81931ae50146019851d0cca036407b900f10361a5c0258883185201442bb80fb0aa621140da830304fd01462aa813f0221012e06281670266222a020ce81035500ee012808700023a040ce403190ba216c5848ad9149e03dc6d48167026e1a34025888a804b01ac01280ab005e00ec2d180510036010404686ab08ea217442d886500622b845978a8b0046019a020c051003601ac017803b004a02ac02080a5029a217457092a500cf027c013c1cf004d0146035802f0076009401a80ab063a01a4033808d02061aac42d886515b2293c597831b151603c40b380c30e9a196c3ec806d01261f7c72a816501a60142036c08d0b7a0f0c0e7809f02ae39ac08e4067804a01ac0208027008b053442d8a4f15b201a4017803b016e00d2020c06b004a4e74013c5f901250096035802500da0104017802702460114017804100d6009403680270d5621745848ae10076006c3b7862901160c44764806714ba4a944f1867900f9022e00d876f0c5208c2013c02f0076006c0e786ab10ba216c4328ae116121e745278b2f15161dbc0138057839e2d6c1d890470d0a17548e681a921a2015c14140458d56217458480d9003605744328a8b10b62cbc3ce850f0ede2974314863b008a206c3b9808a80830094036806b063a034c020802f02020104069802500cf00bc355885d161201b406c801b02ba2194545885b149e048c035831d0a1e1dbc52e863b1062037410f8067239a15dc2c781cd1b7d037628788c3111603742c485f911aa05048f589a08203006c355885d161205744328a8b10b62cbc28782370ede18a452e80450a8a3ce458b88d4808b018c4f84041804a01b400d806b005e00ec0e7939d0d56217442d886515c22c243ce8b2f1516009e0ae850f046e1dbc52e88c30c76009c3a988b0804f012440d87eb0ee6009c04589da804b00bc020806900d60c7401d86ab008a263c012898d039e0402022c04100d60c7402286ab10ca2cfc855885b149e2b6442e8b09007601a409681cf01b203c4095812510ca2a2c42d8ad91ec2268409388f8825b216c5278ad910ba2c240968068825717e44ac4045808201ac034831d02561aac42e8b4716fe00ec022885b149e2b6442e8b09025b04944d28025134504ae355885d168e01a45bf80d30256216c5278ad916120494874412b80821aac42e8b4700d600ec5bf831d00d2073c198885b149e2b645848ae1004a147407b80f1134a053c7108186808301040958b8880eb01d41388a5a825701ac9cf8041805e01ac034803b0082261c09586ab10b62b6452780b7020104ae9ce81018bf2262a020c06902021aac035803b10ba216c5848b4715b2293c5bf8041024b3f9409b80d904c2041e078888b23d220c205bc1cf15762d6c0d4865b0506030c05b832680832174584806b063a010487481cf00261724198410180d21aac035939d10ba216c5848b4715b2293c5bf80d90bf22684078804704c203140a8888b13a620c4774863b02d503de06c80f5020e20c2035c09b01ee006c036806b066e01e42f186ab12c6051c42e862915c24a944f08b67145903de0e3806900d60cdc355885d10b62c2456c826101b2) (ReplayFast.packedGroup 5 0x1aac001885d10b62c2452780cd273a015c0d34005800e00040c28005000600240038001030a2d6c1d8865b0baa06a406882fd0225002600382d9000600040c280791dc616e40c9800f209d00162fc89a1115a0012003c001030a01e400188a90bf617e44b889b5039e26dc4cf8007012e1aac42e80311612271c39680771381001e000818500f2000c2fc89b5039e26dc01988a90036271c00389b90d56217442d8b331612036400c40078002006c4e3899f000617e44da85fb12e222a49ce801312ae27040238c7480070004001801b038e061400380b101c6038407c808701aa002404892990a2a056c43a81150b3616746148b450142029c38e87610b8209fc14182fb03222f5c0644009800e021c001807f0bca02f4740803a800f026c00480070006071c00d85e300be2782004c09b038e001c16c8001030a01e45168389237e046a003c00119d10016664883e8007000403480030162038c04780e101f2021c0798665030a03540868255126a02fc808809d09062aa42848091011239e433280b1000203e4070808f014605e42f2888d18ae02f44408887111201445848a8b0e66022434d80cc800701a40008185146a026c00180d10d56048c599883f19d1000e0348001030a28d400280030d56216c56c854f02090016000818500f23a04516400380020614355885d1612036442d8ad9116a26e413081290262041a000c02f0006000400d8025011e038c058831d003a143c2d1800505c6035c3b7887510de21e460887a70f362a2c008809108de2e9c4498e210112001c05e939d02f2002c09d822d07c60b7c0048197025d001e2878e2108de2e9c0198463185a3fbc003858f0a961cac1374011804a000400d80b1000a0b8c00e8003039e015403840078a1e118c6168fef0b1e12142a5857702ee0da40cb8390800b0004001867900360094058850f000a02440e6854302b21ffc40b8c2d017a2d6c2e7808101450016000800300360094058850f003a073c05e8463039a018c2a1862900c1000e00e85a3004a021c000801b011e038c058831d0a1e0044048846f005a000c0518179192a001407e8eed01a900160bc80a3012211bc058850f01c63cdc00292a71c42001c43e823f0ffe205c09e810a800f18ec31e80490fa60de40038e731b1a0052016c03f0161000e0128087042e000400d80250022024423780b10a1e00742d18087011e070406a80370112014c001802d174e167416f87f115c21c640d08a4f102e02e43c281b911863b0c4224037804a0004043819d0622132c01b811f206e1c1497b8dae807f0b8c06b859901d9004600e80250002004400d80b10a1e)) (q (ReplayFast.packedGroup 4 0xc0e780bd000e03bc06a801b0002038404780b10a1e118c12c811510f202745458c61179e022400f80a2800f1b94002800101c2023c07180b1000616f406a810d003a24d410085a30f4e30a402c87c30f822c2456c80cd04b2036409488d301b618ec0908a86800b00bc0028095133a00044c480ab1142000c82c85f91316073c4c68007131e0034355885d10b6039c5848ad901d604a40144007800a000c00080950bf2262c4ce898901562d6c9ce93690cb6254c5df8adb182d001600185bd0002061400280af000e027c004808d0d56216c52785fb0bf2020c049800b0132006c037803500562eec02d80ba801700142fd8007013e00040c28009011a1aac42d8a4f15b202bc01a811d1776000c2de81490252326c78b874c80130014003809f0002061400180090132006c2fc8093273a00e40524009800a000c37285f901264e740224007800a00040c28079004e000a002c001030a001c0048005001617ec2fc800f1836006c001800116123dd494c89e312ea01dc4e4400f85b227a44fb89b30d560e1c08e80cf10ba00cc5a380171045002e000818518360014004800700022c240668699030a2d1c5bf80d904b21aac42d886716661ccc01e82dd004100160048007000a002c2fc89d91392017c00d400b800a001c000818500f2) (ReplayFast.packedGroup 2 0x178001000a02c407c800701de006c00480911e4221e45458875168a304400e85a3011e000c051802302b5000e002800101520024048808f01aa02c4070800701de006c28a8115014e022407c8003273a2d7c05e8f0b1ad61352004c005003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2314775 : (runProg 6 (evenMask 217) (s2314775,get4 s2314775 0) p2314775).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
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
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h48 h52 h56 h58 h59 h64 h89 h93
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u25 := (R u89 Z1216 89)
  have u29 := (R u93 Z1428 93)
  have u112 := (R u48 Z2435 48)
  have u116 := (R u52 Z2647 52)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u89 Z2934 89) 121)
  have u123 := (R u121 (R u89 Z2938 89) 121)
  have u125 := (R u121 (R u89 Z2941 89) 121)
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u90 := (R u121 (R u93 (R u89 Z1249 89) 93) 121)
  have u91 := (R u121 (R u93 (R u89 Z1255 89) 93) 121)
  have u81 := (R u121 (R u93 (R u89 Z1260 89) 93) 121)
  have u73 := (R u121 (R u93 (R u89 Z1261 89) 93) 121)
  have good : Claims4 f s2314775 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3719,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u6 Z1073 6),Z4138,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1905,(R u52 Z2671 52)⟩,⟨⟨Z315,Z3882,Z315,Z315⟩,(R (R Z1345 u25 25) u59 59),Z2117,Z2847⟩,⟨⟨Z580,Z3967,Z580,Z580⟩,Z1544,(R (R Z2325 u105 105) u125 125),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R Z789 u112 112),Z4045,(R Z789 u112 112),(R Z789 u112 112)⟩,Z1725,(R u48 Z2444 48),Z3479⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3764,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u7 Z1113 7),Z4167,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u70 Z1947 70),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z431,(R Z3907 u90 90),Z431,Z431⟩,Z1387,Z2170,(R u57 Z2923 57)⟩,⟨⟨(R u6 Z651 6),(R Z3985 u91 91),(R u6 Z651 6),(R u6 Z651 6)⟩,Z1595,(R u48 Z2343 48),Z3321⟩,⟨⟨Z868,(R Z4065 u91 91),Z868,Z868⟩,Z1763,(R u57 Z2506 57),Z3550⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3826,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u71 Z1152 71),Z1979,Z2771⟩,⟨⟨Z484,Z3927,Z484,Z484⟩,(R u93 (R u89 Z1455 89) 93),(R (R Z2222 u105 105) u123 123),(R u57 Z3117 57)⟩,⟨⟨(R u7 Z694 7),Z4005,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1634,(R Z2381 u112 112),Z3375⟩,⟨⟨Z951,Z4097,Z951,Z951⟩,Z1798,(R u52 Z2598 52),Z3614⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3861,(R u7 Z286 7),(R u7 Z286 7)⟩,(R Z1212 u120 120),(R u56 (R u48 Z2025 48) 56),(R u56 Z2809 56)⟩,⟨⟨Z554,(R Z3947 u90 90),Z554,Z554⟩,Z1500,Z2276,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u71 Z730 71),Z4025,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u65 Z1673 65),Z2399,Z3424⟩,⟨⟨(R Z1001 u116 116),Z4117,(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1866,(R u52 Z2651 52),Z3654⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3733,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1079,Z4150,Z1079,Z1079⟩,(R u6 Z1915 6),Z2719⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3886,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1375,(R (R Z2141 u44 44) u58 58),(R Z2856 u120 120)⟩,⟨⟨(R u93 Z616 93),Z3973,(R u93 Z616 93),(R u93 Z616 93)⟩,(R Z1558 u29 29),Z2329,Z3294⟩,⟨⟨(R u1 Z798 1),(R Z4050 u90 90),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1733,(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3495⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3780,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1122 7),Z1952,Z2753⟩,⟨⟨Z440,Z3913,Z440,Z440⟩,Z1391,(R (R Z2191 u44 44) u59 59),Z3052⟩,⟨⟨(R u70 Z667 70),Z3991,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1611 u64 64),Z2354,Z3328⟩,⟨⟨Z898,(R Z4070 u91 91),Z898,Z898⟩,Z1774,Z2547,Z3569⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3831,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1158,(R u71 Z1994 71),Z2787⟩,⟨⟨Z496,Z3933,Z496,Z496⟩,(R u93 (R u89 Z1465 89) 93),Z2257,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u7 Z701 7),Z4011,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1638,(R u48 Z2385 48),Z3382⟩,⟨⟨Z972,Z4102,Z972,Z972⟩,(R u52 Z1809 52),Z2613,Z3619⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3866,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1283,(R (R Z2062 u112 112) u120 120),(R u56 Z2813 56)⟩,⟨⟨Z562,Z3953,Z562,Z562⟩,(R u93 Z1510 93),Z2297,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u48 Z743 48),Z4030,(R u48 Z743 48),(R u48 Z743 48)⟩,Z1695,Z2421,Z3433⟩,⟨⟨Z1005,Z4122,Z1005,Z1005⟩,Z1879,(R u52 Z2655 52),Z3666⟩⟩⟩,⟨⟨⟨⟨Z35,Z3749,Z35,Z35⟩,⟨(R u70 Z1093 70),Z4155,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u6 Z1924 6),Z2724⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3898,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1379,Z2158,(R u56 Z2863 56)⟩,⟨⟨(R u6 Z635 6),Z3977,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u93 Z1564 93),(R u48 Z2333 48),(R Z3313 u112 112)⟩,⟨⟨(R Z814 u25 25),(R Z4054 u90 90),(R Z814 u25 25),(R Z814 u25 25)⟩,Z1744,(R u57 Z2490 57),Z3505⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3789,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1130 7),(R u7 Z1967 7),(R u56 Z2757 56)⟩,⟨⟨(R (R Z468 u73 73) u90 90),Z3917,(R (R Z468 u73 73) u90 90),(R (R Z468 u73 73) u90 90)⟩,Z1418,(R (R Z2195 u44 44) u59 59),(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨⟨(R u70 Z674 70),Z3995,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1620,Z2363,Z3337⟩,⟨⟨Z909,(R Z4075 u91 91),Z909,Z909⟩,Z1780,Z2586,Z3575⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3837,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u56 Z1172 56),(R u71 Z2002 71),(R Z2800 u120 120)⟩,⟨⟨(R (R Z526 u73 73) u91 91),Z3937,(R (R Z526 u73 73) u91 91),(R (R Z526 u73 73) u91 91)⟩,(R (R u93 Z1478 93) u125 125),Z2264,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u71 Z714 71),Z4015,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u1 Z1647 1),(R u48 Z2389 48),Z3388⟩,⟨⟨Z982,Z4107,Z982,Z982⟩,(R Z1846 u116 116),(R (R (R Z2642 u113 113) u116 116) u123 123),Z3635⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3874,(R u71 Z303 71),(R u71 Z303 71)⟩,(R (R Z1292 u25 25) u58 58),(R u57 Z2072 57),Z2820⟩,⟨⟨Z568,Z3957,Z568,Z568⟩,Z1522,Z2301,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u48 Z752 48),Z4035,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1705,Z2427,Z3439⟩,⟨⟨(R u93 Z1039 93),Z4127,(R u93 Z1039 93),(R u93 Z1039 93)⟩,Z1886,(R u56 (R u52 Z2659 52) 56),Z3707⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3760,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u70 Z1100 70),Z4160,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u70 Z1940 70),Z2730⟩,⟨⟨(R u1 Z379 1),Z3903,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1383,(R (R Z2166 u105 105) u122 122),(R u56 (R u52 Z2872 52) 56)⟩,⟨⟨(R u6 Z644 6),Z3981,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u93 Z1576 93),Z2339,Z3317⟩,⟨⟨Z854,(R Z4060 u90 90),Z854,Z854⟩,Z1751,(R u57 Z2499 57),Z3524⟩⟩,⟨⟨⟨Z188,Z3803,Z188,Z188⟩,(R u71 Z1144 71),(R u7 Z1974 7),(R u56 Z2764 56)⟩,⟨⟨Z477,Z3921,Z477,Z477⟩,(R (R Z1422 u90 90) u91 91),(R (R Z2217 u105 105) u123 123),(R u57 Z3106 57)⟩,⟨⟨Z682,Z4001,Z682,Z682⟩,Z1626,(R Z2376 u112 112),Z3352⟩,⟨⟨Z921,Z4092,Z921,Z921⟩,Z1789,(R (R (R Z2591 u113 113) u116 116) u122 122),Z3609⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3854,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1190,Z2011,(R Z2805 u120 120)⟩,⟨⟨(R Z550 u44 44),Z3943,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1494,(R Z2271 u112 112),Z3204⟩,⟨⟨(R u71 Z723 71),Z4020,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u1 Z1655 1),Z2394,Z3413⟩,⟨⟨Z991,Z4112,Z991,Z991⟩,(R Z1850 u116 116),(R (R Z2646 u113 113) u123 123),Z3645⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3878,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1328,(R u57 Z2080 57),Z2843⟩,⟨⟨Z576,Z3961,Z576,Z576⟩,Z1539,Z2311,Z3247⟩,⟨⟨Z768,Z4039,Z768,Z768⟩,Z1716,(R Z2432 u112 112),Z3446⟩,⟨⟨(R u6 Z1060 6),Z4133,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1895,(R u56 (R u52 Z2664 52) 56),Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3721,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u6 Z1074 6),Z4139,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u6 Z1909 6),Z2700⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3883,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R (R Z1346 u25 25) u59 59),Z2124,Z2849⟩,⟨⟨(R (R Z601 u5 5) u29 29),Z3968,(R (R Z601 u5 5) u29 29),(R (R Z601 u5 5) u29 29)⟩,Z1552,(R Z2326 u125 125),(R Z3261 u125 125)⟩,⟨⟨(R Z790 u112 112),Z4046,(R Z790 u112 112),(R Z790 u112 112)⟩,Z1727,(R u48 Z2450 48),Z3481⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3775,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1116 7),(R u70 Z1949 70),(R Z2750 u125 125)⟩,⟨⟨Z433,(R Z3908 u90 90),Z433,Z433⟩,Z1388,Z2181,(R u57 Z2924 57)⟩,⟨⟨(R u6 Z653 6),(R Z3986 u91 91),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1601,(R u48 Z2345 48),Z3323⟩,⟨⟨Z884,(R Z4066 u91 91),Z884,Z884⟩,Z1768,Z2541,Z3563⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3827,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u71 Z1153 71),(R u71 Z1988 71),Z2784⟩,⟨⟨Z490,Z3928,Z490,Z490⟩,(R u93 Z1457 93),Z2251,(R u57 Z3122 57)⟩,⟨⟨(R u7 Z695 7),Z4006,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1635,Z2382,Z3376⟩,⟨⟨Z952,Z4099,Z952,Z952⟩,Z1799,(R u52 Z2604 52),Z3615⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3862,(R u7 Z287 7),(R u7 Z287 7)⟩,(R Z1213 u120 120),(R u56 (R u48 Z2028 48) 56),(R u56 Z2810 56)⟩,⟨⟨Z555,(R Z3948 u90 90),Z555,Z555⟩,(R Z1502 u29 29),Z2278,(R Z3210 u122 122)⟩,⟨⟨(R u71 Z732 71),Z4026,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u65 Z1679 65),Z2401,Z3425⟩,⟨⟨(R Z1002 u116 116),Z4118,(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1869,(R u56 (R u52 Z2652 52) 56),Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3735,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u70 Z1086 70),Z4151,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u6 Z1918 6),Z2721⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3895,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1376,(R Z2142 u58 58),(R Z2857 u120 120)⟩,⟨⟨(R u93 Z622 93),Z3974,(R u93 Z622 93),(R u93 Z622 93)⟩,(R Z1560 u29 29),(R u48 Z2330 48),Z3297⟩,⟨⟨(R u1 Z802 1),(R Z4051 u90 90),(R u1 Z802 1),(R u1 Z802 1)⟩,Z1736,(R (R u48 Z2459 48) u64 64),Z3498⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3783,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1124 7),Z1958,(R u56 Z2754 56)⟩,⟨⟨Z442,Z3914,Z442,Z442⟩,Z1392,(R Z2192 u44 44),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u70 Z668 70),Z3992,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1612 u64 64),Z2360,Z3331⟩,⟨⟨Z900,(R Z4071 u91 91),Z900,Z900⟩,Z1775,Z2548,Z3570⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3832,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1163,(R u71 Z1997 71),Z2788⟩,⟨⟨Z507,Z3934,Z507,Z507⟩,(R u93 (R u89 Z1466 89) 93),Z2258,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u7 Z703 7),Z4012,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1639,(R u48 Z2386 48),Z3384⟩,⟨⟨Z978,Z4103,Z978,Z978⟩,(R Z1821 u44 44),(R Z2620 u59 59),Z3620⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3868,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1286,(R (R Z2063 u112 112) u120 120),(R u56 Z2814 56)⟩,⟨⟨Z563,Z3954,Z563,Z563⟩,(R u93 Z1511 93),Z2298,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u48 Z746 48),Z4031,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1698,Z2422,Z3434⟩,⟨⟨(R (R Z1025 u5 5) u29 29),Z4123,(R (R Z1025 u5 5) u29 29),(R (R Z1025 u5 5) u29 29)⟩,Z1881,(R u52 Z2656 52),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3756,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u70 Z1095 70),Z4156,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u6 Z1925 6),Z2725⟩,⟨⟨(R u1 Z370 1),Z3900,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1380,Z2161,(R u56 (R u52 Z2865 52) 56)⟩,⟨⟨(R u6 Z638 6),Z3978,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1569,Z2334,(R (R Z3314 u112 112) u120 120)⟩,⟨⟨Z845,(R Z4056 u90 90),Z845,Z845⟩,Z1745,(R u57 Z2493 57),Z3509⟩⟩,⟨⟨⟨Z141,Z3793,Z141,Z141⟩,Z1132,(R u7 Z1968 7),Z2758⟩,⟨⟨(R (R Z471 u73 73) u90 90),Z3918,(R (R Z471 u73 73) u90 90),(R (R Z471 u73 73) u90 90)⟩,Z1419,(R Z2196 u59 59),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u70 Z676 70),Z3996,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1622,Z2365,Z3339⟩,⟨⟨Z913,(R Z4076 u91 91),Z913,Z913⟩,Z1783,(R (R (R Z2588 u113 113) u116 116) u122 122),Z3578⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3839,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u56 Z1178 56),(R u71 Z2003 71),(R Z2801 u120 120)⟩,⟨⟨Z527,Z3938,Z527,Z527⟩,Z1481,Z2265,Z3198⟩,⟨⟨(R u71 Z717 71),(R Z4016 u90 90),(R u71 Z717 71),(R u71 Z717 71)⟩,(R u1 Z1649 1),(R u48 Z2390 48),Z3390⟩,⟨⟨Z983,Z4108,Z983,Z983⟩,Z1847,(R (R Z2643 u113 113) u116 116),Z3641⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3875,(R u71 Z308 71),(R u71 Z308 71)⟩,(R (R Z1293 u25 25) u58 58),(R u57 Z2074 57),Z2821⟩,⟨⟨Z569,Z3958,Z569,Z569⟩,Z1523,Z2302,(R Z3237 u59 59)⟩,⟨⟨(R u48 Z755 48),Z4036,(R u48 Z755 48),(R u48 Z755 48)⟩,Z1707,(R Z2429 u112 112),Z3441⟩,⟨⟨(R u93 Z1045 93),Z4129,(R u93 Z1045 93),(R u93 Z1045 93)⟩,Z1889,(R u56 (R u52 Z2660 52) 56),Z3708⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3761,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u70 Z1102 70),Z4161,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u70 Z1941 70),Z2736⟩,⟨⟨(R Z391 u25 25),Z3904,(R Z391 u25 25),(R Z391 u25 25)⟩,Z1384,(R (R Z2167 u105 105) u122 122),(R u56 Z2875 56)⟩,⟨⟨(R u6 Z647 6),Z3982,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1585 u91 91),(R u48 Z2340 48),Z3318⟩,⟨⟨Z856,(R Z4061 u90 90),Z856,Z856⟩,Z1754,(R u57 Z2502 57),Z3531⟩⟩,⟨⟨⟨Z189,Z3805,Z189,Z189⟩,(R u71 Z1146 71),(R u7 Z1976 7),(R u56 Z2767 56)⟩,⟨⟨Z478,Z3922,Z478,Z478⟩,(R (R Z1423 u90 90) u91 91),(R (R Z2219 u105 105) u123 123),(R u57 Z3110 57)⟩,⟨⟨Z686,Z4002,Z686,Z686⟩,Z1628,(R Z2377 u112 112),Z3359⟩,⟨⟨Z931,Z4093,Z931,Z931⟩,Z1794,(R (R Z2592 u113 113) u122 122),Z3610⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3858,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1191,(R u48 Z2016 48),Z2806⟩,⟨⟨(R Z551 u44 44),Z3944,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1496,(R Z2272 u112 112),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u71 Z726 71),Z4021,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u1 Z1656 1),Z2395,Z3415⟩,⟨⟨Z998,Z4113,Z998,Z998⟩,(R Z1851 u116 116),(R u56 (R u52 Z2648 52) 56),Z3651⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3879,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1339,(R u57 Z2081 57),Z2844⟩,⟨⟨Z577,Z3962,Z577,Z577⟩,Z1540,Z2317,Z3257⟩,⟨⟨Z771,Z4041,Z771,Z771⟩,Z1721,(R Z2433 u112 112),Z3469⟩,⟨⟨(R u6 Z1063 6),Z4134,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1900 u69 69),(R u56 (R u52 Z2665 52) 56),Z3715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3722,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u6 Z1076 6),Z4147,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u6 Z1912 6),Z2703⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3884,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R Z1347 u59 59),(R (R Z2138 u44 44) u58 58),Z2850⟩,⟨⟨(R u93 Z609 93),Z3969,(R u93 Z609 93),(R u93 Z609 93)⟩,Z1553,(R (R Z2327 u105 105) u125 125),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R Z791 u112 112),Z4047,(R Z791 u112 112),(R Z791 u112 112)⟩,Z1730,(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3488⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3776,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1118 7),(R u70 Z1950 70),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z434,(R Z3909 u91 91),Z434,Z434⟩,Z1389,Z2185,(R u57 Z2926 57)⟩,⟨⟨(R u70 Z661 70),Z3989,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1609 u64 64),Z2346,Z3325⟩,⟨⟨(R (R Z892 u81 81) u90 90),(R Z4067 u91 91),(R (R Z892 u81 81) u90 90),(R (R Z892 u81 81) u90 90)⟩,Z1769,(R u52 Z2544 52),Z3564⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3829,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u71 Z1155 71),(R u71 Z1991 71),Z2785⟩,⟨⟨Z493,Z3929,Z493,Z493⟩,(R u93 (R u89 Z1459 89) 93),Z2252,(R Z3129 u29 29)⟩,⟨⟨(R u7 Z697 7),Z4009,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1636,(R u48 Z2383 48),Z3378⟩,⟨⟨(R u52 Z955 52),Z4100,(R u52 Z955 52),(R u52 Z955 52)⟩,Z1800,Z2606,Z3616⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3863,(R u7 Z292 7),(R u7 Z292 7)⟩,Z1280,Z2038,(R u56 Z2811 56)⟩,⟨⟨Z556,(R Z3949 u91 91),Z556,Z556⟩,(R Z1505 u29 29),Z2281,Z3211⟩,⟨⟨Z735,Z4027,Z735,Z735⟩,(R (R Z1687 u105 105) u113 113),Z2419,Z3427⟩,⟨⟨(R Z1003 u116 116),Z4120,(R Z1003 u116 116),(R Z1003 u116 116)⟩,(R Z1874 u5 5),(R u56 (R u52 Z2653 52) 56),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3737,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u70 Z1089 70),Z4152,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u6 Z1920 6),Z2722⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3896,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1377,(R (R Z2143 u44 44) u58 58),(R u56 (R u52 Z2860 52) 56)⟩,⟨⟨(R (R Z628 u69 69) u73 73),Z3975,(R (R Z628 u69 69) u73 73),(R (R Z628 u69 69) u73 73)⟩,(R u93 Z1562 93),(R u48 Z2331 48),Z3303⟩,⟨⟨(R u1 Z804 1),(R Z4052 u90 90),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1741,(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3500⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3786,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1127 7),(R u7 Z1962 7),(R u56 Z2755 56)⟩,⟨⟨Z443,Z3915,Z443,Z443⟩,Z1394,(R (R Z2193 u44 44) u59 59),Z3097⟩,⟨⟨(R u70 Z670 70),Z3993,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1613 u64 64),Z2361,Z3333⟩,⟨⟨Z903,(R Z4072 u91 91),Z903,Z903⟩,Z1777,(R u52 Z2557 52),Z3572⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3833,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u56 Z1167 56),(R u71 Z1999 71),Z2796⟩,⟨⟨(R (R Z521 u73 73) u91 91),Z3935,(R (R Z521 u73 73) u91 91),(R (R Z521 u73 73) u91 91)⟩,(R u93 Z1468 93),Z2259,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u7 Z704 7),Z4013,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1640,(R u48 Z2387 48),Z3385⟩,⟨⟨Z979,Z4104,Z979,Z979⟩,Z1827,Z2639,Z3632⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3872,(R u71 Z301 71),(R u71 Z301 71)⟩,(R Z1290 u25 25),(R u57 Z2067 57),(R u56 Z2815 56)⟩,⟨⟨Z566,Z3955,Z566,Z566⟩,(R u93 Z1516 93),Z2299,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u48 Z749 48),(R Z4032 u90 90),(R u48 Z749 48),(R u48 Z749 48)⟩,Z1701,Z2424,Z3436⟩,⟨⟨(R (R Z1028 u5 5) u29 29),Z4125,(R (R Z1028 u5 5) u29 29),(R (R Z1028 u5 5) u29 29)⟩,Z1883,(R u52 Z2657 52),Z3686⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3758,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u70 Z1097 70),Z4157,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u70 Z1935 70),Z2726⟩,⟨⟨(R u1 Z373 1),Z3901,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1381,(R (R Z2164 u105 105) u122 122),(R u56 Z2869 56)⟩,⟨⟨(R u6 Z641 6),Z3979,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1570,Z2335,(R (R Z3315 u112 112) u120 120)⟩,⟨⟨Z847,(R Z4057 u90 90),Z847,Z847⟩,Z1746,(R u57 Z2496 57),Z3517⟩⟩,⟨⟨⟨Z164,Z3794,Z164,Z164⟩,(R u71 Z1139 71),(R u7 Z1971 7),Z2761⟩,⟨⟨(R (R Z472 u73 73) u90 90),Z3919,(R (R Z472 u73 73) u90 90),(R (R Z472 u73 73) u90 90)⟩,Z1420,Z2201,(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨⟨(R u70 Z677 70),Z3997,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1623,Z2372,Z3341⟩,⟨⟨Z916,Z4090,Z916,Z916⟩,Z1784,(R (R (R Z2589 u113 113) u116 116) u122 122),Z3579⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3840,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u56 Z1181 56),(R u71 Z2004 71),(R Z2802 u120 120)⟩,⟨⟨Z528,Z3940,Z528,Z528⟩,Z1492,Z2269,Z3199⟩,⟨⟨(R u71 Z720 71),(R Z4017 u91 91),(R u71 Z720 71),(R u71 Z720 71)⟩,(R u1 Z1650 1),(R u48 Z2392 48),Z3403⟩,⟨⟨Z985,Z4110,Z985,Z985⟩,(R Z1848 u116 116),(R (R (R Z2644 u113 113) u116 116) u123 123),Z3642⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3876,(R u71 Z309 71),(R u71 Z309 71)⟩,(R (R Z1294 u25 25) u58 58),(R u57 Z2076 57),Z2823⟩,⟨⟨Z574,Z3959,Z574,Z574⟩,(R Z1533 u90 90),Z2304,Z3245⟩,⟨⟨(R u48 Z758 48),Z4037,(R u48 Z758 48),(R u48 Z758 48)⟩,Z1710,(R Z2430 u112 112),Z3443⟩,⟨⟨(R (R Z1053 u69 69) u81 81),Z4130,(R (R Z1053 u69 69) u81 81),(R (R Z1053 u69 69) u81 81)⟩,Z1890,(R u52 Z2661 52),Z3710⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3762,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u70 Z1103 70),Z4165,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u70 Z1944 70),Z2742⟩,⟨⟨Z421,Z3905,Z421,Z421⟩,Z1385,(R (R Z2168 u105 105) u122 122),(R u56 (R u52 Z2878 52) 56)⟩,⟨⟨(R u6 Z648 6),(R Z3983 u90 90),(R u6 Z648 6),(R u6 Z648 6)⟩,Z1587,(R u48 Z2341 48),Z3319⟩,⟨⟨Z860,(R Z4062 u90 90),Z860,Z860⟩,Z1757,(R u57 Z2503 57),Z3543⟩⟩,⟨⟨⟨Z190,Z3806,Z190,Z190⟩,(R u71 Z1148 71),(R u7 Z1977 7),(R u56 Z2768 56)⟩,⟨⟨Z480,Z3925,Z480,Z480⟩,(R (R Z1424 u90 90) u91 91),(R (R Z2220 u105 105) u123 123),(R u57 Z3111 57)⟩,⟨⟨(R u7 Z688 7),Z4003,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1631,(R Z2378 u112 112),Z3372⟩,⟨⟨(R (R Z945 u81 81) u91 91),Z4095,(R (R Z945 u81 81) u91 91),(R (R Z945 u81 81) u91 91)⟩,Z1795,Z2594,Z3611⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3859,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1194,(R u56 (R u48 Z2019 48) 56),(R u56 Z2807 56)⟩,⟨⟨(R Z552 u44 44),Z3945,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1497,(R Z2274 u112 112),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u71 Z727 71),Z4022,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u1 Z1659 1),Z2396,Z3417⟩,⟨⟨(R Z999 u116 116),Z4114,(R Z999 u116 116),(R Z999 u116 116)⟩,Z1852,(R u52 Z2649 52),Z3652⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3880,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1343 u25 25),(R u57 Z2083 57),Z2845⟩,⟨⟨Z578,Z3965,Z578,Z578⟩,Z1541,(R (R Z2323 u105 105) u125 125),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z777,Z4042,Z777,Z777⟩,Z1722,(R u48 Z2437 48),Z3470⟩,⟨⟨(R u6 Z1069 6),Z4135,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1901 u69 69),(R u56 (R u52 Z2666 52) 56),Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3724,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u6 Z1077 6),Z4148,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u6 Z1914 6),Z2712⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3885,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R (R Z1348 u25 25) u59 59),(R (R Z2140 u44 44) u58 58),(R Z2855 u120 120)⟩,⟨⟨Z610,Z3970,Z610,Z610⟩,(R Z1555 u29 29),(R (R Z2328 u105 105) u125 125),Z3291⟩,⟨⟨(R u1 Z795 1),(R (R Z4048 u90 90) u91 91),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1731,(R u48 (R Z2457 u44 44) 48),Z3491⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3778,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1120 7),(R u70 Z1951 70),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z437,(R Z3910 u91 91),Z437,Z437⟩,Z1390,Z2188,(R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59)⟩,⟨⟨(R u70 Z664 70),Z3990,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1610 u64 64),Z2348,Z3327⟩,⟨⟨(R (R Z896 u81 81) u90 90),(R Z4068 u91 91),(R (R Z896 u81 81) u90 90),(R (R Z896 u81 81) u90 90)⟩,Z1773,(R u52 Z2545 52),Z3566⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3830,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u71 Z1156 71),(R u71 Z1993 71),Z2786⟩,⟨⟨Z495,Z3930,Z495,Z495⟩,(R u93 (R u89 Z1460 89) 93),Z2253,Z3158⟩,⟨⟨(R u7 Z700 7),Z4010,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1637,(R u48 Z2384 48),Z3380⟩,⟨⟨(R u52 Z964 52),Z4101,(R u52 Z964 52),(R u52 Z964 52)⟩,(R u52 Z1802 52),Z2607,Z3617⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3864,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1281,(R (R Z2061 u112 112) u120 120),(R u56 Z2812 56)⟩,⟨⟨Z561,(R Z3950 u91 91),Z561,Z561⟩,(R u93 Z1509 93),Z2287,Z3231⟩,⟨⟨Z739,Z4029,Z739,Z739⟩,Z1693,Z2420,Z3432⟩,⟨⟨Z1004,Z4121,Z1004,Z1004⟩,(R Z1875 u5 5),(R u56 (R u52 Z2654 52) 56),Z3663⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),Z3739,(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81)⟩,⟨(R u70 Z1091 70),Z4153,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u6 Z1923 6),Z2723⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3897,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1378,Z2154,(R u56 Z2862 56)⟩,⟨⟨Z633,Z3976,Z633,Z633⟩,(R u93 Z1563 93),(R u48 Z2332 48),(R (R Z3311 u112 112) u120 120)⟩,⟨⟨(R u1 Z808 1),(R Z4053 u90 90),(R u1 Z808 1),(R u1 Z808 1)⟩,Z1742,(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3501⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3787,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1129 7),(R u7 Z1965 7),(R u56 Z2756 56)⟩,⟨⟨Z460,Z3916,Z460,Z460⟩,Z1395,(R (R Z2194 u44 44) u59 59),(R (R (R Z3099 u116 116) u122 122) u123 123)⟩,⟨⟨(R u70 Z673 70),Z3994,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1615,Z2362,Z3335⟩,⟨⟨Z907,(R Z4074 u91 91),Z907,Z907⟩,Z1778,(R Z2566 u58 58),Z3574⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3835,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u56 Z1170 56),(R u71 Z2000 71),Z2797⟩,⟨⟨(R (R Z524 u73 73) u91 91),Z3936,(R (R Z524 u73 73) u91 91),(R (R Z524 u73 73) u91 91)⟩,(R u93 (R u89 Z1471 89) 93),Z2263,(R Z3183 u58 58)⟩,⟨⟨(R u7 Z706 7),Z4014,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u1 Z1644 1),(R u48 Z2388 48),Z3386⟩,⟨⟨Z980,Z4106,Z980,Z980⟩,Z1834,(R (R (R Z2641 u113 113) u116 116) u123 123),Z3633⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3873,(R u71 Z302 71),(R u71 Z302 71)⟩,(R (R Z1291 u25 25) u58 58),(R u57 Z2070 57),Z2817⟩,⟨⟨Z567,Z3956,Z567,Z567⟩,(R u93 Z1517 93),Z2300,(R Z3235 u64 64)⟩,⟨⟨Z751,(R Z4033 u91 91),Z751,Z751⟩,Z1704,Z2425,Z3437⟩,⟨⟨(R u93 Z1032 93),Z4126,(R u93 Z1032 93),(R u93 Z1032 93)⟩,Z1884,(R u56 (R u52 Z2658 52) 56),Z3703⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3759,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u70 Z1099 70),Z4159,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u70 Z1938 70),Z2729⟩,⟨⟨(R u1 Z377 1),Z3902,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1382,(R Z2165 u105 105),(R u56 (R u52 Z2871 52) 56)⟩,⟨⟨(R u6 Z642 6),Z3980,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u93 Z1575 93),Z2336,(R (R Z3316 u112 112) u120 120)⟩,⟨⟨Z850,(R Z4058 u90 90),Z850,Z850⟩,Z1748,(R u57 Z2497 57),Z3521⟩⟩,⟨⟨⟨Z187,Z3801,Z187,Z187⟩,(R u71 Z1142 71),(R u7 Z1973 7),Z2762⟩,⟨⟨Z474,Z3920,Z474,Z474⟩,Z1421,Z2214,(R (R Z3103 u116 116) u123 123)⟩,⟨⟨(R u70 Z679 70),Z3998,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1624,Z2374,Z3351⟩,⟨⟨Z919,Z4091,Z919,Z919⟩,Z1786,(R (R Z2590 u113 113) u116 116),Z3602⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3841,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1184,Z2005,(R Z2803 u120 120)⟩,⟨⟨Z533,Z3942,Z533,Z533⟩,Z1493,(R Z2270 u112 112),Z3200⟩,⟨⟨(R u71 Z721 71),Z4019,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u1 Z1653 1),Z2393,Z3412⟩,⟨⟨Z988,Z4111,Z988,Z988⟩,(R Z1849 u116 116),(R (R Z2645 u116 116) u123 123),Z3644⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3877,(R u71 Z310 71),(R u71 Z310 71)⟩,(R Z1295 u58 58),(R u57 Z2078 57),Z2824⟩,⟨⟨Z575,Z3960,Z575,Z575⟩,Z1534,Z2306,Z3246⟩,⟨⟨Z760,Z4038,Z760,Z760⟩,Z1715,(R Z2431 u112 112),Z3445⟩,⟨⟨Z1057,Z4131,Z1057,Z1057⟩,Z1892,(R u52 Z2663 52),Z3712⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3763,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1110,Z4166,Z1110,Z1110⟩,(R u70 Z1946 70),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z424,Z3906,Z424,Z424⟩,Z1386,(R Z2169 u122 122),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨(R u6 Z650 6),(R Z3984 u90 90),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1590,(R u48 Z2342 48),Z3320⟩,⟨⟨Z863,(R Z4064 u91 91),Z863,Z863⟩,Z1760,(R u57 Z2505 57),Z3546⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3823,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u71 Z1150 71),(R u7 Z1978 7),Z2770⟩,⟨⟨Z481,Z3926,Z481,Z481⟩,(R (R Z1425 u90 90) u91 91),(R Z2221 u123 123),(R u57 Z3116 57)⟩,⟨⟨(R u7 Z691 7),Z4004,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1633,(R Z2379 u112 112),Z3373⟩,⟨⟨(R (R Z950 u81 81) u91 91),Z4096,(R (R Z950 u81 81) u91 91),(R (R Z950 u81 81) u91 91)⟩,Z1797,(R u52 Z2595 52),Z3613⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3860,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1200,(R u48 Z2022 48),(R u56 Z2808 56)⟩,⟨⟨(R Z553 u44 44),Z3946,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1499,(R Z2275 u112 112),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u71 Z729 71),Z4023,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u65 Z1670 65),Z2398,Z3422⟩,⟨⟨(R Z1000 u116 116),Z4116,(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1860,(R u52 Z2650 52),Z3653⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3881,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R (R Z1344 u25 25) u59 59),Z2086,Z2846⟩,⟨⟨Z579,Z3966,Z579,Z579⟩,Z1543,(R Z2324 u105 105),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R Z787 u112 112),Z4043,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1724,(R u48 Z2439 48),Z3472⟩,⟨⟨(R u6 Z1071 6),Z4137,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1902 u69 69),(R u52 Z2667 52),Z3718⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2314775 ok2314775)
