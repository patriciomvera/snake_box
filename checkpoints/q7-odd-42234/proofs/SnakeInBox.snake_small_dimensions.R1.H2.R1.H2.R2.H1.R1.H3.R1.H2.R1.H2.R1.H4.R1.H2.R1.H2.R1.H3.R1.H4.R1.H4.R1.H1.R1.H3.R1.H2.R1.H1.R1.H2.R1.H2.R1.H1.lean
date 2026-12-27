import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s1080715 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 12953526425) (lf 140202699612367) (lf 3359079)) (node (lf 100615582834835) (lf 9371810785588751483038) (lf 128108608659625) (lf 16644104312)) (node (lf 15235063971) (lf 8560262142083443769480) (lf 17248690353) (lf 128655343566906)) (node (lf 16040468655) (lf 48934106505241) (lf 141304224751809) (lf 139654620758136))) (node (node (lf 319495) (lf 102816351084699) (lf 123709622460577) (lf 3219847)) (node (lf 6789122479188201341064) (lf 9445602264933327044768) (lf 1071986469458690250) (lf 92369177608216)) (node (lf 56628540153895) (lf 14832738507) (lf 8121032793) (lf 117661166649416)) (node (lf 1499315) (lf 1008925627905540248) (lf 3383707) (lf 1499315))) (node (node (lf 918828892453732484) (lf 139100906021021) (lf 130307766132963) (lf 13422862408)) (node (lf 12684861595) (lf 1026932878448541828) (lf 139104127639725) (lf 102265856147496)) (node (lf 8560118009301034107016) (lf 16040845519) (lf 140754468700348) (lf 16912449620)) (node (lf 103366442500260) (lf 68725718605909) (lf 3178801) (lf 103366442500260))) (node (node (lf 10134659219) (lf 140200686117051) (lf 1612349146650951718) (lf 10201653272)) (node (lf 12819095703) (lf 8486466157489704943750) (lf 17114718439) (lf 119858981978166)) (node (lf 4094009381) (lf 122610110881991) (lf 70927023841345) (lf 126458870415456)) (node (lf 1515577) (lf 53332690034775) (lf 3375445) (lf 1515577)))) (node (node (node (lf 1204359) (lf 16711622809) (lf 8265145767599913156766) (lf 3539303)) (node (lf 118209782145171) (lf 35738356162593) (lf 16712016101) (lf 10201735192)) (node (lf 55528357437477) (lf 58829979639883) (lf 1153052362329948336) (lf 109964048269376)) (node (lf 12819226791) (lf 66526426865737) (lf 17249018049) (lf 12819226791))) (node (node (lf 1630343) (lf 846779546229620890) (lf 15504023779) (lf 3383707)) (node (lf 1269787) (lf 13624713411) (lf 1071985919098699946) (lf 109961363914776)) (node (lf 127005875314855) (lf 15906513101) (lf 136904835801273) (lf 126457259802696)) (node (lf 12550856883) (lf 1558297154291458074) (lf 3326221) (lf 12550856883))) (node (node (lf 1695879) (lf 139101174472877) (lf 130307766132933) (lf 14630821978)) (node (lf 14832378013) (lf 56630151028807) (lf 16980484301) (lf 119858042454056)) (node (lf 102816082665643) (lf 53331750395977) (lf 1720445434923434046) (lf 125358687682646)) (node (lf 103366442385556) (lf 123709890977997) (lf 3473719) (lf 103366442385556))) (node (node (lf 12013756563) (lf 140200686117039) (lf 1071984270166769830) (lf 12886007872)) (node (lf 53330676293663) (lf 40136939708425) (lf 17114718383) (lf 128655075131446)) (node (lf 15906218155) (lf 118761685827734) (lf 70926889590849) (lf 139653010145376)) (node (lf 31339772715033) (lf 69825364451415) (lf 3408215) (lf 31339772715033)))) (node (node (node (lf 1597587) (lf 9150449853405433495704) (lf 106390194929471084095537232) (lf 3482023)) (node (lf 7896026205551489900678) (lf 96718788228421268288176160) (lf 136904835899561) (lf 14630920282)) (node (lf 15369314469) (lf 129207314784459) (lf 1851570) (lf 123158187999296)) (node (lf 35737416605737) (lf 66526963769369) (lf 3162371) (lf 35737416605737))) (node (node (lf 6198790635083801870468) (lf 35738222026781) (lf 15772475619) (lf 3506559)) (node (lf 120409073885339) (lf 15235375299) (lf 15906726117) (lf 123155503644696)) (node (lf 8486285992611741450374) (lf 7449731147) (lf 136904768684216) (lf 139651399532616)) (node (lf 12550824083) (lf 122060556427418) (lf 3424537) (lf 12550824083))) (node (node (lf 927837191354318982) (lf 9298023808194401632412) (lf 1062977070778040484) (lf 15436128358)) (node (lf 8117414157133615939732) (lf 118210990497987) (lf 1957999) (lf 128654135607336)) (node (lf 129205167055019) (lf 15101206733) (lf 140203773386943) (lf 138552827412566)) (node (lf 11437260579666835849238) (lf 139103053766813) (lf 3440955) (lf 11437260579666835849238))) (node (node (lf 86321931657363) (lf 140200551866551) (lf 57731273498665) (lf 14362402902)) (node (lf 123708011454617) (lf 119311039013063) (lf 17248936173) (lf 105565599039546)) (node (lf 15906218149) (lf 53332287348821) (lf 17249067261) (lf 138553766936676)) (node (lf 66524816023577) (lf 140202833862875) (lf 3539287) (lf 66524816023577)))) (node (node (node (lf 1122437) (lf 105016045559979) (lf 123710025212121) (lf 3424633)) (node (lf 84628054252200188107194376) (lf 141300197744825) (lf 136904835670185) (lf 16643981329)) (node (lf 30239321546787) (lf 1053955576194228418) (lf 1024101) (lf 136352327729216)) (node (lf 11879686313) (lf 136903762043033) (lf 3449251) (lf 11879686313))) (node (node (lf 1679493) (lf 12685107373) (lf 15772442787) (lf 11275378728)) (node (lf 981871590655615122) (lf 125907840344261) (lf 139104127639781) (lf 136349643374616)) (node (lf 89464347826477860678565896) (lf 14966972619) (lf 141304224653501) (lf 15301640276)) (node (lf 12685090981) (lf 1810525) (lf 3424553) (lf 12685090981))) (node (node (lf 1450129) (lf 69823350956087) (lf 1892455) (lf 16912449541)) (node (lf 14966595743) (lf 127007486173379) (lf 16040943847) (lf 102266795671606)) (node (lf 1053944579064430763) (lf 1761367) (lf 140203706269886) (lf 136354072559706)) (node (lf 855785096552530086) (lf 1008927827197264028) (lf 3522881) (lf 855785096552530086))) (node (node (lf 1237015) (lf 140200551833759) (lf 57731139051561) (lf 15301927012)) (node (lf 1306066984232058915) (lf 128107668906181) (lf 15906709713) (lf 119859250413626)) (node (lf 4228259887) (lf 53332287348809) (lf 141304358969537) (lf 139653412798566)) (node (lf 16711622839) (lf 140202833862815) (lf 3440993) (lf 16711622839))))) (node (node (node (node (lf 1204357) (lf 16711688377) (lf 140202699612319) (lf 3424615)) (node (lf 100615985504407) (lf 9371810785588483047582) (lf 16712016103) (lf 16912449543)) (node (lf 15235113123) (lf 8560262142083443753096) (lf 1153052362330144976) (lf 136351925076026)) (node (lf 11745452199) (lf 53332287332425) (lf 17249050849) (lf 139654889193596))) (node (node (lf 1122439) (lf 855787295844221098) (lf 9445746397716005191888) (lf 3391869)) (node (lf 7969822190145161576596) (lf 9445602263833815416992) (lf 1071986469458690218) (lf 100065759117336)) (node (lf 56628540137507) (lf 15906480331) (lf 13872528070709319761976) (lf 119860189937736)) (node (lf 1532083) (lf 1117015867454570648) (lf 3178765) (lf 1532083))) (node (node (lf 9961593105864873607174) (lf 12953559213) (lf 128108474425541) (lf 688133)) (node (lf 14832345243) (lf 1026932878649892996) (lf 16980484325) (lf 105564391079976)) (node (lf 1400875) (lf 8781650092566125297862) (lf 139104060407996) (lf 17046683732)) (node (lf 103366442500244) (lf 53332555767885) (lf 3359031) (lf 103366442500244))) (node (node (lf 10403094675) (lf 106115691372719) (lf 1071984270166999238) (lf 11275395112)) (node (lf 14966579351) (lf 1646665) (lf 16040911055) (lf 123157516910646)) (node (lf 90673421238059478307651620) (lf 122610110881943) (lf 70927023808609) (lf 128657893703776)) (node (lf 35737953558569) (lf 69825498701915) (lf 3391829) (lf 35737953558569)))) (node (node (node (lf 1335431) (lf 136902151184553) (lf 9371954918371161129118) (lf 3391851)) (node (lf 118209782210711) (lf 70922862469153) (lf 15638241481) (lf 12215001142)) (node (lf 15369281699) (lf 58829979607107) (lf 1153052362061512880) (lf 12885590080)) (node (lf 16040452263) (lf 66526426865689) (lf 141303956119745) (lf 16040452263))) (node (node (lf 1122313) (lf 855786745484361882) (lf 15772459235) (lf 3408255)) (node (lf 50031738724379) (lf 15235326147) (lf 1941613) (lf 10201235480)) (node (lf 127005875298467) (lf 14832738501) (lf 140754200363224) (lf 128656283091016)) (node (lf 12282388643) (lf 122610379350219) (lf 3162383) (lf 12282388643))) (node (node (lf 1433759) (lf 139101174472861) (lf 130307766132901) (lf 15033475168)) (node (lf 12684861589) (lf 56630687899719) (lf 16980484269) (lf 123156577386536)) (node (lf 129204361732267) (lf 14027448521) (lf 1720445434923302974) (lf 126458199326806)) (node (lf 1396149973103861798) (lf 139103322218715) (lf 3506487) (lf 1396149973103861798))) (node (node (lf 801725406134829203) (lf 140200686117023) (lf 1071983720075411622) (lf 13422878792)) (node (lf 53330676293661) (lf 99135754527527676485877768) (lf 140203773485287) (lf 136351656640566)) (node (lf 12685025453) (lf 999917878962077846) (lf 70926889394241) (lf 126459138850916)) (node (lf 66524279136297) (lf 69825364418639) (lf 3424599) (lf 66524279136297)))) (node (node (node (lf 1597603) (lf 1531963) (lf 106389051217826615441096736) (lf 3252619)) (node (lf 7896026205551422750854) (lf 106115691421873) (lf 16712016073) (lf 15033573472)) (node (lf 15369347237) (lf 129207314800843) (lf 1024121) (lf 125357211287616)) (node (lf 11215908654132681342992) (lf 66526426767385) (lf 3195139) (lf 11215908654132681342992))) (node (node (lf 7379382255801213173892) (lf 68723839311931) (lf 15504007363) (lf 3539327)) (node (lf 120409073901723) (lf 1613893) (lf 16980484331) (lf 125354526933016)) (node (lf 8486322024707295297670) (lf 14966989007) (lf 1153058409375531192) (lf 14362001492)) (node (lf 12685090995) (lf 999920078253801626) (lf 3522841) (lf 12685090995))) (node (node (lf 401425) (lf 1564735) (lf 1044961022799544484) (lf 15704563818)) (node (lf 2080595991) (lf 127007083520195) (lf 69826438324327) (lf 136350717116456)) (node (lf 129205167022243) (lf 15101206729) (lf 140754603065566) (lf 139652339056726)) (node (lf 105015777091751) (lf 139103322218701) (lf 3522875) (lf 105015777091751))) (node (node (lf 10268876947) (lf 140200551866543) (lf 66527500755017) (lf 14630838362)) (node (lf 7084274890716363292816) (lf 128107668906183) (lf 16040960209) (lf 109963645616186)) (node (lf 15906349229) (lf 48934106603593) (lf 141304359002337) (lf 139653278580836)) (node (lf 12953526455) (lf 123710025195679) (lf 3391835) (lf 12953526455)))) (node (node (node (lf 1220741) (lf 105016045559963) (lf 123710025212113) (lf 3449251)) (node (lf 119307280507029) (lf 141300197744817) (lf 9150634525732254580904) (lf 16644186232)) (node (lf 56627600613411) (lf 1679437) (lf 1024085) (lf 138551351017536)) (node (lf 12953460909) (lf 136904298930377) (lf 3482023) (lf 12953460909))) (node (node (lf 1417373) (lf 12685107357) (lf 8634112179769926238370) (lf 12214902838)) (node (lf 1286173) (lf 918844288368394372) (lf 130307900350669) (lf 138548666662936)) (node (lf 8560081976655523119240) (lf 16040714443) (lf 141304224522429) (lf 15435874388)) (node (lf 12685090965) (lf 53332555817045) (lf 3457321) (lf 12685090965))) (node (node (lf 1712273) (lf 69823216705591) (lf 1612349146718330950) (lf 16912523388)) (node (lf 10671579287) (lf 127008023044291) (lf 17114718443) (lf 105565330604086)) (node (lf 1053944579064422562) (lf 1540282755513507910) (lf 2105473) (lf 138553095848026)) (node (lf 855785096552530070) (lf 1135030266232520860) (lf 3547567) (lf 855785096552530070))) (node (node (lf 47832447000599) (lf 7084410014100092207262) (lf 66527500509225) (lf 15436144742)) (node (lf 11208532131) (lf 119310502109321) (lf 15906709681) (lf 123157785346106)) (node (lf 11879702699) (lf 66526963769431) (lf 17249067201) (lf 136355146301546)) (node (lf 136902151184567) (lf 122610245099727) (lf 3490145) (lf 136902151184567))))) (node (node (node (node (lf 1335429) (lf 12416524441) (lf 140202699579599) (lf 3457383)) (node (lf 118209782161559) (lf 9371806279240076607646) (lf 15638257865) (lf 16912539772)) (node (lf 8338730055520019054755) (lf 1663051) (lf 1153052362330144944) (lf 138550948364346)) (node (lf 12819226795) (lf 66526963769429) (lf 17249050817) (lf 12819226795))) (node (node (lf 1237127) (lf 855787295844221082) (lf 9445746397716005126304) (lf 3416479)) (node (lf 7969822190145161576584) (lf 5033730115) (lf 1071986469458493610) (lf 102264782405656)) (node (lf 56628540203047) (lf 14027432133) (lf 141303956185273) (lf 123158724870216)) (node (lf 1466531) (lf 1117015867454455960) (lf 3195149) (lf 1466531))) (node (node (lf 1302663) (lf 12953559197) (lf 128108474425509) (lf 1089620)) (node (lf 10805813397) (lf 1630279) (lf 15906676941) (lf 109962437656616)) (node (lf 58827831877675) (lf 1712209) (lf 1153060608667254972) (lf 119861129461846)) (node (lf 101167016476820) (lf 68725987057749) (lf 3408183) (lf 101167016476820))) (node (node (lf 10403111059) (lf 106115691372703) (lf 1071984270166999206) (lf 12214919222)) (node (lf 14966841503) (lf 44535120453701) (lf 16040911023) (lf 125356540198966)) (node (lf 11611234469) (lf 122060287959238) (lf 70927023808577) (lf 136354475212896)) (node (lf 35737953558553) (lf 53332690034719) (lf 3424597) (lf 35737953558553)))) (node (node (node (lf 1597575) (lf 136902151184537) (lf 9371954918370892693662) (lf 3457387)) (node (lf 6715326495144419672198) (lf 96718788228421268288241712) (lf 15638241449) (lf 688145)) (node (lf 11611218085) (lf 120410416455883) (lf 1153051262549885104) (lf 117660629778496)) (node (lf 16040583343) (lf 66526963769417) (lf 17248821441) (lf 16040583343))) (node (node (lf 40134926082057) (lf 1548349) (lf 15369789635) (lf 3441023)) (node (lf 50031738740763) (lf 13624729795) (lf 59930565189677) (lf 117657945423896)) (node (lf 127005875364007) (lf 15906480325) (lf 140754200363192) (lf 136352864600136)) (node (lf 12282388627) (lf 122610379350171) (lf 3211535) (lf 12282388627))) (node (node (lf 1695903) (lf 16980091053) (lf 128108474179749) (lf 15301640197)) (node (lf 14832345237) (lf 56630687883331) (lf 139104127590605) (lf 125355600674856)) (node (lf 129205167038635) (lf 15101206735) (lf 1720444884026638398) (lf 128657222615126)) (node (lf 1396149973103861782) (lf 123709890977949) (lf 3522871) (lf 1396149973103861782))) (node (node (lf 1220629) (lf 105015911309487) (lf 1908841) (lf 688135)) (node (lf 53330676293657) (lf 114912455614661) (lf 9372022478413690945710) (lf 138550679928886)) (node (lf 15906250925) (lf 122060220711062) (lf 70926620958785) (lf 128658162139236)) (node (lf 35737953443865) (lf 123710025195735) (lf 3473751) (lf 35737953443865)))) (node (node (node (lf 873787397950718084) (lf 1414164371881812010) (lf 106390194929471084095537184) (lf 3375481)) (node (lf 1253401) (lf 141300197744829) (lf 16712016041) (lf 15301640209)) (node (lf 8412490009117514285188) (lf 129207314768067) (lf 991333) (lf 126456722931776)) (node (lf 11879702701) (lf 136904298930391) (lf 3219847) (lf 11879702701))) (node (node (lf 7379454313395251101828) (lf 12953559227) (lf 15504007331) (lf 1187973)) (node (lf 120409073868947) (lf 125907571876035) (lf 15906726093) (lf 126454038577176)) (node (lf 89464347826474012186542088) (lf 16040730831) (lf 14020102025498287898684) (lf 14630469716)) (node (lf 12416606373) (lf 120960977551514) (lf 3391779) (lf 12416606373))) (node (node (lf 1187977) (lf 35738356244535) (lf 1062975421309026468) (lf 16643981317)) (node (lf 4228112407) (lf 118211393167559) (lf 61030076833839) (lf 138549740404776)) (node (lf 837765199746654370) (lf 8265082710607389065360) (lf 140754603065534) (lf 123159932829786)) (node (lf 105015777091735) (lf 139103322218653) (lf 3350935) (lf 105015777091735))) (node (node (lf 10537345173) (lf 140200551866527) (lf 66527500754985) (lf 15033491552)) (node (lf 8264866511433774596240) (lf 119311039013061) (lf 17248936169) (lf 12482936890)) (node (lf 8707709976289488486564) (lf 66526426882133) (lf 17249067257) (lf 136354877866086)) (node (lf 12416639145) (lf 140202833862871) (lf 3440987) (lf 12416639145)))) (node (node (node (lf 1351813) (lf 105015911276699) (lf 141302345490653) (lf 3473785)) (node (lf 101715631349911) (lf 9445602264933595545760) (lf 1630363545496281162) (lf 16912449553)) (node (lf 30239724216359) (lf 6241787981) (lf 827477) (lf 139650862661696)) (node (lf 12953460905) (lf 136904298930329) (lf 3514795) (lf 12953460905))) (node (node (lf 1679517) (lf 16980091067) (lf 1876069) (lf 12483338298)) (node (lf 10805813403) (lf 8412634141899923931268) (lf 130307900350637) (lf 139648178307096)) (node (lf 8560118005452542083208) (lf 14966972615) (lf 140754468831452) (lf 15704342612)) (node (lf 12416491669) (lf 68725987057755) (lf 3522857) (lf 12416491669))) (node (node (lf 1204243) (lf 106115691405495) (lf 1612349146718330918) (lf 17046741118)) (node (lf 12819095707) (lf 7896134315035445444742) (lf 16040943823) (lf 109963377180726)) (node (lf 1417261) (lf 1540282755513507862) (lf 70927023841401) (lf 139652607492186)) (node (lf 828762948696850582) (lf 1135030266232406172) (lf 3375433) (lf 828762948696850582))) (node (node (lf 47832446984211) (lf 9371810785588751548590) (lf 15638257893) (lf 15704580202)) (node (lf 11476967587) (lf 8560226109437932765320) (lf 17248886993) (lf 125356808634426)) (node (lf 11879702695) (lf 53332287348761) (lf 17249050873) (lf 138554169589866)) (node (lf 136901614297257) (lf 140202699612375) (lf 3514795) (lf 136901614297257))))) (node (node (node (node (lf 1597573) (lf 16711622825) (lf 140202699579551) (lf 3506535)) (node (lf 100615985488019) (lf 1581121) (lf 136904835915977) (lf 17046757502)) (node (lf 1351717) (lf 58829979623499) (lf 1071986469257216176) (lf 139650460008506)) (node (lf 16040452267) (lf 53332287332377) (lf 17249018081) (lf 16040452267))) (node (node (lf 1368199) (lf 855787295844155546) (lf 9445746397715736690848) (lf 3359103)) (node (lf 7969822190145161560200) (lf 13356277955) (lf 1062978719843958954) (lf 105563317338136)) (node (lf 100617059377319) (lf 14832771277) (lf 141303956054201) (lf 125357748158536)) (node (lf 1466515) (lf 1558297154291458122) (lf 3244301) (lf 1466515))) (node (node (lf 1433735) (lf 16980123837) (lf 125909316706469) (lf 14362386518)) (node (lf 12684894365) (lf 56629748359235) (lf 15906676909) (lf 11274977320)) (node (lf 58827831861283) (lf 53331750412361) (lf 1720445434923434078) (lf 123159664394326)) (node (lf 103366039732372) (lf 53332555767837) (lf 3424567) (lf 103366039732372))) (node (node (lf 12013723795) (lf 140200686117047) (lf 1044962122311188646) (lf 12483354682)) (node (lf 1318945) (lf 48933166964805) (lf 17114718415) (lf 126456051843126)) (node (lf 12684992683) (lf 122060287959190) (lf 70927023611969) (lf 138553498501216)) (node (lf 66524816023607) (lf 69825498701911) (lf 3359063) (lf 66524816023607)))) (node (node (node (lf 1335443) (lf 136901614182553) (lf 1843297) (lf 3342701)) (node (lf 7895918115861830975622) (lf 96718788228421268288241696) (lf 136904835899593) (lf 1187924)) (node (lf 125905692598437) (lf 120410282221763) (lf 1859763) (lf 119859653066816)) (node (lf 1450033) (lf 53332287234073) (lf 9482770506747171569856) (lf 1450033))) (node (node (lf 110512261243017) (lf 35738222026797) (lf 15369789603) (lf 3473791)) (node (lf 50031738707987) (lf 15235342531) (lf 13429788191944442740780) (lf 119856968712216)) (node (lf 6715398561535624495238) (lf 15906611405) (lf 140754200232120) (lf 138551887888456)) (node (lf 12550824099) (lf 122060556427466) (lf 3178773) (lf 12550824099))) (node (node (lf 1695919) (lf 16980091037) (lf 1062977070778040516) (lf 15301910628)) (node (lf 14832607389) (lf 56630687948871) (lf 139104127590573) (lf 126455112319016)) (node (lf 102816082649251) (lf 14027432137) (lf 141304358756543) (lf 136353804124246)) (node (lf 1396146674501730326) (lf 139103053766861) (lf 3391803) (lf 1396146674501730326))) (node (node (lf 10182728842672787832836) (lf 105015911309471) (lf 57731273498697) (lf 1106004)) (node (lf 88521357631641) (lf 128106595147973) (lf 16040960233) (lf 139650191573046)) (node (lf 12684992677) (lf 1777753) (lf 141304359002361) (lf 136354743648356)) (node (lf 66524816023593) (lf 123710025195727) (lf 3490135) (lf 66524816023593)))) (node (node (node (lf 172037) (lf 1414164371881811994) (lf 106390194929471083827036192) (lf 3408249)) (node (lf 84628054252200188107210760) (lf 106115691389105) (lf 15638012073) (lf 15302008932)) (node (lf 1368103) (lf 981897982156300482) (lf 991317) (lf 128655746220096)) (node (lf 11879702697) (lf 136903762043081) (lf 3227907) (lf 11879702697))) (node (node (lf 9887797121271134814212) (lf 139101174472891) (lf 15772442819) (lf 10201636888)) (node (lf 837756402579759250) (lf 125907840311491) (lf 15906726061) (lf 128653061865496)) (node (lf 89464347826477860678582280) (lf 13893198023) (lf 141304224653533) (lf 15033172052)) (node (lf 12685041829) (lf 122060489179290) (lf 3375401) (lf 12685041829))) (node (node (lf 1319057) (lf 69823350956091) (lf 1062977070777794724) (lf 16644087928)) (node (lf 10805829787) (lf 127008023060679) (lf 69826438291535) (lf 139649252048936)) (node (lf 1053937981860438178) (lf 12544200349672429617172) (lf 140754602934462) (lf 125358956118106)) (node (lf 105015642841239) (lf 1135030266232520908) (lf 3375425) (lf 105015642841239))) (node (node (lf 702645114753925252) (lf 140200551833775) (lf 57731273269289) (lf 15301640199)) (node (lf 8265006124671624741008) (lf 128107132035269) (lf 17248919785) (lf 117660227125306)) (node (lf 1433647) (lf 48934106603545) (lf 141304358969569) (lf 138553901154406)) (node (lf 12416639129) (lf 140202833862863) (lf 3375457) (lf 12416639129)))) (node (node (node (lf 1613957) (lf 105015911211163) (lf 123709890961617) (lf 3187075)) (node (lf 119307280490633) (lf 9445602264933595480224) (lf 1630363545496281130) (lf 16912621692)) (node (lf 56628003282983) (lf 13758980293) (lf 2039929) (lf 13422461000)) (node (lf 7084346957107568115856) (lf 136903761928345) (lf 3547567) (lf 7084346957107568115856))) (node (node (lf 1679533) (lf 139100906021037) (lf 13134568226422339960868) (lf 12885991488)) (node (lf 10537361557) (lf 1026930679425286276) (lf 139104127639757) (lf 100066832859176)) (node (lf 8560118009301034123400) (lf 16040714439) (lf 140754468831420) (lf 16643981396)) (node (lf 12684927125) (lf 53332555816989) (lf 3457325) (lf 12684927125))) (node (node (lf 1812127763) (lf 106115691405487) (lf 1612345848116068390) (lf 1187975)) (node (lf 14966579355) (lf 8486430125394151096454) (lf 16040943791) (lf 12214501430)) (node (lf 3288703013) (lf 1540279456911376406) (lf 70927023841377) (lf 125359358771296)) (node (lf 855784546461073558) (lf 1826911) (lf 3490121) (lf 855784546461073558))) (node (node (lf 47832447049751) (lf 9371810785588751548574) (lf 136904835916005) (lf 16643981319)) (node (lf 12013838499) (lf 8560262138234951729288) (lf 17248886961) (lf 126456320278586)) (node (lf 12819243183) (lf 66526426882121) (lf 141304224751841) (lf 138555109113976)) (node (lf 136901614297241) (lf 122610245099679) (lf 3375461) (lf 136901614297241))))))
set_option maxRecDepth 524288 in
private def p1080715 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1f9444f84f90a1211b41ef827704d2012c12981cb0b86172431486110bfe17dc2db860508be147444b870b0c8a12ac3fb80cf058a11b43f285410772033438f8737051610fc08381c9038e14a410487c306d10a2e17382e505d2104c208828b026d02ee236848909f2193c3ab87130dca193433b86950ed61bf436685090fee078c09084b3100a02ec0e5876d0a8217142e483b90c4a18442e785f30c0a0ea441e83a708ba02b410a8331060e08bc2ca41b38d2e22940d9805088b7125442a426b909e1434126819e836715d4203855309a2038413c826b114a094c1b087e506ce0db41cc82c510020b7c157851108de213c0db81b3114214b4236849508b61c4c35986cd03da11e222dc8a30b3622a428e870b0dbe07b422d48a98d461a9c0f1845a88df134426184ef0a5a0784103847908de166c448845b1147147439d48918a3a1b7a2cdc51d0d8d11e6372876b0e4e1b3423b845b8242166c22d4359914a1a5c2ba835907fa155c2a9881908f213a402880dd01c20ec41db836d079e228a1b0c8a50d2e15d427088910fd6120c2aa840706c211a43f6c0270fd9229e27482730aa9229620287988fcb0e5c3f248a3855a0c62450c48908ad227628e867889e713cc44e489f8a0a142c264835489f313e444ec355064e14f244dc23d0a81187e34080508b57187c2d5489985520c62402c64f1009225e42685410c8a201234fc56f0aa5186e34b861a8d1f15d4295461b8d1e1a7a2f2c61b0bc908861108510910706a4288468f8a361a3a34bc68f11061a5a2d8c61b0b61225644a862e8b9b176c2e648958f26116a449c069016d22462b884e10aa5223e1ad845b111b1e4c2f6488b847a09ea444c8650a8d221e0d18806910b069c28848838986016c02c857d09121432431c8630d35120621481110902114a440c2570a9121fe11e84c30a7d21f6214851090f701ec0f2885b04b221740e6487983f212242964797839a1e5c0e5487788fa113a43ac47b0a4521ce3f784148b3303b42b684150b32148a2fdc5fd0bf521c600880b510a121be076885b082a179c2fb460184a615522e1c5c30c02072c22e825309a21552436c6190a21166e302859b0b92072a435c3970a6121a6090845c90cf18b42e3c61b0b8d219631686038c36180a431c5170d1d218612d854c90bf10c4250485d8bde17f42e54619801e004421d45998b32186234bc51d0d2d216e03d835c90b3040428848178ace205a42bc1fd03b92156103852c90a70f2c2a0485186320eda3e3c2570f8d213e2b8853e909b15c429e45d98c660a3c2cfc59f0bb1212e269845a90930f9c2a3484789a61172422c07b04aa0732421c4830afa14b2420c56f0a7916562ca8042907f01ec0e7482189a6208241ec145028e0ea41d3883b815602bc18583070b2120e6154831f05811fe61a887f88f87019c046424b84961f0a41bc329064a113a41ac32b057520ce16d883308c60db427284e301160142419c01305b6118c23384e5025d20c619582c0905f13942854479804a00a41b686708493092426684cf08f120b621484529057092426584c908f31694020824b0a81092629e853f04921692237c46f0e5211e4367446f88de11c436245a587a21692414c24703851f9e064832f0fcd209e0c08502904b0f8420a482382de0102410c2590a91207e104852e903b0824296481b822e077240cc4db0f3d205e1f3881584b2152a409c3e70fe620463da835a8bd7186c2f545e78c52179a407c111091a1142406c4cb1017093429f4805849e093440248098596116a403c42b0a21201626480409007068c11a81c08bbb180431485dc90030a9c16f47ff89ae151a3fec1f90a611fee26280408b7b167c2de45b98c3616e23fcc4c50a191fde26487e68feb0b2c1ad47f387ce152a3f8c5870fc91fbe3de85f68f8b15543e285568fdb062402845998b3217e23f5c4830a551fa6101852e8fcf132c02047e5892614aa3f1c62d0b32171c0e5446189a611822ebc5c30c52175a3f0c5990c311f7e24c87be8fbb0ee41d847db84b2072a313c1a3044916862d086270a951f6611e82248faf07e429747d5834207e40ed45bb8b3616ea3e9c3fb06260eda3e8c4cf0081188e31286228f9f10a423f84628f9b10a43e5c1a10a211f262b187c787c6152a3d4c3950f511f1620384e900a11f0e12480408f8306840fa81dc8bc718942f147bf840e14c23dec6290c4d1eee0fd852c8f73080c29645df83f614ba2cec59d0bbd1ede25c853e8f6b17ac30d862c8f67080c2c4852c8f63134c2a447af8b0614f23d6c2c508b51eae0d081f903b91ea62c3852a8f4f0b5c1cb83688f4b0cac02047a38aee0e74297432386420c8a3d0c45308a20cb42638040867f0cfc0c680508f3f15d42a94323864614f2113c149044d1e7613a827300a11e6e21785108f33139c2b885528f2f01fc03e81228f2b17243c9c6110c09048e09181250b27164c0004791816a0ec22d6c121039516961e780408b2b16b401b85950b49168e21b8315094d164600080370b22187c2d1478f8c2a18a42e144c1898212fc020478d88020eba3c5c1a3046a0892310c25b0a91164e02185930c4216b23c4c2ab055212823c3c1ef0d7d1e163c28747071a1c823c2c37b06fe1c921bac78506ea1ccc1bd873686eb0e141ba87468f0b1cfc3a783710ec9) (q (ReplayFast.packedGroup 6 0x1812466c11108a11a4e349800b00121892465c1f903b1200e1008802811b036c04648ab8b1222aa464c00b001a00922efc58b0bbd1f4626687d0918f120c29848b383da22ca462c11b08b9230e154831f05790a3e12b828e8bff10ac2ff842b08aa114427a848b0f120aea44ac39f0c911ffe2288455091e0aea26bc4d7059222543ff464b873e192a460c2570a95105e20b83ae917b12c422743bf877e22f245fc4390a2122f605583a89177037c035441781be0ed218ec417063a105245cc4b90a8522de25c8454916b036420648b384ae22c6119828f81da0a3a1dec3c50779174e00585d2915f002c30948ad8bf61052455c4890f7520461cc883887d70fac40887fe9153150429f84cf0b4922961f3835c914710ac228489f8e3a0954377469b8d36195c410489d872e1a021e1c20d078522661cf8680912f130c3274891801a0024013488b885211f4228486d80f61aea260c4c10a7d21ae19c87e68b6716cc31943c3873214ba1a4c3c3069120e60428366906b047c08d859286930d242084833810a076a2fac121108d17462e885f5106320f410a475d8eba1cdc1b987248ebb0dc41bc871e8e8b1ed42a346918b3e18ca343c2cb111d1a16244845082c708342994109821208bc0c8814502c5164605785908d03121c29544ad8ebe1d241f0875680a31a440068009001601420b1c4ad02c519f60ff852c8cf719ec33e875507d21d1a33ec3e307ce1d1233dc7690ea60f843ae414b8296129233cc333067a0c02323c5130c2512d625a84a08953013c19c84a90c8e055233ac029004a0da2048c0e3012119ce19e82e08cdf09fc337466b84ae096c36d427f8a9619ac13f467181be02da337c6f1102a1b62335c25b0a9519a6025840c8ccf10e4332c1a50a21198e02480450819198627a84f70941197e42e81ce8727197c330838d07261ac2330c72507221aa232fc7650d720e3c3964055838607240d28114806b015401a465d8cba1afc0f286a08cbb07b40f186a28cb702240ed4653807a02da328c1c5038605bc08a464b890e14c2324c48f0a61191e25081690951190612a81e30242072c2eb828c896f10cc25b463f8abe212200ac647002918f632286688c7718fc33346398c76199231bc65b0cc5189632586608c27195c32f46118cba18922fec6530c2517ce32086108bdf18dc2fe45db8ca217ca2eac64f0bdd174e31c85da8b9f18f42ea40518c92174a011c6350b9d006600c8022806b006401a4031803200c2019c0190065003600680508017002c02840098012014200ac671002919a633780148ccf19a400a46658cca0052331c6850029198633a80148cbf1a0400a46258d0e0052309c67d0029184633580148bfb198400a45f38cf600522f7c6790029176e33180148bab199c00a45d38ce600522e7c65f0029011e0238014808b011400a402980520052013c0270029008e01180148093012400a4025804a005201bc5d5006d0006309800081f3189407c45bf8c4a17ca2dac6250b9d16ce2ed85d28b53176c2d945a78bfa17ba0b1c6110b7e058a07cc5b501f100de2d480368b2f169c01b40018b2e000225bc00d1065048e010812280af015c25b482b80d221b2410c585105516ae21585aa900b130c40247d98aca20822cdc20f0b3513ce10784f28327068c3ec406f80a6064a00bc01700dd2006247886a8367080c401405b80b606ca3fdc01f10690d5600f883085c300a417042dd80520b7216fc02905bd0afe00f82be806b008c01a419f80b60d5203bc01b00ed016602c819e81e7015c07940f780ae03da018c023006100ce011803281eb015c07a433f80520cfa046c0250119023e012808e81230094048412f804e04ba049c02501250aee00f82ba8267009c0994131804e04c2160c01f05810af600f82bc8587007c1614115803a04523f3c31f11311f1600f88388f871244298479d885612ec22846a78e72145439f43358a0a0cd4286469786da1cca306c6110c19182e312860a8c530ae422b45ab8976128418f844e896f14fc3f38540896b12d425b8040808716ac021460582d2055a2ffc32b08a9170e2898740877b0ef439a45b7831e050221fc43f082d166e24c84f9873e14ca279c02f073e0292277c4d30a8d11e624c853088df1244296443f868a0c02209c2b9089d0fd626387fa86c304a40ec43598c42152413fc2570db509f613f804b04f90ba603d838106bd0b9e1e983d500810b96072828084d707140e080cb00ed06ce1948354817702ec0128027008a011c3d5826b05ca06cc42742e5848e222a135c361017619ec01280270f5619942ba845b0cc604843f2866b08ee1554268845d0c0a18442e4826b09de213c123823d0cd2199c145c1e304aa072a135c5750aaa02ec3f2845b0d2e22942ab83f509e6011c296820304d606ce33784c3113902ee45286970aea1f1445285750fca1a5c0d984e902fe154c1fa889f092a06cc0bf84e90aea1a5c2a983f5114a1f9444f83df04ee09a40bb879d04a60d641b080bb114615d434b87e5114a0d841ac82530f3a06cc0bb84e902fe09a413b855307be0fd444f80bb112215d434b87e5114a0d841ac82530f3a06cc0bb84e902fe09a413b855307be0fd444f80bb0b3606cc1348575051607840f181e90a5e0e64353428b824206cc0bf84e90aea1a5c2a983f5114a) (ReplayFast.packedGroup 6 0x5236bc0cd00ed045613580770076045227fc7790dae12043b94155894a1284081815486ff134c1bf424589fe13dc0ba4243848a090c020495183ea06840b9488989a62224423494f8a8214f4264c4c911a50f56120823f00810a362c183d482c30584146411983c604643ed48f78eca0eec3ac461b8c3623da0b9c61b02e523f630d88fc8d17186c34543d58c360f5247cc61b11f1000e30d800291a7186c46947d18c361f4225ec61b0979130630d84c09047186c41148a98c3622a225ac61b0969002e30d800a8013186c004400d8c3600321fac61b07e90b9e30d82e6896f186c25b47f78c361fda124c61b0491092e30d824a9043186c41045a58c3616923d0c61b0f4100c630d80308067186c01940418c36010202bc2290446037402b494d8c360e04004800d001600a4234494b87c21fd24a4c42d085e184a0b8c61b11a614fc0b881c6915f186c00688ae8c3f186c20084030c3d251e30d8111119a114c1968172928b161c3f248fb8c3623ea4a1c0cf04a1174e30d800d0ba50d1e30d88d30986104a19fc61b03ba119c19f846485d70b241a382ea9283129c250818702a9173e30d800b001200342e744398942129421c818502a924fe06681c28f4b1e943bf48bb824211dc22f464f8416162432748918a1e038c45d40db81b6224249dc0e5127524f623e8464927703741d84939816208a249bc4e70aa506560ca8508926b038403548ad81da22b2499c39506c924c6190831891930edc1d780c3016d22ce01d83dc9123019405b48358c36155c19f85528eab186c00488c8877b0ef439b83c10ea9049e09381d88cb7186c005800d001218da17fc2ff06020c94160433f81c20cfa2ffc02f027d17760c583818c362242144c38105110a1e14385dc83e30e440f843db835a196a1ebc3d7007a0f6a144c1e3051111ce25885fe8043008441a437f88e60dfa2d4c3810b5122c62b388b2851f159c14745998ad622c20f8c1f10b310d261c1834889530d0425442df866e0b7a477c0fd11dd0236032808c925f186c0058009001a176a496c61b00160024006863a811f019404747ed8c361fb2448c00b112124ae3a08783114a1d42494c1ff11291fbe11b854084b7096c0e545798b6216e404b8579026910463f78410924f1ed43f94925834202140fb81dc92470684135890d001e0072490c4890f65081610281c4923f07e4296491d81fa045248dc23d0a8524660f785229197068446548a586e2229248bc1e308e2048422e86090b9a1f6a48ac56707c6205216fc2ad05bd244e259853c922301e43ea490f862a0eba486c1c500c209aa431c2af05bd186e30d8862921702d4114437f86fe1a1a484c81d0741241e40a890581da21ca481c2ab0581240605a83b4814f029c052806101250c0e129854a85c30c04170830291ff12540fe852c83b71b6438385f50e0100760ee801d03b505ce0e281c1019605ca47ec1a3038223ee11c823b008123e60d2842f038a0704228845301960cb40b9c173008123de103820900611a2e1d0803105f90f5634583d505ce1fdc11f853e8d17150429e82410fed18e6345800b0012003431c48d7885a10bc31c47a58ad21c6c2b287828ad315742b4871c8257119423182d3025600a2344c8d707610f1e344800b001a00242f740eb81d60f1c20a400380061e92469c00311a5232600188c88fa3000c3e844bd800612f2260c0030981208e00188229153000c454489180062242023c003008d198e0018662896b000c25a404580060112012c003004901260018048804f000c0134675800619d2014c00300510fd600183f485cf000c173426b800609aa3fbc0030fed092600182488497000c1254821800620822d2c0030b491e8600187a08083000c02048f587d2151a479c31f062d23c606080b6906316d42df883091df05940aa48e98a3a1752011c023040602e6476861280af030c05c4023804616141238057033a066c29f80030fee130c02a80cd0a81015e0018585048e015c15148b78386071c103811488230f9c208480581e6109232bc4930c89193e24a8532811f036c0474645873614aa31ac2df06d9165604581de8af70554251457980f2206a1aec3e906b903a607485948ab315c42ab426787c20d7201cc5790a59007e2ac84f50aad00760c48130803715ec1338554800f10ac45b4005847a071a001c8e90cae001c00180050072006c00e81c70c6a007c322851b0a3a18dc3278805114123b628b863c91d715f43f548e98a2e1912146c15f0519239e0c6828291cb0f8c2a583a904a602a411248e38b9a073a470c3f10aad237e0a884a28073001c00280030072184c287801f003a144c28a86370c9e130c22a43f787ee1e6246dc463112f119c272812e911b0ddc43d40398006001400388db0c6e1914287888d000e00e400e843d112e1ffa130c2610af2155a46dc8db0a32193a46ec0dd076d236e287801f003a122422948d98a3618da46bc339076923562e585a710b5223628e864e8bbb159c1f3866e897b12f425d804086bf0d7c446845e8b530b2c23b802d08be17741754289824201ec1658477005a0ba42f685f10b7616a42e68137012e0a240e848d3849a093c02047a58a7e14f4126824f0f49208e29f853d08a2033c41148d186a60c02170c2a705c1233e1128167045518163138229030a))) (q (q (ReplayFast.packedGroup 6 0x3941f8854f0802003417b81908ca709f4142824904960a6c0c28174843701a410d85a88ad31cf43298742835706ac2b4895c8ca71ec439d4647819a033c0e3421f809a087a2fec1f51309176e44280b68b530414034848589161fea0d5c1a103550a664bb895e852b07dc4c24191831a064211bc2370ece159c38d42378ac2157c388421f809e0a1210dc011055202e605c83b68433013406e87e7076d075e242882a820b01a419587c505321dc41aa89030586004417c80b90d620edc08280e50b4a075c00682810682066c4bc41d781ca0f2c027818d02fe10344bc827d0a22075c1b441058a9e234c29f40b98186037405b406980d2086c3d28443017222e411f82410432010418f84a6817301a43d284430946086c082823701ca0dfc10f848f056a02e210fc23701ca086c03487a50886128c0828993043e0d040068489052908de3d28237075d157647d81c68873175428c8636843f129410f83b4852b00242d4421b80d2194c22184a3020a0a5407284a9001a086a14ac0690ca6110c082890f0437122c4c9821b057508de2458992843700fc4a0414b831a052c21c4069820a1e94226898d00d2157410d853d0a8608fc120823700820c7c4b0854f052a0a0a2d4c6470c6d086e3d280690886086c2478993076a0874288426990ca1ec210dc1050f4a1134034855d131a09a413d837f130e02e400683b5043602c410e88028abb013c0c2817f0fce24041da8047043602c415b899086ff002419c8900852b110c44142938c2200542fe85f306fe176a13dc791130e0eba134c98d04e609a4200861f001a0024476426984e626343c889870f1a260a034c27b0d121e94244806884c71df437687770bea1b52100c36d06ca0e640464069820a1e94034847d07be09a44c68263050a013c3f3818d04f61e94226825308da122c24686910526080414b834505ee0fb44ae855d052a1df43c187510eee0dfc397455d8e5a1dd436986eb0e9e16a435c42958aba25ca149c1c9096a0ed20edc6ff03b61b02131c7a5089a09ec4c481a104c607cc0e0834106660a4c14a8508931f263c3a14993863e0aa415d4069888601a2134c27b0f4a04141348443131a01a4200800d0012196c28d863c932305d4020498f8e620dcc3a9427b84f6263c3d245c38a2e170a4c7c4430f9609f24aec6a512ba144c352458f87da0bdc2c746a58f021dec396874f0eea1ec416588651095154637886f70db21bcc37f86c105121a9213dc9890f4a15444c6840107e20bdc2a784430f96064413d498d809a1f9c3cd498b8a361d0a4c4c7a508860414034c51107620ebc03489868b5304842d449878fce0aa40244985834207124c1c65b0a2622ba0acc159118126063be84d30eed25fe28c85d485ef0bdc192819e92fb19d4331496f87061d1a3d2c6530f8a0ed410d85430d61194e3e2879b0ee21e94358896f050225f432983af068225fa414c1a1105125fe2c28979052615124b7c7c50f361e34329896f076525f63e283b48ca700340048653058125e62c2850891e323c42a147a580961f141da86b1075e25bc3d282f902fe06340278771053225e24bdc51d0a2e1dba4bcc5090b0610341b480db0182150a4b7c54f0a7912d603184b492db0da420647a5857e0b0c00886528ee30bdc19282c28d2305fc0c68243052a0c942844251807a00fc128429985de0a9c15f41598d2222c2082c15900261dc43d2842f089a041400580b301ca0ecc3f38311053104160d78189029e041242cc27304ea002a3d2c77112361ac23b8c7a509161dc23c2c8d30a85128e0c6818509451dc600982c10f8a00f43c2458d8b1a1422358c6b10ee214743a047a580260aec01e831f0f0b1e143cdc0e501ba0eca3c2c00f016e0ed225ac0bf016d0af63c2872d0e9e0de43b2415980260af40ac830d0533122c15d4159857a12240ac41ab848607cc0e04159809a0a64027878d050a06ac14082bd089a10bc009800f04a611b4245847d10420aec01e803f016e0ecc1ef83fb07de0d041ba84b512ea05643d2854b020a18b408b85eb12da222439587f50e990af600982bf09260a6415e46898a860a5429e42bd8f8a013c026878d050220844b84299835e1e6c0d780130532124c15e803f063e0c9442c83af06821a2410d81af0366125402780590a1214940e042998d12086c2a18970852f0a6414b85088f4b1e944b7877e8f4b15742b187668ad315a43d2476d8eda134c3b549778a26146c39f49758f0225ce28b874292e31ac43bf85150ee125be2af87648b1f163c284496d8eea145c39d4803809e01340e081c700ee200c0fb828292d704844444969840e07024b3c7830ea20f9c3b3474b8ec20f9c3a5496589a6223a4b1c74f07ce1d92358c5190a361ce2356c6ad0d621aac1be87368d630dc41bb86b08d5b1d1c39983870d5925861d9821b0a85257e3bf895d8a2e1d0217ac2f512b70c9415d41238246072a25ac041062212d249cc8fb12710cf6214836906ce0cf4431416180160582002c1a3000915a62b487190ac21e021bdc3e106f60d6a4acc50f038916460558590810f09e404381de8b2b09e42ca4265811609940ef419182fe14220b0c009001a184209cc161032204e24abc08906d9098e13287ed034207cc131875503b905b6285850302da01624aac3151281254e00680090016) (ReplayFast.packedGroup 6 0x12405a807303260edc108825305be255c10f401590c60f3c438822300290e2614c8065070b0ccc22a421f8f7a16843a587b1043d0d260d8890a8667246c08985a48357068c05a81ab0f210c3e1d883af01620c3c0204313816a1e444678225076e0aac06782f986420f7217bc009115d0b0e26f88de85570f242a7429f85be0db2149c00d0eaa18d2125c31309ba1282122c957044501be02185c100dd090e01f88b2844f1d741c2838881bf1b2c3b185f50dc50056216842f01be00541f38624844705341b641ab876e0c8447d81678c4e08a40c2815682b72524288414d885a10bc01240e98eea212c3bd40b7801a02cc1db406580ca02dc149406580ca1a9a05bc32b01d101a6034813080cb0a4c19580e905260a640a685a9089a004c15485a500220f4403283b7016e012c0ad84730b46059c29f415b889a056c19588d3048a000a0cdc66b0945065638087070dfe1bc43ec86d8830723ec0d1858c829b1224226806505260cac245899305760a9c1db80c30166010414c823f115213f427a814d048905de36381210dbd05d60d581a302ca088a0aec72b071a1d8a0a6c149048503ae014802506d50196149832b00ca03a62448493058501a60c1817480cb0a4c14c83cb032a0194410872080cb1a9c0a6819500d20a4c1d682990b4a01940cd8771044e05dc0ae83cb07be0ee423682b508fa208412586550cfe1a643b2873f0f021dd43968719050a0e0c26b86310bf60d2407580e90829092e23e82991042123403282b5029a01a414983ad0b4a066c3b8822707960f7c236824b050a18b428b87e10d8e1c7c39b870b071a2462125c19512e5089e11f8226833706541498299079616940a68065075a0cac03482ab0ab61c84125819b053e0ccc45a419585260a641e585a500ca1004201857105ee0034274819485571a9c1ba83df08da0ad4246847d10420aac2f3861508d60be425a42ab847e189a0a6c0650556004c14983ab0656168c0aa871d029a250401d81670f1a0f72353c97b0d4d1e36330853e829b05342d282988ee30fec1ff800c8e3b0fbc1f9800c85270a4c38e82930ed31224358471d8afa14f211bc2370f061da42b5871c8c43146438944178a8e134c310429380ca0aa4008829305320ed420b88f08ebb1c7c1c687368bcf1ef42f382850e621d4c3bc898f0fe91d3636f883f0d550a1614285468e431c843c087190ace1d92390c7210aca158c38847218ed215b438e417582fa05d2111c8fb04451a4637582590e310e261c487248d1317e420a434183ce07ac361433386660d0428446218e2e205437446138aea229a110c221094d04160d78104857f06c428841538e2a0964373410582a608aa032c10500ca246c15f86b08bb702cc1f983b2857f122415f44a98dbe146c376435593161e0a15fc0650527246c14c40df8526184a032c5db0b520d540328543049e234c18f84a90a7a149415f84990a22037c31089588ce318b430181da8cd3013c334465383ae0072131c2630f0518fe0d081f9130a1444310c1010ca1176e2d486b08b671bf428e86f48b53019424784430ff6264c22687ff007a12a4288458f8eba1c844b787328b1b071c0e0820900ed12a61da8417112512162bb88e085f32464254406585f21214032455d8eca1cb43c082bd0e9e10743f987b50fe912d628b870a85df0a2c17785c88517048414544a98a2e1b1a17cc0650532150c254844313260ed420b82f889530ae4469426384c6219420c446b892e1e02142c54b050a134c23544a3913e1c1a24bc7030d4a095c38c446b8dfe095c38a441d92c61e020c8c46b11021c140c886fa83eb06840fa81c085f303042ed42ef8f2622ea0c3c1870dbd0b0618888d283af0184012418784aa1c2a0aac4a1030e129a032c065092e0afa032c1d7083a0bbc17c897106aa213448984f50b060d5416087c5007a00fc1d783b5082e05543388065009e25b224dc5b3042911ae38e870d10921c4206fc3af01be0ed220ec8c30936136442f43438e9a1d8c14287f283af0d541a182bf05821f141da803d03ae19c206fc0df0969106e3b286b9070e1cfa20cc7050eee1df437684d30c410d0e3e283ae85371bf412b8712852f1c1412b871a850b1c0412b87168173002405b4069817201a415582818346144213ec18502fe05d2121c3430019087e3a683e70ec5086e141821981ca08620d5c1a30ab90636070875480d301a4082c48506a902e603481050886063425185a9002602e425480e50019064631f86f68173004418a80b8831b0414226844300d20cac10d80e50b5206440c681ab043e0fbc1e6841d08320034020818502fe05d43eb824304f9087e072840d0f96087a0d5c0e507da06ac2d287cb0ca506ae1ee80cd019e1f2c0e4820304f906360c881050b520ad4009821b01ca01a4226832b08d60a5c0c685a507961034027828102b60924125829b02e90636129846d0356039413e821f050a10340c6817f0836163214bc1050b52086c0728069089a0cac1fd800d030a05fc14b85a511a605d214bc069020a16a4195821b07da0f7406780cd01ca0fec006817f031a0bdc0c8844d03920a5c2c7446b832204142d482a700d2086c2268443065611ac07287cd04fa087c1428243081a06140bf81750a9f0f34020446b81ca0fec3f6800d031a11aa0c8c5a90436)) (q (ReplayFast.packedGroup 6 0x50648f8033027a146c39d84db0e6504f60888207026723e40a0813d032e04ca10cc39d041214ca05ec425017a0eca0e2c20f0a6503762c38644817f1ac405f87050eee1d043b387510e360dc406e82370f06259c14b88c1086e18b439785c70bd60d6c16682cf038a086437641c5817e1d9c06e87770ea21e0c11b874106e20a5c21b872f0d6207e40d08929018303040e242198d3a1a0c32c888d0f2e1aec0f0889481bb1ac405f879f09d2139c06e865a817f02fc0cec51b0e7502fe10c819d0b1e1ac400f84210a9e1bec37b870707ce02fc3da84488a9f067410c851b092f08dc2c787370e661c2c3a1871f04ae10da210c42b09620a8622784511326044c0858940853f1a3c2ba89088433146c0ce801f053e08642ba867c82ab055447784a68433086437a429f803e1bd40f287330e3e0b2c2a78575041e14b20cec01f053e146c0ce41c5838a0ec20cec2a1073e0672150c2370e861ccc39b86f50e16095c3f986310bf60f9c35681e50d5607e40d080ed01821f7420a4293841222520f2c1870dbe1c2c35581e505250a7e358801f0f3e1a3c27484e7073e086406e85ce843315d400f891f0aea155c129801f0a5a078428d829281bb15d42ab801f0a5a1e7c273881901ba08641d883b706420c642168511036a114a149c7370e661c2c36f86ab0b32175c0c54251872a0d9c499857710690676104853082c7162c1ce816283170794422413f833a04fc0a080fb0266062c0c4850b08420a820e2c3b704860c844a1893f07b903861cb829301ba038414f83b68323125c37a40c180ee070c0e28251018102fe11b819080ef018c05f80768b83083c29844978e821d0c0c386c70d561c2c24b85d711610b063a087430d8e1ccc35582c10e1516e6044801c8b5322a426b88d286db0e141b644dd8e861cdc2b3870a803f007c26e85a38afa20342d2894e899313242a0436d892207e41b687ca8b43094c48845978bca0d5a1d7c3b1075e0b7c1004441885e19921b6c44508820db21acc00906b10ba630481e900f6238a160c3e702b1029e174807b03d20b042f840a581e20e7405280a701c20a7221bc2cb10250d0e0fc8667034218fc288801d086e075a0c8c34309a606422a7c70b0dea1c7c36f82ef0d8d13f639584d30e6113de3b6877289eb1cf4269874289bf1c1439786d50e360e2437644dd8ed2007a26dc70b0e3e1b7c1c486c689af13341e7853c875b1d8c07686b6872704442fe40c182de0304020410d8b4a14ec08681f4848b243c1218315121e0e4c122438b87161dd21c4c2cb05dd092e13a8165008902e6215824a803f1a9c245838500020a6426183ad0ae20e24426884f0f3216941e783d102d605bc0cf84550a1210b4274801f01720c6446e44b586420eda24bc17703961b7a1c4c57107110e2e14586ea86b3002c00685d4831b0ff40c6838a85e7090c0d5418d86b20bcc10f801f09d20632235c76b0fea1d22224c6ff0dee1fd437940b981720034428438b87fa0d6410f801f09d20e2c14943ab84ee15521c5c3fd01c203741c583b687231b34389828b0dc90e2e179829e8713136c2a9435987fa154a1a0c27510b20034004863c863b17643d843138626145c355431387220e2c39b40c7818a031c0e143118a8213dc2a142f9876e033417c4225830a0892160c5cd03a10af60068692850b186415f4249920218f2122c013086e2552118c1b1062624d400441db886e0c5412582c3016d06560d189390081054605a81b106261f4c11583ff02a200220b2c1b10625057600485d282b7059448e400180021a9a06bc0d7017b02f4079413992a209440fa4001800225d2074c0e90271000614c80010ab609241d687208273044c2d288b881d305bc25c842b0216234c188894081b7044c2d28542800b1834317400185320e142618005000210ac22a8113021616944a082c11171000614c83ad09860014410848b091a11b400085170e7603a406d813909a61cf209cc46d091a122c4108139075a076c29181e1075504e636086f107122462074c19501d2134c36886e90e2e05741a0828b0f1e148a074c3590c5a180c0bb845c80030a641d684c3000a2084245848d08da195433f86990eea1c0c369872d0e321dec3b2849704ae134c3d8862d0c6218cc2dc85c70c0617ec2cf828b01d2211c46286eb058e045c0d080db07560914492815b03c20f7c35c805d005a0a3c0768001027208c418e859681b7036c15e41db8c3a18543c987bd11020a1438883df07ce0914386419583b621940ca43ad89860f2c3d74393876e030c25e40db86de1f2c06d8393067a10b4217808912f90db60d08455038a10b42178652848b1f2c3d6824485e70db4179836687270fb406dc36f06ca20e41b382df07260ebc1db83cd01b50eae0d087cb085a10bc222865312b10e2630a87bd0c3a1e4c37986ff0e02134c42588090a8e0b1437b83df048a1f2a1c2c44900c90dfe348878086071cbc38f83c50e4908fe1bf8790843f100449b400580ca0a64002842b0709084611f85a4802b09bc136800a800b25d41c48445085e10b414c828d10421c84245846d002a252405a80050326075c0398253074a0cf43524015871211142878299051a2084390848b091a11b448d823d000a070411381e10a4618543de801507be0eb41818192802b10bc2168721002a) (ReplayFast.packedGroup 6 0x68c298829306de053405c851b0ecd02e61f382fd01720f9c1ba87170d860814384437584b20de428d872e85fb1ba437386bf0dba081626984770d0d05362448111027a027c102408f889e0c7c15b832b12022362040c4890a3e01c40d181f901ba14c4441842d01020e8414a81110226111c018801d011e05340b381ab11f619cc1a782fc852b23f413dc4c505722282040c48903f20374441842d034609ec0888081003909ee16784c5091207e406e8295114201cc195866304f50db628f888700e10b3e10482ce866712441038946859f068c47d88fd0386044c03a80408437082427c4149834616a411e82cf00ca0db41ba8537079e0f442d283330b1a23f405a83490a4a064c0a4821b08ad0dd611e891b0fa2133426780b1032a064c2a8814f050603941d8436d80ca08f40d181f906da03740e083330fa202c42a84065885612e4199845500ca11421a0c067046d0306060889a83b306a40ec40818102053218ac489053d0b3e2b788a909ae0f52148c6130aea087c14884370806155a166c1a910ad084629e82110a7d0b061cf84990b8102de18a80b6852309cc1a041238736123c29940a38146048c378419d83c61f6a091c01f07e21c1c2d982c10e0a15841f785870912048c48f82190de6108401982908247124c09140a380fa0b04051819d0eed0b062bf85a88283124446640a3803e0fbc2c384890432247c0918141006604f405141238b0e0e6c1a985330c360b82086c39b0c9101f62d186b080e301c403e869b053101f6038870305821d3c38c8781000210743ba873f06ea1c8416782570aba230431685c70bd60d6c166807d03420b143b288a500f218c42fd851b0efe1a9c261810d01b610bc09181f70039048e1ba87650d720e8c01880ed087d036e26184510246036a086c5a9021a04440cf854280fb095c39f87750d321954375838b111a01f436986b903c200bc3538133822204ca074c4b901d20cd41c28454858301c4160877f071315c440685a505cb132442642c180e225da14fc42b117901c6119807084ff16842a542778a361d42119c5a312421ac2038c0710e76168c05cc51b0eed01c603886f50b46146c3824071817201c20c5c207093214b209cc6b30dca038e42d885d031502e600f80b90b4619a4172823701c61f5403c851b0ea21d9c3c18297124e24aa071c23707be038c09c84f30a361e0c38d86ed0daa09fc433828a8273066c11b851b0ea21d9c3c183790e5d038e356851b0ea21e0c38d86ed10f61aea05cc5a3003e100c20080b90a3a038c2ba845b053e122438987490d9a1b941c4872681c7007c2008403017215d422d83df07d61ab428d87510e361b5437686bb11aa0a2a05cc0b901b31d541c087aa817309dc2cc40a389be1d42038c4db0b46137439b801f0a161ce424481390856108425880b9089e1144466840d05720ad408581130582038c06c8045008208241cf8071014504e6244874109ba1cdc28c81f90a62125c44a82c10466044417d8139114114663a0870b0e860f7c26e88c10c5a171c0f286df05161b1c27984968a1714643a044db89b6168c3a044db803e100c20084370e6615d42cc845b04ee07941f584da868f065c1a3405b8a16016c28244378012003421b45998aea13a42aa44f3873e00bc24c8679081a038c06c84f28abf0024006800b0be510de005863c80cf15f424480670a550fae249839f0d1d0d1e24a8504835b1c2c2b5873680df003c037412389160d1a043c1ad010d01fe2c1880d05ce253a03ec1cd00fe01f40914231816a08c21bcc379086d05662af8158859f0b3c1f540c187960302037c1ad0b71014e029806e82cf068c0b34171807e05c22a8c1a30c0905d601f8174850f084c143453986f2252a0cdc213033509461f6825083e707cc41444d5855223ca224c4b91145049626a812508b910661f384ee8767094c2ac40b9896202e2150c42b09720a8219ac42b097203a422842f5841205aa0cfc5390c52234a0b7c7330e161aac0c586de82d70e6429840678afa22a426180670a7a10b42d2816f02d6228417a850c81830f3c1e885a50fee14fc0b5850d066a067a05fc3e71119007e2d1801e80cf135c2618822803f007c05f87a90182080c03342458e6e157c3a1406781821124293855b0c3607e405f86b1003e15d403382450e0a1c6c3c1841910ce1542122c0c1089215d4103820903f20eca033c24500cd112605f86b1003e14ac1cb80c1040e07e421080e1046e11243bb82638e5e098c23b86d48893007c06081f9017e14ac070820704120ece0f0819d01ff03fc0c8c51b0e6d03fe28d819081c3154c2ab821f09d20382033c367085612c4288845100ce03fc07540c1803e14b42c483b3017e1ac400f852d0ab614c41cc88010066108422487050e361e0c4c088810c5a171c2a881a1018115463bb813d0a9f1bb414586d48893007c35880bf10020ecc29684210ab614c41cc8033063b146c11942918e021c1c37f813d0db21b0412c84770ce21ec2119c6f50e761cdc38586ab0e861cf427a823304ae2204076831d0c6607b42cf86c7052204442db43b3803e15d429640dd821623e205fc01f0f661ac400f80bf07661c6c3a887770b0e037448f82190e5e00cc37686bb027a0a2436a41c5873a07121d9c6b1017e007c2c380dd123e0864019813d0aa2)))) (q (q (ReplayFast.packedGroup 6 0xf0c2ef80850062023203bc01300ce0fb400f83ed072a0d9c4998587128a14bc03b8085013a109c1a68863050101de1f68933128a0b7c1db8587072a220c0d5886301ae0d3421340678026019c1cd87f080d710b4217804880cf004c03382330145019e009858700ce068c0d982350406070c048825d1242029401980770452056c24a806a814b058c05284950069024611a878b053a03c403b406b8b0e082c09f864e80cf004c14686b10026161c24480e100ce0fbc1f9806b012203ac05888e702fe06143fc8505098e0652058c0b3016201dc1fa817500820d4441387f88167068c313822b11f605ec3fc4091817a004a035c01301c2161c24481c504f9019e0708013051a161c0358067009e0d341418165017a037c21280d70761019e009806b0122038414680b3017a03ac03383c9079a0aac43880b680cf161c3c880ff00ce042c089830f008d03fe47d823b06a22012075c92d12a6157c4978639078e0a240ae40bd8912161c10c40b3802612242c381c5006605340cb87f901660f3405883b08167065c24483f500820d1c08785dd027502462c383150962264c0ed87fb05760d44211839d017901ae2448013051a161c026804b0a56024403584ed079a107c1fa850281230c5404880b313261fec3cd40e18912004c2c3891e818b031415140a58b16083405240df87920f3415580b78226060a059c0910166059408280448123012c02680b680d702cc1d840158afe0f2c42982110fde09041ea83290646109421185db073a03ca009c013002a0ff42ba818d01c214aa00ac01510421ac4490801480630e5c1b2836705aa0b440d780eb03ae054412f8230804b0e5c23c4015802a007c1ef80130b4601ac01286b10912024417a80310ec21c543bc86cf0d6a1bfc0ac8776806308dc01881e101fe1e0c06088670cdd00c60188489046e200418e826281831c142a7871a8123122421584b1084214442288397036a1922012c06b0b46004c24a87bf004a081c1cb803302661ac2035c5a30026005400f83ff07f601ac35881a103f2122406e853106c60072035c49504da1efa012c49502d5005600a849300260e5c0d88531004a068c288806b0d61019e0d1858d0162019a035c20903460e5c2158441085a02344be83fb07fe02d4004806711f606e413d4067844a08a2012c013002a0e5c24987fc802b06c41aa81b100d602440098067002a068c288823704d2049c06083df02a618b431886030bf6188406f80248183004c1428015034614440d883af010a090c060843b0202040c13581950a4e14a4197832703771434281818100b1030615882af018100960128726824f09a4216842f04460f7c0a9862d0c62180c2fd81270e2a1b6c38486c308ee0772093c22101bf037c093873b0e7a1b1c0dd86de81bf1d84365847701bd049e09383c5047e105407683ad0d6a06ec3514223885e10b4009824b0052088a110c5f304420f7c12542698eee1c6c36a872f13021df4376847710d20964134406b802606c403586b084df24142a5423f8d7e241c35042218e4a0c0c36e86a9024e241a048c01303620e6410487690a61009639484fd0d8a245c36e40158346144400a81f900de248c0808025085a18fc0ad807701210806216842f0c7906ee23b85f4836315f4108889b07a21fda033c013092a019c1cb87be818308041db406780ce125406086b0835f06bc45f40c18afa03020d4c57d11fd019e009829500cd054e20b81530a9502361b2836703760b540464127824e1c7c1c386a8824f0e0c1c786aa810b0d941b382df036101ae21583150962264c1618221076e0ed43b887fa80cf019c009806b092a05ac019813c80d706a40fe8883024e10b42178025016a02241ed806b04de021411f83fb05f10a561cb87de82d7083c0b5427d806609de248813c84db0d8c3e087ed0fa9092e00982f3075d08e60fe846e811b0234102c3b712620ec20ffc2530f61049e0d4826d024d077638a86c312d61c5a0ddc36506ce0ab40d8c08d076d02160d8808904da09bc1c081dc802b06a4408808503fe20cc1fd801500390096012802703b906ae1cc8811010a220c1fd886306d1053e3a8851b0e6501f63f18548802701f44908012829b196c28d84368027004c39985a304ed052608889688027004c03e40b98aea116a048c1bf0451023e28e875e8027147c038814900260a443098575043e0a04216842f0122002404740918806092a047c42f085a2362040c4c50825004e28f80710292068c1a0836d0912020405c86ad029a004c2178091016a023c46784c70226090c11c893b04fa08fa048c42f085a235c30885ef0c6e189431d83e70c7a0f14437408f834606ac05a809102ce06ec035401383460924047801302161e8401e8647047602c40ca8627029e0a0c02683190f35023e124808f0409092601d81130f41081647d80410162059a0a6c0b906da122428f807102920374102803f011e10b429883a1052a0ae41a781110d1619cc0d58028811f1314227808f029908160d188fb11fa070c089807702cd023e262808e81730db404084890a3e01c410482cf01ba131405c873b0e6e1c2c3a1873d0dbe205c3168603029a115c088829302ee1c7c1658460829b0c7c15b832b049102e628f8071029202e428d87828173147c038848904120db404081490682) (q (ReplayFast.packedGroup 6 0x36431c8953001600340048029003203bc2af80e702ae008c496807702ba078c15e80d70c7a007c1cf83c700f602fc0b080b70146014449783bb07c205ec090886f0be215ac2e686370766074200fc00b001a002431e8029003203bc2af80e7057a124c011892d01b218e406b82ff0602007c1a280130d1e01440b083bb0ace104448a407781de157c249800b001a00240148019070203cc4a980f1078e0e7c2cd80770a020c02079c0ef0abe124c005800d001200a400c80e70eaa1e9c1cb801306d61a3c20540f180160034004863d00520064077855f01ce0af4011892d01b218e405f80b902c103be006800b001218f4474800b001a002431e82e30052007c01184890032036409e80ef0a36196a077c4890afa130c07582bb064a00fc0dd40eb88ae14b40dc853e8047003400580090046196c3d9848912fd039e1cd80ea81af035c1b7800b001a002401480190c7a039c4a9837106e60af42af80eb89262342073c00d06de0024005867481af03ac17b40d1846e1d9c0b2809c810706844a3403180ea020c0fc80308193091c26185850a7d02ce195864707b10136170804d0cf2108c21380c901e502c60fe87c2814303fc1c6852280eb004403a40938f060f8c3ad408f88660a9c46d4083877200d42be894e80970ee405b857505ca0592018c04b006a23ac1b780110b46120c17a80270f6602c4018808f0e6d00c604180ed0062137436f874301261cd2018c0a10ace00c2050c0a10a3a1d5a050c0ed0a3a1b940498772813b1aec38d86ed0e821e0c3ad80ed070e024e1f188731229012e008804b0d6202160d1857d113608f429f87f70c8e030c042404b804e004424187b30096027435680350b4619ec04180930e8e1c4437180e30df5024e041867b0d5a0284053809301631c4c28e870a814f1d2428e873281431bdc37a86d90e0e1bc437c8567077621ba049c0e30dbe03b407186ef0dc2159c14383bb10e5020e355851d0d65012e008804b041201d642186b08097009c00883a111d61ac201ac0110d61009e008801580fe1ac2008c4410852120c0138011029e161c00a87fd03f20684058804b0f9e040409582db054e0b6409683a1006a113c05980ef07e9012e0a78587004e13c40414015804e024c16d802701260a9c240814f0852120c22784f1020204bc025811707ea20b42be8575058a06142c3843d0f66116403a88c703c208240dc81bd0cd203dc05080150306035c37681810ea102862c783d706aa034405480a6812710a4241811502fe022a03ac14f0b0e120c01381850742149c2c785750afa156c00884290f661204227808b006a0fd426284f100ea0b3c080812f009619a404980a101ce03c40b2867b02fa10542fb87bd0cde0d520c2c2b505a61204045414f8852009c2418855123e022c29682a7105a06d428840a7829e061437086c90e1e1c8c3578259014d06161f4835b0bd217c42f585bf0b9a18b41d4818503121b7c1e086ec8313096440a81d10ac221b20c2c71b07821c2a0c1c73109fe1bbc3a986bd0946029a0c0c72f0d761b5414b80a681cb066c0e5408b8852225c08a401f822a138c00f4027890610a401340838852120c22784e509c6233412482a7056a0adc0068467006a010409787fd03f206840638083030212dc04580e50fa9020e041818281df020c077818380ea02820c0c2b5074105fe22d84f1119905f62148483054e113c26181910ecd01ae232850700d604ba0bdc07b06fa099a0bac2c70592164a0b6c8f70e7d05ae39c875707761d7a0b2c3bd0eb61d9c1dd874082c701043e8841282b71d043a8875b077620920acc73306f61cd20abc409016e1032000c0b70001054e2be800282a3091c2c0853e81c315fc29f853d07a6234a06fc42b097a1154089810b12820c8402040b781c20fc406f80b7002505360898450827f13a41d5412986de1a042c740d78a36035a070c0df0026038405b40b3801a02ca093c6470b190456214847d08c5043e2ac879904f210da082c07312b1040e088819f03e90406214893c81ff079c3c340f1855a2322070c4010806038407880a30025007e23f8429003d03c607084030802187c075c517086d038620084e901be004c2cc8575090606240bf87eb08d2016c178882e81bf0e2414c40d78dea07943a040bd817a0eda013c885004d02f619b82ad040902de270879e816b0b2c05a40a38906028a05ac8bb02420ba2059c2dd003d02c609481fd067e0d82052c1150ca1028e270894c813b0824325409180260a0421481b10d6102160ad822880d706040be8464802b004c035828109061ecc2c384830a5a00542188429086a10cc0488085087102462c38483002a0134027804909c60d340b2816d0506074c0ea82cc811b1d34399406b802606c41408435086201ac05a8791010a0edc121804f061a0232042c0b5010a1e42046c3dd02ae033c1a44085896a21c2002c49d000a1522035c433086a10a421c4027804e00a423340318a3a1dca00fc4670bba118a009c031002615dc32b801300620fc400f8577090a09d4139806b0522087c28e835880d700c400983f1003e121413a827104e609842bb855304a20214019827701d60cec035408584121e8a035c3b7016a0874035851080ef126410785fe80cf161c24a81c48063004c03383ed072a007c00a80770b16) (ReplayFast.packedGroup 6 0x1aac01a874309ea00c429084750d8e160c0fa81990e6e1b7c07682590fb201f431681170b6204ec0158098806b02dc2b983d8806300c403f873680630ee420781f107b20f7c1f380bd0d2d009e43f84b912261edc00180cf01bd0096267814c803f003c28f86a70852170c23e84c300ee092400f858305ce151412388d3106e06ea00fc00f0a3e1a9c21487cb001e1cdc00d870b0ada147c353842908fa170c2618451021601dc363844f04921b7c045808f058a007c0dd806b0ae213443a182590a9218b42f587e1004a1c7c06d82d702b100962b6847b0141007e176895a8037003c28f86a70192170a007c73f001e00d439f800f004e1cfc007800d0dea23ac2be848308b620742d180310e6a02ec06383a0801f1cfc01280130e6a1cec007873d0036156c2be85750b12161c358874309ea1c2c39b816509120f8c277862d0c62171c2fd802f0ffa07e40d0836f01ba105400e80ed00f21aac00f82f50e6500be36386df02ee067200dc0250e76003c00d87d70dbe05dc01787410d621224299868f03c2080c3a184f50e1609642b0807c805f006c3eb80250e7600f400d80130e6a207c03f802f0e6d00f600d80250d8e1cec007873d0a5e14ac0f0846d09121ac405d81f9001a080c3a186df02ee1bd42fa879501c9006e01280130e6a1cec007873d00360e641ca87370096020c05d874307c600f43c9862f09de014c26e88ab03f601bc0d0892301f6029201ec01b072a1cdc00987350096020c05d874307c60094363803d0e3e0e64355802d0e7611dc1b7800f0e7a211c08b80530c5a16c402b870b03da03b404b80790f55015e04187bb03f601bc0d081f3048e099436b8545014613ec1514053801e13d43a1854d04a6232a025c01b072a1cdc1cc86ab004a1b1c39d803d0e3e11dc1b78013001e1cf436f81e9009617d4434874309a202ec3a086b102ca248438581ad01da014c2e586010b59014e2fd841507be154a025c0250d8e006c1cc86ab0dbe07a439d8177007a1c7c01683950e6e11dc1b7866d0c0e18242ce85bd0b9a0bac09b81350b5a073c0bc815f04a6035402982550fb61bd43a186130053015c2ab401b807a1c7c01286c700261cd439d87330596006c36f80b511761aac303839d01cd006e007873d00261cd41b78733004a1b1c39d803d0e3e11dc16580290e86190c346866d0106019c39b83a107c214e433e888f0bd217b424484d10b7e1e4c39c80850036117c02586f50e16046c1d383a9021220ea041c8790d61019e1fb813f00120fe4087403d804a004c39a873b07360e7c1cb84930e6e247c017c6ab011a1b1a012c025007a1ac2012c02501620dbc11c855b03fa124400987350e76003c39e857d0aea16242c381650e861c2c39b839301060f8c10084ef00e618c445686aa804b1244103813302221f0c012803300ce027c0e44025840e1f0c088849102661b7c0098025005e0bec39980d708ae143c0b98149099a08b43a0802f0d56044410384910e6a1f0c42a810d05f6156c39b816508ae05ec25585e90c4614d2033c111040e1244019806711a613340a081050401019e17a87330e3e004c39a873b001e1cf43a0806701721cdc12287430a721ed420c400f801e1ac407081130856042c258831501c6201a046c1770dbe07a436f86ab0e66023442e817a81c7068c0d3894105520112070c00f0d6210ac258868481af124409987c308a60bec019400f8afa003c46984b30a7d031e39b8487113a04a444c891f0f721ccc35586df0e160f84071400f81ae003c363803d8afa116a007c0c70dbe035c25f80e10e6e0544385800d0dea00f438f800f00261cd439d828b08ee0bbc2e485c705961e4c316873310d2245426887430d3e15bc02b832302961552063c1a10a22035c007842b01dd00f606b800f007a10ac06380ef83520d0a063c0d7097e00f421580e10e6e0544385800d0dea1ce400780130e6a1cec36f8187018e17142e485c70b6a1e4c31689150e8621042b78321031614fc363822d08e221a410a84d102861292063c6df0e160a2c3638207004a0b040b7403d81ae12fc006803d018e055201ec0d7007a15f40c5403d801e035c01e803f01de124c25f80e10e6e0544385800d0dea1ce400987350e761b1c23880f10dbe05dc14585c90b8e1e4c316845d122a13443a184a10ade0c8a078c1f90ffa0e7c49140ef891e058a06bc6b101ae12243ce40d78d62122406b40e78b4e14e439b40d99012219447a40d78d62042c21584bb089e0c7c15b8045057e0552007c035001e031e2be8322801f12fc0a8870b001a1bd40708431007e00f44a08155094e128400781a50b1a050c26884eb045a1d0c26e82570936152205fc62d1229026e06e81a1130a02fc00e809b121902fe214882d08a20cb40b940a3818e03d2024c3130835011e3b9875f07c61d5a022c0450092011c004402380461acc1bb8748812307e4101802280ef130c4074057880e0146202800880530fa44b240238e921c4c09c86fc8033068c11e822902ce00ec01f816907b2246a006c57d003202440064019847a14fc2a0832f10fe068c0078019098201042a8806302e1006601d80cd116d003611e853f0a820cbc43f81a300ae05a40208127019a03f445b400b83d6048412d400980160034004863d0032145c17b401f86ba0fa43a2401981e6))) (q (q (ReplayFast.packedGroup 6 0x145c003810b02221b4c00180090ef6032438c8113020e01fc2618459000211144a4803b0f021c8400284d30b4a150c48d81b90e0601c4440806f0c5a171c1c5400188b2002c28b800702160444369800300121dec064871900fe1d9433f86550d32041c261844f08da0004245875902da1cb40028571109e21fc11687030f960e2c37585c504aa003c2da80af042d001600585170e321e0439080048013032400585170e3201fc3b2842b004e0a7c2ad857108fa000433087810eea1d640b6830500120f8c1d385bf0c56230444187028007001c08981110016145c226844700061dd400c84d900350066005851709860324089844d00761e0408886d30e3201fc3bd87cd0dd60dfc00c85a50a8606dc43e401983c6002c28b87650cfe195434c875902da0f8c48a862d0c56171c2df81190fb607341d383a9023a034c02f830b0612164a001c00b0a2e130c06480070226113401d80030ab6111c08886d300fe1d943e58008800b002c28b877b09a61d9433f86550d32147428d875902da0f8c277862b0b6a16fc1d383a9060e0c2c18480a900321c0c12b883d015e02b410a8021045e03e4002401b8192130c2d5878909421e143fd85a509aa013c1a580590a0d00263c087190dd60dfc09081e30fb601f42e384d30c5a1dec48a875900ca03a2003c0c900fe130c00585171116001c159815300061dd42ad85710f02006c375837f0012150c1dc84730ef6134c3d8862d0bca180c00f84510a1e25240e3806d00e601241ab401f88da123443486d28013032400585170986001c001857102a6006c1bf87810ab6222c3ba822d047a234c29d870306360adc18f801f001206940d38044803f145c33f86550d32147428d84490ef6134c3d8862b0b6a085c10a80a9028e05141da80050eb1006e00585170986001c0a980030ae21e042ad888b0eea032438c807f0342007c39689930036002423b84510da610bc216894903ea0e4c11e81d700e61c0c1d28257067a157200fc1a10986054c00185710f02156c4458775056601fc245819f056a114422481030382071c2a18037085e1dec0fb806d03ae0ee42d2804906ae01a42f081df0f7a07fa00dc1a10016145c261800702a6000c2b887810ab6222c3ba80c90e3201fc3b2899300121144224842d12921dec3fd84d30a86246c116870304ae2204352862d0c660224301859f08ba206c0f081f7051e1ae2004c00b0a2e130c0038153000615c43c0855b11161dd4064871900fe1d9433f86550d32000422186610eb205b401b877b07c608b411e84ef0e0618ac12b8830800f130c44580c900fe002c28b88a108ae001c22a87650eea11b4000848d09161dec21789490eb205b4369872d00121e0439083e309a60364444874f022e0484375892501120e9419e400980ba1b4c3ba80c90e3201fc3b2867f0caa1a64261884d0ae2213c43f880b045a234c3818327001e1bac09f813100b2021c28484e70011003e12a828b05de17142e485c70b6a1e4c2e88215024a0f940a381748017003c28f85c30d4e006c287800b0e86130c2b8884f000606dc22a400b801e006c0d086df03461bd4287801f0e76147c35385c3098601fc03b80c900621cdc363870b0002002c39a85c7017d006e00f800f0a3e1a9c2e1801b08da000439a80250e6e00ac3a183e30ac600bc11e82470dea1c2c460862d0fc2123424586c7044e2462017c00f004a006c28f86a70916089c38f848d0d8e1cdc01587430ac6007c00087350b860324188870b077207bc43a86170c2a16fc3de87c711ca1bd2015c01b001e147c35385c3005615c429f85410fa2112c323402b801e170c01287370036007c39d851f0d4e08b411e8247049a093c46986f50e161f442b6802b09a21c2c246884d0ae21b1c1938509031e0164320813f0dbd00ae00780250e6e170c123870b0ada006c236801f0e76147c353802b0e3e089c24685710d8e07bc43a861d0f261174404811702ee1ccc09f859500a2043a015c00f0a3e1a9c245801a804b003c03f85c28037003c28f86a70b86130c00d870b003e1cec007851f0d4e170c0158025119a113c363847500761d0c01a873700621bd411e891b07721694195873500820f8c06680c303e2070c0c986ab04a607dc3e48867005d00c600785c3003e1cec385851f0d4e23343638025007600d43a181ef08ea1144085844f0426095c01883350542055404082b5062e0cec027857a80631c2c00787430aca007c28f86a70b8600c42b487850c5a0ae43f082270a4500d62c182e7037615141a888d28057003c2e1851f0d4e006c01580350e8600ee427884d0ae2234c195832708ae04440dd40378166150a01ac00f0b8601fc00f873b001e147c353842b0e7a134c3858565085e08042e185130a2a190c346866d0062246c3c285430dea0c6c1168257110218b431585c70b6a085410b8147028a02a4002873507620ed419c886b08ae04440df81b9005e22440378156800b02ac2c880370616183c257800480631cdc00f873b0e7a134c385800f0aca170c28985150c861a3433683b90b4a1cd41f185470c5616d42df860b074e0ea418380a900321bd412b83bf107a085424f822f006e183c257402b801e147c353842b0e7a080400d870b003e1cec2e1803f0076044c126880b0f0a07040e3855b03c201b4039806300c2) (ReplayFast.packedGroup 4 0x1dac372800d0dfa168c3ab845b0fd2207c366871307221acc2e380b50c5a1d2448a80bb0ee50006005851b0a2e00043bf80110912000c0028587128a048c1a9839b0432080c30d804c800b002c28d85170efe12243d980050952002c28d87670006145c3bf801100261d6c3bb871b000e15d41f580b90fca1aec32e86d50ea2048403d865f02f5001e005851b000a000c28b877f0022004c14980d0800b002c28d87670006145c3bf801100261d6c24488ab0ffa247c494871b06de0e5c2ad85750d761d444b3835501da056c2fc85f70bd61ef413f835c8007002c28d85170efe00443bb801309121cbc001855b0b0e16242ba876702ca0d541c18093000a06840038333022207d41c9842b00da032c3be83f509de228431682b30b2d001e0fc80dd03421ff438d87770daa11dc04d8107003a01e4003875107321aec076802d03da15e4344400785960de41af8253052e045c0ec400586aa002c28d871b0a2e1dfc254809d04b20bd41bc87508007002c28d872f0a2e1dfc00887770026122404184a9103a1aec01982770daa00b423b80b503d21d443d4892101a2000c2e480c10b5a229c1298028800704842dd8793026e21a40c784d100b610143cf4001898600042be848902a603aa000c4c30016145c00180010eea10a443b40018016)) (q (ReplayFast.packedGroup 3 0x145c3b7857d123e1b9400686fd0b461d5c04a817b004602442f58039001201d4316877309ee2182001c00b0a3a1ac428b876f0b4600540b5875f001a15f439383830006116c00280bb07321dcc02386b3000e1ecc10182470a7e091c3fb84cb09f6031402a400989660542003c7130536159c13740058016147428b876f0d6215f422d86cd000600543af87270706168c0b5800d0dfa1d5c34a86770c9a029c1d084ad012a082440e807508da1dac2358687059617a42f685e30b7e1e4c1d483a7077e117c05680af0662047c02180210b5e0a9400b83568007002c28e80150ebe1c9c35885170ede15f43eb857d0fd6) (ReplayFast.packedGroup 1 0x16147428b80010ede1ac42d1857d002a1d7c00184930fca029c256800504361aca002c3710a3a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1080715 : (runProg 6 (evenMask 217) (s1080715,get4 s1080715 0) p1080715).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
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
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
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
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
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
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h56 h58 h90 h105 h106 h120 h123 h125
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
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
  have good : Claims4 f s1080715 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u90 Z1413 90),Z2422,Z3784⟩,⟨Z503,Z1584,Z2677,Z3974⟩,⟨(R u65 Z828 65),Z1850,(R u120 Z2905 120),Z4085⟩,⟨(R u71 Z1146 71),Z2232,Z3303,Z4166⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1471,Z2479,Z3868⟩,⟨Z574,Z1638,(R Z2747 u125 125),Z4015⟩,⟨Z907,(R u70 Z1940 70),(R u58 Z3066 58),Z4103⟩,⟨(R u121 (R u90 Z1246 90) 121),(R Z2271 u106 106),Z3341,(R u121 (R u90 Z1246 90) 121)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1517,Z2568,Z3916⟩,⟨(R u70 Z667 70),(R Z1744 u106 106),Z2788,Z4034⟩,⟨Z1003,(R u71 Z2004 71),(R (R Z3207 u122 122) u125 125),(R Z4121 u106 106)⟩,⟨(R (R u90 Z1317 90) u122 122),Z2335,Z3545,(R (R u90 Z1317 90) u122 122)⟩⟩,⟨⟨(R u65 Z396 65),Z1564,(R (R Z2620 u49 49) u59 59),Z3944⟩,⟨(R u71 Z729 71),Z1798,(R u120 Z2837 120),Z4068⟩,⟨(R u6 Z1074 6),Z2201,Z3268,Z4141⟩,⟨Z1375,Z2383,Z3707,Z1375⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u90 Z1417 90),Z2430,Z3792⟩,⟨Z516,Z1595,(R u120 Z2684 120),Z3980⟩,⟨Z858,Z1866,(R u120 Z2909 120),Z4090⟩,⟨(R u71 Z1153 71),Z2237,(R u120 Z3308 120),(R u71 Z1153 71)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R Z1479 u125 125),(R u121 Z2516 121),Z3881⟩,⟨Z580,(R u65 Z1673 65),(R Z2752 u125 125),Z4020⟩,⟨Z933,(R u70 Z1947 70),Z3098,Z4107⟩,⟨(R u121 Z1255 121),(R (R Z2299 u41 41) u61 61),Z3380,(R u121 Z1255 121)⟩⟩,⟨⟨(R u71 Z310 71),Z1522,Z2579,Z3922⟩,⟨(R u70 Z674 70),Z1752,(R u120 Z2793 120),Z4039⟩,⟨Z1032,Z2022,(R (R Z3233 u59 59) u61 61),Z4125⟩,⟨(R (R u90 Z1321 90) u122 122),Z2357,Z3577,(R (R u90 Z1321 90) u122 122)⟩⟩,⟨⟨(R u65 Z411 65),Z1569,(R Z2645 u123 123),Z3954⟩,⟨Z749,Z1803,(R u120 Z2841 120),Z4072⟩,⟨(R u70 Z1093 70),(R (R Z2220 u105 105) u123 123),Z3277,Z4146⟩,⟨Z1383,Z2394,Z3718,Z1383⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1426,Z2456,Z3830⟩,⟨Z525,Z1611,Z2688,Z3998⟩,⟨(R u90 Z886 90),Z1886,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),Z4094⟩,⟨Z1174,Z2242,Z3317,Z1174⟩⟩,⟨⟨Z188,Z1484,(R u121 Z2525 121),Z3885⟩,⟨Z616,(R u65 Z1685 65),(R u120 Z2780 120),Z4024⟩,⟨Z947,(R u7 Z1974 7),(R (R Z3102 u122 122) u123 123),Z4112⟩,⟨(R u121 Z1261 121),(R (R Z2325 u105 105) u125 125),Z3434,(R u121 Z1261 121)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1531,(R Z2589 u122 122),Z3928⟩,⟨Z682,Z1774,Z2806,Z4043⟩,⟨Z1045,(R u120 Z2051 120),Z3257,Z4130⟩,⟨(R Z1347 u59 59),Z2365,Z3593,(R Z1347 u59 59)⟩⟩,⟨⟨Z448,Z1573,Z2651,Z3960⟩,⟨Z784,Z1830,(R u120 Z2887 120),Z4077⟩,⟨(R u70 Z1102 70),Z2224,(R u120 Z3292 120),Z4151⟩,⟨Z1394,Z2411,Z3724,Z1394⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z1456,Z2462,Z3860⟩,⟨Z553,Z1620,Z2693,Z4009⟩,⟨Z900,(R Z1901 u69 69),(R u58 (R u57 Z2951 57) 58),Z4099⟩,⟨(R u120 Z1202 120),Z2259,Z3333,(R u120 Z1202 120)⟩⟩,⟨⟨(R u70 Z276 70),(R u90 Z1512 90),(R u121 Z2532 121),Z3906⟩,⟨(R Z628 u69 69),Z1731,Z2784,Z4029⟩,⟨Z977,(R u71 Z1999 71),Z3199,(R Z4116 u106 106)⟩,⟨(R u90 Z1306 90),Z2329,Z3510,(R u90 Z1306 90)⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1541,Z2594,Z3935⟩,⟨(R u71 Z721 71),Z1784,(R u120 Z2833 120),Z4063⟩,⟨(R Z1054 u69 69),Z2170,(R (R Z3263 u123 123) u125 125),Z4137⟩,⟨(R Z1370 u123 123),(R Z2377 u106 106),Z3619,(R Z1370 u123 123)⟩⟩,⟨⟨Z474,Z1579,Z2663,Z3966⟩,⟨(R (R Z814 u25 25) u49 49),Z1839,(R u120 Z2897 120),Z4081⟩,⟨(R u7 Z1118 7),Z2228,Z3297,Z4157⟩,⟨(R u90 Z1405 90),Z2418,Z3760,(R u90 Z1405 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u90 Z1414 90),Z2424,Z3787⟩,⟨Z506,Z1585,(R u120 Z2678 120),Z3975⟩,⟨(R u65 Z837 65),Z1851,(R u120 Z2906 120),Z4087⟩,⟨(R u71 Z1148 71),Z2234,(R u120 Z3304 120),Z4167⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R Z1476 u125 125),Z2482,Z3874⟩,⟨Z576,Z1639,(R Z2748 u125 125),Z4017⟩,⟨Z913,(R u70 Z1941 70),(R Z3077 u59 59),Z4104⟩,⟨(R u121 (R u90 Z1249 90) 121),(R Z2272 u106 106),Z3372,(R u121 (R u90 Z1249 90) 121)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u90 Z1518 90),Z2570,(R Z3917 u106 106)⟩,⟨(R u70 Z668 70),(R Z1745 u106 106),(R u120 Z2790 120),Z4035⟩,⟨Z1004,Z2005,(R (R Z3209 u122 122) u125 125),(R Z4122 u106 106)⟩,⟨(R (R u90 Z1318 90) u122 122),Z2340,Z3572,(R (R u90 Z1318 90) u122 122)⟩⟩,⟨⟨(R u65 Z399 65),Z1565,(R Z2641 u123 123),Z3946⟩,⟨(R u71 Z730 71),Z1799,(R u120 Z2838 120),Z4069⟩,⟨Z1079,Z2203,Z3270,Z4142⟩,⟨Z1380,Z2385,Z3708,Z1380⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1419,Z2432,Z3803⟩,⟨Z519,Z1607,(R u120 Z2685 120),Z3986⟩,⟨(R u90 Z880 90),Z1869,(R u120 Z2910 120),(R Z4091 u106 106)⟩,⟨(R u71 Z1155 71),Z2239,Z3309,(R u71 Z1155 71)⟩⟩,⟨⟨Z141,(R Z1480 u125 125),(R u121 Z2519 121),Z3882⟩,⟨Z590,(R u65 Z1676 65),Z2753,(R Z4021 u106 106)⟩,⟨Z939,(R u70 Z1949 70),(R (R Z3099 u122 122) u123 123),Z4108⟩,⟨(R u121 Z1257 121),Z2304,Z3382,(R u121 Z1257 121)⟩⟩,⟨⟨(R u71 Z311 71),Z1523,Z2580,Z3924⟩,⟨(R u70 Z676 70),Z1754,(R u120 Z2794 120),Z4040⟩,⟨Z1034,(R u120 Z2043 120),(R (R Z3234 u59 59) u61 61),Z4126⟩,⟨(R (R Z1344 u25 25) u59 59),Z2358,Z3578,(R (R Z1344 u25 25) u59 59)⟩⟩,⟨⟨(R Z417 u105 105),Z1570,(R Z2646 u123 123),Z3956⟩,⟨Z755,Z1824,Z2843,Z4074⟩,⟨(R u70 Z1097 70),(R Z2221 u123 123),Z3280,Z4147⟩,⟨Z1384,Z2399,Z3719,Z1384⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1428,Z2457,Z3854⟩,⟨Z526,Z1615,(R u120 Z2690 120),Z4000⟩,⟨(R u90 Z889 90),Z1892,(R u58 (R u57 Z2947 57) 58),Z4095⟩,⟨(R Z1187 u56 56),Z2243,Z3319,(R Z1187 u56 56)⟩⟩,⟨⟨Z189,Z1485,(R u121 Z2528 121),Z3886⟩,⟨Z622,Z1693,(R u120 Z2781 120),Z4025⟩,⟨Z950,(R u71 Z1993 71),(R Z3104 u122 122),(R Z4113 u106 106)⟩,⟨(R u90 Z1296 90),(R Z2326 u125 125),Z3439,(R u90 Z1296 90)⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z1534,(R Z2591 u122 122),Z3930⟩,⟨(R u7 Z697 7),Z1775,Z2817,Z4045⟩,⟨Z1048,(R u120 Z2054 120),(R (R Z3258 u123 123) u125 125),Z4131⟩,⟨Z1353,Z2369,Z3596,Z1353⟩⟩,⟨⟨(R u90 Z450 90),Z1575,Z2655,Z3962⟩,⟨Z786,Z1833,(R u120 Z2888 120),Z4078⟩,⟨(R u70 Z1103 70),Z2225,Z3293,Z4152⟩,⟨(R u90 Z1402 90),Z2412,Z3735,(R u90 Z1402 90)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z1457,Z2463,Z3861⟩,⟨Z557,Z1622,Z2697,Z4010⟩,⟨Z902,Z1905,(R u58 (R u57 Z2952 57) 58),Z4100⟩,⟨(R u120 Z1204 120),Z2266,Z3335,(R u120 Z1204 120)⟩⟩,⟨⟨(R u70 Z277 70),(R u90 Z1513 90),Z2537,Z3910⟩,⟨Z633,(R Z1741 u106 106),Z2785,Z4030⟩,⟨Z1000,(R u71 Z2000 71),Z3200,(R Z4117 u106 106)⟩,⟨(R u90 Z1307 90),Z2330,Z3512,(R u90 Z1307 90)⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z1547,(R (R Z2615 u49 49) u59 59),Z3936⟩,⟨(R u71 Z723 71),Z1786,(R u120 Z2834 120),Z4064⟩,⟨(R Z1056 u69 69),(R (R Z2191 u41 41) u59 59),Z3264,Z4138⟩,⟨(R Z1371 u123 123),(R Z2378 u106 106),Z3620,(R Z1371 u123 123)⟩⟩,⟨⟨Z484,Z1581,Z2667,Z3968⟩,⟨(R u65 Z821 65),Z1840,(R u120 Z2898 120),Z4082⟩,⟨(R u71 Z1139 71),Z2229,(R u120 Z3299 120),Z4159⟩,⟨Z1408,Z2419,Z3762,Z1408⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u90 Z1415 90),Z2425,Z3789⟩,⟨Z510,Z1586,(R u120 Z2679 120),Z3976⟩,⟨Z840,Z1852,(R u120 Z2907 120),Z4088⟩,⟨(R u71 Z1150 71),Z2235,(R u120 Z3305 120),(R u71 Z1150 71)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R Z1477 u125 125),Z2485,Z3875⟩,⟨Z578,(R u1 Z1647 1),(R Z2750 u125 125),Z4018⟩,⟨Z916,(R u70 Z1944 70),Z3096,Z4105⟩,⟨(R u121 (R u90 Z1251 90) 121),(R Z2275 u106 106),Z3373,(R u121 (R u90 Z1251 90) 121)⟩⟩,⟨⟨(R u71 Z308 71),(R u90 Z1519 90),Z2571,(R Z3918 u106 106)⟩,⟨(R u70 Z670 70),Z1746,(R u120 Z2791 120),Z4036⟩,⟨Z1013,Z2011,(R Z3210 u122 122),Z4123⟩,⟨(R (R u90 Z1319 90) u122 122),Z2341,Z3574,(R (R u90 Z1319 90) u122 122)⟩⟩,⟨⟨(R u65 Z405 65),Z1566,(R Z2642 u123 123),Z3950⟩,⟨(R u71 Z732 71),Z1800,(R u120 Z2839 120),Z4070⟩,⟨(R u70 Z1089 70),(R (R Z2217 u105 105) u123 123),Z3271,Z4144⟩,⟨Z1381,Z2386,Z3710,Z1381⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1420,Z2433,Z3806⟩,⟨Z521,Z1609,(R u120 Z2686 120),(R Z3993 u106 106)⟩,⟨(R u90 Z882 90),Z1880,(R u120 Z2911 120),Z4092⟩,⟨(R u71 Z1156 71),Z2240,(R u120 Z3310 120),(R u71 Z1156 71)⟩⟩,⟨⟨Z161,Z1481,(R u121 Z2522 121),Z3883⟩,⟨Z596,(R u65 Z1679 65),Z2760,Z4022⟩,⟨Z942,(R u70 Z1950 70),(R (R Z3100 u122 122) u123 123),Z4110⟩,⟨(R u121 Z1258 121),Z2306,Z3384,(R u121 Z1258 121)⟩⟩,⟨⟨(R u71 Z312 71),(R u90 Z1525 90),Z2583,Z3925⟩,⟨(R u70 Z677 70),Z1760,Z2796,Z4041⟩,⟨Z1039,(R u120 Z2045 120),(R (R Z3237 u59 59) u61 61),Z4127⟩,⟨(R (R Z1345 u25 25) u59 59),Z2359,Z3579,(R (R Z1345 u25 25) u59 59)⟩⟩,⟨⟨Z421,Z1571,Z2647,(R Z3957 u106 106)⟩,⟨Z758,Z1826,Z2858,Z4075⟩,⟨(R u70 Z1099 70),(R (R Z2222 u105 105) u123 123),Z3283,Z4148⟩,⟨Z1392,Z2409,Z3721,Z1392⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z1450 u25 25) u61 61),Z2458,Z3858⟩,⟨Z527,Z1617,(R u120 Z2691 120),Z4001⟩,⟨Z894,Z1895,(R u58 (R u57 Z2948 57) 58),Z4096⟩,⟨(R u120 Z1193 120),Z2255,Z3320,(R u120 Z1193 120)⟩⟩,⟨⟨Z190,(R u90 Z1508 90),(R u121 Z2529 121),Z3902⟩,⟨Z625,Z1722,(R u120 Z2782 120),Z4026⟩,⟨Z975,(R u71 Z1994 71),(R Z3182 u61 61),(R Z4114 u106 106)⟩,⟨(R u90 Z1297 90),(R (R Z2327 u105 105) u125 125),Z3479,(R u90 Z1297 90)⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1535,(R Z2592 u122 122),Z3933⟩,⟨(R u7 Z703 7),Z1777,Z2819,Z4046⟩,⟨(R Z1051 u69 69),Z2059,(R (R Z3259 u123 123) u125 125),Z4132⟩,⟨Z1354,Z2371,Z3613,Z1354⟩⟩,⟨⟨(R u90 Z459 90),Z1576,Z2656,Z3964⟩,⟨Z787,Z1836,(R u120 Z2890 120),(R Z4079 u106 106)⟩,⟨Z1105,Z2226,(R u120 Z3295 120),Z4155⟩,⟨(R u90 Z1403 90),Z2414,Z3737,(R u90 Z1403 90)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z1466,Z2464,Z3862⟩,⟨Z559,Z1636,(R (R Z2721 u49 49) u61 61),Z4011⟩,⟨Z903,(R u6 Z1920 6),(R u58 (R u57 Z2954 57) 58),Z4101⟩,⟨(R u120 Z1207 120),Z2268,Z3337,(R u120 Z1207 120)⟩⟩,⟨⟨(R u70 Z278 70),(R u90 Z1514 90),Z2541,Z3912⟩,⟨(R u70 Z661 70),Z1742,Z2786,Z4031⟩,⟨Z1001,(R u71 Z2002 71),(R (R Z3205 u122 122) u125 125),(R Z4118 u106 106)⟩,⟨(R u90 Z1309 90),Z2332,Z3515,(R u90 Z1309 90)⟩⟩,⟨⟨Z368,Z1561,(R (R Z2616 u49 49) u59 59),Z3938⟩,⟨(R u71 Z726 71),Z1794,(R u120 Z2835 120),Z4065⟩,⟨Z1057,(R (R Z2193 u41 41) u59 59),Z3265,Z4139⟩,⟨(R Z1372 u123 123),(R Z2381 u106 106),Z3652,(R Z1372 u123 123)⟩⟩,⟨⟨Z490,Z1582,(R u120 Z2674 120),Z3970⟩,⟨(R u65 Z824 65),Z1848,(R u120 Z2902 120),Z4083⟩,⟨(R u71 Z1142 71),Z2230,(R u120 Z3301 120),Z4160⟩,⟨Z1410,Z2420,Z3763,Z1410⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u90 Z1416 90),Z2427,Z3791⟩,⟨Z512,Z1587,Z2681,Z3978⟩,⟨Z845,Z1860,(R u120 Z2908 120),Z4089⟩,⟨(R u71 Z1152 71),Z2236,(R u120 Z3307 120),(R u71 Z1152 71)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R Z1478 u125 125),Z2486,Z3880⟩,⟨Z579,(R u65 Z1670 65),(R Z2751 u125 125),Z4019⟩,⟨Z929,(R u70 Z1946 70),Z3097,Z4106⟩,⟨(R u121 (R u90 Z1252 90) 121),(R (R Z2297 u41 41) u61 61),Z3375,(R u121 (R u90 Z1252 90) 121)⟩⟩,⟨⟨(R u71 Z309 71),(R u90 Z1520 90),Z2577,Z3920⟩,⟨(R u70 Z673 70),Z1749,(R u120 Z2792 120),(R Z4037 u106 106)⟩,⟨Z1022,Z2016,(R (R Z3232 u59 59) u61 61),Z4124⟩,⟨(R (R u90 Z1320 90) u122 122),Z2342,Z3575,(R (R u90 Z1320 90) u122 122)⟩⟩,⟨⟨(R u65 Z408 65),Z1567,(R Z2644 u123 123),Z3952⟩,⟨Z739,Z1801,(R u120 Z2840 120),Z4071⟩,⟨(R u70 Z1091 70),(R (R Z2219 u105 105) u123 123),Z3274,Z4145⟩,⟨Z1382,Z2388,Z3716,Z1382⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1421,Z2435,Z3817⟩,⟨Z522,Z1610,Z2687,(R Z3994 u106 106)⟩,⟨Z884,Z1883,(R u121 Z2943 121),Z4093⟩,⟨Z1163,Z2241,Z3313,Z1163⟩⟩,⟨⟨Z187,Z1483,(R u121 Z2523 121),Z3884⟩,⟨Z599,(R u65 Z1682 65),(R Z2779 u56 56),Z4023⟩,⟨Z945,(R u70 Z1951 70),(R (R Z3101 u122 122) u123 123),Z4111⟩,⟨(R u121 Z1260 121),(R (R Z2323 u105 105) u125 125),Z3412,(R u121 Z1260 121)⟩⟩,⟨⟨(R u71 Z313 71),(R u90 Z1526 90),(R Z2588 u122 122),Z3926⟩,⟨(R u70 Z679 70),Z1763,Z2797,Z4042⟩,⟨Z1041,(R u120 Z2049 120),Z3247,Z4129⟩,⟨(R (R Z1346 u25 25) u59 59),Z2363,Z3591,(R (R Z1346 u25 25) u59 59)⟩⟩,⟨⟨(R Z442 u26 26),Z1572,Z2650,(R Z3958 u106 106)⟩,⟨Z766,Z1828,(R u120 Z2886 120),Z4076⟩,⟨(R u70 Z1100 70),Z2223,Z3291,Z4150⟩,⟨Z1393,Z2410,Z3722,Z1393⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z1451 u25 25) u61 61),Z2460,Z3859⟩,⟨Z552,Z1618,(R u120 Z2692 120),Z4002⟩,⟨Z898,(R Z1900 u69 69),(R u58 (R u57 Z2949 57) 58),Z4097⟩,⟨(R u120 Z1196 120),Z2257,Z3321,(R u120 Z1196 120)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1511,(R u121 Z2531 121),Z3904⟩,⟨(R Z627 u69 69),Z1725,(R u120 Z2783 120),Z4027⟩,⟨Z976,(R u71 Z1997 71),Z3198,(R Z4115 u106 106)⟩,⟨(R u90 Z1300 90),(R (R Z2328 u105 105) u125 125),Z3508,(R u90 Z1300 90)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1538,(R Z2593 u122 122),Z3934⟩,⟨(R u71 Z714 71),Z1780,Z2823,Z4047⟩,⟨(R Z1053 u69 69),(R Z2139 u41 41),(R (R Z3260 u123 123) u125 125),Z4133⟩,⟨Z1360,(R Z2376 u106 106),Z3614,Z1360⟩⟩,⟨⟨(R Z469 u106 106),Z1578,Z2657,Z3965⟩,⟨Z790,Z1837,(R u120 Z2896 120),Z4080⟩,⟨Z1110,Z2227,Z3296,Z4156⟩,⟨(R u90 Z1404 90),Z2416,Z3758,(R u90 Z1404 90)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z1468,Z2472,Z3866⟩,⟨Z568,Z1637,(R (R Z2722 u49 49) u61 61),Z4012⟩,⟨Z905,(R u70 Z1938 70),Z3052,(R Z4102 u106 106)⟩,⟨Z1210,Z2269,Z3339,Z1210⟩⟩,⟨⟨(R u70 Z279 70),Z1516,(R Z2564 u49 49),Z3914⟩,⟨(R u70 Z664 70),(R Z1743 u106 106),Z2787,Z4033⟩,⟨Z1002,(R u71 Z2003 71),(R (R Z3206 u122 122) u125 125),(R Z4120 u106 106)⟩,⟨(R u90 Z1312 90),Z2333,Z3531,(R u90 Z1312 90)⟩⟩,⟨⟨(R u1 Z379 1),Z1562,(R (R Z2618 u49 49) u59 59),Z3942⟩,⟨(R u71 Z727 71),Z1795,(R u120 Z2836 120),(R Z4066 u106 106)⟩,⟨(R u6 Z1069 6),(R (R Z2194 u41 41) u59 59),Z3267,Z4140⟩,⟨(R Z1374 u123 123),Z2382,Z3658,(R Z1374 u123 123)⟩⟩,⟨⟨Z493,Z1583,Z2675,Z3973⟩,⟨(R u65 Z826 65),Z1849,(R u120 Z2903 120),Z4084⟩,⟨(R u71 Z1144 71),Z2231,Z3302,Z4165⟩,⟨Z1411,Z2421,Z3775,Z1411⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1080715 ok1080715)
