import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2462268 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 57731139051561) (lf 155653) (lf 155653)) (node (lf 10805813401) (lf 3178789) (lf 10805813401) (lf 10805813401)) (node (lf 68723570860061) (lf 15704719384) (lf 68723570860061) (lf 68723570860061)) (lf 51133264076883)) (node (node (lf 647185) (lf 9298226494919463764140) (lf 647185) (lf 647185)) (node (lf 89464347826477860678582280) (lf 3211601) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 103366442483872) (lf 139651399532616) (lf 103366442483872) (lf 103366442483872)) (lf 16711885015)) (node (node (lf 6641530511650192507012) (lf 1007715) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11879702701) (lf 3375485) (lf 11879702701) (lf 11879702701)) (lf 127008023109831) (lf 16980353229)) (node (node (lf 87421711769747) (lf 140203706269886) (lf 87421711769747) (lf 87421711769747)) (node (lf 105015777091763) (lf 13422362631) (lf 105015777091763) (lf 105015777091763)) (lf 15906480331) (lf 1876069))) (node (node (node (lf 873787397950718084) (lf 1117024664621465828) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12013854883) (lf 3211569) (lf 12013854883) (lf 12013854883)) (node (lf 16980091061) (lf 16643981352) (lf 16980091061) (lf 16980091061)) (lf 121510330785941)) (node (node (lf 139273) (lf 132507192058031) (lf 139273) (lf 139273)) (node (lf 1053944579064430763) (lf 3391835) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 14161633475) (lf 138552827412566) (lf 14161633475) (lf 14161633475)) (lf 1794139)) (node (node (lf 84023517546408279781031942) (lf 8523800663) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12550840499) (lf 1089553) (lf 12550840499) (lf 12550840499)) (lf 99135754491495030974873608) (lf 14967070927)) (node (node (lf 2214830107) (lf 3326211) (lf 2214830107) (lf 2214830107)) (node (lf 31339772715033) (lf 16643981319) (lf 31339772715033) (lf 31339772715033)) (lf 7449731143) (lf 130307766132933))) (node (node (node (lf 1237127) (lf 1071986469458493610) (lf 1237127) (lf 1237127)) (node (lf 125906229502117) (lf 3211577) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819325111) (lf 102266795671606) (lf 12819325111) (lf 12819325111)) (lf 103367511405016791359471638)) (node (node (lf 10134659219) (lf 1974385) (lf 10134659219) (lf 10134659219)) (node (lf 11879686309) (lf 3359079) (lf 11879686309) (lf 11879686309)) (node (lf 117111747289283) (lf 131956831289446) (lf 117111747289283) (lf 117111747289283)) (lf 122610245066907)) (node (node (lf 13745439023113) (lf 136904768684216) (lf 13745439023113) (lf 13745439023113)) (node (lf 93089501971846011145191444) (lf 14362001413) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 8560262138234951729288) (lf 14967087321)) (node (node (lf 14832378013) (lf 3326221) (lf 14832378013) (lf 14832378013)) (node (lf 136901614280857) (lf 13422362641) (lf 136901614280857) (lf 136901614280857)) (lf 12396716465226540220432) (lf 108203214782563847118569510))) (node (node (node (lf 368669) (lf 139104127639781) (lf 368669) (lf 368669)) (node (lf 127005338427555) (lf 3162439) (lf 127005338427555) (lf 127005338427555)) (node (lf 9371806279240076607646) (lf 125356808634426) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 1777753)) (node (node (lf 29139004497941) (lf 132507192074417) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449468967) (lf 3482023) (lf 7449468967) (lf 7449468967)) (lf 56630151028807) (lf 68725718556701)) (node (node (lf 119309428007061) (lf 16980476124) (lf 119309428007061) (lf 119309428007061)) (node (lf 846776247694688404) (lf 17046683653) (lf 846776247694688404) (lf 846776247694688404)) (lf 981897982156300482) (lf 1859683)) (node (node (lf 10805829783) (lf 3277079) (lf 10805829783) (lf 10805829783)) (node (lf 103916399583387) (lf 16643981329) (lf 103916399583387) (lf 103916399583387)) (lf 6107619411) (lf 1908841)))) (node (node (node (node (lf 548883) (lf 66527500509225) (lf 548883) (lf 548883)) (node (lf 1335331) (lf 3227943) (lf 1335331) (lf 1335331)) (node (lf 11658900734477227884572) (lf 139648178307096) (lf 11658900734477227884572) (lf 11658900734477227884572)) (lf 51132995624981)) (node (node (lf 9961593105864873607174) (lf 62129856897103) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 96218878664867) (lf 3391829) (lf 96218878664867) (lf 96218878664867)) (node (lf 5570601027) (lf 126458065109076) (lf 5570601027) (lf 5570601027)) (lf 136903762043033)) (node (node (lf 7822230220957885309060) (lf 811059) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1080961229026328720) (lf 3473789) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 8486466157489772093574) (lf 9298154428528259072156)) (node (node (lf 120407060603027) (lf 8389599345) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015777091735) (lf 14362001415) (lf 105015777091735) (lf 105015777091735)) (lf 14832738501) (lf 57731139018789))) (node (node (node (lf 303109) (lf 1117024664621449416) (lf 303109) (lf 303109)) (node (lf 1351717) (lf 3375413) (lf 1351717) (lf 1351717)) (node (lf 139100905971869) (lf 102266661453876) (lf 139100905971869) (lf 139100905971869)) (lf 121510330671253)) (node (node (lf 1187977) (lf 131407411994831) (lf 1187977) (lf 1187977)) (node (lf 3020251173) (lf 3277149) (lf 3020251173) (lf 3020251173)) (node (lf 55530236715075) (lf 15705260122) (lf 55530236715075) (lf 55530236715075)) (lf 104576584825608357357961290)) (node (node (lf 118208171548823) (lf 7986667575) (lf 118208171548823) (lf 118208171548823)) (node (lf 12282388643) (lf 327685) (lf 12282388643) (lf 12282388643)) (lf 114912455614661) (lf 17114587351)) (node (node (lf 4093911069) (lf 3482023) (lf 4093911069) (lf 4093911069)) (node (lf 66524279119913) (lf 17046683655) (lf 66524279119913) (lf 66524279119913)) (lf 14027448519) (lf 1062977070778040516))) (node (node (node (lf 40134926082057) (lf 68727060930661) (lf 40134926082057) (lf 40134926082057)) (node (lf 1026919682631049348) (lf 3522875) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 12819292335) (lf 119858981978166) (lf 12819292335) (lf 12819292335)) (lf 122610110881991)) (node (node (lf 10403111059) (lf 7584210993) (lf 10403111059) (lf 10403111059)) (node (lf 15906218149) (lf 3506535) (lf 15906218149) (lf 15906218149)) (node (lf 125907840344261) (lf 16108044400) (lf 125907840344261) (lf 125907840344261)) (lf 8191345281055680184474)) (node (node (lf 48932092846103) (lf 8389615675) (lf 48932092846103) (lf 48932092846103)) (node (lf 11363464594523139899412) (lf 15301640197) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 1486230763086635074) (lf 14967054497)) (node (node (lf 8117414157133615939732) (lf 3260687) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 34638710399003) (lf 14362001425) (lf 34638710399003) (lf 34638710399003)) (lf 14027448521) (lf 128108608643239))) (node (node (node (lf 1286289) (lf 139104127639725) (lf 1286289) (lf 1286289)) (node (lf 1035923583015338118) (lf 3375433) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12819308721) (lf 136351925076026) (lf 12819308721) (lf 12819308721)) (lf 66526426882121)) (node (node (lf 83417800140907063963435012) (lf 132507057660081) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12819243183) (lf 3473779) (lf 12819243183) (lf 12819243183)) (lf 98530627489893313900199942) (lf 14832853205)) (node (node (lf 7969822186296669536392) (lf 139104060407996) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 31339772698647) (lf 1105937) (lf 31339772698647) (lf 31339772698647)) (lf 1679437) (lf 6913024067)) (node (node (lf 12819095707) (lf 3490073) (lf 12819095707) (lf 12819095707)) (node (lf 102816351084699) (lf 17046683665) (lf 102816351084699) (lf 102816351084699)) (lf 6107586579) (lf 57731273498665)))) (node (node (node (node (lf 1335429) (lf 136905372803303) (lf 1335429) (lf 1335429)) (node (lf 3422871587) (lf 3457321) (lf 3422871587) (lf 3422871587)) (node (lf 16980091067) (lf 13422362664) (lf 16980091067) (lf 16980091067)) (lf 48933972254741)) (node (node (lf 1302663) (lf 13503521126143398363182) (lf 1302663) (lf 1302663)) (node (lf 129204227498147) (lf 3539285) (lf 129204227498147) (lf 129204227498147)) (node (lf 97322144410151951708749891) (lf 138552693194836) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 136903762026697)) (node (node (lf 30238650343447) (lf 1859763) (lf 30238650343447) (lf 30238650343447)) (node (lf 3557187619) (lf 3441023) (lf 3557187619) (lf 3557187619)) (lf 40136939708425) (lf 52232909938719)) (node (node (lf 120409073901723) (lf 3195139) (lf 120409073901723) (lf 120409073901723)) (node (lf 855785096552530070) (lf 15301640199) (lf 855785096552530070) (lf 855785096552530070)) (lf 1695823) (lf 13134550210374361710628))) (node (node (node (lf 1351813) (lf 130307900334251) (lf 1351813) (lf 1351813)) (node (lf 29140078370853) (lf 3506485) (lf 29140078370853) (lf 29140078370853)) (node (lf 34638576148511) (lf 119858847760436) (lf 34638576148511) (lf 34638576148511)) (lf 972894631594852500)) (node (node (lf 1204243) (lf 140203773452495) (lf 1204243) (lf 1204243)) (node (lf 7315267629) (lf 3342687) (lf 7315267629) (lf 7315267629)) (node (lf 55530505183301) (lf 139652607492186) (lf 55530505183301) (lf 55530505183301)) (lf 104576584825607806998102042)) (node (node (lf 118209782145171) (lf 8121147449) (lf 118209782145171) (lf 118209782145171)) (node (lf 6863008549520194945170) (lf 12214255621) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 119311039013061) (lf 122610245099727)) (node (node (lf 6241624093) (lf 3178761) (lf 6241624093) (lf 6241624093)) (node (lf 12416639157) (lf 327697) (lf 12416639157) (lf 12416639157)) (lf 14966972619) (lf 1062977070777794724))) (node (node (node (lf 684626317392527492) (lf 68726792429645) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 30239724216359) (lf 3162431) (lf 30239724216359) (lf 30239724216359)) (node (lf 17114325151) (lf 131953610063926) (lf 17114325151) (lf 17114325151)) (lf 122609976631447)) (node (node (lf 14161240211) (lf 7584194609) (lf 14161240211) (lf 14161240211)) (node (lf 3288719403) (lf 3309933) (lf 3288719403) (lf 3288719403)) (node (lf 8412634141899923931268) (lf 136355548954736) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 999919527894007962)) (node (node (lf 84628054252200188107210760) (lf 2072701) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 103915996995733) (lf 1916933) (lf 103915996995733) (lf 103915996995733)) (lf 129206509478091) (lf 14832771233)) (node (node (lf 4228128799) (lf 3490067) (lf 4228128799) (lf 4228128799)) (node (lf 94905178124558541550665770) (lf 15301640209) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 16174948557) (lf 131407143526599))) (node (node (node (lf 1417349) (lf 139104396091597) (lf 1417349) (lf 1417349)) (node (lf 31338833174565) (lf 3490121) (lf 31338833174565) (lf 31338833174565)) (node (lf 12685090977) (lf 117661166649416) (lf 12685090977) (lf 12685090977)) (lf 48933972287513)) (node (node (lf 117108257235091) (lf 8892402629997261095088) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040452267) (lf 3375481) (lf 16040452267) (lf 16040452267)) (lf 118210990497987) (lf 121510733455565)) (node (node (lf 32437673631771) (lf 8523735103) (lf 32437673631771) (lf 32437673631771)) (node (lf 34638307581975) (lf 327687) (lf 34638307581975) (lf 34638307581975)) (lf 6241787981) (lf 15369789635)) (node (node (lf 14966841503) (lf 3244315) (lf 14966841503) (lf 14966841503)) (node (lf 855787295844155546) (lf 100065759117336) (lf 855787295844155546) (lf 855787295844155546)) (lf 14295916691) (lf 66527500755017)))) (node (node (node (node (lf 1597575) (lf 132506789388489) (lf 1597575) (lf 1597575)) (node (lf 11476967587) (lf 3195179) (lf 11476967587) (lf 11476967587)) (node (lf 139100906021037) (lf 15301640232) (lf 139100906021037) (lf 139100906021037)) (lf 12544182333624451366932)) (node (node (lf 1695903) (lf 132507192090831) (lf 1695903) (lf 1695903)) (node (lf 129205167055019) (lf 3473751) (lf 129205167055019) (lf 129205167055019)) (node (lf 15235326147) (lf 126458199326806) (lf 15235326147) (lf 15235326147)) (lf 14564270233)) (node (node (lf 47832446984211) (lf 8121147495) (lf 47832446984211) (lf 47832446984211)) (node (lf 3691405331) (lf 1089543) (lf 3691405331) (lf 3691405331)) (lf 48933166948361) (lf 12913148743045081579550)) (node (node (lf 981886983952629915) (lf 3260675) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1515577) (lf 1916935) (lf 1515577) (lf 1515577)) (lf 7449747535) (lf 128108474425541))) (node (node (node (lf 188423) (lf 131407411765419) (lf 188423) (lf 188423)) (node (lf 88255274378863047984037892) (lf 3424567) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 69823216672815) (lf 131953475846196) (lf 69823216672815) (lf 69823216672815)) (lf 48934106488855)) (node (node (lf 1812127763) (lf 8855513644349823500462) (lf 1812127763) (lf 1812127763)) (node (lf 11879686315) (lf 3424613) (lf 11879686315) (lf 11879686315)) (node (lf 97926681079912863791333380) (lf 136354743648356) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 121510733439179)) (node (node (lf 7896026202252887867526) (lf 136904835801273) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 33538661834789) (lf 13422362629) (lf 33538661834789) (lf 33538661834789)) (lf 128107668971721) (lf 140202699612319)) (node (node (lf 12684861595) (lf 3195149) (lf 12684861595) (lf 12684861595)) (node (lf 16711622839) (lf 12214255633) (lf 16711622839) (lf 16711622839)) (lf 16040845519) (lf 56631493189671))) (node (node (node (lf 630801) (lf 132507057873125) (lf 630801) (lf 630801)) (node (lf 56628540203047) (lf 3547567) (lf 56628540203047) (lf 56628540203047)) (node (lf 140200551866543) (lf 109963645616186) (lf 140200551866543) (lf 140200551866543)) (lf 999917878962176150)) (node (node (lf 46730922074131) (lf 132507192107241) (lf 46730922074131) (lf 46730922074131)) (node (lf 3154468903) (lf 3285391) (lf 3154468903) (lf 3154468903)) (node (lf 1630279) (lf 139654620758136) (lf 1630279) (lf 1630279)) (lf 51133398294557)) (node (node (lf 119307280507029) (lf 8389369917) (lf 119307280507029) (lf 119307280507029)) (node (lf 103915996881045) (lf 16643981317) (lf 103915996881045) (lf 103915996881045)) (lf 120410416439491) (lf 122060556402848)) (node (node (lf 4228112407) (lf 3277077) (lf 4228112407) (lf 4228112407)) (node (lf 105016045559979) (lf 1916945) (lf 105016045559979) (lf 105016045559979)) (lf 5839167571) (lf 1071984270166999206))) (node (node (node (lf 1679533) (lf 9298240007368016167116) (lf 1679533) (lf 1679533)) (node (lf 89462576903014139050622984) (lf 3244363) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 104466222612656) (lf 15705112648) (lf 104466222612656) (lf 104466222612656)) (lf 119311441764553)) (node (node (lf 99516339658901) (lf 1007735) (lf 99516339658901) (lf 99516339658901)) (node (lf 8781505959783715651750) (lf 3506553) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 127008023060679) (lf 139103053766813)) (node (node (lf 50031738740763) (lf 17114710238) (lf 50031738740763) (lf 50031738740763)) (node (lf 93696104730989123407855638) (lf 12214255623) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 7315628109) (lf 15504007331)) (node (node (lf 10805829789) (lf 3211553) (lf 10805829789) (lf 10805829789)) (node (lf 33539064504365) (lf 117657945423896) (lf 33539064504365) (lf 33539064504365)) (lf 14698569923) (lf 62129454227529))))) (node (node (node (node (node (lf 286725) (lf 66528037642313) (lf 286725) (lf 286725)) (node (lf 10805813401) (lf 3309861) (lf 10805813401) (lf 10805813401)) (node (lf 68723570810925) (lf 131951596797976) (lf 68723570810925) (lf 68723570810925)) (lf 48933972369477)) (node (node (lf 385055) (lf 9298240007367613317292) (lf 385055) (lf 385055)) (node (lf 89464347826477860678565896) (lf 3244369) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1597507) (lf 117661971955796) (lf 1597507) (lf 1597507)) (lf 14564384921)) (node (node (lf 7822122132367603810436) (lf 1007699) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 132503030849709) (lf 3391869) (lf 132503030849709) (lf 132503030849709)) (lf 7896134315035445444742) (lf 16980353181)) (node (node (lf 102815008792731) (lf 8523849849) (lf 102815008792731) (lf 102815008792731)) (node (lf 101717107957927) (lf 13422878792) (lf 101717107957927) (lf 101717107957927)) (lf 14027432133) (lf 59930162520133))) (node (node (node (lf 1089541) (lf 1080992019110461640) (lf 1089541) (lf 1089541)) (node (lf 15235080355) (lf 3244337) (lf 15235080355) (lf 15235080355)) (node (lf 16980091053) (lf 16912449576) (lf 16980091053) (lf 16980091053)) (lf 121510599237829)) (node (node (lf 270353) (lf 140203907735759) (lf 270353) (lf 270353)) (node (lf 1053944579064422562) (lf 3440987) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 8338874188302428700867) (lf 139652339056726) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 67626341212251)) (node (node (lf 100615582834835) (lf 8523800631) (lf 100615582834835) (lf 100615582834835)) (node (lf 12148170915) (lf 1187973) (lf 12148170915) (lf 12148170915)) (lf 99135754527523827993837576) (lf 17114587355)) (node (node (lf 1946378261) (lf 3350935) (lf 1946378261) (lf 1946378261)) (node (lf 66524279136297) (lf 16644104312) (lf 66524279136297) (lf 66524279136297)) (lf 7449862223) (lf 130307766132901))) (node (node (node (lf 1368199) (lf 1062978719843958954) (lf 1368199) (lf 1368199)) (node (lf 810742502000967812) (lf 3359035) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12819325103) (lf 109963377180726) (lf 12819325103) (lf 12819325103)) (lf 103367511432038939215052822)) (node (node (lf 10403094675) (lf 7584211053) (lf 10403094675) (lf 10403094675)) (node (lf 12685025453) (lf 3408231) (lf 12685025453) (lf 12685025453)) (node (lf 125907840311491) (lf 136354877866086) (lf 125907840311491) (lf 125907840311491)) (lf 122610245001371)) (node (node (lf 31338296188951) (lf 136904768684216) (lf 31338296188951) (lf 31338296188951)) (node (lf 11363464596172608782372) (lf 14362386518) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 8560262142083443769480) (lf 14967087313)) (node (node (lf 12684861589) (lf 3162383) (lf 12684861589) (lf 12684861589)) (node (lf 16711622809) (lf 13422960712) (lf 16711622809) (lf 16711622809)) (lf 114912858317001) (lf 108203214782563297027211302))) (node (node (node (lf 630813) (lf 130307900350669) (lf 630813) (lf 630813)) (node (lf 127005875298467) (lf 3211591) (lf 127005875298467) (lf 127005875298467)) (node (lf 12819341497) (lf 126456320278586) (lf 12819341497) (lf 12819341497)) (lf 48934106603593)) (node (node (lf 46731190542357) (lf 132507191877809) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449600047) (lf 3359091) (lf 7449600047) (lf 7449600047)) (lf 56630687899719) (lf 12839352759550854397980)) (node (node (lf 6789122479188201341064) (lf 16980476092) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 846777897163456660) (lf 17046741118) (lf 846777897163456660) (lf 846777897163456660)) (lf 1053955576194228418) (lf 6913040483)) (node (node (lf 12819112095) (lf 3375385) (lf 12819112095) (lf 12819112095)) (node (lf 105015911276715) (lf 16644186232) (lf 105015911276715) (lf 105015911276715)) (lf 5839151171) (lf 62129454243941)))) (node (node (node (node (lf 548899) (lf 132506789404901) (lf 548899) (lf 548899)) (node (lf 2885984291) (lf 3375401) (lf 2885984291) (lf 2885984291)) (node (lf 12685107381) (lf 12080021544) (lf 12685107381) (lf 12685107381)) (lf 46734814781461)) (node (node (lf 1302673) (lf 62129856897071) (lf 1302673) (lf 1302673)) (node (lf 102816082665643) (lf 3424597) (lf 102816082665643) (lf 102816082665643)) (node (lf 6644342851) (lf 15705210964) (lf 6644342851) (lf 6644342851)) (lf 14564368585)) (node (node (lf 1237015) (lf 679987) (lf 1237015) (lf 1237015)) (node (lf 1466419) (lf 3359103) (lf 1466419) (lf 1466419)) (lf 8486466157489704943750) (lf 1826911)) (node (node (lf 120409073885339) (lf 211114689265776) (lf 120409073885339) (lf 120409073885339)) (node (lf 101717107859607) (lf 14362402902) (lf 101717107859607) (lf 101717107859607)) (lf 15906480325) (lf 59930162274341))) (node (node (node (lf 565253) (lf 131407546245347) (lf 565253) (lf 565253)) (node (lf 29139809902627) (lf 3391797) (lf 29139809902627) (lf 29139809902627)) (node (lf 9298010295745849426076) (lf 109963242962996) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 990910679573217476)) (node (node (lf 1319057) (lf 131407411994799) (lf 1319057) (lf 1319057)) (node (lf 7315234859) (lf 3342685) (lf 7315234859) (lf 7315234859)) (node (lf 55530505150531) (lf 131956025983066) (lf 55530505150531) (lf 55530505150531)) (lf 104576584825608357357961242)) (node (node (lf 118209782161559) (lf 2039929) (lf 118209782161559) (lf 118209782161559)) (node (lf 12282388627) (lf 1089576) (lf 12282388627) (lf 12282388627)) (lf 128106595147973) (lf 14967038111)) (node (node (lf 6241394717) (lf 3514795) (lf 6241394717) (lf 6241394717)) (node (lf 66524279119897) (lf 17046757502) (lf 66524279119897) (lf 66524279119897)) (lf 14966989007) (lf 1062977070778040484))) (node (node (node (lf 79790579942186610048679940) (lf 62129722662989) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1368103) (lf 3178813) (lf 1368103) (lf 1368103)) (node (lf 12819292319) (lf 125356540198966) (lf 12819292319) (lf 12819292319)) (lf 122610110881943)) (node (node (lf 12013723795) (lf 62129856716849) (lf 12013723795) (lf 12013723795)) (node (lf 15906349229) (lf 3539303) (lf 15906349229) (lf 15906349229)) (node (lf 125908377215173) (lf 16644915320) (lf 125908377215173) (lf 125908377215173)) (lf 999920078253867162)) (node (node (lf 48930482233353) (lf 8523833435) (lf 48930482233353) (lf 48930482233353)) (node (lf 11363464596172608667668) (lf 15301910628) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 1486237360290627659) (lf 14966988961)) (node (node (lf 1302559) (lf 3293455) (lf 1302559) (lf 1302559)) (node (lf 33539064487963) (lf 14362484822) (lf 33539064487963) (lf 33539064487963)) (lf 132505178595529) (lf 131407277777095))) (node (node (node (lf 1417361) (lf 139104396091621) (lf 1417361) (lf 1417361)) (node (lf 1035927981061849222) (lf 3408201) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12819308705) (lf 138550948364346) (lf 12819308705) (lf 12819308705)) (lf 48934106505241)) (node (node (lf 83418980732527781374738436) (lf 132506789224625) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16040468655) (lf 3506547) (lf 16040468655) (lf 16040468655)) (lf 98531217785703672605851654) (lf 14832853197)) (node (node (lf 7969822190145161576584) (lf 2089087) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 65424767508503) (lf 1187975) (lf 65424767508503) (lf 65424767508503)) (lf 5436448843) (lf 6913024035)) (node (node (lf 14966579355) (lf 3522841) (lf 14966579355) (lf 14966579355)) (node (lf 7010609527555859234970) (lf 17046839422) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 14430150867) (lf 66528037642343)))) (node (node (node (node (lf 1597573) (lf 132506789404873) (lf 1597573) (lf 1597573)) (node (lf 6644097059) (lf 3506473) (lf 6644097059) (lf 6644097059)) (node (lf 103916399665325) (lf 14227767336) (lf 103916399665325) (lf 103916399665325)) (lf 51132995510293)) (node (node (lf 1433735) (lf 13503584177088541343790) (lf 1433735) (lf 1433735)) (node (lf 129205167038635) (lf 3359063) (lf 129205167038635) (lf 129205167038635)) (node (lf 13356277955) (lf 139652204838996) (lf 13356277955) (lf 13356277955)) (lf 119311307448473)) (node (node (lf 47830836387863) (lf 1728691) (lf 47830836387863) (lf 47830836387863)) (node (lf 3557187603) (lf 3309953) (lf 3557187603) (lf 3557187603)) (lf 48933703852103) (lf 69825364451407)) (node (node (lf 120409073868947) (lf 3219847) (lf 120409073868947) (lf 120409073868947)) (node (lf 828762948696850582) (lf 15301927012) (lf 828762948696850582) (lf 828762948696850582)) (lf 5436465227) (lf 13134568224772871192612))) (node (node (node (lf 1613957) (lf 130307900137643) (lf 1613957) (lf 1613957)) (node (lf 55528357437477) (lf 3522869) (lf 55528357437477) (lf 55528357437477)) (node (lf 69823216705591) (lf 125356405981236) (lf 69823216705591) (lf 69823216705591)) (lf 990909030104334484)) (node (node (lf 1543675923) (lf 140203773452463) (lf 1543675923) (lf 1543675923)) (node (lf 4094009381) (lf 3514795) (lf 4094009381) (lf 4094009381)) (node (lf 55531042054213) (lf 126459138850916) (lf 55531042054213) (lf 55531042054213)) (lf 122610379350227)) (node (node (lf 118209782210711) (lf 8121032793) (lf 118209782210711) (lf 118209782210711)) (node (lf 1482805) (lf 12214902838) (lf 1482805) (lf 1482805)) (lf 128107132035269) (lf 140202699612375)) (node (node (lf 85837127663781805736280084) (lf 3211529) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 101717107974297) (lf 1187880) (lf 101717107974297) (lf 101717107974297)) (lf 16040714443) (lf 1892455))) (node (node (node (lf 900799099506311300) (lf 68726792429613) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 56628003282983) (lf 3244351) (lf 56628003282983) (lf 56628003282983)) (node (lf 105015911309487) (lf 136351656640566) (lf 105015911309487) (lf 105015911309487)) (lf 118211661586583)) (node (node (lf 7748434236364146507923) (lf 62129722499121) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3288719399) (lf 3342701) (lf 3288719399) (lf 3288719399)) (node (lf 8412670170696942895236) (lf 138554572243056) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1810525)) (node (node (lf 84628054252200188107194376) (lf 8389615725) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 103916265447589) (lf 1917061) (lf 103916265447589) (lf 103916265447589)) (lf 120410282221763) (lf 14564335777)) (node (node (lf 6375612447) (lf 3522835) (lf 6375612447) (lf 6375612447)) (node (lf 94905178124558541550665754) (lf 15302008932) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 16174948553) (lf 127008828350631))) (node (node (node (lf 1679493) (lf 139104396091565) (lf 1679493) (lf 1679493)) (node (lf 57727112241189) (lf 3539273) (lf 57727112241189) (lf 57727112241189)) (node (lf 12685025441) (lf 119860189937736) (lf 12685025441) (lf 12685025441)) (lf 66526426865689)) (node (node (lf 99516339626131) (lf 1085498367919390896) (lf 99516339626131) (lf 99516339626131)) (node (lf 12819226791) (lf 3408249) (lf 12819226791) (lf 12819226791)) (lf 127007083520195) (lf 139103053766869)) (node (node (lf 32437539397651) (lf 8523604031) (lf 32437539397651) (lf 32437539397651)) (node (lf 65425170161687) (lf 1105960) (lf 65425170161687) (lf 65425170161687)) (lf 7315529805) (lf 15369789603)) (node (node (lf 8191210140627843104918) (lf 3277083) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 846779546229620890) (lf 102264782405656) (lf 846779546229620890) (lf 846779546229620890)) (lf 14698602707) (lf 66527500754985)))) (node (node (node (node (lf 1335443) (lf 136904835899593) (lf 1335443) (lf 1335443)) (node (lf 12013838499) (lf 3244331) (lf 12013838499) (lf 12013838499)) (node (lf 139100906021021) (lf 15435874344) (lf 139100906021021) (lf 139100906021021)) (lf 12544200348022960848916)) (node (node (lf 1695919) (lf 132507192090799) (lf 1695919) (lf 1695919)) (node (lf 129205167022243) (lf 3490135) (lf 129205167022243) (lf 129205167022243)) (node (lf 13624729795) (lf 15705227350) (lf 13624729795) (lf 13624729795)) (lf 16711884953)) (node (node (lf 47832447049751) (lf 8121147479) (lf 47832447049751) (lf 47832447049751)) (node (lf 3959840803) (lf 1106053) (lf 3959840803) (lf 3959840803)) (lf 57729259970569) (lf 12913288357382577569822)) (node (node (lf 981886983818403986) (lf 3285391) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 31339772813353) (lf 1917063) (lf 31339772813353) (lf 31339772813353)) (lf 5302214727) (lf 128108474425509))) (node (node (node (lf 319495) (lf 129207851638955) (lf 319495) (lf 319495)) (node (lf 99517413499043) (lf 3473719) (lf 99517413499043) (lf 99517413499043)) (node (lf 69823216672799) (lf 136351522422836) (lf 69823216672799) (lf 69823216672799)) (lf 47834326425623)) (node (node (lf 3422740499) (lf 9372026984762365821102) (lf 3422740499) (lf 3422740499)) (node (lf 11611234469) (lf 3457381) (lf 11611234469) (lf 11611234469)) (node (lf 112713432342723) (lf 138553766936676) (lf 112713432342723) (lf 112713432342723)) (lf 121510733439131)) (node (node (lf 7896026205551489900678) (lf 16712007896) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 33538661834773) (lf 13422862408) (lf 33538661834773) (lf 33538661834773)) (lf 8560262142083443769540) (lf 140202699579599)) (node (node (lf 14832345243) (lf 3244301) (lf 14832345243) (lf 14832345243)) (node (lf 136901614297241) (lf 12215001142) (lf 136901614297241) (lf 136901614297241)) (lf 8781650092566125297862) (lf 108203214782563847118798918))) (node (node (node (lf 237573) (lf 139104396091627) (lf 237573) (lf 237573)) (node (lf 88858040197222780681601030) (lf 3490115) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 140200551866527) (lf 116560715481146) (lf 140200551866527) (lf 140200551866527)) (lf 972895731106496662)) (node (node (lf 29139004465171) (lf 132507192107217) (lf 29139004465171) (lf 29139004465171)) (node (lf 4228243499) (lf 3309935) (lf 4228243499) (lf 4228243499)) (node (lf 47833655337027) (lf 139654889193596) (lf 47833655337027) (lf 47833655337027)) (lf 68725718605901)) (node (node (lf 101715094462601) (lf 68726792364093) (lf 101715094462601) (lf 101715094462601)) (node (lf 846777897163571364) (lf 16644087928) (lf 846777897163571364) (lf 846777897163571364)) (lf 129206509461699) (lf 122060556337312)) (node (node (lf 6375596055) (lf 3162391) (lf 6375596055) (lf 6375596055)) (node (lf 105016045559963) (lf 1917073) (lf 105016045559963) (lf 105016045559963)) (lf 6107603027) (lf 1044962122311188646))) (node (node (node (lf 918828892453732484) (lf 9298240007368016167084) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 89464347826477860678582308) (lf 3342667) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 104466222612640) (lf 131954818023496) (lf 104466222612640) (lf 104466222612640)) (lf 136903762043093)) (node (node (lf 117108525703317) (lf 974947) (lf 117108525703317) (lf 117108525703317)) (node (lf 1450033) (lf 3539321) (lf 1450033) (lf 1450033)) (lf 118211393151171) (lf 14832804045)) (node (node (lf 50031738707987) (lf 17114710206) (lf 50031738707987) (lf 50031738707987)) (node (lf 93696104703966975552176150) (lf 12214919222) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 14027432139) (lf 15772442819)) (node (node (lf 10805829785) (lf 3244321) (lf 10805829785) (lf 10805829785)) (node (lf 33539064504349) (lf 119856968712216) (lf 33539064504349) (lf 33539064504349)) (lf 14698569875) (lf 62129454227497))))) (node (node (node (node (node (lf 548869) (lf 66528037642281) (lf 548869) (lf 548869)) (node (lf 1319069) (lf 3162407) (lf 1319069) (lf 1319069)) (node (lf 68723570810909) (lf 136349643374616) (lf 68723570810909) (lf 68723570810909)) (lf 48933972369429)) (node (node (lf 647199) (lf 1957999) (lf 647199) (lf 647199)) (node (lf 1400875) (lf 3342673) (lf 1400875) (lf 1400875)) (node (lf 4765294659) (lf 119860995244116) (lf 4765294659) (lf 4765294659)) (lf 136903762043081)) (node (node (lf 7822230218758660702340) (lf 1007667) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16174686383) (lf 3416479) (lf 16174686383) (lf 16174686383)) (lf 8486430125394151096454) (lf 139103053717709)) (node (node (lf 120407194837147) (lf 8523849841) (lf 120407194837147) (lf 120407194837147)) (node (lf 101717107957911) (lf 14227767303) (lf 101717107957911) (lf 101717107957911)) (lf 14832771277) (lf 59930162520101))) (node (node (node (lf 73733) (lf 1117020816129425608) (lf 73733) (lf 73733)) (node (lf 15235113123) (lf 3260721) (lf 15235113123) (lf 15235113123)) (node (lf 16980091037) (lf 17046683688) (lf 16980091037) (lf 16980091037)) (lf 121510599237781)) (node (node (lf 401425) (lf 140203907735727) (lf 401425) (lf 401425)) (node (lf 1417261) (lf 3490139) (lf 1417261) (lf 1417261)) (node (lf 1613893) (lf 125358956118106) (lf 1613893) (lf 1613893)) (lf 51133398278171)) (node (node (lf 118207768879251) (lf 7986798679) (lf 118207768879251) (lf 118207768879251)) (node (lf 12148170899) (lf 10200743941) (lf 12148170899) (lf 12148170899)) (lf 99135754527527676485877768) (lf 14967070879)) (node (node (lf 4093878299) (lf 3416479) (lf 4093878299) (lf 4093878299)) (node (lf 66524279136281) (lf 16912449543) (lf 66524279136281) (lf 66524279136281)) (lf 100949364644900102929465414) (lf 128108474179749))) (node (node (node (lf 1630343) (lf 1071985919098699946) (lf 1630343) (lf 1630343)) (node (lf 1026915284114751620) (lf 3391803) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12819325087) (lf 116560447045686) (lf 12819325087) (lf 12819325087)) (lf 103367511432038389123694614)) (node (node (lf 12013707411) (lf 62129856946257) (lf 12013707411) (lf 12013707411)) (node (lf 15906250925) (lf 3424615) (lf 15906250925) (lf 15906250925)) (node (lf 125908377182403) (lf 138553901154406) (lf 125908377182403) (lf 125908377182403)) (lf 120410684874907)) (node (node (lf 48930482233367) (lf 8523849851) (lf 48930482233367) (lf 48930482233367)) (node (lf 11363464596172608782356) (lf 14630469637) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 8560262142083443753096) (lf 14967087265)) (node (node (lf 14832345237) (lf 3211535) (lf 14832345237) (lf 14832345237)) (node (lf 1116994424628740248) (lf 14227767313) (lf 1116994424628740248) (lf 1116994424628740248)) (lf 14027448525) (lf 131407277777123))) (node (node (node (lf 630829) (lf 130307900350637) (lf 630829) (lf 630829)) (node (lf 127005875364007) (lf 3227975) (lf 127005875364007) (lf 127005875364007)) (node (lf 12819341489) (lf 15704997946) (lf 12819341489) (lf 12819341489)) (lf 66526426882133)) (node (node (lf 46732801155093) (lf 132507057856721) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879702699) (lf 3391859) (lf 11879702699) (lf 11879702699)) (lf 56630687883331) (lf 12839492372788972978204)) (node (node (lf 7969714099905612644488) (lf 16980345020) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1499191) (lf 139271) (lf 1499191) (lf 1499191)) (lf 1053962173398221003) (lf 6778806339)) (node (node (lf 14966595743) (lf 3408153) (lf 14966595743) (lf 14966595743)) (node (lf 105015911276699) (lf 16912449553) (lf 105015911276699) (lf 105015911276699)) (lf 5839151123) (lf 66527500755045)))) (node (node (node (node (lf 9518817198302440767492) (lf 136904835916005) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 6644080675) (lf 3408169) (lf 6644080675) (lf 6644080675)) (node (lf 12685107373) (lf 12214255656) (lf 12685107373) (lf 12685107373)) (lf 51133264076869)) (node (node (lf 1433745) (lf 69826438291535) (lf 1433745) (lf 1433745)) (node (lf 129204361732267) (lf 3473749) (lf 129204361732267) (lf 129204361732267)) (node (lf 5570650179) (lf 131955623329876) (lf 5570650179) (lf 5570650179)) (lf 16711885013)) (node (node (lf 30238247673875) (lf 13651140118577370775602) (lf 30238247673875) (lf 30238247673875)) (node (lf 3691421747) (lf 3383707) (lf 3691421747) (lf 3691421747)) (lf 1646665) (lf 52232909938767)) (node (node (lf 102815008776339) (lf 3162371) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015642742935) (lf 14630469639) (lf 105015642742935) (lf 105015642742935)) (lf 15906611405) (lf 13134568226422340206660))) (node (node (node (lf 1122437) (lf 131407546245323) (lf 1122437) (lf 1122437)) (node (lf 55528088969251) (lf 3424565) (lf 55528088969251) (lf 55528088969251)) (node (lf 1564735) (lf 116560312827956) (lf 1564735) (lf 1564735)) (lf 8117540287063797563540)) (node (node (lf 1450129) (lf 140203773485263) (lf 1450129) (lf 1450129)) (node (lf 3288703013) (lf 3277151) (lf 3288703013) (lf 3288703013)) (node (lf 55531042021443) (lf 136354072559706) (lf 55531042021443) (lf 55531042021443)) (lf 104576584825608357357895706)) (node (node (lf 100615985488019) (lf 8121147497) (lf 100615985488019) (lf 100615985488019)) (node (lf 12550824099) (lf 12080021509) (lf 12550824099) (lf 12550824099)) (lf 128107132035271) (lf 17114587343)) (node (node (lf 4093878293) (lf 3547567) (lf 4093878293) (lf 4093878293)) (node (lf 66524279021593) (lf 10200743953) (lf 66524279021593) (lf 66524279021593)) (lf 16040730831) (lf 1044961022799544484))) (node (node (node (lf 79791760533807327459983364) (lf 62129722662957) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 30239321546787) (lf 3195197) (lf 30239321546787) (lf 30239321546787)) (node (lf 17114325175) (lf 126456051843126) (lf 17114325175) (lf 17114325175)) (lf 119311441649815)) (node (node (lf 14161207443) (lf 7584194665) (lf 14161207443) (lf 14161207443)) (node (lf 8707709976289488486564) (lf 3178861) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 125908377247941) (lf 16913350780) (lf 125908377247941) (lf 125908377247941)) (lf 999920078253801626)) (node (node (lf 84628054252200188107210772) (lf 8523833403) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 103916265447603) (lf 15435874309) (lf 103916265447603) (lf 103916265447603)) (lf 113813212455107) (lf 14832836817)) (node (node (lf 2214846491) (lf 3326223) (lf 2214846491) (lf 2214846491)) (node (lf 34638576115739) (lf 14630469649) (lf 34638576115739) (lf 34638576115739)) (lf 16174948559) (lf 131407277777063))) (node (node (node (lf 1679505) (lf 132507057823949) (lf 1679505) (lf 1679505)) (node (lf 1035927981531652230) (lf 3424585) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12819243169) (lf 139650460008506) (lf 12819243169) (lf 12819243169)) (lf 66526426882073)) (node (node (lf 86321931657363) (lf 1085498367919587536) (lf 86321931657363) (lf 86321931657363)) (node (lf 11745452199) (lf 3539315) (lf 11745452199) (lf 11745452199)) (lf 98531217821735768159698950) (lf 16980353243)) (node (node (lf 7969822190145161560200) (lf 8523800687) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 34638307680279) (lf 10200743943) (lf 34638307680279) (lf 34638307680279)) (lf 7315497035) (lf 15504023779)) (node (node (lf 12819095703) (lf 3162395) (lf 12819095703) (lf 12819095703)) (node (lf 855787295844221098) (lf 10200875032) (lf 855787295844221098) (lf 855787295844221098)) (lf 14698586323) (lf 62129454243913)))) (node (node (node (node (lf 1204359) (lf 136904835915977) (lf 1204359) (lf 1204359)) (node (lf 6644129827) (lf 3522857) (lf 6644129827) (lf 6644129827)) (node (lf 103916399665309) (lf 14362001448) (lf 103916399665309) (lf 103916399665309)) (lf 12544200349672429731908)) (node (node (lf 1695879) (lf 132507192090855) (lf 1695879) (lf 1695879)) (node (lf 102816082649251) (lf 3408215) (lf 102816082649251) (lf 102816082649251)) (node (lf 13624713411) (lf 119861129461846) (lf 13624713411) (lf 13624713411)) (lf 136903762026649)) (node (node (lf 47832447000599) (lf 15168323762) (lf 47832447000599) (lf 47832447000599)) (node (lf 3959873587) (lf 57349) (lf 3959873587) (lf 3959873587)) (lf 44535120453641) (lf 69825364418639)) (node (node (lf 837756402579759250) (lf 3227907) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 855785096552431766) (lf 15435874311) (lf 855785096552431766) (lf 855785096552431766)) (lf 5436465223) (lf 13134568226422339960868))) (node (node (node (lf 1105927) (lf 131407411962059) (lf 1105927) (lf 1105927)) (node (lf 55528894308389) (lf 3359031) (lf 55528894308389) (lf 55528894308389)) (node (lf 69823216705583) (lf 126455917625396) (lf 69823216705583) (lf 69823216705583)) (lf 990910679573102740)) (node (node (lf 1812111379) (lf 9372026984762366017742) (lf 1812111379) (lf 1812111379)) (node (lf 7315234853) (lf 3375461) (lf 7315234853) (lf 7315234853)) (node (lf 55531042086981) (lf 15705342052) (lf 55531042086981) (lf 55531042086981)) (lf 122610379350219)) (node (node (lf 6715326495144419672198) (lf 8120901689) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 31339638579237) (lf 12482723845) (lf 31339638579237) (lf 31339638579237)) (lf 128107668906181) (lf 122610245099679)) (node (node (lf 10805813403) (lf 3227913) (lf 10805813403) (lf 10805813403)) (node (lf 136901614297269) (lf 12080021521) (lf 136901614297269) (lf 136901614297269)) (lf 14966972615) (lf 57731273482311))) (node (node (node (lf 237585) (lf 13429734148748914294828) (lf 237585) (lf 237585)) (node (lf 56628540153895) (lf 3277119) (lf 56628540153895) (lf 56628540153895)) (node (lf 105015911309471) (lf 138550679928886) (lf 105015911309471) (lf 105015911309471)) (lf 122609976533143)) (node (node (lf 1220629) (lf 7583965233) (lf 1220629) (lf 1220629)) (node (lf 4228259887) (lf 3211631) (lf 4228259887) (lf 4228259887)) (node (lf 8412670172895966150788) (lf 139654083887216) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 51133398294605)) (node (node (lf 88520954929301) (lf 8389501021) (lf 88520954929301) (lf 88520954929301)) (node (lf 103916265447573) (lf 16107044869) (lf 103916265447573) (lf 103916265447573)) (lf 129206375243971) (lf 122060556402896)) (node (node (lf 2080595991) (lf 3178773) (lf 2080595991) (lf 2080595991)) (node (lf 94905178115550791936065562) (lf 15435874321) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 8855378520966094717072) (lf 131407143297191))) (node (node (node (lf 1417373) (lf 139104127590605) (lf 1417373) (lf 1417373)) (node (lf 31338833174537) (lf 3162443) (lf 31338833174537) (lf 31338833174537)) (node (lf 12416589985) (lf 125357748158536) (lf 12416589985) (lf 12416589985)) (lf 66526426767385)) (node (node (lf 117108525670547) (lf 1085498367650955440) (lf 117108525670547) (lf 117108525670547)) (node (lf 16040452263) (lf 3449251) (lf 16040452263) (lf 16040452263)) (lf 118211393167559) (lf 121510733455517)) (node (node (lf 50031738724379) (lf 115457101795695841518534718) (lf 50031738724379) (lf 50031738724379)) (node (lf 65424633159703) (lf 12080021511) (lf 65424633159703) (lf 65424633159703)) (lf 6241755205) (lf 15772475619)) (node (node (lf 1318945) (lf 3440925) (lf 1318945) (lf 1318945)) (node (lf 855786745484361882) (lf 109961363914776) (lf 855786745484361882) (lf 855786745484361882)) (lf 14430134467) (lf 57731273269289)))) (node (node (node (node (lf 1597587) (lf 136905372803273) (lf 1597587) (lf 1597587)) (node (lf 15235063971) (lf 3309867) (lf 15235063971) (lf 15235063971)) (node (lf 12685058221) (lf 1916968) (lf 12685058221) (lf 12685058221)) (lf 12544200349672429617172)) (node (node (lf 927837191354318982) (lf 140203907735783) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 837765199746654370) (lf 3539287) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 14161600707) (lf 131955757547606) (lf 14161600707) (lf 14161600707)) (lf 136903761928345)) (node (node (lf 84022336846697872777953286) (lf 8121147447) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3959840787) (lf 139269) (lf 3959840787) (lf 3959840787)) (lf 99135754527527676485877828) (lf 12913288357382309134366)) (node (node (lf 981886983952621714) (lf 3293443) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 31339772813337) (lf 16107044871) (lf 31339772813337) (lf 31339772813337)) (lf 6375989323) (lf 130307497681093))) (node (node (node (lf 581639) (lf 1071986469458690250) (lf 581639) (lf 581639)) (node (lf 125905692565667) (lf 3506487) (lf 125905692565667) (lf 125905692565667)) (node (lf 11732696719070832476190) (lf 138550545711156) (lf 11732696719070832476190) (lf 11732696719070832476190)) (lf 103367511432038939215151174)) (node (node (lf 5570256915) (lf 9372026984762097385646) (lf 5570256915) (lf 5570256915)) (node (lf 12684992683) (lf 3506533) (lf 12684992683) (lf 12684992683)) (node (lf 117111478853827) (lf 139653278580836) (lf 117111478853827) (lf 117111478853827)) (lf 121510733373595)) (node (node (lf 7896026205551422750854) (lf 16712007864) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 29140480991253) (lf 14227767301) (lf 29140480991253) (lf 29140480991253)) (lf 7969930299079227113608) (lf 140202699579551)) (node (node (lf 10805813397) (lf 3260685) (lf 10805813397) (lf 10805813397)) (node (lf 12416622745) (lf 12482723857) (lf 12416622745) (lf 12416622745)) (lf 1712209) (lf 108203214782563847118798886))) (node (node (node (lf 368645) (lf 132507057873101) (lf 368645) (lf 368645)) (node (lf 88859811120685952352403462) (lf 3195205) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 140200551833775) (lf 117660227125306) (lf 140200551833775) (lf 140200551833775)) (lf 999917878962077846)) (node (node (lf 46731190509587) (lf 132507192107185) (lf 46731190509587) (lf 46731190509587)) (node (lf 7449468971) (lf 3342703) (lf 7449468971) (lf 7449468971)) (lf 56629748359235) (lf 68725718605853)) (node (node (lf 88520954912905) (lf 14020088513050138345532) (lf 88520954912905) (lf 88520954912905)) (node (lf 846777897163571348) (lf 16912449541) (lf 846777897163571348) (lf 846777897163571348)) (lf 129207314800843) (lf 122060287901856)) (node (node (lf 6375858207) (lf 3211543) (lf 6375858207) (lf 6375858207)) (node (lf 103916399648939) (lf 16107044881) (lf 103916399648939) (lf 103916399648939)) (lf 5704933443) (lf 1071984270166769830))) (node (node (node (lf 253969) (lf 8855504637150434525356) (lf 253969) (lf 253969)) (node (lf 89464347790445215167578120) (lf 3359055) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 104466222547104) (lf 136352864600136) (lf 104466222547104) (lf 104466222547104)) (lf 119311441764505)) (node (node (lf 117110136316053) (lf 974931) (lf 117110136316053) (lf 117110136316053)) (node (lf 26941189365801) (lf 3187075) (lf 26941189365801) (lf 26941189365801)) (lf 127007486173379) (lf 16980353237)) (node (node (lf 10404224882845128286226) (lf 17114579134) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 93696104730989123407757334) (lf 12482723847) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 13758980293) (lf 15772442787)) (node (node (lf 10805829785) (lf 3277089) (lf 10805829785) (lf 10805829785)) (node (lf 68723570860085) (lf 125354526933016) (lf 68723570860085) (lf 68723570860085)) (lf 8043744303020015894674) (lf 66527500738633))))) (node (node (node (node (node (lf 286739) (lf 62129453998121) (lf 286739) (lf 286739)) (node (lf 1319065) (lf 3211559) (lf 1319065) (lf 1319065)) (node (lf 11658617006051033448476) (lf 138548666662936) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 51132995625029)) (node (node (lf 647215) (lf 69826572574823) (lf 647215) (lf 647215)) (node (lf 1342097980676988962) (lf 3375445) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 5033730115) (lf 125358553464916) (lf 5033730115) (lf 5033730115)) (lf 119311441666201)) (node (node (lf 7822230220957683957892) (lf 811091) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16174686381) (lf 3441021) (lf 16174686381) (lf 16174686381)) (lf 8486466154191170060422) (lf 139103053717661)) (node (node (lf 102814874558611) (lf 8523817073) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015777091751) (lf 14228185172) (lf 105015777091751) (lf 105015777091751)) (lf 15906513101) (lf 55531981545509))) (node (node (node (lf 172037) (lf 1117024664621465800) (lf 172037) (lf 172037)) (node (lf 8338730055520019054755) (lf 3309873) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 139100905971885) (lf 100067638165556) (lf 139100905971885) (lf 139100905971885)) (lf 119311307415701)) (node (node (lf 663569) (lf 140203773485287) (lf 663569) (lf 663569)) (node (lf 3288703019) (lf 3195229) (lf 3288703019) (lf 3288703019)) (node (lf 46734143692867) (lf 126458467762266) (lf 46734143692867) (lf 46734143692867)) (lf 52232909905947)) (node (node (lf 100615985504407) (lf 7986798647) (lf 100615985504407) (lf 100615985504407)) (node (lf 12550856883) (lf 10201636888) (lf 12550856883) (lf 12550856883)) (lf 99135754527527676485861384) (lf 14967038159)) (node (node (lf 2214830101) (lf 3449251) (lf 2214830101) (lf 2214830101)) (node (lf 31339638497305) (lf 16912539772) (lf 31339638497305) (lf 31339638497305)) (lf 14027448523) (lf 130307497435301))) (node (node (node (lf 1122313) (lf 1941613) (lf 1122313) (lf 1122313)) (node (lf 1026919682161262724) (lf 3440955) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 17114325179) (lf 117659958689846) (lf 17114325179) (lf 17114325179)) (lf 119311441748119)) (node (node (lf 14161191059) (lf 7584211025) (lf 14161191059) (lf 14161191059)) (node (lf 12684992677) (lf 3457383) (lf 12684992677) (lf 12684992677)) (node (lf 117111747322053) (lf 139653412798566) (lf 117111747322053) (lf 117111747322053)) (lf 999920078253867210)) (node (node (lf 48929945346057) (lf 8389615707) (lf 48929945346057) (lf 48929945346057)) (node (lf 11363446580124630417428) (lf 14630821978) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 1663051) (lf 14967054545)) (node (node (lf 14832607389) (lf 3244303) (lf 14832607389) (lf 14832607389)) (node (lf 1531963) (lf 14228267092) (lf 1531963) (lf 1531963)) (lf 132505178595533) (lf 128108608643271))) (node (node (node (lf 9887797121271134814212) (lf 139104127639757) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 819750800901554310) (lf 3342663) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12819341473) (lf 131953878499386) (lf 12819341473) (lf 12819341473)) (lf 48934106603545)) (node (node (lf 46732801187861) (lf 132507057856689) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879702695) (lf 3424627) (lf 11879702695) (lf 11879702695)) (lf 56630687948871) (lf 12839492372788570325020)) (node (node (lf 7969822190145161576596) (lf 139104060407996) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 34638441930775) (lf 1187847) (lf 34638441930775) (lf 34638441930775)) (lf 1053962173398212802) (lf 6778806307)) (node (node (lf 10671579287) (lf 3473689) (lf 10671579287) (lf 10671579287)) (node (lf 105015911211163) (lf 16912621692) (lf 105015911211163) (lf 105015911211163)) (lf 6107586627) (lf 57731273498697)))) (node (node (node (node (lf 1204357) (lf 128108608659657) (lf 1204357) (lf 1204357)) (node (lf 2886000675) (lf 3424553) (lf 2886000675) (lf 2886000675)) (node (lf 12685107357) (lf 12482723880) (lf 12685107357) (lf 12685107357)) (lf 51133264076821)) (node (node (lf 1695889) (lf 69826438291503) (lf 1695889) (lf 1695889)) (node (lf 102815948431523) (lf 3490133) (lf 102815948431523) (lf 102815948431523)) (node (lf 6644392003) (lf 136353669906516) (lf 6644392003) (lf 6644392003)) (lf 14564368537)) (node (node (lf 47830433718291) (lf 1859795) (lf 47830433718291) (lf 47830433718291)) (node (lf 3959857203) (lf 3408255) (lf 3959857203) (lf 3959857203)) (lf 48933166964805) (lf 69825364451415)) (node (node (lf 120407194820755) (lf 3187075) (lf 120407194820755) (lf 120407194820755)) (node (lf 855785096552530086) (lf 14630838362) (lf 855785096552530086) (lf 855785096552530086)) (lf 8707854109071898132676) (lf 13134568226422340206628))) (node (node (node (lf 1220741) (lf 131407546245291) (lf 1220741) (lf 1220741)) (node (lf 55528894275619) (lf 3473717) (lf 55528894275619) (lf 55528894275619)) (node (lf 34638576148527) (lf 117659824472116) (lf 34638576148527) (lf 34638576148527)) (lf 990910679573217428)) (node (node (lf 1712273) (lf 140203773485231) (lf 1712273) (lf 1712273)) (node (lf 4094042157) (lf 3318163) (lf 4094042157) (lf 4094042157)) (node (lf 46734412161093) (lf 138553095848026) (lf 46734412161093) (lf 46734412161093)) (lf 104576584816600607743361050)) (node (node (lf 118208171532435) (lf 8121147481) (lf 118208171532435) (lf 118208171532435)) (node (lf 12550824083) (lf 12080685108) (lf 12550824083) (lf 12550824083)) (lf 128107668906183) (lf 17114587295)) (node (node (lf 6241361941) (lf 3383707) (lf 6241361941) (lf 6241361941)) (node (lf 11511308765289750265880) (lf 10201735192) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 13893198023) (lf 1062975421309026468))) (node (node (node (lf 79791760605864921497911300) (lf 68727060930605) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 56627600613411) (lf 3277117) (lf 56627600613411) (lf 56627600613411)) (node (lf 17114325167) (lf 15704965174) (lf 17114325167) (lf 17114325167)) (lf 122609976631495)) (node (node (lf 12013756563) (lf 7584194641) (lf 12013756563) (lf 12013756563)) (node (lf 1433647) (lf 3244397) (lf 1433647) (lf 1433647)) (node (lf 7822338331541218279556) (lf 17047568510) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 990912328639266970)) (node (node (lf 84628054252196339615170568) (lf 8255135803) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 101716973740181) (lf 15436128358) (lf 101716973740181) (lf 101716973740181)) (lf 120410416455883) (lf 14832836769)) (node (node (lf 2214846487) (lf 3391763) (lf 2214846487) (lf 2214846487)) (node (lf 67624193450011) (lf 14630920282) (lf 67624193450011) (lf 67624193450011)) (lf 14027432137) (lf 128108608413863))) (node (node (node (lf 1286277) (lf 132507057823917) (lf 1286277) (lf 1286277)) (node (lf 8486322024707295297670) (lf 3457353) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12685090993) (lf 116561655005256) (lf 12685090993) (lf 12685090993)) (lf 66526426865737)) (node (node (lf 99516071190675) (lf 1085498367919587504) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819226795) (lf 3252619) (lf 12819226795) (lf 12819226795)) (lf 113812943986883) (lf 14832853149)) (node (node (lf 1269787) (lf 8523735135) (lf 1269787) (lf 1269787)) (node (lf 30239992635415) (lf 10201653272) (lf 30239992635415) (lf 30239992635415)) (lf 5436448837) (lf 15772459235)) (node (node (lf 14966579351) (lf 3195163) (lf 14966579351) (lf 14966579351)) (node (lf 855787295844221082) (lf 98966247473176) (lf 855787295844221082) (lf 855787295844221082)) (lf 14295916739) (lf 62129454243881)))) (node (node (node (node (lf 1335431) (lf 136905372803301) (lf 1335431) (lf 1335431)) (node (lf 11208532131) (lf 3162411) (lf 11208532131) (lf 11208532131)) (node (lf 139100906021045) (lf 14630469672) (lf 139100906021045) (lf 139100906021045)) (lf 12544200349672429731860)) (node (node (lf 1433759) (lf 140203907735787) (lf 1433759) (lf 1433759)) (node (lf 129204361715875) (lf 3424599) (lf 129204361715875) (lf 129204361715875)) (node (lf 14161584323) (lf 125358687682646) (lf 14161584323) (lf 14161584323)) (lf 16711885001)) (node (node (lf 30238650327059) (lf 8523817079) (lf 30238650327059) (lf 30238650327059)) (node (lf 3691405347) (lf 1105925) (lf 3691405347) (lf 3691405347)) (lf 48933166964745) (lf 69825364418591)) (node (node (lf 981871590655615122) (lf 3252619) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 855784546461073558) (lf 15436144742) (lf 855784546461073558) (lf 855784546461073558)) (lf 6376005711) (lf 130307766132963))) (node (node (node (lf 73735) (lf 131407411962027) (lf 73735) (lf 73735)) (node (lf 55528894341157) (lf 3408183) (lf 55528894341157) (lf 55528894341157)) (node (lf 69823216705567) (lf 15704948788) (lf 69823216705567) (lf 69823216705567)) (lf 1761367)) (node (node (lf 3422724115) (lf 9372026984762366017710) (lf 3422724115) (lf 3422724115)) (node (lf 7315365933) (lf 3391845) (lf 7315365933) (lf 7315365933)) (node (lf 97926090784102505085681668) (lf 131956697071716) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 122610379350171)) (node (node (lf 7895918115861830975622) (lf 13872496543862660726840) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 31339638579221) (lf 12483338298) (lf 31339638579221) (lf 31339638579221)) (lf 128106595131529) (lf 140202699612367)) (node (node (lf 10537361557) (lf 3178765) (lf 10537361557) (lf 10537361557)) (node (lf 12416639129) (lf 12080783412) (lf 12416639129) (lf 12416639129)) (lf 16040714439) (lf 61029808365607))) (node (node (node (lf 368657) (lf 13429788193594314162220) (lf 368657) (lf 368657)) (node (lf 56628540137507) (lf 3350935) (lf 56628540137507) (lf 56628540137507)) (node (lf 140200551866551) (lf 139650191573046) (lf 140200551866551) (lf 140200551866551)) (lf 999917878962176198)) (node (node (lf 29138736029715) (lf 111225344864161882050265136) (lf 29138736029715) (lf 29138736029715)) (node (lf 7449485359) (lf 3244399) (lf 7449485359) (lf 7449485359)) (node (lf 8412670172896167501956) (lf 138555109113976) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 68725718605909)) (node (node (lf 101715094462613) (lf 8389500989) (lf 101715094462613) (lf 101715094462613)) (node (lf 101716973625493) (lf 16107217008) (lf 101716973625493) (lf 101716973625493)) (lf 129207314784459) (lf 999920078052524192)) (node (node (lf 6375596059) (lf 3227925) (lf 6375596059) (lf 6375596059)) (node (lf 94905178124557991190806554) (lf 15436226662) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 1728595) (lf 1071984270166999238))) (node (node (node (lf 1679517) (lf 139104127590573) (lf 1679517) (lf 1679517)) (node (lf 57727112224777) (lf 3195211) (lf 57727112224777) (lf 57727112224777)) (node (lf 855787295642878112) (lf 126457259802696) (lf 855787295642878112) (lf 855787295642878112)) (lf 14564384981)) (node (node (lf 117110136283283) (lf 1085497268139327664) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040583343) (lf 3473785) (lf 16040583343) (lf 16040583343)) (lf 127007486189767) (lf 139103053766861)) (node (node (lf 32437673615379) (lf 140203773386943) (lf 32437673615379) (lf 32437673615379)) (node (lf 93696104730989123407855654) (lf 12080701492) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 7315497029) (lf 15504007363)) (node (node (lf 1297054836638056464) (lf 3178785) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 1548349) (lf 116558433779736) (lf 1548349) (lf 1548349)) (lf 14430134419) (lf 66528037642341)))) (node (node (node (node (lf 1597603) (lf 9150666052579048063176) (lf 1597603) (lf 1597603)) (node (lf 11476983971) (lf 3178801) (lf 11476983971) (lf 11476983971)) (node (lf 12685058205) (lf 16107044904) (lf 12685058205) (lf 12685058205)) (lf 119311307530389)) (node (node (lf 1187857) (lf 132507192058063) (lf 1187857) (lf 1187857)) (node (lf 1053937981860438178) (lf 3359067) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 15235342531) (lf 136353804124246) (lf 15235342531) (lf 15235342531)) (lf 9150562459341049888920)) (node (node (lf 84023517438318590189256710) (lf 8523800679) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12282405043) (lf 1187845) (lf 12282405043) (lf 12282405043)) (lf 99135164195684672269221896) (lf 14967070935)) (node (node (lf 1286173) (lf 3318163) (lf 1286173) (lf 1286173)) (node (lf 66524279136309) (lf 16107233392) (lf 66524279136309) (lf 66524279136309)) (lf 6375989319) (lf 125909316706469))) (node (node (node (lf 1122439) (lf 1071986469458690218) (lf 1122439) (lf 1122439)) (node (lf 125906229436579) (lf 3522871) (lf 125906229436579) (lf 125906229436579)) (node (lf 11732696719070564040734) (lf 139650057355316) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 103367511432038939215151126)) (node (node (lf 82814444134824463330082835) (lf 9372022478413690945710) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 15906218155) (lf 3539301) (lf 15906218155) (lf 15906218155)) (node (lf 125907571876035) (lf 15705358438) (lf 125907571876035) (lf 125907571876035)) (lf 122610245066955)) (node (node (lf 1253401) (lf 16711876792) (lf 1253401) (lf 1253401)) (node (lf 31339638464533) (lf 14228168788) (lf 31339638464533) (lf 31339638464533)) (lf 8560226109437932765320) (lf 9371950412022486253726)) (node (node (lf 12684894365) (lf 3293453) (lf 12684894365) (lf 12684894365)) (node (lf 16711622837) (lf 12483436602) (lf 16711622837) (lf 16711622837)) (lf 62127843434569) (lf 108203214755541699262988326))) (node (node (node (lf 630789) (lf 132507057873069) (lf 630789) (lf 630789)) (node (lf 100617059360931) (lf 3342661) (lf 100617059360931) (lf 100617059360931)) (node (lf 140200551833759) (lf 119859250413626) (lf 140200551833759) (lf 140200551833759)) (lf 999917328870719638)) (node (node (lf 46732801122323) (lf 132507192074449) (lf 46732801122323) (lf 46732801122323)) (node (lf 4228243495) (lf 3408241) (lf 4228243495) (lf 4228243495)) (lf 47834058006599) (lf 68725718556749)) (node (node (lf 101715631349909) (lf 139104127525053) (lf 101715631349909) (lf 101715631349909)) (node (lf 828761849185206420) (lf 16912523388) (lf 828761849185206420) (lf 828761849185206420)) (lf 129207314768067) (lf 120960776274080)) (node (node (lf 10805829787) (lf 3227927) (lf 10805829787) (lf 10805829787)) (node (lf 103916399648923) (lf 16107315312) (lf 103916399648923) (lf 103916399648923)) (lf 5704933395) (lf 1071983720075411622))) (node (node (node (lf 385041) (lf 9298240007368015970476) (lf 385041) (lf 385041)) (node (lf 89464347826474012186542088) (lf 3178833) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 104465954111648) (lf 138551887888456) (lf 104465954111648) (lf 104465954111648)) (lf 14564384969)) (node (node (lf 117110136348821) (lf 974899) (lf 117110136348821) (lf 117110136348821)) (node (lf 11216124826914795126800) (lf 3219847) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 127008023044291) (lf 14832803997)) (node (node (lf 10404368998033204142098) (lf 140203706269886) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 93696104730988573316399126) (lf 12483354682) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 14832738507) (lf 8634112179769926238370)) (node (node (lf 1319071) (lf 3293473) (lf 1319071) (lf 1319071)) (node (lf 68723570860077) (lf 126454038577176) (lf 68723570860077) (lf 68723570860077)) (lf 1744981) (lf 66527500738601))))))
set_option maxRecDepth 524288 in
private def p2462268 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fcc3ff880916aa2d345a48b390eda13e46c787d7167a228444f86190bb602742eb8b451c131cd432f4e078cee19626ffc5ed1bfd38162af86d09c07148c59c4e018e0601ea6ffc6e90d9537f61a38a33935a28ca001c003165137ee44e89789bf3108c03d4df7960a28ac1a34df58c3237ce4d58a8e9be31e446f7c6191bdb2aec5708a8c9bd72a3c6f4cab31461379e5828a889bcb34945174de3934a2a2430c8de1967a17ac33b86590e521c7c5b0894b1689377e5868b0a9bbb34ec49b4ddb8e66197a6ecc4e10f75375e3b187909ba329bc6c6cae115ed000e00187e11ba204545988d8d1b9e2d626a5c96507e6258c381858d1a953756346893a9b1b1f8412588050fe61ffc5aa8b4d1b1a2d226e9cb1700460cac194802094132bbc5044dd180061f841258b4106822d646d28b311b9f0ee449e4dbf8fea36c459c4da584960d045ac87e1021609545a68d71167220044038b4916aa36363b687d9112a2d42502cdbd12790d063f98da51699000e6c6824b028a050c0ea810b005200941a08115166228145ac8003050628344d28a2b1b7e2cd41938dc987720e4a6dfcd7b1b8a2cb26c5c30f068d000e598824b00b62c740008b1505a6000c6c58089138a264c4f78d9982fa253c0bf400384962cc46df82d31af62cb402d8029004e000c0008b151b3223fc492834704ba28a450389af1326290c4f7817d1b6e0f426ccc24b166236fc1698d7b165a016c58e8001162a362c04489c5132627bc0be830f1b6e36641e88d93935e290a6c5c591163e2c5c1dc83950896112404e4a05868205140a18029004a246c6c582d3068204540a2814303aa2c7458a8d9303aa281448d8dc91b9b26bc6e5caf1126d37260ea805b163a00045498d9b02fe35d66c089ec940b0b4c0018b1504ba35d4502434183aa000458a83411b8f04846ba89da9b8b0c3c6e1c029004e0d1a6e0c3b9127d36fe21683b9072936de17d81f507ee0ee42404da39672368627c8d8e9b170a0c6b9cdb714210dd62918dbb14250d065a08d8d049605140a181d502162c740158025000a2c541b7837506e209541288b4d1b46362c5ac8d7116720d0448089031ae626945358da09ae700ac014802714562a2455b83470c321e445968b3d169219ec4068a65877e25021a0c2fb03ea016c58e802b0052009c012800500022c541a08089138a271c4c9899713de29940be84ed0a4629a453589af134a290c5158dbf07a10d0617d81f50052009c6b98a6914d626bc4d28a43145637041e88341166a2cb420583bf0901370617d81f50052009c6dfc3f7090236f61df8347165936e6406893a9b17042c0ea8143028a092c128837504aa2d345a08d8b167236e458e8b151b2536ee4d58a709b730dd40a281431ae629bc6dbc9a91b6b2bdc49b4d9790c2258a6c5c02b0052009c6cb84f915e6363c4d28b3d15122adc30c89070f22362a6d9c691127536c6342893a9b5f246449b4dad89ce18f42d187ba9b572d3412581450286042c08a83751682368c3f08da51b4e2d626d4c3bf1279369e340893a9b4b1f843ff880916922ce43b684f90fb5368e5a08b4d163a00ac0148025000a2c541418a11142626a44d58af714e2365c59c8da19ae6148c04484ed138e367e5778a649b2f35c46cb4d9d9672138c2914d9b924a178438684e70c793666014802714522bc41a08b2d1af6365e49b8b589b2b0ec46be4d8d83aa36326c9c0891aea270a6c8c5db0c31363e2f586790cb5363616c805d00060a1c50b8d75931e35d26c5cb490eda362640787da9b0f227447a4d858cfe1ca43ae4d838052009c1a089371a7334e45154d81931e27dc0fb4d73805600946b94d7f8bb62cf26bec421090135ee18f83b5072535e6408893a9aef10844b14d7593ee016c58e81f69ae7148c2ca85269ae313e440a86850fb6243c32d4d6f861e0ff41a14d6d861a0e6c12a83470f7e28a46b5cb0d158135a62c4807a9acf12cc3c84d658ec61e3a6b1c69b127d358607b862e9abf13343138361083e357620e807a9a8315fc6a04d5b8bd619ec32c4d598f5a1eac2c5886f00f5355e3d687ab0b16133a6a6c5b71a99355645985b70139354e14d88449aa30bdc44f809c9a9f22544224d4d85ee02726a5c2bf00f5352614a83f49a8f16043674d459582350e5868a0a9a8316044b04d3f8ee6245269ec8a312f134ee55b8d39960a2bca69bc11b023233aa69ac3770f7a34ce51d8d3195c22b1a697c2290f5d34b606a83469a570fbc0f886ca9a53064c3654d278da62592692c9a91575348e08a83789a4309541bb4d1f8c7e185c68acd15152534761f189149a371ce439b809c9a33269451583449a2f1dd448a4d15935e2a1a689c7e1127533f6006823719f9344637b807a9a1f106c4334d0d865a0cbc0104d0b907e2114165858100f5342643389629a0f22bc456809c9a0b27144dcc067132626e24c6c98d0019340e3bd855f108534060738cff801a33f6033898d15fa26da67dcafd131933e65788cf7961a28d267aca7515fa29fa433c86910ce01ea679c55d0e6e1b1a678c32108160fba677c4f90cad33b62ac84a299d7095c12c8ce9801a02244c88aff1389339e4e2808899cb269c5834ce38932125441e4ce18bea17dc0104cdf8256196a66eccdd1972330c3f18cd099bb337465987eb196d33763f287f71981) (ReplayFast.packedGroup 6 0xa40138dbd127d341e6838b61028638745ac4d079c5e2d643398675167a2ce46c784f91a0d38be330824b1b322cf43388e2f167136660158029004e356c385893f12760efc3f08d99165a2ca45aa8255169a20345a48347145228bc4d789a916162aec4ba88c30f290dae085802b0052009c01288fd11fe249c1b5891d12462d345ac8b611ca2054c4f289a514562a241a38619165a2cf472ec3bf1c5939463308e131ca1352e001816f1cba352c1cc83a51c462d6272fca6b156f2c1455b4d4b8056009c012815313c627944d789a5146a2a241bb890b061a0c5430c8b2d166a2cf42058e5f16b2352c70b8b609a970094013815313c626bc51a8377062a2cd418589831a962d7272fc67b1cb139760858661029239645ac86730cea2cf459c8e5d02862d8272ec5eb0cc239645ac8b1f0046260c4c38b5d16aa386c37e85d3165a1d7c3158421040a131c4b48e5b90e601ea72cc029004a24fc49d83bf0fc22cb4594830d04fe0ddc72bccf71415395657c8e53956627a2728cb3d0ce22ce43948e4c9c9f207449d4e4d89f21972724c4c70c5538767218b390ce23872721c24b1c5f35c46834e0f95fa27b26ccc8111a0f2d3412a8b28828719cc70e40059aea2d82001c1d502de042c0a181450006341c08a8b31000a346e68d844d0882360e5b0894d1669346e58f8b171b062d744a38949128a2d1459a8b61064e0fd44be839705da346a6c1cb1f162e2c4c59a894d129e2d845a88b4512f625f44578d1a96270c9c20883ee94a3016c0008d9893ff00a4012899f9c8224f24c5c8490fc635923dac3b9127a2c7c0118421063e35ec1ad8481042e0b0418488170489001659881f500b62c7400081f713ee27e44ff898f1326267c4e189ed14a229845538b1302fa05fc2f08005089a2d8438787b516b2262c5ae80291c92390c6b78b2c931700a4013843f165a0c3c72647b5889a2d8471781f5089a2d84490842d0052009c3da843f963e2c5c224844b013a008c210831f076212041ad83930582085c122830904d221ac2e6880b1aa223b2002cb310052009c0028b59077238e423d8b2d07ee39241a54005800a2d74707808793062d82002c91b0bc22cc402f805b163a00a40138b1512a23944596830f1c9e0d1c1e48a291462360c4d789ab15262a7c5478e450dce001438784350d5218f42cd8088800b254448d8005162a2d8421f898b12fa021c3f588030e1613ac31e4e5188420ec423d4e4f8bc2383c5b0870f123600a40138e150f6b2cb41878347145228ac4d789a515262b8c5858af30c7a24344ba893709b21d843da88850fc21f5c5a64e4d9c920d1a725c327072139260148025145628c44d289ab141a2a3c7228b3d0d1a24ec720c7e11c81391e69887be9c8b00ac0138e3a9a972c7c0118d4a9c8700ac0148027004a0ed449f893d0d1a1f8459e85d90c322a244d28a0d1c8309fc5944e3f914617344794e3d899a01ea71dc5d90c3138e618f83b5072138de517827f1c6b26a45084e31921a28a45868ae29c1f2c7c58b897d12f61cb4397809d1166383c5a64e278e62387e2ae86d09c0725144a58b5d168a17cc376871f0d9535d6394897c9a2721dc03d4d079a2610b45a0814502860754085805b005600a4013802500022c547188d07166204841dc8e1513ba0e4459689930616244c6e9834713de28ac518817f134a26ac5358a8f1b222cf433d89410cb61f8426c84f11c05341e2168003028a050c0ea816f0216016c58e800106da35d40fa8029004e00946838b451652387c5968347145628c44d289ab141a2a3c13f8d911c4d387e70f83bf127e283433d89a5167a2a246c84d7596c210cc6ba4e319a262d0400181450286075402d8b1d00022c547188b4d1c6a36060908d8113b538d65ac842d03ea05bc0858b1f162e24745948d730fc220143ff880916aa2d2459c876d09f21f5c450889f013a1cac0f94e33913a25ea718cb59000605140a18e0e9c5f260c5ae4e0d923238326e3c70512c1341e58f8b170be61ccc36586d10cbe07cc4c0849b0afe16bc68385629b7f2c145814d139682371c5ac8003028a050c0ea810b00b6000458a8dbf166204844ee899313de05f46898b289c5b19ec49f4d138052009c01286811c562cb41878347145626945068d1304fd38ae1da893e9c531a04394875d0cb219742fa85a9127614b42824d918056009c6c84e238d0224fa6dfc1f5163e36fc491892716c2388c5a64e278fc22cf4712c67b1275388e34087290eba19743ac85a909f2161449d88110ba938767098b3c9b7f386c5968b291b7e2d3470e83771212242c1df8e230fc224f2711c02b0052009c012827f141a26945448ab70c321e4459e8b490cf6388640689409c3b00a40128a35135e282c70e4e1f8052009470ec27f0fc236a26dfcdbf005600a4013802504fe282c50689af134a28d45608a8906ee242448587bf0c32136459e867b0bd6196a6dfc7e11b7d386e0148027061a0d1c1bb8e1999ee28a270bc44719e1382e4d28ac29b8f2d040018145028607540858001162a382c6e34e15863e0ec41c84e138bd619dc708c7290cb1383e48c8b291c1b1fcc6b94e0b9652247402d8b1d0002382c4d78a3506ee0c546bacd7502f935ce01480251ae609fa6c6cd8d1421382e58f8b17005600a4013802514162a1c13f87e1100a)) (q (ReplayFast.packedGroup 6 0x196c49d8b3909b21f84594837504fd294670e8b2d1b822cc4186802b0052009c5288b3d068e28c44d58a8f1b2218645a285d70e661962528ce1d165a3704598830d14a226a45178dbc9a3738745968dc116620c344918e591b3236f459e8143946226ac54781429a0f2c7c58b87290cba24ec4be89791a9a1f2c0f18e2894a324ec3f085eb0cb613640158025142229bc2918b391b8239947218b30942b124c2824997861a0d1a0a2c3b51281050e01580271cc1021e4cb8661027e042c58f8023168205140438b590ce6050c59e8b610bd6380c4a6894512962cd45ae8b4516a21bcc0c9818b0c5e04044338149882e259a043c145120a2d040a48661021637046de8b311456021c4d28a0d1cd126b60c983f4828b2d040a289ad16b1283e436807a935b042c0a18b610cea2ce43398b3d0cc226b24f7c42112c90f3e1e78afa935b17ac58f8b170046363c32c85b50e5602744c3898316aa2d742e983050dfa1d7c3158205098e14ac03d887311ed0f3e13f836b935a28520a2cb410292198470e8b2d1b822cc4186814506e239a450689a5145636f20a2c6610216052470e8b2d028a0dac1868d071cb10f2e57a8a0e800b35143df4003821605bc0028003022a346c598400383aa001452889ef132627744818003021600ac013802500022c545a0812107960f3c5ac83a502a6378c4f243cf879607540028a5113de264c4ee8b15000204845a08003079e0e8459448f99bde359a1e7c905120600ac013802502a627944d28a2b1512186459e867b1b790f2e5a0800502de042c1e58b590286380c5b043cb800a042c0ea8a5113de264c5a089dd162a0004090814907962cb447c89050052009c1a38a2b134a28341b88e65079d23e647c8e1b010f021c7218b38879f198449d43cb821600145a08dd7169a052433081d514a227bc4c989dd162a0004090816f079610b41e78cf11669375e0438b390cc2394427c8b610cb6252c2f98b4487972ca448288f904aa0ddc51a89af1416399a043c6711bc1001600181d50216001408a8b31132e0f2c0438b589b1700ac0148dd693db132c3d440879a1a021a1b6c86d11ed021e0b78027004a054c4f289e7134a26a45158a11165235445968dc506da2cd41fb89ed1b16021a6a8c3b1063e2c7c58b8029004a38541c984490896092c04e827f04f21f843f9880505f62d345aa85cd1aa223d273dc8711cb539e62268e149cef174c47a4e6f99ca28b21e5c005022a2cc4001899702160f2c7378b61089a38e47204e7599ca2a2a737c10b0006001408a8b31132e0f2c1cc813f1cde3902739c7630f7539be0858023063e35ec71c8e2b089224f47378b4d101a20441318b55130a2d743da84210e9e0d6c4b48e7185920912737cb1700461ecc134801b042e0d6c1af841f0d1a040a736c4e31c971d8c3df4e41965a37de1d38b289b3b2c5c015802500461ecc134801b042e0d6c1af841f02061a446ce43cb804a009c0a989e7135228444cf8b2d06da27944d28a2b00520ee46e98b3507960d1a6e9c4411c95267e01480251af60ed4125899e9b170c9c22b83ee932f045459886610cda37045ac43c98f220d0655b8a0c800b000c0ea810b00b6000458a8b41000a0d9409089db13ba263c4c98a7f13de05f41a083c9132e34361d68b28940b16dc47a4997804e00940a989e513ce26944d48a2b14de37145968e15089a2d844c18987132e2d724efc73b138b22c44bc4997963e2c5c02f8b1d00560094011831f1c2a0ec421083930892112c1ad809d042e16443938ce10b82197c26c84f50a3e2ce21e6c4f90fad0f261a0800100b6075458a800506ca04844ee899313de05f44ef8997138e2d040858b1f162e2c7401480250cc20524339867502862cf459c8b610bd6363c27c86590b6a13c45a6872b1ba602741678089111a271421683cd07920e441cb83b104962cb459483430fe638da4e2cb1f162e19843398b3d0bd6196433a8b391b1e16d4395809d0e16050c5b089170052009c4ba8b0b135e28a42248e151267362c596436d8052009c012815306960da44f2434196b2016c0ea8001162a00141b2812113ba264c4f7817d1682000c1a0836d07d70e64711437385e602721b6c027004a054c4f289a51456371459683678d0238aa1a0cb59000a19846e040059682000c0ea816f0216009c0128b31068210b41b3837106e60db45028b5907d6054c4f289a5145600142168433166a00a4013834719e22cb21f5c42d02de016c58e8001162a19cc33a8143167a2ce45b0843908662cd40be89ef1326271404485910bd6198458f8b170052009c6c7865909b213e4278872b169a027444683eb165a0d1c51489af158224cc3e043eb962e008c686840b07d60a5401080f701a528160148027004a37dc0a989e513ce26944d48a2b142239045024df78052009c3308e1d165a39a46fb8a0c93db017402d800102fa27b44c78e6b94961022734c029004a39046d34e679276399601480251c8138761df893e9a9700a40138d8f127624fc26c84f90fc2206c1df8b4d16522d2459687631ad90da65828a2a8683000c0858027004a0dac6a5836906de341c0a989e513d226944d58a2b15f20d02502c029004e28121a0ce1d06822d62731c7f1126d0d06125893706822ca2730c6191b22175c5a28e2f8e3e196270ec6811b7b) (ReplayFast.packedGroup 6 0x1c2c3ad4eb58bb2039430b4eb3875a2eca758c7fd1d5f12cc3c64ead9bde1e324c7c63d0c321364252853e931b263c4c64eab89c618f2752cea517753a9e7538af89d531fdc5ef4ea79be6185a752c44d08fd3a8e05680ab12ba260c1fb83fd17d611f42238bbe9d4303941a24e9f89661e346f686149c4f17cc7134e87922a128474386b912c129d657e8a749d3b12542be84d49d3717b43654dc79d3237e44388dc69d3325944b187071cf53a5e3b18cc3112a332a1b6c5d106d93a5606581349bf310946fc4e938b0e160c3d44e918be617ac3844e8f914209843ec4e8d9d1a1c0443a89609d1b344c7444e8b840a1c0c3ac4e8992c2258c3818df89d0f35042b04e8592f225f42288d4c9a8b14046a24e838b1a01ec38188809d0316242674e7f8bea13fc73e87d70cbe228444f8133013939f600f84ff0fae1f6c45082669ce31a0464b4e698d2e1a046384e678b1213526ebcdd71cce30443fd8c749ccf201c3fc8c189ccb228447a4e61815602bc5e586810eb9396e64b87e31931360e6c18b73183e304404e87ed1162306a6c1ce5b100e1fd45cf8d831981396e5c18c7b013a1fbc4588c769cb322745eb4e5180d601b4057888111ed390e64088011979375e6eb8cb69c1b37dc43a88771c1939063f0803100662cec3fa8801169e2d2c717c76d0f59386e6fb887310e23836688807b1c0710944b24df792c2258c2118d109bc70e9c6f0c04902a5375e63d8801183d37166de8c771002306a6dec7e70fd230426dbc1e103da11f2688c6f91a2136ae2278da5914a25fa6d1c44d12f9367634c875c9b3310841ae4d9189ee1f5a6c1c8b10139360639387549ae707042c68e5a9aa323dc17588ec94df2b845374d4b8e4e13d432e4d45913e1f5a693c2630725346e6f38af29a1b26ac57c4b35858e01ea594c3c112792c566f3861c954f0e6449e4a718fc2206c40a800294ab26bc56087be949b225c4bc4a25961a2ad2508caf5152d27fe12a827e93fb345431e49e9961a2a4a4f3c3c11ac5267e1e0893e8b8b0f0421fc689127d021e6b58ab48007021c5a6400180062d646868000810f362c5a4405b93922b6452a400180020454598800316b2246c089808702162c7c58b805b16c2113421f893712fa25ec397872d013a22944598b550fd62d3221fc44d1c2a2cb40148027004a2bcc57b8af9134a26a44d58a2b142227a41a3834b02a60c2c1fb81f5072e092c594827905f611f202ec5c50b1d016e02e805b163a00a40138025130e260c5aa8b5d087e2cb44cf8b3d1c8a2a2454789a5135627945188153069637140fb840913f2268e57f8a4c933f267c5ae443f804e009470a843f03ea054c4f389a9165228446a8499f8dfa258442d8b50933721cc4c9c42712c5147e27187ba80032d044cd851f166200045b08905889a35d2000c10b010e000c5ac8b411336147c59883ab00b62c74013802500022c5448b8905134a27940a981cf1b0124160158029004e28ac5448dc5068e2cd4185890b088218641cb8b3d1652092c4cf8d728a3f000c5ac83ab010e00a40138025123a0c341a38a29145628c44d789a5135628d44f28a6b15e62a3c0a98937010e000c5ac891d0222042c28f8b611aea10b41bb8da51651147e0fa805f00b62c74015802713062d740fb89f913262a9c4d18b4d0a3e241459e451f805600942f586770dfa368432d875f0a3e2ce24cdc00316b234340018b5913362cc40858b2d168238542268b61010e009c012898314e22d740a981f5087d267e3f9880913fd266e043800316b20e945a08b1f162e266c5b089a3169a1ca44bc897d05ee22c4228809c9337021c0018b59165a04441d2891d168204fc58f8b1700ba016c58e8027004a008c5388153130e2d540fb89fd133628945948051133e2d3468d8d7304a20bfc6d54d1b8fc2202459c867f0ba613e42a14a718056009c4f289a51512261c4c18b5516ba10845388b3d1a4e1872538cb1f004617ac33b86fd0c5e25a407f8e7a8a3f13642de851e93ff368c5a649cd8642102c1ad49a39652267e12a8e0c920b18746c886e48f6b2ac40a1c08913462732001c0870216050c08a8b3100061ed45968df716621ed459689050052009c1a38d1b146226ac5478e451a891ed671c83b51ba611346c14003800639040858143022a2cc40018399127e008c71c8d7b063e24f4224899f16ba10843da835b0e9e085c4b487a31ce1267e0858143022a2cc40018399010e24fc09f868d167a38e42268b61127a1f84224831f1af6391454489a514d6267a499c3fd07a5000e0128027010e042c0a181151662000c1dc8dd3166a24cc0a98a71165a0ee46e98b35061e24f43f08029004e00941a38a29145626bc4d28a43141a27fc1258b29072a0a0c2168db707a529c60a181151662042c0438d1b077224f43f08025004e374c59a893302a607d409f80291c2a35ec18f844d0892092c5b087b516ba2ca413f8a13135629c44cfcd9d169a20444c28b54926700a401389e513ce26944d48a2b1422267c4994d458d1a2cf268dcdc11661341e488883e8287042c5a081430d02341c5b0894b168a29462f98e2e82872d041f5814286eb0e6449f414396821a045a08087021600a40138e1d1b822cb4598830d14a22d844918d1b06e20dd459e8143068d0dd66e08b31005600a401285eb1a96))) (q (q (ReplayFast.packedGroup 6 0x2ebc095816a9b2b02b40558d949e430d5403680690e3e1c2278fc98317c53c760358b230436090a78dca9b156628f278cc76f17b53c5e54a8b0515c93c4e1e18bae9a2b24942ec84e3096618f468a86149e231f8c5ef8f079e022f6a1aac74106a93ae618f8eb38eda24521c3c8f511ee22744358bd70fca2f4a1aacbc717963acc5f1866512360d5438586d3015a02ac03680691e0e2ebc7878f110e463a9438489371e262edc07283871dde04545478bbb13561134518847d07ee104475c83449e271f8405780ad0156108423e8977176623d47894f11811e022c5f5873f0dda3c32787c6650bb202b40558af115e626bc4d28a93151234347778bbb01ca2edc1d88e7909022fac2108f0d93062f9a752c0ad01560e641d28ea49e0f199448d85d9015e02ac054816b02ca0e6406a8bb31dde2a1c54489af134a2a4c579863d126e13643f088091e0d3ace49f835517962f1c38586d3015602a40348b2307320efc5db8eb3175e05941dd80d5020e2eec5d9801d12520c3449d8bc7179602bc054808f16d601b45918f0517a6135411a8347146226ac5478eef0cc62f0c40a850b0a793c162ec881b101a2f0c5eb866309c627f64fe8eee9d670efc5db85d90cce03947778a87135e2a4c6868ef09a3f08d41a54d0d92523c3a3e2c7bf094a136429e435582162f1c5e585d90e161b4c05780ab015234345db835517c6246c332863f070e2a4c06a80e5135e2ebc5438af102da18541cc84a51e090d565e386d30e1634345db810b06aa2f2c2ec808b16d6347c5d7813b026e199c072832b1dde2a1c4d78a930c7e24844928beb17ae24ec48a893f0f8a0e244bd4d1f815602a40348b231a3e048c1dd810702d9347e05580a901162dac09e80c1078605b2686c0ab0152022c5b58d0d1a3e2f8c715813b078205b268fc10b1796176405780ab0152022c5b5891b0cca18fc54989af150e2bc430a84a51a3e04ec786816c9a3f12945e586651236347c0918baf1d662f0c5d983ad1e113ace5e5891b015e02a42a287e11d6624da786c3991e0b24dc5d987e1101215145e14d1f815602a40458b6b026e04f41d9816c9a1b042c5e5808b16d60354060813d1c562f8c33283878bb2246c68f4355978e2f2c2ec870b0da602bc05580a9011e022c5b5806d00d22c8c35987090e7e3c143a08f1106aa0e1c08580cd027a3434010849d092e14f45e186631e1a267c1d98be302da246c06a8d1e9e1b2f1c33185d9015602a4786816d07320eec5d98be31012246c78ac9370c7e3c0e4f48af0870f2f1c05580a9070e19943338be3175e05944cf8f0c870f2f1c7818399015e02ac0548b6b16460e1c5d7816501aa031c7868eef0042267c78a8a89093a125c5f18bb3134a14f45798bc31e13202449b4387978e244c7818963015a02ac7848eef01aa03945db836108fa3c541cc896312261c2c046806b085a25dc1c38a93153626bc4d58af1147a3c5c5dd811506f23c6418a829f07e62efa78cc06b164621841224f17873201ac5918e2b17c62ecc1228937100a21ac5ef4f099e063c2405680ab08f93c2654389af15261c2c4bb8387123624a47788be2870f243c5e385d9015e02a40368b230c7e18f408a84d917760e1c3ef8bd709c62f0c29e85430f42125c26a4f03815a02ac24043558d663c4403680690e821c24045808f0e7e3c14489890f178e2f2c38586d3015a02ac4af8f0306aa2ebc686847f12f6023c74383f7011a01ac7848bb7082e0a744218bda9e2b246c4948be3076a2eea789c80517bd3c2633380e51dde37ac7844f11811601a406881969e1f045431f4f09811a2dac0358399068a0c341878bbb177e0e5c1fa829f114e09a2783c543178534360458b6b019a04da1aac90f178e2f2c2ec80af015602a40458b6b00d62c8c1aa8f0d02ca05b408580cd027a0e6401083bb093a125c1218be30a7a1ebc48d866517862f4c31f87fd1536343449b4355979602ac054808b16d6267c5f1891b0cca0d540b2816d019a0ecc09e43558bb202ac05480d506a93c0e5e38bcb0bb21c2c05580a91e0e2ebc7818be31236199478780d51e1a0d567778355150e05ac4d7810b1e113c3e05580a901162dac0b2816d0712033409e4f0d80d22c8c06381069e0f3c1c7818be29e172a1c4948115135e3c26549863e9e0f199c1fb891b089a10845dd8bb7074a045418680e50c7e3bde77b83449e0b007c00d86b30e5217f2781c463127d3c0605780ad112e216c4794eff8da61d6a77ec7230eb53bee2ec86149df322143dd4ef793d228a24d3c5fb0329263e2ec80af01522c2c58889af134e2a1c54b898e9deb1bcc3634ef3910a25e2778c3b917753bbe2ec86169ddb34ec3c74eeb84c61f7a774c2630fb53b9e6f6861c9dcb1bb44b24ee38e7e1d6a770c5630da11dfe3bf89149ceb39d44ae4edf822a0c541bc4ce592ba339455c4edd876a0c7c1ad4edb8ffe2eca76cc4e30f7d3b5e1d884809dab12c43c64ed38bc62632768c2550f7d3b3e2ee85df19fd3b360348b2306b60d8c19281029d97204449e4ec982a23b1e51a8b0d13c53b165b38b1f013e03640718cfe9d871904288814e940f0034503899195fe2642682cd0501113b0608a837a9d7f0c341bc4ebd815a02ac1cf8ea49d7703841a24e3b81ca38ea75cc30f177d361e05780ad1b0d26de4db80669d6f) (ReplayFast.packedGroup 6 0x263c57a80e5152e2edc6868d9517753b6e5e3891b0cc21b4c5e18edb15e62bc45828b0d15122a4c30a863d094a12cc2718bd317ae1db44358f6f90161ea27b6cf6317d602b405583991e1a12042108bb707522eca7b4c3a507562eec6ca8bb69ec702bc056806900da3da47b187e11eda2f9c38489890d162f7c5e18e5991ea1fc472c4f6d870e2f7c7b5c80517653da61cc8ebd176e3c947b3c06900da1c243478ea5175d3d8e48d8bcf0bc21984002806900da24dc5788b0d152618f47b18be70e122624345868f17be2f0c5d784e31a1a2f5c5dd889d1ecb11344bf4f638bc2198448d893715e22c34549863f021618f400286d30dfa2f1c7b18bc30d323c3c5d74f6389c62f5c7b0cf4312f13d7e44a8bda870f02bc05687e1070d3d6e4d589789e9f22144794f459d0e0de27a1c8a717b537366e68a349b0f1f843f8880317ae361c5ef4f1f8bd633ba770c01d03263b82751c9130abe340c1f486d09487178468649af815a02ac22689a5877211fa1aac0af015a3d0a109c45712f500167a28be71e3e00145e583550e161b4c05680ab00d601a41098be3123626245ef86e90e822f3c2f0894714863a8c4d78a93153e1aac0b789a517760edc2268baf08fa19b431f810b1e9e0ec42154f4f811a01ac193897b07ea225c1cb821f053d26964a385e1123626947ad4ea3815e02b45788b011e9e2edc7518f5d908e26ac4794f4f8732246c1de8baf176619b449b88091e9e2f0a7adca9f15c61aac486816f061a0c545db8dcb9c2e2efa4d2c399123602bc05689ab11ea26943f08f5915262f0c4d786691b9526961cc891b015e02b447a88f30fc2211c7ac8bc30cd224dc6868af3175e26941de8b031d462eda7acc81310322f5c3b18bd29487251c38580af015a02ac23f8481085a25dc223844d07ee23cc5df8bbb108e0c544ae8b01135e290c54f8ae307a21aa448682850a8e1d844228bda84270d541098f4b8d1a24fa109cf4517ce0d5434682129e8723d44d5c89717b5084e0028bcb042624a4778421386aa24ec0028bcb0e161b4c3748bcf1de2251c2f087e1073238741e18bb3176e2ebc18681151e862f7c1098bc3102a206c5eb8bd304aa21241bd89a91449084e08a830d0bc22d9c58f809f0cd6012431f8a93152a2a6c4d789a51356278c5508ae5147a053c0a886a9121a0dec1bc80d701c20744247821303ee33ee0068cfb13ed3d0e18687e11022207440b8bd717862f4c3b18255009208d46a1c90d04fe350c5714f1f800a0d54047808b0dd21cfa002c3550bd61ca45f58f4517ce3d2c78f8bbb130626145f18bdf0d1a24ec408881d1c3a24fc3f0881717662f5c5e18bb707320f0c5e982550ec608d45d78f430092196c13f84d900093d5e442884711e53d5651983429ea722f441e4f5186420fba7a7c0af01521f843ff854509962f4a7a4c0fd02d93c7e3948beb1e8a2f9c78f8f4906a93d362208bbe9e971ca45f58355122e248c5f18bbb1e9319ec6e04f4786d60a0a7a2c6fd06a93d0e0458b6b00da2c8c09a801d018213443184f41864e0fb279fc3f7108e258a79ec42d12f53be626c8ef89e73035479c4f3b81ee0d8279cc4a50c61289611a8d649353289451a435586aa1ca44d44f37906e0fd2798c0af015a23d2797c0af015a204447a4f2d901a22f2791c8470f193c8630a8d6b150d3b9e0728346945709543de49a997d63c841aa8bc70e161b4c3a0871f179e176c4a58f2317c624fc49d8a2b17ae38745db8ee717662f5c5e98763123e1f8411a8f2d17be20745e184b31ace2ad455d89af13522b8c546890d0c360c340728bbb07762eba796cbd717a61d8c48f87e1110e0ee45dd830d1e53095448687bd1c17382c5724ee78fc2206c40b8bc317662f7c7788887123e252c2ed825507862ebc07286710c2e2a1c4d78a9f15822c2c35487bd0a8e3cba743cb1114732bd451c4ce196222b1657a8ac4945724ec3f0893f011e2dac5918815101a2f0c5d98bd31dce211c5ed877514560c2c48a8e8719c2210c14d8bbf061e0c545db8e2b177528ae49f893b0fc220545e1881117be2ecc4068bd31dce211c4b183f7073228ac7898e1d176d3c4e11a83431bca359a515c84712761f8449f83990f0a258c1fb8e1d176e0d0c51589a5141a234414180491e253b9e25983bf07862edc5d7823501ca19c477387949e472fac1aa871f179e252c5e385db0e823c8438586d3122e3ca45db8f2317760c347968af1135e2a7c5718b0b0d5224342a387611e5e2f5c5ed8f211e623cd642d8f33930e2f7a798c83d130e22545ef4f2f8ec21d8c5e98bdb10c2258c41e8411110a2efc21989749e5b2f1c7908beb06aa1c7c5e785db12963ca45db870b0e823c8c5dd839f061a245c76d866f17863cb44c38bdf1e5e204c40c8bd717662f4c3b18235121a2b8c4d78a29156a0d1c30887909e5f02bc05680a9011e02342a188f711ea13e442d88be9e5b02bc05487e10a8613e45eb87f317653b6e48b80af015a24dc3f0898717be23dc4358edb17a53c8e48b86d3015e02b40558f231e5a2ebc33980e51d4e185c3f08a87135e2c2c4c38bdf11ee23d44af888508fa10b44ba4f2d815602a4795c12b076e05aa753c67301ca3a9c49b4f23815602a41cc83ab1e453ca67908beb130e2f7c21089631e4f216c5ed4f25815a02ac1cc8d7c9e47)) (q (ReplayFast.packedGroup 6 0x11ea7fdc0d50689297657f8a5c9ff310444b14ff78442087c1f64ff592221dbc3b9829f07d93fce08a8bf69fe30aec1f64fef924e095c3b587bc9fdb173c3ab4feb94a219642fb819680b72224445808900b610f27f4c29b07d93f9e2c3853c9fcb12fc3d44fe38e6626027f0c5f312293f7e0ff819103e53f667ec87ba9fbb26146484fdb8bc232127ecc9070c813f5e26487a8941f0fd41f681b91a1521ee4378a0e90f321e403c887a94c32bf45304fd58ec6247c44387bc9fa70c5421983d29fa33f44491892919453f46623892118ad3f3e620892918b93f3648d891d188d3f2e663892119313f2613183969f8f01dc03a887c9f8b17b437989651d363f0e36382cb0372350403d4fc18eda13dc3ed4ee98ef23ba27dfc1150cd619027dec2f1053d3eee383870500f538063808e009f730d7c1ad81c302053ede22581270721355e6ab8fb580661eb274fc7631d3d3ece18589149f632c142ed8ae595ca24327d7c85b183934d612a8d349cbf397c2914fad902e369a1b9c04306e53eae4528fa988b225ea7d3c73b1a793e9601780330c613e8e3428e4e9c533c1c7cf88a3114a225c44e8b9b013a1cf44be81e303da38a27d0c8170f613e7e39489789f3b0c3c1868c409f3717ac33d862e9f3308d47c78a249f2f07b432f4f958d961b3425085629f271d8c65f4f9183721b3a1a0c34104fd382e27187e7121a382c3dd49c395fa270a7c7cde506853e3624a8562810f1eec043878c9f1700bc0e18e7a9e2f243478b863c9f1300bc01986329f0f13647bf4f85811204744e48ad913c13e0e18783429f0318546f687909eff042c3204f6788ae0e5a7afc9251ecd2c0e7b0863c951301a437680690dd22a22563c3fd160e2572560c30d1a452a4e3f1878c95132f9c7308a9317ae249400280af01561b4c5e385d90eba198434d8697175e2f0c2718f5f17a63dfc5ef87ed158e2b043dd89010ed21dac5448b05152a19044c28f8117d52a2605680ab15122c0c30a8617095e03947628bb7109e0efc24083f712b93e0608a8ae1935e2eea560c885110e2b02563c5d917ae24940468b6b15862b1c5828ae115122a6430b864101aa03940858115176e2eec6bd831f076a0d7c11f82689eff2f5c2ec84e31ebe2f4c05780ad102e23dc7b8c85917b53d7e25987e70c2a2a245828a6b0a4601245d94f5b8d722452549c005015e02ac5498bc30d2e1d72549ce61000a2f6c0348f7717d61bb45f38a930c6e02340358b6b011e14347ad8895130a2f7a545caf515153d6e3ba87d70a06007c2fc855f108a1b4414e83e912292a4e002881117be3dac5f3898515253c36193891495732bd455c4e619e1a2f8c0028e6094db2bd45364f0d9eb62fac7b58f0c9e3f19e478f4a3f94b228fa798cf5f1e613d6e7b88bdf000a3d6a7bec83b07e93dee3ba8bda9ef3033c0ca4f77914e25e27bac31f12293dce3b188491d5d3dc67b5898917cd3db6259861c9ed71bb40344f678c7a1eec7b0cd3115313d0e19889149de33bc423f406980d20014799c0af01561d72788c76f12293c1640687d89d9b1e6c48a4de989b218f26c3cd1b0c292aee1928914931f17ac32b4069979e0014034806d131e2f2c730867717c61c243698677178e19fc5e18683175e00142ed8f6915762f4c7668f250cfe2f0c6c38683175e3da433b8bc70cc2258c1fb8d77176e0394753861711fe2a3e5478de906893b362ed8beb1e66245c7b480af015a21ac47b89630fc23a9c585c421176d2b064bc8bea957719843fe84b30c2a2a245828af31b5e24dc5eb891715273d845f5498f8cc22f3c002806b00d22c8c03686d30bc2263c5f1868d0d361a5c5e38709175e2f0c7828bd3096618545438a8d161a2b845498a9f15822c2c55d8f1117d6252c490870f0c7a34343548d1509b22eec2a38bd71e863cbc5ef87f917b61dd43eb87df1272098c5d98245107a211c4af8795046a3b345db4f438cc234345dd8921015a02ac4428975085a2692788c979110a3d0c5eb892509c63c447394f2590c22f6a782c98f17c601b4034868d0e121a6c5d78bc7179e178433086d31e4a2fac3878f051ec735f45db4f05924203947778f05150e2c345498d0d1b9e2eea792c98f17c61a6c5d7806d00d21a343848bc70cc20014369897d085a26bc5dd8d7d176e0e747924d7d815a02ac1df8d7c8bfb006c00f85fc9e4b045449480e5061a3bbc1bc8edb99ee2a1a51ac30f0689263e5e7800500d201b4369898f0e1e2fac76d8a350e113c3e40c88f686e30dc43e04a35946a25e276fc3870fd62f7a6cac3791a6e0dda51acbc70bc2198451a86991b2a3af61cc8ebd1e4a2eda6cacbc31b0e246c495893715e62c145448615094a12cc5e989ab1e8636524e3c9c701113656046808f117221843b788270f5128d65e385e1175e19847838bdf1ed63da448d80ad01563a9c49b8bb715e21084586847d146a365276dcbcf131e1c3c5f58661000a02bc056868b0d1e1bf45e18baf17ce3d9c4c48bdf1db639663f08e589db7246c49b8af1161a28d46ca89ab12fd3656216844d088e2eec76f8bbe952f138c320498f979e17847b18beb12963db448d86370cc2022c5b586d3130e260c5ef8be70dfa2f1c76d8699175e263c3f089371d4e3c3c5db8d950275263e05780ad015623dc798895f110a11f421689751622) (q (ReplayFast.packedGroup 6 0x107c1ae5099822a190a84bd097181a0eb45f85097874a0e8c5f65095875a01241415093997a42463ff8c24a11f21ec03d84cd0f5d423617882f5044d422e13087dea1130a6c812883ea10f409441e5085813616c4841c84516e60a72840c8130fad41fe4a48c64a0fb0114020865aa0f707bc09d50798b6a142a83bc947195141d604c85b5026a196a839c1eb0329415e82b8cc89f6b00c47da4ed1997a30946638c570ec6249c7685071806200bc1af506f8efa0c8c48a506d92922514636506b8bde1dec48a506983de04da833cf1b06f54196263853ca0c712f429e506183de04f282fc7770fad41763fd88051971416e1918915043a0d6a82cc35d06c60c8c12240538152014a82bc8491969415600780110661414e6258b8f184d41465fd81151891413e31881c50c553e6619285f1122939fe09883909cfb251c4a48c5e9a2b0c241628bab857220fa5d3c49509822e5a5c5c01b064a2e2a5d1c07703292e7e018802f06c52e6e02280430fbd18ee54d87bf0c760dea5cbc83d16e6220a5c9c7af16df08645b74b8f846a35ba5c5c0f7170f0d7c1ae82c704892e0e2f6855f0aae1ad4268862a96ff20544a04b7b8abe128a5bbc81b12812dce41e82bf10892dbe15d824296d7338c3b784cd0ac220f25b4c2331ac92d7e3f48f9896371ddc73f4b178eee39f2589c6631a2900865ab8020960b2d0c5824aff967e2bfa57ecb3315f92bd65af8af495df2d6c5774aed96c62bb2575cb5315d52ba659d8ae895cf2cbc5734ae5964e2b92571cb4f15c52b665a58ad895672cac5594aaf966e2aba552cb4715492c362208b12813b2c8c04e4aa196462a8254fcb21153d00fe016803e806b2c6401a4a578046295a029c02d00a501460168050809b0284026404b8142012a027c0a1009d013601b804c809700dc025404f806e013a04ecb1b0139006600c809c802f005c04e4015802a0272010cb9f00412c165c5802095ff2e1c0104afd96f6008257acba700412bbe5d1802095db2eac0104aeb97360082574cb8300412b9e5bb802095cb2dbc0104ae3972e008256ccb9300412ace5b98020955f2dfc0104aa5971e0082550cb6b00412a7e5b480208127024c010409181220082022c0450041010e0218020807f00fc0104035806a008252bcb170041025604a802080830104010406794ae019a006ca57001902265578088933b2abc4ce49bd95b226f24d0cad91341266656c8998932b2bbc4ca49d795de275a4dacaef136929de57f8a7694332bfc50c4a1795fa285a4edcafd13b5274657a89d095372c1457240bf960a02fa53ecb05154129165828a44939f2c344e745a5961a169252ccb0d153d272652c89c89493296452449eb94b227aa248cab30921270655989c094b72acc55249f595662a6a486caed1219274e575890c93a32b9c48649cf95c624324e5cae91219169653e85a48923296c24841b393ea06ca05fc9cf017d27264e980be9383274405f4089939602224dec9c90111019e4e08066937726ec03349a1937a019a006c9a1001926764ce800c933326640064995932a00326a9c77d1aa536564938d949adb249c6b64d5f8066357a02dc88700b53f664928fd89e27200478940878ec6021a74fc7e71d3d39fe00c8e7e9cfb006473e4dad924a36b269bc0391a6d33ae01d8cea9ae702ac6b94f738fda3dca753c3ab1d4d3b862fd8ee09d0b0114742502d8ede40b27dfc9291f7d39460568e509fab1f8c7ea4fc1901e3f027e4c3291f913ede1db8fb6944b1fa45124e8f8ef23a3a6aac0451aa9047e01c811e85ff029417f4d4f8eea353a0fbc0a303ed03ae01380ea847300a411c41218072048208ec0390239096e01d825a84bb00ec12e44e9807a13a2276c03d09d913ae01e84ea897300ac25c44b7805612da026c0250099012e012804a8b83029c2e0404f804a013a074c02701d141361df89cc942b011450a4e8180663a02733c0331ccd3a560208e948a1701142854503808a140a283c0450a0d142602285088a0b011428244d38066134a029c03f00a5175605785d4820300bc0804105805e0412081c02f0205041e0178106861302b41844051807e01426a6c0451a9904d60208134826f010409b413b808204ea09cc041027109b6021826c84cf010c133413d808204f2267c033099d04260178108849300c4124426b808609aa137c04304dd09a6021826889ab00cc26a44d18066134226bc03309ad09160188244848f00c412342438062090a7c6c57d1f193a760198e9ca09719b468650498aba1b1a823c55d108541162088ee4a08714043ef5041840e1d7a81fc75b0eaa081c34f503d8aba20f281dc5b90b5623d281cc8ef0b5a23da81bc2c5090140d62ae8775115220f2819c55d0b7540c627c867f0a7528b657a8a2ca05f06d423d502d90c620f42be87a8a05707ac1f750298bc2320a813c5d10eb535ce4b18d7312c9409642e885f00f5408e14983ec9387270c04450218aa220f280fc2bf053d4076391897ca0371cb44bf50198e1625fa80bc2e305c20dda80ac0e1080a0d12809c1af0689404610c83ec937f019c55789bea01f1c3c806c5e10c79402e483878ca0131d4c47b500791de161c47a500583ca11fa801c30d125204541ce837b1e36190a800c20508f93ffe3b18c86932326440064d079a0e0fb27fec40f0402) (ReplayFast.packedGroup 6 0x4422922c17b02ea03aa884c3b72211490e30c92419be6274a91fc2070eb148f637e86350ebe1d642d58583127614cc2ea523b8bb2304a91ccf9b0c621bec91bc52b0926134291ac5ed0dd218ba0d5c1ab03ed1ed63da8718a4670fdc7c15231893616bc281522f8e062592916c7590ebe16ac2ea522b9bd61862914c6811935489e4fc81f6a287481c4308a8912c144d634b9142a17742ec3819134a44b1cac3939128a44734944e55221806e00ec5c88e61846a09fa689c0ab015e39843ad487590ea344a8aad155046a2f4290fc207076e11ea90ed20719522d4c706521b895e1472903d2071e671dbc430803100661eba002c0051e6548660178033167e1bf431a4005815602bc002875ea42f1bf490ac5eb0c5d483610386831e5544d685d8d0908463802745c031006644d43d74b479d16003c5a386ed0be6483436581ff0329484e01e80390c8148464d8804ca41f0a0c13f82d305fd4836376871f0eb1482e35886a902f605d436a8cfea3070c3c1fd9182a41312d44258fc4a40f365c2128e8ca37b1db48de520583fe11f2901c6d50c2946d650e80b92369480633f86fd0bd6462a8ffc0e50c3133be33f8ceea3fb1eec483863ca3870ca48e142d785ae0b8414051fb84aa429a8fcc76b049e1ef28fbc49523eb15f426851ad901e46b24dac9b5137547ce8f0851ca3e3176c30a51ef89b647928f6c0d50c650b5616a8280a3d708541434b778d3a2dda6f4c5d91bd147a62be86cea3cf1eac3d7881b099d3a861d38ea0a3cb178c31e51e395a221528f0c9e914d1477e2ec863c96ff1a745bf51dd8d0a33ba8edc3a71d7643b44dc5073a0e61b3a8ecc691231547268e486c6a3af21643d451d596de210a8e9c5fb065624528e8c80b0eda21ac3d551cf865247363be8914a397012429151c983d61b3a8e3c2650fbd4716085814ea387097c1c751c1836e030c08051bf836e18ca809c30f202546f640783cca37721844b3501387f6404a8dcc22b068d3aee18783fb1d7546de69887c0a36b0a1c1eb51b3886e10d467351b190a62da2870c31521c146be5db80150032005c57351ad8eda27b28d5c4cb1c5d46a62a48a7b00ce2d9400651a783aa02e40bf41d183b207440a851a58ec61fa43c851a385b60a1a371c6e313422aa28d0c0171565467e00b8aeea33b082c1548286a33703541a451998166179431f519790a6213c6438c8d232b205c6e75193860e23da8c8cb85219a2db28c7c12b02d146365188e53029d462e265862aa31308ac67f51878bca02e431f5185898a18aa8c1c0e7069146062ef80df0c2d3f567ea917f9a62272a8bec7631e2545ee2d0863ca2f3214c4288cfea2ef1b4c1fb8964a2eb25944b188771a2145ce40983cca2e31d8c6b3516f8ece1d944c84121817204828b6c76f0f5545ae10f829ca2d344fc4338df6a2cf17646515165951e3bba8b1c9cf156a1e3a8b0c68921a1457e194832b15d945760959158a2b717cc8ab82630cbe1cc489451598d0e13e432d515784c6140489451558142029414151538966200430a89071acd454616b82e104f5453e2458a9aa29b18543b084a50f5d452e2eb89cea29312cc3ca51478d0a43228a2cf2517a5450e40d893aa2831dbc5a9513f8df2380a89ec0e522772d0c5939139878610fa89bcb4b226b21845a951338efa0a4441f51318bb218fa897c5d913a144b618783fb01ce0d12895c1e508f944a600c80150085449e0248280a23f1db442c911ea24b1dbc43287aea247012429351218eda447e40587aa95a708d43b18a25111e2b4a7e2c2350f293f0e4b289611f861b2a7c8c6f312ca258416585ed1f123f147c8886110ea01ec0dc81c30d9e18cc88ec5b11f193e46379896512c20b2c2f68f891f8a3e440e1807b1a821b3c06190729f230b2c2f686f31f1218bc31986910b16134403d84951f21446e3b491198ed633a288bc8950fad44561d490ed861e43b2889c3470c17241c3058790a22337941a3510f901a38ba886c5dd0bbe2632885c8011acd44260958166a20f03945f651058bd22652569c79119ce15dc4dc485790ae019c569510397aa2e546825101846a3ce287fc80918e93ce655b83690f223ce41a350fd8bd619f487dc12b0cb143e62f38a9aa1ef094c1278ce8a1eb16f447950f38cfa18aa878c7ad0f520b2412150ef82560e42876c3f904620d0a875c267003e085c6ab50e989c63d7a873c8170f5543962198d20a1c70f0c4a150e188660de286fc5b70a0543763b6880d0fad436e2f784c5094543663b687a8a1af10dc21a8d04a1ab2d6c5f18e891995434e34a90d1877624fa867c17b19fd433634a90c2a1972d8c5f58e89199d432640a893a9d1342ec383870510ce3a22275ca7d0d5613ac3544bcf979e006400a8017154912e625c800d14bd431e51f8376a18b0c3c54d50c3878624fa275c63d0c7e13ac0ea8a9b02fa0c444ca89f0a183324c4908c82a17f0eec49e50bd94f21522275c7630ece13aa85dc96112ca109443350b984960a0285bc32904d1299e54d8b0e89d700f42cd84eb001a299a85ac4b50c2942ce4ca8a78a1631d8c54d50af8c2e2a2c55150ad8bc218fa855d0ab07460ea461350ab98160e7c60650a9929a252c62f50a7862a0dda852c28d1081428e249865aa1431cec39e8018a13f16ac2da8542a13b0a6c507509b81fe))))) (q (q (q (ReplayFast.packedGroup 6 0x20545598b3b046a01248c6d18d068d4c165a1800f002600444698af503ba2b9c1fe8aaf064e2ccc49488491b2a2c8458c92a316554bf60098011001e4adc2598ae9102a2acc5af8ae2a5e70f0c6b152dd902e4bac5a541dd805e00b40ee8b270d360f0493d48d592261a347d241dd877e003c008801311a62bd41908b3712920c7c5998d9516860c2c49e893f0fc219843468697167e2cec2ec92f3150e282c0ee8b4b101a205c5718ab30042012412a92c711aa0a020eec5d90fc224a45908b1900260044011800f09664b745a788111566008442492970eca1d9c0ee87950466186477d80e301b21b7c67f52f3863e2ccc08a892906422cdc1858cf713d20de4686842d08661c2c4be8b6283bb176408a892916422c640118ab5157a33dc4f48df306f20b7c6868fbf0c32077406c8990a5bb24a43b184e3226f274c4fa8fbe9b2b003c00880131b2a2cbc18f8b331c3a1a6c57283a1165536561cc92f31ac62c9a469cb430616244c0098011001e234c7c4896112ca2cfc1fb8d95127e1a6c34b8ae516764b7457e831f15ce44dc979c3a7165544de95b84b3226d4b764b2836525c13bde2ec866701ca3bdc6864d958772234c970896491a72d0c0098011001e1b4c37e86ed167e2a942ec92dd260a2d2c4698ae90d2e24ec86487e1103a2b8c0108ab30ec64bcc6ca84ad25fa4c326cacd9525fb199c98752f3806600b400987431fab41e429e4d958ec624942ec80130022003c6ca8fd5064e0eec59b8ae5129e4c1a7eac763124a0c2c599825525e62d8c4a58fd4a5e72ccc1cc830b12fa4bcc216905525b60f045934d95924a0e641858b211632008c386870f16c625f4979842d07022cdc599894f257a3652469c6fd167e2d0c007801300221bb455292dd260a2d2c1cc85d90da60c2c33184b30c2a2a1c67b89e911a624ec34d874115ca4bf43878b6312fa10b41c08b33261724a469152fd8026004400792fd1a1a248457e8b63070225f2469cb430dfa2cfc331800f25ba4c145a586d3005e00b449c930b0e161d144698b27077641840b2530ba5ba1f843698b430dfa2cfc331800f002600443768aa5260a2d2c9858b4f15d63ddc5b1870f11a64c3e1e18b26a61b18545468d250f1a3e04423823512c60d34597530b8bb2198c2598615150e35ac492876309c62c4c3dd870f110a25e45b1530592224c1296ecb430dfa2cfc007801300221bb455286d3122201cc018893f0d361a5c3a08ae516764b74981d30316954b7649f8661127a234c3878b6325ba25f2469c5d9096618545468a6f1c6a349454389e90fc2004c008800f162634345a78afd10220c7c559802115ce012489183a7046a3f144698282a5fb19840098011001e3434755863d15fa2d3c26c92fca61308d455953078bb20c2c0098011001e2a6c4e98a951be6343475a8afd063e2cba982c01300e600c4981c781226e479a980c4b325ff08d47c052fd92220e0c49c87daa5f7095455952f9813a4bde4578b52a5eb225c5a952f392fa25e417b845b25cb02744568b52a5bb111c226905525ba4b92978c44712f94bbe3df811321ed4bb64248020a5d7004c008800f102220745718ab322fa2cea974c0e725cf12d42568cfea5cb0efc5cf52e38b621b3a96ed055069a4b72970c011001e10842088330a5bf244c33d8fa4a5bb41542108b9ea5b72c8c0098011001e24a408a8379147a27d468691310bc22bfc7c88aa4a5b329345a952d783c625f2755c9251d55485633b9214a5ab2194431807aa5a709543b4837b02322652968c0fd06b94b3e03b807511014b36492864125973d843df52c9903a1512963c4e30cd601247df91e10a494b1624e85a90a154b0e27284e719d14b06213842900f535a64b18961084e10a46b44b3592c625843d581c716694afe1bc92bd947e243295dcf910de625944b084190836162c03d51ff8bb2199c8ff52b990b223b295bc5d90cce03945478618a56b174c2a152b38926142a958c5d30ebd4abe56187bca55b06ec1f952ab8cce3ad2954c3791a33346451b52a787de0af41fa52a58c62324a951c30d0fc61d8c5128255156a35ac67b87bd06f60ddc0ec805aa03f3d441f982ef203d4a8655c8a2d253f1e3c94ec90906852e0e2f692350dd247043658b830d9d48f637e896112ca0b2c91e807b0b0e11c43af523d837e070c91e529b88ae0fb294cc4b30bb64a5e911878c99fb08bc67e51178eea445a94ac76706222a6a949c3b5071d4a46742865699d7249c67b89cf06f20ddc3b4810d022233aa947c3fd0dae4a361a28deb0c2d4a2e1de89cca51322c44c0528783ce04d2942c7770ef22baa0eec59f03ba339a16fc37905be0dea941c5e309b61902940c0d706260d1271ec62f0c62071c71e4d5da136357293fc7a30f4a163a841c911210549f600b8019008149ee103816ca4f3070c2155277838e10aa93ac8950fb149ce01780330c6936062e68d80a4e3196c937c5b5142949b633a866b193d49ae3468dc0a4d30d1c6f291a4a4cf13347b75265814e02842938bc0a4c71c3c64b52618ba21d7a92fcdf9005a00bc5998b2724bb081c1db816ca4b70c1c23e52598bb61aaa92bc0c10201495618388f2a4a732849068c06a4a3199489847f78fee3062927c0e5029d49360a8924b93d62a72924c20f04f5491e8d39130a3c726fc8f15109840e) (ReplayFast.packedGroup 6 0x27699d809d24bd4cfe1af846306c1497e92f897aa67b28fc1bd409d889e1144396809ca677497c4bc5339873e0e745ad9337a5e62c9a97bc5db25ed4cd62358758a66733dc1bd53318f761f043b48d36a4bf4cb492f532f89c63efa996c45125f31cbc4be52f781ca4a3a1c0c1dd005e00c41c052e588a225f2970c9cf15e1497e97b92e4a0ab0774017803108420d82745c6610cde48625cfcd33214d0e061df835e869b102c1f641dd80e2004c0088073001e0774577834d0042261c5b18e8b20aa2e7c1c0925f10fa113c22888ad013941560098011001e0774577834d0042261c5b1831f1b464154396872f25f1497e1c0925f0022004c00781dd15de0d3401092e112ca261c5b1897d0e5a1cbc3a2809d05d611f21c0c0130022003c0ee8aef069a00844c38b63070225ea995c2eb0611415682a897aa653004c008800f0da61bb455285db0c2d4c9e017802d040e1a640b2531b8cca3bba745d25f12223a2a98ac56f0ae23bea97ac1b1035a3bba96fcb4b1b2e2d4a5cfd25f25c2258a1c0d25f20aa4b841c08b9ea4bf004c008800f069a00840ee8aef13122bd2830c44720390fae14c883e869b0fac1a68b6325ea0e060098011001e25e44bd870b03e210b41c09055089e2ccc1de809d15ca1cec96f8b42869b004c008800f03ba2bbc96c834d164745dc4b0434d8026004400781dd15de245c369898315ea1bf43768b3f154a176c5a983eb0026004400781dd15de2c8c42d920712c62d2c1a692e115ce0edc5728ab30ffe3a9a802c6550eb93ed644a91729f4b379c54d87830c290fae0098011001e077457783eb16c64b640088013001e3ed457f8033005e244c37e863287d741841f59315263600cc0178913001e004c0088fb515fe18cc7d288a30e8225e27dad06124be2d8c7da905512f625f445288a311ba401404e5055888e113482a4fb5a4be2d8c7da80130022003c0ee8aef123a246457e8b4f260711347194fb5a64e244401980310f5e2d2c92f8b6326060044007801320c22b9c0ee8aef1f6a0ea45954fb59f6a004c008800f03ba2bbc185893715e60da49888342a64f497c5b18011001e004c8308ae707ee258c57a83fd155e111c7d5897b12fa11ec45181e50139497e7da80130022003c0ee8aef20c22b9c1858911164600cc0398031122e260c57a8ab3075245dc3d7896312c22d2c1fb92e10da61bb411a834306ca2a941b485db15e63a9c49b866124bd4c964358b4a9f6b004c008800f03ba2bbc48887e11f6a4c8e5a593218ffe2caa98fc5d30a894c760f881eb07e14c6e04e8fab08ba415298cc72d1a794c5e397809ca62b116c22f9054a607004c008800f03ba2bbc5918033005e00b4330866f0ce619945748b27160a174c0b68d750e5214f40fe8d4d12f141868308b630026004400781dd15de2e7c21092d993062bd2830d06122771ca496c5061a5b22d0c89d831f166600bc016800f0e16418496f8b2702d21d240b152fd914a228c04e52df8026004400781dd15de24741858913006600bc08a83a506f228f44fa904b24a2178457f8aa50dd218ca89dc31f16660c8459b842d08662d8c1f5d2f512f507761f58b2f03ba41d63408e1c9e9f1d8c12a8927214e28dc51d8ab71c6a29bc698878d0502149c3de884705f616f47a74d958eca1d9c4c648d3846a49a21f5c1dd1b4e003c008801311a62bd40ee92df122201cc018930303ba0fac6ca8b3b03ba4b7c59f8637227619c407284b30fc2003c008801311a62bd41859075262248ae2598d67068e241c91552eb92c645de42d8b52a27b2a3c30e507586162af455f8df314660d148bb861c9b2b003c008801311a62bd40ee86851036205449f8b4b15662b8c11a8d95157e2894423896307724b826cac39903ba4b7c59f8637061644f2469c1dd25be2cfc31b830b0026004400788d30fc2365483a8ae91036205440e8b4b15662b8c01082351092359455f913d946644f41a3507583ba4b7c59f9075169612cc6ca88d30fc218dc18580130022003c975913b01ca19c45599315046a256c8888794a5d7077496f8b3f20ea2d2c2598d9511a61f8418580130022003c975802110922acc11a8f8f9f1e3f1283ac50d25fa234c40681dd1226004c6e0913920ea196432b8e950132141283ac9130026003c83a872b0a0a3a5432d529192261ca49485315896618745488a3326270d1c988c2351655463e017802d231d4c264c28020a5fb1a040ee48d58eca1d9c67f48d39b4e077618580130022003c5a18d9511aa2cfc2ec81dd15ce4bcc572866701ca234c5a592fd16ae4c4449d8697167612cc30c8a9114664c241a3531181ca004c008800f102220745718b3b156608d4986834691a70044007801303ba2b9c46a8b3f25e62b940728b430cce234c57a85d91b2a0c2c488803300621eb440d880d16762b8c559804909c64c3475083fd155e0c9c59981151f7e4c3e925814ea61b138c02487e101ca199c2ec8a2f145228c453789e91be6394c2928eab0c2e378c983c5bd0e161b4c0fa875aa60b1a5c49d52fda5fa003c008801311a62bd442481dd15ce235459f92f315ca03946ca830b12762acc34b82350ff62cec1a384b3145e34947e252fd801e004400988d315ea21240ee8ae711aa2cfc9798ae501ca2d0c3338d9506164bf41fe8aaf064e2ccc08a9305169e)) (q (ReplayFast.packedGroup 6 0x774007898716c6368c22693170e5e1ca44bd82f5071e0e5c1db8136a21f3ccc0098011001e4d1c010910f00e6077457a898516c60ee46e08d63089a1a041c7839104d2025c09b5347a32a01ca9a2c2f304d1443e0198031221d4d0e17a8268a6830edc99dc20708ed4bf603981dd002225ec4be92fd114a07bc13483968c97192c834533980e60774017803107620d7a99bc1ff0ead4ca60728ae49e673ccc5a95327901638ba992c3190bbe2a6a991c5950b814c862538cfea60f012451b8a3b147a379c5378e5313ea3bec8918151260e44c275bc1f51d6d4c5e3969316a63f199c68652eb902e24ea96fc5db0dae185a8c4c29907e9431e4868255218d452e176883ea2830a644224f6d853211641fa4ec384624622720c71509be18f26b8caf113d22bdc53784e31d56147438585bd0ea933ee0f0813c969f176433380e5256e0d145148a3113d2394c7614a8f81ca199c5478eb4966720747204b2f8ce23db2039cb33002600440078031013a2d8c4918b2f1ae22d6c8268ae7061a01cc57a841112ca1b4c99c914b1dca4bec5528ae51296176c0728b43160a1a0499d89cf156628a41a3823525bd2d0e2ed86671d6a1c3c78540738022003c0098031165e35c45ad904d15ce2ccc04e8b6300e62bfc4a2830d12462c64019802f00260044011800f26721a3496e863124e648d457285d70bd61b4c552893b16861c3c08a8ab325d62cec33580491a1a2a5454e836914fa2a6c4f58a3f202a1aac354814f02a23a2c1bd848f016a07dc1268cfa80e735c45ad809d16c601cc33091411686199c5a751418026003c008914115d24bac7209308a5d7004c008800f22f3207498451418cc219c45a7d2dd164d01ce008800f002600c45978d7116b64134573809d16c62544599830d12462d3c5a5917915ca0e74072913516764bac3859141101a2acc571804904aa3b1c0858115160a1a04037801300e6196432e8e910a0a16a43aa4ec7829e3b1c1bd5141a26a17fc00980312282355a957c255255d4bae89a8b3b0066004c008800f00622acc9758e2f1b4e2b8c5a1931184aa138c80152eb802600440078817261145e66b892fb16b52d3e008800f002600c45978d7116b641345738b33061a2d3c55f8a3315660e6c11a834701ca4cda5a7c011001e004c0188b2f1ae22d6c8268ae7013a2d8c5998b4f164e4bac59d917916554bee34d92dca2f312cc1868b211632008c1cd82351002359c9158fc50ece1d9407380df22f14bae1e180130022003c34e930925b720744a14b4f96660044007801300622cbc6b88b5b209a2b9c186809d16c60e7407292db169e2acc9158ae9102a00cc016898516ae1a5c98f522b846a200491552db96561d8c072839d061a248c11a82550fd20d1c5178a291a6233dc3de897106ed486613387d8a00b099c3ef4f89816a05f26b8c09d16c6260c6b84e8b924610ec08883789c8300cc01685d30cfe15126b8cb2f013a2d8c0098011001e2bd4208898725d62d5a3c4c9d3121a2a6c6f98a3315e618641a38789126d2d1e2f68632966f03943398b2100463a9c30c81b10aea293e20489a1149d2cbe599809d166e2cbc5a38d71164e2d8c0098011001e2bbc57a905515ce0e7c7c48207129a0c54491802f005a486451b8a3f15f64b6c582868302ca2acc9888033005a004c008800f1c8224dc7458ae90ba6401429e4e41806600b43f0931f1c814b6e01980310cca176449b8a9b0fc21d843d69322a433081c008800f00264154573839f129a10cc18a892316422c64017802d00460de41bb810b264e059459d86610d062acc5a18e41049a09442ec811b023224dc5798af11536377c4f4898716ae48644ba863d0b42136c674521996422c6400980110046003c3878715154a339c376916f264a25827c4c00f0026004457f868f243135c60098011001e2bbc57a8b6308660c5449183a51ae22bfc90c86fd0cee3e245a185d70bda045455283790e1e28f44fa904a9ae32d8c007801100262bd457783a520aa2b9c2198315124600c433980e525b60ddc9908d71169621ac89092fb15c54c860098011001e2bbc5b19311930e008296dca371bce0da41a283f7265225926b8d311068e0da45799321126d2d1e007801100262cbc57a809d16c62ccc008800f002641545738b37129a10cc18a89232672452c5a38d710d021a6c96d8b4315ca2a9408a80e51dca0de41fb8d189ae30044007801320aa2b9c8a5933912464b7457280e52676274c54d89cf1be628dc514837906ee0d14085811504960fdc5828965265219c45748ab31ae20954571533ba2960044007801320aa2b9c96e8ae501ca2bac8a18b4b0ec62d3c6bc90c915662cec6eb82350ce20d1c6f2922aa5b72cdc21983150026004400786610d021a6c5a18ae50e1e4b6a96ec3c324f52d1e8a580130022003c2ec85db160a2a94340871f168d452e0098011001e2bfc3469218965f2cdc04e8b3322962cbc96e838116b54b7604e898316c5452e5b180130022003c8a592a993062bba8a5d33907fa2d8c21983151246004c008800f22961a04346869b16862cfc572811501ca4aa28a5cb63129a248c0098011001e4c240098011001e2acc99c831512760ff4019802f00260044007881725ba20445a58aff15c62e3c3188763229628a293dc02f005a49ea92fc69b24f5) (ReplayFast.packedGroup 6 0x3c021507d801e41f2022c00f00892e6e0078b9a9ae7003c6b94fbb801e3eea43dc00f10f538060078e00941f003c5074e0d801e3832812c00f20493ee60078fb89d33003c74c4e83801e3a0a73dc00f1cf5371e0078dc69d1b003c7464df9801e37e270dc00f1c3534460078d109ab3003c6ac407b801e01ea685c00f1a15219e00788669a1f003c6874efd815e02ac77e513b8cc21a2c34c8bc7175e1b5c75a4b5b838e06ec1f84b2387364a8a590d13b0d162d6c4b2800f12262d6c85d8b2322ee18cc55081c3164145de2c584d0a277003c85d8aa11642244c5ad862f03862592591cb2321752d6e00790bb1542257c3838b5aa1771bf44b050718afa158282ac1b903293d9e26686329d6f0aec14e4cfd95362bcc49b4b63884207044b24b53801e10845508b5300ea2d6e6848aea96a710845a9896496af06f423e4b53801e2a847004b4b8376065a59fc7750fbd2cee12283609657003c85d4b2390c22baa590c86715d5152e25a84ad19f912466d684e50a9612422cfc5d3102614fa04ec6410b3e18fa018cd6516d200c2039c25322a21ef2037c63f1d6e0532019c233006308b467f402d8bb2186411a8013095a0d1c1a5890906264bd43c78995056e26ea011c00f00860104185830d061e2bf47b38aae802708bc1888346802304540a6400f8022003c009806f013a2d8c0398aef20aa2b9c016934716ae174c0188b4b16462b8c3f287631656248431b918f15660ea46d78af715e234c44f480230066136483c87bb0eaa25bc37e86ed0c7a2cfc2ed8aa480470044007801300de01cc577905515ce00c45a58b2315c61f948c783a91b5e2bcc55b8a25046a46942bb83691bce00b45958b2100461a2c34c8b3f15ca0394256834706964d6497a82b7136d01ce016838100e52c9e40e9304964700b4591802d268e2d5c4098b27112a2d4a593c06f005a4d1c5ab85d322ee23b2591cb5b16331a5c86443818d2e3702016c011001e004c0168aff16320e045774b19a4d601ca1c0c013001e0044037802d15fe4d1c5ab86fd164500b659d80311696004c008800f07022bbc3fe8b2b123612cc2ec806f231e01cc0168399126e2bcc6f3861920aa0edc9948ae6805b004c008800f07022bbc0188b4b0ffa2cac48d84b30bb201bc8c79055269e2b9c5b1802d15ca0eac0728937005f346c30c402d8022003c009806f20aa2b9c1c08aef00622d2c3fe8b2b1236463c017802d040e058c0858ab3075237740188b4b00260044007838115de1ff4595891b096617640378951231e2c64011823507523f149ad8d6726d224dc48089090ece037c0738af315e226647d289e9155215e49ab86e4870301cc1c08b27166f1a6c86843818022003c009838115ce00c45a58b2b0bb2463c0728ab3074e4da20eec0e526d101be007801100262bd4595918f00622d2c039806f16c6260c4c28b5b16ae49ac1dc92fb167e41c45598ae50bb22b9c1d380e526d22ba4038c69725b501be03980130022003c0388021268e2d6c1dc907100dd01c6039844d001e00440098af51656463c0188b4b26722b9c59b8aef123601bc1cc8ab30ffe08d449b8af306d235bc5578fab262e25f2037c073089a2cac31b81dd00e201bc007839126a210ac23d921f03c204da59bcb2b0c6e01cc0ee83b925f6373c1c7935d07212cae0098011001e2c14008800f002601cc5958021268e2d6c599c6811b812cae5958013001e00440168073241a2b948c7803116962ccc57787ff075a44ec5b18983122e2cdc57a89370cee19fc82a8af3167e2cec5738ab701ca48aa59bc013001e00440168073241a2b941d6803116961ffc8c7802f1306245c57a893720aa485c5798ae7167e2adc6f38369046a03941a3834b1212242c187878f056e2cda599c013001e00440168073241a2b948c7868116660ee483a894315ce0e9c989518f80e6004c008800f0cc249cc593927b160a0edc8c7527b8026004400792dd15de199493d8afea5bb49cc593866125b949ce330807324e62cfc3398dc116b549ce039927324d62d6a939c00f0022004c9398af500e619b44c18b05120a2d8a93dc07300260044007926b15de19b459383b724f549ce33086fd24e54dce3ba88ab07d54dc6453897aa6df012489193230a454db60f38136a6d7236c3ad5369900212cc6f7922aa6cf141432f536382261c448984033806200cc0169362a6cb1fa427184b323954d8e29e85410ba620829a9c04926a54d8620280e10695452e8a58268a69f01cc0ee844d269d4d7e173847ea2970bd48a5527b8d1e49ea9abc5e126ad4d7603980710022003c09b838d012e0784134847f10220c22989c03116960044007801320e22b9c59d807325f62b949358b3f096603949ae8abd157e37cc519861912164c4a9aec013001e004497d8ae520e22b9c039926b167e03940188b4b0fc22cac915c235245624246b3535b89521d943c853599632008c189831113194d5e387863ea6ab1734476535389ba148a9a8c07303ba115c9a7c97b071e25f417a9316a69b042c2168390a69722b44bc507183ba41c29a4c5d90c814c9e4c48020a5fb1b1c2dc883ca21f0edc0958dd29e6704ac3418a50806300cc0098011001e00c48878aef1e662bd44c48b57264e004c008800f221e2bbc7998af513122d5c039898316c6113497e534780e6))) (q (q (ReplayFast.packedGroup 6 0x2ebc5e18f691d563c0c6d740a997ae1d8c689808b011a023c7b58efd179e17844158be3274a211c05780ab0eb61c2c0028661178e02a434c8bc31d563c1c75840a997ae1d8c4158be30f023b7c689808b011a023c7b58efd179e178448d80af01561d6c39493a5108e1c2c002866101522ebc34f8f691b5e2bcc5788ab713d21e3431e84a517b6136478088210a7d20ae9d28847015e02ac7b5875b0e16001433086810d1a1a5c34d8bc3175e35f477e8965161620ac5eb8f2517a61f9c78c482b87ee39445ef8421178e2f2c2ec8bc3108e0234045808f235e03944158bd309661fe4756482b978e023c046808b235e2f2c415880d127a0e6469f87ad1aae129424b8fb3256d34fe40687a71a7d2c2e5e18bcb108e2c2c8a24d3f905643c478e85fd1a7d2c2e5e385d9175e1984259876317b62f5c780937117be1fe45858ab513d234342268bba96172ecc7e28b0a9afb00143468bc70d022f2c34d8baf0d2e2f0c9d28847015e02ac7b5875b0cc2022c047873f1dca3c945e984b317b6216c5ef87f91ec61e346be8bb29ec7176455e8df30c3203947b14d7d87ee0234045808f121235f48d793a7874e4ada9d2cf6b12c14e8e1af80c11f71127e24f8504a743127c28551e183260fca89dc16102113dee046808b011e1b5c3918bce9ebb126426a4f4d83261b3a793c70b13d23aaa5dfc0af015a3d72591c49909a12a864938b22905700145ed876f17a62a845f38bbf17c62a244b0885b17be1dd45eb87e31056211c3b08f2712f21c2c78c4f2f87362d7a78cc6610d1a1a5c6898bc7178624942ec84e31e313c9e5ef8a89015e02ac5f588870d1a1a0434b869b0eb62f1c5e58bc3175e1c2c2ec90e89e3312cc31e878d1e0f2adc54a4ef1893245da728c89d1e5d372e3408004977f2efc5f5898717be2a845f38f6b1e4e25825dfcaa117ce1d84046808b00d6023c0368dcb1d7a0014689866112363c645e98f6b070e25944b089ef1dfa24dc208887d105646bc5e78af1177e25ec7a685e1129e273a6e5caa11e0e2f9a550cf7b1ca22fac3b08bd715422f7c4c48be3135e001434692f30d2e344c5dd8661178e2ebc5e181150bb2138c3f692cd04aa2eca550cbd71ca22fac3b08aa117c624640028d131b962ebc3478699178e2f0c2ec87f109c63bc44be8979088e11344428897177e2eec3dd907f062a45fa778cd1309c6176400286610ec202bc056808d0116023c38587231ebe2f3c44286d711ea23cc589879717a5344e5e587291a25372e75280050cc2246405680ab011a022c0478ef117861a2c5e385d91b962eec226847f12fa0ec439191af17662f3c3f986d71d4d372e002868b178e17643b08dcb12fa25e42168447112e2efc83f907b862a348e54d8a371a45372e3458bc70bb219843b0808d0116023c38587231a1a2f3c54a89470dae379c53e8a9b2276496418a8bb702de372a778cea512321d843f884e3126e2bdc5788d3113d21eec442897912f61c2c226909917752a865eb8e5117d6244448780af01560234045808f1512001477e875b0d1a1a0434b869b0cc22f3c3858bc717962f0c5d789470dae17847558b13152a2f4c6f38a7d0ee21dcc40b8eb51dde4964550893d176e03540b783b520f6034a728c9510ec202bc05680ab011a022c0478945130626145f18bdf151200143ad868d0cc21a0434b869b0e162f1c5e58bc3175e176449091e1235e39445eb84e31e2e0c347a68ef09ca31dd43b68e509e9b0c341878f4d177547862ec83bf127a2ecc40b881117a62f5c75591e126c939464088e50a73f3fdc13351b9862246e29cec16d02d6030409e539b81fa18ba9ccc79112120d1a9cbc543256615129cac863098620f42db84a2a72711049c881b719e14e461d8835ca71f105c19083eca3eb338c8fa534587264d141c8538d803a040a9c5c29b10854e161af835b03864e129c4c32106b6104e209841500f54e1e191877306be0d6c3d587ad0386162c9c2c2cb00f54e0e196832f15f94bbe6b589e923fa18f4321888d120e178c2f292eea3fb35ac4f491fca7030f04028537f881e062c0e450e98cd643a29bdc5eb26f54df63b987aea6f719ec31553798bf617e457e51058b1a071c03d45e78bce44129bbc1b5032d4dd644f87270b754d769a887031c0239ec9acc41912c54d464b28961083639ea9a7c5db0cde33f2433c867085225929a3cab9145a4a743c853398ba61a2c3aa4ed590a23b52994c9df262e4c4c39e92e4a62f22cc227897aa6272eec00b801500322bf297dc02b00521e52592cb25175a26fa97ac78525394b8e07b80ff032d4b762f692e31d3541a60669068a5ab2ebc00b8019002a2b92962c913071e0e4c0f68136a58315149628540a577031c08252a38386040293ed1fb12520ddc1bc8255022a2ffa8fdcc9918ba249c8fd51e58a6a3a02754c35f018e3ee21c3c3871d5135a624291e4801f003c6b4527b801e4aea6aec00f1ab949ce00792c0a44b003c912523d801e49f243ac00f10e9487e00792d49a13003c6844e89801e3a2259ac00f166938f60078e3ca31f003c91e4fc3801e3f0a8bac00f22e945a600791689bef003c6fb5157801e455a894c00f2251456e007915aa11f003c8475089801e422284ec00f2139024e0078092a10f003c8434091801e0242020c00f0081025600780948087) (ReplayFast.packedGroup 6 0x2a6c5878974a7c30b1c1f652db87720e3a5b3c0050d2e261461c881d0ba64b6c1e1805116cd4f7e25986630bb21d8c75593d515294f7661c93db930a30fa9ecc55d0abe140a9ebc4b30cc624842ec876309c61f9c9ea8a9515863aac4b787baa7ab2adc6f3878d12aa1852964c005103a174c34b92db0eaa0f0c02892c90a86124c73353d38966138c9e8c7e7010d4f3e235875ca79b17643318e9ea79730a418a8c26a79315fc2b153c798ce31846078c63177a31045be8aa0a78b318411a8c0ea0a7414c60653c38da21b1c0dd8194a783319c4248c60a77f03240ca53bd800a25f49ca8978a7771f9c3f18c7aa77330e46168c351ee630aa9dbc005002a48f2549c76315254ed61fa821f04d14ece22e93aea7631cec9a553af915e25ea9d6c2f711714eae18685d9022a0394333839d261628dc51e8de71ca627d430b86d300dd346668c930aa753001400b8019002a2bd29d2c5410a86160c26a539583da35329c5c2f51f654db609986589f6700147d9520b929e482a550c84915414a3e2ed928ea6cb1dec9b24b0b8bd62c2a77bc30d1ded2b061ce8ac09cff0cac73f48b7800a06dc03d48b5916a026c45b44eb8bc213aa905c5db241548ae400922a806700a4019454b8052152a961c03d25854a3e187928ea1ef00ec87b51fd924a47f29b2c54d27294d8e3339364a5ef0c3c97b4ef7873a3bda045c4990115440e5a691029ca324847284ac192522b02720c9211c814d5e3339362a4cf21b493352098ff64822842c5b9210942564049094a13324a484c51b18fd246c294fc92126ad494648d9250a1171de48454fd3929a3f4a94dc77d27154a1e4538b3ea42f19dc90b51eb864e4a6a090c1d5024145ae15591eaa1b71dc486d4ef185da45aa054c5af01511e763ce8ef09d6f086475b528581924a1a8bdc77525094516252853aa25342dc4568cbea16f001400b801500322b8a6c8cd911fb1402e064936c9fb3001400a8019002e2e6a1b9c00506e53ece00b91289ef727ac5484f71882225927b5c81b12793da640d8dce9ec708a425287b09eb32bcc1b48f829e6b0c541bd4f318866429a792c01b047e3ee278ec32d12293c6606b83469e030c9c22b838e9dfb085c9a24edf863e04ac1d983929d8b006c0804e37809238dc7734ebd863e3ee49d1801b26893ad600e81949d5f205c6d44ea581ca0e741a24e598442099a72bd33d1595376e1cd82351f8a37947c14d13843209125f5c0d506c52f9e14d883e97c717cc6ed4bcb9bce2adc5e54bdf8036041a5edcab706d24a7a5ebc44712f52f4e00d82171f712f2e8058614978f007c26a4bc3876a24f25dfc30d06f52eee00f8502976f0dec72b827e9767433470e8100975f00740804ba79b8244e409a4b698d2243225b3d2c92566150a544c24506b526be3b187bc93570c7c94940af8be63c32056c217048902ae42689b68153126c282409f8bee2452047c85b12c102362f0870f1d55022e2628ba680d7138c7ec4069917a20fa002c06900d62f1c0548be7015e02ac046808b011e0014330868d0d1e19dc3458be3175e2f2c5e18983123626245f58bdf1d4a027c49b8af113d23bf43ad8bcf0e161784056406980d62f1c3748068815b34347558bbb26062f5a04fc0af015a3962035c0a917ce027c0358beb1306001434d8be286ab1b7c257861480db0e4485b839480d7027c0548be7000a1a6c5f1806b13122f7a035ca891a26027c002869b17c6246c34c8bc30cc202a405780ad00d601b41aa87e113562f5c44e880b11e62f4c4408bb309664dc477d8de715e624dc22683a3177526ae544809f000a1a645e18d130cc226ac4d74a8981522f9c05780ab0da63dec3ad49af815a02bc47988470bb23a7c7b88bd2813f17fc0548be7015a2f6c31b8005013e2f8c34f898913062f7c5f589af17ae204c44e8e76935f2ebc0548be7013e2f8c4c18beb1d4a26245ef8bdb123617fc00286370d3e199c046808b011e26bc3f088191eb224dc5e98bb315e62efc55b8de71aca1e345b4822d095a12d476292df1dde2f3c3698efc935f02a45f3809f17c6260c5f5898917be17fc0028bdb0c6e1a7c05689ab1ced027e0028bdb0bb22ebc33380a917ce02bc05680ab011a023c54486970eb62f0c38589af17d626145ef809f11ee23d44238f3117ae22fc7558859152a2f4c55b87630fce3aba570c9eb029d26be38585d90cce3dec57089af1776343454a8a991bce34c430a8eb509662edc5e98b6717ae3ab64068da896cf138c6d487e1102e2f7c5d98255258e231c3e04ae192522b8258fc80d1279027e3f08bdb12422ebc3338b67013e2c7c34b881710222f0c5e98bb317ae4d9427192ef14d12ac62fc89148e37050c558871a9ca3044c38b863e9b97168c8bd4d298bf634a26bec23f06c12f6e5e58bdb1b962f8a69fc22904fd2f6e0548be71a26260c5f54b0b922617dc415c10306c10e1e2af86c6815302a45f5882b17c64e9479a8bda81533dac4b28d13011602340478f6b1dfa2f3c2f080af01561d6c4158be3000a02a45858ebd17a60e1c48d870b0cc224dc5788cf713d218f426c8bdb26e2229c59f824b089a10b4046808b011e2eec2108377061a46ba585cf25274902a69d2914510562f8c5eb8edf1a26022c046808f1ed63bf45e785e1015e02ac3ad870b000a1984054868f0d16)) (q (ReplayFast.packedGroup 6 0x42dc48c891b19321cec341947d0cb9530634190fa9d73456c1d9831f1232246c09183930722117c1b98eb9193217dc39d865f28fb16dc4bc4eb987660c7c09183930722456c22f837308ba03bc00d8f0111623ae44878b8728fa014c0b481630e9225e275cc3b3063e048c1c9839108be0dcc45880ef0036034c4bc845f0e6e3ae40cc8075037209141b154bf863e0ecc1c9839108be27141b9515b9e020ecc18f8919122e246c6518cc721de3b7c095826504c652fc02185f701de4574069805303d2058c8ad8201033152fe48b8919198e246c651812b09fe52fa780c3b3063e246448b891b1e02328c66390ef1dbe04ac132826308aa455ca608aed297f17d4a5f54c19dbe0ecc18f90ef08aa09948ab812b0bee52fe341865a9e030ecc18f84571e020e448778127193209949448fb282e71c940b954bd864a0c8c57654bb8fca0e7c49b54b98bb2248478b54b78b1a52dc23e81c100f60afc1f883ed03be0cbc3768196a96f1634162807b03762d6c1f782e5065a0c2442d829ea62b23444ae4225908220f4112829ca4374c5490d54b581f20d72a59c699063e3b7c09590ef1f6e352c1b954b18dae1abaa57c41f083a01eaa55d4ab0d9552b62f68e9b29571b1c0c5855700f552a6487884516e63bc2a53c5f90bf62b8a4cfcb29133e1a7441154a58cf6263aa51c6fd12c9528648c891d1899524e74c94932939527e3488e4ea93b258c4b0870524e50a8615e82a0a937049c0f95499877e3d2aa4bc6ff204952564b28961292721c493950df8fb2437c3ed548b847e1ebaa37c5eb291651bc651548b8bd6522c65085f10bde2c144c48c9d2923522445288a3265a005aa47c8af193552369fa853c852f0a5c00b548b9d1217ac64d548992f225ec0f8872d089e005aa43ce8919355216489823b084e0d82a41c7df0fb2203c2815481916625eaa3fc40f081a01eaa3ec80f1b2151ee4b394798836106403d547792ca258420d8874a8eb4b8c1b05473921e22c44c085b50fbd4a263969288a8e311041c7546f8bd6260c4c38ca11b8e3272a36c4e30e1e31caa35c4e31e2d51a614783eca8cf226444d8014a8cb174c33f865b0a8604949fa5463a8c230643f98cb2a8c31f943ff8c1aa20b32ec3ff8c22800b00148825381800a4e029c2c00527094e260029388a6bb00149ae5351800a4d429c3c005270d2cae0028b2a801f0014007527b800a49ea6aec0051ab949ce0029272a44b0014912523d800a48f243ac00510e94876002921ca43f001490f4d09800a3422744c0051d11481e0029206a52300149484b35800a2cd271ec0051c79463e002918e9f8700147e15175800a45d27c8c0051f2145a600291689bef00146fb5157800a455a8adc00522b5423e002908ea1130014844509d800a4272843c005210d005e0028016802b001400a4019800a0062850c00521413eee0028fba90f7001443d4e01800a3802507c005141d38360028e0ca04b00148124f8b800a3e2a58dc00516353a660028e989d0700147414e7b800a39ea6c1c0051b05371e0028dc69d1b00147464e85800a3a126fcc0051bf1386e0028e1a9a2300146884d5f800a357a6aac0051aa935660028d589a9b00146a6407b800a01ea685c0051a15343e0028d0e96970fcc1f681e91695517e409889f09ee1f72a2ec0051f66005400c8017008a1f72a2dc7630fca1e32a2cc0050dea1bc403d467d8bd619f4318545781fa06fc0e092d1122618ba54bc669152d097648c891d04b951560dc8196a8a70014939896328a30b241b0519f800a00648cf544f92f64e2c1cb544d924e35ac67b941f12120deaa25c7590eba16142ea54498cae1974a23c5f70269104e0028412a88b0b2c1648362a88703e41de905880a3001440a853f0a761a7402851a1800a00648d05395800a0e4c3ed93950fb12f8e2d985f30da22f8c363944183764efaa1fd43d0cb217ac2fb8102a87b030409a502b83e240aa1a0c341234939ae1cd8255124e1fa43b182350f222ad455f8d6b19ee0dac51989af0f7e0ddc1bd807304f60d0c1a385a103b20abc0d689c31cd550ee48887db20be50e617a8266a3e747cc3204e118d023842a1bc62f0c661a2c2685435800a1bec37f807aa86750cc66d8947196150ce4a2894b195d50c6421883d05e20a72a17c005002e005400c8aaea85300144339429084e3802a16c83d10821df4a15c2ef053950a600288670e063422a13cc67129e32aa433c00510ce2582a12c00513062cac61e5423800a21ac7eb8b34a8430014265918b0f521eb4827858d059201eaa0fc2550fea1efaa0ec5af093615824e4c01f0ab60a7a0b9c0050aae01ec37781850d9503764dc899101ba05cc4e4541b82620e5aa0cc32f065a2b9aa0bc01d026d50564598980a77f079c9df53758a0217349ba5413930630f2a08c80b0fb1503e33787fd09661472a06c80f0fb1502e0c583f2a81313d432b54078c061e42a02c315129e3ec2a01c2070eb93e2650b89b683af1abc35481d71f115006228844f235d4ffe1838480a5c30c5497053fd9a3624da9fdc00511de23b418385d11c0237e44b453f983da034a9fbc8470b7a23b29fac00500a14fce219831506fd4fc60ff8758a7df22bc44d93dca7db00143a58205204a23ca9f5c98518714fa63408656a7a312cc9e853e784ca1f629f2c43327c7) (q (ReplayFast.packedGroup 6 0x2b8205fc91717522fa404f8c3f1232331c5b090f10946203c2ac8c81196202fc7868c6c8c9b131433b8630879323ec11a83c9156e1e4425284a30ab6333a1e4c9e5141a09fc13d804905f632041e48c9301ca05340fa847e87933c7c33c85ab20c5097648b891b194603340958c090262246466394c50266042c498892f125a2ea404f8c3f16c223f41e48cd529ba1f7c3ec917309b2140427f864d101632049db8aed197a01241678209046a07746498d8901ae3ae45068a6b04fe148c12e84a9140d3ae647f8e0791f63ce26c4c8ff23190f2648b891b194603340958c090262246466394c50266042c498892f013e30fc47e898919b6485c64980e5079232f49b48c81199e13e4a6f8b3e8793245c5d48be9013e30fc48c8cc716c2246c6518e0d1e1a32c463680bf190213e46c440bf81ca24c449788ff11fa01240a789e51bce0da430b86191d7643b48dc86d5094e26dc4c6817b017d0336498892f013e245c61f8919198e246c65180cd12220ca4193915f18da13fc32f865b07921f7c3ed94e1072a16e449583b718121c7c39586770e9219fc65880191926228417592f7105211f466d8425884a3a321e4c32929dd033648b8919198e246c65180cd04c61de47e4844b0892005c28092a50cbd033648b80cd1232331c48d8ca315da13fc32f83c929e5066647d84a5098a06621e4c91b122e328c22584490e4e00620ccccbd046a0f2413f40cd922e2464663891b1946006c06980cd22ba014c3418f330cb2196c0b281eb29ae080c132819908a6506a066c01b122e2464663891b19460334a0d81e908921f4e00a94d70e4e5212066c917013e246c6518919198e302400e8931125e24b461f88ff11fa092c066865f09f21f3c3e98c811c0e324c0728e3726d208a46ab8cbc819b099400d9224813f246448b891b019a328c663809f1d7253a428094ed0caa53d2a74c917019a246c6518eb9013e2464663831f29d253dc57694ef283553de06689171232331c48d8ca3013e1ddca7b81ef29f21c9c9db54f9998e0994a7354f7922e24640668cc71236328c75c94e9013e53d618f94f3872e53be1329224a9d3033404f81f129d253bc1b954f18eea333aa77c91712361c9c65154e9922e033404f8eb929c22464663891b19460c7c3ef877715da04c41d88392a9c307c42dc82f7293b005400c8aeca54b53943ef4eb9922e24640668cc70ef2098c04f891b19463ae4604831f12563094a4e94e1190219d402494e909b2140432486550c9e0e5c1c981f1002e0bbc1138229047e0d5c65e94ef157a36ec29184a509664a92a77c8fb0f22359c25292a4a9d31de4131831f1dd21f7c2dc94e51f9207bc9db94dd211a08fc41454e1922e033448d8ca31232331c3bc8263013e13e43ef94e51f9207bca7054e58b7207c417b8016a93b1f844048ee909f23202a42c1310bee197a04fc917019a309448b80cd1236328c48c8cc7013e3ae4a42949d0a0253b2a4ec76d29d20c7ca4e865f0cae07b40988389071a4e543ef82f7276e16cc210867706b63c943d284a315d9527618f85eb0bee17d457683b11e49521648b80cd1236328c48c8cc7013e53a475c949d13de24ac18f8ca329d253942fb85f515da53bc3818e0102065212a72c65f0cae07b40988389071a5394a6293950cfe20a2a77c31f28de263c7dd865f0c4a109c1c4835ca93b033448b8cbd1236328c48c8cc7013e53a4497892d1d723024a778c930dfa5272a76c44b29d9527648d80cd122e3ae4604892d125e328c48c8cc7013e53a465e94ef192651bc27c84ff29e245dca4e54f18cee18aaa77c9171232331c48d8ca309f2320402484d911fa23ec259852314d62adc6f38eb10c2a211c36989609c0f51bc70354ed86e60c7c1d88449276e0e4aa74c31f19b626241d8844b08923354a74850129d7005ca6b54e9a9ca197c1c985f70bea098c57654e582620e34a6e94c50fbd027e48b8919019a331c48d8ca3063e027ca728131298a245409894c5026617d4576826329cf53843ef54e59f92197ca71c5f70bea2bb204fc31f09fe538c1cb8fc90fa6027c57654e3863e04c432994c51229538666794df915622a49db54dd913e22849db40cd819a4be622f92f8a9b7262464e54d9913a25fa066c0cd1cf1535e27f8501002a0112a6ac019002a005c58254d384ca455c32f54d1900a306aa67c1c502054c8e29193230a4d48f69fa8542819b48f406694cf089a1ca448c8cbf115a2602a67c0cd276e11746ba54cd9312331291ec0cd026252fc91e94c50fbe140432a93b708ba25faa65c07b099a18aaa62c7790eee010291ed4bf019a04c41c68265247a1cec4bf4fb99f72040ca3ec0750489395672a814e9b1b363413d4f018fb209946c840cd9d72246c09b80cd1232326418f8f00a2b70b04184501b8b52140a780cd1719353ae618f83b322b63ae4a3e8f01024e52fca62923d2036025413187790fbe16d44bc54c98d1e50d431754c7847e0d7a80dcf01024e3ae418f83b322b651f4a62923d297e1ddc27e87df071a406aa62c26508ba0e3aa5fc8b111664eda850c05302d53c0648d915b28fa0ecc18f839304ca3ae413180430722117c1b984fd21421ddc78094bf210a326aa5fd15b297e51f2a61c241270a1eba850d0a10bea197aa3ed15b07660c7c48c891b193243bc095845d08be) (ReplayFast.packedGroup 6 0x654364550faa2617b439b950eaa7b14d43174933861e24ca6edc3fd1bb5544e00f953d0a9e169c2d89513099d55363328c9aaa9705a40b581bd020d54ee04f953b193d552664685d91939551e2f98656aa7b446c390953caa8b52bcaa1c3b106b5550662e85d918b554f604c801f003654f4366553f8a6a14ac32b553d832a01dc0da84cf0a6a14cc3ab553b813e249466155398e6e1b32364c7210d9154de7c995358f2230dca8cc23518393f2ea8c8fcb1945446e390911aaa6725146665517877a4b4288dd11b2a2e4b740c585ed0d8e153c2d985a72a63495403d55178e42446ca8b801f1032133c2be880b0f4a1dcc196809b0d9a0f9c113844104d954be65d8ba517ca33146118c55187a39ae1868e6aaa5b2fa45d48c25197a331c61f8aa118ad54ae3bc8914aa53138c63c55279982138c63d552584da089a7e5c91f1f953e4e7c98cb4aa472514667511b865a548c3b9951d0e42548ca8a911aaa3324947e5511baa4a1e943b9911b065a007c26795190afa4a6c36688b507ce1f3411355258ee60cb47f05523803e545c96e95230a9e1b0c2d3951309a1548ea8b85ed2a431c8436355178e42007c26984d50a6a160c3aa511b865a026c00f84570e6e545c88d877310361e94406891504da17b411384cf07ce15f4366511b8e6e446c2f6950faa361b1a88dc01f0e6e135474e84d30b06543c29a911aaa3f547c49489271931547e6238925189954762f68914aa2f545c3d287730e6e115c196809b138a09b411383e70d9a546e2d98978aa331e943b9832d003e133c2be85830d9a16ec1f385070f9e089aa8bc737138a207ca8ac5332a2714d43aa5511813e314c4948c9eaa1f1b1c2f684d509a6160c29585baaa1b1c940f18756a23753943aa45318a62160c2674ceb87320e7c1c99312887333ac4e784392235542e2c6883ca817104ca05550983da079c1fa550783ce032409e53f392464fcaa82ccc50dae329aa81c4e30bb214746dd89d2aa0301dc03c842aa9ff014c0b654fd903227b2a7dc32f07e953e6332871f194553de1cc809f126e19cc1de8c08870f17e41c354f5885e10c4673522f86460cb461f83fd18d93a369178e8c9cc7027c1d58e62a9e7243c3b6849f8cb619642da849ea9e31cac393949d802e5272a77c5830b121d7aa75c44908fd24762f692dd1f1a1b3a48bc6f30bda45d44b0886110ea06e40e192dd0d9e3e34319409f813e247448b54e99132226c9db54e79df618542ed8c94a9c701eca5794b4833717cc2fb81bb1d22066c2c6857f253553862c494ae9b3b174c6ce54a197e219b462354658d164a92a04c31d139d4ca645389809f9b245419183250089245e7e6891718ae4ca4a5052f98eea229c1e651c58cae19642808129276d457e394897ea19f03f433e491b82ea433a48cc2f304cd027e48d809f1232457c8e252a58eda203ca1051c5a38a22c445992f929a947164bd897908ba117c39694d4a2bf241404f49199232368c04f50f582561a0c32e8d7512f2117c6a64f1f876e0e5275cc8a512f519e633c94089233246404f891b0e5232626d0c631209e04026c4c45712f92b8627f8044926300645754653a98a033402040bf8ce619bc5fa409f922e246c6518919198e02fca7182631226194c1cb8559122e2464663891b194602fca7182631226194c1cb890f0fbe24bc32e809f0d06302204fc91b122e328c3298919198e02fca71826312260e5c48787df125e19742f589311902027c61f8c9301ca198417b8393073217cc65888fd184a4da4326844108d632f400b8c6d0b5a4bdc3ad8cdb0e063a32498c91b122e328c3298919198e02fca71826312260e5c48787df125e19fc32e4653922e2464663891b194602fca718263121e04cc32994e6925f5394a7047d3a7161f6a326c13308960e5a2acc50108961124a7540cd89fe1f7a05fc9171232331c48d8ca3013e02fc066864d125e006c2ac810900ea06f40e18931061211f422587d292630cac1328449283524be082810702564574341820700ee071432c875f0e4e1752326c0cd017e24c449789171232331c48d8ca3013e19342ac81048c9b035447e801b003a156408480750c9a13e440994648c9b32046498c3f184a090c9b4864d197924b622083ee8c9b1db44058d56819b245c48c8cc71236328c0668559a2ba0f26029920c833317543af40cd922e246466394f1122e302404f891b1946246466380bf019a320461280490cee0354498892f125a30fc47f88fb03320f244058cbd046a0d1c6c48eb9145e042c5068a6b1a4a196c84a878f09b21f2c17d884721ea14921e4c6771a8a0f243ec8895199d0f2613282631f6648949b64199922e302404f891b1946246466380bf019a320461280490cee0354498892f125a30fc4958cd51312336c74486fd0c5612941e48559049609941318199244a2bb409886588ab31f6c3ec84d90a0213fc29188bb22be29cc22489eb238a0e5a1e4c8290f42133412ecdf912d1033627c8da11e3e04cc0988727276e5314951810104ca11243ed87df00ea06f423e8813265502fe48b8c25126224bc496809f122e30fc48c8cc71236328c066810b025604cc09894c518124fd412e824b071a0e2c13282631f66455c57683c9197a193464980e50ab202fa503c98919a9156647e84a5097e18646408a910092)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c44562851f2b265352af9c7232bdd57c62218ba2aa5b54b466a55efaaba17b4363951523ed579e2998754aabb2e8caab86c91d3a4b747a690492bce57ac4bb85b9003257bcaae884307b2259aaf7c4d3012a5764af6c81d102a22f2af5c83d1082243c1f386ceabcf0bdc6718092a0931b1c366890f07ce210a5d1c9611746579c26286c9099655ccaab87992ab2133482495eb2bce55ccaab8ba30f321b2426284cb099a1c8c824c5ed2ab23a6c3639049032a157403a81b9036a50ac4b3883f15ea57b4576898315de3cb640b8f2cabdb1b1c2ae88970baa1d6aaf3d55717461e64aac86c92bce07c48428019002a47d440d8819004257b44b093a8abdb07c400a8989233d579eaab8ba30f325564364838723ea206c40c95e720922584ac650498bf6412400a55e783d202442fd86caab1b2bd49938aeea3eb5734af384ce974725843649557174655cca9e91f50d92555c5d195732b1a57ae230926b2bb156363649557174655cc391953d8bda1b1c36591f72a1e54f28fac6c92aae2e8c2f682f705de0ba4af28ce323ea155c04985350a6618bc07b80f500f6091cac682ccabd30ba417b88f32ae955fe66c957f19ad2e8e74e92dd2bca2e8cacd86c7210a16e47ae807928592e8e74e8ba300321b3c26a890f2bcf01e4a1855e585ee4294a1655e39a5255e436355dd802a16c47a6c5fb1e99555e4b09556ab8f32fc4438cc89e770c9479d4d5d863e0ec46ae835aaafb31e460e8cbf1936571c6005557aafa555caee95e1902e54caaefd513199d5776abe95aaaacf027cab38cd8abb72064aba55d98e42527400c801525534aa49d455d78e42006400a94d50cca2bfaaeac8bb1fb14b6657692d915dd574e4059574aba319a43328c6eab9f572464955cd8afa12542675575940e336caba8cd6aafb555c364844f0f325714abe51fb988e47ec60a55c1a95e0d82abed5c12afa1cdcac855cb98d230ec18783d2ab9332043318ca2ab8f138c8e555c58bf2570e2fd8aeaab8302647c692dcab6f336c48f8cc4aafb245436586c7019e55e2aabc6c92afa17b4ab99557123a064cabc86c708861c8449855938cf641f2abccf8d092a0252aabc9612afa55cc2f695572b2655e434695b6ab7f2b8432d55bd863e0d7aadcd3c5185156b633b95b2ab27555cabe95732b26118417b82e92b5a56c4adc55bb93063332adcc5ed2b6f2474a87862eab2755f4ab986c90892564cabe85ed267247dc363408789c6021aadac3b1170d56ce32c898f276e04c427d8044ab631d1c47955ad81363e34ad686ccab5f124c28155adaafa17b404b950f0c5e555c34695ab999e3334ad4c9831995555e391957d123a07a4a8785ed0d8e15f424a9556ab4f091c16655a58bb23d7aad1c015004156862fd9580ab3b01049a2558195ea4c24576557d8d925604abe8e9d25ba564cace559f9d3a567669486c70bf22baaac0c6c92afa5602accc31f1b31560674e92dd2b321184ac08ba32b365482ac0d11b1d3a1b3c48985f90bf6134c02080430a6a56041c955999d3a56745d19598ab3b1cdc363959b8bf217ec04a5599aa7256425d1c019002a2e8c26a55978e420062acac4e32971564e39095918032563e00a8aeaab1b119c3af557d92c255f2ac5cccf129a3192ac3c09f2b0e3362ac4c09f1986247c66c557d9d3a1b24ac286c72afa1c8ca99550f8186543aac3c921193d41fe83f8cccab0b17e42fd8092ab0724fcac0c46b0ebd281e5038cd92aff2614668557d85ee0ba488d88f2aaf731e43378c8aaaab134c26b801d1745446e299858309ad41ce295849309a51b2688d86c920e655ccaaa556baaa6315c4938cc6aacb08ec166511b8d9241ccab9801705de0bdc2f695650ee61e9441f956b1f1a2474363911b0372259c346957aa623330460f8c7b18a2300c9888c9caaf7005c177877305ee20fc17487230e8e23ccabccccb2aef55dc503c983140d55de66d9575930e334a324c6490a0555ce0f881e91d3555c61c4893eaadf081403d556b8bda006cab5556d923e32faab5c62f2a1e2472ab4c2e905ee23caab3c09f1246314aab2d5650efa5562ab2c09720e617b400f801b123a0654a8780772aaf54f426850738d92007c83995570ee61e94ab09565002e06440f886cd1f1a155c14d84cf107e203c40c88bcaacb0cb41799563852a089aab0c45908b6005aaabd0730d923a74aab81f12aa9557e82b8cccaabb243c4b383db0d9d555e36681912aab110c00b5533999e548e6669513930a3322a86d5232a6541ce00f801b2a1a243c3cc84d51d3a01dc83986c6aa1b1b24a8985330a6a55543d295571f1a5564a868016aab741b44a68c6aaab30bdc177883eaaaf446caab81f1002e0dcc177822712261b3c0da875eaaaf1b340c2801706e60bbc11389130d8d555636495130a6614ac29a801f09aa3a7496e8077223601e400b82f72116555470e8248aaab0ba417b88f3104154cea998cdaaaa7247c4918c4ca9f353e46495513803e134c26787730f4a01dc2be911ba2364b760f881e90d99446e00d801706e6065417786cf1226089a364d11b2a261b2429a80990bda006c96e950f0c5d553e194954501fe08ec03d550f836e0652364d11b2a1e544c36485ed0132026c23087732a9d55462d988f2aa9f0ca448a46c98132446ca8985ed003e006c26880770afa) (ReplayFast.packedGroup 6 0x14aeab783d90a5655d2b24c71f131d58764c28c50ac0f176494b452babd2587429596490a6a581ca40881eac9716cc7c656498a56247431787392a1d58767338e9d0e461b1aab7d61d2ade5864047556fac3a55bc48785ed1cce13542698e9d00f220f4421943111320a5c3929514aadf57a4ab791c923ee14d4b1dc1ff256158e64c18c6cac2b0ff41ea556fac725874ab7889b28ce2264954c01725525272ab7d61d2c7614cc29a9615098e4ac492a956eac8f196c060907cac8b1df4b21c297107d585626a8e9d00f220f4420877d2c2a0a72b20c77d0522210ab1bc185031e58dc03d563f80f60a7407a8092ac7b1b1cb1786ceac7747dc41288950eea20f2b1cd61d112e0f644bd5637a2660242b1acca1198a3aac63f53cb9f3a4f2ab19c391071e010412f93b6ac6310cc622562f83d6543ab0ed61d2c5b58644b0561dac3a56aab15cbf90cd22fd2b14c0172bb1589e4509614ac4b10cc627562398d610cc62a4cfb82da2e2c67d81689b9b31ac66b8c551942301c18a8433212e373498556218cee2942b0fd1f709a21624363561d87b225f475c9606ac3708d461e56198de6399ab0bc8a52c2b0c1447956078e6e1ce4ab65557802a06528bcc7232bd21d52295c6c72a7a02647c643d98a560f642fc8495093245e4aab844300321c84b0355ff998231ec60f8c9d18a255249638c02abfb0efc1ae50858e4216ea1ecc3d90b124214afe87990f4a57fab09c01715d557f61ec95e98b121ba426a55e5864257929acc817103a1342842c52b07b24d6470f90850a5617e48bc955709321254af495fd2ae9582617782e9059957f62fc96112c0d57a69ac87a50a5642142fc91792aae124c24a83d90b121bbc03d95fd0bf21b441f383db059a23acb045179893212542fc88432ab2338c1f386d103e245e29acc3d90a564d6429595e9088e55d2b08c4590e6e0062af4c3d90dd257a2b07c293108557a6af4852b07b24d669ac8d10abd314ac8428495093217e4af49607ac0e1b42b05cccb212e58344c18c912c163282b06cc931946582eaed95b4ac130b34ab488e10b760062b03c3e5122957a62959085092a124c88d960703e21c84af48018ac0f116422d80190e6e228c2dd508587b21ba4842555783e2555ab02c915065e0cb483e55e5865a091a4b3c32112cd42161ec8e671d02206484295e4ac070a3c5755601aab20a4c8f2c83f1086157445e517583da4eda842c4470a55387e6888ba3883245d2295c3d90b122e8c3cc87a50a56556484295ff1c3d421600f9049210a07c400c4e1f87b21ba41ec8e1f17463a0440c95e4a08f1ad441e85b91179188e31191e49c3f14ac5d187990f4a0f642c490472092387caffc6e923cd411e35a89771079387e2958ba30f4a1e641ec858920921bbc37486ed00f63a048f285331032387c2fd86b910860a44ac64e1f80f657fc2268f2d2ab2411c70f8914abff500ca5793cf06b60d8c19281029c3f0cc47bc8e1f002941262fc9048abf3245483783250121412600e855f209114ae5d183d92bf214ac40b86ed2a6557de6128c3f1d423022295d5f92bee14ac1ec86ed2aea07c4afec7210e8655a400c55fb8dde01eaafcc7230a5557de1ec86e90a560f645d187a50f32162474091e710321c8caf255f59922176465055f386460c9483e452b87b214ac00e85f9092a4122af8cb371d7957be4c18ca3187e309464983a92b6957ae0e281c706c155ce04c95728a570f64374852aaa37317408a8bf28a572e8c3d2879907b216243f08e8123ca479c2958533101e2064a8d95e58dda55d2aa2c31f2a89576e339866517f1546e376951aab6b4ff477d551b8b12479c37795b52a3617eca018102aa37555ca8786d12a363e32adad5470da61134a9d842d0eba11ac103846706c656d4aed8c9119423154aeecc3d2756301aaedc989191a300caa48ea7187156d66478c9f18a630ec9d58c04ab2f0eccade51798b7200625d1cba307b245e435a95e503e21ba42c48e671eba007c8428018a2f30f643749178a08f0a4400b877d208d564e18f95b48d93162426b91f709a217b437a86d1003a1b22ab9c09b08c12e8e1ec86e9174555b600c80172b1d55763b087df1f25555e04c81e91f1a1b428f4c2f712f12e8e1ec86ed174546ee2ec8f8097470f642c484d71cce446c74e84a5174646ec0f895970fc257a440e8815199e55b46668f932abe41fc4c284490e3e319c65b954918a20c5494b51bb87b245e674e8e670bf20074824c92f0da13cb60f1875c9a3b1d74235893e9747007449785f90e461b42497c1bb0d9307a40ca43d98d92555c5d1892f0f3255641ec8f2d098a17b4ab98d1d2092577404a95d9102e203445e91e9107d34762f6904912ee347441f50498bda3a6c1f28f1087b346ec20c841b07b201ec2be88429e5b555c49787992ab21b248bc904903e23cb440d95d89e5b41240f88ba32aae24bc3cc955922f21b24ae695eb0b723cb4aec5049a2f2555c49787990f4a2e8c1c390490aae57348f395daa3d30f8c7885179888e2e8a4b3c41306c124be5d1955d0bda24bc4b3841908360f6c8f4807a925f57ccaae9573174657bcaf895dd2aae1b243f0892f097a2bb457a91792bb124beab995dd0e1617b421691f72bd61b3c44285b9125e0f9c00c93a9128a210c57495d90ec21dd485b891f12ea)) (q (ReplayFast.packedGroup 6 0x1e94ae2c4cd12cd55e641585ed0c5e03dc295814907b25714af09579102647dcb0f91c9203a577439096a6aaf30f64295882b0bda18bcae29579105157862f6862f2b8a55e441255dd81265762abcc5ed0c5e03dc07f8321098e55e2ae2c0f701fe0c842669579882601ecaee83ec905714ac1ec882b0b12399c74084131ea2064caf0482b87b214acabc8f4d2b8a14d426984cf00ee1e9441556038e425a82ae2c52b07b255e4ae284d3223641ccb01881d102a5aa2aedc1910e72576ab54cf4d02920c8480e96132b024a6c45a908526125a9614a834cac07571426996030a560f64abc8f4d2c265a94a8a872115d65a9e1908779002e0a541fa86c112295a9629583d909a6204c0a493712ae95a8600b9563211a0b9c47956958d820fd2b01d5c509aa01e429583d92c060c8412282190699580e29583d92af205247a695c509aa5a54269911b2c064b6403b83212562102c103951507da040c390836308ea23cc17888bea5b34a6c96c56958a5657140a4911b2c0655d2b09c1910e4a1b32ae2c52b0f4a4134ae2553987c20a54aed95392c2557163d2852b07b20524b4a912106421e64ae29574aac7558c00b55c5922a4dc44bd897d2902571445896138e72005a944cf4d0e464a243669329282a0644b0956958a560f64abc96950f4a206426780771e9a20aab4fcc770cd23262415c32108164a2c41556958a560f64abc8f4d2bc2209ab3ad29b012a58b641e965d1179580e3918754abc31e9419084c90826259c1f68f51116e57761499602aaf30c842be8e9d08261e941f68f5112ce064c45b8293051e55e2295c9172c5a14aaa9fc315189d519ea3381369e732af46dd957c8a5714acaee85ed122e57a434692351e7220549e3552384ca0e3a79cc52b2bba1a3491a89172bd217b479c881d278d3ce629595dd0d1a48d448b95e90bda3ce49e3d1f72c793ce629595dd0d1a48d448b95e90bda59a41ec84a50fc214cc26395e12a7e49acb3a8fcb2a2a1d7c3858721040a081c984807b02020c0400d826b2d2a556ca9193cb051a0be444293ef278e331465d8c2318aa588c3b18235073625d479c8b0ea78f26149e38cb71982307c64e8c5118061d8c11a839b08664c2c79c8a36ad2b32f46368cdb19aa309461f8ddb18ad5956ab79344abc35774a4c852aabbb5954295891709a6205440e85351d3a446c7339669094a1f84a9f8fcb2a2a1d7c39082071b82578449f83992d2a324462a96232bba3282b4ad3cb16ce26149e38c8d193a300c1fe92b6acab14ac48b84d30a6a3872af0d56b197a31b466d8cc719aa315c3b1884920da0c54b469167252d245eaf089172bc214ac40d8e8112c15786af086e92ca9596644387c0acab578426685ed0a56206c40688170f3259a4b2c96550d1a5a5431756558d1a17b493593cb2ad64bf42ea862f01aa595474d870b0ebe1c7c10396a1262226146628c7f1846328461e8c552d3e301a988cc7b193a30e4601866b26215a86b508ca2ad47302c5158c26ad4355ac6638c25190230fc62b8c092d3f0954024839b022a19ac76356958bda58f448e8f8d0132543ab2cd5e1099a14ac3d296949ea7597497e8f52abc314ac40d880d102e1e64b348e812cb25782b4ed30d2d370ff47505699a78e30a26edc8491bb55a5e18f83b52b7a245410e8b86ad2b38741df94af0c4e0d8a8fac36106b60f040814f7992261b3c8e48f788a5747d4376852aad27379c77d452ba3ea14acb3495750dd2206474056918656024ab47c127276d47d64b091f4ad1b17cc38f86c6ad1723ac23f56898e421d52b43c38f02ae0e5ab15d62b24da19b463851f5acd247d4ad556859f664edc1ca56798b6a1412b32cdd1224558fe1af846f06c154fe2f9871f2a7d58de06480409c1317cc704546783de079c3665167a2ce324a8fac52b0f3247d426696692cf21e941ec96370bda4bf4954883f2c8a599474d946724aa0af418395b18e9611f2a33c29d2c7e0c14ad8862ea553226ca3392a8accb5994847828d2aad58de29591f5099a59e43928e9b2c6e077c46f875aa3eb14acb3c88190f32573426791f5107a210c2c18899052e5a0e39286cd03be1d6ab40c1b51ef159fe07d94c8a5fb157497e567d851a59ee18082ccacab5954a875679acd255d2b3bc2c308555966ae684cf23ea20f4421965d00ee006cb2c8099117954862ae9520aceb1c9499b5673993234345ff5661acc2326aaedc9812c961b328d1d1a3193e323c3338c04a347576c641866d17ed0f561ea91a307a558564a49614ace30f644be564d8e465932b37c89712fd40be0dc902eacdb34c4a0f566b98863aac626566987b24072b33c913211a56125abc1c316ad599603a818901260a72b31c31518a559866868c00acbf3f648458b9aac9f0464961556f81820102295d62d0a5655bc48785ed0bf6399c26a84d322363a7403b80790a6a20f442194312cb21c94b275659832a0a5c2dc86ccaadf55bcb2c9574acbb20f41788842acb70e7c1d58bf0acb357a4391961f0d8e1b2c29a85331d3a1d5c0ef953ca61300549d48017261252729f7d3ef187938ee6508c91187a38ec6035657873211fab2ac097117a58dab29c0971179063e0c780908a5755bc29585ed1cce1354269911b1d3a01dc29a85fb2c9e59463919574ac9f1b340ca81df0ead59364c0964b0d8d) (ReplayFast.packedGroup 6 0x1c9400c56a586422452b50c81500a53df67be801f048e208c25d8f388c030f8424a8601093215f41ec901d2a6559a66468c9d18a23bdc601561b8642102c1df957cabb330dc7e28c1caafb0fb41728478aaab0e64a9accb518f2307464d8c37191630042ec967b03b93df63d284c31e7351fc7be807a97670c1423e460192c20f8424a872507b2576440e88170bf218045d995550d9d2ece2fc801d0d1a18bc5d9875f11d63ce25d9c5f9003a18bc0de8bb29e732d5c5d9460187c2125424c87250e420064b2e871f07b2576480e8811103a205c2fc801f094a1f84367818b2c361d24b3484d700f209143a5950d1f961c2c1828207209a23cc4428ccf1f2618044858f392a6a322c55e8dbb2afa5a26b3d8c710ce22fe2b3dc6630cce2fd279ccc75192e32cc8748bfc8c033e4c79c95952a6a2ad455e89cf1be6322c2ec86010c0a31c45978bf8ab2b31d4643867117f93ce67c995951e7254d2acacc75190e325caca8cb2acd300745d9862eac3712542fc86cf0e4a126448a83df2c3557661f084950bf25764363564d930624dc6358c3d197651a47ac561f991e176464f4ec1988a3b045fb561b8e4211f41828018abb32584aec55a589c6198cad255e3985a08d460955d987c2125424c857d2b871c8cad5557988260fb2ab1cf7d25fb57941f6511d881a3df6145967a99d717647554ae7846a30822bec5f923924bf4b2e801887c30f642958ae707c225846758d290d8e55e44be857d2a2a578c7c691f7065a54ac147809b0f4a57622bec52b07b215f42068fe899d70f6480e852b15ce0f844b08ceb223a47247a683c702920f6425287e12a1a2bac196952b1efa22d4390871f002e3f2c14a83ed28fe5a9caaf8f93104614d426394ef08e60be412f952f199e2d9c4c28cb72a9231441869296a5b34b646664f7d8a562b9c1f0814912c233ac88e8f4d0d9e062c40b881d2b86134a675c3d9203a0f6429595db07c20524b0d8f7d19d6558ab0dc817103a4d6426985830d1a41045c155d98f325762b01cc372bcf313c64d8ef7180157667869524ab874334080868d0c5d37f655f830d073637f22bec57d26b256027bec3d90a56576c7be95639e9a56027bed56307b214acaed83e115ce16c47be91f7102a570c48a556387b214acaed83e115ce1e6440692fd2b863c42675c6c307de0cbcac043e195ce14ac1ec956307c2579c67595d8abcf25a480e957487c3558c573852b07b2579c1f095d9881a52aa1f0c3d90a562b9cab195e72bb6580c7a686cf2392024c1f0884112c2225caec56038afa51faaf3cfe912d2579c6948aef15ea260cb378aecabcf3fa4af38f4d2392024c39195d8abcf3fa436183ef07e20cbc14c8839012225ecaec55dba5361b0c4154f7d92221b0c7be4fe9865a3fa2ae1c32f07ba01a6049806890570cb4415559f8efa5602ab1c9612ac656aaac6c5ab0b7223caabcc6c70d9615f40c5807aaac72b9c1ec964caa7306441fa547b865a54aaa39c39b009204545db53318b6a16e43ef5179865a1de4ab1907384c2005a735c28f044d33ae39189612ae92b9e29583c702920f64252890f122617b42fd8ceb1a9245e42698e9d103a41cc94d965d15ce010c0208ad9006a2a7c04a8091294e0084559839726262a84735507392c259a42fd91790bda33ac6a484d3103a560445a90731d3a446c489852b07b2584c8429309052a0fd43609514a2f317b46758d490bf6243c29583d9102e206cae69179203a59d28bcc96119d617b46a4881707b2570c8bc9532a5b326146675289998226146635179902e1e94489890f12fa25ec39b908d11713526406881509a533ae4b085ed19d63a742fd852b22f24b642958ceb1a9245e42f684d500f2052426982490a6a3a7488d92892c264cc2a34d61b18454cc6489890f2d125a82944c5ed0bf6024c04895d92b3d45e62f684d30a6a446c8bc4d499a9233ac4104d4992c233ac2f684d310263524aba4ff18126025404895d49a9333ac2f68e9d0a560f649444ceb8bf633ac40589612b1a51a4675c52b0bda352429a95cd0be6584c33085fb1226175c487814907b212943f0953b1fe22bbc573804315d201040498a57153e0254a538b0519d6138c1cb893726f22bdc5788a6f1a6227a428e8eab152e2bac2cb883d110a4cc27f8c52b0f4a352429a85ed0a6257342f996131fe135262fd8d4910162584ac68d4928d325842f6880f2b9a202c3d2852b07b24a6caba8913121e576ca348ff728e6558aa34c913121e54e41fa82270d821f344c04d498f4a17ec2f985ed1226175c0a4852b094a1f84a9d8d492b9a584ca348aef15fe2b9c0218ae90082024c04a94a7160a198c6758d71126d51a629585ed2b9a584c26785830be63fc6489890f104e580c81f4d498a561324a3d88190bf65634489852b07b2579c39087250d82352400b482b85360fd20a4c52b07b20c8441581490b1218a4a2c84131fe2259a0a4c82b2af21a3491a80f701fe0f6480e85ed0a565aa40a4946923ee1344b0f91c900f21c84b52824520995a9619096a5002d51a619084c7103a104c03d94692b015aa619096a78f322452aeec3210816545aabcc82b0bda55e429a852b0c4e5774b0f84d10b0601e48fb91c902920c84b5387232aea5aa4122840b06c15aa63909627002d5a9e415852b2af214d431388252bbb))) (q (q (ReplayFast.packedGroup 6 0x5b2a2cbc0490c6e0ea449b8af91ca62bc46ef8af71a6229bc5f28ba516ba1a84b6989751c12074c3da84e10b2e14920e9c1db03a53826167825327521f0409984d91c115b4e1d4893715ee34c48fc8af306d23aec02490ed15f2394c5378435086e5b1c27085230a4a1eec2b7876923b626ec4ca89f901ae07dc0a956c780920ea449b8af91ca62bdc71a81430112270c5428a2713ee5b1c17f81f709ba0a046f180d721ed5b4662a96231a410f8633a86690cde301c6508c910e3e1ba41f056cf843e452ab66c3fd061e0f42b65d64500815b261d483ad17dd0b5612982d483a7074c0a856c7875a012449b8af714de5b1629185250ade1702b61c7a1015d5b061d3814e847b08f4aba56bfa8fe24b2419d4ab0d9a244c41983f2ad7b103415f83ec847b08f442c95aa925b0c9c49656bb8e6e34f2b5ccc7f09c63282b5bc5c711e508f66fb823ca3c30cbc8f056b58bf25ac62af84a3107a16dcb16423d847a55d2b38d4590c65582e2fc86cb0d8e062c2a9807a9cd7064c69492a72ba52e8eae982a28a7310347fb8e6a85471d6c29c8758847b0524ad5823d0ede446c1f5949d2c161dbc88d83eb293a0644222882b0f5e2dbc1518242847b08f45d195aaac530ef4a714ba38ede446c1f587252c5108f6ad5876f07d6446c0a48ba3233e08f4b05c3210f5e08fcb05423d8ede446c1f5919f0f5e06445b78d03047a090c222882a847b0b1c11e83f3065e2bba8cfc015233d2e8ead5876f02922e8c3d78241047e260cae98d29070e2bd2b05cf110bf217ec0484ba3ab561dbc1f5911b103256244c19425198a308c63f93a90752064422281ff1bfe07cc648810b0cde3c245d18af1025227a465095fb8bb22a5aaf7c01700320054a6a866915d14e0e193938287d7226c1f555d38dd657ea9f0c68328054d9e9f08242a4b702a432f51bb80324edc9b3511b8aba226441e4f7da3820fd278fc4411e3d3d762218bb29cab1ba43154e1f9386287c17f4da59ea20fcc177829e9747260c6488cc5184631fc60383a90092398c0728e54916b0e6c18682551c6d0f86341923e87b3173492a42a3858e0fc20a4c3e10b1202bc0a486e92bad05260a483d912fa0a8a29ac5f90032064436842a387c21bb470f82a307c2162405784d7102655d2151d5d3015f0f8437683d9203a02bc70f83e10b120a8c26b84d50bf2007429a911b1d3a052436886ef174502be70f83e10b120a8c05795c309aa17e488d8f5d1d3a48dc0a483d90da21bbc0c8807b2c1e22d42dd80192c363df2057ce1f05460f842c484d50bf2007426b853522363a740a486d10dde2e8c1ec83e10b12387c15184d50bf205240578e9d0da20644410960d1b4a0062057c3e10b12387c15184d50bf205243778e9d0da2007426b8535223602bc5d1c19503be1d72057d575015e0f842c48e1f05463d7474e81490dde01ecb07958909ae14d488d86d307b212943f0947f28060c1c8d1847907322e8c1d8960a97473e4cac48ba3191e308465c8c9f187608d48dd4ba3abde5ad2057c3e10b12387c1518f5d1d3a13540a484d70a6a446c91b80af0cba17e436894032509245e0f0944a85470f842c481491c3e2e8c48b85f9092a12fc15195c3003a0f6436881bb032a01ec04c81df289624e423d82c308fd0a8e1f086ed05453d0e377874f24b601ea151c1492ce255d45d18917092a17e40a486d1003a0f840dd819503be387c2c4807b0926007c3d2879907b21f841518ce31a06238415e847c8547562436881bb032a077c04b80990b1201ec25282a3117e5ac4183847f059a0e64a578ccf19963d0c1db91a3126e2bcc6f389831c755ac62c481bb00f64efc32e874d24a92e8e0a483d912fa2e8ab54c9130d764a9aaffc09311714b6604f8cc3124e314a5d1cba30f4a1e6470f814907c21624b54881b23ce573400e85f909263c3436881bb032201ecb0796b10dda06ec00e8107116a014c3f093e92a0e3ce400c85bb0b7a1d343a8816525b257fab58c413064247d2b54c3e10dda2e8caba53418ea211f25d1c14907b2205c4be8e1f02920f842c488192b9a133c2fc86d1037601ecb548ba31c3e0f842c488192b9a052426785f90da206ec3cc807b2c1e562436983d9094a1f84183947f2d6211e405793410732468c2958ccb13065ad664895b519415ace609825518895ac6183947f08fa11e410383c4aa5354a43e050858b9a4212abcc96706420aecabc56198ec6147ab06c8a312fd576e02280410cb9188e183947f059905261f085890292387c31195d7901a205426b462387b240741f085890292387cae183d92bae3d7431184d4abaf05241f085891c3e570c1ec87990f4a479c311c01f0d6a1d0437787210e8a5aac03d962d116a188aae1c817103a135a70fc6e907c11acea3f83f08c470c046e0847d04d60af417c460185e20bb43ef414987c21bb4ae1814909320f8435a965d2d5514aeac3960d19b105261f083d90a5605243008e1f2c3118062c4860109aa133c40c96508c031adca2c8601254e0cbc5754601865a0a3c1fa414987c20f64295862302921ad435986d3094a1f84aed860112220cbc19394192706210cb2e8aef20fa0244a88839f05262c14a2c8aff2bae56d2300c6b70d660fd4b53829328b2399a1f0c3e10bf212544b086010d8d5abe3468758ad5b16e445d56ab8e42) (ReplayFast.packedGroup 6 0x1764182889b27da120423e950918420e64216844918d2314c18a90c69f171ad46478cd7128a08f465c8cc30ec6562441296cb2daa23644708899113640cc8cf8c9f03fe1764240847d1b3a0e6421696e508963014634907b18a51ad635a964d011f1bcc74c808f12c239ec7c581b9123a2d1ab26c6b5130608f4ac48cbb2c9a209291fc68f247d593666287630dd22f945d28b5d0fc2529c2e9868b18461c2c38f875f1942081c60383ad0cda24dc5798af1156e4bbc05784d92849501e11a83a90686444c5178a2915e634944e79407126d1ad670d86b4a84b1d24103948c8d6b260c35a8ccc9b9b1f8423e84790e92081c1cc93f5126e5b8c29e46b5a84a1c844c1872527520c14648871f1942199411e86b52b125b2c44d93ed104a0c14a8489830fc24ac46118699180e37341d6844908fa0fdca57964ca84b386ca1257078bb23112a12c983199a260c11e86b52d96209415196d503fe226444d93a88d6b1bb4a1286b513061bbc39087252ba64ea4add90a5a04a226c8525509a8fe110c23e5425847a20943769424a2272adc1b4911315355096a8489832b12324466686eb0ba61b4c4c187e12daa226444d93a903fe36743ae8c070cc219fc6e68ca1089617647a18ea7295e5092b82c01b02052c5673180e5162a2bcaa84c6ed1306333411e88250dda174cb6586ef2ba65b7481282931132226c31193a92bca064422281ff2a1207cab81c5ed0c555be64d996f8ae03029c0508bc909c61492b67d47f2d9d503e2d08599281d5bfe76a890706a95bf619e8618ad971744b654ecf8c3a18540738eceadf71df488d9645ac8a005a5f5c22917d5591644d9644adf3012c29356f7840e1202b7ac77b0abe2dca419c18b2ba620cc0df875aade7155c94d53f9838a01ea735c32f1cd64fe400a56f18ef6157c88d83eb0a695bbe0e28362a937062c368540b8642502c03d4e2783260cbc7358e2707ea1cd414c8014a13b1df4196909ca067174c38f867f293640cc3ae889b03fe467ab76d29b1fd2155ca3f56eb865e39aab74c88d09ce1eeab73c26907295b962218445233d40ce44c85cb09ea40caa56d459295955961489564adc734ec05756e1802a4682b6fc22d05055b768129530adb7226c182844327da11f2b67c3ef07da062cb6756cb90ba0524b65563387620c7c27a84f129da39fcb194b7b8ef62deab6cc253111e26bab6bc5790f195b562e98ba32da7217c92a4ba380f608145d156cf852601eab65c85d0aae5b1e375858e9e4700f401d87be9cab17b43458e54815f1f842528f23015d57862f6868b0dd218ac25e95e09a270aec68956c5896a21443c656b18dda5252b38c2071b3959562088968ab57174c33f8754a9870c3454d4a5f94be12daa53c6e92671526e2e9867f0e3e4954ae9875495a7223456954858c260d2a9bcc10b02a14aa6385903e817f02fc5fb867518dd4796a768390a36b01e4a61519b8ba201ea8a5c0f7168d08f6706823c9f2b02643928f949e671c2c9284d2f8ede157cb5883870da206ec90f4aef82460102571c31f0f5e0d7c3b887732ca91c663d18863270914be3b487ba847b08f4aba43e1a2965b3c12f91e486e3197c297865880d719a4271837100d508f611e96c32b561dbc42c83e10e321ebc120823f2862157ca5e8aed0bf6245238cccdb18da206464088590ede5b0cac48c3f061e0ff43d78cd9184a30fc1d4911b0fc208a45b78343107e0da446f889b15e6527449b87250cc219d42cbd40318110f86ad588590ede08f4b6185970f5e090411f94310abe0f846978aee87c35b0c2cb95ab10b21dbc3d78241047a08fca18855700f6157c40c83e1063e260c1d894af15ea03cc1ae43e1a862157cac48719158a2b8c1f08ab31a5f17ec55d43e188661f841d18255214e260c51f8c7f15f60f846d74ae3a94e2aec57147b58bda1ed2562d37915762bf23dac0ff2ce11c664c18c6a8b2f08f4aad95ab10b21dbc40c80532d8656243f085971986335c6108c7d187631a41fe830f0e321ed47998c9f255246d45168a11158a34bc1d38c05040e466c4428b93107d466e1cc84e300d61f0408582712336058a8dacc3b18d20c3c88d8a471622572c1e8816f050a20fc44288df113625d48cf870b089607fc0f98dff0eba049c34f47b5987631a466b8c2110b21dbc88d842d12e625c48da8c9f25521ed41cc83a7180a081c23f847b060a0c1c215919f03721c94a4d52a98cc2198c64785ed1ca91ed627191fd14521ed28dac8591e6717cc3b787af122a2dbc10d832b1a062bba704c143150a5b1238cd58918d230ec1878cd707fa30846618ba116b2556c88d86a118a60954219839b214e28dc51d8a3906d229146988b111ade0d14ae583d1045602d41428d03107e221495487c112ea072c27184e109ba1c644cc8aac9a5f28b43dacd2f1add165e11e955b2b5621643b7911b10322304ac487e1284a260c5ae8ba517ca33146358c2318fe0c3c1d483e1126e2bcc57b8af106d229146988cf713d243b4b6885971942138c3da888512e225bc446883f2c6a190c8f78285120e17941eb87bf03aa43da3dac4e313d247f48fc851f00d61f044b987170e2a1da41298089236a43da2cbc3a9126e2bcc1b490ed18fe33145f28ba516ba17cc38f8f33180e3aec2cb8885111a223c41e96c70abe02a40e5865f290a)) (q (ReplayFast.packedGroup 6 0x52bababd75319955d56633898918d55d4e664898919995336a668cc0aea30e6c61d574f862a45fca0f4be397c64eb2a20c6c728821b42ba6c11507420dea859d1812165542e6f392aa8923039c24846b9921e1ae4a858b96ae97113c228919ea25f54ec8978c9eae9309043d757478b66158a82ac6ed12f25cfcba485fb1dca25f482a974727595d263768fc2ae8f16cc36655ff8bf617e4acd95feae8b1bb41518979115a22bcaab86cd105a2582b6bc5752dad5d0e619876318695d062db85b309460252b9fc099012e22e2b9ec6e91d3540f6456903cae77574c0b986c697c716dc5f1573992221e6c1ad57198ede5c62b9bc55d16e55cd617b8451285e42dc00c801729aa0054989894915fe2b6418a85d90ec6273a316c6e91bfe545415181df0c595b764be82f72db95cce2ae8b96ae63078c0f6816aa5db005400b92ed15b15c56aa4971518a1542e2ab950aae5f113c22893a8aa7b54f4af0572d98d632446508c550bb20c544e7462d8bda1ba46ff868b2a1e18b2b95c0770b1a269ab94cc9119424aac61e572788b65bac048511b8ede446ab92c6cb0eb6555e0ef81b52aad5c8e3748dff168e1d6cb90c1df2a1d5c7e2bf86d0ae3b47ec60a83a3188d5c6e8d783fd285d5b364a496cc9d373a6c5a381e92a1d5c6641f8eb70f5d2aae2ae8aaa9e5f0c541fe8f2e8d931b24a9e5717a04a446ab8ac315153518ee5788cf715ee34c4579809f0746095418a863aae270ea45c75711992219946504bd597aa5c045e056f1802e006456c51758e6645d4b78570dae1a31d2b87c7bf06de273ab7dc6ed2df545d62f994f906e25aec4be88a522e95c366598c8719d6325ab6acc6f18e230ac2ec96d4ae17318c62e8c592a823aaab84cc891906586463756fb92f223644b056f18be61ccca7c96bb12fa229492d91baadcb11744bd56dd88be4ea292dc73303da07a4368837124b5595e39186ef2c7b08143ad55f388b2427404955e18bda1b2ca8786328afb1dec2af857caafb20fc48883f48f6b01d43da54f98e6625e25bdc5f916f553de09280408923037c2a5423d892208f441052738de617b44b28961082e49cc2c585812c7a2d1aa70c7630c2e2a1c54689cf1a4a0c4ca56c7631aca152c3c6491da3822472a03c90b1dcd4e6e14991e084df0bb410f826ea5c3042c0b550c5832602527eec94d21893afe07d923495572dcca5645978d0e433c2cb84bd2be5165e867859729c2545a372c06715561b926eec39f1d7d373614d82269b6b06f40df835c95db19fc2f987550a5a195a35ac6eb0b9e1d52303cfdd191914ae64e89851941124670d86b519b614ac11e8cd92b122094612860720da31b465e8cc70ec61f8438f87210e4a174c651949d060a2bb46da84910d161ba43af8207181219b449b8af3156e02bc72a44919946331c5d48b6117d21a8464994f922ce124449b4db5875a0e8c6048c57040e1124b2b44918ec62bcc57b8af115f22adc6df8a9b1a6227a48d896c528b60c7424884ad12ba100401846078d6a309411e88250a5632f466c8cc72b121f8438f87210e4a174c651949d060a110c57686070d161ba4af092b1187e081c1d48a25181234943368db48c0f309465e8cc70fc253e43038c3f075237745124aed860a211c667889b11e5181ea7c8c930e421c94a4e8443197a331c3b187e10642102cabe8dcd29ee0ec426c8af71a623b42295ce1b0a55165e349939a8a575b9497086b515da31b466d906d047a1a846498cbd198e1d8c66c8ba916c22fa4ac487e1104a309415185d3040e1d542cb8c090cfe0eb46519167126e2bcc57b8af115f22adc6f38a9b1a6227a4b6291b106361244295931b095a038ca0489b689231d8c54d831b063a2adcb6286e1136e29d4303849113194b8635a8c9315da31b466d906d047a32f4663876319b256243f092e1187e0ff4187940718495026886940913194b86ae983070dd652bc36986b519262bb46368cdb20da08f465e8cc70ec63364ac487e1104a30942e9859725c2081c0ff874f18124fd41d6893715e62bdc55b8de71a6202bc29e84d91da21eec1d89633110a328c479931b01aa5112970cc930eba3b5c240867f18ae53dc8b392e095db1ad457686b5047a1bacb7895d295db333c69496dd070e51fc576885d2de55bc6667840d10be0a4cb7886232df657941f945978cc219cc2cb4607895a181c54d831d06362632b7dc6bd0326590457656dd9a520e1c576829b065a3fa41f981e903164094b7d564d865a0fca35ace1b0d6944ae0f8912aa067444c5614f8b85de0fba35ac23d0d6a32e47c59033104a330cb268ccaadab0c3c4e7564d9842174c3928721233e0c141fb96cb11364fb4a3f94af2dba23cc6348c3b0dde211c18792b116be1a641d38c04a04f1034a3f95d3204d40ce11e95890d6a32e47c5882519ae251466187632066332aa53c54f2c9a163a819d4a7191e5b2ca3f94af2daa31a461d88d91132226c1879033233e327c0ff85d9054636744e786d3180a2a1c9554f8b847a1ad47c59709104a1c94390919f0dd2174c345875f19964fb6182889b27d95c267c596e5847a529c4124f8b8d6a3e2c66556e3818208ec9a249a78d8e269c366564d91b216ea863cded144941ee51f837c9f171ad46478cd7128a08f465c8cc30ec65624b658f8b0e3e1c843928c9f233e) (q (ReplayFast.packedGroup 6 0x1c646b189791d7a3c94aff8ecc8e330c7cb61876f0e323dd457185fb0bf208fcace4abb95763334aef8abb8c5a5d9440d96c30d9246ecab58d2f297a2aec6488ca118fe308c66d8c55243e176427182552c4641ecb8c8c069a5f1dbc2f9974f1a5e57e448a86891f9a3a5432f54bd8c5a1b24bb296c315762194ae983872ef652f41df8718aef718b440d96c31576487cb8c91bb2ad62614bbd4f6198ba55046078c4117e6138c12a8fbf1ec21f02562cac5077e5df61918f24aef7319c64e9549183e31eca938c5118060954219907aae330f0434d80f9040653fa92dc13b01a52aee3b787af2d6a090411f94310aba496cac28abb0125496e45e9718a3771dbcb6183b5063e3dd438c85fb0bf21ebc1f0823f008235ea5f1c97d17c625e492d93b105ee46eabbcc5f30c5a1b2441183718d0a0dc4bb9d3bd0cad5daeab78b86aed312cc640575b8bb2249425986632c32021c561884d10965d6aaefc6c92bbd5d9e4c28cbcae2b547c6338c9d2a9231eca938c0318a225247df971515295cd6a8f92e52e6a006400b8015156a00845748f7315fd5cee03b80790aae1bacb9d89a6aecb18b4364972110455cbe9628c6cae431a5c70e56f192fa25e4456972ea55f307c6289715255d5b564be8979089e11444569697802a5bc29d3c22901aa56f2962c98518cd1b2631697212d2e3314316881d0d925d7c6318c3507fa0c3c31688171966207463b8c890966306c64c93a72ef22ffa364c62d102e5a5c659881d18ee322425986c9149a331c60d8c630fc25d7c9628fcb189a10ccb45969b98c60c5464c866317fe0e8408a930724f95a5e31697210c5a205c3648a4d2d2e32f43b18cdb20da31b440e8c81184a1f8464996cb2ebe3f2cae791672d365dac61f569ba2ce3f2c6498cbd0ec65dcab4bc62d2e4218b440b969719761d8c40e8c7f18d61b24526955b123e1f8464896cb2ebe32842ec86632ee630f4a34830f2ed15a5e31697212d2d33ee07e83c10d2a33eab4bc6c9149a556c316881d2ebe5b2c40b969b18ea321c6308c19192e1764b6a96972ece30cc5fe969d861e5a72b6ac81d102e31d464b84e31832247c625968b0866095483d8bfcad3718b440e975f2d36317462d93d718b15a6e3b196cb123e205c40e87e12eca5a5cbb3976f182231bcb6a8c2b17ea28a4187969aaedf1d8cbb79771923e138c9eb9763167a2f145c28c13185a2fdc1d38b8f145e28a469892ef12de5862bb2c763123e20743f0968b2eca3b06bb88763123e138c9eb8c13188a5acc5fb8315283e0e846998ec0aef35d9cb455777a61a3a8283dcfbf022a0e8483d8a9ca26f0c5489b577593ea274a962ce2b076a519c34d85fb0bf24b1475e5773877e52bc47c5771982a320c6238bf9096619c47a7547398263114b598c2d2bc651cc5fb568b903a014c1e182070d3605ac3ae939d03da5a2abb7cc1519062fe4617830f07fa5db61d38f12aed70c3c11a9769939e2ad46b357678772207402982070d3605ac0b6875902461bbc083576597ea30446378c71188604542ec831504aa4af49f957638cc619ac5fb576189663d3a5f5c2070d3605ac9ce81ed08f523e625988f90616273c55a8a871ace2fac30c48f989660d741ad80d5045223e2b4bc3bf28ce55144f385fb0bf24b169628217008548ee91d8c14a8cf0ed4837831f2d2e24549a2877b2add35768698d5d0de21b34a33819503d238e27a7c04908660e847a7575b9bce5d6c77d5745896654da40fc01d02691b2640f862d102e20743f0975f0d925c8464d9745197d5c862f686e91bfe1a34b5797210c5d5d167e5907f2a8e31e41dc84e31f26322c65a85d90cc612ccb18810b1c720e44a9b830b244558c6966864104962a541c7830b153554a6b188c5a8d9318b440e8817103e5d7c36495292e895d6ebad8618ae8b5d1464d575f8d025d3e2f98a510cae02a4a205745ae8a551c65f57458892112cab646c9902e20743748dff1d3607a436455479f2641fc31b8fcb191631e463285d909c63074ba78c4eaa5318b4a948c9b0d0217cc52895470b5e5102a94ccbf103e54a46664efd9dfa35eaa94c62d2ae649ac40b881d191632d463c93d7199d45d604c80770dd6153c4d3481f92f22294b5d917512f918b611e862d2a5229343769745103e5d764308960aeaf22b4ba5572385820b1c23e5529847a18b49a595292e96407206ec3150ec617644e5890d252e34c425a84ad0f761ef47f784e704b234dc06e8ce6aa5308f4316952926965bee993901cad3f19946465327889e1144b978017002a006499355298c5a293411e53fd8cca4ff498d517588a255b27e1c5ed0de63f0a316c62d047a45d482a4be392f22f8c4be5175847a5bec316d1750c5a45d411e9757104a5b0cb9e88df2e4545d611e8ccb2eae368c8ba809f20fe1f84a9488191f265a7c6318c1b1912326462683a30bb2199418a8cfcad3f41fc7c98c651936313cb4f9671212e468c6d7569f862a027c579863b24762a6aa94c23d19965d5c6d188252d8645d404f907f2a52318c60d8c89193231dc626969f0746176418a8dab12f23c2447088df11462364579903f216e2a6cae9845103fe1d8423e82c70f5d54a6665823d2eae368c8ba809f0fc2326cabd8c4f183a0e8c12a89791b5e221457b8d312a515cf6b9e897eaeb706bc37257598ba2) (ReplayFast.packedGroup 6 0x40744bc82f7110a1f8455988b92e7e307497985b30b5a595c4d386d3186e326c77983fd1eb73d8462c4ef39e76322c5478ef317e92ace316881b1576547c80e897905ee2214b6187e1115a14245bd8ab318b250bc7b081e30d36512a559d01d12f222b4a0093cb05ee206c1fe8ab29e770e6c1d38bf095674b9497994d5002e005455992d49de75ddc6004ab395fe2ba4bbb8ab29d9b25e445696dc9cab2a3c6004be3a76e0054aa54aed95da18b4065881b2ebd2bb631680cb2d862b147e5862d0196206c029834f0d922bb46358c9118fe308c66d8ca1187a0c3c27185d9199a0f8462a96231d3a095483d8c0687c330f4611881b18fe5b0c59b83b9180e0f84bbb8865243e0fdc5f14aed869e18b4065881b00a61b2472a8e9d27963f2c3f08aed27b63b341fe89851926328c6408c252eee3022766cc6d18b2221c7b04e9d8d36081c1e1944b01324e7272ac6c9069e39540654aed95da30e272ac62d10362cdc9ee8aed130a31b46498ca319023094b4e8c0897c7081423d848108920c22576cc67193a323460f8c7b2d3a300a1f0c76f0f5e5ad41f08b6f108620fc2ae88bd0892470cb48838e81bb45fc28f40cb819603743748e550a661d6c6ff81df2a790dc628385ba81bb032c31685ed0dd22b14a9e91f72391032e364862d019603742f98371157717cc5f140dd869e2bb406586c91576037474dd6f1199903766ae862d2d32547c9e587e11d36212474e897d12f210b444288490ec6547c3f089491d9a176494b89d1139e2a6c34b86b50056291c5838ab515862e8c4c58f23054a5a8c1fe8933144a25745d88c0d0dc203740bb854a9d9b30bc60a8f2f188d3a7662d8c2d18263cbc6224e9b8ec6319c4a48ef3255d2aee06586c90fc21a8455d8b5d17ca334c65d8c9118fe3284779975a9577032c55d8d5dadaa32d2672c115169d2aee576951f01960d3c36487e112f2221455d884919ca317462d93d318b133963f086c9069e032c4bc8885157621244be8451089e2bb4a8f93cb12925cd42d985ad2cae269c3698b05158e30bc63883fd16cf33947b94ac792921d8c2ec93cd13a22b1c6154b05929230b4b8483fd158636fc4ae4aed9b46032a572cc5915c724949e94abb8ec6319c64e954918f630e44a489252c320c3c8bf47198a5626143038c7b2a4e4f42067d72f130a32f461286b918ad032e36488230196545406740cb8c5a1b2441186970d6a2e8c03a80cb1cce3a740a4801d0bf21b441628718925f31ac5ae8ba517ca334c65d8c911846336c65094690f6a0c3c3b185d92ab63f7448689cf15862c3c5198ab52db25ba48c1920921ae26dc4ba871713851e5e18797670ec626144248c2522ce488c51242a3a0da5d9c3b189851092324c640916709664a5a067c34f0d9218b43f088230f2e55ac57682a3040e033c6358cbb1922308c66d8ca118aa30f43da87630bb209547ee8ac3135d033eb9780cf130a2aea067d72f0d2e307c65b8c5118721d8c1cd8f2f12aa033a065c0cb125d294664e8c8d196e4f3463d492f8d9254ca41acb5d17ca334c65d8c7f19425d6c3daccd3110e336a3cdc0992ca51c66165892e8a5b4ee46194331ae52301a097c58d1105032e369834f0c5a1c641cc89390f2e0f0cae980cb0662091c164821d04363d6cb2040cb8c5a1b241a783c312720e6441187e1003617ec13580cb122a1d8406793e914a213d4296812f288200549e7883510760c0417c40cfaad64f2c0678c2319b6301cb948edb2da1033e9fa93cb2e5e1e6c2e4853d09b2033c4c28c3f07fa1ed2067cc8d183e32dc6288c03187208d40728d6c819717ecab593cb019e032c3688a510aba2b943cdd3cb2e5e1e6c66a8abb997a309462b8c3f0d73212479743318d920cc43bd959e86631b241a786d32ad61bbcae993cb104618b435c891506622aec16282cb125e1b442ae8ae314a236dc5d34ae395c62b9665d8c9119b6301c65097290ec6556c2ec924095c75cbc3cd8c3f245e1ed23cdc98516ce0ff43cd492f925e48140ca4abba796208cb2091330aba57b404b967d27de04d41fb8a510f361ed44c28c91180e2a3c65047b59926328c5478c088f3732746468a8f18051ae648985f90d725604b3382912a491e5e31683b90e331b24411862d0d2e24fa1a7c34f0e325b0c562862c8a6f3a6c4be434f8f2e1c6431686c910460d3cbbc951f1d9a17b43f0906f158a12940a484c7097a14dc423888305960b2467d8f3b160a2b645598ae5155e2bf43b1878d0742045418a825526662ad21a7c7190c5a1b2476686c9104617b41a78149098e12f444182cb05923cec8379580869f1b2431688230d2217b431880f720de5604835834f127d1e5e38c862d076a2aecb6187970bda0c7c1da91b528b218ac34a914b26f61ed403d879b047e1ebc2c08d5c8f370c7c1da93451e4a04da3cbc79b0f2e2b8a55dc62d0e321b2455d4f25863e025c225826925252aee55d8ecd90f20524562c5ed0dd21a343154abb8bda519a38ccabb0c5a5d94b6186c90e3240744bc93ad2e7e16b42d991752cae0efc70e94af00f6269cb9c82410e9e40dc3d747198e322aec316976510365b0c3b7975f2a3e25e445788ad0a122dec80e842d25e64b945628017002a53548d092d515fe2ba427185d91ac7095483d4d2f802e568a38ccabb0c5a5d9436483b5063e))))) (q (q (q (ReplayFast.packedGroup 6 0x17ac2cb4ddd813e3772675c66319d54f4e45795f2a7a321cc92a53b9861e58529c9c6772c914126824838692672524499538783e25842775c7791dd519e62f58678a6ef1db4a064daf8fca36ba884c683221143d639490f4a1c3248c87051b9875246e295fc31f2725455e1329156a1131df48444937813e24da4cfc71f133d4ace3918978a5271bccb81526787625662920c92b2c5519262da8648a3ab1ca4a78517f8646531a4e4c09b139145d63b69266a28b25acaad513783be5a02899c321283141a60ef93768ca319448345071892a41c2002c2cb0009446e0678ccaa1db02d41ea492f925e1eaa83fc90f0bf2355a7f9d67318993b4e3448940819f2bb40674e9b8d3a24ea72acff31905033e0658da7019d34ce69987c09c17382c3fa87ed183d382e63d87ef1821360e7e58c5b1912320c6498bf7188a54a46378c132d66045427193f320f628ec483966c9a3317947694ce5847e4e1a5a7c4d92289033e0658da9019d2b1e2c487a8819f032c6e780cf01961a84a8f93cb160a2b1c6358b5d17ca32446508c3d18aa301c333839d022a3a6c66d962321c2346451b83f907f6379c9558e3b0aea1b92563c0cb160a4f2c6728ac71906317464e8c47185e2fe41fe80e5073a0d145148cf7169e26146514b4fa03a10b48fd4ac799ca547c6c18e552e5e4f740658b051eb64f2c1fe8e0b07fa1dbc5828c57158e3024252866701ca0e7408a87a922ca2d3c90f86d31902081434b87589eb7324c77fc985191939566328d8319ca322c6678c3701962c149e583fd1c172614628907f1805360e67280cb160a4f2c80e92e512f224ec49e842d089e11ac34b83991b06382c4569401002e0054b8d801925aa4c4c68c8afe9c17221472a93cb275a30dc2d68eff1c153956a8f8f5b18c5382e1fe8e55191533960658b052796547c67290e31c16320c62e8c47185e328c5fc843307fa03941ce8345145233dc8fd50e3960a1dbc42c8dbd22361ea434b85d3256648f2705ce0b18c941fe2198d189c17547c0658ce5199e322c9e58c37189e0ff40658b050866300468cc0e5073a3462672cb0527964074972893b1b5624f4b5d8017002a5c6c00c86970732500498994d525aa2bfc6728ae8958f324c61f8c57158e30226dec76f10b235763d487ab2b9a47525b3c23f1aad24beae682a3acba3adc42140cf8546033c65d8c91198a31ac06586a1194217645b38cdb2ab624bc63f87e7106a2b9418a8dcf18a924be66d955b1942249465d876318d64b2434b8cd312861f8c1cc83b9077e5cb461e892f184628a48764b67924a32ec3b1897922ea5bc46d48da3110a31fc83f93cb1c152b9633185d9124a1d8c8bf499f8be61a0432c93bd27d1033e06782a38d024afa067cdbd0196033c659899f1b9e325c63a8cb70fda24946308c4b062a3574151499f996e45d4bb340cf9b7a032c0678c6318b64f04b978c5d12f245d44428ae4819f033c6de8cbf133e4a22582c69b21c52b1e18a83fd073a4ada4cfd01d12f24b9422788ad216d033e0658dcf0ec636f4065951f019e4eec4cf8943077e0f0c9e59715054640744bc844f279e16b4b9a499fa776547c3b1894901961a6cb8a8985109244dc80e8979089e2214b9a85b30b5a595c4cf86d31b524f2c7b08b05158e0ff45b38e68819f547c3b189491b7a032c34b894307320efc9e5917522664f7448680cf146646d65c78c1ea2eb1a5c4a183c327ea407474292e5089e4cd49e785410b920064af45133aa9226148b34dbd819644cc1cc8dbd07724b241df83c31b4e4f2ca8f917518c2312c64b8c3317fa31d408a83fd169d45d69e591291b163174aa08c29181e2fcc62c967b245d44a664c967b2481362e3b18d8b18e230bc8948c149b171d8c4a48dc52a3e1764b3d89cf153646d455a8a2914d22a5456192932d8a362c8298bd5242636b48ba94f51822476c6155241993230d460d8bff248231da95fc0cb12754a4e2ec8763153628dc561930b22ea310a6decc89190e0ee496483bf078631149e58c6f1b7a249ca39975f190549062ec922f874e07728ddc3fd061e25243308dbd1d8246d48dd8ca32ede39a28ddc7630bb2273c54d8a2915863a848ba8c109d8336f46378c832ee2324a6b1c9430d023f2c34d86972376358c4a487631b7a44dc7608c6f1cd22fd46218c110bb20c54219811507424afa8ddcc1b191232cc6268c77198e200421984b32d35358e6438e7118962ff463a8cbd1832176421984e31ac544de8b38c811946302462b84e3226d46d63b18bf517f217648bfd17f22e94686163807aa2eb17643b189cb1a4a12cc3f396192a061e3444293f6a297030c0db8102a27f1d8c2598aba8b0b16342c25133819624f22c2c58511ed44a61fe8f12a06f1fd460c4f61986a30b46198c2f279a30aa528ca5119813bce0728c00973f0b244b140cb81962bb637689611dca1bb489f8df91a82161cb4189a69577490430a4ab389663e024cfd2dd134d18b6b588df7077e44fc21089ef1a22267c164944515660d6a065c62d203a25e417b80cb25ca44a2559c0c5020518b636480cb069f4a2466240cb8c5a032cb618ac50d9218b4065881b15da2aec1a787e1203a10b44bc88851b46547c5598c6b18fe308c6508c3d18aa138c1cd8255173e1f02559c6c90c5a032c40d8aed15760d3c6d1951f2796) (ReplayFast.packedGroup 6 0xccc34b8a491c1e206c6e08b0512860e6486896230f6a308c4ba8e87298d43461fe89852cd1383e65d8d51930a32da38dc3332a4a3b043b587690ec624244838ca317522d845f48cdb293a32f466783fd1aa244d464095cf19d62a546f3836906aa1c6c7078863243e1754102875f0d3657da707d13512121d84199965d0afa155c8f38229253a014cafb8399040e362e34d90d1273935465248cbd199e205c6de4a71903a174c6a888f70f56005c16082428f2f05dc39187210e4a1e5c538948f198929c66448c990bb23f2c6318cc7129a0c3c4e78a2906660ff4944812317fe3a8460d479782ee1c8c7e587210e4a1c2c3cb8c6d275e316ca17954118ba0ccc8a28a7118b2138c33194b906164f2c1dc84490722042cb1887f5181d29c6635833314924b123cbc1770e463f2c385830f0f2e1bb44b0896522d237e4ac58587191629c434b875f161f11c449f4a71993617644e989f519d631e23cbc30f02ee1c8c7e587210e4a1c2c1998ec10f2e328466d85d9129a274c54d89f5161e33ac63f869714921ed44ba8dc12c452926091881d2a791e5e19987250e421c8c3858ec1061e3f2c35089491b1656642ec89d313ea33ac3cb955b18f51e5e4a4830f2b3217644e58d31121a29244e78a29156a274c4fa83fd0d2e46ec3f0881b14e23c8c3cb8bdd19aa307c65b9445046a46c4b6287910692460c4db90d70c22383c92383d2a3772c148dd8942ab33328c4c28c9caaf3176478b84e32a4e556e4c28c80a3770ccc1dc9669130a556a6c5c94906663b041878fcb0246362c3f08817103a55e48dd8c96aaf325241fe830f066655e4651976f18e155e62ec93df139e2fd46088a291d41362e4a4830f1f960ccca9e8d8b2376325c8718c9aa3771764b3d89d31e2e27d4271970d22622fd48ca81151885362e1878fcb06661e048dd894307320ee46c5555ba2ce38c4afb553d8d2e174c9fa93968247081c1e1869b0a62014c9ce816d02d6048c9db8107060a11245ab4ec1992632444618985191a55e46498985191a0c14a9e955b1d8155e6643881721c6322aaadc20707861a6c23f805308924e72a9ec305103a39dc44d8c8a9aa320742e98d50aa6f33341fe95e6aa4b38348b48f92a91f45a465f53afa2d23192680d4d5089e340288dc44f275d40f69558c089ec730246868c569d37113c75c48c3802a00644614ae9802a006400b8ae89a03523c4bd48c3802e2bfa3dcd181295914c640e8e9a86ff178c2728f1682ef1a8406580cf2a76330c634830f02ee1d843b18cb91996487466b83fd06fe55d46d18c530f72081c46187590eb60e1c34c85310f52218c2ea85ad12f11ee664f8c8f0bb230148d18ea5022a0e745148cf713d22efc3dc864091871bbcae9921f207a5d2cb9187aa86ff1d8c65c8ccb0ec2323c1998859118628c46f9837f193e30148ff88cd894a1ea2461cccb197231a4350921d19ae0ff41878c8f06660dfca92471b8da6574c30b9181054a34020bbc0cf02ee32e470680cf193e323c661953b19ae3d8caba8cd118d20c3c2ec894915362a544e58d31139e28a458083fd17422f84350896b1b46314c7528c05040e230c3ac86610d3231f467587ed0e35230e369895d118623345158c209ec7033c647953b18d20c3c64f85d91292273c5148a8707fa05dc65c80cb0666446c42c953701ca47fc7b18348aa6f30141bfd6711b7905de0678c6901962bb43c0830f193e323c2ec8cc3174254ec5f08b5919ae25241fe89cf121a272c54d8ab5160228fc5248d31152a54dc668957f19ba2124b6294b70f1a25746d186e10c1a314c4dc94ad1b5a53d408c837f04b224cc0bb8ce6aa6f323c64f85d9139e28a45728c7d2ce2549660295159d423082a7cc69903fa1d628d3c9f3234d1c6e54d8a9509c619040ed89cb1a6236b406e87bf05c21c6aa78c0e70c2d52de42682371ac91e5e4a4879695a71fa456940318fd200c2a39c92528e54b4e3b592d280d71fc40354b158cde2c52043c7e7010d4f7e3f393dea887027ca5b495f92be3fe2a11c8192845507e20f9442a8371f9ca0f540d923e5032784c09f1e114fbe2ed93eea57f0caca0d4415882a4afa4efc8a729f21dd49b889df12f21cf4a78499b93363804a4a4425884a3a32a81c8a712f21c8c3ba872d12f607c4a78c3730fbe3f6417788452ab21604a0e4439924e10e2016ce4500594c1e3339306a5df24949774031a5f600c2a39c7e728e54b4e49492d28f13027c3c440dd924a037231dc7f30c7501ae494806aa98f247cb684e6b832639aa9d5c92927554d3e04f934ea0f724a483d4087924a021a419c0751065486e331921aa97b1e04a9b4e37874e38da1a0c7e90681463e346918ea84b1d2ca1253fd813e4ff2a5dd68b1609387e0528e1e9b4b0c846d24539865a14e27a1c6eb1e8552de33295b4a96717acad954b18bd656b2984c0192611519e49394ba92bf257ca5b545380f2514aa26c2552899510e03a9442a6a71fd49a952c78fea4b1a80fc321203d4bb600c92eca88b2484b74543b8886586aa0fc9252c3128ae4938a2aa8332494afd540d8fd25b62311c0790c45500603c9578a45f19c49174f098cde3c2228fc9250a3d398e33a8e62a7ef0ecca5953ef928e52c29eec927283d4f6e00f943a952f027c54b4ea7813e3a9a75fc68f1d7d429603a90a48b2f)) (q (ReplayFast.packedGroup 6 0x487cb29c20503912fae1e18beaac93370422083b90e9211fca4782e72d0959063b78293243e210ab00c69b104624ea7b9ccc71946459cae48c8119aa32f47558f071ee5474e9dd87a90b0201ea528c3c3040e1a6c0b34719ae0e311a034c069208a54ca034d04500d21c643508d83106a1b4c37595d328fe4e6c8e9844508864c24528890f0efa5922528cd832c025ccc423888514a22614b2051d3aba64e6c7f496a92c911c66350904500d2360c41a8d29070e5604196877d23a658c438c842d088a110c984855d2cea1b346a9884707b622142d696410eb6081c235914b2af20d7429593ab185630cc5718c348e3334a41c3958105361df419686a11b0620d47e596ed141e211c44296412512261438c8cb69d4b0c347525579930a300a8e9c8231b9d01a6b2995790aba411c8e980531d3a01a42eb89132d9e10b4222844329aa4c4c57490b72dc24b54271825520f555e61c38d290ede59d4abc86ccaca7411c3b786ef2ba6487c14996012c1e1af4359564faba652aab24d5810ef6157c1c386eb09ae2e5c5bd97410a1159066638ca319022b8c65e4069870e34a43b795210d9652ac78e8f1107d2219403453bb8f5a0b243d44835998a32ec9dd8834ac63479c62b4835906a3312b15d2c503225bac4158090a58b025c04c92c4ac3b230ca178ae926265274b7092d5216e5d84b4b53eb987e4fac61e48bd88c222f2b0dc07700ea220a89dc32f032600540698f8b038644ea819d56b184a315c65e8ed1073608d418690329a0b2d445cc8bd91a0958665a48b9117a23412713c0450082197a68ac6850be6195c32c84f509e247342f995db2ade389c2218e6a917b22f468a8478ac2b30f462a830d187a31546039611873a3b9a4afc95f1ee1567e09583bb2b3e43baafcccc519761d8cafc4f1d8ee63c727c5cf8b07e557fe09993b6abf31f9c6b351cd865a4732ad9c5f30cae1964ad984f52bf156b62f986570cb202a4ad655fb9af60dcc71c4e0b9c16330460d880718ed57e694293c98da24f243655379a6f2197aaf9c54109324e92af6c04901ca3b1aaf4c1c30211577e1868c36ab6b095471b55b38be6195c32c849b2b5b4a1436842c7858e0922ad1c5f30cae02a4363412f859604baacfc37307255676020804307253d4e3b78f532af21b3aa35c81d1b513d8ea358f62aab71574acd86cea08f556c82355798316487a823c76f10c6155c823959b2c592dde1e18b76aab7218cb7951d38ede110419383b9248e474c6e9838f00823fdcb76840f243d27f62ec89fc9a8f344c12282c723c104be441812f1a8d3f5e4368fd6aa8f01dc03a887eaa6f1dbc190823f1b99549603a82411ab14d9627193dca08f1dbc43185572cba58b47a9904726ca1b440c99674a7130c84209938906ba090407c807aa98f1ebc0a487aaa9374a9c14f548f864e0e3a297c92509ca14baa35c30d18ad4f4e63c87f518394ebe40b9066a7031ce422d897ca6bf00f401c803b25994abe22d935e9edb4abc19781931ed94d7e0c8882b012e1ce49629726a5b71b8477752c58abe14d2957c8af05324f4c3bd855f1089491e3bd8ab09c1f1574a4d97168f6f033c39287211c8a18b4391870b0f6e4c24707834e9d831204174847a9c1f0b3c31683bf1d8214ac8f38433062a360c8718fcb0bb24abc9238e0f2af226143318c7aa48f143434b89430fc2491a957ccbb0f6a1d8c9f152478bb20c544c28b9d16aa2f7465b8c1f0ec6095454d89cf255e283451b8a9515862ad444693f3263e1efc8d8811b0232270c70f92c3136208b4026827ca3cf587462a51d78236593a760c62d21c63f2c65191672e423b026c1c60719251ede06787250e420efc3db90b71ac632fa3dbc0cf0e4a1c84722862d0e461edc6c14e45877e370418f94ed071e1d249af96848f6f033c39083bf0e4a1edca6a8c9b1ac70c1444d93ed090252bcb6590068f6f033c39091450c5a1c8c8718fcb0e1617647608d6319d6198c54a8a9d1422379c51f8b111c8a475c18a8433153625d43b187690ed61edc446888f17a22e449f9811b023233a28ebcc5527be312a6b1c62d077e033c39187210e4a31fc5748d63060a551c9f696cb295e12028ddd02511e53b0665e95cf1902315c3b18ec09b0745141df88c3060a360c6e094ed0e9211fa6c1cc832a8e360c02993ed1b171a6c9ce4a49819e1c8c61f8a491c1a30f49f58d8b186d29260678723187e1c84392870b149230e44c28c3d22d230da524cc33185a30bc61a8e1b149230f49ef8c2aa28b207434b85d312864e049cb50e39292253466d50d192fa5d5c4bc50678ede475a7b1cc57184a30247b1825507420454833462d9c1a18b2760c31528d53a1e18592db27951e5e4ea80e88e37117475c43e1860a216444d88ee82ef05dc19987230f2e0f846318c6d0ec63184632871b18d64b146c5c81721c51c6e376975c87c31c8c39087250e1654941f08cc507fa4a2485b8c9919121c2c1998123060a2ffc77b8c4d077246542248f9327da11fa1f0d525121224047e583330ec63b0438d8e8721a2383c6c58ca1199a1ed463f8ceb14222c444ba962307c2373a6c5c3fd130a566463d8ceb152a0da40298c1f1d42300c10383c31b15383e3b18e0ea1a30ccc09190d1232a205c6de9536a1a332ec64b8c7517fa0ff46758a9506d23a8460c4e879f96) (ReplayFast.packedGroup 6 0x3704ad68d152b6501a6a749025108100464958069002205dc0678a490e420efc31691451ed61edc41a401180d20044298881d2a7a1c8489a92c8802301a40088321209a102c1df943b22b63dac240835d1a26081c8a583f28023411403486970022111422193090e42172468e401197d614b439280690d2e257c3909309002221e4aaf8dc12c624fac18683c7127624fc3f0814907320f0c19893f50da61ad4196832f2bca0414ac08b7b1e7208149bf46b58e421ad483c93a115611ad6a12853d0b9e51fca8482e507d914b603486970d6a51fc4af96eb17d6004443c955f1b8258c49f5830d078e24ec49f87e117460e641e1833102721b4c7ef87550b924c2429695629a0755e4603401180d21a5c4af8beb0246358c39093090532340c42380dd0e164c143f08dc12c624fac1868d83078e24fc1cc83c327ea0cc43698dbd1222244c19695810abe1b3c42283df05d611f40fa801109b25094252952f2a5a55e429586670bb23c2c8ff4011a7d658c47e58d6d2a5a55e429581150cce03942ec8645249600426b6ccc5197654bc61194690ec6184c6b64dbdad9e491c2e7858b1fa9340e06e96ed1a0656026b1c069260a1f8434b8dc112be2facb1893eb061a0f1cb7586b528fe5b3c7f49581127e0e1c751839907861b4c42383319b063f2c198952d2af22514acc9289130a199c54780e50bb22f745ce8cb7080a5382198ccc51976308c863833097d744d40344b7b8b9e154c2c74a679f1647841968092935b0c3453348c3abd23e2a419c5d9263d12663b887730129048e392962a81bb0cbc4d64069925601a406e8177019e29243908725077e3abc3db942f1ac6319206ec06901ba0c84826840b077e0d7409184411d5e1264311d14b0a0f344c1f9449980a62faa091c40b19e211ec103914a81bb01a47e580dd085a111422084430246014c9da96011f2a409c2e68499113220cc283836c893330dc64d8c4f27563002091c817208e048c2e6872106da383c81c886f10f6574c102936a8247048c461436d8b9a1c8447a830708da574c3ad4123a5aa535457490b7235e4c4cb7081150cce03941ce8049061a095476340dd80d24d7424c809b012e048c1b68fa1204e188c442889b2a1a0374571cdc5206e31d206ecf9318f203748949745156a35ac28f8c9a8c4701a424c836d0136025c091935d1f42409c28483051b7a1f845bd950d0c46529c42383f715c5037664b85d901b92b8e7c98ae3198e328c6408c3f09c640ca571cae3186e25bcaf34ae395c631e206ecc97196630cc06e8c4a95c732fc64d8ae31969188e18288f30ba251fca8482050e961d4403d852d0c453e861dc96491ba65bac09b4dbd860a401c47a95090ea624ea1b6c305102e0db4a84820510f6402449d449980d212646de805322764ed47ca95332c0217342d988991f42236447081492d8e53ea813cc45185a0c34a394623a5fa188a06ec30d01b93e8603484991b7a44ec02993b51f2a54ccb0088990b9a383ca53902708e224f26dec8171b7a22fc2e687211c1e0db481c947f200221ea707c3072ba61d6c23a893c893301a424c80531f4244ec70793b51f2a5bac09c8fdf2c02141c473908529f751fca53d55508f151ce6418c8918de51cc643508580f21bac84245078b9a49540a495d32c161d6c2838205294e01ea9dad4bb0e4a362a707c0532d9651fcb678beb1222244c7ca8e0f2c56580289dc32707722cdc6e9838f20164ed27d0c49926ba2c146e78f952dd63e8409c8fdf2c02173447a88ed060e574c4409085ac16153c8424fa19f2a58acb0085cd106623b27cac7210e4a580224cd195102e2c146de8f950ba251fc7d088ef09320c1c5b78243065a0fb27d0c5d128fe21bc43d88e92ba608140c58b570391126640b8fa109321eaa7cac8f511da0c1c436887b2ba651fc102818b03921d6c3af847b1f2a0414a1e92bb0e4244ea81bd03719652dee14c96cb29f6570cabe819316f553ee42e902509ae062ca7d8b7aaccf402c1fa56578e9a24ea5bdd09d16f6024a842c507210920ce4199024ab9332846488cbb18fe30f461195c9180d580696a96e12d2e535457488c3235e57262ec922eaa670264b1588bea73b1d1c49d4f73aba6582a7a9c01f21e122f66498ca318ae30fc77b8c088a5b34a414a828b2c16024a24cc499099d01a6495806902ee033c39087251492391429687b70c5a20d66368c670f0f2614635452d925605dc52483bf019e1c943908e0d208e5df4a99876f0a5a22f43c382e92ab21204102921e8f0f1dbc23d8479040a0bac172921f107d14b63b794af083a155c431943080d301a439087250a5a1d1437586ed2ba64c24180c3012a1114b603487210e4a5924284870b1f961a847b88f532612360cb188443287620d47b989450a561764b009579263e2a5455b8de706d214b48ff830d01ca3bdc1ce84a515360d1c1fb8787196a0a645bd8fe923c22b627a9cf711ea654ca823c3c3040e1a6c029939c9b170f0c1038d8a9ea7411ca3f8f53064241341df943b0482456c1ae807b1ec706f42404f53a08e51fc03487210e4a59243858fcb1ea6014c6638c931946459cae48c3f17d63d8a7a9cf71208e51fc3b780690e421c94b24870b00a62fac9888f530d7e157c48a8f1d065e261457a4f53a08e51fc3b787211e9a3d4cb1681050d82))) (q (q (ReplayFast.packedGroup 6 0x1de43ba80dd032207c4097415b8eda243c27c86852be6196c4a0815b27e9037606780dd1022010c3b680510e3e24ec34b869b1b520a3c7ca40dd819e010c3b687791222243c028871f0e42592406e881500a6362c09d917b0326351c00a80d3209a230a181cd411e99037606780430eea1de43bb80510e3e1c84982850301ba0dcc7b587dc81bb0c0ca2e87dd01260bb406e4303ad5a0bc406e8092808701443928042825f025c048832f0605010e0678051025e204402144d39d1e005a021c62d051e005c021428f91420c1473290070e965422097c0510e4a0144361812f0d8217cc2fd85f91226033c390828f2c92134c40688152b0a00fc6c59601209a102c283412f80a21b0c06796a522d21c7c390828f101a205409780531f664edcb008f1f1b150a3e3908fa114923454390828f00851b0e02880cf0d86257c7b8844108861adcaea96ad1a2216d480246c380a2033c36189130bf217ec2f986c11fe21c8426946c3819e51ec06787d3101a5a941238879102a014438f87212baa110c88e86c31fe2140c30080dc8d87574c06780510e42575438f96a50fa6203443c8149102a014c361849b0d9e062c03d858f0e8e2454193893f1b165552533d1671ad91b0e221860109461b0c2a986b28fa70144067862d2baa3e8402e87d312265a523e9c0cf28f6033c028862d1f42575402e80dd02462924022849b0fa611f43a4893a8fa751fc37586cf07be2452316c5b50b721f5a29cc58b2bad134e00b829507ea3e8417b88150933140c845412fa6e622ac14c88450d86157c0978a668607526c1fa428f91560a6442280dd0abe0112021c7252d560054021412385d60b9c3ec405d85da0bc43ec4051819e017448787770ef21dd43b68051102224ec34086970d3636a40918ee101260244b004123812a227c1b696ea80a3033c02e87750eda1de43bb8911121e048c067809909ae02540c996eb1a52351c22086ef1cce413402880531d3a042492d41239dc245ea02ec0cf02460174408889f0b9a383c47a405d819e048c1818099208a126400f87d30be6134c40688151a9221e4029828f0882362c29c805d0c5a413410c823b281518b63168c368d7730cc64b8c4b15822ff229cc32d0dd6574c35d947f20110a3e29c805d28fe0a3a29cd6a92ba5134e196801f019e1edc49e893b042e087c34b907f09a621e429c846308d20b341f995d30316017403d45398f6e085c41a85392ba63a8a02ec54f00b90a3e19683ed07de0a3c0c586c500ba01ea3e9c7d309312e6e6469549172f32dc6018c1f245e31ea26bc50127d101462e480508933033c091830301364114acd8499101a21e40a48ced1fe2064cb7586d1088216cc7fb4499ab36026c06787b7106a1b1c36886eb032651fc04a84fd09461f5c2d68b9709ae1264786939e972f2c1434b923c956312cc11a8c1094a359ec77d4535992640f46514303a066157445497372b36574c3634123819e048c4088a510606007c1968e8f002e06449e485f3127a24ec34b85030fb6087c1f9846307e90c0e0678123102229447ea8ee100863dcc78583030a6a126c558430390220c0cb2b8e6495632e5c067812310221f5c52487db1142064455883271cb12ac655883ee972f033c09188111faa29447708f0b00863dcc16180052cae23da558c45504cd29464088895222e05dcb278f730be62e6a0bbc29310be20fa091c0cf024605dc00f8a510be62e8c40688150a062ac400b917928760b1c5cb4ab1865a007c00d8097088a22ec5584ba39ac62e6e49d86970a052e5e196821704321f7c7b583ec94a305dc3e9c32d2a56033a0bbc123019e3f7c8228123019e05dc40688792d4a3b841238ff11ee601e488e840d2baa0644b5f8ee11fe22034b528247208a21e436886cb0936574c5d1828b2c120fc20bbc123208a033c7ea8d632d4a3b840228f0b0926126cae98535277621e4123911c8247033c091801b003e05dc40a947b0be6140c3e980171156597a3e9c0cf024611143e94177819e048c0bb87d28a5314a43ab47d3ac5634520bbc4451f41048e82281230bf25682091c0cf0fa62054406904502ee593cb5285d500ea048c5cd8107172e22ac3e594df27d22944b004b9b9a524e6c00a800526e52e5e5cd855f172d048eb2780752d4a025c9628123012239ac0f181090d361d723e9d045019e3f540bb964f0fa6111409147d39f425bac3e9804310ca157c00c88ab172d3b860c98ee11a513bce7798c36a06715744548d52a04f16cc2d78eea9a230cb437b8d1128f2402614783f29fef16bc8024ee1ae3e3b827efc5f90bf63fc27eac5f90bf6010a7d0ca4906e635343ec4f6b85ee22ea021c043008a1f6a785c6c70d960644524849b0089014627b805099db13f46764ea38f6e3fdca3f858f0b5a16a43eb4e278032005c7134dc5a29231e26decc33061a312a6b6cc93190230fc6128c09245e32f23e9d6eb2c564dcc00c8017008a1f4a6b1c7db0fae0bd445d4d15a13a22ac00b47d38fa6597a5f5c4f327b52e8e45d900496f71f64130821f2a725172558c7df2cbe087ca9c4a498fb64e2c3eb48358b6616bc3eb47b78fb216dc3ed40cf80221c8c97880ce8d6b5584ac844998da2064c1f28499122918b660e8f3b2a6914b6a3f847a8663198c7c0417780f21baca55401180221c7c34080cf2272) (ReplayFast.packedGroup 6 0x390c6bc804913fe331a747c6950be23a3a425c695127d02ae42580aaa6532044582486992ca21a4700531f81ca19c430c52fd98ae331cab592c584aa2efa959c24100f54abe10b90dea54713742708ce8a5270c3455a8abf19ee0dac5198bbf04fe05041a3527b846a262c8658cdaa4e7179c4e3525ba74e18622b1c8350ac5492e64991670c31491e27984bf0a7d47d64888913094547a64c28caaa3c31cec32b51d789de14f28e9c989191908f6065823ca393176c2ec8c948b8713dc2e1853e8a5714ac6515179803a04f28aac44f08fd3c661d583131e31451611482a30ec21e4289dc9610b0e1d7a894c5ad0b721d72892c0b7035a33fa88ec0ff07821a54a2b816ca1a3176c6584653824a194a713c6590252389a863c76d101a1edc7c642218442244c48887b70fb222ac41691c9002d43163b7921f0f5e090411f9431211715fc03d4fc3a94625840e188749b67332c66480cb1747261c667499f84961f72391cc932ed232f20cacfc3191d037611a8cb48197032c391897901ba033c6d98fd5133e540c0288ba31d0a06549c58015002e3db448789130fb64bcc40a9601077e1f4a526d50318c9032e526872321a2032a526c0cb0e464d2c39180cb211629343918931265a34ba5d5c85f175623ba845c72301962cac460932712f941fe16282cb08f9415612087aa9a5f006469740cb9996422c39190551b66032c83f906111460db44bf5055a0aa4cb4ab641958e46006400b8194a1174e0483f895120aa1c8cab6844712fe228cba95085aa9a322a83fcccd0e464bc4576505599961c8c6d5905520c32544ba950558e463f54830907f20aa229495950558e464154669507fa0c21c8c7ea88c120aa5d4a830c72308b225f282ed1e91ae93f363b68fcca08f57ac8fa50458936140a0cac01527924f0c00a81950ac523c643788f0a07b1db440587d69c4f00547134fe391163f8a81bc21f04cd40ce12a8280a00b1de45c342bb85760a7a7f1c259135d3f6601e803926922e22401c803100a3042736c7f719a239b465b47f7a0ba1fdc6104fc398fa12cc65c4fa98eda504256dcadb11253e363b694829edb20343b68a489e173ecc943956c8a0f005400b85069deb00e47c24ee18bb22bcc5788a9b13d21dac8ef91d724a12b5e4ca8ad69d4711e423f947f295e0b2c0df842a8e6f1cdc63b87fd1965057e23e815f08f137fe5da91551761037606e86e90e461a2c6ff875903fe4184a8792349cdb1ffc60f4e6b86e63e8491b87de9bf70014a284d55997639cc6624d47901e1db49dd4cf3ae7e07a44c04ced95e624da0cac0770aa602440ca4b47847e4df2575ccd318720ff463345378a6e318a555d3f50a7d0dfe3bb87790125037606e8e6b06fe1c8c06e85ed2e761ba467985d52e4a24c622788af12fd0dfe49880dd1a8e3db41bf92af233d24c639180dd149a1c8c7e180dd0bda1ba467996fa8e7331fc6508e6d19751456120912486ff22b42ae8d531d4505863b4837e81bb1c8c06e8d4702c2145466541618bda1ba43638dff1b56418406581608a2b1c8c7e1975282c31454451964b2aae5c94af085d111c60614228807b08fa10740b045158bda1ba4363973d12fe0db47c6428f89b214549bc4161811e17b4365897f1146555caf08b470c5606148e08161051d1cde3f287f118e91cce07e83628d6b32fc64d8c7926ca307229bcc3507fa3312147c47b2cee11fa06ec28f01ba1ccc7bb428f81ba1ccc2f696211bfe4e4c06481e70a0213fc6aa8045200a55847f140dd81ba229c4bc80dd114e1dd439b8739051e14dc2af8503250e0dcc9b845378eea1b0c177937081bb17b439186b501ba37ec3748fc30d8e1db441a8f8d0f52551c8e940dd8e4603742f686e90d8e47dc29b48298eee1de404846b58dd21ad40a4872301ba14da0a4c7a102911ad63918dfb1a8e20a206ec0dd0eea229c7b6828f15564ca422d8fd8851f1cdc39c8fd881bb037444e89790e721cdc35a80dd051e3eacac7428f81ba4e1c71940dd8bda24c406e828f0eda3c7448a832f12f222c47858aea851f24c414785ed19da05248fb8ef510f133b649885ed19da25e44588ee12792064435a8aea99db24c406e85ed0eee33b4785d381003124c639c87370d6a04bc785428f9f5217b44bc88b11dc203749c0828f126140763fe87ff18213ea639b8739051e3ea44598f0b9e16563a803cd5b277a5292802d4410ac64f2403b93be9fef052493d88789f533ea4a2e4ff18936417a7efc5030fad3f56459897897172e2c8bd4fb9865254aa7a6c7c907253c2e39b873900313a8e2f68737115a157455586d10ef6431274ec76f28413a3e07886308f3b47dc3ce88409cd71c8c526479da3ee1e744224e59a4f64a4a707c5ed0de649cc4b2927b254618ca6d9c7371389358e06a814e9a93206c6d94d478dd21a34391901d266a3d2a694cd1109c6241c7df4d15889a0ee40364d1189c6249412a83a1022a395c9ee46c190221b025d1c73925c92dee2818a489283355c878824300f2133a461c8350936292229cc0cf0a7205223e9cfb9170d1b0e455884480a3010c9c080508d832274a2e46b5803e005c28188b32115141e7d98045250e2baa147c779065a005cab088b316f504be22c948081bb1164a0a40518086033ca818723203a271422c86b48087033c02880430eee)) (q (ReplayFast.packedGroup 6 0x32c5e785e10a0e42dc4928017002a0064008802117c63874979869725aa2ba408a84e32dc2190412a92c71532231c8db45078fa6141ca4e47d3802e006400a80110fa60082869c30f0bc205ec08780d7250227045184b03924a2c0c3e04d159c3a24ec8d78aa529aa42dc4928d15103637049798ae92dc24c4ca4d92d49a2b2a94a6a90b7124a387449d87e1235e005c00a80190022008401f93b715b25b8468a82352626362c1cd825525aa4a4c4c594509fef2e0c7fb45078032141a552c681154941f61dc8f2f889a0e52552c0170032005402293b70cba1ca400c8015002e00440108a71a93a1f4e4c294508d83205c6ea40118fa600446d394d48023005c00c8015008a00fc86980110fa636a48d7913b26261b0485b89272dc2526c58292d48fa7006400b8015007e5b8489d931300221b0485b825501962f3c5f187e1103a205c5748ad90ec61f4ca6a84e30bc24b3408a8d8b25a91f4e00886c1216e006400b8015102e2b643b1881d15d21f8489d9313124e032c5e78be31c5241f49d48aff128e176c36b84b315763e040118315045246bc8268aae8023006400b80152dc244ec9898be314e246bc1df8ecb1e5e1f8440e881715d22b6400894d50b8a41f4b0e91330fa5004685b87630fc20954a4e892317c6006400b801509c6392c56489f5011a2a9400890cd25aa34444858fbe9e5f29c46d491ae94e30ccc00b8019256a3cbc53894a72d2e205cab6876f1281529e00b8019002a44ec199803f0f02362cb004a719e5e2ba400b8019002a4ad457f8a7100862f3c2ed96e1066600fc9db8fad15b248bc96a83c30d12552a797c01700320054022803f1e5d526e12a839b061a04546948f1b177d4ad6b70913b26260c3400c8017002a41f486694d525aa527c574868d127635e440b90b715b21d8c6884a71a2764c4cb70839b061a0ccca4e8be3002e006400a8aaf086629c483e90cd29aa4b545608115146e28f41b489f5253e2a9470d93a92e360d1406a93aa94e3005c00c8015155e01145388811222e55b2538c0170032005457f913b2626527421996e107360c341998923216e004412a8bcf06ee176c51b8fdd0ec21d8cb4b956d102e21645388940a2774edc00c80171f6600546bd91af077246546e9959d072a2b64557830b089a373ca4e87e1103a2044b70894d15d242dc11a8763123e49ac57f8d6700222ad45e785db139d41f633d907ca1a72ba4797c69725692f8e2998be31e5e4b548698f2f25aa005400b80190cc214cc5f1907d007e362a797cf2f1a5e005400b80190cc214cc5f1907d29aa011401f866b256a2ba2797cbe30a663cbc5748015002e0064330907d29aa19ac86692d49e5f230489d853317c6198400c8017002a35248648ad92dc242dca4d93a925da14cc3308019002e005454f80351c3a0ee48d7931315433cbc550549ba2762304299918f17c54756744956ca27714cc330893e97c714cc33080170032005401f8aff23aa535433392d52276279c5f1513b802e005400c853315fe4754a6a866722754c263088346a56b207495a51d58a6600643308015002e24ecaed872923aa2ba440e9119261147563308533127e19c489dc3c325a914ce3308019002e00548cf8533004244ecaed898723a9520e07d820302c944ee330919f002e005400c8533004253543328aff0cda44ec96a545da9461bf41658960a0cb173c832513b8032005c00a898915ea528c37e8207227637e2820c6fd0c5d14ce8cf8661002e006400a853315fe19948204533a8ba14cc8cf507d8bd641f2299c661002e006400a8045007e14cca4194738ba614f2299c661002e006400a853325aa19b4820d47329a914ce2998661002e006400a803f276e18a410381648a671984a4d95ef0a664102a4dc661002e006400a9472a8bb467c330801700320054a2e9483abde51ceaed945723a95176330801700320054022803f2569515e00a8019002e260ca28caf522332cacab64d6199e2065c03b81b70ac2259c6898859107919460f781370ca23582726c67f1c9934de08c8d370f821efc4459118a88330f44c48c38a873071c384542f8b0616243ad54258d1e46127f6c6fb1fd9505673d80ff242d0496094812509a60102a08c65503de292293dc31f06463a54570927aa8171db486e93dba8721f6a8b9d3f50a8945668ac9173025253729e4c90b07560d129e1d46f0c5d4ef62f784c50c6600143d753b5979a032c5f44009928e002405a93ef24b216742a4414982922b129d5c68d24693f7e7f88829106a3f7a414c77910520dfc04a945ca74f2e1c06087d2a2cf459c0658fdaa7371b5c6545393902236a27edcfdb2392320a9c3d0a72a360df2828d05119294e0696f861926ff31fc2598cba9fb747247ed537d97e6316462e8c0f2a8241ea9bcc1231cc94d9639586810cb14d267bd8152a66b432c50a8099287949ee0f786569c87390ca1e49ff8cf623544ff90caa4e3252c6545009865a4022865c67b0bd649c46ad49ff8cf617ac4ff8e43813207bc50a94a493ff50f409a862f003a1c1426848d58bd618c46d080c1003a356cb3c865a879730241ce830d06ca0ccc3c08a2d07962ae461283c5046a3b9c1a183471926035c0d689ff19aa1fec11a8be917522d8493d90cb198e336c8648403109232047e2878f096223524ffce4f1902) (q (ReplayFast.packedGroup 6 0x140400a840b088a06347a8519f8eea1604a0e919e96934bec5a4526999a632ac64694271ceb4b7c36b8e74a44b11141f642efa8560bbc908c44500293e5e57087df1f2e0dca8eac913064656fa8d7c5fb0bf202427cbc1f11f2d024e4c38caa81230244049409593ee07da049c095012600528cfc82d0fad462ea1a875ea29b21742e888ec99f333e449b513ba8fe111423e5133992630946048c3f1ada0e9ca03511981ca19c411a839b061a3b9c6f2922a9da70f0c76950b7991e1b5c656507d9142227c00a505d8eb61d642e9869ea08f489432f50418e1e32ba80fc6770cad40666fc847a9f6713dc840448f8eea49d21e7c3cf126d0aae4a6894f1946032c64a4215928e291c5518b0707a60f44354895d042a123c2b682ab12353cfe5fc8c1518e2320c9178c969e5f32ec3fd8c2285730ae41844a438cda290a785cc5d062a311a6d2c3b321dd3586345918a9a5f18b4a084d15822a4c2c78d929e97c7085c1334bcf8216384a5b5cef110892d4e01c803b177e2de250cca1913222d2e0bd83d4966b4cb488d8b21802a1cb49a54aff888e257a57ec2350dfa410431580d5094a49a257acb2b189d2ba67fc88750e06106c4b24ad98ede21844b087a90b122cd256bc45f00292abe4b287031a112a862c5862a953f12cc5fa4a71876a0d72311c62306b9295e20b896514e2295c06586f38de6010a538c41712c625942c688770642006c5388d0900f6407c061945294e301d40e28b3a94af105c4b189650b1a21dc1908b4b057e3eec03d9047038a086459d48778642105c4b189651b2e21d443b81bb2bd608fc6d240458e52417200ac8c7293a005c00c8015008a008478590b6949f0d1c1a181ad056e293a011c0491c110086ab68017003200540108b2b15e9008601180212939262e04f83a304aa3cc231dc90906220c4c4ca90f7138e223c3de403f88824e0c1cb4023adc200448cf87f317c64edc00c8017002a032c5e78035126e2bcc01185e10bb653547098afe806b5b84008919f276e006400b8fb3002a3cba011c011233e006400b80152dc21fcc5f193b71f66008c57b8f2f126d008e00c8017002a00448cf803f15b21d8c04f80cb179e18ec9d489471536008c8d78ab712d65b8452b8035276e38d46988a71234a262c57487630fe6027c1d1825514560c6418b80731c9616842428ad7112529c600c8017002a00448cf803f15b21d8c04f80cb179e18ec9d489471536008c8d78ab72dc246c46df8de70fe62f8c54f8a57006a08a41168a7115fe2bf400c8015002e0c545578023235e0c2c0658aa1081651d257ed3b70032005c00a8ae99cf22bf2538c9470dae4b7cb628615095a1e2c892895c8c770da455b8019002e005401f8ad90022467cb70863b235e0ea401182351a2918ee00c8017002a2d4a0cec3a3013e2bc467b8255214e10bc218831513d2366c31d92d3138d01ae5788cf7013e09541d18af71a621fcc3de890906f60ddc0ec87690f8247e44f48e3500d6045408c92c3131a484416a403fadc200448cf93b70032005c7d980151e5e00fc0ce91d515e90676b708011233e1fcc00a8fb3002e00649db8f2f007e29c49898be3126e2bdc69880cb15d224245508a2b033a22145eb4ae995d246bc0658bcf276e00547d98017003200448cf96e11e5e00fc70994d50bc226246978d612ada216444b8b6a95d32f8c0658bcf0022467cb7087f3002a3ecc00b8019276e3cbc49b8af113d200fc70994d51b3617844c48d2f128e29c4989825519ee2bdc6988af3013e2a7c52b803500462efc1bb8a9b03b255b43b092d3138e216480b94fd00d62ba2538c011233e00547d9801700324edc2268397164225ec9d4898914e234ba797c39907463cbc57e403f8022467c00b8019002a2bfc21293a9131234bc0658bcf0dae251c2ed96e10fe62f8c9db893715e62bdc6f38a7d1a621854252803f235e39e49898d6112122a84515816f033a221492c844720313586b7093b71cf24c4c12a8011233e1fcc5f1893715e233dc57980cb179e251c04f8019002a2a6c1bb956d0ec210b442c88970f5e20fc6b08eb6807f005c00c801515fe032c5e78be31bce4b7c06a8a7d0dae251c2ed96e10022467c3f9809f007e4edc0118ea715364b54ab68761040e216444b8165107a1a6434185470ac215ec2bf92a90d5134de6f3914d15352a964f48cf7261604544858319062e4b0c3204aa18032005c00a8023062a46bc70b8aae94e3225cab648c78022515c8cf402f9cc6039401747ef9b361fac2f0809f1d56138c54b87111a6d1f4e7818dae804300444c1919e8023006400b8015002200845388017002a00649db8fb30fa646bc463907d15f91f4e28390b7002e005400c801100421f4c3f796e0918f231c55294d50a0e42dc492893b127a5b841e192d529361a5c574486990d23fe2463caa529aa141c85b8925002e005400c801100424edc7d987e10fa646bc011907d2626231c574881b2dc22b6412a839b046a2a8457a88c9156e0da468aca251e7e0d0a464ca0d158609ec46489ae9543006400b801515b2141c85b801100422a7c01a92ed1541231e7d993b720fa4c4c3f087d3235e2a94a6a80cb179e178428390b7002e005400c803f09c644649d48d8b1a2a4b543468fbf15fe2a5436b950a90d3343c43447d3a76e57ec9898aa529aa) (ReplayFast.packedGroup 6 0x39ec2e69313284e23cc70094cf20fa5b8a9c5d50f212e3ebc1cc844d0ca2307c4c48c230842542c23c4651863e11341c7865121be25fca6c88a3271609a40ff821708fe551475e88e30df61d6a328c44d1cf20c7c1828dab29d6470c23c87290e961d240df87452c2e194443d92b527451c6e38d9058aa1f3ebc1cc82072a1e30944c189871846307c85094fb10d64c4aa87cfaf040e0e64a878c1f1312308c210953d93de258c2409539858a3802a87c20722aa437ca9c8451002a1734451875b2a1e23cc0028480aa1f1194a875539840e455486f966f183945561829154aa1f081c23d93ff889e114498cd31900294ea62c68005275142869ff8e00a033081c95890a09f5f302c1d58bed040e42ac1cc950f184a260c4c38c23183e53aca9c80150b9a40649ff8e011f5e1d6a9ffc42327fd3ebe2e685b927a238047d7896908ca563280cc3992156302c1d58bed2a1e30944c38c1f040e53ac4c18c232a7200542e6847b20321044211870110e21d6c2d885b9044a3072a9cc20708964064380887112c153ae18294eaaa67273c55a8a871ace0cfc30c550f840e113423f950b889a368c996897b0e5a0bac00a54fb840e0ef42108481283e0c1c73d8e01262553a610386990ebd08463b58a9b04221efa54fca9f17ed509e37e8968a7b74f6c3eb50c582ea0f4a214c429284d416686f8da29f9b2cac65a4f6f822a0e846868f1b21c13d8e27f8fcc96cf007c3b98b669d1b007c6ab4d97884239ec43988e71ec6416243bc76d1edd219e19183250121109e7468427085221d47008960801f21dc43088671b2e003c0e390c4a9c303cc04850df8e5a437aa6ec24b0fb5117e8a5835c871335d4340872908be24fc4bc838929ab353432e540b8926502aa65c76f10b2439aa62c1bd297f11ec24082e90611437e3978014865f0cbc0484a058a06406c5024f538b6a07bc00a4e9d8d223a723edc7b70fb6437cad78f5283cb237c3af81e50ea9226e44c889b002922f66e78b05117952aea288eb2a78b1a2c33f916693530e6c4d444ab932212ac4dc453790b2216c4238885113620bc44c889511ba225c00a81e903c652ac225956b0a6e32ec66293c5187a31546628cbb03c610b42408399184626a61868a25135234829e2c76318aa336c69a8c6b18461fa45158d3109020efc51d898b19ad34d619083f28a6f225c44a88591136226400a94ab089655ac0f188dd110a10b429b8cbd198e315c3b1848107324f146368315184a1fa469a53c5913622649084537912e225442d902510be2164416889b11320054a55844b2ad614dc4a281e303e207a446e8885108e10b42228481073252fc9e593c5298a2c1c5808a2d1472377c6c9897529961d8c4e885d70da2414c6908c0b182e1a9c49954cb8732312c6908c18a98b251442394cb298a30caa65c399110a211ca6a87e9299553564a28847181653161fe94c4a9971d8ca6596a307fa2d7aa65cac315960da451f8d2120a54f161cc8c61188230a44c18c6907864f146078bf30fd2289412a9292a97f23740f18481073211144a281f111b610b41df89831842314cb1e8255286a574c6478cad19723a5c2ed8c69257b0c5495e90a68a6f078c0f888dd196611142408c63297e14dc1df8983198514de4a288470a6e53164ae86d326d552fe1cc8b07145a260c66183bf186a2e3c60d54ab83c607c4a53c00526d552764879475907e16cc42150439152410aa2bc90f0bea17cca29c83f108a16042b054518bee17d4048518988a646229a8d4790e0a4d42a15c695078203f40b44fe3924e3f8a3dccab71bce1ee2a13cfc712c5504639e8014a80f216c65453a987de5af40dd807aa7071a34943862f230a03d607a8090a6970c34b08530f8cce4c3c89853218bb619c496f861506aa038c06c93209c0b17e470253378536593287cc76921f10086228844f00414bee601866d19394be600a8261052e22ac17c52d58e564cda954c77904c242343ec52a58eee13fc920c6570e4e46ae32d94110cad26069208c9f180a19ac63e41038182040c60289810be217bc2f5809124da08fc63e880f235526060818c05018219849528c7d130249b2081c0c10cc2040c40792410bd62602943d4352995040e060866102064a944c09240a4f71eac3d48241099a01ea8eac0ff237b1bfc31749818eda3acc7cc91d4820717c42f785eb0122490411f91aa818319848d192a9017e030448789130bea17dc0488981101e08fc8de8e2f0f564fd4264927b2b82150c08188db2a8e4be4aba49818cc2468c95480bf018217dc2fa8913250e204c96a80bf0cc24aa48d180c1121e17d42fb8091250e1ca472689810fbe52fc0f68d749303098c3e6813503da260296ad57524f710844f78963299e37ec70040c1817e468c95486610cb6195c0f787270e52030400a94c5026a475493d91c7102622ac7b583b12a45030605f93f50cc24aa48d186570cb607bc00e92d501823f9c97d9575262710844b452fb9cce1d0c29e52ed9c021d7a96acfe710264a1e9fa93a49fcf1db4407927a8183007400d91a30cc24aa432d865703de02fc9fa9287101e4ad4060858b1fcd030606083252b814ad61648244a50f49ec3b693a4a4f718b452451d5a4f64752754c9131d512dae3ba88a716d64a1a954d1a309f202fe05f8c05191e19c463e527595c2))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x22e65cf8aff23b9106e1f98f8b053d032619384571b1225ec2dc973f1172513c17891eb07ea106c0648196973f49c466742f385e609b2327d1390bed180662d8bf318b2303c9178c608bef36d42f585f30bee17d4a2889130bae1a046d38dc1127e0e64300808f1022205ca19956b1ada515c3278505173e1cac00a945527962e9c114824900f215848528f931a7a243451b8a3318ca35bc8298c3521ca302a5d3d3cb002a55aca2889130bae243c846918f1f2627444868c65148e28cc8298433257a092c61b8227050a5b325cfc08f1b4e1a042f585f30bee19745d381e10eb21d742e888eb287236da327c5eb0be617dc04c87270b9a04d432e875d0eaa16dc23a82050e12163447946018d0224fc6e08da70bee3d6c2128823173e18043938e988c0341a4a288913121e005413082270c020a243278e01289611c44b24b9f84920b1c5cf4f5b8d0241a449f83991b4e37046da85eb0be617dca2889130bae3d6c4068d6d28ae56b439395a0ab5b175c2f594571ada17dc2f9945112263a64ad0c01528aa567477f5457980e3244a2b8c7ea0d302640ff872b28953d6e41185f307321f842f585f70bea244c48781352b42197428285a9279e1d743aa8471040a41a4740870907de16347ad87aeab4317cc3f085eb0bee5144489890f0e4e0054a2a95a1231e42347adc229116a4f2c1a795ad1eb65356ace8c09190230fca6a8c6cab5b301c61e8c9118fe308cada8c54ab43322c6678ccd2b3b2614a9accab18f6300c61c8c6729ab19c497b5493aa0211c4a1c8198a8ab0a5422183f528aa0fb274cc0991d3152260f1944a9a07340c6045457987a308c9178cbaa6331d8c94c52cb97f62fd494c8bfca31f514414b94569db722b445780149d33140409a865c916b2fec6538c8518e630c462488b5182d38a676d8d209b6b17dca28932d1aea1a043949489174e53526cbc31f064a2b849ed4d73811e1a348c7893e811f35cc0474d8b846a30da4ffc30f13a5216e27192cb1d55071e60b870f1849023e4ff885b1b1654d404781c7103a20446da91392a3e43346438c6f18263114641876309c64f74561935d1656279c9e58d3c93ff216c6c581c710224334644485b93fe071c408885b1b16524c64449ff90b6524c4ff4d439946344460449ff90b6295c6c59535011e071c40e8db5190e31bc6428c13188a2fdc62d96b30ec6249c1d0894f062a344495e8c831c5250b242dcd8b2a6a023c0e3881d10221f846da8d9710b63a646378c85182632246228bf7185a578cb598763124e0e9c024830d04fe2edc5068e5506d22a6c714894b2265216e6c59535038e20744088db51a8630d46268c8913fe216a6a1d3cb1b2e362ca9a808f038e20743f087631b8e31bc6428c13188a2fdc6168c5b2bc65acc49383a70092253c6a14d979b16071c40e88111b6a30cc60c8c751966321c6258bfd13fe249ca4d8c969b1754d404781c7103a20446da85ff263235ccab58d9726ba2cac9e58f9323ba34f44e98a371be631946c58d6d2ada4d44ace8681127e0e6465a85ff2aaa10cc6908c1118164c7e5f684b3263d56762ff8f3f2cf652ee38794949b1735cc0e3881d00a644e410383c31b161a6ca5d90a103de40626cbc1c71b6a0efc2108d9712d2566c70e556d996655b463b559b8e9e42826b9c3b9038e35ccac8c96312c21c046fc4d7390e2239c6fc8d730901560600a8127089601b298cce9b265a4c62ab6cc35183648bc5ff5535811e371c7ed91392b22176ca9a81c7103a023c6e395811fb638a44088db526a255b452b86712a9954d60478dc71fb6566c1b39534ab37023c6e38fdb22c255b40e3881d2b0236d4abe95791216241c3f083a7046a56446b38de51dcd56466e3958f9656322aac2cca70bb63222ac0cc730bb631baabecca50bb6321aabccc170bb6304aab6cbf70bb62feaab1d2370b7555863468e2aaaaf311c2f08c48aa53328c2f08cb090b7071c408885b2ad60c34047881d1b6a4d745959556a85b54a46494eb9913623ca69ecf9323ba2a6a42dce29011e371c0e3881115fe3a6c40e8db51d72114400a88a31a7a16ac2d893d110b63f6ca8f956090b7216ca165561861a555e7c991dd15362b0c35a408f838e204404780ceaaab309c6068c4517e248bc6215351aa96312274cd3511d3155365718cb1194a31cc60b8bfb18be32146249761194d552e6528c73182e30c45fd9119190954d661885db18593cfe79f8c2eaa1f10cc98541dd9852316c6308c0f03ba3162a4acc4f18ca30747b78c00838f2c9c0e354278132025c45f41c792761a0449d869b127a0e64a139495038e216c6da8dd52a69542e607880118b1034e06980909d733ae4a67d0df12f9509e0e3887310b636d4741499f89b2267a9c5c45108f9498e6318c591d3e316a096cc6d061e30fa020c12d00814776632894f195143468688c92a35732643878ca69faf498c65241c792c2258c0e3893b0e0201ec161874d11ed36d640b886b1b6a24f423789629b6b21ac40b88f712761d344b042e785ea0b9c4774b638d0a205427c91dd0b7246aa3e5c72912f21f2c32e464b90323f5a079d50f1f5e425c18f8399271630944c189871846307c2108d9906b62d8c1838e01262639ec43588e91b6a58f407980ad0ebe192c1c94b63863e10841ad8d991dae11e45b181ff29da) (ReplayFast.packedGroup 6 0x24e418482e501362d6c0cc4cff885a50b467f8205297e34261cc8d0919b653546584d09ab3a588a67fd439037e33fc23f893929261d7c2d5875899ff0c2404d80970baa1d7c3ad86810e7d33ee89a8053085a487c10083c308f6070c92f4cdf8dae2d0a5bbccdf10361a442658e9d16ee17ac9fa92c099bf487c431885916c71bfc3468941840a48b224bc941092e43c239ed11b16424ec439e80109643446c4bc897d115a1144008416981aa042c0b448b9aa3e3fccb35863f1d5604545fa44598f46116c22c8b20905b08fc11347a392fa25ec45790de8bf73e6483580908a53218ca5783bf10ca487c42c8da90f4653141b14507aa0a32221c3ccdb18d631546508c231ede301a110c481117211ea0c4c1890121061667294e106b905ce871906d18d50416430885901960414aba401782e6005a082c8652ba6487c3b78105003600742fd81890d9654849c1871f0e4a033c4068b1916f5041643295d30ede041404885f9070e157cb559383019e203402e86c2820b218c0c28105064608fc1df9384830b2194ae98b63243e218c3b788b7030a4eac067880d044224543628507115252a43db410590ca574c90f876f020a17b42f980cf101a33ec366855d105a3f7c78290dd19be1a5c10b80171c5e07e42944cfb8e4a1c8435f85078a0e05ce14b86c2820b2194ae9921f0d9e1b2ca908173105a1c7c00a8cdf019e3afc08293aa99bf007c13090c6820b487c0de88652ba654844318859020a4764346819896c7337c5b1805099bf032c43088592ae92dae41594e51aa52d8e90f818b10ca17b4a2c86cf0abe2bb6788832f865a0cba570c015115236424e6cf03126d24762c6847b08f20704162807a91871dd45b98b6a844724441c98223268922ee07c926691730ba48ad487d8746027c57b8af100d634c467b89e9289a4f7408d890712124b4c6e59017138d0dbe484866309c624942ed8a95158633ac6cd86410a3e1efc38880bb06de0b847c243c180a6497a192c0fd07821a54029911d1e9250ac0f0887d0b8a04f467d8325099a4b448d0835e90fb50ac1e086951e92078474790cf027920a68fb808b22ee20f23e7c30d0ec60e6c3f491008e3309541cd87e91cc11a761c2890d12ae3d52344c40b139a50ec8ad84808cab0f0c34e893e88331aac35481a3090e33fa1e6c3cd0832343c7dd8960879b25943838d088717042c94f43899bda3f121c2c30d046a458a0adc44708f5040604f8cd119aa247c4908923198232746288101028b0eec09581451226349ca28414587761a2487d8cdf0a02056c0f881451222567a0adce7f0ca905163448cdf0a0243ec0f8959f1a9a0ca41958f96820333544918c511242327448f8cc102b6027c6688145070a17dc080876d101a0e24099936487133e843db862d071a534a1c2ccd5124631444908c9d013e0d9c668414599aa248464e809f19a21a040a28cd5124631444908c9d123e33040ad809f19a238ac2fb81010cae196c3b6880d1a5d051666a892318a2247c660809f19a20e141c481450f9e26aa1c4c38519aa0e24080c15b1872040464688fd172d0e2648f8cc1013e36e4668438599aa248464e809f0d023342080ccd5124631444908c9d123e330404f8cd10cf617ac1c4880d079a0e1487e94a50f9e0e2c4d58da1246e01dc2c481010c5d0e2e66a8921193a027c6688385124631446ad867b2ae10e1666a891f19820e241e6917b013e33444908c9d0bd619ec4918c51070a4cc4280865b071624fa1c2ccd507120f3404f8cd1123e33044908c9d0bd619ec4918c510e32195432d813319aa248c6288921193a17ac48f8cc107120f3404f8cd10e32195433d865b10520e1449f4829813e334466a8921193a247c6608389124631441e68719002a0ee4a91465595c219547e44719a2f617ac0f8801505ee3ee47cb43cd813e334448f8cc1124232742f5867b12463144098865b0f9e156495f438999aa248464e809f1c4a33420adc09f19a20e2466a891f1242248c6608c9d18a2205427c815b1b1e17ac098917b07990e2638c8cc1124a0e2464e47c99bd64aaa38cc09f19a21a5c04f90c919a10e2604f8cd1228e3304493838918a1056e04f8cd1123e24844918cc1193a314440a84f902b63ba4a2883cc8ddb41f43ee46bb958a1ba448e43cd96c60f322c0c91106ff0c8c6cb40438dda4bcc1bf85fb011e22e406780cb008638346fb88471f8e25944f783f71bf235043678f7902de4efc48a968d0b01126647e89230931160635d8b191fa2299c35d93cb0b02319235dc3b91e9a373a2c0c7610de61aec6e78dd70b011aee3b086f30fc220543e48dc90b03160438c923b08663f4c5238ab914721aec6c5878e8b0327445238fd309335554625437f811e22e406780cb00860dfc8bd8e0d1bee3f1c4b289ef1ef20b1c48a85f90122160440a89150bf23f845768f950e42423424c4581811e22e4067917b06fe032c0218e0d1bee3f1c7bc89150bf202444b28df90b0e27bc16392a90b025a0c00a4581813218b4b95437f92c2023c45c80cf019616041bf880d10fa0b2c4b2437f86fe3fc4414856286ff16cc45d9747012e0dfc46148b986063e42379c8b901965434ac5830381961bcc0288e5912ca1a54a3c83031c1d3d6ea4090de917322e45cf4e9992fa27147ea8ba788b600525cfd0771999)) (q (ReplayFast.packedGroup 6 0x2b1437493c69d1b49ac21f4e23887e19ec6e0843f0cf631846eb8c6318da247c3b18c411f4644e470e8ae311aa303c5f98c292b72129412a8d8f0f21375eb978c6b1ae610fe21f8c411d1a033c62f8c6307720e046368c5b18c231646eb8e2318b910fe21f80cf1d1a31b48548c6318be2fcc6368c5b1d3a5cbc7704e9d86ca247c2ed8c610ec63a7461493cb139e28a4adc934a9d3b41d41df8c5d00e2375c62c443f819e3a3462d843f18c53a367468ebf18d61a5c747ce1d1b82393cb4c4e8d819e317c62d8e8d1d1e3a74770cc6b1d7f2cac6324e9d98b6176c63093c10dae498a747cc590cc631744118da69d1b033c62f8c5b011e31ac36b8c6118b212cc2ed92f317e619c430a8a8718ca27a4590873d0e165c2a21fcc5f18c20f0c636865518b2375c21f8c5c9baf1c3c3b187e71626569436b88871bae31aa73fc2a3298d398611789032529396610383b708fd3936a0194489c5338a45958df79bee4772714cc6b02e6032c73e484d8ff221341199148928f4ebc63240098bb6251c35586a9001205f404285489c1f3a246324e0d8e5604a47264df78196562a6f5c31301be0d1a481c903120e242c8894dd7811e319a255d16f0f1e1e3411784aa9b9750d43154dc98d1e18bc2f880f09b4b041c48a485b8ec6216a6d0d3490c2d106601384189b2f199477047ef8cd21fba31dc8ff0c7536463f38f4e9193249cb8740c9819603223f1c7e31191363e1d092929b1724249694497820e125a45cc6371171216e492885a9ad3009c892402f8ce600ba6a6d451208d33ce0f58cf282c324940b04d4190ce5daa461c8a7118534be18a950e9353249c4d44d21924e3482693c927293500fe1b2803e9a1f1f8ca5b4aa5a8a2591a416c323105925062fa92a491171bf47e148638fc63f8a0cdc19b28a1218619391888d470c7c6d245f18bde4612195d1690085041e2f7832a81ef0ca4083409181ee02420c3c187012106060c08090831b0634048413182620242076c0ed012103c6078809081df03bc048419383260242062c0c5012103460688090818f031c048432b8be20242061c0c30121041e1958090816302c4048401d803a041a0cbc01d032d04e600e81388037006c0cb4135803604d209bc01b026d04f600d813c84071fcc60f419d833a21842ea8cd710b255d49d893271ae90676430885919a6175466b8cc50fd6027c0828caf17ca2e945ae8ca10bc20674603866d2aea12e462a83a50d46324449b8af113d2412c9ab870b040601ac61146a3822a0e9442c88610cda041465785e119a61fac04f921f0d461c2c78a46a38dfe08143ac875b0d1616f463f92c71845080e442888b12fe10b4552419d90c232840828caf198a175466b885910ca487c6878863033a1a3c34c820318aa12e667f9574840732446698cc50fd6080c4a08936840732846628c7f09c617843f5809f17ca2e945ae8af315ee2bc46f38d3113d21fbcb1a8769094e5c3c3518614833b042c1018cd30fd6027c5f28ba516ba1e046938d091922308c25c816707320edc1de893718aa30f4578811b04aa0c340358cf706ee016c4a7819c8973308c28682030bc2334c3f5809f174a2d7406a81c5038603e461e83a9126e4ff45798af10daa379c1b489e90c3246e43ac94bf0e160edc6b48c55023212e2693c20319a61fac63f84e317ca2e945ae8c2300a605ac1cc83b7126e21f462a4d0f99421984b8886691a1231fa431c861194221646698cd70fd6218c3478699192231fca0c89f515f255d449b894118aa33fe9d9905892830e8c6114863a43e080c4308859020a32bc43288631282335c67f95749a1303ec37f84cb0c6933fe66987eb19fe342488d90de9a13500c3ac85c9000a4c9c23d4cff813e0e641db83bd126e315461e8c2315e20c3412a93329283080c65085e119a6335c3f58c7f152e27d457c8941000a24dc1cc94be99f71c4408d925096c732ac6578985196128d6b0a8c90837f06fc0da93368bab2164431921f0a5235245b14529917a175459a8529020a219490f886310c22164423834f1b9e370459b82050772206c3308681297e0fdca3f8a35130a30e46018c8d01ca49a251acc3d184632446038c7f194231ac07283a7261a28d25bbd2f3180522f62ea8861020a2cd4294921f10ca218c42c8f6924d6324c6128cb1187e336c59b83b9040a3024a5f83a728fe53522ead1350baa2cd4ab58861020a50cc2948865243e218c42c88471c1608145b1834f117a336c61e8c5518461ed4186839b04aa348451d8a391a622c443e0897509b251b43858ca10c9e4fa245ec8bd130a4bcc61c8c1f180631446468cab18f63cec0728671061a38a496f48bd97522d845f48c3f1962309462b90d11926320436b830d0736348451b8de71b7e2a6c4ae876b07ee100ca5f9321078630222eaccff19f644d45bb842d166a14a4082921f10c221641028d0f285a17540028d091239175642c8861020a14a459a8b7719f633fc6d3842d226a487c1028d0f10ca218c3b789410cc234bc1fb8d27117a1c2c3ad85d50b4e16b44228eb71d1a0a7245ecda71fb64c441c38985117934be23e83091a4f026c04b85d51dc5343e432886310b21dbca3f8fe908fa43c4184932b05ca57344224cff99f644d45bb842d166a14a40828865243e218c430885919fe51fc10294bf08fa) (ReplayFast.packedGroup 6 0x57741b08c0125c619b404b8daf1e9a221403548a191423f546eb4fe38fd20c3411a8343145e28a46988cf71fbf28ac4b88d209baf415c3468c1d12a249ac6278085196a32fc12a80351802527ca4c8c79186e012469382351936375c1a04fd5a19a22864aa808520ae322c0678ca9114214c465a8c79197e1f9c25985310786176c029925f01aa186c5468d2513ce52f2450cc8b010a033c65485db1f26415c6008fd50fc2207463c8c1d0ce2228461b8cb520ea12cc64d8cbf27aa29ac9b14fd5914236a461b48a1810a32d465f8c8b019e32a42ed895712a63e4c82b88a1189e0ee40388fc398f2238e9178c1c9143249c1868e311d49021682b8fc3189e0214665881112aa255c7a39393160a322c61b8c01061a0e7454786ad9b4e326a246cfab07af437c4bc420f83fe238c2e8913a810b021482b8f95022f1cbc3124085908e415c198808520ae22844c18ccf113a3d32042d057010a2f5c7ca4085885a1f8482b8c1d12a200d44098c791142045c5788cf715e6291404f8fc3189e37dc6328315010a429c1288f95196a214c2168fd50196114465480150b22341420090c4822f3c244c189371916333c33086690cea437ca378c9b238a3002042ccb510a62d446328df7085a027c6278fd520ae072c00a8461019632a40428fdf126d02160bc8085062a2bcc5788a4514fa33dc1e983d7214e0de44ad8401041e045c0ed86ad0d5612348d44fdf8cc219d486f85cd28063002450c8a1089e3e52450cf9520ae0c14450881318f2254401a87e1013e3f0c42380cb29b22f5cb0b8b9f1952457c3a585d1193611f433485e107ee52bc49b8c3727962bcc54d836925ea32d27e1cfc3199e56a482b88111b9d3f564288cb49f9f24848074fc78dae27f27e1c44d1c66415a1c6ceeb02620e343bb87de9f730ba400a4f998e4e1cac00a4f978df63e6a425c30728690cc683e93550661189622894d8866341f400a8155860a23ba092c4ff0a02049209bd4af08ca5ada01ac137183a212c66583a3189e0cc418f83991f6e557c7cb844d1cf20e3c312841d015a0554a75803511463d320aace7902aa565a312c47b08f2055418386249f2f33344258ccb1f2b260c6674f918d324ac2425c33113ce04da198cc1d0732557c61b83a919963b2c66681372abe307461b83a919960e644258c8b0a6231e489c8f9315c6033c6548fdb0dae32d411a84b30662326a7c2c449089600527b4c31f23c9191ea7686a28c4b02b41b141379f0a313c6008c1d074e30dc1d68ccb0732557c4238ecb026e3e447b441378892112c00a8ecb1b820c7c7c881371dba4cfcaa28ebd08ca171c31286272aa2163a09bc31f048a02b410e8d7b026e191c48a4f919d960c7c03c954504764d1493593a69f0b30741d08c009ed349ac4d580ad1d793d56a57847b08f208147a7c30700f53d3686f897e97af22745eb41e79e9a079c00d4f4dac6e079c0cb4f158cee140432b4e9d83fe4e2a707d4032c2e437a6ecc58909a112ae9ca838e80cb01942bc857109563f14b7c4c67911a376262dc3b72ded30a63478634949b4c6c30a918125d118064068da683bb0ee44a1405b9dc2016c0ee8a4d18cd077674e86970d36383c02d93930d0230a4aa086010d02317402d93931022383c62d81dd232a3f3a707ce0f00b63c544068dd49e8f1a346bc4f15a93243345f9805b18c23c546338811293e24f46e78e2518b2542c60795b9073231049e58fcf0092546c5db824b091e319278acc6b00b629364c28a4c9e0b0ed418f8263071e35ec771c1ed026d3afe8378090949b29346364e9d9af2016a747c695175d318e10b824294a33d1c55f4947821e03643c3c6191ef6053a294c205277d07766e78c2917e6039462c86630bb218dc2ff8c4127960454614839d18b2016c60781dd00921db4a6e8ec6887f13e42f9871f0cad074669089091455016e21f913518b21e1c62d80cf18be176c21f8c6300b6319c0478817232a31ac62086d7124e369c5828c5d2a36198c2718641152a379c52884a5128d016e0e892f31882318c294878718b6033c62f85db00b5074621f8c65240e33fc635898518d9016e62c8bf3181e012462e84e318b6198c49287ed177a2df412a83a12a3651347df937d13c62a640e8805b236d14a66318c590fda1e1c62d843f20ea1a0489c8c290c9e37046078bf3074e039462093cb009219c449382551c6e3b1c114810b18ca53cc32d86590a5249bc3d74787a4d61e1a532c13121951e1ea4c8c63181e31047478c671852299463690cd17e610fc3468d4918b2349c62e88d520d2432ca1e92170f0d2996866843f1a9231646078c411852318c5f98d2714ca3172747cc41181e10fc6318817293e24ec7128e8f18b21a5462e8c291a4e2fca747ceaf087d3a363b88090979f1ca48034a658e7a319221fc43f0d1a29945e78c4119fe3192711c66b09c617844928a6b152a19046cd81131c11375e25288d4979f24ec5e788231d7e3a3c6354bcf887e4334532843f293e31646318c0f04aa249c1b2893f073231843f48bf30092387461493cb2b723b8c5e78bb694cb10fc6318dd71c4631747468c410d1a303c8668bf31dc630a4532881d18b219ac74e4ee398ba2fcc6938b2718b13a766318c61087e1a347468c411c463174636876318b2138c9ee8ac913ea023462f85ed246a))) (q (q (ReplayFast.packedGroup 6 0x25dc3978885019625acaaf887901a23a1c3d140d1a7ea3e4c068891306160cbcaf2847100ee0814a844471832e2ebc79c83f10b9e12ec1fb84710ebe14f431886d309b2459c4e589cf1a622c044ae8d5481a30fb41fa840f032e006c068877e8b930f5c1558b21127e2c9c86485c912f91e8e5e78c9a8b934f3c2e493ac808b0aac39487cb008a13d46da8656808b01146da8e10808b1f2c6d3881505560f5c6fa87a3008a00523d1d73f03da1e8a3e5c2ab07ae369c6fa87291c9a22cc45887cb122e0052726c2ab07ae369c4118df58e52229445188df002a4b5c3ae4d2381963f6c6b98ca10bc232ba1ebc3d712f52f3e37982ab127620743f08459019630dc65486372a3e557c7c985e1139e2ad4a8c878e88b311643d18cb49253095472b8a2a8fdb07fc00a44598196329422c87ed18660aac2168447089e113422893cb21be312c00a8b2107ae44a42db88b10b5a24a41038e4d1f262ff464b839d084d0f5e22783d688b31bcc4a784591c5124a60658ca52afa17845e78c968fdb3874155c2ab0fda113c86f845112512d0648a8b871d52031ca3e938c938b437c494c9c50029109e4948d2285573bdc02d896b0d021a348b386970d361984065904718e232546418bf919320aac82c951f188e109c617839d25ee039465089ff084a39c24ffc763096637d44ff44278d02411c77b90591e16547c02d82ab19321a6c5fc868d1906032c64a869718e21fb4216896b22ce2d04650808f084e35dc64e8e711cb6211c98c4b41988e547c02d82ab19322e245a08bc9182a01243fa83a104aa47ec95e8a3714761dac6f38e35109e09fc1568280a0b31a048238cff1935411e3f6844d208e2cd46275047a08e412e59a8cbea08f3bdc02d87ed085a25ac340868d22ce1a5c34d8b35062a547c8468c01153a045451f83790742307277bc4470fd9391645c8c9a8fdb1a0434686970d36198406587a320961fb4097897b208e25f4442973f0e16437c396874105e239146458ef706420fd41f681b9032e006c06889150ec2382c63c95a5197d3bde4b5916712fa1c2c45c8a951bce322c82c8c37199a3004a3b896523fe32d41fb84b31dee310a82cc96b22ce22e454a8de71916032c61b8c0127364aaa722c3272cce513a3f6c7a30d1a1a6c33090770fda016c0658e449edb3cec5f783a1184d09863ed8ead0136025c1308b7b1eda124c8784eada1d61f6a722cca91916300461b8c1d074e4bda3f6d04b0f461a6c34686810fda39144948cbf189e0c7c5e183b51c723c1440693a69c8b1fb483b904b0f461a3434b86610196391454a8de7197e32a463c8c8b0dae3bec2598ead19693916330868d0d3625ac3409167209639143f6905911821e8c65f8c4f2cc21c2c4bf83bf116622c400a90a583fe11ec23f841d061139164d583b5063e38e408593a30c7e085c38593a712fe2c7c9a147eda0ee416402d904b0f461bcc4b586810d1a459c34b869b019639143f6908d98f230049978c4e909f1b5c99047ed953234c454a8dbf1bce24945cc8bd916a232a463c8c8b18021b5c27187ed04224c841ff884f12b939163d9868d0d3626ac1da831f1c724e8c10b8f2504d2026c17a8e4512fd41de3d18ccd0f461a04346869b12f625f438590df0e821d24175896507ee269464589ef2c0541663d1905919912bae575895ca0b3016c82587a30d2e1a6c34686610196023c7198ccd197e32a463c8c8b18021b5c82c8817127a0e6497b8eaf186d416665a80852799415e5fd80e51909412e3d19228a08f3eaca674e99a902533a097ce99025e437a67accf50b812e9e5d3897ca01f178438881130c7d401e395936c9fe716dc45f4e478b122c8a170c7bf05c21eea6ebc671124e2aec30a831706322a344c68a6f26a5254e33d83bb076a2352450c73b28210376a1a9338815b4954a1a4085810a3e4c82b895112a622846658983199e032c65480ad186e00d4a318dd7060e0c1486f8e4718f203746008ff119164d3c186871b189d3fc6a1a923e81bb391c63c89511142332c6eb82fb010a518c01a8c1d015a30dc33a893715ee38d406e90949c8f22846658983199e415c6eb830521be0c1c0429463015a30dc0658ca912aa174cb388c011c8e1d54a1a8c8b1fab176c7534e47a78a1a2c7ea4dd79142332c0429463015a30dc4c18ccf12aa415c4238e3f1c8e437c00a81ff1bae1d7447b8825278a36743458c011fab3a9c6454dd792a22284665884720ae02144c18ccf1c8e38fc00a84511e9a518c01a80ad186e032c65489531f26083c2e98c6518f20c3c6eb8e79813e17843348cfc9c8f585c45285d3104a23ba6ebcd75193502b60568c1c82b338fc00a40ad9142332c4c18ccf20ae211c6eb8c4f089a0ec418f8e791eaa19441c780790ba239640568e0f02b258fa6ebccb512a22284665808528c600d44c18ccf019632a404f89531f2632fc12a8dd71faa2a6c2eb85db0bc2322c64d87291c2619dc085865706f613647238a3a9fab021465f825528c6254401a809f1f2628dc5618af306f634845158e4b126e10b4442863922be326a6ebc08512a222846659463006a260c667895506160c54632840b088e0fb46ba8d131936375c64593fd01aa0d826ebc9511142332c4c18ccf062a31942238d7519360c2c20583ed1a26385c0428cbf17b22e6401a80cb16a2) (ReplayFast.packedGroup 6 0x4b3454e8909147e391a043cccf010e2cac66d40878f021ae46408c25100e21240439075079603146128c3f046a1e046408c93226637948a443cb984a021c83a8c3f046a1a0442486b91902201c02990cd07863704649925f18ae452406a8dfc810f21243c086b9190230944038053010e1a6c86683c30e46573c92f80d51c3a492c1c48c3e810f23043c085bf07960c841df904d081657f43448d131a6a07fc8a592e3010e2b121e5c8c1199e16fc65186b9190230243358c250092201c424890112a21e0461f8a67046a0e9c346881f010e2e0c62b830d022a24fc1e58b070e5e0fdc8c680d50c6a18c4a1a86ff1226041c149900903d20fb2397c34312ba28c43698e531ac618d22dfcca30d723204604866b118230944038849120225443c08ccf17d22d845d4805b0b7e30fc533812d046a0ff41d3868d103e35bc5c18c571fa21cbc5148cb12a520e1408a84a919ee27a486987670c7e0b7c4ca8a708b7f1e0446086b9190230942df8cc710461d8c5e18c57062a350a2dfc6b9190230246128807109224043c08ccf0eea52647438c9322ce0f74651866b0092201c5f48b611752315c7e883150742045494b8947260e0de43b28767132253d426f85bf23e50f761da831f1e0a2d02043c4a51182333c35c8c81184a201c42489510f021a340628ca31dba021c1ee8cc710462a4c2718ab51ad6077476843dd999e0a6c08382b90d721dd4414891511520f8c1ee92050029021e35c8ccf0f0203146518edd23ee1294640879d110a021c66387751152210c00a858b11060b14796c1ff22753b76252878119020a643ce88851156021c663490192a21e046678c81120241b4a1980510bda1ba4a908ac5018a12948fb8ca30f1a584c55a80151ad60a643ce88851156506c66341e983d2006a35cc6b92e4230fa35cd305103a333c34b8b2b1b82315c66a9135197a2c646638c2519b61ae476e4ef78d2e35e276eccdb066644d4a964ea9907e210c2d9856088a70fb422a845300293a3618689ce9d0f526470e86970e45376e089810f19d11ab63568dda9cb7477cb498a948f5b1eb410b90f09c8f328c62b8fd12e9938462f5867b1f36391c3184df5921e51443eb87d90a0241ca5ecca8713d24a7a356c6ad199123162f08c9a8d5b1ab46fa48b189b23f3a356c043195222c449e8da91b9e24ec1e18c370cc230044628c8b0d5a176c627870f168652543698f70918b3754458c8c5116235cc70848cba49a4a7a462ce110086376c65495c7101a20542ed85e11916031464d48b19916231445892f3119630024b6cab71bce496c3c848cb9bb6571c4068cb5102a31e460e8909118a38443f086f30ce248bc61b8a5700b60c5462783b5084223e2462c96d1bb522c66ed8c8b2b8e203465a88151c22010c3798e5b186e4bcc6648b9916a22f646548c1d18f23004259867111622adc6f38a9b109a18643b2876701b2265430a80e30daa26ea458cddb2b8e307440a8c7925e630040248671101a32d42598e11008632a466487e1110a1bcc5068a6b0a4e148c46588c509b24a643b0955d1162092c1d0827d189e08a42108edc9cb7376c64595c7101a32d440a8e57983a31e491792f3180139362f0839d061a109a71ecf1b261538466648df5999a26146edc045199d36d63cc8630903f49acaba47b58f6a33122fac6810bea4fa432d872b103d35561fe8ea49a57203486c45399f0a548c00a437f8eea3f84433837f0abe13fc29c91f49a4712b43c8430986123e2c36586cf0b620052184c1911a550b0e22683b7040e396423d82c306124cacb724d01884208841ad4bcf90120eb449b4b218cf6203440d88d495ff0eb433a8049079d21e643c82411c7a18c41ae84c510cd21e61af887906c5122e075800721d9050626d848b250605042914a718e1a1c444e349c1aa3a01424bbc4e30cd6426248bc31f14e122c644288cb21721f7a43cc911277a219a43ac7731d191f2e26287ae8f8f21d44b447a3a1be2e9a3bfc05100b5106e3d687b10ee61dc443d886f081e061c20d40c58bd644e434080c527d2196c3958b3308e250f47cb40c59c4a172459980c48b9317ac3409238818b3894a4c85eb227217242499237266a01dc3e380c48e5f336c65e8c57187e376c66a45c98d023894a4c85eb2272235482787c709fe031676280c512291246433891488e317ac34093e90cb61caca1e881f09a218c2155c681008a50cc38f82aa88d7070c1f842abab461ba40674045808a0aac861404588e22cd41558045127e36e4975897912fa4eb4235912888e30aac0228dc11c3a2cd449d881b1b721ca4396932d197e31e460e8c011a02313c6938c3688b324345198ea085d701eca1a87550b0618aa022c04507ae0aac175889d116622c474c90df002a0264a4442eb87ae0aac49d82eb12fa0bdc22c88a311be3cb400a4459855624ec022882285d70aac49d804507ae437c452882281a3065c1974045855638741eb85c921be22bc4598f930de60bd44bb804508b2032c49d893f25e637043f083992a3e03444a88aff1ae6348c02d8e8713962a6c4e78c8b1c6a28dc5148dff193630dc8968b5305d6211cac842eb939634944e992970f1e124411a854b182e2fb40bd810f1381034602283d70b92437c45982ab1b82547c49f893b0fc24bcc70e88af0de60bc417582f5114a)) (q (ReplayFast.packedGroup 6 0x460c7c4460b92920ff4187891f0ec62a6c3128c852af20da455b82350fd2182c1a446259fb60da41fe830f0666176caf18c131f060d241cd83a701aa31148848bf6841b24d45e2820d17c20da459286251ade08a4040807f00fa016402a8057176208d45e894cb1a092c961068be115a32f74567c985008a2fa2312d0cd1f2e2eb2106c36900b2015403f808100ae01f410696192e262ec2106cf39041a26245ee420d841a17845e48935178a19dc2eb836907fa0c3c5688acf01aa4854318943509960c1c4c18be91c261ca471f8dab131e4edc3128a14959f2b3c1a24ad18cee21bc43d9435040a260c3ac872917d1083649a8bc5013e020403f807d00b2015402b83691b7e25241fe830f15361d84106895d13121b4c5ee8acf1ade0d1411480d51dba485456888591a092b465e08bc90cd21eac89087e1126e37445ea420d908e027c4a4830f15361e045b2808100fe01f402c8b1d00aa015c522836907fa26245ee8acf1ade08a41069121220643e442a8acd142e2d2c4c64acf87522ec249acdbf12920ff41878f8112ba2b445f0809f130626249da85db153624d45e88b2517a2027c2ed8a9b17ba2d94040807f00fa016458e805500ae379c40c880b1782440c33790f90ed6460442a8995159d24d604f83691f4a24d497a4b2595a22f8404f8949061e36fc7c08983276a176c54d876107fa257442383690f561ea411484a51f0624d47904ad19c422f342ed8dbf1f020ff44a4895d010201fc03e805900aa015c187804517d226145ee8fd12206247c54d876317a2215440b919515a2369c5828bb9164a2d0c5e44fd1808a2fa44c28bdd06d20ff41878811160a2eb47508bb09c4317fc1b486a1019e4ed44c28bdd1c4220440728b0517593e062ff83690dae2f347c08be1019e388406a80e5175a1a6c7e88db917a13f4634d836917622e3c1cc839b1772497cb5081dc9c4317fc067808100fe01f402c805500ae0ff4187834506920e647cb8bad0d363884b0c823517613e5e1d38bb09f031b5c79cc98327693c866f386151306176c9da4edd89961a2c3188635121e1b4c15587ae891312248a74ec98aee15d44ae45718092448c99185730ae22572157c7950f1e12c494e8d9515da0abc4db4e8d860a081cb7b847f000a55a2743c07900ea1c2272fc89b199d38de18f93909c473b245df4dfd8fe6202464091ad198d36c63398c089adb1fcc6124109864a336200ec109003a2bbc07b83909ac70c9461283a919b1350e62b83a31849337e405823c97d70c7caa1487f8f524eec43f4bc38ece2d0618d89ce890f26844dd89f3132a121c0eb4b29aa465a3c1c84aed835206b40a94a9381e218c2538c01f0efa3aa2532c52b0e1e26146574a27a86601440b9495396ee32346558c5119be327248bc5cf09921512480c81b1b61233e8d789148eff0ff43bf48bd865e245243cc31f17d6219a414cbd3274d0f2e3fa83ca903f0b4c4288853137e289c17f47cf898a2bb2397d067199d1ae607e887882af055c86544978cf635e472e88d487071f3c5614325984a1ae4640808719aa0e0c7a3868d198e1fd424b8e2b064a302472e83ca892f1ae46408c25010e33541c18f47198e125c651881f18122cdc397481f99aa3d1c66387f524d60f2a344c4e3145e0da469882e11c4516fe3fa8e5f2349125e6128c3f010e33541c18dd5102e32f411a8f47198e1a3435c8c81127e0e6424b8c0911aa0124252834104aa49ac62b4497a19a0e0e0438cd5070635e424b8c3f019e43440438cd5011e50cc66383830d7230949758cbd0e4635b411a8763234a2ad459b8c572ad63a3224bd075010e33541c18e2b1926023c66d80cf19621b5c86886b91902309466387f51946573c1e584e318122ca440b87231e423b421c1cc93010e33540478cdb0d72320461286610d021a6c651916718120e0c66380cf1f961fd41e58cb10dae125c61f8bc3076a205c75e8cbd0e4608a43b18f80892f33540478cdb09c61a221c1cc250d72320434d8c0900921a048b38ca30cc2324c0438cd510224e4c61f8a6701ca0e9c3b68b1f0fb61eb42528787022a315c1318383092e2452155c84712b9021e2df868d1b821ae40438cbd0b7e1a346dc8cc70556328c612872f98ae1cbc64043cb98ae328c33583cb120e201e4858d108e5f1a348668e1d1812349c61f42ab810e32f42df868d1b72331c4608ccf2286336c35c8c81184a201c89c85eb055624fc604839900921cbc62b956b04aa41d48348c3f11aa0c3426290cb15da042ca1e805b06f648541fe8a3714761b4c6df8e35262a0a02397c68d127e17ac6dc8953098a473c53245bf8b7e1a046e08087197a16fc3408db9019e32c449f8399199e22f466386b91902324c9798c090ce23094024914319b61dbc4038c572ad6095483a8c3f0c9e0c3407292f71c6e3b1c02d822902162bb485187ae8b7f459c65186b91902324c9798c090ce230940248ccf010e32f48a18cdb100e16fc6e783b9101a331c7e580cf09c650cc65886d70d1230fc18f977d1e4a4d14a0b810b2ade190448b8a9515320fdc6df8a6f12ba233c29246898dae0ee41d392f72556016c5438dd313d23dfa2dfd1670d72320464992f3181219c46678087197a1dbc61288070796331c4068da90fb63ab43d682ed2b9a1b0a1e5cca318ae045427182551f7e) (q (ReplayFast.packedGroup 6 0x8d465c8a070e4216e43938cad11da561c64f85e1153633a43b0862c940f173450390390f620c1c26694352c7a01ea3c2c2d906d20ff47c18b4d0f0a30141d38c20940f21bc43d94352c791e163c287a105b20c3c4a483fd06d23e0c1a480d5140e2d3466c8ba1004e0e6453e8dbf1bce081c6108dd10736314c88494eb024e561c64f88c70b22370c64785d915360aac66f8819101632b485b8c7d19861c3c354895d0cc61da43b5856d21661522155c9490b9a36fc71082ab207e1b4c4ae88471b6a23b2155c5cd0e4216e485b82aa9c431734b3894e90b721b4c155c2ab11d9370e2e6868f24ba500c02985b50996206429d478585b20ff41b48f83169a1e14629839b18411e16187894905b21e841fe83691f060d2406a8a07169a32e466c8ba1004e0e646df8de718420e9c6028207221253acac38dd1024e231c2e68dc30da62574665884711364954ae994350f0937460b181670d32014a3c2ccad191e3f6c3c24dc3840e53a43af875b0cc21a3c3908c8f032a3f6c85b86149ae3081c6b896f69b6b22646654b4d86662d326b8c5cd207223d481d94a69a7b226c41f4a078f420b645034a018f420b644a888c12ae924c63b794c6915b1ca44988a008f430b643a38b3519951d1e3a387a107ae4cb4456801494034ec499680148f4307e4830474783f2254488d97528d4b455486f41f99ae207e46df83fd12922804423895d0da6032c4b582d912a20c3c19983c70d4a1ca486f88a5089e0c143a388f51a7a0e643d08cad0bc2327a69ec4792a023a8a3d0c7e1120e175c4238369156e0d1406a862f0c664f1425287a10f1a31d464b8e7919491a966b881f90bae36fc1fe89491402211c4ae86d301960b645228369061e36ac6da897f085a114422689330d4a34f46564db59b5636d26b8c1f91b7e0ff44a48a01108e2574369896b22ce1ca46d58d711b6b228c3f6936a9ae325ac0fc8f9f22cd07e64a4830f14020f1c16c8dbf07fa211c4ae81f907ad1d1e86f844f0b0e23a43a3874b20fe01ec5ab862f1aab52440834d3d802a17343aa868f0eb64ce4b2d963d08da0d1443d88f501aa18cc8fb858b2ac533a6661953b19962a6c42c8763197107e636980cb112e227445188a511b6437c00a875b0eaa07e443d8d3d013e54ec33b90b697772e845ac8ce8824723b447787d90fae17342e981231776099a6a8c2d906d232b460b9713194934ce4bf80211c7e1734183846d286a1d6a500c2d906d228045a58ccb196a5c4c60e4b4b912e0f5a500c2d906d20ff41998b4b04523e0c500833319962d361d48fae96974ffc4be912112d60b641b4894907fa0c3c394872d21be54ec4529617060a174c3a187470e9611fc47783990fc20d1406a8b4b0f5e18d43b0916715352d2e06582d9148a25241fe830f094a41c43538ccb1952326c65f8c790bc219a46b8893694031dbc44b8b6f107d1a9e42082851e7a0f4216cc2d90b9301141924507921e36d216ec9271a42095469942d98a0e49ac34685c91b72554c6a4836907fa0c3c16e834501aa48d46b78dc305b225ac522894912a2433449d87e1140226145b1834f04562ddc5ce8c5118f643e4940843304aa01244ca96cd1a42286c51d8e3505020b448ce45c985ba0b641b48985236a32da16ec50724d60b644b589512c620e744c28b7685b3141c7a3868d041a29141b4894907fa0c3c199926b2aa643345928d6f068a08a406a923514022e3c3608ca505ba2e448298fd308660b64b6642dda1f232cca658cbe85b30da493590cd164a0d1405a81a3045603541148dc31e8e554c6df8ec3132a15a436d8a1b12ba211c8ce82d905ba0ddc51c8b1112ea1a9c54d876121ce1a3491a926b219a3f5c6d38fa30b9211c2500c36907fa0c3c59283451ade370caa9820d148a36fc4a48c0d17da2dc460d8c171fa610cc06b90f92d9a0aa4105891b131a1b6c500895d10a208e2592c3331eda30341ce8bec8c4b465462445078a0e033c1998625164a321c58c880d0eda373c6d38260964b189428380cf06d226146468811160a24d65fb8b4b074e304a312c507019e26141b48625061e0ff449e881116ee3a8460f462587fa0c3c1cc83c3077235bc1a28b4b045203945a68bfc8a0f141c4b5836907fa0c3c49a92f30c4a0e641dc8d6f04522d2c5928b4d901a1db47178b191aae007ca054b4b87fa0c3c1a28d6f06662e3c88395e28c4b141c4b5893507fa0c3c58f8b25130a3b2c4b58dbf12920ff4646862516aa2e7408086d70f0a2572592cc87164a354249ac36912a224d4582881116c524d664283fd061e2d32283c36907fa0c3c2838935190a32945a58b4d97f63a8460b4b4b960a205c8f449358a0e0da449a8c871dfe205c8ca8c45160a2fdc1ce8d6f191608a4a65493592d60da46f386d70bb626143058fdd0ec224d45bb8d55255631445999598926b0ff42ed86d7061e24d4592c3691bce2c9462583b900e231d460c80531d422ff434d913924ba325c06a866325bd2c967528bfd078614c40298c1924be0e6c7fd49359b7e0ff44a4895d108e0da46f388170f521eac25282290c2a3e0c33083991285182e4b5891f020255ac8ca8cb28a0f25ac6df894907fa25443058b4d19122e5465385072b0a25743c28fcb166655aa3c2c85110a60834522836912920ff41878fdd252a1d943c2891b07aa) (ReplayFast.packedGroup 6 0x1f6445387a094032cac5f287a713ae2f744c48acf17c1275e3ba8949912a20fa463cb2b17ca231c498cbe12a06260c5f448c790222b423d0c98506491e1634686308ea3540c5f446e3897a18c2316c98317c916965e280fd175915ce4c48be48ae318cc252914489c31dbc82a448ba3f2093c72585a109d110fe3ba8fb487a707fc3a88eb885b70ef4b7b42d185260fca0bfc07b286a39220a0c67f087d036e43d886f2cfd01a64a483fd061e36fc1b48a45041a0b643d08a010f0a08a4014817f19b22ea466a809f184a358cb89822b068a32f406a8069033e404c75d912d0346036c43d895d1812324c1e993b91bfa081c3478edd05b648d46408053224232c40b2925d198e042c62b90f925fa0954218899514764a8c50d8d3122d61efa034c36907fa0c3c3d0817f1ac60d1406a82d919b23094b898cbd0f0a08ac88a809f140233545d480290452083453e8a451b7e379c4a482d100d226fc4dd8a1d13ae179c54d91e312ba1b4c36b8c931dba320490a8809194619a449b8af715e229bc4f483d50916050448d40698d42358c1a280d506663b2436d895d108e15cc2b68ccf00d2324c86895f70d521854385866f2ce23202034c76f1ac6309476e8dfd1902014c3d79121098a122460482070d1e059492e810b25fa28fc57d89370cd2328ca3793c329ee04a4a6486ff0522226c183806911e6169c83844898cea59945e742d186d21e840bf82d919b23094b898cbd140233543c28229196218b466742ab894a18d2118c68b256105fe16c898302fe3082105c68f0d06587a0bfc7a105b228044c18cd11742082c3c280290452083453e8a4506d236fc6f3894907fa0c3c11a8231197213841558399076e0d1462980d51fa610cc0d180b52d9a1b8c63e82d10cc21a3c3418c8f193e17641aa89a1137e3b0c4f98a1d091246742d280830dae05fa168c3fd1b7e29f410682d914021e1411480290416260c3d0823504620da418782ab07320d1406a8a45076e314c7e981a308665b34371805318fa0a1405a8cd1197213841158207027e379c4a48165199621643b785710bfe0b4465690b712ba231c8f142d1846a32e43b78cd110b22b9c41f82d11135231e2ed83550cc6327c0948d3c8ae321645d080eb12622754656857113190b460298165046a32e41148dbf03de1d6436982d112b91696115823119a22e840148de70b4a198c76746e39972081c66889490ba659c434c88191c424ac476e870b0da6257442388f7060a0c1c46395d30e5632b47ed86a90ada478a155c2d90f421e14114820b1402260c668823519721384103820d148a0da46df8de712920ff418782ab18a63f4c1cd834501aa068c05a8dd10216438451e89f50dc6174cb388699103238849588e8d03de231a371cdd102162e840148c7d00a605b4330868f0d06323c64f85d925060d5476142ab85b21e843c28229041628044c18cd112a208d465c84e1045608c41038ba10052083453e8a451b7e25241fe830f06660f1ca7586e3193e0aac5738819101632b40298cc30bc21c3c50990f9143216448d98ce912662574354856d12350aae1fe89491b7e082c16c8a01130633444a88785046a32e410394eb0dc60ccc1e38a0700a6284c2e68d7105560c1c347918a9427081ca758f85118e396423d8127060e49e40b14a07840e254434c8e2125623e1472c847b060e49da371d20d00a659c440c8e210e56231a270d5872ace562409591090d060edc405876d203207146ac420b8f420b644a895750f0a08a450087a105b208341b4894907fa0c3c1058983180a138411a83a71d4232e41a28c8f01aa1b8cac39589242a448437f887a8dc730146df8229046a32e41b48ea1074e4a0480a85a505a2257436d8cad199618b642c893085a3211c16845a5846a32e41188ba1005208a46df8ec30ae21b8c8f1895c8ae343e4661911f1995138616c898318410b468b68cca8417260c10582d9180a308416c878515ce32b43f087a1041a0da46df894907fa0c3c11a83a71972405494088191016281c63e8cc31d921b6c024895d0ae615b416884e10e2622342d28a690a410b4616c878515ce0da418783fd046a32e46df8949195a08343d083a7202a4a0450386db12ba211c1148ccb0ede1ebc838823100522e84115880b2b12330c87c8995143629141ea8179131a29fc4c8881918fa012476487e1140246cc87b8bbb2d9a0b3c168888f050a0054140884103fe282c50988df1bbe36ec4ba85710e1619843ae420b8f0a0b646df894907fa16443168983041625746748cad15cf337c5738cb899d30b645d0878500520834522894907fa0c3c36e86db19d20f4c9dc82a921ad33a636d86dd05b21e143d0820d12920c3c0bd8c21140f2e8401482351d8632e4405958921f2330a105c5cd0c5a260c16c8c0517421f842c880990f0a00a43d0820d06d225241fe830f108e25545038cad041605e40bd817519d221446658cb91136206440588f324aa308463e958919860bec1d38ea1009243e41a28c8f21ee0354a1a8281242a282c64f898113d20232105c7850052083453e8a4512920ff418783d3277225cc21b8435041649cc3554ce98f0a0ad416c80291402083457391e2940f211c66f823d206a0212316c98305b20da41fe830f180a18b4a8a8c8e8c5b0b643c287a112920c3c2e682291842))))) (q (q (q (ReplayFast.packedGroup 6 0x19a43368b8116da003c5c88e4b159227d4322870b0d9224ac3d98820801f190c3368b6d0cca2e143348b810cc2003c5ba87b3125608f45c685e11032132c31e86388c87003c5ba87b3125608f45c685e10fc2249432883a916e1003e00787b3125608f45c685e10fc2249401d8039007a1984334866d17022db43218b911c962b244fa86450e162084364c5d32805190e3328b850cda2db43348b810cc21ecc495823d171a178440c84cb0c7a190a007c7b3125608f45c685e10fc2249401d8039007a4b34328876317322e440078ba51312260c5ce8ba90b4a2dc41d18b788c731ecc495823d171a17843f0892516e2209c1d484cb0ca219843368b6d1a1218e43d786a3921e1dcc3b88a928ca324dc78192128c8703f431885070c6a244c3d78dfb286918f63f082290c7a2dd411f80fd020e18c231ecb71173a249401d8037007200f41d4827f141633dc4f48b530c8a261c5cc870b13122ea49038ecc8c73487c5cc462d902639941748e32805b004431e89fd152a1b5455b8de706d200b22b9ce291cfa253c6574533aba231c43378c82891b0a6c149818d0306155403d443d8ede508a1a0d18102322f6215eccab011e32b20fcc98512a507868208ca0814f1b7c85a4025802200944da804e814b1bec93040a3891a3eac45187a28143061c03d40818dae3bea03fc7fd126d00460088bb080fb428495840598e1659c2008c01101462f8415e862c80af0c9ca384055863e1084aa14011814a2f942b98bdd17d2371c5e2807d00fe015c040805500b2004488180a317c21fcc050899b0e3610945da8bb9215658646ff8255061a08d450683cf06820da498440a58ae62f745f4807d00fe015c040805500b2004488180a317c21fcc0528bb5075207e449b81e1014e2eb20fcc0a5176a028c5f0857317ba2fa403e807f00ae020402a80590022440c3f98af71c6a1a8c38d8bb8814f028c5f080a5176a0ea42b98bdd17d201f403f80570102015402c801122061fcc04f8b65163a029c1db8bb904aa0c343518a0d141607e46b58cf7177a2efc1bb8447087a35d45298bc91b1618e43df40a78cc2028c5f082070ae62f745f4915521be59c4a018bc100a61734334816b0a6604a45e440a581462f842b98bdd17d201f403f80570102015402c801122061fcc05280a10b4a2ee41d18255050238d457b893703c22eb41de80a683c32f8433a866d0ce62f045e48bc50ba6384c39486791b0a36ac0f08532814f028c5f08be90ae62f742d28bb9074601f403f80570102015402c801122061fcc052825501420a0471a8af7126e1984103915521be59c45e08053014e05b22d2c3b10ca2368c86f820729d515ce0518be1057a15ca051c0a317ca0af603e807f00ae020402a805916563412051c0a315a1091e07286711bc5028e03e807f00ae020402a80590022440c05182bd176a16943218bc10fea091c9328bd5094a44e424b8bad178a033c0728bcd1bc63dec96f424780fa01fc02b808100aa01640089103057a2ed42d2864317821fd45358a7300d20dac5de86a317720ee48ca8441291e586412582468d4701f403f80570102015402c801122060294050839b2065190e03e807f00ae020402a80590022440c05080a3103a14c47d18dcf175a3cec5e4951f1772045412a8e228b4b1984727807d00fe015c040805500b2004488186611b822ee412a8927176a0c341cd80a501422f043fa8281141635ac67b837b021616945e491390bee196c49d84d9102e392cb0c45a5977201f403f80570102015402c80112206349c3318bad219a2f1215ec2bd0cc2387215ed46b1d5e01f403f80570102015402c8011220658643b187e90b4a2ee412a8bc120ea0af22d2c95100fa01fc02b808100aa016400891031b9e46546e087e1103a58643308bc10ec61694220844d17d2247c83a8bc92e020af42718a69049627a46bd8fcf02162f34321870b0d91169603e807f00ae020402a80590022440c8ca96190ec6373c40e8bc11b8219843f0831f077e26ac71c824b057a1a8c72e8828857b2f24b80892509c629545344011810201fc03e805900aa015c0088d04848712f4315421fae46090a106c7ff126d029e33786750b4900464638b2b00222f946d4893080232cac5f2801117ba26143a840118022029c88f8bd0814f0af40538bb5118e1dd4247805d043e099c5958be5118e123c1258247141a08345de83270eea2f5c220892d17d2260c5f089c10772374c163d02f03cd0af605382bd118e123c77888c7112a4534a3f40a7912a2ed45958be5118e1dd4040807f00fa016402a805713ae586416380a70f5a091c125848e8f5b28341068bbd081e342a163c05700b201f403f808100aa231c4eb961916562f9488b848f1a9e126c125832f048e2ef40348a0c814f015c02c807d00fe020402a88c713ae586444a8bb516562f943ba80a70496091c506820d177a0fcc6a7883f204a062c8cf4247846a0294050827904fa0ea41d3880117c22eb42988bc0814f231c2474011976a1dd4040807f00fa016402a805716de1eb4b0c824704920b1c10d8217059200444a48bdc80232cac5f288c70eea029405388490ff626245f087d90f6e221445588d700222b7c16c92251779275e42c89d68f5b2dbc4638a010f5a419c5ee47ad96de28045958be5118e1dd44c48be10f5a) (ReplayFast.packedGroup 6 0xf601e8b75079f526411e403d807a02bc5c4823d0076400c9358b78847b02bc5c48037007a2e14331823d172212cc0228ba9124218e454c8a6f0a4620045b8423d847a2db40078b95101a2c1211ec00f172a08f41cc8b1f047a2e441e78b75074e2dc21e7cb85096608f41cc80af1712198c2ec800f172a00dc01e83ce847b02bc5c48b850cc617640078b95006e00e401e823d172212cc3c380e516ea0efc1e7cecb173a1fe42918a6b14d227a49098fbf11f625b45bc423d970a02bc5c4800f172a203411e8da916e908f62ec800f172a00dc01c80e5029e1e1c4f289e3094a0da44f48e2f242608a447f8ee6815f2dc4340800f172a451c5c080af1722200411e8b6d1c3a2dd42fb83a72442283455b83cf16f20ee47168b85087b19c4072922a879f02bc0078b95228e2e045c88801047a2db41d39221141633dc5068235007600e4186911906f6381c5c2423d801e2e548a38b81015e2e4401d8037007205142e28b7916ea0c345b8839b1002488411a8a0d176e433455b88fb1ace2e12057c00f0c022e52007c0af001e247c2e4400f847a1eb40078b89015e08f44808b810fea2dc211ec00f171202bc3d9803b007a08f43b0876317322e442ea83cf0f82221421e8ba9110e3eb45ce443d92f625e4aac88a0847b02bc0078b891e462b0c5658ab706d60f3c21e8b71047a48841d38ed316d910f60578b751e460f3c5c88ac3156e2b2c0078b890f662dc421e8b79076a38ac2908e2d0d0a08a45c28d67170110f60078b89015e17145b68a3f06d600ec01b803907420dec13f831504521cea1e7c3cf087a2dd239dd04d00b514862e283b51c5a3af221ec00f171241d405743cf959628fc5648e53079e2e1421e8b7916a60e6c5b8443d815e003c5c48901170200dc01c916116da2dc407286712d810f3e51f80af001e2e24716839907722d4a057c0af17410e7e39d960c815f02bc5d4800f171235d40078b8900424ec45cc40af815e0f3c5bc839f16da0e942908b9116e210f43db867510322e023dbc7b70a43027c01d803d0fca392c5658a3f0ff50e7e1e78b79073e14843f087e50f6f2e445cc8ad9010d148629087b6904f0e8c5b847fb807200ec04f8983177e2e944cd8b748a43027c01d8037007a38d46988e4b0f822e645c8888510b223cc17d8b7107460a021cfc00f17120f3c5bc809f007600dc01e85bd0ba62e043f887fb1c6a29bc69885250a42392c3df866f094a2e645c88761170a216486787af16ea08a41cf827f16e11fee5bc87b7807600e451d93f316fa260c9ae8ba48c87226484e43cf801e2e241e7864307911e8e2e9881925711b2639594f88c870f3c4c18987174a2e742e98207076e4284a7443cf801e2e245b68b71075a0f3c5ba843d0ce62e144c38983173a2e9437e9415262510f63f9809f007600dc01e893715ee38d45378d31050210f472587c105f62e745cc8b91110a216447788f310321b221e7cb6d075a1fcc04f803b006e00e401e8643126e0f3c57b8af9046a38d45378d311ca62e44140843d1e461f040a782fb173a2e643b0888501ca21645c294fd11e61b265c085bd0a49190e5b683ad001e2e2433086750ce62e045c2946f130e260c5ce8ba524024d745c88b7d061e2bf221ec09f007600f43f59658801f10f400785c9808a2ea221ecba10b921fcc5b8400f8b922e640078ba10fd61fc43f28b9d17022e444c1843d1749010e0d291a8801f00f401d8043171a178449280390e1e191454c8d311732003c36487c30ec6190c3d18b908d93010c5cc85c9001e1ecc4428887173a1b243d6cb910fd22dc2364c76f0baa4ebc47685cd20e220f2321c03d0076010c5c685e1124a00e43878645153a28fc00789090ec62e444c28b9d232a2de4553837a8b93010c5c685e1001e24943d9803b006e00e401e8643174217243228a9914de34c472587bf0f822e443b08885173217543d484a5008a2ea44438b9d11da16f42e985211701190e0218b8d0bc2003c49286370c862e143328fd926be2a543b18de717322e4436487a395b22e92364c66513121b5c5ce86c91df5190e3218ba91306261c5d28dc71739190e3218ba50ea33a245cc464380862e342f0892513122e743a88b810c862dc45b6866d075a19423a8c989173a010c5c685e1001e00dc01c803d0cd22a5c9af8a990ec629bc5cc8b910a461b2625290668c87081c34796710ba608c486f8e0f286a18f6227907e810f260c5d2404380862e840658ba9010e2e944c38e1b173902be4c38b9c810f010c5d080cb13062ea2021c00f0f663754067400f924a1ecc01d803d0fc2003c5d0808717221d8c7258ac315922adc4fa8043173a20745c08639170a18f45c680af158918f60078ba1007a00ec3f08925010e2e447258ac913ea00e42f086450b931c3c2e44043807a00ec3f08925010e2e447258ac913ea190c5ba800f174200e40228ba9130a2e94a1480430c79021e0078ba110362e0440b8b9d0fc2249401d8039007a011404388870f822b244fa8639170a052431e4643801e2e843f08925007600f45c88e4b15862b2c55b836b047918f65c685e10e1e191231cc6370cc63f6211ec23d0fc21ecc5b8882324420e9c32a8b6c847b2e443b187e1103a2e045b89221074e08d46b39190801f1f8449287b3007600e401e892b047a2e342f086430cc2)) (q (ReplayFast.packedGroup 6 0x3c70f49b98022003c70449b78022003ca7a491b801e004448d49b5801e365221cc00f002210e22f3c00f0bcd2686008800f25dd00ce00780110065152e00780110a9500c6008800f006126760078d8a9333003c008920a932b00449614993801e44324c8c01123b52636007916e92fb00440078ad292f3003c00891b292a7004400790d69293003c4ce400d801e00324a2c00f133124c600789909203003c4ca48ff801e263246bc00f0022339a463c00f0022271a45dc011001e270a0a1c00f0022050a455c00f002226f2044c00f00220222451c0111341221e00889be80cf0044033486b802226ea42dc011137120a600889b689d7003c275481f802243da2dfcaf518a912c6008800f0e1e138c3b18c0d046a25145988b2517e2012433586890b7e216c78b92ef26c212c42548313156a282c018881f0505209e271866313f9147e3fa851e8ff716e439f47f983fa1a6c0b5894311be07bc3ae47f7881648923ead01d21fe30623e8d29b0afe29c23e3c69915551ede1c98ee3071d1eb63388e9e8ea350d490a473b9af626ac59b8ee28dc72ddc60f8cab0cd61a962f0870f1edd1a1eb318c688b4b21142d894528b2f4e34ab7407d877a01f429086a51256165c06595748b2f01f449585968a43081c34385212561165e35282070d0e165c1de85a51d0e1484aba94bf1b0a173ca5746a78fe63302328c86706b5172622183f085cb3e9c09542b9978e0912150d4b500f508f6343915909f22c5c32d877929ed087610e80ef0ee20912101c421297e18e44c9407d8d4a01f20adc0cb077a102c1908e17088e056c81781fb032e006c077835c827b0b9415c407d827a032c32885c9077a01f452282070d32191c0ad85732eaa0c5410183f7295e10742e7940329d21cb4002857f264e11fc99586a72ea5080e06594bf044218e423d8e872c12437c3ac415b8816056a03ec3bd00fa04f42e48af30e762a540658fdb013e081c32386e3126e1f84150823d299a1fac101423d99ca1db411e93db01de13647bf8dd08e77191c30086e3ae222624364d69f1939180649589370fee307c1068cb68b931a4c07e85c9295e131c37d86348b8b1a4c2e4435199561b5c64642a1982a201464e413d8d4a24ac09e9574844b32849fe8c90827b0ef42e286a50dc6173c39d86010d9253a42bf858d0d32081ca77875d00f204f4476853b22523d4c39f8167044a22549d09079044f007ca18422586a20d64150942709e61f443ea822701dd04f639d83bd0d921a9437185cf29d21bec10386990eba15fc2c686d300f201f43f08819044a1d4406a816703de45e409e8d40844b089444d88e103e211fa39dc3bd0d921a9437185cf040e1a643ae94e90b1a1bec03c85c5081611ec22280150b7223b440c873a8ea3326c9fe8c8a8e77102c1de928b048a17f482d46e38d3252bc2e485c5040e0ef4abb85d32562180474383212c51171634c820712561b8c2e29671295e3b94aba46e3877a24ac3908725002a1b246d994292ca11b2634c82070ba63a349584651877a1a9432845c98b92545a328c65118a91a9621083bd040e54f22e2c5cf0dd61d5a03ec0f30746171434c807d18aa0ef43284647840e191a328c2071306262462b8c510c8f1a94b3845c581e60e8c34c85c518ae260c4c38c55133631422e2c20710ce0ef432383d702ce44a41a885c48c8f4a4499691788c73120416294be8c031a6410392b128063a3423d852121be55cc0f8873e8b93219c48980fd0dc5171699684811f7211ea2d2c207077a1d6436494e90e4e173c00a94af1d8114862e994031d1a3e6203ec207077a01f4680423d8ee2203c27993da830b081c7c8403da87a3a541b04037a2561d72007c03d174200dc5d2800f172a260c5d49503173104ae6d58014810f219c0c240378ea22dc401b87e1007a2e844048b810ffe2e444028b9d001e2e543b6823d1752192c4c18ba510d637e42e9896911ee0c1c700403b9f6e00e683e8f00806f08f45d48b85007a2e8404f8037171219942ec8651130e260c1cc83a3075a0ea45ce8ba516f22db45ba88bb0842081ca7d90a10f8d00de01e8ba1001e2e5401b83a3075a0ea45bc8b6d16ea04ac3238edf013614041318d4c806f003c5ca823d17522e1401e8ba1006e261c7848937173a2e04330867309f2204c5b682070ba640c4b388e0d12824ac47f38e66806f2e1401d803715e62bdc57c8e351ca609fc114852116f2021c5ba922100722db40078b95047a2ea401e8ba1221e2df40348987174a47445ce4039807a2e8401b80390ce6493a043c52116f200dc01d8af71c6a09fc114823d175200f45d08055010d148601b803b15ee38d413f828105f62be47298af119ee08f45d4803d1742027c0078b9500724fcc5df837b06fa2df45ba830b085a102c29080c1077a4cea290c22916fa102c01b803906c24a2c06a814f16d908f611e8b89001e2e544ef8b98847b2e1401e8ba10a422de44138637007a2e8404f86651fb22a7451f800f172a00ec01c837d047a10b47ad4521801e2e541e7c44d1d3108f631b803d1742027c3328fd9153a28fc01d803906fa10b44be40af8b4a0b0a01ec03d1702003c58c8b94807b02bc5c4803d0cd608f201ec03d047b2db4866823c807b01145d4823d015e2e2409f803d0e161c3c5c686e90bda4eac1e791c10d95) (ReplayFast.packedGroup 6 0x150a15ec04500e301c415e43c1874e10f215ec92b057a32bc65587f900b618941e08c31061e354451b85310d1a0dd45c84531878232ac29886811556329c40881dd17112aae2988681155631cc64287f900b624ac15e8caf078230c41fe830f182e1894652917d074e44e45fd4aab8ff2016c49582bd195e0f0461883fd064a32ac60b8625194a207477b81dd194e26946244531990a32ac3128c951fb62aac63986970a6220742e98ef725924fd484f939695570f04618892b057a32bc1928cab182e1894652922f27ae2fec9948ca6878324ac15e8caf064a32ac3128ca520ea52649c98b27192a321465393d718e501c603888c115562d8a038cb8516c61894652807129323214b908c730966387433090751fb632546d487e113ce2fec1df87f9182e4e4c653954d0ec64d8c4b68a6a80e32e1465787f900b6305c3128ca5186208d46a8830f146e1e846558071145e34941e08bfb074e2e44642843d164e31ca5c8c7f900b60c9460b926b1e8e31246538b8d886634821e0cb950c4a32948668b050a6232144088c7322e2329a038cb85195e1e8465587f900b60c3c60b8625194a08d41fb8d6f06920e641d380d500e20f045fd48b5876a4e4cab095f08ff32e445b18b8d081e51fc1fb8b99186232a41928c170c4a32945ce88b508de1fe48a690891022329c4d2830504d2015c62449a58ec624e61cd8fe28ff301c40298c73182e1894652889b11c21fe46ea894317f6321434091c9245d22d642e85d1172a305c3128ca5186208d44798ba111ee226c40e81ff134a11fc1e18939014a22d25ced47f10ba1114221846511362ea25c6cb991862305c3128ca5173a0b1c6248bad108e2e3421689a9194e20447a38ef7160a552a5c6c2c7173a32a45d69025040a3d7442f939f08fa0bec4738b8d091e329a5d6cb99173a32a43128ba517622eb422182991a0d2ec65ce8ca91136225422281ff194e11f417d8b8c975b18946548b99173a0b1c5d28ba905f62e3465388110eea3d1c5c48122971b2e646188c17058e31241cd830d064a248c5ce8b950c4a329411a8b8d0ec6095413d8a0d156e444c54d91a5190a175c252868d1b952ea647985cd0ba23cb400a4ba580f20c1c1498a712b4d2e86408889511dd0b1e1dc8dd308820b1c4964b9d97222d8a5ccc6250c470c841df840b209a279ca4c8622972b305c3128ca510021fa46398ef7194d2e464348ca8971b0c94379943310d242a25c4c625228e2044769935096fb4dec5be8f9a970b2cac65444fb893613ea111c7730eda088a58fcb6f26cd18960228b8519562c9c5c28cab102e24f41e18bfb1b5230c43128b1f194e305c4958c731712349c7128c94970b23045c64b1f864a2e1458f4b89995a0c945c28b91194e2c7e4068b1f1b7236a46e78399078619845c44b9198e632b41928b8525e62e4483a8eaf077e5df45fd87b3182e3f6c64a8a9318920c7c7929345282e55bc6cc8b62972330c46398cad182e2fec5c88c951a4e18946548b2b16c52e466568da7102e2e3690e8b6289f713ecb164b89986231241868bfb101a1db460b8b191baa369c639905720a21f6c024824b1d8d2e1648f8923194e3124504c3b9163d0d36190834c81a3032c35983ed19e60342461cf7726e2111cba585b10b6a230a12dc8c71412096a459c09b11663e325c0c76d255e1eaa45dc3a11a411f3677888410f9a4d0a0d3c14f02a222ec04ac1a701292df672190ca8f6f16d4a1f432986521eda3cdc0f702624d122a0c4cb0a8215142d493a125825082238c589246e11c22dbc76f0baa20f448a962d0f363a542db865a96f3344c42248f191e21522111c77115de088a5bac3232a552dc6048862e8d731dd45b840fd81fa1ae48bf810696e322a44224a778136025c5bd48f194ee235a160c07511e20b046ac45938b36164c2924ad7a566551222ec45d15ad2db607f88752e9201ea5b2c90f2916041a5a9cd4520fa4f9c00a4b3181f60722592c1ef1d292c763be8842962f19dc6504afd97fa19b464b4af588263e2a573d1af03261b3a56fc68725b2273a56cd0ab18425d446294ad3847e4a2a4cec90915e233dc1d1806b133a405c46348c995e227a457b8d3111921902148c29100f52b464a289f2959f30bc2f08c30954f3ffc6444a65954e382c53241d19ad633dc0e84ac991fe20a2557cc1317ee320c6378a938fea2a4a555caaf195125de45d8828838f30540e38c0b17da30445608f1b12ed2a9e5398c229527138c12a81150cd60e847df92cd153a242499e4a73994231fc6038d27187929961928b63069e00b412a83252b32261438785e116ee31eca93866b20f625c45814a558a561c3c5328caa805b307c4c28c22801f003c016401180222eea529c01123c50abe008800f055d121e0078011090d0196007801100c91a26008800f0d11293e00780111bb52936008800f1499286e0078dd686df003c008836e8833003c008841890fb003c008887c8157004405547b9801e00443dc4a198022003c7614a13801e00449514215801e004410a484f801e0044427406b801e004403547ef8022003c3f74a07801e00446b4463b8022003c31d4a01801e004497349df8022293a011c00f0022008a4e3c0111b2d270e0088ef49383003c68c48578022215a4dfc00f28111b9600886e4937b004400794ac9377))) (q (q (ReplayFast.packedGroup 6 0xb1e1dc8441058e0e441c7840f03ce20ac4308268870f2c6459989510bfe5c8402293eb00a20af42ed8a27064a58c4ab58985070d0e3602287a0870f0c3466092f3180632dc60f82350ec638c49a540e982ea03a41bfc94513b10dd601580270c350d9e48090bc86573eac7d388a1174d0c0e1c6865e855f30e4a9a83a7183d0416067876d00a204120bec0b5034605f2082c105172a57346954261a71a01d4a62416997ee2ff43b192ca802f46bc3ba87210e4a1afc00b4145a63e3042038c00f028a05a4038830308220b1a038c86914ae313caef8ff9011e01c41cc893f08223dc43a7863880e30c0c6b9807104c23f6a038c86914ae30dc6b988692b1e395c022830300e22ba49798325055e098464b42af97fa3dc43698b4284c301141928923011e21a435686f315d2295c9798da70d0217dc411947b12be41a4216844329ae1a04022832527d2196c385810b1e8a25d20f0c80d1baa09820b4c00f028a05a42128fcd001d05a6022832b00e22cac0b494991c3a41d47ed81e120ea36a470e83bf0f024bcc04780551046080c782874f256a4c4a0f0cc9b008a198419292f3297505a66b98b2b19162cac9798c01165631e4022832b00e22cac2ed88e3186d051600786971b8202ae0228325165602ac216895f2c4a016a055c08f165633240478b190d2e24ec40d893f073238745958cbf0d5a1f8460e8c4f196a30dc0e88255046a26a450588d104f5003e0a28b2701563244022800f028a050403885db0d0a334c51385b71976451c83a95b7198a308ca348c3d055e1d8c12a8375061a2a6c3f1400f828a02ac2db8cbb008a336c650800f019e014440a805b0d2e36a44a18b0503ba51a41cc8c0718aa28d470c8d2e801f01146508cd3028a16dc65d8c232e423cbc61e8169180e003c34b81e1055f370462a41e1874e045418687b4801f02ac0a280452e4230f46488169180e039461185b7197601c465095f519a63cbc3338cdb03c224841d3800f09b24fd440a869703ba4e94af9801f27b505a632a814482a306341f74145828a279c1b3414582a230f41b385b71976014ca34814522c2328463f80ab1922198c0a883670776011415780710b6e4dfc66d869b02d2250c40895f8828b16dc65d8c7f18462004029815106ce0eec0558c91008a0abc03885db26fe336c5ae8cd30d360dfc0a28ca10cc605a4904879126b621343b38ac90c322a1c4f4820725c24a7a0b4c5db156a05a455e437f86ce16dc0a88823217d0d9e0558c91008a0abc03885db0b6e515c0a88b3302a233341b385b70eea02ac1ee4367808a0abc0388cdb18fe02ac6488c070ce233140a885b719761f9c1da937f0bb61d8c4b68a95011a0d9c650416993d237cc94f81690c310abe2db80ab02a20abc5998b372b910abe05580cf06fe02ac0678151063e279c7828ccd0eea233a0a8c2af0d3616dc65d8c7f18460abc330804519b631540558c91180e446461e86812bea05440f08623070d05460558c91180e315461183a1055e1a04afa86610b6e4dfc63f8049194204543c380e3008a336c4a38cbb144e2d74028805b2c460e1c18a90e1084e1c5c51e898d1ca627e40fb8150855f430c157437f86fe3332157cc55055e301a1c1d11918450abe63f85b7197602ac6488e1d1846446461e40ab855e527c05542af8b6e31fc1c190cd24d602ac157849796fa19ec24b847112750e0e9358c550b6e32ec1578cc50ec60114adb90cd180e3284611880715250abe7a380aba19a301c2db8cbb008a336c5ae8cd30d1a49aca4c8dd5127e315461e87e10732248c1868c2328d20e0c65081150f6a2c6463f80490cd6463406a80d701c24eac03894330bc24a7c54a8a99153a2adc1b48a9b1c6a27ac4da828301560aba3daccdb124633143da876312510e0e022868d184637543f09499187a49ac62a85b7197617ac0628b19198a1ed41c1479980ce2a121c1c763070628aa2dbc799198a01142db893d226a1f6c40b89ab192249ac866949914ca31524d5c799008a1f6c40b87b5226a31fc6628c230fea16dcb5c893d2866336c0f08ca1124233ac54c8a111a622c444ba87c1085a092c12a8c5507722cdc4d58395180e30f402480e5074e042c98747db98461e6466285b7226a36a45828dcf14e631523ccc04519b616dc6508921226a31fc406876d141231546118dd51b522c146488c3d0fb63db46039763061a1e6249ec93d029305246ea493d808a336c2db8ca1124244d463f8c91019e0144331880d0eda36a45828c23127a373c61e87db180e0e6462a93cb0f33092c08a95ec8b6f3eb43408db90d02387489a9139180e31fc6118049008a3314adb8799192219c43408c3d074e03942db810b029e278c67b8dc1258a31522dbd1350d0244e402285f70cb602a46e085b719991e6689a867b20ea3754935913916422034834879921963a5409a8da48283050406744f781961dd445387d90fae13dc279945305db0bb481b4b999a5a18d2191c3231af92b1e4368ac6972b041473f4b91896637bc8a44b8990ce4124702913708f52d8e0dc81e69593037c0738ac895571fcc03589368e670ef43994a5f845e0d0a3fcc6fd03860b2c03d85870b1618ac08394e913de3b12351c66918f10aae06a82aa8c4b242418883130f22003452f45cb89961a8ca7e4531921e18ba21ec4f70b96) (ReplayFast.packedGroup 6 0x9b4583895d07fa016c02882bd064a3cfc490898517360d441dc8dcf1d961f847c981232ad90d462ff83331e7e0d9c1c342af8d3604140a085ff12163f6c3bf85ff120e176491d8c711ce25db45fc426d951617fc79f836d25562ff20fcc145020204140428045028225442ff8a271c3a09b415e86d703f23e4c7e58ae31ec24bcc6e082ae83f325440228325028226140828e1d03f109b64a88045064a05044c281051c3a127c2ff8d79019d05160828045064a26140a085ff12a21a0483a8145019e07e66bc849e828b41d43408101020a02140228325130a050415e85db0dae05146158c391866430c6bc956d0f5a2fba0a2c2bd0dae176c0a090750c9e1a040808105010a0114192898512a217fc51381f90702127c4088943160a07741cc849908b20d44aaa830d139e2ad45438a29028a0bcc13643518bb617fc1a8445992a201141928141130a041483a849f0dae176c32781010bfe24241b38c75183256545fe804901ca4bdc6d09381251a016c0fa8a9107ee3d744f58015029e042c9b243679f863002157c5db0bfe0abc1a8d59517fa36f407289cf150e4e02157c5db0bfe55541868385253230420fccf93057a176c83a85ff008a289c1928ae325e655b448f8123061a2ccc0b4d5551b79048e2ed85ff02d2273c0728ab5150e4e04aca8a25028904160808045064a2614082868125d63322082c101008a0c940a085ff0246033c15e810525d63abc8ca86610d36326c8e4870f11722a546f38ef325bd048e0a08122820b01141928985199204060228325130a05044a885ff144e04043c08105057a176c36b83510c1607e44f382af2d123abc6018c7b16aa4a240168e0b2b320124a93870f011a26844fe8e5b152a2a6453480d9095e129c53e8d310d5208442c98366855f41d40fcc3510bfe05040808105057a0114192898508b2205c61c92f3180631ec94480e50ce20abc96f8a8713d20234acc864f166607e222cc10106a217542ff81410ede35721a8c1410202048e4068da903c104060228325130a05044a885ff144e048c4f38e1d20ea36a433087e104124e4c3ba8c0318f6040465b802d002e5664aa484b3057a0d4438794e71cb62a1c54684db09be296453786a9224615ac67a8548841341d470e83bf13ce050402283250bfe033c7e582bd23921b5c1048c7517fa32cc60c8e711fae2a4c4138c4b01aa0c7cac98bd3065108262ff80cf057a1b5c83a91c9008a3f2c6d4814110461f8470e8661077e279c4a88a27064a116459c8bf518ee30447348209156a2af426b8df3014d082638787630dae25448d896c509ae2a1c9c0861501aa03640718a010412564c5c388b906165dd226bc70f0ec635ac4f48a5913425034a228e510d52139447844598bfe033c15e86d720ea47240228fcb1c3a19841df89e702820c9425994e7150e2a344f48d2509ae4f5c22c8c1489af0af40228325193246ac94f88b9021622d418f8efc88b312cc6d487e11c3a198483a83bf12a217fc0228a27064a4f5c3b1913f234a23e4114840b116a3c2a091d2f30bfe254402283250282261424f8123019e0af436b85db15c6289cab68459165a30ac619974317de302c9eb84b30ce2012479f8e9f27aa2ccc4288a6b2aaa4c8c50d8a7e88b30114192814112a2261424f81230bfe033c15e85db2ada247c36b8a2709ae31d4aca8bfd1832039402483a727024bdc5438a9100b627a44f5808d029e3cfc738810b0c9e116432d865926ca02a4393889b2282005226bc5ff019e0af42ed876309f62fd460883a7046a135c7188ee689af033c26b44fb8ec617fc06782bd0bb612cc27d8bed046a469455a89cf09af0c2c187830d09ae016a27dc4b30ec617fc06782bd0bb6039433889ff1576016c185830d09af0b1caaa449f98724bcc6018c7b196e00b45cb80e50ce208d41d3890b222248aa091c1231d95098641a9044824701141928985028225441e183b9024630e46018c7b196e314488c802c82470ee43ba81410bfe254444a8811091e45343eb82ed024650746a74123912a1dd41dc8051024508863bc877701de401200bc0cf00a238744f383bf002e098411082050e922e24afe9705119d005e20e94af083e574c2ab8f79122a005c4d3809725ba4292130c36306b60984433449b81660de222cc90f093d0f760e2875e83fb07f4093816a877700542e6872727c10e0639384d686eb0d1c5148a31139e37cc3c1861a86db2ae45458a2d06ea051411a826d01ca0e9c30d8013069637ac9b08403140109b611a83750bfe2fd454f88011f8a186c6b3935b10a621443b38ac8824720446bc868104da3b2c3eb87d902464b3c1b6801f0936099c04b93791d6a4e743a686cc86db1a043248503203628141b6846f08ea3d0c3ad426d8eea2254247911717563bc49ec8d4e83f31a0497580450ede175445e84fb0be907863b6880d1b4e373c0f04141a26a2c9c0fc805b12a217fc0228a27064a5c841368141057a176c8a383b5061e0ff44c2802d251204049798c03196e1d8c22c426d92a20114b9081f900b60c941da89852b3200b45bb85ff05b228dc34b8045064a0e9c697866725ee314415e81dd102a033a0fcc045064a17fc4a8805104da2c9cb9083b5070207e21dac04527d50e1e6258b4317f90bce11a934a84db3e8c1c3426b84d609b417982f52139)) (q (ReplayFast.packedGroup 6 0x24c2e58c3115e601a462f82af021e0374118933903fe1fea087cbfb0b9630c482b810e855f0ba465782bd195a260c195410f857a32b4642867315f2394c57889e915ee34c457983690b9630c41d48093110a027c5a28c951fb614bc9fe806f0dbe1b840878a19055d108e1748caf057a32b42118092891b0ba46578c1701260af465684658fe6329c211c89d0ca90ba615e8cad0b9630c412e8c73182e0ea42e9842312d253a41fb841117f6371c62f8c85061e19cc750836915e608341744423857a32b42e58c3104ba31cc60b83a90ba6024c36986fd1c023214211830711ee1f8440c8813194a329c23289370ce619945fd8c95040e59c4246847c88cb1d8c2e58c31046a0af465683a90126221404f8af315ee240c6988ea714562fec62d8c4884bb172c61882bd195a119465287fd096232bc3058ca70ec613ec60b823504ba1bf46428d671a763c2212ec5cb186211946528c17046a182c15e850d104a12c465784fb195a1ff44b4825d07ee10442e88c5f11ee3e0c239836924c22bcc34b461f83e2118227dc5cb09f5182e305809289630af465684b10ca9182e44a8ca8896312c4049446588ca32a2246c2f71f31119604982bd195a481c44b8655195d0f5e2e9881911d9024e0498caf057a0f5c656409381260ba690e8ca48127024c1748cab020a123430584650e9623a423e460b891a0ba43568caa89ef08343ff82351dd912361748cab057a32b42e58c3107ee10446fc8c5f0e02174443888ed11e61f842398c170ebe0ea411a86611eb224da082c1051bf21c042e888710eb611cc4794105820a119473d88e9200111962e893fb04ba23ac9a04105820a25a4b1e8e7a85d332a43058b2b195d028614c8293091a00542a889c90141024e15e8cad0b9630c427b82bd195a1194658868505d2024c30f8cab280e23ca30fc4650e9a32c2049c465196210b415e8cad0c3e3e1462487471bf2174404947478e9a32ac6e38c850b9630c418682bd195a174c63994070cde4fec4b487e10da624dc5798af1156e379c67b8747194e348460b4747857a32b4337880b194a305c11a91528d7f110c908461f857a32b42e6809288cb0ba4216844d088e114422790df18be00545c28c49057a32b42e58c31195e1d1c51b8af31bba042c23286bf1c7e23d43f089370cc21d74a018755040a41442c68e130e11119615e8cad0b9a262465542e9857a32b417484650c3e1e1c22880150b9a1e0a3c3ccb10c3e0af4656877f11d623a49fd86848c3f119415e8cad0c3e1e0e6558783131232ba3c1c9652a72258a3bfccab0e9b0af44c38cac8d7f182c655461f8c3e0ba486f8cb108ca0af46568983195e1ab6082940712d11a164c18cae8c3f305c2368469057a32b42e58c310eba1d6c330959b195e187c32ac9831961187e21682bd195a3d942238c4918be3e740348a3715e61954690820d0496329c7d48ca48b97187c65582bd195a172c4c18cb109621a1234bc661126d1a1615e8cad0b960f5e4c183d7196119c646489368cab0af4656809f085a111c8538c5e8c9f32c4a818ca88c9317342e88015295e36ac22783052b6118e62258f548c43214442d461f8b96182e15e8989195917de8a5892c8beb4c5c99689c48b9732bca148ca88b8b50a46bb89ef05923a0a0f3ce15082a079c67845b7840e1a3c0528f49295e171402944fb98620af465684f78752305a26bc9e91e650cae1958cb0898f4fdc03e44b1912e32a224cc47308ea0d8a196c32d1b9907760ee83f082bb0574a32445da0fa3ea20eec05d053d05760ae84cb1a8e1a2ca1a863482bb132c6a3880f1c5e126463193771f82244c3b689ed0c3e12c40ae81dd01f65a1c90f845d1ed50776407876d13da132c6a38e2f0932318c9bb861f0962057431081071d8a070c4b29547114e0774aba44b1899621ec46d80fb22e505764459135101e126430f85eb0bde041caba880f099638bc6a38c630eda27b427b88b32a8e21fc7628e930a8a057486f8fec8933132c083823f1c5d1166083862b0c5e131c07a807a870f041c5b8438190ce17ea1b6c3870b7e1264626845912a2479c5938c4306da1a346278c4b130a554c60687e9070252646138b831892125c62395570961116624f8c5506da11643608c50893f2544038449980e204046228f4718a211664c28387808a315a06bc313021e035c8c64381a19a0db66228367820201c2155c2ab06950d4618f8d1686731a4c2e542d99afe179a157c3ab01ca3b9c78c834b062223fc201882883f319fc0fc426d875a449a104c2070766102c220847a83f313e44098ee912825144098865a82d30c1446e8f4c82b30c1c89d40dd8ba61a2cb0b90df01ba1d7418381ff02b1051640c84cb0d16174c8b94141876217442e68f851ea9048e2e992b1020b4f4470041018246040461b83bf020a04040228325130a33247658208824707e434d8145020204140228325130a05042ff833317360abc79f81230dae0af4067805110223b2c02d8dcf07320b641b38a3717fa34bc62541238bfe05140fc869b020a0ccc0a082af1e7e0114192898517361984080808512a2289c1368b0712ba0ff402d8051057a1c3c091830d06720cec0b493810772373c5438a8d1d961f844f48d252ada3594b8641238bfe25440228a27020204140428141028a07e434d8333055e) (q (ReplayFast.packedGroup 6 0x17ac2628631209e52645d741b98bd63c742f581b92ade19ec318832f2d4e38920dcc67b0bd606646ad865b0b6a3524282419981a6022c02280711e8e544c19240d386ce034a09dca23241d034e645808b803a022c028813b0ede066440680d3163236a46d38eac8333022c0388101191204ec022832500a200741b68eff008a0c94491807102024bac40b8da7164e1a6c7ed8aae827701c4080808b008a0c94028801d0332322409d8efe836f1afc902413b8eea2254408914d0fae04ec3ec419980e204044348045064a022c3038c8718261fa400e96b3167a0db44918623164e30b497995e318de0c341cd89a517ee101420180491b1e1c645db8a0b022235ac4be89ae82770bb4a0e884481a71dd414c9373233e1b0a063c2ed12320fc2045c0c70116041c41585ed1fd206e400d81df01a6108cb57408b8116031c0cc832f117a20dc1f6813b081a50d209dd1cd033204ec06182af1179066609d80c720d61dec1f481b7108612540cc8b5b237d066609d906b07d21dec0db8843092a0c8434681990c6106de09d906b07be0fa406381b716b6163403d82c5037a4eac2328196837b031c09d906b07d206dc5ad81bc836f41ac190813b03ca18cc31581b71d1d079626084c5079a1a340f2862e879b022c09d80750306226c1e688828277022c06383e320d60c8409d882f07e200141ed84c10d650f6e319862b03863a3a09dc0c701160f8c835813b07ca1e1426083db00f50f96063808b07c604ec0f2d06b037b0c840ccd0cd175d04ee063808b07c601dc1f281c3038a06f41f88299027612f431383e7002a06640f28dd487cf16e42d6875687cb1a348de43e3865e3cdc45e43db92220cbc24a960e865b16345504243907a338c2aa904f00f504ee346904e811704ec121832f0642031c84e8293020e3a2434694351baa4334315862f175e022c67188e716ad090e063909d02760a4c0838da51e220cb41f783db0d1a18ac1218b23161e53ba1edc13b052650d21b8c5e12eea18fa196c13b052650d4063909d1b4a41ac06182af8d1a14c209dc0c7213a04ec157906b01860fd2157c2af0276031c84e810712220c841978845092a18ac34a8baf238211aa157c13b018e2d6c0f4807b03c60b2c1f683f1064243348e041e3a8fe341a09dc13b03c607a62c6857f1081078e063813b16b642740838e8928fe0fb4683868d065e409404586308277031c84e81070c5e18cc34887cf0f39031e06383e5027636943ba876120d6064c04981071e22061cb1b80c307ce0f6c216801d06da3a2435f84472bfa50ccab581e3055e07a4a4f90250f3a2e94420908b0c6507a6192800f27d607a429542af8cf6352c70841e9861a17844868985147e2b045bb41e39d1250cc1928093085a221415788991ab6295429593eb12ea17844d6413b818e0f9483583e7239a1df42f681e900ee3aa474486bf027614dc45485d52c3504ee8e685ed018e07a41f286bf037606fc3be906b07ce354c2d285a70939031e19680c7239a1df414d933701a604ec538929b0d0a5564a4e857b29ca00540f1849c82770cb4063933701a60a6c3be840f28fe119c685858729ca1d6a069c29b000a1f42063c0d3018e118c7a540d38d7e41ac3bd855b07c6211415785ad0d1a3472063c01d06da111c1968e89088a1afc08380c7065e22f41f987610eea0a4c418883b106e0dc406990cd0ea204ea1b8d433012610b407a956f01e201ec1b885ab286a163c313958286e3356c1b893eb1a0639342954371a93e171c1b840c7864241ac20595fd266e031c75f449d8d1a1d5a196c5ed239a17b435f955b0aba1bc4a2c86d128fe0a4c15783f312225cda163c77d0659079e1938d16803b49ac0288701064e0b1c0288701166617f424f83b91ba61d3457783270ef6245424e84a11f6e11040f38ecb16fe537c02990dd107a586c00e925e8e9b127c00781010772374c02b80510e022ccc2fe8045064a402c43082690e8f3b2c77f45fd8bfa473a383d02100f51c061b38c8a8d5b016c6344697863e0e4c5e993448d0b1df45f3449b816e126a32ac8750f3e5712327c7730eda2bbc1d993448c171dc43e545cb86262402068cdc708223a242238f7112c63eec3828707057e034227dc8ab155912c61908f10891b102c1908b3a85cb0b9474d88a085cb4b94172446583be11f21c7c3b1063e0e3a22cd45105365272211cfe9105607ac0dc801a875319d46f04243820e090c22c42bd820e090c1c3410f864e114c5b183f48127024c1d48cb1021e108c15e8cad1956262465784651db632a2232cb2b2e7d108e32783a9821e1dfa195c3b7064e2ca2087c093021e0ba42588cae85d3236c46e88711cf637e4381820508fa1d6c157c2f704bb07c42dc8014821f024c15e8cad182e0ba46578465021e1b4c1748caf04ba31cc15e8cad0b9630c41578af31bce0da41d4832b01ba19521d4c2e9195e0af4656825d18e6174c34c8e0f0ca90cae64282bd195a305c1d485d317f64fd482b8ea70ce618744858fdb094a3b9c33f8545046a206465242af85d232bc15e8cad0b9630c412e8c73182e0ea42e98983126e32c433080dd1c1e32143398bfa821f0ba465782bd195a172c618825d18e6305c1d485d329d22fec246810f130624dc658867301ba3212087c423194e123412e8c730ba653a41748caf182e) (ReplayFast.packedGroup 6 0x3c56c43f3801e39b21f4c00f15bd0f9e00788c287cb003c3434011801e0042105c00f04150f8e00784b887bf003c82e43db801e2602060c00f018102fe00780be8207003c0814195801e06521e6c00f225d0f1600792d88787003c81f43bf801e559a1dcc00f2ae90ed60079588873f003cabf439d801e561a1cdc00f2b950e3600791a286f3003ca88436d801e54ea1b3c00f21a90d3e0078e96864b003c6104309801e2d6217bc00f07890b660078c528577003c66842af801e335a130c00f18f9097e0078c9e84bb003c34f4221801e323a10cc00f1875084e0078c0483c3003c66141c7801e32e20dec00f104106e6007882482e7003c66e40bba15a178405d918713a6296c3554151820e02441c38dd90c61052613087d6828725144f0413b8cd2138c338410f98c22ff46258c19062a22ea080c9011445033e3f98ea68197362486f80970136115c19380cb0426513c178810e818b173c29f401980322e7c065950c811f0cbc0a84019803250cc047932d1db5028641f80a11079023e00c808f12f650ca047c0190ae6111ca1940719126050c56e4019819605cc00c808f065e064c14d877d00e22114507855d0d7d01c600780cb02e601c400c408f819605cc00c8191011e003c3bd80cb2aea3dcc055c89b02ed023e00780cb02e600640c586b70afa4094aba4019819605cc04780ab1c0a157c00c40ab811e17e42af95d30d9d023e0658173065e023c1f99337052646bcae98308811f032c0b9808f28fe155c6a986eb15cd023e0658173065e023c2ae88390d7e0fd2047c0cb02e6023c36886cd235e0a6c58e8005266d023e0658173065e023c5b595d315cd023e14992a707e60bdc1658843121e09743684019adea16e43bd82932c1e0b2c1f8931d05ee0062038c191113655d202dd02511d901464a586b0808b457c1cf88a5002900b633986150c2e038c500401d801e332a00bc00f193e49b4686400f801e526400783bf005a007402d804500e241d470e89e7064a04048608c830cc22fdc609805106da50b418a8e5507420de451e89f51a524a7c64480931d96322c3ba801680a301c4080800f008a0c941df874700a2003c18f80710202011419289e71b520efc34b93a7102e3bfa028c00f063e279c83a83bf17a61cea007c00f015601c4080838d1919003e028802d0a1a0784055808f001e04040288811160a2fdc0168c13009230b41d3801d00b601a45068c872bc6200413f824b091e322a055c0511e8e031486680ab005a14346ea868d1fee2b12062c0511e8e0314016801d00b60114038926b064a56641b689850dc50316055802d0a1a0312055c051005a14340f0405180a2033c05586c100a2033c0a486e902750526028868d019d04ee02880cf0bda00b4286801d0c5e4f1c31540ab80a2033c016850d0292208c6ea405181560d9c022832502763224935955300a104ee02283250d020d9c016850d123e01440dc8c8d25d64bcc571813a83730e34038413b86ce2fdc00e805b00e230b40348a0d07fa0c3c0228325123e024c01681b9191a4bac5538c87182624d4af18049074e2694514827f16be0db44e7824f232e0b6409d405180e201141928681005a143400e805b1c5a4334712926b00a20e6446a836d27961bec23884c5219610cc9ac810b06f2261451b8069187102ae1b38093005a143400e805b008a0c940558c2f185a30d456792f30e1e49ac5f7836d0cd610cc7b781c681570114192807106ce024c016850d003a016c0348a950156178438781bd191243349358bff0cd622e20dec093008a0c941b380ab003a016c0388069152a00b404681bd25e65d8a0dec02d008a0c9400e805b00e201a454a809306ce02ac0468661146e0c3c28690cd24d624fc1b68399086649f40e340ab803a016c0388069146e01141928c83219a49ac5fc836d08660e748fd402d805a02ac1b38c6e8157011401680ab1b9e207424f81bc815700b459380ab037b003c0808d82805b06f410c80450442451c89a802c84430114a4f94870a5508660de8c7104321cf463c4219864a06f4638801d00b601c49359075219a0db49e58c2b17ea10cc0348a37182222ec4c28c771e8e31ea0dec01d00b606f4022807124d64334a4c868d064a0db449f8bf5279630ac219839900d228dc98541bd96d21a4431b893f07864fd40de8045005b527c348893f077200741df836d00b60c9403880ab076a4a24016898507fa269465b41b9803a016c495894f129a024c06581088333032c04941578cae2c9432d40d392220882045c25f1f31014633d85eb0c5e4dec0ab8b7c803b086402883330116034c346801d0d7648d200ec19900e201440698dd50fc200740dc951f01161bcc1b68093055e326460d85e105763e4c042838519650aee0228199055e01c40698dd512a2205c1a742af812606e404588c5033201c402880d3008a0c9400e836d061a06e4a8f808b0de60abc7c989cb1a62544ca4f86b4855f0664038805101a6375410c8951008a00741b683330372205c6a48a64843301c4080808b219a322a028c08b25e630dc0388101033200740dc951f06da52640288fdb19125c8455741e584320aea0dec691103615020dcc1bd011e003c080808b191606f47d181b90332007489c8496837b127c0078045064a26140458cc88373034c89c867b0372)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c762d7856089f713ec38e48ab82de20aa2d3c6570cb213fc2d394f6914f155c04981938326064444d48a581ee2452450c76d1e19222e2f586770e52222a386c94f1c51137e26f870d2019225e81386b8912741ac75f836091175dcc32c48838aa6024243fc983126e30f41d58c0690fb081c34780a490e311041038e590d1e49740528307116e5afa434c18510963962194c2630651207e38d8cce8f87300477983ab0c32346c49b47b781321eda274c309118e004440f8d9f23f21f0c3fa84e890cb0b644b583bf0d5a0f949f247058e0a1a3c10392ed0b0e2582426c8a3155121162ae86c6837f173400f832f2112354c14d81bf081e16c4956875a9087007c8448d5300ee158241dc76f0efa2a221eec07b2c520d7412e83dc90731aec3ab94af060e217c1e98480906f155c4214835814233c2418c40b0ff64dcc35f801503223d420c9c18b0ef642240c946eb8da61baa3bdc55f0ef620f2417c853046e1e3a416d1291751201e3fd85572862024c36381eb100d1af6149960f0d7e1af435948278aba1afa3decfef04b21da448042599fde1ef43dd8259142520967f78a130f81205e341868526e6514440b48238d06205a3fbc55d0de64a6c3fb4821a6e61dd4342883d0aba157c2ab86bf002a2076a3f808e8ff71dd445487fa903720f40bb855700f5205e7cc8e26902b504c61f48118dae1cf2407d025003920365a5801c900f005414b853690073ff443d47fb8aba20f23fcc76d1a891fde3ab85ef0fdf157436686c68fb7103420792868fa31a242ba8d608f9f1afc1f744b98122475425c8289250d1f2e4808a828f8f548c3e3408b8cb60e5c32e808b28a11f1eaff83908f6b064c36547ad802a41f48e347a18e1e33aa3c3cb41137d1e1603c80750d9d1e0e40091ca8eff1db44058b528ef31bec37f86fd1d22407a3abc6bb0d8201ea2d9c5cd0b6658f4a9842f5860a0bd4479474d90160cc2178c30505e223ca061c19701851d1e02483a105011cfe0c886d103fe1b2c2f683de8e7b1734366875a8e771b0c3ac473590161bb2398cf5d00291b8e0c681f28d3f174c787467d861a08a410386eb0cfa50d406a9723068e10b45148cf71a4116a61838305286a01ec86f82050eb1158e325952529c5134e9ed8a490266173a1fac4630d9615fc2b1405d865e0054269805d07e90fc62438b1b0dc62d4a160c15d22ea202c39082c128fe44841f88445088641f45f186ed203623b21f8c80b0e420cbc3b687a9224205741f895af20221db49ed43f18136227c5f187d8858351fc890880b0eda110453b869f03ca0fc40c6818720fa2dec03d903d0b520b02392c2552e991c863b884c50f511bae2f590f28dd31bac37443f583260fd238fc30d0d5a032c16c46e98dd201ea384c197003603ba11ec81304791c0637185f300291be61cc83a721de084a37bc96312c21ba46fc46f5874e084a31ec6c72c5e024a2d3c7792c0912ae0bc817582ea25da250c4e5095a396a1d9ca7d1536496418d891a8673200c60f880918f5034e1d980d2828b05142d3887b0671122e578876913d235ac3f742e186e60b8222ec63d21bd0dce5a58c3685c312845958c368237046c245425b86e61172069c76d01a501963bc82630955001e3df82e104b6001c4e1405f80be019210ac9090429090e3bd824280171fa400546b58d6a42ea349c4e30d251a462ed9380847b457411e46678cce1a42050c6850141188e3b886228bf31c9c2fc46f380ea5902350c6a10e7d1b3e350870880371a8400d41978d42065a2b2c6a10ac9158635085608acf1a842b340938d9e024a363c6c701251b2e3658092831f063c04941938326024a0c4c18901251bc637880928ddf1bd404946eb8df2024a35ec6bd0125062e0c580928323064404946c58d8a024a2a9c55301251ba637b80928dc71cd404946d18e4a024a366c72101251b0e38f80928d831bbc04946bb8dd6024a344c6e9012515762ae80928be71cc4049454f8a9e024a2afc55f0125155e2ab80928bdf46bc04945ed8be6024a2bac5ed0125121e3bb801f09fe4f6a013c027090d01962ba806480131b5c0044513924a1a22147c513051d090e2f782428d6f249c794448b91f62672005c00b09151ad63fc94a28d3f007c5c0469b87462aaa20dd06708351a5640093008d2719a443e4225844a0aba01dc81300751a462ef89468d1b23f44814687876e5602340d71d04bd19ee2358ed082ff1a2c0bf426d901209b21d4c3ad075119c60138ac88cd7249c54944899012122229dc7c70a7500060008a4e8c9f247c633463f90122bfa317c77515c100a60148a18805700ac50046279f3252c2311c8670c9d0cae7c2832a8b6f0ef42db443d902610f2066c7770199181e4918f308bfb0c843fb4453864e114a2fcc5eb1e29175633a8bce8b9f0ec47b445c78eda2e2a2d5c0051239169e3498d088b4b227c7d9458d8eea410a2bec80f248d15ee34590648ae71a3ca4145418bde5092180c079060114de3ba86c28a634c9c1dc452b913a3ea2270cafd038d130643284e0897b424408444b98ee620b2250d4410431127eb8882ae893b53340f04497aea6007224ad57b003911c688282ae88d7424c08440f381e60c92233cfaf06491196366809288c71b44049442392221de413287770845115e3b887730261108e0988396801f) (ReplayFast.packedGroup 6 0x1c3621f8983184a315c88c8c80870700f421f8c55180e0e0c63f43c18d8623421b3c03d05e607e405f86b50e0a07e408289230faa24dc5798249007a0d9c630806919750d9e55b836700d256e46078bf318b21a349174249912a1dd40f3817728a2092413182c686cf00f46038c7f0782308a179c367001e0bcc0e382190442084c12f82d9003a1c341924733881e0afa386c03d061a0abc11a9119037a098436b86f685e700f4179870599261c0e4c18c9085e700f417986fd99761ba64c18cbc85e71ad41b3800f071a1ba46048c2518ae0bcc10646e98d6a0d9c4c186e88def22543ba88130ba639dc8a68bab060a01ec3ab82052c7a1cf445b46e9807a0e3462a803d180e11c4611887f05e734e417944d5807a33321b3c03d073a0e341b382af038e0864110821304be03942ec8325003a0e9c9b48775112a09842d290811026174c7c284d909e6123c9f388ed04c618bc8128041030207fc0f9870b1f8e1b421c8c1910e7e4a9c3ab4367807a0e34082836712464fd444a87751026174c2d29081091e45349f388f511da3e14279824b04c618bc17d902501ee13540c0804103fe15140f983910e821b4423781c901aa4aec0f386b50dee1bf464386e918251bf694796388def00f465d8c230dd31ffc11a8d8d04191ad601e8814884b260c61f4367ab92260c5334105999e034601e95ba803300f400c40c9813e007201ec03d013e034201ec425019250a400e803d133603260828367020a371c0644105965604120dec7c91dcd04160de8b2b0209126e1878af315e20da467b8f83068e0fec24d80eb13aa26d47ee44218b9a3e12208c3d308f9041600e8421020a10445a686b5061a322c66785db05ca4d742fa90850e1a171235ac81f189d10461708c3e820b041460e42e98ce603943c44105820a32d2091c6bf002a07fc23d4105a6ba0414208820706ca003c4a593cb191630dc63285db08661ad433084952ce2048c174870b110a3e4c9f146b5846a176c3ff894b041a2bcc6f383691cc23f7445a9115119e0d1a174c207030a174c40981231c020ba48c9441186ca003c6458c3718020bcc339836915e60832082cc1d196a4d743ff8105040e322c61b8c4f18ca2d3411a83b7214206140298c79092a4834259807f193623e45798847156e5762101c3b70a41041660e8923020a32d46458c3718ca30043ff8673046a0c3c49b8d391dcd041649193f5196a322c61b8c4f18021ffc2ed867308822c3410185d30ce603942088ea7126e1b4c57996551bce0ba473d8619020a08140c184a51eba11f400a88e70b6a14fa300c431085e26dc4dd96df12611716a318f9319f916b60bd81790021161e7c9873719f90dc64a5837088a3071c11081952c0d0dc63878370840730dc1018c78889b07fc225847e88431bdc4398e7b0dd2380a15fc6bf08f9080e25987c2837b00f400e40d19656007202ac18b0d6500f6487896b033203244f78d770da6211c2fa84250b8a50a415f86fd1c021c347c9805518ca0a9401e916704060fcc04f838d212e18045798ab71bce2a6c5a48315063a0c6c6258c45005a2fc201ec0c90842243c6bb89ef1c020b1474e84250b8a015438194290bea35d43948f9f1d0a4eb42d693e1161600f432f40c9884a243c170896b013e2d34068873308a23e4c0648df7120a0b0c632830f037a459c1c68a9b15e618020dec90f05c2114439980d10192319418782c327ea24146fb8f93037a368c226897b0b722d3404f90bb29461bf41fb8df90b16161c49d8af30c0219849cb83da88a3243c67f80d19656332448785f51656114406890850d6911464878b2b0bea35d444587291f3e114435a8e85275a19842d691e10cba500ca2346b5921e2cac7c98173001e0b840cc893715e62bdc5788ab71bce34c44f486b5191623c465a8c4f193632fc45a8d9b19f6343c4318d048d6b2bcc5958199013e35d42238c8b279637dc7d840d1801e243c170809f21763a2439980d102e63e4c9e58df71116528c37e945d07ee37e4382858b12762bcc49b866107b61ad431a493b86d22a6c1a285d723d91cce2fa890e84030ef410080f902d9086e399951704364ad249ac4c5031124ae1d5924e8de73e143e346bd8ede1af42ae86f292533e1459449278bda1c0442286cb032200520abc91509fe055a492c98d0f19248eb64846684070ef4103820292431c3c94f934d12e9247e0e78991244d24766288c3919820c34858491983621b92487cb2b121d244e2ed9028921f2e8c5958cc88b47046494f445b9c7a34320becde702fa460456844299696322a15fc99b08520afa20bca510f1d0afe6bb8199082e0c844b28e01057e37ec9c78d3508b6030e00d80c28287050c08e40718b4601c20bec5db1bce05f2481c5df0bba2bdc6988af3156e20a40198a611326359c005417d94fa185c0be925891fb348c31d48fb8cca19bc65181f9190123e649b944315e61b4c1b4923312d123c62ed86d929e123a636688be91c71b4469e407f8cde01fa46ec1910da21b2a2cdc94b0e26166c35448db8bda1b0c32b48d58aee15e477d48d18bda33ba467c7650ce123263858de891872adc6f38a9b2dfa359a45cc6710dca4592430c861002922de3688014916b176c25a920291670a6c04747bd8bda1b1a3dac5ef0f690226463808915b61ef22e5c3110b95)) (q (ReplayFast.packedGroup 6 0xc146118279861a0e147ab86b683571ad40218b4d001206ac1ba8019013e260c5b08cc71946459c3328daf15e62adc6f38e61030a1b4c52691b1184906ae35a8b4d003200f40048cc50ec61f9465095f5093e336c02186b5013e36bc5798af715e22adc54d8d3113d20c34a228c5503561c5c9288207030a0edc0858dd10da6035411241ab807a1d8c5ae8c2328d223f2021c50d0d6a00240d58043001e09e417483758fca0d064c18cc685d300642868279013e260c5b08cc71812315c3b1867301ca0c346d7878915e6177c2ee868d156e0da47308901046e5b1480a886a84f300f400c809f16ba301c6628c550ce603943f2876328ce0c345798af905d2444c55b8de706d239849928e530bba4f244c98235046e24044d8804f15da21ac2a596d70c39010e01e867f0ba6010c66d8cc718120eac33980e51b5e2bcc57c8de71ca64b7c36183670eba042c0fa814c8087260c01e867f180e33143f284d504921b4c0218ea6849319fc2e995ab0ebe4fb47cc41ab807a00641c681ab19b6331c60491670fca1d8c1d580e51d4e0ba46d786e106262bcc4ac93d506d2152c1a541ab930600f400c838d16ba301cafa8cc519420eac07287e50ec636bc17493fd15e62bdc5788af906220c4c6f38d3113d2394c71d94451ca212b431d85cb126227ec4d9804f0356054a021c5d70bb6236c1b384f10085017e226889a8087473c098400980be203402f822104320924004823d032a0f241df800f05b20c3413c81c7047a0f2416c830d077e098419282350086241c30291112215010e0e3801d007a08f4130830d064a08d4021880100a61a0c157820706821b4c36b873a868300f43b28767055e0c341a0823506ea3f1455a8abd157e33dc6f98a330c364a745c780d507ee1ab40b28f5d021604a45df8015049616321bac01910a219c41ba4279864a00f411e82610d0608640e382af04f2175c48385db1e261b0c1fe85a70d5909e64008341046a4da402187670eca0e22021c0192446442a004c05f0432071c12480090086003c00e822104be198c13085d9073a042401e8325046a22543ba82d9061a174c4098221055e0c240c296710dee39dc8a688ed0da61c2c18286cf108e00140dd8279087e1ab499b9218887f0ff45c78433145a085213cc019139e2ad451493090f25010e02f822104be00243318261102609242758775112a18b2004c05f0442097c1ce8219038e09242758009032a010c00782d9061a0c9401e819504c208842ec81c7055e20049b482790ece1d941a083898ce221441c480a6868308d442984031f1d09e601e801904c2071c40082210bb20abc34a8f1312b61142021c03d0032098444a825f0bb20e7408482af06120c9411a880104f2035430c8b91150e2a34548884710a621444f48a591a4a28cc21f8e411ace4d6c36b870f12121d9c35586a90692461c021427980a622542ec8207076e53ac0b1810b024e00540cf8615150e2a344f48d25253e4524423843e833f1b4c408400989d6017c10c81c704921c340078325007a0b6412f839d021208841578309007a08d418685d30d32204c2868895027e0614b3886f71cee4534369870b06820bec367819f0c5e1d9c3b289b5001a25144d88a7b13e601340048a0d152a09e44cf8fce801317646f38a7d00d2029c0048eee8c5f00642ec94b9169e2aea316d3e7210218bc27980f71f6d13ae00e805f8bea017a15bc89d1696204c34c85d30c5a23d447690df058a3a0c3aa405f807a1c1401e824900be19bc15b823d18fe260c64042b7807a017c332849f1306328a02fc6b5169a027c124805f047a1f5449b8af3056e1ba435a8b4d0492017c11e87d5126e2bcc04f82b706d2379c55b89830e46320461282351f8a359c8a9895b25390ade01e801906d2379c55b8cbb18fe4dfc730803d184651a49158fc51ace454c9ad929d0af20adc338405f80be1ba4275805f0d6a2d344c184bd19461c8c6128937288608d4579895512b22f6a275c05f0d6a041412486e90032174c409850d169a225404f898311da0614b3886f716c212f46518c25108e4094369870b126e4ff427b819f15e62bc406f876500d227a4275470d912a1dd484084f301ee00ea02fc03d00321ad45a68105013e092409f8cdb194232ecafa870d18aa0c3439f8c7f26fe1ff403f944315e62bdc55b8de706d24a5454d8a6f0c321d9407380df00be19c411b929d056e1e5239fc03d020a1ad45a68cdb0e1a315444a8249027e143440985d3007a00641868cbb16ba027c2388c2328d224dc5798af706d22a6c71a8deb136a26c4026828305f623d2386c03d19762d744608471184651a449b8af315e22adc6f3836913d21c3463f93691ace452407392f511aa0adc42b470d912a1dd438688b1210110fe3fd877b0a0603dc775843e8e1b22543ba88132102123c279826301ee10fe2f78d1686cf1b0c2f6865885e702143ea893715e62adc6e28ab12bb108f67068813047a41f46fa424984920d9c5a582f319150d9e44e8f9f07190bce0cc80a316960b8426a9303001e300497b8c6484930bcc1b381c704320884109870d087e098412482d922320c92124c03d087e098410c81c7055e092419286ad074e48bc18783fd120e3c4a386c36700390e0e00c924286cf00f4382803d0dfa0bcc08286b506ce0e0c38689831811) (ReplayFast.packedGroup 6 0x273a021c0130012001c0f081c7004a086418983110a1a04240f0876304420c2402184ad11fe26c402380df027e013418682d9061e1ab42208e59064a0bec11a841681bf00f40f08109008e088430882af0426076c18983111aca2afc519834b26c2100c0154047807a0c441898309044212b447f89b10b96288c3068611094a0c3416c830f0d5a0c2c2e9850d0cc20abc460801d10a61e2c0158405069628bc5168e351a620c94a06920f05fe011c026827b0a7a04fc0a5824b071a06cc32684f502de2182021c219044207843b180df1216010c0c286d30355010e01e890b04420abc1c6804303570ba430d40df803200f418682d90cc20abc18488c101aa039c072860f067a0cec1098791268e2afc583836b12ba214c428885b24ba28841928047241d004e00381c7001207843b182210432004c13081950fce09f440683b501be003c0d585d70bb2176c12f86c329820bca0d5c0192a65037e01e81e10fce1d8c157830911820ed408480df0bbe17740d581d9045e2404105823707121b7c435420b880a1b8489e41d9a222359a0d5c03d0032230418482af0212037c2ed85d904be1b0c2ee85df0bae1f9c3b180e50c12084c10590fb05b206ac3c68d2527c2081c58485cd0eb225743ab83f707fa0c1c15f86ac8357006407280e710a6214442d867113ba398412b8a37177e0ddc0ec811e81bf00643f38763035644fc22889cf252e0e0c5358ac30dbe2ad442980df0c9e359c117806684fb1f9c3b18221066a09f40538108866b242c19a83371be109f6110890b04fa4da4192427d807a0c3416c8221055e0354072821327ae442412f4013800e20340094203803206642ed81e10ec6039406f8213137a2ad44e783c521ea0db2053c30f0e3d004e004800703c2088410c81c7076a04240098399001e080c05385d70bb2176c12f867f200e236c1b384f109ea04c400a84492385029e01e80190ec6086415789cf156a0094417803d00320abc1108763139e2a1c0538ab515362b0c506800f06ca143410c88c106ea1d8c18480e701ca037c19f885b0f2226cc5108a41005601341d7940d049e0bfc13e420383c200941014429803239d2101c03d066e0cd4189831112161d8c11082af1be2080c0158853137a2af46f983758c2e1b4c0c282f384260e9c1924203807a0064184876312160cd419b8df1095a172c53c84b5061e1ab41858109055e1b8430b8a871ad6296422083250df20e9c12f8213288a59c40c28e590a921c2c18386a90ead004e003800903c2071c1108013004b1fa41924013807a0ed40f08219038e0abc1798203004a004c4298403046e0d0c6f28d64804b00f400c867f0ba60abc20286e101ce11441a285db145a1b0c58395ab0eba25743ab8847003a0c1c1e94013807a006433f86370ba614343b182af06120dd42ed86c32ce256ac3ae82130da607d407283891cc2004c4f28ac3145e054c69296c510b60094531800a8713177c4c9802b105218746f696c4840700f40e3821905e607843b182af12160c34188831305b2080c10980e508520e24015854b10a6100c1a58de513790e2600c84050dc20e2430b40438da61b5c021442985d21862179c03d00320ed40f08763055e097c2ec82f3139e2ad45438a29085211444de885306e9114620286e101ce4a321bac0190ec6273c5438a2908522ad44de837512ae297a214c0df230225641a2437580321d8c4e78ab5137a00ac4aa8aba85e700f400c8763055e0c24188831305e612b42e5837500c2214c2018237137a4a8455f8b07146652144ae4375803212d4256886b0ce20dd420286e107132a445458a33160e0d2c3c5895c86eb21ac33892da85e717641798213030a1b4c97f832485e747fc174ca8d1a4a1e440edc2350649019e0338829150a23fc2e084a909ba1472003c00703b610a464941db807a1c0a003c03d0032027c004800703320b845a585db1f26076c65d86d7010a09e44e88b0712ba0ff463082e501960ba4299800f0b0d0ba600c81db013e001c0cc8b4b001209e417085db05ca2d3417485c484f30b846de830f019631820edc0071696076c24a82e1169a2d2c17082f309a9076e0049463000e2d2c0ed808503321b5c00485db05c23a9c13c82e90e5259c460042e9807a19845a585d303320e34a748e0f0f0a3a0a13cc2e103321b5c13c8b4d126e2bcc6f388f10f7109e65a58cbe83b700f4003819396963332003c03d000e1bf2025c18b204a064a021c6c32b55001e35a800900861cdc003804b06821d8c4c18c810e4619bc0ed8af31ac636ba0edc66f013e2adc6f381ab2d8a3ac46b385dd10a6255411786710c39012e01e873718fe4dfc337804b169a24da025c03d198a1d8c3378b5d013e2bcc57b8ab706d206ac53795f91d62176c2ef85dd046a08bc11b86c311fe26c40ed8c0700964f842de852683b700f42ed8b5d01ca2c549e485791231001e39b809f0a6609e41a087631306328c8b38c810e46138c9ef802f035629ac54a8ac315e6148ca0c8dad1c9624dca3381db04ea001a13cc03d19b657d463f937f198a32843b181ab152a2b0c755896f283506ae00c88c280870024a30801900121ad402181ab05d2174c04f8983198e1d8cb3882030d863e6462b85db060a09e461242e9807a00642e9809f198a1f943b1967104061b0c7cc8c550bb6))) (q (q (ReplayFast.packedGroup 6 0x1892031ca2305fd015601e8ca1061a31542528b5d0bfe143434588690c4a4fd46038483090a51cc3368fcf0a1641e42ba86891089002601e80091976260c2fa8cbc801300f40829503077222543ba8007006e1f540298009130630fc6128c8100aa31b40bb943500c6328ca3785f9017a19d40738c08817b00f433b823513062d841dc88c1041a2bcc57b8ab706d238d49ad80bd0ece4a741fb8403036203ac60440bd841a2bcc1b48ab7046a13dc3c889570555018e01e9503077222543ba898318da05dca1a823516c22304334820d15e62bdc55b83691c6a4d6c03189090ece4a741a3840312ae03540758fc5181212946144063807a0064334820d15e629f41b48ab7130631b411a83b9112a1dd427b87911daa211c4aa895710a6080c41e8343069617842a3831106261abc0d1802680ab00f4a81898316c20ee4460809f00d22bcc10685d50cc219a46048ca328de081c79585f918ae208c1678055120e1d9c03186890d8648fa031c0192a06328c11a8b8f145e34949ad8a2d160e28a452c8d9307fa2d840318fc512ba12943754063803225544298851123624cc35586af0862167427d4055803208d45c78a2f1a4a4d6c5148d9300d228341fe830f0f1e1e444e788530a3209fc907824d143e285c47f80bd07a9002601e81052a06001c61e9469007a11c461187750772336c4608895006e31fc02980090bd617e433b80e118d605dca1a805500c6175460380e790fa039a031caf315ee2adc1b48a7d1c6a4d6c031878f1f8a24242528b9880c700f46358b5d03b6018c4ef40e1807a19dc2fc85eb112a1dd418780e10cea301c103887d1e56208c62a8097060a03c451b83691f060d1c1fb80d508fa39ac31840f18bf217ac41180970cee225430390e10496042c066836702ca15cc2b080f1204a0a5c42040e1807a0f1c33b88c116ba027c2ff820d15e62bdc55b83691c6a4d6c88a80e1120e1d9c0758c07040e3cac62a9623093503ae0248f190202483a004c03d18fe22543ba85ff194219a41068af315ee2bc455b83691c6a27a49ad811718d605dca1a812b12124a741a383f701aa03ac00490250316594a075c03d035a19a44838e410ece2d7404f870f253e46644da89d5149603ac204909505fa0002095c669041a2bc44f48af71c6a2bcc55b84f70f22038442382b100120a0c2888fce822f00f463f8ca10cd2083457889e915ee38d4579836911822d743d9830f222a0d1c06a81170d120384483812b180e1a3c103887d247e497431a81650da245e4268412b8cd2390431f90951ca20b4c4dd40e1841a2bcc55b84f70f2215dc0704117803219a41068af113d2377c57b8e35013e1c3c2f08e79233239044c6897915aa25d48a88890820b13544c4810505c2001c66481a915e6045c01b87d5126e1a8c64d87290bf204aa0d4c069045d00de345803681cf51fc0d840379026174c07381b3286a0b2c16288f520fa07fc01b40e1807a2d7446085ff15e62be41b48e530356215c11b8c5503521a2407081730cea301a11bc30d132e06b41a1422f9696028c632420b8e1e290a101c8470012021202ac009124e21748128443053201520edc03d16ba0c342e58c551446443c6038049212a0ac490741d98eaa48fc3ac84ff0ba2081426892570c69038601e868902e603846038d1f00922bb20ebc08f002906c61038f5d104502d6b6d8f9880c7006403185770af215b43c89399120e1d9c3b281d70d5e27c405a8900835700f45ae81b1035506a600c803d15f2394c5798a7d06d203841a58347034a06a448586ab07521c3c92940e1807a03540708c070d1e49720d9c81301ce174c8c99434836306bc0d8834a83572134373418f840a1cca0b9c3b7040e1a3ca75873d03fa0052073c8130d160614b1d93f520fa10f473b80a7860a0052026c18f03e5004e2e9881311d9001e01e80070026071c0d5839f02e6013400783e30039013600c803d055e08840cc85db03c21d8c15d8849043201341e282d9070a0c92026c03d055e066436b82bb1092029c06586ad07fa01340738202835700f4009800707720f9c00e4013807a001c00991d31921004e01e8007002632ec021c989196d004e00982e1169a00f400c80070086004c0cc85db05c2027c0d586d7131233043b181b3123a3144579830d1b5e273c3648b010e5222b4978955f15d506ce01e83e3199106ae00c803d0332176c04f8cc50ec6011c62a830d139e2bc46d7849f00af22b46664047807a0f8c26a40438026540c003906109a9004e01e80070771002644a8820800f001c11080130086003c0048261017e198c1e4825e8013011c02183990026001c1108219038e002419283a700ae191c1094057807a00641da839903c21d8c15782350fd20e9c109852104be17644e78ab514521e443c7861112ae0d22023c0070432010c0078009061e1ab422085d307320c941d3821329d2081c74685ab08f651fc2bf804725360072023c26900ad010e003880d0026001c0e38009076a010c0ca822104c2198c12f81e1017e0864023814b861e0c34356910f05b1037e1f686b31d2a3faa026c019068a39bc4ae40438032010c0038009076a004c0e381e10ec6088410c804d0c0618444e78a2903b60d1a026c04300120ed40098007038e07841108219008f0c9400c8763046a46944698ab50c0a) (ReplayFast.packedGroup 6 0x15d40048219038e09f402181ab0d5a01a45068a9502e2078437b8261049e0c9411a8b8f145e34943c78fc526b6241c3b384a505a61a3c31542d384c2097c10983db00923904728827f0506035c1698010849f1bdc44a87750fde071c13e8847107e20f4192828524622e3c5148d932d9a4ee4219816f05b21b2c36887ac82e3002413e82190d5a0ff418781c702e22d7c19241718012071c3b1827d04321ab40348ac304be5114506830f130a0c2400385ff10a20c9411a8b8f00e628bc5148d251b260b2c8d285e30bca0bfc0b88a5d126212dc1278ed882e309f410c86ad07fa25e446b817106950bfe5c78a291b2608d4428885300d22834013895310522884b6689c105fe4922241c4411e81031e3ba85750d1223743f780150532031a0d5c68903551046a1a8307081a10421e0c68b2672174c118963b030a41e4102889b27ea15eca9841d9800e19dc34486c30782236c0ec8366808719dc2f586890d86010c3ac86cb0a521962063c5370abe22f2047c775125a031c3ef858d019a535c35f808e80330064490417d803205f2238c0191a6d117600c878688a30064432403d807a1e121d9c019076510f601e86ce8177006405d413b803204ea1f4c01907d110e601e8b16885700645e14427807a5ae2112c03d0449106600c8426806b00f401a4417803239e2204c01908310e1600c838487c700f41f14405803243e2201c0192579084600c821087df00f434843ed803244fa1f3c03d26fd0f5601e95f487a300644e343cd807a3a8a1e2c03d0e71058600c8160877300f4afc43af80322aea1d3c01915c90e7e00c89be873700f424f4389807a12721c1c01907990dde01e849686eb00f4298436d807a0ee21a5c01907350d2601e9634868f00f4b11433f807a38ea19ec01908710cee01e8470833700f40cd433780324d3a19ac01926490c4e00c92588617006494b42fd807a4b3a174c01913950b8600c890c859700644e742c380322a6a15fc0191e2d0aee01e8b5c8563006435542af80321aa2155c0190d610a4e00c897484fb00f4157427b807a30f213cc03d180d08de01e8c90845f00f46694203807a33120f1c03d19b5076e01e8c7e836700f465041b1807a10aa0d6c01907a1068e01e8cba832700644ae4057807a308a021c5eb0326012c35f85f300ad009e4298620801300f40138cbb0086009c0d18b4b00123e4c13c8007035a518c00c803d03322d2c04f8c970bc22a6c5798e79126e31d427080dd040e21f4b38845d110106b617281a2835715d40258193104e024a0d4c6890cee015436187590eaa48fc99c82050b9a28542828baf0c69068e01e80270df9064e0aa804b28fe1acc1f78293065e01ec2af86ef01250556378885d114d045e02583ef1f161afc38080578aba118a013c057004e045c0aa88ad20c1055600c8057022e002401382e120961d8c3f28199013e05545798daf1312307c64e92fb046a17841618c51061a1a720aac057004e045c00482e12096066455b815519fe064c2f094da8327006404f89891239055601e955f144a262460f4057804e045c004904b007a0b840c58cd30332308ca3481550bc2015c650418b807a0c3c1868c6b019631520aac019007a1d8c04f8a9b199a33fc62a82550fc5045e013800700120b8408b8b4b010a355482587e5013e05545618af31b5e19840c58729131e1364739888512fe34cc010832d0b9a19e42d481b911e9062e5a58c9b0146006404f815515e636bc33681990bc22d2c3b187e50d46062c6078bf3070a191c1db8c40831700643b1830f07fa27445af8b0717da2574369818482ab00643b18199156e01a45128c0f05ca032c60a8c0d0bc2530a095c03d0325045e01e8193004d03ae4798ba90ba20a640f140e18cd2023205ec677204a1bfc102840f016a1d6202ac67711b5009e01e8009000e518c02a80bd01d60ee44c18cc7184a1d8c0138a0d15862bcc6d7866101c2328ca3781170202014c6408e631812483462b867b0a2e1c6208bc885113628ac8038c5681c319a43368c811812174cb388185286a217c92a8885113628ac0f8886918ad009e01e80191306309411a8cc707722adc1b48a7d00d228948d891a518da211c4aa895710a203841a18d1f12160c34188831318ae009c20c93610e163024b38805310e103862ba868901c22374082c1b901e3226c47688ef0b9a029a075c42500a903862ba868911ba4ce411886cd27da005205ecf9500ab00f40049463000e30f46628c2328d2336c3b183b9130e13540708c6b00aa02f45618af31b5e02b463f80f118aa54bc28793dc815b0924a1a86fb10be0c1c05683d32276226a05ec03d0cee17ac6358c23198a2d7455b8369144a4694423857713be0c3462a900711361a1405686270372055202ac03d198a1d8c6118ca100aa28dc5618af31b5e03ac62a830d1fbd015601e8ca1198a261c0708c6b18462d742ff8ab706d228948d2857713be242c1868c55088203ac6d78af715e234c44f480bd00aa25bcb1a40e1807a308c0708a3715e6262c6d78c550cc203ac650946f200e226c07881018492525c05640f1807a014c63f920d1cc6301a056c5d3015a0922075c03d0cd219b463f8c0701cf59c40c28869286a3e1442f83072b19038601e8b5d156e0da451291a5222a3e0c2bb83fb10ad02f63b1851f0a5e)) (q (ReplayFast.packedGroup 6 0x448428182170dd90136405876d1a8a1b0c3bf8f8507e207fc0998fc900990496920812506cd08d601280d1035b202c4eb885907c23adc8904121835a04840128043003906b60908025035a010c66742258882081c1db8f1f29d6058c23d826903862f7a0d6c121004a010c06841a1ac7a21ea0b9d671040e061436686d10eae0c0400a40438ede216402587f70d7e010c415889b0bde237435d86bd0ead04860b980250242331c61f8c6d192604240f1806915e605340cfcc81049e333a0a6c7f10cde24da090c173035a1ab4090822104be176413e821900d22a54012822504c2198c0f084e30c82042c675870b158628dc4f283fd061e25cc4b7814d0426097454786d30eb207d41238324829b08841308235040e138c331827d076e0c946e887f501aa1f048b2824b033e3e141ca4121803a08842f686c30c6e009410c86ad044a098413e8069158628dc4f283fd061e0784184878111821dbc42c828705160a5410980e5068a28a45188a2d1b2637cc583834b2d9a05bc14286cb107e1b4c3ab8885251a18740c982a5120e17742578a5310aa06845668153029a276c1cf851b1fde048214ac1e10d0643ec11ac23505b10a2e42c85ed0d8618dc130827d00d22b0c1fe830f03c210d44b88433086e0b64a60813104261b4c072928d064a241c2ee85df0fea193c274428784fa08640348a37061e078433080bf21f6099616c8433046b34841924225849e00720d6c173046a09942998983057609ec101823703b606cc1ea8ee1084e1fc449b8af315ee2bc46f38369148a3f7453789e9243644b43b4876b19d625cc0d683f90dca19c411241ada25a0c3c15d8f8311720aa40d64265804a260c26a824f9032174c42c80d70d3e07fc36883070eae1d6a11ac23501a1075e36195ab03ae1b0443d4235846a09364c1827a826317b436187ef0d8e02a42af865f026659140984235804a21640eb85ed0d8605cc4c182bb040608dc0ed8ee10fe219bc49b8af315ee2bc457c836914de33dc729912d00a6015c88a898b0b7e483413c8247009224ac08581cf0cbe07dc26c89f9239612bc42d41e790b21dbc497906683af1b0cad5869f060e1d5a0d4c7f30fe230420b9c689004a05142ba81a903ae05cc356827d04320784130825f00d2138c53583250fea007442c87ef03ce48fc6e486d12c89079e42c876f064a051413086890aea084c1ed91cb094a18cc3d791c116de238c3654173804a075c0d48689028a23040f382bb03c609ec10181db03663b8421387f10cd224dc5798af715e20da45378cf700ae014c4c591150b7e05cc13c804913423aec8e585250e2a15bc3cc85c083cf00940eb81a9028a260c6638c3f03b332046518c6d0fe219a40348cec83af051402986890aea237407b8015060a063c35f887b03ae3c746e482f708fe11e43ed947f0ea61d24266858f0aa61ed20ebc0f70d1215d446e8015060a063c0b98441064e21ec0eb85d1099a0bc47be863283af51fc03d828b08a503de34485750b9a1b34b1e86c710f6153c2d940d790b203c205cc9d716de447a021c04b105620fc41e881b0ef60a642ae840f03ad00fe02584630abe157419787ce804b00244068025076a0e740048109038e001c0ec80b9007d0096004880d008600240e38007004a02e6192803710020982012c0430012071c01281e0812b05dc38340438012042410c81c7000e0db4021824f007e02e435680f705b20c9401b8053012a081c43e811f00ea0c1c180913b20fa203c5d4409584c208d4186825f0bc21c3c184821307b6012408a845b01ae0dc4465918d087626d404a411fa86a081c43e947f00f615cca838b3081ef0024084836d0086093c05c86ad000e110400e8895213a041c0f340df8882081c43e83b70a5902e6004803f04be17843878219038e09f4184800700d228dc05c82d91a5e4384109810b023221f4192803705c2014c21f89b50ae61b6c36e807b054a20a205cc00904fa08640348a95141a071c0038325006e08d41708053003a0d3c3b3876505a61a3c103887d24ba0edc07d81fd29d6409403d83d9002900fe004800701721ab400e85eb0cee17e401f86bf112a02f440b841126e63e6406f403f8d7e401c83e801508460c148e3826505f213fc01f8295026102e600385f90cee17ac31b80090432071c13e8309061e01a41fe8a0d146e0c9401b8235171e09845178a291a4a364c9ad801d01ee0b6421990e10c0e3f4c0d680b9049a09440bc89311292277450e811f050e0124153828281ef1dd48038f850f5a005427f9157060a03dc1cb92f90261093e004824f0039037e6c087590eaa08140ff85d1002a51fc03d828b01bd093e00481c703c21d8c084836d008609f44c28219000e0c94127825f0bc20b8435682ff05b2110419382bf04624ea420842bf84fa1d8c192825f0bc20b84356805310e20afa17fc763134a255c1c242bf84be098427185e10e1e08d43b1827d0612084c1ed804921d2268415f851301ae223455a8a6906224d848d88ed500cd08c634585d3046258ec0c29339040a4fd435085b5204a418c1e042e1861e2e3c51982e0849f19dc12786ad017a02b40dc80f103fe1cac22284110eb1093e33b85eb064a071c0f0876304fa0c3c1fe893916be0b644239007113603c408081b882e3026c44c8ba88087002400e80070d12) (q (ReplayFast.packedGroup 6 0x174012878113060aec10181db02be08dc2ed814d0cde2bcc57c8de706d2394c478817b04f2039401784a700ae091c02491b91256073c0b0c1f702c2172c4fd417b8776135404d80ea82bf18dca3784390fb605ec26a40eb9136005435f8305031e21ec075408b8c6e51bc33b87db1b0217c49e180150d7e0cbc282830502be11e40c7925701160bda0bdc6770ede216405a80d702ca226c1f5875511d62ea20a4c0a9078e017401285d3103205144c182bb040608dc07b81b307361c3c26a885901ae0f5c0e58057110a1fcc49b8af315ee2bc46f38d3123fa47e429784d902fa14ec36984a5030a0cfa07bc139103203dc0a493f50a420484a3f846f0b09052607b867f028a20642e98543122e13d421e8015060a063a090d671040e3d747cc40a981521ab413e821900d22a5451b830f03c20424090805d03fe0524130817b04be1c3c2f084e3011a191433083db021606420bdc27d00d228dc18781e102120a1c0f081090bd619dc8038264829307fc356827d043201a451b83fd061e078401281450272088412f86d7151e084c0c29671007a07bc0f88325171a0b641db8dd108f607140d840a98242026401280a9198e078c61f8c6d00d22bcc0a48c810fe205347318937192630243308669194651bc3958129200e036c32e8c570a0a2854305867d1849052666381450272324c65186651ada24da054c0a9049904e60ff85d3029102a609081ff0396026402e80250f020a2c187817b13060aec10182370bb604e40ed87f1042e0534337833703662bcc3b0876b0e56379c26a88f110b2058413c868302521d6432e803d0152089c2824161829a2be47298af306d203940178ee7068a12bc159885b110e27e450181f7048e08e209cc17b130608dc2ed8203057607fc2e9814903660e6c38781390da6135442c83d700ae22143f9869b27fa3a9c2df80d504f2049c1db8dd082730c3c09c83f907f607fc2e981490366080c1cd8161046e0aec0c2827901ca015c3f993fd126e1b545798af110520da453e89e914ea46e44cc8d9b0a9104e60ff85d302920e6c0d9823704060aec09c86d309aa4594547885901aa09e41eb86992ce2015c44281ef0d36059c1db85be827307fc2e981490366206411b8185027209e43b78859119a4ada0bdc1ff013217fc0a289830406076c10b81b3087251bc39590070eb216fc37f943510f60c1c0bd83f709aa36dc3b7865d01521414151860a82f7076c10b81b300a6015c0bd898b04f228fc57d8e628517260c77041498e5619fc3ae412182421ab4012805d043204b4130827d00d22a5451b830f03c204240a482210f42097c143c22b064a014c5c6920d05b108ae110827d042602fc97b4149804a017410c812d04c209f40348a95146e0c3c0f081090292097c38785e109c60234322866107b6042c1038191864a014c0b583b7171a0b620a4c02500ba04b40a4801d02cb1bfc43d94350ede226c92a85cd002a0a3441f41498cee17ac90a862b0be2360426685050ac2052400e412d9032035c00e412180ba04843698191025a078c13d82031dc2076c18787f1042e06cc0b282370bb60534337833715e61da43b58de706d2185430b84af0ce2445402b4165804a01740908191025a078c13d9435060e1bfc43d8ee103b6080c0b2805300ae08ac1fb828704f2398c5788cf7131616fc26a830711360f4c92a842108f90a1e103920d08fa16fc23096090f4a19f2115c0570cee17ac2ff8ee1061e078c0bd82791cc62bcc578836919ee3e0c1a2898b045203542df860b0a0e22920bdc30f057604fc90685bf131628dc1b48a45080a3e0c1a28fd3045605ec1bf924482cb50d418386ff10f61c8447b90390e8614143bc412d884a064409080251306331c636812d190201a43f88a3715e624dc731814d0cc219a46048c93040e328ca37943501b6014c6128f2b25fa315c0858d2129e6059421686292e461eba142c6ff1ab10646012819103b3206406b8cce832300944c1881901ae1352090c05d0242064435a825b198e07640f1425b930608d610181b303b6085e3f88669139a02320c8c6b5024201740128191198e078c6368c8100d21fc457989371cc605343308c09192617c46c0887d242a14142b08149199d0646090805d004a260c15d82031dc2076c0c882370bb605343378af315e22be46f3836919ee394c478805300ae262c2df920d04f203940178049075212bc48f892a832317ac33b92150c5617c46c08a15099a158426a814990b2226c4208297154904860908025028a206402e80d7030a30dc09cc38d01a2078c6368c0925ee324a090c02501ef19fc2e992b10eaa08147cc887b060a1a7a02ec0250242017407b8025024206b400e40f7804a048411a805d80ba03dc0a4817303fe1b442228191072207cc1978327027105ce405907d042e081412d414980ba202c3b6820702e6085c0a486bb02b21d5a0a4c1910da20f0c232820f0291085e405907d042e096e43d88ed11de17447a742178d82103c39e873081ef01748ba85750d12085c07b88a128fe237435f8015060a0bdc23c405d90161db436185ed1a8a0fc402e819111ba0fd4360889510b2206a02ec80b0eda096c02e4235846a00940908269835a333a11ac235024104962f686830249085e344857502ba202c103923f01b615046e4873d0da2) (ReplayFast.packedGroup 6 0x81cb918ff0819f095404f8af315e201ac1618cf71112046c1bd404d8fd619a4026848b126d011e0648007008d0326003898906da2cd466440b1800e0db44568376811717b436194c080d3157c86d4025888e35d2007c8dd0fde0052003c02508ce001cb6486f50431001e012800f00d20e640588207000e53ac01b868f10fa014c0b681fd01f641f400a807b0b9a0c1c92a875f000a5bda034c069004a1c6c0074069804a032410c82f30116032412f81e10212086413e83b5004a003c1cc88c108ce033c11180df04c2014c072822101d601a435684411006039c00e40eb8bb2198c3fa84e314d62a5456191df1c821c5c4b787c104a609d44dc40e7804a0e64007820729d61104112847b024e103c00a889b0129039610394eb0d1e21f40fe816d002a03ec2e6912910f654c206fc025001e0e6406782230192007440c8699030a051410380d7049e049c01e81670c964fe2067c207019200940078399000e1a3c0678053037200740fe816d01e203ec81240cf81ce0072064c6b5169a0092045c08b04320094007839900520bca045c6b5004a0e6400780290756358c4c18278805314841e4402580522d2c064802480bb1fc409d4025805220340148025025501363f88416804b00a42fa805d009a00a41b98b4b0332009448980cf071a022c64c8c89189a2ffc60d86d7061a039408a8ea7037a09cc13b8ec68117244c6458c0101163072067cb4b019e32fa068c2070ba61a640c296711c1e001439690df00422eca067cb4b19162d448428c9b189e3074054830d0fe659c449b870b21be0b3c1e8402580ba01340148b4b004a051405440b989c6008a054ccbf16a2326c6278c7927a630743348693126d022e36b80ce80bb0b94014404d8e3600a6014839d076a00941df877f0e56202c0fc809f009a017405881ff08962c6c04580a88053034401280290172333a068c029004a02e4068801c81b7202c3b6907d1e024f9c81e825d002a13f42da901b0eaa1d7447681c110f502c610383b729d602c404c844b024e113423d8dd1060e070c19581b08163202c3b6907d002a1f6481e85cd04c613f44768aef10f603b46e840ab83c60d1c4c181b304f234542df40a9843208ac356408d8ba619fc27c923c811704cc7e486e280bb202c3fc876d22ea17ac02e907d002a1dfc7d087d9060a0b9c06d82f70799017633b85eb10161db40ff872b0eb21964a1a828503da5c8a017c547055d00a601481e102120864184827d01520f1c02e8025005e097c38785e10116088436b808d04c2138c3318ceb1cb62a5454c84a714fa34c41578547064a1fd4108801d02fa1dbc42c81cb113620f2046c27d04421b5c084825f0e1e086440c80ab04264aac00e8a8701ae29640ff831302de0232055d671040e04b40f5801d011b111440c88591056087c3d884c9097e2072045c05d005200bc12f85e102121c3c0f080a9004a23040a2826109c6022c10983db011a2a5454c8a7d1c6a29bc69880ab0396111419287f50cd601248e5802305b200742528593064e1dbc42c87af055622ac58f40ab828a098408481e104be022c1ed808d153229bc10984e30bc20c943fa866b23960b6400e84a5064e11043b7885901d61ebc3218b1e811705140af8053023d00be01481e10212086413e80a900ba009446080f704c200bc11086d70116084c05f80e525be2a1c5468a911ad6296471a8a6f13d600743b7885907d602ac7cc81cb03fe11140c8875b064a00f43fa8049029e042c0f9816f0306066c18993ef00f61c4c2a3942f00464a6c26c84a3031902ae52c85db061209f43b7885901d6226c2c88095037e028441e8325081e24b42a3855b048e0b649f780b1039a0c3419e408b8442176c0a5808b058600743b0885907d60eec222817a811728dc0a5910f05b20c94690842d003a05ec3b7885907d60eea017c025015200a4052802f003901b604b813308aa01b2017c6770bd6216444d802f0d0a1d44943824301e900be3b780aa805302a402e8025118200bc6638b61187e00a465185e10116072c61287f30292320402984e30cd224dc57b8af10d2638d45378d3113d2315c6cd8a970216008c60480df044905262f081e30ba620640a28c930dae1994a218ea7126e12946048af10a7659c44f488c88117328c2f08b6103c6331c0ec8c810fe219a449b8af315ee2bc46f38e3514de34c44f48d9b152e3aac08587110116324c36b93fd0a6a03541038dd1184a0edc3498c568117331c6518c8109c623040af8c09184a008e011804904a60b5c3e04029805e30fc0f18cc70152017401280f719021fc40148445014a05ec6498c090dae3f52014c02f198e009402e80a901ee32043f88c3f03c6022c64986d70bb605343378ea715e630246f38369221e081c1dd88f106aa460430a8c57184a3d74253830d07ee00a41a1408b81160594667402f849a01740a4802f04b5047e0ff80df10fa056408f415f8d1e037c103887d00a651fc08f8f5d10de0c1c4168014805f0524054805d004a1e040af81cb088a02940bd898304f20aec10181db00ae08dc73180e50fe2176c5798af91d4e00bc1b48e530db2129c8dc8161048d064622281ff0ba2083ca3f80a108f65afc17b417b8e5607fc341812927c21d640f985d1037610f2052c72b03fe19dc0528759109644ea0afc1490152))))) (q (q (q (ReplayFast.packedGroup 6 0x52bc03d8241060e1454b3e95651616573426784931f324e34ae090830cbe36dc44d4089903204e406b4083800e0c7c1d880292efa1a5ca288457122901c6365855f031101be00386c30762022c0a086971d7a5df43cd82410eae58f456b93bf0aa61192033c007003e08fc19188672bd6452c3654063800e01e42f6876f0aae5974a188701003e2d1c74086c680c3001c2f5867723aa4a1c03c8ad7083a090443d83070c160b34433826f2b8212e45b68f990c5236043f6875880a33dd4003402d90ce0244ae0400d800e018c04f802d04063b840f181a303661d8c3f2800d0b7e261c117804f04f216dc03e83d500ba076a027c66d19f234ba006c007005a068c10187e50ec6018c0d981e31dc20aec04f83b1009e08dc1ea839b126e2bcc57b8af11bce29f41618d311bbe27a4215831d288a0db40a08067001a24044988a7b12f2018438788b50526223c463854902f20142030c007040606cc15d890107360f5426a883900c2033c1a440618ec651140c282791ca20184463406789ca14bc4b791de809f001c01681a304061f943b180630366078c770809f06da16dc13c866d126e2bcc57b8af1156e34c44f49445009e17847e7929f085613940008061a81a015a027c2030fca019c26a402d800e018c04f836d130626246638b61194631b465e87630fca00b462b804f181216dc03e916700ba3202027c315013e19b408a893715e62bdc57882c31a6233dc4f485e526163cd416f843104ae26543dd8071213100b60038983197a331c3f2876318da018c651836d013e0ec40a0808922ce324c332893715e62bc455b8de71b7e4f54161842b2d8a12b4391804f0da64c6c030802d10a601661ff8192805b027c161831d1bce2d8401683b300b23022030c0070da61d5c41c82a5010a281c0c9404f813e1f94332893715e21d8c2158b61095a0e7c4fb89b115e60b0c18e893113d22bdc6988dad09662adcb628af91ca636fc6f38185181201bc04180f500c246c442983ff03ee013c0c9861302a503d641486e1005901be25984ad0cca027c00088d724a201bc0e980e3009e46c40154089800e0db44c18cbd198e1f940318ca30b6e3024336893715ee2bc471a8a6f1a6227a407a8089199d03d60038983197a331c3f2806319460db42db8c090cda24dc5798ab700ce333a067c70b078502e6003868b0579022600383b1063e426c651809f028216dc8128c090cda403c6cd8089089a3ae2044c0070b6e30244608ca3060e3094a1a823101723202033c0070aea1a243f78f8507620c7c84d90251eaa001c2ba86f10aae18f42b8835e80c7018c033808904063b840d18237019e03b60038daf029a19cc0ed807d04f1033e2df820303c62bc467b898b00ad02260338063013e260c6638c9318da32f462b8763062a033c57980890bb60b0a067c0071b5e05343398c8100fa3022044c98318da019c62b8315198e018c1b68af119ee02246908c2481132bdc6988a6f197a331c3b18c93013e2bcc19a831505861f945b088c1086210bc0678c8104b2503c04440cf997a1d8c5798ab72d8a36fc3618b610c6e033cad586d30eae064c152840112063092072c22d26a61f2c9b740df800e1b0c10383bd0d0620e43ac40cf800e1b0c042867f0ba604e4124875d01ca11d441c4067800e018c04f80cf04063b840f181a3046e1f941b68987076200a40a082790ce624dc5798ab700ce516c25283e70cfe04e4b19948c80cf001c57b8d3114de2bcc6f38ab715e20ec401482790346080c3b181e30576037c2ed88b508560b0c18e80ed03b60fbc1dc864f01c60ad403340ed800e2bcc6f388b50bb62adc1d8802904f205043b182bb0cfe04e4b1993f50a7a12943c88619056a038c42b40df908e1354063c00701be0ec406340eb8d824092067c6e90682001c031946307620db44c1802919262d846368c090ce624dc5798af1156e379c61291b101ce037c067872328b5039e339809f0bb61b5c96f842b01b200b2072c8471d72021206fc0070bda19fc803963311b5033e00380850762033c41c8248819f001c1d88847010a031e41c813080c7001ca31806304063b840f181a300ae1d8c06385bf1316261c51d8a3f09aa08bc6988afb0b6e28ac6d78279110a19d408081da818f03241b64063800e518c2f5867723aa18dc04f836d1306262406385b7198e2d846368cbd184a30240648c57062a033c6d785d5190205fc15280df04aa1d8c5618acb05860dac51f837b028e0a0413f822d0bce348416a806281bf315c6638cbd0ec6309451588850202333a067cc57062a331c65e8763184a2d845798af715e22adc20282c31c6a34c467b91b10bd219ec5158d2105c61684218860111ae231c02489310017367c00540c9800e17ac33b91d5200e03247c284490e4e3604a5982eb0df608ecaa240c9800e05041d885eb0cee47541c78f5500f20cb417582f51f31031e2f586770d1218ac361836d1b02015499c8a148163001c18f91cf20d60244ac9408f8666001a023c40d2045001e003801d166a011a026c0c70039002604782990b91001e02380092a06001c1bb4047800e0db2004c00701920aec13d8203045e1fac1b6818b033202c40d985e1169a015c00480470b7e013426a81db0ede067406789370736132c5c987af107e51d4457837521be037c336827881bf) (ReplayFast.packedGroup 6 0x1dd406d906f070203342af82ed1a9d036e1a8800680b3036c02c80032a060dda06dc05906d903462ba877500f21bc44034085800e1db4a924059800617d40038003006e021403e80c1011a260c6368ca322ce302402c82691979016666780371926027c44a86f7097a004c36b893727fa211ca218af315e2038c06c8dbf0856016401540c5902641f41988e7705fa0c14183807b002a162c2e140a983fe1b441ef408d90260232042c00300723e52037c007006e00341d881f90eda036c32586388073001c409831f076201943ba91170b4a00e427980458082173a01dc0070eda1fe4269400d800e0c7c069803a8007000c0068b3506ed000e0068b4b09aa000c0068b4b008a1fcc65f4045801a2d2c60e4021800e03ec03e4003801a2d2c65f800d16961c6c00180850151000e006871b00de000c5a5809f028a0b941c6893715e233dc6328c01189e307464d83150e49000ea31800d169632fc010800d000624dc172838d01a214ca001c00d1696008438d8f930332027c5798af1156e379c022800300de021448982cb18ca0c545f88c45181a46c4073408585ca0032037c00d0e362d2c06882e5015101166308c4b280a321a010c00d169632fc003800d16963e4c0428199013e518c03789370cc216dc38d93f5008a0f6c27080c529420c5408f8021094a516c1858ab50bc233dc3404021800e35548ea817f083a037416485d328e6043c227802121be13bc9e78650821f001c6aa91d502fe107406e82c5021e11f208fc0070b6e1c6ca5083151aaa19848ea83db02fe107406e82c527ea2d2c0cc809f085a11f408784a5118a0c2a087c5d30c5615143a288d912fd03165f9866d18b901160038d5523aa1c6c2db87291c264a44175841d060e3a743248045287e04d49e78b8680df001ca31800d16963e4c0428199013e2bcc57b8af1156e34c467b89e90b6e1c6c03780c5021e516c252811f0d021784a9f82ca823f001c38d85b71aaa1ca433b811f0cae475431887b70041031638d8d5528c62d2c7c9809f085a0314054811f8e5219dc8af8ef90cad0316003842d0b6e4fd438d8d55156e2d2c0cc809f0ba61a2c06e8169065a52bc74e8045189e0c5416185e1182a325c12a87c528b501be003871b0b6e355404f8c41181e2fcc5158255110a1efc26c806f085a00849c3867723c101be0cc915f12fe31743858a428047001c42c876f0ef620f443389150bde08fc5a387ab10325732006c36d0046078c7708203001a015c3f980c5046e01bc2df898b147e135457d814d126e076c044839a80df008c037800d018a078c0418127046903160038023001a015c037820300c205142db80a70366076c13c85bf01671784335406f86da008c0f18ee10406003402b80b3046e01bc2df898b147e135457d824f029a076a037c007001a008c059823704060504093811b00de076c56b853303660f5409640b3800e15d426a906f0059008e011836c80d3001c36b8e3701aa4b7c98d86731946033c604402380d2260c6368b61198e003461287f3018a324c36b802318ae02cc6518665126e1a6c3498885199e1e8c64040b3984a315c12a83151926176c04f80b31902014c0a6866f15e62bc46f382c319ee333c30a87611e6a216425287af021608a4098863f181102ce0448cce804701a44c180c51926176c36b8cc7001a30943f988c116c2027c1b28083024e328c64095cf28864ff40a684e3094e2bcc57b8af11c6a29bc69889e90422366c80694190e2202cc0118142818b001c4c1800d184a2d8466380c518ae018465181450b6e320460486930ba90316053800c80d30db44c18c6d16c2331c0068c250fe6031462b80691926047c6518665126e1a4c0cf411f984a095418a87f311822d8404f81d71902014c0a6866f15ee2bc471a8a6f1a6233dc6908f35085e10c408581311812047c31f4131800e081c1de868302d5047e136810d00920ab44dd88250b421664292406980c21f4403440c5800e260c0068cc7023e324c03780c50282046c65191671902573c56b812d829a1aec5788f27078501d6003807700ea081420f83dc8257001c0a083b10786163c2aa85b11f0a1a8404b80412dcd049e00381410762206407d93f5024e01dc20f80871eaa12fc7c284ef0a7d049e00380fb27ea20640a0887b15ae0f5c34f84c9060a14fc8338ff2814f001c18f83b10282426c43d8ad7099a1bec5b28b470c66163c43a80910a9a1ebc7c2835908f611e40ff80a6818b046c0624069800e1a24034812b10f600b400f8b47047e1dcc43384cd211e357ca578307059a0a2409385cd002a1b449f84127a4aa23a43aa402d800e15d4344812b024e21ec016863310ea04b2016c007099a13143d2802c825b001c34485750f5e18cc5b680910ba2154c93f412b800e1a242ba8205083e03fc0e48633064624d2093c00710f649ec39089110ee621d41c386330f3e357a034c0070d1215d43b7906f0fde0e0428480688237001c1d88077040a1b047aa873d1f09031600380fb27ea046c40c814110f62b5c34f83d70d76132418280c50b1e16bc45f411f800e05041d8831f0aea426c344887b15ae13345a3858f110618ca08dc0070762206467285ef0ede3dd207dc0070762206418f86230ac503d63538c1e81af06a463b88091835033e00393f70791022e003808910b2)) (q (ReplayFast.packedGroup 6 0xd8a0a1c00302860432087c0070b6e0c1418381190eae043cbac83c28287000c1cc812501b504ce003812502360c7c182830702321d5c03d83df015211cc00a854f08be1192092c0070282081ca7581190eb61aec3ab94af060e0b6a08cc6cd116d03f600180fd021b260c6a140fd8006033c06dc98300b102ae00380cf27ea032433f81392c6651cc055803d0b1252bc21e82b92ddd02ae003867f027258cc06793f528e656ac6c08f991f0a470c7aa84bb0f35016661283ad181101562f686c30cee1a2402a95ab1b022854315404f800e3e1434385cf23862bba01dc8191fc9006600395ff0b9d000e00180590032540c26a401980b23b84001836d03c600ec055814d000e023c0d981db0cd20aec04f81a30ffa24dc5798af11bce33dc00c85bf062a013c8708279023216dc11b83d507ce0b0c77d8619136a06bc3cb4019800e06cc0ed866903461ff449b8af113d2377c57b8e3515e6379c04f831f0762015c02980db0032178438784df253e10ac8f7810b01ce09e402482d70001039e00385b7040e08dc0b180d507dd036e003805707620c7c0d981db0cd2068c3fe893715f2394c5798de701b616dc3448279065201245c380d5075203f40a740db836608dc07383e70da63bea055c00700b200ec1b68003006e0e6c77081330b7e01f418a80ab028d00ee003805903c60db47708003011a036c2df8347021a202c0d687f9090e00ec0a98b67028500ee003808d03b6015c404880b010a1db40a5802d0d8604943ab8b671aae09e449b803b0452012457b84d91c6a29bc29282830b7a0bec0d088f6821b02340ed814b062a23040f182bb013e068c3fe893715e62bdc5788de714de377c67b860721c2042c0ac805700a6094409882791d160434024815f046e0f9c2ed88b505864dbc4c68a8082bf18dc04f946f0cee196432d870b09b20a4c2928599137105660d1808d03b618dc36185ed06ce197c21c868309b208dc13c83e70f06015a0a5c0070cde19d411b85b704f1036e003808d03b60c7c06483b1046e015c4048f0915e62bdc55b8de714de036c40587f90de5036e04680cf00ae032405f8279046e076c0d183e70f06136406d83ef116a038c0a540db800e036c46d86bb0eae1d3ca5783071dad023611e808c82a7001c8ba880b0bd61fe47598f630aca436c433414d835a13520a5c3e703b6068c46082bb04f2036402b936f14fe2a044da892510b60ad488541478dee1352099c03909a903f608581f50e7a173a066c8a3234d01660018059019a0dda04ec007077a1a3c07e4059800e027402c8003101604cc0a38b67026a05264c18c25101232020a3c0070006027440580850eda45d4a57807b01fe0c8c08394350c6613142484133800e000c04e8059035a202c0998b671f2a04d6003880b0eda14ac98181348287001c405876d28a23d8c2694045800e0ec4022844b08f504ee0f785ce808b001c405876d0f5252bc74984c311da227c022907c8267001c001809d101602143b6805922ea014ca57807b01fe38dc191812d126e260c5788cf713d204cc295813584ce025c32493788267001c0169175295e202c042807b01fe0c8c0838e3718da32046128c570b6e50d43a88205062a30243198ca30392391c26285e11f7e060412584d90e6904b600386610402040a016c00722ea52bc405808500f603fc191802c813b02742fa8002823f001c1d8831f0726385432f844b22ad027604e8f94821f001c1de82db040e0c14183873d08f600540f686d102c60f0c07c919a81cf001c18f83b102820f0c36886cd0a71036e00386c30bda0c7c1d881410eb607fc83e80db0f8e3d542a7937481b71564181409d80060274066d50306d9027606d8059169603340738007013a2174a579025019a000c5a5889501b6016407f87d5043638dc1ed893713062bc437f8c6d190230946518c57181233dc4f485e114863efc18a8e470e161364125963d11ca1f7204ec0cd1696036c02c809d01cf14cc3ea893715e6379c06ec9830103324c39180811945027600380cd1696036c02c809f01ba260c2db8c6d190230946518c5718120f6c2ea85e1062a04540248af115f233dc4f48e5305be403c04e81a681bb000c066800707620c7c84d88950b6e0504194962724aa564c14e807b0122155442040cd819a2d2c06d80591306324c6408c250e46176c78486d70cde361a066c007019a409442f80ff0ea1033600180590192001c06680dd0df652ba06ec007112a19dc0669435060e4954ab2874302a213fc4c740cd800e17ac44a87750cee17e490a862b23ee2104176848f0fbe033491b80910b064b5414b40db83320db40cc80590006036c06880e7204a043c12e8983040a1b043af8c81184a1c8c06e8c08821f507c00340e7800e036c02c800301a214cc3ea893715e6379c44a81990eea20f441f877b0aae344c43394af06c203544c187232495034600388950aea034442e902510be52bc07f86ef0fde18cca1b82050f3a007c14e82ef17650346003877501a220fc3bd8d1310ce570407f82910121036e00388c10332016400187b30c6e17b406d87d51306037c3618cbd19263204612872318120304784804909122bcc57b8af90b7a2adc6f38a6f1ca65bfc8e593230b2a0a3c53f81f514c21d6c27686d30bba185206ec5bd0911036e00385ed112a) (ReplayFast.packedGroup 6 0x72e2468006838b0e3c00341c38962001a0a0c141000d07061048006837b192400341bb8b6e001a0d8c515000d06be5ba800683530d3400341a79c6e001a0d0c323000d067e1508006810f021c003419b85b6001a0c8cbeb000d06362fe8006831733c400341898982001a0c1c875000d060643c800682ff3d540034137826e001a0bec5c7000d05eeb52800682db385c003416b8b02001a048c091000d05a6433800682cf47540034165a4ea001a0b1d27b000d05865b3800681830304003415f9a6a001a081c103000d056ea9b800682b350040034153abd6001a0a7d5bd000d05364b38006829752bc0034143ac52001a09fd77d000d04ee20a80068257426c003411fa0de001a08bc3b1000d043620f800681ff03fc00340f981f2001a07ec31f000d03ee1ad8006811f023c20340f386c2001a077c363000d03a61ae800681cf0c8400340dd8816001a069c353000d03161ab8006815f09040034093847e001a03fc3bd000d01f63ab80070642012c02f85ef0126003c2ab8af480f31b0c3de405f800e012c14d93370efa104c42e88368043001c001815b06da001c03f81e3000601f41de93890642102c1ae8ad301de130c436802110ee01e4103820908f63d7402f8445077608d203fc36d000e01f41de800327120c84205835d15a603bc26180d52bba21b4010887701ae081c10485d11eba11ec09184450a9a0eec2c789830da6328c6498d4327f901e6003807d0006102c19083bd27120d74569807906b608742f7891480fb000c03e836d000e0ef420581991c2e111c1a68d13027a0d8c23b80f903f61c2203ec007000601f403f820900bd01fe003800302b601f4104810c80fb001c00195dd077a102c0ad80c503c6068c11b807d00a6076c057807f040e0b6c7ae847b088a0eec0d980e9021d0316003800302b657741de840b00fa014c3ea80af126e2bcc6f3820705b63d7423d84450776037408740af800e000caee840b0a66081c0988f5d02520eea03ec0070006082403e402f800e17b42058321022d000e0178003015e425c06d871b13120312057c007005e000c06980af00bd034e00180f301a6000c07980e7005d03ce00380af005d034e4c480d281cf2d2c07983a3189d00be017836c81c31faca6840d398a20e8c60f40c598060eb460f4099915215745b940818bd619dc943402f805e000c6a1898300bd00d62df83a504f100be003831f005e000c1cc81410052038401a876d10160214037807500f621ec56388ed0786227c09d907c806b001c070802f00060e64014831f013e00d40f18ca300b2459c649800d1252049447d889f01022a1c4f48ccf0132098c7758f8707250266003831f00060e64494889f028202640858aef24a213f42ad870b0b750266003831f1252227c10381410726374407c80ef09fa03ec82f40358006034c01a4041800e00e406280990896173c7aa8041097613cc2cf40d3800e03840178003073200a40a0831f013e00340698929040e0494299889f130608dc0d9870f01ce2a548ef929f09b2042c3eb8eeb0fbe374407c80ef09aa03ee812855b24aa1f32073c007046e00341f38003073200a40d9812512260c7c494889f0136014c29981411bce039c30c8efb01aa1b4c1e18f531dd6564a074caf315e2379c4f4838b01cd038600380030b6e016401ac98301b500a6003831f0052032401a8099113e1404393877f1dd651449d3811e806b001c18f86f2805f000c017803501b709e41d680568177226c8dd4035805e000c01a805f8b7e0e8c02b4035800e00bc101800307323b8401a81db0fe2078c04f831f0b6e081c0a080cf024a052c11b94eb03660f540708a951532135455b8de71a62015c05d819d00ea2b5c03c80e920ce2d1c06d829d03d2238402f40e9800e1294261861901aa37448bf8aee81b7001c5a3812a8177076c10183b904e20f1201ac007027e078c10182bb013e01f407d836500ae068c3b185b7040e131cb388185024a08dc0d9839b07aa1c2c36984a1006a2a545618d9b01764a7ca06810b138637440ea80d5215e0ac201ac08f013e379c53e82c326360c4c18e831b01d100be001810d000600bc06d4031800e05043458031286a1bec20e8f552a8a38dc7c2823b0c52475c0484031800e4ce405c801f20f215eca57954f1c6d00be0038141063e050c07e80030732027c09f85b7040e244ca7580310a6600d4111807510f62b5c03c8983198e328c6408c930dae00bc2c48ac7168e0a740a688e103d2333a0a6c0070282113472f88f2805f138c3ad870b19d6396c54a84a514fa00bc2c740358a66035c0dc8983198e328c65e8c81192602041d38de706dd00c6003814301fa16dc489820700060e6404f8d9d0042061438594630da6260c6638b6118da30946518cbd19261d8c33284a1006a05342b4814f08020ffc1d98829152a117405d8ab50061053e3328763013e064c2148b0716022ae45088a59085646c4a2d80bb081105360038207295e10f407c8dd106c6042c11490ad1e0e1e3a01ac00700060e640a686650b6e061401e86d3040e367438586990042050418f809f108e00d44298851028e0ecca77857f152a49448ef810b09b214ec47088411de20e4a0a6c185040e3674a75844d2dee0054002958c828f001c2db803d063e52bc7aa843d10763e1407c94751a26))) (q (q (ReplayFast.packedGroup 6 0x260c235401b806a002c0708b4b01ae000c00d87e10042039c06e816d088e06a40a2914b01e606840ac81e51f7a0c1473b4035801600d410187f300ad00d600589831ada331a015c7710075009e00587e10006039c06a80c50c3a129420d402581fe060c43d81628037518c005c00b0bea009a005c01b004209e401582370ce6080c15d8003004e002c06e816d0096452c02b85bf034213543b7819d01420094442869b036500ae00d8003004e002c02384d4804b51440bd401b8006009c0cc800b0042039c06e816d088e06a49fa8035027a006c040804b229606840798159005607947de809b012e00940c78913071a11f44bf819700f624dc385874b0e921d142b38af124fe4e5c4f48e44805700ac013401b8016000c0138447035200d409e816d01ba066474e847d036a006c0cb810701220564a1a8f6700f5011e223876f01ce03747f481d8806b000c0138447035205b406e800b0042039c5a580352296068407981591f7a07944bf809b060a3d743a5818f10f6585a01ac0271696000c22381a902da06640058035036a077c43d801b032e06f4178829f0122056201ac0dd01ce11f47ae83071fea079407980ff211d009e1b6802700d2002c01a80030087017c26a403586da00840138279008e08dc3398069006a24dc57889e915ee38d42df820303c6002c00180dd00ae135412a819d01ea010c10581b301ee076c13682fb175205c40db889a80d3011c03e800a808f01a4005804706da000c06e80e7101645d402f808500f601cc07f82c1034203cc3d381070dfe18ca034c027008e025426a4047804e080c01082790016000c02b836d014e051403085bf03b606cc0598046804f002c001898306da02640138cc700fa027a02cc0210006039c06c8172804f260c010800b000601641b68099004e24dc5798de71926309406e8c0901ce02b436b85db25be01a430a80d518ae12940798255045218fc64088190e5d02b64c1800306da00fc6674099800630940108c09014e026404fc05f199d02660a28c81014e331c03083ca81030e64010813f0006039c06e80e9212e04ec9c6956f03a501f600180dd0042045c09d81a7027e165c6e9407381ba202c042917500f603fc0d080e72955017e3b689d71016216444a82ed20ce07cc41e87dd205a338c38e405d8bd619dc0b380808097000c06e80210bee069a023c57503f2073c0c180af0c65006607a876f00a2116400c400b801601740258021000605b48a5844701ba039c26a8fe9008e072a025c00b09aa012c1b6400f8eea03d407380b703e6003c9d4875701321afa025c0730eea000c07a80dd0016078c010827900ba08dc33981a3112a012c02f80c300ae036c2df8267041a2bc44f4820b036605943ef40738016080c1b684d50006002c0d1876301ba078c02e8237004209e415d809f0096176c02f85bf006a03b45798af715e20b0c19a8d3119ee27a418b820b036602d402b940d04aa28ac725897109b20df408581110cba284c33f81da80bf000c06e80bc8097039c02582d100f9017602e85f500bd0176039800301ba002c0d1802101ce027c101876300be111c06580250b7e00d40d985e100ba13540ed80471fd250d405c405f80be0db2039c05f03320db202fc00b09aa008400582790006039c5a581e300e602b404a805f0b7e00d40d9866d139a082a056c00b040601cc5a581e30006068c010827901b605342df80a5036602b43e9820a8017000c069812f0015034e4c180d3199d0366222839081a7000c06e836d1306002c01080e70eea22540bb805900fa030c122806b0182324c49b8af31bce4b7c06a80f280d705dc03581cb01fe4092061c1bf108502f60108003125a120c08b914b1a2603ba05bc0dd0bde0a6c99b8fe90d8a1ae435f40958006039c02f87750042076414d82630652225c16380d308a501ce05e800280131dd406e80a10d0a0022035c17703da1a1435f81cb01fe025202fc7750bd606bc0ec400b80be002c001802101ce03740b68447229606a468980f280bf002c001819901ce03740b684470352344c07980ff00be04f474e80c280bf028c001402b931200840018b4b07c60e2460f8b55088e03d40128c511e9a4bec64e88850d35002e0058f94804f0084015400b86da01ac005805f130600841c6809f1926309465e8b61198e302402c8ca30dae510c9fe820d0ec612d425680e301b22bcc57b8af100662adc71a8d3113d21e3c03993571b36009c46b405f800600fe02f85ef01ba03d408c803e805736c4649400b8c6e01ac0108003013e00bc4c18c93184a32f45b08cc7181201642ed87630ce624dc5798af7156e379c9ea82c31a6246c4b6292df0966038c05b802b001621aa05ec0e70aea0554025947f02be344c0f7406b800600840a69097130630945b08cc71812315c0d580a5015a328c1e5893700d6320444285d304625b4ca1a40a5817a0292082c0dd031a111445940ad8006008407383db035608c4a1a830710be011c0b886be814b02940568104829b03742418d13032103d622182990351038607080f4815f1bc4377814d015e01ea0fcc0e70aea2452003c201000d07de1ee800683eb20ec00341f39062001a0f8c839000d07be449800683db20d4003415182a2001a0f5c381000d07662fd800683a71a5c00341cf8caa001a0e6c499000d) (ReplayFast.packedGroup 6 0x20f40bb81ed17520f5c35f846d08d217342a881f6802b00040028859003209ac0ad945103850016001801d00060014084801504be1c3c0008325002208842ed86ad076a078442c8023004e098433187a10fea138c5088b031622092c12a829305b210b40e24027800600040028011002a21643b7810904be1c3c11085db0d5a2064093864b0056062416c83e5029601ec0b48433010e050c1cc8213071a116a011c00b00061c3c36b85db110a223444783d704c2198c3d087f509c62a5454c8e5b14fa34c42538313042216b200ac003003a002c0018001064a001400882210dae176c3568109076a078442c80230106022416c83e504c2014c21982550fea001c10980bf00920e8445d81d1146e282c69f8470800f000c00582210dae176c1038683000e0054385875927c2174421e40238006006c0058001064a001400882210dae176c3568109076a0784041808905b20f941308053086609544b7801504260e8445d8403146e28e43b582151bce0ffc42740158016006c219807f040e04c4085812927e60eec51b8a39060a0b0c24083f704290046001801d0006000400281e10022097c2f080030ede2164a7e8261064a027405382130cd60b62008c061000100160018035000600740018001064a1ab4002825f021207840088015110a226c127803f0da209840f382d907ca1fd427188df08660b741e1839903e1005600880230001004600088590ede15d408f81eb098a157c0d89430800b000c00280030002015400e81d70d8617b442c80df00c6052c04586c100ce01c403c4005805e0072000c00302120ed40f0802700020044002801d0006002c12f870f04421b5c0e38b1304c2176c19287e90ec6005416c801f04260e34419811506e22a5418b8319156e379c53e93d523625b142048616803f03d42e980dd01ce01fca749671024600f42dc85b103ea421c03b819e802b037408b84410382120c496847908f6344c8a581cc800b000c013801100020ed400a801d0006002c00d81b9032a098411085db0dae07840e383250fd21d8c460801f05b2008410980bf000a015c55991f110a20c6402c8a8c8043037405a80f500fe4f842e68122803f045c09d806d204a03c200ac00301ba04849fa801d0cfe04e42e980dd01ea02d412480150eba00f427a820500f61624a394011800607840138001064a04240dd82130022097c2f0870f00620b643358261003a174c073823120d650d437f8105060e02ea008c003014a0072002c00300960882000c0030016006c01381e1038e1d8c08486ad0086088436b85db064a1fa402d825f0e1e2c4c1308021000200141f283e908a20e0c55a888d111e2a8c8d896c509560c4a000c00b0006042412f870f03c2071c3f482210bb61b5c3b183b504260e34250801f1ebe139c027801105d20dc469891f90001013e21a940d19c20a4a00fc0030016006c0f0825f02121c3c1da81c70dae12842ed8763111a223c008838305960dc41d78aa3156a044c25a8313236205d2008c00b00061c3c36b831d06360004008929f02f22a5453e8312800b174ca749671007a03f40028fb71135001608b80fd003e40942d5800501f23e140fa80ef0b622de200fc117040e53ac07e814703d20a7475b8ef1003e013c0a780fb026e5a1a02dc003064a009c02182210bb61ab40f081c70ec604241da805b05b20f9421982550586100c51b839907424fcc109810b0a42014c098405b8006002c00d81e1038e0c943f482210bb61b5c3b188c1022e02ac0678261032a02fc1098057156647c474f831d151a214402cca6f01c9015e001822104c202fc1f6404b84c202fc74f404380061ab401381e1038e1d8c08481bb0426010c12f85e10e1e0c9401882d907ca10cc1d084188063000c0f081c7064a1fa40dd93f504be084c3b180fd022e0504095803104c206e4874888500b60072023c0bb0039010e00181bb04261ab40f081c70ec6042406486770bd60b641f2816708660c943f48255117628ec71a8d31145600744429025020209840dc874705f623ba013c003006a000c013822103c2071c3b18109076a1ab402182d907ca10cc19287e904aa011c12f85d90586100c561801d07320e843df81f10426138c0c28260808f000c0f0801d0006071c3f484330ec6037c10988bb147634c45158885008e09840ca80bf1b21011e2e982492da61d5a021c003004e007401fc117024a050408d81f1204a031c05481330175009e0018027006b00fc00e4027800600740018055004e0f9416c825f0376084c344857503c2071c3b1811f017209846888324804f000c00e857501610086001801c8037000c184400b84fa000e0058021000608bc40280568007008400d800b0006009c02b880903b6057403e8042804f008419d800a8043006c2fa836d0042006c005800317ae0522010c01b00062f5c00587e1006a006c042876d0c9601ec001947f0096011c010810327ea039c02c808d0ba608142be8f5d010e260c6048c571926328c36b811500d2024c0d08153004e58f426b8a8680d301a400587e1006a006c042876d0c9601ec001947f0096061c13381dd28be1afa02cc0350036011c02c4069809600d400d805f0005012e01a807d008f000c073801b006a002c0ae833922ea51fc3f080250342041c75940358016000c1f980a30016)) (q (ReplayFast.packedGroup 5 0x340028221001e1b5c2ed8001108e00745a58775112a04241df801304c20654003825f0cc61c3c8f88e5b150e136452c82af0a8e210417687de800f002c001801b12ae0014000801d112a211c0098195001a2d2c1df8109038e214442982d90442003c36b85db00121ab41f28007018247c41d78a870eca1d9c6c9891b1fa5001e001800d003a000444a884700120f94356801300a62d2c1df81090eea0b6400780050262001c094824b0b1a590c329400d80060034008c80d021100360058003003600140088221001e1b5c0068261002a2c1c0c98aa3032a045c1b285db038e00044b5802904be0e743878663064a396c15882af23e2200426d81a5150e2a344f48d2514de4a7c8c3879503aa249401989dd0ad6448c08e400d822e03f40008813001a01949fa8040802b000c545801d0016000c0028221001e1b5c2ed80010072014c0ca91f10c36198406080d524b900460058003022e00040028221001e1b5c2ed8847003a0f3c44a8039021209840ca80290282097c1ce88ed24aa1c3c3318efb1cb62a1c26c89e914b23bac59f929f055e042c2a38dd30f99003e00181990212071c00280010022003c12f80150426030400c8261032a0c9401a80030036002c002822105b20e8402486671002176446086ad07ca10cc6978419146e28ec4da8ab71bce29bc53f96ff26dd006600180010dee007200ac003001e001400a8053021e066c086814b0ba21aec1e186d1008d005603f85d32ce206147468118801f000c00881c7000a00040468195003a000c005801b00020234130832510020b6400a82130742001406086c303320424110800f0d5a006401184d90f0629ac5348ab71bce29145e58cf72dfe2cbc429895721c2038c0668fd28047000444a87750bda1b0c32f87df250a0bb436580eb107d0066001800b042617b416c819902121b4c4ac86cb02de4a147e9865f148e13645368782802b1b0c03f82070d064f843ac85d10eae052c18396f68023000c0028001022e046c01481410266113402340058006000400291751016021403d802502ba00b40a5832500a606840d3812d020e04d416c8109013a0174a1a82050426097c31981c90d4a13140c386ac800b000c4068003000a0004008801d0eea2254061806a8023000c000804d000b000c19286ad021206ec1098001006e001416c801104be0f6c35280d1003900460028001006e06ec2f58677035e05443bb8156800b06ec0008117005205f4194810700a10006001880d0006007400280dd0022039c000876f10b203d400a80191136226408281ff041e40ac091803b0eba01fc12e401981ea21643b780dd01ce) (q (ReplayFast.packedGroup 4 0x5040b0807510f61d340ff804480170004003880b000a02340b5816129550026003800100be06b2003c0030022002c0018015001a00241bc825f000e0b640028221001e1b5c2ed81c70e1e004c130819523e2396c5438a8b09b627a452c8b07002e44c42d182b10326084c08583f7034a01fc10396f71ba20c9418380d501f220045c8807b0ad200ca009c003003a002c00180011026003c004825f0e1e005400682d9000a088436b85db112a39dc19283050026084c41986a5152a1ab453e80c30562099c0b7945f0d7e062a009c001112a004c42f8813030245340a140158006007400180050002030403f800904be088433182610ba6198410392b11d1a0adcb388813001a003c44a801f229a187c0bf4009800217d40058003038e00240028221001e1b5c000808d032a47c45468d25000e09845458b0703260fdc19288010f1a1d941a787610f2a08cc00e8a9113d629bc5438a5919ee18dc00682d90bb61ecc084801504260e84024878315da13642cd87df09da092c53186071346023a00ac001011a014c03f96f7040e04c4010830508f604a423040098006002c00380050442003c36b85db00021984060807f011a081c0ca800901aa186c5458b0703260fdcb7b847b060a014cb9883ba8013081c000808d00fe53fa003c00b0006) (ReplayFast.packedGroup 1 0x6007459a836d00060004004801c8003002c00080071016001407e806f022e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2462268 : (runProg 6 (evenMask 217) (s2462268,get4 s2462268 0) p2462268).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1332 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1341 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1342 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1444 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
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
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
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
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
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
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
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
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h53 h58 h64 h84 h96 h112 h122 h123 h125
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u32 := (R u96 Z1587 96)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2462268 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2663,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u96 Z777 96),Z3488,(R u96 Z777 96),(R u96 Z777 96)⟩,⟨Z1491,(R Z4027 u53 53),Z1491,Z1491⟩,Z2118⟩,⟨⟨(R u7 Z287 7),Z2804,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z976,Z3690,Z976,Z976⟩,⟨(R (R u96 Z1639 96) u128 128),Z4112,(R (R u96 Z1639 96) u128 128),(R (R u96 Z1639 96) u128 128)⟩,(R u112 Z2255 112)⟩,⟨⟨Z468,(R u57 Z2923 57),Z468,Z468⟩,⟨(R u96 Z1191 96),Z3873,(R u96 Z1191 96),(R u96 Z1191 96)⟩,Z1789,(R u112 Z2369 112)⟩,⟨⟨Z607,(R (R Z3263 u123 123) u125 125),Z607,Z607⟩,⟨Z1349,Z3955,Z1349,Z1349⟩,(R u70 Z1941 70),Z2541⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z2695 u84 84),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z832 65),Z3546,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨(R u96 Z1520 96),(R Z4045 u84 84),(R u96 Z1520 96),(R u96 Z1520 96)⟩,Z2150⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z2839,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1054 u69 69),Z3735,(R Z1054 u69 69),(R Z1054 u69 69)⟩,⟨(R u65 Z1684 65),Z4130,(R u65 Z1684 65),(R u65 Z1684 65)⟩,Z2276⟩,⟨⟨Z500,(R u57 Z3011 57),Z500,Z500⟩,⟨(R u121 Z1249 121),Z3901,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1822,(R u112 Z2410 112)⟩,⟨⟨(R u6 Z635 6),Z3327,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1383,Z3973,Z1383,Z1383⟩,(R u7 Z1977 7),Z2579⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z2750 u125 125),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z889,Z3582,Z889,Z889⟩,⟨(R u96 Z1561 96),Z4063,(R u96 Z1561 96),(R u96 Z1561 96)⟩,Z2194⟩,⟨⟨(R u65 Z396 65),Z2859,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1095 70),Z3784,(R u70 Z1095 70),(R u70 Z1095 70)⟩,⟨Z1724,Z4154,Z1724,Z1724⟩,Z2315⟩,⟨⟨Z529,(R (R Z3102 u122 122) u123 123),Z529,Z529⟩,⟨Z1290,Z3919,Z1290,Z1290⟩,Z1849,(R u112 Z2462 112)⟩,⟨⟨(R u70 Z674 70),Z3380,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1417,Z3991,Z1417,Z1417⟩,(R Z2035 u48 48),Z2619⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2784,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z937,Z3642,Z937,Z937⟩,⟨Z1586,Z4083,Z1586,Z1586⟩,Z2223⟩,⟨⟨Z433,Z2892,Z433,Z433⟩,⟨(R u7 Z1129 7),Z3830,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1752,Z2348⟩,⟨⟨Z569,(R (R (R Z3205 u122 122) u125 125) u128 128),Z569,Z569⟩,⟨(R Z1320 u122 122),Z3937,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R Z1900 u69 69),Z2488⟩,⟨⟨(R u71 Z717 71),Z3427,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1462,Z4009,Z1462,Z1462⟩,(R u57 Z2076 57),Z2647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2667,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z792,Z3501,Z792,Z792⟩,⟨(R Z1505 u32 32),Z4031,(R Z1505 u32 32),(R Z1505 u32 32)⟩,Z2124⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z2812,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1031,Z3708,Z1031,Z1031⟩,⟨(R u1 Z1649 1),Z4117,(R u1 Z1649 1),(R u1 Z1649 1)⟩,Z2259⟩,⟨⟨Z473,(R u57 Z2927 57),Z473,Z473⟩,⟨(R Z1212 u84 84),Z3877,(R Z1212 u84 84),(R Z1212 u84 84)⟩,Z1797,Z2380⟩,⟨⟨Z613,(R u64 Z3275 64),Z613,Z613⟩,⟨Z1354,Z3959,Z1354,Z1354⟩,(R u70 Z1949 70),Z2557⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z2699 u84 84),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z845,Z3563,Z845,Z845⟩,⟨Z1526,Z4049,Z1526,Z1526⟩,Z2161⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z2844,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1063 6),Z3746,(R u6 Z1063 6),(R u6 Z1063 6)⟩,⟨Z1696,(R Z4135 u53 53),Z1696,Z1696⟩,Z2297⟩,⟨⟨Z507,(R u57 Z3015 57),Z507,Z507⟩,⟨(R u121 Z1257 121),(R Z3905 u84 84),(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1826,(R u112 Z2414 112)⟩,⟨⟨(R u6 Z647 6),Z3335,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1390,Z3977,Z1390,Z1390⟩,(R u71 Z1991 71),(R Z2588 u122 122)⟩⟩,⟨⟨⟨Z161,Z2764,Z161,Z161⟩,⟨(R Z897 u84 84),Z3596,(R Z897 u84 84),(R Z897 u84 84)⟩,⟨(R u96 Z1565 96),Z4068,(R u96 Z1565 96),(R u96 Z1565 96)⟩,Z2201⟩,⟨⟨(R u65 Z405 65),(R u64 Z2868 64),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1102 70),Z3791,(R u70 Z1102 70),(R u70 Z1102 70)⟩,⟨Z1731,(R Z4158 u53 53),Z1731,Z1731⟩,Z2324⟩,⟨⟨Z537,(R u57 Z3112 57),Z537,Z537⟩,⟨(R Z1294 u58 58),Z3925,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R (R Z1875 u5 5) u53 53),(R u112 Z2468 112)⟩,⟨⟨Z682,Z3386,Z682,Z682⟩,⟨Z1431,Z3995,Z1431,Z1431⟩,(R u112 Z2042 112),Z2624⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2788,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z947 u84 84),Z3652,(R Z947 u84 84),(R Z947 u84 84)⟩,⟨(R u96 Z1618 96),Z4087,(R u96 Z1618 96),(R u96 Z1618 96)⟩,Z2231⟩,⟨⟨Z442,Z2901,Z442,Z442⟩,⟨(R u71 Z1144 71),Z3839,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1768,(R u112 Z2356 112)⟩,⟨⟨Z577,(R (R Z3210 u122 122) u128 128),Z577,Z577⟩,⟨Z1330,Z3941,Z1330,Z1330⟩,Z1905,(R u57 Z2502 57)⟩,⟨⟨(R u71 Z726 71),Z3437,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1471,Z4013,Z1471,Z1471⟩,(R u57 Z2083 57),Z2651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2678,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z806 1),Z3512,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨(R u96 Z1511 96),(R Z4036 u84 84),(R u96 Z1511 96),(R u96 Z1511 96)⟩,Z2132⟩,⟨⟨(R u71 Z308 71),(R Z2829 u53 53),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1037,Z3715,Z1037,Z1037⟩,⟨Z1661,Z4121,Z1661,Z1661⟩,Z2263⟩,⟨⟨Z480,(R u121 Z2943 121),Z480,Z480⟩,⟨(R u57 Z1225 57),Z3883,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1803,Z2395⟩,⟨⟨Z622,Z3319,Z622,Z622⟩,⟨(R Z1371 u123 123),Z3965,(R Z1371 u123 123),(R Z1371 u123 123)⟩,Z1958,(R Z2565 u58 58)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2733,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z856,Z3569,Z856,Z856⟩,⟨Z1546,Z4054,Z1546,Z1546⟩,(R Z2167 u122 122)⟩,⟨⟨Z368,Z2849,Z368,Z368⟩,⟨(R u6 Z1073 6),Z3757,(R u6 Z1073 6),(R u6 Z1073 6)⟩,⟨Z1705,Z4139,Z1705,Z1705⟩,Z2302⟩,⟨⟨Z516,(R u64 Z3059 64),Z516,Z516⟩,⟨Z1263,Z3909,Z1263,Z1263⟩,Z1836,Z2419⟩,⟨⟨(R u6 Z653 6),Z3351,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R u96 Z1402 96),(R Z3981 u84 84),(R u96 Z1402 96),(R u96 Z1402 96)⟩,(R u71 Z1999 71),(R Z2593 u122 122)⟩⟩,⟨⟨⟨(R Z188 u84 84),Z2770,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z903,Z3606,Z903,Z903⟩,⟨(R u96 Z1570 96),Z4073,(R u96 Z1570 96),(R u96 Z1570 96)⟩,Z2209⟩,⟨⟨(R u65 Z412 65),(R u64 Z2874 64),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u7 Z1113 7),Z3816,(R u7 Z1113 7),(R u7 Z1113 7)⟩,⟨Z1742,Z4162,Z1742,Z1742⟩,(R Z2328 u125 125)⟩,⟨⟨Z552,Z3158,Z552,Z552⟩,⟨Z1301,(R Z3929 u53 53),Z1301,Z1301⟩,Z1881,(R u112 Z2476 112)⟩,⟨⟨(R u7 Z694 7),Z3408,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1450,Z4001,Z1450,Z1450⟩,(R u112 Z2051 112),Z2632⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2793,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z953,Z3658,Z953,Z953⟩,⟨(R u96 Z1625 96),Z4103,(R u96 Z1625 96),(R u96 Z1625 96)⟩,Z2238⟩,⟨⟨Z451,Z2908,Z451,Z451⟩,⟨(R u71 Z1152 71),Z3858,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1774,Z2360⟩,⟨⟨Z583,(R u64 Z3220 64),Z583,Z583⟩,⟨Z1339,(R Z3945 u84 84),Z1339,Z1339⟩,(R u6 Z1920 6),(R u121 Z2522 121)⟩,⟨⟨(R u71 Z732 71),Z3445,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R Z1478 u125 125),Z4017,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R u121 Z2100 121),Z2655⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2685,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z824 65),Z3519,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1516,(R Z4041 u84 84),Z1516,Z1516⟩,(R Z2141 u58 58)⟩,⟨⟨(R u71 Z312 71),Z2835,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1045,Z3721,Z1045,Z1045⟩,⟨(R u65 Z1676 65),Z4126,(R u65 Z1676 65),(R u65 Z1676 65)⟩,(R u112 Z2267 112)⟩,⟨⟨Z490,(R u57 Z3001 57),Z490,Z490⟩,⟨(R u57 Z1232 57),Z3897,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1814,(R Z2404 u48 48)⟩,⟨⟨(R Z630 u69 69),Z3323,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1375,(R Z3969 u53 53),Z1375,Z1375⟩,(R u7 Z1968 7),Z2570⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2742,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z868,Z3575,Z868,Z868⟩,⟨Z1552,Z4059,Z1552,Z1552⟩,Z2179⟩,⟨⟨(R u1 Z379 1),Z2855,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1086 70),Z3778,(R u70 Z1086 70),(R u70 Z1086 70)⟩,⟨Z1716,Z4150,Z1716,Z1716⟩,Z2307⟩,⟨⟨Z524,Z3098,Z524,Z524⟩,⟨Z1274,Z3915,Z1274,Z1274⟩,Z1842,Z2424⟩,⟨⟨(R u70 Z667 70),Z3373,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u96 Z1408 96),Z3985,(R u96 Z1408 96),(R u96 Z1408 96)⟩,(R u71 Z2004 71),Z2610⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2780,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z916,Z3620,Z916,Z916⟩,⟨Z1575,Z4078,Z1575,Z1575⟩,(R Z2219 u123 123)⟩,⟨⟨Z425,Z2886,Z425,Z425⟩,⟨(R u7 Z1122 7),Z3823,(R u7 Z1122 7),(R u7 Z1122 7)⟩,⟨Z1746,Z4166,Z1746,Z1746⟩,Z2336⟩,⟨⟨Z557,(R u64 Z3174 64),Z557,Z557⟩,⟨Z1312,Z3933,Z1312,Z1312⟩,Z1889,(R (R u112 Z2484 112) u128 128)⟩,⟨⟨(R u7 Z703 7),Z3417,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1456,(R Z4005 u53 53),Z1456,Z1456⟩,(R u57 Z2067 57),(R Z2642 u123 123)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2800,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z972,Z3665,Z972,Z972⟩,⟨(R (R u96 Z1635 96) u128 128),(R Z4108 u53 53),(R (R u96 Z1635 96) u128 128),(R (R u96 Z1635 96) u128 128)⟩,Z2251⟩,⟨⟨Z459,(R u57 Z2919 57),Z459,Z459⟩,⟨Z1158,Z3863,Z1158,Z1158⟩,Z1780,Z2365⟩,⟨⟨Z596,(R (R (R Z3258 u123 123) u125 125) u128 128),Z596,Z596⟩,⟨Z1345,Z3949,Z1345,Z1345⟩,(R u6 Z1925 6),(R u121 Z2529 121)⟩,⟨⟨(R u112 Z769 112),Z3470,(R u112 Z769 112),(R u112 Z769 112)⟩,⟨Z1486,Z4022,Z1486,Z1486⟩,(R u121 Z2107 121),Z2659⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2664,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u112 Z778 112),Z3495,(R u112 Z778 112),(R u112 Z778 112)⟩,⟨Z1499,Z4028,Z1499,Z1499⟩,Z2119⟩,⟨⟨(R u7 Z295 7),Z2805,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z977,Z3691,Z977,Z977⟩,⟨Z1640,Z4113,Z1640,Z1640⟩,(R u112 Z2256 112)⟩,⟨⟨Z469,(R u57 Z2924 57),Z469,Z469⟩,⟨Z1193,Z3874,Z1193,Z1193⟩,Z1794,(R u112 Z2371 112)⟩,⟨⟨Z609,(R u64 Z3265 64),Z609,Z609⟩,⟨Z1350,Z3956,Z1350,Z1350⟩,(R u70 Z1944 70),Z2547⟩⟩,⟨⟨⟨Z35,(R Z2696 u84 84),Z35,Z35⟩,⟨(R u65 Z834 65),Z3547,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨(R u96 Z1522 96),(R Z4046 u84 84),(R u96 Z1522 96),(R u96 Z1522 96)⟩,Z2154⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z2840,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1056 u69 69),Z3737,(R Z1056 u69 69),(R Z1056 u69 69)⟩,⟨Z1687,Z4131,Z1687,Z1687⟩,Z2279⟩,⟨⟨Z503,(R u57 Z3012 57),Z503,Z503⟩,⟨(R u121 Z1251 121),Z3902,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1823,(R u112 Z2411 112)⟩,⟨⟨(R u6 Z638 6),Z3328,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1384,Z3974,Z1384,Z1384⟩,(R u7 Z1978 7),Z2580⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z2751 u125 125),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z892 u84 84),Z3589,(R Z892 u84 84),(R Z892 u84 84)⟩,⟨(R u96 Z1562 96),Z4065,(R u96 Z1562 96),(R u96 Z1562 96)⟩,Z2195⟩,⟨⟨(R u65 Z399 65),(R u64 Z2861 64),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1097 70),Z3786,(R u70 Z1097 70),(R u70 Z1097 70)⟩,⟨Z1725,Z4155,Z1725,Z1725⟩,Z2317⟩,⟨⟨Z533,(R (R Z3104 u122 122) u128 128),Z533,Z533⟩,⟨(R Z1291 u58 58),Z3920,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1850,(R u112 Z2463 112)⟩,⟨⟨(R u70 Z676 70),Z3382,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u96 Z1420 96),Z3992,(R u96 Z1420 96),(R u96 Z1420 96)⟩,Z2038,Z2620⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2785,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z939,Z3644,Z939,Z939⟩,⟨(R u96 Z1614 96),Z4084,(R u96 Z1614 96),(R u96 Z1614 96)⟩,Z2225⟩,⟨⟨Z434,Z2895,Z434,Z434⟩,⟨(R u7 Z1130 7),Z3833,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1754,(R Z2351 u48 48)⟩,⟨⟨Z574,(R (R (R Z3206 u122 122) u125 125) u128 128),Z574,Z574⟩,⟨(R Z1321 u122 122),Z3938,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R Z1901 u69 69),(R u57 Z2490 57)⟩,⟨⟨(R u71 Z720 71),Z3432,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1465,Z4010,Z1465,Z1465⟩,(R u57 Z2078 57),Z2648⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2674,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z798 1),Z3508,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨(R u96 Z1508 96),(R Z4032 u84 84),(R u96 Z1508 96),(R u96 Z1508 96)⟩,Z2126⟩,⟨⟨(R u71 Z301 71),Z2813,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1032,Z3710,Z1032,Z1032⟩,⟨(R u1 Z1650 1),(R Z4118 u53 53),(R u1 Z1650 1),(R u1 Z1650 1)⟩,(R u112 Z2260 112)⟩,⟨⟨Z474,(R u57 Z2928 57),Z474,Z474⟩,⟨Z1216,Z3880,Z1216,Z1216⟩,Z1798,Z2382⟩,⟨⟨Z616,(R u64 (R (R Z3288 u32 32) u48 48) 64),Z616,Z616⟩,⟨Z1356,Z3960,Z1356,Z1356⟩,(R u70 Z1950 70),Z2560⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2727,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z847,Z3564,Z847,Z847⟩,⟨Z1532,Z4051,Z1532,Z1532⟩,(R Z2164 u122 122)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z2845,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1067 6),Z3749,(R u6 Z1067 6),(R u6 Z1067 6)⟩,⟨Z1699,Z4136,Z1699,Z1699⟩,Z2299⟩,⟨⟨Z510,Z3052,Z510,Z510⟩,⟨(R u121 Z1258 121),(R Z3906 u84 84),(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1828,(R u112 Z2415 112)⟩,⟨⟨(R u6 Z648 6),Z3337,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1391,Z3978,Z1391,Z1391⟩,(R u71 Z1993 71),(R Z2589 u122 122)⟩⟩,⟨⟨⟨Z162,Z2765,Z162,Z162⟩,⟨Z898,Z3598,Z898,Z898⟩,⟨(R u96 Z1566 96),Z4070,(R u96 Z1566 96),(R u96 Z1566 96)⟩,Z2203⟩,⟨⟨(R u65 Z408 65),Z2869,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1103 70),Z3792,(R u70 Z1103 70),(R u70 Z1103 70)⟩,⟨Z1733,(R Z4159 u53 53),Z1733,Z1733⟩,(R Z2325 u125 125)⟩,⟨⟨Z545,(R u57 Z3117 57),Z545,Z545⟩,⟨(R Z1295 u58 58),Z3926,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R (R Z1876 u5 5) u53 53),(R u112 Z2470 112)⟩,⟨⟨Z686,Z3388,Z686,Z686⟩,⟨Z1434,Z3996,Z1434,Z1434⟩,Z2043,Z2626⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2790,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z948 u84 84),Z3653,(R Z948 u84 84),(R Z948 u84 84)⟩,⟨(R u96 Z1619 96),Z4088,(R u96 Z1619 96),(R u96 Z1619 96)⟩,Z2232⟩,⟨⟨Z443,Z2904,Z443,Z443⟩,⟨(R u71 Z1146 71),Z3840,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1769,(R u112 Z2357 112)⟩,⟨⟨Z578,Z3211,Z578,Z578⟩,⟨Z1332,Z3942,Z1332,Z1332⟩,(R u6 Z1909 6),(R u57 Z2503 57)⟩,⟨⟨(R u71 Z727 71),Z3439,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1475,Z4014,Z1475,Z1475⟩,(R u121 Z2093 121),Z2652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2679,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z808 1),Z3514,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1512,(R Z4037 u84 84),Z1512,Z1512⟩,Z2135⟩,⟨⟨(R u71 Z309 71),(R Z2830 u53 53),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1039,Z3716,Z1039,Z1039⟩,⟨(R u65 Z1670 65),Z4122,(R u65 Z1670 65),(R u65 Z1670 65)⟩,Z2264⟩,⟨⟨Z481,(R u121 Z2944 121),Z481,Z481⟩,⟨(R u57 Z1226 57),Z3891,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1804,Z2396⟩,⟨⟨Z625,Z3320,Z625,Z625⟩,⟨(R Z1372 u123 123),Z3966,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u7 Z1962 7),(R Z2566 u58 58)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2736,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z858,Z3570,Z858,Z858⟩,⟨Z1547,Z4056,Z1547,Z1547⟩,(R Z2168 u122 122)⟩,⟨⟨(R u1 Z370 1),Z2850,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1074 6),Z3763,(R u6 Z1074 6),(R u6 Z1074 6)⟩,⟨Z1707,Z4147,Z1707,Z1707⟩,Z2303⟩,⟨⟨Z519,(R u64 Z3069 64),Z519,Z519⟩,⟨Z1269,Z3910,Z1269,Z1269⟩,Z1837,Z2420⟩,⟨⟨Z656,Z3352,Z656,Z656⟩,⟨Z1404,(R Z3982 u84 84),Z1404,Z1404⟩,(R u71 Z2000 71),Z2594⟩⟩,⟨⟨⟨(R Z190 u84 84),Z2771,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z905,Z3609,Z905,Z905⟩,⟨Z1571,Z4074,Z1571,Z1571⟩,Z2211⟩,⟨⟨Z417,Z2875,Z417,Z417⟩,⟨(R u7 Z1116 7),Z3817,(R u7 Z1116 7),(R u7 Z1116 7)⟩,⟨Z1743,Z4163,Z1743,Z1743⟩,Z2329⟩,⟨⟨Z553,(R u64 Z3160 64),Z553,Z553⟩,⟨Z1306,(R Z3930 u53 53),Z1306,Z1306⟩,Z1883,(R u112 Z2479 112)⟩,⟨⟨(R u7 Z695 7),Z3410,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1451,Z4002,Z1451,Z1451⟩,(R u112 Z2054 112),Z2636⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2794,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z955,Z3660,Z955,Z955⟩,⟨(R u96 Z1627 96),Z4104,(R u96 Z1627 96),(R u96 Z1627 96)⟩,Z2239⟩,⟨⟨Z453,(R Z2909 u128 128),Z453,Z453⟩,⟨(R u71 Z1153 71),Z3859,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1775,Z2361⟩,⟨⟨Z586,(R u64 Z3221 64),Z586,Z586⟩,⟨Z1341,(R Z3946 u84 84),Z1341,Z1341⟩,(R u6 Z1921 6),(R u121 Z2523 121)⟩,⟨⟨Z735,Z3446,Z735,Z735⟩,⟨(R Z1479 u125 125),Z4018,(R Z1479 u125 125),(R Z1479 u125 125)⟩,(R u121 Z2102 121),Z2656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2687,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z826 65),Z3521,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1517,(R Z4042 u84 84),Z1517,Z1517⟩,(R Z2142 u58 58)⟩,⟨⟨(R u71 Z313 71),Z2836,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1048,Z3722,Z1048,Z1048⟩,⟨(R u65 Z1679 65),(R Z4127 u53 53),(R u65 Z1679 65),(R u65 Z1679 65)⟩,(R u112 Z2268 112)⟩,⟨⟨Z493,(R u57 Z3002 57),Z493,Z493⟩,⟨(R u57 Z1234 57),Z3898,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1815,(R Z2406 u48 48)⟩,⟨⟨(R Z631 u69 69),Z3324,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1377,(R Z3970 u53 53),Z1377,Z1377⟩,(R u7 Z1971 7),Z2571⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2745,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z876,Z3577,Z876,Z876⟩,⟨Z1553,Z4060,Z1553,Z1553⟩,Z2185⟩,⟨⟨(R u1 Z382 1),Z2856,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1089 70),Z3780,(R u70 Z1089 70),(R u70 Z1089 70)⟩,⟨Z1720,Z4151,Z1720,Z1720⟩,Z2309⟩,⟨⟨Z525,(R (R (R Z3099 u122 122) u123 123) u128 128),Z525,Z525⟩,⟨Z1275,Z3916,Z1275,Z1275⟩,Z1846,Z2425⟩,⟨⟨(R u70 Z668 70),Z3375,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1411,Z3986,Z1411,Z1411⟩,Z2005,Z2615⟩⟩,⟨⟨⟨(R u6 Z258 6),Z2781,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z919,Z3629,Z919,Z919⟩,⟨Z1576,Z4079,Z1576,Z1576⟩,(R Z2220 u123 123)⟩,⟨⟨Z427,Z2888,Z427,Z427⟩,⟨(R u7 Z1124 7),Z3824,(R u7 Z1124 7),(R u7 Z1124 7)⟩,⟨Z1748,Z4167,Z1748,Z1748⟩,Z2337⟩,⟨⟨Z561,Z3178,Z561,Z561⟩,⟨(R Z1317 u122 122),Z3934,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z1890,(R (R u112 Z2485 112) u128 128)⟩,⟨⟨(R u7 Z704 7),Z3422,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1457,(R Z4006 u53 53),Z1457,Z1457⟩,(R u57 Z2070 57),(R Z2644 u123 123)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2801,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z973,Z3670,Z973,Z973⟩,⟨(R (R u96 Z1636 96) u128 128),Z4109,(R (R u96 Z1636 96) u128 128),(R (R u96 Z1636 96) u128 128)⟩,Z2252⟩,⟨⟨Z460,(R u57 Z2920 57),Z460,Z460⟩,⟨Z1163,Z3864,Z1163,Z1163⟩,Z1783,(R u112 Z2366 112)⟩,⟨⟨Z599,(R (R (R Z3259 u123 123) u125 125) u128 128),Z599,Z599⟩,⟨Z1346,Z3950,Z1346,Z1346⟩,(R u70 Z1935 70),(R u121 Z2531 121)⟩,⟨⟨(R u96 Z771 96),Z3471,(R u96 Z771 96),(R u96 Z771 96)⟩,⟨Z1487,Z4023,Z1487,Z1487⟩,(R u121 Z2109 121),Z2660⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2665,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u112 (R u96 Z781 96) 112),Z3498,(R u112 (R u96 Z781 96) 112),(R u112 (R u96 Z781 96) 112)⟩,⟨Z1500,Z4029,Z1500,Z1500⟩,Z2121⟩,⟨⟨(R u7 Z296 7),Z2806,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1004,Z3696,Z1004,Z1004⟩,⟨(R u1 Z1644 1),Z4114,(R u1 Z1644 1),(R u1 Z1644 1)⟩,Z2257⟩,⟨⟨Z471,(R u57 Z2925 57),Z471,Z471⟩,⟨(R u96 Z1198 96),Z3875,(R u96 Z1198 96),(R u96 Z1198 96)⟩,Z1795,Z2372⟩,⟨⟨Z610,(R u64 Z3266 64),Z610,Z610⟩,⟨Z1351,Z3957,Z1351,Z1351⟩,(R u70 Z1946 70),Z2548⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z2697 u84 84),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u65 Z837 65),Z3548,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨(R u96 Z1523 96),(R Z4047 u84 84),(R u96 Z1523 96),(R u96 Z1523 96)⟩,Z2156⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z2841,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1057,Z3739,Z1057,Z1057⟩,⟨Z1693,Z4133,Z1693,Z1693⟩,Z2283⟩,⟨⟨Z504,(R u57 Z3013 57),Z504,Z504⟩,⟨(R u121 Z1252 121),Z3903,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1824,(R u112 Z2412 112)⟩,⟨⟨(R u6 Z641 6),Z3331,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1385,Z3975,Z1385,Z1385⟩,Z1979,Z2583⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z2752 u125 125),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z894 u84 84),Z3591,(R Z894 u84 84),(R Z894 u84 84)⟩,⟨(R u96 Z1563 96),Z4066,(R u96 Z1563 96),(R u96 Z1563 96)⟩,Z2196⟩,⟨⟨(R u65 Z402 65),Z2862,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1099 70),Z3787,(R u70 Z1099 70),(R u70 Z1099 70)⟩,⟨Z1727,Z4156,Z1727,Z1727⟩,Z2320⟩,⟨⟨Z534,(R u57 Z3106 57),Z534,Z534⟩,⟨(R Z1292 u58 58),Z3921,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1851,(R u112 Z2465 112)⟩,⟨⟨(R u70 Z677 70),Z3384,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R Z1425 u84 84),Z3993,(R Z1425 u84 84),(R Z1425 u84 84)⟩,(R u112 Z2039 112),Z2621⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2786,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z942,Z3645,Z942,Z942⟩,⟨(R u96 Z1615 96),(R Z4085 u53 53),(R u96 Z1615 96),(R u96 Z1615 96)⟩,Z2226⟩,⟨⟨Z437,Z2897,Z437,Z437⟩,⟨(R u71 Z1139 71),Z3835,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1760,(R Z2353 u48 48)⟩,⟨⟨Z575,(R (R (R Z3207 u122 122) u125 125) u128 128),Z575,Z575⟩,⟨Z1322,Z3939,Z1322,Z1322⟩,(R Z1902 u69 69),(R u57 Z2496 57)⟩,⟨⟨(R u71 Z721 71),Z3433,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1466,Z4011,Z1466,Z1466⟩,(R u57 Z2080 57),Z2649⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2675,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u1 Z802 1),Z3509,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨(R u96 Z1509 96),(R Z4033 u84 84),(R u96 Z1509 96),(R u96 Z1509 96)⟩,Z2128⟩,⟨⟨(R u71 Z302 71),Z2823,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1034,Z3712,Z1034,Z1034⟩,⟨(R u1 Z1658 1),Z4119,(R u1 Z1658 1),(R u1 Z1658 1)⟩,(R u112 Z2261 112)⟩,⟨⟨Z477,(R (R u57 Z2929 57) u58 58),Z477,Z477⟩,⟨(R u57 Z1220 57),Z3881,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1799,Z2393⟩,⟨⟨Z618,Z3317,Z618,Z618⟩,⟨Z1365,Z3961,Z1365,Z1365⟩,(R u70 Z1951 70),(R Z2562 u58 58)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2729,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z849,Z3566,Z849,Z849⟩,⟨Z1534,Z4052,Z1534,Z1534⟩,Z2165⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z2846,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1069 6),Z3754,(R u6 Z1069 6),(R u6 Z1069 6)⟩,⟨Z1701,Z4137,Z1701,Z1701⟩,Z2300⟩,⟨⟨Z512,(R u64 Z3057 64),Z512,Z512⟩,⟨(R u121 Z1260 121),Z3907,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1831,(R u112 Z2416 112)⟩,⟨⟨(R u6 Z650 6),Z3339,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1395,Z3979,Z1395,Z1395⟩,(R u71 Z1994 71),(R Z2591 u122 122)⟩⟩,⟨⟨⟨Z163,Z2766,Z163,Z163⟩,⟨Z900,Z3599,Z900,Z900⟩,⟨(R u96 Z1567 96),Z4071,(R u96 Z1567 96),(R u96 Z1567 96)⟩,Z2205⟩,⟨⟨(R u65 Z409 65),(R u64 Z2870 64),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z1105,Z3810,Z1105,Z1105⟩,⟨Z1736,(R Z4160 u53 53),Z1736,Z1736⟩,(R Z2326 u125 125)⟩,⟨⟨Z550,(R u57 Z3118 57),Z550,Z550⟩,⟨Z1296,Z3927,Z1296,Z1296⟩,Z1879,(R u112 Z2472 112)⟩,⟨⟨(R u7 Z688 7),Z3390,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1440,Z3997,Z1440,Z1440⟩,(R u112 Z2045 112),Z2627⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2791,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z949 u84 84),Z3654,(R Z949 u84 84),(R Z949 u84 84)⟩,⟨(R u96 Z1621 96),Z4089,(R u96 Z1621 96),(R u96 Z1621 96)⟩,Z2233⟩,⟨⟨Z448,(R Z2906 u128 128),Z448,Z448⟩,⟨(R u71 Z1148 71),Z3841,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1772,(R u112 Z2358 112)⟩,⟨⟨Z579,(R u64 Z3216 64),Z579,Z579⟩,⟨Z1334,Z3943,Z1334,Z1334⟩,(R u6 Z1915 6),(R u121 Z2516 121)⟩,⟨⟨(R u71 Z729 71),Z3441,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R Z1476 u125 125),(R Z4015 u84 84),(R Z1476 u125 125),(R Z1476 u125 125)⟩,(R u121 Z2096 121),Z2653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2681,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z811 1),Z3515,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1513,(R Z4038 u84 84),Z1513,Z1513⟩,(R Z2138 u58 58)⟩,⟨⟨(R u71 Z310 71),Z2833,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1041,Z3718,Z1041,Z1041⟩,⟨(R u65 Z1673 65),Z4123,(R u65 Z1673 65),(R u65 Z1673 65)⟩,Z2265⟩,⟨⟨Z484,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z484,Z484⟩,⟨(R u57 Z1229 57),Z3895,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1806,Z2399⟩,⟨⟨(R Z627 u69 69),Z3321,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1373 u123 123),Z3967,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u7 Z1965 7),(R Z2567 u58 58)⟩⟩,⟨⟨⟨Z88,Z2738,Z88,Z88⟩,⟨Z860,Z3572,Z860,Z860⟩,⟨Z1549,Z4057,Z1549,Z1549⟩,(R Z2169 u122 122)⟩,⟨⟨(R u1 Z373 1),Z2853,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1076 6),Z3775,(R u6 Z1076 6),(R u6 Z1076 6)⟩,⟨Z1710,(R Z4148 u53 53),Z1710,Z1710⟩,Z2304⟩,⟨⟨Z521,(R u64 Z3071 64),Z521,Z521⟩,⟨Z1271,Z3911,Z1271,Z1271⟩,Z1839,Z2421⟩,⟨⟨(R u70 Z661 70),Z3353,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1405,Z3983,Z1405,Z1405⟩,(R u71 Z2002 71),Z2597⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z2776 u53 53),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z907,Z3610,Z907,Z907⟩,⟨Z1572,Z4075,Z1572,Z1572⟩,Z2214⟩,⟨⟨Z421,(R u64 Z2879 64),Z421,Z421⟩,⟨(R u7 Z1118 7),Z3820,(R u7 Z1118 7),(R u7 Z1118 7)⟩,⟨Z1744,Z4164,Z1744,Z1744⟩,Z2334⟩,⟨⟨Z554,(R u64 Z3172 64),Z554,Z554⟩,⟨Z1307,Z3931,Z1307,Z1307⟩,Z1884,(R (R u112 Z2482 112) u128 128)⟩,⟨⟨(R u7 Z697 7),Z3412,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1453,Z4003,Z1453,Z1453⟩,Z2060,Z2639⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2796,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z959,Z3661,Z959,Z959⟩,⟨(R u96 Z1630 96),Z4106,(R u96 Z1630 96),(R u96 Z1630 96)⟩,Z2243⟩,⟨⟨Z454,(R Z2910 u128 128),Z454,Z454⟩,⟨(R u71 Z1155 71),Z3861,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1777,Z2362⟩,⟨⟨Z590,Z3237,Z590,Z590⟩,⟨Z1342,Z3947,Z1342,Z1342⟩,(R u6 Z1923 6),(R u121 Z2525 121)⟩,⟨⟨Z739,Z3454,Z739,Z739⟩,⟨(R Z1480 u125 125),Z4020,(R Z1480 u125 125),(R Z1480 u125 125)⟩,(R u121 Z2104 121),Z2657⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2690,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z828 65),Z3524,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨(R u96 Z1518 96),(R (R Z4043 u53 53) u84 84),(R u96 Z1518 96),(R u96 Z1518 96)⟩,(R Z2143 u58 58)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z2837,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1051 u69 69),Z3724,(R Z1051 u69 69),(R Z1051 u69 69)⟩,⟨(R u65 Z1681 65),Z4128,(R u65 Z1681 65),(R u65 Z1681 65)⟩,Z2269⟩,⟨⟨Z495,(R u57 Z3003 57),Z495,Z495⟩,⟨(R u57 Z1235 57),Z3899,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1820,(R Z2407 u48 48)⟩,⟨⟨(R Z632 u69 69),Z3325,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1378,Z3971,Z1378,Z1378⟩,(R u7 Z1973 7),Z2573⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z2747 u125 125),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z878,Z3578,Z878,Z878⟩,⟨(R Z1558 u32 32),Z4061,(R Z1558 u32 32),(R Z1558 u32 32)⟩,Z2191⟩,⟨⟨(R u1 Z386 1),Z2857,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1091 70),Z3782,(R u70 Z1091 70),(R u70 Z1091 70)⟩,⟨Z1721,Z4152,Z1721,Z1721⟩,Z2311⟩,⟨⟨Z526,(R (R (R Z3100 u122 122) u123 123) u128 128),Z526,Z526⟩,⟨Z1277,Z3917,Z1277,Z1277⟩,Z1847,Z2427⟩,⟨⟨(R u70 Z670 70),Z3376,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u96 Z1413 96),Z3987,(R u96 Z1413 96),(R u96 Z1413 96)⟩,Z2011,Z2616⟩⟩,⟨⟨⟨(R u6 Z259 6),Z2782,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z924,Z3633,Z924,Z924⟩,⟨Z1578,Z4080,Z1578,Z1578⟩,(R Z2221 u123 123)⟩,⟨⟨Z428,Z2889,Z428,Z428⟩,⟨(R u7 Z1126 7),Z3825,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1749,Z2339⟩,⟨⟨Z564,(R Z3183 u58 58),Z564,Z564⟩,⟨(R Z1318 u122 122),Z3935,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z1892,(R (R u112 Z2486 112) u128 128)⟩,⟨⟨(R u7 Z706 7),Z3424,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1459,Z4007,Z1459,Z1459⟩,(R u57 Z2072 57),(R Z2645 u123 123)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2802,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z974,Z3680,Z974,Z974⟩,⟨(R (R u96 Z1637 96) u128 128),Z4110,(R (R u96 Z1637 96) u128 128),(R (R u96 Z1637 96) u128 128)⟩,Z2253⟩,⟨⟨Z463,(R u57 Z2921 57),Z463,Z463⟩,⟨Z1164,Z3866,Z1164,Z1164⟩,Z1784,(R u112 Z2367 112)⟩,⟨⟨(R Z601 u5 5),(R (R (R Z3260 u123 123) u125 125) u128 128),(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1347,Z3951,Z1347,Z1347⟩,(R u70 Z1938 70),(R u121 Z2532 121)⟩,⟨⟨(R u112 Z772 112),Z3472,(R u112 Z772 112),(R u112 Z772 112)⟩,⟨Z1488,Z4025,Z1488,Z1488⟩,Z2112,Z2661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2666,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u112 (R u96 Z784 96) 112),Z3500,(R u112 (R u96 Z784 96) 112),(R u112 (R u96 Z784 96) 112)⟩,⟨(R Z1502 u32 32),Z4030,(R Z1502 u32 32),(R Z1502 u32 32)⟩,Z2122⟩,⟨⟨(R u7 Z297 7),Z2811,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3707,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,⟨(R u1 Z1647 1),Z4116,(R u1 Z1647 1),(R u1 Z1647 1)⟩,Z2258⟩,⟨⟨Z472,(R u57 Z2926 57),Z472,Z472⟩,⟨(R u96 Z1204 96),Z3876,(R u96 Z1204 96),(R u96 Z1204 96)⟩,Z1796,Z2374⟩,⟨⟨Z612,(R u64 Z3269 64),Z612,Z612⟩,⟨Z1353,Z3958,Z1353,Z1353⟩,(R u70 Z1947 70),Z2551⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z2698 u84 84),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z840,Z3550,Z840,Z840⟩,⟨Z1525,Z4048,Z1525,Z1525⟩,Z2158⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z2843,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1060 6),Z3743,(R u6 Z1060 6),(R u6 Z1060 6)⟩,⟨Z1695,Z4134,Z1695,Z1695⟩,Z2289⟩,⟨⟨Z506,(R u57 Z3014 57),Z506,Z506⟩,⟨(R u121 Z1255 121),Z3904,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1825,(R u112 Z2413 112)⟩,⟨⟨(R u6 Z644 6),Z3333,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1389,Z3976,Z1389,Z1389⟩,(R u71 Z1988 71),Z2586⟩⟩,⟨⟨⟨Z141,Z2753,Z141,Z141⟩,⟨(R Z895 u84 84),Z3593,(R Z895 u84 84),(R Z895 u84 84)⟩,⟨(R u96 Z1564 96),Z4067,(R u96 Z1564 96),(R u96 Z1564 96)⟩,Z2200⟩,⟨⟨(R u65 Z403 65),(R u64 Z2867 64),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u70 Z1100 70),Z3789,(R u70 Z1100 70),(R u70 Z1100 70)⟩,⟨Z1730,Z4157,Z1730,Z1730⟩,(R Z2323 u125 125)⟩,⟨⟨Z536,(R u57 Z3111 57),Z536,Z536⟩,⟨(R Z1293 u58 58),Z3922,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1852,(R u112 Z2466 112)⟩,⟨⟨(R u70 Z679 70),Z3385,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1428,Z3994,Z1428,Z1428⟩,Z2040,Z2623⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2787,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z945 u84 84),Z3651,(R Z945 u84 84),(R Z945 u84 84)⟩,⟨(R u96 Z1616 96),Z4086,(R u96 Z1616 96),(R u96 Z1616 96)⟩,Z2227⟩,⟨⟨Z440,Z2898,Z440,Z440⟩,⟨(R u71 Z1142 71),Z3837,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1763,(R Z2355 u48 48)⟩,⟨⟨Z576,(R (R Z3209 u122 122) u125 125),Z576,Z576⟩,⟨Z1328,Z3940,Z1328,Z1328⟩,(R Z1904 u69 69),(R u57 Z2497 57)⟩,⟨⟨(R u71 Z723 71),Z3436,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1468,Z4012,Z1468,Z1468⟩,(R u57 Z2081 57),Z2650⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2676,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z804 1),Z3510,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨(R u96 Z1510 96),(R Z4034 u84 84),(R u96 Z1510 96),(R u96 Z1510 96)⟩,Z2130⟩,⟨⟨(R u71 Z303 71),Z2824,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1035,Z3713,Z1035,Z1035⟩,⟨(R u1 Z1659 1),Z4120,(R u1 Z1659 1),(R u1 Z1659 1)⟩,(R u112 Z2262 112)⟩,⟨⟨Z478,(R u121 Z2942 121),Z478,Z478⟩,⟨(R u57 Z1223 57),Z3882,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1801,Z2394⟩,⟨⟨Z619,Z3318,Z619,Z619⟩,⟨(R Z1370 u123 123),Z3962,(R Z1370 u123 123),(R Z1370 u123 123)⟩,Z1952,(R Z2563 u58 58)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2730,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z854,Z3568,Z854,Z854⟩,⟨Z1545,Z4053,Z1545,Z1545⟩,(R Z2166 u122 122)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z2847,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1071 6),Z3756,(R u6 Z1071 6),(R u6 Z1071 6)⟩,⟨Z1704,Z4138,Z1704,Z1704⟩,Z2301⟩,⟨⟨Z513,(R u64 Z3058 64),Z513,Z513⟩,⟨(R u121 Z1261 121),Z3908,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1833,(R u112 Z2418 112)⟩,⟨⟨(R u6 Z651 6),Z3341,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R Z1400 u32 32),Z3980,(R Z1400 u32 32),(R Z1400 u32 32)⟩,(R u71 Z1997 71),(R Z2592 u122 122)⟩⟩,⟨⟨⟨Z164,Z2768,Z164,Z164⟩,⟨Z902,Z3602,Z902,Z902⟩,⟨(R u96 Z1569 96),(R Z4072 u53 53),(R u96 Z1569 96),(R u96 Z1569 96)⟩,Z2207⟩,⟨⟨(R u65 Z411 65),(R u64 Z2873 64),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1110,Z3813,Z1110,Z1110⟩,⟨Z1741,(R Z4161 u53 53),Z1741,Z1741⟩,(R Z2327 u125 125)⟩,⟨⟨Z551,(R u57 Z3124 57),Z551,Z551⟩,⟨Z1298,Z3928,Z1298,Z1298⟩,Z1880,(R u112 Z2474 112)⟩,⟨⟨(R u7 Z691 7),Z3403,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1444,Z3998,Z1444,Z1444⟩,(R u112 Z2048 112),Z2630⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2792,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z950,Z3656,Z950,Z950⟩,⟨(R u96 Z1624 96),Z4102,(R u96 Z1624 96),(R u96 Z1624 96)⟩,Z2237⟩,⟨⟨Z450,(R Z2907 u128 128),Z450,Z450⟩,⟨(R u71 Z1150 71),Z3854,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1773,(R u112 Z2359 112)⟩,⟨⟨Z580,(R u64 Z3219 64),Z580,Z580⟩,⟨Z1336,Z3944,Z1336,Z1336⟩,(R u6 Z1918 6),(R u121 Z2519 121)⟩,⟨⟨(R u71 Z730 71),Z3443,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R Z1477 u125 125),Z4016,(R Z1477 u125 125),(R Z1477 u125 125)⟩,(R u121 Z2098 121),Z2654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2684,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z821 65),Z3517,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1514,(R Z4039 u84 84),Z1514,Z1514⟩,(R Z2140 u58 58)⟩,⟨⟨(R u71 Z311 71),Z2834,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1043,Z3719,Z1043,Z1043⟩,⟨(R u65 Z1675 65),Z4125,(R u65 Z1675 65),(R u65 Z1675 65)⟩,(R u112 Z2266 112)⟩,⟨⟨Z486,(R u57 Z3000 57),Z486,Z486⟩,⟨(R u57 Z1231 57),Z3896,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1808,Z2401⟩,⟨⟨(R Z628 u69 69),Z3322,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1374 u123 123),Z3968,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u7 Z1967 7),Z2568⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2739,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z863,Z3574,Z863,Z863⟩,⟨Z1550,(R Z4058 u53 53),Z1550,Z1550⟩,Z2170⟩,⟨⟨(R u1 Z376 1),Z2854,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1077 6),Z3776,(R u6 Z1077 6),(R u6 Z1077 6)⟩,⟨Z1715,Z4149,Z1715,Z1715⟩,Z2306⟩,⟨⟨Z522,(R Z3076 u58 58),Z522,Z522⟩,⟨Z1272,Z3912,Z1272,Z1272⟩,Z1841,Z2422⟩,⟨⟨(R u70 Z664 70),Z3372,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u96 Z1407 96),Z3984,(R u96 Z1407 96),(R u96 Z1407 96)⟩,(R u71 Z2003 71),Z2607⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z2777 u53 53),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z913,Z3613,Z913,Z913⟩,⟨Z1573,Z4076,Z1573,Z1573⟩,(R Z2217 u123 123)⟩,⟨⟨Z424,Z2882,Z424,Z424⟩,⟨(R u7 Z1120 7),Z3821,(R u7 Z1120 7),(R u7 Z1120 7)⟩,⟨Z1745,Z4165,Z1745,Z1745⟩,Z2335⟩,⟨⟨Z556,(R u64 Z3173 64),Z556,Z556⟩,⟨Z1309,Z3932,Z1309,Z1309⟩,Z1886,(R u112 Z2483 112)⟩,⟨⟨(R u7 Z701 7),Z3415,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1454,Z4004,Z1454,Z1454⟩,Z2064,(R Z2641 u123 123)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2797,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z967,Z3663,Z967,Z967⟩,⟨(R u96 Z1634 96),Z4107,(R u96 Z1634 96),(R u96 Z1634 96)⟩,(R u112 Z2250 112)⟩,⟨⟨Z457,(R Z2911 u128 128),Z457,Z457⟩,⟨(R u71 Z1156 71),Z3862,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1778,Z2363⟩,⟨⟨Z592,Z3257,Z592,Z592⟩,⟨Z1344,Z3948,Z1344,Z1344⟩,(R u6 Z1924 6),(R u121 Z2528 121)⟩,⟨⟨(R (R Z763 u32 32) u48 48),Z3469,(R (R Z763 u32 32) u48 48),(R (R Z763 u32 32) u48 48)⟩,⟨Z1481,Z4021,Z1481,Z1481⟩,(R u121 Z2106 121),Z2658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2694,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z830 65),Z3545,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨(R u96 Z1519 96),(R Z4044 u84 84),(R u96 Z1519 96),(R u96 Z1519 96)⟩,Z2147⟩,⟨⟨Z315,Z2838,Z315,Z315⟩,⟨(R Z1053 u69 69),Z3733,(R Z1053 u69 69),(R Z1053 u69 69)⟩,⟨(R u65 Z1682 65),Z4129,(R u65 Z1682 65),(R u65 Z1682 65)⟩,Z2273⟩,⟨⟨Z496,(R u57 Z3010 57),Z496,Z496⟩,⟨(R u121 Z1246 121),Z3900,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1821,(R u112 Z2409 112)⟩,⟨⟨Z633,Z3326,Z633,Z633⟩,⟨Z1379,Z3972,Z1379,Z1379⟩,(R u7 Z1976 7),Z2577⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z2748 u125 125),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z880,Z3579,Z880,Z880⟩,⟨(R Z1559 u32 32),Z4062,(R Z1559 u32 32),(R Z1559 u32 32)⟩,Z2193⟩,⟨⟨Z391,Z2858,Z391,Z391⟩,⟨(R u70 Z1093 70),Z3783,(R u70 Z1093 70),(R u70 Z1093 70)⟩,⟨Z1722,(R Z4153 u53 53),Z1722,Z1722⟩,Z2313⟩,⟨⟨Z527,(R (R (R Z3101 u122 122) u123 123) u128 128),Z527,Z527⟩,⟨Z1283,Z3918,Z1283,Z1283⟩,Z1848,Z2434⟩,⟨⟨(R u70 Z673 70),Z3378,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R u96 Z1414 96),Z3988,(R u96 Z1414 96),(R u96 Z1414 96)⟩,Z2017,Z2618⟩⟩,⟨⟨⟨(R u6 Z260 6),Z2783,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z935,Z3641,Z935,Z935⟩,⟨Z1579,Z4081,Z1579,Z1579⟩,(R Z2222 u123 123)⟩,⟨⟨Z431,Z2891,Z431,Z431⟩,⟨(R u7 Z1127 7),Z3827,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1751,Z2346⟩,⟨⟨Z565,Z3204,Z565,Z565⟩,⟨(R Z1319 u122 122),Z3936,(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z1895,(R (R u112 Z2487 112) u128 128)⟩,⟨⟨(R u71 Z714 71),Z3425,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1460,Z4008,Z1460,Z1460⟩,(R u57 Z2074 57),(R Z2646 u123 123)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z2803,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z975,Z3689,Z975,Z975⟩,⟨(R (R u96 Z1638 96) u128 128),Z4111,(R (R u96 Z1638 96) u128 128),(R (R u96 Z1638 96) u128 128)⟩,(R u112 Z2254 112)⟩,⟨⟨Z466,(R u57 Z2922 57),Z466,Z466⟩,⟨(R Z1187 u32 32),Z3868,(R Z1187 u32 32),(R Z1187 u32 32)⟩,Z1786,(R u112 Z2368 112)⟩,⟨⟨(R Z602 u5 5),(R (R Z3262 u123 123) u128 128),(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1348,Z3952,Z1348,Z1348⟩,(R u70 Z1940 70),Z2537⟩,⟨⟨(R u112 (R u96 Z775 96) 112),Z3473,(R u112 (R u96 Z775 96) 112),(R u112 (R u96 Z775 96) 112)⟩,⟨Z1490,Z4026,Z1490,Z1490⟩,Z2117,Z2662⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2462268 ok2462268)
