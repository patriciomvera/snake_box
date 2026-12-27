import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2477813 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 16175145129) (lf 286739) (lf 286739)) (node (lf 1335331) (lf 3391789) (lf 1335331) (lf 1335331)) (node (lf 106115288703129) (lf 125355600674856) (lf 106115288703129) (lf 106115288703129)) (lf 7449731147)) (node (node (lf 1433735) (lf 139104127590573) (lf 1433735) (lf 1433735)) (node (lf 97318121824421) (lf 3490139) (lf 97318121824421) (lf 97318121824421)) (node (lf 106115557138589) (lf 138551887888456) (lf 106115557138589) (lf 106115557138589)) (lf 5973401623)) (node (node (lf 100615582834835) (lf 1693419987324829752) (lf 100615582834835) (lf 100615582834835)) (node (lf 8707709976289488486564) (lf 11274616837) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 4765294659) (lf 999919527894007962)) (node (node (lf 2214830101) (lf 3547567) (lf 2214830101) (lf 2214830101)) (node (lf 11363464596172608667668) (lf 16644104312) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 114912455614601) (lf 53332690051161))) (node (node (node (lf 172037) (lf 61030211084331) (lf 172037) (lf 172037)) (node (lf 55528894275619) (lf 3391803) (lf 55528894275619) (lf 55528894275619)) (node (lf 34638710399003) (lf 131953475846196) (lf 34638710399003) (lf 34638710399003)) (lf 53331750412361)) (node (node (lf 1543675923) (lf 140203907735787) (lf 1543675923) (lf 1543675923)) (node (lf 1400875) (lf 3359083) (lf 1400875) (lf 1400875)) (node (lf 69823350956091) (lf 16643981398) (lf 69823350956091) (lf 69823350956091)) (lf 53332287332425)) (node (node (lf 84628054252200188107210760) (lf 16980353213) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16040468655) (lf 14630469637) (lf 16040468655) (lf 16040468655)) (lf 55530505183301) (lf 68725718556749)) (node (node (lf 14832607389) (lf 3326223) (lf 14832607389) (lf 14832607389)) (node (lf 11437260579666835849238) (lf 12886089792) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 1663051) (lf 15101304993))) (node (node (node (lf 40134926082057) (lf 1941613) (lf 40134926082057) (lf 40134926082057)) (node (lf 8412490009117514285188) (lf 3342661) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 855787295844221082) (lf 139650191573046) (lf 855787295844221082) (lf 855787295844221082)) (lf 8855446076609906966672)) (node (node (lf 46730922074131) (lf 1974385) (lf 46730922074131) (lf 46730922074131)) (node (lf 129205167038635) (lf 3539313) (lf 129205167038635) (lf 129205167038635)) (node (lf 140200686117039) (lf 128658162139236) (lf 140200686117039) (lf 140200686117039)) (lf 136904298930377)) (node (node (lf 6789122479188201341064) (lf 17114800353) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 91880723694654925561987088) (lf 1187847) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 7822338331541218279556) (lf 139103053717661)) (node (node (lf 14966595743) (lf 3195163) (lf 14966595743) (lf 14966595743)) (node (lf 35737953558581) (lf 16107315312) (lf 35737953558581) (lf 35737953558581)) (lf 129207314800843) (lf 130307497435301))) (node (node (node (lf 1417349) (lf 68726792429613) (lf 1417349) (lf 1417349)) (node (lf 12282306727) (lf 3211601) (lf 12282306727) (lf 12282306727)) (node (lf 68723839311925) (lf 119859653066816) (lf 68723839311925) (lf 68723839311925)) (lf 12544200349672429617172)) (node (node (lf 99516339658901) (lf 16175194321) (lf 99516339658901) (lf 99516339658901)) (node (lf 4094042157) (lf 3506557) (lf 4094042157) (lf 4094042157)) (lf 35737953509409) (lf 1558297154224209946)) (node (node (lf 120407194837147) (lf 1144052860462039232) (lf 120407194837147) (lf 120407194837147)) (node (lf 12550840499) (lf 13422878792) (lf 12550840499) (lf 12550840499)) (lf 44535120453701) (lf 52232909938767)) (node (node (lf 87045020344130017658339344) (lf 3178789) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 35737953443865) (lf 123155503644696) (lf 35737953443865) (lf 35737953443865)) (lf 14027432139) (lf 66528037642341)))) (node (node (node (node (lf 1204357) (lf 136905372803301) (lf 1204357) (lf 1204357)) (node (lf 11208532131) (lf 3457327) (lf 11208532131) (lf 11208532131)) (node (lf 136901614280857) (lf 138549740404776) (lf 136901614280857) (lf 136901614280857)) (lf 14027448523)) (node (node (lf 1695919) (lf 9298240007368015970476) (lf 1695919) (lf 1695919)) (node (lf 97318121824393) (lf 3408225) (lf 97318121824393) (lf 97318121824393)) (node (lf 139100905971885) (lf 123159530176596) (lf 139100905971885) (lf 139100905971885)) (lf 12617996333166656798742)) (node (node (lf 819738705199775878) (lf 136904835801273) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 4228259887) (lf 12214255621) (lf 4228259887) (lf 4228259887)) (lf 14161584323) (lf 68725987057755)) (node (node (lf 6241361941) (lf 3227913) (lf 6241361941) (lf 6241361941)) (node (lf 103915996995733) (lf 17046757502) (lf 103915996995733) (lf 103915996995733)) (lf 119311039013061) (lf 53332555735073))) (node (node (node (lf 1220741) (lf 13355938164705535279146) (lf 1220741) (lf 1220741)) (node (lf 55528894341157) (lf 3244351) (lf 55528894341157) (lf 55528894341157)) (node (lf 1414164371881811994) (lf 102266795671606) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 62128917192781)) (node (node (lf 10403094675) (lf 16175194319) (lf 10403094675) (lf 10403094675)) (node (lf 58827831877675) (lf 3506539) (lf 58827831877675) (lf 58827831877675)) (node (lf 69823350956063) (lf 125358956118106) (lf 69823350956063) (lf 69823350956063)) (lf 48933972287513)) (node (node (lf 101715094462613) (lf 69826438225983) (lf 101715094462613) (lf 101715094462613)) (node (lf 12819226791) (lf 15301640197) (lf 12819226791) (lf 12819226791)) (lf 97926681079912863791333380) (lf 123709890977997)) (node (node (lf 2214846487) (lf 3227925) (lf 2214846487) (lf 2214846487)) (node (lf 105015777091735) (lf 14228267092) (lf 105015777091735) (lf 105015777091735)) (lf 58829979639883) (lf 8302034753247350751392))) (node (node (node (lf 110512261243017) (lf 62129722712109) (lf 110512261243017) (lf 110512261243017)) (node (lf 1368103) (lf 3375433) (lf 1368103) (lf 1368103)) (node (lf 1548349) (lf 12482953274) (lf 1548349) (lf 1548349)) (lf 14295916739)) (node (node (lf 29139004497941) (lf 62129722695729) (lf 29139004497941) (lf 29139004497941)) (node (lf 129205167022243) (lf 3424633) (lf 129205167022243) (lf 129205167022243)) (node (lf 140200551866551) (lf 139653278580836) (lf 140200551866551) (lf 140200551866551)) (lf 1117015867454554312)) (node (node (lf 7969822190145161576584) (lf 17114603713) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 132503030849709) (lf 10201653272) (lf 132503030849709) (lf 132503030849709)) (lf 8412670172896167501956) (lf 9298167940976811278492)) (node (node (lf 12819095703) (lf 3490077) (lf 12819095703) (lf 12819095703)) (node (lf 35737953558569) (lf 16912621692) (lf 35737953558569) (lf 35737953558569)) (lf 1053962173398221003) (lf 129757741613220))) (node (node (node (lf 1679533) (lf 139104396091627) (lf 1679533) (lf 1679533)) (node (lf 12282355879) (lf 3424597) (lf 12282355879) (lf 12282355879)) (node (lf 68723570810909) (lf 131954281152576) (lf 68723570810909) (lf 68723570810909)) (lf 121510330785941)) (node (node (lf 6641530511650192507012) (lf 16175145137) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7315365933) (lf 3408255) (lf 7315365933) (lf 7315365933)) (lf 11806208975238779502624) (lf 121510733439179)) (node (node (lf 102815008776339) (lf 3162371) (lf 102815008776339) (lf 102815008776339)) (node (lf 12282388643) (lf 1106006) (lf 12282388643) (lf 12282388643)) (lf 57729796874309) (lf 140202833862875)) (node (node (lf 123705863954589) (lf 3227943) (lf 123705863954589) (lf 123705863954589)) (node (lf 94300641436780481776779288) (lf 136349643374616) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (lf 14027432133) (lf 66527500738601)))) (node (node (node (node (lf 1335431) (lf 128108474212521) (lf 1335431) (lf 1335431)) (node (lf 12013854883) (lf 3391797) (lf 12013854883) (lf 12013854883)) (node (lf 136901614182553) (lf 105565196386356) (lf 136901614182553) (lf 136901614182553)) (lf 13893198023)) (node (node (lf 270353) (lf 69826572574827) (lf 270353) (lf 270353)) (node (lf 128104984289445) (lf 3514795) (lf 128104984289445) (lf 128104984289445)) (node (lf 9298023808194401697948) (lf 136353669906516) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 66526426882133)) (node (node (lf 18143619768341) (lf 208915598770268) (lf 18143619768341) (lf 18143619768341)) (node (lf 7449468971) (lf 12885426181) (lf 7449468971) (lf 7449468971)) (lf 945866985711370435) (lf 51133398294557)) (node (node (lf 10537361557) (lf 3260685) (lf 10537361557) (lf 10537361557)) (node (lf 101716973625493) (lf 11275477032) (lf 101716973625493) (lf 101716973625493)) (lf 119310502109321) (lf 12986944728738600452128))) (node (node (node (lf 188423) (lf 131407546245291) (lf 188423) (lf 188423)) (node (lf 99517413499043) (lf 3408193) (lf 99517413499043) (lf 99517413499043)) (node (lf 103916399648939) (lf 12214517814) (lf 103916399648939) (lf 103916399648939)) (lf 114912858317001)) (node (node (lf 12013723795) (lf 17114718443) (lf 12013723795) (lf 12013723795)) (node (lf 58827831861283) (lf 3285391) (lf 58827831861283) (lf 58827831861283)) (node (lf 96114251522628260181950494) (lf 138553095848026) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 66526963769369)) (node (node (lf 119307280507017) (lf 17114587327) (lf 119307280507017) (lf 119307280507017)) (node (lf 1450033) (lf 16107044869) (lf 1450033) (lf 1450033)) (lf 125907571876035) (lf 139103053766869)) (node (node (lf 4228112411) (lf 3277079) (lf 4228112411) (lf 4228112411)) (node (lf 100617327796375) (lf 14630920282) (lf 100617327796375) (lf 100617327796375)) (lf 113813212455107) (lf 1603340847951945796))) (node (node (node (lf 237585) (lf 68726792478797) (lf 237585) (lf 237585)) (node (lf 10846892702916925472774) (lf 3490121) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 68723839311931) (lf 128655343566906) (lf 68723839311931) (lf 68723839311931)) (lf 981901281160872082)) (node (node (lf 83417800140907063963435012) (lf 13577312605488510992432) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1053944578930204834) (lf 3539321) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 140200551833759) (lf 139653681234026) (lf 140200551833759) (lf 140200551833759)) (lf 1794139)) (node (node (lf 32437539397651) (lf 16980517089) (lf 32437539397651) (lf 32437539397651)) (node (lf 132503030833321) (lf 12080701492) (lf 132503030833321) (lf 132503030833321)) (lf 12027628456416746422278) (lf 53332690034767)) (node (node (lf 1318945) (lf 3522847) (lf 1318945) (lf 1318945)) (node (lf 66524279136297) (lf 98966247473176) (lf 66524279136297) (lf 66524279136297)) (lf 5167996997) (lf 15637995687))) (node (node (node (lf 647185) (lf 130307900350669) (lf 647185) (lf 647185)) (node (lf 31339370061861) (lf 3359063) (lf 31339370061861) (lf 31339370061861)) (node (lf 106115557187741) (lf 116561655005256) (lf 106115557187741) (lf 106115557187741)) (lf 119311307415701)) (node (node (lf 7822230220957885309060) (lf 1040505) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12684992683) (lf 3539327) (lf 12684992683) (lf 12684992683)) (lf 12953575609) (lf 122610245066907)) (node (node (lf 837756402579759250) (lf 3227907) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 6863008549520194945170) (lf 15033491552) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 99135754527523827993837576) (lf 140202699612367)) (node (node (lf 106113677893785) (lf 3424553) (lf 106113677893785) (lf 106113677893785)) (node (lf 136901614297269) (lf 100066832859176) (lf 136901614297269) (lf 136901614297269)) (lf 15906480325) (lf 62129453998121)))) (node (node (node (node (lf 1597603) (lf 136904835670185) (lf 1597603) (lf 1597603)) (node (lf 24741763391523) (lf 3522869) (lf 24741763391523) (lf 24741763391523)) (node (lf 9150449853405433495704) (lf 119858847760436) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 16040714439)) (node (node (lf 1319057) (lf 69826438324303) (lf 1319057) (lf 1319057)) (node (lf 8560081976655523119240) (lf 3424613) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1564735) (lf 15033172054) (lf 1564735) (lf 1564735)) (lf 53332287348761)) (node (node (lf 48930482233353) (lf 1711436585126035516) (lf 48930482233353) (lf 48930482233353)) (node (lf 91277957943850287122169894) (lf 14227767301) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 46734412128323) (lf 68725987057749)) (node (node (lf 12684894365) (lf 3211535) (lf 12684894365) (lf 12684894365)) (node (lf 828761849185206420) (lf 12215001142) (lf 828761849185206420) (lf 828761849185206420)) (lf 8560226109437932765320) (lf 15101321433))) (node (node (node (lf 1237127) (lf 1071986469458493610) (lf 1237127) (lf 1237127)) (node (lf 125905692598437) (lf 3522881) (lf 125905692598437) (lf 125905692598437)) (node (lf 105015911276699) (lf 128655075131446) (lf 105015911276699) (lf 105015911276699)) (lf 123709085556937)) (node (node (lf 7748434236364146507923) (lf 140203773485231) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 102816082665643) (lf 3441009) (lf 102816082665643) (lf 102816082665643)) (node (lf 140200686117051) (lf 131956428636256) (lf 140200686117051) (lf 140200686117051)) (lf 123709622493337)) (node (node (lf 119307817394325) (lf 17114833137) (lf 119307817394325) (lf 119307817394325)) (node (lf 35737416605737) (lf 16912449541) (lf 35737416605737) (lf 35737416605737)) (lf 117111747322053) (lf 123709890928845)) (node (node (lf 86441664369572614550798358) (lf 3473689) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 828762948696850582) (lf 15302008932) (lf 828762948696850582) (lf 828762948696850582)) (lf 129206375243971) (lf 13134568226422339960868))) (node (node (node (lf 1286289) (lf 62129722662957) (lf 1286289) (lf 1286289)) (node (lf 100616656707747) (lf 3342667) (lf 100616656707747) (lf 100616656707747)) (node (lf 68723570860077) (lf 139650460008506) (lf 68723570860077) (lf 68723570860077)) (lf 1531274456747122756)) (node (node (lf 117108257235091) (lf 13577312604388730732592) (lf 117108257235091) (lf 117108257235091)) (node (lf 3020251173) (lf 3391869) (lf 3020251173) (lf 3020251173)) (node (lf 9371806279240076607646) (lf 138555109113976) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 1558297154291458122)) (node (node (lf 50031738707987) (lf 16712081601) (lf 50031738707987) (lf 50031738707987)) (node (lf 8855301943827497320592) (lf 12483354682) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 13893181639) (lf 69825498701911)) (node (node (lf 35736342732825) (lf 3277089) (lf 35736342732825) (lf 35736342732825)) (node (lf 66524816023605) (lf 109961363914776) (lf 66524816023605) (lf 66524816023605)) (lf 6241755205) (lf 15570878630))) (node (node (node (lf 1302673) (lf 139104396091621) (lf 1302673) (lf 1302673)) (node (lf 89464347790445215167578120) (lf 3539287) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 139100906021045) (lf 125357748158536) (lf 139100906021045) (lf 139100906021045)) (lf 990910679573217428)) (node (node (lf 47830836371475) (lf 1040439) (lf 47830836371475) (lf 47830836371475)) (node (lf 15906250925) (lf 1089553) (lf 15906250925) (lf 15906250925)) (lf 12953559217) (lf 8191345281055680184474)) (node (node (lf 2214830107) (lf 3416479) (lf 2214830107) (lf 2214830107)) (node (lf 1387141674337476644) (lf 15704580202) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 119310502125765) (lf 1144037465621479582)) (node (node (lf 8264866511433774596240) (lf 3162411) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 101717107875993) (lf 116559507521576) (lf 101717107875993) (lf 101717107875993)) (lf 5436465227) (lf 15638241481))))) (node (node (node (node (node (lf 548883) (lf 16712016073) (lf 548883) (lf 548883)) (node (lf 2617548835) (lf 3440941) (lf 2617548835) (lf 2617548835)) (node (lf 136902151184565) (lf 128654135607336) (lf 136902151184565) (lf 136902151184565)) (lf 6375989319)) (node (node (lf 1695879) (lf 9298240007368016167116) (lf 1695879) (lf 1695879)) (node (lf 101716168335525) (lf 3277149) (lf 101716168335525) (lf 101716168335525)) (node (lf 139101174472885) (lf 139651399532616) (lf 139101174472885) (lf 139101174472885)) (lf 52232641372183)) (node (node (lf 100615985504407) (lf 16712016089) (lf 100615985504407) (lf 100615985504407)) (node (lf 1433647) (lf 11275378728) (lf 1433647) (lf 1433647)) (lf 5033730115) (lf 1810525)) (node (node (lf 4093911069) (lf 3383707) (lf 4093911069) (lf 4093911069)) (node (lf 103916265447603) (lf 16912449543) (lf 103916265447603) (lf 103916265447603)) (lf 128107668906183) (lf 53332690051153))) (node (node (node (lf 303109) (lf 59930564976683) (lf 303109) (lf 303109)) (node (lf 29140078370853) (lf 3440955) (lf 29140078370853) (lf 29140078370853)) (node (lf 34638576050203) (lf 136351522422836) (lf 34638576050203) (lf 34638576050203)) (lf 62128917192783)) (node (node (lf 1812111379) (lf 132507192090831) (lf 1812111379) (lf 1812111379)) (node (lf 58827026571307) (lf 3391851) (lf 58827026571307) (lf 58827026571307)) (node (lf 35738356211759) (lf 16912449622) (lf 35738356211759) (lf 35738356211759)) (lf 66526963769429)) (node (node (lf 84628054252200188107194376) (lf 139104060407996) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 11745452199) (lf 14630821978) (lf 11745452199) (lf 11745452199)) (lf 55531042054213) (lf 68725718556701)) (node (node (lf 8117414157133615939732) (lf 3424531) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 105015777091763) (lf 13422362641) (lf 105015777091763) (lf 105015777091763)) (lf 50033081294923) (lf 15101272273))) (node (node (node (lf 79790579942186610048679940) (lf 62129722712165) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8412526037914533249156) (lf 3162439) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 855787295844155546) (lf 105565599039546) (lf 855787295844155546) (lf 855787295844155546)) (lf 8855446076609906933904)) (node (node (lf 29139004465171) (lf 62129856913489) (lf 29139004465171) (lf 29139004465171)) (node (lf 102816082649251) (lf 3252619) (lf 102816082649251) (lf 102816082649251)) (node (lf 140200686117023) (lf 131956697071716) (lf 140200686117023) (lf 140200686117023)) (lf 123709622395033)) (node (node (lf 7969714099905612644488) (lf 17114800321) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 91882494582086001678942224) (lf 1105937) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 8412634141899923931268) (lf 9298167940976811344076)) (node (node (lf 10671579287) (lf 3244315) (lf 10671579287) (lf 10671579287)) (node (lf 31339772813353) (lf 16643981329) (lf 31339772813353) (lf 31339772813353)) (lf 129207314768067) (lf 129757943210180))) (node (node (node (lf 1679493) (lf 110016382146554406048989228) (lf 1679493) (lf 1679493)) (node (lf 100617059360931) (lf 3342673) (lf 100617059360931) (lf 100617059360931)) (node (lf 68723839311917) (lf 123158187999296) (lf 68723839311917) (lf 68723839311917)) (lf 119311307530437)) (node (node (lf 117108525703317) (lf 16175194289) (lf 117108525703317) (lf 117108525703317)) (node (lf 7315267629) (lf 3539325) (lf 7315267629) (lf 7315267629)) (lf 96716463925156082222497824) (lf 122610379350227)) (node (node (lf 102814874558611) (lf 1144052859925168320) (lf 102814874558611) (lf 102814874558611)) (node (lf 12148170915) (lf 14227767303) (lf 12148170915) (lf 12148170915)) (lf 48933166964805) (lf 69825364451415)) (node (node (lf 87046200935750735069642768) (lf 3309861) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 66524816023593) (lf 125354526933016) (lf 66524816023593) (lf 66524816023593)) (lf 13758980293) (lf 62129454227529)))) (node (node (node (node (lf 1335429) (lf 132506789388489) (lf 1335429) (lf 1335429)) (node (lf 11476967587) (lf 3178801) (lf 11476967587) (lf 11476967587)) (node (lf 106115288604825) (lf 139649252048936) (lf 106115288604825) (lf 106115288604825)) (lf 14027448519)) (node (node (lf 927837191354318982) (lf 9298226494919463764140) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 128104984289447) (lf 3440993) (lf 128104984289447) (lf 128104984289447)) (node (lf 139100905971869) (lf 125358553464916) (lf 139100905971869) (lf 139100905971869)) (lf 1777753)) (node (node (lf 819742003801809030) (lf 136904768684216) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 7449485359) (lf 12214902838) (lf 7449485359) (lf 7449485359)) (lf 13624729795) (lf 53332555816989)) (node (node (lf 6241624093) (lf 3178765) (lf 6241624093) (lf 6241624093)) (node (lf 99517816152213) (lf 10200743953) (lf 99517816152213) (lf 99517816152213)) (lf 128107132035269) (lf 12986944728738600517712))) (node (node (node (lf 1351813) (lf 13355938164705535279146) (lf 1351813) (lf 1351813)) (node (lf 88255274378863047984037892) (lf 3309887) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1414163272302936090) (lf 105565330604086) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 62128917192777)) (node (node (lf 12013707411) (lf 16175194287) (lf 12013707411) (lf 12013707411)) (node (lf 32438747488291) (lf 3309933) (lf 32438747488291) (lf 32438747488291)) (node (lf 34638576148527) (lf 128657491050586) (lf 34638576148527) (lf 34638576148527)) (lf 66526426865689)) (node (node (lf 119307280507029) (lf 1720444884026638398) (lf 119307280507029) (lf 119307280507029)) (node (lf 16040452263) (lf 15301910628) (lf 16040452263) (lf 16040452263)) (lf 97926681115943859833552900) (lf 139103322218715)) (node (node (lf 4228128799) (lf 3277077) (lf 4228128799) (lf 4228128799)) (node (lf 101717107859607) (lf 704529) (lf 101717107859607) (lf 101717107859607)) (lf 58829979607107) (lf 1876069))) (node (node (node (lf 6198790635083801870468) (lf 68726792478821) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 25841275035683) (lf 3408201) (lf 25841275035683) (lf 25841275035683)) (node (lf 35738222026805) (lf 119859250413626) (lf 35738222026805) (lf 35738222026805)) (lf 14295916691)) (node (node (lf 46731190542357) (lf 62129722499121) (lf 46731190542357) (lf 46731190542357)) (node (lf 837765199746654370) (lf 3449251) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 140200551866543) (lf 131957099724906) (lf 140200551866543) (lf 140200551866543)) (lf 1008925627771322520)) (node (node (lf 7969822190145161560200) (lf 16980582641) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 106114751783081) (lf 11274616839) (lf 106114751783081) (lf 106114751783081)) (lf 1630279) (lf 9298167940976408625308)) (node (node (lf 14966579351) (lf 3522845) (lf 14966579351) (lf 14966579351)) (node (lf 35737953558553) (lf 17046683665) (lf 35737953558553) (lf 35737953558553)) (lf 1053962173398212802) (lf 1062977070777794724))) (node (node (node (lf 918828892453732484) (lf 132507057873101) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 6715398561535624495238) (lf 3473749) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 95509714816837451367415836) (lf 136352327729216) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 117112149942421)) (node (node (lf 7822122132367603810436) (lf 8892402629997261095088) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 90673421238059478307651620) (lf 3441023) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 11806208975238511067168) (lf 121510733439131)) (node (node (lf 120407194820755) (lf 3187075) (lf 120407194820755) (lf 120407194820755)) (node (lf 12282388627) (lf 14630469639) (lf 12282388627) (lf 12282388627)) (lf 44535120437257) (lf 123710025195679)) (node (node (lf 106113677910169) (lf 3309863) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115288719541) (lf 138548666662936) (lf 106115288719541) (lf 106115288719541)) (lf 14832771277) (lf 57731139051561)))) (node (node (node (node (lf 1597575) (lf 136905372803273) (lf 1597575) (lf 1597575)) (node (lf 12013887651) (lf 3424565) (lf 12013887651) (lf 12013887651)) (node (lf 7084382990303170461848) (lf 109963242962996) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 14966972619)) (node (node (lf 401425) (lf 62129856929871) (lf 401425) (lf 401425)) (node (lf 101716168319113) (lf 3539297) (lf 101716168319113) (lf 101716168319113)) (node (lf 9298023808194401632412) (lf 138552693194836) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 48934106603545)) (node (node (lf 31338296188951) (lf 208915598770236) (lf 31338296188951) (lf 31338296188951)) (node (lf 4228243495) (lf 12885991488) (lf 4228243495) (lf 4228243495)) (lf 1613893) (lf 68725718605901)) (node (node (lf 12684861595) (lf 3293453) (lf 12684861595) (lf 12684861595)) (node (lf 103915996881045) (lf 12080021521) (lf 103915996881045) (lf 103915996881045)) (lf 128106595131529) (lf 12986944728738332016672))) (node (node (node (lf 319495) (lf 130307900137643) (lf 319495) (lf 319495)) (node (lf 125905692565667) (lf 3440961) (lf 125905692565667) (lf 125905692565667)) (node (lf 103916399648923) (lf 119858981978166) (lf 103916399648923) (lf 103916399648923)) (lf 123709085573325)) (node (node (lf 14161207443) (lf 16040943823) (lf 14161207443) (lf 14161207443)) (node (lf 10994520702001000833058) (lf 3342703) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 106115691405495) (lf 139652607492186) (lf 106115691405495) (lf 106115691405495)) (lf 66526426767385)) (node (node (lf 119309428007063) (lf 140203773386943) (lf 119309428007063) (lf 119309428007063)) (node (lf 35737416622121) (lf 16107217008) (lf 35737416622121) (lf 35737416622121)) (lf 117111747289283) (lf 121510733455517)) (node (node (lf 6375596059) (lf 3375385) (lf 6375596059) (lf 6375596059)) (node (lf 105015642742935) (lf 15033171985) (lf 105015642742935) (lf 105015642742935)) (lf 120410416455883) (lf 1603340847951945764))) (node (node (node (lf 368657) (lf 68726792478765) (lf 368657) (lf 368657)) (node (lf 10846928735012546469894) (lf 3539273) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 33539064504365) (lf 131953878499386) (lf 33539064504365) (lf 33539064504365)) (lf 1744981)) (node (node (lf 83418980732527781374738436) (lf 111225344864161882050265136) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1053944579064422562) (lf 3187075) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 7084410014100092207262) (lf 136355548954736) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 52233044189259)) (node (node (lf 50031738724379) (lf 16980517057) (lf 50031738724379) (lf 50031738724379)) (node (lf 132504104607913) (lf 12214255623) (lf 132504104607913) (lf 132504104607913)) (lf 12027664488512300269574) (lf 69825498701915)) (node (node (lf 35736342749209) (lf 3178785) (lf 35736342749209) (lf 35736342749209)) (node (lf 66524279136281) (lf 100065759117336) (lf 66524279136281) (lf 66524279136281)) (lf 5436448837) (lf 16040648871))) (node (node (node (lf 385055) (lf 130307900350637) (lf 385055) (lf 385055)) (node (lf 26940786647049) (lf 3408215) (lf 26940786647049) (lf 26940786647049)) (node (lf 139101174472891) (lf 13422477384) (lf 139101174472891) (lf 139101174472891)) (lf 121510330671253)) (node (node (lf 1237015) (lf 991319) (lf 1237015) (lf 1237015)) (node (lf 15906218155) (lf 1105925) (lf 15906218155) (lf 15906218155)) (lf 12953575601) (lf 122610245001371)) (node (node (lf 981871590655615122) (lf 3260675) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1482805) (lf 15301640199) (lf 1482805) (lf 1482805)) (lf 99135754527527676485877768) (lf 140202699612319)) (node (node (lf 123705863938201) (lf 3457321) (lf 123705863938201) (lf 123705863938201)) (node (lf 106115288719529) (lf 102265856147496) (lf 106115288719529) (lf 106115288719529)) (lf 15906611405) (lf 66527500509225)))) (node (node (node (node (lf 873787397950718084) (lf 9150666052578913616040) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 29139809902627) (lf 3408183) (lf 29139809902627) (lf 29139809902627)) (node (lf 9150449853405299277976) (lf 123157382692916) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 16040845519)) (node (node (lf 1450129) (lf 69826438324271) (lf 1450129) (lf 1450129)) (node (lf 8560118005452542083208) (lf 3457381) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 35738356244535) (lf 15301640278) (lf 35738356244535) (lf 35738356244535)) (lf 66526426882121)) (node (node (lf 84628054144109948558278664) (lf 1711436585126035516) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 11879702699) (lf 14228168788) (lf 11879702699) (lf 11879702699)) (lf 55530505150531) (lf 53332555767837)) (node (node (lf 14832378013) (lf 3244303) (lf 14832378013) (lf 14832378013)) (node (lf 846776247694688404) (lf 12482723857) (lf 846776247694688404) (lf 846776247694688404)) (lf 8560262138234951729288) (lf 15101321377))) (node (node (node (lf 1368199) (lf 1071986469458493610) (lf 1368199) (lf 1368199)) (node (lf 125906229469349) (lf 3547567) (lf 125906229469349) (lf 125906229469349)) (node (lf 105015911211163) (lf 131953610063926) (lf 105015911211163) (lf 105015911211163)) (lf 132505178579145)) (node (node (lf 1220629) (lf 17114718415) (lf 1220629) (lf 1220629)) (node (lf 129204361732267) (lf 3457393) (lf 129204361732267) (lf 129204361732267)) (node (lf 106115691372719) (lf 136354475212896) (lf 106115691372719) (lf 106115691372719)) (lf 136903762026697)) (node (node (lf 101715094446217) (lf 17114833121) (lf 101715094446217) (lf 101715094446217)) (node (lf 62125695672361) (lf 16912523388) (lf 62125695672361) (lf 62125695672361)) (lf 125907840344261) (lf 139103322218709)) (node (node (lf 10805829787) (lf 3490073) (lf 10805829787) (lf 10805829787)) (node (lf 855785096552431766) (lf 15704342545) (lf 855785096552431766) (lf 855785096552431766)) (lf 129207314784459) (lf 130307766132933))) (node (node (node (lf 1417361) (lf 68727060930637) (lf 1417361) (lf 1417361)) (node (lf 11342766243) (lf 3440973) (lf 11342766243) (lf 11342766243)) (node (lf 68723570860061) (lf 109964048269376) (lf 68723570860061) (lf 68723570860061)) (lf 1531274456747122708)) (node (node (lf 99516339626131) (lf 16175194349) (lf 99516339626131) (lf 99516339626131)) (node (lf 4094009387) (lf 3416479) (lf 4094009387) (lf 4094009387)) (node (lf 1581121) (lf 139654620758136) (lf 1581121) (lf 1581121)) (lf 1558297154291458074)) (node (node (lf 10404224882845128286226) (lf 16711950529) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 8855301943827497287824) (lf 12885426183) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 13893165251) (lf 53332690001951)) (node (node (lf 53328528777241) (lf 3424547) (lf 53328528777241) (lf 53328528777241)) (node (lf 31339638497305) (lf 116558433779736) (lf 31339638497305) (lf 31339638497305)) (lf 7315497029) (lf 130857454583974))) (node (node (node (lf 1433745) (lf 132507057823949) (lf 1433745) (lf 1433745)) (node (lf 89464347826474012186542088) (lf 3359067) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 139100906021037) (lf 128656283091016) (lf 139100906021037) (lf 139100906021037)) (lf 972894631594852500)) (node (node (lf 84022336846697872777953286) (lf 712759) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12684992677) (lf 1187973) (lf 12684992677) (lf 12684992677)) (lf 12953559201) (lf 999920078253867162)) (node (node (lf 1946378261) (lf 3449251) (lf 1946378261) (lf 1946378261)) (node (lf 1387141674337476628) (lf 16107044871) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 128106595147973) (lf 1144037465621381278)) (node (node (lf 8265006124671624773776) (lf 3195179) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 136901614297257) (lf 11274993704) (lf 136901614297257) (lf 136901614297257)) (lf 6376005711) (lf 15638241449))))) (node (node (node (node (node (lf 548899) (lf 16712016041) (lf 548899) (lf 548899)) (node (lf 2885984291) (lf 3457325) (lf 2885984291) (lf 2885984291)) (node (lf 101716973658265) (lf 131952670539816) (lf 101716973658265) (lf 101716973658265)) (lf 7449862223)) (node (node (lf 1433759) (lf 9298240007368016167084) (lf 1433759) (lf 1433759)) (node (lf 128104447402149) (lf 3318163) (lf 128104447402149) (lf 128104447402149)) (node (lf 139101174472877) (lf 14227783764) (lf 139101174472877) (lf 139101174472877)) (lf 6376054807)) (node (node (lf 100615985488019) (lf 16712016057) (lf 100615985488019) (lf 100615985488019)) (node (lf 3288719403) (lf 12080021509) (lf 3288719403) (lf 3288719403)) (lf 13356277955) (lf 53332555817045)) (node (node (lf 6241394717) (lf 3178761) (lf 6241394717) (lf 6241394717)) (node (lf 101716973740197) (lf 16912539772) (lf 101716973740197) (lf 101716973740197)) (lf 119310502125705) (lf 53332690018337))) (node (node (node (lf 565253) (lf 1630363545496281162) (lf 565253) (lf 565253)) (node (lf 55528357437477) (lf 3522875) (lf 55528357437477) (lf 55528357437477)) (node (lf 11584834534455803985946) (lf 138550545711156) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 53331750395977)) (node (node (lf 1234000593027235859) (lf 132507192090799) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 32438613270563) (lf 3441003) (lf 32438613270563) (lf 32438613270563)) (node (lf 35738356211743) (lf 17046683734) (lf 35738356211743) (lf 35738356211743)) (lf 53332287332377)) (node (node (lf 88520954929301) (lf 2089087) (lf 88520954929301) (lf 88520954929301)) (node (lf 12819226795) (lf 15033171973) (lf 12819226795) (lf 12819226795)) (lf 55531042086981) (lf 105180088500219139439820828)) (node (node (lf 1302559) (lf 3522835) (lf 1302559) (lf 1302559)) (node (lf 101717107957927) (lf 13422960712) (lf 101717107957927) (lf 101717107957927)) (lf 58829979623499) (lf 15101272225))) (node (node (node (lf 79791760533807327459983364) (lf 68727060930667) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8412526040113556504708) (lf 3211591) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 846779546229620890) (lf 109963645616186) (lf 846779546229620890) (lf 846779546229620890)) (lf 8855446076609772716176)) (node (node (lf 46731190509587) (lf 62129856716849) (lf 46731190509587) (lf 46731190509587)) (node (lf 129204361715875) (lf 3375481) (lf 129204361715875) (lf 129204361715875)) (node (lf 105015911309487) (lf 136354743648356) (lf 105015911309487) (lf 105015911309487)) (lf 136904298930329)) (node (node (lf 7969822190145161576596) (lf 17114734817) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 97318524526761) (lf 1187975) (lf 97318524526761) (lf 97318524526761)) (lf 8412670170696942895236) (lf 8265136760400524181660)) (node (node (lf 12819095707) (lf 3277083) (lf 12819095707) (lf 12819095707)) (node (lf 31339772813337) (lf 16644186232) (lf 31339772813337) (lf 31339772813337)) (lf 981897982156300482) (lf 129757943210148))) (node (node (node (lf 1417373) (lf 110016824868412175078228012) (lf 1417373) (lf 1417373)) (node (lf 11745419427) (lf 3375445) (lf 11745419427) (lf 11745419427)) (node (lf 68723839311901) (lf 125357211287616) (lf 68723839311901) (lf 68723839311901)) (lf 119311307530389)) (node (node (lf 117110136316053) (lf 16175177961) (lf 117110136316053) (lf 117110136316053)) (node (lf 4094009381) (lf 3359103) (lf 4094009381) (lf 4094009381)) (lf 11806208975238779568176) (lf 122610379350219)) (node (node (lf 120407060603027) (lf 1144050660901912768) (lf 120407060603027) (lf 120407060603027)) (node (lf 12148170899) (lf 14228185172) (lf 12148170899) (lf 12148170899)) (lf 57729259987013) (lf 52232909938719)) (node (node (lf 88521357631641) (lf 3162407) (lf 88521357631641) (lf 88521357631641)) (node (lf 66524816023577) (lf 128653061865496) (lf 66524816023577) (lf 66524816023577)) (lf 14832738507) (lf 62129454227497)))) (node (node (node (node (lf 1597573) (lf 136904835899593) (lf 1597573) (lf 1597573)) (node (lf 12013838499) (lf 3211569) (lf 12013838499) (lf 12013838499)) (node (lf 136902151184553) (lf 100067638165556) (lf 136902151184553) (lf 136902151184553)) (lf 14966989007)) (node (node (lf 1187857) (lf 9298240007367613317292) (lf 1187857) (lf 1187857)) (node (lf 101716168335497) (lf 3473761) (lf 101716168335497) (lf 101716168335497)) (node (lf 7084401006900703232156) (lf 128657088397396) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 53332287348821)) (node (node (lf 819742003734659206) (lf 2072701) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 3154468903) (lf 12482723845) (lf 3154468903) (lf 3154468903)) (lf 14161600707) (lf 51133398294605)) (node (node (lf 85837127663781805736280084) (lf 3195149) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 103916265447589) (lf 10201735192) (lf 103916265447589) (lf 103916265447589)) (lf 114912455598217) (lf 106389051217826615441096736))) (node (node (node (lf 1613957) (lf 1630362445917274154) (lf 1613957) (lf 1613957)) (node (lf 99517145063587) (lf 3350935) (lf 99517145063587) (lf 99517145063587)) (node (lf 105016045559987) (lf 109963377180726) (lf 105016045559987) (lf 105016045559987)) (lf 101553310987325458780586000)) (node (node (lf 14161191059) (lf 140203907735759) (lf 14161191059) (lf 14161191059)) (node (lf 58827026554915) (lf 3342701) (lf 58827026554915) (lf 58827026554915)) (node (lf 69823216705591) (lf 131956025983066) (lf 69823216705591) (lf 69823216705591)) (lf 66526963769417)) (node (node (lf 88520954929289) (lf 17114718431) (lf 88520954929289) (lf 88520954929289)) (node (lf 16040583343) (lf 15704342533) (lf 16040583343) (lf 16040583343)) (lf 112713432342723) (lf 123709890977949)) (node (node (lf 6375612447) (lf 3162391) (lf 6375612447) (lf 6375612447)) (node (lf 105015642841255) (lf 1187926) (lf 105015642841255) (lf 105015642841255)) (lf 12175256455500821782594) (lf 57731139018789))) (node (node (node (lf 7379382255801213173892) (lf 59930565189709) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 30239321546787) (lf 3424585) (lf 30239321546787) (lf 30239321546787)) (node (lf 35738222026797) (lf 123157785346106) (lf 35738222026797) (lf 35738222026797)) (lf 14698569923)) (node (node (lf 46732801155093) (lf 62129454063665) (lf 46732801155093) (lf 46732801155093)) (node (lf 1053937981860438178) (lf 3473785) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 140200551866527) (lf 136355146301546) (lf 140200551866527) (lf 140200551866527)) (lf 1117015867454554264)) (node (node (lf 1269787) (lf 16980582625) (lf 1269787) (lf 1269787)) (node (lf 132503030849705) (lf 11275395112) (lf 132503030849705) (lf 132503030849705)) (lf 47833655337027) (lf 1826911)) (node (node (lf 14966841503) (lf 3359007) (lf 14966841503) (lf 14966841503)) (node (lf 66524816023607) (lf 17046839422) (lf 66524816023607) (lf 66524816023607)) (lf 1679437) (lf 16040927431))) (node (node (node (lf 253969) (lf 132507057873069) (lf 253969) (lf 253969)) (node (lf 1384489) (lf 3490133) (lf 1384489) (lf 1384489)) (node (lf 106115557187765) (lf 138551351017536) (lf 106115557187765) (lf 106115557187765)) (lf 121510599237829)) (node (node (lf 7822230218758660702340) (lf 1728691) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11879686315) (lf 3473791) (lf 11879686315) (lf 11879686315)) (lf 11806208974138999439392) (lf 121510733373595)) (node (node (lf 120409073901723) (lf 3195139) (lf 120409073901723) (lf 120409073901723)) (node (lf 12550824099) (lf 14630838362) (lf 12550824099) (lf 12550824099)) (lf 99135754527527676485877828) (lf 140202833862863)) (node (node (lf 123705863954585) (lf 3375401) (lf 123705863954585) (lf 123705863954585)) (node (lf 101717107974313) (lf 139648178307096) (lf 101717107974313) (lf 101717107974313)) (lf 15906513101) (lf 66528037642313)))) (node (node (node (node (lf 1335443) (lf 136905372803241) (lf 1335443) (lf 1335443)) (node (lf 801734203301724323) (lf 3473717) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 9150449853405433594024) (lf 116560312827956) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 16040714443)) (node (node (lf 663569) (lf 62129856929839) (lf 663569) (lf 663569)) (node (lf 6789194545579406164104) (lf 3375461) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 9298010295745849426076) (lf 139652204838996) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 53332287348809)) (node (node (lf 18143619751945) (lf 208915598639164) (lf 18143619751945) (lf 18143619751945)) (node (lf 7449468967) (lf 13422362629) (lf 7449468967) (lf 7449468967)) (lf 46734143692867) (lf 68725718605853)) (node (node (lf 14832345243) (lf 3326221) (lf 14832345243) (lf 14832345243)) (node (lf 846777897163571364) (lf 12080783412) (lf 846777897163571364) (lf 846777897163571364)) (lf 8560262142083443769540) (lf 12986944727638820388896))) (node (node (node (lf 581639) (lf 130857723322570) (lf 581639) (lf 581639)) (node (lf 125906229436579) (lf 3473729) (lf 125906229436579) (lf 125906229436579)) (node (lf 103916399583387) (lf 123157516910646) (lf 103916399583387) (lf 103916399583387)) (lf 123709085573321)) (node (node (lf 12013756563) (lf 16040943791) (lf 12013756563) (lf 12013756563)) (node (lf 10994736874783114616866) (lf 3375473) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 106115691405487) (lf 125359358771296) (lf 106115691405487) (lf 106115691405487)) (lf 123709622493385)) (node (node (lf 88520954912905) (lf 140203706269886) (lf 88520954912905) (lf 88520954912905)) (node (lf 62125695688745) (lf 16643981317) (lf 62125695688745) (lf 62125695688745)) (lf 125907840311491) (lf 139103053766861)) (node (node (lf 6375596055) (lf 3408153) (lf 6375596055) (lf 6375596055)) (node (lf 855785096552530086) (lf 15033573472) (lf 855785096552530086) (lf 855785096552530086)) (lf 129206509478091) (lf 1603338648727093284))) (node (node (node (lf 630801) (lf 68727060930661) (lf 630801) (lf 630801)) (node (lf 10846928735012479320070) (lf 3162443) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 33539064504349) (lf 136351925076026) (lf 33539064504349) (lf 33539064504349)) (lf 51133264076869)) (node (node (lf 83418980840616371454885892) (lf 13577312605488510795824) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1417261) (lf 3219847) (lf 1417261) (lf 1417261)) (node (lf 9371810785588751483038) (lf 138554572243056) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 52233044189211)) (node (node (lf 32437673615379) (lf 16980385985) (lf 32437673615379) (lf 32437673615379)) (node (lf 7084346957107568115856) (lf 12214919222) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 113812943986883) (lf 53332690034719)) (node (node (lf 53328528793625) (lf 3211553) (lf 53328528793625) (lf 53328528793625)) (node (lf 35737953542185) (lf 102264782405656) (lf 35737953542185) (lf 35737953542185)) (lf 6241787981) (lf 15973810374))) (node (node (node (lf 647199) (lf 139104127639757) (lf 647199) (lf 647199)) (node (lf 89462576903014139050622984) (lf 3424599) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 103916399665325) (lf 119860189937736) (lf 103916399665325) (lf 103916399665325)) (lf 990910679573217476)) (node (node (lf 47830836387863) (lf 991287) (lf 47830836387863) (lf 47830836387863)) (node (lf 11879686309) (lf 1106053) (lf 11879686309) (lf 11879686309)) (lf 12953575585) (lf 120410684874907)) (node (node (lf 981886983818403986) (lf 3326211) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 31339638464533) (lf 15301927012) (lf 31339638464533) (lf 31339638464533)) (lf 99135754527527676485861384) (lf 1144037465621479630)) (node (node (lf 123708011454617) (lf 3506473) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115288719513) (lf 105564391079976) (lf 106115288719513) (lf 106115288719513)) (lf 8707854109071898132676) (lf 16175145189)))) (node (node (node (node (lf 1089541) (lf 1925227) (lf 1089541) (lf 1089541)) (node (lf 55528088969251) (lf 3227961) (lf 55528088969251) (lf 55528088969251)) (node (lf 1531963) (lf 125356405981236) (lf 1531963) (lf 1531963)) (lf 8781650092566125297862)) (node (node (lf 1712273) (lf 13503584176538449985582) (lf 1712273) (lf 1712273)) (node (lf 8560118009301034123400) (lf 3506533) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 35738356244527) (lf 15704342614) (lf 35738356244527) (lf 35738356244527)) (lf 48934106505241)) (node (node (lf 84628054252200188107210772) (lf 16980484317) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 11879702695) (lf 704517) (lf 11879702695) (lf 11879702695)) (lf 55531042021443) (lf 68725987057741)) (node (node (lf 12684861589) (lf 3260687) (lf 12684861589) (lf 12684861589)) (node (lf 846777897163456660) (lf 12483436602) (lf 846777897163456660) (lf 846777897163456660)) (lf 8560262142083443769480) (lf 15101305049))) (node (node (node (lf 1630343) (lf 129758144315562) (lf 1630343) (lf 1630343)) (node (lf 125906229502117) (lf 3178821) (lf 125906229502117) (lf 125906229502117)) (node (lf 102816351084699) (lf 136351656640566) (lf 102816351084699) (lf 102816351084699)) (lf 132506252353737)) (node (node (lf 15944596496403) (lf 17114718383) (lf 15944596496403) (lf 15944596496403)) (node (lf 102815948431523) (lf 3482023) (lf 102815948431523) (lf 102815948431523)) (node (lf 106115691372703) (lf 138553498501216) (lf 106115691372703) (lf 106115691372703)) (lf 119311307448473)) (node (node (lf 119307280490633) (lf 17114833089) (lf 119307280490633) (lf 119307280490633)) (node (lf 62126769446957) (lf 17046683653) (lf 62126769446957) (lf 62126769446957)) (lf 125908377215173) (lf 123709890928797)) (node (node (lf 10805829783) (lf 3522841) (lf 10805829783) (lf 10805829783)) (node (lf 855784546461073558) (lf 15704662122) (lf 855784546461073558) (lf 855784546461073558)) (lf 120410416439491) (lf 130307766132901))) (node (node (node (lf 1679505) (lf 68727060930605) (lf 1679505) (lf 1679505)) (node (lf 100617059377319) (lf 3440975) (lf 100617059377319) (lf 100617059377319)) (node (lf 35738221977645) (lf 116561118134336) (lf 35738221977645) (lf 35738221977645)) (lf 1531272257522401300)) (node (node (lf 117108525670547) (lf 132507192107217) (lf 117108525670547) (lf 117108525670547)) (node (lf 7315234859) (lf 3441021) (lf 7315234859) (lf 7315234859)) (node (lf 35738356162593) (lf 139654889193596) (lf 35738356162593) (lf 35738356162593)) (lf 12765570287955624935450)) (node (node (lf 10404368998033204142098) (lf 1144052860462170336) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 8855301943827363070096) (lf 12886007872) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 927851487757353094) (lf 69825498701903)) (node (node (lf 53330676293661) (lf 3457315) (lf 53330676293661) (lf 53330676293661)) (node (lf 66524279119913) (lf 10201251864) (lf 66524279119913) (lf 66524279119913)) (lf 7315628109) (lf 15973531814))) (node (node (node (lf 1695889) (lf 132507057823917) (lf 1695889) (lf 1695889)) (node (lf 89464347826477860678582280) (lf 3391835) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 139100906021021) (lf 131954818023496) (lf 139100906021021) (lf 139100906021021)) (lf 990909030104334484)) (node (node (lf 84023517438318590189256710) (lf 2039929) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 15906218149) (lf 10200743941) (lf 15906218149) (lf 15906218149)) (lf 7121298999747529801888) (lf 999920078253801626)) (node (node (lf 4093878299) (lf 3482023) (lf 4093878299) (lf 4093878299)) (node (lf 1387139475112755220) (lf 16107233392) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 110514274869385) (lf 1144036915530023070)) (node (node (lf 8265006124671624741008) (lf 3260715) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 136901614297241) (lf 119858042454056) (lf 136901614297241) (lf 136901614297241)) (lf 7449747535) (lf 16712081641))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15638012073) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1306066984232058915) (lf 3522861) (lf 1306066984232058915) (lf 1306066984232058915)) (node (lf 136901614280873) (lf 136350717116456) (lf 136901614280873) (lf 136901614280873)) (lf 100949364644900102929465414)) (node (node (lf 1695903) (lf 8855504637150434525356) (lf 1695903) (lf 1695903)) (node (lf 101716705222823) (lf 3375457) (lf 101716705222823) (lf 101716705222823)) (node (lf 139101174472861) (lf 119860995244116) (lf 139101174472861) (lf 139101174472861)) (lf 5839052823)) (node (node (lf 711652314142883974) (lf 16711884985) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 3288719399) (lf 12080685108) (lf 3288719399) (lf 3288719399)) (lf 13624713411) (lf 53332555817037)) (node (node (lf 4093878293) (lf 3211529) (lf 4093878293) (lf 4093878293)) (node (lf 101716973740181) (lf 17046683655) (lf 101716973740181) (lf 101716973740181)) (lf 128106595147913) (lf 53332689952801))) (node (node (node (lf 1122437) (lf 1630363545496281130) (lf 1122437) (lf 1122437)) (node (lf 55528894308389) (lf 3277117) (lf 55528894308389) (lf 55528894308389)) (node (lf 1414164371881812010) (lf 139650057355316) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 62127843418185)) (node (node (lf 10134659219) (lf 17114734831) (lf 10134659219) (lf 10134659219)) (node (lf 58826892337187) (lf 3457387) (lf 58826892337187) (lf 58826892337187)) (node (lf 69823350956087) (lf 123159932829786) (lf 69823350956087) (lf 69823350956087)) (lf 66526426865737)) (node (node (lf 84122774184073) (lf 8523735135) (lf 84122774184073) (lf 84122774184073)) (node (lf 16040452267) (lf 15033475168) (lf 16040452267) (lf 16040452267)) (lf 97926090784102505085681668) (lf 123709890978005)) (node (node (lf 2214846491) (lf 3178773) (lf 2214846491) (lf 2214846491)) (node (lf 105015777091751) (lf 14227767313) (lf 105015777091751) (lf 105015777091751)) (lf 50033081278531) (lf 15101206689))) (node (node (node (lf 79791760605864921497911300) (lf 62129722712141) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8412526040113757855876) (lf 3227975) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 855786745484361882) (lf 116560715481146) (lf 855786745484361882) (lf 855786745484361882)) (lf 14698586323)) (node (node (lf 46732801122323) (lf 62129722695761) (lf 46732801122323) (lf 46732801122323)) (node (lf 129205167055019) (lf 3408249) (lf 129205167055019) (lf 129205167055019)) (node (lf 105015911309471) (lf 138553766936676) (lf 105015911309471) (lf 105015911309471)) (lf 136903761928345)) (node (node (lf 7969822186296669536392) (lf 17114734785) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 106114751783085) (lf 10200743943) (lf 106114751783085) (lf 106114751783085)) (lf 8412670172895966150788) (lf 9298167940976811344028)) (node (node (lf 14966579355) (lf 3440925) (lf 14966579355) (lf 14966579355)) (node (lf 66524279136309) (lf 16912449553) (lf 66524279136309) (lf 66524279136309)) (lf 1053955576194228418) (lf 127558718357668))) (node (node (node (lf 1679517) (lf 132507057873125) (lf 1679517) (lf 1679517)) (node (lf 12282290339) (lf 3391829) (lf 12282290339) (lf 12282290339)) (node (lf 68723570810925) (lf 128655746220096) (lf 68723570810925) (lf 68723570810925)) (lf 121510330785989)) (node (node (lf 117110136348821) (lf 16175177937) (lf 117110136348821) (lf 117110136348821)) (node (lf 7315234853) (lf 3383707) (lf 7315234853) (lf 7315234853)) (lf 11806208975238779568160) (lf 122610379350171)) (node (node (lf 120409073885339) (lf 1135043461647171776) (lf 120409073885339) (lf 120409073885339)) (node (lf 12550856883) (lf 704519) (lf 12550856883) (lf 12550856883)) (lf 48933703852101) (lf 123710025195727)) (node (node (lf 106113677910173) (lf 3211559) (lf 106113677910173) (lf 106113677910173)) (node (lf 66524279021593) (lf 131951596797976) (lf 66524279021593) (lf 66524279021593)) (lf 15906480331) (lf 66527500738633)))) (node (node (node (node (lf 1204359) (lf 136904835899561) (lf 1204359) (lf 1204359)) (node (lf 11476983971) (lf 3375413) (lf 11476983971) (lf 11476983971)) (node (lf 136902151184537) (lf 102266661453876) (lf 136902151184537) (lf 136902151184537)) (lf 16040730831)) (node (node (lf 139273) (lf 1957999) (lf 139273) (lf 139273)) (node (lf 128104447402121) (lf 3490145) (lf 128104447402121) (lf 128104447402121)) (node (lf 9298023808194401697964) (lf 131955623329876) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 48934106603593)) (node (node (lf 1253401) (lf 68726792364093) (lf 1253401) (lf 1253401)) (node (lf 4228243499) (lf 12483338298) (lf 4228243499) (lf 4228243499)) (lf 14161633475) (lf 68725718605909)) (node (node (lf 10805813403) (lf 3244301) (lf 10805813403) (lf 10805813403)) (node (lf 103916265447573) (lf 11274616849) (lf 103916265447573) (lf 103916265447573)) (lf 128107668906181) (lf 12986944728738600517664))) (node (node (node (lf 73735) (lf 131407546245323) (lf 73735) (lf 73735)) (node (lf 125905424130211) (lf 3375425) (lf 125905424130211) (lf 125905424130211)) (node (lf 105016045559963) (lf 116560447045686) (lf 105016045559963) (lf 105016045559963)) (lf 101553901283135817486237712)) (node (node (lf 10403111059) (lf 140203907735727) (lf 10403111059) (lf 10403111059)) (node (lf 58827831894059) (lf 3211631) (lf 58827831894059) (lf 58827831894059)) (node (lf 69823216705583) (lf 136354072559706) (lf 69823216705583) (lf 69823216705583)) (lf 53332287234073)) (node (node (lf 101715631349911) (lf 17114718399) (lf 101715631349911) (lf 101715631349911)) (node (lf 8781505959783715651750) (lf 15704563818) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 117111478853827) (lf 121510733455565)) (node (node (lf 2080595991) (lf 3211543) (lf 2080595991) (lf 2080595991)) (node (lf 105015642841239) (lf 14630469649) (lf 105015642841239) (lf 105015642841239)) (lf 12175328513094859710530) (lf 59930162274341))) (node (node (node (lf 7379454313395251101828) (lf 59930565189677) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 88858040197222780681601030) (lf 3457353) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 35738222026781) (lf 125356808634426) (lf 35738222026781) (lf 35738222026781)) (lf 14698569875)) (node (node (lf 46732801187861) (lf 13577312605488510992464) (lf 46732801187861) (lf 46732801187861)) (node (lf 1053944579064430763) (lf 3506553) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 140200551833775) (lf 138554169589866) (lf 140200551833775) (lf 140200551833775)) (lf 1117015867454455960)) (node (node (lf 50029859676187) (lf 16980582593) (lf 50029859676187) (lf 50029859676187)) (node (lf 106114751766697) (lf 12080021511) (lf 106114751766697) (lf 106114751766697)) (lf 47834058006599) (lf 53332690034775)) (node (node (lf 8191210140627843104918) (lf 3408159) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 31339772715033) (lf 92369177608216) (lf 31339772715033) (lf 31339772715033)) (lf 5436448843) (lf 16040927399))) (node (node (node (lf 385041) (lf 139104127639781) (lf 385041) (lf 385041)) (node (lf 57728185999399) (lf 3539285) (lf 57728185999399) (lf 57728185999399)) (node (lf 106115557187757) (lf 139650862661696) (lf 106115557187757) (lf 106115557187757)) (lf 121510599237781)) (node (node (lf 7822230220957683957892) (lf 1720498) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11611234469) (lf 3506559) (lf 11611234469) (lf 11611234469)) (lf 12953575613) (lf 122610245066955)) (node (node (lf 120409073868947) (lf 3219847) (lf 120409073868947) (lf 120409073868947)) (node (lf 12550824083) (lf 15033171975) (lf 12550824083) (lf 12550824083)) (lf 99135164195684672269221896) (lf 140202833862815)) (node (node (lf 123708011454623) (lf 3408169) (lf 123708011454623) (lf 123708011454623)) (node (lf 101717107974297) (lf 98967321215016) (lf 101717107974297) (lf 101717107974297)) (lf 14832738501) (lf 66528037642281)))) (node (node (node (node (lf 1597587) (lf 132506789159081) (lf 1597587) (lf 1597587)) (node (lf 1351717) (lf 3506485) (lf 1351717) (lf 1351717)) (node (lf 9150449853405433594008) (lf 12080300084) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 14966972615)) (node (node (lf 1187977) (lf 69826572574767) (lf 1187977) (lf 1187977)) (node (lf 8560118009301034123428) (lf 3391845) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 9298023808193998979228) (lf 14630469718) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 66526963769431)) (node (node (lf 48930482233365) (lf 1711436585126035516) (lf 48930482233365) (lf 48930482233365)) (node (lf 7449600047) (lf 13422862408) (lf 7449600047) (lf 7449600047)) (lf 55530236715075) (lf 53332555767885)) (node (node (lf 10805813397) (lf 3162383) (lf 10805813397) (lf 10805813397)) (node (lf 846777897163571348) (lf 12214255633) (lf 846777897163571348) (lf 846777897163571348)) (lf 7969930299079227113608) (lf 15101321437))) (node (node (node (lf 1122439) (lf 130857723322538) (lf 1122439) (lf 1122439)) (node (lf 99517413531813) (lf 3506497) (lf 99517413531813) (lf 99517413531813)) (node (lf 105015911276715) (lf 125356540198966) (lf 105015911276715) (lf 105015911276715)) (lf 132505178595529)) (node (node (lf 14161240211) (lf 140203773485263) (lf 14161240211) (lf 14161240211)) (node (lf 96218878664867) (lf 3408241) (lf 96218878664867) (lf 96218878664867)) (node (lf 106115691405471) (lf 128657893703776) (lf 106115691405471) (lf 106115691405471)) (lf 136904298930389)) (node (node (lf 101715631349909) (lf 17114833145) (lf 101715631349909) (lf 101715631349909)) (node (lf 62126769446959) (lf 16644087928) (lf 62126769446959) (lf 62126769446959)) (lf 125908377182403) (lf 139103053766813)) (node (node (lf 6375858207) (lf 3424537) (lf 6375858207) (lf 6375858207)) (node (lf 855785096552530070) (lf 15301640209) (lf 855785096552530070) (lf 855785096552530070)) (lf 120410282221763) (lf 1603340847750348836))) (node (node (node (lf 9887797121271134814212) (lf 62129722662989) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 96218610196643) (lf 3195211) (lf 96218610196643) (lf 96218610196643)) (node (lf 68723570860085) (lf 138550948364346) (lf 68723570860085) (lf 68723570860085)) (lf 51132995510293)) (node (node (lf 99516071190675) (lf 13577312605488242360368) (lf 99516071190675) (lf 99516071190675)) (node (lf 3288703019) (lf 3375485) (lf 3288703019) (lf 3288703019)) (node (lf 9371810785588483047582) (lf 139654083887216) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 52232909840411)) (node (node (lf 50031738740763) (lf 16712081633) (lf 50031738740763) (lf 50031738740763)) (node (lf 8855234388183685070992) (lf 12482723847) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 13490512067) (lf 53332690001999)) (node (node (lf 53330676293663) (lf 3244321) (lf 53330676293663) (lf 53330676293663)) (node (lf 35737953542169) (lf 105563317338136) (lf 35737953542169) (lf 35737953542169)) (lf 7315529805) (lf 15973810342))) (node (node (node (lf 9961593105864873607174) (lf 139104127639725) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 89464347826477860678582308) (lf 3473751) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 103916399665309) (lf 123158724870216) (lf 103916399665309) (lf 103916399665309)) (lf 8117540287063797563540)) (node (node (lf 47832447000599) (lf 1040471) (lf 47832447000599) (lf 47832447000599)) (node (lf 12685025453) (lf 1187845) (lf 12685025453) (lf 12685025453)) (lf 12953559225) (lf 999920078253867210)) (node (node (lf 1286173) (lf 3350935) (lf 1286173) (lf 1286173)) (node (lf 33538661720085) (lf 15704342535) (lf 33538661720085) (lf 33538661720085)) (lf 114912455614661) (lf 1008928926708908190)) (node (node (lf 7084274890716363292816) (lf 3522857) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 136902151184567) (lf 109962437656616) (lf 136902151184567) (lf 136902151184567)) (lf 1695823) (lf 16712016101)))) (node (node (node (node (lf 73733) (lf 61030211084363) (lf 73733) (lf 73733)) (node (lf 29140078338083) (lf 3359035) (lf 29140078338083) (lf 29140078338083)) (node (lf 34638710399019) (lf 128654940913716) (lf 34638710399019) (lf 34638710399019)) (lf 1712209)) (node (node (lf 1204243) (lf 16175194347) (lf 1204243) (lf 1204243)) (node (lf 8560118009301034107016) (lf 3539301) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 35738356244511) (lf 16107044950) (lf 35738356244511) (lf 35738356244511)) (lf 66526426882073)) (node (node (lf 84628054252196339615170568) (lf 16980484285) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12819243183) (lf 1089622) (lf 12819243183) (lf 12819243183)) (lf 46734412161093) (lf 68725987057693)) (node (node (lf 14832345237) (lf 3293455) (lf 14832345237) (lf 14832345237)) (node (lf 1499191) (lf 12885426193) (lf 1499191) (lf 1499191)) (lf 8560262142083443753096) (lf 15101305041))) (node (node (node (lf 1122313) (lf 130857655943338) (lf 1122313) (lf 1122313)) (node (lf 6641602578041397330052) (lf 3195205) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 855787295844221098) (lf 138550679928886) (lf 855787295844221098) (lf 855787295844221098)) (lf 8265082710607389065360)) (node (node (lf 29138736029715) (lf 9372026984762365821102) (lf 29138736029715) (lf 29138736029715)) (node (lf 129204227498147) (lf 3506545) (lf 129204227498147) (lf 129204227498147)) (node (lf 140200686117047) (lf 139653010145376) (lf 140200686117047) (lf 140200686117047)) (lf 136903762026649)) (node (node (lf 119309428007061) (lf 17114800369) (lf 119309428007061) (lf 119309428007061)) (node (lf 62126769446953) (lf 17046741118) (lf 62126769446953) (lf 62126769446953)) (lf 125908377247941) (lf 139103053717709)) (node (node (lf 12819112095) (lf 3162395) (lf 12819112095) (lf 12819112095)) (node (lf 1515577) (lf 16107044881) (lf 1515577) (lf 1515577)) (lf 129206509461699) (lf 128108474179749))) (node (node (node (lf 1286277) (lf 68726792429645) (lf 1286277) (lf 1286277)) (node (lf 11745435815) (lf 3178833) (lf 11745435815) (lf 11745435815)) (node (lf 35738221977629) (lf 12885606464) (lf 35738221977629) (lf 35738221977629)) (lf 1531274456545656852)) (node (node (lf 117110136283283) (lf 16175194345) (lf 117110136283283) (lf 117110136283283)) (node (lf 3288703013) (lf 3473789) (lf 3288703013) (lf 3288703013)) (lf 35738222010417) (lf 1558296054712582170)) (node (node (lf 102815008792731) (lf 1144052860462170304) (lf 102815008792731) (lf 102815008792731)) (node (lf 12282405043) (lf 13422362631) (lf 12282405043) (lf 12282405043)) (lf 1646665) (lf 69825498701855)) (node (node (lf 53330676293657) (lf 3506467) (lf 53330676293657) (lf 53330676293657)) (node (lf 66524279119897) (lf 119856968712216) (lf 66524279119897) (lf 66524279119897)) (lf 100344827939109294114947140) (lf 1908841))) (node (node (node (lf 1302663) (lf 139104127590605) (lf 1302663) (lf 1302663)) (node (lf 89464347826477860678565896) (lf 3440987) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 106115557138605) (lf 136352864600136) (lf 106115557138605) (lf 106115557138605)) (lf 990910679573102740)) (node (node (lf 87421443301523) (lf 8120901689) (lf 87421443301523) (lf 87421443301523)) (node (lf 15906349229) (lf 10201636888) (lf 15906349229) (lf 15906349229)) (lf 1597507) (lf 990912328639266970)) (node (node (lf 6241361947) (lf 3514795) (lf 6241361947) (lf 6241361947)) (node (lf 1387141674136010772) (lf 16643981319) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 119311039013063) (lf 1843297)) (node (node (lf 8265006124671490523280) (lf 3309867) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 106115288703145) (lf 123156577386536) (lf 106115288703145) (lf 106115288703145)) (lf 6375989323) (lf 16175145161))))))
set_option maxRecDepth 524288 in
private def p2477813 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x25b656a896c9cf3077c2764d179a2e01da73bc913179139d604e809b00ba016c4538939111623aa739c2e505be13b2738c407053d39be064837a9cdb033432e4e6b87b2112c1bc4e6992722f02733c98b00ad399648a8e6395ba25ec509837a9cc323cc5d64e5f853a09845cc4e5d8fae098472dc8f51731396625f8e5784c2389272ac0cd0cb5394e3f38e518a461ec2727c46106f539364798bc49c9723c45e64e499b061ec268ac96b1a29391e5708d850cb5391623089149c8703341bd4e418a4638fe3d88e3d9b02196271dc2a905621b6c36c815302b216ac2d28d109c73089c7198e379aea1eca71ac4a1125538ce066822707b60df252acad314a9124628385e30a8d123e2488065091d0eae10483ab073138c632386fa9c5f0fcc716c2610539121624384849c5717b42f487c29c5322ac713c2650fad38961f983b49c4717bc2a04e2198e6387e3608c989c3b17bc2a34e139c26386c5fb87e518f1386e3f887e31801386664187eb1991384e7098cc29c2f1f7c015802d162e1fac3e38b2a9c2b0f6c02081229c2731f43f58c049a3f1cdc68f4e1189060e5a707c5590fa938363ff87d69c1714c43e34e09869e0a7a703c8db0fa9293e55e8a4e9c0b21043e14e038e9e1e3a700c54b0fb937fe6fd89009bfb229c3eb4dfb9af22b1a6fac2490fad377653687b712fe2a726e5c24904f136b612483b89b43210446a4b119006242a53acacb14e929c65738a70960b0cfc13f4a118c6617d2089c113166a23cc58e49f3804a007c3f68df4934300940108da092ef0d8423683948d0301dc4bb89a082272c7407b8b090d0203cc4f9811314212c0622b842894230efc01180211b5a2c0458283d71622256c4a7894312b236c45928b39167a2cc4586875908ae372c1bf8b1914221aec4bc8b15151237563158792960335846ee83e104c22c026d6c3bf1216201458083e11bb927ce58e80f70d0203cc4f94a1f8e9e1b6a4f9cdad161227cc4838a1f1bba007c0108123136e25ec5198dfb1b520edc58283671baa112c5864dfb8932139c47b8b3d126e132459c8451161927ce4f98a1f83be37724f9cddd003e008409189b912fa27cc4db897b14662c246fd8b051baa118459c8937143d37ee011801f1b5235841af83f10932092448584e70fbe112413d8395050a2c026fccdc50ae9373e6e786609bef299c56d8a889beb18ac2ba4df387e2242a340c681163937c60b784469bdf21ec03549f7930227da4f8cacb13e137b66f289149bd7360c6ad4de98a7a1f0a6f3c4bf1b25379667c8a129b971c646e58d989bc733e45344db1896636c26f0c2610fad377e1b384c9088137765888943143d376e22b8d709bb309846c34dd795ca2a1a6eac0230042007c09183811ba7371c4da4dd18652022a6e7ca690f2a37364bd8a8a9b9729b448a897f15c137265188dc795b628426e2ca4b1b872b6c54b49bb952226ea6d7c9f31b5e13aa6e0c53d0f8d36fe4bd8ac8937f2b4c4df4dbd95922b2c5194dbb903235da6dcc3610881266603b815d1332270656a89c09b6f0d9c1db8db589ee11026d9c479088136c61b383b69b5b36b45924daf92fa28d26d6c941143d36ae29f806a9b530d7c1f883b69b4f114448a4da592fa27ca6d1c88100d5368638c86609b3f0fcc1dd4d9d958e366e56d8ad89b330094010865c9b2f1fdc4854d95897234226c9c35f07d60eda6c8c3f3097e0eea6b3cd6704f5363e44787d69b17191c6c54d8d8b861c026c5c7270df528664c08a18890b12140354d8995b628441be4d8786be0fb41dc4d8592fe29b26c1c65d1b032a6c55e8a6a9aff0df46beca6d1af72a4450b4d7995b6299a6bbc407121535d66938a1495cb2b9c5724d7395922b2c55c4d718e1224526b7c36b06d2006a4f4cac313d1287e47b8b3c9307260c50f4d6d804600841be4d679ace27ca6b5c53d0b3d35a64fa8a5192fe29426b3c97d1acb2b344804a4793362b0c5234d638ff21f626b0c35f07e20ee26afc7ff0fb527f64e28ab113f9357622b83789ab7148c3da4d5983421d242f285f31079355e06f86789aab11fc0354d53860a0aca6a8ca5515a628f26a7c7c70f8a17c443e806a9a9b1f1c3e285f10a8134f630c8d3c9a9722f430c808a9a930b2441f4d479086209a6a2c25b100a1f626a1c89f107d350642588249a7f2b5c550cae7154134f6196808a9a77179c179806a9a730b0c2234d378bce1bfa69ac8ed08661bea699c2b9088534c654b8adb158d34be5f080cd183534b610b87c89a5702ec1be4d2982de1bea693c97d153534964bc8a670cb5348e3e487c3101e08fa687c0070452343a690c64f0c9a006a68fc73500d5347623e8d0c9a370db41b7801a9a3320dc41f82ff0bce01aa68bc999131b015c4b7c96f131934564b480069a27170c41e4d11800e343e02b896915a6262a686c87710ea01aa685c5c10ee21bda684c36108da1102683c8551a0b11844894d038a4631da680c55519ff16f42884cfd800e01dc4b68ad5133133ee4cc807699f325ec56e4cf78a0e20d267ac25b0fb133ce13087d899e308b41cc4cef81ca19ea676c3d9185533ae6158ce987c62fc2673cce719321ab46394ce78d2e1a6c63b4ce5878e0f346084ce199c2338c64286971911338e3518691193133866488ca10d1a32ea66fc029015206440b8807900d5) (ReplayFast.packedGroup 6 0x36a434c8ef9020e2a2406f8979072e2b647774ee99d562e6477b8ee71dd2017402d8059172a125c77e8b9d1bbe1b9c3cb87489dfb3ba45e48ef7174211847558b991cc22f146e68eeb17822eb43a687031b4e2b6456e897912f62a245098efd0f2e2ed277ec099012e3bfc3c5878f0c56077c5d28b8d0d763bf277fc099012e1a2c34c8695171a2e9477ec3fd1216052c40c80bb17220f541bd4efb8132025c20486bf1dc53be604c80970f161e3c31581df174a2e3435d84091dc53bde7738ef59cc23bce4a18bc49de321043e24eef88923ba45e4870312293bb622b89149dd73b9c5d6893f1c993ba66e6807d00f21cc439d87769dcf373403e80790ef61c9c3be4ee595c628641bc4ee381ca052a770c4611dbf1e3c76ec9151db7366c5444ed992160fdc4b14ed786d223ba76ac62b0d5a1e2a766c0bb1d9925fe4bf8a8e9da727c45454ed181be0e6a767c41501ca1062766c5130cf53b2e11387b29d9323e45e64a47948e01da763c6a51d8b077c3c74ec3819a0df2760c6a11d7f18ac3c54ebd844e0de46ba8d5a9d5f24f45d0497f9d4e25fc55f4ea980b62bec106823e9b9b2eb47548e4c959337345644ea980fa01e402e80590f2e1dec49b874a9d1b01041138b049d170cfc13e4e8792761d1273ac07900b2394e05b81729c9724fc759496b867e23422b4c5230cb1137e2b4896b0d8e2e345de8eb3126e2f2442584de8ad33acc49f8eb3177a2f0442189370ad22f22698c09b012e2a6e1fd8e2c952f24fc5e04a39926e2f224c5c64f02e125ae4b58ba492fb10cc0b8496b977a1a2c2a6897d1752262c4b58bc11d662ef442186bf171a24dc26f497d8a461974535897d15363a343db40f18a9a2ef434580bb01e22e3454b8bc91a622ea474e86c7174a148c32e8a6b12fa2a6c51c87b69bbb11244914a9790962a5c5d48d318d7e3a7254bc68b152e2f146988bb50d86394c5d24d318d161c647238910952f1a2c75486c7176a2e9438c85231bba196a078c0bb0a9a1a2c7458ebd01e22f246988bc509be15a62a68bad1d522ed42b4871917521aec5d2898b8fc625ac5e04569975a3aa45da868b12222b6456e897912f62a245348a990f6e196c5d486bb174a1f8c2b48bc10f1624fc3ac8bcc92d71eac74344df977a15347548bb517921eac34587b3152e2a644bc897b136a2a2455b8add1d1e24440c587190e3a2ea435d8ba5175a3abc5a08af7011a18ac75388cf06160b84449889100ae2f344c5894312d62e844cb81df09be01dc08e81b50f2534c66988e4a9cbf026c04b83bf07a6397a698c7ab1cea026c04c87b3152e25e4563890111ea0efc1f28b99174212fc27e40f19d7a153434580f1126e2f1449e893917422f041f287e1120234c43d94dd784ce1f726eac2670fb125460ef8dd481e32f3474587ab00ba016c02c80f112a23aec44389230cde1d124a8c05d00b61e744a840f19d161eac02e805b01e21cac4a8c951110e248a078cbbd179a3a2c08787ab0d1601f403d805d00b6016457d8bb51c962f144a5894f1782221c5d088911246077c381866f01e203ac00a8017015a0d9405482cd0b8e11143808b9d0e9a1e3c6eb8e349d7b2ef4425884317922f0449c8bcd1d77252c4788bc49d73171c3804eb192722f32745ce8b1d39394e72985231b053a2e7588bac9473210c7454981930228e275bc5c70dfd3ac62248eb11d6b24dc759c8f717993ac605d854d177a1eac3458bc910963aa45da8ea517521aec5d28e8f15ba25ec54c87b30fc63abe7438bc09d4b1c64752865a9d531a2c36086b7174a2ea42918d830f6d3a966f189188a9b39845e2854d17423a8e4b48bac9d43246467cccf9153125a647b8943179915367508e61178a25a44bc8ab7149628c44da8217177a3a8c5e088431d523a945c88227067e15345ca8ba50d821b1c5da8bad171a077c47d83e109da2e642248ead87e20d7c1ca4ea59d4a3a12755c8fb17593aa64218803174a1534744c80517211a1e31588ce8a9b089410e833f0d163a9c5da86b70d8a2eb45d48b8d0a4601042b885750a9a1a1c3138e8907c2047a753c62b11b13a8e7308bc50f563a8a752c09b012e0fec14f4ea19cc22f1410b87ab1d422f04751ce8717593a863ef809b012e1f945c8829f07f63a167428bac9ceb1f7c3f08e749d3f23d45cc83bf07c62e4404d809704c20a524b4c9691d3b39845e24e9b8a421ec22a6c5170a9a15c274cc84b12313a5e5da8e958e322442749c71b0cb53a4638185130cf93a3e42589129d030d7c72d4e7786c60d9400d484d909a14943d849699d022e441138b95152e299c10b8969120e2eb43458e7717521aec5d287eb177a1ec4746c84b10862f24745c94b178139de745865d01760e6273ace75178125a67408b91044e2e5410e822514ce085c3458b4115ee023402c8afb175a39dc5d286bb0d821b1c5d48bb5171a149428e8e890cb61c6c02b898b12d625a4003809f01d63a2c1cc83f11d093a2e1af8e849d132d0457b808d0182032c6884e8791ee2f343fe8e749cef3a045c8852317522eb43d78227172a2b6410b8e771d0b23ec5cc4e8388920e5273bc6bf00f22d141f8835f07320e5406f8449020e36a473b807b00f213bc49b847909a93a0610b809b012e39845e28805120e0a7a73fc8430fc21ec273ec1d90192047273dc00713ce)) (q (ReplayFast.packedGroup 6 0x366c55b4fa58a761f0a7d1c447087e064c68c4def90de20da442c87d1bdd220e44180691109290e5698a429f4309841da4f9f8fca25aa7cec4ad08513e6e7cb88f91f3323ec6524f9798623e5647b8c409f2730a47c8c8fb18913e3e47988f518613e3613383bc9f17019c03288869f1315643ec4e5386ce23bc21f8445098e394a7c3c55d0c1618644754f85898e34f27c1c7410e7e01aa7c0c4f709de0ed27bfc06700d212327bec1cd09a93dee34686589ef30e641ca819d01d53dde25e8103076d3dd6628845118cd35366a6802d0f8d38fe3508e3e9ee708bc3e24dd1807637427b8c029005a19ea7b7c6a10ad13db66e9837a9ed72e040454f69802e3d9e00c8f389ecb1bec37e850f0b8d265e56989969ec7141c2e34f61995e1aec63a4f5f805200b433e4f55926a12e44b34f4587463a724d8c07701f6267455889b09e4f13241de4f25887205c273bc84b1221348631588411a370cfc46c4a4d87221f1a4dbc44912310e8e77483a292f32bec5a28e76874725e47928a4d136e3cac5d68dcd00b201743a5864711de346c69086bb12160e8c7594d21968a01f42ae8d210fa9346e02d805d0b861c047a4843d1dfe350c4464979936e29347958bad00f6016c57d8b4512f22f2443787c51a3634864588eb29a371f5c6908d1a92f326dc5268f251e562eb46e6807b00f2016402e890d0e96191c47788f7179a22c449a87d512f2250c7a284d287473cac4db805900ba3c943a5864711de373403d8079116224d44bc89430746134a6b5c6bb1ad53c965d689411d65392e42a85231c83244456ccde30cb129a65658a68949b3cac5d687030fbe1fdc3fe880317722f045d28a4d1792215456c8bb50e4e2ea43478e4095b31fdc5dc87fd178229345e4885500b601744468803174a1f7c4db8f2b00f6016457d8b450e061dfc315874b0c8e346c4478a99919e299e7928ab6949b200c5d287f717721ff45d68f2b0e061cac3988bb517521a54291865914ce2b6c544893717822f343ac8ec0936f2eb47958703177a3d7c72587df0fee20143fe880317722e445e08ba5108626dc3958731176a2ea434a8e40936f210c5e487df175a3cac381891115ba2b7c56c8acb157a2b6c54c89b7149a2aec54487b10f66144c291822717522e5439386471df62ed433d8b8d0d2a18ac75f8ea701760104138811f0d0615ca725cbad1c963c9a79ac36711dd3c9e5de8f5f1dd22f245e08845175a3cac3818f2717521c9c5da890b077e3acc4bc8943173a2e84228891715b22b6c5188f351eaa2e6469883fd17222e3419f8e789e4f3ba402e8bad00b2194c793874a9a4308246904f5d8fc63d744884f5f92062eb4725805900ba3ba43ce874b0d762e943368bc9177a016c3818bc111123c8442287c312f2250c5dc8b9d174215343f18da71ebb33e43d94f5b95962a627accacb136d3d167a28d6f0a161c027abc4d312693d5624d894317413d4e209890a9ea320244854f4f9596293268dc8ef106a20dc2e182131a353d3647e895c9e9724f42694f4980f201647a3c0b502e135be57d8b451add3d1603c805906ce0dac0b84f4386be23ba7a0cafb168a39dc4774f3f881613f2792cadb1e493cf605784409e77077c3ca4f2b9e563a7279cc37111dd3cde7918a349e6b0efc27384e503be0cfc5c6841117213cae5d68eb51e553afe34a8ebe9e67027404d8841109623ac44f8bbc9e57016402e8f2a9e63096c3eb4d9d9b4e36744804f2f8fee1f5a796c6b312013cae3a48f29975a3c9e47988f7178a25045e64d6b901a35aa792cad9122135ae04e80971ad53c8e55e8aba9e433acc5d64f1f8c5615b278ec36111dd346e68d82ca9bf737ec32c4f1b86ca23ba78cc23b1e2f1fec3e34dff9bfe196a6bdcac7120129b65368d7b06f53c5628986589e27229c4588bc1177a15343f18f069e23005400c86509e1f1fec3e1499b933601da786c7f50f853c265e28ee99d6a2eb273ac8f717592b260ef878f1592240272fc3e71cbe2e42547ca91151d25e673a84c91732017402c89791dd21d224bcce7509922e644bc8ee992823ba24bdc845122125e65e48e7509922e6425c8ba1093237343818b4500ba016457d8bb50e96191c4778d1b06c210e45ca870108c20f04283891515b22b744bc897b1462284c273837b03be02ec5c6867b0d7e3ba2777c01702de3ae273acdcd00ba016c02c8eef1cea24dc49f894312822f245e0893517421d243a58f0911122ef442286470e0601ec5a2805b15f623bc1b38d1b06da0d845cc82cd172a0f0422184610dda246c56e897b14262a641bd837901763bf45dc854d0cf6144c29787b10fc62e92784c647179237343818b4500ba016c57d8f09087e0d9c68d836117323bfc5ca83c110822234230853712362b744bd8a1306f60de405d82170cf63c2e48187c69e132d1457d883111de3bfc68d4f0790861eca781cd3f104d39d67778f0308823c1473a88ee9e0b1bac4774f03978a3c061b38e5a9dff23b42e18d13087a1c0277ec5371df31f0c3e685109ddf016c02c89211dde0d9c1b08b99092e250c7744eef9dde250474e4ef790aa1ec2777c92100ba01643a587491dd7191c4774ee991ea2f12773c8a712cd37363818079168a1d346e68bad1dce3bac5e08e61178a3bdc5d08eab17323ba41f8835f1df62e343cb8931176a) (ReplayFast.packedGroup 6 0x331280fc36311dd40761cb839d06c60902027c097009d406e80c8bf107962f3a80cc3e107922f4a80bc84510aa330280ac6990f1d337e32385370b8619f441a8af90dfe21c466f5013986e2d64606501197be03dc619500f8e123262752cea519321a7c5f0500d8032084c2e2883ea0173f043a486749f8319ec0cf86749f5f0d9432588ee96a337343978b509d4b1a5c3588bdc97132a0434b8ac2970b28743848a809703141c2998b60969b00541b28b4c96fb3bb4488885518392de63eb87dd0b06206a5baccbb19421a645f44b7188ae21545ac8b6d9bca244a5b4c06702e12d9601e803b0fb92d8641a8af911192bce1058af296bb2f441fe8c0c96b3089c6ae4b55906a2be444685f10be619fa5a8c6e50e662be40354b4d81be2d261cc839705f609025a2c6bb16212d0e1ea822706f12cee24d83c909c92cbe2e1851096471aec57dc80d12152be641a82f3107d2bd60ef83e109d92bce177823e95cf1c246254adb844a1eca565c68d1d49006e599801a95872c7c5654abd96362b0a558cb1315792a465858ab0950b2cec5484a81964e2a1253ecb37150129ee59f8a7c94bb2cbc53d4a5b962e297252bcb0714b528ee57f8a56945b2cac51d4a25960628b2510cb0f144928765918a2081172bec0454a0995f62872503caf9141100de0138036803b00745034ad580563f02569c31b1f5d013e013804e8097009c025404d804e0132022c08f0089010e0478042808f023c0234045805e0112021c02f0085011e017804681172bd404540138026022a008c0110115003e007808a80372df400d4acb96d2006a561cb6500352af65ae801a95632d5400d4a91970a006a542cb7100352a065c0801a94fb2e2400d4a7b96f2006a52ecb610035296e5a8801a94af2d2400d4a3b96ea006a516cb4d003528965ac801a94432db400d4a1d968a006a504cb4300350206040801a80ff01fc00d403d807a006a01dc03b003500de01b801a940f2bcc00d40838106006a01cc0390035015e5168056800f28b40034077950a01da4c8cab1132125d6558897492e72ac44b94971958625c2502cac3143926a656189a893132b0c4c44a0395aa295a4fdcad513f527e656989f893cb2b4c4f249ad95a626b24e3cacb138d029656580a4939b2b6c4e64a0195b629f24efcadb1441269657389a493bb2b9c53d42eb94760baa0dcca3b0371063651d818c932b28ec4ca49db947628924deca3b1379267e548899e93a32a445404319957a0c624e7cabd139d272655e89c88c0f297430345df94b6177a18cca0906310bae50382ea939f281417549cd94020baa4e5ca0305d5081e4ef82069393277410349c793b6081a0dcc9d1037126964e681b89347273c0dc418d939606324cfc9c9031926764e3818c814b268c0524995934a029203bc99f00ed26464ce807680af265402b498f931e015a4bac99100ad001e4ba800692e725cc003497192e2001a75ec7eb1d793d7642a8f5c9f0f00f47c34eef8c9e3bba73ec3d71cf90eae1b483aa9b6f13246db4f85807a3e127c4c7f91f113e361b48f8c9eef0fd47bb4db386c236ca4f9c6ad13e5352e01e8d4a81fb00c407e434381260d0a0f0c09103c1078e04881e281a7008406940d5804203521a0c093068108ae011822a81f700c407d425180660942127c033049d094e019825284ab00cc12a4553806a154a2a8c0350aa114a601285288a4f0094293462d812a18b2022c01f0089010e00f80428c5f02543174047803e011a068c02101a13f061778fc0a00b100c4bb4faf81364012711c3ff1f5d38760168e229a6320146984d53805a3872321c09d0c85157601e855c8a8b00b42a2404f806e013a322c09d0c8918fe04e863e8c83027432040e9805203a2076c02901d903ae01480ea81df00a4077435781360d5a1aac09b06a90d6e04d835a86bb026c1ae41f7813207da0fec09903f9012e01b804a83ff02640ff404d806e013216bc2d71aa507e604c81f89a7b00f469e41078072041a085c0390215042601c810884d700ec135410d807204322a0c02d0a810d6604d8358848f00ac12341fb813207ea2a3c02d0a8d150e01685428a9300b42a4424580560912120c02b0481090e0158242847f00ac11f4fc380523f0a7b1c5e31ec512460168490a013203c4855007845a08dc166500585da0d62801c1df07ae139a800c1a10e963ffe03484969ffb01240a44ffb8b821bda7fcc5c110793fde2e088349feb170445988349fe7170430e4ff18a0a1f62553cabd154d3fbe024814a9fdb09242a587d89fd708e414f4fe990661bfa7f3c37914272b2c5094aa395b62a8a7f2c8f9185d3f8e43888350bc61f0a7f0c1c708813f7e435886d00d53f76160843e932f265c03b4fdb85e60b327ecc4fd03a21e52295c5730aea14042954fd78e3e11a448a4fd5819211a41bd4fd3841610fa4c9c057150a264a7e8c84512253f3e3848c8695772aec55e8a8c9f9b23ec6424fcb88923eaa7d4cfa9119d25b64b68006941b1c244bd496f8682015c4b78a0c9f93112421f4fc781760dea7e2ca61147f2b5451f4fc3815206440774fc1841609127dfc04902813ef6108820f087d3eee38489109f7323ec6174fb7911e24d27dac6390f513ece164843e9f6321146464faf847625da79ec36f1e793eb61b38fa09f5723447d4c9131f4f))) (q (q (ReplayFast.packedGroup 6 0x47b62bd85050a8547ae32387270cf147a63f291e2a3cf142c8f2c6110ab9478e1138f06a3c3025404988d69b4721fc6d151dfa21e089c5db51dd9eb61eca8edc86f005600b43e451d9805200b458d873b0cfd475e55b88cea3ab18b48e9c05714c54746292885721d9473e42187b0a39b1c3432c51cb87ba0f5463551c98d6a1c9c323912ea38f1ff448551c587c2451a280c6af0a01470e8e191c51cce1c7442d8910a38b1c7c22d8914a2ab0da48aa517d8c561abc86a90cd0f261c7c8be433b867623628e1c4592383217448951bf8a263dea8decedb12210c56185831504f946ee3fb87c4a3730f840ef84eaa2e721bc3fc9173106d46de28391b58bc6150a8d9cadb131946c68a9867ca28312848a051af8ff237a28d6c95919ad46ae89b8eeca35320346e051a790b246964c4898ea34713b48d0c9811525467e31485db119d442610b9108831307740c4878e81fb028407e519d8c8e1cc433c515ba2b6078a8cdc6c715f546663158bf6a32f1f143e4880d0a8146566f28eeca3270f6c72151918d16242a8c7c64720dd463619d885d11a1462e38491899dda3b6c3c55063812a418a88bc3d7222d461e3638b10a30b0dac1b48ab0a30727745435181894242be22590aea2ff1e4c867917d83aa345a8bdc60b0c8145e635d912ea2bf457c37b517790ce1f0a8bacaf3107945ce57987c4a2e3193c1b588eea2df1fd443c87c4a2cb1c2c8b2516d894245ae2259002a2d31a543158ebf030a1e4a8b3c627108e233a8b2c1530db5458e0208570a2c3454c37f515f838e1bfa8aec1e122b726444ec51598f2617543c7515784d21f728aac2630769454e0c880a901d145464ef8a308a0301042b985010ae9426601a802f21322d7a4ccc37b0852109c06381b31331453e4378922a29b21bc3e44e6f88aa39ba8a5cf5915154526150883685bb116448982dd084d451e2509142a28b03740d1514388a245060ef84e6a27f2e5400780130022295a7e7cd9b1dd92a0e38c8fce8c4318842a7856e8e4b1c944ba8a82a27b0044512513b8146034a89cc01114f944de5708a8f0f1d433638e90cca26b33e448951338c421e4a898c6bf17b9044e010801f0226047a897c53d0ce944b61bc84532257086c68851298a6e19d2893c0c70cb5448e4cb912319f5449660f88911841448e733910b12d9448665c8891196d447e87285528f13285c4dd8d85142a293c06686a50082148c2b48e150f1215d288ec5130f8d446e4cb8cfb133625c473390e52215446610782caa22f112c87f511598de126c620511394da196a888c36906d629ea887c08f012609fa886c30b062a09da885c5190cb1442628987c8a20f1a3432d51058a461ee24fec15d13fa0ad2881ccc311223302880cc67112231a219ac8d1119e0cd483150ff819a400c6e4837aa1fb0afc41b50fb8896075c27350f9819e0dea87bc013001e00ea87ac86721dd43ce43987c8a1e301042ba50ef8fea1f12876c2270f7126661888998a1d7184c7b150e985f608fa873c89f0fa9439638d8717131919866be8660a1c7148c5348658a1c303346bf8552a1bf1fdc3e350dd8e2e433286dc7eb1ab543667608be6a1af1fdc63250d58c561abc3c545538d4a3952280c5010aa5434e3158891119d158e0ef81208ac3158c2b0878a9d9b370c6e387b51d9a0df2868c61f0f15433e38390cd8c4a1e2a865c7c70f860bf411f463f9c5618fa864c33f09c9114e22990c784460de2862c27f04fa080c12a50c3867e2bd2860cccb0c5631ea85fcdf70cb142f628990bb842e1f1a85cc26b003208246a650b7a16e32243478c76a16f1a3434a8c70a16b1c1432d50b38c42345a858c8090f8942be19f83d509c942b64d489c2a15718642ae50a991f630ea853c7f70fa9429619f8ea6a147192429b8510a1430cd446b5085844a113419c82a92109427e07983b6a13b0564688509b9352263a84cc62b0ae5425e04a80910f25425665a8c9b0e9e32a25d8cbb10026003c0088a1c800f14a40038a40a12727745508e3b104d424647b8c16a11f3254846c8f71909422e47b8c96a1133324843c8f71935421642789cea107092413e508183c225d44ec507f8e2e149432c507d98321d3c60b507b9912321c3a78c84a0f322c464e5077a0ee0f8c1ec8beea0ef2fd41ee8c10a0eb41d41e883dd181941d65f783c717e141ce2258b42a0df41bc8388ca70ec63262838c7530eb2325a837ccbf194a1d3c659483b857620ea836ccbb0e1232ba835c60d0c2e1672834c49b08a21392833cbf50fca31a2832c2c91f45418e31486231a2d16262c4858f11d5418653e88f51521417e0738481072d41760e38172a0b732fc3848cb2a0b307040fc5057910a01ac82ac53f0f91414e193832b0429414613287dca09f0b247ef8836a09b3f7c41a504b8112184c824c83f15f20b2a823c7ff0fa9411630b86130a21410e0e5810aa0831834321503f83be1e4281eccb70e1232aa256c4a1095a30aa81bd037207733444258cc8a073071c0b850378f623322078c0f1177140d642587b0a06723e461450318f6228b280bd0171996212c6614cdf801a2d4466f502f8c5601042b9502d810a1dea3bcc02b00520e623bac779010e1dd2815c08300fe1dea814c8df11ca20d2813c64911dd40960e5810696eb3a945ba502383960432810c7e50fde) (ReplayFast.packedGroup 6 0x476c95f928f05962224478883f167e24d482586ef0b894a3e015802d0f8e1fe495f87c910822c5c006800b00121fd400d8f17144a4aac96086ad12022b3479192a7126a4a3c49e8b27214a2c4a97ec8f3163d4afe585800d011209a493151dba57e00b401587c70ff23c2c030800d0016111c8ed82cd01120c8c931c55d0fb9476e95f8f0b088e4a0c016802b0f9221043e387f9162e003400580090fea006c8ed82c7150a23c459f89350e9a4a3c5938f5f24c63b5295fcf0b257e23ba941c02b005a1f1c3fc8b17001a002c00487f50f922c2c78b8a2525823c2c01484490736295c9418a5d23b62a1423084571562288425988ef087e110441892bfa57e24d495352bf80be0024378905ca54f23c459f528380160024006884100364aac0308063103a22243568901159a3c8c9538ab125064afc467528391224a0a953c33f1d4e23445938891254d4aae78583bf07ba4aaa97dcf5f12214aee345800d0016002458f8b890d3e4aec57f430786260c1a97cc20306f10c1e18384e49e2f00b40158f1681173c2c02f80630e921b9c3b9877125c2022a92dd25b12354bde23c839aa51f1db494752f58e1e2452979c70f0cb54bc619f862b11ad4bbe4838140a18f117486352ed8e323bb2975c8010fad4ba649b8496a5cf0b1c22351a5a34a010a972ca311b363912971c32d09ad4b8616384cb088d4b7e23084e4a5bb0b34222512b844644aa87cc45f21f14a460168027102e4a4296dc1bd02194b66402890aa5af118496ac0cd0e321a9488952d38f2a18ac968c93f16653d7e593800d001600247af8b84a59f1d5c8994a6d819a1a4c5368e54a59b253454252cb90aa246a3c4c0cd0f114b261138f5ca58f017c016802900c619ec90186470e91436e11390daa58b09ac3eb52c384d61f72960c02d00561f7c3e352bf8c564aca95ec0a302b5470623391c08bab14842ea856ca577102c90352b9805a00a495bc731256b191c33e4a2792ea289a959c955164d4ac601680270fbe4a4470b51d9801a002c0048abd0d6e4762903c029004e481a7afc00d0016002438c8f5f0c8e2af2957c5030b59485e066921689f313e414a52ad897211cc21f46ad8d161a9c35691d9164d4aae3bc8b06a553250c59b50fb893e43ea0c1c4eb03061392953c93b167d4a962e985d50cb14a8e0c0865aa54310c4165529f84be4a761a5832ea5371d3c75f529991e24a0a92dc02d0056496a94bc5c101154a5616388369ebf003400580090e061c647af8abc9e17003400580091e164a4e53e88f315854a4631e859ea51f1dbc045528d91e229f2945c1d102814a265288a368f13089c3c4837ca50f0184013802b250b0a6c14f831d06b149ce4019272a50724f459f5281867e09da93fc7df001a002c004895b12ae2c4c00d88551a0a2b74402927da45e28925b6cb6d06f5495656e89129e173c2c58f894124a949ee19f8b3aa4f3256c5585277844e1f9419f91dd1466139293ac14b028e06f40fd4f0b963e3c2c92a5273805a009c03192718b3645ec2cf526f8d1a49b60ef8e551bee1e3a785c00900160034785926b926e2a1292bc3ad0fb93dc63eb87dd1e4b200c2ae4f0ba4ae1c0c5938b1f11da017c006800b00c60024486874b1ee21aec34586bf162e28ec7858b2b1e4a1d6459f893f00362154315891115c22a3c3ca81df24d3250c558526783be11843ca92639db6246a792cb2724ae1c0c02f8063121a1d24476874b1ee21aec4818f0b163e495458b8b1f11da017c006800924c61f542ae80870ee2184449a8f250e01498e006800b001222c44539017003649768de8ebe9e1700b40158f0aa4af2c9c58f88ed001a002c0048f5f16361a3492b8a85161649749318ab0a4cb215400d52639286495292ec367161e002c004800d06be295c58d87191b4e2b7456f8a6914263c8c32c855315fe0ff492e8b2b20e6148c5818a5b0d8e498640c890aa4bb00b401587c724ba2024599525f9afa196292ec02d001a002c03180090056465c3e3880d10821f7c4078b171d4e0cfc5124b0b961623ec58f525b908221543e48b2aa4b323dc58f5257963e24dc92ac8f7167d494e4599048a4a3184c37f524f838a134a926c1c103f5492e11487b2a49321cc438806aa48f1024922c0e5072d222e03380651115490e409859ea4831224245806aa47f1a4c736523d82ce1bfa91dc693019a29b432e523988820bc4223523783761ea291acdb9088a0c947ed523384761f12918c33f0fde235a917c22723b948b647780ab06da00f2915cf9f2453370c55b51b38c5a46cc530522788ca076427651d59226244423284630baa4752912c3f107de2dd2911c4c9087d149e2e88526a44308ec4398871072a0e640ce806aa43f2ed4008800f1501487605f8d0f8442343a90dc46710c2244a90cc3f10769484601a898d2421485e22b870f222548562008976a42722ec49a52118c06483e0db8cfaa41b09841fd829a817f02fc1bd4dab8cf219ec0d08daa9aab417c6aa520b8f7a1efc2fa52098022004c01c520783ea052a902c89f0fad480e014802d0cfd4806359869d19413c3629f8f0ca3ff02540478575174547f610282d9056947ee3f08c009de3085c77851f990aa23628fbc95b173d47d642a88cea3e72b5c4ee86d893b7276c57151f182b2054c06951ef866e1392721c3d71c85)) (q (ReplayFast.packedGroup 6 0x29f451d869f1585018e3bc8029804e1a2c006800b001200a41df8063166e218457f87a1163604640458a5b164e481c58983d516064a4440c928690c32c7c0318b37001a002c00483d70d3249e45934063801a002c00483d907ba2ac495d8b028053009c006800b001200a40318a7d0d222b0a031c029004e022c0318b268117003400580090d1a2b0a031c0270d16022c0314119801a002c004868f1585018e0318b2b001a002c004890b129a49fc542408b8052009c585800d001600241fe8a3b0d262b0a030c11909d900a60318b2b004e1a2c585800d0016002455e92030e0600a4542886100c2244456e92fd166e496c1fd8a25245e1f949588b3280c3009c004800d00162af44308029150a1a2c0318b2b10aa2ccc030822716064a4458b895714fa1a6c5614061801200340058abd004e1a2c901806114ba00a4542808b26052186014868b258d00a63459203001a002c004873b17122c7c4308029166d022e38180631656243442a8b3301162c3c6c4d1951ab9022e4508b0b099224d44a2808a90c31a2c006800b00122e249828b3680531a2c5858b270d322bfc1fe802880c31a2c90180631656003400580091096210c5428b330e762e244a58b3680bf22d494a4027801200340058b0b00be009c57f83fd2611009e006800b0012017c5858027160e0fc4984402b90c2118c4894027801200340058027157a043c9548d8900c22a1493589f125260024006800b157a018c595802b23b228944a5801b0fca3a3452d86bb24e549ae6c48009001a002c0138abd021e01845428b1f151649f493552978386041a93ec009001a002c55e8b1f2572287402f91d9164e1d3c0ef92fa9c2f070c0b9406189b60dcc02f80611c2e2b746824e1780be0dcc26d8061001a002c004927d16664a4c4868063165600340058009005628949178e170d764ac4963527d9b7e4aa40318b2b001a002c0048f0b166e00ac51290db8fca48ba785c7e112010186486806316562c2c006800b0012210442a884b1666297444f80611c6720046f04061913e2c2c030800d08361ff487387d704d20d544758f870afe18f49634d8980120034005806316562c2c02f92a915620fdc1f98a7d144a1fa41138901158e371c1bc800d0016002402f8b0b15620fdc53e927d25520034005800900be2c2c1fb8a7d00c62cac1f98a250fd224045638a011b8e370c1138b59144212cc3d98009001a002c0318b2b16b228842248f0b1082243c42a884b16662974220843f113e053416388350b421b7c50e816d252d009e0318b2b00be4aa4585800d001600240138ab107ee0fcc53e8a250fd224045638dc71c65009e066806316564aa498582271afe0334013865c805b148c6c190da804f4c2c26d805f06e6043c136841b120e03340318b2b25524c2c11384db00be0dcc087826d08360034004800b0a46296c4018d89156e27bc01680270b3e187c9888b330c7a2c9c96b930ca623018c595822725520cfc3f288d704ee4c3e4478df4a61b252c542530b9606003400580091616017c1fd9292a60f11741148380a5f71e3c3818907240506e60ab849f03714b4e19c822504ed4966482859e967f11a4064838080bf017c5859259167e12fc006800b00124b4c4a18a7d260e2b1c6cd80631656251c4a4801b10aa4bea969c05f001a002c0048a85127a2cfc946c94f25194b463e78934a59b1c6472547798ef22c1a94cc3311f0d49f694c8a8480bf0034005800915860034005800900be49ae4798a7c9b5b03cc6d64f5f83be047202fc00d0016002402f8b27259a017c593800b001200343bc8a571626018c595895724fe006c9438f5f0fca28927afc06316560034005800910aa341c56e802b24f9017e0058009001a1de452b806316563d7c58d8b130efe496459f805f15fe00a43638b1f162e148c49b8a8508c21c647bd8a6915ba4b2c968405fa4b22cfc0058009001a1de452b8f5f16362c4c95492d724d500a602f8029004e49d292dc00b001200343bc8a570ca6018c59591d90d6e2a1493f890a9ebf4c0c006800900164c2c3d08a3b0ef2295c589894124d62c9c48684611ebe4b1c35d8b1725a6496c96852d383be2b8454792d2a6170034004800b26134bf453e5307a552018c5958b0b1e1624043f48fa116054c164a792c68f43017c01480270d7e052c0a39203037a1e84963894f03f54aa69549303a4b22cfa980c8f715854aa60058009001a0efc97e8b370ef2295c9548b1307aa00ac58152a9a5fa4aa297fc7190cb11de6785877880572c2c013802b241b201490652c18dee4afe30d8834a56722dc3b88934a5570c7c1ac48df91be24d2941c085020d018e0318b37005a00ac86f4f17867e11847d546ad920a0ed2031cb0b005a0034005800900563c5c51292ab0f8e1fd43e4801b10824a0c03184990d5a2a144788b3f097e2c4c953c33f09ca4a3e48991db9b3628c2356c06309324a0c015802d0f8e1fe458b800d001600243fa801b1e2e289495592c116161ab44808ad1130223c459f84bf21922c4a031d28f005a00ac3e488410f8e1fe458b800d001600243fa801b1e2e2894960806100c6476c44792a7111223c44588b3ea54f4aac006800b00121ab44808acd1e462344467833f0c564acc558528f9e1623ba8edc02d00561f243e387f90fea0184006800b00c6) (q (ReplayFast.packedGroup 6 0x1ec03c807d06be0d9c89f9073173906de73a8bcd27660e7c12487ab1e522ed45a0809b012e01ec03c805b15ee01f45c881b706be35bc1b38369227e13fc5ce8245052a0a641f9880117422f0422593ad158e2b446e38981017e4be41838e7b049d06de5c882491cea2f340db8ba104a712fc71241b780fa01ec03c8b911b0e44fc73a8bcd27664ec45d287e7073e3ca45da86af04922d040468af703be3cb45638acd159e2b446e18dc71e46293c4dd8a8f13024ed41de80f3024239f49db831304a6279c4f589e513d2282c5149159036e12c403b844b1cd6181430185fb09da39cc2b68343233e26328acc7e71e522ed40468af70f2645642b5898f04521ed29dbce75179a4ed47948bb503be043c03c916b09ce2e742248f3d9e7a041a9dacf29176a1264264916b1739361e73a8bcd27663ca45da93b1174a1abc124809b012e361c1f680f3053a0ed44008499097e2f045d093ad03be2b3c56889bb1302047427380bb08920e5a9d9c3bf07ce0f941ef8b9117422e5425f835f1f414ec61248eab17324ebe74e8e75179a38345e08f29176a01ec03c807d128634c44018ba117221f5c3ec833f0fca223c4588557177a35bc42188d115722b047ad8981237212641da83f123c644fa9d6c6b11e154eae1e583d31de62e82706c8a71c194ea633f86790c92150a9d3c01701d14e962ce85050a8d1ebe3f5804107c2077c19f862b0f262a2c54689f11e9e3c8c13f90f10f5e3a9a9d1c6bf238d0b8e17182e909d944ce3ae9132a743062c4c6539f931a261c022539d8e0a15a29cdc9b502454e661238214a72f0f5c96b521986be4862799c85517821ff4799539590963a3c3d98449042e0e529c9c20904814e46477938f8c9e1934504538d81760dec0728b94a7171b4c412538987e2365a9c3c07d00ba191c32586490b8a35245044b818a6e2e029c2c4650e462452390c7210a3e19629c1c099012e01640a58149014e03ba9c0c3fd1215355619b8d54a6ff1b6448885a1108220d29bec0bb02814dee26b820f088d4de66b084d6a6ef19344775375819a0e02694c64f1a514dce3f88b0580820f8458253718a261f0a9b7caeb15d229a46cd86591c0b24442898e04a6db39149b5cde325e53d2637d88ef06c23d229b4c21704f54d9e05a8f4906da28229b2c45112254d8e075839aa6c3118c272535f8bf61814467535d8b861bda9adc2cb107d4d663fd8cf2a6af0cfc2764383871a0e0c3e38d4d26ab142447744e189c23a9a9a9c93d17914d461cc80a71ef14d3e0ea878e9e571cc4795534d83a6139a9a5c16f08894d2642587b2a3a7474c317534790aa4cd43d853458e324d0e4228e40a6831c3c4884f07977a1534783533f9d6a2f2299ed1db09cd4cee38c897a9ca31f8c728533982de1bfa99bc62b0a46233c91487b0a66b349c999cadf12214cc65478ec0a65f3ef4135532d816602c4477532b88c22db2994c14b0292029c086532781ca19e2992c8710a6a20d430c8510a64712cc99181911a114c8e1f58396a6430d841af8c2b08a230a2946c7fb25194c7e2438d0c9c6f1fac1138e3720e54c7623c8361087d4c6e4218824a36b33dc8da5319833e387498bc01701d52cee24d8b3b262b45442135313859220f2984c399072a0674984531186c20e54986c47508ee01aa985c36307320e543e287c7033a17c4984c2ff00d54c1e3408ab2a60b0db41b78a90a60720146bb5301880e102402552fd8d26395297dc44703264172728c8431ca14b1e327864d15214aee2f981a100d54ae61b09244a5632004954c25f0fad217e42f8e9aa543155c3ec529597320044007801315214a461b2836316ca0d7c1b090490bce141c28587d50fba09ac78c928d90022232943c02500461ee293ec7d724fa1f5293fc7ff113e439c3eb927d8aae099c01e527980ae2ab4431527381be039c0b952518c8e4944718526b8d1a033c920925b9bee196a924c0b3204928ee5c680110026003c51d524183ba1c6c3c7522d91da0ed41dc81c9020d03b605680eca4430674074520f993e31248578c5ea4130e640568f78a40f3d1435883e503be3c2c56889811bbb37742734d55867a345a004c0091aa9480e0049240a3b300249044da38012368a8cac0092491447e00492209b5700246d550f7801248b2832c00921ed415e0049056a09f0024827504d80124192040c009010140ae004904c96a300245a8407f801201fa01cc0090071020e00480828077002401d403d801200f25b2c00916c93e0e0048f82910b00244424fa380123e8a7efc0091fbd3de60048f78890b00242424d1f8012347a69dc0091a75353e0048d4e9a470024691406b801201aa68cc0091a3134360048d0c9a3b002468e4047819a077c9838123223e261c0234e8d947a14a26e6c8ed0dfe37343804d11834206542214d0f8be2150a5c4c6bd01d12cde35e814296674a4c49b8b2ba60229ea593c5e30b892c7e17892a096370bdc1ac4b17801240aa589c19302e12c3e44787dc96170b4c1804b0785de0b2a581c19502e52bfe2fd920e90c3002401d803d0f4322c43ee4119927a04623bcc3970736101c1204119a51a29ea045c7590f15018e230891a805b149428e8d0e8053089410e8d10804f0fcc2598fac801b03dc08e400b819a00b2004cb0b001a002c004802700522c1c03183f107de) (ReplayFast.packedGroup 6 0x4b6272dc07d00f601e40788b8d1d3a299c77d913f1cea2f344a18e5b1741299e73a8bcd1d3a24dc5e4893f178239f40788b8d1de610244858e891d3a3bcc73a8bcd126e2f247948bb517521c641a18a671d3a39d45e68943174224fc5e0833f126e2f2473e80f1171a102448587df06863ca45da8ea710062e92779ce75179a3a7449b8bc91e522ed45d48719127e2f0473e894317420d0c0788b8d00f601e403e913f2706018c2088add1d5f436c5c84e7d9d3a03c45c68f29176a1a2c35f86c717524b345d24e7b9e46346a1a1c3431d3939a622893651cbf476c93d4e5d8a16412272dc937127e2f246838bc09bbb082c1204a2788f2248a235ca2708d525e604c809700f219e44bc81429af71af433c4d6581ca19f254bcdc706f128a616488368d2f3ca45da8697175927ae230922f24a925e6325810c8bab35e432c454d84b20ed226fc0af0df506de40c859e81ef215448840f19d3a06dc07b8ba501e239d45e685d51162137c05d854d172a1eac74293af04ce0d7c1f88b488bab03c407b8ba5100615345ca87ab013a025c02e87d50aae151c2cf81b70baa200c73a8bcd0faa155c4bc87d70f56016c02c894304ce49f41f8824116920e5405690f7126e124a2eac8030faa155c4bc87d7021e01ec13580150412241c7bc454d8a9a2f142ea81b71721175673a8bcd0a9a2f140788ba907b6089c7948bb521c21c6451c454d9cea2f342a688b101e22ea47948bb501ee2e9408787ab11fa0f7c2ea88070ffe2e445e08227275a2b1c6e38ec28bab3ca404e809700ba1f542ab86cd0a8e167a2a6c0f11752033407b8ba51d3a137e3d5809d012e01744018bad09be4e942cf40f181ee2e947a28e75179a3ca45da807b00f201f42a68bc50d6217545de8e85275e4ecc133826117221fa4078913f13d6349c6b249eb844e39d45e6809d0136478c3d98bc11082229c3ff88ea81e31eac0788faf141103c6324852f01e1279e2248dde8bab39d45e688b101ee2e947a2810f00f601642ea8017003219242978557204e19f43ea87dd01d2201c1af826a8bab39d45e688b101ee2e943d58f2900f601e403e805d0baa23bc9c386470c9617143bb8a09107e24d41078e0d275e3d2c5b045d59ade3a122a6c0f7174a1eac7a28e75179a027404b807b00b60174401893f0d76167c2ce89370a5e22342a688b1106e1f5c88c938721ee19e22a6ce75179a03dc5d288030d7624dc5e4809d012e167c2978513127e2f047a28f29176a01ec03c807d1ec606dc5c887e5268e1c245d886470dfe4d9c47741b79a623a1207bc1b70f563d1473a8bcd1e522ed402d805d0abe1abc4f389eb178218ac2a68bc50baa2e840ef8a29172220146988b9927560d0c54b8bc9111a35ec6c38ba9175a03dc6ee87d5111e233c55c8f5b1eb23c1c08e80bb2751377603e855d0c921414078c67501e219f26c3c5230e324d1a6bdc07d116220d43ea8aaf8a16157254bc54d1e1128a67948bb503be18ac357808d15ee0f84020833f0f5e09f44fa8da513e226ec5288a351572048c878857315ea46e446c88d7030e148417483172421175673a8bcd1de6153673a8bcd14523abc73a8bcd14523ca45da89eb178218ac4f386af1e8a077c1f28f2d159e2b4454789810f261d342a6884110862ef44588935093237722a6ce5b1e522ed44f58bc10c56077c35789e707ca3cb45678a8f0f261d3473a8bcd14522b3479188cf111e24d424c88d9066e346c5c8879515a2260452787ab00b6017413087dd0a96481c2ea854d110d28a679489eb11fa259c3d588fd0abe27ac514881b1cea2f3404d809700b623d45cc8261097e0fcc72b829506be0da41224a2993d62f045e488551e522ed431589e70d5e397c7968acd1e46293c467888f0faa152c2b980411cba2e424f5ce75179a229c49f8bc513d62e444008e5c93d7279c73a8bcd127e2f144a38ba107ca3cb456789bb159a36945638d9b1af23ca45da81df12722f2445386af036e01049698121024609ec0508227172a27ac5d48a291b4e39dc5ce8bbd06c24e1c4774a299e522ed40468af70e3a1c7c4ba89ab01a927ae7948bb50d5e1c642b449e79cea2f343f387e3152e2f12301d3071139153646c8bcd103a3ca45da808d15ee077c19e87930f2a1d349af8935113a126455793a109cd0d0e73a8bcd1e6628e20dbc1b71d09093e00c855c836f3ca45da93b1174a1abc3d58f451cea2f3402e81b7178a250c6988ba11722077c3f583e10082093c44788a711622f045de862b067e235c55c8f5b1eb227c4728812304fe2ea405d854d2751093e9d88ba5036e2f146988b9100821fac73a8bcd12862e847948bb50d5e09243ee87d70a961ff45e0862b0ae63d3c49b8ab91792215468d41b7a7622e941248f451cea2f340878f29176a01ec03c805900fa1f9c9d981b7049e2e8430188ed06be35bc1b3836b227e2e74074878906862ea450a86790cfa349c78985050fb9180e73a8bcd27622e949d987e71e522ed43578d7b036e01f403d8079049e2e841248e75179a12fc1da83eb227e4ecc0878dc706862e7427b8e75179a12fc1de80791e790d0e73a8bcd16b24d4a127d3b1174a06dc0208e75179a4ecc3f38f29176a1abc12481df1e5a2b1c5678ad11b8e26ec4c0812101e6093c1de84990992139c2758b9d08a20cfc7348bc8849f))))) (q (q (q (ReplayFast.packedGroup 6 0x198402e855f0a82141c7518bb10a12006402d883d059623bc21e8dcc9d471d4c38290bf0f153a063308ea3177a25a42af807b00b601f402e88b119ee20d441b85410b8a191c74088ee9d472f0474b8bc9126e3a72330c6611d393a7e44787d48cc3198402d805d1dd2222274bc84501193a061098a0906de0b2a738cef51e4138be4288d1692d325a45d64d3180820f8413f496992d203c45dc805b00ba1f0c57b866111123ad47264b9d80fa192c324855d141208243ec4b99914e23aa4b4c0f1177239844b44b959e522ed403d807900fa1d343a78bb1271e3d22330c0f117722104437866097230d9c26483b4968300540744af781e22ee442088790cc125a63fb8bc48cc302345e44313802e05c204cc2090f8d02365d68e4d175a25a404640978fe2434a046ce9d0cc22b8c4c08ae1151e2b5c4ee8add14d22e547948bb51742025c1b9809906262ea438c890d01e22ee403d807900b6016403e808d046a3aac5cc83f1175a1a3432d80bb072e124c20e88ef271e2ec43a792410f1e1b6c0ef81d701460344856815a811b39c45c88ba117523ca45da8b41011a2bdc5ce844911de34c41cc8409171a1a940ef8af50cb619643ca878f09ce0ccc19c80cb0ba6263457f4d31975203c45dc8f29176a016405d838f015a196c07586a123362e925cecba91e522ed41ca839b081202ec5c686a50cb52e567948bb5012e02641898ba90e3224445d080f117722e545e283e3172208ec74f4b9595c22a3c56e8a69077e2e840788bb91e522ed403d807900fa39c45c883e1171a2eb4346865b0176466c1cc8ba5046a23dc5e688ef271e2ec449f874f1d822f0204bcb9500fa01ec03c913f01e22ee404d8097173a2f141ee83c707b22e445cc8ba10ff638ba5cec07d00f601e489f8ea317420f541e08b911a622e625cac07d00f601e489f831317523ca45da87191cc22f145ca8553171a198456e8a131d462e842308379042e2e749c183fd1d092e760788bb90d16196428990de972b0c4c5d48f29176a1c64351ca6915ba2442330c31317523ca474b44959e2223ba04cc661178a2e7403e807b00f219845e28e81227e2e545c6831317523ca45da86a30e3224340788bb900b6016420e84571d5e125456e8a69142636fc04c83791202085c3ef83afa23a196204cc07d00f601e489f809b0132025c02c83bf078e0f645cc8ba106d613f407783af02812e5677d8e8117293bee1898ba907be03347548b9d9e022e72754c45716d919861898ba91e522ed438c807b00f201f43308015002e02ac1b780b106ca0dac5ce913f1732115c48c8add14263aa45c68ec9819a0f141bd4ea981e22ee404c809700b605040a1841112121b1c11f8d4c8cc33ca45da831317521c643308361173a2444571898106be2e6477d8b911d522f047798ba112863b22779c45124f53aa61af8d6f927e3e6a330cefb1e522ed41898ba90e3203c45dc807b00f201f489f8ea91ade2e3435280cd1de61f1c28986611df63aa40788bb9172235bc5c68313175201f403d8079227e3bcc3e3919308ae2e741b68367141209ac7f84ef381e21fdc5dc4d6f80fa01ec03c913f06262ea47948bb50e3224347798ba100c62b745348a131add3bce02c80ef0136026404b805b081e050477983af06ce125427e4d6f862601640778efb1d522e445d48f29176a1c640788bb90132025c6b78ef31e0e050c4848bad237e1f1a783c07902193bce02c80ef0132025c03c8ef29adf01f403d8079227e3ca45da8719121a03c45dc8b410136026404b808d00b6016457b8d6f07fa0d9c5d684ff0282466c5ce84950d1a196c1d78ba508ae449c06784fd0e4244b41ea8ba09df70c4c5d48f29176a1c6402c80f11772026c04c809700f601e403e880f1ce244fc0778f091742103414f829d042e244456e8a131e262e347838efa9e270334761837f078a115c5cc836717393c2603e807b00f239c489f80f11772203c1898ba91e522ed42308d0515ba284c78483bf08224b5c5c64f098136026404b829f053a085c1bf8379019a0f045c68b991e0f0ec40a04efb80b239c40778099012e01e42088ef3821a050273ec80f1ce939c60788bb9101e026c04b8e7094cf0394202839886270c4c5338ef3002e192473e8e9c9de7299c1898ef304c23a12772c4611dc93bce0788bb90ff601f42ae87d899eb157467a4e71847639c2757c457122539f60788bb900fa0e8c73e867d0a6e28242ae8d449cfb03c45dc80591cfa1afc3388f1901d139f60788bb90ff601646cb8d77082203a273ac6bf1cb710444854a6781e22ee46b58e9c86273a745c8831301e22ee46b58ba50fe22f044bcc93f1e410c4e1898e9c86870844135431397222eb40788bb91ad62e941a18b8d1d6624fc4a18bc117420f847948bb50c561abc020808d15ee077c19f8d1b15722afc56089f11e9e2a3c4c0827d04fe43c42b987950f2613b4275922706260b942ec921086870e8c0788bb900f601e403e8efb0d7e44fc1a18bc1101225645d08d0508c20f5456e8a1312160ff49c68978868701f403d80791df644fc35f80f1177235ac5d28f29176a18ac1a18ba1081e365a1a1cd1b156e366c68240f180f601e403e8e75179a03c45c68e9d068624fc5e08a671df644fc72d8add1d5e3a7473a8bcd126e2f2449f8bc11cfa03c45c68e898822) (ReplayFast.packedGroup 6 0x465288fc059223d36ae02c8daaa0af016482b504f80b2413a826c059209940ae02c902a80230164008400f80b2003a009c05900253e0e02c8f82910b01644424f8580b23e127d1c0591f453f7e02c8fde890b01642424d1f80b2347a6a5c0591a9534ee02c8d3a9a9f01646a7404b80b2012a026c059009934f602c8d3c80d701640354d1980b23462686c0591a19347602c8d1ca7bf111421f8b03838a2c0a9eec37906fa1ed40c385db131d4f6e2ac87daa7b323dc66e53d780b228e40078013002200f43ed53d5914e38343ea855915ed4f4e02c87330e5e01aa9e8c8ed0c92192c1cc822d00714f3e0728199033649144768678a79b0f9434f890080130fbc0728008a7970bec12253c987ae02fa9e3c2fd073544e602c801322714f1630b93c38c36375a7b5c0590ee21dcc7b553c19ce226329dfc0591f0622229dec5f10be619f29ddc059047648cc3e385f126114ee619f827d13e228cc779530d80b24c32004c059248a0e6400493b785f64ed60d08492a7670bfc17e839ca763451c9d7d1db26c94eae07084012039474e3c5818923a54e9638c8e76a743016440185990b2a1b1c025539180b2343441b538f80b219340358d1f0b6e1bda9c6c05908fa11ec217806b1a3e16ec37e513d80b2004c89e4efd80b20ee43ec8efd0fad4e1e0ca90ac9fc307347f053838fb21f549b8c32b04d54d9e2e987b0a6a7016439c873d00d54cfe39786fea66f20f441a832705954c9619282caa60f016429e912f0f861f1c7e085f305fa01aa97cc6110a16171296bc0190b7e0b324cac0590b7601ac39681610df5054640287d6818b26344b680c502a22652969c017020d4b3e45e8934a15b070c85652bd908a307a93bc1cd24ed4ac63fa87d6a52f1fe43eb5277838a1bea936c16708893ba640b8ee8a4ab27944f0524b88c60cf427252238c4e14842b641b38dbe1b640d992bca40f072405c51e38d1e392a8e8c0ff00fd46fe0b58f8d00fd46ce1768354a33f148c35090bf1d81464e3f1934694070a8441349fb84b60a6a4cfc2690fad116e38c8e7715be2a9c6a38d4115ae27747918add1eb62b844259347109a1ecc46788d10a3a081416c8623060a418c67d89fb140625b416b85ad02b203148b2845b0f0e267a8aec2fb087d45662f285c6a25b1a343a7878aa233313c1138bf2a027404c5f850f787820f545f850e18392134a86fc7010dee06540b850dd80ca1d2a869cc5310aa313a863c0cd1d5142b60578170a0cb30446068bd1181e412e1e5849b22853fc642a8f5f983a39146324f4b8fc6148c3508f1e9e93016400791d895072a0c644870f194d3d162be85810be93d06161843e9e7b182438086f7032a17ac3a546098c1217843204f3389221c0437b8f2b832a17bc3a54f298d4a49b2790c25d07693c4e06683d71ebd3c360ce84969e1301640088013001e2a12783c59b0b3a17a42a34f01908220d480b4efd839234f277dc22721c13bd6024829e9dd3012414e4ebd865628e275dcc2b272e2f4a51cc05914713ad64258855193a228464f4eb3950624423c4c3db0f112b263588ac89d63213c925474780b2064403547438e86019c3a34eab812a46ca751c7e3266d3a761ea92769d2f21547d54d878fc6361a3c4c7eb0f1100a60118028805b008c01645b18b624c92742c09122b92b261f28ac89d031a549674e7187aa431a730c87b1e1939363f291d09c1f1a8486e46218d2a18826fdc61b209537463248efc9b9b22ac9584aff812a2bfa293c5030a4d36b61b392229ad70c8c88c4b1f84262c7a583c20b160d2f361ea8ebc9793392c6164bc580b20044007801315612f067078ba09773016413088051bc2352c3ec4bb5916220da5d6c0af252d2ea622083bd03863cf25d2c93d08352e8602c800f002600445b24b9d84c2301a5ccc3fd07f22fec4798c06971b036405c4af780b2374251cc01120c928266fd890081e3337403cc8f7194501660788bb900b22e943fc8078874708fc3e44079975a3acc7308bc500f228e2046c33f1b8e28c457a407d937a29ba03cce85011a210457b8ba900f22e3474e8059174a03c45dc807b87fa466a03cca0900fa01ec03c83a3227e3ca49cb8bb4972b1c648704af780b22e940788de917710e8e1d18a099ce22e824bec3eb097e0ed24bcc0bb072d1a5e38c8f7a87473a1402c8ba501e22ee41d1868b0d2e2f141f88afa8cc30d7c1cb83b50892126427243a3975a39341af80f1177201645d28f29176a0e8c6b5880d07e22ea48cd8bad171a077c4b48661151629a499f80f117723ca45da808d0e3221049b88f7a92d3005411a8f788cc33ca45da807b00f201f45ca878f0e0a4e445d8409d9eb227c40908dad04f5026e230805d87820de202dc26b0fb1016602d8bc512f2016202dc05915ee03c45dc809d0136016c3fa8b9880b739c4794805b11fa258202dc0591d623aec02cc0f1177225a402e85371d021984738855f1e52016c02c897d1e56248c4b287f70f8a2e744778f41041a12341b78a08977b0db4477497d9d023ca4738896280bb25a402e855f0a82141c28480171e522ed45d486a11d022f343308e71178218ac289807b00f201f47518bb11d562ef474b8bc91d6a23bc03c805912fa373275acf2912460e8c4b24eab80f201ec03e8f29176a25a42898bc10c563a045e68ba90d42)) (q (ReplayFast.packedGroup 6 0x39ac60b4487890e327c5d2c93927e9121e32586491586121c11a8c17045e2fec1ee821704663e0c4768ba5124611241bc8dc7158e1fbc4788901194a46bc9e8c93b19cd2e9611a822f041223f43de87d70fb223c47c78ca51a9613447c683b502062e92807c93d18bd121e24393d110de121c9e88881022a192c3248ac311da403c8b7c20f22de0b3a9e8c9230cce1f228b7c08920a6415e3ee87d71d6b1fe42ae4487923e045470b8c171d6a45bc64f92fb090e317c1ec80650c96192456188ed0f92144c29e8c731f0a08544788ca512763264673862b12022b34527856d0a961e843ee88bd059d3ad63258649158623b475a82f1201f08547c2c2671f1d385e70b848909163ad270bc8ed07364ab43348da31245045608a93f485cb11140e28172822b04541728c9b1f0a2b1c500864b0c922b0c3238c9711da385c82b941100d64fec21f8441058605340af89390022328c45689350e9a1db480786daa55b23b4073839aa0af11241728c9b022a385c7c28ac71b36192c3248647192e415c23e8ca3122a1c249fc505795862214035823321dd385e32586491586191c476806700d2415c104820b11ea30c426483bd1c2e111a08ac2e519363e145688981159a36945638dc71b364f4432586491586191c64b88ed193e4fd49568ca3022a4fa44208fbb1226244464c84490e065044a0980670bda4ff41079415088205cc0e183bd1f1d50563258649158623b432393fd0586133425c801118be1db46828c170736039433281f70f51504e44482c91b5a3e3aa08c065057a4ff621f8445099a05ca9f4c8ed0c8e192c3248ac327a23e145638d9b1b8e2b346d28ad113020b9464d8c9f27ea4ab46518115192e1f2429f866b27fa317ca088c9d108a3f44682844927d150461648837262622dc2e253fd993e366c9fe540588e211bc03553fda7fa25ec3849401929232629fecc9d20f228a208acc9717562c7410b8209041608bc11a8bfb182e1fbc08a8c5f097210fc223847102e623d40e183bd186104568e08d05067e1184722885b04fe139427683810e121c544ba81ab022a27640f152ada7ea327c1728c9b1f0a2b444c08acd1e462b1c6e393d10c961924561864711da50049568c5f127632649fe8217041208bc119823517f63e0c60b87ef067e5014491844908fa139457a805d09322f746188447077a040c0b9540590821ef46c788d0a7fb24ec64c88ed28024ab462f864b0c922b0c10a92fb281a21046d1940527fa11f4315888f088a10fc63981c50996503e3fc8bc0a81b1f2429f86672817248ca04c47d280f11ec03554058c96192456188411a36096c5fd540388fa368aa00c64b0c922b0c10582bd041e3e0c75a847d1246210449d893d1932317c97d93fd111e1f5c3fd87f917f64ffe8528c72a7fb233c468862b067e31cc5fd88111b814bee3ef87ed25f541562d28d169d6b01ac4cecda320a90b969fa8eb5194624e41728c9f133a41764208843193a41e441b499d993e1f8417288ed1d6a328c9568c5f1f0a2b347918dbf0c8e325c5b38b1d0c964fec21f8447263a112423e847b029a305c035905d02e63e0c49a81a51276223c64c88cf11a218ac19e833718e6418c29c81dd0e16267405d80c90cfe1af45ee4eb585ca3e145638d9b1b8623f432586491586191c64b88ed1d6a327c3f08855122624447dd84490e063264222843f1b5a07140b981910972317c6838c1707360e5c10b822d08321ee435c8fc98a2619fa75ac8ed27fa22b44578eb50022244c2668fc8a7fb325c9ff8c9d106e21049fe53ff90964ff67dd93f9928a3262172cf85158e2a8c6cd864b0c922b0c3238c9705420b0c1648c9d11e232949fc8ca31d1e212c73b8fbb104e20b438a8713193216a44a28c9d10962b1c6e18bab16ce2c7464f87e1112a1ecc1728e67132e069400893f127f713247c753f991e23294325864915860b2464e820f05860a847c28ac71546370c4768939193e351c4478f8f09924fec9fc8bfaa7f713245c88935077a0fe481253f9911e24d449c8c9f23d2305c9f98db3038e2e827c2cf851f1d4fde747884b1e054fbe3ef864b0c922b0c104825b17f61fa43f98c9b25f737046394f85a5f61f7c32586491586099c6ea87d71f0a4bec9f793f591e232929f7c7df0c96192456188ed1f1a099c6ea87d727e615744538d4b193e070c3f084471936082c6e052fba7a223f432586491586191c476890111e23e3c3458ca509923e3413392fb27e63d240e581c3037a040c6ef844716ea2f749f782f10d66305c9a98c731f6a4c329f9c8bb126a185c3ee52fb89920b0c96792fb1b594fc63b69212a7df13245c893eb18be2dd481281071276251449a81c31946327c4479079088e118442282a11e06244a9f5c3f512922dd29e8d3d118620f1c9f58c16a7a30efc3258649158623b49e88c1707ba0f645fd8c5f04b24fb625983b4a7a30efc3258649158623b49f683b9076a48b425980e518be4f441f18bfaa7db0efc104825912ee2fec1f18c5ea7d70efc1e683d318be2f7423692b8a7d30e6c60b53e782e601ac0e2847b27cb0af421f4f1f8a463c7a9f1c43b26494f8606c8d7aa63f32ec3828cae80b3016498f52bb80b24aea980c05926014c2602c9308a6230164988530b80b24c2a901c0592405476602c91d89b4701646d1519580b2) (ReplayFast.packedGroup 6 0x23f43a6876d0c261dc464c8ce1192e37fc3828901158e2b346cd8a011b4a369c36d91651946055c0ac80d11272269c9fd8399193e265c64e8217067e0abc88683188f475094a1083ef06be23cc6f383b9076e504c124826904ce1264268803b15ee156c45d87a31b5e50b608a88ee9b5f23f46d7942b281e2d22a15c04f0d92051a6d7cbfb18be23f4a1383e30faa1f7c82386c3193e051c0a2833f007e07446d7827c8f4750846f388f307de0d7c1dc942504ce00ec1db84d115ee156c62f941317f60f8c45d87d50fbe02ec0728f430a1e193464b8dff0eda18743d386350f46013c0a44dff91e6321447e8c9919c21c146ff5429847a4c243e44dbd9b7a2402a12c3ef06be04041dc83b72842134457b84cf01ae005447988fd04c222eca1281151692503ca13c04f028e05043d286c8a84b0fbc1af810107720edc2688af704c2379c06b80b9284650942ac804ea84b035c080835f0172379c1f783b9076e134457b88bb04c20054a11804f0faa1fe45a45423828e05040c787a503f5508647888f31949507e47888f311fa507c6524a098e0a2822a0fc3ef06be13245c883b7020604041348fa104ce28e401c855b117626543ea87710eda184ca0f847508da11dc23c817312ce111c81482cca83f0fbc6d68ddf02e6019407082cd073a20d43de8240a83b302c6138f19199126562648934861b1dac4ca4251869a23aa101c203061a0b64128541b86ca0d8c53d5419863a0d5aa0bc3f51b6150560708396a82709841dc54118e1e1b7aa00c48108fe01aa92ad2550df54ff63238e3124ab1bdc0b385bb00d50946128925504554fee41f8af91ad54fe627293f59b920de29f7c3fd07f6012a7eec47b1fb94fae40c86bb07f6242a9f4c7050a4642fc89653d184c236440818cf31a9637825acd1e91aea2d625dcc2f1059d04b61df92ad25f60ee47a487dd0ab62b0c083855918e61f5c3ef860b0c220ed425f8c5f172231240968c9927a2328449f8bb90fee24dc64f8bfb19460cfc7808ea71f4e4d929e8cc5f077e0f641f18c1717f62004116821515a60e640938294825b317c1df8941128a24ec65083d907c6305c5fd822d042a2b4c14a8131025a049c3d4839d05e24ed297dc36b06d22e843ee855b15854ab626792cea3cb07b42688103039d3e1611787c69bfb21c43fb90a70fae4be4107883e958b366c6b84487867e46e21e9c22d07290f1e3eb90ab0fb104569fa864b0c922b0c4768ac5022a2b746df8487193e3e141e983bf078e30c425f83b5076e09645fd83dd07ce305c5ee80e507550f4e47e89011f1e12fc13393eb07690f1e1df864b0c922b0c47683c707a60f4460b8bdd17f603946784487928e2b1208acac5022a251c64f41159f1e2b142438ca30c8e325c08a864b0c922b0c6fe8fbb280137f662488ed10aa326c4a48c990e1235c47768449182e0fac11a8394974b012c2cb4ac59bfa251464f8f851f1e2e9456e8a131b7e2b127c2c64b0c922b0c3f087ef19362fec11792fa974b192c3248ac304ce37f44a28c9f090e328c62f8115189211444898fd11082215464e9079193620d43ee91af23c92b162438ca318be2e94480868b0c9619245618f8f04ce37f44a28c9f0efe045462484510c8e325c5d58b6711da2b7c56b8ae3154e260c4c092ad0fba2b14639855d1e5a17dc9f8849909ce139421481a7066e054c8ad4ac58c96192456182671bfa251464f84871946317c08a8c4908a223b45628f851f194ab67c7826708a2223c83c88451f56209c19f82a117f64fa410a4f8591da0ed4325927d0fba24d42bd8797204a04a433f4ac584ce24bc26887dd0ab22b126fecc5f174a121c65181151892114447e864b0c922b0c3238c971932259c6b88dfd15ba36fc4808f8f19ce099c7064dfd8fbe4fbc6fe4ba58c96192456183d907c6305c5fd822d25592b160088af7099e0c94618821524f64fa45fd4661858a0042243d41127ea19842438c9b174a327c3f08115189223f4325864915862b1460b92ad1f1e099c7c2890127a20394916838f27f54f464768399127648927c2cac715a2277c4c08f84a55b23b49fc4f859892192c3248ac30c8e23b410a8f8508924ab41cd866912460bcc686893b059e02240429053064a1ddc49a4f858c96192456188ed042a0a842138499093630c41da83ed07de2fec5ee833f12762bd464c4ac5958623b47c28ac504294176403855c958b0a841ec87e108963e1447e88ed1f1e41741138bfb28260dec05d9415145e2b14480868b27fa126427381d1022e2f745cc8fef27a150565508983084e12641da8f8d1732409449a888f1a8e41e2a09cf8f11fa283c6e38983158e109c480849927fb0ed45cc893b16e941767c782a108961f847358a15141e349c4c187b3084e210c24c8c9d20f24fcc7c682c5126a072c5d04661890e326c5d28c9f0fc20454624864b0c922b0c10b820b0cc2305c9fe8c5f1cd6285469388f1194a41743d946618cc2504662f93fd927a4fd2330c64b0c922b0c1168bfb04623e0c104848719362e9464f87e1022a312447e88ed07c623c4652866112023e3c34593fb24060e341c983b50cfe3bf429c881aa7f723b449d8b75244a4912330c217158e2b446e189810cc2248c42087b28cc30cfc224838d072649ec3308c30a7f30efc1f2839901ca2f729f4c217045a))) (q (q (ReplayFast.packedGroup 6 0x984a1088f318e61a9ca278c5f1e3e15b426883bd0386040c5ee80cd25f515b64798c731e3e513c62f86a704c209b4a10856d077a0ed45cc8bdd020e033405792fba5d6327c3f68901158e371c1bd84490896377c62448cb8c2e24d22b6c8f3289e317c1309421093213242678c492426112c45d86a711e64bac3ee87d7193e152c3ef87fb1202326c5638acd15a2148c6e18a4f13021ec42b688cb09c93c7e479944f18be1a9c130942106d60da41b38ac31892112c9758c9f0fda514c4808ca3158e2b346e38a4f06f603345ee83f928ae3c7c26792fb1176004a78fc26125d6327c1dd8daf0fba1f5c2a587fb1276326c78f8c98a8af1344a2ac10307754bae45392eaa8a71a9c47987ed12022b1c6cd92f51fa2341464b8c9d20f22104a28c5c31069513e3538261284223cc6c880271892513445390791b5e327c081893d17ba328c06688451d5151363eb88010ff624f44a48c9f1936328c9668c98a89703345b654498d561a9c5ec544788c2139aa22c3f9009e050aa21cebd0fb151063fd87d8a83312cc2204e739dfa395a030c8f111e601846524dbd8a2616842884d25801e004c53d4ac98c360734196801088d712f457b835f07d612ec7a483b887cb22d44598f48824b22a44558f4880c3018426881a5024a0d7c47988fd17ba2c745b3820700962fec1f28ca3127a317c23583bd049234943a681c70ede1dcc6d98b751932325c6248ac91272327a564c1df07ce1fbc19f8dbd1592240424e8e729a4b2f741f388fd127224d464f893b111e1f4c3e787ef16ea32644778901022a2b343668f232462187c315859d18e511ae49e8c5f17ba13441038bfb07ce2d9c58e81a506be23f407981cb038624e449a8db3193e24ec4478c4911de1fbc19f8b751932045448081df1b7a32145668acf15a2127479189bb130248c4468811d05c6032c83143e580c213444798207024a0d7c1f28c5f1b260fac08281bd076a099c01c846b089211fc236894711e62f745fd83e711fa327c3f7894916ea32644808ac71b36244c7e88d711082327464b8a038b864cda235c4fd128e506417a839487cb23cc03084d1040e2fec0928bdd06be23f423583e50e9a071c3b7877316ea326464b81df0e121e3c5448d9b1b4e245462484491b7111ae479888f114e41e464f87ef108a0cfc7d588d10892114455b8c491546280c21f43e580c2134449a420786be0fb47d04061824a0d7c47982071bce018424c84c9099e11ac5ee8b1d17562d9c62f8c4924260f942fb893b19465104a21855918e6349479654439176510c3ef87d4a88724043558d9ca88311445638ad11b36277c4c08da726ca0b7421384e509ce06142ee830503a6345aa1fc33f1f5511ae03084cf099212641038de7024a23cc47e8bdd18be2dd464c83e51bb22fec6de846b193d484e009800f00222b0a235c3e511e6312424c892f1272328c2289143158a28cc5188c971b7e366c4ef89011b4e10a43ef87030e3205349eb9251190901861af8207076e0fb41df83bd0492379c09288f308d609a451c88bb0eda2654a1b8c491276251464e8bdd18be2fec6518c9f108a11443f7833f26ca2b7457189f11b7e260413e8061120111ae1af8207076e0fb41df83bd1bce04941b988f308d6484a739cacd159e2b443858da5151e260413b87931ce6418a235c74d049223f41348a390bee22ec3b88bdd163a2eac5b38c5f17f62dd464c8c9703be50fc4868939193e36f43f7833f12022b245668ad10e161c1c6d2898104ee13b4739846b131a127c24e8cfaa87f326462f8ca30e1250f4564521386be081c1de8269242628e2a1ec7df0fe62f04639543b889e418a6dec6b10fde36f42434ac588a2450c5628a30a873067c0754359853a0a6c17a8358a86f22dc49a543586be0fb4790543380d614fc33a543195062452a16cf7901d650960328240a83f366c7dd51d9937a2b8a6b3c3e70082359a6ffc7d704d22f02692c7df06be1f9c3f98c9b17f60fb49dd47a38c161572103c125020e02cc7a1412d86aa3e1a092c35f11e60fbca0f9421284a1e8c0818daf285e4764103808304ce1f5c1da87dd0fbe12fc2ac860b0c2e184462f8c73025a049418c8c9b1a4a3676a168c849a4b1a9c4808ac71b86356c10b8398863308d41cc412591e6312405d80e101ca04ac0928171190a1a9c18c893b0f52328c3818d9c863323cc6428dff192e240437e8ac70e063492103c7a3020650941af83ef284250bc8ec8daf11e6507c624810f09fe156c18c87d50fba02ec07287df04920ecc1308bfb040e317c1f189350eda1dc46ff8c96840f136c49a88f3190a17dc5b38bab163a23f43a6876d0ee232646708c970e0a196c5328d791b0a277454486db22ca1b643c5878f02ae05642e781e113a6275452a8d15131a16bc1538219040d50be13484cf07690c66a1087a3020636bc3ee8261063136be45d88bd1e910c663d194210fba0ecc49a835f07de507ca1087a302061f543ee83b304d250948ec83190032184c6d790a3169136be3b8876d0c2618341af8e1100321d0c1cc83971692482ca0043198bee1f7c4798bfb16ce2eac624810f06e623f462f942d07c6321449a874d0eda1dc418c8c9919c2325c24f849d12021c146ff8991158e26ac50086db22ca0564068431991e632141f185f704922d9c5d58c4906e6) (ReplayFast.packedGroup 6 0xf74a1084d10ee6072c64b8f8d127a317c19f85a304ee09243ee83bd0a160dac5b245a391e60cd464f81851936210c64e945f108220d42d0885900c2305c16d8bfb044e1d34a338c990fde0f745d58b1d13de36946e18dc714022b343da837d06f24f7436c86e112024eb432a8187135244ea0c2c33510821d3447994671932517c64f942100c2305c47e81851946211464e88350b42184c75a826914721dcc0e581c7192e259c3848db70db231244e88ae11dd906163d5946728be23cc16d8bfb193e1fbc0c287f90fae09a41338a09281d0616486833510821d34479946719320b6c5fd8c9f0fde50840308c1707ba2d9c5d58b1d18e6339c3158901158e2b3c5688dc7151e260476a87930e0606142ee893d1246317c224833f1ae639c40eb84e51cce015c18b8aad132e224c43243358e9a23cca338c9928be0b6c5fd8c9f0fde50840308c1707ba51a455c85a319460cd44808ac71b863b2c64d8ce304d224f43eb8c5f0ff24ffa671c8f300c2305c16d8bfb193e1fbc1ee94210e9a168c651833512022b1c6e18ecb193651a455c94671932517c6718115201e31cca0787731e222822671c8f300c2305c16d8bfb193e1fbc1ee94210e9a168c651833512022b1c6e18ecb193651a455c94671932517c6718c73201f18ac68d900e99c71fe4477836b24f91ac61b583691665168ea348add11e6519c64c942100c2305c8aa944c866b23cc0308c1705b62fec345946711fa3384673811528c6326c11383dd193e1fbc3d98a9f14320de4224837d030e02ec4fb8c990d62338ca348ab914fe50845b38bab163a467433c8c970e063e0c36c86db05aa05340518ddf01a631244d389ab02ae25d419a85a3221a265aa34d46711e60b6c5fd8c9f0fde018460b83dd11fa3d6c6df89010d16339c670811528c63b2c64d544d9d5e244c7dd8c490892325c1b38fe10ee2484a8aac90d28ce517c47982db17f6327c3f7942100c2305c1ee88fd0112021413484cf0eee259c8aa8901158e366c7578913189211241b38b911bbe0ef41fa816f020d4556267826911fa3a9467083f5022a50bc8aa836b289a2d92a33d45f11e60b6c5fd8c9f0fde50840308c1707ba2d9c5d5877f28ca519c3b69213060609a449d89491946317c230833f1d6a341478b8b6d15ba2b7c5718dbf1e4626044808d1b09ca13b42fe8181022e06ac8ad4eb59082211442a8c9d19361e8441a87d70a163ad2a33c935132a24ec4a484991892328c62f90af08ae28c46cd89df1a0a3f44213884122923272a32c4d10ede24d2a2fc8f305b62fec64f87ef00c2305ca10888f20f2517c49d89491946317ca30c8451e2d517e4798c9f284222f445d9213034a41e444782db17f61fbc0308c1707ba2d9c5d58b1d11fa3264a2f893d19462114a3089010d163a946708f77022a339c1b3946318922d6464d54638ff24c1aa30cac7159a366c7918fd723820cd2a2fd42111e622f445d921309a2327c83c888f05b62fec3f78061182e0f7447e8c5f1ae648ac64d8a0924630da41338f8d076a040c20d4a098ff20b6c03088f31412432c64b853122e201fa915d1e9108648aa504c7f9141135ce64c87ef18e6339c31589011ae648c2a2ec1c706ce111c7f082f10599516e1508367088d28264798c9905b62fec0308c1707ba23f486585130a7a32146708a08a8b33024817cbeb19aa40bc65e532b8e1e3912911c4571d5e48764ed8428a2cf0da403f49cb9426272a796c14d1bbd39ae38285529b7b0fd41dd4d9181760dec6e9811c91ff115c7e8456d84ba0ef227fc4cf09a2004a1ecc67b1f8203a216dc3d9284223cc130856d190a045447f836b06d20d9c9758ac31892327c27f945318e636f42a5855b0a0a0b6c9098d4b099e4b3ca2687d70e9a1fec64d8d9117ba0fe41dd8e6b19321ddc3158f2d0e061cc48c48ca29e5b19f409586749cd71e649954d918fda2d9c5d58b1d021e0f7c7968107158e2b346c88dc7149e317c73792230896487473542db91fe0da4a1083d90ada23cc1b58ac31b7a141413092eb193e514c63987ed06ce3124642811511fa0694268944f17ba0f7c7968ac7159a2b3c6e18dc715463c8c5478e6f05b624d43a6876f19321b3c86a87030ce90b6e282850b0fda23cc5b38bab163a223c83c87cd22ce516c64d8dd10f8e210410b8827104a233c1bc82db28b1516e4218d4726363ac44679459855e17e468b4dbda8420f642b688f304c223fc9758c9f06d20dac561945318e61fb4642811526b21e843ee8c9b193a223c45d88bd1086484ca278bdd07be3cb45638dc3154639fc6de8824a8a7201c2ab8cf2a89f0fe4a2b544d8d16133c45e92cf0fba155c2828ce726571e5c33a4d9d900e1a9a47fc3d911e636722b6c06111e6305a1ecc8f300c2305ca1088f30ada0efc47f83d907be098462f8bdd1b22515c9e88daf100e51346394f0b86960a522b6d42111e609842b688070d4e4cac45e921309a23c2c1de8f8d06d633cc2ab8ac29e175084479856d04c2201c353932b117a484c26888a7193e41e40798103020a2f7406687d90aae2b0c1b48e2518be4bec65180cd0d5623cc49d8c991e263c2c4da8c9b1af208bc88e865ca7b721145b6532b84c215b440387d6a5f721149954f0b8d563c4c9cb89bb19462b3c49c8f0b193d3c7e268810507791a9e45d93da8adb)) (q (ReplayFast.packedGroup 6 0x30946369073181153162a28549002e2da2a61c58b0bd21522a60c06700d2124aa5cc57b0a0a1512564cc6508c2307237cc6f9159252f4a5c8010a97f30ec47d8c9ea97b07340e28e30a9770cfc63254b9865a52e42bd9050a9731be41968019296f157482854afa02e52bc66354b591f230da6fcc6af1bf14f0e76a806111f230f2564c6f900324f0c56487bf296a00440b681cd0dfa3d8c2dd9496a96b0db419494b385860852a56c4cb099a0042564d3c30df2006424885450af652b40e68ac920a20042a57cccf10863352a56c6fd02da52b29e1c6f927861fe4a5754b1865a0c9441b54af8df24f0c2bd8491278a52b6008832d20a1528e49886fca92b260424353c3803215142a087bf00ce178c9e193c5839a071437e53c3802a004457b8171064a1bfc47682149b33134426780108df336649e194a3292a163c2bd8087011213643238087002a19e4a558dd7278a185437c54ab832205c2a4ac0871b320224a5184d92786191ca4a87bf2955339e6738c7f19421a5465d54ab86d2022404380151fea099c10a93c5059e01940b886f92953184430a8dd6a92b021c6cc8089294613649e18647003200542a180670bc605c4a4a54a3a786191c3b886f70c221854a5154a78b1e19e2a52d49b28bd528e32394998fba084447753c380324f0ca4c85b3292d52860a38149032e03baa4fcc5318d2308465c911717cd526e25f8966a9334f0c6cc8089010e5264a4d84d8a93b50041f58394a9370da43df808900323fd43fc82670a82085403482cea9334f0c6cc808700320054a49817100ce525e3fc8540a8f351e464553c39b3202240438491002a00642a3806702e2524c26c85450af64f0c37e5495a78a1be2a49c7710df936661b68eeb1b321fd4a495077a0ee2402a49cd99003252463ff85449b330db47758d98a91f101c1e9548d880e0e52a45ccdd19461d6465e51d5a3aa326aa42ccd7193e1d6465c4d999b321fdc6cc80192907200c2a25477997e32543468ca4a8db12cc4b153ffa8ee32926ccc36d1dd64ffc6cc861729054d169a28cd29b3336643fc946ca8ef32fc34b8c94a68b33346489345197551b63df836d00321504a3685e30dfa10ec3e782149b334ffc6cc925108765214308861528ed52260308cd8a90f32843ac8cbaa90b3664928843b0c8e4ffc37b86170c3651de1b69477284208526ccd3ff003215142bd8d992907186ca385481924611cc4b2547fa72e2f8aa38c7dd2843099c7cd4d998a264ffc24880190a8a151c2c7855f262617a42fb87df28e250844478d990f5213d44af4d9981e2338480b947328f651fc6cc88f7192951fe47b90369b333664a3ec4b31f3547563ac8cb49b332a746938dc31b0a2b7c55b86591b32233c8f0871923aa318aa3dc8f719ad51e638c8cb4a8ef08243ee4e7f9942326c64f8e7f19394ffea3787f727fd51d6a3a947717b61a6464454778d1a1a4c5f05475993232143528bdca8e732646428c9f268a3272a38d4710b66502aa38c6fd085e248aa37c4c928bd51b63df836d003215042f185e90dfa187421d946b8fa20852a34cd0512223174a33c71918c5517e030944d987a23ec650543d80c2308a9ffc771003224bc9ff94218dee191c2a385450bd215ec30e53ff86da3bac24853dd88fa01aa9d6c5e90a814d76030913885c30d848a9418b91a2233c48989110c4e062c1708724a5ef01ac2dd902aa4db4c3493652998392070c223520f8652135a8e9c1c3015e04328d2c14b2012013a8aac80b1bd144ee326935ca21b08ec1ff839c836b07543c781b5024134960088d24a13b0d4c400829ca01f0d8497b4f8f8c8e49447b186fe9dab018466d4eb580d65004a0a49fb845a27ea752c8b1126935ce7db88ce99c723bc1b1836500792b6612d944095a31f543ee87fb04d52ab63fd822f1a9928ae2898f18941308dc1ce486583ba077c8d244b1945612c22d1c7fb0fad0cd60a9909c80c301847c742db865209aa0c2c4910b3104562918ad880c323cc030942105b6305c58e8bab17f60f740c288c1114e0cd43a6894718be24e44a28ca3193211842d18c9b0fea1f5c3ea82690c2e484c3b98c970e12391456e8ad715c2284c6df89dd151e39c41bd86d9022a24043c587f30b9e17e48e9411591fa1a2c6738ce1022a4c1a2d1c8f300c2305ca108185128e317c16d8bfb1272328c230894507ba23f43f48227168627ac50a8dc71426212c6938ac715ba32743da8901122a144c3458ce71d4a3384381927f022a036433b433591e650840c288a7126a133c2689213128a32644a38c5f132a312449c8ca305b62fec0308c1707ba50f419a8c9b044e27ac4258d89108232743848ff5192d0cd647982db17f650840c288a7126a133c2689213287a018460b8995189224e46518457128e317c24c894507ba1fd4a0787d519ce156c4808ac715a2366c4c08d0509ca210494c418591e6508416d8bfb00c2305c1ee8c9f0fde517ca338185126a265424c84cf097e1344624920f18be112c519833f27f236fc11389011936503c6734185a8ce517c4798c9f05b6508403088fd066a21040c28c9b10aa210c6518c9d106e20d430985a30eee484c2e18269099e24f4162808106d60ef41da86558202106a2d1c8f3066a327c0c28c9b10863274a2f8841106a21546518061182e0b6c5fd82270fde) (q (ReplayFast.packedGroup 6 0x144c3ef95432aa2130c2608ff3116e0044aa5555190065542aaac4572aa73bb44ed8426aaa31cc43938966aa9f407c03f554d88ae11446084ff39fe643f4aa5cf09001e006c9a38a2caa8b12446a980170c9a54d2aa1c6f90ffe495aa97cc4f1b4e319292bc5ef2a8a15228dac6f90bde47b48da86470e4e54bcaa181cd0ef6022430d84d924ae23baaa4d401072d551e8f687dcaa5b0184a965543aa86200c37c85ef236a551632391b70a86005ca9a5543aa5e535aaa0c3290fb954fe04484d8aa5f24c4a974ac3a95e24445618add14623d6c3d88c4f186e31946618ef3180154f60308f6aaa5f46d432386f92a5e005ca9cc5072a6954be8da86472a661be439887270bde150ca9788032a7154ee1b4836b010554e6a9c84bf28bd2b0ea578ac2aa73134c3ff949aaa6f54cc7b1800f2a6b21843805533810e07147b18700aa5f1be48da87310e4e130440187ff12cd54b66628cd9268e334a8e7c329065a1f728dac6f90bde12446a985491006535c00b88610c9a24c43804ac39b86366c48891ce90c306540e281708df31be456191b510c252c4a968537297a54cca8f80832a5d54ce3238e312a6310e4477552d90c21fe4a9681cd15862184a5894ef106a186ca97552d958621848da952d2a4f1fe4a775525a61a0e6a430d5332a6252f48da88612a4e547c56186f92a4a14bc59555258c8e46dca9286feaa6724c4430d1b515861be489d8d2916561be456191b51a5244ec4305531a36a2b0c37c8491278a4ce4a969531106a186c00985450106200c9ae5531865a33dc040552d8dfa549621d883ca36b46d4a9285370df252f456194b12a5a37eca97c7f729c154b6a588e311ff605c40329325106e24bc53d88f10fee29f2a92cac3236a52c437c9525039a37ec00994a7101a0734a705525958646d4a5886f92276529c406952125263fee3278ffb001d54860e2807f0c9e1beaa53d4ef2a4215028dad5270df22b0ca9294bd0c8e54a4a96800f24a2186ca5594a7236954b6a9386f915865494a5e952d0c8e54bc297808329ee29eaa97d1b70dfe05c40329336aa5b549c37c8ac32a4a52f43238d0b15ee004ca95c00f007a1e828dad1b5106954a632386f70df646dca5594a6aa4f52c4561552589224f1457e95251c7a37ec37b55258922004c2a3952180d24cda57ec32d10692b0e56187f72a422bf2a91cd2929c61bdaa90d46f29ad547e0078613267154761b39376a673193c99c48ff98aa333466c8cd311fe308aa8dd4011da30d94768551998b23374613950b1d5d545e422809695fb2b0c3fb8afcaa2b22fc5d04afd95fa535aa84d4f9192944968928c26a9df178c2838540a9bf52240308ceda9de33344228cd295fb2bf437c84c1097e5424a6f8cecaa2750041cd54df9c7a33949634cedaa12537c3b88cecaa2310a462a550f81be0374247830100d52bf656187f715f953e6641868f19492bf6a7c94d68227044c57e5459a8b23202a86cc51108a314aa85ccd1108a335aa7cc6f929f2191c49894dea9f324c4a7c5509810e3d8c9e25505889610a29a2c06126890ea60a183a9029553e637c94f92a0a193432794cf00fe134aa82c6fb0dee07147b195018112134aa7ccac30f7e1be426894df11da1934327803b006e00e4a7183b90dfa52ac0b880670326063c2a091970736163c40881430835537e47786fb0dee02d4a714ac39586537c7c784391dd553de47b9212a9c73d8c2838082a9bf2b0ca5e864729be248c7c794ab09de46742c791b70dee24c43cc950109a9537e56194df29ee53e4a718f9aaa0302243bd54e3a97a12eca80950512b61d9ca7155058a261f7ca82858f29ae1afc4028dc4aa0f0d7c1cc5505aa0252f43bd86170c36144ca6b83f709ea1f7c40188050fba013c1d981491b89540e88c8c0e9bf331e46608c01196a025c6614dc59b8a23dc6398c9b17f6328c64f8c9917ba010480b87b10c5637e26e2cca5197e320c5f68cd71816532431586951b8a43c2a80c64729ae200c8db86f6a9ff191c37e94ab0cf153f61f58b48a9f725649e154f9a9ee537c4ac94d6a9ef537c56194bd09aa022419683290fba53d62bd94f0a9e70f8442593b0a9e314142ae54ef80c231549118c22a9bf24c4a6f54ed88c23a72a75cc21183a304c5f78c1b18221ebc5e854e5880a0e5aa6fcac31f1e0714a5586470dee178c28394a70a85533612183009587533456186f929be53947cd54e9900a4b0aa72d4e506ce4ddca4154e78d423262a72d4df29ad538e692800f11e244e2a70c00f26b9537e24893c509925374676d29519cb23ec9094b6996d230f41e08c6a96d333946764ac389224f1437c94cd15862da426a94d9929e535aa51c35f1c212da624893c529ba2da4a514ac389224f143ef8ac309b21354a6c94c51006535aa6cc4910dfe23b4326864f007200eca6c4ac3892253742898b69158553763b890358dee38f6326864f01052b0ea4986fd0026003c7848769157a2b0c90f8a5d145a1a3438c8e3d20692da6009800f16d2151aa39c8f728e5536e6648c951906337466b8d87197d536627883b8a9af0184a6b8cdaa95702a4a5554d791ee3282a6acadf26c9534e6709345a68a3362a68c0af020e52ac0a554cf8c9a193c04054cd86520cb4a5c87dca39f331c66791cf19a9532e80b8912a99340dc66e54c798ae) (ReplayFast.packedGroup 6 0x3284648869317d10c3e3488c850d3e2f6a15ac42b08520c3c15a55cb982a4bfc60d516f8ee6021c3df8f630dee23b4323864f126a01fc3fc87cf0a820854034916eaa4f11846215345a27223d494a458b8b16191c9a294919a161be4ae553458b16191c37c8f8f11de54b405a933f8ee253d499f458b890a4d143b494910c9e162ca9386fc8b1705c4033818f0a82163c2c587a8a68b121437c93452566572ea7a95b6a68b338428987f5268956ce4768263077956ae4769053299d5246a488484ab0f425c5d9557599321c6464254a7a9de529cae28010a9231fe4a7785410dfe019cad9529dab0e30ba242d29d2af212143278647292201fca6b84910df21dcc37e81c32b5552eea5d8c00a923535c94e84850c8e1244abc864f0a8e019c0b886fd29721dc499fc92d246f2e848288b64890b4a74abc9491267e021c8af8f630b7646dc49184850b1e162caba89650ed648dc37d5575a53a55e499f915f010e3d8c2dd91ed0df256da99fd33f2aea535aae4c0a7007156b647d8c3cab0f126c62e533fab0e4a74abc94910df23fd4ad6933f103654a42bd95b70ef5561ea6b929d2af2561c3b88f630dfe248cadac1932b673d1c477529da53a56d432384912b6620d2ad8c76b2b61571e1ff8398ab8b20d4193883caaeb55d43b4957f0dee1bec2c7858b09221ea40dd9528ab8722e441d55c1ab320202adfcb37028e102c0fd55b5a53a4cfcada55bd98a63bb461042bb91720aec41b516786d6459aaddc8551d5d4cfe4038ff52b5a46dc2a1957f106a4cfc03388b5038e55daadcd4d72b6f56dc75255b5a53a524440d857b2b6a535cadbcff50ee624b43d0883706462e82adad29d0df23a94a6b55b39162535aad6cff51aa6151c2488069107a457c3309336a53b524437c8513253a191c6a985470922019cad655b18dfa1ea40dd8170ab5b193c32395ad2b3e56be3b494d6ab5b1bf4856817100fe56ae7c6945eab5322f412f87dcab4f22f492b87dcaa5b24d4ad086f6a53b524437c952d253a535aad2c237072955c65b4943ca53b4a742f788070a854a76ad295712b461da43b8858f0aba54f42a188bd04be01a4828896705a24a72ad2c8070a8954b6a9694d6ab1355c47c795890cf1568630a8f62aa5b524440d858f0a261f7cad095a30e0654b2ad1d5711f1e19e43b994aaab43144c6a984910dee1da4acfcce1268910964ef8424ab3b310c2538c28ab37115c21555998cc220daacbc2bf1079564e0b0816b2b2601aa32ac3bd076a195401c55958dee562437f5593a1fa01faac8d4ab07355246a4887ff236e40a2ac7c8ed077a0ed41f79248ab1b23dc64e558b9f1e4674ac4c1c72955561e37b957109211a6e5ee869b17b1561613483bca5b7052c5a692db028d53266648cd119ba532467c8e76a9235244a6b558391f230faac0cc55198a333463f8c0719b231ac611884b1c6d55fe8db85430bde1bdaabecc57094231b2ab3cc510942319aa48d5670c8e5242abdc227184955e63988d52aaef003c0b855758e4e354aab9c015048155c637b9529010e3d8aab3c6f90ffe229c8db85430a8a24d40338069267e23a43b9877102e2005400782d1065e495e134945ea0cb54bc48a8e771ee924ce8328c1a8df324cc37c92570c9a54cc2838f352ace3e6aab1c403072d51be40185488df351bc3fb86f8885b132c25c835b085a23ba37cc6f90bde51bc4018542aa3b0d84ab1546fa8de24cc32692572a66141cab3951d278555be192831f060155b66488ccd18fe334c6508cd90d1e4d0aab3c64d2ace54c296ec4c506ce4b7292bc5070c9a20f4a588cf708761c040e69256aad7144c3ef952caad31ec46938dc315be2adc4688cd51cee332aab3c4cb0ee2004aaaec2c1107954c6a988700aa670734a99546f92665574a3793c32acb191c79a556386da090aab0cca32abf23ec61f546fa8de24caa92c3612a49557637c94611aa52bf661c8845187510b621b842d060124ce57e87f712654d7600c95351bf6073400949339266535a7f9c8f7189124ce7f98afd0df224cc3fb935caaa75534aa949338dca24cc41a549d98aa3bb4611535d8df23fcca9a949d0c8e517ca5884d111de54ec1b5935caa6b1934a9a555b91de407c1b2807eaa6b005c2e19534aab332fc64a8c2718de3ca45f655398e5a01aa7f9cafd0fee535c4988ff2aa1b5564a8689109fe71be47f980170c9a54e2aacceed2aaf30844bd8c1eaaa30e6c1ca83ef01d5552e0cf81a107353fce57e8ff30fee535aa9fc0872a7d550e1f695069fe752747f99542aa8b500488655438c8e1be49e987310e4e2bf43df87f711de259c26084f309de0c0410982d29fe71be457e949d0c8e3fcc3df93d30e621ccc4a386472a66134c0448325063e3d8c1808701091e3ebc0b84ff3899e3fcaa9bcf470e01527657e86f928c31fe470e46ab86be5272348c6ab0d222f728dacc0719a6308ca308c6a9ff30fbca834ff3aa6e54ec4774afd8df246d47f981cd0dca2bf47fc8cf724af186c0094ff9a36a1be47f986e515fa073492b93d31ff21c9c2f785130fbe150c3ff95431fea1deaaa1c731039a1c0c3b8954aa4af354c00c8dfb00253fce37c92572a8a1c9c3988ff32a86200c4ae4ff9857e3fe400855439026535aa7ec35f29f93fce37c91b524ae551429793d30e62162c2f791ed0e06)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x186c45f54eb9206562252bc7670ed6004a348d617003a141c32686ff02ce457cb07874d0316569c37c961d249a58643b8801314ae20143fb85050a26200ca5787df29ce013c45e87dd12062414477826926520d84a75869128d332046498c09198e32f43c48bea8d2351a456e8f5b14d21ec434895cd28fe322a52bc5050a6e14cc477806b0866295cb09561dab4e250cb0cd6190039586e61a8719185d501e6678c811926331ca038cbcab7356e465b56198c9a5852a39d4db29ce51cab0bc01d2b4e19344a096159e6a3e6ab09c2b911de10cca8e830106420c743ee561198f6300c64e8c1f191a2f94b05800aac1f1ff4ad3560b8d1e1a4c5ec560998f2322c3548be2ab4f0074ad385070c9a1bdaac8cb132b21580e20d83b6ab4f0074283864d22be1414a6b87712b4e004a52bc345125a295aa5cc843280f224475153e586460c9c3ee52c7982a089c5fc5269924614cca035215983e32346338cb71e262f92818d5a910353d06986843e868f11bc15c834699d709741974a5785724b1c1804a0799d60f341e88bf488e723e461c418b8c9a457c96095c5002500762398485003a062c69a88ee8317121400e84732c1243ac37f843311dd0076b0494b908e6121490a86f912460074a91960306da4f9200ec51321d64ce48af801d0ee2062c1b68f410021062e3ef8a5d14ae2a1449f801b108a1fdc8188d2715be3414934401d8ffa2ef487593390a261f7c3688a5d003a281c542801b14f6224442287f72062200c40292d11a4e370c52d8a250ca62b7c55b80970315582624294b908e65824b0586ff2c1b20f421e88eeac17200c8db56098fee52e27d9c36d1f65581e21a883cabf30db4afc56058ee60dbc0b792e12a3d580e37b86fb0bc6059c035560182da111aafac36f11dd55ee30b861b0fb9530e1b694b304ca0042a5cc47329021212a41c2bd0429520679a945ea8d723bc9b1c36d2bfd11ce32392d108e53c0e4228f031fa14b463fb9482a58f0a141974fcbaaf63022239c64728d6151c03494b90922530c2a2864f11da121490a86f90ffe201c1238fcb124611cc968948126c64c4c53e803b0caa23d49635363abee193caff95f50ece4d8a968c6470a8e01a490a8545100e091c3ff94b90922193c24286f92b6e4b4452b8a2d16ca006c5128a5d1562223c9154fcb9f96535aaffc081010601fca8a4fcba8d6191c2a380690a8a201c3ff94b90922121437c85130fbe56dcacf88ed1f95529e66a889119b951ae32792930c8e1fe4a7787bf090a1be498992d129ad5186a308c8ea6c74d8c47686fd0c3a10d4a35536391da1f3c30d8215086a1bf2968c8ed294e4b447de93f329654b464769363088e085437892d0abfb11847e853f191da4fc2afdcccb18ce4d5c60155f98592111a90ac485242a57ce3238f1ca42b12141b086f9242a17bc6a98e1d261a1efc4068db907360e54aa5816f01d60fbca2f53f18022095ca595215a7e215144019214ab731c6464654a782da1dcca535215a7e215142428a270ffe48544ae93f10a8a1ffc2428a27242a52e437c85132b6e567a90ad3f10a8a201c3ff854700d2019c2428a270df257cc99c83610fbe56e4afc95fb08da10fc90a8081059948561b0846d087e4ce41059214abf71ffc4af55f98a8e01a47e5c9491f9556e637c94b92b7157de0b6876b0df94fc63fb93f0a6c710d416194a729264d8a9f8c7bf090a1be4af99339144e0d8487787f90ff615040338069242a4fc43df90ef12bd52cea598010abeb48dcad59514a7e31f7c7e58966a6c71dcc0084fcba6721da49f886fd1d4a24d4967816d111e004489e8f09178a297400d82cd067e21147e5843ea42b0d84236921526c557ce1b085e309224c343df843f1b7254940b7874705820af4a7155f18c8e565433c55efab6a041a816c089205957b613483b4abd730ec5f890af185557a632395951f1e3d8c04394aa890b12143fb8803236e150c2a285ef0c8e56544818678aaa333e43d84e6990aa39a2a73d0b718e6539c642551baaea328aa30ccd50e3232e26b9c39b072a1024075458b91da1bfc8af8f46890b12142c58d730e625182a89c4892aa135cea6b84850fea162c3fc8e1d0e4e19cc2f787030f7e1be43ef89672a36339c0308c5519b2334c63f8cbb2a26333447f862b1846211456f91891e461d346b9551b9d4a22c45a85513aa36544c1b18a7cabcf251c63555e5922a55346078e451885549eaa69527181d578e0818f48abc324544888f75108a314c6d38c68aaa30d7c7a1864f2aa11ac635888ee8d3f0ed409483bc8d371a6c900869f18e5577e35c9326abbb28e47a483baabb7211446855d9815e00e295ed2bd1841575e5288abea22b445462c55d598ae313438c8c46ab6b072cada458b8b16535aa43d48719b5574e62c8cdd18de542c9b255b583861bf297fc18f1e8d4b062e092c0868f0d1c18052bf8b824afa959c35f07da0e528b7c5c10ece1bda348cc5d18da4bfc631458b890a1be42c589230d224acc8b795b529231bec37f87711ec54cfe58986fea5675244348c58b12461be4327869125662c4c99f94a6aba323b41de8a392b6600eaa53c9352b421bf2959c647090a1be495987f9294d1a4624286f90d21573e5ed8bf921863172ae6cc89183639b45f0458b890a1be42c586918ee63a948b7430f861e) (ReplayFast.packedGroup 6 0x1112b4cc3250881262e37b898b0df9487e15c843e914b004c90f483b9fbe229441d569787fe08dc14a56958c8e19d2b49cba70a4647fab48cc730eb231daa28c09501221e522a6c3690a9948f6826864728a229f44368fdf0b864f4c91e568fa80a59d290dceb119f2486ab46c0830b8d5a2e4888eaf2ba95a2645196890021280e00c8a02ad132294acc56878b862be2903cc451b4e316a540cabd0e322a0275ac36f1d6a481c007526d86c249b4035568587c24502a28d04d28a229f2826c36d20995a0e1b78eb4a7fb4f4c9fe568186c24c34b3a567f90d616ec31d85390e5e17d2b3ec091012613aa89ec00f22794f76b3a8fdd27b959ee9018922aceb110421f81672ce959e626d8960acef17743d85675858201aab39cd1f24a959c62dd85f4a6c30ce49b0556b8c8e1ad4ab54ddd85de3772b37d66d11da599ab36cdc31b364e52b35d2b50d7a454ab34c2272691599e5518d9b1cee58346a05449a8922f6c3598c70accb11ac1db542980d250a2b31cc111d5e31b2b30c0df2569597eb2f823d1a3e453ab2fc2fb10de08d490185bb266d59766658cb72182233ab2dc8f91875596638081952329595e228943eacab1af46775653820200e2b28c68b19c233bc5ba47bd8f7a21c4984564f81c20e72677c64719dd59360ca87009a5b371c6cd8eaf1aba210469651b1ac824f4c8d8564b8c9e3c6ab13c64701ce589ab24c457084d591e1ee83e717a15916a029418ac872a8c412541986ce5062b20d3d31c6158eeb1d8c80ac7f171c99c563d82ce125ab1dcc710e3231da6fccdf929b958e621c85bd0e0158de26384c5002158d61b68447065e05b4008534b86de4d2ab19ca27047a347ab13d3d30cf9584e32686fb0dee059c2db806aac1b1c0c2d086f69d6b05bc694923908821c049e99539034217943a54d019a02020a219caf3086608fa200c4011d6944e60079138ab471934327807eaaf323b4223556d9a221d2a982c367260954e63949538a2bb457411f48a38b82228c41a4dbd896636f2ab5c7270ce955a633a867d01ca1b3a86ed23927a537e62de80829b8b16f40094ac380d2437237ccdb9088a0c94166448585f6125a219c2fb08850ec62018b48803b00742f784850fee200c1d893b90e621ccc3238805236e1ff438186f90a261f7c3808433215a37147528935120a250c44787cf077652bc5618c0919aa331c636833f2ad137162428803100a013c00e85ef27721ccc32387f7236e0ec43808433215a19cc3368543002e05c40dd81430e4e1cc49e987fd0df2144c6e28d1305e20bb4b134dc58ffa201440187f70fbe3712219c485003a17bc9dc86470fee200c47791b707621c042a180190e4e1cc49e991ed100a1ff438185130fbe583479a96132a3a10cc21e94af29d258bc180888f11760cc4a648b0b122255a46634b0b95ba2b7c7ad8f230f6237e2242c3b1003a17bc37c94d71d4a4b3c46f8935117656842428d1f0e62248449e8b0b2af2152400c864d2c5e201c16988ef06b60c04ad182429617535c1d886f9090a24f400e89210e62347c75289352b4222ec46f92cf0f7e1fe43fd8e1d06b60064b178b0a890b1be41d894d711be0074381956b0df20ec4a6b8ea5126a568445d88df259e007438185130ff258cc242853700c255b2b19c7f92c5e3874b18c647290158be326801302da1c02b16cf5b151558ae6358461184558a664496258eb23212256c4ad2229588647686eb24715876644862b18e156de98683611ae553d6509809aa8df08dc1cc4f41aa4a0d841778f40a7731fdca3752bf9932306c91d8be08dc7301466a8cc318a630845f3822707b636222a3d40508850ec62a383b1126e1b8a80ccbf9191a322c62e922b18291b8e2a3801d0bde1b8c1d8877129ea1dcc37c85471282587400e86e70e9a17bc38185130fbe19b439986732c42200c40295b70a86013ca578017002622f44a187dd22ae493412483232046050c95f90192c4a1ec280ccc4f1802331c63c8cc318ca30dc5f1901900824ee2b12ca9d1a4e2a3c56f89112c494afea57844308924afc3d8961f9936569e47d8c36a57f2a746938a8f15be246cb1243b18a8e00742f783b10e621b8eb10946e8763151c00e85ef2c4251bcad3902d003a17bcb1091ed2c3a151c37185130fbe19b433993d32c3e0064297880511de013c95f961729d21f741d883a5028e371295fd5a7003a4f4cb0f85472c3a1be468992bf05e20bb43bd81c12c4f588c4b15625997a32046518ebf19a9588e48284fcac3f007437386f92c3d58863fb8546ac3f1214a39923906de2c5ab0ec7fd0a8d586609a84fc8a8f151c282806129ae517c7b5960f917a455a699c47b1a65569e3cb801cab470d7ca2f558999f24d22a4bd22f15b91a465478ebe8a8f007437c84850bde1a44a4b85468d231b9c9e9872728e648e41b78690a8e70db415e84468d230204a9e8b16803b007400b864d0a0e51cc34886f6a9d70ff4af75469a8d23092a62c6bf264d51ce49186ff22be23bc2198b128d230074283818b2b4e193400b869128e61fdc40194912072019c2a489032b4551ce348960f003a141c0c594732b4d501ea57940719a951cea7594730a0e19343fb8803010a531437f54eba8e60214044877b0a6e193435b9588a8e7295ca7587f71006144ca3980f0a9d7193429b94eaac2f)) (q (ReplayFast.packedGroup 6 0x1949d5471b8e3649aa91ac361246949960099264ac9b1dc4b2656e9897a5ba2680ce3d1a013d060348f40abd319ccaf45521839a5482a59c36d2965002e354800a955b00645565445a88a0512789c6a51e255f3e00c9382a25b1c1489653d58ffe4f52b5ac7332d6920ee032883aad8722e4b615697869e5a5aa8fd51f1a5154d6a9a913aa91f0d8ca4751e58ede47929f0c64b27c14efe2f993be971b192c5c6532386be4c8a256c41d09595e6e26d979aad2b1cc4b4a4b6986e62da2a51c3eb29451a6e47e869aaf9b185c2ae431986c60c6296bc08925ad4abe2e892aea63319cc98c52ff83764bfa593c507164d4aee17f92ba9deb102c77a57cb8aa61e2c3ca875b03c15f26048809309d95f1e43787c4af8b033c38d9112af871d6cbe0c1d70f1d0ad605182b4af7f21bc3e19797af2e1f12bdec86f2cbe1f12bddc64d1a995ee62509772af6f5ed4491819309195ed62f38886af67318c63397ad18b55ec6250949eaf5f2fb4613911718dd5eb64218ea2aee75dcc60b52fb819a4bea8a3cda723b6451abd5cc9518de309c66e9777197d5ea62f387c2af4f08ec959530b846a4c2abd2c23b27761f1c298941aaf4717bc3e157a19dda378c97e4e6d819a1a4c5348a131cda42f41c0579f8d8a4e02bced4ef22e95e6ebc283cb17a15e664fb8ac0af2f53bcbcad5c5160e20f2bc9c40923355e46a808934af1f066c0e7578d97ae126c5e9578b8822466abc4cfb919095e1eaa89364af0b0f041e28bd6a6af112c1df81df222e033424d837b187e371c1fd8a3126ae3022bc1cbe318ca32d49cb8c1ca8ff51fc60e57818eb633ea74ccc4318ca319caa68e98aeff31bcbbb8c26ae135de41cb839929825c22bbec2fb00d55dee1af864f0c9a48b4b9b8f78aef302a40c880eaaeef4e5c5f6577587b62fb27f2cfe519295dce6248c851932317c88b8bdcae9b30146298c2118d25bf41ea974caee3313c5f98c0f188648ac628576f9936305c62f8bfb24563272bb6cc1d1086307abb5cc1d17de3e7c608549fa93e323abb4c9812b9d5d9e6328c4f183a33246458cb517c65d9625091169b9f18ac06681df1b9d5d8e6418c951d4632fab38d6712cf55d869e2898aa5130bf49d9928907295d7e91487b2aebb40cc62c575b91f230d2b9ecf371de54a2605580ea9f633ec4b9e502f99aa0cfc65e8beb205e4a2457a5759abae15cababd38707755d5611383d51b115d4e2918c7caea30f0c5b8557d98ae324c66e8cbd17d631b4612957d222d5d3e2f9888cae9b327c6478a6d17cd5d2e03f808301023ae2a37d66106ca037ca3793d2ad4f00f404196a6ae93191c39386b70ce95d1e4ad8c6e92d30d8c4b4574580723582ba1d5c916915d062918c82ae7f0bd417b839aae7b2fe4b2b8c5cae77327c6478acb19715b3e00796ceae73085c05d9506a5b7039420486bf25b537ae2918397072a02ec10b8deaae6f082401d573591ee2feab99d55127495cc62d9898aae5f34fc9b2572d8786308a9c3c6f7270e1c02b95c45112d63e9c48b572982060ef2b93cd1f0dd221dcacb57258936445ab59c0cf2d655c8e24c8934ae432a8455a521d88a24d9424d921cadaf5bcca3296d712695c7e44082330f915c765fc8bff17de2fd47898bceae3731346238c0f18863c4c5ea57198c2a171ab8bcda312461f2417d848cae2b32dc0ef8be4ae2708ecaa157118e625b4ab87ccb9191e31a46108f1317cd5b166268c4318523124b628bd4ae1b3e2c4915501810e54022dec087002e16f40b88700ae17453c37d970985f6064c035566bacd65a524fec4e509ce0c140d389fcae0f30d46178c0d0aa62f4ab82d67b2e0716ec41a56778bb259dab80cd1f12425bfe11b92b2adfb31a42258c20adf7186430a851101053fde45b8ff6974b1b345d256f985de344ab2cc5c32276596450156f78e664f4c8ca90f305de20dab7ac5c115f15bcea4d8934ade317045b056ef9a320bc424956ed837e07240a4552faa5e244448a90d310aa11446345265801e00449328a2cadd70ffc116839caa930ffcaa456e987e6459c1da56e7869e13f2a94d5292da55b9603385f313155b8e26788deadc3133403f96838c9e5a0ab6fc87d110a059cb2056dd847a4f4cab456db8bca1c02004c35f001138c671892b5038a52aab69d6d31c615816a588837160e1f2291ecf6b115e132c91e96052db30dbc86e564d8b82228cb268d0aad4b1704b5248a39fbe228a8a4c4511b36277c9b2842710824522b6bc4cf22715b56367867aada752ac95a56d1990a32649d28ca2ad9f00440098a2cad9b223c4ca50dd8dce4372b65c0170b8d56e695a8b49073208c49e95577ab72333a75cd57700263ae2b64cc6526ca313ab63d0652baa51e4adc884b26ca31749d28c62ad8b077c00656c38996413404056c1aa9a244a0c5c5c303155afe6ae8932ac4f0194b135207990258ec9034b2f8c9a2cbab5ecca32a36317c6d38c48ad771dcca9056b9899a52b4009800f15795ade6318da718994f8e49893e30e015ad60718d7aad67031c01656b1ab2a4ad2b57c2c126955ab60b78082ad571af433a56a98b8602026bdc6471af53fa60b38fe924d9539649194e501c23432b53c6410b2d5a9657c93fcad474ecc9e94f0b84ae3c2ab50c2c904295a7e0cb8199072d520e1b69482ad3b3f7cb44569b86da) (ReplayFast.packedGroup 6 0x62ce6b388eeb08f5ea40b38da30f86611c491581990de5f1cc59892115e6606441e53f1b08a62ccbd4816d02ce54546d193f10f8662e65de9522b16721bc8a787c3308f14eca04579d8fee62ccc5c98472c665e72c5cc7f70e6a347cb108f3530fe62de2a094f12f9d611e69497a902ce368c3e287c3308e53c4c5ad7370fb15ea637e8f650bc65ea2bcec86f2f8e5e743e158b38fee2ab4c228d293162584c4409846b163157401d87d8b15f2ae456e896b12f6300ac56cbad076d62ae1fd8f20b15318442ca563d80d21ca492a563586da58d421f844705ee58f2c53d69926960db404053f1810a0224a67822f27e1629662f98a391f630aac50d8253071627e6808531010562763b5987a9be30dbc6f8589b8f8e432c579989aac235844660589b86da10fac4cc3611b7210fc0b3816f1bba35ca7d1c2c71f45625e5d68446b12b324c6638c81184a30240058beab12728ec89e96cf14b65f4c005913eb1230d5417682f7087d55e6c4495790df5623e0428089064e3af4223843f0532059c242588d91f6328ac45c0192195622669482c30572584c04057ed881e07d4bf65887809a0a7ac42d87f0f86179c0355883881e07d43628144b10354e492a55d18c9a38f401c95d0b0ff1f1c17e87c2b0fb0f04732587bb0f205b4b4195f900fd61e604280872fed61de2089008afdf021cbf7587596fa56f25ddc0cd06fd2dde033806511192cb65968b771776345ac39cb2916e62edc68b58718be62222bb1ccd72ec63322c37c087010a05b403f962f059a17942a3586d8a62432ab4cd69908891e2662d8bd717ea31943c48c10b0d7252c66e5869922a244cabb884b28f1619ec338c710d4a2f62c33c6a10d5e2f6ac32c71918d9618e2ce859b0bd21902c30c1df179d5ebe62c9115192a5ebc65f585f989a32246318be11836112c72150c1a182319ac2eccb5197231dc7288cb69c1f112c3508a33151643ec2728e0f24823552c2dcd6115ee36a2c2cca3906b1615e1fd9260b0ab318c65c8cbd196e57f460d5853859a110a8acc70122b21beab8acccf184a31b466a922b1811430665b971521821e4a322c6f70c3a1cd43225019a032323ac28ccb7199631ec5f287af18053c861b384c51e41613e1e083c917dd613649185f528115ece63497b318c95db6bb68c20b09730dc61c88431875374e6e98f12b093184438058478f86248c29a9408b08b1cdc68f8da3308708e43e2584185f6091ac1fc2fd048d60f64868962b0770c8414e583985fe125a69bc2ff1a6d60de2f88548b06b00e401d83b8aabb6064aae583398163bec5f65831881e466ac17c23b291960b68ed8af4abf7319cb8a95faae775cec66a582b996a2b2c663454d89921532c14c4c7020a36a2bfdd58319b94de69708011295a5fea7f4cddd04820bec9a54fdd86c211e47f496af1fba00ec040807f00724de27f4cd1f144e21d47f44d37911a5d3c69b5745a2e24ddc01d9744b04f1dccb70487b90f63e92c12c067304956de3e287c70be256dcc12c06511115a861b082352d41608e032823d1a9d6086204981cb03f203c20393bab03b0d849869311072e08f4070806aac6721bcb19981b8f9200743e258198dda110a982d4e700f651d294ac7570eb61a0452c92af10493c9e51c80131e924a549828f26a7c720fc71e93e2b02f48e41665777aeee3372c0ac4612185604e251833709d535f623087c50f86144c10b86971afa0172c06c62b301960461b383b4b01f30fc03d8c80b01b355446b580b990601ec6204985930a399c022822304fd60264049176b00f23dc5f65805927e32e2c01cc8916c62e9c58c94e718e258747538d5503ae1d6c3c958018e3e1c746aa478388c213b45188a351b363c8c031878311a93cde4688f3709d95ffe0ed878e808f29a47ac8a13008d5ff619b88d0ad871334bfd52e1ad860dbc0b792e0aff705b4afc80850ee65fdcb7057f98d8e396e40c8e5aafef170cb1756c391720b1cb6197f58b8620fab5cc4cb2d715fce561974e9e1b0dbc7f092391e1a02e2bf8c6c71026242abf7c08502da1bec38085e520022b0c3a58445033e3ad4bf785c700320b32bf7c5c3059201fabf6c6c526512bee3608afa9c0b1c646bc8d9b1c0a1a5aae1c6e51a3e2474ae14401847a1002bf5c8fb18715fa640c83fb121624c4aee86c704ba0eec1da836b020d5f9e76d8ec0afcb077c89b5467a6ca519c48857e3999221bc66857e198de390c5f657df98ca390c5f157dd90de5f1c5838836afb74bf45f657d991f63102be9c00f00265f4abebc93718ad5f5649b8ca294b7003c009801114b55f4e0088abcafa3372483957c58bda1902b6ed0630f2517ee30285fb11a95a9e24f95049d27033c74955bf819e196aaa9c0492b7d4fa634693e8a6c70dccaa94175802a05d23d7c6af0f5d359e1b7936290cb1cc46b347f381222192359c7f30d654eae0e693aaa4d71204935566b917a267a78fc36b1e3d4c8e23b9322808f0f5c02349998c0a2662585ce1316153aae9438eaaa84752aca11551380ca544a7f4cfe900d557de32396dc9d6b05bc75a55bf8d7a56faad8d5f72b6143fe1eb90feab9b00dcb5353e7a8ea57320bad3e702e9562e34697c4a9a31cc4b3546f986c21be2a2ec1c329a1359eac5969490cb007c43246b38d66359a9d5c08528b946968cd91a4a4d7))) (q (q (ReplayFast.packedGroup 6 0x57d2556cfd30c9a23bc78284390e6e1c04c5d850b31910d1e1a3894b2d061ff455688a92c661f542ad9421010551aea738cff0cb61974291963a99ff60ac64d4aad92b2252cb4187fd155a00641b68e292c02004444f816d24721104223820b041e1f642ae8cff00ce06847b24cff892e486467f8409258f04240ff81ce99ff5fc47bc4aad92965a0c3fe8cff1fa619347828aad0a1658bc38088ab02ce1f5c3a5831d0be617ac4754fd3807600f43ec4f058dee1bec0b698b11aa7142c01e4cffad0661eca21889f1fbe2e845b28167299e3632556c94b15861ff43ec87d5007622ac75e864d059a05b478e8645a002110a237ccb7199662f466043478c8a253cb41834708de2ab4aae8cff06da354cb198805100634d478284409aa700646a9894f1f7a096ca0285eb1a6a35162ac93a09a6b4a0ca6d4cff9c7a57fc7998b0b8ab633fa556c08915861fdcb198aad30e21f143e182090bde0b34ab64aad91664134853855b16c911be1a38645129e2b0cb41846f30e22ab4585801906da34d4402880329b6157494198c3087e0c9c45f4d3586da0064c648d350ab92c2e2378645129e5a0c1a38ac330e22ab4a5787032bfe61bc32680131e3a3514402880329ce536ca03908712222b845858a8f24aa148c6428c89191e58740454d45a95e63242ab94db2b1a501c8438e7724aa2b747ad82451a8a384c58593490a464b1a6a2c40d04be0d2c14b4aad8fee1f143e198c90a0a17bc6b3803d280a3f4a237c3470c8a253cb41987b08de5fcca21805f1006632a237c94f0fee510c43891952d1e059c68888ed10661c021a3c6451a520d1cc6698d32bfe359c2378aad0dfa059c6a2855929d535164a788831ace536c2a28d45100a4a0c7de843f057a01ac2fa860f0c161f72941d407210e52bc224986916164954291908ca4ab23dc6394d45ac663ef4a0285f50c1e182c3ea4aad81121854c2385b30c22375c4029405265e1f72237d8d31a521fdcb1998472e6e3ef4bce87c70a7650121a3c645129e34a41a388ed0c9a2ab4aff8d451106495440198c92c021f4c45f83212b560c9cabc843f0dea11b4a02846f1e8a091c206829ca4ab19144a78aad1a8a220c1a3864d1a52190c2ae98c49a8b0d1c3268d29155a57fc47687f7206a34d69418f9a9a03586cb834aad868e19144a78d2930f663043d1c64d0f450d1e3228d290dee1bec0b68aad2a2a51acc44894f2c26142c23798c9318e10fc3fb951d11060d1a556c6fb02da19144a78d29227649542378fb30f4700ec01e87d910061fdc96646459a6a02240438aad0c8a200c2ac8bc10c1e1e8cb3996831a0200646a28d532741340671e8f331a0159ce3d18d350112191440196332ce660623d1cd350112021c3228803178222cc2ac8d2931a66342322cd35155a1e8caae86452d06536c843984d0ab600f46b388ef0dd611042239001041e48647cd584d955a1914aae94db280e52bc381891115be3c8cb418089010e61343268dc51e661442c26cd67010623bc6a286eb1c26110422384490542083c3ee888f27ee5972322d55d0112021c39a8d1f0a925884477836d06de359cb7d855b1b8a1912aaecff52aba5fca3d1cd35155a34a4c6698d31ace020c2a2984d11066364a7587a30c2217d498698d6b1b32ab469a98cd1106634c2a28d290106359ca7587a30c2217d437e816700d60af421f84852842520ac6ad10518f5634e04480870c9a371437b584d9a6a34a455680830a8a634c3d1861131aa6132c6bd48f31316356c6a87d1120a60447cd58d5ac66247c7de58d39a6a34a4c6698d19ace020ca75d4eb1f35633e64a8c83184e302c5f6800b199153ae1338dd71f1a0ed430a94eab19b34a4459913b209a020aa21d68330f6017c0098011007a510ac65c013259934d669a8962b1931f643ea832b117d631e402825f0fb163166b395ff0a8a23bcc6188bf2af26224ad581670dea10fc2fa977cb183413445a8010a887510c91b52cda9ce157491b88b500225f4c52d88a51e125b3c966801ab07f155cbe753dd917e53a269ad8c11a6944868908cbe9a6b59cc5568d291a6a60fc40193dd11da1934aff9601117e6224ad5843f08f64c7412356018fae0994107960127ad4a0e401927d04ce4a0ac1fcd351a5259cc55686432c2a23b4326855d0a8a57fcc6188bf2af26224ad586f5309a4c74c1f58c38fba48dc1079600b16b099c6eb92839f1a0ed445f83fd25051e263c48c62aabb1cd4a048d1f0e6e3434160955cace73eb47cd56079216161414e53dd91de1bdc37d98b51acd34d669a88ed27ba21d42dd89232c0e1bf269ac8ef2ce634d443b89229f5b0fec7d658c19a3e5884b0a58bfaf663172751cc2f186a30b47518c36b17b3d2c63d58bb9a1a3bfac5ac50b02da62c63ec8ebd0fa9627e402855d1a8a62c2556caad12c556de3fb95b7046a57fac4dc5570a622cba9f8c64d003244eca9150358aba62d46a64aad8fee4fc404380892c66611c5568559281e183c81a9819274234a429d989f28123ef281ad84504b640d2556c089155a6064bce58478c2a18443ea58198e6a347ca0496211e6a4cbabcecd290dee1934b9b97baac671f5c30c87d8a807626ca0187c2955b2ab4c228e3d1a521bec37b81670b82538cc4253f18fee5e749f898472c666062c23c7f7308e347cc3f96210a62) (ReplayFast.packedGroup 6 0x3e6a786c0ef068e1ff4542894b2b563c74a75889f21ce1ca497b81672d1e1dac7868fd30b86457c80094431fc15a3eabc960b27ad53ae07783472ce653aab1eceb51be153ae3fe8a8512ae1dea542c6170c361f521a3c0ef068e53ac542801906da23bc3788eef010a0734afc88bf2c023c94c614a85950a53ac07796150c9a253458b54b788de32329dcccd719921f8c6414f718be24ee2542c34701de5854476864d0de22a147778085039a111cafc820f117e3dc2777c0110586111cabc832d100652da542d6150c9e1934476834701de533cad58b172bfe2d94542807f00361f7c40287f71006223cb1e8eef2e8a135ab39d3ab1f3534de02f88b5058e20fc37985c31a6e629ab1ec76b14ae003c5e2913f17423c2489e801b111e499478b4f0d839607347865621b02e111ab05c8b5058e20fc6f885c300794dee3b58a57001e3f4a880c321063a1f5a75ac323064e1f5a1a3c0ef2af60d1c044808711da38f4378826726f50d1e077957b284203bc30b861b0faa022479a94e881df0d1c4ab834712b603ba508d7d919491baeb478c2081df59ccb05836d00320d1c0778eb50112021c4a696af100a1fdc96888830dd64404508930d3132135ca5483f10dfa0e541cb82310e8d28462d98a10a2030d1c07780870112582cb3986eb2d5e1fdc40287df06da3ad44a68f9b04ce52a437e9621093210ec10a821701e25d8c5959125295e440466b8c6f29da302a880d763224a52bc8808d0515ba3d6cb1e5763adb65d8cb8ad715198d5d8ea5788f719ae31bc6138f1718155b6ebb78c9eac43099c48298108dd70db4a9c86eb057a588422284d705f6099ca4156afac1658e4077568f991e59d66618be7180a002c63e5673977a582ab1ec7b3211158e6a109632ac1703bc71e83471d6a2534b0587f71106007458598b2ac1703bc71e80892c6655b4ae8cf3504d556deb058658ab63335c6058f9f199155b61308f9aa8e33254bed8ca4a0a75f7c6454eb5a39e170445996f51c7a54e437b40ef868e255c0774729858221b441b40ef868e256c077429386da006400a8085096e22fcc6140ef9d6a006414988030aba03bc39494c3010a22fca3847299d6a006414988030aba03bc1b6801504121f749c698b51f350a4e75a836d01de0a4c39494c3010a05b445f8445041e1f5a394c36d0412082c3eb938d087d0a4e1a38eb5003203bcc64855d0d82242c00a894d2ada0a4c9868477071a4c043948639298656c47b1859e85270064c64855d002a0a4cc2094c3010a22fc93e8f9a85270db412d8151117e0c84829938d0526623aab6c3470d82006400a894d2b6e62843e287c3046612142bb953903321ea2a8ed34931a93ad60778eb52c29510e1b38f9aa20709a47cd4b2ba2063322077c34701de2534a8e8b2aa69715dc3d44b2bb0f66302077c0ef0c9a193c5954eef8c9a193c03f8a25145a533c476804f2ba23bbc558968f2fda01a4c49824120093bbe42a8f17067e44fc74b8449313103be77788030fee20143ef8347129a58f4c408f1d00ca4d2cab680ef280e510c45a83e53106624aab6cd292d5e003c95d805ea887501c44788b5227e3c245e28013227a499478b801aa80f2d942e18b60a69761e4afa807e9ddf0d1c4a695ab2c7a62049a5989d096e3bba9a5d5792d06510c7e988730b86004c45a8b609ddf0d1c4a695ab2c7a3c74c4080651f360d9c7779579288660e4b3a4eef898e62723d1c16f1dde34a21a3c7a30ffa0d1ca038e292696021cb19826712b2135aa3ed47d192552c68008f651fff019c7ff547d997a1a3465154078f461ff4ad5934b1152611c3ea87010ab65ab29a5c7a3068e1ff4abc84c71f354b36561874b059a06849a547a3868e51f43d1522d881e461a8e7c5c124591e8e8e792cd0f460224043834709ae099ca5496330fee200ca73922d295e536c8479407210e52c4a8ac8f72a3552c64888add14d219642919254a45b22cc6a451cf929e0d1c966836d11de473c00a87a30112021c26b82672c661f7c40287f71006013ca7394a927ba059c21d842f0dd607ec10a89231206241442082fd245a091c0a580bb2962423ca8a8c831992148c7245515a206539cac688911bd631f2a58d76329ce423c47b90891bd631ca9eec6fd06da1cd468f940925bb0af422252cd868e1e8c71e94eb11de58e40414eefadb63bba3d1c3472a3a1e8a6b3cc6f2192302a556c58505311e8e1a38aad096e12d4abc87a32a292ab66b387a3155a3ad6326864f2bfd2ab66b387a3068e2ab40b69515098a3e6a556cf1d068e359c3d1938d155a1c0437d85e5158640042e392dd0a1655049ee47a3955a3ad4326864f00fe1e8a75ac8030fee2ab41a38eb502da05bc21d92cd22765fcc6894eb590061fdc55683470e021bec2f285c32fe61d2ca58819f1d6a01fc9664d67955a0d1cabc956d3192359cad5c64d0c9e3f4a6b3c16d1e3a5fbc380850b1acd55b60b6987900fe193cab65579b1622bdc69e87d6aadb3c7437d8701200217942e1874b1fa6067c1b7955dad323ad2556c347155a5476b1b8f9aa71b0cb445f51cf86da4e34b9382c9124611140b38d0c955b53ac55691cf11da1934a678039007601fc4a784d7120a0ee28e7d4eb155a23bc79a84390df61c0439b951d2bfe142c8e793dcaa3b10dc4a798bb272201fc97154eb8c9e)) (q (ReplayFast.packedGroup 6 0x191c99380e508125a8c35f840919de00744855811a97e2154b0f57ef91f62fc2bf6cc992fb723ec61a57bb8d7636eaba2cadd15c6284c4c0974512654b7e96f8932af3b5e746218ea918215e76bb1978395ba2b8c50989811c9e24cabb1d6c100c6303aba9d1b7107d3a665198add1266018c74c49098a6e432c48483d8ae8b11841bc56f1a442110ab57c64729224ad2b47c883003919163fe8644ace722d4954563f91665bc2b00c55d316154766a690cb047e01a42a054eb84c20feca5bcefd1f4152c66228c530fe22fcaa35d8470a1662c2966c80504c20fec0a88fd32b561f6469e850b07764b349c34f719ee20072a16d42d1691510e47d8c28a59b1e644854fe990821f0ca574f0d916a20fa217c293085e021c3b984cd02da250c49a8ea5128224dc49f888f2d063c3400c836d0882111c22494b10542082c107847724324b1ca988409313e15741cc87d901761f7c3fb8cff191a324c9fb8c8a99ff52bcb9d97b319fe51ac5358a691a4e3c8c56e965d12d64e546044f0d82da13343b98085010e609cb10864d06c21beca588ac330a510be149893f085d191645393d6885f0a4c3228f0d085e0e7c1b384c928863fa400b816f259a11043b88f27126e50bc97083f11ddd510e2648f8d04ce36bc5c889050fad3fa61498645085e0d9c1cf8fe9296e1dc47938905285d3fa6322842f073e0a4ca2187712cd63c9a322c943052510be1498f0d085e1d343b88645100a1fdc40194e720a2580400b836f02de003c7f4969909964b842248df1126e24141508eef295e0e6405d80d72e765474a578cff2c0e53acb1ed85118cd581e6368c09190232f43d78beaa0a30064008855d117a4142b00c293085e04343228803100a013c3fb87df0ee21d34786960125c2533c49b8903120a3c74a5094bf312a5844829951d991231745fc8c7119161ebc5ed5053a95e414c564951d1a4e2b7c9d29854a0a73f4456e8f5b142654748298c1caa3b3944a8e8bf7044e304ab00c013114a28e4be98bc52d9e296c89e801b007a18ac3d08a5d2ba3210c72895a3a452346a322c293085e1dc48008645001e132cb1e55318812461aa76d7eb193953ae7478add15be29a4553882d0b424ce4381865aa5df101cb03500186da0044a5688bd2c013d4e12f90ca8c8b0a4c49b8f0d052610bc800810d0ee253b445e84cb299e02043ea850b0fae3ad478e825f009e19149778f528c8b191437f52ef82ce3f0ca75924d25dd53b60098fd2a0030a4c21787711d4224b49eb4ea1917a02042ab87d4885f3c3414992cb259a40043ef88050fee200c02794b700320db400892d11176473c49b893512062414a57888309320434a73842f0dd649b40a48f790412082c3ee84450a961124750902f18ca32d46618cc118022f8ca5d8fd123b646e2750d1cf06da3a8462e8c8f191a2fe4b0e8c932cda2adc68d526dad3e07ea750d1cf052622ec1b68f79042e082410582310fba1114936854b0c16184422485f5205e1c0c750951c8dd7539ca57804f29421baa217d4e7093252bc0278167085e07ec0a49779072e1baec4a86eb2c2253b4bc18c8aa9db54c462e8bf929da3052a98d4952c761c647288cf930a952de40187f71e1a4b3414992cb296e004c4528ba12fa65b3c52d801b111e22c4bd68a5ca96f0a4c71e8083161624dc79952cd85264b2c00a864f02de34a400787010b8216cc49b92cca597132c9675001a8860a4c00888bb2c66611c49a8bc104124004bdd9530a0033c34a218011052622ec3ea8bc129ce152c49a84992c66083c104825b126e473cc23836d295e4004ad186fd088a1c0c22495d108120e6405d92cb19fe322a965d4af2e76384ca5b8c5d17f2587464992cb1f4e346aa5bd4af2e7651ac5358a691a4e293c56e94b71236394464055d19c2652bc7bc83bf205e246c56e8ae314d22604b0586592ba2319466194bb09c9582e64495cf191d5746a4a9752a05f31b4604902f190152564888e4b15c631dc62d8bf7292a2f62ad1c167085e35ca800d44300220a4c45d810d2c66096c5e0804f041e24dcc23836d1e1a3d4c80081671f8653ac0fd92eea0031bf48008444a9d7059c7e181fb02853d4e3658f52a8870a4c9bdcfd325ee55e49678012a5ef22ec2ad87d49e1b25041494eef9ffe4004b1f434790863a72149c34712b20a4a69ac08500fe0dbcb10429381de34d40b681cd052657e4ad196149a6f37dc75f45498bde1522149c0ef1a6a07341a38d37010a021c45f801906da0a4c79296009a6f03bcb398d35868e03bc69a8d370c9a193c4ad8b17239e1dea6decddd088934de1a38d35129e03bc6de8eef0fee34dc78691cf00213c3607783471a6a253c6de8eef0fee34dc40187df1e1a22945d097d31e12004c0078a5b111e1c64932801b250718ac54c4f0d929e1fdc69b88052ba255ea777ca850ef536f678e894f0ece3bbc40287f7100634dc0278a391e92624c6de97ec9ddf1d9cabc98b131821d9cb05937a9a6b0d1c4a780ef1e1a20143fb8803250623b4326864f0de257fc777957b0ece083c69a8444a5072ef478687f7110600744018805068e03bc97b94432bfe05bca6d877b205a4a0cabd941904d5510e585877aa5ef256c1a346f38de616dc2a34f0d81de2a141a3895b0ef50d1e07783470ffa2a147868e29002207340e58fe19f1a) (q (ReplayFast.packedGroup 6 0x475e6168bd9209631128b0c935038a4564380902f8a161f52782c93f02264dec085825d1286191c782890b2d2a19d47e0867b295e52fc381872f01766294ab0894320ca2b7c5718f23130224fc709894304ba1a444a0864720365fb4c3c8933169a45848179199810a24d40e291590e02006428594e8a2c3414475c90df2e9622f4967850b2a813c1649f8e1302264dec085894104ba250c323868b1e0a19f437b8e310176168449a8937111e52bca5f956122c2318c6328c5b18ce18acb3391d6a2c3406cb0f94ed2cce4c6c4da8aa729aa5b12782c10b127e044c216808512860974348937b12821c0c398866f314a240c78250c19c26419456f8f23154e25acb2e8d4118013c16ab094bf295e384c83297ed15be3c8c78295b906861f5c817c88f119e25ac8cc4f0595be3c8c56e8f5b110652bc1ad98b5316600644478df98aba1f52216c94304ba1a4432396d30e661cbc216469191765e42216ceb9259e240cabc411392864dec02687710ee610b43a6810b128209743238e1302265a5433a94af0e0652fc18ecdf920ca0c745708c6318be1a4462d431da0ca5fb456f8ae115c63c8c547898131320cfc7538c2d1de63112089c94326f601343b88773085a41443a6810b12820c74b138b4d2072555c040893706061a2c12e89431206191ca3586ff0e064f4c16a98a51c2652fc80d81131bf3581c6634113a0ca5fb456e8ae11eb23d3c547811321321e3c3c581d703ba418a18ec7710ee641443a6825d0c8e090c79c8017001e157445e825d1286191c49b8903091e220c3ed8323063a0c049e9867d01766294a5f94af2036587cb0398512f065b04afe8c0e8217250c3238bbd02161fdc6cb88ef1e3a61fc35f836f21964f4c8d8893f125a01342d18df90ee6097cc2c410b927e4dec0858f05128601343b88773085a191c4a08f1d04ba410c3b987711286191c817836f02de003c05c96990996037491c92e8a05f191c5de82430d161dcc3a6825d1286555c45e8081126e240ca3587d50fae3ad4880854b049240bc8b0867ca05f220ca578e130e064f4c1808449205e246c56e8adf15c23d6c4f88f23151e4304b708c6919723b145f356e1adc21ec4c298c6318b643545eb5853a036626468d833f23d209f42b58c12adc332d463c90d517c5555e3b987710e9a60ecb678a3b178a229489e98bd14b53c163238675126243741b7836107b110b6402893f125a616412f8150821724fc12e937b009a614c782864712823c743238bbd04ba250c8d88065126e042c074842d0e064ad29bdc94104ba250c32386bf2aae4b647e08773009e4934994442d926e220c0328243085a52bc9658935111e22ecb8a989300262f14558801a9e0b4b2c4a089430c8e201449b893f06b2096c085803b26f64bdc3998f048217191c00b836f02de5b840858d290cde02e29bdd37b099a624e0b692c6b0a7555c3238f1d0c8e583eafa83d8aaaf250412e89430c8e1afc67791c725b2242cb4a86750cf652bc027870301762424b768935111e5c54aab982b18d1555e55890d72a1f316c60892c917e92ac670998af1eb662cc55b8d9b00c6555a484d801265109763238ed704ba22c48b88f3516ca170c57c893f27a624dc5c096b084bb191c76b825d07fa0fec1f88ab10fee45c44848fd2956309743238ab1236e5594a87877129e2583c3979683920e57c2b07c5432c1e60eaa87d81911de0e9448287d895630fc41fd83fd1562241c3238ed704865a5433a867b07b21cbc8a9836b014e543c3b88773001e57762679584aa1f005c4a1864722b2022449f82d306b6220ca874ab187e20ff42648367120e191cb4a867507b24374b41425d8c8e3b5c558804d2bba1fdc7a191711fa614dc865825d30a557763238f351dae57748db95e9312619b48af94dd3183240cc5dd4f13161624e8e3890b233a5a3aaeec64715623cd4026989331761dc43b98903126224b44cf95dcb17b1ebc00d58bb8c8e3b5c4a192ad120624dc49f8883313a0d6c7a198b5891e53348d84ab18d7e365c55854cd85a65332b46d68d21bd62ce709965d119e2344bb594bb23d246645ff589d84c20d62c49c64722e23d0c1ec4ab19282250c32386bf19de471c96c890b126e52bc441801d0cea3f0433d87030e5e02ec06c956531261d343b88773125a2ac46368c811812331c62b8e3718492ac6709950d15ba2b845098a8f156231a46298cc3184241cc6024ab1b13a318c62f8ab118216276c4c989d1836629e60b8ebf182562761ea9878b1332ffc5fd8ebf17ed624e956988f126a134486f8eb92d1b3714a54968cb11f4ab445d87cf28ae3ae2c44cc6d1812331c62b8c25067e089c22593f8b1072dc45fa587d975a0ef2c3dc36721b961e67548063189e525c5f9586f899e24d2c34c3d5179d614e8d88239053e0be43e551b18c8e46c2c26c0bb1cc909763b887731262577412e83bb076a0dac812583b8ee21dcc009582b98763084c13c46130f9398e23080630782398ac0cc5052afd5a963b888b72d4960060fd8197033619e2adec62b15122adc74087930f2a3a9c3ad980093fb1184a2396491602077410280a313f92df6ade976316fa434ac0bc7e5268d5666c2c8ebd30752ac6621864718b618ac34a91890e0619d433c95f10a0e036407195e9236e2ac48ca9598ad47036433d4cef8d7e) (ReplayFast.packedGroup 6 0x1574b339236ad07191c29b9631256a455c2859594ab53555cb41810b0ee2191c40d88832b5200742ae850b2d615a3e6768cd8ad0722f43b8877320a21da4aab810b0c8e23bcb0995a922ae206cb188b332ccf02ac05a96aeac63005c29b956906e1584e32397cd0a0a142caca92b6ac1f1dc43b98ba0863b018418e55f79616004aae6c4cb2db20202ab7c36d1665555e0859630a7cb14dc5de93e511dd5506c2386f6863b31fc6668cc519b2301c96f8e770fd60c7456e550f8c8e2ef43e1987f11de4efcb0993e586de3f4a79fc1eb1e7d4deea578c7f1976334c6628cd90fc64a0a96fcccd198a212c66c51d78ed21dcc3b8810b30fe1f1c48d98b12bee08fcc1d8d4b1e0b097c2d14ecd80c2334a5bec061198927f60308cba863b3d6c3d98061044e308a085c10b0d76200c49b89410c8e518c5a283bf127e250c368831d1d9a207445888ef0faa1f5c2ab8559074a084401d80ab1f5e02c433d86790afa1c0c9e98b5105aa3a9424c8af7037e050cab09811314a24cebce97ed16fa2b5c5719745130626044998461200627f45ea4ecd863a042c5a288031286475c76688bb0d221a9c1d389349d9b475c08586470d76518c4018937127e52bc18e8941168a0efc4a18ecd0a2614bcaf4915904ba19e40a6870327a63c140b5800f300222f4b3592cf09322bdc3ed857d028652fc96f97bb26f631b4632981717e94deeab0906515ae260c9bd845108514dee627981717e54b7e44194af091e5584ab7950d1d32085c5718a132e8a2604b5f8c429e0b1aec3238803168a518ca578ecd2bd219e49e987030a5e456412e8f6311060efc78290df11de084c76b820d042206ec1b187d9091e15f4180814306626294bf695612a1a2b8c4c0893325be118427681df2f1a2f528ebc10b0c8e1aeca318803126e24fca57831d12822d144a187710ee624b49eb8ecd0a5e475c04088ef04221f5a8ebc6bb0c8e200c5a29463295e3b34af486790e06144cc00874d077e475c9f58df307fa1b8c9bd8c6d18ca419c9a3537b8dc652bc9bd8c09199e331c62b8c251aeb41cc6ba91e8a6f7543456e8ae31eb626049bd845127ca0cfc276981717c6077c65a53e597fe2fec5e78bef03be1a648d5537ba6f6313a8ebc80323ae2d129bdd5030f6d475e9eb88ef31621f5c7d780b10afa097c59b84129d9b0efc35d86470cea19ec381872f017619042cf930127de04ecbce9560863b042c35d8803128224fc3238bbd063a3b3496591d7010e22ec5e051d78c8e1e8c782cf050a5e00dc01e98629e0b191c33a872f2b9a19042ab85949d9b0c743238bbd02161aec40187710ee624c449693d71d420dbc0b790dd1f1e19d21c3cc3f309e62221c2cbf52ea2304212ed3870b8e456403390ac8217250c323825d021622c418e83870ee21dcc1c28ba129e24f948539752870f22c475286912a6a15743d087d529320ca4a74438582160c7432388ef11621dc43b98b5120a22e8433e959501565aa218ec64711de22c45de92e106de5a945b2983b2fed042e12e89430c8e042c18e87f711de0e1c1c2853712361a448ac94f12c0202d43ec8085313e0d0a48dc7710ee658021c2c64730fe1f1c9e98385041a19f40558370870f191c47787f7177a24dc78e836f1fa614dcc3f87c70f86432c9e982831cfa19f4975982501d10c7649f891b063a042c12e8647120a0e1cc0c957f002e006447797cf080e0dc21c3c10b063a246c8db87710ee653c41c3968292370c748db810b0c8e241448d92cb2afe4bdcb17491b82160c7448287710ee662ea1c3c73111060074c58431d927e246c085825d1286191c78296950cea19ec44193d3063a33bc20880d9091e3ce44778213041a0c041ad8089010a414218ec6471e0a19ec48d810b04ba250c18e8691070e0f648a9801722b10e1e323838711dd0c763238f050cea1c0cb4a891b2e92042c12e89430e9a1dc43b9831d100a101c1ec892d002e003c2ae8d8f84be1f6a18ed4bf295e384c18e491b927e191c5de974902160efc12e894312364b2c78296950cea19eca5787030176475c67784111c2609ac4828d8f19aa31b465e8c811812331c6128fcb0c56346c7668ab69b1f363c634950f18c9363ec158d8f1561475e3238f051286042c12e91d7080e583a974c1dd09cd475e78e84129e0b241c085491b8c8e5d24085825d120e5a5433a867b01763c1467784111c261b9c3818943295e1dcc3b8874d02160efc3238905126224b49eb8eb5088611248eb9855123633546518c81198e30947e58ebf1d9a2a228ebcadd15c2284c547837b1836629c6104f058c8e19d437393d30cf62ef4ba489431e0a101c1ec89312db13c16209838701be11d4b4c9556885b0d84a92847505de1112085c647021610b43fb8d970a6e23bc3368f8f016a3f4c108963329e21f62216c10b127e191c8db842d0cda457c37b8771318110b648589372d1d044e48187d4821724fc323810b02261fdcc3f87c327a624dc33e88890bce5652089c10b127e250412e89430c8e4dec02681130d223c1440292d90d1610b449b94af297e458444788ef2ac2475c381867d0df6454c1c5829f0662587c97487e329ab30b447d8c72a5d323447d58ab72cde3dd28ebd06515be2b845718f23151e26048eb8c6318ca316c3f18686a3af5fb48eb862b119e1e543f181df17c5))))) (q (q (q (ReplayFast.packedGroup 6 0x22bc456816d1e4d38c602781409b9b08cc3e24d3b8022418267acda300d6248c17d87c4886b10d469d892299bf22bc265893491d30db400882c3295a10fa451c40527750eb6b9088ce827f191c09f83ad0e4e1da46c58d0b22763a940e2855d15ee1e821d6c13f11620eb44748cf50e665bdc33b88a329e2337a67ac13f2aae23a475295351162191c6858e310aba337e7b387d491d304fc32388ef1162555c3b8877316a2475c66f855d246e3d9c05592b4875b04fc45895570c8e0eb475295352afe23a4b26855d0f421f5457b8329100223940e284d1106e590415f826a91d33a94718867791623a9408593d30e625bd4b62896709862e821d6c13f1162555c08587710ee6583c5a883ad128e373443086771235218645890290b8615743d0832311ca20da1d6c7710ee6414409f88b116a2583caab810b0c8e0eb42ae9613002e170ca0386ff00ce40e21d6d031316104feaab8647216604fc43088ef075a23a4393893b26f61bda1d6c8a7126a51bc3eb8947075a537a474c8e910c2191c477813f2166555c08596c526f61bdc380873327a602d47a3987f010e14dca78916719ea0d0c3ec537bb08e3d8c3e19825310923a6430813f2166555c08586470e6224f437b88e924bb611c7b14861827e42ccaab810b0c8e21843938d8b12761bdc0a685a1236e38c449a89451292223c45d94af1eea5b4c55b816b24ba384c0308cd3180e25ac635525d99ea142c3ec826100c2336462a88df98d6487461e4861827e42cc085864711be1c0c3988861303249743ea48618216237c398870310c2497644788a726f51fb63f68c7890c3237c398872f27a6042c09f90b32aae191c49a925d128e51bc43095812936537c267968d27ad537e49a86912af1526e00b96d9126a134c34883290aba1f6a430c647216604fca37955725862182a37c08722c14b0e49a92c3099e09849eb86110fb521868598935027e555c0858647270e1c0443081c5295602d4961941307f25b52961d6bf09a5497649a84990216191c44196c512ce130c27784f109e64f5c92e92c3308e437a961c015169a533292ed8470c8e1c0486f814d28de537a46fd0b32aae191c37b91b71c6224d44539557216604fc0858ce70c8e1bdc8db956911be54a4447925d2507018463f8cd320ef1f8c6624cf599ea01fa46fc6470dee46dc37d810b127224f495b97112f6e02a4043916100d2171c44780190a1623bc1b88cf311be01846668cd31086331246fce131d9a237c83b8ccd198a301c635922b1845237e5638acd1b863c8cc59413fa166555c08586470fbe237c3fa87fb11de04fc38187330e5e1cc439392c3111e4a0c0308ccd19a6211466c528380c231fc65d8cd325063362961c10b2d8a191c49a949b25860d0c75c8f4730921f7209fc8df1ece191c47787fb0fea1f7c859955702161bdc37d80b51c625b4c95a8675126a058444787cf2d0601fc2db806b027e24ec4a486b901d23d0c11e87c9108201846698cd9180e31546358c3d2e7a25aab64ccd5181225ac6365631abc2558209fc6cf2c6204fca2b568380320834b8c85e70f913d9e3dd801c91d3191c37d95692da60584b8b48dfa166555c08586471ece229c49c88df100225144a388e911ca0074b41873327a61cbcb6492c31d72134cb4696d9002a123ca6656d98012037cb6a52c3810e071426891590e02006428592c2ad935b8ca2f5683821624e4b414f6782163d9c38187310e4e5b24447937b80c24deab64c10b21663d9c39887272de6517ab62d2cf0982259a7b3c10b2166555c32386f70b4246dc7b3893b295e2524a94888f00c233346698cc519b23154635972f26353dd6a578d9b15465abca658f751a825b22b57ccd5199e4c6c66355a9a59e133ca2f4f678c8e42cc37b91b702161f7caab95691ece497444795299c6224d292ed4af00c231fc65d8cd319b23154611862b08ae3ea27b3c10b0c8e42cc37b91b72ad21becaab9695256e24f4a948e310d9e02a409f81912f6e021c49a8069311e3d9c2e350b3a4ba42cc3fa91d6a167497449c88a702161da43b987710e9a555cad493d72d7e5abc38193d305aa42cc0308c7f198a1fac60356afa4ba1dcc3b888a72b524f5c4a3810b0ed25afcaab86770aba5aba33bc04f0c8e005ca3587d50fae565437f850504d219dc0b891d32ad21054367818f028156a692e893902161da43a695570fbe56a438193d305aa54f4859cce70606251c0308b3516fe2f0c63f8ca11976331466c8c6b20ca2b745708f5b151e217c3c7878b2f86077485954c79b8e366c83294c7198d56a6ad496c51a1e0072b62c10b0ed2497449c88012aae5a0e3239682ab53042c3b4925d127220043b995570c8e005cad49683aad2560603089472b0156a600e8f8f111605c292ec10b0ed21d34ad491d72d061c0c398925cad7f22f495451d78ee21dcc82891d70a6e246ab57d2570fb55aa662d8c2d24f62fdab41d5a902161da43b987712aae191c48d98b12af2005cc1d946b0a0a352c88095950dfe55a43eb92b702e22c4c12f8967031e3b3427e83bf00c233346628cd9180e31545ac8c22ab53042c3a687692b521c0c398806118fe32846668cbb19a63364b33cebf108a46f292ed4af00c231fc6508cbb19a6497466c55a9821654f445e87710ee641443b495570216191cad488ef2d06) (ReplayFast.packedGroup 6 0x59847a98f552a9e5b4a7aac10b02da23d647a91389ea7021497081708a8f04fc0fb85469e8f151c09f41f7821607dc0ed953d11722d4279cc06700ca2d8444685c32b811bce4088f848c6b305c47d8c0c8adb133c2b641f783b604fc32388b10de607dcb30901f16c907de0ed88b12c1e07dc3b986348de7170cb41463583b622c409f810b0c8e19d495a88ef0de6565405585c301024aa41088b7883ef07dc3b9877103b64b849bc983b147254aa0fbc7730ee2076c09f86470e625a5495b90b32b2a170c47788b101562cccb6a8ba083b704fc32381db0e4e1da435a8d8b239224ec37b88831e723d8c00e80870c6a18443d4859d1292063c0fb813523d53ce60ed956b027d076e0ed8ecf8c8e3d0c69f4909a4ba1bda21ac365072d076e21a81db027e042c32389090a7a14bc0308ccd19a633146118ecf11fe2b747ad91e92d8a34fcb798b9d117644e412e953322ce0ef2767c10b086a018462a8c2319762424af481db027e191c39886fb127a1bdc6bd814d18d656845f4844b2e464182484c1db027e24242a393d31ac71fe4c3f4909821601846628c23199a334c4848731086a23fc56e8f5b23d2301c56f8aa7295e076c32396c51a7e5bcc5ce888f1176209489c85a109a24e1c6cf89669a7f042ca2f4ced8c22142c8ac4909886a076c09f810b0c8e1bdc37d85a1029a5344a578061199a308c66c8c5519da115c24c8fb70571161e2058ffc8b07019c2db807f02e1151e32396ab293510d60ed858703b6042c0308ccd198a10d42c186470e6262e221ac10b00c23334662854703b6160c085813f2caa10d4a2648658996487a2a3c1db0a8e161e09f853d0ff2543a2a3c1db021601846668cc50a8e160e0858cd919a6191c9658f55111e22ec89c816d0df61c0438185a112f634fc6a04547821604fc32387310df6534437b95a107b32654a2f4345899a05b491c42b9904a34fca6541db8216191c0ed8f4328bd076e0858061057231547b583031976334c5bf8b35068a1d3409f864718460f6438193d30e620b5466c854716ea2fa48c481db2355151e35e946287b304fc29e87710c8e4ad4aca83d9002e171c2f391ae87b3191c09f853d256a56540858f6b0ee2584c2e380190a1624b479c42b98c8e3c7415c400d83be0f2c00642b9821601847b584cb027e0d1429e864710ca4f4c39786e71212437415c836f0a8e160c2c383d890cb01841a286472bea191c09f912f0d7a14f495a91530dfe042c7b584cb10ca0c8c1618a7d0a16358a2c1c6e527a604fc29e84cb28e661fc2c190a292131324c3d4587827e14f432386bd0cf61b943b9810b099651cc98390a31022161c767890891eb23d479346f38ff21f1c94b82090de521966f896f08de71fe494b8f53281d0d1609f810b00c23dac6698cc50de621942898f470e064f4c3988cd911060074c0b8c07117a097c11b8345253e1f6a7a3c86521d604fc29c852f0de6042c0308f6b0ee6191c7c796f72bd257c42bc8f47117a5264b71945e9e8f59ec7c588871e8e5b82432c6f3021601847b58303198a32ec6698ccd16fe2cd43a6813f2ca259545f488650e064f4c39882d519b239dc5708a8f0f161e3c0edc1db03ab07548314865827e01840858f6b1942191c33a88bd25522de413495ac8de7042c0308ccd198a334c4218f6b027e1bcc28988650e064f4c3988cd91106244400e981715ba301c45e8f5b068a097c3db87db042e4a7e2be829890cb042c0308ccd0de604fc297853921d63e3cb7b8c55029a308c6628cbb19a63dac45e886519b223fcb478add15ae12647ad898323d2566c4b38c0705424a7a432c10b1ed622f462a95e91f1e0534611813f10ca24f46bd85790b1e31ac5f487db08964184134849b18795bde3b987712672059c53e806b11d20beca6146f3821601846628c23199a334c7b5813f0de61c0c3988cd91cee2b747ad91e91edb301c699c8bd25511bce0858061198a308c6668cd3108632ec7b586f31a6623fc56e8f5b23d2301c45e810b1ed64aa409f4d338216333462a874d027e191c43292b7127a1a2c35e80bb2b2a31ac5f485a108960f5c0ef837b142a285c6e38aa7151e28c44128793118a13b2379c10b00c2333465d8f6b1a6622f40858cc519a6210c7b584cb19b25bdc0858f6b09961dcc3b8813f1eda1bcc4b356f79be24ce41b7816f05421684220882d08922a9c56f8e8e9edb29f495488e93082530a699c10b1ed6132c6118ca1027e191cb4a92b729a21a2c35e893d01761bfc6998be918d65ed41eb81df124611249108df106de029c19183bd187a3db400652af8a4e354495754738dce4f4ca3995ccade3191c33a92b50d7a454cb7856e3899e50d4a7e8966adc359ec90193c68bb317642e9878aa553201c95456d98c121bfab6ad23704ca160c3eb56838aae1442b26cf7f12453ce68ab8f38ac27019c29c8b88aaff307c6108fd118492e26323867517124ad2379c6470a5e155c3ee851106461bcaaabc807052d547e89d86f70df616ec0b08fdf2b2543ce11e90f2a937191c37d91532569501e41c82ed11d5475e1f783b6a2a3067467a50b38e621dcc32392e12a3e2ef4c1d8b32a0c3308ca889151200510d632387310dee1bec0b38435132a132498e95a122a64ada7f5c34f1fd540c62649030a0730d4411b829ea0630e7c1b389952472)) (q (ReplayFast.packedGroup 6 0x5c60ed893902e2123c09f81f70a5e1dcc05782bb03fa098c128854684c704fc0ed967f04c50aee9f096b52d3a02020fbc10b03b602bc0fb93d30dca20eca9e41f7821654f40ed813f015e59fc0fb82639fbe0aec035425182ca45120fbc0af02e204fc0ed87ff1142191c33e959501ba170c713808082e3042c0ed80af00c248f2057c1db128e07dc057813f03b61ffc128873327a61cbc0b8852f0ce6098c69f835f1ec65cfc45381db027e191cc37893511d654cc31b8eb884c7076c09f810b06c24c348189525085a0d141cb8237046205bc0fd8419006e00e459b417184a24f4c39981f7027e076c3ff8171110a098a0b8c3a9027e07dc12880af03b61ffc69f88a706be1cbc39981db027e191cc37893509a23ae40b880df0d4e337c1d395b882e31ccc32385bd0c6e595439793d321be05c4ba58ced069208c42cc866f2a86012a1d4c13f03ee5954128872f27a602bc08581db0ffe24e41b0930d20620d14432856d11ea22b41d4456dadbe098a1d4c361261a219447a8637075254947b1848585ea23aa1d4cb750e0602ec0308ccd1976331466c8ca118d62fa461e8e7723b20032128c0af027e076c3ff825103b6229c0579529015e191c09f81db0ffe550432386fb02da24d426593d683ef076c4a381db114e15b408581db127202bc2bd870303ee371449a41f783ee15ec33687330ada57a409f85390a5e02bc08581db0ffe191c49a953303f6121426783a91d7215f42c6953b0c3a1bb4353968d07662e32242c6472a020974242457b83ee15b40ed8939021602bc32386fb029a15eca968499291201842c48cba8af704fc0fb856d2bd235ea2b6c13f03ee14bc05781db0216191c2b695a1115e22b437b87010f464f4c0b690311a750946323890883ef076c4a380af03b6357c2bd81f70e06094408581db1272371624c806119d732ec6118c5519b231ac5f4949d23b645aa66fc2610d4d094609f86bd03ee1cbc399857b04a202bc0ed87ff0c8e337c6758eb909a2357e453893499d718dc2ac859499bf076c453813f0af6094405781db0ffe191ca378f5691bf0714373cced0e011626635962b20c22fa22bdc1db128e042c0ed80af0af64f4c818945e8af70944057810b03b624e432386f70df634a40b68dc50ada5c6430a80691ffe00449a282cd1b5915b608580af07b10d2631b98a884a3042c0ed8939015e04fc3238089115e251c0fb93d304a261bc1a4801722b205346b188de890b07ec35e8cea869304fc0ed87ff115e07dc04280af0c8e094486f873302e233b43ea425183b602bc66f41f79e8e02be085813f03b61ffc0fb87710ee6003c12888af21d602bc24285391f1e4ce4af8816500d60d242bd8588815f042c09f81db0ffe07dc3b88773001e09440578485a8be076c9e98349027e22bc26782690fb60cbc2bb82f311d50ade12f8049053102be0ed894703b61dc43b981f7001e04fc12885391f1e05940358349015e02d40a682b7021624e487588af27c257c42c488410ada62940308c2318aa336461e849b244509460fb81db027e1214405825106ca598406f93d31ec6098a128c10b0c8e04fc0fb84851eaa2dd40ed880b0ee21dcc00788af002e00543a6893904a21c0c39993d32b9a22141a48ecf11d509460ed813f101622bc00b80150c8e0adc95a80dd2b2a22142e387cb00d218ec128823e890b076c3b8877303ee003c457813f0c8e12141b2966101be59549e986e70cf602e47b1834920861ffc1348d5f04ad12160ed894709093b3e30f80611976308c62a918919b12ab61348e0c890b076c3b8877303ee003c24293d30692005400b88af027e042c3238f5528be0dac267856d0ffe50bc13482572b92106c197867b15aa2ab22b6c4cf0ad9357e2bf88ea890b042c0fb87710ee6003c95a80a701565774a2f42b7802e076c49c816f26720dbc26584410b8e251c7ff4263847a1f2a12bc8a71abd07de767810b2a7a04fc0fb852f0216076c457808104ae4f4c1a482b728be133c131832e84af076c4a381f71f1e053409f852f0102076c29e810b1272095c81284851da2237e0308c5519b24b7c46f4ed1899e098c1b483bc890b3e3c0ed87730ee224e44748167090a530a12bc1f71f1e04fc297808121d61af412b95f095ef051459b80490829095e09f86bd03b622bc3b987711272042c26588e902ce0b0cc1c8497249a58d400e834904c6095c47584150b1a4ca20fbc10b2a7a191c09f81db03ee1b9457b4cebaaa610540a2456d8ada580a5c4cb9323be2e3a57bd6831c1a099404041f78ee204fc3238b892c264ad40c886ff0b8e142c0fb4677869a33aa0fbc13f03b622bc82341db83ee1da409f8d8b0d6a076c05491ea83b7076c0fb87691b1604fc8e4893b0c8e1c9c6858677021653840e28ea48cef021445c8f391ea515ee17f82fd1da107de0fb857b027e14e429e81db0c8e19dc75288b11a1652f457b4f858fd2301257bcaf72a8e55e22bdc1db0af6163c0fb4b5190aa30822c7c7710ee6003c45c813f0c8e23bc5a880ab0b1e19e27b5ccc3196a2f8c60094bb15ea319273ccc4d17aa39e4621458f8af2163c3ea457b821604fc0fb852f0c8e517c76b92928a8f1dcc3b888b1246e583c5b2857b1c4d07de0ed81f70cee151a7b1d2bb278d3d5635e96a28a8f07dc0ed86471a1644ec37d85472c4e) (q (ReplayFast.packedGroup 6 0x2bc05887730ee24144a678251033224e4ac04199899624e479a810b082a0664c4a89fd0e320c720ccc04f0d924ca40fd818f032e0664a15835d0881094640096be8217018464840b18ee61dc4057810b085e02c4128858d068e327c31b8cc318a631a461086e5180a41cc5098add126e5b1c66a43478ee2042c05780b104a210bc3b983470b1215b42c786f199361f945fd458fafde1f94ad3456d821602c41288d330b190d1e2c6856d068e163c66043478b1a15b437887df10ca0d1a589c3fd230d0d1e45e83469237419c63246f1989e1bc43f28bf28adb32342b68c468b1b098c7094251821602c4057842f0ee61dc42c68c8f193e31a46618c5304a218dc6618c210dca30141139073142a349c49b94af0f651b9664f97e92151094664f8c7d04c6301412886378b1242a2128cc692dfa2f3461040b1815e22f43b887f7214e09443eb826904be099449b90cb299e53c42be857911de3a8429d8d97016202d405584132922050c0cd874a8b1b042c2c6863718cd163e6288c67183e163c4328c028c6f330464e80af085e31441318c030b1e307c2c497ea8b1f0f545b88937199d16362c680af021610bc3b987710dca18dc2c794e68c6f042c05787710ee610bc2c686e50b121d3431b953112363e4c5898c9918be326c5fd8c3117ba126c2438a31126e366cb684b13b14623ec61a8bd303be24dc61f96c70e3244da48dc10b015e162440188bd085e36ec203825f05a2161414d8937042e52bcb0f87b31a4e2b7c7c998a526ca557cb5e46378b12098c48d8c9918be326c639863717f52bde9148ea69237628cad3884311f630b461a8bf11ca218acad146e5917a1b9434594e728ea200c72d899f0f46246c60b8c5f19362fec618844b1086126c74e491b8d1a5f6a3d1cc4d0d1a3122372c8bd0e9a1b9440187a310ca0d1e4cf83469213305c64d8bfb16e2328a1a3d8a511ea126c47d8c1719362fec225834691eb30dc6068d7517e12196bf498a52ff2219424d88fb2ee52196bfc8c35181a3aec41dc937187d1e8e6268c0f189e210c37891190f66349c56f93a52fad1bc662497e928851b9613189370dca304c63c8c5b188a2fdcb1d975519011b96a5786e50f46349c3788adf2cc51e8e7288171183a331c315947923111bc66938dc315be2adcb6098551d4e0cfc60446e5988631346278bf30c6f18acae8458d815e042c2178c8d188e16342b6458faa6251d2128c0af117a10bc3b987710fee0944853891b29e21934a3587c330fe24dc477982530e2162a2c6d7890b130fc41af942e8adb321445e856d0fee1f5c1348fb88adb305462e88bd1916210c2b68c711006267cbc4456d9c6e2fe4131c8052d7d042e085806119a6162466282630fca301c2b6945e8b13328445e87730ee2094482894cf1e8656b22bdd1a109d5098e0578061192232846358cbb19a633345e18b7f021633843b9874d198a210ca2f835f04d2133c1da958f0a8e50d44b383ef01e62eb40838c0717d2027c05381df0f5e31fc2bd854b04c61a222bdc04b015e1b34670874d0af62a74547878f0f261c0c30f9491174915ee3d987b1042e144c1cd859712425b62131ca7314ea370c545884d0f661ec492082628adb133c103454786be57721aec0b12045094694b87f904ca62c4a67855719c5042e08588bd04a201846668cd318463154635844b06ba0ea66629257252d0d7645e83a9142a349c8f4835c885b03cc34443a9917a2d0c1ae4349917a3b2c1ae42518216157c0578ce10e9a09440308ccd19a632ec6118ca118d63314648871b1eda40841a4435da552301a1a4c84317862cd48f4822707aa0cfc54e8a9f1b0a27dc50c907f04fe38e4738939e84a3132c12887730ee21fe480095f51d410b464038d8e84c71474014410b821602bc3a682630e060b444b387030ee21dcc828874d015e347c39a888106923d9c3fd80610f9231fc6698cbb184631546358c071922085c760844b07aa3f9c5454349917a5afc3eb90cb04d262da168c06105a10d16b0e8c8e85a331fc6668cd3197632846628c911d7e58b4728426392ce098c49882d084c722f43b8877320a25afc13187d529e2432a131c7710ee64144a67810b11de1dc43b99051299e22f4131891b04d2005c1b842d18ee21dcc82894cf117a042c1a28f670ff65c5c477806700ca0b441ae832f04d20dc400b80b51d6d0d163b8877320a2533c45e810b1036097c13188ee85770bcc16842638fba157428580170dfe162c589970c84a323b43788d39299d076e92b87d682171dcc3b89051021505c6c2e8c88827f196c644410ba99e5202057c1db128a076c4a3826327a6076c05788a10e663f7c87e968702e204fcb3f864702160d1403f959306ca037c05c81c91269042e13193d303b602bc45087331fbe43f4b43870304a205c4085813f0ffe24e415d834500fe018449a8499037e13448708ceb0d7a036457b4345815e042c09f81db0ffe094413188a127a61ccc7ef94e10c6e1704a0342bb83b6228449c96a52d864f5a131c647015e342c085825102e2076c450951f29c10946057817103b604fc3ff81f7810a0224abc8ea482e3076c4a3810b2a7a02bc0ed82510c8e05c409f80af03b61ffc80f81f70a5e163c04041f78c8e407c09f96611d4105c605781db03ee05c4128d3d30dca20ea0fbc10b2a79) (ReplayFast.packedGroup 6 0x22ec3b982d118fe54ec7289413153a040401c8a510ada375a415cc6b089632ecac58b7f166a09844159139034a1344a27893517d2223c0ef91171c86127450a8a17154e26ec5478d471e260aa434296dc905731ac2258cbb17862dfc59a85f711761dccb918c7f2f5a394454a8a9f1eb6260c50c89991c1d20a644a90a08c0f4d643d186190c0e352a3f6d45f22e2011c1318f430c9a1fb471e807f29c11fb61af80af04ce08d410a9513059d1f869ac82610f46513c6a547a384c2168a093cdd9024e3d2226fc10323ad049e49c80af1bb25c0409398d3045a020c71e84de8ee709846ce412786be3764130954325660fb49a8812716360a52303c7fb308a5ea40b08da32c9a33d22a7c80728de3cc4ad54047816224e4057826328be0e7c4ca84c906ce223c45d8f27034a05b46d98ddf088e5884a04891f0542082c1078f8d27ba17342f18b9101e6040c3e483bf08363b3413685a119c2153c2af8061166a2f0c65d8c91199a31ac6628c2317d2210c0238aa51055153e085860719c2105c08597b312022b1c5668acf1b7e370c6bc8aa31e46293c4dd8171242a4264415854f1d265db23b8c1df17b10ea600783a88dcb096cb1946778caa334c7c28cc28cab40848fd8c068c0f32ec6668c7f2f5a33122a7d1e10caa326c5948c790c5660343ab854f0c0d195632a8c7b108620a232ad1e113e6148c7a5980d0a9e39fa20bc41720ee31fa322d84b1d4518de63f85231989163e6448d0319690ea6be988a50026004452d96cf14ba5eb400d42638162021405783a9117a10bc967832905a202242c7826303ee3c943d0458f917a021404494cf0fae200c8284263811202bc1d488bd01624b3c1948085085e0b4412e915904c6200cabc458d99aa487461d455191f6317a260c5511899098e04294ab011222f4967832920ae24dc49f84cf0982414413194df0b1a02040278905016a508c5a494bf2f1251a482996108adb152c7a54551997a30d465b8c63196a212c90e4547988e31346278f4b1889105e3f087ec879b0f3467441858c1206121d4c0b12b510d26b3e8d55131a113427242d1802e1f740ccc64d0a16437a058c0af0e9a1dc43b980b12fa660ec9098a39001e22940088037007a1a340cc86450f42006c52e83472d9e0d247848a8112f6478c9a18ae114b6144c547880305a10d764a18bc4869324dc0cc43478fee62c2168d0d10b310666a9e80b1815e02c497088b9033224fc4a1893703520d1c1ae834929ce1e8ca3e880305a23ad432788371e362104b608ae31302095c3468c5f1862327c7798bfa84af318c12b8cb886bb24dc49f88b925c21dcc3b8826922ae1f5c3fb8803120a15748b8942f0b865a1c79c95c52e9e162a1a4c0b1033202bc0d48937128624fc97083491f260d7462f96bd1862327c5fd84511cbd0d761a4874d01624b840cc893f12860d1c7c998a3215211440d488b90606095c38c8da715ba2b845718a6914ea2a3c4c086972b0e5f0c75f878b0f1e144cb54861f0c464e840ef88030a960b44344809f11f60d3601889b084af30d45ff849b04ae3bca1a4c199126e55821a3c0b1033202bc0d48937128624fc45c92e1188e323c62e8c9317f20d1c13485890fae30543fb83d516e2322a1a3c0af033202c44a18c5d127e323c0d48bf925c2311c49b8c9308a222e4617929d24f6095e8a48a3083532014b394199815e02c40cc893d0982338445c92e106061d344a3806116fe2f0c65d8ca11922334c66c871928be0e7c13491570a96095c56e8ae114d229d4547865b0d121e2c3c780a10352044431189b084af095ca4e4199816222e43b8819928be2ab413488610fad06664b380b11172018466981990fbe59cc75a8c07106e21bc8104199815e01846488ca119a602c49708c5518d632ec5e18b3511721dc43a6945f04d2133c3ee95c30fae06646628347180e206c19f855f04ae308c38d844b239641cc1138a151b8e349c6d28a311c9a09fc57a8045234e0d221a3c0b104d222e43ee854b0fae133c9708c55015e32446508cbb19c21dcc3b8874d040e0d1c4038c231496292452786c920a231fc2ae844b1b8e29c454694cf0c56170c72186890f2656545f480f303a251121a3d67304be168c4038cc51e9631fa12bd58f1e850666437929703161572058c0b1128606640308ca0833302bc058893d117a251c670874d033223cc5bf8bc3199a334c65d94d319b2211438c891115ba2b847ad8a6914ea2a3c32d8ebf0bb21e2c3c78c7f0c46060412b82d1013e34cc60383a9063b14743f2802926910b4645e8e271d41095e63f8bc316fe2cd43ef88070ff2301c66293490a3a08940148e670142290c128c5510d110666057810a816302c449f819883b71c64af24199816222bc0cc87f503b5066605780b10e9a066449c82510ffe38a475082d119c201846508cd92d8e2b74a2f8a7504d2151c12b80f30637152c34442d1915e132c0b78df11b720c6c986863b11d64aec2f3933884a302c449c80af04a22df4085806118fe301c3f58cbb18fe336496f85232e66333215bcde30d2d0666058877103321ffc7148ea1002e0c7415b945f04d2133c1b586548577018462a42b79c5222bc1a6825f05a20d1c15b82992aae105c2c084cf0cee0aec4754347915e2b54498832e863b005c057816f06de24e477796988333)))) (q (q (ReplayFast.packedGroup 6 0x160e7ba8ab7295e160c3ec8df304c22ac4b8a4583a95e1f7c40290c12d910d6e44181c302d605846d48f8d091e01fc288858300d60d6c371c80519e5191602383a91286223c0578999085e52bc37697b301621f4c373921903860eec1fe83fb0dc62ac4a3443ad8b66223c4cc8047127e52bc1d48943015e10bc05886450e06575437d915f029a168426083ad0b1a5eca322c0af008e24fc4cc94af0b66223c30394e70752250c0d2842f01621bb44f997b32fda16340a687010b423dd4544945111f62c745b39079193e326c6398ca30fc6116a303cea318750e8624d83c107411636a57858d295e191490e8607199d1bb66498c8f19160d143768c708dd75ecca578f75156e5b24b2e8451057116ce023893f0752250c0438999015e02c449a8499039211bc476864d0c9e627c2ae804f0fba1f54b9b8903120a5bb47bc86ea88df24d42688087233245821d4c3a9008e098c497846f0adb200c5e0446f815e011c21782630752250c269892f127e2664058856d11da19343278ba10106099ca548dd72c6605442a587df1206241402783b913622b0c16793b5042a091c80e80bb0e06539c2d9865b14d629a46938a4f15ba11bc8329207198e394466a49b18dfa5d840c7945c8b67324c6238c8f13623ec22b6c0af008e10bc13183a91286134c497893f133202c479995f70b661c0c37b856d295236622d9c999008e24fca578943015e10bc2d98c93191e322c1a28c7113621bb63f18a988b6702bc0238263133202c479995f7127e3cf4a7394af085e0ea44a184d3125e12644f98a431bae15b456193b5149254ec30e80830b661bb43a5819f0ef202e41d981010fb6527c40294c728d228c4aa694951ed5292600791591492437a2b6c883015e10bc37d86f71492020c2d9816500d615b47a1848f06b515b6057842f100a15b21adc35b2999292600785830b8d290e0578047085e266413180b11e6657dc1d4894309a61574308917121bd27ce6298c4f18ae392c62249b1a9ce52bc58c8ba716c632246428c93191a31746478c8b18e2578444987e315be2b846cd93471e462a3cade852103ba600a1d4c047015e098c0588935127e223c45d83a9001e004c00888031fa5266649b8046931323ec61643ad991a323c645834518e21f8c1d6931a92030334732487d93be5412430c87d11d5151e3fa87d4884b2b0cba78a0287b3151c6294127987230dc98d8c3a808f098c0588047024e018465d8ea5116224042e08ff52dea22bc41f8cd31ad61f742a5855918fe52942e0883f0542126462a80af192224f41ec8861123a31ac7a58c232926292c225814d0849240602380b104c60fd4a2f43d987b23312457c5c11a865bd48148d6b0fad2196107826a90c322dc49e89352a0254d4a9d85c1116e021cb7a883f22e2347c58387edab22524a1facea5116213445d043d990de58147b397dc824f02c402382631d4a22c42668ba10b82473cb7a93e2808f02bc13180b1008e049c0308cbb192232846668cd90e320f6462a894719a6534c99d851315ba3d6ca2f96f3117644e43f68c232f422fa47bb83f506d2515c3e78b9d04c247a48658cc490571f0c9bd87c730fe61c411a95ab0ded0f6605881270972098c49a88bb07b2517a3f6c4bf015e0fac0aa8657aef63d0a1ecc39f07b23c9a303cc812f5a331a1ecc4bf06ce05b426f962104ce3e02093c0b104c602bc670804700c232ec6358cd919221c641ec8657024e31546d38add14d21964289945f09a244e445d96f30fda1fd430347ed89a24f5431b46578162011c1ec8499015e33840308ca1197631ac6488cd90e32098c32b8a892f8633345e18b7f166a308c7228add15ae29a44c18e93224e049c62a945f09a2592489c82af05620aa42fb911a87b33b9c49a41278162049c45383d88caf33640578c910e3235e46cd865b1c8a24544888da70176308c22492df18aa0d841cd84df046a44e471e88ee8c0f3d0c3e382351c7915b649a84d10dca4b0ca6e44df82da133422042d1846a56aa093c04712cd029617782cc808f24f449c8ecd28be011c05880af19c2098c0308cbb192232846668c6b18aa02943f68c230c0e112c60391cb2b16107c093913911765c8ca0790af18fe28c451a862b0fe2277c79184271a36208497841279846301c8e5917118d6134449a888f2462049c3ef87f105a231fa20fc44b093a0abc98a90ae85a361b453e4127834a0cfc2258b7f166a049c5198a3514263c8c229906311ad049e0d2833f16fe2cd42768af503a22fa40818f8d039e29f40b0938f1b460b5483188d71572284c1bc8217303502960578c9118aa31ac65d8bc316fe2cd41cf80b104c633141688c23024e1954603841f227217dc45d9723069202941df84df0916480c490973089bf22ec1af80af192237ac63f85591bae38f47a1434990862254157896b2e42351a052c843067e029407c8cfb133626244f48349146628d47ad8a6913e2421472890c5131a439402280cb0cb50d260c18348883f0cfc42184d1126a223c4b58ab715822a8c4c08d4702aa2fa4243841f15e905561af84de81f341fc6c0884c814b1d6c0eb84eb146628dc7ad8a8f109a1ec43d997c32482147432b802902aa03e40524127840e134409342d198aa31ac0578c911976098c05886d11aea301c5ce882b077e0f5c5f4944f2272) (ReplayFast.packedGroup 6 0x95e02382cf015e1fdc09388b1214e10bc0588ea52a6a09742ae87d704c60e1413582090f8e144c10788371082250c49f899906b65e4cbc49561070e575438c8256870f5e24a3a8e4086b7011c16780af0fee049c45890a7085e02c4752953504ba15743eb8263070a09ac10487c70af2242c1df8513041e20dc8ca8841068623bc9fd86e91286134c0df924f127e266424781a3017655841ad83872a365754aa682571d522b2c60a43878cbe16521c2c0af008e049c45882cf214e10bc0588ea52a6a09742ae82631286134c3fb87d709322664bfc825b00fe5484ad58f1b15865dcc6b58837108255841ad88fb1a010d6e5348add2d823e4a167c0af008e10bc13180b1024e3a944588943133224fc23784d3249e54d424c83a910061f5c26093c50df65aec2dd88ed0c9e096c1078209106e210444682d500ca0bfc6b9842f103a1b44a5f8385070e0b3caea835b2c350e166368c4318560e1463242cf870e0b3c8c383bf0b662b74bb145b394263e4c1ad901289832b0cbf98d6b106d11be75283f509a217047fa96e52c7d0ea64cc80af008e02c409388b1128610bc75295350932207449f82630da2097487084d30aba06fc3d087d5100a240c48294e90686013c0a48015041e08249fd9789106e3de42dd884128d2223416a87892fda1c64167d01b1265049e05780471332049c3fb893f26f610bc13183a90982250c982807b22e249f445d846f059e134447695ab29d63e3413395b524320ed43818ac330e25d343e185130b663174636934318cd16ce2d995e515ba2b8c53489810cb24f9cae584612b9d16ce6498cbd18ae2fac9ab8c24898302bc02381270fee10bc4cc80b1127e09744a184c10e0655dcbd4814d0b663174c328c628b675184aea95612c36211490e44c1815e011c4cc80b1127e049c3fb83a904c6097423782cf2b56250c21784c110823fa43e28513042e08d42d98c5d18be318c6368c6718d21a349a145b3aac22bf4af292bd0a9f53d456e44c1808e250cc5280af008e2664058893f024e1fdc1d4826304ba11bc16788ed2b56153c260888f1286069421785952ac2244456e8adf15c629a45098f23130216cc22886ad2f2620aca3a94bf203657ec28993428d5b52fc22886ad186230d45a98b0918722fc460683d5067e114c20f958b20c62352356cef30c0f23ec5fd45b3989a312461486970a261f1c41582170136303a2cacc93188e30bc6478bf90b1b114477991db122d153e12d822f0de61f1410a85f105e62222260c0b1008e02bc49f8263024e0ea423782cf0c9e19344cc87f726f624d482b93c52e6e2b0cc3887c488df1fdc5e08d4b068d0ea609380b1008e24fc1d483ad815e1fdc97b963304ba35348b89736875302bc02381270fee098c0b582cf0c9a193c81a42cf815e011c4cc81270fee4dec05886f70e022b0cc3881612f4601aa12ec0af085e250c348416b80265802093c0470752250c4cc80af085e24fca5782cf10060eb4447892f024e23b4ad5816b29d6099c7c69219076a03cc08190192e2a0efca3a96c715ba2b7c7ac8a131e465c7490a970f2e365dac5ac954d2fbd05ae4cc80af02d65e24bf687192ac105ae0578047085e26641d48943127e52bcc5281270c9e23b41d6892f111e0b3c40180b12f120974a989475297e5fb40b59709120e4c0420395612bc22b7456f8ae114d23c8c54786590a26167c30f88d50f2a0cfcc30425d815e011c2178999127e049c1d48943314a193c1d6892f111e0b3c058846f029a05ac8c397f9077e52fcb6d97152ee2578456e8a1311f6404a0b5c08702124b1c0e7806703363d92093c3ad125e0b3c4cc8047127e0ea44a180af085e02c47998f3d02d6049c38186fb029a1304a8d97890e32557a0b5c08702d6153c12e91bf22b1153e401855729d64e820b5d16728a6155c9d04127808e24fc05880af13323cf479983ad059e0ea44a18087085e049c8ac814d02d601fc47798a506c611be44794af08de5fe4a5f97152ee2487447a8c3888df3e4cab08e99243a29a46804127911e200c49f85570a2216542d086c71eea28c4c5297ed1f2658c456f8aa72d5e049c8258be51a822f8a1d6c047015e0b3c401893f0752250c0438999085e02c449a846f0a9e126426881c511da193432787d72e6e52fc1d687032a3655dcaea8f6500ce53046b998a306b623d21d6d4bf314a5e2440183ad2a6251d40258f792ac2241caf08add14d2196432d85130176167c1cd94c10c810eb6a638a311f260d6caf58c0c86b7613c47d8908859f2664023893f295e0ea44a18087015e10bc13180b10b66223c497835b11da1934327807f0aba627c70983ad059e1c0caea94610c0e5ecc2c6814d0dfa16847ba8ab72d9225ac38c8bfe8b1b5ecc2c684c08c0f3ec464943ad84ce1ab46ea42cf911e10bca5786ed2f66539c4f98e130c0e5fb42c686eb029a168437e8ac3059e4ed41d687d92e6e160c322c8fb2db5160eaa58d72875b223cbd98e1329ce52bc48287cf042a091c80e80bb0cb633fc53584511e465b221adc5b3125e011c49f83a91286021c4cc80af085e098c0588f33075a160c38186fb22be2abc1ad4583815e26640588f33111e539ca5780470752250c043842f04c61bb4bd9864506b6456438086fb0b4216dc7ba874b136a066c0e780f302061b2c2c18f432e1d)) (q (ReplayFast.packedGroup 6 0x18ec59488a90be223aa08cc0ff0816046406b8fbf09f6102c08c80d70869134e0308630823307c45ac806b0816012440389fb09a61b1c2aa81190aae4a4a2aac52d252504660f88b5900d6102c024880713f62cdc26986c701fe4a4c2aa8119150127f6023813991ee349208cc4d3027202ec0f88b5900d6012440385990bda187c35e86c31e32061408c840b166e1b1c2aa968316fa19343ea87d9111e27f41c9828109fa130c4ae49fd89a61a2c36386bd02321b0c4fe8b590816012440389fb1dea25dc1ca8331266e1124a57973b11aa2ae455b8a691b362ac4a188c92823307c45ac806b0816012440389fb166e2b3c58c80d70232155c296859896b3201c5ac4b7d91da144258cc48301fe102c0248e111f7e5bac1b281eb0aaa0462567c4830bd617b44914ac79926328c65887051c0518c64fe8cd3192232bc66c8cc51942215498f874f226e3eea2aac52d0026155458c41f181fe102c07081f11f7d161e2058049207201ac205804906a618ec77485990a5a00ea269cac70c6203fc2c381eb0092102c0a380e5100e134c59b80131e0d2b1e07f80490816051c06b858703d618c45678557007918c65638049100e15642ce863100d62d6611b834f1de92b3e1168f0b00211dde3bb80470ef52b1e20580e103e23fba558cac70cb503fe567840b0092201c59b80ff1e921564558859d01ae183c6f0810c81ff201c205804913f62b3c07f81c903d601fc7f7855701c216742cd85e928025b9c0354acf8d8e2b3ca6b4b3784be0d2c14e4b298ab22c663188598959f1b1c40393d128bd2b1e541870519612ac620580491fde16742cd81f10bd22ab6a008a0900d52a060f58fbe94fb3e841308efc94db1fe43e14a499992325423794f91c9102e605c86bb0a7a46a47e0823510f126de837878e90f319243258a7a817304b405c8a1101ce0fc46f99507072e1efc0d0867e817304b44db86b7197e329443c8a4917da02e44b149b781ce019c9018907072d21e6201905f025b0d7c7cd41258806417a05ccc830d5e202407388790f861f1429b8235283629ec3258f9b101248cc4ac806507e20e5c0c980b9020a58040928089025a429a43cc95918de077c3bf880901ce210443c8cdd14da1f04b138cb320de1c2447d878f18822a241f8835f1b3626dc1cb4a6d80ce1f1c29b941b261229761f897d8949339f40278a4381ce102435f93cf0295280e19f87f10efe1fdc3e188411d4e2afc547906f1d8127ce4a68cbe93634b644ccc3fb142124ce40c84072f49242648480f3184e31644a78c6f08962fb43bf8c952fc2371c518894b2f5e31bc1eb81df19ae43fc2768499067e0eec1308c0a9213309c62c894f18de112c5f683d703be242464a87310c8e252c66b893322f2320c357862b194a5f644cc867d293602ec3a6811d22961e4a4ccc537222223ba499c94f194a309c62c8c6f08962fb41eb81df0d32364463797d9184e31642258909192a191c3988933233a4adc35d91b722e2457c99f4933984e31643bf8c6f08965f644848c950e62191c95b894b124623bc88883690a6e141c2c5915f0dee3e2c6fd877a921331bc5f68dd32fc123d61b083972622039c17e806a90571fdcb1990568fdb084c80688370bce20fa3c4c461067e4b94272476989b60dccaf246ed808e312a375c3d708c21c3c53646e7842223b4b1987d7116a20bc8af80108d5b24b449781ce8b675be450144df808e4f0a269c7fb316111be64a9741199102be31b8c90808f011c4a080ae84c74d94b2b8add180630045fb8f5b1ca102be05780610d5a137c62a8047116e24ec66c87690112252463585b315c6260449a808709a62514669849908de1e8cb7a8c072a7242bc1318c228d5b011c05787690752517a348c19d2ddd173e11e87c48b674d944208ff689bf170445b80470ed2352471e98810e025a1cb5643f5917261ba1d4cea5099e0fd2058c7fb246502be0308ccd008e24ec66c894519a62114057894918d602c42fb8c9117862dfc3b4877f117624d424c945f09923154228936515ba2b5c5718f5b130626041d48c07067e139427483e10852109c15784c0875322ec3b987a3075113060d3817922b50eb6422884d063a1ec212ecf23024f187c68d40b180c2011c4a48c6b12763364666894519a62114057825d18aa4d94571898115be2a9c7918add1426114464880b1227206945e18b350ed21dfca2f96d7111e0eb40938c07067e3e7c46a84c1239643e47218e7109da078c4ea88250b9e2632260c061198a13440578c91008e24ec66c894519a633343b48c231e8605548b8937b105656ac18785131f1a4d0c38195ee824f1344130944f040e049c5f4425d80c23334023893b19b225146698845016244e43b4816d099a097456f8aa7126a517c447945b104d0eb656f8f2315ba3d6c3ef896b180e1fec40383a9998a394463f43879b3657821c2c72d2a720d6e11c8d4e859f004c007801114b9098e04380470ed21a447a1835f22e238f411a94a90fd909760b680470ed23f444bd84490e06137c47686fa84af08d4c0d41279c86308a058c0470ed256a2023c0b104c6011c09388b1059e429c12e83f504ad09762ac83ac84af02bc023812711620b3c3fb87d7128626642178263070a09ac1078209106e1f1c420851304ae317462f8c6318da310c34b8de328cd) (q (ReplayFast.packedGroup 6 0x2d345a4866f1e7a3e6a7a9cb45169a3f4ca1083c69e8f191c5a68f47203e3f4a7a3c64700321f543eb85050ab6589c7a387771dd60d84a9b4f47969a0214135835f1e7a19bcadc4f39968a1ff479c8df9a05e611c6fc4f3980b6471c9d1894b127e255c4ac889f1f362d148db864706be56e405d8f1d1e8d04ae6b7835f02563bac79c4f478d163d1c65f8c6f1816332470c8cdd17da320c66883e103be0104b36939a9e8f422447b8c9918be2fec8988ca3193a53cc6244f3dabde4f146d44f39929624fc4ab8f0b11ee3c9682d8cdc9e1732646518709192d3c1e6b78ef58ffa3bbe1af94ea825735bc4a5893f06be1ff44ab805b12b22ca477795311a1653ac0954d0b8c9a56ac13383c682572ca4217835f07e237cc685812b077236a477a8269038a1352685d53106be0fc4a838d0b16913bd6594842f06be0fc438183b91b5209a47be86fa9ddf255c6b783f112962ca4217893f06be1c0c02d89592e125dec7778ef512ae1c0c6b783f106be252c594842f12b25c24bbd86fa9def2d24053942c9deb0d7c1f8902d1efa48646d482672e86005c8124eefa8261bec37f8ee98c261552773c64d0c9e3f4c12d83c69da3586c61f4b178c8e538c58b807f2a4653fa767cc3311f6325a75dc89f10693ae647c8c589d4723e46374115a9ce328c64d9575190a31cc08a96bc9d4311bc6378c5927fe378c6d34e9d888a10fc0e292e2895b4454256959c9cff40ec66e4e61a022325a714d2f30cba37466408523198d36fe61984a718c1016e02d87fd261605ae1f88d6e80b71ff402d801712ae36fc6b78df307e20d7ca758dd1214e4ac493e85050ab609a4365804f0f8605ac70a88849ba3255c02d88db1ba136fe49f805b0ffa608c73085370c9201ac3e18fc101ce241c33e92bb025a0e5a6cecbdd19323b1462f45e998da1c3c62e405b8ffa3f4c1b2981f304625644a5895711de3ebc05680b31b7e221403587c30a7617a47148d9d115222ac2ae805a9c530d946f983f10d960e5c7519829092536fe4ab894b0ffa3f4c7d7836511de193c594893f20de02cc056981f12b2019c6df85470fb238a472f888f1156236c13587c307e260a46d493050a820e5c24c9793089239fc4958aef15e22a3c4c0878f1d3a4dbc62e81df17b53a765f58c0918da5a1462b4e7f99ba31bc6598e9d181536fe4ab894b0ffa3f4c7d7836511de193c49f80b7016602b4c0f89591b7e39fc3e98ea31d420e6475bc3f11f353a8e204953124da38c2750c74303fa068c1c68d970d96440c5e04dbf92ae252c3fe8fd306ca23bc327893f0166607c3d5895906e6021c042855d2f2636fc1358df3305236a42bc849914da210475088f719462f7462f8c9917f631241f093b09d4333746378cbf1966507474ecbed18b20f845624dbf8ffa1f5c46d87c30af236fa74cd0bf0f1d39fe3eb96331156003a72fc54711520d1a726c451122d392647c8cbe9c1f01f40914dd1913e1ff43e195a1115622a491998230a0a14c429a80130fb2013c035826b1be60fc41af969f1ba2040c7074e298a8e229c713cdfb197d385608181e51c1f03840a04dfb91ee32626e8cdd11be314c43654dd391ee32fa6e2c8fb193136fe6f98d6e9b3b1f5c475910104d536460dd81fa9b1f30d43a98c329a03502468084409af730d46068bd3185645b46144d5f86da4b726add5a500d527ce76d8ebe80871afc32596a2807f3b545348c950abe11bc4f9803f008632fc32c871930d5010e4ab803f93e6157c2378cc91eb6335c9dc803f197e253477b8cdc807f3d6c64a8f4f0c5615d46ad803f1eb6085c11382291816483462087b1142629a45e58b3d1082215466e86590e064394491898708923b2402149f38abe3d6c6bd89f32772357c66e49f3992a1a844f94d7b992a1a844ab8cbe9abf32543548bed0d16157c2378cc919ae21548768e89181534fe486877f12c620244858d3d87fa3e6a69dcdcd00d534e64ac8c6e9a631fc419f8a151b4a34c2699c23d00d5342e00c8d0384120f1a680c36f2add238633d859f0c96238493e4cff8a7a1aec33f80bb0f8e085c1c04ced844e1f9442a91dc99d7284c7218c948193385419c80c9131933a638597fe97434c7c6484b55991632a43828cb496532a0c6588cbd0e0a324a567d86718ee1aa45f04a7d87fa0d7c567880514f92b3e5d08cd50e121eac5678ccb06be0ff43a7877f1652005400c8ce9248e039435f844907322454b9b8ad7076a3e044ee89630db224bc2d08b5499d30d7c368849496531eac5d08cd50e122b3c665835f07fa1d3c5a480bb01ca323c346865b14ca35e44ee8a890db2168447b8cd711623c045944c5181762d225d2c5390cfd2e3640294ea959f2e346bc8acf1b360d7c1fe8dc312161f7c9ca8cd5174324dca3d4b8d91ee335c49b88f719ae2a2440e835f07fa1eaca578cd50b122ca44a18b59a5b20984a09880502620d62594d53107fa013ca988c7d0d2a1c243a78fbb0f1e2b740e88a690ad22b3c7718c8e963303cca094acf8d161b1c35f8c7d273a323a540c5231b8635e48828631ae7219722c3d8470b8d15560e58776886b0a7414d834f0489102e6f09359097a34f20f8c5570a62166208cc06b1b463e9207fc40b009203fc0f88807166e27ec5ac806b02320d4c84e8ef5086a28e40f5814101ae161c2ab9736886b) (ReplayFast.packedGroup 6 0x131c0b948a586c211e4204839701ae03844528394836f102423c8361072a0e5c06b80e1036e2296c0e82351b4660d429a85eb8fee1f0a0dbcaed1e462bac7ad894d081211e495c842f126e0d841ca839720de252c07080bb114a06dc65c8cb50bd61c0c51388411a1a44840b88f9f2ff22ffa2f5cc99085e329c5748a0115d629a409f86db216e0534bfc8dbc836f11e4204894b257210bc0db8cad193e29f466141b795d629a42048479257210bc4a68361072e24dc83780bb0bd606dc6439107192d17ae4528aed1e462bac7ad894d06c211e4204839701c24ae4217870316aa289c4208d0d0bd6321c6558e51112231d47cf97f917f917ae2048479257217ac382908c8bd70d8423c8409072e02ec4a688f70ea63214a9894e718e6196c6fb8ec0836f2bbc5478ae914022bac534836108f210241cb80e101760e544a5894d0db6053422296991bba082c17782cd29ca01ac2f785eb13461e2c4fe86c7036d27f632d834493471a2ca7381b7809206da452c94b126e253c4a6847918c631bc63488a508124ae42178c5d18c21c143a989fd1d8254c462d48a5929e252c634893718de2534631847917ae22945108c6113461c0c5138a25145a0fc4615894f126e3a8a516c36108f20e541cb8b4d1bba039c172c2e5263928961b08479080e523cad2839711ea037c0738875246a05cc04281c5059a4c72510c479129e2534631893718de252c6348bd72be622924d1c479129e2534631893718de252c6348bd7114a1d4c4fe90d518b6253c49b89a318dd27f63a983611512280451049a391f230ac1f88b44914b31941b0842f18ba318438286a50ea6229462d89a30f16187c4fe8a6513ba288636d88f9029a30ac22283f11dde28766ee839493fb196432d851301760e5c9808905120e167a4d1c70506c22a2c534865b017623e41cb83f11855229638290d51bee3dba43ec3c70a1a1f622cbc8551f750d760ef86af0f290d1e63c884318f50b3e3cc86f68273176432c412790ea5c0a01ecd0d124500dea70801ba42604e400789411149004e0ab81d3093e1d9407a887d1345003e7ef804717620b3c52d877f0022003c0098fef003600f401b89371e122e144a18bc5068e618c3ef880d103228b4932913d1f764d1c56f85131e46049c2cb43479fbe011c0098011001e1dfc5c2921317621d3c1678a5b1e9228e436386bb14762af447d8f291522358489f42cf8022003c00982cf144a20147e942cf8022003c0098fef003600f41a38a2d24260b3ca7b8d25008e2ec43a787af06b90b3e0088013001e27f455e8a3b1fbe0044009800f007a0d1c1368a1d227e28b47f7801b14721e844a18ce5059e2f147938d75144128760098011001e00dc7a4985b25b527f6008800f00263fbc00d803d068e28b4315921327d227f450e4ff78ffa439a7f7c93f1fbf53dc6924fb980ca0b049c84fb5921620544b14d578396041c9248d569f631ce47da4fa5992a1c6466e4f8586be4eea6e8cdd10cb13dd63a98f288677212419d4f6d86be100c90c8d9304ce3bda7b2cc87194e361c6584eef900a3bba08ac62b02293d8e9d790689eaf429c9b887d89eab012c2cf4f5387f640227a3c6490a6e19f495d87c89e7b2ebc0238bca8007000c05194110db617fc2d74f398eb21d3c6208047186505f60ee817d09d933e64888cf921d93bd635b91ea9d773adc04e416b82d60272750ce771955374e03287489aa724947cd409d92ae24fc6a9809d20dd045675d8794813b255c49f809d1aa6389c08a96251929045649f8dd31296255c6a9948b12b2016c095809d1c4e3bd4a988ea10eb2045277ac94b127e255c6a9948b12b204ac6e98e271e721d646378c591b4e2b745348ef49e73255c4a5893f1aa6522c3fe89590256374c7138ca518be31245ee914707960f846188eef17f53bd64ac89570256471c49f894b013a354c6e98e270e9a1a2c3ac865b017623ec620835f2a0e5decb84839705f64ed437d4dd39aa6027449f8957085e41ba6a9c09d1ba632146e989571aa6326274cc1df1d313b762178cb29aa725644ab894b013a374c76e8a6915ba5af43fe895900b6255c09591c7129602746e98ca314d22b7448a84490d160d841cb8a6915ba35e45448c9b1b3a5b4407080d71aa6327276ec95900b6255c09591c7129602746e98ca30d16326c77a8361085e19645588523017631cc1cb953108923b746ce4ef5ad7a2b8454781152a62367275dd0e31515374e4a5893f27b23bd4a98805b1296027449f812b12ae25646e988f7192a11bc7508f7b085e29945348cb313ba2b7436c89110b42210475d8e7e9aa7439c44f904f1aa640aa77ac93f12ae374c4ac893f1e8e24fc7cd812b127e252c8e3868b27b23bd43c781df300d3bd61af8957238e0274365805b0ffa1a2c49f812b15162a245348d9b1b4e23dc6648c9518b239dc32d8cd10176227c93f87292a0e53acab9409d927e3e6c77a893f12ae389c4ac805b12ae04ac8e3893f27462d1479c8f9b06be41bc3458f3d1936317c5fd913118e636741f0804103be1fac04e4f3d92b224fc79e8f4791ee31ba79ec05b12ae04ac8e3893f27462d1479c8f9b20de1a2c47b835f181638645f68c8307c2077c020878f013b2a2c7ac809d2e72048a79cd1c727461ff449f895700b63ce47a388a911563d4c00c8013025a))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x2ab417e80e503f121d647685e70be65a0c43a41f9910e0d3c14f8297009a097c2ab96830faa611c45f80470b91020e1ff85370be23e2c4438aad05fa039427a405986be20140418059127a4f0a02cc8070ff617c42a1880111064a345c080590f9e0394026969681072014403836506c623b40fc80690bce17cc33e80e50716013443a829516fa556c040c083010200da14ac7fb1002220c1ff87d10f9a0a541a5929090eb23b44aa956883f31fec402880710020d941af836106c60ffca00887511063e2c4438b33155a0d3c072804d2d2e1f445be893d03f2137c2e441f9810e54fc27e895503f121d6a008805100e0d941b183ff00b2039c072806b009a0d3cb4b825f0fa200ec5be85bf006e21d42618ea51292416427e487586be4f0a26cc05907160d8c47680e71a1a039406f83ff1fa613d426c806b069e0a7c02685572d06144641787d489eb17c4297806b009a382226cd67311da01a42f392910a225a0c3e9804d0535016626c84f52ce601649de81e689eb23b432586492b8e08b47e941e787fe4eccaa29549111a227c948405989b20ffc9d9886f1a1a016443a8f831c220e74b7588f511da0d945998b070cfa14bc28297530fb222cc1408ebd03ce068c0e284fc89b30ffc9d98dbd09ea2d9449e8d0d00b221d47c194a3073a068c47a829109fa071426c4b659b7a1fec40083ff27665d3c4468b650be222cc33e80371f5e23b432495c7045a01fa6dec7fb100e20041ff93b3011222d412f8dbd2e9e22342f8867d0c92498a6ded3b310ea3e0c70888ed0fba47b433e44f59002201c40287fb1b7a0ffc01b88b316ca343402c84f51c22063cb758db906ca2ccc2df904896cb1fec40083ff27665d3c44692910be2571c33e822d0c9619245b24dbd87fe4ecc0f781e703d63434556974f0be235ce367867e99cb227c033886b11d617848154cdf82c21bfa5e2c261100248125c2c70f1965246e648870f195d231e45588a9006d1bc62ac904680172f745fd8c73190a002c64d465599463c2c5ee8c1717f639148ed981486af1f7c6f083571c2649f45e0836b0caa134408283b71b520fdc1fe891b008e250449b87e916aa2d345c286f117621c2434c88c697632f8c3f28bce970b32d43f28bfe969b32a43f28bfc918f1d3c5a68add15be2b845098f23151e1e2c3c788c3118e077cbb58be3179e11845a14b55998e1f946044b4d8b2e3d7a3f4ccad193e30845f38cb919aa1a643a781df0e123b823f3c90b27de41aa32ac7e7082e195413087731e3e00da3f3ccd319861fa43f38c05006e098478f47e78fd21f9c602877318f90d5e3ef966a85db0bb41ab4b03a36e1bdc8af8777258217c4b1f42e1ab2a0b8437f4aef841209aa576cc6f008e3182575c4cf09a2337c01b4abd9ad620fa548c9dd15ad296e20288110476228c98587c706ca14c47e94a4d808e293441b8835264a01a497c4a4d808e21c443992f9264a20fa516c8f718bd289e37b915f0f321dea510d3d32d61280e31587091531268e3f88da5149e3a2c7f685708f3f2034591853d2602167c3cf8a4d0cfd0bce268803685cb022426b411583be04520dbc2ef05ca24dc4a7894d036e0d8423c82f31346037c50149a3992e32648379475190a1c146ce8a8b14d2196c05d8a028ca30fc41cb42f388f20d8449b82e511ee3c6c0568a5d072d0bbe1728017002a24dc4a782930c8e288469493392cc23f7487542e5929606dc1b0847905de289c179865105ca0e541cb80eb2ef23e2c22288310592268c4fe890311de14343ea4a2591f23292172c65105e610bc1778a27129624dc4a781b706c211e420383f1120a0b941cd8d732ef23e2c222969910620b2496242e586c211e417e8ddd04824c742228e9d05ca00640e280671f16135c41f80890b89194651282ef144e2204437847906c20bcc21781b72ef21be400c865111dd289623c8361126e280e75b839685e70bbc513847905e6368c43f80e711ea403c48387c10cfd0bce17982ef144e252c1b084791406296c5488abd144a01ac44380e705921de2512c1b70be217b4b4a8a25009649645164abd944e252c55e88870be25a5433a8a250c9228b448283c6957b343443a80e727512a461b084790646083c7ed877901ce343252dc94b129e2b4c0db836108f2241c48186bb072a23d4026820b1bba21d416683230539280e1778a27129624dc4a7894d06c211e498e8445038a280c1cb88f524e621d42f385f10c8e1bdcb4a902d0ef6240c51cd6170c2e1f52501c361088a07141f889051d3a483c3eb42f385de289c1b0806505e63bac17242ef926e06dc1b08479123a28849ef8a031f060bbc1cd866911dd280e2c1820b05de268c51c819f14060e5c4828a3ba6aa1f0a51cc0eb00d60e5c3bc85ef120a1f0a510c7310525280e032819f0ef106de49b81b71f3527f696c8d971bb9268e041808100fe006a172c36108f20b920dbc94b126e253c4a6836108f210241cb80d701c24ae42178395073e268c10582ef306a01ac0db8ca5192a32fc6598c6f19ae1c144fe8ddd181614d4501980a93fb60bcbfc8cc91906229631593e8836f0d8423c8409072e03841ca92b9085e035c4d182ef00d6082cc1a894d126e41bc0db88a51bba62ac1668d0d29ca16e441a888f13fa36e424c892a93fb2c0c0aa817293470d8423c931d088a) (ReplayFast.packedGroup 6 0x210400e8cbf0cd602ec486907920fe41dc0c8819d01c641ac5f6837b1b8e28c40308cdb11de3b5c1068c410f8a412c6648c6f10aa46b283fc90d20f2210400e866b0ce20efc83f86ff213a038c5f683df1216336a84ec5bb1082007400a866b0ce229ec0358cc921fa215444f8cd6a0ff243483c8841003a00543358671032229ec664885519ae5a240e3889f2a3d41e6420801d1cfe3e3c29f8dcd0e8d41de420801d002a19ac3388a7b1992215466b968922be16ec035889f21f941ae62c8dc11f1d41a600a8dd524fa186445f5067a3e62442832c80707f6242c830c6c112c50b9604382e4a0bf23e4619451b92da146c4c6505986c21112829c8370c2a20f2828c837107e179c2e2504f8c2220fa821c46126e940ee48584f109ee3eca81cc4c525cd40c619f87e504ed40ae35f840901ca051a814cc95204b1afc69f4d3b992a1afc69d8d3f881e242a69dc6bf0e7a34fc65f4a7b8cea44a429f91951a7629ea810c94f203b4bc4637465787e2195a809cc0b184e06dc62c8bed0ca628441f8835f08425dec4775011810e022426a442198de0cfc0ef86a50efe32cc837878f15122a4c50089810db62bd42108486a01b1c14659490992123254800d3eb1f3524264cc86532002253465f900d0526461c484500d929a41bc806900f929e31ba800d0012f763252800c4070ca6253c800500d89b6194c8c3894d197e4004aac870519660a4c4845001836e28447fec09d2a6220641af8dd9040e09849a881c9046e1354955832d25de1f6a524ccd7199233444218a489ecb3d946544ffb89323eb27f7c36717193a8e63e8f6f19852d662178743126e3a8c0db870320de2d64aac8feda122423c8378dfb11ee317c7efcf2917b9135e222843f038a135a5acc42f0e86252c7518fdf06ce62ac2088b589fbf10bc3a18fdd926e3e6a7e9c5e525f13d7e1b684949e4f30646308ca71e522f7a78fc4cd099600da784cabb0f153b86315835c9d4710bc4a787429c231adc6ad86792252037403f4e09a27634a403f4e07a6d64d026fbc35f1be31f1c3e285f126110e3e05d838f2322196a6c6c64d1b193706164969a9b7b1c248f98fba91eb0d6404295988de7192c324807f0a7a1bca197c03704ca198445a832e8d370c3c34d8be911ea192c324807f240208d463f87f91b8123d634d8be9061e1a2ca31920118fd1a6e47a87f90d35356e9a9943296cb06f43d448f5861e1a2c47a94630d35254e3e287c3047a14fc03548f58c96192403f869b046a3702288c2fd048113f654298b089a71fec9dd44b797da11ae47b8bdc87a723b4904428b91622af43d0425fa8922fa464886a918fd079e04488b326b503fe07f880504be523c14581e7052b179c97c851083cf03fc12f948f05160ffc402890b0d16256c4a184f500b2079c2f8829511da0d9403f834bad061b2a14ac87100d2523c40288410ef253ac05d8fe51652196c5348add05222444ac141e781fe097ca47895b035213d402c83ff03ce0a541ca911f05fa223214ac80512160d9403f80eb00ca22346f88f188523244466e428f95762352145c805128606a427a8059052656ac78d807f0106170c8af85f32872079a142c9431f3503fe01d80ff04bf250c085c4ef040e3e6a07fc03b0892016407f84f511ea465408541eb80c202ba085d48910824a0c4898add1eb6018466280af0f6100ee1ff81eb01ae00ec03f836307a500ee01d81eb0a1a042c1c588ee821700ec2ad846b12a60ffc01d81eb02161f5c1ca850b0ab6006427a83ff06c220fc57c90491ab60a541a59618821700ec285801904be042c1b0904882170ffc1ca403b83d6035c02c80ff09ea23d48ca983707fe042c45982850fba096c01d85bf16fa0e52085c1eb01ae016407f84f511ea4654c1b83ff1bee1f543ee880504be096c147803b051600dcb768b2f0d16042c6de948883eb12dc21f41eb87fe0e7414881eb03ea0a1445988b5006d07d614881eb03ea07441ff84f511ea2ab42f3919527665d3cb75805901fe13f404488b30ab6185c948807f29ce3fec3bc84d289fb5bac01b8b65035225743bb8ea485230ffc27a88f5155a179c1ce93b309fa0a4414087d72c6637de458846b1f3536f60308dbc850b1f5414287dc9b7b334c662891b1c9631fa5b2cd5b1e1a00da27ec3ff09fa5bac5b283969ab74c9419284b7006d2d961b0835f264a20fc4a9c8b11f3523d6033806509020384886888c91171f54b7d98c88517097c1458f3f006d21d63eb9633117d13e6327864d00fd13d649e94d8810700dca35925281030d8c1b295fe80b30ffc02c80830be2179c2f984f50102120c1ca822d00fe1924b418955129e55a20fcc89119a5020602c80830be217cc27a8f1907fe07e4040825b045a299c10a8297110620c43eb8807009a13e214bc80106a60a5a27ac0df0c9619f226cd02700fd11ae235820683f301641ff8397072a037c116808183f201fe03f808083f30164813408387fe417ca008d5a80b30ffc1b1836500b23f4c26c808303f214dc2f8888b155a03941c584f483f3020c02c84d906ca0d8c7e988ed07fe3c64441835303f2179c2f996830cfa03941c5988683f3020c02c84d91e32220c445836506c63f4c1ff8aad00d6039481c804d0aae381a041c05909b20d941b18fd311da0ffc4a9894f01063c647c58875110e)) (q (ReplayFast.packedGroup 6 0x3cd427e880522a22fbc43d8c1ca2a34544448922b2969222e4a682ef0e62191c0238c27197e222c33a919d1f1e059c0b791531a5233247448c0b15ee320c2978bbd00fd222e4a687310c8e252c35f8903177a222a694c53f1b46502a445c36f00fe23bc445850529c64fc48af84fc911701fc3238047256e222c28582e086df191c023816f06de34a4928902d0ef649dcb104af78fe20cfc4218af723d1465e22296990599464666b8cdd190633243508e4a99f31fc42918cf89c9332e449f8e48a2eb341c6768adc99f3215467c516b95064db28b0d77718dd378e6f18552a2b72a4436d51599ffe62848cb515191f22fc28a7ca312301452e4768b8ca29345245eb986917a145268a483db07ae2fd28a4cc1107c22fba8a3d16b215e2f3a8a2ccd518da2fac65e8ee1190144fe6368beb187e309465e8c932e4a315a89ec8b7117200da806d00d192944e643787c32f8e5efca7781b722e944debcd9785182144be6258c4717aa39ac60741db98da31740ed8c62a0ab16a482a511f945a31ba88cc32522ae2abc786511797aa1abc6265115819233ea6e4d0731b9245b2005c00b182d444637f86fb0c263da42e34d7b9af63102886c8fb182d04160ca8d110882084c1664039820a00e277dce27211e444488688f7182e3bec5ee5111b066309a886cbf517de2fcc5e7976517f138c671886ca90f748ac848480b901621ea226c49d093e1134a1d497f92fe3b82883d29b22072aec85b41d58f1e07543c550ff93a22aa283ecc1720fa1d640238c26a1fb084424a50f9809a1b2c4ad90e5880e08ec058829f05f208ec94247718ee2316a51dc53500d504060808a3b00fd438ebca9847164d438611d80b11b46247cb2750df9e22407a1aac35511d543761b1836500fd434607083ef072d3a1e0238e8681b7036c03f50c19102173a3b7c57727591db63b6876ea17f4a6c3f8897ea16f1fc497850b388121b146cb50b18c361dda854cee103be1b4c3c950a19a660e52320c1f10aae190430790a6a0ff219c8584b59a0fe10bca0485c5229e18545ac909d95e620da83fc83d2f2a2bcca048b59229d41ae00c850f266d40a640681188edf1dbc01b4f3f8fee621276dc36f00fd37be20893a291c7185c0e58036852f0a5c88888e307f63b52471c261100252da14bc26110020a5c1f6835f1dfa081a14bd4d7100209843eb88c70fb2155c00c82971bde131c62c8c2719062f144a583fb1216337473f88e32d8238b456e804d0d7e00fa6f7cc27100209843eb88c714f62fb4a6b82e31296255cbd54a7b87f2515214bc26110020d4c1f98435097a0a5c02693cb1e7d0f7e00c83c685c720541ef810f12964fac1fd8cdd12b2255c0268c6f197e11840ef82e319922f147168cd106623a3c43cd1db09d90b8e4ab895918de252c40a83fb12163294345810f27d601341ef920d197e077c66e846127d6320c11788790e3e1c741714879997e245456e8ae114262a3c3c78a7b20dd0b8e43c8cbf03be33742308bcb170e2cf482d8a7b142e371c5098a8f14622b74740900309da0c2479a8c5921f63abc4cb82e31ccd29ee10b86471aba3cd462c43df87be0f5c69c8cda8e8f337465f8cb31e4a3eec31ecedb253503763a3907f190631643d5881d0ca60374605863d10825f8c433919510e6337466b8fc108ae3abc3f8851315ba284c7a78a7b0cf24d4c65f89630c5640a45f686af21e129ee05d80e32eea0dea31ec0dd06e61f0c29f863d19ba41e4398919d22a2453a31ec7c5042e0374605874718b2194c31e8bed205231bc1ea8d890e0619e407180d914f518f662c84570f8a085c06e8c0b0e8e0f6c1bc8d8914261c0c56e8679122618f40328a7b015623ba69dc95712b6335c9b98c6e8c7b1f143e18373047e41ac31e907881bb1d1c62c86531ea631046f787c30f8a14fc29b8217047208bc035807f01ba19e4381874119ba362469d909c9bdf3d4c620874720fe320c62c87ab103a2104bf18867232a337466b84571d5e2b745708a13151e37bc39986790176038c1bd909d878a2fb283fc6bb260d37be4cc90090d6e329465f8f2520de3afa3a3c879194a1d1c11787c70cc63d4cbec474798b2191c1b98c0b1bde337422b907910821d1c3e3821720fe2b745098379077e0f6c48586bf17d941fe4898cdc8e8f219c66b88411816191c43c853d0cc6320c48587470fe2256c6378f17111e37f283cc7c30f8a5e545799077964e185441b4def90de5f1c3e1979515e62c9c30a8deea0770dcc40e8cc91332356c32388791b1612d4bf18cdc896b0dcc6ad864710f2362c43882c911da0efc6b383f7280a40ec7d981f50cc612d401b87c715de58ca6c5c2c90f86414c59393129acf31bc230884110ce465466b8d0515c626046b384991f66064cafc4d5b977a03523a3c8c1121a258c1fb8f9a81ab4f9486540a18242048c05080d48e4b58cc3ec83c729e2622a31ec8410032005433586710e061b4400e8d5b0e4a01a40328dcd0a8603a4664885519ae5a2431e81ed0ed61ea2392c6710cd61b44420801d1ab61c0c3928cc910aa335cb44830d22bd1c96338866b0da2210400e8d5b0efe177400a87030ca62f2c59e853f14f61d1c0bb8d8b0e4a1dac42e968919ad356e3bf85dd108224343298bcb167a334473f88531b9a1c940bb8d5aa0d7243c381890d1e4a) (ReplayFast.packedGroup 6 0xa4e6378c271cfe34120b6c04701d5029e35f8e88810320140408de109f902060538081008e0a4c0b688ab118e3e6c402804704c2452c53d8cf31efa237a0b6c0a7010210440b681998d8a4b6205ac00b12c5029e040922d12b2256c402804705263e6c13080a72c661dec4028261016a1f640cc83c6814f021404388bf1bc23e6a040c0a712b2020217bd20d069638b2040c081100a011c17b804d1f360fec130920d1c5a0f7c1a5c2f504890bde005808105ee029c023829312ae55f4235908f11ee326462f9397182d0bde02389b10d825eaa0b6c00b0217011c4b140a7814e011c7cd80b5900a0daca7540a7808e029c00c80b51f3620140238293259a37840438085117d02d602380a7100a02d42ab86cb01d70bbc7cd40b5aada1f62053c805008e01fc372825b0fae22fc9c68085020e3f82040c805008e3c1c9818407014e042c0408a8531921b2c2c2855713f601fa040c0a7016a011c17b86fd287202043268700816b3c1c402804702da02d403380eb01010bde0538f07100a011cbbc8081016a011c053977901021934085930300163ccc1a540819e0e02041b7807e8217101c98188051e0e1e64360879d009a3b9c4fd807f0dee02d602385b702d9029e2039303100a3c1c02382930016005c1b280a70f321b043ce895b2e121bf4c23855d3191029e05a801506ca042c3bc80a71bb213f2085c00b008e3c1c085896281d3325465f8ca51596337205ac4072606201478380470526002c0348237016a0d94a46940105ee258c14f86c1009902d611b806500d2011c7bc80eb02da2ab42c5879d12c5002e074800b1a3e02d41c484890922161c47745bda02632fa2c3c35f09f902d600587350e561cdc68f894b01d2011c14987f711021f0c6e698452b5623bc32b95ab008e02d428285bd319102d6ad5858700fe02d43804657a05a2a1401b961731921f5c282916704d50e264a7838900161cac38180e90cae222c4a58047052621ec4d88c9518de32fc5f689091906309c237868b1b9d222e02380e905263fcc32b894f00161cac1c48047129603a4149887b111623dcbb9488b893212b4ab384a107f63e84448918528a662fa43dcc6919ae5ec46294657929e002c3958389008e03a414997670e06452477d46098fee43022c1cc73193632643048c9c892323b4326864f0b0608c403f438980161cac24887371a3e1c0c4a580e9008e0a4c27e83890fee22043e18d0b1c3a1414c648a850b790e26a738389211e5634a738389211223dc6398c990c1352e464f4389992a334466b8c83199239446c08568801725340058047092213f41fe86091dae0e240279171100a098496c807f0dc658cc2858a268c1303a4005849109fa0ff44a58047052623b4326864f00fe099c1dc83b5020618244a790108c1315749c69236871313f4477835f09fa03a400583fd008e0a4c304894f12160e2437b8a85144d0e264a5838902d9182627e80e91dae45c403f88ef00160ff402382931ee22c2c48194a10aaa1bec97f945c8b8f31bc65f8c0b214a320a27ec0471f35124602382d19a7a461a005c2d12c960b44327800b0dfe02d447742ef87f64b62005c94f129a011c074829305de0b4400b894b092218241c497190b8e184400588052ada1f6a005cd4500150e262f3964c85df0b4432780e9008e0a4c8b88f1b11de02d437f86fb222243ac0338f3e85a3253c07482ef008e0a4c1c487f709fa368c2c58cf512461f1447782d11efd13f61c487f705de011c27e9639008e0bbc1c484fd0fee57bc32b97a902c255e47f0465785de252c074838909fa00644a687f7206a011c81690691f3513f63fb95ab22be1bdc542894d0eed0e264a580e905de011c149894d07123e2c49181930dfa1bfc924864d205a01fc7be8fe08713011c0748293129a0bbc2c588ef2bde0e24326807f1f363e349e284d488e7190c820808713150e260238085205a262a1b7c40719e10bbe4a5804701d20bbc0b6836f12460a4c4a78f7f0cae3e6a177c36f120a252c07487f7100a200c02382ef2cf616dc04088ef2ef63e6a1b7c94b01d2011c2f3816d100620143fb88871f160bfc482928905df03a4023800bb19e23dc005416d82da40bc2c3416d8c2a22fcb8c808528d503a64a580470c8e1cc4074894d02da5a5495b86bf12061aecaca836f12460bbc6d1888101ce46c481696171bf10bbe398864701d205b495b959506de248c2f396950d7e252c1c4915305de21ea1c4c94b02da03a4398836f1246191c95b95950bce221c17e80471d5a3e6a1b7c16d2d2a1afc32380e9256e240c4a7894b123e08443e5836f071223ba1b7c7310c8e56548a9887b1efe0bbe92896ca8423067417d8393091905b607487312bd23e3c8ce89030d7605b4398864701d257a48ce86bb236e1bdc4a6915f0eee240c542416d8e62191c29b853f078e33d4477821102ca2cca074c94f01d2011c88f40e98c8e011c0748cd11e6a11ca074c0e91296011c66b86471e6a596a074c94d05de1cc4323804709fa1afc0b692b72936454c81692510ef649dc1b780e9244201942218bbd05990dbe398801506dd21ee07492212e1905b627e86bb1206253439886471296011c7c7816702da34a48db86f7205a28e43bb44fd8e62191c33a8f8f02ce34a40b6894d05de05bc4458891008e2ef4a918b170a0a))) (q (q (ReplayFast.packedGroup 6 0x1d4c5ef41619a762fb2077c371001e0044077804710e6465443387f702ca592c25583e901fe100c6cb930b2b5601fc7a185c33136058451386cb009e408c3bd81c1033e05021f4c04710de219c008896286e3219c008804710de2572186cfa5197d0596323830d1f5e1c020b0c64d2cb1003e1f4800f0c8e21cc077830d01d24f4c0088047232a1fdc8bc88ef09561b9c1b881652c8205843bd43e9801e191c43980ef061a137c074d1711dae01fa007c86f002203bc3cd80e9001e336462a8cbb184632445f487192f423282007c04710de03c4420886f01de004407483e9001e57546238c0f17aa378c488400f908203bc437801101d20fa4257800f15b912be7578e951829003e420804701de03a4007838911ee2f74420804701de03a4007838911ee305c5348047002221bc42080ef01d20fa484787190aa50e2662c8c9517da302c61383db218d003e4378011008e219c0748389001e1b2a1c4c38925b1003e023886710de21cc07787f70956004442080e907d206a4007989b1f360984b74906487d3313460d8cbd17c232247578457019a2b747548a13077e0f6c1e28bbb1b2e2ffc61a821726b248342c286ca81d3011c437886700220d640748e2686b3011c327832fa45a258a074c3590f36011c437886701de21040748cd919a6336c62a8c231922301c63f87190fe21a841f440e986b221bc433801101de21cc8ca88410fee03a42559579001e3ad48808f0d065e170ca8e44ab8b8222cc55e963281d31584027804703ca03c42558c59184e3e6c22b83fd02064df407444ab81e2539c47b951b1892305c5fd8c730fe20fa63158a99124e46221acc79b008e21bc4338011108220ac1ac80f082c346540b08cdf0df620bcbe690a686b321c4439886f251a09b4087804710ce004407786d1232a05dc420968b15ba2b845348a13151e0d645c38cd719b6316465f8fa5192a26c4bfc868b194a4ffc4b18c83224e144c26d862b1d7e1f1cbe587950eb61d5c10b89d313ae3a146ae89bf140a0fa40ae84ab24450d660088dfb008e423c420886f01de0044433968b15c22a3c56b898315be3c8c56e8a6910e221cc946826d021e1b448ca817711ea334c5bf8bc318aa12bc63f989b009223e461e83f9173a59cc67896e906b12706b398cf0895f1c64350862b1d82449c3ca875f0eba270444b84af11aa0c14b2449c199f63a144e084a102ba541247ac719108221bc077801110ce5a2c2b097f924aa21c4439886f251a3b9c5708a8f008e03bc760874d2cb255b41e3482b984230946118c1b182a5fe474a8719182e41f44f98c128f37011c008886f10ce3d323b5d63311e91d9e88b8c448e03407c03f46ef81b60e5a327c04729ad0c3632385c30a6e2882008c04729ae21cca9c80ef232a21bc008864f02ca1bec78d88ef0156256c3cd848f034500464399539002201fc89d85c314ae1fdc75a8f0c80230044439953901de46540b087f70dce23bc37a882b11664fecb19401190e654e48ca830d0fee1bbc37e85c1105e37e479790a70e021b0410480110f8e07a49a546ef8ed61d9c377882b80361984786430d90e654e437f916f061a20bc01b870180320994415416781ba309a077c0ef02ce10ba077c0ef2b5e011c437886712b9059e8ca816710e6191c9e986ff0b8616c667988ee81df46540b385b11b82011c437886710e659040778871280a257a2d8d19502ce3634679887310de38242d8807f2576067c327955c8b63382471e85c10e0206540b7806b0b6201fa679c36d1db533c601b88b3178106f63bf874f037a5212661caf905152b6656c8ad0966721fc29f873f0be92c5e07187330cf10d96324873f1f0621dcacb82bf20a617120dec0471959043607284090d7e013c5218ee3205606f4021810d25b60d9429f92452efa0e62021d02b08121afc77181bd00860432565c0e51ff12ab68db8b811a1e20d251cc3c9147129f648e8da301c619fa465c3b70292051cb7680e303f515864638047195a327c4a18937128231a466a8cb90e12158455694bf07fa2e441b384c91196365c3e78261076e1f7c6618935180a29f42aa8c210c2639147809496955b15844838903297e232e5c88367099209a41db81031b5e3d2446587d48ac3011c656893719aa250465c8709193e1d3c4a18c6918a62ab434586c7120e1afc63e8c8f1b4e2b745708a6914ea2a3c32c8ab11d461e3c2b080bb03a252fc34487e101e638c2556caad1986365c1fe94be955b011c656893719aa250c634894119721c246298aad1c8a2b7450990731d123012556cc9f184210246cb8cc314fa52fa51cc22711bd27ee6f6837891bf3b9472248c790f6335a0e6c1cd2af122ae384888b88c239146f28b4290f723dc64f47358e0a148c3f58e3e8e5728f452089f9132e015c16b875522c91b9607292748caf07743c945b79546366c425966d1cee20941b087030b42162a1c4c40d12c505b6040800b008e2014053816d0d761adc02683891e0e101c4b184911f35161e89a87b889e733446648cdd2772562474744919c5a13cc10343898102029c0b686bb009a2014122840d071210d61ef8434848b0204053816d0d76013435b800b008e0e244838805048a258a17bc80507f60bda1c4c26109f90d4689b8bd3181a0f5c6154245853a0a6c1ef835104890d2e61a8f391861) (ReplayFast.packedGroup 6 0x1bb27bfcc571c023d346218231181e0f64626876915c22a3c12287f713e62f547bf8ee1188a313e3799306848b3ff412283d98d6e2504177975c848b3d341188faf18ae3ff46078c431c0231343b4824527d63e4a122cc57189e0f6412290d29ffb08c4a818ffd15c63ebc8194f7f9e9a310c4f98bd51c021adc35d8f7f189940ce7a68c430462303c7008e4518ad3ff61188c0f13e62f547a68c4307ae28647d78c572a4e0de27d7c9371fc13ea63fb86bb1ee314f47d44f4d92863f82690d497122127ce1188e01014e1afc69083fd27462d146cb8c4918a631147d7894312b6253c62c8c4d18ae3d344f98f709f5f303c6278c5318922fcc6218faf126e408a7d7d17518ad34860538bf30462303c7008c29078634849168c431f5e315c51c9527189e3ae64fd8217235134866148d2112863ae2690cc45014e2fcc1188c0f18520f0c7008c431ffa31347d78c571472549c47c89fb1c8a313c62c821715be1fdc49f87c51e46314ca588d209f5f40cc7d75137814e44d6a98810ca2531adc1c8823d0f824d4c33f4ea38bfa604c2768cfb08c64d9c4c6466b894a074c27542319f2608c4751866b1e853a8e1f88b451dc601345ea8231013a0d7c70083972a0e0bec88b868b0d6e43447518805040e38b424892aa9d4731146298c4d0c56085c17d851317e652c412090f10a7e294c527940113ee2a347518c42a22f0fc4a83835f072e0bec9818d9721a20902771c3f1168a0d7c05386bf01ca2b2c923804f028e0bec5218ee3020601ac27d81fb129a5302118c3f122221afc072867f046219ea888d0d121d705cc7a150d187e20d7c13390d08cd30fc41af83b51ac20724969423186be05cc3348efb072e541c7c0892104624ed286cc3f106be19d40b98efb21a30ed46b08f8b8392041a700cc491c023e2a863c69d134542f6323858b0a0e4ad433a86bf274d3e2e7f08c4d008e3e2c62550a58fe2346a821c0e92276170c542915f0eed40e6104823ea06b1fdcbdf502f86d62e32815c0df1719268e1f080411b4a268c85e93729c032504811465d84fa15c41248e0080fb197403e811ea04723dc62c501b808e3f827fecc2912823ae27f0cff318b1000e35087051d822a2c5448a691b3628040014fc5901a37a27d7c93718b13ea62cf859b0c163e3ebe28de89f171c24beb4f7f9dc231127bec3fb1f69380e34586c717aa31240ef8e0295cf5e54c0d48598d7e242a1eccc45181e315c6828add00c231545708a8f1e9e11843bf87ab100a0914629862b0fc63ea444787d51bc2152c61483d911f2029c62c8bd5008e2b9c1ae4245988a2b740308c5514d21dfc3d5824518961c2442c8f6f0ece37bc623424589b6011c1228c59178a40ca42ccadd00c231545708a8f14d21c247b78c47014e2f540ef8f7d0f1d1bb649f84ac8c5f09841b583bc8bab1bb462c44738d421f8c2918859067a175455b8ea6857759ecb3880670b7611ca0c3d0dd0735000e58687050cb624540c386591222176c5cd82e91cce29544df86db0db2028c281815b000606c40d3897b103e1e3c6298a8715ca24ac62c893f057501d62948fc50c5d000e36d86d90006056c03a85ae9efb1d4c49f8c589c2f385c11a81729ef3099c01c4f71a1a624427a6c75918913d263af934e9e731fec2058e568a371ecc3d882210a353cce8ca895293b73abc4ed96489e3701fc33e4eff80b248ca77dc2671dcb05cc4774e0f9c1e196a76dccbd0c563352751d3731dc22ffa744c6952b790ae640e82b89c8f4fac7fe4ab18ca62ac271fc90d2d8d1fa60b987e88107006404148af913e22ba510c64714411e261ea878886931f941a44e3da1ba5d0a26fc17309bd330e4588cc285c323b417040ff9e0e03fa713c3d72085384602389b09c1322c45e0400d8d32003269ac1691a692c5e3238b1686cb192c1b2436f86c60dba6f6c35f21a1193632695f6961719345854de38c8e5dea6e7ceff19e537361b390389b0322c441a4d3d8c9244a2325d72709f10daea2980de82e719241b540df86d205ca03fc0df00fd058e0b1807e82d305a403f40d981b201fa06bc0d700fd05be0b7807e815702ac03f40b7816e01fa056c0ad00fd0dae325807e815302a403f417386d601fa059c0b300fd027e04f807e802f005c0b94015802a05ca083c015020d2c1666a8b0518111ace60486b3190134a61f09280960b2c1464045e98bd2318266fd36b25e92f9e5f38bd7179e42bc5ea4bbb8e0a5f021fac089010a1ddc1fa4acf9966310464a8c6f0e1e0f0446f4a57982e325c5ee80cd1c0d289e6588cbd0e9e328a502c5610dcd05960b28bec93af1d3c315929b0f261c2439e4927a076059a47ac56117cd05965ec8be102ca4362417ccd70d6e12d63a38ca481bb03bc659886f19ba2104406882f16461aec25a80dc905f337464a870f00f61a8ca38454fb0ce2b3c64442b798da317c15b8fba80c730646588c3318c2153c031482b97e2429461647e9aa3a1424865479b867e1d5a3bdcae3017626048d281d109d91d5e7d38ea68e7b32f463681df17d51c06343896b18b51b9e3f48c688c9f2ffc78b8c6282134cb408445c181c61afc0a144df8e7a384226cc49b158912be80d8bd717ea0f3c61544ab9946325c6428e471f750fa6b548c4486e3324c6438c4717b631745628c88833f3ebc26c416597c2)) (q (ReplayFast.packedGroup 6 0x20ac1b083c91ec6000a1b1c4090d7e290c37242d386c6334466b87f71006320c66e884529b60b4c25a43638fee2cac401880519ba1f7c1b1870308fe0ff44ad8f93224a0d7c32e8c431596112410b84f28cbb33446418cd7192a54247288deb1a4e112456f94ca88ff11fcc678a4906be0fc48688c5088ff2fb46418ca50d3a302c0208b2b19ae3374668888f12b61adc6378f93067e0f84892835f07e24364b36851313de292c32e436399a2335c3fb8b2b100a302c4018cdd108a1f7c73b94c915ba11bc7ad87b32cd2085c8928acb22210b4e27e82d3008e335c4018c83165633440b68c0b00163374441801d0fbe52bc3238b0d256a19d48908ca501761a2c35f862b17da01041b18e771eba2b7456f8ae11eb23d3c7918a8f0ae63a9c75f82710d06047a1b1c647008e335c668889511262cac0b68c0b001633745e58b3d170e0c94b348f4322490c9638e871f0c562a746e18a8f156e0cec4c6978122f90b4e0238cd71006320c5958cd102da302c0058cdd0fbe52bc44187030d5646b458693d3224239dc3158f5d15be2b8410b82271e462a3c8928ea70b8e33bc23f8331080625dc5f6839506021abc1b182d3064a3f628d6c04702da002c21794db0006256c73446ab8e06011c401800b0fbe2caca57888302da1aac23794c88d571c0c0238cd71006320c6688c0b001633743ef8b0d0e5e39dc7ae8adf042e089c79191250d56171a8d4d4af1996335499a9348a34f2a2c8d35199817646628d3c75321aa231a6a8cd510b5d46662248650a30b0fec8a5826112c62cdc8218874a2e3224498d516f91da19d28b3c8071c5945460a686dea26732b4897c047118d3d1e4a088c695db0e7411e8dab0cf60e5c29b90dc873b0e647a3839c92df233c46c82df061625ba15ac74f0eb22bb2000c0d300020ad288ac8071bc1436e775842ea1a73ad48d988eaa193432c3e387c30412236c79750b998c6011c6308c690c561abc5fa8041021e429c2a58573149e2a344eb8c5e8ca30d7c3285083911e231484187dc9e8f3d1c86e50239f0612243a08f831b4608f4811839b21ba40ce29b87c8a0473e0c11e87411b4619cc3e4501b86c2385c477487f97e230b485b8c2a874701a443f83a2a02f32b447a8e6b18413ff611c82989f2733746378cc91f26335a734ce6919ad3fce66e8cc908de32cc7f0c70f268d39a666e8c6f199231047348c0a9f5f06443774f93a2ea302a7c8c19d08853dd62248457087e000a7a6c85526c93bf64778b4907a602b4a1293169db30f848644e798a0a432a701d0b90e49307e6558c8d17ca307c6018d7f87b6485a62bc87b0006249407890872122215475788f715ba436c5fd4c4b900a3782623d2191d5a0bc46b54b5d86ce3cd402f817326260b24a549637006e4a647c649eb821e10442048bf113d62d72622cc7917ee316c4f58c12828f02cc056814698870fbc9224b57a67a2452586c01d2e9112f6586890d097a2d5a614c6170c221bda25ec90d202e24fc25e4c0f87e202725f9ca01103e1b625eac853109661ca5abc8f71cfd2c3664e884b193527ce0238cdc897b018496f44bb897612f401b476986be5992377c6ef03860052377d5d90386005a1aecefd076903263a6913a8007000c40181171c020d747d78c5721a624445708a8f2036312c0648c4d1fc21bbc4a1890b1c06310a064c0c91f5e315c700835d022e434c4888add14263e44614800316262f544018c470d82256cc2b8df31886303ca818e268ddf03246238f911852000c5898bd50da20d741df83f107f6303ca81912f019a35fa1aec0031f2230a408b80c9188e380403d8bd50dde24dc4a6894f18b231341ae8c43181e406c7ba8c4a8ddf3fcc62c89410006200c7c88c291fe631644a18c43008e312c62b807b17aa03246238c4d0d4a1bbc6f98c0f0ecf03348b546ef8006200c7f98c591286310c0238c4b18ae03246238e011c063124312ce05151118264018ed880073f844a080471896311408b8c530192311c626893718ae000c3a78c488953342c1ecc0ef01d216cc3e2435d80f61fdc304835f07e23e14814930b0096019c24586410ddd091640294eb205e5e7c1b4835f009a0bda118ce051512022a08bcc49127e408a064ce01161a2e6c5ab8231181e27cc5ea8f4d18860f5c1ec8bf3022e252c62b952712ae31340ef876915ba2b845718f59151e260473c90030666091434586bb0f2a1e3c622862501922bfa122cf4d18860f645f989f317aa08c460783d7022e255c626894b18ae549c700876915c6260473c833320062b845478add1eb2077c0258245161a2e6c5ab893f18b212a43b58c450ece0d74899862522291dae29e91af11ce490a08bc2450fee27cc5ea8231181e3d3462183d71c021dac626894d18ae3914a938add1426045c7bfc53d19fe358c9a9411787b22fcc7a68c4318a60cfc12287f70ed631344a689f317aa08c460783d718ae549c7008e4515c626042768add14262b7c62289a3022e0dea3b5cc5313e60f640258bf3048a1fdc7a68c4317aa38043bf8fa9188a1d9c376cee10bab268c54643d9848a1fdc7a689f307b2252c62488fb18524fac13087a307f601343b543d99e9a310c4f98bd50462303c7008c572a4e0f6462681df0ed22b845718a8f1302400c7bf8c530dda1a2c3c78c490eb21d3c2ea46ed85de) (q (ReplayFast.packedGroup 6 0x57f40b98c1b1e3a4d9400142d397fe32d48ba9111183500ae192888f0086028449b882b1896011c318862b00561cd45f28bcf17ba2f7c5f5869513ae21141698a8c80570c945eb8631064a2fd43f88c67112622540508047111e42e401594af0acd1cd635786310c56223c625804703be1cd46018bfb17fa1d3c3c98a891b36011c5fe8a0d126e302239ac6310d5e18ac021888f00820f8405a45d587c201043f881df0d5e18ac4dd8a51151e048c8788ee101763a4205ac7f10faa1cd43eb40a1864a18c425a804318de320c8908ca50c561a5405a879b18163e6c4158bed03be258c0058cb320de02843c985d519911cd62a582490e6920ae1fe88588f3712d44478c4b142102d625a8c8322423294318862b111e325405a879b001632cc9f4882b19911e6e1928962816b448425a832519a218c405a8c8318161fc46528cb320de403494d8a89151a280479186d9103e171a192c631096a010c44784db064a539c3cd894319a22e1c8908c951816329444a88931122320c31587f1129e429c7d28cdd1c0a152c4bd8a4b15122b742b98ec10f2a29a4020875b25463a12448c4b5064a250c4a794da8f370c9425a894f0f36223c3d18284864b12d419289431906253c25a8cdd2a1618c4652888f0e8e05b4415c7a31f350c9619283f705090cee3e3820921950c96021888f204a0c94853854b0c6212d44a78d9712864dec66e868b19a22e1c59e8bcb190644845f68c0b194a542c44a88930c561fc402085731496293c7a78d9b151a2ae419d850122fa32cc3a6918f12221c0c37b4325896a0c944a18bec864b20ac25a83251286302a415c4b51286320a192ce130c6212d4021888f00820c94415894319a24484613862b0d5e253c2018cdd0faa152c2b98a4b025a59b2192c4b5064a20ae4a18cc8864b253c4a19121044e384c31884b5064a20ac3848f5c9057250c66e43259e7a0c944f98cb0864b089c4a18cd1170e2cf46528895112647a41928f5c8f37250ca6d478199e6436a3abc8450b191cd62b98d691d151b9672295fd207919761eb888f08c2077ca2384ed0932231449a874d0f2118c625a8cd70c6224dc02389410ac2250c3734631896a335c0238cad128232e40218ccb126e335438488f5128631a40ef94bf1be61a2c64f874f0f1e2a246cd8a010db21b6c40f814d1c9a245c4f38c5289fb370c6bc86310f69010e02184b5924a231c47b889119390b4e79190a480870b4c49b8042837303d40dc42d3808625346688cd70fee2cac421880319062014605804f0086002c65991210e6a32541698bed194a02863a780a085a7253c637836315ee309a050ccd718161ebc80740438086011c05082d309f902860508891225e010a050c043008e12d2021c7f7295e200c0508043199e250c6658cab18f6256c890903d12222b84547929b1939010e05080431286529a280c6af0e9e45a48bf40438142250c05087f7100a200c3ef80431122226c44c88f518fa3014656895b177e2cc45bd8b2b295e44843848fbb0ea61abc8d391a915c23d6c1128a8f10be3d246748d1680871fdc59580a1295e200c402804f0fbe335c5c38bcb05a6302c6418893112a256c82d94db22421d1c73b94c91eba18ac56e8adf15c2144c1138f591e9e3c8c54791251d4e010c139827117da1abc28081b5148d02860508941118e02844a0865d11220b4c355c9411f3519764a084b5ab1a3342050c7f7295e201440187df0142332c6678cc118f6300c6558c67196e1e6c2cb40a18fee52bc40288030fbe12d40508567197a2ffc65a8c6322ea306a2b3c56718122ff45fb87091f762b84547929b17f5159e2b386830cba31143848ca915ee3062341cc610e1231b22b3c56718ca31b462d92c91821159e19f85670cbb331c6408af71849159e62284f38eae25ea25ac8f519aa31f46568c691972077c3578fbb0e122b84547878f037b06f464f40a18fee52bc4018805009e1f7c4498895005632f45ff8c77196a318c0508be106c62ca42c79816814320145ff833f0fee32d46538b6f164a2ecc1b987df07c201042798a830e1e1c5438984b51e9a3a3c700846306c225d44c689ab19f6074c2b38a33146a028473d456783a620145ff83e10cd613ac61a84991df64862050cf5b1eb21ec42b380a0896b01041f08add15be3d6c7ac8f2326921ec425a8d1a89e701041f0833f302e39dc290852315ba2b7c5718f5b1eb23c8c4c093491a36489c25ac2250ace25d44c689ab19f6074c050402b809e00ac6048bfd17ee30045fa87091b0e165c5fc8ae106c62a3c7708bce805752bc027802b16722f1c6588cc7190231b439a862b214a324c55c8abf15820d8c4f88f4f151e2604b038beb26e645142438781044a1c2c383921128b100ae1b9804f096a2a0c384871f0e3a1c641b18baf1642318463a8ca917be18ac85283e103be01043578ab9156e3d646cd802b2136028225ac04f096a31946308c5b173e2d6c39a85970c56317456e8ae106c63d3c5478bd7253643542808755148d12d619f84b509e60f844bf8b5f18ea2c5463c859715ba2b7c5718f5b1e4626049a48d1b090e2bd49138217044a11248318ead094a20aa279cbe317be2f642cb862b1f4e429225ac33f009e10241b18eb315ba2b7c7ad8a691e46346c753961d18ea31e49a4821729ce38a405d8ff90732) (ReplayFast.packedGroup 6 0x27c7cd906504c20dac72b87db0ab212ea12ec25d013e0eb401586310086011c4a1818f056e104447d8c2b18662f4c384834c856f010c015809f04ba0eb431882b7008600ac04f818f1286628a15bc047168a2a0c0c797f90e69097604f802b00864484bed818f95d60fec1b58fa0813f0eb404f825d031e4484148c94318c5097631884b52a1621143f3418f808612d4318802b075a027c0c785951122243444788951126226c15b8b87179631bc1868291192a51dc56e8ad715c24d0c7ad8a6914ea277454785130cb602ec12e842f05a61d6c4c889d90636187c3ca818103c2043c1c4835f21a237cc1d8857f214d0c6e1fb93a11a8a155c25d80df2bda0ed41db8f79006d0b4e1fb878b0c3e4e846a2854b0aae12ec34480df213d09769a18bcb170e224c44a855f04ba41bc6de912d0bb21b6c3c785ab1186028c0bd81a705a50ade4868047128609743418eb316260ad462e8add15c22f5ca3a82b714d229d454785130cb644b43c7861f02220c6c9d0489b921a2d1435d889907ee0fc43048c651822011c8f4825d1a4e2b7c7dd4595813e12d447d8594912333443f3c94318cd1656620894318550976659894318c1063e605894317e9027e1d6802b0c6212d4021888f013e300c6058bff108a011c5fe874f0e1223ec5f88b13179e1a640ef878f1512366c2cb8eb31132300204fc3ad0c6200ac021888f067e027c12e80470fce54c40c78c1b196e30d487b9175108a3d8c65a8003252e22643538f5f04d5063e01587e72a62027c1d6890d0c62010c44d818f10822114a578afd257a35f4646418f813e1f9c44d802b2a621b1c1d6863109b6010c44788912b4e165485392970676474c7e1857d0286063c6c84595875a09740238eb315ba29a4541890d0056010c44795a7214e4a5c19d85590aae144c7bd85952d721a9c7af8cf32c4122463f28891230d226e1d68631121a00ac021888f168a2264a5795a70fca224647d89ea8fcf027c12e8047075a226c44887e69137027cbed489981324a5a448c7090d391f9e31883ad2fb623ec5e9834d8d320d3239ad47511f60d32353c089010a1ddc965434d98720d2c5e997e512f509761d684db3079027e26d83ad121a042c1d684db121a258c1d6863109b624340158043111e2c4c025809f0992133c2688037281e15643538357295e0e9c5a28e3f030a24c456f825d0c39027e015888f00860eb431889350e9a2c4c1cf84db111e1f543eb899f1782152c2ab88e304ce069406f809f1b524eac47780032a4e05cc54194752bca307c56e8ae115c622544498a1314ea2a3c4c0985f0d12425c861834c875b00ac31884b50086223c31e83ad0e6a24dc6678943126e31b4589873d103e2d1435d93eb077e0fc49f78c09184a3ea466391e9044e35d454f800313ee26541b384c920621f9c12485550779207e65e8b1317d61a645138c9316522b1c9378a8b1526309453489810cb602ec3288449218630243cdcaeb040d1cd625a863d075a00ac318912119ba41bc484894f162631bc5f68735192a403493790128e6b12d44a78c6f005624246058b1317da0f84318833f009644846688b4507e244947d48b2b23d2089c6ba8a9f000627dc4c0836720622bd42438249089212645d4463d808e002c66e4567926e32c21d6cfdd2abd026635d94630a7a02640b94325a5362622050cc73194632147258c9a80570c940218631014200ac49b80470c7a327464b8c73193230c46518f0b18be21143158567182e0eb40268bdd1dc22a245468d9b1e46165c8528c9b21ca2fea2b3cc9918e618ac62f8f0b19463274372846107822b844fd8567151e085ca738c850f164d0c725911d21290eb67858ca3193231cc64e840910b2539c1d68c852686392c2898f19193518f6050802b126e557c31e802b2fd918f601589890c620c9405080470056010c49b98a30e6a1a5431e870925362a2447d8d9b15fa3eea31eccab0c7a211459483ad190e4d0c725851319521f1c78c821700c51cd6050802b126e557c050802b008e1a743188325014200ac49b89890e6a1e6c384897b2fd51e6e01597da8e6b011c5708a8f0d3a5f6c34a89d68d3b23ec619463d995621146538c750c56029c0868bfd183242947d386e48acf32746398c9919463c2c62f862b108a25ec56f8ae11e462a3c8528ee117f6029c5ee402b814224dc4478043064a00ac62594e70142011c3188b29075a32f465b8c6318ee32245ff884512f64d0c19f87f115ba2b7c289858f13e23c8c85287c70fae15ac10b8dca875b2ca41d68c6718be316c63682b52ccd0eb659494e7075a159c6468cab199e3274725929b0c4a33022b3cb290ace2fe45fd8bfd181218f499d45678c560cfc3f884f3194632c4513929b15122a345008f230db2207c85244f3908a13ca1d6cc7b16be2e8c6388c7317ee31d4640889511264d0c3a788452676419c56e8ad715c216ac2d28f5b14d22774547865b0db644b49208bbb0146230c169c997075a3a32015c0a1008e0c943188043111e20ac6258937005631dc63d8c5b16be2c545d18bd918e62fdc63a8c81112a1a640ef833f07c21d3c42287090f1e2a245498d9b1402260448b86db0db246e4913846303624152015c325111e010c05089371056312c318802b197a32dc64c8c6317c22ffc422869d05a6268c3eb8adf04ce))))) (q (q (q (ReplayFast.packedGroup 6 0x335c3f885648a5714ac66b456599ba2114280895b0a571a1c65f450199ae25ac63741afaf2606bc32986bb0f3e11fc00e41af992a032cbc98bed101a00145708a8f15ba29d45348501194a1a4c0d7894f12b633747928cbf20de4ffcbec851305a506be7cd8df30d8206bc4b14501994a297431e800b019620340028add14d22bec9ff89630a2617acc3f88890bda0b8618d8f9a8197032c16b85010016001456e852b0c7a29a41708a2b27fd140606582d70a5606bc280452b901e1adc360851f8d8a43e2280ccd119ae33744228cb30196001456b8bcb167a2e1c0218f2512c6388c001906f2125032e0b6804319a2001456f8aa719ae33246a38ad713ba2b747ad80cb19ba0d364a681af835e11fa065d30319ae210c48680cb190639444178c9481974c0c6528cb317962cf45c397bb0d820c3483789631c765f640138002800b14040658c95000a1adc4ad93030a3e33746378cd7069a334466488430a02574c1b08043181656c43f28ab71d6e59b2280c51f19ba334466b85010009147e4a68004869b00144a6800519a2335c66e834d0a03309cafe9746869b334466b8cdd108a032c64a80050d6e010c05c879f1906256c63782d718161fc44b587f71b2e42cc55c8ac112a637cc1df8bed13e226048948c4100823bcc3e38e8b000614dc29f824911125494a41807e85af101c80440058196325465f847f0a022fb4002801d05ae0b846418cd718161fc431580410d5e010c6688cdd108a1a1c55c8f4f0ae6152c2ba8513192a1fdc9bd87c70bd661fc851823530e205cc78d42e1901e3bfc4b142d78196325423f8501000a007464187ab17da334466b8cdd108a32fc5e58b3d0086309ca8c91c11fae24443818f250e3a191c02b8a4105ae302c407937b27ca23bc170867c85af1abc31587f100821a1caeb852a803b2c8c4b1840d00963ea2002c50117da334466b80cb08fe33744228cbf192a2f2c59e80431992220c2cb8e7719661c0c38f871d0c8e05b460587e5069a320c35d86750a2600743d88a951b862a8455b8d411a8e4634aed88cf1f3e264c02b862318de27fc52c85ad000a0b5c20e95190806242a1a6c7e50c8e21141a6868715722adc7ad91e90f62309c28984032c4e16da280ccd119ae032c23f8cdd108a32fc64a80430a02302c28f8c830fe21a1c55c8f5b0aca33242cb8e7723d232cc3818c270c8e53122b2c04319ae032c23f8cdd19a221142808c0b0a3e320c3f88565081e10246378f17184d15960658c950d7e365a28fc0cb08fe325428f880d204a258a28fc0cb192a1afc6688cd708fe337465f8cc91106165c73b8cb30e06191ca6286750526007469f45018196029c64a447f992a253c65f8cd708fe200c641862b0fee3324402804f18161f7c0058cb317962cf45c38cd1008631bc80e8af7156e2afc6138aa3151e06dc1b18d472636000c5f682a9055e16a42808ca488ff3344021894f08fe2424053804d194a23ec62083fb0643312c7168321313911fe6378cbf19ae302c7cd882b009611fc324817321a2099c61383c724563ea4664447f90562fb4637834d19061aeca318df3199248ac613434d98de1fc480e82b78baa2afa12ec5d5146d032e66880cb04ba0adc0d7c653197e40346688cd7008611fc664834d190632fc350862b0ca640346598bcb167a2e1c652906f129e4a6c6378a8b15122a345348a7514023c8c32c865b0db21b6c289851f0b5205ec2f588410d0e23542b28d55035e1a22318c6590b7b144c2f5434d8086335c6688653197e403423f8cc9069a253c255859580f63e6a255ccbf201a41bcaac447f997e5eb4641890918160d34613922b201d0d364848373129e54c42de42b7997e335c99d8cdc84bb032c65f8cd119ae4cec31e40cb813e334466b8845121a194c488870f196610bc4ad95d2808712d401589411f3200ac4ad802b128212d462080cb121a33443188043111e31bc12e8c272f3e37cc5f6868b0d6e1b043ce8c951906312c60587f108fe268c56f897b2ba61c3c76e425d928231bc620890d2bfa118456e8adf04ba157c8328f93301622646758bec84bb25046378ca51906097435b882b05de2fb47c990c7181509764a08c832a1200fc3d1979f1816268c5f640cb896a00ac4a0809f929a3372015c4b5013e3294bea809f096a32940238c971932327401586310086243442287091286317c0658c311626063c32a8bdd17f60fc46f98b450d163acc2558ae30176260432884492185032e04f8c99096a32940238c970e1218c464e8845112622540158043111e317c0658bfb04ba163400186a70fae1f542ab90dd0ab22fec1e4833f073e011c64b8709193a21145b38bab0abe09ac01b820f034a33ec51f82b70ca6226464d8a0d1ec6605c56b80030a4e2774a569151088d0ade02390de84bb027c62f80cb17f60f24318833f073e326425a8ca5008e325c3848c9d108a24340158043111e305c23091750f123d8c64d89fb0932000c85392971132085c353932f0aae4562065c09f096a18c401597f918be32646528047192e1c2464e8845121a2d9c58e8bab17ba077c1e5825d2f763214759947526862b745708ae30956144c7ad8a8f1302032c78c87951b3a326c46288c30eaa3a8a12ecc99008e325c3848c170dca2b845718a8f1302197204fc25d111e010c01583ad121a) (ReplayFast.packedGroup 6 0x320c60587f101b200640f98c270866137c42088710fee150419d8f17111e3cba280d4ef0bd5137e0f980d9013e332406e87f70f8a082439244339182001404f81f30713309c66487f7124e365a0f9c0d9013e33240b382352375036604f8cc901b21fdc0f9416792b631bc4608005013e33244a68cdd01ba320c6058841232a00443fb90b3017232cc5f68c950d521c3c4d1933281b3302c4ad8c6f067e2304002809f1992253466e80dd19061fc4613846101b221048ca88730fee137ca8e90cb1f56141474f40d992b631bc6058c2707aa0cfc4608005013e33244a68cdd02ce0e2428084330c7a32cc21780d91de910ce04f8cc9129a302c4ad8c6f067e309c1ea81670712140406e8cdd08c2013cc26843281b310bc393818b01b110ce23083d5067e1e24722849915c6260427681d10296050c48283fd23a610cc3e2450199ba256c6378c2708c214043e2981b120a32cc31e8e450ef6399231ec7030e1e32540b9853701b219e2280c2170f7e4fe4bcf84ac8713027c2f58cc882cf027c664894d19ba256c6378c2708c2302c1ea80dd19062fb40b387c9042e34ec54b89ee82cf2fb404f8cc9129a33744ad8c6f184e118406e8c8302ce07bc0b982ed8a6e16c20f7cc95085e03343548cdf1965059e289894d19ba256c6378c2708c2302c1ea8167192a48ec65241679182001404f8cc90fee059a0b0cf3506ce409c0b982c90a56414c280409f813e21543d581ef02c20bb41c486159f3616b61f8835f21a23bf2176c8c10f56243406e8c8318161fc442a81ef02c20014237800312b631bc7c98e6908a2595c6138587111e085c75686911ff105860f7800301ba23046418c0b0fe2215448687ab000a1adc0b08513236e256c6378f931cd21144b2b8c2707e20d7c2c3888f042e3b8c88b839501ce530424982f1261220e20b0d7490d6e07bc00180dd1182320c60587f110aa24343d5800512b631bc7c98e6926ca595c61383f106be2b7456f888f13e23c8c7718161214a2fb486c821707c201049a98739072a4c2484192f905e220e20f7c0dd1182320c0f78ca50b5a0bb4002890d0f565d2431e83610c2a067c813806700ca0b24446852a8c7b24343d5865c85db03744608c83000a22cc65282ed0b5b32542178b8523c50bb644788c1000a03746418c0b0fe20bb4613836112b6067c63782c9067e3a5c224847f1d390bb648687ab0b5907be06e8c8318161fc448687ab03de32542178ff283df230400280dd121a1eac31e8693000a0b240b982ed01ba2ab478e8f3511de22cc613826b086e10c4a7880371f261f640f796228d27037400287ab236e20f468786491e3a19762d68c268c7b1eac16388b52ea518561b0819f209a15f42dbc1c5002915f61b0819f059234646e040dd81ba15f44ab894d0b5b256c7c9457d8d82200c2be40dd8d82200c06e857d984e07ce6f98f9a81bb256c6378957000a200c4a68cdd03e601ec06e8bed14da3f143e28513192a085c7138a171b0a48fc65241f38d82200c4a68cdd12b631bc2308d97077e302c4ab8cd7067e31040f98003095a3d8c77893f883e7255c00286c11006253466e8c0b18820f0c1b9895b18de3e4c3d58d972076104c64a842f19662b3c3878217304e1f143e380bb1ace46542988f5703e616c42be80b3028514ae41b883d0c2a1712280cfff08fd135e6588c6117fa215478b4329887e3a7426b83290fad11fe21f84c7098a00da1a6c089010a1df2139c07b1add06d60da87031e4a191c8bc41b588c20f0475c4005800a002c1a640058196309c0028adf1e462b746688cd70086337442281b5194a140464a8273007e1fdc23f895b18de11844cc8d970d8a2fb41eb8e6c88ff302c4ad847e84e706d44ad8c830a0232940658c2719ba001456e8c6f08c233ac5f682731f2623ecc0542738a02001456e80cb184e31bc66e846119d609ca280c1b50196309c0028add14261adc2808c830a561596c2b8f9a8a5733744ad8c6f08c2302c7c9880307aa3dfa280c1b512b6335c6688005036a1adc66e884515be3c8c021847f01d6302a23fccd70fe21402138c95b2fc106d66688cd719ba21140658c27000a2b845478adf154e3c8c56e8a69008632fc0da8c830c5623541388c95061a3b0464a8cbf17962e1c65293ff20de44b4217929500060c1418489da84e306d4021800515be3c8c6688cd719ba2114641852b0fe2302c65f862b11aa0cc43ef80a7009a2a6c7cd41b5836a302c80081b5181632fc0658c27000a2b745348c95061a09c40b68cb31cd609cebfc8bec84e35e2ca3841b58196309c6688cd7000a2b745348f5b23d233240d7830d12c660c4a3841af803a60c44b140cb800a2b845478ad713ba2b7c5538f2315ba3d647ad8bcb167a2e1c6688cd70086032c60581af1992210c6a3931b0fca11fc66e8501269240dc2018217043a08942e8900500060abc4ad8cbf0a56576c4678c8304e609c431181b50ca64abc3958526836b32fc66e8bcb167a2e1c64a830d08b62c4434586c7036a2fb223fc94d167a06dc001804319a2001456f8aa719ae06bc6648d470552002c659931b0b562e1c2d28bcb05620cd456b89dd197e11fc382906f0db506be0658c0b000a2b7c7918cd119ae010c0d78c830fe215942d69021197d16b60218cd1000a2b7c79180cb181606bc641894d0acb)) (q (ReplayFast.packedGroup 6 0x258a19cc0b91006302c6648309184e027c19c8959129e409466b8cdd061a1f9442a8d20867325645f6894f000a335c6058309184e0f6c66480b919ba2dc400183390d762d1427884f71f6605cc05c8803013e18249c188ef0aae33ca19cc8550fca38e464a4309817254c450883f1168a16b208bc35f307e437205cc09f18160e2408b8c27061202e470c8403013a12a4199c403013a001465f8c8319ae18ac6648ca5129e337442a87470c8e23bc78e90dd0b860ccc58196270b150cce381872f1532223c5b040b98806016c3fb8d97000a02e43654309822e309c1c48bed013e320c6058c6f06120ccc02d87f719ae001431e80b981723cca199c09f061233746378117184e0e245f68c83197e302c6648e19066605ac66b87af10aa463c2e34333997e32541868ebb23210c266378117184e0e245f6809f197e320c605894b036e335c002830919921ebc83786151906302c65f8cd718de33243d7874d0fe2463c39885c70dee21048db82ba8613252c0028117184e06dc437827b01721fdc4a9427b929640d400241179816320c1c48bed0082027c65f8ca50d2a0dcc1ed8117192a633c066854518de077c707900d061a10bc81a800a822f302c1c48bed07b6320c04f8ca504f60014668894b19ba045c6648e19097a089cb348a9f14322cfc184411784f600144a5838917da320c04f8ca50666045c420888502ee0c264ac8cdd18160f6c0208cbf0d2a2f2c59e8b8718de077c2308d0515ba2b845718f59151e260406e8e81288e2bd407a83090672265c733868521990cce13d8005129633746688c0b07122fb41ed8c830082027c65f8ca50d2a2f2c59e8b8713de27d46d28d9b13762a3c51a895918de077c2308d0501ba3f5c740944715ea214442980f50612345a08bc27b000a20244a58cdd19a2302c1c48bed07b60dcc6418041013e32fc6528bcb167a2e1c08b8ae314a617ac39290ef0a2614dc1248209042e188411f827505aa0bd47c389591cbe3f5c63781a51a0a0ccc7174117943209ec002880912963374605838917da0f6c1b985eb0e4a43bc10482170fd235749f2811684f7302c1c48bed07b60dcc6418041013e32fc652869504f61dec66e894b129e21bc66b8c6f0f6a077c52989bd13ee2604091937306ee430a3bdc27b18160e245f683db06e6320c020878110821ed45258a531b8e27dc3bd8cd70fe21fdc39287c504924da23dac38917da027c65f8c83194a1a5460587e719ae1fc431585bd21e11e06486827b06e6302c641838917da027c652878114a21ed443387e7a0fe2bcc3edc89f106d1ed665f869519ae1fc4315874721e203bc2de4781921a09ec1b98ca51906027c65f8c0b157e285c3bd8cd70fe21d1c34380ef111e4274c0d477b84f6302c1c48bed07b60dcc433907f3012085c57985370a7e357408b852b0c8e3cd4508427b98160e245f683db19060104652809f19923864113877b0f021ed44fa827b04921ff490247b599063294605809f07122fb46648e19044e1dec3c087b5008232fc34a8a510ae6187c3ed88410ffa227c4ac90d3106d1f6e6418c0b1c320e245f68ca5013e3324113877b0f02302c113838917da0f6c64180410ffa4814124827b13de370c76547b58a963fda3c0ccdd07b6010465f869519ae18ac42a8b710e8e000c3da8a510aea15cc289854b165e1e023dac855044e2a743d945c7990632fc6058c6f056e171a3bdccbf1296253c66b8c6f26e61ebc4fa918f0ba90e261c48f9a8eb7192433c867501c63434934454592b212a664a8ca5190632fc66b8005129e337418691910fee38145448ec120de10bc07797970bd50e2604f83890a8a256464a8ca5190632fc66b8005129e337418691910fee38145448ec120de10bc2544545813e32fc641838918de1d6c66b862b000a0ff46528695181660f466e877d19921dec381900d085e1f6c420818b0a8a1ed23edccc90fe2325468d8ab9156e00fc5408c268f6b32546418c0b12460aec2248bcd184d1df63fb91388ef70e24637875b000a302c04f8cbf190632941fe983d19ba335c31587f1192a332423793e91ef632cc5358a6f085e3c8c5278a190006171c85b8f4b20e62104447854b184e20dc6eb91572e0a0d7c6ee8c4716924d7406b475b813e252c66e830d0ffa303c61384610eb62b7448a475b984e320c04f8a69007e4ffc39ac5130e570cec392438987fa4e8c04f872b12c6001466b804f06c631bc41587df0d7e0ff4641838911da05cc3248efb11960ed408183e51bae1574a548d4920210e266058c270712089c1ea809f197e3cd40019073142a38dc6938f231b4a21043da90b72062144c44782490cea5a5441a87dd0e7e4be2395c82b0d7e3294641809f181625644a78cd719ba1fdc66488550e8e191c6778b1701d23cd46139027217a089c3818f5c8e3b0394576469390e24654a0080db2ac51a46001865d88ae399231ec33f0fe232fc3578cdd061a25fc42a8cc909bf1fdc37641f3a5ea4664979416781761942090ceed184d03760ef83e10241027e04f80d992ae335a04fc0dd1906302c04f8cc9129a33744ad8c6f01b21a2c35b86c5120e1e643ce8903192a2fb44d18a6b03e6059c4b487c30a2653bc32c870f196610ce27c86f683e732946138725247e144c19d40d992b631bc4608005013e33244a68cdd01ba) (ReplayFast.packedGroup 6 0x258a00ec047003a1a4c31e808d101e24cc4ac8eff09511a4e02395390e5a08f4c0d80ef110a1a4a00ec01d008e53ea00ec0470dea1dac3bd873127a6257400e808d101e10340268fea8ef7011c61386f517da1dac16b8703192a03343bd894f1da91dee0238cdd12ba10bc348476b808e01844ad8cda8deb011c37a808d27851bd602387fb0dea1cc49e987330e4e029c11c8d4f12b91bd631e804712b648b42a24693800a3b5216bc04705ae309c34986f501de018466d800512b2236c6378c4b0782310237ac04705ae309c3498703303608e468f953927a6337476a86e9808e606c11c822f1a4610bc289812115ba29a49ff4693811a302c1ee8cda85af0efc023806119b6023440782d70f3a02740589845000a03fc4b146419ece011cc22808d1da918f60238ed48c43188c3a8878a8c2b1f0cc3f88888c13385c8118d648b8f1d545dd459593c608aa2bfc975131e27144b885030365131e792891519b912b6af695e3076d04860908c58895700642954389b036011c1c489630e62467410889228917191c02388ef041a02ac8ce89628763037c47743898d7e606cbca85bb0b66191c02389630e62597cb8588ef12461d3481680df163e20dc4478a11095a24ac57888f9130235ea170c07910060e2203cc95b1006100c48586c700f207a417088b31f360c6e25d8f6c85c3100c48587d50af215fc170418591f20d2a03cc08d03d2253c201922d022e012c18d80790e9a23e41a590d11eda53f477b84bb09de5de46b08559072a4e4c0c28ac30df901e604684b507622ba403c8d9b295e545448843b1811a24ac7cd84991ed90c6e04681e9245a51d4a578b2900f2423c4888add14d2196c05d8f9b21a20ec20f4c0ed0916027c05c8f9b101a045c2018df1047a07a4536831b0bda2222245c09f01721654046848b085e000c078887b11ee423c60b8bfb17ba327422b83db019a4f6a245d08f013e02e42ca80ed12b651d4046807911ee21ec64e884514ad02e605c809f01e102e60768233011a02e4217800f245a000cc0d8a6d042e144c47b908f182e2fec5ee845707b6256c5ca92be817303b405c8233901a100c98581171b2e08cc7ab85570af21a4c5364233901a045c2018df1047a256c6cb81e914da0c6c2bf97c51166429a0f4c80d08064c2c29d8531280201ac06d8650817303b4406808d245a3e6c1fb895b28ea02e400188f7211e305c5fd8bdd1afe325a05ccdb101722eb4438964481db1654210809f011a03b48a488f710f6447c8478ca3182e327497d8bdc81db3e6c2108595013e2034245842f001e0f64247981b14da03b427c8af304665e5429d8dd5106e01ac37a86e90af222d40d1860903d233c2245c421013e0234245800301e221ec51684a111ee423c60b8c9717f61c3c3c4448b813e3e6c2ca8421229220340468f3506ce3c4405c90cb1082465429881631b9a33c42638441089223dc8478ca3182e512c5ee40b98f8a02e43e1425781de095c1974421901a027c1c4c3391f350d6631c853b0b3d0ce68308df281732bcc29d85310a55027e046809f017225344a785951fda37ec847870521150c26be3886f15e61f0c169d07710790a4e7ef8c16836b23dcbdc8a2c8173027c046894f129a10bc0018a2d094223dc7cd807b2ee5027e40681b7013e5ef4005409f901a4304814848b013e1f1c29890dd0736437c06d409f901a430481480672f26012c04f894d0c81027e40690c1046a40a424580db0ca23e6a046cc0b013e32fc05c808d101a06d466b800504e6325416987c50612253c1499793036e597c5f68003201a1082149cc0b036a335c05c808d101a0014184894f18de0cfc16987c5042e1f0c298853b013e09cc6138b590526000c22593f9095a2c4c2554309811a02e440681b5000a0b4c3e282170f8614c429d809f04e6302c66e830d0612309c579833917da0f6c6c48003085e14aa19cc00504e6337440687c5042e01ec1ac9831159d0c2605c953106110cbe27c88ee8613027c05c808d036a00141398c95197e2fb4352880d05a61f0c298853b0f8a08f4035823501b6437466e830d0a2619645348add122a1124ab1896285a7027c05c808d036a00141398c95197e210443780ef065e33741868bed1d661a9456e8ae1194a41bc5348a75151e4ffcbec851305a6258a139c80d035e21bc6f441b5811a06d402d8c26836b34e44a58cdd011a02e404f8461036a0c347228add19d609cc5f641b59296337418481b518810c2659186bb27de1daa149c3d5201d02366058cc90612309c04f833918de02344a58cdd05260c3444542938612309c19c8c6f011a252c66e846118160f5405c88031992089c35d8b45071239fc1498add1eb6284c3db809b0702144c62080bb27de23821c4c09f067202344a58cdd18de02e44018309184e332460592050712191c0b98f2504ce28e462043898172200c04690e70aae027c19c894b19ba0c246138c0b18de0f5466482270b62000c6c48f9b01d23c92046c0b910060e242e38b45011a23bc7cd86b1074a4a82046c5c70712001419c809f19ae31bc05c88030612309c6648cbf181623b40b98f9b1626099c5f696330c2a000c225808d20e518561648b5d1a3a11fa2e3c339013e0c2460580b905a212ae66b8c6f184e32fc5f684ab085e000c2258ceb1466430a1c4c339013e))) (q (q (ReplayFast.packedGroup 6 0x4d643d1914b07130ec41c2c50b11b6141477c42e3997e243435d86c7192a0c346528bed2f424584a388c5914ca29a421789dd15ba32cc83786db098e5f640a684492831062e0a081450d86013a0bfc00129ae01841c28d9b08ae062c486800105c6245475785dd166a011c657871506b6334c8e0898d18d605fc24f8b7f093a33ec2fb8855198a0dcc20e88ff108234b45938d80870b00041718c6b02fe126c61e8d9b03163abc6698855198a472c1eb8c070fc22fa20bfcd9b0316243400082e3008e3abc6698855198a0dcc20e88ff18d621040bf89df2c922c04150814d106e20f445b88b9164e00dc69683d716d247945f442e3929205fa16ecc8b0e1e32a214bcb7f166a33f2127c24f04d5062e4a2817f808e00046cd8457122a018483640d9856220b2000c001128205fc0ae8d9b1d5e24fc0c58855196a376c654400182fe05740008d9b08ae24346648eaf098e215406c427182fe00046cd845704e232cc97a8c9484e305fc6cd890d12820b720bfc15d0002371c6cd8457008e0234402816d02fe384464a8297240a09c412d84f8852f0b8c6644271808e02340b681a9100a004414b889f21ce31046148ec91a4a2fb48af951f0d8e170cbe6417f8002011c04688050022371c22b864702fe05740008cc91b3609c4171d5bb19ad09c635f8bed194a02340edc2e32fb105760ed8047000205747e78ca5011a203c6e38457121a09c435b86bb0d7e01345f697d9008e023400882e3230909c664a830d0d8a09c20edcd9b1dda0e240ed8c3308ae00040ae83851282243447d8f0a839b2a140e6438988ae00040ae83851282076c7e787092fd90e166cd8d79121a32cc26386b70d8a3254387947083b705740008d9b08ae24340ed8cb3098e4bd435b8c9483b705746cd8457121a0dcc4a089431d5e24544208b290d7e076c69687c3101e45220edc5370cc60ec20c5ccb91bb632b20aecdc71b361fdc48583bf1d5e3bc46ae40d3881a4022000c00112b6034c51640018002034c4ac8a2c8003366c22b80012b7632e46b891328003366c4868eaf1082115c48a815d01a610740008c6318d231943418fd10712319a000cd9b08ae24543818eaf108205740ed8d71000232a4a658647031603a4a5a4001921a24940ae87f7035e4094026887b02ba115c6e38d9b121a249475788410fee1f1410b8379077e365c1bf8021035e245438f841d1ae21c0c2ee865306b6277c7e891c1238625d44fc89ab00020f6c1e28385207a2bf48c28c02870b1fdc2f58537078e198c4928f9b04c20f645fe41db9b363abc4208dc708ae32d43fb87c50bd6409410b853717c20de41ed83c517fe40ac61a415d9b8e366c22b8373083a05740ed8385211a12a49768cb512b232e47e88eaf196e21042f5981b042e5e541bf94ef306234ba254c38503b6366cadd8959121a5184776438592b6076e0698d9b121a0dcc20e81db070a56ec4ab8c68870b371c6cd8457083a319486b895718d23abc7e8884118ce17ac3e282172f2a0de4a7783bf15f505760698d9b02ba31844ad890d05bb2ca4776415d81a6366c22b815d18ba243448a895b165105766cd845725e9034e4ef8d9b1a0a128442096490542034c0ae87ab0fb612f20bfc90b0cf20efc7e3415d81a623046cd8e4513be1284580817f1a0a177442082dd06b6371c0ae8d6d1aba264c10b8aab10c6207487784bc82bb034c6cd8d051082391426d8373077e0f540ae838517f2452460086bf1ea10e166cd8e451a0a2104069815d07ae0f041df881509520e1442c8c2e870b5fe442c8385191512a65e98bdb17c63d4c47b913082bb0f5c1e08d9b121a194c976815d0952255c5f044a992ae32d4768807b070b4d643d185eb0a0a42aa0aec3d512ae2ffa069cd9b1c8a277c2508b0102fe34142ee964905ba24941ad8dc708ae0e1401080a31326399c4f189ff137e034c2548d0702ba0de41ea83d711ee2fecaba8f9b21122f743628f5282bb08140ae822a8953323c72188f482bb39140bf84a110f657f485791fd145e01cc44b8ae502ba1b5471a40d39b36341472285dd13be1284580817f05ba0d6c22b8dc72c920e14010898f1352264c4f180a31082249432980d307ae357410b8205095241cc8dd9086895308ac42a88c6870b0dec1bf83d507ae008c10288f51326341c2ca435b9b3601845e182d717963cf44a08ddb17650d3e5cb88fb17550b5e47b8baa84731d645d54121af3e3e6a00ec04716d500460238f9b008e02340088297008e02344028011008e02340b6801d008e0234008842f1c2259cc130914b205e1e741d885490c9a4d7453d86ca803b0044023808d19ae0fec66487030e624f4c393882b27d63374641804d12c60d3c14f82171eb90046381804705ae004400e8cdd047218f40468f530f3a048400280ef24661f0c33686e88243011c1ad8c59011a0fec66e895900b6309c0908d89070a2b7410b885914d244749ff438597da02341b982e32f550d6eab2842e8473011c3fb8ed4803b011c39b86411b4617ac76a4011808e00749e18047011a203c1ad9539070a08e4002801130350d6e0238c6f011a203cc228cdd0952309c23082d70e0632fc349835b192a3844bbf89fb0d8e1ba410b8d4d11b61f1c28287d486b74f4c399835a8d27011c046880f308a258a254c047011a203cc22869300b6) (ReplayFast.packedGroup 6 0x2f0c86585eb0676083442087d72c66223c45a801b11aa2adc6cd800112262e6c22481f4811b1f043ed8061178609b41698047011a344c41e82e30c8e02e4a7742e381d2076e47c8b96819303245cf894f127a076c5e140c989b609b400880c9176e079c15dc86f2f8e252c4a6893705c60c2457982bb1a26122c076877c85c721bc3e197c7036e5ef487142bb90de5f1c1848af3106e344c45a82bb04122bbc27c80e8857721bc3e187d90af21c92064c01104da01845e1894f173e03241df83d507c20f244a6890b17262e2c5cb86c706be2e8c02788ef1a16131a064c0611786253c5cf80c9177e1f940498091057606dc4a68b9b176607bc27597c9094211241718f3c83df0044049808f146628d44f88f2303dd0b8e0db8b9b0126024404a82e31082236455c8ac113e2260488784eb042e126c25442e3836e2e6c048809512461c0c49b80050ea612843c891a12cf90aee00880611786253c5cf80c9177e1f943d5826d012602545c98b8913de36944f88dc7146a2ae483997c911b247845cd84491082223c7dc89230faa20d468f8fd283df4784987827c8193252c0f34011819200445e1894d057500460648011077e07bc13683e307ce0f441ee8b9f17162e5c5c98483294649ac1af83951a1a3ddc6ee82e3061a1f349c842bb819200441df805300aa01b4037807100a207bcc39826d0ffa200c5d1804f08de2e4c0db83e5172e0d7c47784c726ee378c323864b25a20aec686891f1bd9131e5d98095175e253c5cf83e117160d8c5d393e917550f961e483e488df032400883d507cb253c5cf40c98022014c02a806d00de01c402881ef30e61f7c0498bc707ca2ecc0308bc30ffa200c5df8ba310aa3a9c55b8abf1b362a3c2cb8baf1d2a24445d387030c8e23bc0648b93078600045cb83671735032619990dd0192561a1f2cbc703ce014c02a806d00de01c402881ef30e600443ef8093012a1ff44018bbf10aa236455c8ab71e9e366c23783e512b62e4c1ea8b9e88df2e8c34586b72d250f964898449077e256c5cf83e107924d945c58b9726422e6c7568ded21b627f4729401180a60154036806f00e201440f798730fbe09b40498091012a01845e187fd10062efc5d1804f00220f942378bc710aa0ccc4ad8941173e001446c8ab9156e2b044f88d9b1302443c48984eb042e112425384a99d5a2e5a237c94f129a2ecc35086af174e0d8c5c543e5802209b40308bc310062e8c3fe8bbf00a60154036806f00e201440f798730fbe2e244f88ab908de2f1c4a6833397661a545d5401180c22f0c3fe8bbf00a60154036806f00e201440f798730fbe09b4049809100222e244fa8da513e22a3c51a8ab908de0ccc5e3401180c22f0c3fe8bbf00a60154036806f00e201440f798730fbe024c04780950022092413e89f51b4a27c45478a3515720f948fc8bc687cb024c0488333929e2e7c49b894d09d64784ac38929000900460308bc310062e8c3fe8bbf0fbe023c04a801113ea27c45288ab90ae6152c199401180c22f0c4018ba300a60154036806f00e201440f798730fbe443c10b83e5172e200c3fe8bbf0fbe00445278f4f151a2ae42378bc7129a2ecc49b958704720012237c093012a47e2008cba3011e02548ff85730a46152c5d387a111f200421f2c093011e024404a835f1d5a48641f88d61089212640e4830d0a9615cc529898109c63e045cf43418a5e19ea199cb0f23c10c363ee83e507710b8e3e7826704d2035c01b85bf106907be3fb81e780c22f0a0edc8f117950666477850d0aba184457c81e6829f39e4be7408d9daa0016002814f0d820044046895b18de242466e819908c232547088cb325ea2b746758e5b17d90666046814f000a1b046dd8c26829f00140468011029e203c4ab8199184e147c6bb4199800a02344cc81db03322fb20edc00512b631bc0a781db19ba11840088ca5192a320c06683d703de3164754923b04f721042de41db929a00120a7c005011a09147cd4011800a1adc00840cb85be25bc1a08a0b14aa265c2d7814f0eaa1b72002c005002326c40464005811a004435f8ca517da09ec61381db120e023400281a900221aec35f80cb100a0134c4e8f9a84f7032c046880500221aec35f804d080e3c1c00281a9313a2842065c08d100a004435d895904f6309c77f80ca84f70234206880500221aec35f804d06e609ecab6843484f709ec0088959000a023466b8805129e1aec6418ca505c617ac3e2853705020f1a171c84101de1d1a13dc011011a103440286bb0d7e01347168f9a81974ee4199403f9d76258a008c011011a329481797d8802300444a7808d0022325466e803f101e0b8c4ac8c27000a03fc919403f99ba320c65f8cc912b2361c66b40118d9600442548a8b14d202346138407192a1a2c65f8ebb0196258c806865921c211ba008cc6f007e2a2c56e801119ba0c347224011994a320c64a8cbf011a252c66b8005100a18ac8968cb300223b9c8218f9a807f320c64a868b197e0234534803f05c633744a5827b000a10bc437900d0c6112a66138c83197e1b2c0878ca5019632cc806929b1d7623d2065c08d002210bc75d880501963b9cb3988ef21ba170c8af808285c70b8c345890d101e325418684a91882151463784611c8a0f041d7cadd13f629a410b83ae89532434171854512c6)) (q (ReplayFast.packedGroup 6 0x2efc02188432ebe234a047c3bf00a60154036806f00e201440489873011a085c0088b2d1216048c3458bb3011e27bc4fa8dc3151e561c04c9349178e002c49b8baf0ea62f2a04cc3bf04da1f943f58bbf174602744ac97f12291023e1df805300aa01b4037807100a20244c39808f0fca09bc5df8247013a2e4a047c08d042e024c047827904920efc485868b00a60154036806f00e201440489873011a085c0088b2d04da023c04a87d90fae58cc2a5888f013215cc5d18b45230e2e2c1ed83cf07c22e4c5cb831b173d0266049809514963d3c6e18ab92692235c5e3894b177d024604682170022024c047809501222e8c0308bc30fee02645df80430fe209cc8878279077e092448587d90d16152cbac91e0824707d48fb409980c22f0c091808d042e0262091c05b17260f544ac8b9e8133016c5c9894b178e25645cf846127ea5f22048c08d012202640f390a702462eaa04cc7f9042e09b4049808f012a0b4c5e190a70fb20cac124809915de2e9c0f4894300f624944a08bab173e2e2c79e8bb307c244b4769827485a72efc3fc87ef0126023c3ec87d50492223c13c8273af324782048c01104da09cc16981e7174e2efc5d58093012202540f48043124a250479e8bb30e0a1d3c346878d15162a345348f230cb2144c6d08a6c85a709cc5df8bab0ff202340088093012a14f48d7987f10824efc1698bc300862d1444c86bb22f20efc33f817311aa0e441058ab91726284c67f88f7179624dc4978f75178d0b4e8d7884104e62efc2ac808d042e024c04a87ef05a627c455c88d885a7024c047910f04f20efc1e883e304922e5c5cf84bb076909ce5d585570ff2023413680611786016c11c81230fae0cec10487c10ede121411f4123914e048a11cc7f91132236c8d7408d83ce02345e38bab11ee24dc5e5408d802202345c9805300e20154037805100da2cb4076811b173e08e45d989590022014c038805500de01440368b2d012602545df804311aa2adc6cd835b141a2e6c86d8bae8473014c038805500de01440368011165a03b408d91f68467046c5cf81ef9756250c091c8f71795046e23083d5251e5f22076c07100de01b402a8051108246ec5ea408d802201845e1808d07320e6c1df840308922e7cbe48a351e46046a046c061178602345c580ed0d16048c201895b12160ccc4018ba2824700440b58bbf01922b044c08b9f07c25f242248ead069d03b60308bc3002203b408dc0c902d62efa064c05300e20154037805100da2cb44608043019103b60468b8b0176023c0488ab91eb2048c08d83bf079e0f840798395172e2e7c2778d928193024c04a88d523c2210442187df0f8a2eda046c01100c22f0c029807100aa01bc028806d165a024c04a8409230e039404e8ba3174e2efc02187f111ae2ae47ad8e51176e1fdc6f8401184da00440648bc7011a03b40f781e701260254201894302d6256c4858bbf0d1608e45458a8d1e9e3c8c46c884110aa2edc11985eb0a2647fa11cc68b17662f2c11c958683df03b40f78bc312b60b4a0f7c8f3175503b60f38b9f019202345e3809300e201bc036805500a2025402980ed176605ac5df82d303de61cc42a88d9156e366c7a6859717362ebc1b090da83df03b416980c9178e0234008816b177e2ecc5cf826d04e62e8c027833305c62e9c799836300ce2e2c1f086ed03de5f24b3e870908a212645d7968117350b8e00880c9178e0234076827317460ccc5d9871928a22a247028baa84e705ac1398bb285a703245e3808d002205ac5df8bb30fca1fc45db8ba304e754c45c58bab0d32090c5d387190c4a5142121c899116209ca076c08d173e0044136894112ae2efc0fa80ed0fca1fc45db8ba308421b043cf41f5877e0f8448586c5171503b60468957177e25045e58b9f002203245e381ef2f9259f422484510932129c5cd8fb3172e4c840cf86512f3e5de46dc408d81922f1c049807100de01b402a8051012a014c1218bbf011a61cc42a87e511b203245e38b9304862efc029805500da01bc0388051011a61cc3f2885503e9023604680c9178e2e4c0088093012203b4224806117860b4c3e283e505e221048ca87d71ad611c45cf891307aa21e2076c0ed03ce0b4e1218bbf011a03245e38b930022024c04a82d30f8a223c42080ef175e235455b8d9b1a0a3eec5cf895b17650b4e04680110f8a03bc14a883e81db090c5df808d172603245e3801104da024c0488eb507ca1f5c10782d304d62e7c23083d509da28c40f7835b0fde1fc45cd8bc317460b8c44c8ddf01d90f96046801110621f12169c0111d6a0234136820f04d60b4c160941905c622cc4188ebd0f9605a40af8a3a85c71f54171919502c6057c186c55b006d0b8e3e588350a0a178c0b792f885a7083c16588730f89090e046824321ea2eda121cb9301922f1c00892050492091c1218b9f08c20b4a121c06104850b4e6d28a3507aa5f22123c2270126023c13a83d507ba2e7c121c959178502365c9826d00e201bc036805500a2014c579808d30e6090c123820905fa0b4c3ed8bbe85a703245e380110126025442a87e50fae223c46981f5a45e2ae2046c21701922f1c5c98093012202345cf846107aa4fd427640b990ce1f6a046c26d15e6004404680b922ee2efa05ccb9304da2bcc04680c9178e0044049809500c2) (q (ReplayFast.packedGroup 6 0x1a2453b8a79149e26f484c87e30fe22dcc5a5831b1cfa250c5a78b4716b60f5c2b1411f96f601f449f8b8680fb23dc5b3403396ce0d3c5b1803316e6148c5b3868f006200d403e8b7b12962e0c34b8a6514e2007634488f705ae007203ec0350c5609f47a5403396ce2d8c347803316b625644ad8b7b16de18ac118403396ce00cc5bd893f065900ce03e8b470fee00cc5b78941024100ce08f8b4f16ce2d8c347803316960cb45b3807d168e1f84145c8fb16a509f65278a8d11ee44b400ec01d170d00ce2af8033005e0cfc1ea827c823f01f45a38b6716c61a3c2af8033005e016c8598b7b16de18ac1188b5b013a047c5a5833f04fb1fc413e8d69213108c63fb8b6316ce253c4a18b83170e1c64118412b95121e2a08fc07d168e42cc5b7805b16f61fdc5b38b630d1e157c019802f09b602745a5833f07921fc45a99099011a294c10b89f704f102762048d970fee42cc02d88a321ca3c64919823b21c20d8409e94ef0be24ecc12389630516222203ec55f021e013403e83bf013a1fdc6cb86cb12ae256c5ad83e107ae2d2c8728b4e813b01f41df855f021e01345b9809d169e0f5c1ed83c516b62d2c5a9880504c210d204ecb630a4601f41df8b670d1e00bc01a809d06b501f65b38b630d1e157c0178031006a04ac5ad811f16e6148c03e80cd169e100c4ac835b96f61f8c2b88a4b11f613f45a9411f821e2d8c3fb811f169e100c4ad86cb1b2d04ae2af810f009a2d9c5b1868f005e00c426d812b16e61fdc08f8b4f00b643945bd8b4b134626e406e834f86662dba08fc02f0062033408f807d136a144c6e387c7042e3b0a095c10f16ce2d8c347855f005e00c4291807d019a2d3c0958b4b100a35dc365833392820cb647b8b8682572d8c2918b670d1e157c019802f006a1fac2b88a4b14a635e44fb95b71d1604ac5bd432b8baa27d218dc02f006a016c5bd87f10c562d2c515856e85c701845bf42dd8a6e037a16bc7630e9e00144a08b6e85a732143828c9884eb404426a832d223109ce83e8c1a84df0b24160816902be16e40354233995a252c6574095a5f22d82049c093187d023e04785e91a0e0b72047cff1122101b6047880511621f5c12d81a900d9023e047810f100a22c4208893f11ea250c62580a7126e011c4a08b290faa461c04a8fe3303a4be46c08841048e085cab0823300c5091e3e385051a9908ce4028047128222c44a18c4b011e029c49b8b290822461ca73893f021e23d404a8fe3303a1f5497c8d81108208cc4888ae1151e0c94bf642339932317c6188c97190a305c7dd83c108c20eba04ad4e7008e2ca4ab080a129ce23ec6178093979230da047c8b1126e312cab088b11896011c767808f128222c44a18c4b01260d2c6158c3518621c240ef86990f1e2a246cd8a010db216847dd88411b01024e4a185511282371404783cb12822014458894303521c2447d8093012a36743a68ea5127e126464f8ee118e633c42668ac50005025638488fb100a2a245498d9b130239148258c170006101c7838361193e4eec2cb8c9a8127077c1e588050fae096c3ea868b0d5e51d49818c731dca305c2ab846116ae33cc24d8002811f22c4625807197ba01be47d8bd280db22c43eb87d5008e412414a92f9106e01560348d6a80a7250c028c8f90009004616b806117862f2c0088937178d00461198b9f179601845e1894117663cf43848011127e0142008c061178600445c783bf080e2e4c972808e80a33cf40308bc3179625045d98709177e01440308bc300222e3c5d588fb18962e5a028c061178625045d98011171e024c038806f00da0154028809500a6223c4588b2d108a235455f8a8f28a21a2c96c4233979601844a18bc283eb1e5c33f4187a04619f429f85372406061a0f7c81104760e5470590dc82c7058c03541e784c24baa0edce5d01bd048e1b58f38823720447c240ed94ce08b40b940c981be14bc8b7409986ce4fb2048c35f12f9023e23097c8811b0fc46fb401180e201bc036805500a2014c0088b2d011e02445c98099173e01845e1808d12962f1c230811b2f9203b451982171fcd02360088061178602645cf809117260234029807100aa01bc028806d165a09b45df8043245603245db820d0fee432c11f806900ca048c5e3800b19ea24dc4a68745179614dc06f81da8247004404c8b9f01222e4c029807100aa01bc028806d165a211408d40c980c22f0c0088043177e02645cf80911726023c04688ed00a601c402a806f00a201b4596826d245603245db8ac10fee2604be4844b17362ef479a814f19e502660f781e6812302341af834e811f02340488b9306be2e5c04783cf1715023e046809117260d7c5cb83c9173e023c5e183bf013a2efc008805300e20154037805100da2cb41369187174604345d387f112b62ecc049894f178e1c642794091811a023c5e1805300e20154037805100da004459683d5173e253c4ac8bc7177e2114119408f87ba0f445c9835f172d02360f3801100a60154036806f00e201440489873011a085c596808f01321f945df894b178e2f544a58bc712b205ac5cf811b17250266029807100aa01bc028806d165a024c04a910f13de27c46e18ab926922f1c4a58bbf0086210c469408f80a601c402a806f00a201b40088b2d012261cc04682170126025404787df0ffa) (ReplayFast.packedGroup 6 0x20344a089370062241c279851309bd13ce590908b000a24dc6588941194e24fc656872b1832037463a979317be0cac5fe8b29190e1a9401883f1186619641f0833f03be29bc6bc89811512430c913866b30261e5423183e289bf61fc3e1859f09be38ac44444df8f86167c2cd887122f500c684580051282329c06e8c75190e24dc4068cb1192e381401880dd18ea422c0028941194e1cac60c979317be321c49b8b2906562ff449f8cad14622a242438ec709321d34752403181ba31d44068c97211600144a08ca70e563064bc98bdf190e1a9449b8b2906562ff449f8cad196232ac702934312f628c42898add218661fc3e18a69089200c44bc8ab086571cac60c80dd18ea20348458005127e136c6dd823b112216443e3408d87e20234985821702e60cac9b940dda11600144a08ca70e56306426f879f17be1abc2af804d127e32b431584db0fee43945fe804107c2268c05a89b9125e03740798da91cc1137e2af872b1832422c002893f195a2504653893709b6321c59486a1115a2ff427984df17bd13ce3fb908b000a24fc65684db126e1cac60c855f115a2ff419f8cb112822ca465387f109e632ac45987c329de3602459c40910e621c414a88b11e5e607455e48ad9122027402648a3a3461e5244dcd5b02e619246c582c9052a1c7c4589050913341340b9472b9d9e325c3958c87113614f429b87f71131226e3958c872116001449f8cad1282329c49b8cb10fee17ac3e3882b1082085c5ef8d0507ae077c56e8ae3142626046ae9815288e000c7fd8bfc8e57422c002893719620dcc49f8cad1282329c38c868d1c8a2b745708a69151e4e5c7bd8ab117be144c05d807b07fa31d4315879503a24694481807b0fc21caa44cc6410761225e579915c9123203c87243098fee0c22431c7f7129653ac6f0935904c20d9c30c83bb2f7e4e32430cb7d19e5214e04480850eed214644a84e29063022445e9056905f340c3e24811a2ca460c674435b86b64312404c2af0552138a3f7cbdf0e9e2f82374c8450dd11d5e6188c5f19462fec64e8f0b0ead1fae02b8a4085170da414547e7b12e36a23edc94300091f2e1b082c91dc91ed6179892f126218723cfc6bf08121c723c6c49f09c510160728f83124210123c0c1730cf91dee31590a88a2314441cd4355811222b41aa476f80d2374a3b5c0ef30351d1e79190b68e6f22c4824473386be310a202c40514111c9e264987d1bbd1c7607287270e391cb60728f4307de1c9e18c81728e3f22cc41f46f581120214b0046e98c563c2434346dd97ba317c4a88c728dab0bdc9f5804c8d2730dc6158c3b17a62fc41a587af18591a0e4a784128d031904358428f851e1e4a326c003094245b45f346038c062fd2325c67f0cf63e0cb8f817281db23b4076464182e6099c43e439d81ca101411d839c8c7b179c0b9463198e61fc464f4625a97e1fc4a6a460398b61fc463445e998ee2ffc3f88cb885f30be47fe45e784b60f7a2f1c06510c20bd46a742439bd24d4c12193be8bbb08ec98184071e3219c41ce42f3899e0bca2eac2110f9116f607181a28b2b075c241457f8d7a19fa0fcc04303f113c6278932e8ae7011c20ac6472c290a3625e8910828705140a1828d082907e60fc8ccc8ae3191c176456f99763284a43874f008e32ba1adc9e906b5158e83a8c072e5a30f22a4ca1d106d06be0d781e88a8b117c97440cb87960b8a00ec34f05c5004600e801101950a5e00882968a5b004493c451f8022420228dc01d002215fa271c011003a415226ac011003a146a226c01d0899075600e81d4898f004400e912a8983004400e86028953007400884c0894f0074008911a863b004400e831c8917004400e8e88800f0074003448580222612241c01d00223552238c011003a5aca19ac01d00220cd222dc011003a116a062c01d00220312237c011278110d600e8011212500a600e8011005100b600e80110059108600e8afe87cf007474243e5803a004489143e3803a418a1eec01d12e50f4600e896c879f00744b843cb803a34521d7c01d002233ea1adc01d0022266a1a7c011003a265a1a0c01d00221a0203bc01d002201da199c01112e9015e0088056865b00444c7431b80222632171c0111ccd0b5e00e80111c750ad663182b518bd0a2e1dc8f8b076909f66b0921909a2041a118cd990769048641f861320a1047e40389c0806b437401a407da82a01aa01ac0d7072d00ce643874f191100c686e88ed022e1fe4446852d0bce5a0a017d0dd11da03941a0401d85c600c401a8b67005e29c408f8b6f00662d8c346801c8067047c5b7802f14e200cc5af880316ce00c401a807d170e011c5b582d70d121a6447d8b4710562d4a08fc33316cd00be0178b5b12860cb45b3402f96ce0a2c56b803316be200c08f802f12821b044a68df305de2e0c5a7895703d234145bd885516e500be08f8b6309b626cc0198b5f10062d9c017803116de1a340908b4f2a620fc45a380dd1696063c01f81b71c8d048608f8b63136600cc5af80311e262c4c5a3411f936600cc5af880316ce00bc01893eb0d7620ac5a58df3168e2d3c08f8b6f0d32037208fc03316be2d141df8b4b141e2b5c4018957129a2dec5c1917508c239145b9870319fd00ce5b3832d023e00cc2af8b67005e00c401a804712822dac5b782d70d2a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x212c73b842115ba000c53486a706c206441ca839916360e3c14f813d009a5eec83d4191800241bc03683f31096003449f804305721b4c73b8adf154e209c1508ae1151e2b747ad82b501720d2c3d584210006243444185a1100a05446bb868b080e085c11682370f6e144c0c8930d11f6327c7ae8c732f765fe43a183e50c3e17d21f2cc991e762f720c8c3610df206441cb42b982a2000483780b9069601b41f9893f0086003415a890d07ca08b411b823b295e108400182b90d4e0d8422490070ef2465c0c8c43f032202a4266801687cb0544203800120de02e41a5806d07e624fc021800d056a24341c494af0842000c15c83611d050e264028d7721ca1f1c2ee859111590546000906f00da243449f8a05056a003413986e515ba284c05c834b078235b4727809b15c6260456f8aa708c20fcc4228043100a23ec4128f03193216a42d285ab05b208143aa8151190a39d45ee81df1faa120c2764151818e033c06540b9900a24fc1fd966b04c20bbc0c7989d009a04c4625892f077500060238f9b056a011c00284910006128448689630e9a0544245800107e61ff460788af113e4814139899f04ce00dc27c951f0e064d8c44582a101724752000c15109160ad402380050922000c250890d12c61ff4607827307ca00041ea882b146223dc64c914317b90546023890d12c620548a58bc504c205b40a883890fb112462b9842e87cb122c15a8047085e00140019527094223dc8478b1d1932305caba92ed0ebe1d7400083d50d222d5c9b18add14624d840c080c70f0a0abc1588a6907c9122e5ff832b17f51086228921d0dae0ae21f9ccb7193a0cae3ac874f000a011c006431f885e191c6e788ee85eb1c043438bf6853b0fcc1b582611ce50a6e05d8fc882eb1cfc7c18731281205d46af40dd902e18ec2cf4063aca60ee2018c29b05ea0a72017c00d00c232ba006c0dd0ace03744a1831f195a018c5fe8c61067e00c4654885501ba2504486848b194e2c840068c8716523acc56f8ae115c63c8c547898112d6346c314832b005e2f7a195c3e11d8e13cc91391b908c60c6c18b8420805f03744a08ca7063e32b40188ca9001a321c6c38c7500c62ff463091752a623062006c06317fa00c46548c61063e32b48ba8c1901ba0034486894106560d8c07284090d7e013c42c802f0b26491c1cc867f1bba3562195c06317fa00c4654831f195a45d460c833f01ba003442a89410916329c47e8bdf0656223c2488ea71ec213cc228800309ae325c54f8d2713022b7c8dc891109321c0c49a88fb1aae36a461944f3b05a244a26bc361204e11243d982170736039c03f857d0b6e3eca248c33f156e2b046cd89811e9a46e4001849906c241340cf432b867e595c4b58fab00062b0422483611302409c8dc8499088210fc7d980a905821de2006c31f195a00c4654885501ba25042458ca700c62ff46558043092230641958c61067e595c4b58fab00062ae455b844906c23d6c7ac966d269210241f8821717be30cc1cd8c9701760032248c31f008632b40188ca901ba243424580631286135a245c03100c62d34656831f927e0372159c855254d03de1b381b716ba3b9443b826705924e62031c0f70566018c594894101b90ace15980a717bd0ace08782b31832101cbdd804d1d9e3c1c4028207092238b418f989c856700c4087837301163b3a08ac9431189022e8a58ed70da9018e0458c19022a321c031894b102a256449f8957196231840028ca708c239145708ae3151e260473a8bdf03be400c6df8f7d0d1626da031c063196203de49b80dc80c704546438063194e250435b889080c7045464380f715c22a3c0538bdf195a1dfc0318c61081a250c245906f21a9018e3bf8115190e022c60c803101ee2b8c4c08ae1151e2b7c5538add1426029c5ef8cad195221544868b2109b611841eb81df1dc2258c80184ed18ea01b419b833d27d632ac0218c3300c63c0c6a0904b094a08841598fd507c627fc81f85ff00ed122e47e8c751ec24982045cf07080e0454643808b0d6e4b62045cc97011632c4119c9371189022e6568115190e5eec63a8ca70c561a540188ca910aa08cc6308943000a46f40454233995a00c46548855121a045464380a717be329cbdd8c750fc62c8426d81df12c6122c0368d9b1d41045608a8bdf0b3632b449f823318ea1b1c0754233846632c42cd8cad12b231847838c191c8a2b7453484f3194e00c47b78ca88b37325c08a8bdf0b3631d436382ef0d39166e27982330ca600c47b2423389e6329c08a8bdf006232a447e82332ff231d43508523126e325c32c906f1a6d13ce08a8bdf12820014362866a822b2064658859b09e6306440c8cb1036e23f411988b5080e00c4654894f126e3184002811518ea391c82f481989e6306445c8c751032037464b879b0d39231647b8004917313cc60c88b91e0e32b245cc0311952478c64b48b58d161aa46dd8c7489e713cc34586a5194e2504448c0050cd723e41778c328b37253465344f389e632c44a784f319620dcc0878937129a41bc79344f3819a196c5348add01ee25647228c6081ef00c465480f7195900c60188c610657250c06ed08b000900c647e908b000a250449f872b1832037463a880d2f260cac02580311ec23dc2018d08b000a24fc195872b1832037463a97930096) (ReplayFast.packedGroup 6 0x5d5a04bc13d000a01e4837842f000605fc55b8125001e0fcc04381bd108a122c0f488f72d22025c64c4125810e000409687da810f256400040798002256403c800f00021d3409e906f000a463c09687f71e3a021c86e85372c4e61fcc428a20810f3c7420187f712164c2c2ee8cef024a254c0b0866f0ce2621437e8bad2956021c042876904d621d20b0c4032ac60e6495d87c1256904b6007812c827b250c0004079800201e44a1906e80f3000403c840d001e25640b6880f2012191c007890d0e9a4dec37b872f0cda185206acbbd0fee035203cc04700f21054001412d827a475203cc48b000a09cc00783f3000205fc55b88f71f3632641fb8b4512b25a44a8b81bc801f00043a6894320de00140078647025a03bc3b5831f0b660ec47cd400f80022564000894320de10bc002807902c2003c3fb87c50f865e54a7781e9024606120b0c0010e9a250c002906f085e01e4486803318ae0614074d14b01d101e60de874d0002250c837842f00060014486840302c2437412b91d510aa01e422484812802244c2dd8ad71306060c4c586fd010e56d40a687691f3a0d2a0c1c74d0002250c837890d02c2437412b81bd000a475442a8079280216ec19788ef080610bcbf98ff52f2a20f41e9866111f23ddc1a54161885e00cc6c6913b01de1fdc79587c2825b2494837864711de04b4000816112b2243462b80a7011606120b0c92520de1d3421793fd0c8e0b042d885c30e3e3c34b17413d837a2154492906f0e9a0fcc0b6848b027a000c21786471e3a09cc8f48a951a4e2a8456f91712c1a244209ec41d037a2494837816d09161f9402183f310aa0004486874d11ee3e6c58e8c9907ee315c3af966f08b62adc8478097168a5a4203cc047000a47540008403121a1d342178079006604f486e87df1006558c1ca969129ce02ec10b96290a46360c8824079808e00148ea81bd0002100c3a683f302da010c03c848b1c265a44b378ab7012e37ea09ec0471d7610bc201803321ba0e54477832f045a082403c887c8067109489d4001921a0ad4000906f127e04f424581bd00662b740c18f0b02c242548ba8855044a09ca0b0c1f7000200340c18709164a243478587610eca2a0c38a871300662b7451982b5027a122c837893f037a0cfc139846107aa1b948e08d0509ca0b8c420834f094612741a58161000507de0008183121a3c2c0198add056a41bc0fb82258842244a0fbc13d09160ad4000890d03063c2c541879f0fde0f840068709164a1d843b287150e2600cc519906f127e06f419f884510ba243c1f982e309ca0d3c24c84a3093a0d2c001835f0f961f9a0c1c03315ba04f4000906f127e06f4006874d0306165c84a8a0d02f20fca0c1c00120de00cc56e82b51c8a09cc64c8421122900ce000906f027a1d341c7803302f31fdc4588ea503ee429c7978fe325f220d457c883f1bfa4c944ca826a8067000483782b5027a122c49f81bd067e1d3484a917510aa1f9413984a912222b7c5718f2313023e7c68d888f126a12640198c990f0e13a427582b907920d2a019c00120de1d3409e848b127e06f484a8855056a12a44888adf1e463e7c447893509320cfc571898115ae260c112803308ca060c27483c902f20d2c4ca84290005089609e848b000241bc49f81bd212a215415a84a912222b7c79187e51a36174c9a34033800200343b2874f056a41bc49f81bd212a215409e848b0fca12a44888adf1e46346c19f85fb1f3e3d6c94384d70066478c3168a5f14c20d3c18d831108c608944e744d7800200343a7906f0e9a04f4245893f037a425442a82b50952244456f8f231f3e223c49a84990fca346c19f85fb22ea09cc7ad84d71d560acc2af83e1009e0d8c3f744a9827a122c000906f127e06f415a909522ea09cc486874d15063c2c254888f126a126426b82b307920f841a587ef132a3b8a279c5930cfd135e000906f08420ad2254c001121a3c2c09e848b20de24fc0de82b522ea09cc3f2833f1d2e108615c88fb06950e3e000906f127e06f409e848b001a0ad402183f3108a0e3c84a8f9f156e366c551938b122106f60de8cb8871f0fcc000906f127e010c509813d0916003415a8845071e1c0c54187090da61084139846107aa3c5c3ef8cff0bd11086486800120de24fc09e879f009610843ef83e50bd1108609e848b056a00041f9884520de24fc021896b2c862ada1c7c3f3108a0ad409e848b067e0004837893f008600344bd8adf15c63c8c4c088d52bb60e3c19587550f0e2c74318842104e65e4c5ee83e12186489c23182b907c6604c1a54421867e0f543c1438f827a122c3f882b5108a25ec56f8f23067e17ec571898115ae27745098a6900020034837893f164a32642f48765071e043ca988b13233609cc1a583bf08c21e24c1384ed094639c40c084a909c61b7a1c7c001001a32643b2813d09160ad4422897b15be3c8c3fb833f0bf62b8c4c0906f127e243402587ef07c2489c1c783e58a7a1aec26f438f99322c9401994750cb24a94289862d0f8e297c5308217069e0c6c23182a3139d0e260c986ee846f08dc32842b9889211443288003046f13246ef8faf1b51054624c8426827b0004837893f02a2064409e9094832308ec1c4413d8002003415c86d3100a05446bb840720de02e41a5806d07e624fc02182b50f56)) (q (ReplayFast.packedGroup 6 0x2a2c5448a691b36196413d891082cb0014006901702ca1d4c7358ec11825003e217800e8307028c0bd815a827f30b47b78c36822b30347228c2a81df07bc78c853b2801025604a80052eb603bc08a81ff0ca602540f4890d0246258a04ac13f183603bc08a8653008e0034541809512865e2c6318be11a5e1d9cc13868b30ae30d204ac11501de203404a8c3502e2060c65b4095808e003409f8c1b022a03bc4068653012a250c6978c6328ea45aa0c1c1ff197221145ff8047001a194c541813f18362c941e1894318c6398c23087890002033c4fd84a3094a419c11184e2827f5fb40778115101a07fc329890d027e0b840918338827f194c08a80ef07e200044068df30d1607fcbc98be10f5632e42af8b25008e250c0068a8318c60ae497a8add15be2b5c5718a6913ba260432c813f0db21b6c28185d10176028c0bd85292a0e5c4c51e8a41042e2ffc4df8057067e0f8442e9361139e13b40d5842302b503be08a880303fe32e465a8855022a194c0778a830306387c3638be1045a306c35192fc845b07fc65c8cb510aa194c0778a83022a060c70f86c711f630d4345890d06be0fc4868891115ba29a409f80bb0ca22d240c7820709de00fa0c1cc99118a32d40ff8cb9022a5fb46f9818f18362ffc8ba829082e301b40c140ef83fe243402380050ca6045409e975a801f03bc280800e822b326408a8170844b011c46241bd8d960bba0b8c1bd02e232e40ffc93f03ef37ec002410b821600320dec1bd008e00340fb9804837b243401f417198c623044868c1b037a32d46838add1eb605c44b141bd9836318c460890d037a042c39541bd9bf632fc63181f718364cac56e8f5b02e2284c53481bd0e1e07fc3fb865329ce1cd432c41ff8fee61dc3f0868b0cb230d428990bb013505c64608653196a05c48ba806d17fd07de3878c770ca607dc0de8c63118237ec65f870f0da2194c4568bff0bd2539c3fb81ff15ba2b7c5348f230cb2144c2f588411166010c4b541ff8fee25ecb5b8cb7304222c47f141bd9bf606f465f41f7996a163c8c941bd808e194c2a78a8318ee392c65a81bd0d96326447d9389186906f60238ca70ca6153c5f08c1b0ece0a420d7cf23008642da0d4c19703fd06164a6808c82d316ac2d282a9019504f6217803305c2315a074c1690881020e5c6836905ed00ce217808101d209844028bc5048a06a4019808312c6072c0e68d9e825b19a471e40f18d764982069d4eb1bc24d648a5838501bd023604680f08193256c4ac80d3035d02563639380811b02340649531128624fc09e8b132ff2060c09680948307011c45887d70faa15642ab905102c30c8c43240c9827a023406481610d7637ccab041619282023409e893f1946250c39e8c6d19aa011c40f9560819325040238ca302c21c0c5948183116203220c1c941008e05845948ca32abe02345a28943127e04f44a0818f27de3ea404a40c9811a1aec09e87d711f630fc0648efa82c3250465e8beb19461a640238a2712861cf4636893f19aa04f4046878f2ac22a2c0c7881f13e230240258fa9198e02545aa8fcb116237d4694413d90060232092c4c9209902560219714811b24fc66a8c81011a04f466387e3128232f45f586af1db6011c006894318da02546678043295e233c55b8abf15462a3c3bd931a812b023409e8cc719aa2504023806d144e581a046c161128232f466a84db19023b6c0238125014e023435f8c09009e331c70d8363184a3f2c57b8ccf11622ab40c18d1b1082360441b81851162250402385e50e9202547e087dd041e05ca0c2c6750cfe05cc32480e3041e0afc03587dd0b6a15720c1ccbd07aa3b6c55c8abf14262a3c5138ca30d2a1e2c3818d2b0cfd04964a08cbd19aa32046498183181204940368cc7199e010cbd641839902250465e8c930d42011c5948cd51db600340c1929b1945060e64087f115162a345348f230cb2374413d8d1a827b33540928c091902250465e804717d61abc4a18c6d0fee023459486ec811b04946048c8119aa1fc44a08edb011a30943fb8cbd19461c9434a82490676144c09e8beb00820f6c8788a5313ee3a2c0b0c94318d904f63fb8ca31056557a046c7f7024a30246408941197a250c02d8c6d19aa04f43cf8beb011a558209ec05b19aa1fdc4a18c6d024a30246408941197a011c0068b2919261a843768beb1946441c447802b214e05e445997cd19ee17aa092cca31282011c5138125192632f4594894318da24fc0c88c251e522fac3f0955e824b250c4078941194604f449f806d1fd233541d68124827b14dc651880f078e0984aaf412d8abe6234c074125928232f4640862b008e39d40268beb0e7a1abc5138ca3051e0cc454d955e812f025c5f796571821025e0bf8ab705ea193a043c0190ab62b4203cc853126900d604284cd2c41003e0778ae6800324343a68001001e01e40438125027a41bc21787f726f6025c13984032616242c09681e90d9605842f587c70c2a60942f986fd215a00d48568b0b06261da40428aef10e905863fb840312161b2c9858161158638742f78505280201ac6f68f5682c34c2c2194035815200d427d8e30825b1fdc9bd842f2466607c78c982521ba14d43a5858a812f01e409e906f085e04943fb800f010e24349bd800500021d3447c834b07ee025c130914b0816) (ReplayFast.packedGroup 6 0x2b5c3ec868d14ea27742a58edf0d121b6c0e880f3012705343564079808e01e43eb816504d501ee0408183012a23040a380750102011c0068719121a250c04987f7100a2414481807b027a013c4588ea502221d3456e8ad715c229a44ee8a8f027e1b6476085a117ee3604780858d16ee000c926904d0d4e052447194e8812702040a38075012601b44588ea50faa1f5c5428079049d024e0408943012a230403a8719037600040498191045a38145448ec1131106ee0a381bb00ea02043298079046e429c7978aef048d06ee0408943012a23040a380750e32194c45d88bd006e09140e881bb0002539c11b8edf0f1e11245448e031b720e1a122c081117a22ec0278943012a230403a80470e32194c486800129ce08dc701840926164e0c135854b29e2091c43e8fe911de3c74488838b00062b740a0875714ea10b211bc09500ea024e38c8092828f01d404080470ca624bc0a388032ff207ee0fd87d6828f020449f8561128601d4023800d012a1c640a38237012606441168e0515120c92116c0010102250c62f8c73182e118411640938ca6539c4868093014323ec0504237828e020449787d70102194c03a804703f743f416d4165868612520a3c081127e1584498892f128601d4023800d012a1c6448687f7100a2414481813d009e5bb403d811115ba2b8c5348981027e051c00184511de60fa47b78c00828f4b2c01b814716ee07ec99441479b0220dc2df82c9028e16c2088c71925ea2444a978165089221041b0854880f720143fb8043051a3e9c3ef87f7048901d6040807b1262020403d892d189601d43298b1329ce020449f807b125a00041fe8047012a1c64027811106ce12b430b8613214e1f5478089031d662b745708a69151e196c3c780bb03a2052a088c075162601ec0408943127e00041fe8047001a025438c8653022208dc488952f2bca21043fb90df06be04046d44237809e194ca73885315ba2b5c5708a6913ba2a3c32d86d90f1e02ec2d081d10296330c4718e308223000c03a865329ce020449f856112860004023800d012a1c6402195e115ba2b5c5708a69151e26847608c7b108a10d203dc07500020ff40408047001a025438c8653255a01ec45388b11176158417984ad006e0d7c1b381a528ae2c4c4a1950d2a4e000c13094e715ba2b5c1168edf1426277458a8c5b17ee31ec60981dd0db239c420f84e280f7020408884bf132a4ab40008047001a025438c893f017201ec56e8ad715c229a44ee8a8f0db2168411b4245897a0bd211bc075010224fc2b0809500021c6476084d105e612fc24c83fd008e194c2b694e7009e316c5fb865b0f1e1e2c3c480bb03a2187c60981410f6a0d7c47790df0ab602ca088c935010101ee02395e102f254ba03ac081008e003404a8719128601d497a89110892210449f807b0b123ab411b8b07176a578203dc0950e3202044a18075127e011c006891110824bd4224890d140a0914af2859707f636b45648af3237501d65708a8f0ca602044a194750002011c00680950e3224346ce807513ae095a03ac6530102250c08887ab012a1c645708a8f28ea0004023800d15ae277436c878b0bf22b7453486590a06174403a88c100f6059a088c0950e3200045708a8f0102044412bc93f0379044604a871915c22a3c3299475000236743c5861f0f1e0204023800d15ba29a432d8ad713ba1b6c0bd86d90cb2140c2e88513014629d47ad862b04e6077c0888c5b04ae1a22139cbe317b22154401818f17622f3c01487b284af152c401818f2741091697a95e508920d9c26498ad1bbd08b60408047001a025438c893f25ea5f9c2b04183927e15820b3c71925ea3b7c56e8ad715c229a44ee8a8f1342196c32c86d90db618842ec8ec10146140c0d38529000e28f44df8a55069e060c2d7889505563c0a03dc44900020204023800d012a1c640de8ec102ce39ac2308bd700f6316a0b3c22d0d4a3b1c32d8167182108b6116868d0cb602ec3288c1300f62f42116cbdd00f631ca0dec8f51d8e31a20b2cfbb122a39145a88ac8827b31a46328d8718b5020609e87fd0102059404a8719000a3e6c4ac88f70ca6000488f8c1717f63914794888b15ba2f748448a6916264324a738f148103025438c80051f3604f44ac88f7121a194c40a8f7d0d162f140698081051a003456e8ae10ea629a454790891b3a15a45898c7282cb3e6c607813c81a32b7456b8ae114d22774547865b0db63b1c92080a301a104f611680011f36025432981bd027a05940f487f729ce1c941d382451215059609e8653000a3e6c11681bd121a51b462b413d800a04f43fb880302ca07be47b858282cb04f47cd890d0ca6025438c8005045a06f43fb8c5703de0fdc04c87d10f9e099c6d8842f0eea00341b388031e6a02cc2878f0116c220d47dd85ed15ba2b8430e8a69151e12b40b241ef812a001440187f70002194c7cd890d045a06f462b842f29ce07bc502413d921a258c7cd890d0ca6001411681bd07ee242c345825703d248b409e88f7193e295c42a8c9a84af3e6c329809500020fdc485868b048b1b2c0f78560837b24341fd92d904c220144b182451c4a0eec1b59633037a040c0988b37006d091640282612c6612ea116cf9b1dde194c48682e129ce000404a88c703df001448686530e3223dc0508c731d82))) (q (q (ReplayFast.packedGroup 6 0x16c078840d02cf059c4b14191801e30bc4028191185a1aec6274191801e30bc2ee8c0d11821aac61a862b1f36016c5e986ab186a30c434c804700da250c6198afd18561c24933417187a2145c3d8405b80b630340b88c2b12863e5a0c1c5a11b79016e0c1913503061e7c61b80e500b61f7c35f881506de30ec0b993270cf61c0c2028513268e30fa0b8c05b120a060c35f92d900b624140c186bf1b2e2fc402d8c3702e230fc8ba87fd1875016e0c186bf00b6242a0c1cc2f001e04560b88c3e80b710445f8840f185610246068fdd187e0454023805b1ade258a02dc0471882255c61d9175186e01e402d8002822b1aac2088bf1081230342078c2b1fba30fc08a8c3b22ea30dc6198461077e30d44b18709122a2b7456f8a131e46060c67f876f0485060e6158bf118760cfc616887f0fe23a9c0218841113641e20b8c9371f2d04564a58c3f001e30bc6f78bf11866256442c893f18560efc20489571882303461a8d8f0e12045456b89dd11be05c41138c3682e3085c4a58c3f18561184584907f187243bc6a7884102ee2db4051c6db0db2028c2d585a5098d042e61688c10efe2434085862b0fc62154460877f1856003c617890d0e12165c5018adf15c2010c7918a8f214a3b8494d8bf117a644c4208806d1f69059e6158bd3128230d40ef804718661c2461b893f1876165c5708a8f0696405461841658a7e18220aec911122a4e1417485db0a59052627281ab09d9007e00f802304fd051e61e8be918aa32446578c23078a485a07fc23b24663e149dd87c7108217c447690dd2a8a14c429b93170a0e141405d9779009a4c6414f86ff09ea1f541a99825116203fcbfd8fe504be3b54703905e81d709544f4832c81a3070492681fd00ce065c0cd86bf2751024e2d2870d0db101ee1648fb31ffe12aa03cc15d229d016e2b897488067611c557400f80b6256c0a3807b001e01e407583f10126327c62f8c9b18e600cc42a87e30a4600349a0870f15ba3d6c53491052e72197a019c0eb028e01ec007807900b625040028653121a10bc019800301a2384c25e84b504c5034602783f1128205242d686c501a105261af8275065e099c90c414781d6003c02d90b3001e0fc41af80790ca601ec456805b0efe1fdc6cb8df10d16085c0a4800d028e27bc0498c9f18be38845ee937317f505261f8896906be0cba0a3c00f1af2366c0f940d183da040c0a4408f92ae231a007c05b12ae003c02d8941000a194c4868147011e10bc62b408f801e01e40a38e1300b6023c63e8c7910aa256c622408f801a1c3c0a380d1001e01e4329808f2c121aa45e88bcf19f223d2047c00d0e1e051c068800f00f2016c0b2895b011d05963878c1d1c963082047c653121a59d40478e4b15ba2f8c5348e54828f01e4068804d01d6003c04140d181d6016c36282ef00b6255c2b0895b001e034209fc94100a101ee4ab805a801f03ac3fb805b12b65e7c0078941000a04fc03d8a2d07ae11aa09fc05b12820446848800480f70034387805b1282001447b911f17ba1184480400f80b6256c4ab865300f2003c217805b12820014088887b0006549c03d8a31027b23dc88f8c1723022fea088c6530fee01e4007805b121a3b9c4ab937b01d60bbc3ce82ce81d71aac02d407b8ca624346cd82712afd01e6329805b12821b0403c89570aca07a203cc05b12ae2434329805b12821b0403d807901d6025662b800480f3016c4ad805b12821b04075805b1282243432989570d8201ec217800d0e1e02540688c2100f231a2068c05b12820014050c8f70103020460b409580b62504168409380b62504462408199362fec8ba8c5e80f736ec17040799c8a2b745348a1300ea4bf47138c9b044e2fea03ac8f5179e33b45f140718b6e1112037c5f90c022a6202dc0811286016c038807b0ca651d403a80950e32243403787fd10061a4c05094be80df020449f805b00e201ec3299475000201d40408047001a025438c806f051a2b7456b8ae11eb629a44ee8a8f0cb61964c5286db1b3a3b1c92081bd01461764bf595a7063a2f3a037c047116207ec03c405b80e201d404080470ca61fdc02d88b102f224c403c405b81021fdc049894300b601ec3299475000201d404a871900de144c32c8d7914d22a2456e8d9d037a4cecbf5406f921a194ca3a87191fd224445708a8f314a3674763806e812702044a187ab00f6194ca3a800100ea0204023800d012a18d4c528461127e059ca5f407180f6194ca3a80750102011c006809312860344c5286350ece01c2068c05b0321024e040806d00f6194ca3a800100ea011c00680950e3212f404983731e0e250c021828d1b7a2b7456f8ad715c229a455389dd151e268432d8659314a1b6c6ce9241037a176428180d101465facad389a71356351c1e582a70665024e040806d00f6194ca3a800100ea025438c8093314a51fc1468add15c229a45098a8f0cb61964b838ec717a211c404d40939286020203dc08100f6250cbfc807b000202540408803127e158403a81712a62051c023800d0e32194c4868079117622f401b81112706155c69a91d10006549caf2875715ae1a344ee8edf0db607440494111810224343298075028e01ec401893f00f222ec45e8037000202542b081712a62011c00687191e222ef447780032a4e57941a1875715ba) (ReplayFast.packedGroup 6 0x3e6a0d0d13d25c5051e002809f8056023e47c800c80570d9c0158eeb013d00ae04784c91f5a00aa03dc1a1092d00ae04784c912860d9c49b802b028e04947d995f9059244f40c992991b5260e403d41478142027a015c09f06ce3b940478937005503de10781891f7900ae047893f128200ac017808d128613241b38f8d04ce2e4490c93f3140a0efc1fe81910e4e0a841058905089262843e284bd0486532ca0f8adf14622a9cafd8d471ed5022e053808a811f027c1b3808f1dc902665fd8c73216e327a047c08f011a027c00c8099022e1fdc340409984ce027c047808d0032253c0db894b01ee051c34080990ac208e6482828a828f027c047808d177a03dc133894b100641a4b1984c51d6a0644ad94099929608e2047c08f06ce027c08b87f70c8223ba047c09f011e0fdc04c8267014305cc79a408f805e001404780a1013e051c3fe882b011623dc64c8c5f1936305c4558bfa848f3eec4898c1b08c2318a0a3c90d011e258a050c08f121a303c0a38962811f00140479087013e1adc17781170fee37cc3208d5a811f023c04f86b705de001442a87ab013e256c35b8367014237cc88887df18862b2c072844908ea085c2c393531f91091649f822c813f027c046800f211e10bc04f808d12822ca4007894318ba09140078e45122a0ae460a4245813e02344a08001001e3214217893f191e250c6448b29005e3fbc56b8ae115c6277454789810db64a6c0a68c711bbe2c4c224960a83df24dc0fb409f848a252c48681850056253c0db8fef03de406449b809e83df0914217893703de0012122c247085e24340c2894f036e00bc49b800520de098c58988f7096e326462f82451909098e4868185085e252c017892504bf41bc47b8257993e326464d8c8505a6467c639424f8a1a1f4405983bc848f06dc7f7842f0611027e217809e83df003c046894f036e0614017865303de2c4c83788f7096e326462f8245982e0b4c79442439972318c65a8c1b048632da0f7c653001e023404f81ee848748ac5ff41ef801e02344a5818503dd027e1b381b712961fdc47794eb013e3d7c3f4407180e210fa07bcfef01ed08e602188fd045a23dcbb780a70086022cbb7423780063152116c00519b5032e2d585a50195084e44a97fc83fb1e2c32b967705c5061e33e81870a7e1f04b3d41fb87de0d7c9018ded214107ce1b083ef099237b46ef86ef076d07b648e883705823e0a0f4c4b91d4906060c0837a8393119c28f41758e8205d20dfc193002906f645888ef2932084c82787ec806b071c01a406380c613fc2ad87dc83774c3429f87c9046a0e4c3c041ab8d720fbc38e419d82e6192412d87d70fba55ec82e419186ce11fc0c4c389088d059e0b980670a7e19f49d39153015611020b1c2c7058209bc01b85b525ae058a0a3c4b3028d03be1ff80ee828f364c99186ef1a11050e3b6896682830e2421f405b8312016a09dc8d711a20b9c2eb831a826f0f744ec4135808e00ba094c92f0ff2045c2d187d51e0a503c12d8557039206fc261813711da02b409d81292f16012409a413bb03e517a09bc7f90faa155c6718f05281e045c094978b28bd04d60a08143050615e43e34129825224dca2f412989861334023849902522504a2f412986a20dc4094800f011904a6a3a913f00c2051a08bc7f9019202d498386bb11de0daca2f41159d6a0b32064c7f9016a032408b88ee81931fe429e87c72196083447780b58a7a358c3fc80b501920454094867f0486517a094c0c90d76517a08ac0c90472517a064c6f30a7a358c3fc87c7022a40e494b8de911b623b40b383bf016a1fe4379853d1ac61f1c08a90391f122bcc3238173042e37a4064804b02521aec35a841b09760ef40839299010a04d4437893d20d104d6a44806120da308c6c48c54825314f46b187f90c9619fc9a984de819302d4379853d1ac61fe43e3811520724a5c6f4882b0d7a192c33f9353277e22c44ae40b58de614f46b187f90f8e045481c92971f1223b46f48665019202d409480e30d3e4654179938c825323b43fc8de90de614f46b187c7022a40e494b8665019202d40b380bb1f122bcc0b9804b1682454c2cf819d088a3e3c094894d12aa106a094c3bf1082609445894d7000a02340018ea92121032629e888511ba038c7aa40b58cca1bcc29e87f9022a37a40648a7d016a517a064c66501761bcc3fc853d0f8e045432382171bd2032426f804b0276466c07191950321032633287f9022a1bcc6f4945f128203245918135082604ec09b81290b82465209ac6650de614f46b187f90f8e045481c92971f12191c0b98de9117e609430a834d16820d6409a8fb08323158ca44806119a632bc65d8ccd184628346f2837c82cf1fe41ae853d1ac61fe43e3826104ce43ac81c41158a7a05cc11a87c681ff0ffc07f410b83962d9203bc077096103c686e819e80b70f8c3c9400d8d56016c4608f9b050a003441d40b58d062d1202dcd6f1875003661a80f100b612bc6158c3b00962fc45e9890d001e30bc08587f707ca30b402086af0c561bb405a8709111e003443f8647056d042e486805b02cd03c602d8bd30d5630d41a58c310d3203c461d894b1e0e256461f8c0d185611840ef8edf0e1200340238f9481e304544608c310d5630d40c88c3701e2042c4a18f9481e3003c617890d0d56)) (q (ReplayFast.packedGroup 6 0x89c698413f8fee0f1c3348724825b01e40388c888243358413e812c821b01e40868c9901725f6a086c07903ed042603c81ef00f22f84631801b000602340078c890d7e04fc5ff81091462043460d83d5024200341fe93a31b2e23d45b88cb482432ffc00d80031de63922086d5310242043209fc07917c2023400780a71911048641586bf00f2006c1b180e51596013c32893b709e5042603c8be1001e322435f8c630036000c6cd817f183610241b1879f1216013c65a88131e9a23d204fc17f034101e60a789570d6e25040028079013e3d4c047409f80f2027c4a080d5800a022c047409f8d6e4c0a03cc941000a23dc0848941118e2fec00d8003030a03544a08005013e01e460b4109813e1adc9c486aa81ab2504052ca2d0009027e4a0911f1e8e027c00d8003030a250400284a108a223dc5fd82b31935027e4a0911f12820014b9a801b030a2504002890d07920f840068c571dc611aa029c8f50036000c0bf941f257a2114029409b84160292038c00f0341014e660879f17c900fe007816e805720bc39286f504d5006e02987f70242045c01f809b005603540b9887d04ca0cec29f86631216006ca0284f08037014c3fb8121007e026c06a811710fa0cec29f802b02c219240b9882f11da027c0cd8109003604fc49b9825314201c209fc3292812258a04fc03f0136048432380d480a700ac006819700560a1401f801b0086026c0158645001900fe015800d027e00ac0068053036e00fc04d81b7011a011c017893f013e051c00d804300560034a5f81e5108a53b20f2d4bf283e2adc303862505e9059e3018c5b18ce31a45eb86af0dd1051e04f81b7127e006c0218047005e0234015809b0242003408b84bd283e2adcb0f86070aa23e7ca5f409f80563714006409b8242006c015800d11fa029c04d81b726061774bdd8f07011a1a2c35b84bd02da000404f822d12863714017941f0e1252fc54480be813700ac142809a817f1e2c3c7862b0ee1026e01586ab024215cc0b38121014e09bc00d802b001a023401784bd048e2b7c5538add14260d440a3893f00861b9c8868d6d11f6327464d8c5f17ba20946a3846101363f5405f82d9035308840654167824200ac40281170bce18f46b7826f100a0484053801b12c616c49f292f70bd6185413885f33142059a090c121001e09bc04641a1926e02320cdc02b1add065e47e88f9048905e6094853119e610fa0b7c94f0119053e4a08005030a003c846401b84de0234007801b024300ac7e6800c822724dc116401b803622c40a3410980561aaa068c61b0c1e1ea2054cc9b253631e2036c08f0009006e054816f19e6048482682c102e6006c41a8cf70b72142c03581131f81006e054816f087a33cc090904d0ae60b1c0b9802b0342006c068850500da253449b81ed1a1a1dd433e8263032e04240e7406d82de33cc068850501520b1c0d0801b02f210f41b08121209a15cc16081730056066c33e86750d6e1afc08493a70352073c0338775127e01b40a7888c833705bc67980d10a0a02a416381a1003610f41b08121209a15cc160817300564d4c2f981c500d61afc0cd8109039e1dd449f806d2e9e053e481814e81a302a416381a1003620cc0bc816f087a10c46798121209a15cc16081730056428c5be852f0a6601ac1378aad01a24d4c0cd81e50212073c49f877483cb00346f7804f0b82072c12140d181a207942de40d1821203444ab8679127e065c3ba81ce81a31adc33881a301a2083a137c02b1fb9098e35f875a848724d402841a180563f74054883302de33cc090904d0ae605cc01581a117024114107c9351f350686006820f0c2e068449a8a24841f255c49f88e70eea18720d0c617126a23120bcc0a902de10f46798361024241342b982c702e600ac4a1895b0eea05e435f8109034219c49d38197039e00dc2df855b10c10686015816f024241340b980a9058215cc679895b02f21afc08489430eea10f416381a10cfa083c41a85b90b7e01acbc7801a841f04848268173034219f4015816f01520b042b98cf312b605e435f810912861dd421e82c7106617cc430806b0336073c18641a182de06846794179929e05e40e2c675201617cc2f288348343253c0bcc959170105be090904d1dc902a6090904d015205bcbfa8cf282df409c0b784468153048482681790342409c0548446834306840bc8121209a05cc1b08cf3107e141c33a86bf274e454c7c841a182f202ec090802b001a1c0c6888673038a01ac41b82ff1a1a10fc046874906c2250441f895b04e600120bcc1a102f207162f985e5107105e609081a11a2205e20d0c121209a05cc33c867d0d760bb4ba94179824241340b9806b0b624e443948b810cfa19ec35b87488243083c21c8ee50056048425c8f9a8243083c21d8bbd0c8e10e481385b700ce14ac0e2802b0342414409082e5127e24dc0bc420f8056083c164824320a652b47cd4243841e3704277820f1b823474164801904861244c1c8147295a22dc090893f02f32ddc0368178841f09bc813843704c600ac13a820f107d09d613785bf04e2051a139c02f21221684c1389571e7e31946348c5f10aa1d8c8334271899a132c00d426f82e616c2131c02b001a12e4028424386c2409c121846d2ac6370403f424380563c740b98dc108ee15f4107c1a1099a) (q (ReplayFast.packedGroup 6 0x2104a0f8a3115120fa494d8c1700e2317a036c01b0006022c04c800b297e00340368c1117ea31941e18b71034101b60458099001652fc006984f00f230745f7806d034101e6045801b0006002ca5f800d089601e493d860680f3006c0018075813e28c2029c043008e00bc49b808d001e014c62e40718036000c005800d0782112c24d808b021205fc38484d916ae286c518982713f6555447a81d724f6492c102820304560e844f089ad01f901b6005800d0036000c24d80992a4e0aca029c00b001a006c001849b01160264084800f0e12323c60a878917f1010e036800b8212010c0298c850656002c0458079068a539c04b80750086423c029c04300f2002c04580990036003c046805307fa158403880050102201413082ef1896029404181310dc60eec30c855d039a4e34a9a825f005d02961778261100a0ff404588632c6604c408195988103001404580990212006c0018a2d11ee04f45fd8c73010228d43fb82bb035d014e021800f011a24dc04c80790036000c0da80048017010c4018b13014a00bc0238005211a003c046800b205e0aec02940a58da2010c03c88fd014a2ca40c282d2814b010c03c8b1328ea1b4440180970116042400d800311fa02946478c5d190a41ec5ed844b03be23dc3c7822d1526063cbb440a59626010c089808d00f21b4404c8109126e001483780a511ee0a4a04bc04301323054007808d126e0264088404380864fac053804d07f6022c402832080eb006c0018047005e24dc8c5808c8087022c04c81090036010c0028075012e1fdc4158641118a305c5ee8c7318be2fec64f825d0c99025e00d800300860014045809900a6158447b8081982e317c5fd8c9b2fa24602029c01b013200140848053000501d602180050132042400d800316260324029c8c5182e2f7462f8bfb1b92326a021c08b0132042403c801b0006011c0178043162603248a48937011a2814a9380010e1261d40408ad715c627744c091651ed6014cc418c1080a7006c001808b013261d457189812a4e04240298bef21862f42029c0790132006ca93808b000661d457189811ed62b845478add1426452408489fb00ea35b48a382290d3212740ea40438036000c023802f0116026408480530fee010c2b08937011a1c24c3a808115c22a3c94d80a918b6304c8ba8bf68087014c02188ed02e63bec11c404380a61fdc02380790036010c1fa88b1037a1cdc49b8903236e0712021c7df126e022c021801b0006011c04c8079011a2814a57809680a7011c017808b0132042403c882b0c8224dc0468a0500021c2405c804300a6059c32a8695024102e6023801b07ea22c40de87d500661cda029c08b0086011c0178099021201e400d8003011a2814a9380010e12059c05c80bf0f562a24549805302fe26048618bee811724fc4a5808d001e423c00288f9001a022c3fe894b011a0264084801b000620ac47b911f182e2fec5ee817f14624712045c0050ffa252c046800f013223dc47c800d190a034c04541218d322f62089c079001e006c0018c5d1b4e2b84547810917b6077ca3a80010f1d03860ee8594817302e455d80be8173384c17a83470c56235ca5d88432c79026609f88fd0132044a04ec8271012209204cc0b9013a2fec62f8109027e252c64f80790036000c49284a11aa60fc41af809917ba43440b78487005e41bc51b8a8f1dca32141698ec68133354c492809d017204fc4a58c5f021201e400d80032a62048404c8ab515ca03843fb97bf0016010c8378e3481c3042405c813f18be02746a98099156e54c403c801b0242539c642894b17f618c463983f11936148c27e409992962feca98863118e6006c0908c9f067e0264753888f0086210481a88371e8637740708ead21be049c901409d827e006c2038937000a0274723808e813b02e40a3813f126e4c0c4028109129601e4365809d02da095c0b5802e82db201449b800520e205ae7738f431f35051e09f8937000a4c0c3458805129602e4084801b02425eec2ee85e7028e1d34838816d0e62067c89d90dc828f317c0848c9f0036000c36e8a8715ca23e471a800d111e312a09fc0b9021201e400d8003011a003c09f8c73190a317c000812102d611445ee8c9f0d5e1b745448a931b3626047a690c3193617745fd413faa62023400780b9021201e400d8003190a317c5ee8b4502d60efc1f88963001a011c26c802e8173042403c801b000604fc112802f04660234594800f02d6317464784511b4e2b845718a8f13024a6c6389531028e582c05c9788830b23dc08940e1a2960d7ca98840900361df45a480e101ae3434287906b2f2a1224756416f9bc63d0a0a3cebb028d053e47d800c828f01e44b1413f91f60034096c01b222204867719136821b14dc3e34109824204241f880792fd9042603c8c99118a006c001807918c6306c2258121021a04240878413025a32e45ff83e10096053c3fb81471f5204fc32083a511dd051e3fb804719124afc2898146829f306c65a91750341051e8658f111dad04b603c81fe824301e40fb812d021201e4631810d17fe0f8400d8003193224fc5a28cb90bd231dc020812104923a2c4f797db04ce05cc49b808d02fe3d0c60d412180f204b45a28c77127e32e464c810d17fe04240878c630036000c47d800d027e32d40908c1b20e6) (ReplayFast.packedGroup 6 0x496f414f80025bca0a3c0012c55050e0008b6882830004a69413f8002535a09ec0012a2104c600088fe825f0004a4e412d8002517a093c00119cd0486000942682270004a1e411180022e72085c001239504260008b74820b00045bc40fd80021b2207bc001083103a6000841a81bb000460340d5800232ea069c001166903460008c6a819300044b240bf80021b3205cc001199902d60008c3c8153000466940a780022572052c00112c1027e0008cd8813700044b34099800231fa04bc0010d9d02560008ca0811f0004670408d80023242045c001184501e60008be880bf000466240518002206a01fc0012cf200ce00080331142022c514802b00be36042d08939128a011c01f8df923ce20043d0826b1bbe11240308cd920da014c5488914807f0004019808b00be22845148d8100a2136c49c8945008e1bc470687ff208e38242ab8f1f164e4be4679803f126a33947ff85e100f2238c0e08289050e067c06e86cd01ae3efa045c0331b02168449c894500a20184041c001008e336462a906d00a62a446d34033808e21b401988e5052a48146b58d4281034d947dd8c4c80670184000893919b2011c0178033108225140288cbb1f762b5c4ee8add142641b4662886b28be02045e28449261a301c5a18c2281030004023802f0ade517c79686da80a3000403095e6806725140308001166a228443388350b421eac023881d118200cc0288ba11922338449c8cd900a6251c53f89d118d629a4570815d0cb100ce4508867006620d2029c001008e00bc2b78cd920da1b62019c5470fea00ca028c86722a9010e0818dae806b13241b380352b0a00d41b388ef008e02242648191064e0b0c059850d22ad00d61b384c9010211042248035008e014c02882a101ee010c030807b111e26543b6957b0aa902061b38047099200d402980f700a2082c0e193f3296501ee0008cd9199a4fdc6624053ac42014c0a0403589920d9c1de826106ce00d44774079928e6244475403580020d9c26483b7077a010c0238f8d2c4205cc05b85090a1a01e4166843f0326005c0358035132a229c3e784f7092e259c1f7804b061e01ec030800119b202bc041407b8c72166203cc00109923e341b383b7077a010c023806900ca005c01a8995111e229c3e7807b00f22524a0b86cd0096567c93881ea80f301e4b8a407b80ca0fbc98b8f4080f3000433b806100e1010e264836700860ef403c8fbd1b5a377c1918fdb013623bc3e48509016d01e61b384c900860edc1de807901020bfc44485f11f1a0984045807b0f8d020603c80430102022e1b384c9076e0ef43e7826909ee003a040c3670992010c1de8261010102160008047061e0184041c001199a334c48d9343192102061b384c900860edc7c6807b0f8901e6264804301023e3403c408180860d9c264958480f70e3444b4079914e151c3fa89950c2e4eac9eb404389920d9c0238043031210fa021c04309920d9c0238053064e265403c894510a501e60008367008e13240218053064e0c8c03d84411f022e444ca874d001610744b387970f323c140008303073e011c01789250102594c1f78d3d00c233346698c07184631ac48d80790fae21143c487df20ce01bc0d8807681030214969883080f7011c1b384c90086014c193899510a6010c02386ef032a57640a683670992014c1918b91064e26543a6800b128a1e644a48d3d175a0fbc03080798002011c0178ccd19a658ac48d915b1fa101c600091b5199901b628487c880a7588416680650ddd010e2648367008e0144161804280a34a64028404380020d9c02384c901ee2e4400582bd00a625143b689951292223c021901f07da01b40e1844121be02d4224935303760f7c42087df00c2334c603943f18d501b61b38047099203dc5c8804307de041a021c0530eda25244ca82bd06ce011c26480f7172201b4081812f0266010c01b406d80a625143b6894915a6265410582bd00020d9c02384c901ee2e4420d80191b5e22eca2087fb0e4e157414c807b0b021614085405386ce132402380f71722014c4ca8001114e36bc4b381c31b69014e0e588e32162375a028c43f037e111a021c0d100f6041400a8dde807f33cc074402b906e058c41a401b932a25247748db6801f00040a18934801b00040a18ea480170004a44400580022cd462a8ccd02b2054c065400392be00060288001025a002c01f800b11fa423402140018016253c015800f0002002c001894301a9000e00189590015000e000800b003601c44868943012900060058943000a256c6fd800b0fee01b42af895b204a253c0468943000a23e400683f71b2e1a2c320800112b2013400d800300a6305c64f817f0c562adc8c487031e160f648c28c9d2a2e5cd203aca8925350146006802b00a101c6038808c80db002c4a1806d0016253c007c08d001e423a036c06d0056001400589590036045c5a2894f081a100c62b4071929e002a036cc7300a700ac4624043928608b2015c9430017002c0068551005623f4029822d00da010c49b808d001e029c642404380da042400d8003001623f4029822d0086112c006849b17ba01d4801406d8016053a029c00b011d010e005800d01324432015c04300a6002c04580990212006c023802f297e01b43d581170fee1c9449b833b011a14dca9387090056))))) (q (q (q (ReplayFast.packedGroup 6 0x1f142898705042e196449e8a6f01a2286402e84490896248c0ca8236832f09a40cb80dd016a08f41168265013e02a4045807d00be02e409a80d5108202640ee893d01a209cc11b820f1246502423d853f0f920e8c81c8019049a22ec3ee86110c1617d2126c64303fe2cca107c1350e8205d439f892102e616c404390330a6e3c7c1078af308863be400b81c71269077606e80a9011604d4046808f127a0354382862b108e212406980d1067e09cc12684a50946077444991030c410776423884902960d3c451845f03b9093619f87050fe218ac12690b71052224c0a5857b0f29093619f870515722adc55f8ac114d2280454789811d26449c32c865b0b8e188427282e300420ddc1a7824d055a271a139c33f0936112c8578b3b146a20843a3427191f60252036c0b10fea43bc0db88a70f8608d4135854700da4404475826f8aee18fa134c23d045a0dcc031812c849f1fe404c41958f8a1f0c57985ef124208cc0328195047e0834222423d924a04fa117c7fb308508ae22484611246027a0e0c173281a0064104822f01d20702105c135099223bc0b9940d02ea08241058923077a111c23e8103002905960b281fa83bb212442382e2839f11e498e8db32ef20e5c1cd83ed1bb9068e1588184833f1c1492d8ec6830f0f6c03c415d9402277c21588230dc1052e0ee81d7003904860458143021638cc06e4101875e055c370407d80fa02b6116808591ee025203ec7ab00fa24e40ae406d9176151c30589470455018e089819f00c601b40308939017202a425f80d105e622ec49d80d509a2133c42081351086017c7a180b1281e385c06e8099011a02540c787051d82441c5f98a8880db018c0cf806d1272018403ec0b90152210c02f406d82260d7c1038063108204d47a1893b1c2e089449c893d00fa07ec1f781552bda0edc9368daf2ca6040449a940f0a1e01b4820804f01fa482c0a587030176018404780a9012a023406a809924b64a6a03ec0630226210449e893b1e86385c047807d14da14ec289967b0e0601840688079011a063c74c80d480fb018c0898841127a24e41af893b1e86385c09a8225040e01f43ef8085049e24d43ee874d249209241db83bf00c2034406e80a900f2023406a809900821c1486a8ed31d150216089884100c63d0c1af81351c2e089403e893d127224ec103888f117a22ec01b87cf076a0ef401c806d071a248c381806101a20374054809501aa441c04c407d9c2e0d7c3e185091c3a02cc4918383076d018e0cf80351082044c0428187039e0fbc268892f099e0bcc25f835f026a3d0c058872d281e089403183b3024202b4287855b00da1ed42a3823d0422026c319807c830f24bc26884cf05e612fc01a8841039e3d0c0b6940f030e02c4286854b0c1608ac0d18271078e31b404f8beb1946302464087df279a2b346d28a4f160a44248b1422b81621fd4c11835483830a2c05983b8834714341af83a704ce1f440b980ad1fd21504a608396830f3d0c1af87dd049209841d385471df60f4c10b8271030d0216089819f108204d4139824904d2099c04288a7128a24d40d190ef039d068e103835f042e09bc13a87d5150a238c01b83b7038e07041c8838d11de05cc286822b001615740d184bd101634ca13ac7f50ffe12f40c3426f86be0fbc2568a850fea073e25e800a810b09cc133826910820d7c09a94af1e8605cc042876d125a026c137822b1bce02cc2aa924925ee01b4306920b080102161398267295e3d0c0b98249040e210449a88bb0f9e1f4c75e8fe90f8a05542898509042e012c01c80b71bce073c04d87a50f4e16740428187830e2faa139c00b097a06dc138c06104cb02e442280a8833f2104089835f116220dc0cf899f099e455c162824f11dd067e4208d81116200cc1328055099200ac6d9826e80ab22c441b8d8100660d7c09a826f11de143c0cf82f30752080c02a958e833f22c441b8d8106be184ca1b85b529524c94b3d819f00ca3a1a137c09b029e3ba46f34265908222c441b8d8100660d7c4a4893b28ca1db40068037132a1844a549325160e1f7417883a70729098e25e936484bf59cc00642578e0e095a12ec70f1b3628049bf42578e16120a123c62b0f26433c0704245879a02d41e480dc83a7099c1ae4011802223620dcc1d30371090e03496e0805728a401540899c2e0222043c8bb010d0096782802484730fbc70a42338da21d1200ac6d10029005e368801684571b443a142258da23c42107c6d10b91080e36885c483ff1b442e5402f8df600ba0fbc731005d07ce27c802e8047191c017401180460042010c0210a35028e01080a2803f007c242413b804604ea0f8c6af0ef507be00c882e83db4a1c26a41eb86ce1c9a0dcc7650371061e359809e8113408c0c34047808e07ca043c089010d00963d18ad8800f00940034129837e04a20f2c8070f350736403829c82370fb408d41cb87d61da20e2c8a90de106fe4038aea837b1fe40f841bb8e0a3dba0dbc8a7256105d61b68174836b21cc2e741af86ca05ca0d0c06101a5066e5cc812c8093018406e40318092201c130836b22ce00c49558fa080030004ab841978002158a0c8c0010ced063e000856e831300046b9418580020a5a0b7c001250505b6000869a815f0004057416b800218da0b3c001082d058e0008ecc82bb) (ReplayFast.packedGroup 6 0x70c94c899503d603a46808ad515a61f3448f8f450531052e0968dd71baa223c403922b01b904760768173027e24e408e88b10296479c6a4414b8f4222c412d80510fa9047605580ed027e24e40b781730046044c03080d100be03540548099000202e457b80dd023a01e4096819b0a99047604a813511f607c405a888f0992067449a41058f1e1e2c3108629029503d608983bf025a0f540888b9081db3cd409640eb90ae3a6a064c5ab0b520612056ced703b623ba044c67d0a6e0ec2018c3f9006102163dd8a7c80d307940c8403d840620fa011c0610422008c01e8479123e04fc49d8054807b0214108802306be03441058069011202b402f835f127202a4399807901aa077c0698923007a210443b80e707360e5c10b83ed244a063c06e81912726090419f81eb203e08dc11f8487146628d47ad8f230f7225ac289888f020a19fa034c211004601a406440ad835e23ba034c869124606bc7a1402384220344069820b0172000401187030e7607dc7c1902301aa0b5424496ff0e66037403c81df045e02a40c8833f031e04243c7806915122a345498a011e46260436d8213090e06c40be84e2804702ac0114085927602b2011c21106be008c07283ef0e6605949018095041a021447780ed00a21902042c9390109008e06a800101720344069820b00f2077c11780a901d6112423c8237004608b404a818f021204d4044805f102208f406e81910692430c1218a35145e091484283e302ae03d44d240eb847608bc05480d501a201e40ef800101720844069820b019204d4044892300be02540c7810903f208dc408823d01ba06441a480eb0176090c1228487146628d47ac9085023a03d41f14245893e11341f190c3210a28d2121c7931576346a075c349067e064449181df06be0e7c121839b110e090410b93930b9a14e4100867d047e121c5198a3513e242140758d28847f1264ac78935111e3cdc226828e847b0844117823b03ca03220fcc1eb1b5a13247de83231fb5008e11b844903f212848a08a31145e277c5728e350ea6008a11dc099045e02a403c80d504220344044805f031e1ebc06e823387da03b2117c939027d084613880b483e31a1c55b8abf15462a3c0f8931a8113408c044901b01ce368cb3d89230a7e1752105c0610415083629c857e81db0d7c076420b825a0344105816500f20f8406e971304765e9c073899d2405082e068812d0416083406e83e100f22b2c07287330d7a0bec9018f8317490836096820b03ca02b2105c12d06be0efc056820b01ba03b6477817301da0964145420b92720344096835f077e09b41f0805100f22b2c39982fb03a609020eec245140e03420e0c0b72c4105a6133828a805f207400080d3104a05a4413402383ee008c224874d0eb200bc0a684291891069e11b80b900022094069809d000a113c214407f81ce02c43fd8f190a7e14dc035807f04b60be20cbc1a70db506564588df91b0105ee04f808b046e115c0bd813483134a6c04a417b9ae205720bcc2a113b5030e069834f030a030c171412b813e026405480d5031e049c3158709283e04aa0aec94901a9045645e8f0481ef0184000407d8d623d0c76b90e92065000603e8265013e0004055c93b027d021647b822c80fb0004042807c810f23dc03ec945045901d636c86db0b5614a40bd87ea80d31b648c1878e80cb0e5c1cd823b01ed000603e805f047a08b4420826900021fd487781b7114e1f0c2a380650c1609ba032c5e311d60a0481c400184d2022c03e805f047a08b409a80b910820994054809f1092211c000805d01ba01a43e48a6d00ca0d9c1068237047e0bec49e892301a2042c381841f08960cfc06a80990c56034c04a8127220e228c449814a80cb21043e4805d026a23bc03a8225074608fc03282fb0466248a03ac18f11de21043e187df14da1f2402e80dd073e04d449e817304025c7c7c1892300ea082c0e040758892034419f808b0216194c10b88471092034c11b848d0422107c0bb818905c60cb408789e51352095413b89ef1b8e05748f8838080d3017406e80a9026a035405c80690fbe1fe43df80990c56021c06f88ef00ea099c10a82251062199ca068bb9124501d647780990a2604d406a8173012a023c04687050cb235e403a40878a2604d406a9033011a023c382865914d635e47918a89026a034c49e88290c421e540a580d080d3017409a87c500d2037c10685370a6a021c11f4069927a04d44778069041237540e987d71a9603a4497972880d308fc0b98069010f01941198cf480bb1fec7b987a304c24d643e188bb0a0a352c17980df00720ef2000c23d045a099404f80a904d2022c03e805f026a035405c8841016a01743fd8f73045e1f143e18115042e144c49e80d10002021c11b844b02f202ac08b808d011e0de4382925e815721043fd8f7301161f0c49e80d1046e126c28987c5042e08bc1368847109202640ca863d1f0623bc49180ab1b561a2c315844b27f20de44648a151b8e293c51885750fe6139a0cac5411c3a59320bcc5091ed1021e3fd87c30f8a085c117813502f202640ca89231f0638742f7808700d63c7c688419581aa1124a04853f011a0de4382818f2662285a0bcc53b281205e202ec0b5047a08b4132809f04d2022c03e805f026a03544208197022e1fe4536808d011e)) (q (ReplayFast.packedGroup 6 0x82021cd791402449c32d83cf0196270c0d9402f8e0a196c3bf80d3012a063c94d80a100e900b600f8029027e006443788b1005a01746c0917329dd00b600f8029027e21bc45880e92299007e00c80ab011e04fc09a801900c2023405580d501a200a4089801f01ea04b408583d7009208dc03c8939031e00c4054809902de0154017401f827e02ac03080190052044c49c813501aa0234382805f01a202a401689ef14622a240968095031e1c6c94d926f003e026403c80310321007e06a80a90e0a188406885c701a602540c7929b24de44b43c7809900f218a4070803101ba089c13f801f04ee01141a78307130e117418d402d815204d406a870500be03440698d791b8e02140218e6b0376449c32c8079013200b428e812d073e00c406e8191067e11bc4c389af148a011404a818f04fe27b44fa8a71151e171c31080fb04a100a60148067803204fc49d808e80ab00cc05481350e0a017c04c816b02de06ec315847314d635e45348a4f15123d2c2ba87950a961fcc66188570b42177a014c22f027e0dcc096806300c200640468095015604d406a87050052036c06e80d101520cfc02a90bf01310156046818f01b603543fc90c10232019c0fd8079017e012c74c851324e100a6030812d015a08dc02f813f0032023405580d5031e025406880550172037c49c80dd06e6018c02f8135011a1c141af80d3015206441a480f9005201e41f78f43044a2d2405d865b14d635e48428a89020900a63828e990a3a1c140cf88111d8e030401491dd1515037e09a81e51272026445280a881b70d7c1f684d281b322c46c080b1106e05843d0929723cd015609f83f5015a0d7c09a801911623d0c02a8225123e21dc68682cb107e143c05980db1bb21442056c35f027e006423c84c9008e073a050c7170271025e4278ada81131f7c6f08190810b1c44adf407d80820c5202dc0d107ae050c085807900620372021c5252399008e03080b88033016c08b805b027e008c00c886f01d90066011806101a2028409f80010156016c49c80a9010a022c11b844b01aa0264315818f024e01f40b9801903de03643ef80dd1a36090c56081df130201e4857927b093202d41338f8d27e6010c82b407d812a022c11b844b013218ac09a808901ba429455f8ac1151e260494d927b0e0602d403e89228113017409640858046018406880a1000202ac02d813f127202a404582370896035404c862b031e049c04488ed02e6036406e87f1214a090c56081df130201e4857927b093202d432082671f1a02149f9813304610226093818f11023e0c6d1808b046e112c06a80990c5623bc04b80dd0fe242941218ac103be260403c927b01c6022405a4097825a037c3f08096814302ac02d8061027e24e40688023015a04740a881750142083a0a8c0d5015202643158001023a03748528ac113020cfc07a81350116248c115940909ca14fc1d184990f92006410493f3049904763fd8f0f0c7a4f92056c05b027e018400080ab01aa24e405480990c5603446d1891d123e02b40b9818f024e036406e87f1048607440ef80790b7a057c474812d0992099c9f9410188aa0602076c8b1106e36040ca91e70ff61e8457981612066037c77d4097812e34f2074cf0f213903663fd85e6815b16c429b8d3d0cfa038c04b407382ae5a9a02dc023027e044c03080d101d208dc22580ab01aa04d402d83bf025a0f541eb80dd022201e404a818f127200c4054816f0132049c01788b107ea04043d08a230a9602b453a868911da2c62017c62b00be00040178a89156e13843c9402f817200040698dc313be280455187b31d6245940398221005d016e09f89390156018406a8023027e044c06880e9046e047451890fb156e2a244f7844b00be02a4096814b00b62854507898313ba036445883f501da040406e90af206212641248ea50f4255ec2aa80ad11da0ef2080c8b104c2378408087a1100e2b548f3883e81db08dc10b822701ba044408040d9954e349c05480d10896017c00080b901b208a419e82a9139d036602f80d1015202e46ba80dd000204d40c780d522ca034c07684e301b1016e0688237089602a40a5818f01aa43ec02f80d3026a41cc1bc80dd0222085c114816500b622c408083f50f42378451180ad0fbe201c7ad850d024e15740fe85f7069d052e24e91ee80b7017c068844b06f208a483980dd06f6063c05480d521f6034c0b2814b02ce00c403c810903be016a0a5c0b90002063c05480d501a2034c0a8814a82cb02a4069862b07c60264737803100f1054646c88cf09ba224c12b8790829702e4000818f0152035406880d3200613942a2807907c600c44678099024e224c123411d804604fc089806101a203a411b844b00be02ac6e18dc713be2804551907306f2037410b8229044204b4088893901da040645883f50f4202b44768173033a085475282a102a103b609a809501aa063c8b280a900be03440698001017201cc0178167006206fc3b980790c5e004c2aa8fb7013901ce0398895013900be05c916501a600bc0ac95050f1a1b82017c0b90002034c01780cb03da224c08040e9827e03b40b980e91162049409640e981da02ac09f86a7026a018405c89390152017c068811d02e605d400c88ed0046044c0a585591e3e07fc01b812d04ce3e345c888e30206) (q (ReplayFast.packedGroup 6 0x1d3412e8a891d8202643fc8a85025a15543bb81c71b6d03ee030809f00ce022c08c808d008a04fc4588011026a035438480a901a6136c11b80e902fe115c6c4865d15ba2a2496a80c714d2047404c87f9252e04b40c7808f1bfe04440d280fa823b1c2431586a11d821c843ca86590eaa147c0f08515043e04da08cc13f1162047408c812c823b018406a80670152004408b8099027e04d404f8709011608dc0bf8a890311030e2d580c2823312cc44c8f3482270b54114935306fe0a6c3dc40f98e1e456c488407580ce01d2051d647030e022a033c0a30092018403340a381f204fc09a80330226018405c8001036e04b401a8111046e251404f845701aa063c384891915ba2b5c50989dd06f20dec8b280a2820b045c3208ed711de0b7486540fb813e1c2404580d3046e04bc0bf8d89242e46ac56e8a890446147c53480a081f3010c008408981a61ae435a807901324f240b8401180c2035404f813f026a1c24045805f0022009c1468add15ae284c4ee80b901aa027c09a870901a6063c09680530db600d411b8d5d02a6056411481a8804f00cc45880890259004603080d5013e04fc09a87090116017c00880d1028e39144fd8ad7045208844ee8027031e04b402986db006a0012013c0330135004603080d5013e04fc09a87090116017c008800101720a3490d8add15ae3d6c4ee8ecb0f660374110818f025a014c36d80270009004626d809f026a022c40e8033015221542cb8add15be3d6c7918ecb01ba03e40088099039a04b2008c8550b2e2b747ad87b315ae277456f8f230e124d1c3438ea70616004207cc70926be01bc6de40eb8ba2140c6a88526802318ac07585170021006600c812a81d300640bd403f803200fa041c0190105014e00c8052806b006401a407b803201ea007c019001d003600c800c81c700645bb40e18032609206fc019029d002600c8008819f00640a040cb803204c2064c0192981002e00c800a8007006400140a58032029204fc019013d026e00c809a8183006424740bf8032124a055c0191105029e3cb893480ef0064403811f099a097a02ac01900c2017c04f80550152215403b808d01aa1c644888add14d2361c04c808b027e04d47358079014e03448ba80ab01b9029e096801900c201dc06a808d00be027c02a80a910aa1c644888add14d2022c09f81351cd601e46c38099014e03740c8922e814f201c9e8407780ee04b4030808b00aa029c0c8816f04c2016c1b58253027d029e03b80a7015b252409f40a78032018402f809f00aa02a442a808b01a2016c68380af2aa101de00c806100be027c02a80a910aa0234045813f026a1c3c4888add14d2284c053819102de2524068807700f202ae018812c814f0064030805f013e01540548855011a04fc09a870f12222b747ad808b268e1ecc2388b6d1292051a042c019013e04d438791150132478c04a40778e1e033471387ad0cbd01d600c80a680ab018402a804900cf04fc453812080ab0064030809f011a010c06a87190116017c02480d1028e391456e8a691cca27ec238808f0cb101264a3813e808b11a439180cf1cc9010e4a2813e805b23ec05a4029826a04fa010c0d5011a023c85a4019827e24f400c401fa74e19f200cc067027e24e4096802d027e04d400c8061011a04b405580d50e0a02a406880d3003e00a408980010172008411b844b0092010c19e82a900aa28c4544804509da1884889814b03be0ebc063807900ea0f4410f89cb06f101d609a80b9000216ac056882c80ab0aa419e844b1af2277c55189cd224e109c10f849d019220b2024c5c700e6260c5434043827e00a4089806101a2008411b844b017204d400c808d025a02ac06a87050152034c00f804314622a24022814b031e0412022c0d10226042c1eb80490fc201e2021c13501aa1c140698d79140202148938045093a138c0c786d8804304fc09a806101720064046812d01560354382839f0152034400f87ab0052044c492841d00aa00845188a890b8e188403a8043067a13b427281df00ee0c5c03c82a30172000441380ad8fc22a9406e8a131ce101d607a80d08087010c1008019027e04d4014811300c2034404680a9025a02ac06a801f00422a2438287ab00aa13241b39113019a01e479a80750d4e14240e04075827e132409a8019011a0354382801f0052063c3f094031d82093a021c019027e04d4014811300c2034404680a9025a02ac06a841d003e008455b8a890b8e1c1431087ab00aa01d402180c701ea444a03ac0d5031e4902021c0b900021c14069804280431eac04681351af239ac03c80211b8e39c43f080dc804304d43828d790cb619640428aa3140201542648367083a02e400080d300420804056875503ae171c04986db151a2a4c03a814d03623c8c4c0862b214a588427380dd077e3c82056c135015a0a84156844709c6454202ac1350172000438280d30892117c22e8ddf1b5a053415080551512171c0568aa5155229a44e8802f0cb102b641388511059015609a8a0115461b6c3a696cd104d011622587051af2277c5008073084e0aa415882af05ae1d4425340438196010c02286290a32442c53485de808b0c6c19983af138a22540ad882521fe1b7a021c0b90002034c1e78185065a0cdc44a862911a900866bc865b0cb2449c50080432216) (ReplayFast.packedGroup 6 0x1840c780d500f20424762409d8342018404e85ab09c6054c0c6842b017a068a04ec6df084620b2038d7870015004e038801280d322c4019806700e9017603388ef02e601740348871013a4652056c01103e6099c056409d80e2027206cc13500ce01a44588ee501c6413406c84cd0029036e24c809080d3019c4588a291dc9011e033805b006a13241db80c1227a049400796531b9a011c0c980168007036c001406380d2000a002c00500c503c60788002808f011c00140ef94b6000a076c0ef000503ae0d5800281d343cc00140e783ca000a072c11b000503860e5800281b315f400140d79b2a000a069cacb0005033606b80028197437400140c9a0b2000a058c0b10005031e0b68002818708e400140c182aa000a056d6a1000502aeb4f80028013002400140a99c7a000a053d4290005028e3de8002813f3fe4001409daa4a000a049c31900050246103800281174c8c00140899692000a040cf19000501fe6c9800280e70fac001407181ce000a037c0e5000501b61af800280d70e5c001406786c2000a032c46d0005017611a800280b70fbc001405983c606b40cb405580060d7c0e282f30959007600e8002808b000c05880590089013600280031082018c4a2806c808b000c06d80b11e320e7407085f10a6e013403590dd00fe0bfc032403b8006465424087fb007603fa01ec0d9000500c611980028057000c09a87f9116206d47f192970faa35ac2ac85570079009e0408fbb18c5007e00186b901ca1cccaef867f019214242a1401d8122379c00180e5075653f200dc49f2699004e001888512a500467a18002800b0dcc001c01b00c20344001800501ea04fa002c0610036022c001810b01ba04b406883d700f20444033805b01320efc054809f028e034c11b802b026a513c3f0805500be05bc42a8d0700322b7456b86b91eb6284c4c181130f661ec442f82210a26145c19a813d09323e841dd916f1b5e029a001c12d00c2000c116813500ce02a404f801b028e034404580d3000a024c11b801102fe1f7c518814b012a004c04692f50e1e01143758ad70cba362403c898313ba031c3f0807301ba0cfc10d84ed00de1dfc0f189d3069e0f2c3b085a70db1004e0338117020a190413087a30fc2017400983c711620bf407087c1277e007a008c00500c2000c116813500ce02a404f801b028e034404580d3046e05fc5188ab70296004404692f50e1e011456e8ad70cba36245098983019a01cc03c87e101ba0cfc22984ed00de1dfc0f189d313aa0d3c09d831b0c02181442d90668023018404f801b028e08dc06880670152022c0bf8a3102962adc0028003045a04d406981170132004413280b901962b7456b8a1313063574039821700260374038833f1a36114c44984ed0c4e0ebc080831a8027045c3fd8261021a0f1a008c005022e018404f801b028e034403380a9011605fc518814b156e000c116881d116203b43d1884101ba0cfc78b8d1b029217f4260400580c2000c116813500ce02a404f801b01a2022c069805f10aa45d468380dd15ba2b7c5098aa7012a00140b78027006202e401a8079046e004c737809d111e0d5a002c061013e006c0a3808b00be034403380a91a0e2b74509837b01763d6c42a801100aa000c11687b10a26001426480a30069001600d806101a2019c054808b013e017c6838add1eb621543d88513000608b4008814714260dec05d83790452088410b91750222037402a8237000a22c43d080a3222a479c24c8179107d0016030809f0036051c06880670152022c02f8d0715c6260411b814b15ae260c001822d026a01cc0608add1eb621543d8851301762b7c5538a130022015405c80ab003a0cc40568893075e022433f935306020a8441680052b3502b600d806101a2019c054808b013e341c56f8aa71e4647d498d85d30b52030a00ec061013e006c0a380d100ce02a40458d0715c626040a58ad71306000c116813500e62b7c7918add142621540698e9709da236444981010ba60072051cea50f3207d2049c367099200d445880928007019c00d89250005024e00d806700eb3e8c007406f80ce006c04d402b8036019c001401b815a024c09680610116019c03780750036048c07480a28037063c06a809f026a1c240548099024e0064315884104ca46246c088b1046e00ac00d40e980ea01bc09687f901d200d435383671eee3822074c4db00c2022c03380a900de1eac03a8135021e157c08b808f011a024c09687e101ba02540c780d5013e1c24069823701d246248d58add15be2b5c314862314d2277434b8e9325e6449c36d86d90a060dd40ab800707ce147c12582a5139101be03080d500ce04b4054809f00be215409f81350e12165c56e8ad715c23d6c4ee8a8f012a0064029929b00de0dac72c406f813e019c054805f10aa0154329808b01ba06448f490ed00de03aa07dc55b2ca5028e05180dc812704fc4a4813f026a019c03080a90116034c04f84db01aa004438487ab01f6099405c8fbb15ba2b5c5708a69142627745478119011a023c9a19127023a063c029802f012616ac2338007043e27ea08ec709224e154c022862b1d821c8408e87950eaa07241bc411980ce018404f813f026a03ec1328011022e006207dc011027e04d4030809f01aa1c2403380a91162046404680fb03d2)))) (q (q (ReplayFast.packedGroup 6 0x29a43d580e501ba5cac8c680d112920354067808f005d003e0308029000204fc0048117011a1fe444787d50ab2155c065801711de008c78f8225016e003c00dceb5088d005e0308237025a00a409f8061002a002c006800300121fe444787d50ab24a5c44a8893022e0234387897b15c6260456f8f230abe37fc088826705e60694060801b068201e406380d114c64d0c2288d1b2186174c3164009827e001404480090259004e4a480d08013000409f80030016003400a80610052001411b801d02de004c00c8095002e017c4a480d10012595c2288f4d00f2037403d8adf15ae2b8c04882a905622a9c4c181b90932069a00ec001027e00ac002813f011200140018061002a003400580290342005c02f801d011a1c3c1468adf154e4c6c2d48add1eb64d2479195db05be351c182820515ae4d1c28e8a990ba62b8c04a8237004a10d200ec005027e022400680030016018409f8017046e007406896570042037200ec12d027e0184006800b0052039c25f807f00e6252400e8169015203540c781730a5e060cb414017800a000c00a8001027e002c030802900be005c046870f051a2b747ad8e510132009c015c0630259009e0018005027e018400a800d001600a40d08017011a017c387828d15ba3d6c728809915c62254449884d268e4d2428e8095025a00d4073823701ba025c10e833501f200963428765018a0eba011c13f0052003400580d70972053449a874d01f1005e000813f00460004002813f0006002c0068029002a018400b80d100be009404c8095025a006401a8009046e01e47a6845100e22b7c56b8ae30a422a9c4c189dd0372009c84282a901ba036c2134027800606840058029001a00544498895075e114418d871502a6076404e8428804b001409f801500c2000c005800d002e0344449805f0abe04b401a80e7046e03747a6845100e20cfc56e8adf15c63d6c791898100de346c03c85d321860f849138eaa802f00540018895002e2b745708f5b151e0094002813f00c2005400580290006068402f9349042e04b403680351cb22524069823701ba03540c7810900f2204404b870903a90096000813f004706440b7802181ce04b200bc0610006002c014813f00be165c0ae4015800a008a006c0f7000b002c03080030342207401280dd002a001409f8925026a22c402e808d0e1e003401e8841232a24440bb8add15be2b5c57189f11e4627744c0801701a201a40ee833f0932132c78f84cd09d64d842fb940f01321fc48528ea712d6189c02b831b1566275444e807d00b1003609f800509920034034401780c20844006c00500ca00540568f3500e6022c25994191b623ecc05b801702062eb2002c12d0002009c0198015027e00ac458813500da0044002822503321e848ab87d5001a0e9c051400580020184005813f000a04d400a802b003222c4a32806d046e00cc0688451004a03740758ee500f2041c7c68499251e0082013c015027e00ac4588d81106e009c8f3806d0fba3bec6b594ef01d100ce0308001000a005409f802b026a00c64a48018800b005409f8841000a00f2013c015007a04fa00dc7d51bfe15642ab803901c100560008025027e006c0188f1f002a1e84b19855900a10056005800300c2000402f813f004e2524068802501ba00c424c801b099207741598449099a132c458813502c209ac41b80c901c60052018c001027e009c4a4801b00ce22c403a402780020184001800b00be215409f813500360364046870f12222b5c4ee80610002035409a80950136287c0a680d68037000409f88b1004a006c02887d71bf24fea00dc001001601840018237027e249402f8855004a064406e881d004e25240688f4d08a2595c56f8ae31e46260468d8ef30c3e17f405a803100f20f8400d814b098100c60018061000222c4a32806d004a03744a480d1067e1b0c02d942f001a1db401b84990ab218742df84e90f42375c0e883b3019a0512013c00300c2002c09f813500be03542cb8ad713ba04b403080011162037c1fa80531262026c2d0807f11c6330a012c001027e22c401387fb0162020408a8fe3004a3cc401d800d0a0a293403b80f10a81009e030805f004e02340308003027e22c4042812c804f01840188210804301840018ed901a1007e030800b01a2114443c8e4c8013000409a8047003e1ce4004401380c2002c001805f011a02bc7f0400382c60006021800b00c2012406880130006023406a803f0e3200044888add15c229a453a8a8f006604d445385470a9602540c7808f017a0084344878f017603cc09681d1004e03f4a224013825a002c0308003011a00a43878013009a026405780950d1e3902026c013009200a40058061012a0344001808d0e1e24445708a8f010e009e05e813f00b60152009c005027d000e02180610092034401387f5002600cc09a88a7009a151c09680610016152c06a8709022e000c0278095031e049ca0f8a7315121a2405c878f01e6016c945403380920292013c06104220184005813f026a009c4a380d1006600d411b826315c22a3c4a280b980c2002c06a87090179009e09f8033004e022601a812c804f010c0058061027e00cc00080b9026a01240138add1eb603d4096806f80c2002c037805f00da034c02d8089042e074c3ef934881eb04fc0f3812c817b) (ReplayFast.packedGroup 4 0x23bc112800f270615642ab8f1f016e006cb10400f80c2002c0148117011a1c3c04080ef0a26031c32c400780c20254016800b002a00a40018061001a04fc11b800f01a200740048117011a1c3c4bd8adf1e461fe4072801101ba089419f88d50c3e001c00b88bb117a0bcc01b80c100f2012c1f081bd003e02cc05b81d10d59001e0058005000204fc030800303420054014800d046e003c068833f08a202540048117011a1c3c4bd8ae1151e2b5c4ee8add14d22b8c2af87ab01aa033c047818f0106287c050802f05ae16ac0ac8021000d003e0028001027e01840d08015000600a4005800d001e02540048117011a1c3c4bd8ae1151e2b5c4ee8add14d22b8c2af87ab01da252406e80d5019e023c0c78053225a287c050802f05ae16ac4668159000e1164010c21905d5007600a80030052002c030800f012a002408b808d0e1e25ec5708a8f0ff2223c461912d01aa04b400bc13f28ca37fa007c00b002a00a4006800300c204fc0028009022e0234387897b15be3c8c007801700ce23bc112801d01a225ac06e8115010204a4b108531016d007609f8061005200340058009022e023406b8949029a063c07c401780c208dc096800d0016001409f80010052018400a8003001e002408b808d0e1e25ec5708a8f15ae277456f8f2315ba)) (q (ReplayFast.packedGroup 3 0x224c44a8011011a1c3c347897b26862b7456f8ae30a2629a44f88f2301024bcc06e80bb025a0e7c4a480d1067e42942b5801700f206e41f0835a802f0034014800300c204fc00080090102037400380191292034419f806d009e016c04f942f012601ac0538217017e09e406180ab049200dc0c580fb0fb9004603082370022003c0684011802a0004002800d0006002c0308029000e002402280dd112a224c00c809501324d9419f8add15c627c44c08ef3016a03ac03c81b907c201041ad400f801a00a409f800100c200c4003c0150016000c0308029000a04fc00487f9022e0234387897b15ba29a40038067006a) (q (ReplayFast.packedGroup 2 0x40308095000e02640048011002625ec56e8adf14d23c8c00780d112d603740228081011a144c3478658802700a4002800b000201840088007046e0024387808d008a03740068001005204fc030800b0006001c00c96570025004600a800b027e0004001800d00c200a411b8095000e006404c8009111e) (ReplayFast.packedGroup 1 0x1409f800101120032000c005000200a400a800300160184003809900121fc406e804501020234289870f26861a3c04a400d802a002c0068003000a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477813 : (runProg 6 (evenMask 217) (s2477813,get4 s2477813 0) p2477813).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z951 := (m.sepC 19 (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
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
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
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
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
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
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h58 h59 h107 h113 h115 h122 h125 h128
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2477813 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R u115 Z2680 115),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z792,Z3528,Z792,Z792⟩,⟨Z1413,Z4041,Z1413,Z1413⟩,(R u7 Z1974 7)⟩,⟨⟨(R u71 Z309 71),Z2797,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z978,Z3739,Z978,Z978⟩,⟨Z1519,Z4111,Z1519,Z1519⟩,(R u59 Z2180 59)⟩,⟨⟨Z503,(R (R Z3078 u58 58) u64 64),Z503,Z503⟩,⟨Z1105,Z3905,Z1105,Z1105⟩,(R u1 Z1644 1),(R Z2328 u125 125)⟩,⟨⟨(R u6 Z644 6),Z3339,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1295 u58 58),Z3974,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1832,Z2436⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2704,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z854,Z3591,Z854,Z854⟩,⟨Z1431,Z4059,Z1431,Z1431⟩,Z2016⟩,⟨⟨(R u1 Z370 1),Z2834,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1004,Z3801,Z1004,Z1004⟩,⟨Z1538,(R Z4129 u107 107),Z1538,Z1538⟩,Z2234⟩,⟨⟨Z552,(R u128 Z3200 128),Z552,Z552⟩,⟨(R u71 Z1146 71),Z3921,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1705,Z2346⟩,⟨⟨(R u70 Z679 70),Z3390,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R Z1343 u25 25),Z3990,(R Z1343 u25 25),(R Z1343 u25 25)⟩,Z1852,(R u128 Z2477 128)⟩⟩,⟨⟨⟨Z161,Z2753,Z161,Z161⟩,⟨Z894,Z3641,Z894,Z894⟩,⟨(R Z1477 u125 125),Z4076,(R Z1477 u125 125),(R Z1477 u125 125)⟩,Z2061⟩,⟨⟨Z425,Z2859,Z425,Z425⟩,⟨Z1039,Z3832,Z1039,Z1039⟩,⟨Z1569,Z4148,Z1569,Z1569⟩,Z2266⟩,⟨⟨Z574,(R u128 Z3296 128),Z574,Z574⟩,⟨Z1184,Z3940,Z1184,Z1184⟩,Z1741,Z2374⟩,⟨⟨(R u71 Z721 71),Z3443,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1376,Z4008,Z1376,Z1376⟩,Z1892,Z2586⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2771,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u115 Z933 115),Z3690,(R u115 Z933 115),(R u115 Z933 115)⟩,⟨Z1494,Z4093,Z1494,Z1494⟩,(R Z2143 u58 58)⟩,⟨⟨Z459,(R u128 Z2893 128),Z459,Z459⟩,⟨(R u6 Z1071 6),Z3878,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1604,(R (R Z2302 u41 41) u61 61)⟩,⟨⟨Z610,(R u128 Z3313 128),Z610,Z610⟩,⟨(R u121 Z1249 121),Z3956,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1800,Z2393⟩,⟨⟨Z760,Z3488,Z760,Z760⟩,⟨Z1392,Z4024,Z1392,Z1392⟩,(R u70 Z1935 70),Z2658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2684,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z821 65),Z3540,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1417,Z4046,Z1417,Z1417⟩,(R u71 Z1988 71)⟩,⟨⟨(R u71 Z313 71),Z2803,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z983,Z3759,Z983,Z983⟩,⟨Z1525,Z4115,Z1525,Z1525⟩,(R Z2192 u41 41)⟩,⟨⟨(R Z524 u107 107),Z3098,(R Z524 u107 107),(R Z524 u107 107)⟩,⟨(R u7 Z1118 7),Z3909,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u65 Z1675 65),Z2332⟩,⟨⟨(R u6 Z651 6),Z3353,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1301,Z3978,Z1301,Z1301⟩,Z1836,Z2450⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z2723 u49 49),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z863,Z3609,Z863,Z863⟩,⟨(R (R Z1451 u25 25) u61 61),Z4063,(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,Z2025⟩,⟨⟨(R u65 Z399 65),(R u115 Z2838 115),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1013,Z3808,Z1013,Z1013⟩,⟨Z1544,Z4133,Z1544,Z1544⟩,Z2238⟩,⟨⟨Z556,Z3231,Z556,Z556⟩,⟨(R u71 Z1153 71),Z3925,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1716,Z2357⟩,⟨⟨(R u7 Z691 7),Z3415,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1354,Z3994,Z1354,Z1354⟩,Z1866,Z2483⟩⟩,⟨⟨⟨Z187,Z2757,Z187,Z187⟩,⟨Z898,Z3652,Z898,Z898⟩,⟨Z1481,(R Z4080 u107 107),Z1481,Z1481⟩,(R u121 Z2098 121)⟩,⟨⟨Z433,Z2872,Z433,Z433⟩,⟨Z1048,Z3860,Z1048,Z1048⟩,⟨Z1573,Z4152,Z1573,Z1573⟩,(R Z2270 u107 107)⟩,⟨⟨Z578,(R u128 Z3300 128),Z578,Z578⟩,⟨Z1193,Z3944,Z1193,Z1193⟩,Z1745,Z2379⟩,⟨⟨(R u71 Z729 71),Z3456,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1380,Z4012,Z1380,Z1380⟩,(R Z1902 u69 69),(R (R Z2592 u113 113) u122 122)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2781,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u115 Z942 115),Z3710,(R u115 Z942 115),(R u115 Z942 115)⟩,⟨Z1500,Z4098,Z1500,Z1500⟩,Z2150⟩,⟨⟨Z468,(R u128 Z2903 128),Z468,Z468⟩,⟨(R u6 Z1077 6),Z3882,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1611 u64 64),Z2307⟩,⟨⟨Z618,Z3317,Z618,Z618⟩,⟨(R u121 Z1257 121),(R Z3960 u107 107),(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1811,Z2411⟩,⟨⟨Z769,Z3501,Z769,Z769⟩,⟨Z1400,Z4029,Z1400,Z1400⟩,(R u70 Z1944 70),Z2662⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2689,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z832 65),Z3564,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1421,Z4050,Z1421,Z1421⟩,(R u71 Z1997 71)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z2808,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z990,Z3763,Z990,Z990⟩,⟨Z1530,Z4120,Z1530,Z1530⟩,Z2226⟩,⟨⟨Z528,(R (R (R Z3179 u58 58) u61 61) u64 64),Z528,Z528⟩,⟨(R u7 Z1126 7),Z3913,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1687 u113 113),Z2336⟩,⟨⟨(R u70 Z664 70),Z3376,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1309,Z3982,Z1309,Z1309⟩,Z1840,(R Z2459 u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2730,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z876,Z3615,Z876,Z876⟩,⟨Z1459,(R Z4067 u107 107),Z1459,Z1459⟩,Z2038⟩,⟨⟨(R u65 Z408 65),(R u115 Z2843 115),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1022,Z3823,Z1022,Z1022⟩,⟨Z1560,Z4138,Z1560,Z1560⟩,Z2242⟩,⟨⟨Z562,(R u128 Z3247 128),Z562,Z562⟩,⟨Z1163,Z3931,Z1163,Z1163⟩,Z1722,Z2361⟩,⟨⟨(R u7 Z700 7),Z3427,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1362,Z3998,Z1362,Z1362⟩,Z1879,(R (R Z2562 u49 49) u58 58)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2761,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z921 u51 51),Z3658,(R Z921 u51 51),(R Z921 u51 51)⟩,⟨Z1485,Z4085,Z1485,Z1485⟩,(R Z2112 u107 107)⟩,⟨⟨Z442,(R Z2881 u64 64),Z442,Z442⟩,⟨(R Z1055 u69 69),Z3864,(R Z1055 u69 69),(R Z1055 u69 69)⟩,⟨Z1579,Z4161,Z1579,Z1579⟩,Z2276⟩,⟨⟨Z586,(R u128 Z3304 128),Z586,Z586⟩,⟨Z1202,Z3948,Z1202,Z1202⟩,(R Z1769 u51 51),Z2384⟩,⟨⟨Z739,Z3467,Z739,Z739⟩,⟨Z1384,Z4016,Z1384,Z1384⟩,(R u6 Z1912 6),(R u115 Z2630 115)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z2785,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z962,Z3716,Z962,Z962⟩,⟨Z1510,Z4102,Z1510,Z1510⟩,Z2158⟩,⟨⟨Z473,(R u59 (R u57 Z3000 57) 59),Z473,Z473⟩,⟨(R u70 Z1091 70),Z3886,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u128 Z1620 128),Z2315⟩,⟨⟨(R Z627 u69 69),Z3321,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1263,Z3964,Z1263,Z1263⟩,Z1823,Z2422⟩,⟨⟨Z777,Z3510,Z777,Z777⟩,⟨Z1405,Z4033,Z1405,Z1405⟩,(R u70 Z1950 70),Z2666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2693,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z846,Z3570,Z846,Z846⟩,⟨Z1426,Z4054,Z1426,Z1426⟩,(R u71 Z2003 71)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z2820,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1000,Z3778,Z1000,Z1000⟩,⟨Z1534,(R Z4124 u107 107),Z1534,Z1534⟩,Z2230⟩,⟨⟨Z545,(R (R Z3183 u58 58) u61 61),Z545,Z545⟩,⟨Z1132,Z3917,Z1132,Z1132⟩,Z1698,Z2341⟩,⟨⟨(R u70 Z673 70),Z3384,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1319 u122 122),Z3986,(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z1848,(R u128 Z2467 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z2749 u113 113),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z884,Z3619,Z884,Z884⟩,⟨Z1466,Z4072,Z1466,Z1466⟩,Z2048⟩,⟨⟨Z417,Z2847,Z417,Z417⟩,⟨Z1032,Z3828,Z1032,Z1032⟩,⟨Z1564,Z4143,Z1564,Z1564⟩,Z2262⟩,⟨⟨Z566,(R u128 Z3292 128),Z566,Z566⟩,⟨Z1174,Z3935,Z1174,Z1174⟩,Z1730,Z2366⟩,⟨⟨Z709,Z3436,Z709,Z709⟩,⟨(R Z1372 u123 123),Z4002,(R Z1372 u123 123),(R Z1372 u123 123)⟩,Z1884,(R Z2567 u58 58)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2766,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z926,Z3670,Z926,Z926⟩,⟨Z1490,Z4089,Z1490,Z1490⟩,(R (R Z2138 u41 41) u58 58)⟩,⟨⟨Z451,(R Z2885 u64 64),Z451,Z451⟩,⟨(R u6 Z1063 6),Z3874,(R u6 Z1063 6),(R u6 Z1063 6)⟩,⟨Z1586,Z4165,Z1586,Z1586⟩,(R (R Z2297 u41 41) u61 61)⟩,⟨⟨Z599,(R u128 Z3308 128),Z599,Z599⟩,⟨Z1213,Z3952,Z1213,Z1213⟩,(R u115 Z1778 115),Z2388⟩,⟨⟨Z751,Z3472,Z751,Z751⟩,⟨Z1388,Z4020,Z1388,Z1388⟩,(R u6 Z1923 6),(R (R u115 (R Z2644 u113 113) 115) u123 123)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z2790,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z974,Z3724,Z974,Z974⟩,⟨Z1514,Z4106,Z1514,Z1514⟩,(R Z2166 u122 122)⟩,⟨⟨Z487,(R u59 (R u57 Z3012 57) 59),Z487,Z487⟩,⟨(R u70 Z1099 70),Z3901,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u128 Z1628 128),Z2324⟩,⟨⟨(R u6 Z635 6),Z3331,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R (R Z1291 u25 25) u58 58),Z3970,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,Z1827,(R Z2431 u107 107)⟩,⟨⟨Z787,Z3517,Z787,Z787⟩,⟨Z1409,Z4037,Z1409,Z1409⟩,(R u7 Z1962 7),(R u115 Z2676 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u115 Z2681 115),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z795 1),Z3530,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1414,Z4043,Z1414,Z1414⟩,(R u7 Z1976 7)⟩,⟨⟨(R u71 Z310 71),Z2800,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z979,Z3746,Z979,Z979⟩,⟨Z1520,Z4112,Z1520,Z1520⟩,Z2188⟩,⟨⟨Z506,(R u128 Z3095 128),Z506,Z506⟩,⟨Z1110,Z3906,Z1110,Z1110⟩,(R u1 Z1647 1),Z2329⟩,⟨⟨(R u6 Z647 6),Z3341,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1296,Z3975,Z1296,Z1296⟩,Z1833,Z2437⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2710,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z856,Z3593,Z856,Z856⟩,⟨Z1442,Z4060,Z1442,Z1442⟩,Z2019⟩,⟨⟨(R u1 Z373 1),Z2835,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1008,Z3803,Z1008,Z1008⟩,⟨Z1539,(R Z4130 u107 107),Z1539,Z1539⟩,Z2235⟩,⟨⟨Z553,(R (R Z3209 u122 122) u125 125),Z553,Z553⟩,⟨(R u71 Z1148 71),Z3922,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1707,Z2348⟩,⟨⟨Z682,Z3405,Z682,Z682⟩,⟨Z1349,Z3991,Z1349,Z1349⟩,Z1854,(R u128 Z2478 128)⟩⟩,⟨⟨⟨Z162,Z2754,Z162,Z162⟩,⟨Z895,Z3642,Z895,Z895⟩,⟨(R Z1478 u125 125),Z4077,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2062⟩,⟨⟨Z427,Z2865,Z427,Z427⟩,⟨Z1041,Z3854,Z1041,Z1041⟩,⟨Z1570,Z4149,Z1570,Z1570⟩,Z2267⟩,⟨⟨Z575,(R u128 Z3297 128),Z575,Z575⟩,⟨Z1186,Z3941,Z1186,Z1186⟩,Z1742,Z2376⟩,⟨⟨(R u71 Z723 71),Z3445,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1377,Z4009,Z1377,Z1377⟩,Z1895,(R (R Z2588 u113 113) u122 122)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2776,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z935,Z3696,Z935,Z935⟩,⟨Z1496,Z4094,Z1496,Z1496⟩,Z2145⟩,⟨⟨Z460,(R u128 Z2894 128),Z460,Z460⟩,⟨(R u6 Z1073 6),Z3879,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1608,Z2303⟩,⟨⟨Z612,(R u128 Z3314 128),Z612,Z612⟩,⟨(R u121 Z1251 121),Z3957,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1801,Z2394⟩,⟨⟨Z761,Z3495,Z761,Z761⟩,⟨Z1393,Z4025,Z1393,Z1393⟩,(R u70 Z1938 70),Z2659⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2685,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z824 65),Z3545,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1418,Z4047,Z1418,Z1418⟩,(R u71 Z1991 71)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z2804,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z984,Z3760,Z984,Z984⟩,⟨Z1526,Z4116,Z1526,Z1526⟩,Z2223⟩,⟨⟨(R Z525 u107 107),(R (R Z3102 u122 122) u123 123),(R Z525 u107 107),(R Z525 u107 107)⟩,⟨(R u7 Z1120 7),Z3910,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u65 Z1679 65),Z2333⟩,⟨⟨(R u6 Z653 6),Z3372,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1303,Z3979,Z1303,Z1303⟩,Z1837,(R Z2456 u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z2724 u61 61),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z868,Z3611,Z868,Z868⟩,⟨(R (R Z1453 u25 25) u61 61),Z4064,(R (R Z1453 u25 25) u61 61),(R (R Z1453 u25 25) u61 61)⟩,Z2028⟩,⟨⟨(R u65 Z402 65),(R u115 Z2839 115),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1015,Z3816,Z1015,Z1015⟩,⟨Z1545,Z4135,Z1545,Z1545⟩,Z2239⟩,⟨⟨Z557,(R (R Z3235 u61 61) u64 64),Z557,Z557⟩,⟨(R u71 Z1155 71),Z3926,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1718,Z2358⟩,⟨⟨(R u7 Z694 7),Z3417,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1356,(R Z3995 u107 107),Z1356,Z1356⟩,Z1869,Z2541⟩⟩,⟨⟨⟨Z188,Z2758,Z188,Z188⟩,⟨Z899,Z3653,Z899,Z899⟩,⟨Z1482,Z4081,Z1482,Z1482⟩,(R u121 Z2100 121)⟩,⟨⟨Z434,Z2875,Z434,Z434⟩,⟨(R Z1051 u69 69),Z3861,(R Z1051 u69 69),(R Z1051 u69 69)⟩,⟨Z1575,Z4158,Z1575,Z1575⟩,(R Z2271 u107 107)⟩,⟨⟨Z579,(R u128 Z3301 128),Z579,Z579⟩,⟨Z1194,Z3945,Z1194,Z1194⟩,Z1746,Z2381⟩,⟨⟨(R u71 Z730 71),Z3458,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1381,Z4013,Z1381,Z1381⟩,(R Z1904 u69 69),(R Z2593 u122 122)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2782,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z945,Z3712,Z945,Z945⟩,⟨Z1506,Z4099,Z1506,Z1506⟩,Z2152⟩,⟨⟨Z469,Z2908,Z469,Z469⟩,⟨Z1079,Z3883,Z1079,Z1079⟩,(R Z1612 u64 64),Z2309⟩,⟨⟨Z619,Z3318,Z619,Z619⟩,⟨(R u121 Z1258 121),Z3961,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1812,Z2412⟩,⟨⟨Z771,Z3505,Z771,Z771⟩,⟨Z1402,Z4030,Z1402,Z1402⟩,(R u70 Z1946 70),Z2663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2690,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z835 65),Z3566,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1422,Z4051,Z1422,Z1422⟩,(R u71 Z1999 71)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z2809,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z991,Z3764,Z991,Z991⟩,⟨Z1531,Z4121,Z1531,Z1531⟩,Z2227⟩,⟨⟨Z533,(R (R (R Z3180 u58 58) u61 61) u64 64),Z533,Z533⟩,⟨(R u7 Z1127 7),Z3914,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1693,Z2337⟩,⟨⟨(R u70 Z667 70),Z3378,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1312,Z3983,Z1312,Z1312⟩,Z1841,(R Z2460 u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2736,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z878,Z3616,Z878,Z878⟩,⟨Z1460,Z4068,Z1460,Z1460⟩,Z2039⟩,⟨⟨(R u65 Z409 65),(R u115 Z2844 115),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R Z1025 u5 5),Z3825,(R Z1025 u5 5),(R Z1025 u5 5)⟩,⟨Z1561,Z4139,Z1561,Z1561⟩,Z2243⟩,⟨⟨Z563,Z3257,Z563,Z563⟩,⟨Z1168,Z3932,Z1168,Z1168⟩,Z1724,Z2362⟩,⟨⟨(R u7 Z701 7),Z3432,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1365,Z3999,Z1365,Z1365⟩,Z1880,(R (R Z2563 u49 49) u58 58)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2762,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z923 u51 51),Z3660,(R Z923 u51 51),(R Z923 u51 51)⟩,⟨Z1486,Z4086,Z1486,Z1486⟩,Z2117⟩,⟨⟨Z443,Z2882,Z443,Z443⟩,⟨(R Z1056 u69 69),Z3866,(R Z1056 u69 69),(R Z1056 u69 69)⟩,⟨Z1581,Z4162,Z1581,Z1581⟩,Z2278⟩,⟨⟨Z590,(R u128 Z3305 128),Z590,Z590⟩,⟨Z1207,Z3949,Z1207,Z1207⟩,(R Z1772 u51 51),Z2385⟩,⟨⟨Z745,Z3469,Z745,Z745⟩,⟨Z1385,Z4017,Z1385,Z1385⟩,(R u6 Z1918 6),(R u115 Z2639 115)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2786,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z963,Z3718,Z963,Z963⟩,⟨Z1511,(R Z4103 u107 107),Z1511,Z1511⟩,Z2161⟩,⟨⟨Z474,(R u59 (R u57 Z3002 57) 59),Z474,Z474⟩,⟨(R u70 Z1093 70),Z3896,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u128 Z1622 128),Z2317⟩,⟨⟨(R Z628 u69 69),Z3323,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1269,Z3965,Z1269,Z1269⟩,Z1824,Z2424⟩,⟨⟨Z778,Z3512,Z778,Z778⟩,⟨Z1406,Z4034,Z1406,Z1406⟩,(R u70 Z1951 70),Z2667⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2699,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z847,Z3574,Z847,Z847⟩,⟨Z1427,Z4055,Z1427,Z1427⟩,(R u71 Z2004 71)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z2821,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1001,Z3780,Z1001,Z1001⟩,⟨Z1535,(R Z4125 u107 107),Z1535,Z1535⟩,Z2231⟩,⟨⟨Z549,(R (R Z3184 u58 58) u64 64),Z549,Z549⟩,⟨(R u71 Z1139 71),Z3918,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1699,Z2342⟩,⟨⟨(R u70 Z674 70),Z3385,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R Z1320 u122 122),Z3987,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z1849,(R u128 Z2471 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z2750 u125 125),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z886,Z3620,Z886,Z886⟩,⟨Z1468,Z4073,Z1468,Z1468⟩,Z2049⟩,⟨⟨Z421,(R u115 Z2849 115),Z421,Z421⟩,⟨Z1034,Z3829,Z1034,Z1034⟩,⟨Z1565,Z4144,Z1565,Z1565⟩,Z2263⟩,⟨⟨Z567,(R u128 Z3293 128),Z567,Z567⟩,⟨Z1176,Z3936,Z1176,Z1176⟩,Z1731,Z2367⟩,⟨⟨(R u71 Z714 71),Z3437,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R Z1373 u123 123),Z4005,(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z1886,Z2579⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2767,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u115 Z928 115),Z3674,(R u115 Z928 115),(R u115 Z928 115)⟩,⟨Z1491,Z4090,Z1491,Z1491⟩,(R (R Z2140 u41 41) u58 58)⟩,⟨⟨Z453,(R u128 Z2887 128),Z453,Z453⟩,⟨(R u6 Z1065 6),Z3875,(R u6 Z1065 6),(R u6 Z1065 6)⟩,⟨Z1587,Z4166,Z1587,Z1587⟩,(R (R Z2299 u41 41) u61 61)⟩,⟨⟨(R Z601 u5 5),(R u128 Z3309 128),(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1214,Z3953,Z1214,Z1214⟩,(R u115 Z1784 115),Z2389⟩,⟨⟨Z752,Z3481,Z752,Z752⟩,⟨Z1389,Z4021,Z1389,Z1389⟩,(R u6 Z1924 6),(R (R u115 Z2645 115) u123 123)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z2791,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z975,Z3733,Z975,Z975⟩,⟨Z1516,Z4108,Z1516,Z1516⟩,(R Z2167 u122 122)⟩,⟨⟨Z495,(R u59 (R u57 Z3015 57) 59),Z495,Z495⟩,⟨(R u70 Z1100 70),Z3902,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u128 Z1629 128),(R Z2325 u125 125)⟩,⟨⟨(R u6 Z638 6),Z3333,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R (R Z1292 u25 25) u58 58),Z3971,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,Z1828,(R Z2433 u107 107)⟩,⟨⟨Z789,Z3519,Z789,Z789⟩,⟨Z1410,(R Z4038 u107 107),Z1410,Z1410⟩,(R u7 Z1967 7),(R u115 Z2677 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R u115 Z2682 115),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z798 1),Z3531,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1415,Z4044,Z1415,Z1415⟩,(R u7 Z1978 7)⟩,⟨⟨(R u71 Z311 71),Z2801,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z981,Z3756,Z981,Z981⟩,⟨Z1522,(R Z4113 u107 107),Z1522,Z1522⟩,(R u59 Z2189 59)⟩,⟨⟨Z512,(R u128 Z3096 128),Z512,Z512⟩,⟨(R u7 Z1113 7),Z3907,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u65 Z1670 65),Z2330⟩,⟨⟨(R u6 Z648 6),Z3351,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1297,Z3976,Z1297,Z1297⟩,Z1834,Z2442⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z2721 u49 49) u61 61),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z858,Z3596,Z858,Z858⟩,⟨(R Z1449 u25 25),Z4061,(R Z1449 u25 25),(R Z1449 u25 25)⟩,Z2022⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z2836,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨Z1009,Z3805,Z1009,Z1009⟩,⟨Z1540,(R Z4131 u107 107),Z1540,Z1540⟩,Z2236⟩,⟨⟨Z554,Z3211,Z554,Z554⟩,⟨(R u71 Z1150 71),Z3923,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1710,Z2351⟩,⟨⟨Z686,Z3410,Z686,Z686⟩,⟨Z1350,Z3992,Z1350,Z1350⟩,Z1860,(R u128 Z2480 128)⟩⟩,⟨⟨⟨Z163,Z2755,Z163,Z163⟩,⟨Z896,Z3644,Z896,Z896⟩,⟨(R Z1479 u125 125),Z4078,(R Z1479 u125 125),(R Z1479 u125 125)⟩,Z2063⟩,⟨⟨Z428,Z2869,Z428,Z428⟩,⟨Z1043,Z3858,Z1043,Z1043⟩,⟨Z1571,Z4150,Z1571,Z1571⟩,Z2268⟩,⟨⟨Z576,(R u128 Z3298 128),Z576,Z576⟩,⟨Z1190,Z3942,Z1190,Z1190⟩,Z1743,Z2377⟩,⟨⟨(R u71 Z726 71),Z3446,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1378,Z4010,Z1378,Z1378⟩,(R Z1900 u69 69),(R (R Z2589 u113 113) u122 122)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2778,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u115 Z937 115),Z3707,(R u115 Z937 115),(R u115 Z937 115)⟩,⟨Z1497,Z4095,Z1497,Z1497⟩,Z2147⟩,⟨⟨Z463,(R u128 Z2896 128),Z463,Z463⟩,⟨(R u6 Z1074 6),Z3880,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1609 u64 64),Z2304⟩,⟨⟨Z613,(R u128 Z3315 128),Z613,Z613⟩,⟨(R u121 Z1252 121),Z3958,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1802,Z2395⟩,⟨⟨Z766,Z3498,Z766,Z766⟩,⟨Z1394,Z4027,Z1394,Z1394⟩,(R u70 Z1940 70),Z2660⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2687,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z826 65),Z3546,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1419,Z4048,Z1419,Z1419⟩,(R u71 Z1993 71)⟩,⟨⟨Z315,Z2805,Z315,Z315⟩,⟨Z985,Z3761,Z985,Z985⟩,⟨Z1528,Z4118,Z1528,Z1528⟩,Z2224⟩,⟨⟨(R Z526 u107 107),Z3158,(R Z526 u107 107),(R Z526 u107 107)⟩,⟨(R u7 Z1122 7),Z3911,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u65 Z1681 65),Z2334⟩,⟨⟨Z656,Z3373,Z656,Z656⟩,⟨Z1306,Z3980,Z1306,Z1306⟩,Z1838,Z2457⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z2725 u49 49) u61 61),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z873,Z3613,Z873,Z873⟩,⟨Z1455,Z4065,Z1455,Z1455⟩,Z2033⟩,⟨⟨(R u65 Z403 65),Z2840,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1017,Z3817,Z1017,Z1017⟩,⟨Z1547,Z4136,Z1547,Z1547⟩,Z2240⟩,⟨⟨Z558,(R u128 Z3245 128),Z558,Z558⟩,⟨(R u71 Z1156 71),Z3929,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1720,Z2359⟩,⟨⟨(R u7 Z695 7),Z3422,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1359,(R Z3996 u107 107),Z1359,Z1359⟩,(R Z1874 u5 5),Z2557⟩⟩,⟨⟨⟨Z189,Z2759,Z189,Z189⟩,⟨Z900,Z3654,Z900,Z900⟩,⟨Z1483,Z4082,Z1483,Z1483⟩,(R u121 Z2107 121)⟩,⟨⟨Z437,Z2878,Z437,Z437⟩,⟨(R Z1053 u69 69),Z3862,(R Z1053 u69 69),(R Z1053 u69 69)⟩,⟨Z1576,Z4159,Z1576,Z1576⟩,(R Z2272 u107 107)⟩,⟨⟨Z580,(R u128 Z3302 128),Z580,Z580⟩,⟨Z1196,Z3946,Z1196,Z1196⟩,Z1748,Z2382⟩,⟨⟨(R u71 Z732 71),Z3460,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1382,Z4014,Z1382,Z1382⟩,Z1905,(R u115 Z2626 115)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2783,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z951,Z3713,Z951,Z951⟩,⟨Z1508,Z4100,Z1508,Z1508⟩,Z2154⟩,⟨⟨Z471,(R u121 Z2944 121),Z471,Z471⟩,⟨(R u70 Z1086 70),Z3884,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1613 u64 64),Z2311⟩,⟨⟨Z622,Z3319,Z622,Z622⟩,⟨(R u121 Z1260 121),Z3962,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1820,Z2416⟩,⟨⟨Z772,Z3508,Z772,Z772⟩,⟨Z1403,Z4031,Z1403,Z1403⟩,(R u70 Z1947 70),Z2664⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2691,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z840 u113 113),Z3568,(R Z840 u113 113),(R Z840 u113 113)⟩,⟨Z1423,Z4052,Z1423,Z1423⟩,(R u71 Z2000 71)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z2810,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z998,Z3775,Z998,Z998⟩,⟨Z1532,Z4122,Z1532,Z1532⟩,Z2228⟩,⟨⟨Z538,(R (R (R Z3181 u58 58) u61 61) u64 64),Z538,Z538⟩,⟨(R u7 Z1129 7),Z3915,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1695,Z2339⟩,⟨⟨(R u70 Z668 70),Z3380,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1317 u122 122),Z3984,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z1846,(R Z2461 u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z2747 u113 113) u125 125),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z880,Z3617,Z880,Z880⟩,⟨Z1462,Z4069,Z1462,Z1462⟩,Z2042⟩,⟨⟨(R u65 Z411 65),(R u115 Z2845 115),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R Z1027 u5 5),Z3826,(R Z1027 u5 5),(R Z1027 u5 5)⟩,⟨Z1562,Z4140,Z1562,Z1562⟩,Z2260⟩,⟨⟨Z564,(R (R Z3263 u123 123) u125 125),Z564,Z564⟩,⟨Z1170,Z3933,Z1170,Z1170⟩,Z1725,Z2363⟩,⟨⟨(R u7 Z704 7),Z3433,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R Z1370 u123 123),Z4000,(R Z1370 u123 123),(R Z1370 u123 123)⟩,Z1881,(R (R Z2565 u49 49) u58 58)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2764,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z924 u51 51),Z3661,(R Z924 u51 51),(R Z924 u51 51)⟩,⟨Z1487,Z4087,Z1487,Z1487⟩,Z2128⟩,⟨⟨Z446,(R Z2883 u64 64),Z446,Z446⟩,⟨Z1057,Z3868,Z1057,Z1057⟩,⟨Z1584,Z4163,Z1584,Z1584⟩,Z2280⟩,⟨⟨Z592,(R u128 Z3306 128),Z592,Z592⟩,⟨Z1210,Z3950,Z1210,Z1210⟩,Z1773,Z2386⟩,⟨⟨Z746,Z3470,Z746,Z746⟩,⟨Z1386,Z4018,Z1386,Z1386⟩,(R u6 Z1920 6),(R (R u115 (R Z2641 u113 113) 115) u123 123)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2787,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z972,Z3719,Z972,Z972⟩,⟨Z1512,Z4104,Z1512,Z1512⟩,(R Z2164 u122 122)⟩,⟨⟨Z481,(R u59 (R u57 Z3003 57) 59),Z481,Z481⟩,⟨(R u70 Z1095 70),Z3898,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u128 Z1623 128),Z2320⟩,⟨⟨(R Z631 u69 69),Z3327,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1283,Z3966,Z1283,Z1283⟩,Z1825,(R Z2429 u107 107)⟩,⟨⟨Z784,Z3514,Z784,Z784⟩,⟨Z1407,Z4035,Z1407,Z1407⟩,Z1952,(R u115 Z2674 115)⟩⟩⟩,⟨⟨⟨⟨Z35,Z2700,Z35,Z35⟩,⟨Z849,Z3583,Z849,Z849⟩,⟨Z1428,Z4056,Z1428,Z1428⟩,Z2005⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z2832 u51 51),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1002,Z3782,Z1002,Z1002⟩,⟨Z1536,(R Z4127 u107 107),Z1536,Z1536⟩,Z2232⟩,⟨⟨Z550,(R u128 Z3198 128),Z550,Z550⟩,⟨(R u71 Z1142 71),(R Z3919 u107 107),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1701,Z2343⟩,⟨⟨(R u70 Z676 70),Z3386,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R Z1321 u122 122),Z3988,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1850,(R u128 Z2473 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z2751 u113 113) u125 125),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z889,Z3632,Z889,Z889⟩,⟨Z1471,Z4074,Z1471,Z1471⟩,Z2054⟩,⟨⟨Z422,(R u115 Z2850 115),Z422,Z422⟩,⟨Z1035,Z3830,Z1035,Z1035⟩,⟨Z1566,Z4145,Z1566,Z1566⟩,Z2264⟩,⟨⟨Z568,(R u128 Z3294 128),Z568,Z568⟩,⟨Z1178,Z3937,Z1178,Z1178⟩,Z1733,Z2368⟩,⟨⟨(R u71 Z717 71),Z3439,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R Z1374 u123 123),Z4006,(R Z1374 u123 123),(R Z1374 u123 123)⟩,Z1889,Z2580⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2768,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z929,Z3683,Z929,Z929⟩,⟨Z1492,Z4091,Z1492,Z1492⟩,(R (R Z2141 u41 41) u58 58)⟩,⟨⟨Z454,Z2888,Z454,Z454⟩,⟨(R u6 Z1067 6),Z3876,(R u6 Z1067 6),(R u6 Z1067 6)⟩,⟨Z1595,Z4167,Z1595,Z1595⟩,(R Z2300 u61 61)⟩,⟨⟨(R Z602 u5 5),(R u128 Z3311 128),(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1215,Z3954,Z1215,Z1215⟩,(R Z1794 u107 107),Z2390⟩,⟨⟨Z755,Z3483,Z755,Z755⟩,⟨Z1390,(R Z4022 u107 107),Z1390,Z1390⟩,(R u6 Z1925 6),(R (R u115 (R Z2646 u113 113) 115) u123 123)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z2792,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z976,Z3735,Z976,Z976⟩,⟨Z1517,Z4109,Z1517,Z1517⟩,(R Z2168 u122 122)⟩,⟨⟨Z496,Z3052,Z496,Z496⟩,⟨(R u70 Z1102 70),Z3903,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1634,(R Z2326 u125 125)⟩,⟨⟨(R u6 Z641 6),Z3335,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R (R Z1293 u25 25) u58 58),Z3972,(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,Z1829,(R Z2434 u107 107)⟩,⟨⟨Z790,Z3522,Z790,Z790⟩,⟨Z1411,Z4039,Z1411,Z1411⟩,(R u7 Z1968 7),(R u115 Z2678 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u115 Z2683 115),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R (R Z814 u25 25) u49 49),Z3534,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,⟨Z1416,Z4045,Z1416,Z1416⟩,Z1979⟩,⟨⟨(R u71 Z312 71),Z2802,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z982,Z3758,Z982,Z982⟩,⟨Z1523,Z4114,Z1523,Z1523⟩,(R u59 Z2190 59)⟩,⟨⟨(R Z522 u107 107),(R u128 Z3097 128),(R Z522 u107 107),(R Z522 u107 107)⟩,⟨(R u7 Z1116 7),Z3908,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u65 Z1673 65),Z2331⟩,⟨⟨(R u6 Z650 6),Z3352,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1298,Z3977,Z1298,Z1298⟩,Z1835,Z2444⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z2722 u49 49) u61 61),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z860,Z3602,Z860,Z860⟩,⟨(R (R Z1450 u25 25) u61 61),Z4062,(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,Z2023⟩,⟨⟨(R u65 Z396 65),(R u115 Z2837 115),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1011,Z3806,Z1011,Z1011⟩,⟨Z1541,Z4132,Z1541,Z1541⟩,Z2237⟩,⟨⟨Z555,(R u59 Z3228 59),Z555,Z555⟩,⟨(R u71 Z1152 71),Z3924,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1715,Z2356⟩,⟨⟨(R u7 Z688 7),Z3412,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1353,Z3993,Z1353,Z1353⟩,Z1863,(R u128 Z2481 128)⟩⟩,⟨⟨⟨Z164,Z2756,Z164,Z164⟩,⟨Z897,Z3645,Z897,Z897⟩,⟨(R Z1480 u125 125),Z4079,(R Z1480 u125 125),(R Z1480 u125 125)⟩,(R u121 Z2096 121)⟩,⟨⟨Z431,Z2871,Z431,Z431⟩,⟨Z1045,Z3859,Z1045,Z1045⟩,⟨Z1572,Z4151,Z1572,Z1572⟩,Z2269⟩,⟨⟨Z577,(R u128 Z3299 128),Z577,Z577⟩,⟨Z1191,Z3943,Z1191,Z1191⟩,Z1744,Z2378⟩,⟨⟨(R u71 Z727 71),Z3454,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1379,Z4011,Z1379,Z1379⟩,(R Z1901 u69 69),(R (R Z2591 u113 113) u122 122)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2780,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u115 Z939 115),Z3708,(R u115 Z939 115),(R u115 Z939 115)⟩,⟨Z1499,Z4097,Z1499,Z1499⟩,Z2148⟩,⟨⟨Z466,(R u128 Z2899 128),Z466,Z466⟩,⟨(R u6 Z1076 6),Z3881,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1610 u64 64),Z2306⟩,⟨⟨Z616,(R u128 Z3316 128),Z616,Z616⟩,⟨(R u121 Z1255 121),(R Z3959 u107 107),(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1810,Z2410⟩,⟨⟨Z768,Z3500,Z768,Z768⟩,⟨Z1395,Z4028,Z1395,Z1395⟩,(R u70 Z1941 70),Z2661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2688,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z830 65),Z3563,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1420,Z4049,Z1420,Z1420⟩,(R u71 Z1994 71)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z2806,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z987,Z3762,Z987,Z987⟩,⟨Z1529,Z4119,Z1529,Z1529⟩,Z2225⟩,⟨⟨Z527,Z3178,Z527,Z527⟩,⟨(R u7 Z1124 7),Z3912,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u65 Z1684 65),Z2335⟩,⟨⟨(R u70 Z661 70),Z3375,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1307,Z3981,Z1307,Z1307⟩,Z1839,(R Z2458 u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2729,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z875,Z3614,Z875,Z875⟩,⟨Z1457,Z4066,Z1457,Z1457⟩,Z2034⟩,⟨⟨(R u65 Z405 65),Z2841,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1019,Z3820,Z1019,Z1019⟩,⟨Z1549,Z4137,Z1549,Z1549⟩,Z2241⟩,⟨⟨Z559,(R u128 Z3246 128),Z559,Z559⟩,⟨Z1158,Z3930,Z1158,Z1158⟩,Z1721,Z2360⟩,⟨⟨(R u7 Z697 7),Z3424,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1360,Z3997,Z1360,Z1360⟩,(R Z1875 u5 5),Z2560⟩⟩,⟨⟨⟨Z190,Z2760,Z190,Z190⟩,⟨Z919,Z3656,Z919,Z919⟩,⟨Z1484,Z4083,Z1484,Z1484⟩,(R u121 Z2109 121)⟩,⟨⟨Z440,(R Z2880 u64 64),Z440,Z440⟩,⟨(R Z1054 u69 69),Z3863,(R Z1054 u69 69),(R Z1054 u69 69)⟩,⟨Z1578,Z4160,Z1578,Z1578⟩,(R Z2274 u107 107)⟩,⟨⟨Z584,(R u128 Z3303 128),Z584,Z584⟩,⟨Z1200,Z3947,Z1200,Z1200⟩,Z1751,Z2383⟩,⟨⟨Z735,Z3462,Z735,Z735⟩,⟨Z1383,Z4015,Z1383,Z1383⟩,(R u6 Z1909 6),(R u115 Z2627 115)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z2784,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z960,Z3715,Z960,Z960⟩,⟨Z1509,Z4101,Z1509,Z1509⟩,Z2156⟩,⟨⟨Z472,(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125),Z472,Z472⟩,⟨(R u70 Z1089 70),Z3885,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u128 Z1617 128),Z2313⟩,⟨⟨Z625,Z3320,Z625,Z625⟩,⟨(R u121 Z1261 121),Z3963,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1821,Z2418⟩,⟨⟨Z775,Z3509,Z775,Z775⟩,⟨Z1404,Z4032,Z1404,Z1404⟩,(R u70 Z1949 70),Z2665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2692,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z845,Z3569,Z845,Z845⟩,⟨Z1424,(R Z4053 u107 107),Z1424,Z1424⟩,(R u71 Z2002 71)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z2815,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z999,Z3776,Z999,Z999⟩,⟨Z1533,(R Z4123 u107 107),Z1533,Z1533⟩,Z2229⟩,⟨⟨Z540,(R (R Z3182 u61 61) u64 64),Z540,Z540⟩,⟨(R u7 Z1130 7),Z3916,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1696,Z2340⟩,⟨⟨(R u70 Z670 70),Z3382,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1318 u122 122),Z3985,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z1847,(R u128 Z2464 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z2748 u113 113) u125 125),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z882,Z3618,Z882,Z882⟩,⟨Z1465,Z4070,Z1465,Z1465⟩,Z2043⟩,⟨⟨(R u65 Z412 65),Z2846,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1031,Z3827,Z1031,Z1031⟩,⟨Z1563,Z4142,Z1563,Z1563⟩,Z2261⟩,⟨⟨Z565,(R u128 Z3291 128),Z565,Z565⟩,⟨Z1172,Z3934,Z1172,Z1172⟩,Z1727,Z2365⟩,⟨⟨(R u7 Z706 7),Z3434,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R Z1371 u123 123),Z4001,(R Z1371 u123 123),(R Z1371 u123 123)⟩,Z1883,(R (R Z2566 u49 49) u58 58)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2765,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z925,Z3663,Z925,Z925⟩,⟨Z1488,Z4088,Z1488,Z1488⟩,Z2135⟩,⟨⟨Z450,(R Z2884 u64 64),Z450,Z450⟩,⟨(R u6 Z1060 6),Z3873,(R u6 Z1060 6),(R u6 Z1060 6)⟩,⟨Z1585,Z4164,Z1585,Z1585⟩,Z2291⟩,⟨⟨Z596,(R u128 Z3307 128),Z596,Z596⟩,⟨Z1212,Z3951,Z1212,Z1212⟩,(R u115 Z1775 115),Z2387⟩,⟨⟨Z749,Z3471,Z749,Z749⟩,⟨Z1387,Z4019,Z1387,Z1387⟩,(R u6 Z1921 6),(R (R u115 (R Z2642 u113 113) 115) u123 123)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z2788,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z973,Z3721,Z973,Z973⟩,⟨Z1513,Z4105,Z1513,Z1513⟩,Z2165⟩,⟨⟨Z484,(R u59 (R u57 Z3011 57) 59),Z484,Z484⟩,⟨(R u70 Z1097 70),Z3900,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u128 Z1626 128),(R Z2323 u125 125)⟩,⟨⟨Z633,Z3328,Z633,Z633⟩,⟨Z1286,Z3969,Z1286,Z1286⟩,Z1826,(R Z2430 u107 107)⟩,⟨⟨Z786,Z3515,Z786,Z786⟩,⟨Z1408,Z4036,Z1408,Z1408⟩,Z1958,(R u115 Z2675 115)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2703,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z850,Z3589,Z850,Z850⟩,⟨Z1430,Z4058,Z1430,Z1430⟩,Z2011⟩,⟨⟨Z368,(R u115 Z2833 115),Z368,Z368⟩,⟨Z1003,Z3783,Z1003,Z1003⟩,⟨Z1537,(R Z4128 u107 107),Z1537,Z1537⟩,Z2233⟩,⟨⟨Z551,(R u128 Z3199 128),Z551,Z551⟩,⟨(R u71 Z1144 71),(R Z3920 u107 107),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1704,Z2345⟩,⟨⟨(R u70 Z677 70),Z3388,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1322,Z3989,Z1322,Z1322⟩,Z1851,(R u128 Z2475 128)⟩⟩,⟨⟨⟨Z141,(R (R Z2752 u113 113) u125 125),Z141,Z141⟩,⟨Z892,Z3633,Z892,Z892⟩,⟨(R Z1476 u125 125),Z4075,(R Z1476 u125 125),(R Z1476 u125 125)⟩,Z2059⟩,⟨⟨Z424,Z2856,Z424,Z424⟩,⟨Z1037,Z3831,Z1037,Z1037⟩,⟨Z1567,Z4146,Z1567,Z1567⟩,Z2265⟩,⟨⟨Z569,(R u128 Z3295 128),Z569,Z569⟩,⟨Z1181,Z3938,Z1181,Z1181⟩,Z1736,Z2372⟩,⟨⟨(R u71 Z720 71),Z3441,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1375,Z4007,Z1375,Z1375⟩,Z1890,Z2583⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2770,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u115 Z931 115),Z3689,(R u115 Z931 115),(R u115 Z931 115)⟩,⟨Z1493,(R Z4092 u107 107),Z1493,Z1493⟩,(R (R Z2142 u41 41) u58 58)⟩,⟨⟨Z457,(R u128 Z2890 128),Z457,Z457⟩,⟨(R u6 Z1069 6),Z3877,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1598,(R (R Z2301 u41 41) u61 61)⟩,⟨⟨Z609,(R u128 Z3312 128),Z609,Z609⟩,⟨(R u121 Z1246 121),Z3955,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1799,Z2392⟩,⟨⟨Z758,Z3485,Z758,Z758⟩,⟨Z1391,Z4023,Z1391,Z1391⟩,Z1926,Z2647⟩⟩,⟨⟨⟨(R u71 Z308 71),Z2796,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z977,Z3737,Z977,Z977⟩,⟨Z1518,Z4110,Z1518,Z1518⟩,(R Z2169 u122 122)⟩,⟨⟨Z501,(R u59 Z3062 59),Z501,Z501⟩,⟨(R u70 Z1103 70),Z3904,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1640,(R Z2327 u125 125)⟩,⟨⟨(R u6 Z642 6),Z3337,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R (R Z1294 u25 25) u58 58),Z3973,(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,Z1830,Z2435⟩,⟨⟨Z791,Z3524,Z791,Z791⟩,⟨Z1412,Z4040,Z1412,Z1412⟩,(R u7 Z1973 7),(R u115 Z2679 115)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477813 ok2477813)
