import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s2438096 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 2064517) (lf 1204357) (lf 1204357)) (lf 1342130966160048171) (lf 106115557171361) (lf 1071986469458493610)) (node (node (lf 46731190542357) (lf 128653061865496) (lf 46731190542357) (lf 46731190542357)) (lf 91880723694654925561987088) (lf 123709085573321) (lf 62129722499121)) (node (node (lf 1286173) (lf 15436611648) (lf 1286173) (lf 1286173)) (lf 106115288719541) (lf 1810525) (lf 16980484317)) (node (lf 11476967587) (lf 139100905971885) (lf 123710025212065) (lf 3293455))) (node (node (node (lf 110512261243017) (lf 16107233392) (lf 110512261243017) (lf 110512261243017)) (lf 3288703019) (lf 1026937276696404100) (lf 139104127639781)) (node (node (lf 7822230220957885309060) (lf 131952670539816) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 3959857203) (lf 14832836821) (lf 141303419314385)) (node (node (lf 14832345237) (lf 119860995244116) (lf 14832345237) (lf 14832345237)) (lf 136901614182553) (lf 139103053766813) (lf 141304358887647)) (node (lf 125906229469349) (lf 69823350956063) (lf 15638241477) (lf 3211559))) (node (node (node (lf 1417373) (lf 1638417) (lf 1417373) (lf 1417373)) (lf 12684992677) (lf 129207314784459) (lf 9298226494919463764140)) (node (node (lf 18143619768341) (lf 16912908340) (lf 18143619768341) (lf 18143619768341)) (lf 4353710855362368127014) (lf 6510288921) (lf 2039989)) (node (node (lf 14966595743) (lf 139652607492186) (lf 14966595743) (lf 14966595743)) (lf 105016045559963) (lf 69825498701915) (lf 141304358904033)) (node (lf 127005338427555) (lf 140200686117039) (lf 136904835916005) (lf 3178845))) (node (node (node (lf 927837191354318982) (lf 16643981329) (lf 927837191354318982) (lf 927837191354318982)) (lf 11879702695) (lf 15906480325) (lf 140203907735759)) (node (node (lf 1269787) (lf 13423296570) (lf 1269787) (lf 1269787)) (lf 66524279136309) (lf 1117012018828214424) (lf 16712016089)) (node (node (lf 87045020344130017658339344) (lf 16644882552) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 11658630518499585654812) (lf 1008928926708908190) (lf 3187075)) (node (lf 128104984289447) (lf 35738356162593) (lf 136904835670185) (lf 1187973)))) (node (node (node (node (lf 1335443) (lf 11275395112) (lf 1335443) (lf 1335443)) (lf 129204227498147) (lf 141300197630113) (lf 62129722712165)) (node (node (lf 1243039678521868309) (lf 139648178307096) (lf 1243039678521868309) (lf 1243039678521868309)) (lf 106114751783081) (lf 132505178579145) (lf 508966138500743216)) (node (node (lf 4093911069) (lf 16913006656) (lf 4093911069) (lf 4093911069)) (lf 106115288719529) (lf 53332555767885) (lf 2089087)) (node (lf 29140078370853) (lf 9298023808194401632412) (lf 9445746397716005191888) (lf 3227925))) (node (node (node (lf 237585) (lf 10200743953) (lf 237585) (lf 237585)) (lf 7315267629) (lf 114912455598217) (lf 139104127639725)) (node (node (lf 3691192343) (lf 100067638165556) (lf 3691192343) (lf 3691192343)) (lf 29140480991253) (lf 14832804037) (lf 9445818464107210014896)) (node (node (lf 2214846491) (lf 128657088397396) (lf 2214846491) (lf 2214846491)) (lf 9150449853405299277976) (lf 139103322218701) (lf 140754603065566)) (node (lf 8412526040113757855876) (lf 69823216705583) (lf 15973810407) (lf 3195179))) (node (node (node (lf 253969) (lf 14630469649) (lf 253969) (lf 253969)) (lf 1433647) (lf 1679437) (lf 62129856929839)) (node (node (lf 3246879176145877778440) (lf 13423263798) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 105015777091751) (lf 66526426865689) (lf 1876181)) (node (node (lf 12819095703) (lf 131956428636256) (lf 12819095703) (lf 12819095703)) (lf 104466222637210) (lf 8523604059) (lf 141304224751809)) (node (lf 8486285992611741450374) (lf 140200551866551) (lf 132506789404873) (lf 3318163))) (node (node (node (lf 401425) (lf 17046683665) (lf 401425) (lf 401425)) (lf 12819226795) (lf 14966989007) (lf 131407411994799)) (node (node (lf 1270064574955225115) (lf 125356808634426) (lf 1270064574955225115) (lf 1270064574955225115)) (lf 66524279136297) (lf 549490837760466970) (lf 8523833451)) (node (node (lf 123705863954585) (lf 136355146301546) (lf 123705863954585) (lf 123705863954585)) (lf 106115557187741) (lf 1843297) (lf 3211529)) (node (lf 128105521160357) (lf 292768064398032928) (lf 9150666052578913616040) (lf 12214902838)))) (node (node (node (node (lf 1351813) (lf 12886007872) (lf 1351813) (lf 1351813)) (lf 129205167055019) (lf 9445602264933595480224) (lf 59930565189677)) (node (node (lf 99516339626131) (lf 105564391079976) (lf 99516339626131) (lf 99516339626131)) (lf 132503030833321) (lf 8855378520966094717072) (lf 132507192107185)) (node (node (lf 6241624093) (lf 15034024032) (lf 6241624093) (lf 6241624093)) (lf 136901614297257) (lf 123709890978005) (lf 69826975227967)) (node (lf 1315079681447624741) (lf 35738356244535) (lf 9445746397715736690848) (lf 3162395))) (node (node (node (lf 630829) (lf 12080021521) (lf 630829) (lf 630829)) (lf 3984766962290204688420) (lf 1044953874766045380) (lf 139104396091597)) (node (node (lf 100615582834835) (lf 116560312827956) (lf 100615582834835) (lf 100615582834835)) (lf 252230719546621972) (lf 990910679573102740) (lf 9445818463007429755056)) (node (node (lf 4228112411) (lf 139652204838996) (lf 4228112411) (lf 4228112411)) (lf 34638576115739) (lf 9298167940976811344076) (lf 140203706269886)) (node (lf 161631833538599) (lf 96111964126363120197550110) (lf 130857454854310) (lf 3309873))) (node (node (node (lf 1433745) (lf 15301640209) (lf 1433745) (lf 1433745)) (lf 7449485359) (lf 14027432139) (lf 1648386740300103726)) (node (node (lf 101715631349911) (lf 125356540198966) (lf 101715631349911) (lf 101715631349911)) (lf 104465954168982) (lf 136903762026697) (lf 8523817079)) (node (node (lf 1318945) (lf 15436906596) (lf 1318945) (lf 1318945)) (lf 1548349) (lf 123710025195727) (lf 141303956250849)) (node (lf 26940786663461) (lf 140200551833759) (lf 128108608430249) (lf 3342703))) (node (node (node (lf 1450129) (lf 100065759117336) (lf 1450129) (lf 1450129)) (lf 16040583343) (lf 16040845519) (lf 140203773452463)) (node (node (lf 120407060603027) (lf 136351925076026) (lf 120407060603027) (lf 120407060603027)) (lf 66524816023605) (lf 122610379350171) (lf 8255266875)) (node (node (lf 123708011454621) (lf 16913399920) (lf 123708011454621) (lf 123708011454621)) (lf 139100906021045) (lf 53332555735073) (lf 3244301)) (node (lf 8560081976655523119240) (lf 106115691421857) (lf 549499634927362090) (lf 14228168788)))) (node (node (node (node (lf 1368199) (lf 15033491552) (lf 1368199) (lf 1368199)) (lf 1053944579064430763) (lf 125907840344261) (lf 132507057873125)) (node (node (lf 117110136316053) (lf 123156577386536) (lf 117110136316053) (lf 117110136316053)) (lf 8855234388183685070992) (lf 50583441154068) (lf 141303419363505)) (node (node (lf 14832345243) (lf 16107765872) (lf 14832345243) (lf 14832345243)) (lf 101716973658265) (lf 121510733455565) (lf 572024230804963390)) (node (lf 125905424130211) (lf 35738356211759) (lf 59380608049188) (lf 3277089))) (node (node (node (lf 1679505) (lf 12482723857) (lf 1679505) (lf 1679505)) (lf 15906218155) (lf 1044953874766045320) (lf 9298240007368016167116)) (node (node (lf 819738705199775878) (lf 15436513332) (lf 819738705199775878) (lf 819738705199775878)) (lf 846777897163456660) (lf 6510288981) (lf 8188248114)) (node (node (lf 6375858207) (lf 128657491050586) (lf 6375858207) (lf 6375858207)) (lf 4501284810151336230938) (lf 9298154428528259072156) (lf 141304359002305)) (node (lf 100617059377319) (lf 140200686117051) (lf 62129454227497) (lf 3350935))) (node (node (node (lf 1695879) (lf 15704342545) (lf 1695879) (lf 1695879)) (lf 4228243495) (lf 14027432133) (lf 132507192090799)) (node (node (lf 7969822190145161576596) (lf 136351656640566) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1515577) (lf 136904298930329) (lf 8523800631)) (node (node (lf 35736342732825) (lf 16913301604) (lf 35736342732825) (lf 35736342732825)) (lf 33539064504365) (lf 140202833862815) (lf 9482770506747171700960)) (node (lf 97318121824421) (lf 9371806279240076607646) (lf 136904835899593) (lf 3219847))) (node (node (node (lf 10403111059) (lf 119856968712216) (lf 10403111059) (lf 10403111059)) (lf 62126769446959) (lf 1513262256791060496) (lf 9372022478413690945710)) (node (node (lf 120409073901723) (lf 116561118134336) (lf 120409073901723) (lf 120409073901723)) (lf 35737953443865) (lf 122060556427418) (lf 17249050845)) (node (node (lf 8265006124671624773776) (lf 17047715966) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 106115557138589) (lf 436899747296051232) (lf 3162383)) (node (lf 1400875) (lf 106115691323553) (lf 130307900137643) (lf 1884293))))) (node (node (node (node (node (lf 1335429) (lf 17046741118) (lf 1335429) (lf 1335429)) (lf 96218878664867) (lf 141300197728441) (lf 129758144315562)) (node (node (lf 46732801155093) (lf 131951596797976) (lf 46732801155093) (lf 46732801155093)) (lf 91882494582086001678942224) (lf 132505178595529) (lf 508967238281003088)) (node (node (lf 1946378261) (lf 128655746220096) (lf 1946378261) (lf 1946378261)) (lf 101717107974313) (lf 53332555817045) (lf 16980484285)) (node (lf 11476983971) (lf 7084401006900703232156) (lf 141302345490649) (lf 3326223))) (node (node (node (lf 6198790635083801870468) (lf 16644104312) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3020251173) (lf 1026937276964839556) (lf 130307900350669)) (node (node (lf 1237015) (lf 136350717116456) (lf 1237015) (lf 1237015)) (lf 3959873587) (lf 121510599237781) (lf 141303419314353)) (node (node (lf 14832607389) (lf 123159530176596) (lf 14832607389) (lf 14832607389)) (lf 9150449853405433594024) (lf 123709890928845) (lf 141304358887615)) (node (lf 8412490009117514285188) (lf 34638576148527) (lf 128108474179749) (lf 3227943))) (node (node (node (lf 1679517) (lf 1638545) (lf 1679517) (lf 1679517)) (lf 15906218149) (lf 129207314800843) (lf 9298240007367613317292)) (node (node (lf 18143619768329) (lf 139650057355316) (lf 18143619768329) (lf 18143619768329)) (lf 4353710855362368126998) (lf 8120901657) (lf 2072805)) (node (node (lf 10671579287) (lf 125359358771296) (lf 10671579287) (lf 10671579287)) (lf 103916399583387) (lf 8523620447) (lf 141304358904001)) (node (lf 127005875298467) (lf 140200686117023) (lf 128108608659657) (lf 3195229))) (node (node (node (lf 1187857) (lf 16644186232) (lf 1187857) (lf 1187857)) (lf 12819243183) (lf 15906611405) (lf 140203907735727)) (node (node (lf 50031738724379) (lf 116560715481146) (lf 50031738724379) (lf 50031738724379)) (lf 35737953558569) (lf 1117015867454455960) (lf 16712016057)) (node (node (lf 87046200935750735069642768) (lf 2064614) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 11658617006051033448476) (lf 1144037465621479582) (lf 3219847)) (node (lf 101716168335497) (lf 35738221944865) (lf 9150666052579048063176) (lf 10201636888)))) (node (node (node (node (lf 89070240841860) (lf 12080701492) (lf 89070240841860) (lf 89070240841860)) (lf 129205167038635) (lf 7121298999747529801888) (lf 62129722712141)) (node (node (lf 86321931657363) (lf 98967321215016) (lf 86321931657363) (lf 86321931657363)) (lf 132503030849705) (lf 132506252353741) (lf 132507192107241)) (node (node (lf 6241394717) (lf 139650862661696) (lf 6241394717) (lf 6241394717)) (lf 106115288719513) (lf 53332555767837) (lf 69827243663455)) (node (lf 55528357437477) (lf 9298010295745849426076) (lf 8302034753247350751392) (lf 3162391))) (node (node (node (lf 368657) (lf 10201735192) (lf 368657) (lf 368657)) (lf 4094009381) (lf 128107668906181) (lf 139104396091621)) (node (node (lf 3691241495) (lf 102266661453876) (lf 3691241495) (lf 3691241495)) (lf 33538661720085) (lf 121510330671253) (lf 8892402629997261095088)) (node (node (lf 2214846487) (lf 131955623329876) (lf 2214846487) (lf 2214846487)) (lf 1531963) (lf 139103322218653) (lf 140754603065534)) (node (lf 1368103) (lf 69823216705567) (lf 130857454854310) (lf 3309867))) (node (node (node (lf 385041) (lf 14630920282) (lf 385041) (lf 385041)) (lf 3288719403) (lf 6241787981) (lf 69826572574767)) (node (node (lf 3246879176145877762056) (lf 116560447045686) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 105015777091735) (lf 66526963769369) (lf 1876149)) (node (node (lf 14966579351) (lf 136354475212896) (lf 14966579351) (lf 14966579351)) (lf 855787295844155546) (lf 6376087583) (lf 141304224686305)) (node (lf 8486322024707362447494) (lf 140200551866543) (lf 132506789404841) (lf 3342701))) (node (node (node (lf 663569) (lf 17046839422) (lf 663569) (lf 663569)) (lf 16040452267) (lf 16040730831) (lf 140203773485263)) (node (node (lf 102815008792731) (lf 15436562490) (lf 102815008792731) (lf 102815008792731)) (lf 66524279136281) (lf 67076384055322) (lf 8523833435)) (node (node (lf 123708011454623) (lf 16913350762) (lf 123708011454623) (lf 123708011454623)) (lf 139101174472891) (lf 53332690051153) (lf 3227913)) (node (lf 128105521225897) (lf 292766964886405152) (lf 1925227) (lf 12483338298)))) (node (node (node (node (lf 1613957) (lf 1638535) (lf 1613957) (lf 1613957)) (lf 129205167022243) (lf 9445602264933327044768) (lf 62129722662989)) (node (node (lf 117108525670547) (lf 13423149096) (lf 117108525670547) (lf 117108525670547)) (lf 132504104607917) (lf 8855446076609906966672) (lf 141303419363561)) (node (node (lf 10805813403) (lf 15302459492) (lf 10805813403) (lf 10805813403)) (lf 136901614297241) (lf 123709890977997) (lf 69826438225983)) (node (lf 1315106069726691365) (lf 35738356244527) (lf 9445746396616225063072) (lf 3195163))) (node (node (node (lf 1207006484530167824) (lf 12080783412) (lf 1207006484530167824) (lf 1207006484530167824)) (lf 11879686315) (lf 972891882211803272) (lf 139104396091565)) (node (node (lf 100615985504407) (lf 119858847760436) (lf 100615985504407) (lf 100615985504407)) (lf 270246767524872212) (lf 778263) (lf 1007735)) (node (node (lf 6375596059) (lf 123159932829786) (lf 6375596059) (lf 6375596059)) (lf 34638576050203) (lf 8265136760400524181660) (lf 141304359002361)) (node (lf 96218610196643) (lf 106115691405495) (lf 15973802150) (lf 3277117))) (node (node (node (lf 1695889) (lf 15302008932) (lf 1695889) (lf 1695889)) (lf 3154468903) (lf 13758980293) (lf 132507192090855)) (node (node (lf 119307817394327) (lf 15436529718) (lf 119307817394327) (lf 119307817394327)) (lf 101167352037526) (lf 119311307448473) (lf 991351)) (node (node (lf 35736342749209) (lf 128658162139236) (lf 35736342749209) (lf 35736342749209)) (lf 35738222026805) (lf 140202833862875) (lf 141303956250817)) (node (lf 3837174995301750325284) (lf 7084410014100092207262) (lf 136905372803301) (lf 3252619))) (node (node (node (lf 1712273) (lf 102264782405656) (lf 1712273) (lf 1712273)) (lf 8781505959783715651750) (lf 1071978771065200842) (lf 8855513644349823500462)) (node (node (lf 120409073885339) (lf 16912957498) (lf 120409073885339) (lf 120409073885339)) (lf 31339638497305) (lf 121510733373595) (lf 8255135803)) (node (node (lf 123708011454617) (lf 139654083887216) (lf 123708011454617) (lf 123708011454617)) (lf 139100906021037) (lf 436900847076180048) (lf 3260685)) (node (lf 8560118005452542083208) (lf 141300197744829) (lf 60480388161578) (lf 14630821978)))) (node (node (node (node (lf 1122313) (lf 15301927012) (lf 1122313) (lf 1122313)) (lf 1053944578930204834) (lf 125908377215173) (lf 139104396091627)) (node (node (lf 6641530511650192507012) (lf 125355600674856) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 8855301943827497320592) (lf 50583441154068) (lf 132507191877809)) (node (node (lf 12684894365) (lf 16644636792) (lf 12684894365) (lf 12684894365)) (lf 106115288604825) (lf 139103053766869) (lf 572024230268092478)) (node (lf 99517413499043) (lf 35738356211743) (lf 59380608049188) (lf 3195173))) (node (node (node (lf 1286277) (lf 12483436602) (lf 1286277) (lf 1286277)) (lf 11879686309) (lf 8560262142083443753096) (lf 9298240007368016167084)) (node (node (lf 819742003801809030) (lf 128654940913716) (lf 819742003801809030) (lf 819742003801809030)) (lf 1499191) (lf 8120901717) (lf 2072825)) (node (node (lf 10805829787) (lf 131956025983066) (lf 10805829787) (lf 10805829787)) (lf 4501284810151336165402) (lf 9298167940976408625308) (lf 141304358969585)) (node (lf 127005338443943) (lf 106115691372719) (lf 66527500738601) (lf 3178833))) (node (node (node (lf 1433759) (lf 15704662122) (lf 1433759) (lf 1433759)) (lf 7449468967) (lf 14832771277) (lf 140203907735783)) (node (node (lf 7969822186296669536392) (lf 16912924726) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 35737953558581) (lf 136903761928345) (lf 974903)) (node (node (lf 53328528777241) (lf 139653278580836) (lf 53328528777241) (lf 53328528777241)) (lf 33539064504349) (lf 140202699612367) (lf 9482770506747171569856)) (node (lf 101716168335525) (lf 1581121) (lf 128108474212521) (lf 3309947))) (node (node (node (lf 84672462880915) (lf 123155503644696) (lf 84672462880915) (lf 84672462880915)) (lf 35737416605737) (lf 1513271052884082704) (lf 1974385)) (node (node (lf 120409073868947) (lf 119859653066816) (lf 120409073868947) (lf 120409073868947)) (lf 66524816023593) (lf 999920078253801626) (lf 17249050813)) (node (lf 8265006124671624741008) (lf 139101174472885) (lf 123710025212121) (lf 3211535)) (node (lf 58827831877675) (lf 141300197744817) (lf 131407411765419) (lf 15704563818))))) (node (node (node (node (node (lf 1204359) (lf 1187975) (lf 1204359) (lf 1204359)) (lf 129204361732267) (lf 106115557105825) (lf 130857655943338)) (node (node (lf 46732801187861) (lf 136349643374616) (lf 46732801187861) (lf 46732801187861)) (lf 97318524526761) (lf 132506252353743) (lf 508967238281003056)) (node (node (lf 6241361947) (lf 131954281152576) (lf 6241361947) (lf 6241361947)) (lf 101717107974297) (lf 51133398294605) (lf 16980353213)) (node (lf 93469629776035) (lf 9298023808194401697964) (lf 123710025113761) (lf 3178773))) (node (node (node (lf 7379382255801213173892) (lf 2064519) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 3288703013) (lf 8412670172896167501956) (lf 130307900350637)) (node (node (lf 30238650343447) (lf 16912810024) (lf 30238650343447) (lf 30238650343447)) (lf 1482805) (lf 14564368581) (lf 132506789224625)) (node (node (lf 8117414157133615939732) (lf 125358553464916) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 9150449853405433594008) (lf 139103322218709) (lf 141304358756543)) (node (lf 8412526037914533249156) (lf 34638576148511) (lf 1062977070777794724) (lf 3309863))) (node (node (node (lf 1679533) (lf 14227767313) (lf 1679533) (lf 1679533)) (lf 15906349229) (lf 119860593524939) (lf 1957999)) (node (node (lf 3246879176145877778452) (lf 102266795671606) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 4353683833214512447510) (lf 66526963769429) (lf 2072789)) (node (node (lf 12819095707) (lf 15436873824) (lf 12819095707) (lf 12819095707)) (lf 105015911211163) (lf 6510338079) (lf 141304358772929)) (node (lf 127005875364007) (lf 105015911309487) (lf 128108608659625) (lf 3277149))) (node (node (node (lf 139273) (lf 2064401) (lf 139273) (lf 139273)) (lf 16040468655) (lf 8707854109071898132676) (lf 140203773485287)) (node (node (lf 50031738740763) (lf 119859250413626) (lf 50031738740763) (lf 50031738740763)) (lf 35737953558553) (lf 1794139) (lf 16711884985)) (node (node (lf 87046201075363972919820304) (lf 17047535742) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 106115557187765) (lf 1144037465621381278) (lf 3350935)) (node (lf 128105521160359) (lf 292768064666533936) (lf 9150666052579048063144) (lf 11275378728)))) (node (node (node (node (lf 1122437) (lf 12214919222) (lf 1122437) (lf 1122437)) (lf 102816082649251) (lf 9445602264933595545776) (lf 62129722712109)) (node (node (lf 99516071190675) (lf 100066832859176) (lf 99516071190675) (lf 99516071190675)) (lf 132504104607919) (lf 132506252353737) (lf 141303419363565)) (node (node (lf 4093878293) (lf 14228717652) (lf 4093878293) (lf 4093878293)) (lf 136902151184567) (lf 12839366271999406604316) (lf 69827243663423)) (node (lf 55528894308389) (lf 9298023808193998979228) (lf 9445746397716005191840) (lf 3227927))) (node (node (node (lf 630801) (lf 11274616849) (lf 630801) (lf 630801)) (lf 7315234853) (lf 128106595131529) (lf 132507057823949)) (node (node (lf 1252030385236410391) (lf 105565196386356) (lf 1252030385236410391) (lf 1252030385236410391)) (lf 270246767524986916) (lf 14832803989) (lf 9445818464107209818288)) (node (node (lf 4228128799) (lf 136353669906516) (lf 4228128799) (lf 4228128799)) (lf 34638710399027) (lf 139103053717709) (lf 140754602934462)) (node (lf 30239724216359) (lf 69823216672815) (lf 130857454854310) (lf 3178801))) (node (node (node (lf 148437157003280) (lf 15033171985) (lf 148437157003280) (lf 148437157003280)) (lf 3288719399) (lf 7315529805) (lf 69826438324271)) (node (node (lf 101715094462613) (lf 119858981978166) (lf 101715094462613) (lf 101715094462613)) (lf 105015642742935) (lf 123709622493385) (lf 1745077)) (node (node (lf 14966841503) (lf 16913268832) (lf 14966841503) (lf 14966841503)) (lf 103366643761306) (lf 69825364451359) (lf 141304224686273)) (node (lf 8486322024707295297670) (lf 140200551866527) (lf 136904835915977) (lf 3285391))) (node (node (node (lf 1187977) (lf 92369177608216) (lf 1187977) (lf 1187977)) (lf 12819226791) (lf 14966972619) (lf 140203773485231)) (node (node (lf 120407194837147) (lf 128655343566906) (lf 120407194837147) (lf 120407194837147)) (lf 35737953542185) (lf 67076518273050) (lf 8523833403)) (node (node (lf 106113677893785) (lf 139653681234026) (lf 106113677893785) (lf 106113677893785)) (lf 103916399665325) (lf 53332690051105) (lf 3178765)) (node (lf 6789194545579406164104) (lf 106115691421881) (lf 67627415085163) (lf 12885991488)))) (node (node (node (node (lf 1122439) (lf 14228185172) (lf 1122439) (lf 1122439)) (lf 837765199746654370) (lf 9445602263833815416992) (lf 62129722662957)) (node (node (lf 99516339658901) (lf 116559507521576) (lf 99516339658901) (lf 99516339658901)) (lf 132504104607913) (lf 1744981) (lf 132507192074449)) (node (node (lf 10537361557) (lf 1884360) (lf 10537361557) (lf 10537361557)) (lf 106115288703145) (lf 139103322218715) (lf 572024230805094494)) (node (lf 95119098552483) (lf 35738356244511) (lf 1876069) (lf 3178785))) (node (node (node (lf 1286289) (lf 12214255633) (lf 1286289) (lf 1286289)) (lf 11611234469) (lf 1044949476249731208) (lf 139104127590605)) (node (node (lf 100615985488019) (lf 123157382692916) (lf 100615985488019) (lf 100615985488019)) (lf 103916265447573) (lf 64877494992918) (lf 974899)) (node (node (lf 4228112407) (lf 125358956118106) (lf 4228112407) (lf 4228112407)) (lf 2287666513556575436826) (lf 9298167940976811344028) (lf 141304359002353)) (node (lf 100616656707747) (lf 106115691405487) (lf 1908841) (lf 3309885))) (node (node (node (lf 1302663) (lf 1884177) (lf 1302663) (lf 1302663)) (lf 4228243499) (lf 14832738507) (lf 140203907735787)) (node (node (lf 6789122479188201341064) (lf 128655075131446) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 855785096552431766) (lf 136904298930377) (lf 8121147447)) (node (node (lf 53328528793625) (lf 131956697071716) (lf 53328528793625) (lf 53328528793625)) (lf 35738222026797) (lf 123710025195679) (lf 141303956119745)) (node (lf 3837174995301750325256) (lf 9371810785588751483038) (lf 132506789388489) (lf 3162491))) (node (node (node (lf 10134659219) (lf 105563317338136) (lf 10134659219) (lf 10134659219)) (lf 1450033) (lf 1712209) (lf 9372026984762365821102)) (node (node (lf 102815008776339) (lf 139650460008506) (lf 102815008776339) (lf 102815008776339)) (lf 66524279119913) (lf 122610245001371) (lf 13946306040904549089338)) (node (node (lf 7084274890716363292816) (lf 16913465464) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 139100906021021) (lf 436900847076180000) (lf 3293453)) (node (lf 8560118009301034123400) (lf 106115691389089) (lf 67077592145962) (lf 15033475168)))) (node (node (node (node (lf 145137145610249) (lf 1884295) (lf 145137145610249) (lf 145137145610249)) (lf 1053944579064422562) (lf 954875284611965060) (lf 132507057873101)) (node (node (lf 7822122132367603810436) (lf 15436415016) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 8855301943827497287824) (lf 5906276372) (lf 141303419347177)) (node (node (lf 14832378013) (lf 2064584) (lf 14832378013) (lf 14832378013)) (lf 136902151184553) (lf 121510733455517) (lf 572022031244836926)) (node (lf 99517413531813) (lf 69823350956087) (lf 6980149284) (lf 3227941))) (node (node (node (lf 1417349) (lf 12885426193) (lf 1417349) (lf 1417349)) (lf 12685025453) (lf 120410416455883) (lf 8855504637150434525356)) (node (node (lf 819742003734659206) (lf 131953475846196) (lf 819742003734659206) (lf 819742003734659206)) (lf 34638441930775) (lf 5973385241) (lf 2040037)) (node (node (lf 10805829783) (lf 136354072559706) (lf 10805829783) (lf 10805829783)) (lf 4501275802401721630746) (lf 1826911) (lf 141304358969569)) (node (lf 127005875314855) (lf 106115691372703) (lf 66528037642281) (lf 3211601))) (node (node (node (lf 1695903) (lf 16107044881) (lf 1695903) (lf 1695903)) (lf 7449600047) (lf 15906513101) (lf 132507192058063)) (node (node (lf 7969822190145161576584) (lf 139650191573046) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 31339772813353) (lf 1117015867454554312) (lf 2039929)) (node (node (lf 53330676293661) (lf 15705358442) (lf 53330676293661) (lf 53330676293661)) (lf 35738221977645) (lf 140202699612319) (lf 9482770504547611443392)) (node (lf 128104447402149) (lf 35738356260897) (lf 136905372803273) (lf 1106053))) (node (node (node (lf 1220629) (lf 125354526933016) (lf 1220629) (lf 1220629)) (lf 62126769446957) (lf 114912858317001) (lf 62129856946257)) (node (node (lf 837756402579759250) (lf 123158187999296) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524816023577) (lf 120960977551514) (lf 141304224653533)) (node (lf 8265006124671490523280) (lf 139101174472877) (lf 123710025212113) (lf 3244303)) (node (lf 58827831894059) (lf 141300197744801) (lf 130857723322570) (lf 16107217008))))) (node (node (node (node (node (lf 1335431) (lf 10201653272) (lf 1335431) (lf 1335431)) (lf 102815948431523) (lf 141300197728433) (lf 1941613)) (node (node (lf 1243022086335823893) (lf 16912678936) (lf 1243022086335823893) (lf 1243022086335823893)) (lf 132503030849709) (lf 123709085556937) (lf 508967238012370992)) (node (node (lf 2214830101) (lf 136352327729216) (lf 2214830101) (lf 2214830101)) (lf 136901614297269) (lf 51133398294557) (lf 1153060608667254972)) (node (lf 1351717) (lf 9298023808194401697948) (lf 123709890896033) (lf 3195157))) (node (node (node (lf 7379454313395251101828) (lf 17046757502) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 4094042157) (lf 128107132035269) (lf 139104127639757)) (node (node (lf 2080579607) (lf 139649252048936) (lf 2080579607) (lf 2080579607)) (lf 33538661834773) (lf 14564368533) (lf 9445818464107210014928)) (node (node (lf 1302559) (lf 15436775508) (lf 1302559) (lf 1302559)) (lf 9150418326558640242840) (lf 123709890928797) (lf 140203773386943)) (node (lf 8412526040113556504708) (lf 69823216705591) (lf 131407277777063) (lf 3162411))) (node (node (node (lf 918828892453732484) (lf 14228267092) (lf 918828892453732484) (lf 918828892453732484)) (lf 8707709976289488486564) (lf 128656686547147) (lf 69826572574827)) (node (node (lf 3246879172297385738248) (lf 105565330604086) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 4353710855362368028694) (lf 53332287332377) (lf 2072757)) (node (node (lf 14966579355) (lf 128657893703776) (lf 14966579355) (lf 14966579355)) (lf 104466222637226) (lf 69825498701855) (lf 141304224751841)) (node (lf 6715398561535624495238) (lf 105015911309471) (lf 136905372803303) (lf 3342685))) (node (node (node (lf 270353) (lf 2064529) (lf 270353) (lf 270353)) (lf 11745452199) (lf 14027448523) (lf 131407411994831)) (node (node (lf 1270046982769180699) (lf 123157785346106) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 66524816023607) (lf 67076518281307) (lf 1153058409375531192)) (node (node (lf 106113677910169) (lf 131957099724906) (lf 106113677910169) (lf 106113677910169)) (lf 106115557187757) (lf 1144036915530023070) (lf 3178761)) (node (lf 128104447402121) (lf 292768064666533920) (lf 9150634525732254580904) (lf 12080685108)))) (node (node (node (node (lf 1220741) (lf 12483354682) (lf 1220741) (lf 1220741)) (lf 129204361715875) (lf 9445602264933595545760) (lf 59930565189709)) (node (node (lf 117108257235091) (lf 102265856147496) (lf 117108257235091) (lf 117108257235091)) (lf 106114751766697) (lf 8265082710607389065360) (lf 132507192107217)) (node (node (lf 6241361941) (lf 14631370842) (lf 6241361941) (lf 6241361941)) (lf 101717107875993) (lf 12839352759550854397980) (lf 69827243532351)) (node (lf 55528894341157) (lf 1564735) (lf 9445746397716005126304) (lf 3277079))) (node (node (node (lf 630813) (lf 11275477032) (lf 630813) (lf 630813)) (lf 7315365933) (lf 128107668971721) (lf 132507057823917)) (node (node (lf 87421443301523) (lf 13423247412) (lf 87421443301523) (lf 87421443301523)) (lf 270246767524986900) (lf 14295802005) (lf 9445818464106941382832)) (node (node (lf 6375612447) (lf 16913170516) (lf 6375612447) (lf 6375612447)) (lf 34638576115755) (lf 139103053717661) (lf 1153061708313116862)) (node (lf 161631296618535) (lf 69823216672799) (lf 15571148966) (lf 3211569))) (node (node (node (lf 1302673) (lf 15033573472) (lf 1302673) (lf 1302673)) (lf 4228259887) (lf 7315628109) (lf 1648379043718709294)) (node (node (lf 119307280507029) (lf 123157516910646) (lf 119307280507029) (lf 119307280507029)) (lf 104465954168998) (lf 123709622493337) (lf 1135043460841767092)) (node (node (lf 8191210140627843104918) (lf 139653010145376) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 104466155389082) (lf 8523603999) (lf 141304224555201)) (node (lf 1384489) (lf 140200551833775) (lf 136904835915945) (lf 3309935))) (node (node (node (lf 1319057) (lf 98966247473176) (lf 1319057) (lf 1319057)) (lf 16040452263) (lf 16040714443) (lf 140203773452495)) (node (node (lf 102814874558611) (lf 131953878499386) (lf 102814874558611) (lf 102814874558611)) (lf 35737953542169) (lf 122610379350219) (lf 8255266907)) (node (node (lf 123705863938201) (lf 136355548954736) (lf 123705863938201) (lf 123705863938201)) (lf 103916399665309) (lf 53332689952801) (lf 3195149)) (node (lf 8560118009301034123428) (lf 106115691421873) (lf 67077592154219) (lf 1638533)))) (node (node (node (node (lf 1237127) (lf 14630838362) (lf 1237127) (lf 1237127)) (lf 1053937981860438178) (lf 117111747322053) (lf 13429734148749316948012)) (node (node (lf 117108525703317) (lf 119858042454056) (lf 117108525703317) (lf 117108525703317)) (lf 7084346957107568115856) (lf 6174736469) (lf 141303419363537)) (node (node (lf 12684861595) (lf 15705112682) (lf 12684861595) (lf 12684861595)) (lf 106115288703129) (lf 123709890977949) (lf 572024230805094462)) (node (lf 99517145063587) (lf 69823350956091) (lf 7248609381) (lf 3211553))) (node (node (node (lf 1417361) (lf 12215001142) (lf 1417361) (lf 1417361)) (lf 12684992683) (lf 1044953874296242312) (lf 139104127590573)) (node (node (lf 711652314142883974) (lf 125356405981236) (lf 711652314142883974) (lf 711652314142883974)) (lf 12685090997) (lf 1777753) (lf 1007667)) (node (node (lf 6375596055) (lf 15436824666) (lf 6375596055) (lf 6375596055)) (lf 4501284810151336230954) (lf 9298167940976811278492) (lf 141304359002337)) (node (lf 127004935774371) (lf 106115691405471) (lf 66528037642341) (lf 3277119))) (node (node (node (lf 1433735) (lf 1884305) (lf 1433735) (lf 1433735)) (lf 7449468971) (lf 15906480331) (lf 132507192090831)) (node (node (lf 7969714099905612644488) (lf 131953610063926) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 104465886920854) (lf 123709622395033) (lf 1040503)) (node (node (lf 53330676293663) (lf 136354743648356) (lf 53330676293663) (lf 53330676293663)) (lf 35738222026781) (lf 140202833862863) (lf 141303419248833)) (node (lf 3837174995301750308872) (lf 9371810785588483047582) (lf 132506789388457) (lf 3187075))) (node (node (node (lf 10403094675) (lf 116558433779736) (lf 10403094675) (lf 10403094675)) (lf 35737416622121) (lf 62128917192781) (lf 9372026984762097385646)) (node (node (lf 120407194820755) (lf 13423345728) (lf 120407194820755) (lf 120407194820755)) (lf 66524279119897) (lf 122060556427466) (lf 17249050861)) (node (node (lf 8264866511433774596240) (lf 139654620758136) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 106115557138605) (lf 436900846807679008) (lf 3326221)) (node (lf 8560118009301034107016) (lf 141300197744825) (lf 131407546245323) (lf 15301910628)))) (node (node (node (node (lf 145138219352073) (lf 15704580202) (lf 145138219352073) (lf 145138219352073)) (lf 1417261) (lf 1026932878649892996) (lf 132507057873069)) (node (node (lf 7822230220957683957892) (lf 128654135607336) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3691421747) (lf 121510599237829) (lf 132507057660081)) (node (node (lf 12684861589) (lf 17047289982) (lf 12684861589) (lf 12684861589)) (lf 136902151184537) (lf 139103053766861) (lf 4686022498755334094910)) (node (lf 125905692598437) (lf 69823350956079) (lf 7248584740) (lf 3309861))) (node (node (node (lf 1679493) (lf 12886089792) (lf 1679493) (lf 1679493)) (lf 15906250925) (lf 129206509478091) (lf 9298240007368015970476)) (node (node (lf 1253401) (lf 136351522422836) (lf 1253401) (lf 1253401)) (lf 34638307680279) (lf 8120967257) (lf 2040021)) (node (node (lf 12819112095) (lf 16913219674) (lf 12819112095) (lf 12819112095)) (lf 105016045559979) (lf 6510338139) (lf 141304358969537)) (node (lf 100617059360931) (lf 140200686117047) (lf 132506789404901) (lf 3342673))) (node (node (node (lf 1695919) (lf 16107315312) (lf 1695919) (lf 1695919)) (lf 11879702699) (lf 14832738501) (lf 132507192058031)) (node (node (lf 7969822190145161560200) (lf 105565599039546) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 31339772813337) (lf 1117015867454554264) (lf 17249018089)) (node (node (lf 53330676293657) (lf 16108011632) (lf 53330676293657) (lf 53330676293657)) (lf 35738221977629) (lf 1144037465621479630) (lf 9482761497348356702400)) (node (lf 101716705222823) (lf 35738356228145) (lf 132506789159081) (lf 1089553))) (node (node (node (lf 29139004497941) (lf 15436283928) (lf 29139004497941) (lf 29139004497941)) (lf 62126769446953) (lf 123709085573325) (lf 62129856716849)) (node (node (lf 981871590655615122) (lf 125357211287616) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524279021593) (lf 122060489179290) (lf 141304224522429)) (node (lf 11208532131) (lf 139101174472861) (lf 141302345490653) (lf 3260687)) (node (lf 1342104577880981547) (lf 106115557171377) (lf 130857723322538) (lf 16644087928))))))
set_option maxRecDepth 524288 in
private def p2438096 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe161c38041070929261848a47837a07d24ebc37f13ad291632f8a43838216aa520c309059d28fe23180470a56190251ec45f084528ee48c88930b72244a51cc65f0d5d28de01b803900e619043584a35827a052420849b58a4226d2519c46f08ce1aba518c66109061aba517c3bf0e5928b618d817301b928ae26b8590933f197c4cf4a298b9216aa513c2950819289637587b6944706ac2d94a218a7e15d250fc1ab058128761d389fe943709441f44a19891a194c3534a178a861ede36c839d0e310ec602683b10efe1f343db4a1581f601ea4efc31513bd1e0e144840a8ecb01343b28782942719fc2bb4a118a7e13a2507c0fb09fd283607d834e941718b40234a098c621ac24fbc63113ed281e1df89e0940b0ecc1684a03837a16aa500c3c9069127fe2a189fd8dae1c624fdc66f0e5127e6136806093ef18cc02347918fae1e424fac14d07ad1dee02680e90ef61e4e3ec879293e70dac1a449f185a2100c1a449ef86f60c0420749ed852a104a4f5c371069127a631b804693cf196c39549e5877226524f1c5410e31278618082d093bf0a5420a49dd8c8a16aa4edc353066d276628884f893af0df402349cf8fa61e8a4e5c65b0d5d271e37786b8938b084c30249c38c1217c24d8c1b70b9e16ba4cfc65d00c1267636887168ec31d844a386e9129a253c4cf899d0e521ccc39a894b12921b0c4a189af8c1226824cec761128e1bbc49989af01f61ba44a78819109e271c1e5899f129a1fd439586fb133926be3b089470dd2253c40c884f0dde24cc4e383cb133e253439586fb0691269e22b84fc933f1d844a386e9129e269c40c884f0dde24cc4cf89c6934f269c3b089470dd2253c3778933109e20644d889af137b11bc27b49b18ec2251c374894f136219bc4a249b18ec2251c374894f129a1cb437d8761128e1bbc499884f10320d1c1a4826b01f201824d7c3cd079601824d3c761128e253437789330a3e213c3fa8521008e0dcc40c89a7068e0d2410380fb0015269e3b089470dde24cc42786e9129e20641e683cb00c2271c374894f129a251433789bc931f19843cbc7350e511dbe43d808311691d8e28084968ec325343b789230ec6253c3b086c312851dbe362894c8ec725344d789a70422084c105884f10321fd437589b11266110c220800b00c2011c07d852113a91d864278819134e08444d7820b0fea25344c78375008e10fc030812708aa11241b888b506d623f419f8351092a17ec35b86b3109a272c39887330a7a052c4bd89c5096a0abc15680850106063c019876d0ede1d843b187790f161e5c056816307ce0e64026498f892a25344d389af0bf2270c383873312f6263a4e1c495129a269c4d785fb0422213c40c8501139e0f34030846d13861ca24e7c9a7135e253428084950bf61cac4e1c73312f6125a4c7c94d134e26bc1088213109e20643fa89cb1386273c47e898f12921cd44a786eb1266110c005806101f627561a489d3829a13e24e8c0fb09f1273e4e5894d134e26bc1088213109e20643fa8739129e1bac49984430016018407d89cd876e0d224e5c9a7135e17ec2fc894d0e0e0cfc4d8872b129d263e4a689a70cf60f6c4e189cb068a0e3c10986b70d6620643fa86c70d7622d44a5875d05e20f24467800b0586263c24e49cb934e26bc2fd8211109e20641a4894d0d761d74398814708da01824e1c6fb129926de05482c2935f269c108820b109e20643fa89af136e253c375894d126603e407980611336011c2fe851f08e213da4dbc94d134e26bc1a289b713961caa4dec6f90e5126be40c884f138626f427f89330dd6253c4a68349079a26bc39489cb8dee17f24dec9c3134e082c4de89330dd6253c4a689c90bfa181c310861b1286252435d89a1129527263938348937b213c3fa84fd129a26f429080469387270c4a649c78aba156c03049c39386253c42787f5137626dc2fe49c585b20b6c16888ce9387269c1a1820b109e1fd4375894d12660dd402389bd8a3e13f24dac51f008d269e4d3834d1032213c4da894f137a26bc2ff87f5137625324e0c3cb069d26f64da894f134e0f341a749bb86ea266a4dac9a7109e1fd44a689b5069a26c64a68375136126d6301899b06ea0d324d3c84f10321fd44da8117134e03e44dc89af129e26c44a6899b0c0526e62ff8605048a115c02349a7936a045c42787f5134e26e24dac84f0fea26d407789ba936b213c3fa89b501e626ee1a389bb134e17fa4dac9bd12961fd440c86b70d6624cc375894f129a002c1a3838f13760f241dc85ff119e23f4303861b0c420b9c4a489430b6e0b044da8598937f09b40c249bd8d7625324ddc145109e20643fa827100c219ac237894f0c061bac4a6893301e6266a4dcc9330dd6253c2ff89b78cca25124dac1ab1367061c0c249b1909e1fd4375894d12660dcc2208046935f19b43358060935b1dec4d5c03313531d8c3b749a7933625324d2c5b70b31268e3998728934316dc2cb499f8ce225124cec347041a002a4cdc6290c4e011a4ccc443132f156c27b499586ca0d224c9c6d9074e1c5a4c8c77b0099263e051807d00f5263618780dc931706f42d7498985e2231a4c3c8c7130b0bec4464983897e24424c0c97f118e0bc4454497f85c20b9c456497d92c225442db895e92f725ec25d84bf124525ee49684b91295) (ReplayFast.packedGroup 6 0xd1a5b0c739125d2d7e2e8892696bb050c1a44b5b924625ec5054b598c8a16a25abc4870b152d561b5892e96a72d141a44af78a822bda5a8c213068d2d3e1a48b4508152d3603b834896970d445a4c18705592d1e0d581ec968b04ec0898176968700840b984d701b92d0649684b712f6130c43b802114592cfe18482cf037a249a59ec4b70982248c48687550bc21b9a59dc36506d2027a59cc72b0e5a11c40a58060966f1d5c24686ae9417150c25a463b869e0d1c08b89b88c5f18bc50546398c72011431d4b35837a0b3a599c5b9156d2cc615183a706712cbe4c98717165b0e5c4634b2b8db61b5c46e4b298dae2592593c1c305ad2c961d78b238a9e1c62297c26b042d14b6297852d008d2c86294852b008d2c7e281854115850fce20183f3059d2c76021804507052c6e1de80b305a12c661518b1787220b024fcc01913f12c5633183cb0e552c4e1e8872c96230a8414f88c4961f208c0304b0d8e621ca41dc875e96171ba438a4aa5954a14dc28a851b108e25ec3b14b09809a02b43bf87cd0f1d2c1e15082ac960b0f2416b4b03853e26da57fc27f0d112a9642b803500722a9435d8afe954b2a94039806d1086135421c4b018cca1ca257fc6bf0a752bf603c8aae95f70e3c2084af38dd21c5a573c3a715ce0e444358739107d2bbe32285fe95d70c6c205453980f20d2229bc57b00e601bc01a80390a02212c29b8af30a6614e45758aee95f31cd432d872895ef1bac38a4af580e601b421c4af38d8a219a577caef10d52bc60db85aa95df15245644aeb8e6e1642530c3970e2d14de2808537108e12dc24b477d8efa013229bca61109600d401c85330a6e2a845754a6380e601c42da8a6295d72bbc435882b109e12dc2bd85010a7e2aec2ba883702be2baa577c501109e2bb6375854109cd2bae574883e94df0bfc537882e95d31ce45174ae780e201bc1c78391082620fa572c0fb155d2b8e304859895c302a4062457b8af6219a56fc53d15752b7605184b495b70f243954ad98d9a20ca2bdc57b00a6013c28d85250ac12b5e33b85fc94ab01c4037873914a92b5614f82ac9587132c5614ad3831a167255ac6e915692b463228714959f181c2cb4acd81060ac2565c4c914b52b2637584e68af715ec423884f0a022b02555c07300da00e43f08aaa958312e424b457b908e14042bd8ac110c62b1e25d8496958b06341594abb8db62aea561c15f0ae92b06039806d00721f8442184390bb2108c2194abf8da62af625d84b4957702a425a4ab98cca215a55bc27f0d092ad6323871495531ba45544a6f80e201b416c82eb14dd2ace0e185b29563070c2d74aaf888e13fa556c07100da16d42dd81f7105d2aae21184349553191c36b8a88954f136c4214a91853e2a42552c5cd10852a8e0de88569543134c4214a9f8c1e165a54ec6f115370a8c35c4a99815220aa52cc2d9058e0b141ce829f14b12a5e0ac807f018926b64d6804c952b01cc0388039006e196c4e586410d552a4e115822507d52a4605482c4951f0a7c1614a8d82ae0e6c1f44a5d80e201bc17882e114ba20fa545c07f055d29e61a983e694b320cc18a883e94a712dc4338a53107e296453c8856950b0bc41508353055929e635d88630d86214c42d8a850b6a16dc42f86bb10c6272c43586d10dd201cc0388a790dee1d2c355884f0c8a2a262a1871494f31ba403980710d621abc30386450be226740fc838f072e29e24e5c07300e21cd44e54a858d86214c36288470d8e20cc35d88630da60bc4038806d0b3a061c0c68a83105e2a140f88a878ba2210a542c051006e06ac0db81bd042e20dc160838f072229e61a3883a94b3219c36388330d76218c42d86c310a61b1442384b700e601c437d870314b21b4c53c886b0dd21ae442b8a830b32182442f8a7b0d612a0e154849c94f329e442b4a818a06125a53cc8670d76218c363883314a620fc37d87030d86214c52c8037006a0e0c42d807100da29e414f883707921cac322865b10be1824342859904fe210c0c3882f0ba206f40f84a7990ce1aec43186c70d86214c5298037006a0e0c37d870314b21b4c382885b00a600e44e3884b14f20d0453fc44709f929f62e885a894f31cac32d885f14e718242cb4a5390ce1b1442386c310a61b1c41986bb10c6216c52983510e0a1bec1b5883b0de20a84539886b14ef1b4435c476d8eda00ca539c6f114e629dc3954a73854201c40378a73071e29e252cc07300e216d42db8a5894e70a84378807100de0ce40708a7314f3104c16c82af055a020c0c6882b063620ba539c3bf0e4e20dc27c86d5138e212a529c85b10ce29cc52986c70d7629e2529c6e90de2294c4354a799066218c038806f14f229f420a87390e9a21ac323885e94fb1914039807107ee29dc435864710ae217c3578a7b8b92210a53cc38f1066218c4ce886b14ef0ee41df883b106e0a8453ac6d50d7129ce361885300e201bc20887390e9a21ac42f86e90c12191c2f74a71905e292442b4a6f83ea06f441b4a6d877e29ae0de8a4094d312dc42184d714cf20ac532c0830939298e4e5885694c313344214a5f89ae210a52eca55106d296e041849a94b31ac442f4a578b6e217a52ac3bf0825294e1dc883a94a3020c1574a4f809a193c3c087c90f9d29361cb871a94971ad4041818d05e60ac21c3c4530845)) (q (ReplayFast.packedGroup 6 0x1e763e9879c8f1b1f4c3c647898fa61e223b5c7d30ed51ea63ec87c28f4f1f643d4479b8fb21e6a3c3c7d90f0d1bd63eb86f48f171f5c3d3477f8fae1e2a37ac7d50de91dde3ed86f4809b1dfc02640338eee00ca3b8c77100651dce3b9803297130bac5c44b8f8de2139a5c6c6d709692bde3688af694b31b6452c49a98db226a2592c6d916492a5e1778a96949b1bb45264a3780e228da50ec6ed143927c61e489f096d70c845b54b7386162c6a531c73514c5297616c8a5c850701a4141416180ce05820b1c06702c5264e3768992850301a4140447980d611e223dc06b08f52d4e11a8b72947b01c45a94421802628f2013c0130841005600a8026891f01cc247449380e6124a248c0730921026e007809a813b003c04e409f801e027a14cc07105310a5e0388296853b01c414e417580de05d20bdc06f02f5008e00a802282fb01bc0be4025802a00920bbc06f02ed02de00b80b68177005c05d40b9802e02e20e5c0190395071e00c81c6817b005c05e441d80261072050c00f01410a6e038829a835300440d4417980de05e20e6c0190399072600c81c88847004c211441f8026107a212c0130849069e00881a6834700440d141a5802206925a2c06f16892e2e2298446870f004c1c34b898daa02a41638b87835616c25bec4c315752d8e0c8859896a708cc14d4b3f82be0bbc1f34b3d824614ec4cfc0450719135601080dc8037006c40a8847076a0edc03084d5124e2cf414a899f0b961abc241890c967b24ac00d83b311960ee449886d9102a211c1da83b700c20e3c59e892d16a6248c4978b3f0db20e3c42387f10c8a191c4948b6312422de637585490e312da62c7858902e613825a9c92b124e006c1d988cb077224c436c8815108e0ed41db8061125e2d4c1c788470fe21c5c57986eb125224843338b6296a7211c3f886450c8e24a45b189210dd62d4a5b1c4430bfa18144cd83450a4213f25aac16d08292d4e1c789fe969b11c423486ae96831aa423586b0967f267438e8af30dd614f449489210886145427b44d589aa2d344914a35888613da26ac01b124e0ecc46583b912620e3c26a890c8e93110c33385fc89ab1b642e88b5900ff150c38e401b921a2d5400d85b5124e2d4c03f81df0b5d01fe4238b79124e1d2400d85b509aa24b459f88cb16fa2d4c16c831b10ee0c544588b41102a211c32d8653133e24c44948a350dd201fa5a9c8470e92103400d85b509aa24b414a8b41925616dc5b4892489ab0c7420786e716c613545a947498e921d344974749969a1d2203fc92d0daa0f6c0e78845168202a425a854f00fe0eb44ce4b6183b216ba3a4c749125a006c49585b7124a2d843618758970b008406f4b838bf213f25c0c113081d27760d589dc96ff06ec2d64b7d8c8a2de25bdc13b06912de600d85b50b52249a5b6c1470691006e00d890c96bf122c2c74b5d8c3a187c0234b5b84160d1a5a7c239042d2d2623a857695bf097412d82c093530ebc3e4c5470e311dd601987c90ee91de6090858a82cb1aa422e86ae81930504209401b967e232c1ed81cf108a006c16c831d06360c54496887711621b5414f89a915be24c426180a905860eb41d78abb00ff150c026877f0ef21f343eb87990ece007c06380c900fe05925a1c17108212b7e2618adf0e5926a600d831d125a2cfc46586d506362d3a3d7c281006626a43d74b39849e0934160453984220d1a00dc53910ee006c59f88cb0db61b2c45882df01520a7c5b645398fe214e40108b3f1196006c36588b1053e176c40a88470d7a24b41708b4305120a3c59c8b4902da059c023806108322d2e23e84349693103c5b8835100fa0aba5a1c40d169607da3d1c7d30f4606ba00dc9250a722cfc46586db108e1fc45a188770152006c13a8295051e24ac59e89270ba22de44988b5b16b21a14497860706d62c843834b3d8d7624ba00dcb3f11962d0c43b80a90a721b6c206841306a20d940a888b1053e0b7c00d892d09860ab41628b5d030e2d1a00dcb3f119621dc206836511620b7c209815106a202a42f08b3d1692006c0644b43924a14e459f88cb0db62d7c13a8295051224ac5b18b39124e17445bc89311686103c1b2836b0d9d2de639586450cca1a1459dc60912512ce629c8b6300422cfc46586db102a211c3f880a3167224c45ad84d702e6037c59d840e96c7178426d86e696bf008429c8b3f11961fc4206835106ca22c414f8b63125a0b84156818716bd2d8e2f08b6296bf2d7c0fb4b778f2a2dd63eb877900992dce0c081a696e3008406a4b6d96da0b123c0c7c90f0201325b6c1ab16d92dbe0c1834696db176c5b64539967e232c36d87490a722d3e43b80a916c224c45ad8b4d8e9e24ba29cc539169e2d7c2038409102a1fc401080d516da249c0db8b4d00152db62d7892696d7008426d80dc96930a7c5a481f6969f2d3c5b4c6c3125d2d3e5aa892516be14e459f88cb081605445a7892d16822d740fb8b67830e16725a1c815108e2d0c0b3892300c2150c55a892916cb199c2d44b4f96be211c3f8875516c62d3a5aec01b004221dc05482eb019114e65b28407102a2cfc29c8b5d01792d9640a8b3f16ca24ba59dc07516752d961b5840b0a7204f405e47498e9224ba5b1c02103ee07d43608b62967b1fc459e86c110ee00840fb81f516c705fc0d38241046a) (q (ReplayFast.packedGroup 6 0x1f5a670c0030002337e2e687d699bb12e455d4cdb88da13f266cc00f001a059c05980d499af306c06b4cd5828a0f4a669c6db136d334609f872c999f05040bc46258c4a188c0234ccd808601043204ccb869208dc1a7425384a607fa664c349069a09a45a74cc784fe16f43434cc58b72165a661c3c9068d33063b086f311cd32fe3b088e6997b13e427f812308aa011a65dc2c304b20b1265cc1bd062207ca65bc021086d32d60038016996705cc06f4bfb85ea2fea658c6530b5532be2458592995b0a4c3564a8b8d8a2a2a655c3370403088c1004ca98b6e226a653c18f0b3132960518abc994708f414c4ca184f20f9264fc1730b1932761778a50993716e464cc18d15c5300e55d888082670d4c1508a85066e0ce40c781331805325e03e849c93d301ac034868687531bb41d48c868c6b18d44f44c9580ca0634428457b992a01bc039857b0b25325603780730b21324e04184bd093932462828496991f0bd41768906991b0d4c5f84c8b8b8616a2602c18d1809322663988ac990f192c38b4c8585f2057c1f44c838efa1e3405684b49903114c20f4c7f8316166263ec2a10de21ae263dc15d021e15d25bbcb7702c531e615082f314a131de0358bb898eb2f8c632857698e70e5c638c6ed0e3131be05a82d098db0e5c47b4c6b8b9a16a2634c35317d1319e63384f697ab142c61d41618aea15cc095816108ee2f52633c14709f931965bb816098c715dc225857498c307142d940c78146031a62fc11500ee026a545c6c912b1095e1508339066e04cc12b435b85420d6c5454c5d83f217fa62dc88710ea1d344414c5981d20cea62bc451091d31560af83e698a720cc00280070fb531465e08718989f04e44c84c4d800e1f4a625c0071011312623d8576988f1dfc0564c4596ea1e12621c2930d6131061d483ab132130ee042849a985330a446188c118761b144584c3b918230ec35d88be987f22ec32388bc987b02040654c3b8dda22d444589ff118220c41d583a90d8622dc61d818b183d30ee46086c317be22da61cc79301d130de4a48647128d30a66148c2f12f130d65fa87ca9867060c10a4c2f8dda2f22614cbc90dda30bc6144c318d86256a617c6ed114e1b0c4ad8bb715a52cfe1a98b3e985b242c1c888dc985706341584c298d7625da032c06500d2075a613c25104b6074a60fc4c5183d30961a88c2381c20ce2610c99117ea126260fc99117ea125a60ec5010935306e26d87ee983325543238952982f240c3238904982b08242ff4c1381560b0a608c353181f055c1f34c0d85420d6c605c085055d30260a08410980f001400c4c058c26166a3e7c7cf0cf6193a601c2010f4e2642600c6c512612ffe30984770d052ff638386070b352fee0c68b068ef706342cd425784ae1dea5fcc46d17152fde32985a897eb142c28489aa97df0bd41508bee8f97131c52d46178c2e00cc3e54bf390aa26b25f8c27f07c92fbe1ac818983120ab25f6c1b103a9205613f881497d72d6438a4be984fe0bb41f245d98b82176448a4be78b8216a25f2c5bf0b5108c61d583a9135907ee0c5835504f607ec1184be380d6019c2bb4be1831a2f7e2dd859c9097212c00280070f852f762818ac097972f2c0734bdb9502253a118c61104612f6637686f312812f5e0b08bd58ee61e625e9c6bb127d2f462848496979f14fc4594bcd86a22c1a5e5c79313212f2615086b8978f2f1c17d82f111152f1e44882f511592f165e282e905ea22a25e2c88b05c2223240ec35310392f0e37686eb11c92f065e085430a9224ca5e0c94f0a7e25025cfc2a305812cb65968b9e977f08143004bbd88d210e25ddc2130c752ee623b89ac976f256c2dd88a6976b05040bb4bb384d609bc0c24bb1838216ca5d7c21316ba17fa5d6cb5d0bf92eae02f846d0c0a206410a4ba98b9216a25d3c14b01752e961cb83a7118d2cb638c856316592e8e2b188d7156a23525d0c14701f92e7e46f87b711892e762cb87d48ac71b641d387188abf158c02e855e9737016402a85649727052c05b4b5397262d4a5ccc14b01792e5e2dc85bd12ad00560368014972b21e405488cc972712fc261887a903f15ec28c881e97230a6411f8b63846617fa405c4bf10152d4e4a584c1110928f600780130961209e45a84bf117d209602180fc904700642d948218bfa2064321481f89de147440c8046903b0a84176881b831a0ab240cc5fd0472181240ac15f05f20faa409c29f16c5002e3fe800a90231fc440a480f8fda2042406c7e910192006400881290171fd440748098ffe202a403c803101120163fd88068fe71fbc40247db8fce1f6a3ecc7e30fb11f5e3fc87d68fab1fdc3ea47d38fca1f4a3e6c7eb0f991f0e3f987c28fc30ecc4f940618fc201823dcc7e10f71205e0088b528fbb097c51e4015801a0052011c00d004500960068024803b019400e401f80ca007a030c7dd00c1001e0038060800b0014030400b9042002a40ac81500152046408800a901b20340054813904a002a407c8190015202e411800a9013209c0054807903e002a402c81300151f6e405800a8fb3201c00547d7903a002a3eac81b00151f4e404800a8f9b203c00547c3902e002a3dcc8050015015e02b800a80ab015400540198032002a02cc0590015005e00b800a80671ee4019404d8f9a01323b9c7cd0ee5) (ReplayFast.packedGroup 6 0x1fb416d803b001e003416180a31abe035a2d8c7e90db60f743f1829f07f21fb416d800f001a0e6459c8cbb07d2028c6ad403f8fd21b6c001800110120fe43f682db053e34743f8803f0b620e640d682c08b630fe43f687e905b60a7c52887f50312304c6ba418986ba062201fca511a3a13743f887e90db61fd40018001101212fc1fc87ed05b6306c3e6829f0fca16c41cc82c1035634443fc8801007e14f457c45b18fca0fe43f687e905b60a7c52887f5000600044048d1d0fe2304c3e18d731ae900fe2e8803f0b620f346844d758fbe307a6b9c35d055a089611283e48f87294468e84dd0fea000c0008809097e1fc41c78d7109661f5c01fc7f500260034001803f0002174421a84750ae6140c40087c31ae615742ad8d0916fe01826b9c73115f219bc2494d7187f21fb43f482db053e1b6c52887f5097e1f7c25a8c4f092e1f7c2b68bf506ba35be54982ac9a3b0f7468e4d6d8d8a0e326afc15102f204fc53cc13b14f1346e1af815d07cd306e1ee87e30006000460d88111a36357a60dcc1b1abf0fe4152803d00760cac1c187ed06a61fa41c883dd1abe1f8a60dc3dd0fc6306c1fc87ed0fd20b6c1a98b070db60e44609829f14a21fd43ef8003000220241f282251672307a67fc03d000600041a782170cca1f5a53cc3f90fda1fa416d800300020f9c53c835119fd35ae2e585aa9ad30d24399838c9acf08441a74d098cde34226b2c2670bfd358e13883d6938308444e04d61800600044004a518006000452888009abf0b6c007800d1aaa035c6aec15107cd294635d8a509a1b085c1a64a5187ba1f8c6868a5098271b6c14f82db0736304a605c35f1815356e0a880d69ab31e8c3be4a7985b60e4453c4d578c8e2bca6aac7e90db60a7c1fc87ed05b6000c00080a3017a050c1618149072233fe1a487cc94a3000c0008a510fee33f6361880094a30a941fc83dd0fc629441918d510006000440485950d9e33f46aa859c99fb000c0008cff0ffa33f43f94d559aa21fc42b48d550ffa1fbc67ec013001a177c67e4d55800600043eb87e90db612ec14f86b9031e1f7c00180010b2e18243098805092e127404287730f8a143437588030fe634de3328a7c94a3003c006800101b6037c09e80bc87bb0004001880107f21fb43f482db00060004697880914a21b143f88083099234dc1ee8ae09a6f1fa414f83f90fda0b6c00180011a5e202436a89b694a30a7c001800114a234da6a9c4c90935354600080031a9f1b144004d4d8a7e2df26a5c26b069d34be00180011a5d0fe6001800107f234bc3ff4a5b897a296a673c6bf102133863f18ce10fdd32ce26c8cb299c3136c6708ce699cb0a7c16f808318550fe61fc8ce499c7338c3f34d4984ce16aa6a3c1c70b5535160e385b28ff719142d943f9800600041fc8801000600043e98be10ff5350e36c83af058604dc38c4d41853e1ae2052c6d9075e02941614d3f8ba21f5a1fcc003000220041fc87d90d8a34ec3f84c1d8fe2020c2648c1c9a7b1504375871909d20e3c07083489a77020c264849c9a730d8469ac7730f6533fe2db87fb8d861fda1fcc00300020c6c69d800b1a6a0dac3f482e1053e00f401d800f001a004469c80d502ce1fec1fc828906920d1c10b80610d8603fc22187f70b6e33fc0f98d3d0fad33fe13a8013001a000c00081e1039a199c2fe86070d1211d467f47fb800634d41b587e90ff6200c36c800d002207b40fb81ab05820e3c1a38267039a34f62e887ee9a7734d41b5800d0006004414a8cf5144e07b42e583b50399289e3a68a269a731fec4018d3506d61fa4170829f0db2000405182c3071e0d240a180bc9a6b1fa43fd8d350fd534de36288109a6b200c37682a30db21ae2697c6bb1001337660d87e299670c7c5c7c00f001a32ca3fdc0030002200466e8d2f0e7214f400180010d8a1cac3f883b907820f0c3f580610ab6155c5d587c30fea1fec2818b8e9a67003c00683f107da0352697ccdd1a5d0fd61fa858c9a6302ac25a4d2f80060004697872899bb3374672c7e700060004671c6c7100133763f48ce30006000466e880905c20a7c1e1803b001e003401f8ce50fc6059c698872d0ab215740a580d506361f4c40086c30d8a1fdc29985bb031a1664156860706a21c1a698c003000234ba672c0030002337440483c319ca1cb4697c7391001339629e8b7c99bb0f0c00180010e7e1cb429e8559029605043fa8ce50fb21afc66e87f099cb003c006831f01a9338e671800100063392671c0030002338a696c3b91a570dac1a34d2986ca0d1a693c265053134960de85b298230e546084d238dda0eac3e44d2185ee294268fc4bb093534763f18d1b89a61fba68cc3e902120f9268bc7370e51112e22584969a2b344c1f3810b020e126a689c111021a126a688c1ab007a00340088249035a0a6c3f287f90ba207c2687c68707c215e2686c4d70fdd342e2a9872c9a1319c40304d07831e0d741564d05875a2b7c4ce4d03842217fa680c39d058129863768a6099ff10d43f94cf5801a004467a4cfd891a10ea67dc5bb0ef533e62ab898e99a3333c668817899ef12ec4044cf5852a07da679c03d001a00440f981f704c20a6a678c27f03a533be25e8aba99db037c06d813d02f133ae37687ea99d3186c2fe4ce78026003421b4ce58ce21f5a671c0610cde)))) (q (q (ReplayFast.packedGroup 6 0xe0008019002e0a7c150880d160a1f32000c00d0006000401e8d2f19ed00f600684b70002000c4088a3d014e202401e880a814f00040018ce6807f19a4681400d8006000401f800d09661f8c189880914a21fdc18287db061e029a3f8c6650b651fbe332872a896712cc6b047ed8e6a1caa3f2c5bb0b2d12ce3f284b28fd7186c3f4c6530bf91f9e0a180b68fcb00040018a651a9e20423efc54915691f66347858e8d03172c501427b8b8e2fda053cbe10fa501861ae818f056500f600180010a4a200201dcb490865004e053854b0969004613d818b03a5003e00781c8801b0034001800110021b1c3ed801310061aec40486d10fbe000c000800d0d7620240098803002200fc01e83b3140a1f841b58347059e050c133803b168a103c205874d0fd20a62009c03f077e2ba4009814b05a100ee00080030fb21b1c3ed87ef0076133453287f080771b44006800100061f643f7803f0d0200ec3a7800300021b1c3ed803f0776018424085890a4a3072340c03f0a7a1a041c783b319d61c62340c03f000200ee05b82d080231fbc006803f19b2004c5c78010802700fc1df8ae90e720b3c395826f19e900463fa800d007e200c3f38cdd05a1003e1378d64801b1fbc3f68003000234bc40487fd001e002c67987d30026003421a8475198e19142d487f8801f1ffc3f587ed0006000400787db06a60a8452887f71aa21fc4340803f0fe6329400882d1059e207415787e5010606e466887e280231fac3f680030002003c3ed83530ffa34bc4048a510fee1a040068011071e2fec3f281f704ea0f92007c03d0076003c00882b90d8e0e22652c7fd0026003424184348fff1fbc6a88d2f0ffa000c00088090da61fc401f8013001e003421a8437091a120c26f87ff0fea035405180b3194a282c030853d1006198c1e2873099c3152425a4cdd8146282a668c0b300c11ff6001800119c633443fe800300021fcc2e487d699a31a0400180011a5e16d452887f70fda00fc33d8cd10fa617940c6827f193220740e988050f9a06ac16783c7078a018433385b299a319ec00180010fae00fc01e800d0022334266bc27918ed32e639a872c996714fc25a47ff807e00ec0698179027e0b423f3c803007e0ecc3f586ed19ba1fd2340c00300021f9c3ff86c10fb632cc40186810fb20bcc66b4681807e0b64001800119c2203c1df82cf0e7e336465c872b000634243404cf588e20182670c00300021b0467087da9967000c00087e70ffe1b043ed8cb30fda33861768cd799721f92659ccd70fce1ffc01f83b30fd61c2400180010d821f6c65c87d305e61f8c36b8cb31851335e00180010fce1ffc36087db19ae1f4c1798ce099af000400182d919ad282e36b8a0a9973000400187d7007e003400885cf1971337601f838f077e27fc4014cd7807e2cd43eb47e78006000466b87fd0fae0b6401f800d00221f9c3f682fb0fca172c0de81f28fcf0b6401f8cdd07760ef4030865d0fce1f942e58cf48fcf00fc16c800f00220bd417f87e70fc616cc15c82cd1a65337601f82d90006000466e4cd785b200fc00180010ff2335c66ecb350fa60bd46714cd78cf6335c16c803f001e000c0008011071e0efc1d988030fd61b4437687170c8a16cc16681bd0fa60bd417f87e70fc634cc15c4cd785b200fc01e800d00221fb417d87e519a306f459a829b03d92e3e26b8b8e983713dc23885fc94f319ac2ad8730825b04b4097871894a3000c0008cfc8537098c14d47e9837a1f5a3efcc2f0fd51f0e39886930e591c1613681c88d0309bc0e442598e860efc395424d84b209341f245b1810e1272259c6c70fcd0fe634083ea807f000c000803f19c50f762628496807f0f743f483f90fda00fc401839d0f850f7625985b107f21fb43f4803f10060e7452886db07ba1f8c14f82db0076003c00682c3014603540a88a7902f112ce52887f5007e200c2a183f90fda1fa41ce86db054a1c143ef83230e3a19143f784b30ff207ac2d647df87ba3372382c03f10060fe43f687e9073a1b6c372c29f05b6287a2d8c3f90fda1fa401f8803073a1b6c14f82db143e1b9409f83dd0fc60034007814901aa016c1fc87ed14a21fa436d803f10060e743fa8543007a16c414b81eb0e3a19142d687f88b631b9409f83dd0fc60034007814901ae16c406a46e587f2294401f83dd0fc600ec007800d000205e405e83d701ae0354131826d0b631fbc259c3f907ba1f8c152800d0006000400884db064634fc0f8403f94a20f743f182a507f2003c00680030002306c3e6803f09661b941e685b08dcb0fe41528a510002000c60d87cd007e12cc1ee87e3001e003438280d70dca0352382c70500b600040018c1b0f9a2e640a18cff0e611c161fc82a514a200040018c1b0f9a00fc25983dd0fc6003c00685b1817a335a259c03d007605e409f813b1ad2334201fc0010006306c3e68a5107ba1f8c1fc82a5007a00ec007800d007e1f0c1c784b3102216c406b8179027635b41a445b1807e000400184b3102228f41fc82a5007a00ec6aa8705071912ce0008003101200fc3e185b11ae200040018c1b0f9a0fe43f68a510fea20243f484bf05b600fc3e1838f0b62304c1ee87e3053e1f7c01d800f001a028c06b84b302a205e409d8575069226441a88d6f17e91f0e3f486db14a20f743f1829f07f2) (ReplayFast.packedGroup 6 0xafc09a825d054235ea3dccaa710c61b4442380c3109e150c55e80a30e12014c027856500a20c84629807f107e01bc03680350dda1ba43dc88671076216c0048213154a0dac04f834701aa0c6c1fb882f0e0e2a863038cfa94ef2a9c53b88628f73014402780530dda1bac433883b10962a9427c80fb0f7129c65508d548ed30c84553886300fe20fc2ca80370b6a16ec417831b1b062ab2268caa710c601fc41f807100da16d42dd8a7086431b1c43341d589a201cc0368d6c80ff01fc0ea864510ae31ac42141d583aa215a113c22705050756061884f10c60c8403f86451532018c2a184bf1aca217c32581d502be0bf456185770cfe19f41f583e902220e846c38bb883ab210c6aa80c3109e12fc2a1832100fe191454c80631056134c4238b4708ee16a42d985d1035620bc17d827f002207544d58769003935966aa807f0c8a0f6c3848a7b1aca294a54cc5b50b762a626c1cd83034d01fe36b83210186213c3848051009e014c03f838f072e20ec55388630a8612fc5c6856515ee028c433884b154a13e407d87b9164e215a6c5c1c303520612553c6bb10cd282e25c8a0a86430c845534d898c2a1db26c3c22b0b310c8642b88670c8a1aec41b80c310ce2a94190882f05c60e741ed870900a2013c02988631b0e217c3ae827f07ca0d4438386070d8e33ec6294d87864220bc433807300e2014402780530d8e314c67d860714f61aaa6c2c6471665360e038806d03ee05fc0fa4d8183ee07d40bf81a69aff013c01a8d7f0012084c07e4d7f80a200dc3dc80fb042935f62a08a249acb030c03980710d5e1aac30d875a954f20dc36c839d00ff030c03f884e864320dc19080c3109e1b64431839d00fe191442b82e70db2030c4278a170d6e288c68043219afa211c41b80c3109e150c25c8321157620aa190c321154e35926bec84300e601b426885e1087135ee03183b0994b1c645b3c13509692ae6037806d006a037c06e8075013d0b1e17382c694cf018c52fc2791949214e0c1834e8af71b0443140c38186219a29bcab90e61030e06181338d8a211a061c57b00de14dc039874710c61cdc3a580c30a7a162c52f857b0e9e20fc3a3886300a60144027874b0e6e030c435854910961b0c4298b670da201bc29b80730a7a162c25b885f0266298441d837114ce314a429c57b0e8e218c3a5885f0d86214c30389a09aef17144c54a6984fe0faa2bdc051009e014c36286c7108e314c534857a83cb16cc2d481e50bd12d9e29b8051009e014c5b3884b1aee14f4383874b018535de29b886b00e601bc2c7874b0a92030a5b3c53710d61b444298051009e014c6aa87070b061d2c3a780c314a6217c41f813309f216dc530883b01f61ee410985ff068e19dc1eb81c316ce0612099c06f0a6e01cc29e858b10a6294c2f5874f107e018c028804f00a6191438587130c9617fc36384f918a604cc41d80fb1aed030e43580c31af31b0c42945378a2a14da54cca03105d26de38c86b7136d030e3a7883f0da23554061883705ce0e743db86b70586297c54c40c390be16dc6aa85950e9e20fc0618a5f10861b442668847157a028c1c786dd05ae0b4442b81bd0d8e0ca2061c4b70da21b7442f871d0c8a12d442b85a90b6606ac0de882f0bd20bec13f84d707d20754061882a9aef084c3dc4ae38b6e2b8a1fcc3f90aed35d616b81e505a135c60d581f09adf03ec1a647bd8f7a11ea6b6c5cd087135a607d84fc9acb01bc036804f1abd35861d6864b0e3935566aa88429abf037c06e8075017935566aa8af510ae214c2e8882f0b6a16740c688671ab71b1c4194d5590ae01cc03685c3087135461d98d51022a26526a8c6cb00820ecc18082b9059e0d1c1a481830226068c0ec840a9a9f0a543544ce38b8a338a69fc37f133534ce30485ee8e0b0b4c38282d09a5f084c3014d1d86da0dbc0234d118eca1f424dfc5f7048626fc31d4d09849e321a5e5c4630246011a098c11301fd041627684e7026204145e54d03891a13342c44cff8b962dfa67ec3c30e5933de39c8cf58ce233ce1e0872a99d720dc00380051019339e38b812d04a2264258bc90911e62c5c46d4ce38b96190a66ec48d0eae164a66dc5c917ed33661d38993058219145114cd199b613e265ec4b9168d32d614f82db058111de23b850900792d1e0ae850b0ae9298e08f809a87db0e3c038806d006e00d430386090e0e216c363835110662974531883b07060a8458383ed077e061c0c68837105e1b545a382c094c70d0419f84f90e4e17fa52bca6314ad329613e89ac986b0d441f54c1d90ae294c603c6650b5100060008cbc9777000465a4635800218d2312c0010c492ebe0008c06975b00045d74b9b80022eea02bc00100ad2e3e0008bac903f000440f40558002015200bc001002d016600080588033000400c48238002208a296c0010a5918be000862e96430004590463b800218ea5aec00116b928fe0008a3e93ef00044fb49d78002275a4dac0011369011e0008046937300044dc499b8002266a4ddc0011375032e041815f00c2032c61a8769003d2d2632285ee94a3174442b4a3d8dd6152438a480b8ba216ba401c6d30d711ffe26980d68ffb114c22247f980022e6a3fbc23504291fd6262849a8fc704740bb44b385c22b52053c54f07421c7201ec5430ae5003618483b31669)) (q (ReplayFast.packedGroup 6 0xe0c29b880b114514de40e895687071b4c1e488f1120e207403f43218da61b6c061830712c225d41898907059e0c8403f431980f21f9a189c03519ee0efc39c8ae905a20b3c395814b038619bc5d743078da61b6c061830712ea246c36986c7117e1b0c4ab831306320c2c48383210792207447843218da61b0c4ab86c7117e258419087350dee1bec4b78b97070512660d587f0870720744788349193225a401f86650e6217f40a3846d06210c864ab872b0fde196c4b4896f172e326218cc6c7117e1b1449686c312ae292c44243138da62584451807f10150c4601a8005000e208a183c6d30db6030c35e86bf0d760c1c188831312b224bc46088a50347292c443413382960b5a061c8db0d76236203fc8a3037a2582037c03513f1018e0038bae80c324bc5058978806b219c01a8d7880a70e9c5cf405185b62b52027c3c9059d00e60518a0a806f0e7465a403590ce1aec43186d300fe21ac0318867007220ac18c8061106e0c8436286f71572294c01a8051006e0b441698723079201ba01ac06300fe21ac4338863063200e441583210d8a2ae452980c3109e211c26286fb00c220dc5528051009e00d402980a3016232cc55e884b0a7a13e407e8d7f198501ce2b6849680e312fc659406f986617fa030c86700c2356a036c1810345018603f886b00c6219c39c883f0e6a217c030882f04fe218c1738073031a32640e9885b03560e0a030c8671ab601fc435806310ce1ce441f8071035614dc43182e7063200e4415806f00da0a7c16280a301ba0354529807d0bd60184099407180da01c418c84988a6f01fc435806310ce1ce441f886305ce0c64038806d15ce0a8c16081ab093329dc0fa431980fe21ac03188670e7220fc01c882b00de01b4028804f00a60b6429b883b0daa20dc15183910586028c3dc882f0632314c1a982af00fa126406b47b9839e1b1c19146d5807220ac028804f00a60c141878c53103a20ba29bc2d910c601cc03f886b00c6219c39c883f0e6a217c01c882b00a2013c02986d5106e0c1418783c918a620bc0c6827f1932074c42d81ab05ae028c3628847157a14f429b46d590ce1b546ad47779a6a0d8a36ac2bb00fe21ac03188670e720a9419186d51086294457a46d580fe21ac03188670e720aec15283230933210c03f886b14a230721f6c2130bfd01ce431807f10d616542da85b710ae217c5fb8a9480c7218c03f886b00c616d42db8a5700e5018e031886687071fc442b406390c601440278053154a210c3638c53070620bc0c686c5108e018c1f6883709660d445fe43ed807220ac03f886b06162952031c05300a2013c629849910be01fc4358c9910b620fc031881d106e20ec1e487ef10ad0e0e363803910560fb418d830f106e04cc031c07f10d6014c028804f18a62974061884f0932217c36a829f107e2a940318037006a13146058acf0e0e0d441c184b30656063c2cb86090c261db424b86b90a061bd2030cc0b0186213c262807f00c6018424d85090a061dd43bb86b887db01fc435805300a2013c3638c5314ba0fb43dc86c51065272e0da82ce906700e44158ab9019e2a8c16947b980fa014c028804f18a601c40368035106e0a7c158818703ee07b42e886c5039a002404f43ed80a6014402786c718a6030c4278aa5007220ac037806d16e2037c05184b70da612d4659853d0a8a212c1f680bd00f213e21f6c07f10d62974061884f0932217c5528a550e521cb441f8645071e0fb45ff86851a36299a2bdc31909a602645c2449980fe21ac42b8a7b139500e601c885680e701cc42f443387ce0fac127828283ab0ee4395407380fe21ac2ca807300e21abc32a8a36807302fc42181d5093200e4061807300da137c21940398b2a00e42114499908617340ea8595155507564218051009e014c0ea88630932216c2bd87b9037a20bc2dd86cd18a6063403f886b00e601c464c859910be181c32d85c90d5515ee41988370db615ec5488ad889330754431883300fe21ac028804f00a619943668c5305ee126441b86db1521126642187b9153206f424c41d583aa210a419c83310851946688865094530efc520483383561ee63b4886300fe21ac268885f0b6619944d7885a8af70b7c175857b10651da62e685ae89a3196c514407f8b2a01c40368051009e014c55388630da20c84629807f0b6a16ec2688769105e215c41b882b14de0a7c3dc82ad06a202a416182c5071e0e9c0d5883b03e2205c1a347b980fe1da441584d1106e2a9c43185bb105e16d4038806d030e2ab40f881ab0152296203fc05300a2013c1908c5300fe1266569882e80ff030c4278aa710c61b4424c87b91056014c028804f0642314c17b8d230542073c031885700fe20dc1d38993173e2b7c6ac407f80fe20fc038806d150e292224cc83b10ce014c028804f0642314c3dc882b00fe20fc038806f06d629c441b8bb908221d3442f8499010604ca24cc13300a60144027832118a60a7c55388630f7220ac17b82b1031e0294061884f09961b440318c1f053e35843258b390d0e15ac24c4bb980a60144027832118a60a7c553886305ee1b44038806d071e0b040d586c5108e2b340c381f114ef29444214a7180e201bc18483b308151ee6538884700a60144027832118a62a9c43186d10186213c03f8543157a1ee44ff871514ee) (q (ReplayFast.packedGroup 6 0x8926d0c3451771367e32b8659000936762fe860304d6195c6264d9b92a216ec44e4d3f92b216ec4524035806a34fa5e5c0351795000601a80008c6b00d431a4625806a18925d6c03517592e6e01a8b9a971f00d45c74007806a001a002c035000914b601a852c8c5f00d43174b21806a2c8231dc0350c752d7601a8b5c947f00d451f49f7806a27da4ebc03513ad26d601a89b4804700d40114025806a0092023c035008d26e601a89b8933700d44cd49bb806a26ea6cccd951b2f256435d89569b2b1b0c35e89749b2700d41a38349041603cc0234d918b9219742d64d8f80c616b26c6c0350a3a14640234d878482069a625c03518952c3e01a855b0aba2c3a6c1c72b10c60b5a6bfc973073a24126bdc58d0b22116c2484d1d806a34726bcc0350b9a10d421884db00451f6601a899b0bfd1a3634687d8989b00d46264d6d8232209a5b6c14d16d935960048423008a069a293c0350a46149c0234d618a3213f26adc39d0e3935564bc8bbb8dd624fa10ac6030bfa09ac10a47cd806a001c00287cc977309a410a4ab9806a1104023851701da13e253dc6710e61209e0a18a7a8da3274c55c846f11821b0c45b86c511622b6445f882711861b441c788310f7212ec459844311761ba4579864d0e3227fc45c86470a9e22d42d985a9117a26443a58bbb035616d42e588ad178e2a7c4458d15002226aa55ccd55104e230c5dc88bd1572191432385fd11752ae66ad88b311822b6445f882711861b441c7871d1572150c28a88b4977322e44e9865d1771355641388c3071e355401a88c10e022b6445f882711861b441c784f709fa14f438c86ed0dd222ac45d80f313352ae656c88bf104e230c368838f133a1c74375853d1571356e41388c3071e1ee26aac7b9116534d62df85aa93a7274c4574aad8d8a2302555c5c30b55274e4e98aad116a209c461838f0f7222cc1388c53155623040a2851509f1274e4608aad116a209c461838f0f7222cc56c88bf0da214544e98d35117617fc1348c531556331269acaf31172191c45e85c9091a1d2c35349d3806a209c461838f0f7222cc55688b50a2a2b6445f86d10dee274c45d86e915e61c64323853d117a13e424689f70226163a4e9c0350e06209c461838f0f7222cc55688b50a2a266c69a86ed1156274c6804d35904e230c1c787b911662ab445a851515b222fc36887190a7a22e427c81451a2301bc2d94d0181e60d32556c82711860e3c3dc88b315b222fc368854313fe1c7437686e90c8a230445588bb1a02274c2ff86050e062ab41a649d384d20d144e98c529a0300d438089b519ff082c2ff48678bbe219a670c2eb115133660a68cc5828a13e2555c14d1555326645b86c31181209e4138c990ab622cc2ab88b511821b145ee88b09933209c0a6872700de16cc45c48279172230441388ad0e720f0c1e087290cde314a413c8c10d8622dc56c88bf15f222f4413866514eb26bc45d482791821b0c45b8af9117a209c53a88bb15b226bc45f4a7595b222fc46087290df21bdc2ff826918a605141e683d109f222ac45488b305461bcc53a482791822be445e86c511620e3c33787290dee1cdc45a8827193222ec3a48a811165326656c88bf0d8a22c436188b70b6e0f6c4188609115e16a42d985d103562f1c445827f00222ccc1f4864902ae307a413cad9104d31ae01084de98cb12641604c578cc21ca2619c5df0d6130761498414980b22e45ddc03515b222fc3688bb90cbe194c32e88bb18a61ba40b58bbb05261a4434d8b210e0e163c1b583ff165e22ac54d88a897772ee432f865d18a605ac45785c9091a1ac43818701082205342c74bb98b5217244574baf806a1aa4353829309162c844eb87069757052403d4ba388ce315a5bcc0af00a92cc637086df0b110c361868b2f829605341684af584660a5a573c1b914812b6636086bb11812b560db81f2957b07142d54ab989ee22ca556c03501f603cc07c84430882314c02387db041e26fc2ff8271176609041a349bf806a110407980fb008e26fc02b4aab8aa2314a553c53d15692a9645582a311512a8e22a8446953323a40c6888e952b13fc27b811901f92a1e020853a94f701e407e4a77806a00145dd4a718d76258a537ca6709fe13dc08c845b0a75299e2338451092529761c384ff09ee046422f853a94b300d4108863a94af047c1c64a55879e2942529c66b0e512946336872a946f09c433949f9806a001c0028800936f10dc21c8459084521ae01081f690cf00840fa486384de018e01a806290b70a8c42d485f8c123312427c2a5109d20be16f882e8a6b184465345318a62010c29a416197c6058242dc6d919b1215e36d89b6909f1c2461448478dda2e8a421c06718c920fe3768b2e90771b4438a48378db23582419c6d91a0120be36d8b02905712f4009418985da0622407c5b918091fde2388baa8fcf197c67f47b98dae2de237dc6d719c1158e37685628dab1bb4598453784ce30ca190c1810fed0c4e01a8007000a1f5a183c035000e001440741a38db61b4c061830706261aec4b18321006a1aec36088c10d7e24bc35e895905a20b3c59a81c50386229429b866f175e02cc0d145378e560e0e36f85a886430f4448e85cd0b5219bc03785ae86270c1c36986db018625844ba86c30d8e255c45f891b0626241c19083c911e2) (ReplayFast.packedGroup 6 0x20942e989f8904b001441284229d1714f4742ce8d1d013a0e3a686ac95173a0c35d805b070e3a0c27b8e851d2214f4131826d04e2017c212838f1d1616cc5454e9392d229cc4b74e919d221bb437488ec9d2323d4378896c9d1f3a3438c8e749d1b1b4c36b89769d171ab43a585649d0b0f043928b1d8e0e1b1c58e84229d070e1c27b8e831d0939e62e68e789cdb01dc7364e8992ca2ca438c8e8791e61bc44b54e858b6a38fa741c02704c609c421286ad0b9217741c7872512c21b4c72a853d1d031c644bc4e7791e62304484881d1149109621384590849086622c841e8397072c66c8219000d39c613f88fe951725843698e70936739dc4ac45a38da61b6446c421984d209b410c85b5030a061c2ce8a8a8433072c10c89b30b4639ec73f800701f2053427d8b8b0882084c20e85ff0b86175433b4e7f84da39f610681849cf70f2c1e68006936708640e5838709ee05346ec8007176226ca73ccb2b1caa1c644b24e7792d618244b849b3829a001c106806f136539d66c589769ce70d0427e4e718e32362e4ad896d135e25ca4d9c9b31b1508662d082189cd31bb44794e6784e209a42ff421988460e1c02182189cab39544bc4e578db2234a728c7570d59392e25d89309b1716d47254219843233460a6814509f508660048e508397072c72b8e671cd210ac213841b0432110c2fe8dd909ed086602e805f07b20f540048cd101fa39b402081130d8a086436686d11b1639cc2a88e709ce700242c58e71965225e473781b506122e1405b82d29cdf213c4794d8b8ba2362a736c11501f939a62d08e689307260c48d4e6b985223aa734c05d0396002420f804301fa3342733ce570ab6266427b843d0d8a399c20d86cd0d7e230471985b50bbe256456988a49ccf168420f4e578b42395a732c58907fa162a731c07d124e2584730c4bb0939397e49588bd14ca220a72ec3bf1b85396e61488e09cb31b4c4b04e57839601741c380090846010c728c0fd09f9174e2ad84fa83d70e1c27e41cb8b42072c0f585d30bba107c229899709ee14f469786c50b8e2ca42ee838f123e395438c45d9831a227a2e9c1cb0d8a07ac1c785d31ca214f42368d2f12f239542ec85cb16521c622ecc1cb0d8a39442368d2f03d6174c2a889791caa11a4238853d071e17641d98b2b0e313956374896a8bb31b1402f85d9008a107c729c5c912c539460f581cb09ee10f420f85c91c9f1b144b14e4d9c8e1c62725c59d12a1174e2da8997087a107c2e485df0d9a1d6c46041cb83d6072c2ee85d3004d072e2d081eb0b6a108c1c38027008a11642e485df00be13f427b83450aa2156c23881cb030a061c0d486c70b3a25620e5c1cb0766176436386d10eb7227456989508bb30a5c3ad86ac83d707ac35f85d89c9325e42a1894c9c8f150c4a24e4592e6150c4a445d983d617640f580270b9a29c271fc97112d629cc4ac41eb8b4207ac71f843d083e110c3628e451c5a2582722c5d10d9a25c44ba896b12b22304452860919f5390e2a1894a9c8322844aa896f19f622f271fc1eb0d8a34bc7194e3d929e12fc4bb4c5b836e16ca0f5c1eb08460e1c0138043085610b462d4e3b8a86250a62dcd2f001213dc27e8551068225ec71c8e330d8e1c1c04f86d10eba0ff41fb83db01be299462d4e39924a24a449589af125938d664d889498b7316c4408885135e21f20f5c55b1c6a07ac35e855b1c6a07ac35f855b070e13da71bce3710ee13044914e37897212f443d4e3589ee10f471341eb8b4207ac1a08cd083d707ac2ad84f708de1ca2719ce2d12e938c636986db11b138be71488be83d7156c1dc83c900ba00243af84f7087a119c1c3841f19a2133436684af085a0d14079858b017a011c0ba80db064607ac0f482469c5b25c44b58e2b935e2562714c8bd117626bc45b4e278d8a38962d084229c470dd40234e2181e6047c1a64e1f8fe20c4a70ec04708822e3a70dc14902860d3a70cc14300f202f270bc043008a0e2a70ac4c9092d201e0038806995f1d5c6574e13851238461dd84129c1f0a542e581f49c1b33445c584fc9c17065c56a4a2b891a28aa704c6650e6137960db8de49c0f16a42d985c5038d38160ce82b89c0717142d54e0185f62fc26ffc387086937f6046807a9bf70f442ac87309bf3051c1a78b6d046e085a6fbc5030f9537d633187ec88671ec42194df383720b5a6f5c30f1bd537c62e88dec9bdf155c68b4ded8cde16b26f5c3d11bd302cc16a4d6b8cb635aa6f3c8630b5d37962e285ae9bc716cc32e865f000d37861848db89bbf0ecc1a44ddd837a172c2d74ddb84c61ab2403c005100d3766238814d04e2001a61ec1591879375e1de806f06020eec53b82d29bab19a43338a769ba7197432f8a769ba31abc353823f052d373e32d87430e5d37361818b349b97046c0ba4dc9860636e26e3c35718ed3716337867114ed370e3af87289b83005406e4dbf87921cc255cc555157136f63268b749b770c2c5024db9837a0b4a1bcc6a30d3a091a1bbc37906ee011a6dbc4f909ee03cc220804698ab0bf462a4b5b86e62d6a6dacdb510ea0b9c4384db585fa0bac4634db38de21bbc4724db1951a31da6d7c27f1909083e10780069b5b19c43954dab872e0cda6d4c36906ce011a6d3c37506e6011a6d2c66f0b65368e1d982ce949f293c4ce42258456))))) (q (q (q (ReplayFast.packedGroup 6 0x319c2fe8d9f1741394e46f839d11891fb632a87ec99a305ac66e4b1d841e17fa3f4ccd108021fa476285df008601142298ee709fa2e84588c00904291fa62008e530fd11b5607680f70daa011a552c4f71dee13f23f4cc810fd2179a36acc1500a9109e5888aa4884b251c77189fe880339ac0e585b5084a3b8477a842b084e17242ef86c508460e1c02184fd104e038477c874b0b261c1c58e81730d8e0d4420082d112ca301436a88f111b20e9c75946d5978a39cc58386d511a206344464ef9884a3bd42e48e6b1cb2177c2da86c7185239ca77bc1471cd93bd62128ed98d8a009a757c4f71cb71b141c344259ca639ac7578e5b1db2072c20f80431dea3a3429e891f1dd2109277ac5511716155477a85e709fa209c6f98eda9deb13f44138edb1de7071416b4e5b9cd6394c0138ef10d9a3a3472d4ef18b96258a774c8f3074e236a757ce6b1dd23b9c2ef8eaf0eae3b647774eaf9d5e2972777c42b084e1622774cee91db213dc27c8ee71716114c23383870856177c02e805f1a06162c3668113070a011c07e8009034a08741bc4eed91d20e5c47f4eeb81ee0012774cee714ba177c7358eaf8d9a3aba773cc81083e117c27b4ee591e60e5c4844ee391da0e5c4814ed3831a2302735c1cb1da63b8436287c31bea0e1c2ae855b1cd53b8628d84209dbf0a343564edd8ab615744fc4edb800a03f276cc51108413b5e0318a7705ad3b4e0e58ed312c53b5639a891c9da716d42e485cb0cb6009c39587350d9a2564768c8a515a62302767c39111fd3b36479894d1212230459f88869d97257c323895c941f283c02c4ec984d2098c1234d0d878a34320f5c1eb1c713a4e4d7892883d707ac5638e929d8f082c3014ec58bae177c20f4ea9829a3aa2761c8c111b620bc4434ec19cce082c2ff8603088619da75fc14914ed072e2d081ca9d7b30a447a4ebb8a2e011a75cc92f15822532756c05d1d593ade25d8eb591c624c461788b09d67236445f882f11093ac626184bb10ed334625484208397072c2548cd09bb709c46ed4eaf9d1a30a44794ead80be0f62755c4bf129931564a6890918aa221a754c05d028a2e2c27f4cd18842072a1fac2931d0507ae24b8924839716840f586c519b20fd40e58ea91d463ab251ac53d0e31072e0f58cd907ea072c4e886c500ae01644fc41eb87ea07ac1c38603068a13f2427c0050fe50fd62d083f4900f28d400243f583d633443628ea9039607ac6688cd91d561b3435f84a50da20fd475687f700090fd61ec83d509ee110c746806f0f9a29dc40382d306120fd44274ead83962002755cea903d633644cc806f1c3d3aa673381ea99a30e1c6688ea718360e1c7354ea784e217f20f5c5a103d53a966b487d68d47274435184f69d4700142368d689d4322e474fcc2f11d53a7617088c89d371b4c2d189769d3319d418849fd93fa23ca742c4bb121930fe61f88c287eb0fdc1fa441d88a6107273cc8f312f225d44608e658da630ba726c8f112ee30bc45f4a8b91e625e44fecc2f11812626150835306710b2e06b82cb01bd086602f83d283d7072c1c781eb19b2086470680fb0d8a1a8c27b8989076a0ecc1dc8b2b1caa14f43fc85510e32201a4c4c1eb0432072c70680fb0d4613dc3628cd9131227f402b83d693fb0f2c54549898a7a0e3c1e283c91caa1fe42a889fd100d1a8e02c8b8a843307ac36281eb0d46262410c8e4d0a7a0e3c35f8e649cdf2a644554e659d0e3a12726ce4d1cca10ac73c4e6589ee2e2c2338e649c9b3a1c1c78e6f165239344bc4e6f9cde173473c4e6f9d1a1d1c27b8c810ba21b3461445dd98521d1a10cc9890d4633642ee87571cde0f6413882630d5a109c10c4e8991ba0b844614e6f8bba26243518e8703d633641c783bb0d7e3a2429e85511cde201a744c1eb131217743ab8d031cf1177635181eb071e177429e8e871d1214f42e38e849cdf3a3438c45dd9cde177473c4e6f92f23a3436686d109ee39bc2ef8c809cf3320427b4e7391d2337e4558a990b3926260f586bf19b21a8c1ea89890a7a0e3c74684249313017c5c584f68e0b01e405b46a383d638340a286a30ab61c9c39285530e0a27e413186ad0d7e38ca3a3c8ed11d223c44d788ee8e0b109c22c848e8d4707ac70681cb0b6a13dc5c5845308de017c20f8059043a03c402386cd0e5238fc35185df0e8606941c2824683d7072c1c381eb0e0a13dc66f872513121d1c73c498983d60e1c38284f719be1c944c481cb1d323a6c3a78e729d3713dc66f872519a21d742a88e9a9d3307ac1c3870509ee337c39281cb0e9639e274ac1a5048d3a2e37489169cf30e1c739c4fd01f61fe266fce730e0d1c164c481eb03960e3c74a8e8b19be1c1473c4d458b9e351273cc53d1cf2009a382ce8b070e009c2e685e109fa03ec37180170e09337e4e88cdf004d3a2e74a838f1d15202674c88089d3700146258e99900a1f544d7800a9d1739547458e9793a2200274ac38719a22a2e4cb89f8931307ac1c381cb09fa25fe07d80568ba7174c46c82db120d174e4bf8988884b395474041eb870e33442128a8b0ba63a541ea81eb104a13dc29e84711d2e1aec748838f1d1d3a5e3a68e8307de1c1a74ac38719a2265c735c82509f9174e1c38cd1071e3a1c2e981eb004e209427b85511d1617342f08b290d8239aa2e9c387132e) (ReplayFast.packedGroup 6 0x3c92543c045150d3d361a4834d04d2085a7a3ccad008d3896120838c804f009c22f8f471c492e965d28c2c9e97161c2084f49882210340b983269e8f12a4013434b9b520d2a7a2c4f1199636327a1c207069d3cfe238867496532ca477a4f33868e097c2064f25851a104278fc32905a13b3e76788e89e0b22c40c688949e07028c55f4ee19e621c6276fcec50bd13b6638c820f156a35fa752c8d9073a241a696c8ff0f6e23424c3c1b904e51a8e4c382e705d222422d0c46908e21ab2107c9030f6e23520e5c2891db1009e01386bb1e3e009e2d08027041e072c3518d2d004e072c10785a10d463b8475281cb041e3b7c3514ee19a5e13d47964d2d9d2e114c74b84f51e5a0d3c1058211008e047c3eb8d2d1d453b7e27a83489d2f13f41a186029a5b052c03d47e98aba03ec4e08ea28d4716841078db7041613e407c84f70886009c0e5834713a209043eb8b9b1766001a2d0c6a30b4234b43f48e969db306cc1394e97804e168479285b50eb538be2ce818d113934b601389628eb71d6c45c46a3804e16846968e59041e1a8c0e58e2f0a7a39d476587151d1f1ba44ae4e2f9d2e081c1a3837306ce179472c8eb3036a3a3a696cd2d041e3b8407c86a3004e072c717855b12c637d40034e5f8cc61d0c76f4e2f839639ca696c20f1dc203cc07c86a3001216840138f25039616d42f285e3085610b4739853d0ab6154c003820d068e38fc1b98d2d008e05e420b809f12f61c1470c8e2f01ae3c0c72f4e9789ee13e422980f3008d3a3e72a89651d963cca406c8d5073a240a351c027041e1a8c5fc8ea49013005c00c82d905c20b544064027841e072c0138749007e202410980071cb703e41a748098b42083c79285b51012396c2e88ed89cb71f4c72d8d689013009c2d0820f007e3a5c40080fb1ad23a8c1c3814b095e01ea013c5a11012172401386c5101238e62e4891c9c6725a44a988bb113e23540c684b29013168440486c51c652e8623885b2901316841078f25039616d42118027070e010c022842b085a17446b48c6709ee027c0d48f3f101239f429e8e390aa211c471f85b315662dbc1a8836b02f20c8c06f8e2f1e0a0a7c5d089691a4222025d0ce751e0a1ba47478d7f073a2e847a0c9af11fd39f673e81c1000d3cfe2ad88091cfa169c2004f3d935e201279dc20703093ce614f8f3791ae1f6e64d888c8fa71f6c3ea8ad30fa53b4e76988a49e6b015c02c80551d3135fe6bf88d696d31d5c5b44f338e2e3cc6480839d11a53cbe1ce88c894d3259c4818a69113d3cb6109834e9e4b1b3479285a108413c962d080271e52172436385b51c7e083c7928d690d8e34bc4004f2b800e06fc73e4f298d8e258a73ece7d000d387632a8e1c9e4f17f478086769e4b16841c34f23838a0b3a790caa51c1a2e2c02e8e6c9e3b30bc45c4ad79e02306c56b420f841e3c7478fc9630b82173435f80269e3b1aec1074f1b92a22274480881d1171342e39e8d0a9e3302cc53b420f8b42083a066c2cf019a0b5a636cc6d11c1213e003884e9e2f018c53b82d49e1b3c1c38c4847908e3c344764f1591da30bc45d4f1380f2005a788cc2911cd30b661688f49e1f175448a4e439c8625da786cab511dd306e2218c1a9e17150c4734f0991860bc44854f0792020e5c47546d59dee155436a84f89def110c2a884f69dc313e427e855b17153ac645a8a6510f512f6758892d097a22125c0c11717013abe5f1884c9ce31034208831b168938a624e810f092d389e34288259ce2226a200c3111762208a107c20f1dc2100402e8c671716110471344018802083c3628824962301d400b48259dc2108c1c38043008a13f458880fc8bbb0a8c4694401841e3b8420081cb1d5e14f42ee85530aa22e2c27e86c5104a17943828e28904b14f421188250086209c7798e299d1a39d442387468bbb083c7708eaf0a7a10040e585dd0bc61794215842d0d8a108c1c3804309fa2a947148e591d223bda714c82701fa1b1429e855b1db61b1c3828d650d8e109c72c897b1e0e1ce4144872b04de07b418d87471c52397e061892d19de2212714ce5f1c513c1e2138e5912f605e471780d70e8e258472fce5f1e0e3a4e74989249e0f1ae453286f11101177610786c50bb93c1646888d511b226bc46b45dd9e0a083c20080270ba23a3436385dc9e0b083c7708eaf0802156c5c584fd154a1b142118027104a010c215842d0ba233dc413817901ae1b1c7178f0512ae25a44518c9b12dd3c164bd8f039cbe3c0c4928a6510f93c0e4d7892914ca2202780c5fd04d6180a77fc2670b653bf617082f710e13bee474899311a13be6475856311a52efe3368bbe9dcf2c7402b4ed7925e230453288869d6706540c24e798ffe036c18d81788dab016c33b86d48e4319b410285fe842b03dc02a420f9d6608544b185d10e92083c640841f1dce17f46b080430cd2051c76d42159d6610042f2820f0396085439086cd1cf11c863a487ef0aba1c843f885ff04ce0c4210aceb30802179410781cb0d9a382473c420f8e9210842118387008a180c633820f04291c163828ed69def39d477acecb0e291c160dc82cf05ae0c3c3824ec58ce206ec2d94eb3880238ca739c7311b3e13da735c4bb124d367e2378b8a9743255c42f88a28fd3177c76c44018fd23b8420086c508460e1c02184f709fa)) (q (ReplayFast.packedGroup 6 0x177c76a803a860f00ec18387ed0e6a0f2c33b43079e521b3a001c03b000619543a185e51f7a315c39582858782178a001cf2900761954142800312c626d43f685ff19b23ef45dc40039e520a142f380270076000c39a8fa5136a3f1a001cf29050a00ec32a875b1c3a03cc183855b100e00ec4c683070fd215742ad8bc70caa1c941a885ff0422314c62687d50006206a4c6cfbd079a3cb2392c03b060e156c2ae8725068e08444fc475b8076195475d8b3d0eb6205e62b88079ed61caa3adc03b0eb6010c70e475b8076011c07983070e4a364a183c03b0f863dac22184fe850b00ec32a8041182a1f5c142873518ae1ca4395855d060e13bc383823713710c1e7538c53060e00143e68d9d103a1f52142c03b0fae195460a81a5070a0a1462b87290e561574764875a850b00ec1428a870fae0e1432a8c15034a0de41028edd0f86200466288068faf00ec32a8cfe8eb700144004677879a315c18945e58786157439745e3800a1f5a217c07d1a3d10ae3928da109fd0a1632a85530e821ca201dc9651eca254401d896083d3266c29089bb03d100ee142875b0076257c4d7895c8077009c01d8f2912c63d943ad85e3117210bc2f284410855179672c8e9f1b4e364c7338cd918360c4a217c87f0a02146c565892688573e7423e8f2683db299c249846b0bf907761058d6e807700ec4b0416184ce060c0e6403b9eca1d6c2f285e312c607740f68e59007625743748e471de900ee0f6894512be0c6c1ed80bf007612dc21784d30856249c72384b502c2028c33b899b02da1b5664b8b708cef0c6c7ce89d7183619dc77c82d316e601bc6ba46779b263d4c1db8312807707b44a2831b0042391c7e78f9b096a028c06e815100750586280851b136a249c10f85431416347c2ba810702c107b618d80210a2a1d3c0b984d7145a3d542a885551abe384c53b41dd8eb60774765895f12ba1ba469941dd92c2258c0ee87030eb607741a881ed1e52258c72c84e50d8a2b5c2208da710aa240445c89271e0e23ac17886ed05420abc0428a6104ae1c620eec1ed1e52258c3ad81dd0eba1c1c4cd81e9120222e478388eb0cee0bc41a98d5c83d303cc5c18d0083bb07b479489631eca1d6c2f185e51cb2077414281e88cef240445c8f0711d60bc41a982a10dda0abc03e8c2302490a1630385b50b2d07a60f4816f0086135c0108ef70daa0a1448088b915de23aa142c0431f96364c53b898d07ad07a64cd8ef715ae110402386d5050a091c0fc820b040a314c3e68dab060d07767b2875b0bca258c79481ed0bc6135c010881703ba07a433b816f01be01f47108901117223ac17883531f7d19de72c899b18361f6432286771ea63f420f6cf2912c639644da81ed06e63a823eec90105e222e20f6cfd30eb6258c4da86290a423d942f185e500423ca472c8e231d820a147dc82470fba07b41878f808fbb1d6c4b185151eca179472c801904ce07340588d75071e391c38e42858c521f7414287d90c0611bc33b4ec18c8a240445c87d911d607e46d5c6ed06a60a846d54e23936a18a428f8ec11c452bbe376839706a60a845774fd38eb6258c4da86290a423ca47b285e51cb2205c0ee81e904821f64301864508de13cc33b834d1fa3399c1678f809f5f20647d74fcf897e25123e3c0330f8e14327e6c2e1151d3e7e10981849ce30dac1da8e710691066e103819b06f1046e08d8f9e981305346044fcb9a0203cc134c26906913e7e7cf861b008e1c1c08b84f8823718cc3838373008213e411b811b1e9e17fc34a86590b1e162476d816909c13f26004809c9f8f369c3834fc58dda23827e1c35305e20f927e0c8e7054222d27dfc2a1055d322664488aa9f3f122c7cf4fbd9e9e001c32c8b1c9f771d5c4ef4fb9832a08241234fb7863605cc20a4fb59d7636da697c4411a5d3ece2208121008d2eae7ad8bab00091d6e3ad85df1229031604080c49f6303e46658f709f5f36346db4f1b9e3623aa0ebc01d03ad3eb66d48d929f57019c03483e88eb73d942da89630d8e1d6a7d4c0070fa93e9e0028c4c9f4b186c22084890a3e1192711cd9316b6388a757c7bb08f521167578845098a21327a3cb5d1e8d32fe3768cbe9f3f18740138f9e9f47113c2cb4fa18416011a7cfc61d0882144c2324175936a36da08dc61b0a2a1d2c24687071eaa162408d84d709f213dc09d844113ae05d27cec44108c93e6e2da8acf004d3e664d58777181e2642036c23500d93e5e5fa815d0af128ae3ab817314553e561b587069f270d7c1f34f9189ae3e3e09d811302e93e362888d029f17028c4f04f899bae0b427c3ca6111d53e164718a6111f13e0e2f789169f0320fc4754f7f8a7a2afa7bec0b1002d3dee08c84fe9d3b3a744574f7991620b844654aef866e1c5c0fc8aee9eef0bd417f886e9eeb36a46ef4f738bf20d321b3c36704720d1a752cea512ed3dc66c684f89edf03cc1c64f6d81e629fa751cea313a13dae1e58f69879a0c4a62bc55b18ad3d9e1a484f10f853d9636189629ec70f1c1e280069ec30d3c13980f9000d3d7e02b884e9ebb0b641674f5b81f62744665834909fe363475d812308aa14ea7acc0f90003332c0004f5786ce2dbc79d400180020d227aac58f085e1632625c00518953d4e73385389d77144c75d4f519cce196452c4f4f8886195c2fe4f25876a) (q (ReplayFast.packedGroup 6 0x36da7b0cf61068e0d3c11e8f6ea05b097c1a350239ac6408c1eb4d8592f225644b88909114a36144b5502b9926220a814c555203d409e5068056a04b08e4803834ca047098c3575021825a0f9a80fc0f91eb63cb402a501d87721cb280dc0430082190a80cc8591359405e42889ac8c7f118c31f5015851606e40fa426984d20d32809c6b10d4e099414b4493887210dc22c8492a02325ac460897119362292065c4c70195403e3048b32a01b0b6c171888a9e6f22a479b88d4a0173e6c45e4a8f85b62a3a804c2410351401e122838ca00b09144d3500384823d4a37fc6ff1b4e11046b45001941625927f6c44309f93fae7f68feb06253fb60bd80071cf63fb24d3c6431ece269a7ffc043008218fa7fec17b14f23fb41894b0580c629dc5828cea885710ac3024ffb9996085a7fcc27f114d3fde1cc827907d13fd62ae8ff3879a1cb20adc50b02b615d27cbc68704f23fbc2a389911f2e297a7f7cfef0aed3fc60ab85769fdf1c741f0868682f705ec07d89c09fdb03e47968feb8aba2a8a7f4ca871ecd3f9e1e5866d14b13f962218657138a01627f1cb6d1996295c03d4fe18e321c541c7864517353f7e14f88d29fbb016c07c84f909fe115459e853b069a04845d584470426015264ec6ed12f11d4e47f8c9d10f90c763a9831d052a2d342b2814d01913f6e47687cd14a30f045284fd991122aec46e4811800a20427ebc73b0cc61caa7eac4db004217845de8565029605045b54811800e20427e9cc770aed3f4653889609f9f0a3c0cf886a9f9b135c0b4858c941312245044e79804239e26c2c6091b0930163a78c04937f05344df49e38da6278a6a8c36f1aa13e66332873d0e52155c395814d1a21032e17780ca9e673eac7cc4ed98e123b625d5c0fb175539e62698e7899cf01a46734e71851239c2594c709165130163638c049d7b0ed47994df98da63af24dfc05b1bf117e62fc89be88ef12e423b468b8ab61a2a790c4ab1e41278e37589e2975f1d5c5d74d5b8db2356a053c6d7014d3f2e1788d1a9f7b1b4c7e6417b8cda05ea6aec5591ab91fa63f489d09a2f0f2c6fa43f58c660fd25d2c32b17492abe3a18aae93a7154c68b45d3854a174a09dc6cd13a504c609d8130979709145e5486b863621aa7d7c6870ade0fa2607c395181d3ea6042850b1a3d3e96033806907d53e7622b863c9327264c4674ec186a60a8464e4e219e020c84301475584321cc2373c145102d0c7e3aa84d9063e1b9a08ac2a305ca388204ec005152a3b04021845501fa13e203bc077022a02727cdc8b70c1222ea7c0c8b711162ccc4564f7b9d8213fa7b5c9291416251a6d8cdb115fd2b5e56b88869ecf118c3214f5580aa016402b86769df73bec4ad4f4f9cce0f527a3c0051f513c9e4aa89531552250a787c17f00313be61e8831285bb0b7445f4d6d89ee35b427f4215842a13e277ac3c10786312a778c8ef111e2adc46f4ed58da631f2764c8bb150a240a760c46f088d3a9e6698880946f345c28a873709ee11bc51b872c83d714040f54ea191d631f44ae4e9f95c623ba72ec90305ce23522eec6f10bba1ae210cc05d0431388e1e787308faf1ce43eb872c9c430e446694e1d8e721ca2709c6130b2d36ae4b3889f198e240a6d0c05d00b619ca6cec745145d35763a28cfc95fb01e457e84ff08aa13e2680c443103133fe72e873089df1cb413884ee99e7110c4104389937208dc1c44cc5827e052406e4c57862a065c15c4c4d9536235a611c3c10e613056147840a977f04f41684b8391e62a6c46d4aef88c613da56bc92f14b62302557c66307821cba551c3cd1eb601524c6c13b02263b6a001cf0f0005206e22a84fe902f13e455184fe8eb70bec5f78c11183d1a2e221868b1ef62662392c4431f5d066e1b6819a82371cd408d400380062582345cb5d1e9d000e01d87250e86000c1dc896306d63d9c395868b0e0d000e01d87250006205c363875b12b91f5e1e183128eb71d0c62b86d3103615743eb875b04b2179240dc7430f861ca41e1875a902f1b4c01d87250e86000c74388f30d720a8c15088db118228bc503825918ae15743318a76900f12ec497472580761c9440d855d0ab6201c3ad8816903700ec39288070f860f3462b875b0e51123e484894d11b6123c443480792c6201c2ef86c71e35201e36989630006245c3eb88eb0d8e2f2445747d78de223aa3adc663062519de76d8aae8bcb109c35c45e3879e1caa277c3d113f1123e0af8ae0860f05c42c741a58636104a0bdc3cb1736015a001c0030c36258a001c03b0caa05ec3a185e500061b140d2899913f20a163a18cf2834b00ec3a183070caa17947de86c50a2214746c68f470bc6120c27785e5050a1cba0bdc0030d8a19dc01d8f2900061c943eb875b0aba154c2ad83070caa009c24785df13f23ef40d2838500ae201c0bd8e1c900f0e1432a8ec90e55123e2f3848f0d5a0a2c189475b8a361d6a3ebc03b0e4a046a0bdc0f1012612c409284d302f51d6e2ae855b1b1a13be2778bbf13f11c9601d873512c519de001803b0fae36346db87e90aba3ef440045e38236156c24743078086011470e411b8caa1ca2001c3070006177c01d86550bc619dc08d8c570e521cac2ae8fbd0e4a1c1c2ff823717711c964da851f0522123c356411b8076154c28a811a8cef3bc400145e38006) (ReplayFast.packedGroup 6 0x16b2413cd6d088e205c02188269a93156c2ae90349a8f0f4c551c26d0b591d563738730894719bc3aa40bb81f62a8c05d89d1094601ea05cc3cd01f202e26a2c3cf1de533ce1e78dac843b087474a4c8d921222944798c8d118131be18c82d6983331bc02a4a0f8ab6110c5074bab87a61c9c3734b3d8ab627ea598c73f0aba33f23fcc5af206613fa103c66916fd06a63338cf282fb238c4628cef10e50286050817d0aba0f347ac417d814229c40be855b03521704103800507961b7c6d645c1800e19c45d84207814205f453881a90b9a081a0d4c0a102fa156c53884d90352001433883cb1a92283226cc0071cf619c472d431d879636b2103c55b1ebd05f60be80a114e20c3418e820709b2001c36f89fa89b329c42e6817d063a29c4050830d00b2213a18eca7101420c3400480fb13a2001427f866f088610f44d18d44861b0f2c53d42078352001c53880a10cde16a20d4d03114e105f60508a710e7a154c68589fb079606a40508d0b14e2154c39e89fb079639ec26c414f8b5a015c1338a0c814305f42e0855514e202842e38207063a053407c805b061a053c3298f2d1a8d053e53880a10b8205f407c814d0b8e053c371c05b0ea1028635e904102fa1704103814d01f21b8c7968a71132a15540a5805500f62db47d6811f088202846338fd50842116c6bc46e38b82081c53887f900ba1b8a543c233042d1fe60be85c100b6053407c87508b831aec538903b14e217040be420782fa29c410385c70b5e1fe4522800701f205340a7482f92120e7446d47f994e2081c2e386c10d7605f441785c70b8340d42d7c4710b51081e35d82068923191c4e14207840e05f453885af0d7a17042e7849101f205347968d84892329c40be82070d8216bc35e85c10b9e001c73e8b3d0921170681a805b01f2053479686751cb516be53886c1040e05f42d785c1150e2cf44fc80f90ff20152543ca8702fa26fc103856502f92a1e53885af0b82081c0be8a8716622cf601f86690422181427a900504d12cc62aa89f8950f05f42aa8a71040e3a645388207150e409c824846a950f099c13585b28b5f16bc103817d0aca29c4360817d105f03e481887f9829605347f147519ff60d3a2d7ca71040e05f42aa903489b30014818426584ca09842d5427b84ce09ac2d542078d7629c40be84710b52173c5f382071a1a3612103ca710d8205f42388be70aa2017c02e82070e923fa475187f8840f154402f805d0ff23a8c5438b3d042e35ba0d4c5cd109d05f60be8a710352081c2e387510cba121481986af0d4e08fc13d431f905e230a103c1a902fa0c7c5988a71063e17342da84d902fa06a460c86bb1bce1af44d98e550a263aec6d48207068e0e3c1d98b2b17561c5c48f431f82fa136453881a90d7630646f38ad91caa16bc819831f038605fc27b8ebb1eae0e3c4178b591e6920be46e882f11113cd65958716966313dc2338b3089b306a45388f350b9e05f435d86c11832136279aca7102fa06a46f386bd18321aec2d781b71b09379e53881a90d8205f460c8de714e2173c35d84d98dba13626f3ca71035240cc5074c198886199c680827b9d7613da0d4ca710352171c13d8c19148a001c6bdc0f9102d306653881a904f6171c40d903097e3082c30f85fe8923402424846e38012016c1db8675206d12460bf81810b6641241a341a997e21aec2488a710d821af440b80f9000e39f481f85cf0dbe1b8c0d482411d7a36125f8c49114e2206c79a4bab8b2e2dae60c895a8dc3326c44944d9a0223662248ca7102fa124426c85cd0d762dac7da86df0dc235ec09f80071cfa090c01f4b6ba03e40f226cc491042605f435d8a710dba3ed456c8de7071e40d41e383b701f20d341a88241030a06dc5f8449194e22dac2e6817d1ede3ed424884d9175640e44114bab93a207740028bcb007d13667da80410d821aec02d902900aa2eac09f80a10dbe13642c84b6b94e240d4538817d0d761b047da80411eb6016c81480551756052409f80a116d616ba5f8c9710186229448482db17e12dae0e38b6b12393d6e81a83c72051206e07d881b13a1267e021899e82fb29c40be85c71eb63f726a2ca870a76085c0918d6e9a1b110c686417d8d7605f453886bd207629745378a710b5e06dc8234d0d8cce2712572c46f156505f67ee805f02fa29c457283b31a1a11bc6a290329a1b283c7ee4ae594e205f47ee86bb0d82017c02e83d70d7a2b9482280fb13a22a1c59e8d0c95cb1d242218fe909ed206e40d8ae49fbb1aec538903b02fa1aec5389035076e1b047ee504984e219d22f7c6e90bdd11ae13685b282fb11ac53885c702fa3d6e32e85a882fb29c42e38f5b148a001c07c814f869e060c2d740b9817205f40a74f5b8d763d6c53885c72061411e6bc891ca08b3cd4538503b8b9a24724d8c91112322aa448b446ba0761af453890410b9a16a423590450d763d6c02c89b1084235e2822d03b14e241042e6903309ed410e45b829f11a140ee53890410b9a1aec81d903ea0831aec48e4de79eb6407c6f3503f8b5e16a41378674a0773d6c538901f207617346f3503d973619a40034de79bce100281dc401207319a44274c37986e253a72dc5ab0382060c72d8d8ea06f16cc20081831cb540d62d788630b5140ce23785a8a06300642d7502f837e00627b7c0450a26)))) (q (q (ReplayFast.packedGroup 6 0x198c62a848f079e03dc1018056891f396424747e99cf20c8c06c47059e6a081603a8663050a01d409d80fd040a12bc09d86bf079e1c145c9809b81363c7a382c4d31faa12c2257c6bf1cb21b14247ce870bc9081635f80750aba156c247896107961b1410282691996267c7ad42058276081425884d317260f2c2ae855b0d7e12bc3828f1e895f04ec03a855b0aba0814258848f0d7e396426983cb0cc61b1402b820d1ec206ac40f448f8cc61002102c20518be298c1344205812e129c2ae855b00ea1b1409d86bf01fa000c4b080571cf610dc1a88e2500423cac4ac8ed3201107064188c95105903f626881c100ad03de145898680eb38b403a85530a221b144ec899901fa03c43f480f71db619b43988d1112c503f671680750aa6276436486c50a22266407e8e1f19b2079e704896281fb016c336820501f901d636680751c5a1afc0f384af0952123c4cc8eeb09f112be0f3813b00ea105c20d8e2d0d7e156c2ae800502f619b436284af104213d403d80a31c9e34444118643047e08e413981ab037607147188975178a269a548c5bb1141269e21382c511b5208e013827b0bfd079e4118e4f1c5a079c70486651332336420048239c5a393c2ae855b0cca100208ac11511e5207e44388c111b60bdc5484721864a07ba07ec05b02f603f203ac0751c5a1b146a48962891f19b461140758d8a01d47168edd0cda207a1a0c5d3130222fa03ac0751c9d081602180410c863b9a04dc3cf1be5024e77e8ce110dd01d6366813b1c5a19941a086c50aba156c35f86c9203e3bfc27a8441204e12c403e809b012601d45da80470e420814122823f1a8a25d45a9848f0782102c13981bb064d123e4c0848e8137026c4118041134e2c72813c4a7080201ec6308ba69dff3bfc302501f9b86100270fc0631c3d135618d84d4a023010c02a80fc817704ec26980090175402646084b311b538b63648e2c82ab055463b50058ce22dfa716ce2d0d8a1afc4ba4fdd91e623041508fdc96ff17445bf4e2d8d8a38b27fdc96b11e631f44604fe38ae625327eec6d31d0e1ae27ead02f01993ed60118434973b001c7a3800b100a16dc3048b9c9b87023c26984b09847308c6e14a0f8cd6110c4e28a0e9b871b146e14fb1860a0b4264fc4cf193d3e0e1e48f829ef70a440ce81f69adf03ec40d8f7b09fe119c3558233047a35ba7c1c2bb1b7e332c331866101f22c127b7c7430e593db61bc88c09ebf242446d88c111e60e441bc4f5b8ab63db40234f57852207dc12186aa9cf7001c1068e7b068d04ee09d89148fe725644608cfb1149082607b8816827704ec10485110aa627644cc8e09028a1a2e03787f084131b2409d86650fe638243948d490d161fc42d4806f04da172c34e814507a217fc7b88209038d35266a481e78cca1ca470486bf1b1a146c68081e70ebe378e1e183109a933824332899909f2378c0a283108fe704ec332855b0aba0d043f98d491d3319943f8806f04ce1fbc34e85fe8fe7156c2ae813b0cca0d0435f8edf206904ee36487f30275351e6a387309cb701743aa45ab8e62280c39283d283370fdc4ba413b827616ac0cd86c51d321cc4322865b1cb53a6627b90331d31091e4b885b712b1076e147840b03b6091a74cc4f9028a40d274ac8a3193622fa09dc6c9027539de4b888a5156e242208ac909022a236a09dc5ab033604ec32d85cb0e521d0c73b46e780ba1b9a73bc6c50d9a315209dc13b0fe7146c48e43f792e225ac571895883cf19c453d872907821d7a09dc6bf0bd216ac0cd84f903ce1b14743813b0fe61d141fb864519033a1c4b8896b1a6625621fbc4f90e62051469283d282771b1427c80e100be29ec1c783c106f204ea0f3c5ab09ee320427c86bf0bd2066c6f186c50fe61d7c72d86450e6233fc1e183f707fa386473684b109c603540f385b29cb726cc7438f828fe717a459e872d028a00143f94de38d7e19c453d872907821b143af45ab8b5635226d2c74319e9315673b89588b571b142ad855d13f2156c2ae86bf0b561b140cd86cd12361b4c2e5865b18c216cc2138bc5035601bc3958743162d1f0e0138e0d199a03f2392c67116fd16ae6a4855b0aba16ac42746a18c121a0a2d5c6c91cb50de647989891211066e0cd866502f60d043928e09079a0c421a0c55b0aba0c420cdcda50cb63a5439487410b561f0c1e683b90d7e0c3457c83410a3a05e46c6838f1d32172c00a837909e616cc0e3818303360d34250832312360d446af8c5486f3369432d8e95061a16ac3e183cd06221ca43508472868313dc27c89d101e60d041a28311104610f46f180471e1e0de274ac55b0aba3a5428d89f91e6b0f2c7a24e958aba156c2e08da50cb60c443628b1500ae1d0c07d8d6904d2111c366899e9b4b1b242d586bf0bd23a5479a851113b2274407c87f38fe617040db8da49e6b1afc74a8f350a362c34337881b102e03e42e087f29e6b1afc74a830d09f203e43628b0d0cde27e274ac6c90aba156c42785ab1cb71afc76f45ab8d7e352474c8e5b0cb62be439487310e860e3c71885ab0d9a1b440d588db196a242272dcd491d2a396a74cc30d057636fc1e4866f1f622c1274ac30d0a22276427b80f92066213a72dc6c51a921afc586866f103635ec72d4aeb82ce2baa72dc4d90fe5379e2dd88929b0b33ec4504d7980de) (q (ReplayFast.packedGroup 6 0xa16102895d040a257c05d82058ce20a144b7820512ae0c942dc88a316fe246a102c55d0ab6081448d4325850a25a44b78a7312ad0a1603a82850d8e25aa142c02700ea0a14369853d064a24ac4778abf0de2028c6a28c4c868b288c160432580ea0a14192853d0d962afc0518d45068a1bc44d7841b91a20de61518802868b26bc4744325804e0b2e2ae855b135e2494102890c850b19c41e5872b0d8e1d7a03ac075050a2582148cc7d11d50a1603a8f650229086e0138926822b257c07bc95d017726bc4a8407580ea19c407b80bb12d225bc45f88f1120e04544ab8aab0356071471888d9072232d205dc0f700ea009c2ae855b017608162e19034827704ec4b341bf98fa23a205dc6d30176259c45e813b98fa23ba05dc53d12f6211436986711d2602ec09d88bb11561bc455f86b901463514213413b849204ec481895311da3b247d482f1031e2f444d58c11132104ee1248b7f027623a447f875b113504ee3698ae318fa2a6207bc67100ea0f2c395875f0d8603dc4b4896f117e255c08acc9b0ce22dfc45140f7879619c42ae855b01ee16d408a40f78ce201d407b88bd12aa2b4c5bf88a081ef009c4bd8075079619c42ae855b01ee045626c814e81ef009c29e8e930ce2174436984b5093a028c03e8a1517621f4a05dcb7f0173251c4a188b51936226203ac9150ce201d43af846b0e5501d603a86710b5101d63618ede804f04ec03a80270aa61d047c6402780ea1b1409d86bf0006009c32a85a912c5009e36680270d7e04ec03a80030d8a02e420d8417017603dc25484f681ef1d0c6cf8b8b090628c435382930c8102ee09d80b9082e106c01380750d8a03dc79080bb1b3e198c33084f709fe35b44c6851d1db631541048ea91eaa06fc08a81b505ad06fe01087fe817703dc36280270176081439840bb817202ec24f851d01ee3c8409d841b004e1afc36287311d5205e410d81bf0595086e10c8827043503f62418438817702e407b86c51d0e009c27c80e1017639ca07bc0b9004e01d436280f71b3e198c33084ff01f227e207bc13b0172105c35f80750d8a009c0018dbf01fa14746c684ab04e60a1410d80f70e610a166df80750d8a386405e90251add03f6013813b01721afc03a86c5000613dc5c5903312c503de1c78ec28173009c03a80f7017203f43a182850cc20a4428e851919fa19da148c0750cc213e47b7814501390a1603a82398e861ca2104c2090ced03f601380750d8a03f4398865b12c503f605c80fd0d8a08161c78ecc836706f46f641158d8a045207ec6c9027602e435f807500061b140d98c5481770e3c1bc86d08173009c03a80b90e86407205cc0f7004e1afc09d807500061b1410282850a3a36347c180bb01fa198405c89f881fb1afc09d8075004e0a1410280f70d8a09cc11c40bb80ea1b1409d80bb01f908e66c6851d000627e42418fb509060a443559007047211cc279834c850b03dc01386c509ee13e407c828508de27e2142c13b00ea1afc001802701ee13e407980f913a213dc10286c51b7e1cc44fc8e31071e1b441a28483087a01642e98047086a008c75981ab103e221458188d8840b009c35f813b00ea000c2698205079a09cc3968697086103f607e881a840b01d409d86bf000603dc362820484e70f34398420589a627e407ec483086103de35f80750d8a009c09d805f00b6198c55780f70a3a03f4711820515fa205c7368115043705e426987e8840b03f407b851900b6017c01384471529045608a88868367134c65b40fd80ea009c33183cb0e6103de0138075155e198c02d813b0d8a13e4398838f079639b425884d31d99009e3668027095203da04dc02103e1009e03a855b0aba009c0028663050a01d42ad855d004e001409d80f71c1a03c436280fd00f203845fc8aa50d7e198c66784a50366026c38241cb8cc62ea2001c5c9000506ce20b8047050e106c3ff80d91cf210b4214832318c206cc35540f78d921b3403a855b0aba009c0028663050a01d42ad855d004e001407b84f10a021afc362853d02761284256807b03962d4c5d38195000610c423a8fe28397009c07b84a10ab615740028f3500ea1b1435f866302762ea40e5420399f622320e5c003086e06fe0108c54832b071426840f780ea156c2ae8027000a198c142855b004e157400280fd0276370c03a866300121afc0ca83cf01360c6458884fd0962111c81380450912000c10d843501ee008a04dc3cf013506562ad80270aba001407e813b00ea198c5d484ae81fb01d4362813b01f635a41e58349088e122422b8e5f133d009e366855d0ab61b144fc813b01fa106c35f80750d8a198c02b80270a3a363427884ab050e080c0df8273032a36943a183c10396000c35481b38c0e1fcc4b04195999e08141928c55050e177c0d9819503dd09ce1e58f42837f0f3c0df8272804f01d4331828501fa383407080570d8a009c5c9848f0e0a1f0e1e781bf05ad1c167438f5e891f38342ae855b0d8a39ec0798e251cfa258a013c0fd1c1a04ec02b80750cc6106c362855d004e1f0c5218962840b134c5cc80d90ffe008419140278276134c03a86630aba156c36286bf079639ec079820d200e0e346678f61004e0a1c0df81b30d560c8c2148d5e81fb15742ad86c513f21b2403a8663050a04ec03a82050d7e3634362870501fa) (ReplayFast.packedGroup 6 0xe3c26e8e3112f6260405c84a9043626bc7d4829f1c66240c44f8dab05820d74192c1ad18ed07060018af909560f340f58a7d004e03dc1c784dd1c620cac4bd81c110ba25244b7890512ce255445082050b762a7c68a8325054a156e27a84f18c2213c227acf330eee09dc1f2432592aa259c45e8e411e7217b435c41c1895607ac53e838f095e07044a58969120e255c32486090d8e228c13f88d905c622fc5f4835d06be36c20e0c00315f212ac1e681eb14fa12bc01380f7071e1374718832b12f6070415284f510a223444a9894311fe226c412821b05ce19247008d1907d20c943c0856f0f6a1a24306836289eb0704152800315f212ac1e681eb14fa12bc013897b01ee0e3c26e832b135e21644a38903113e397468a8e0117a21ddc30a84f1844a16620e0c00315f212ac1e681eb14fa12bc013897b01ee0e3c26e8981038202e427888d112a623fc44d9043116e304c3248189183d13c64c0838f1c6226bc719890311aa227c45d8d1518260d7414f880f15be406226ece31125a204449488f91256232c4928ae30d8e22c47828cb5035637c20f5c4ab079a03dc0f5866f109d07ae2d4802701ee000c57c84ab0b6a17a44bd84dd03d613e226ec0fb09ba316c02c44dd879a213a26cc4af12de2a444aa44af972e32a445144ab8d86000c398866f10362be407b8d7b094912a67cd8f80894b19bc5ce8c4a83af24640eb891a81ef009c07b8a710006028402d867114f61ca41e783c10dbe351a24fc38714ce10046358430891f239c467839111f9075e2db891281ef03dc0eb896284371514698420585ce261207bc1d71cb2086c001811501ee123c1028900891f2574001890111d62ba42ee41cb8396251a10dc00303ae045407b890107961ce439641158cc61e5a07bc6c303ae257c124802712f6075c72c821b022a000c7e880f70cda388c4a2842d90aa23ac4698bd105ce0e4415182c301560b2c4c840f783ae257c0eb80f71fa104560eb811512c110a655b8cc70c1a31da08ac6c303ae05ec08a421b83ae086a200ca671bfd0b2e68a82919f56297c4d5835507c909b61aa89aa83af000c089ca7b04da19c42d9400b84fe075a001c55b0aba000c4fc86bb0aba156c00183130006156c2ae800b13f101d61508802801715742ad8005000e018c3f88805161e01d400586c3135e3d1a03ac06309a2213a001c00300ea044c538866d18c1044e001807514e20a4408987ef0e661cfc0bd890911e6236c452839105c6044c7eb8a710fde1ccc4b882910e7e05ec3608c8c8523173c1034113822629c203ac003052201d410289628523000c03a820512ea000c3368c610522000c03a8da5004e08141ed897b0cda05ec124855d0ab614f43f88ec504ce181427a840111e6253455f80a312e2236c4528abb0156221c1658dfd11810b2e5ea8bef18ee31d2148c00300ea009c49782058e72294203ac07512c6081401380751cb225ec165890105221b1c29e8fd1004e21144a28abf057609243ee88b91d82304458442cb800601d40bd88ea85232404013853d000605ec7e8884511d6251429e8b47157e092446982e707220a8c05583251ae6307a102c027124e01d603a80030aba156c74c8bf680eb000c03a875f02261fba0a7c6c7117d01d60018075022709b43f8407580061fbc001866d0fe2099c37b85fe8007000c03a8a710e7e33d203ac07512c201d44b180750a7a086c55f895d000601d40518205022639640a742058e720f042ae855b1b05053e2ee88ea82271ce41e0836b068e09ac3954075800633dc4ba811300ea053c00186711b4a15742ad853d157e028c5bf903519ee0f042e189b31d0e1fcc4f08204829f000c67b891c8227000c0138da5125a24a4165892a80eb000c67b8975000633dc3388da507822ec448e814f16fe170c4d987f3176225fc4ca400380ea198c0018a711fae171c55140038006258c001895d0006396408981798d8e05e20e5c8b5032b31f44734179852222e2089c0751a2e258c001c07502261b1c0bc8003148a015c0e58975032a0a1674382058da62e0a0e5c663079603ec506834904be347424486ab1796115c6b4417982261b1c013853d02f224bc48d8e870da62afc0518d45170505e6013855b121a15742e0897b123614f455f80a300ae03ec64b807a822701d40e58075040a0a1408983cf1bea3f7448d4113804e23844bd853d084e0c8c08989170de2200c46c8803023b2aec4424113802a009c26e855d0ab6357c0bc81130086047453f42ed912a0d4c5fd4285879637d448e42058b961c9203ac02700ea29c40508285085a127c10286c112aa23bc2478904840b01d40138a71050a10b405086c1093e0bb424f82050b6a40143388428840b23a410285b9111d127e1028a3a885b01d41428027014229c4216890511de24643608955091f22f4802881d114110b60138075014229c421689170d820bb6476890311760bb4802889e85db09fc1a982ed07ca25ac1c787331b5910b60138075014229c4360842c88d708ac3bb442d8ce210b42e6846b200a10a655e84270852123c46888a9103a2232247c391201a1b6c50f85ac88d722ac4748609040a2a642cc442d840a22bc3708912885322b44488c9b11fd0a16538867117cd08162e7872480eb08144b082850d9601d2192c4b501562aec4c887870b61))) (q (ReplayFast.packedGroup 6 0x1be466c41eb8ade1a1a0eec0030e6105d60ba80bb000607743358443161a13fc07d8fe483bb07741e6800301ee02ec0e6831283bb05d400180bb01ee07347fe4175817607ac335800301ee07347b4800301ee0734396831301f23cb402a81750dfe07720f5c003017603dc3948273039a0c4c221899702ea1bf41058600839b382433283cd0e520c442218d0d1a0210aa05dc0bb03d625d20bfc86b02fe07320f5c0bb03d6258a0fdc8d705c222f20f5c00303d607ec01380bb01ee09dc1df8a2f19fe19bc4fc83251d0e23cc03a88c1060237342ee82cf09be008c2d3849312390c961df80f906c61d440e183f284ef02ec0f58277064a0a12251c37911e510a6645891c864b000c0fd80f7161a0d94337836313f109de3698ffb000607ec07b83b9161a08e63378f5913f107ee32d823883d702ec4ba81eb0176258a0f5c4a301760c9474381eb004e25ec07b80030952196c71c8731071e0f444fc81fb0d961fe40708f6c83f7242471c80030cb61cc41c7896b11e625344328e8712b2200c24b82a10a12142c2558d3f114a07ec5fa87710f12165c24e8607010e321413a82770d56264423a842889571cc41e885aa89531d7c67f89fb09dd128e05d84aa864b07ac15d80bb01ee000c6df83c90e5a1d7c330832486c703e41e6834883d702ec4b184a9017603dc00181eb094625c432d87310eaa0f4a0f5c00303d6196c398838f01760d8c2ad8d350a8a24222adc0f70cb6000c39883cd0b6a363c2da80030cb61cc41c7802711b634fc5c48887123a00842418a5d08690d8e013897b017607ac4b589090956000c32d8731071e0d8c69a854583561b4c46d8cb509eb1b2c46043638006196c398832b129a0e3c369886511b62564173821b153e345424b859d0b2e12741168bf50ee626443d984f516720f94155836289eb1dd43cf829f09ea0642255c027125d12a605d8963017619ec14281eb81761d7c001872913f603dc7fa84ab03d505e636388b8829f08d410b40bb829e25840a7895d029e39640bc800301ee053c05d895f0e6a3fd44c783128177053c4ae86c3017507064f486850d06112c52f4195853e200a05dc0bb029f03dc001814f0e722ba439689fb07720f0c77a8ceb0f9a001c00282a3100a1bc4401414f80062be40e0814f12de23bc4b386c70329072e19785f4832b1bc403a88bc829f06540e081cb0d86255c0a788f1120e009c49680f7103a228c48381bd0952312c6f58ec1110912a62e3891a8397072c48186c31e8110a62a28abf025615da0e5c6c303950cb60de8e028397065407b800303960bf417882fb065a0f44214448f8d8e22ea214c6c7178e314c2e388ae865b0b64398866f1e2e0cb46e682d1016621b2196cbc7095221ba0e5c027032a07040018af912f603dc0e58429024e0f443988645091e3a4c19685c1128e254c2ad88bb1b9a227c6d788810bbb02cc7d845c1935e170436388b68b830a841a98c690ea612a444d432d87a21cc4322812707260cb44a389530ab622ec6e6889f1b562ccc30a8c7702ba344c534455b903a3b0444f8881095306f46f5432d8da61cc432284a90b823734378855b11360cb440145c18da6156c63e88b68ab71bc44e1832f100512a6378894313860cbc35c448f91c6239c41c88ed11d216dc3048a9f1de21a146e68a5f17aa22aa0e5c027032a07040018af90cde1cc41c787470ab61b1c4bd8fab0da6072c24788bb054230446b984a8891f17042e38ed5116e222c247827f02ae0fa22e3c1bd1be1170676a88ae8ab724a476a84dd8d8e22c2214c005000e3cf47a3432d84fe16f41c78393065a1cc41f5864502ba10a2255c005000e40c42e1884e832b1b0c0e0800315f206544b788ef12ce235c24fc6f106f106560e08003094603dc0ca8c4b12d2255c47886090de22d2472d419583821b1c0ca448f95c608942db8a9f1f5634542e389ab0c9226420cac0270006128c71880f7084e260424f855b0c8a12ac2e0812709ba0654476890306a638cc2e885dc832b17b4605848f1ae606522eec5dd120617b663e88de8bbb26042138c0b091e35cc0ca88ed11aa3a9c7648fc3173e00840c382751ae106560ca85ed0b6e17722f6c5c70bbb23a454e88d08b8f18243508cd70d09123e24785dd0b6e171c476839111a9177676788d08b8f182435085350d0a093c63b45c1800a001c3e68c5318fa2012255c8f71192213c09384ab072223822adc0f700061cc437383d289bb22ac45d8a9d115112ae718849f122223dc4578981084e3eac6b988e109533f0c13c8c1e893f238c4948c7d1161070600180f703820aec6df83c90cde0c967ac8b04840b174424f41c18d8612ac1e6800315f203dc0e0866f03d7001425241c1804e03dc0018af909560e3c1e681eb09ba0cac4bd8a7d038221744a4896f120a259c4aa88a1040a16ec54f8d1517c2156a0e0c1c100062be425583cd03d629f401380f7071e1374195897b095e0c9415284a912ae2144468895311fe226c1738d15156e3804305860d0eed12a62548969120e403c45144a9854a0e3c195897b13d226bc4a38903113e39745ff8d151666185427a4325895607ac53e81c1071e38c4254895711a2250c47f889b208622dc7e58189198e32d46098324895307ac53e84a91d2a25a2254c1c100062be425583cd03d629f479b802701ee) (q (ReplayFast.packedGroup 6 0xa013c02712d200044bb896f1d362a9a013c53d00023a6c013897912d62ad44b84027853a0004363802712e60d8e4b388d7117a02763748194804f009c2aa85510a7a000474d83630d8a1d3c55a892911aa027425d884718060dac1da8173068e097c2084363800239d214ec6c5053a235c4b3800112e61ba40ca83118d8e22f2172c2bf0d710a76000853d1d3639d455a8929128e23544a98f6b106e02ac24784771f520a7430a9018853b406411cc18f134905d63618970804f14f40008e9b004e25e472a8ed8822b1b2449740bb897623e2013c6c30a7a0004013897312ce241446b86e90f6d009e29e800102ea14f40008e9b004e0a744b44027804e08e42b4853d00023a6c08a892910b225b446a89031cba203405d864b0976215c68a8ed9096a1adc05582c10efa06b43d141158a7a0b94374811485cb00046c542398d8e14f40008239125225b44a3896911aa240c72e880d017622ec262829f0c96302c6b98bd12032055c5098a8c847314f400082390a7a000474d89af053b2ad44bb423992ae256c5b5821d8dd220ea0bac97912ea39544b581158c8e20ea05dcd5b1205009e01386c512e1009e29e80011d361b14001c979156a25aa000c1150002000c2a9873d004e29c459e821501423e6405d81750439045600080030aa61cf40138a71167a08547cc80a11662087205dc003004e0004050855314e23e64685873d042a335459e8816800302ec00080030aa60454580896083bb0b944424115853a02ee00080030aa602ec5298114839b187c5b186a8835308fc1228410822b000405d81150006154c0bdcb0112c50456001855313a60454332872d06260c4400140bb80061d0439b8971000205ec50780030e821cdc3a2805f00ba29e41e9890912c6283c335805f0006154c11c80ba82f700040bd80030aa61cdc4b18e09079e07720bdc1a90002000c3a2873702f61b4c46d890911e60b9c1518499162d05ee001855302f607347f54113889611e2000c00102260e0c59e8960822700040898c4b07060d8c4ba438380020a76001873712e90876001855304390a161e4872c813b001400388048003000404e811312c6000c2a98b3d0e521cb44fc84ef079a0a1204ec09d06c6044c18980030aa614544de89d2813b0d8c00189d30226154c59e829d01390d8e00185530e5a0c4628a8cd8853b000c2a98af90a2a274c0898ff50d863a8c252400180061cdc4b1800100061cdc4798e870e8225c43a28909050a0a74322872310060a844608dcd114a16f455b82cd8d9626ca14ec28512e225ac4848e2b0473000c2a98731071e23cc19688a518d213d2000c1130002000c39b8553079208e46df400180061cdc089829d0e4619bc4fc80f90006154c000429d804e000c39b892f0e8a242446d82e7100e1d044b888650da6044c2a985690e620e3c1e68d1513f20a7435b82c30582334c05581ab035a22946f8891c835b09fc0d68b7707d10a762d480030e6e154c3988027125e1d1448488db05ce201c1c78d1506561d044b8896b10ca16d40ca88c104ee229470086cb12b20fdc54f846a84ef174448e41158006154c4e982710e59044e00185530226085408a8962842b19c439441158006154c4e981150ce228da0d4c0030e6e258a089c0030e6e258c0018553022506960b381a482eb157458940f78cc6178a05dc1dd08861d2457781a8800702ec0018a7101ee19941c1872881ef02ec35e800302ea03dc373872c82eb05d4322821501761cec01380a1190105d607b80031cb503de0ba80bb004e028453880f7000627ec10ec00704ed05d601380bb14e203dc10a80030e7629bc05081750e7e0f4c3918ab3043a09dc2398059087a13cc29d81210d8201ec16685ad0b9e315213bc005102e09dc54a421d8c72009c05084f909ee09dc02c843d01e2011c14e86c1070a087214ec027014229c42e784aa843b0a7410e4277800a40442234175817629c407b80030e6219bc0ba42738b9a40c210ac00301761ccc396821507a22cc40138a71134619944fd80a101ee2eaa10ac0bb14e2000c39989fb01ee05d60318769109d046e0db8d6a817702ec0ba811b1fa2199410a844306c5085605d81750006009c08d8fd10cca1ca44bd80f703ba0c4410a875f04e616a210ac311189619944788027125a366436388bf120e207445184970a02316c10a411b8236258c05d817504ee110c33583639a02181429b85b2864b01f45b843119c1219946f14277823602ec07b800304ee07744b142778236258c08d80bb01ee000c704866506221ca41e1875f17ee09ce33285cb0d3a17fc3f881798306071a08dc0bb02ea05e4013897b04e6249c001866b1c3a23ac48080030d8e19ac398838f1c3a046c4a2885512be1f7445c8bd11a2a304413b4273817605e4335800302ea38742218731043234043028ab3177105e636180bb02f2000c07b81dd1df209ca13bca5f1f8509ce05d817904e605d400180f703ba0c4c3968ae904ee1b1c47589011e3622e44e58ec1061e21fa13bc6f9042909ce01380bb000603dc0bc892703bb382433283d1062105e605d81dd0cca000c07b87d70176000c08d81dd0cca009c4bd817504e6234c480894511d60a8c36982e7072209dc59c8fc302f109de4af86d3085909ce0138665124d07760ee80031c3a03dc0ba83d30e52) (ReplayFast.packedGroup 6 0x37a2349c6950d26164c0a085888cb3195c32c80048e672ae46334725827e04f416b44a580ba129204dc5df01351c8e2ff846f0c051c862ff860508ae111238ec14d00091c6e1848a048e0b0f146b345b984fe16e40e946ff80ba017c1ea46fd8a062502249c05d09251be61a68347028a0f5a373c34906ce046402346e184260d32183c757060d1b7e1f88dca88c306ac230453b8cca14ec3f846418c8224d2360c14b1abd1af624e892e8d2f0edc1a346778cd2001232fc3b7000919260238533051e3eda320c5b7127518e6323896e80b3172c14a81ee80af375c6e6405580aa016402b80048bdb17dc2d444e389c612c22f0c61d09161a9a2e7c5cb17ed171e6d483b7082117060b984d709a916ae6f08b35077a37542d94473837a11ca2bdc65f0cba00122b2c58f0b1a123427045618e9e275c207455d8e8a33d22adc9250b6e24aa04dc09b0e41154e11982988627135c01083128a8b242c00088fa83670f3c1e881b3000914ee29b86048a631c5412e871889f70c6c4f644f5897e15d226fc0050aae294a26dc8dd165628f2260c3d1000912ae47d8897103a24d2254c2190e5611c439644a580be0f5a158c71d0d661c6a139c9130c12245a003cb3b124900164fc8005000e1b1c62980631f4e1b0c3ea818d04e62f7c625422f85620ab4086822f1a7112663778802891f15240824313891a177c21c4063909e018c405831289130a542ef8b3688e7172c6584273909e001c002827306250b561df82d488d715245124461871e32d222cc04104161f6220cc94d0ad2221c2608418887b148c5ab443790920004434442d8a8614fc46e800111990d5e0fe833684db0d5c136442b9b2229da20cc8870832236a211cdb90292374c2d6442188da027a20cce4915750ff61a68347028a358a1eccc2d174a394a1c1c48b20250a26466839d11f509965d28b9e846b099451c41b9837228a2104cccb14ae0d220edc83f1ca61c5a0d3c6e90dd624e20d0c0a90db61304659419f8c2636220cdcdf912ed02f649f894d0a0624ba057cb6b1df5027e0a581d88033008421c84b709a6135c04f8021063606ec04c80af017a018c0b38019051e21ac12084148033026405781a710d60fbc010831b037602f4031814902ce035404f80d30032066a0cec49d1261066e03e8145029a011c200843508c2108438384fb034102f60fa81f3051e069a057c0af078640d2057cfcf1aee008418d81bb017a1b0c1db89f88033018c0578018817b008418d81bb07b2059c0a480d500aa022c05e8046813f034c010831b037602641fd83fd03ea21ac0318cc502920f0c26d84d709a603543ac809f0d86069a04fc041033e027c6b2843481a7008418d81bb01320a547078a4910d606dc031816701a6066c0208243046a09040ed8415198a05241db83c30e9a1d5c26980d5013e2cac0a6838f17ee25e41048e8718a1066e0108099052a0c6c707886b036e034c0238f0f015f0c6c04580ae81a7011424481a7017b106421a40998636008405e82891e5217440dd8e0b033a011c04c82951c1e066c031816701aa0234069419b89122d2c32e84610d5502660108f290ba20c6c0dd8423011a02bc0028383030e026436584db0d8e16a4333819a88471b1c794831b004217447058800833b3ca42e8819c87ef1ce41e1840e870f24bc49f850314410e0e05e831b16e20ae4202886a851302f418d809502da2dc20bfc31b004205fc0fa40d386360a5400c8866813302f418d802101b628b4069807d01321b1c1c183f7051229c401d838687ef02f4010831b01b602642e886cb136d0a261448387887210dc24984591ef6011a144c5e105110e0e1c18021063602f406d809900fa28b4538897b093a249a1c1c0d30042174421c847d008e06760ce828f10d50a264bd81a1929a068449741d98ac200042b240d386360254067c16d170902f606980bd0bc21b3473186cd01a602f42f08e590076033c051831b170a05cc363897b08d500ee000803a834310b424d40bd819e008405e81670d9615ec4db40bd819e0fdc18d8021011a02f2069c0cf063600842e88e0b16220fda067c31b004210f42e88e0b16f2008418d843d0ba206ec0d080cf01a6134c26b84db14ee07641bb828916c20ae2144c3770ba206ec53b86cb0d8e108c20a843509061d620ecc43d0ba200840ec8b4a837706ec14481f483b310f436581a10ba20c6c0108e0b09a6135c26d845f002e01e436383871d1a12dc05184fd08d5068621e80cf09ae136c25b80a3063600045368e3103420ae41bd846a8343136c21e8187034207641bd85d107060f0c0a58dcf1c12066a1c1cdc50b51076621e85d10636008470580d308560e0c0ec841508161c8c2d443839bda0e0a21ec43d0636136c26b80cf09a6034c365848f08e61ce44b1447389320ae40ce818718ae000420a840f05120ee41e183bf14ee38643638531024a011c23e819b0fee19ac21f847289331d0c4ef448f887a000426b84db096e028c1bd8e5908d72534659893e887b134c26b80a3124e40044a2442d8a0624fa215c05f00b60a240fa806f08150fde18d8021170a10e421b816d08b20e161bb8e05008d02f600b80bd032e06d40f9438396f229da14ec6c712f102be057816716e105d635d8978804f344c1574003800605d40134003804e14f40008e9b0d86)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x238a2bac5750e9e286447a8bc30a2a3bdc38389d706fa11043998f010f9928663a785eb1aba290a4dac8e3136a2b1a2bac6070c4223a435d88f10aea165a3f6c8f11f3223aa1e9c0f70caa186c3f68e6710120f4a4dac9b50aea3e8a4dac5750b2a20e42b484bb1c5216742cb822d0f8e1bac47a86c71cde238469b88ea804f23cc25d8027107215a447280011d221b0c47485750e922b1c3e3818f0b391d267d184968aeb16d42db88ef11d623843a5861b1431009e35b8085004d08163628e68807b1654102803d1785081651689fe807b0aec00088e911ea23cc47086d3040a19ec42385b70b3a23ac3a4803d0d8e1f34737866916fd081630389a111d100f646284bf106e049c10285010a3626d401e857511c6087c68f810718ed081663386c711d215a436e867b0b3a39bc362820494ff06f416b4a3f84a22dd2031c295091a177c24486b10c3618ac31989f7147e0c1c0b8847118121044138806294f73c0c1684a778102126a539c07d00f50f461e88a5d8d8623ca1e8ca7711d6231452988f107a2377452e88e887a3294c1e888df11e21d1c46288ef14e60b6417882fd05f622ac439888f11d636e46e680b307ab0f541388c6094e729cc53cc8ab14ef1b1c4794a7394c6238c25d88f50ad220e447986c311d216dc11c8a690d6e1bac60585970c261f1c24b4a69847216dc25d86d314da29bc4c88e1314d108e630a823894df0e845914a6d8c960e7c38b4a699c5226aa531c6c511e50f4646283d119e623aa1e8c747118a156439683d10f9a27ec4754a538d7623ca096c547025a15d23a3c8c511e61b0c35d86c711d223c43a38a5314bb223c7378bde94af00047484a5391de3774475474791e6239c4628a3d0e8d20161df88048e8f223c47986c511c61b0c47486bb11e216dc36388ab098a19ec24b87470b2e34ec28085030c0e21cc472830f183623ac6dc8b350166399c3e64a498e6e137c52a8a458ab21cb2521cfdb0cd637ba51ec6c7039e1b0c73786bb095e16744744a3b8b96196c4f384a9101235e251bc8d10b6e235a171c6b7020906b617181ac84af303412b4a2d8db60b92339c0010ce5269e36c89a6903f1b4c40f4a299cae3b82132c2bb04c914ee332853a90230a8c40847df8dae1f7a371c6db0435131e02a86e282b7131c0ad4a258ca62e3a07fc6d7147903d633285fc80ab03d402a408b81160152004c00901fd02de00480b685f30be467842c78da60b1a3c3c74514aa1e1a510c54b143f02ac55f4a15916630bc472482f905e25e2509c94d1212057c44344df94aa0f4426f4a0f92f21b5c5454a0d840e26f245fcad9117d1cce75d873281e303c402a49f98c42258a4f6cc9d11e5045655f811493b33cb46ec89c493a735a402a4187830e014207dc0fb00a927460b984d70b1526f65b2800480f30c4415088ef053e235c1d987e106d62814167807916de01524dbc3b31a561f841b58ebd081a154c50289cb1e251d562b487548a77206429d49a7875a2b7c158411198c63122084c109022213d24d1c0a30df526665408948932f0ee42074993829a40d24c6c15d0aed261e2bd85ac885b10b446749858a8630dc4c988e68fc71054206813f0fc5023e04780549303240c374890a92ff22ec37488c292af255c00086bb1ca9255e35d884e842b1cb44fd8215113b0f34002484f909e25aa339c3c9050a1cac2388da10ce6360c1358cc3069e0dd403c80fe90d7069c4b686ef1281213e377893e8cdb19ac3368004908b250c4a3860912911bf637e8930907f1b5c48548278fde1994580814d03b212a455987f6904714a44eb482196360012408c3a719a503de67c881101ee130240dc88f0542222a40bc8fb072e239203dc07b00a920466fa855919712026395814d0e5102d647a82a11185005e05a80168fff36cc47686f312711f6639683c300091b9e0b9875708290e2e07b878681630e2c5e38bc505b21b4c05886e7111e30a41df88a50fae2ba2373cbc5178e0ecc16c888b05ee21b43ff889d10120b3a098c46317961b9a058c38b05b22f145e3888b05ee21b409880010da61f64614888f113a36ec16780b11013070c40441318da6222c3ec88a5100a30a4447836b0261201639c8ae916e620063a9872a82631f843fc81310fff02c4168438b8da6222c5e382d9178a0bdc1c58745114e30bc44787d910da36ec16780b100aa070c44e47f988161fe411983468ff340b414c438b90da05cc44586d307161f64209840f047a0a6436987d91e4622723ecc3bf0766229c617888e871721b40b9838b114a155e3ff8b20871705cc3f4888b0aae1f6400283bd0166103c209823d0ff2135c00a80d5023e36ec1c547f982e633746e0455782e61fa436987f9000a12142c785510aae225c45386eb1002103c1b58075111d200629e838f0e311ffe1be8c1c8ff305cc1de85610a52122c597858e8fd30a3470847d9890a1f544494787945e35743c347d784b2198404f82d08fab05cc3e9c4d70b251e8e48c891718da355a1aac393072a0d546e341558aea05542b940ef81de01523cfc74f0e0d1e1e2ab80048ed32f3c2a180011185023604680548eb705340ec47558eaa14fc49d475580023912048c09100a915662ab85588ea711c40ec473f881e105413182988ab31564002473b82960012211c1bd0b96108c59a4695861e) (ReplayFast.packedGroup 6 0x15c4308835162a06ac4e64b9f962a06ac430883500ae1b4c1c789cd85820a7c4e64067962a06ac430883500ae1b4c034806718060e3c1f48b9f107a0ee441c4c038e561cdc21b4b15962a21025fcc485169a16225f4c523195d2f9e3618864962b0194416880b10a927a62db89e88d4316dc3504afd90c220d402b839d1f5512463a08afd162a19842484867852a219a581c021063605cc2e08d5f02960524581828f0349018e58680630c62275a5f1c0571f55219e18d8866971f03bc023484d859e2e3c16b4437909a12fc21b8be297bf0c2421148619082012c024802d005200ac5f98065105a20a60de880a886f14fc2a1843680af015c42684bf105121463748718905320a402b884d00ce01ac2a185769053015c426806700d610dc29f857680af015c41a82e105d60b9c4188829107a019441680991081015e034806b10c220a417b82fd106220f45ef805710ba2144343405780ca20b40258049005a00a40158be717e6197402b4be780ca20b4244884090c3218442e885113d22f7e3228065105a349442a485180ca20b42db88511aee2152430c2d917be20c4178883d00ca20b40258049005a00a401582950eae0f44534868d0b962fca032c86517be20c45f3886105ea00ac016804b005201243619017031a16ec0324be78d7621925efc6c710c92f3e5a880fa969718645a54a198d7621824e6c6c71061119e329861b0bfe17f435486a7039a097c2338451052e00144eb80470e0e04644e68a18976316cc6ea82d2850334241404b49969216dc4b94bab929e13144984ba584160d325cec28f008d29462668cdc8d1b05cc373848516821abc5a68bcb0d191f363ab87cc8cd71d14528874507823574335800496371d041c5472996362e721e0c72b0e520f042ac4b9d9c621ae2577c74115dd2e662eb8d4e932735dc49b45af8b5e264a577cd5d0cb229445774b978b96353a5c9c28d0eae05cc37384131796376a5c7c30f06311ed601f80048f4305d445382f512ed1dc607c89cc8dfb11047d641e992f21b1c0f44265898a2a020f4c1e912ee253c461819b1e1202d460088f512160d4c4bb8d21111230c448588f512ee131424a81cf06a61b4c4b988690b2a16dc11c8e75092e14045fa86fd0f42165c303877112ca1ed418782648f6b073c4858b3504cb2374132824d035d1dc666c8f4e83d31d744bb894f03d21b141ee893083d3140436186c50dfa1dc438381e91ce91dc66d38b8f1ce9002e3ba87710f6a1dac0058360971f1104313851f1d2d2e2e08f807a97133c8c78c82d09707144407c855509f12dfe0a280089547084c4dc86e087fb0d1c1fe8aa30df12dde1a383c7078a00125b2c05f00b6159a5b1c05f00b607641864b5783663732538c64516ae16a453844a989520762537c6d714dd2d8649d864712712d5e35d891d0b9a258a5a5c6530bfd0246048807a969316545db85cf12c927564ea826909f213f4236800493ab03e44ea4a478ba2291a2f1c3bf061605cc3e6840f047a0a6469385e2967b13ec5ba4b3b98be08222a2c53f0a861512598c5d1140519de7968b9b1a1a03e433b4ad984f62bd435549578b660b5c33784c08997132c369853f1966030427a489d8c2a269210ac737042912462ac889c863b25c4248896a8347068c18e8a7083472cc44ab8ad914a60a840d186b896633e645384b2384e23afa58ec72b0e520f2c2ac4b1b8e52178c2ac4b179bde20242f18004948b21e404189208e7b36b4522431d8e7a085610a831d0ab12c4e5298ad90dae30ba41fc709115a20fc617489d913a1cb2588c2750d591f261d087c8961f0e8481040db811e036a586c757052a2c162468c329607149c64f4afd8e822c54577c5590e511a6e0b587570d36122c2e34ad1871e3e2c37d4abd8cba2ea255cc57b1af12abe1e38986955706f46c88b351b720524002857b16fd2a963548b410cf12a760cb8058952b15ec3554a9189ae3372546c54f19492a2e5b98a2c94f3070c7be4a6987760ef40024a638526011a397c5590e5d29762e484830d4d07563a1865b03a926566a88301076628144ca8a579e26050c0044a438eda067c653403d807a238251ec2e1053e350a50cc6531962073429b47478b960a546a786ab0eae2e8a2a6c6d31a0900f63a38495007a23ac2e488ef0ba2223c2e18a5314f20a9451e86ce89f715341d08718807b00f447543d182e61d5c27d403d807a0f4415d88f3004e294c50c88f0807b290c47a83d114a623c436988e70a862974474803d11de2fdc5d4857515a100f647a88e711e6294c47885430d8a238c01e8abe94870f4452988f10576301c479857514331b1c4dec4271005262e0ca88aa87a30f443a3ca6311c50f464628a5311e2125447986c70d8623a41e8898b143226f47378b7311da28b474f43d1948623d436188e90d8e22ac3a3802714a623c441c88df07a229a43a588ee937b12544628a1916e60c2c4de83bb1e45290e3998746945b15ec2d44a1991c623cc4398a5311e21b1c4dacd3b1155209e3f783bf104d1ffe236875a8fdb151c7f84733804e1cdc36386bb115623c4399819507a11cce3998cf711d51f360b9830b08251cce39b88eb0ab227ec6ae87cc804f23cc013857594ae1ffa013c02711ea1fb436186c5136a23a2013c6bb11e215d446f86eb0d8e22ac36282f1004e)) (q (ReplayFast.packedGroup 6 0x3e7a15fc2bf02c527a62218004939b1d9475742bf809a1e62019c47900661efa0d1c00103461afc15f417984ce05e24d6c3c9173526ae651840e8143028458947a78f4e1dc23aac7551291268e08b8a56932f20f41f546dd8c8a2f920d2c3c3034911f648282e711ad0d6e43c88e505ee0d6a21dcbd9178623d2067c097019d105e17a8c2a819f0c6c06742d3861e3df4169423b9d561b74362897a81b700841878417008e07d40da8f7d01b507d60f9823b03e9105e20b847d087526465de809f03b2050406e4983861e2e1221bc5c90cb610dc6e847ff8d8e24fa3cfc653126d1e0e6498878875b0eb464345af8b5e2c0233ac72b0ffe17f22d7c5af0fdd18e670189368a77017c02d81d88a371bbc27344c196021fbc1dc8ef508da14ea256c9a305a1129e4eb879e89430d3c133875088a3182447f4431879231bc50044198cb62f921e7c3cf09810ffe64488c286ab0d541f5432394e218e20f1c05f061229a43c140d981b200120c2cd1d04d103661e3875081af20bc740405992d222ec17088d48077183c1174003970603e40008003007613e47b8851b1996082c09f8149078e0edc033836d04821afc25684a100f6061420c80d901ae078c191403b800605340a58f451322319a001c6bf00ba35ec0a68f4518ce111c22880f9069e131c0c081831c1a2db40a586c917060b5c02c84b7130610c401d85c900050166366805d088e1b144cf80011d1a115c29e805b00b2100c1ff84a70ff639544d5883b12f1129e000803b154a000a02cc6c500023a3429e8059094e25e4469887f01522e32253c5b31caa191438a897880b31b3402e84470d8a267c0a5814100b6000425384b101aa134c00a89150b66016433a44a78d9a017422386c5133e000472a845106a214f402d807d094e265c01d84311229265e74685b30c8a19d402c82dd0e2a265c46149ab92ee2c2c4b446398c7225a24cbc95b158a229a4c8c0f90692332c2208f2d1716011a434c94b1c8614fc000893c85bb2f1445182dd11b100a60148bd6801700a400548658052290a430c029167921760148a3e876300a41d842e380520b8a136c02904d9067e014819e8ca300a4328448f8052123a42cc029190521560148d58845f00a411741ad805206b2421c02916111ebe01487ae908300a47cb46178052185a41ec02914bd1f1e01487c6819700a406548398052293a418c0291b791dde0148776820b00a4082482d80522fd212bc02904ad1e060148c1e8efb00a4610477580523102118c02904611dce0148c4e8ee300a44c8476d80521df23b2c02916e91cbe0148764809b00a402646db80521e022d8c0290ee5154e0148774806700a40194545805226aa26fc0290ed9128e2a288fc880f11c42b343af9bce244a1c3c65514aa137c39743778c0a11b4390429d8ba228320b0c16111e5043e363882d021e1b3414e8001057d097e12f8552857f02f475c429d80020c5c36981730e8a0a742038838853b0d944cb410f8d9a0e1c1bb882d0db6026418b80bf0da60a74363810f1caa1ae472a86dd12f61b4c4a6854313fe0afc25a410f821e0d9473484a2821f24bc36e897b054a125c08786b7197e392428586e3134e16c40148c44821f1b744bd83af092e12743658b250da601f415c806d100600a408782a50546021c47987850ee20d1c5ba838f076a14c438b80050a7a19146808db6875f1b744bd8501092e24ba1c3c377105a1b3414e80bf07b61b1c36e897b17821b4c6aa80bd0e3214c41d7893f125e25342748835070e040c42143778d8e1b341bb882d12f23554497893f0a73152417243778d8e20b442081730a72135c41e8099105a1b3441883770d8e215400284810b16140418b86cb10b201f468f892e90b30ae406c806d1c320d3242ac3770ee221064f684a2907b14e4363882d062e05cc26b883106ee20f44f6884090930de447a4841862e0ddc41e84a290732a6c4794539905a0c5c36e853d0aa21554002883900061b1c4bc856311e60d941da8538907b0ed41a3825f081520e626b8173091a2e4c66e48358a061fd2418c4870a26162a36dc6db05d220b636388da8db7026436388a48bc71bec15e87b88b2305cc54844d5981216421c5c7450716178a1c4c9b904260e2221bc5c91472098c4f342e5957e1b6c172871881e303c403d4407804e0586379893e80d71da445a406984260152033c05b00ba2ddc37c40578d76258402b86bb1235015e329805680cb177c6a740578e9a172430d8d4f08cd012e0b38b7909a9012620381f503ee06dc6c3402d905e3b0a015c9ad0053219450c843710ca00ac0168049009600a45f3901700ae21042db885d00ca20b442a85b50e96018c41e85a9005600b4024804b00522f9c80b80570b6e217442a865b15fa21a202bc02b005a0124025802900d6406402b86e910c220d443286c7032a20c202bc06910ba01ac41c8869109220f45f1838f00ae196c033886480af2c5402b8fa506a221840b08346909321a4015802d0092012c01481d517e520e643088350da620e42ba8a9a80d700ac0168049009600a45f9806910ba01942e7882c80d300ac0168049009600a45f3901700d201ac4f486890c8a182442c886500ce21a457e883d0da6015c4308835162a06ac434805310720dac5cf89cd0e1a1c4c1a480e1179e13b442449cd8da6) (q (ReplayFast.packedGroup 6 0x27dc0b88411052a33ec44b4561878224ec3ab8bd3127a1ffc459835106d6275c472848b0c621ab414a8bfb112d14163ab850513ae14a424586310b1e101435645058eae0fec21f89f70d3e2d0a21fc48b0eae2ebc25386a51e950fee3ab83f50e0e0c1c4fb43c197a624f449f83c112721b0c4d7893487df1b0c320432d865a24da1e0c93f0e9e2f4c49e87ff0da60f044a08a1517a624f449f874f0d8a24841f7867b03c20dac52c845906922c843838a35133614f40b88b8108222afc5c8830906362e52034c211041601a4002843f171d0fbe1f7893e85030844390424f8272093c282828087df1d3c1e081e112820fec4c98bd3127a1d3c23a867b07de10440b88587008e1c1c314863712722d84350893487f719ec23a83fb0ac21d3c0f0899307de1e4413181df0c7115863ff8bd3127a1d3c0f086d3142a0dac36187911e910fee3a784750cf607845e9893d0ffe22cc36983fb112e2c5c4a08a1506d61b0c1f789350f22326c208893902e22d6c02343fb83c20c2432f82638e9e275c2b0840d02e22e720f0cbd3127a1ffc45981e105c20bd417b893f119a225c43c874f14d20fc41fd826287e31d3c292852b164214a41be864884c71f5448741e1927e07843a7826307e224ec72886af0c5618c449a89d70f0a19c444b43f184c61aec4a0838f17a624f436983f1162a1adc5ec8027034e0ecc1a288cd08b22c8451a82c103562e8449b4b1597a624f43ff86d31aae1c6449c853d146a2c8422c8a14946b1d3c383858f02e2266a1f8c74f071e1b4c1b589d707e210ec2948a350b1d098e1c783fb14d2098c466499393ae197e243890e87df14a422e870684c7098c49b4345876a197a131c7ff11660a7c5e9893d0da60d120f0c26303c20fbc1e1800507f7120448743ef9282260c0f0847507de0fec3c886a50d3e2ebc49f479184ea2f4c49e893b0c821a24343860716c224fc38385ff04662c820f0c26307f60e3c3c881e1078225020f0c93b17a624f43698d5712722e4449b85b303c216a24c1c6c3127d1e461f783fb052a225c3c28935127e0fd431587068f0b2f4c49e87ff116606342dd893f07ea2ff23b9c86b10051cee4668bd3127a2df443c46f18aba250235dc55d126d19c62e589368bab0a5418a840c8adf172449b455d8e8a15746ae83c10cde00122b6c4870fa912ae5e984bb12790f86189890e87371754487439187361dc219ac5590ebd092e44b8a45061e2cd449b420193460d1a0e8c471037a19a439d82d682531cdc5248b1d0ce61cb4338855881d315643388936811302245e980751279022619583db01d2205c4a08391119a24fc1c98395071e2f4c49e8a8505e20a841a982af03a215d4524893301122a4c125853d02520802125ce09126d080663d8fd282532f4c11d893c811324fc1ed890f01121b0c2554089927e0cac1ed80e9102e25041c888cd0aea2924499815f10f205445e9893d05e20a841a982af00fa1b4c187898316e212dc0518089096903a65e9893d150a24fc17882a106a60abc0e883e707ca092c13c86f101d2041e361893481d3041c1a982a117a624f42db83e104020cd409480e90f220d6a1f0cbd3127a16dc3c5835b833e165a125c35317a624f417883e705420abc08383e5066e2624094824b0d75074619581d11275022629e88e506a62f4c49e82f1126608ec5e08c0f03a224ec044838f07220e4c46687730e6219141ad83eb0ada15bc6878cc70c82264c44b435b91ca0e44466839317a624f417882a106a624cc157807d03a224ec607823b07b609fc13e83e1112e1e140808fa906b62484187890f0042134c676478592762f4c49e8c770a8a15e4227882d0d062484364864081132f4c49e82f105420d4c1578d1b1ae60f9459f82790eca1e145e9893d0f0202220e8c93f03a214f458a8bd3127a0bc447282a106a60abc1ed86d3128210ec40b854f07ca0f9c4c481071872339a58acaf9126d0746472893f17a624f415083db0da60744639893312821d2c1e98b138aea1ae20e8c8e517a624f436981d1127e31cc2d0894083a32f4c49e8353119a0e4417386d3181e2a1458c83e503a2093442a45a18e6a16844f389368b431684585c6c7116516864c783cf08d21c9c1c78bd3127a1cd447282f106a60f9413a85a10d5e181c31585b51613165c49a498f9972263c1e74afd87922bf432d893690a70f243308753013e051c4294afd8e561cd449f4af588e624da161c6d301560b0c56ac139157d021e24e8e29010d035618d808b01a921c66498870833306642e28ad495b3194c3554a91825a0ec2517c2110009277e14a840d13be353c09f857a9003200451741fd83fa00aa2d0c5a1131d214e4df885305ad29c632d86808953196c40484a915f1297e44b8001114d293e5e9880312791fe65a5865315b11ec60b9830506ca0ecc20787570ff113d629f84f48b8f0a4c2e345058db61ec2273c50509cd290e18d8b5487eb0fd45904a3f852a3eda4f4c48d0e96135c2c9815102de27dc356870704ea30d2300c9e90c0128e645d8083110128662a48a28870701141c148138bfe2bd435646bf82d202cc06e41038e5a2cbc40040e78206039a35dc0e90f261dc22e6c27d1025068e14f89c681431aec35f85cd034602844bc45cd83462f4c4bc891d01fe258c2e68b58941b01541a441b5836a) (ReplayFast.packedGroup 6 0x194c30d8ce918522acc2ff88e500d21f820d3c937049e25041428bd3127a1ffc45986d3119a0a7c170856311ca0a240d3838f076e0b042bd8a22851324ec362828517a624f43ff88b3126e12ac170824f12820a7c4d3800b12661b8c1ed892108ee33bc7d480290472041a014cc77005215da0d3c937049e25045e9893d050a158c472836b0d8a2484695834905ca069c5a880690fd50a1649b800b0a7a2f04127c73919ee27ec3ec41ad8e9a0dac1dc81ad197107861b58739077240740d6c72b0ea6051c4e44141822e0022084c93f03c2042447d83bf0e721fbc49c8bd3127a002c39c83bf100205044f788b3028e1f8447282a11b66200a084c109050a2f4c49e800b03c208ec29e86d3035904265e9893d001624cc12781e1047614f40de889705120c34182887902be042419585a1127609fc6d783550aed0426005893305120c34182887902be0a940de889703560a145e9893d049e078411d853d05aa24ec2de827f05f2318c1f58a9302121dda186c1bd112e06ac1428bd3127a093c45982d5127616f413f81d3031a041a16ac73513cd0a261428bd3127a078429e82d101462afc23a428587920fc2127c1e100162f4c49e82d9049e225c0de827111f60bf420388790e4e2acc1694271877e1ce416a814b1001093e0058bd3127a0bec17f88fb100a21e20f0c1e111ca24fc574824f11f50786005893317a624f418683c9050a36fc337865b000a24ec093823b03c2013c16b82d90146050c0598a0110f20d4420188fb0ebe057c1b88da71166112454b899683c336fc186866f000a0f2470481c3098d03a62cc82250065002e138893f020e0a240f088fb17a624f417880e900160f8425d8d150ad208e431ac7c7158d0a265e9893d07c219ec4c189350c82384a005c00b127d092e09a8ad480171b0c36388b303c223ec005873712820e841cf80e917a624f41f084bb126a092c11c86131c5200aa125c6c711660784005873712820a245e9893d07c20e3c33d89350c82092a005c38f001618d439689408c6b18d449f80e917a624f40f083e1097619ec2b488170d860dc46d389350c8222cc2248e290c6d092e5e9893d01d212541254635927e03a45e9893d03c20f841c7867b092a002c31a87070e5a181c4a082890d8624d432086c71166092e2cc818d0496398231ac93f071e002c590872d071e0f8433d81e11282205c1a38b5b0d8607e449c886b16c2270c49a42a990061274154859c87c324fc1f086348c931adc60584bb0c731d2431bc4970b3a063c3e343e183c22f4c49d893d11f60bec17e889707c221e231ac93b0e9607845e9893d01d2002c47d86c7116612ec31a8497121e24dc28089e91f9a15ea31ac78301d112ae25580e88ac30a7c527452b861e108a074c0e9124110ee2468741086d03a6362893e8017243c074800b175224da0d6cadd05ad03a649f81ad1282156407487371b5a24da0d6c93703c223ec0748407127e06b449d440797a624f417382fb05e2233444b8dcd116506b65e9893d03c223ec005853d0ad21b1449084bb157e101c4668289106e1edc42b80ab1a2a1adc3b68833139e06b40d744078b661b0c36381ab037a24d44598897031a16e21e5cb77065b268c1a740e9829a03a402f856701d20f2c0f088fb11ca0224138c7ff116507460b183e681d305341c7800b0a7a07845e9893d0da61564425894107ae11b4074893b10a21c6449c8ce91aa903a65e9893d001614f433d80e90b7a1904196889681d32f4c49e89410da62ad438c89391aaa17f430386211611002e2388271001603a44a0400b8c8a14f40e88897080e10ec49d810717a624f42de81e111f60bec384883b0d6e2f6436388b30472331c55b86c5082e063422689210106021400582ac88772f4c49e86450a7a20ec3cf81a6880f2f4c49e86450a7a1b4c5dd871487e32394127c089161507460f086450a7a074414482b083a31c240e8824f126e06f4099857a83a3074449b424f96ca3cfa0f0c1e1049e16141f8427184e21c721f8cbd3127a1aec4a081e1049e14f432286d3080e051c38a843b13e63552127c9370de2093c49f43ef86162e22127c24f17a624f43ff88b30e9e0fbc0b9887907e21c1c1a8836b11ca0a8469084758d8a24821f8cbd3127a1ffc45983ef02e621e4280852508ea24821f7c74f049e158449d8bd3127a07843ff88b30da60fbc44b8a1506d61b0c38389351642326c49c8b5b1d8e11bc1a243ef97a624f43ff88b307de140429283f1124221e423aca451aa50fbe3a7824f094e197c2c7424f8c0e24fc2b0893b17a624f40f086450ffe22cc1ed86d307de05c44cd86351272069c49a864119362ad46ab8535049e1a121f7c607127e1d3c2b0893b17a624f40f086450a56163c23a83ef0d0514ae3a7856112762f4c49e86d30a562c844cd81a912720e3c6ab456183c2158449f86318d1e1a443ab863113ee275c29581710822163c2c2c271029a15be23880048ac324fc3ff88b3121e2c3444b848d0eae158438387d506a20dac43c86c511ca31e44904561921e12343ab8b21052615bc358443f8eae2d7c25343c1853e15320f0c1e1127d0e6e569893483c30f0449d81e1126a18ac1cd8bae83c307841e0893b0a0a1d5c2b08637087e161434f84108c6f15841e0893b0eae07845e9893d0ffe22cc1fa87070c0e)))) (q (q (ReplayFast.packedGroup 6 0xee448482e7138a084c1c7837707da1adc359801718ca27e200bc00316fe406c00b869d0bda258a00bc00302f63552001c00113da000c07c80fb0426005c302863b07da17e422183451ec60f5a00bc00300de00044f680f901f603cc00b85f709ee376433b8962802f34bc60d8047000a400c5d94003814200044f68003002e0d241a686e10416275475d8d8d011e25ec021408f829a052427f8fb300f5005e00080f1000627b400b836d1a3a0dbc2208d610712274c4978501011e13fc021849b029629ca078c003000227b46d48441138a0a1200bc003000227b407887050246005c03d811f0412401c19f83c70c01005e050800113da000c091870512ea3df400b8887000a3fb426180428247271479684431ec503c648488c106a2000c00089ed105e236c07881a70712048c0c3800113da3cb473f89f509f1069e359807b01462a3a078c11f0412401c19f85fe800700044f680f10882110c2fd85f7069e0d3473383451646161468e800500060f1c27c85010246069c71282af000227b479d80a103560d0435b8979121220cc46d40f189fe00044f680f108e227644e985011d76363404f82af871a01ea078c20b069a0914301408f814225d475d8d8d129a1314497406f800227b407d84f3000227b407c80f30426180c2318bcb008e364c1218f3b00de34344b14043800227b402180fb09e62712021c0a1000227b42808975011e010c0918517024214741348d930dc2253407883e1000a12944848f7d1c922b0c443408f800227b455180a10a0225d4369828512120abc22184ff0a7a15444a68ac3110e023c56e807a811f023c1c642af800227b40028269179600fc4b14285800227b415783e3050a0f821f1cfed09fa0d1437e43e1814224bc051800113da25d41f1834508860f821f1c0a1000227b405189751f5a11541f0cf7f09fd0abe157800113da01ec1428501071b0284497842f12e90abe050800113da1adc4ba84fd088201ec4ea807d06a236a468e890911820bc4157435d8dd613b2088c94d142604421aaca7112c50d0e3318004865b26ac20942db8fc61c1a081c3bf020506260c48c7684e709cc48c418180020e6a0a7c181029d07fe3d381fe855b23e428188fc850b14646c68da91749069e091838c82eb060c1968b6e821325145058926820f055c1d083e6815720f416d83eb1fee0d74015408994a623c201cc17512ed002e5e9893d001608ec49f8107001624cc05588fb17a624f408487ff116624fc1cd894110d6022447286b70b2a243c1e1835512761d7432081a7031a225c01c828508ea0bc43698bd107ba1404383835106ea26e43228597108215ac2b883f8850b02ac1cd810910d624fc3ff88b311f6022447289bb00ce0a7449b40398ffe22cc5e9893d0b2a1904055839b11f60424435808911ca082c1428acf02120e6c43580ab11f62f4c49e800b12661ffc459808911ca084c3ae8941127e0bc435b87070d8a0d441a18921055e01f401c807a850b2f4c49e893f00160a1449941a797a624f4055839b00161d7449d88fb02121adc3ff88b3127e24cc17882ad134a0d4430387070a021b140d3435597a624f405588fb02121adc3ff88b3127e0f0c005893306aa2f4423a43c385e2341a1aac67b001624cc05588fb17a624f408487ff11660bc41cd894106be1ba430b8cfb112e002c49980ab11f62f4c49e81090ffe22cc178839b12820d7c26f867b07860d543f68764878704241cd886b07862bd446643c3873625043ff88b317a624f405588fb05e2042435b800b1782269a1afc6b706be346c157870f18f50e6e48780ab11f62f4c49e87ff11660224472839b127624fc3698afd119a24dc16a846109a10e6e4c1893517a624f44d7893717a624f405588fb02121adc3ff88b305e2260c49a870901121bd41e1839b112d0f0e0c68cfb082e0ab4086819e873724e469b890e86e3309c32843558a8a1ef2084c93f02121c240058bc1015623ec1aa839d073e2f4c49e89330da61ffc45987c908ea2afc3b68e610f1a020c056435788f615cc4c6850e86ab002c49989ff021108861cb8ce707c61e4c2a2822118b1021e3c48086821324fc5858941126e04242b088cc815702ac49f430d8772382217cc2950b962d32142c5010a5a069e1ee89208157069c142893717a624f4005855f0e7202ac1c789e70e561fbc49d86450ea624e417c86c3126a182418686410d090c3644b8937021209d40d2873a85f3002c0d3855f0e7224dc055838f0fde24e44f3893b0ffe0be445940ab97a624f43ff88b3001624dc0d3855f02122334170829f0da60b040d580ab07721fc458940ab81561ffc459800b126e069c2af873913ce1fbc49d893905f3326c08340ab926e002c0d3855f02121ffc45988cd17a624f41708fbd172a02ac369829f05821ce444b831b05f21cac3f787531272059c1fb835106d623942ba835710a90be649b800b0abe04244668bd3127a1b4c3ff88b305c20a7c16081ab078607646f8890e851327fc1c78a6a834f069c15d8937049e2504255828517a624f43ff88b307b6002c49986d305121adc15089ff0a622a341d8428997a624f43ff88b3126e069c1278941051224ec17c800d112e16f4361839a85f32f4c49e86d30ffe2852144cbd3127a24dc1278773034e24dc1278bd3127a1ffc00586d308e6) (q (ReplayFast.packedGroup 6 0x136640f816089a31fcc0b044c3867e211a260c33f1659019e34b8066897b1bac27d44b18e9e155a069c5d101a512be1dd8ae6835b12440d643ef94d20fba094c4910251033e26980ce81fb172407e44ab8ba22d5a01bc6d9006d014e36c8052894b0c047c444a18cba2972031c74f00c506ce2e881b2887b133421e43858bb63f3a109c315070901a6109806888fb11f40ef44758e6e2c5a234cb490071118e51b80c281ef1cd407b44618ab605d222bceab02c102ee05d820c88ab1f747e84247848e0582218c80702c110be72e820088573a7402744299ef205d220fce890071101e784803887f334fc0b043f7976e00e21f9c13f0dbd02c6058827687e31b1c00142f78042135c35f82f687c715ec34042f7837a00841f9429b978e0d0416c83e305e20bdc43a8901053623dc0fac0210ba207d214dc341178e0f8c17889010d020a6c2bd43e3978e0d0416c88ad05fa21bc1f883e3115e00843ee83f38ba236e40fa901508550fc65e38341037a1f721f1c7dd06820bc417e886f01662f1c16c8db887c313fc005429b978e0d0416c82f105ee21d40598db9120107d60de8a4703ea0a6c59a40a191820584178890880b3028402c434181420d0216ec0a105b90f5e05084d887a7028443443cb814213020f4c0a103d10e6e050856483af02840eb409b8142026a0cdc0a103350e3605084ae871302847204387814233fa1bbc0a11d490d560508b68867f02842d143358142174a194c0a11d190c9e0508e748583028425e42b78142393215ac0a11c610abe0508e58850b028471e407f814201fa0f2c0a103c90a060508c8e84f7028419442778142228a10cc0a1129508360508906841302843ae4201814225a20f3c0a1064d077e050896e83bb02843ac41c781421b3a0e2c0a10ebd069e050897a830f02842704175814224b20a0c0a11109048e05085e8823b02842f34117814225f2066c7c90a621d9200bc0cd002e258a066c0cd002e2472066c6551751005e30d8735002e195433a8796802f1d04066801713ce258a066caef0e8212441e940178922028432a874115de005c10c808f11a623ac15180030e51023e580814d0d1501be0508db511b2077448340558142047446c404f8142246a00bc741070d00060508055002e0f24000800300de26cc066811702ea023c0fc804f12ea25ac3f98a41023619142f841158ab23672027c00107920154066811702ea045402740cd80aa0f24000805f0796099c0278115000201541e4805f079608347be80a1002e1b3c0a0800100aa0f2402f83cb04d636fc29d85830afe099c3a280cd0962013c2188329133e107c4b185d104f503360668b3a822b0c1415b843080df028402a818709220f240008123022e023c0fc806f0cc200140598b53022901be0508055030e12440518dbf0a7a39640378960824712443318122830f12441e480010cb636fc0a5853b03b2045c0ba8ba080ab258c02a817b8cb62ea448e405592c60f2416b81c5164e1d440bd8dbf0cde01520bdc01712c60f2416b81c502c206f44d98b27000226fc2ac8753023626543f94161814225d20a0c05b00be0f240008adb1b0609ac1e541178ea2045c100405580aa0012091c53b1b7d045e3a882170082295a047ce1b011d045672c80030c8a028c000839b196617d44a340d9814221a425a406f847612d200bc0a1079200041cd89750da6005c0378dbf01b2023c10681830ab20b5c4a68eab01df028c65940d98792036416b84a10792036416b80ef038a258a05ec0010736000c05e84e881df0f2406c82d100de2b6c6df8017000a15642348115068e045c201811b17ca18bc077411580de36fc2ac8017000a11a41e480d915b62d3c21480ee81b301bc6df80a3014214f408a897480df005c1e4806f01b2048c6a587508247000452b8041022e14bc66140d987920b5c431866f12c501be00b83c90002023c0c1806f05ad023e1a38141069d01be00b8dc512c5005e1e4800100ba016c00b814b028602cc6df84ef01b20d240ba804f07e6023c6d08de5014201ba047c0a106aa01be3658328802f0f242638b2712c5000e001884f00023952001c0031aaa005c3328962802f000c0378d55002e03d44b14017800635540b0808f024627042ac87610a7a005c23687fd088a076404f8455079a2db40bd8963014225d44e085a90fe2061c46d89f105a224243af899f060a172415a888709c602f45614187857609dc0e3417b8e563552091c00300de005c0b0811f8bfe01a42fe40ef81420b4416b81c90e3635d40ef86ab0ebd023e001808f03ce3552047c0a1000605846aa8dbf11b625d41dc890905ce0e3c35b86b3058206ac3f8896280df005c001816100de1894311808f023e03bc7ba411f8006355403789f902c2023c2ae801716c6381a047c0031aaa0584037861913f2023c00b8e0700be0a02047c3c914b2046a037c0a10c0e01bc047411b81421cac19a873081e302843f783351c11023e4ba82470b2e2562037c61f0c3a258c03788a519c62fda037c0a112b2181c3f2897480871cbc3e840178142000c4ba81611aaa084c4e283ed0c0e115c00b86e113723474021901b0fe6046c4b14043800605844e28d5517360ee400b86e107da115c68e88c112120e3c4d688db0d6627e437287f0802f028400181611aaa26b446d89751736) (ReplayFast.packedGroup 6 0x376c0a18b050d5a09bc06841438e9612346ed828b04c20346246874b0d8e0b5c167827b01a21f4a071c0e31fa104fe0a182d681c7038c0b04133800a15ec63040e38462181c164874b0e0e143c071813306e609041c0823d01121b0c45f8d97027a09dc03f8b050b9607bc0f8830f004904f640e820c82670b242d1860704620b243a5850f027a1ab4358857b0b4e1c942c7814d026504f630382c901c61d2c1188707052e143c1fa828b000a04f40a6814b14fd04f62c7813d027e29fa1fac6070592038c3a583bb20250a5e02f84850cba1ab4353823d0b960a5a1f9c6e9072e1c7a1ddc5c9009d0dee298851c8463140428782c90402058407b85130072152428d40e3846205d4164852505921d5c118817501c6340c02742318462181c164875706f61c1c0b0437b8462038c164816106f6161c1fd816b0af63f421bdc2c902c22c84149850f04621d5c208837b14d10d562888515008d08c624a80e305921d5c3038231090a0eec1aa858f02c228ac1f9840513ae28242828eef08de11921ddc23106f73f4416484850cba0fd40b0423184620dec0ba82c9077614962928160877705d41dd8607059215f425381608afb1b1470b452382d615ea1ddc2c91b52148c2ca42318a1e0b2458d8231117e0dee1bd816084630ca4287815d011208c40a085950a02296a118c3ef1fa1057663e820081c70b2428782010c0e36540b08d9701ee183c30880390d8a1b1c0ba88bf0afa0d441b5808905420eec071800516e62cbc0a082d901063efa071c6e90a7a145c118815d01c515f63ab8707164216042be83f5052611c4534841087771b1c45f86c502ea0eec14687cd0282020c3ab835106d6275c044848b0b423d747df45a3891a013a2d0c28d04de1ab22cac607084205820e4c1c918dd0e6e3ab855102d60e6a2c1c4850a2e163a287c2010b06060401c86e91656030c28785859a8222fa143c233050e1be22c1c16104021bbc06186c701cb039445f457f8e9e0dac3838b2105262ebc3588b410d36161c2b8cf2500090ce616f8140866f15747e841c59b2a07120fec0c301cb0ad46a040e386720cdc07280e303f914ee61284f888f7008402740d582da035212ac57b17c907fe12a81fe889f112422785f488db148429d44518d8e0ada227c1f91b4e0d1a1c3c735131e214c56d433b889e125a199c47b0ae50b266cc82190c0e16540b081c506760e1c044833305921d34363836b084222fc280829f01860cf418587cb02810cf61d983471b463af42068b6f150d0b2619986b50676080416480390b2a07140b086110c1e086423684510679159e0568a0a88a30a942288fd0867b0cf40b0453b8a3e011a287c6c702c10026004808c829f0f4c38c406780b6053c033446d80720cf410684950432069c1d0839f0eca2f5426f433384020b241994451841a22fc374871708a21914326802b09be0c847c944518dd21f244188716888b03e41a444218e9a3e521c3c20102c20b241c38333866600e2179c2f302810e1e150833d8d8e22fa199c32902ad08c619e833701c608c20aec33306b9055e37486b8805705740ab802a8677058419ac6c502e90c8645f833505021a0413b42cd86a20cea164c59502c207143038fd10e6a2be416a853b029a0014250804e846f24142288902838b08040ef86091b2d05ee39b873c81eb10ec36380f4800f001c49540f5887603d40bd82cc81eb10ec3328c610c0e03d43328017046e0b2456d83c9023e27ac0e242c98cca03d400b88270d8e07160e283870842281a11bc6070cca17fc07a80170aba023c6fd855901e200146df8ae517720c842d986cd046e0b2415c807d011a0b0435e443b917215bc45a8445117a12442b388af0876143c4604207840e03c2222cc9908da165433d856f116a22e4222900a88db268445f44459182023e33287371bde023c3f7417982f217fc302862708da11122b7c8c1117e06043628265116101c636980708acf159c2b788bc8acf159c45f86d30302005c45d88c1035a109c4e34567918215c42b788bd116a22fc0c086c515d222c40d385670a06126c18584cb10dd15be46086c30ade15fc455857103c115be39c85850b06109c695836b06921cac396826b028e15ba2c2c739077e161445d87ef1171161639c83bf0e56191435b8d33116d160e1dc88ab084e15fe0c086f3100622fa2b8c55d1171159e1df87d6889b1a14226868686070c0c55545658da61c622adc16f0a2a162a171c2a305c5155e2df855a8aab172c2ab450f81ee143a299c2471c7d10962ba8424823f0fb408f44e78dde139a094c3c902511396272856689fb1394299400989ca0022222c4e50889002e27e800a89ef13dc00544f989f2002a07dc0fb00151486290800a89e713cc00540ed81da002a079c0f3001503e607c800a8a3f147c00545518aaa002a28bc5510015145628b800a8a27145400545118a26002a221c51100151106221800a880711040054267940a377c20183b90e360b5c1a7818304ce07243f087ef00011586375848e8abf150c67743c185c20f022adc6190ff1155e18a89de8a5b134c58140498806012228ec6e910c1146636b8a8c8a1f1d0451d40198ba2006210dc329043513fe2ba8f0c89f70efc40040db89a6036a277c7570d19138e2e48a8a863b000c18e44e1861620820edc33f03b5))) (q (ReplayFast.packedGroup 6 0x3ba0ccc0d51b290116361809301aa10ac16e8373068200d413183d30ba20d2c39c8b2b083e011410c802103be0b646c0840900b21b140f981990851016655a805883e701141b0840303e50d2e16e8093085600841a5845b08be0df21a5c341006a1c1c1b58045085603541a584531fa2035416e8093006a008402588bf053e0b642e882b503e62c4a1a5c34b05ba024c215802106fb0dcc2e8843486971b141a5437381aa3f421a5c0d5008a3f441a082dd012600d4215826314ce1c1c1b5802105b217441a581f39c42180c29b81f2869710a406a809305ba10ac1a0803504c60f4c383836b0112086402c834b0302140c28d434b81aa0f4c0258563083d098e3a7826310461f5424389d68297082c763834509e60d2a0a2c14701da051427b8c1502950d861b5833985c200fc333834508090c96285850906c216c43d942e1807e0fb42fe844108060d140028da914190b7e3258770857b0eb44d4877084df199c13740d3829617f202fc0d300ba017a131c74f1f6e1c1c1478b2083ef17f45f8814b8806011a024c5c11abe052c0a4843d008e14b40248c1481ab035402582e1155905fe0bf806481ab012c17088c10876230c06a8429006a0d040fb86ed0dd622ac1b58243116a01ac5058373057a0ac2121c74f0a261c1a0fbc04b05c2230406a809305ba0d0416c824302e61d3c0fb837d051e1052121c04b05c210ec46186d3116a01ac1b9871483ef012c17088c1006a0d043a78b210e0e0dac4de414f964a1dc206ac2dd00960b841a082d901aa23043688a2681ab012c170843b11860d0406a88c106d622ac1d386ed00d6159206ac381085500d604982dd06820b6406a8035052a03942154125852a27dc3a6837e81cb00842ef8d81048607da049c04b01260ce445f4035806a06040a780590dde0494072804a8333140c25c84b50936028c192414f824a0d0401a81990e72053a0ccc12502c1053e1e58fd080b705cc3a7870100b500d61a0804b024a107c595814f03321ba437686eb040202244cd803503f705b4290808a83332cac2c2804a829f22fc14f80030d71049606a804b06820b7416c86d305c210ec461842b024a000c45c814f047601ac2b282bd0969053e010817309ae17046af8cc50296053c5e58c151ecd053e2e8858d0b1601242438c150c85049621580d500960b8416e81fb0682049402c814f116a05cc26b874f070a18f422e83f2829f012c170843b11861b4c2b4806b1569049621582dd00960b841a082d91336189c01a816d019e10a40a788b517ba0494290808b1155049621d88c3143a012a045c0f30dc2022c092414f8da2098a06ac2dd0096365417082df11720d040498625029e0b6421585c5004206ec0cc800516f2035216fc2df05ba012c6ca82e10876024c0a78341187e22e4069842a85bf012c6ca82e108720b7a202c44500090b7e0258d9505c210ec46186070bde0162118c23100b1053e16f814e870b0a3c1228fb685bf012c21d82e1009e012c21d82e11fa219bc645414f829e107c16f840503be05843108384880b012c170840508731884460440585be053c0fd841f070b2aa402c42df85b20d0416e804b05be0b8445a809302e60e1402c8625085600842ed848109ae2e145de8778870b012c16f82e1068222d43618093083e053c0fd8b2b0bd63ffc5538385008e18fc23f89d108550e1604982dd06820e1421542df84320d0402588bf05be05040b9805d05ba0b6423d8d5f09ae013a1bfc37f1485053e02582dd06820b6414a85d70c5618bc3168405029e10e445f821905be13bc0a0443985ba0d0414a804b05b2024c17084ef1169053e595841f00060b741a082950096053c04982e1068205b420f804b05b227fc50e838f115636a4205414f80060b6445f82df028205b40a7838f074e102c6d48088829f15a40a7440588761d0c1708a31009d012e025842a86871d0c14a8d4f16820d0a1fdc35507eb110428b84f685eb100c27b41518eae275c1bf836b13ee208c2458ead1bb61c7421f40dd8a7a130a02dc0dd0d821632025c0c30126012c1a083f502ce05440fd88cf00b6107c16e8aa905ea01621fac8d30186024c16e85d102a2012c01082d907ea134c2498d5e87eb016c061809300960b7411d88cf083e0b642148a0b01461b52137c4410bf90546061809305ba05441a0826f0c56236a137c17f17321d3446d415186820b74061809302fe0b642ef8021052a05446c0417f90ce177c14a826f02fe197406941518042177c7ab848301a6234a02fc5df052a017c2418a9502fd016e46d83410186024c02d81510096233c16e802105b20fd446584d307f626442e888d287f7093c46943f58302030c28184f480b7030c02588cf0302016c03e83f5106a10a21fac6c511b5016e02588cf01860b7416c8b71014601c2025c04b05ba202c469404b85ba0d0426b80c307ea120416c817300b6001446981b70095016e010805a87eb024c1fa82dc80b7016c6af43f589ae008446985d108710fce3a78b210b250e06049831305b90dce04982dd017e07ec21484bf08561b4c55a80590c96021c09386e305eb0a74469426181e6002a043c6d310b21db4170808684830a9417a80b084630f4c55a41f191b6000447941ef868a0d220e2c54907e5038e07181c4829b144c27b414381f613e2068c74b091a) (q (ReplayFast.packedGroup 6 0x1bac2a481050f710e262b485b707121bac38682731172115425d8d150c710e2632584bb14de26843b2837b9c52067a0d8c6c5124a249c14d82730dd6152425e87b70db6232c3d281b116620d0644a8f050b710a460c986c512561b1c45e829b052203fc139895e852325541948341022e09cc25e8290868315a41a086eb0c910dce28b8004868329bc4af82918bd609cc021839f0681064e0c985750d8a1b1c1488039064702d4401429186520a44106832305ef2984044429186520a4447f8b6b14c223a2148c29105ee26bc48142f7865215d417b8929117623b4771829b06a615942a4825784ae298217bc9af052315d445e807511dd0646362892680631e6c25d8d15052200c422581910b350ace0ed8a6103ea21ca11bc90505b211f417e82f71105064e04586c50d8e031c0c9896d12e618244ad41938d8e1b142b4808b018e038c805829b000e08dc194837306f6038c25d895316d61ba4306860b014e29b480b87710eca344c042879b0f760acc23c8cc703250dee07184bb0ad216dc30486150c2638a41bd86eb0c6d0dee5368a6f20310dce07184bb12ce2554308860f092e38a4161c6e909be1f1c2a4837a818f031c7e8895f13422542063c3290656031c100803903be05d46cb88bf10be09dc6ab82c306ee07d416042c384ee00e40ef8d5706ee07d45328140851f1ba4118c5350271031e6c583290586031c4c0890311fe22b41b98230818f0b0c4d08953124a2dac45b86e909760a6c053828f1aae29b43b6838f0ed6031c1eb8e26818f073c0fa887d14fe007c04180c68587259c4958389117a1ba40ca88d703ea40aa112c7bb0449022e045804e84e7144c229847b0aa2145c22c80d3000a0dd407982688117022c48f40ad8efe1d941cc80ac82df1b4c17382a315be0b0c328408b91ee022c139839d073e0e5c1c7816f11c211bc07f8513122a11ee334866705e21112237cb9b119203fc5ad814d07f603ec2a88705000911963b2883d033e1a1222fc76508b7067c0e042f18aa200120b7c645119223842b0816e81171b0c48989190116116c0eb86c50ad23a143a480a708ba345417886c7115d11760e0883d0c2a00ce019868688b71b1448644538a26111422c814c888b19a4333843d800a03e427c40278dda009a112c19f08f220f4344408b922609cc48c81d70d8a243404586450da6089421e843f8a9e29bc6398026887b1b4c25e816e844b022c362864b0c8a089421e82fb05e2245444988af07ab37346e4814907a910f63b28e851a2a0d6a0c8caff032108963dc816e81171b14045822486f310e446286ed14dd089647088c90dda0de2045ce850c8a089446887b908b2144c0a680d30a7a0dd455d808b10f9089611288c90873153c50f42259d0a192c16f876511920b9c68a874904490f16714850c844b067c2a282251349034e4cd80d282df11640a685510a2e001410883c50c75022e0b7808a829b144c0a684031b4e011c0a180f30dc110de36982c3086b2b7c021c0430c9d04ae2a5812b157d10ae2838a7684e709cc02786d30f46247a1b9c18f027109ce361832b0d8e013c6c58e8b009e362c1948913115e09cc0eb8599031e246448b8139956a355c323813906e510a649487df125510267e4807719910a3e47f895312b6255414788d083670b5420481b3079e120c21b441f8c8a1a021c9c3931941070e36981811966028c3e181c288131cd425441c38386255a091c7f10cca06dc09185a8880b1bbc4ae43ff8df6028c056868105a202fc13d43d184ba1c4c3758104879703cc1a443bb8db61f3a1aec35d11f90e9e47e87b7119d0e46201800b006b00d407c8658870b152427f4381865215241ff41f5861e07d21bfc08f1fa10df6379802686e707fc4e1435d929e0e5c473434b86620d720afc15f139a15da1a1c973072e23ba0ccc3e507ce054c0cc43418f7225ca19fc6b709d50ce64a781a111b90b764738c3714c10b3e6398c170e290a3e1ce8d568467242c17d88a68463241457188fe83db07b447b41f387a6128c173842c83db0b9c46441c582e6133c5f441a582722d9a0ccc159107905b61cc839082433f441dd85a30242022459086330a261d2c35886a705261914106870906520712090c6e90e121b1c45f8121165605466a080c282432c84319874b0a52369c7e88121009d051642683488243172424684a10d6208cc5bb40ef888213da05bc3b303860b3c16b830b016d03560b088351299024e1b28338806b03cc5d680fa8033035416e8341003200d4049842b00be3f4206cc7470bf9016614a8743034a0d0c2e58fd080970edc575404982a20f4200cc0d500320582022c4d3019e174401081730091006604982dd08560354025803506820b64131804513ae066400c87070e72107c3628059034e178c7e882630042174414e8167028a10040054059868200d402289d700321c1c39c8b2b083e0b74049842b04c6035411881de80331b14022834105ba024c01a842b01aa0b6402c8019083d0166131818109fa05b40908b8516e212dc05182b501b100661a0804501aa0b7404980350856098c16c833f01de0d0416e80450a42011c147833f13ae024c01a842b04c603540ef82d907a601647dc80191fa1052e391814a803300842e881bb04de07b4002801915d503be10c84fd02da04845c28b71096e) (ReplayFast.packedGroup 6 0x22c447c816f08e60bb447140d18d8603444b28011011603446ee88a707ee256c119c6c715a6230a068c6c301a1072e5638501179a1c1a099c6eb0d72072c38f40d18466034409986d3070908ce099890104f203420fac50718750346099890101a204cc36985130d8e13fc29e857509f200f40708397131222e2068c513002204cc045874b04b61c1c6d380d104d6047608e838281a3144c3a5825b0e0e369c24581f50466145c068800484d7122c48a85df160a08cc353828b0a2e19e2110c99d0c9a20c43b8826d07ca38a42cb822909bd04ce008808b026615d4363829104421ee41cb826a852f200c19884ec844304cc363857504420a46456807511bd0886363874b0266144c6ee8bc70aea0a4401e8075072e15d436988b711760a5c25d86070c1e1594383854f06a234541f3822107c90a5e45b87e511150a4636386d30d8a249447188b106a62fec7c2841f112904ce09988ff0d8e22b46ee8be1112104ce09982798f720e7c375832b091d09ae1cf856082671d2c28981f504b61c1c14b813284b707d428989f70e0603cc134837309f1022e008808b00720ddc12d80c30d8e22fc14f8fd104bb1b1c45f861b041a194c0b785ff0112009c0fc89da84b7022c01c80c316561b1c125c8bf046b0a7c0ab8200824f186c3a5899d0c8a2fc45908126829b153441c408b8d86022c11a814d12ca0044363842707b22cac01387190a7a1ee430d874b0a261c1c29d803c829b08d44b28011011608dc375814c846f186c3a5851307223f1a0a6c2351e6200440458b2b0e32267429e864517e21ee40a642358022022c363861b0bd619ec36286530bfe07e40b783d9046a242c2e7895b11ea230c40e88a6846b009c0edc4270032076c11a88f9086e231a11ac4270032089c1bc804304a215341f288a906a62312113c8e313b622c20b7c6530c361d2c01f8bf116421c1c6d3848b0bc2172c409408b8d8605bc008808b11ba25b411a822712c908d62ba8848844f1724246874b0d8e230c55e8235032a001437781f481172cac363808b004e1792045c6c50d8e022c11380190496144c008816f091a1d2c2b482370466366c29e89511452249c324897e84971bac50c42378022177c246874b0a2607d481182330a2e00141458a090d5e369c1358346846716242c78f9109f1089e0b78011044e0f643dc85c9091a1d2c2898abd046a00142a88fcd0b1e3e3c27c422782de00442e486c7011612343a58abd046a00140fa86eb044e08cc6e84227802205bc246874b0b9208d455e800503ea1bac363808b044e08ce322899d073a136a113c0110e9608d43538af10e062d3c1fe41f58a26064e07c855109f105be48f86c716563a2c2f286c701163cbc00886c70032022c7458b2b133a1c64322853d0f721d2c28984f901e627dc093c70706a2369c1f2848b1621022e4c088c7032a22b2019c2e711b900be37585490e3229b408240118d86004200fc3e9044e0f9a008c08b003e00e4485801104660bf4173888911ba07d44b240118326007c4ad8011005e23d401c86c512e624c425d890b011615a40b78127072a345401988a7053a2592019c5b7166609fc019416f807216dc25d85691c5204ae22e8613038100be47a86c51262242c2f5808b005e25943228b31114e207405dc6c7118500be47a8039121605bc46e4011803e004436384068023007c362895b12e6242c0c9808b0022259401c86c512e616dc49884bb1216022c2b48273005e324422e8039024e00c414e8ff8805f09cc36289310072141c68f86c7010a230a008c931065200bc46e89650c8a0cac01c85b7097617ac1398b311922229c13f80310ca2097412d8c271a2a3804008818d0eed00c6125812b07d100be01c8965065612ec2f582731442324432882790732096c1f28d19196a1ddc115889c803f007c05d832908a1007e05d8329011600c411b8027003e3bb44ce401f8d8a3e1c01385691f0a298421f8717097623bc1cf85b70eca1d9c3dd845b005e11e46638687111e007c1ef8c3d056500c605d832901161b14018892512a225544748eed11fe1914013843f05be0a441eb8b3108350a464a884bb11fe0a441368e0111362cc446882e705950a464a884bb0676112c344882516622a6c4684031817600c411bc8df0d8e20fa018c0bb065200c408b86c5124e12ec21f895f0c9638a414841b18c961c4c25d8d15052100c605d83290326191401385eb011610fc01883d70b6e08dc59888ef0686235c41c82a30a9900c6362843f032606c4325876500620a9475a84bb06f62682018c0310d8e0a6a148c76506b500c60c981b1052212ec21f864b0eca0b7c36388ab072e00c468a819e85231b1426e41b1887e009c2f588ef068620e41288fc3062102ee05d81b1052100ce30a80328523064c07f82731fa100ce2268032836302ec0c9808b0c8a3f441398fd11b2e1ee41bb86c7166222fc1eb8ad304ed02ee0c986c5036202ec14880ff04e62402148c6c511f2241419589010c9609cc37585490f72146417283b08363064c0d8829101fe09cc4a842918d8e0e240d882910652064c2db84bb01fe029c22986b70e920a6c1398569117212ec2db8c0b08b9114e05384bb0b6e29b43b28e2908b50e260d881930d8a03fc139892683630a4419583290326022c322864b0d8e06c41c4895104e6))))) (q (q (q (ReplayFast.packedGroup 6 0x8ec49286e90f6e232c36980290cf631cc38a8a6f13fe238c418838f0f761f0436380d10b760d5c44a8449037a369c0a240d18c8a232c34080c79e0a1672045c02b0da6004465f8715002200ac04589470c8a1934053c0110da608ec15d8011197e00a45378719096a0e3c05182d110861a0405f86c704f5022e65f83a6805715242a18011128e004465f802b0d8e02167e08802805700442a786c5197e248c47e86d300561b1c45a8717071e0e7c227804d0f8a3984042850d158d00ae008854f0d8a08ec65f892311fa20c438987950d8e0a6c45a88031cc2345404182a703a100a6014802b1fa100de28f82f4805700a401b802b041a004410481e9014e0ac4526838f01120ca438a86eb011619a4333800501f20d241a78da70bf6147c00540ab80220f4a053c01100520f4a015c6c7002207a410480370052191404588bf07a600aa045c6eb0dda022422c811c805700dc01481df002207a432586450d8a08343db802b071e0e5c1d08711011200bc10c81750a06069c3e58858805f11640698375079500ae00881e906521c62014c6c30052240401489510d8a004401489450056257c045892680571b1400881e900521b1c4a28117124e00ac08389508057257c014c6c3018e00440f486c5005623e448288ff005200bc36388ad0b6e128c1588a0b0b3a0e3c051818d14fe2242017c02b120a191401488ff0b6e16cc0de88910d8e2b4c4564029818e0044362802b11f2241447f81e9118e00bc36388ad0b6e2ffc26284a3106e33bc3718fa90b3a063c014402f8056231c0158905002207a432580c70d8a23e447f85b7098a1b8c23b87650d8e22b47d488648057004436981e90056031c08084c501a200bc0458e3b014e20ec15886c70d6e0e3c1cf88b7157e32f405182d7037a0f5c44d81891fdd022e00881e90d8e0a6c2db8bff098a022c1588b4707420e7c232408b8b6e2ffc26285470ed2022c1af870f107a3eba017c01103d200bc4688e3b1ab500be262801103d216dc363829b17fe00bc1588b4707420e7c22f402f8a8e10b43b4839d015500ae063810101a200dc008820903d200ac32281130d8e1b4c0838e3b18e623a422c802f023b034c290837501e609847b98706820f192c262811d0b2e1854083402b81a200440f4864b018e0404262802b11a20e741738a170dc611dc68a86c70d6e405c6b988b6805700440f4864b018e13144d086150c2619f43f682df005604ae4168578823b1c2c045876882030344063801103d21b144928461020208ec2a180a710760ac41f8839f17fe0a6c458877104720d7c2a240ab9a3602ac41e81ea82031b14230892501a2031c01b801103d2192c322823b0a860404465890d16621b1c4588f0504721664083c6130cfa00ac2bb41018c8a1b4c2a18c7311c611643258d7d0dc6034c3b2810106b5034606386c512aa00dc00880d10da607a449584c50bd61d5438a82b10d6e0fc41c78d7f117a2afc65e80a305ae2f441e181bd0c2e3612068c645018e1b1449584c5006e17ac00881e90eaa0344089810706761b1c5a3829b0c2e16cc1168229035606f40e988a0822716d450183d6820f165c4aa40d18da635fc46b847d0e32033635b8436818f1b0c00881e9197e2524362892311fa00dc4a180c7133a0d7465f899d071e2d6c41d853d074216dc11d80ff0256040406980470a3e1112063c01112921b1447e81e9018e192c3228943197e248c11d8a6f0e5e1d943df837b0b6e2444598889902262bfa063c011129207a44a18cbf0d8a23f446783a70b6e0b9c65f8923047614640d84037806e077c100801104322aa40f44037806e0044369811d0da607a416e8425155215d43aa82cf11dd022e11c86d314da1f243c04051928e32fc09c40378d86022c00886c5006e140436380c71582211201bc08b002208240f486c5027a1b1c38383511b4e112479386d304760a6c08e81e901a2031c422810714163ea4532803700a2259c623819e80a3150c3748611019a137a01bc54300a200dc14f89a7031a215209ec0110d8a181c36380c6823b07a460b898109461c52068c97f187e01ac41d40c783d2031c4d8408b802207a4362892912462aa449540118022034401c808b1fa21b1c45f820d02de02241cb82a104b9022e0688fd1023a034404480d100221b0c6cb86c7117e022c6ee813d04ed04760688fd101a2004436388bf1b3200e4100812101c6022c3a58ddd023a09dc3838da7070616d43bd42378d722a0c2cf411d8e0618cc36388bf1b32038c6ee82770ef616d455885a90a5e19745bb40d1823a0044361895b0d8e230c485808b01a223d440e88a7024f37744b240d18022034408e816f12c90476008808b01a209ac25d828b1202004404580d10516047401386c70bd61b4c33d8127097a08da13cc2a106a632ac54242379e0e23ac45c8839133a09447e14127804e186c3a5803d072e31cc530853d0c8a317413c411d92021b1c361826b046e1bac30d8f510e96115445c81270ec60e3c3838da70916299443f82910706204c08e865909ae1a4a148c87f061e12b2145c0110116034430d874b0ca605bc23985ff08ce07e42e4803d11ee009c00880d10d8e186c2f586d30e9619ec1cb8c7314c214f413c84bd008609447e1838084f3144c27c870701c20b32135c6c5124e1b1436189250d8e) (ReplayFast.packedGroup 6 0x1b4c6178f1511d22a6457140118d861b1401481a7002200a404786c502ea00ac0c0408f80521b140d3810912a2044c01486c70212023c36980110876060409c80110d8e10ec00b83871d4104e608b813882531bbc15441138d8a249c084c02900220604084811317ba250a089c1090022023c36380290876060409487350cb629c456d811303660ebc15441298876060409485b702732a0466082a8825326640c041098d8a023c01489250d8a1b1c14d88f90da6004421d810912561cd400b865b15b624a463e88e28213039c3f881ab037a0d02073c9230da610ec4948c7d15c6238c78283c9037a2d8c42681c30ea1023e363802900221b1404781a70876060408480e7124d042621d81810212039e0738a811981047656f865082130a6c47c8925002e24ac33287f10b5206ac1a085d11219023e01486c5034e1b1c014801108760604362808f0212044e1328cc082131b1400881810d8e10ec014808f00221b1c21d818101cf1b4c35c829f1502233a047c6d31252068c46540298022023c07380291fa1039e008808f06fe023c3638011030210ec10086ef03f9023e00886c70876023c52481290e660a8407341078d8a39aa047c6c7002206040478107084e0df440141078e6e3f9c58e85591fe619b2047c08f0d8e0044074c43b01d20602080c427162503a63698fdf080a1ae2047c011042a1b1c2138011011e0854073c575100503465b681d880e716dc51081c1107a1a2432882e7073203a2014c47502f619bc1e740118d8a00440398029034e05d4015ca81043100a600886c5034e004403986c500522f6c498402980561b14008802900e6039c06882ad15d9034636984bd0dd6150406840e78da623f425e86eb0a921b4c068c7150a6217ac1dd40ab8a062bb2039c02b0052004403980ab1fa2032c044832901cd02ae039803916560ddc05580d118e20222068c0290056034401580290c3600d408081071cce27d2083cda7069102ae03980aa820300d46d38ba5015901ce015802900221b4c03980cb0202237c0738900820300a4015807301961b4c008810111ea039c4b24101805200ac03980cb0da600440808397020e23aa080c101005200ac03980cb0da60044363829b020e22e447583530dda095c63941078196039c01e4101805200ac03980cb0da6004436288e3124e039e23986c71851032e01a80cb01a3147c1c840cb8e0a369c1a4834d078e082c00280470882148413040ad806e13e4290804680e701cc4b2802b005200442e786c701a2066a039c02b0bd600a433d801101ce01cc1ec8901128a032c056407381ce3cc400881010ec200ac01480e70d8e0a6c2f5867b020e01cc469410781ce0642080c02b0052039c79886d30c36267438c86450a7a0fb40a1852103ed039e36280110d8e0a6c014802b0c3617ac33d86530bfe07e406880e707b2076c2f5867b197e1bb403988c481cf23e446588b1073a0a7c47186ed044d034601580290c36194c2fe8403006a00fc1f681f71b4e0d244fa85210285032e37688ea815b234c47582e70546158c2a3814c81370d34290851f1f4101ce369854313fe10e415886b7086900ae36186c50022069c194802b0402004416480391b2e1b140ba86c7117e1ba411b402b8056259401586c71186004414d86c51262242c4a784c500e62d1c4ad896d0da600a45e88c7d157e23d406886b701ce16d41fb85bb1bba247c06588dd04360f0c26f878b0a8a1b4c63e829b0052125c2808771015a2ce456f8cb507ca06ac1298351130e16b42f980670c0e026c34c870681cf24c4262895b17a22d1c06886b7157e2b4c4538ddd11ba086c67783c30a8a137c369819d0b3a1dc405682ab049a32d2068c95b032a23746ee83f7019b2b4c4534073805601cc4b240a78eee154c21940738056256c01480731bba0fdc11988a680e700ac48588dd05ce1b144988011129e13144ad80a717a21adc369821b0d8e01ac5ea83c309be15143b2816d167201cc1f440bb8c2231fa053c02b005200440538ddd114e0fdc4ad86c715a601aa053c02b11ba065405d408b8936039c274402b81161bac01586d3005219ec00886c50a62029c47c88fd12060ab427384c50ae604b44e640a78116004401586c5014e24a44a385031591029e36986eb002214c4014867b0a3a1eec06684e701a2029c4a240d18a06131419940a78dd61b4c00887150a621edc32280a7119d033600886d3097a1bac2988715009a1e3c3db8719071e191401486c5124e1b1c465823b07fd022e04589010d8a0044015808b124e2514014867b019a257415d86d30dd21f2429884c502020422066ce8f1451022e06682bb0116260400888fd0d8a23e401580290cf603063698531098a14645058bd1108612744e680c10aed0336045802b118e260436282e511f1022e015808b01a203344a986e91a5a1b4c0838028819b00ac04580d1019a13140158011168e00a433d86c5022610947b580a317a21b1c45d811d0d6e0f0c48b86170b9233ec44f81bd155e29fa08ec6d30e2a14c43e4804282271b4c01486e9020f214438a85310f920e3c322804d0f1e1b1c08382bb017e159a083ca0b01460b44340827a819b00a433d8107085e203446a820f019a0ac2083c4c50da61ba429887b70f92282c080cbd102be210a068c08b00561b1449486c50022)) (q (ReplayFast.packedGroup 6 0x8144de40ad80a2004405680eb015a0d8c056805100220344075c10f12310346056805101a2045c09a895e81a317ac01386eb117a252446b823b01fe1b8c1e08042815b03440568953004e250c5b585430439029636980a4815b034407586c70b6e044c08680ac82271ba44bf85d90b3903b609488d481d71b1c2db80d10656014436980eb11aa0a3c45440eb804e0cac075801101da1b1400d831b021a1ba448b802107ba1404013801112ba174453e81bb08023cfc27b410d832a29d2076c0eb15ee0f444f140eb8b6e1b4c4a38cbf046222d2068c0eb11a201440688117026a2542068c02712860cac36280d1124903ae075832b00a2009c07686c7021a044c08b813511a5044e369801107b61bac089410d804e014407580ed021a045c09a88b90b6e38ba09ac99b06c2004208bc01106d607ea086c32b0dd603443628895021a22c2076c8cf197e2264076810d116903b60768010821b1b4c1d685b7053e28f40c684170eca12cc086819f0ef503ae01380410dd6004419586d307b603ac46781138a82278c2988107876204d403840eb804e0104195801101d60344362801a81a31b4c26280d0808300441b5804081a3150406840eb8022014401380eb01db043c48840eb804e32fc0ca88b481a31bac28189a9057a1e4c04540c78a0634f2056c8d50fb622a2052ce3b1569014636380ad004e01443628543014902b636386c500a20f5c06380ad19de21f44378ad310d9031e46888a915a62232056c0c7124902964a188cf124621ec45a8ce51131014e0d7805280a31b1c01380ad00a226142614051815a1b140138e3700220cac00d80510a86006406888d7117a220c14f89a7010634840528acd04561df2068c0190da600441ed8ab511aa220445d829f134e3484566815b04560c940aa40518da6250c4a48947116a16dc29a8050815b1b1401380d1084e034c2a180ad119621c445440d3997e200a068c6c5004e00441b5801b01a2010607680eb1ea603bc5b687530082116406940ef81de10f2068ce3701563ac2056c56302f90106008836b008203cc13080ad08820342075c0ed00221bdc4cd8e7101d60984220800481db0044290851f1336011c105814a815f235c3aa856311dd009e05780270d8a392a02dc05b002102be36180af0d8a009c008874f0da60b0418586c7136e3ada06ecf77016102be0578107004d02be05780110d8a1b1c01384b70da63a1416081731d6e02d6008808f0cce120422c83f2805700ac49240af804e12dc008874f0d8a3a141608173016a144c05780dd0b1902d625d8428815f00441b581730e9e144c121856d0faa18f424083450351023e008874f068a2d6c6958b21011d016e01082630636016a013c6c3004d00a6008874f06d60ecc4db8d2b0e0e0c2412f8028811f03ac517402b925222c400d8e34804f009c4b286c50056009c04780110e9e02bc01e86c70da63c72057c01106d60ecc3f089b71a562d44185830904220722047c9510d8e045c45c80af011e234a057c0110da630bc01e836b159e090a015c02712ca009c36986c712be22e408b8951185e00aa01bc8d1013a254a015c28f12b9009e36280110d8e02bc0138973118603b4015803705b21e840de85aa806f256c49880b5006d00ae00883b316b62c8401540b58da602d2015c0110e9e1f844db802b06160c6205ac0b506fa1ae201bc011118615a42898273006e23d40898c0d14be203c5f7863481db25cc4ad88c300221b4c4b68c7d193623d400688a6804f009c057801105760f6c07641398dd60aec1ed85490a321ee4298814481db1bac36985490f72146429883b10696200a03cc829123100ae0088de10e9e0dac1d98b5b0e0e3bcc14c80299686266a013c0af0d8e1b4c01388b7005209cc61788e88053255445b851300221d3c3698b6b12a62bcc1c7802b14d600a2015c02b0021009e05786c70d8a1b4c03c85b701da09cc01e83a9004e3ad2089c309037a2ec2013c273004e15a428c877102131ea43a483c5158d03b636380af00f2144c2db86c7015e00443a780ed0212200c00886e9004e167400685d8821316dc369801105420a3c476836b001a1c1c550889e81db1b4c45d8c3f12fe2b8c4018d5713861464197822303fd01e628986d3117a01e44b3827311de009c5e4407980221d3c089807905420c2447783d711420dac0c68bfc815f1b14057850101da2b1c49840ed8d8a02bc28986c70da6023c46b88d108c604e409e40af8d8e006436280110e9e042407680af029a24c446e895b118611a40af819506fa0dac0758707053a181c3bd88a682bf15a413988f5181a00dc14e8a5f101e2fbc3e38496806f00dc008414d815e03b436381398d8a004436983db02721bac04788a909b614643dc864b028b30bc1d8408f8dd60654047413984e6109c0138802815f03b436380110e9e0c9c369801102722dac4a980af01fe00ae1b5802b0e0d04f646a88a9185e0a3a09cc1390aea26f209cc5b700220dac567870681db1b1c4b988d7117a0a7c0898967027203b2075c01106d60edc383834901d6266a09cc6eb032903b61398e6511dd00de2a8803709f2129c076899a82271ba44014109923e1b1c084803d0032216c464410983ae00443a7836b0e0e181c2cb8912811f1bac29c88b080572ad46ab853d071e13dc1b38f9c8053) (q (ReplayFast.packedGroup 6 0x1dbc092831b01a2244203cc54317d5013e4ae88d3013a22e2020c065002200ac02788d300f200ac02786c5124e2514723856311d602ac02040d180220a543a685df141205fc4eb82da80cb00440158ddd00f200ac6ee806500220c2402d82950e9a03444a289150bbe28244eb8a27071e278a068c7091bba245400884af06120a543a685df14122a944eb8125144e10545348b45169a28cc1f040658056004418482950e9a019432c83bd177e104a032c0d10c36004414a874d0d5a01945d18ce880f3018c48a405b80f2016a024c173009228fa02dc02b0022015c10086c700b501e601580110612108c7e8402b8d86009c0158fd080b7030c08a88be805700ac02d8011004e03a401c800d01121bb43638bc9117d016e013802b00b608043628027043205d40d380790072040e540818080f3086455481de80b71b140158079004e00e406183d3043205d40d38a810082158c044402b80b620a4015405b820600ac26b805a8207009c06186c70022157401c88bf0056040c11a41158dd23502081c1410d8e030c00c80110aba00e414e805d011e204404440e780220dac19e40d18022186c14a874d061212bc05c8659000a121474140b982d60ef4209409f80220dac1a28410809f00443a686530c362e5a015c04f004f1b1c003c6c3004e004421d87390da6001c015809f0ce615d405c8bc90e6502e604f8011004e1ce40158007077e1cac6d0875315d1027e0158011004e001c5748739077e1cac238843b03021e1c3628a5500a313844a2892710fe140c565402b8022009c0038ae90e720efc395847108761b4c2ae8cf70fde001404f814704ce04ec013802b0022157411d80070e720efc3f7818101722a0436280e71249001e0088027000e157436280d0800f001c3628050800f009c21d802b030208ec0768103108a1b14540800682070f5c0819043053e080a081c6d30b2e271c4a940ed8022093c67b873903021994404817917420012015c011004e00ac07481b9022903a600887390612040a069c01106122ba40de827080571b1401580d1804e0144074807d8cd60042028c94500a2009c4a281811502249a015c6c5004e004421d81810aba08ec015807900fa2a04230407d847600ac03e88d101da232a03ec29f09322f7449440798022093c67b855d0e7219942d781e11012174400281230fed00ae36988cf19823502013c6c70d8600ac4b9895b0b6e230c066802b004e247c4148964804f00ac6c5802b12e6256c2db88c3019a009c015895b00f21b145d5893101a217ac4b985b71186237414f8019129e1b4c00883db0636010447a8c0d123e008410d8bd112ca17440dd80d3023a181c0cf826f093a001403e81670eca2dc40518cba823b1b4c08e868481a7073c13a8b391b02087c3d740d18056009c4a786c512622eac54040798056256c46188dd111201e44538ce5180101e601588c3004e00644448079008223d40e788dd053e1b4c18f80a9074a0e8c42a82c480f300ac444802706710146262892680571b0c363802b12aa22f402883d715a62282028c02b12be01440158078814b29a45c4402b8d8e00aa029c011076634aa015c02700a600ac0528952805703440298051004e1b4c008802b0dda30a406985431651034e3768288805716dc06880530056014436980d3027204a47658113151104e63698f151cde2b8a094c011021b0c2c083cdbb14f2368a069c0530022014401380d300a63b2c06886d31d1e2a22069c6d3001a23b47858ab481a3014c02880271286211445a8cfb113203447e080d281a30044006894480a7014401386d300a603444748c2912a220a448940d1804e014c4a180d100a1014e0158051004e014c3628107034e02fc15d86d30752348c2a186d310b1041e02885b700a6034466f88eb10522382075c5190761034615d801107b60cac05686eb15ee150432581070ac9014e02880270da622d406888e700a630a2068c0270da60044056823b027100ae02882bb004e1b4c00883db0d8a00ac4a1887d116e249404188351cca23a40568b6b12a61ba455a8d570a8e0ec468480d107ae1a1c2b587ca81a303ac056c01106d60ecc3f0802f96a203ea015c0270d8a014436980110b6e00bc06880ad1852044c08683b3005634ac0fc8129187e270c45d41298b6e0374369801107b60a3c51c889f158a06343fa889d064903ae008830906d60ecc3f08b451a56078c60a89cb042d034671b85b7197e22d41548922805f009c36280510da600440568c2901a204341b583b30fc22d4401780fb018e249a017c0110fc200bc37580ea821b1b4c75a89b510e500be0138e370da600441b587e101d6031c2a0802f10ed03ae0798134805f00441d982bb0da60f6c41d87190a6219141d88013005d034643d88b51a76248a056c02700a21b1400880531c6e02b445c80af924e299443f40ad801a20a47e28543037a1fec41d4053922220a44a2405180a202b401380ae80a3014446880ad11d2009c71d856280a300440288053021e232406880ad00a60044028810f143a2382068c01100a2014c08780271221014e01380ad0032109c06986d301a2014c46288a911960ea4691878106b2063c5834053804e02b42db86d300a630a466f4053815a006421381cf00a61bb401e40538da60eb46a1876d139e014c4c540d1815a) (ReplayFast.packedGroup 6 0x365a007c007004e003c1944027855e001a007c00700220ad41df82d4800f1b0c36386c5000e00ac007802700760224047802916421c041058722805300441b5802700361d3c0148707133618a40b8873f1fa2079c02084d701690106047866700221d3c1b58707133605c400d862903ca1cfa01dc00f004e001c015807d007230bc45f402b801e009c6cb88bf004e077c00d804904ed003e00880070036003c577802b114e222c020800680570044003800f15de015c01d802b116e00440038aef12b601060278c2f007900ee00d82410082230a015c011001e015c003804f007a186c577874f005600ec02589308057001c027803d185e00aa027c0110c3610840478b210cae1162015cc050021003e00788bf0056001c02d815d011100ae45f804f005600e2027c007066e0042015c2010dde00440038fd1024231f4044842102a200441b5874f13ee05c4792863107661f840298505028e02dc5a7400f800e003c02d857503020c8c007802a8083006c0088241180900ae003805b007a15d403a802a801f006c008800f009e0104453889f035a1bbc40d86b8809f003c003801112a6256c37781ad01ee1792020c00f0b762b4c01dc43b1185004e1a2800502d6103a007c00f0dd6004400381951809003e003801b0022003c0b98013111a0c2c25885911125004e0038011001e05cc00988d1061612c42c889128027003c00385bb15a600440b988a9061612c42c888ae801f006c007888b112a34ec436400f80360374003800f0026254c49488bb11da22040c682a11599004e003800f0dd6004c4378bc910e5004e003800f002606fc45b4013858216ec05d8be1116222ac54f8e150a0e137c2a48013106204ca01bc6eb0a920a5c3dc402b80223014003400f801e254c5f088ba801f003c4378be110f9003e00788a917c22342007c00f116e34ec492400f8036037400780110fc203841d987090e9e00ac07f801106d6191445c8505157a2db4272402b8b7600441b5832b07b606342cc86070c1e1c1c1178501067d003e5f088ae800f1b1c36281a7000e006c007802b006e03b47e840378302001c45f800f0186068c100402b800e05d410c800f018600e401582b70abe05045408117026a3f42015c0070072001c007824b0185001e36186c5000e006c0158181006e016430d801106d600d404d8420806f08ec0158181001e006400d801107b6010401b895b11ba230c45383f7126225b414f818d093e2f4402740378036003c0158181003200441ed8c29006e22c44928895007624a201bc00f005606040288037116d014600d80510b76227c446809d1115014611d801b02260aa4454806b05c9013e11785988083233c45a894f053e32fc35c402b800e003c008802b035a005c080402b803601041fb802a80830144003800f0022013c195836b0082186c21085011a79014600788cf1982350445a4041808202ac49440418032006c00883db015622c449288950077232c14f8f05007633ea015c95b019a230a007c6c70d860044020874d001e00ac1b583b30fc2014c073830b06322d1416b8f250822060c149821680570154007802b002201043a682bb00c60efc6fa86c504b210ec4f3866100a1018e032857500c60c8a032c5750109018e2ba823b003600441ed853f185223b407f85650c9a06941d84055801e010400d818100aa0162007c02b002201043a6801b0d8a005c30d806300ca0dac1d987e100a610845a88069023233a45128659001e04fa032c01b00ca256c46187a11262229c02588f480cb006c788804f8476006c00883db1852013c47140638082005c00d80cb00b330a401e404b831a072a015c01100821d3445f802b00720efc4f38fd08057012c020801100ae08043748219185e02243f086c501c200aa025c0410022015c02a804b01110156008874d06d60ecc3f080e701e603e418589f702ee1084208829308d9012e008804100ae0572020c6c3004e006c13b83d71b2e010436388bf031a012c0718598809700445748739077e1cac23881810432295436284e102ea37dc0a040418d8e009c45f8d97003609dc0ef80410093326c1004041804e0adc05680390dd600443f080e104321b14015c1750a06284200dc01100360ad419482af0aba034a00dc02b00220104031801b123e157448a40418d8e00ac008874d0092010448a824f05aa0be43ad404180560104008804908761b14025823b052a1d342ef8a091462275c02a80af19ee093c604800480ab00443a6812502fd0126025823b008200ac00d804900221d344a7853f1fb204940bf891e809700ac00d8041002200e41e986c5034e015409280588093010400d81810d8e0a1436288c3126200ac008849d010622244b2891f024a017a020c01b0056004414a8309024e00443a6898f077e032427d401b8056004438480650036018c02480410d8a061c48a8011052a1d342e587e70afe012c3808bf880b700441b5825b0485010636380410aea01942f2404980221d34024404f8a921bac28187b9025a14c40458a910f26053a025c01106d6027c1a28b7b0009006e008802b0d8a016c03280410d8e040400d836b052a013c2e580d10ec21ba42a188d519de22042d4804b0af50346015805b00ca010436380110d8a040400d804f0b9601e4032802b0d8e016c11d8011093a)))) (q (q (ReplayFast.packedGroup 6 0x38c08680cc804301d4045401b80921b2401040038056016402480530092016c36980210d92170c11d80630006040c02b4019800a082c1aa400583260fd400240158a9e0eac6384011802200640248015003622fc106832105020bbc322865b0af609dc03f814100721a5419483c705ed006e008829b002b01e402480110032006c05880151eee0bcc45f401580220064024807900361d5c16c805d02e600a43f48023099e071400a80df0d7e025c2bd8005008e12141498cad0b262f2c3734079802202840428049002200645ef8241116a15bc008804900322f7c12080dd0da60b64614810711550046008807908320122008c329002102ce07987b88023015c059832b0022152405c40b381660464008867b01ca036c1ec87b900ad039602b82c1084e055c02140db823a046401585910a02038c24b80628167012403c80db01ca02cc6bb827b0b7e2ac451683c7183102ce07280db009201e4008811d0166247c03c86dd01fd02ce2df8d77091a155c51680b3078e2c9c26340e581b6015c033801081b701e4024805d02320b04066405d84aa01741f7406781961ee2008c07900920474090801104aa064c280844301c9004600885bf0d9209542a880f90246064c1f08515083a18bc2d280db17ee019a091c16901f2154402e85bf091a135c2ad858b0c5e14441aa8ccb078e048c56c844707c1048e11e828680231b240938123076e0042091c7570b7e15ec09181710249049e3ab81730246064c28885c706a9048e3ab85bf0af6048c092c62f0d4e1aa42458a6282471d5c28a83690b0615c2090c059007a0a84020411d8652016c03c804900ae16fc001411b806a0f8422081ee82331b2403c40ed87660d1a05cc7b901da02e203cc0450109000e00180788183000c06040d580060882003c00701a9028600380a0822f000c2b24001800e000205ec00701790456003811a81e3001c0784113800e406a088c0070639041600187c88203000c53740fd800629b207bc007142503ce003882e81db000c29840eb800e3fa2074c0071ced039e003824681cb001c56b40e3800e10c206dc0071c49035e0038e4881a7001c29940d1800e26ca067c0071dd103360038ed68197001c77240c9800e283a061c0031071018600380608173000c08240b7800e333205ac003098102be001899c815b000c4ff409f8006285a04ec00712d5026e0018718811f001c0ee408b800e236a042c00702c101ae003890880d3001c4434063800e24ba02dc0071299015e00389788097001c4524045800e00844b14023899a1724246802300c6149c122823f0d5e15ec0b584d48043001c0108958805b001c2e8829d079a081a010c02d004201a402f80070cca29f448e402d8006001c010843b0da625c400b896b0d7231f414f81f08043001c4bc80070052016c016805f008a01ac48e80070006253436985d11c9227fc41d838f0c8a2cc441780851dd20b84269802106363f84098899102850116001800700ae00a402d8443005a0164369891d00be17ac022890914da29bc36d87ab0096001c001890911e63b9413c4045800e00a42e8844310520114761804b1dd1017e003867b0a65015e003802900b6110c016895900b21b4c45289fd1936064c4b5805700a9016e003805b005a253457b86450c96022c48e80071662236c50e805e81171b4c6148007129a017e001805e80b7001c48e805b0116001c07f87b90c8a2cc4417408b800e016c2e88045110e20a446d80898a922df203ec0031005016e0038959005a0e34768402d800e25e4016808280ab09bc3da404b83260a72016c06b009600b40018007129a24243698e4908ae035c239896b0f9227fc38a838f10622cd43dd830f022100b6003805900fa012c03581cf00aa00a448e831300b6001c016405b8886064c1f14055800e242436988f31dca0a841a98a611f860154128885d0f5a35cc14140578c0e1342025c00700fa016c02b89710006001c5ef85cb0da6392438a8645010a012c48e4085800e2e1c26c4057800e00a4221805680b7001c4ac80070006016c11d86d3185201f402c8ed31c921c54298871909a2001c001864511e60f6c30382e112d6183c117829f01d5016e03e805b0107001c4b8405b8052001c221805a80fb001c03e8978808b00a418d80cf0b82008402281bb0166036c00240438006152407f8519008501f6035807d000e25c400380ff0f721914340882e80fb001c4b8806b17be236c03a805880bf017c4f140758006065202bc97100ae2472035c00712b201a603280071da1019600383f880c71d5c2e48023091a310c293405f8a82041202dc0231239016600388c080af29442918488808714c402140238b9213342c88cd1004615ec07e8b37051a001202ac003161d014e00c88290481012e5ef804b00bd0146003800312f23924172404f800e23cc00688da80970a5418d80e48093001c4b1404180061ae201dc7570ca617242468b370bc20734146804706aa05c4183858305e100ae003891c8053001c0e34027800e256200dc757052a0c2405c83e2802303e41cd8ccb06a9003e2e48757052a06f418480b9130d000e00180078d8e1b0c01380070da600a40a0800f0036004401587390aba33dc15a830b077e13ec0b3832c80570ca40034029800e1b4c19a80070da622fc00d82771496) (q (ReplayFast.packedGroup 6 0xd6a002c00f00e2003401b4003803a000c002813106aa02341a240298036018c014800f009201c402b832b0da6023c02d80c7000603ac0168051009d00a6007807100ae0024034801b00521d5c00c803f0083003c0388037076602d2014c0570036018c02d80ab005100fe044808a807b0e3c04c80f28027003c03880090b9602cc0298295016e102475e8013014a19740b240378012003c6ef80ed012201dc0368086806701bc0db8f9e805b003c004801d000603bc089853d16da1d4c5da811717222bea010c0fb1e9900761da8211016100260198009002b008c0734009804600540458009006e00cc041806b017e1b4c013801d009609fc01680e9007a1c240c0803f0036018c0718c911442034c01085eb03160dc201fc1810c8a0e3c1cc87310a7a0b8c020403d811601ac02b80f301fa040404f8d19057e0fa2016c01d009600240198015006e009c041800f0c0e0344309861500420e3c0798049007e03c2010c00900d600cc041827f001e0cac7008d19012d00760048033002a022c035800f003a11ac024805701a600b4015401d839e00240198015006e009c045808300d602fc00786d30302015c07980fd00be02bc0248645003a040404f801b0eda013403180e30f3a273c3cc8d15035e058c41985cd07d10076303805507da047c5bc806100f50056011803d001e005404980570a92006c0318117071e29ea00ac2bb0066020c004806b017e1b4c0c0805700be03f4080876d0ed6273c00a8021009609fc00e8bec802b003c00a8049037a0b4a049c03d00020f2416880a30cda26b47be40558c0e015406840118022029a001c093000502d62ea80028167155400140b19a52000a056c9e50005029610980028147177400140a19ef6000a04ccdcd0005025e0088776812b347400140918602000a043c2b9000501fe1b6800280f30dbc001407186ca000a037c1970005014e18a8002807b0c1400140338066012432d85a90b9200aa005c355001500ce011802b00360024013803300ae0194029803d01e602cc0048021009601ac03180e31a2a125c2b4800f0da61404005809d153e02ec16140538012015c02d803d01e602b201ec00f007a0122005c00b0005006601a826900320d32005c035001500f600185c9145a0f1c2ee403380660c4c015403380061b3403180590a560122005c00b000a100c0c240158006065c0da400980061b2c001800f00de00243d8803c8013000c007801500de00240478033007b043c015400980060c5c1b2818113ca0ee4694806d04be0ae4205809502ce0022019c003062e0d941d9840d04be03b200ac015005500a6001800f06ca00d40288ddf01150056001810f09c60122007c029001e00840078029006e00ac001801509560122014c053001e00e40018053002a06040078079140e0e2c051807100b5005600780150042003c00a8037000600541ea8048802b000c3658053001e00e4029800f00f2015c024800f05b2029403f80bf0066006c369803d00c6020c0718029075200540488549010d02461fd808d8cce110440c407f80a6003c01c8033007a015c029800f0da602fc11d80790576016c04180d71a460ea442c4053801e014c03a806f800602640154053809220a40154033801e01fc02980330d4601bc18981ec8067003c029807f0066003c0f980b480ff00ac0018053021e003c029807480fb0244001407980960ba4045407581160bac0344067800606dc54e4053801e014c02480210006172c6e68dc90dfe052455c405380922f7c029800e80c3023400140538072138c015403980960bfc034403780d60b9c04540338066242a010c06b05f6012a007c023007a012400780210056004400184ab00ca03d42cb8026801f00ac00186cb00ae003c029800f00ae006c033800301c62b443dc4029804e020c04e81111aae0cbc020400f807a003c010c0210115003e0078083004e1b4c02b803d0752039c02482bb1052012c00d8063005201ac0658c7304fe38041f48d19025e1b6c3b687710eca1e943b5826d033e2fb457f8039089500a60018083004e1b4c02b805f00360ea407380150ee200a405189e1094a0e3c3338441013620641fd80d68053038c03180610211003e011802b00ae003c065803d00921b4c00d806301c600dc014808a806f01ac0808027008a336c032809d0e920352007c02b0036015c01e8049006e003a029c0cf0f7100ee055805a801f018c01380570da6014c2b4803b013a038c03e82a301160054007806502121dd43b8805d8c9a02ba029c06300a60166028808a80a7016c33d80570576035c06040478ca60362022c303000500c600184890a463eea014c2a30081008e365800280430a8c03e401b8d9a000a008c2a50007021402c80110106006c2de804b00060a6c02280290041006e010801b00c6000c14d801101c6020c03580450092011c02b818103ea2a04014804b04fe00c402980230079014e1a982a107260fac69082be808f0aec001829b0022020c03580450da6012408080fd0eda273c6bb804b04fe2fb436980030036018c008808300d603f4080876d0ed6324c00e403989920072011c3c90002199401140299aee0122011c0030022296408a401b80060a6c00d4003810a0124011855d0005008e02480590046014c015402380b2008406480490036) (ReplayFast.packedGroup 4 0x66004801b00c601a42648e288027000c035810100ad00460248057000601ac00d8063001201a4002809d0016009c54f82fd0992003c19586d3039e00f404d84f100221d943d684df02b2007a008c153026e0314008400b873e0172002c00300d6015c3698005010603f400584bd0eca0072005c00900d2009c00d80630992000c03582fd000a012400585690da6015c04180fd0026012c13f81010eca00640cf8aff0896089200cc1591a260faa009c00f00ae1b4c01e8033015e026c322853d02860d5403f820b103213cc1a6400b80ae006c031800900d2000c03580050106003c17e84c900b603dc58f804900160e3c01e804b102a0d44017834880171b4c07e81050ee202bc1f4827d0cfe04aa002c5eb0036018c004806900ae132400786d30cf60014021800b00fe0062002c67b001e17ac00d8063001201a4001806b05fa015c369805b01ee02ac0828035009200141c78349012a01e42018a24800b02bc50d80c28007000c06980030092015c00d80290eae001400980410115004e004808900d100163ab8569013a002400d8027000a004c045807500962a7c05d800900d2018c2648e150f8e042c0408ae08053006c0318049000a0162001c049001e015c0048069003600a40018005007d007600d8063001201a426480271c52))) (q (ReplayFast.packedGroup 3 0x46c5ae8ba700f9000e0118002800b27741634003801201a4007800305fa00e403a806b001a0122001c00501a6006c0318003000a020c0048069099206040138c910092003c008806b0026001c2b485eb00161c24195883d0032185434280730ca2022c12483c901e10066035808309be025c3b2819904920e3c0784013801201a40c086d310550046056855d061a038429e80bc801713242154007801201a400d80630006060402d80070a06132a002c00900d2003c00180170002022c0c081a10922016a001c00501a6009c002809d153e19ec008804b0176000c00c84de8007004c02b800300d6001404e800b0ec9) (q (ReplayFast.packedGroup 2 0x1940158045011600f402b806b001201a42da80a9000a02ba003c023000e003c02481d500ae01c400180650036018c01580310075001e011800f00920754038800306560194027801b000e018c0188050800f000c2da805300120094050804900ce003c03880210012014c007804900ce00340388035008e) (ReplayFast.packedGroup 1 0x428003002a003c00280170002022c248805b001206046a68068800b008c00380490006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438096 : (runProg 6 (evenMask 217) (s2438096,get4 s2438096 0) p2438096).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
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
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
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
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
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
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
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
  intro h33 h35 h43 h58 h62 h64 h122 h125 h188
  have u33 := posOk (f:=f) (i:=33) ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mpr h33)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u33 (R u1 Z7 1) 33)
  have u3 := (R u33 (R u1 Z11 1) 33)
  have u9 := (R u33 (R u1 Z16 1) 33)
  have u17 := (R u33 (R u1 Z17 1) 33)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u97 := (R u33 Z1640 33)
  have u34 := (R u35 (R u33 (R u1 Z1644 1) 33) 35)
  have u37 := (R u35 (R u33 (R u1 Z1653 1) 33) 35)
  have u41 := (R u35 (R u33 (R u1 Z1655 1) 33) 35)
  have u49 := (R u35 (R u33 (R u1 Z1656 1) 33) 35)
  have u99 := (R u35 Z1746 35)
  have u36 := (R u43 (R u35 (R u33 Z1748 33) 35) 43)
  have u39 := (R u43 (R u35 (R u33 Z1757 33) 35) 43)
  have u51 := (R u43 (R u35 (R u33 Z1760 33) 35) 43)
  have u107 := (R u43 Z2170 43)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2438096 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z3936 u62 62),(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1027 u5 5) u17 17),Z1625,(R Z2750 u125 125)⟩,⟨⟨Z434,Z4027,Z434,Z434⟩,Z1184,Z2042,Z2875⟩,⟨⟨Z633,(R Z4096 u51 51),Z633,Z633⟩,Z1402,Z2329,(R u122 Z3201 122)⟩,⟨(R u65 Z824 65),Z1525,Z2465,Z3388⟩⟩,⟨⟨⟨Z187,Z3972,Z187,Z187⟩,(R u6 Z1060 6),(R Z1743 u97 97),Z2784⟩,⟨⟨Z473,Z4044,Z473,Z473⟩,(R u57 Z1223 57),(R u122 Z2155 122),Z2902⟩,⟨⟨(R u70 Z677 70),Z4114,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1421,Z2365,Z3245⟩,⟨Z886,Z1544,(R u122 Z2581 122),Z3500⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z3991 u36 36),(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1100 70),Z1886,Z2804⟩,⟨⟨Z528,(R Z4061 u62 62),Z528,Z528⟩,(R Z1344 u155 155),(R u43 Z2230 43),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨(R u71 Z721 71),Z4139,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1457,Z2385,Z3298⟩,⟨Z937,Z1569,Z2675,Z3742⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4009,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1142 71),(R u70 Z1950 70),Z2840⟩,⟨⟨Z580,(R Z4078 u36 36),Z580,Z580⟩,Z1379,(R Z2273 u107 107),(R u122 Z3092 122)⟩,⟨⟨Z760,(R Z4155 u51 51),Z760,Z760⟩,(R Z1505 u62 62),(R Z2430 u107 107),Z3318⟩,⟨Z984,Z1595,Z2693,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3946,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1037,Z1633,Z2754⟩,⟨⟨(R (R Z443 u2 2) u9 9),Z4031,(R (R Z443 u2 2) u9 9),(R (R Z443 u2 2) u9 9)⟩,Z1194,Z2049,(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R u6 Z647 6),(R Z4100 u62 62),(R u6 Z647 6),(R u6 Z647 6)⟩,Z1406,Z2340,Z3211⟩,⟨Z856,Z1531,Z2482,Z3415⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3979,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u6 Z1073 6),Z1838,Z2788⟩,⟨⟨(R u43 Z484 43),Z4048,(R u43 Z484 43),(R u43 Z484 43)⟩,Z1277,(R u122 Z2160 122),Z2907⟩,⟨⟨(R u7 Z688 7),Z4118,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1427,Z2369,(R (R Z3258 u123 123) u125 125)⟩,⟨Z897,Z1549,(R (R (R Z2641 u99 99) u113 113) u123 123),Z3519⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3997,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1110,Z1905,Z2810⟩,⟨⟨(R Z552 u140 140),(R Z4065 u36 36),(R Z552 u140 140),(R Z552 u140 140)⟩,Z1353,Z2239,(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨(R u71 Z729 71),Z4143,(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R Z1477 u89 89) u125 125),(R u43 Z2394 43),Z3303⟩,⟨Z947,Z1573,Z2679,Z3756⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4013,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1150 71),(R u71 Z1993 71),Z2845⟩,⟨⟨(R (R Z602 u5 5) u9 9),Z4083,(R (R Z602 u5 5) u9 9),(R (R Z602 u5 5) u9 9)⟩,Z1384,(R (R Z2299 u41 41) u173 173),(R u57 Z3116 57)⟩,⟨⟨Z772,Z4159,Z772,Z772⟩,Z1510,Z2435,Z3352⟩,⟨Z992,(R (R Z1612 u64 64) u160 160),Z2699,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3954,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1045,Z1637,Z2760⟩,⟨⟨Z453,Z4035,Z453,Z453⟩,Z1202,Z2060,Z2889⟩,⟨⟨(R u6 Z653 6),(R Z4105 u36 36),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1410,Z2356,Z3229⟩,⟨(R (R Z866 u2 2) u17 17),Z1535,Z2486,Z3441⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3983,(R u6 Z263 6),(R u6 Z263 6)⟩,(R Z1079 u150 150),(R Z1846 u99 99),Z2793⟩,⟨⟨Z503,Z4052,Z503,Z503⟩,(R (R Z1293 u58 58) u154 154),(R Z2165 u105 105),Z2911⟩,⟨⟨(R u7 Z700 7),Z4122,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1440,Z2376,(R (R Z3263 u123 123) u125 125)⟩,⟨(R (R (R Z924 u3 3) u17 17) u51 51),Z1555,(R (R Z2645 u99 99) u123 123),Z3550⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4001,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u7 Z1120 7),(R u70 Z1935 70),(R (R Z2832 u39 39) u51 51)⟩,⟨⟨Z559,Z4070,Z559,Z559⟩,(R (R Z1371 u89 89) u123 123),Z2263,(R u57 Z3000 57)⟩,⟨⟨Z739,(R Z4147 u51 51),Z739,Z739⟩,Z1481,Z2410,Z3307⟩,⟨Z952,Z1579,Z2683,Z3825⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z4017,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1156 71),(R u71 Z2004 71),Z2850⟩,⟨⟨Z613,Z4087,Z613,Z613⟩,Z1388,Z2306,(R u57 Z3123 57)⟩,⟨⟨Z781,(R Z4163 u62 62),Z781,Z781⟩,Z1514,Z2450,Z3375⟩,⟨Z1000,Z1616,(R (R Z2722 u49 49) u181 181),Z3918⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3964,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1054 u69 69),Z1731,Z2780⟩,⟨⟨Z463,Z4040,Z463,Z463⟩,Z1212,(R (R (R Z2139 u34 34) u41 41) u170 170),Z2894⟩,⟨⟨(R u70 Z668 70),(R Z4109 u36 36),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1415,Z2360,(R (R Z3234 u64 64) u191 191)⟩,⟨Z875,Z1539,(R (R (R Z2563 u49 49) u58 58) u178 178),Z3472⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3987,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u70 Z1093 70),(R Z1850 u99 99),Z2800⟩,⟨⟨(R Z524 u107 107),(R Z4057 u51 51),(R Z524 u107 107),(R Z524 u107 107)⟩,(R Z1316 u89 89),(R u43 Z2224 43),(R (R (R u57 (R (R Z2929 u41 41) u49 49) 57) u58 58) u185 185)⟩,⟨⟨(R u7 Z706 7),Z4135,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1451 u157 157),Z2380,Z3294⟩,⟨Z929,Z1564,Z2660,Z3613⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4005,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u7 Z1127 7),(R u70 Z1944 70),Z2836⟩,⟨⟨Z576,Z4074,Z576,Z576⟩,Z1375,Z2268,(R u57 Z3012 57)⟩,⟨⟨Z751,(R Z4151 u62 62),Z751,Z751⟩,Z1486,Z2418,Z3311⟩,⟨Z978,Z1586,Z2687,Z3868⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4023,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1172,(R (R Z2033 u36 36) u39 39),Z2858⟩,⟨⟨Z622,Z4091,Z622,Z622⟩,Z1392,(R (R Z2325 u105 105) u125 125),(R u122 Z3196 122)⟩,⟨⟨Z789,(R Z4167 u62 62),Z789,Z789⟩,Z1519,(R (R Z2461 u64 64) u176 176),Z3382⟩,⟨Z1004,Z1621,Z2736,(R Z3928 u51 51)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3938,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1031,Z1626,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z437,Z4028,Z437,Z437⟩,Z1186,Z2043,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R u6 Z638 6),Z4097,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1403,Z2330,(R u122 Z3202 122)⟩,⟨(R u65 Z830 65),Z1528,Z2467,Z3390⟩⟩,⟨⟨⟨Z188,Z3974,Z188,Z188⟩,(R u6 Z1063 6),(R Z1744 u97 97),Z2785⟩,⟨⟨Z474,Z4045,Z474,Z474⟩,(R u57 Z1229 57),Z2156,Z2903⟩,⟨⟨(R u70 Z679 70),Z4115,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1423,Z2366,Z3246⟩,⟨Z894,Z1545,Z2583,Z3501⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z3992 u36 36),(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1102 70),Z1892,Z2805⟩,⟨⟨Z532,Z4062,Z532,Z532⟩,(R Z1345 u155 155),(R u43 Z2233 43),(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨(R u71 Z723 71),Z4140,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1462,(R u43 Z2388 43),Z3299⟩,⟨Z939,Z1570,Z2676,Z3743⟩⟩,⟨⟨⟨Z315,Z4010,Z315,Z315⟩,(R u71 Z1144 71),(R u70 Z1951 70),Z2841⟩,⟨⟨Z590,Z4079,Z590,Z590⟩,Z1380,(R Z2274 u107 107),(R u122 Z3093 122)⟩,⟨⟨Z761,(R (R Z4156 u51 51) u62 62),Z761,Z761⟩,(R Z1506 u62 62),(R Z2431 u107 107),Z3320⟩,⟨Z985,Z1601,Z2694,Z3904⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3948,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,Z1039,Z1634,Z2756⟩,⟨⟨Z448,Z4032,Z448,Z448⟩,Z1196,Z2051,Z2886⟩,⟨⟨(R u6 Z648 6),Z4101,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1407,Z2342,Z3225⟩,⟨Z858,Z1532,Z2483,Z3422⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3980,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u6 Z1074 6),Z1839,Z2790⟩,⟨⟨(R u43 Z493 43),Z4049,(R u43 Z493 43),(R u43 Z493 43)⟩,Z1286,Z2161,Z2908⟩,⟨⟨(R u7 Z691 7),Z4119,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1428,Z2371,(R (R Z3259 u123 123) u125 125)⟩,⟨Z898,Z1550,(R (R Z2642 u113 113) u123 123),Z3524⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3998,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u7 Z1113 7),(R u6 Z1920 6),Z2815⟩,⟨⟨(R Z553 u140 140),Z4066,(R Z553 u140 140),(R Z553 u140 140)⟩,Z1354,Z2242,(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨(R u71 Z730 71),Z4144,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1478 u125 125),(R u43 Z2395 43),Z3304⟩,⟨Z949,Z1575,Z2680,Z3817⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4014,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u71 Z1152 71),(R u71 Z1994 71),Z2846⟩,⟨⟨Z609,(R Z4084 u51 51),Z609,Z609⟩,Z1385,(R (R (R Z2301 u37 37) u41 41) u173 173),(R u57 Z3117 57)⟩,⟨⟨Z775,(R Z4160 u62 62),Z775,Z775⟩,Z1511,Z2437,Z3353⟩,⟨Z995,(R (R Z1613 u64 64) u160 160),Z2700,Z3912⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z3956 u36 36),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1048,Z1638,Z2765⟩,⟨⟨Z454,(R Z4036 u36 36),Z454,Z454⟩,Z1204,Z2061,Z2890⟩,⟨⟨(R u70 Z661 70),(R Z4106 u36 36),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1411,Z2357,Z3231⟩,⟨(R (R Z868 u2 2) u17 17),Z1536,Z2487,Z3443⟩⟩,⟨⟨⟨(R u6 (R (R Z264 u2 2) u5 5) 6),Z3984,(R u6 (R (R Z264 u2 2) u5 5) 6),(R u6 (R (R Z264 u2 2) u5 5) 6)⟩,(R u70 Z1086 70),(R Z1847 u99 99),Z2794⟩,⟨⟨Z506,Z4054,Z506,Z506⟩,(R (R Z1295 u58 58) u154 154),(R u43 (R u35 Z2188 35) 43),(R u57 Z2919 57)⟩,⟨⟨(R u7 Z701 7),Z4132,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1442,Z2377,Z3291⟩,⟨Z925,Z1561,(R (R (R Z2646 u99 99) u113 113) u123 123),Z3602⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4002,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u7 Z1122 7),(R u70 Z1938 70),Z2833⟩,⟨⟨Z560,(R Z4071 u51 51),Z560,Z560⟩,(R (R Z1372 u89 89) u123 123),Z2264,(R u57 (R u43 Z3002 43) 57)⟩,⟨⟨Z745,Z4148,Z745,Z745⟩,Z1482,Z2411,Z3308⟩,⟨(R Z973 u148 148),Z1581,Z2684,Z3854⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z4018,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1158,(R Z2005 u99 99),Z2855⟩,⟨⟨Z616,(R Z4088 u62 62),Z616,Z616⟩,Z1389,Z2311,(R u57 Z3124 57)⟩,⟨⟨Z784,Z4164,Z784,Z784⟩,Z1516,(R (R Z2456 u64 64) u176 176),Z3376⟩,⟨Z1001,Z1617,(R (R (R Z2723 u37 37) u49 49) u181 181),Z3922⟩⟩⟩,⟨⟨⟨⟨Z141,Z3966,Z141,Z141⟩,(R Z1055 u69 69),Z1733,Z2781⟩,⟨⟨Z468,Z4041,Z468,Z468⟩,Z1213,(R (R (R Z2140 u41 41) u58 58) u170 170),Z2895⟩,⟨⟨(R u70 Z673 70),(R Z4110 u36 36),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1418,Z2361,(R (R Z3235 u64 64) u191 191)⟩,⟨Z876,Z1540,(R (R (R Z2564 u34 34) u49 49) u178 178),Z3489⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3988,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u70 Z1095 70),Z1851,Z2801⟩,⟨⟨(R Z525 u107 107),Z4058,(R Z525 u107 107),(R Z525 u107 107)⟩,Z1322,(R u43 Z2226 43),(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨(R u71 Z714 71),Z4136,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1452 u157 157),Z2381,Z3295⟩,⟨Z931,Z1565,Z2662,Z3689⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4006,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1129 7),(R u70 Z1946 70),Z2837⟩,⟨⟨Z577,(R Z4075 u62 62),Z577,Z577⟩,Z1376,Z2269,(R u57 (R u43 Z3015 43) 57)⟩,⟨⟨Z752,Z4152,Z752,Z752⟩,Z1487,Z2422,Z3313⟩,⟨Z979,Z1587,Z2689,Z3871⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z4024,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1174,(R (R Z2034 u36 36) u39 39),Z2859⟩,⟨⟨Z625,Z4093,Z625,Z625⟩,Z1393,(R Z2326 u125 125),(R u122 Z3197 122)⟩,⟨Z790,Z1520,Z2462,Z3384⟩,⟨Z1013,Z1622,Z2742,Z3930⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3942,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1034,Z1627,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z440,Z4029,Z440,Z440⟩,Z1190,Z2045,(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R u6 Z642 6),Z4098,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1404,Z2334,(R u122 Z3203 122)⟩,⟨(R (R Z840 u89 89) u113 113),Z1529,Z2470,Z3412⟩⟩,⟨⟨⟨Z189,(R Z3976 u62 62),Z189,Z189⟩,(R u6 Z1069 6),Z1745,Z2786⟩,⟨⟨Z480,(R Z4046 u62 62),Z480,Z480⟩,Z1269,(R u122 Z2157 122),Z2904⟩,⟨⟨Z682,Z4116,Z682,Z682⟩,Z1424,Z2367,Z3247⟩,⟨Z895,Z1546,(R Z2590 u113 113),Z3505⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3993,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1103 70),(R (R Z1900 u69 69) u97 97),Z2806⟩,⟨⟨(R Z550 u140 140),Z4063,(R Z550 u140 140),(R Z550 u140 140)⟩,(R Z1346 u155 155),Z2235,(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨(R u71 Z726 71),(R Z4141 u51 51),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1468,(R u43 Z2389 43),Z3300⟩,⟨Z942,Z1571,Z2677,Z3746⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),(R Z4011 u62 62),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1146 71),Z1952,Z2843⟩,⟨⟨Z596,Z4081,Z596,Z596⟩,Z1381,Z2276,(R u122 Z3094 122)⟩,⟨⟨Z763,(R Z4157 u51 51),Z763,Z763⟩,Z1508,(R Z2433 u107 107),Z3328⟩,⟨Z986,(R (R Z1609 u64 64) u160 160),Z2695,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3950,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1041,Z1635,Z2757⟩,⟨⟨Z450,Z4033,Z450,Z450⟩,Z1198,Z2054,Z2887⟩,⟨⟨(R u6 Z650 6),(R Z4102 u36 36),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1408,(R Z2353 u62 62),Z3226⟩,⟨Z860,Z1533,Z2484,Z3425⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3981,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u6 Z1076 6),Z1841,Z2791⟩,⟨⟨(R (R Z495 u3 3) u9 9),Z4050,(R (R Z495 u3 3) u9 9),(R (R Z495 u3 3) u9 9)⟩,(R (R Z1291 u58 58) u154 154),(R u122 Z2162 122),Z2909⟩,⟨⟨(R u7 Z694 7),Z4120,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1429,Z2372,(R (R Z3260 u123 123) u125 125)⟩,⟨Z903,Z1552,(R (R Z2643 u99 99) u113 113),Z3545⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u39 39),Z3999,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u39 39)⟩,(R u7 Z1116 7),(R u6 Z1921 6),Z2821⟩,⟨⟨Z556,Z4068,Z556,Z556⟩,Z1365,Z2260,(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨(R u71 Z732 71),(R Z4145 u62 62),(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1479 u89 89) u125 125),Z2398,Z3305⟩,⟨Z950,Z1576,Z2681,Z3823⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z4015,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1153 71),(R u71 Z1999 71),Z2847⟩,⟨⟨Z610,Z4085,Z610,Z610⟩,Z1386,(R (R (R Z2302 u37 37) u41 41) u173 173),(R u57 Z3118 57)⟩,⟨⟨Z777,Z4161,Z777,Z777⟩,Z1512,Z2439,Z3372⟩,⟨Z998,Z1614,Z2702,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3958,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1051 u69 69),Z1639,Z2766⟩,⟨⟨Z459,Z4037,Z459,Z459⟩,Z1207,Z2117,Z2891⟩,⟨⟨(R u70 Z664 70),(R (R Z4107 u36 36) u51 51),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1412,Z2358,(R (R Z3232 u64 64) u191 191)⟩,⟨Z872,Z1537,Z2541,Z3469⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3985,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u70 Z1089 70),(R Z1848 u99 99),Z2796⟩,⟨⟨Z512,Z4055,Z512,Z512⟩,Z1307,(R (R u43 (R Z2193 u41 41) 43) u171 171),(R u57 Z2922 57)⟩,⟨⟨(R u7 Z703 7),Z4133,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1449 u157 157),Z2378,Z3292⟩,⟨Z926,Z1562,Z2647,Z3603⟩⟩,⟨⟨⟨(R u71 Z308 71),(R Z4003 u51 51),(R u71 Z308 71),(R u71 Z308 71)⟩,(R u7 Z1124 7),(R u70 Z1940 70),Z2834⟩,⟨⟨Z574,Z4072,Z574,Z574⟩,(R Z1373 u123 123),Z2266,(R u57 Z3003 57)⟩,⟨⟨Z746,Z4149,Z746,Z746⟩,Z1483,Z2412,Z3309⟩,⟨(R Z976 u148 148),Z1584,Z2685,Z3865⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4019,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1163,Z2011,Z2856⟩,⟨⟨Z618,Z4089,Z618,Z618⟩,Z1390,Z2317,(R Z3129 u62 62)⟩,⟨⟨Z786,(R Z4165 u62 62),Z786,Z786⟩,Z1517,(R (R Z2458 u64 64) u176 176),Z3378⟩,⟨Z1002,Z1619,(R (R (R Z2726 u37 37) u49 49) u181 181),Z3924⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u36 36),(R Z3968 u51 51),(R (R (R Z163 u2 2) u3 3) u36 36),(R (R (R Z163 u2 2) u3 3) u36 36)⟩,(R Z1056 u69 69),(R Z1741 u97 97),Z2782⟩,⟨⟨Z469,(R Z4042 u51 51),Z469,Z469⟩,Z1214,(R (R (R (R Z2141 u34 34) u41 41) u58 58) u170 170),Z2896⟩,⟨⟨(R u70 Z674 70),(R (R Z4111 u36 36) u62 62),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1419,Z2362,(R (R Z3236 u64 64) u191 191)⟩,⟨Z882,Z1541,(R (R (R (R Z2565 u34 34) u49 49) u58 58) u178 178),Z3491⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3989,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u70 Z1097 70),Z1880,Z2802⟩,⟨⟨(R Z526 u107 107),Z4059,(R Z526 u107 107),(R Z526 u107 107)⟩,Z1328,(R u43 Z2227 43),(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨(R u71 Z717 71),Z4137,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1453 u157 157),Z2382,Z3296⟩,⟨Z933,Z1566,Z2665,Z3690⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4007,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1130 7),(R u70 Z1947 70),Z2838⟩,⟨⟨Z578,Z4076,Z578,Z578⟩,Z1377,(R Z2270 u107 107),Z3052⟩,⟨⟨Z755,(R Z4153 u51 51),Z755,Z755⟩,Z1492,Z2424,Z3315⟩,⟨Z981,Z1590,Z2690,Z3898⟩⟩,⟨⟨⟨Z421,Z4025,Z421,Z421⟩,Z1178,Z2038,Z2862⟩,⟨⟨(R Z627 u69 69),Z4094,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1394,(R (R Z2327 u105 105) u125 125),Z3198⟩,⟨Z791,Z1522,Z2463,Z3385⟩,⟨Z1019,Z1623,(R (R Z2747 u113 113) u125 125),Z3932⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3944,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1035,Z1628,Z2753⟩,⟨⟨(R (R Z442 u2 2) u9 9),(R Z4030 u62 62),(R (R Z442 u2 2) u9 9),(R (R Z442 u2 2) u9 9)⟩,Z1193,Z2048,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R u6 Z644 6),Z4099,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1405,Z2336,(R Z3208 u125 125)⟩,⟨Z845,Z1530,Z2476,Z3413⟩⟩,⟨⟨⟨Z190,Z3978,Z190,Z190⟩,(R u6 Z1071 6),Z1837,Z2787⟩,⟨⟨(R u43 Z481 43),Z4047,(R u43 Z481 43),(R u43 Z481 43)⟩,Z1275,(R u122 Z2159 122),Z2906⟩,⟨⟨Z686,(R Z4117 u51 51),Z686,Z686⟩,Z1425,Z2368,Z3257⟩,⟨Z896,Z1547,Z2627,Z3517⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3994,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1105,(R (R Z1901 u69 69) u97 97),Z2808⟩,⟨⟨(R Z551 u140 140),Z4064,(R Z551 u140 140),(R Z551 u140 140)⟩,(R Z1347 u155 155),Z2236,(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨(R u71 Z727 71),Z4142,(R u71 Z727 71),(R u71 Z727 71)⟩,(R (R Z1476 u89 89) u125 125),Z2392,Z3302⟩,⟨Z945,Z1572,Z2678,Z3749⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),(R Z4012 u62 62),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1148 71),(R u71 Z1988 71),Z2844⟩,⟨⟨(R (R Z601 u5 5) u9 9),Z4082,(R (R Z601 u5 5) u9 9),(R (R Z601 u5 5) u9 9)⟩,Z1382,(R (R (R Z2297 u37 37) u41 41) u173 173),(R Z3103 u123 123)⟩,⟨⟨Z771,Z4158,Z771,Z771⟩,Z1509,(R Z2434 u107 107),Z3351⟩,⟨Z987,(R (R Z1610 u64 64) u160 160),Z2697,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3952,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1043,Z1636,Z2759⟩,⟨⟨Z451,Z4034,Z451,Z451⟩,Z1200,Z2059,Z2888⟩,⟨⟨(R u6 Z651 6),(R Z4104 u36 36),(R u6 Z651 6),(R u6 Z651 6)⟩,Z1409,(R Z2354 u62 62),Z3227⟩,⟨Z863,Z1534,Z2485,Z3427⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3982,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u6 Z1077 6),Z1842,Z2792⟩,⟨⟨Z501,(R Z4051 u36 36),Z501,Z501⟩,(R (R Z1292 u58 58) u154 154),(R u122 Z2163 122),Z2910⟩,⟨⟨(R u7 Z695 7),(R Z4121 u62 62),(R u7 Z695 7),(R u7 Z695 7)⟩,Z1439,Z2374,(R Z3261 u125 125)⟩,⟨(R (R (R Z921 u3 3) u17 17) u51 51),Z1553,(R (R (R Z2644 u99 99) u113 113) u123 123),Z3546⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4000,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u7 Z1118 7),(R u6 Z1925 6),(R (R Z2829 u39 39) u51 51)⟩,⟨⟨Z557,Z4069,Z557,Z557⟩,(R (R Z1370 u89 89) u123 123),Z2262,(R u122 Z2998 122)⟩,⟨⟨Z735,Z4146,Z735,Z735⟩,(R (R Z1480 u89 89) u125 125),(R u43 Z2401 43),Z3306⟩,⟨Z951,Z1578,Z2682,Z3824⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z4016,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u71 Z1155 71),(R u71 Z2000 71),Z2849⟩,⟨⟨Z612,Z4086,Z612,Z612⟩,Z1387,Z2304,(R u57 Z3122 57)⟩,⟨⟨Z778,Z4162,Z778,Z778⟩,Z1513,Z2444,Z3373⟩,⟨Z999,Z1615,(R (R (R Z2721 u37 37) u49 49) u181 181),(R Z3916 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3962,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1053 u69 69),Z1730,(R Z2777 u62 62)⟩,⟨⟨Z460,Z4039,Z460,Z460⟩,Z1210,(R (R (R (R Z2138 u34 34) u41 41) u58 58) u170 170),Z2893⟩,⟨⟨(R u70 Z667 70),(R Z4108 u36 36),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1413,Z2359,(R (R Z3233 u64 64) u191 191)⟩,⟨Z873,Z1538,(R (R (R (R Z2562 u34 34) u49 49) u58 58) u178 178),Z3470⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3986,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u70 Z1091 70),(R Z1849 u99 99),Z2797⟩,⟨⟨(R Z522 u107 107),Z4056,(R Z522 u107 107),(R Z522 u107 107)⟩,(R u122 Z1308 122),Z2223,(R u57 Z2925 57)⟩,⟨⟨(R u7 Z704 7),(R Z4134 u51 51),(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1450 u157 157),Z2379,Z3293⟩,⟨Z928,Z1563,Z2658,Z3610⟩⟩,⟨⟨⟨(R u71 Z309 71),(R Z4004 u51 51),(R u71 Z309 71),(R u71 Z309 71)⟩,(R u7 Z1126 7),(R u70 Z1941 70),Z2835⟩,⟨⟨Z575,Z4073,Z575,Z575⟩,(R (R Z1374 u89 89) u123 123),Z2267,(R u57 (R u43 Z3011 43) 57)⟩,⟨⟨Z749,Z4150,Z749,Z749⟩,Z1484,Z2416,Z3310⟩,⟨(R Z977 u148 148),Z1585,Z2686,Z3866⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4021,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1168,Z2025,Z2857⟩,⟨⟨Z619,(R Z4090 u36 36),Z619,Z619⟩,Z1391,(R (R Z2323 u105 105) u125 125),(R u122 Z3195 122)⟩,⟨⟨Z787,Z4166,Z787,Z787⟩,Z1518,(R (R Z2460 u64 64) u176 176),Z3380⟩,⟨Z1003,Z1620,Z2729,Z3926⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u36 36),Z3970,(R (R (R Z164 u2 2) u3 3) u36 36),(R (R (R Z164 u2 2) u3 3) u36 36)⟩,Z1057,(R Z1742 u97 97),Z2783⟩,⟨⟨Z472,Z4043,Z472,Z472⟩,(R u57 Z1220 57),Z2154,Z2901⟩,⟨⟨(R u70 Z676 70),(R Z4112 u36 36),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1420,Z2363,(R Z3237 u191 191)⟩,⟨Z884,Z1543,(R (R (R (R Z2566 u34 34) u49 49) u58 58) u178 178),Z3495⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3990,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u70 Z1099 70),Z1881,Z2803⟩,⟨⟨Z527,Z4060,Z527,Z527⟩,Z1334,(R u43 Z2229 43),(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨(R u71 Z720 71),(R Z4138 u62 62),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1456,(R u43 Z2383 43),Z3297⟩,⟨Z935,Z1567,Z2674,Z3696⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4008,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1139 71),(R u70 Z1949 70),Z2839⟩,⟨⟨Z579,Z4077,Z579,Z579⟩,Z1378,(R Z2272 u107 107),(R u122 Z3089 122)⟩,⟨⟨Z758,(R Z4154 u51 51),Z758,Z758⟩,Z1493,(R Z2429 u107 107),Z3316⟩,⟨Z982,Z1592,Z2692,Z3901⟩⟩,⟨⟨⟨Z433,(R Z4026 u51 51),Z433,Z433⟩,Z1181,Z2039,Z2869⟩,⟨⟨(R Z628 u69 69),Z4095,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1395,(R (R Z2328 u105 105) u125 125),Z3200⟩,⟨(R u65 Z821 65),Z1523,Z2464,Z3386⟩,⟨(R (R Z1025 u5 5) u17 17),Z1624,(R (R Z2748 u113 113) u125 125),Z3934⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438096 ok2438096)
