import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2477428 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 3359067) (lf 548899) (lf 548899)) (lf 35737416605737) (lf 981897982156300482) (lf 130307900350637)) (node (node (lf 117108525670547) (lf 1638533) (lf 117108525670547) (lf 117108525670547)) (lf 1107989974220161190) (lf 1558312547454246938) (lf 132507192107241)) (node (node (lf 8338730055520019054755) (lf 2031633) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 139101174472877) (lf 1153045214564942032) (lf 14020088513050138345532)) (node (node (lf 8560118009301034123428) (lf 125357211287616) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1597507) (lf 132506789404901) (lf 3227907))) (node (node (node (lf 1351813) (lf 3391851) (lf 1351813) (lf 1351813)) (lf 8855301943827497320592) (lf 14832771277) (lf 1957999)) (node (node (lf 102815008776339) (lf 2031749) (lf 102815008776339) (lf 102815008776339)) (lf 1531963) (lf 999919527894007962) (lf 9445818464107210014928)) (node (node (lf 125906229436579) (lf 128654135607336) (lf 125906229436579) (lf 125906229436579)) (lf 106115691405495) (lf 15772459235) (lf 1720444884832075838)) (node (node (lf 129205167038635) (lf 17047289982) (lf 129205167038635) (lf 129205167038635)) (lf 117111478853827) (lf 136905372803273) (lf 3260687))) (node (node (node (lf 1679493) (lf 3506547) (lf 1679493) (lf 1679493)) (lf 12550824083) (lf 16040714439) (lf 69826438291503)) (node (node (lf 14832378013) (lf 15436144742) (lf 14832378013) (lf 14832378013)) (lf 855787295844221098) (lf 123709890928797) (lf 17114800375)) (node (node (lf 127004935774371) (lf 16644472884) (lf 127004935774371) (lf 127004935774371)) (lf 7084410014100092207262) (lf 128108474425541) (lf 1153061708313116862)) (node (node (lf 90673421238059478307651620) (lf 138553095848026) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 127007486189767) (lf 131407546245291) (lf 3195179))) (node (node (node (lf 1695903) (lf 3473791) (lf 1695903) (lf 1695903)) (lf 846777897163571348) (lf 14698586323) (lf 140203773452495)) (node (node (lf 1008894837821505680) (lf 1638417) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 68723839311917) (lf 140202699612319) (lf 8523849851)) (node (node (lf 1333091880732508196) (lf 105565599039546) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 106115691389105) (lf 128108608643239) (lf 141304224686273)) (node (node (lf 4228243495) (lf 131956831289446) (lf 4228243495) (lf 4228243495)) (lf 1044949476249731208) (lf 68726792478821) (lf 3522875)))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 1597573) (lf 1597573)) (lf 97318524526761) (lf 1679437) (lf 132507057823949)) (node (node (lf 954848892909928580) (lf 14630821978) (lf 954848892909928580) (lf 954848892909928580)) (lf 106115288719529) (lf 122610379350171) (lf 132507192074449)) (node (node (lf 55528894275619) (lf 17046683665) (lf 55528894275619) (lf 55528894275619)) (lf 7084401006900703232156) (lf 1153045214564843680) (lf 141304224653501)) (node (node (lf 8560118009301034107016) (lf 16644571200) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 14161584323) (lf 136905372803303) (lf 3449251))) (node (node (node (lf 1630343) (lf 3285391) (lf 1630343) (lf 1630343)) (lf 3959857203) (lf 15906611405) (lf 62129856929839)) (node (node (lf 837756402579759250) (lf 17046741118) (lf 837756402579759250) (lf 837756402579759250)) (lf 94905178124558541550665754) (lf 1567303803656044572) (lf 9445818464106941382832)) (node (node (lf 125906229502117) (lf 139649252048936) (lf 125906229502117) (lf 125906229502117)) (lf 106115691372719) (lf 15504007363) (lf 141304358953183)) (node (node (lf 129205167022243) (lf 15436775526) (lf 129205167022243) (lf 129205167022243)) (lf 125908377182403) (lf 9150666052579048063176) (lf 3195163))) (node (node (node (lf 918828892453732484) (lf 3187075) (lf 918828892453732484) (lf 918828892453732484)) (lf 1387141674136125476) (lf 1513254010252525584) (lf 132507192090831)) (node (node (lf 8117414157133615939732) (lf 16912539772) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 855786745484361882) (lf 139103053717661) (lf 17114783927)) (node (node (lf 100617059360931) (lf 12886392896) (lf 100617059360931) (lf 100617059360931)) (lf 9371810785588483047582) (lf 130307766132933) (lf 141304359002337)) (node (node (lf 15906218155) (lf 15705309290) (lf 15906218155) (lf 15906218155)) (lf 1035941177416278150) (lf 131407411962059) (lf 3522861))) (node (node (node (lf 663569) (lf 1187973) (lf 663569) (lf 663569)) (lf 105015777091763) (lf 14698569875) (lf 8855513644349823500462)) (node (node (lf 2617548835) (lf 14630469649) (lf 2617548835) (lf 2617548835)) (lf 106115557187765) (lf 1144037465621381278) (lf 8523833451)) (node (node (lf 101716168335525) (lf 15033909306) (lf 101716168335525) (lf 101716168335525)) (lf 106115557171377) (lf 135805324288167) (lf 141303956119745)) (node (node (lf 12819243183) (lf 131957099724906) (lf 12819243183) (lf 12819243183)) (lf 58829979607107) (lf 68727060930661) (lf 3408193)))) (node (node (node (node (lf 1335443) (lf 3424613) (lf 1335443) (lf 1335443)) (lf 132503030849705) (lf 6241787981) (lf 139104127590605)) (node (node (lf 50031738724379) (lf 15301910628) (lf 50031738724379) (lf 50031738724379)) (lf 136902151184565) (lf 122610245066955) (lf 141303419347177)) (node (node (lf 55528894341157) (lf 102265856147496) (lf 55528894341157) (lf 55528894341157)) (lf 9298010295745849426076) (lf 7181475939) (lf 140754468831420)) (node (node (lf 58827831861283) (lf 14631370842) (lf 58827831861283) (lf 58827831861283)) (lf 15235342531) (lf 136904835915945) (lf 3178765))) (node (node (node (lf 368657) (lf 3441009) (lf 368657) (lf 368657)) (lf 12282405043) (lf 14027448523) (lf 69826572574799)) (node (node (lf 6241624093) (lf 1491079) (lf 6241624093) (lf 6241624093)) (lf 105016045559963) (lf 123709890977949) (lf 203417839222834)) (node (node (lf 8412526040113556504708) (lf 13423247412) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 140200686117023) (lf 8634112179769926238370) (lf 141304358756543)) (node (node (lf 1053944579064422562) (lf 16913170556) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 125908377247941) (lf 9150666052579047833768) (lf 3227941))) (node (node (node (lf 148439304618000) (lf 3416479) (lf 148439304618000) (lf 148439304618000)) (lf 169328817643556) (lf 132506252353743) (lf 132507192058031)) (node (node (lf 12819095707) (lf 12080021521) (lf 12819095707) (lf 12819095707)) (lf 68723839311931) (lf 9298154428528259072156) (lf 141303956299961)) (node (node (lf 6715398561535624495238) (lf 1835190) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1441187619047702576) (lf 1062977070778040516) (lf 141304358969537)) (node (node (lf 12684992677) (lf 17047486590) (lf 12684992677) (lf 12684992677)) (lf 110514274869385) (lf 1071986469458690250) (lf 3375413))) (node (node (node (lf 1712273) (lf 12080685108) (lf 1712273) (lf 1712273)) (lf 135802102669479) (lf 121510330671253) (lf 1974385)) (node (node (lf 11208532131) (lf 15301640209) (lf 11208532131) (lf 11208532131)) (lf 103916399665325) (lf 123710025212065) (lf 8255266875)) (node (node (lf 101716168335497) (lf 131953878499386) (lf 101716168335497) (lf 101716168335497)) (lf 106115288670369) (lf 127008828350631) (lf 9482770506747171569856)) (node (node (lf 16040452267) (lf 16644964464) (lf 16040452267) (lf 16040452267)) (lf 129206509478091) (lf 68726792429613) (lf 3547567)))) (node (node (node (node (lf 303109) (lf 3408231) (lf 303109) (lf 303109)) (lf 132504104607917) (lf 13758980293) (lf 8855504637150434525356)) (node (node (lf 120407194837147) (lf 15704563818) (lf 120407194837147) (lf 120407194837147)) (lf 1116998273120780468) (lf 999920078253867210) (lf 141303419347121)) (node (node (lf 99517145063587) (lf 119858042454056) (lf 99517145063587) (lf 99517145063587)) (lf 69823350956091) (lf 6913024067) (lf 2089087)) (node (node (lf 102816082665643) (lf 15705112682) (lf 102816082665643) (lf 102816082665643)) (lf 1613893) (lf 132506789388457) (lf 3293453))) (node (node (node (lf 1417361) (lf 3359091) (lf 1417361) (lf 1417361)) (lf 12550856883) (lf 13893198023) (lf 61030076833839)) (node (node (lf 12684861595) (lf 1736839) (lf 12684861595) (lf 12684861595)) (lf 105015911276715) (lf 139103053766861) (lf 1859795)) (node (node (lf 56628003282983) (lf 125356405981236) (lf 56628003282983) (lf 56628003282983)) (lf 140200551866543) (lf 1603336999258325028) (lf 140203773386943)) (node (node (lf 7315234859) (lf 126458467762266) (lf 7315234859) (lf 7315234859)) (lf 8412670172895966150788) (lf 109412288176133265261609002) (lf 3424553))) (node (node (node (lf 1302663) (lf 3359103) (lf 1302663) (lf 1302663)) (lf 103916265447573) (lf 8265082710607389065360) (lf 131407411994831)) (node (node (lf 123705863954589) (lf 12482723857) (lf 123705863954589) (lf 123705863954589)) (lf 68723570860077) (lf 123710025195679) (lf 1153058410315186360)) (node (node (lf 8486322024707295297670) (lf 16107618416) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 106115691421881) (lf 1062977070777794724) (lf 141304224751857)) (node (node (lf 3288719403) (lf 16644866148) (lf 3288719403) (lf 3288719403)) (lf 936859236700815496) (lf 1071985919098699946) (lf 3522869))) (node (node (node (lf 12013756563) (lf 12483338298) (lf 12013756563) (lf 12013756563)) (lf 9076653869361651925158) (lf 990909030104334484) (lf 13577312605488510795824)) (node (node (lf 11476983971) (lf 15704342545) (lf 11476983971) (lf 11476983971)) (lf 139100906021021) (lf 141302345474257) (lf 68726792364093)) (node (node (lf 128105521160357) (lf 13423345728) (lf 128105521160357) (lf 128105521160357)) (lf 9445602264933595545760) (lf 8781695141208057757862) (lf 3162371)) (node (node (lf 8781505959783715651750) (lf 17047683198) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 120410416439491) (lf 132507057873101) (lf 3293515))))) (node (node (node (node (node (lf 141841429446660) (lf 3391835) (lf 141841429446660) (lf 141841429446660)) (lf 62126769446957) (lf 1053955576194228418) (lf 139104127639757)) (node (node (lf 117110136283283) (lf 1736709) (lf 117110136283283) (lf 117110136283283)) (lf 106115288719541) (lf 1558312547386998810) (lf 141303419363565)) (node (node (lf 1351717) (lf 2031761) (lf 1351717) (lf 1351717)) (lf 139101174472861) (lf 1013431976714698912) (lf 14020088513050138345532)) (node (node (lf 8560081976655523119240) (lf 126456722931776) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 5033730115) (lf 136904835916005) (lf 3260675))) (node (node (node (lf 1613957) (lf 3441003) (lf 1613957) (lf 1613957)) (lf 8855301943827497287824) (lf 15906513101) (lf 62129856929895)) (node (node (lf 120407194820755) (lf 16912449541) (lf 120407194820755) (lf 120407194820755)) (lf 34638710399019) (lf 1810525) (lf 9445818464107210014896)) (node (node (lf 99517413531813) (lf 131952670539816) (lf 99517413531813) (lf 99517413531813)) (lf 106115691405487) (lf 15369789635) (lf 210015244632126)) (node (node (lf 102816082649251) (lf 14631469146) (lf 102816082649251) (lf 102816082649251)) (lf 125907571876035) (lf 136905372803241) (lf 3293455))) (node (node (node (lf 1417373) (lf 3539315) (lf 1417373) (lf 1417373)) (lf 6863008549520194945170) (lf 16040845519) (lf 110621361574202983892762670)) (node (node (lf 12684861589) (lf 15704580202) (lf 12684861589) (lf 12684861589)) (lf 855787295844221082) (lf 139103322218701) (lf 16712130791)) (node (node (lf 100617059377319) (lf 138550545711156) (lf 100617059377319) (lf 100617059377319)) (lf 9371810785588751548590) (lf 128108474425509) (lf 1148553160883421374)) (node (node (lf 11879686315) (lf 139652607492186) (lf 11879686315) (lf 11879686315)) (lf 127007486173379) (lf 130307900334283) (lf 3244331))) (node (node (node (lf 1695919) (lf 3506559) (lf 1695919) (lf 1695919)) (lf 828761849185206420) (lf 14295916739) (lf 140203773452463)) (node (node (lf 1008911880453079184) (lf 1638545) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 68723839311901) (lf 1144037465621479630) (lf 8389615723)) (node (node (lf 162730942472230) (lf 13423296570) (lf 162730942472230) (lf 162730942472230)) (lf 106115691389089) (lf 135805726957799) (lf 141304224555201)) (node (node (lf 7449600047) (lf 16644882534) (lf 7449600047) (lf 7449600047)) (lf 1663051) (lf 59930565189677) (lf 3277119)))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 1204359) (lf 1204359)) (lf 106114751783085) (lf 6241755211) (lf 132507057823917)) (node (node (lf 954862087049461892) (lf 1835013) (lf 954862087049461892) (lf 954862087049461892)) (lf 136902151184567) (lf 121510733439179) (lf 132507192074417)) (node (node (lf 29140078370853) (lf 17046839422) (lf 29140078370853) (lf 29140078370853)) (lf 9298023808194401697964) (lf 1153045214430625952) (lf 141304224522429)) (node (node (lf 1400875) (lf 138551351017536) (lf 1400875) (lf 1400875)) (lf 15235326147) (lf 132506789404873) (lf 3482023))) (node (node (node (lf 756683911430455428) (lf 3342703) (lf 756683911430455428) (lf 756683911430455428)) (lf 3557187619) (lf 8707854109071898132676) (lf 69826572574823)) (node (node (lf 981871590655615122) (lf 1187975) (lf 981871590655615122) (lf 981871590655615122)) (lf 94905178115550791936065562) (lf 123709890978005) (lf 9445818463007429755056)) (node (node (lf 6641602578041397330052) (lf 12215287860) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 106115691372703) (lf 15504007331) (lf 141304358953151)) (node (node (lf 837765199746654370) (lf 15705210986) (lf 837765199746654370) (lf 837765199746654370)) (lf 117111747322053) (lf 9150666052579048063144) (lf 3277083))) (node (node (node (lf 385041) (lf 3219847) (lf 385041) (lf 385041)) (lf 169328817643570) (lf 123709085573325) (lf 132507192090799)) (node (node (lf 10805829787) (lf 17046757502) (lf 10805829787) (lf 10805829787)) (lf 1548349) (lf 9298167940976811344076) (lf 16577781943)) (node (node (lf 127005338427555) (lf 1638582) (lf 127005338427555) (lf 127005338427555)) (lf 9371806279240076607646) (lf 130307766132901) (lf 141304359002305)) (node (node (lf 11879686309) (lf 16107962480) (lf 11879686309) (lf 11879686309)) (lf 1035941177349128326) (lf 131407411962027) (lf 3211569))) (node (node (node (lf 1187977) (lf 11274616837) (lf 1187977) (lf 1187977)) (lf 101717107957927) (lf 981901281160872082) (lf 9372026984762365821102)) (node (node (lf 2885984291) (lf 14630920282) (lf 2885984291) (lf 2885984291)) (lf 106115557187757) (lf 1144036915530023070) (lf 8523833435)) (node (node (lf 128104447402149) (lf 125356808634426) (lf 128104447402149) (lf 128104447402149)) (lf 106115557171361) (lf 128108608413863) (lf 141303419248833)) (node (node (lf 16040468655) (lf 16644915306) (lf 16040468655) (lf 16040468655)) (lf 12175256455500821782594) (lf 68727060930637) (lf 3440961)))) (node (node (node (node (lf 1597587) (lf 3457381) (lf 1597587) (lf 1597587)) (lf 132504104607919) (lf 6241755205) (lf 139104127590573)) (node (node (lf 155035032059931) (lf 15435874309) (lf 155035032059931) (lf 155035032059931)) (lf 136901614280873) (lf 122610245066907) (lf 132507057856721)) (node (node (lf 88253503491431971867082756) (lf 105564391079976) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 9298023808193998979228) (lf 6778806339) (lf 140754468700348)) (node (node (lf 10994520702001000833058) (lf 1835208) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 14161633475) (lf 128108608430249) (lf 3195149))) (node (node (node (lf 630801) (lf 3457393) (lf 630801) (lf 630801)) (lf 12550840499) (lf 14027448519) (lf 69826572574767)) (node (node (lf 1279072875734867994) (lf 12483354682) (lf 1279072875734867994) (lf 1279072875734867994)) (lf 103916399648939) (lf 121510733455565) (lf 2023651)) (node (node (lf 8412526040113757855876) (lf 14228553780) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 105015911309487) (lf 1876069) (lf 140204310388959)) (node (node (lf 1417261) (lf 17047388286) (lf 1417261) (lf 1417261)) (lf 7822338331541218279556) (lf 9150666052578913616040) (lf 3309861))) (node (node (node (lf 1302673) (lf 3441021) (lf 1302673) (lf 1302673)) (lf 101716973740181) (lf 123709085556937) (lf 140203907735759)) (node (node (lf 14966579355) (lf 12080783412) (lf 14966579355) (lf 14966579355)) (lf 33539064504365) (lf 9298167940976408625308) (lf 136905775456441)) (node (node (lf 8486285992611741450374) (lf 15302312036) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 175926223028284) (lf 1062977070778040484) (lf 141304358904033)) (node (node (lf 15906218149) (lf 126459138850916) (lf 15906218149) (lf 15906218149)) (lf 128107132035269) (lf 1071986469458690218) (lf 3391797))) (node (node (node (lf 10403094675) (lf 1490949) (lf 10403094675) (lf 10403094675)) (lf 105015642841255) (lf 120960574963908) (lf 62129856946225)) (node (node (lf 11476967587) (lf 15302008932) (lf 11476967587) (lf 11476967587)) (lf 103916399665309) (lf 141302345490641) (lf 8255135803)) (node (node (lf 128105521160359) (lf 16644522042) (lf 128105521160359) (lf 128105521160359)) (lf 141300197695649) (lf 131407143297191) (lf 9482770506746634698944)) (node (node (lf 12819226791) (lf 138554572243056) (lf 12819226791) (lf 12819226791)) (lf 120410282221763) (lf 110016382146554406048989228) (lf 3195205)))) (node (node (node (node (lf 565253) (lf 3424615) (lf 565253) (lf 565253)) (lf 132504104607913) (lf 14832738507) (lf 9298240007368015970476)) (node (node (lf 102814874558611) (lf 16107044869) (lf 102814874558611) (lf 102814874558611)) (lf 1116994424628740264) (lf 999920078253867162) (lf 141303419314385)) (node (node (lf 125905424130211) (lf 15033761832) (lf 125905424130211) (lf 125905424130211)) (lf 69823350956079) (lf 6913024035) (lf 210015244730478)) (node (node (lf 129204361732267) (lf 16107765872) (lf 129204361732267) (lf 129204361732267)) (lf 55530505150531) (lf 136904835899593) (lf 3326221))) (node (node (node (lf 1679505) (lf 3391859) (lf 1679505) (lf 1679505)) (lf 12282388643) (lf 14966972619) (lf 69826438324303)) (node (node (lf 14832345243) (lf 14630838362) (lf 14832345243) (lf 14832345243)) (lf 105015911276699) (lf 139103053766813) (lf 1859763)) (node (node (lf 1324083581899038754) (lf 126455917625396) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 140200551866527) (lf 13134568224772871192612) (lf 1153061708850118878)) (node (node (lf 3288703013) (lf 128657491050586) (lf 3288703013) (lf 3288703013)) (lf 8412670172896167501956) (lf 109412288167125515646877738) (lf 3457321))) (node (node (node (lf 1433735) (lf 3383707) (lf 1433735) (lf 1433735)) (lf 101716973625493) (lf 8855378520966094717072) (lf 131407411994799)) (node (node (lf 123708011454623) (lf 12483436602) (lf 123708011454623) (lf 123708011454623)) (lf 68723570860061) (lf 140202833862863) (lf 140754200477880)) (node (node (lf 1384489) (lf 2031798) (lf 1384489) (lf 1384489)) (lf 106115691421873) (lf 1892455) (lf 141304224751841)) (node (node (lf 3288719399) (lf 138553766936676) (lf 3288719399) (lf 3288719399)) (lf 8560226109437932765320) (lf 1941613) (lf 3359035))) (node (node (node (lf 14161240211) (lf 12885426181) (lf 14161240211) (lf 14161240211)) (lf 1107989974287311026) (lf 120960574849172) (lf 13577312605488510795824)) (node (node (lf 12013854883) (lf 15704662122) (lf 12013854883) (lf 12013854883)) (lf 106115557138605) (lf 123709890896033) (lf 1711436586065690716)) (node (node (lf 101716705222793) (lf 14228652096) (lf 101716705222793) (lf 101716705222793)) (lf 9445602264933595480224) (lf 9076843046387410583718) (lf 3187075)) (node (node (lf 1450033) (lf 139654889193596) (lf 1450033) (lf 1450033)) (lf 129206509461699) (lf 132507057873069) (lf 3178833))))) (node (node (node (node (node (lf 1204357) (lf 3490139) (lf 1204357) (lf 1204357)) (lf 62126769446953) (lf 1053962173263995074) (lf 139104127639725)) (node (node (lf 117110136348821) (lf 1736837) (lf 117110136348821) (lf 117110136348821)) (lf 101717107974313) (lf 122610379350227) (lf 132507192107217)) (node (node (lf 29139809902627) (lf 16912449553) (lf 29139809902627) (lf 29139809902627)) (lf 139100905971885) (lf 1153045214564941984) (lf 1711436585126035516)) (node (node (lf 8560118005452542083208) (lf 128655746220096) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 13356277955) (lf 128108608659657) (lf 3350935))) (node (node (node (lf 1122439) (lf 3457387) (lf 1122439) (lf 1122439)) (lf 8855301943827363070096) (lf 14832738501) (lf 69826572574827)) (node (node (lf 120409073901723) (lf 16912523388) (lf 120409073901723) (lf 120409073901723)) (lf 33539064487979) (lf 68725718605901) (lf 8892402629997261095088)) (node (node (lf 125905692598437) (lf 16644374568) (lf 125905692598437) (lf 125905692598437)) (lf 106115691405471) (lf 15369789603) (lf 1720444884832075838)) (node (node (lf 129204361715875) (lf 1835220) (lf 129204361715875) (lf 129204361715875)) (lf 117111747289283) (lf 132506789159081) (lf 3326223))) (node (node (node (lf 1679517) (lf 3252619) (lf 1679517) (lf 1679517)) (lf 1482805) (lf 8781650092566125297862) (lf 132507192090855)) (node (node (lf 14832345237) (lf 16107233392) (lf 14832345237) (lf 14832345237)) (lf 855787295844155546) (lf 139103322218653) (lf 16712130743)) (node (node (lf 127005338443943) (lf 139650057355316) (lf 127005338443943) (lf 127005338443943)) (lf 9371810785588751548574) (lf 130307497681093) (lf 141304359002361)) (node (node (lf 11611234469) (lf 15302656100) (lf 11611234469) (lf 11611234469)) (lf 927851487757353094) (lf 130307900334251) (lf 3309867))) (node (node (node (lf 927837191354318982) (lf 3539327) (lf 927837191354318982) (lf 927837191354318982)) (lf 846776247694688404) (lf 14295916691) (lf 9372026984762366017742)) (node (node (lf 1008911880453062800) (lf 1736721) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 68723570810925) (lf 1008928926708908190) (lf 8389615707)) (node (node (lf 162730942472228) (lf 14228602938) (lf 162730942472228) (lf 162730942472228)) (lf 141300197744825) (lf 131407277777095) (lf 141303956250849)) (node (node (lf 11879702699) (lf 138553901154406) (lf 11879702699) (lf 11879702699)) (lf 58829979623499) (lf 68726792478797) (lf 3350935)))) (node (node (node (node (lf 1335431) (lf 3375461) (lf 1335431) (lf 1335431)) (lf 132503030849709) (lf 7315497035) (lf 139104396091597)) (node (node (lf 954862087519248516) (lf 1835141) (lf 954862087519248516) (lf 954862087519248516)) (lf 136901614297257) (lf 121510733439131) (lf 141303419363537)) (node (node (lf 55528357437477) (lf 98967321215016) (lf 55528357437477) (lf 55528357437477)) (lf 9298023808194401697948) (lf 1859683) (lf 139104127525053)) (node (node (lf 58827831877675) (lf 139650862661696) (lf 58827831877675) (lf 58827831877675)) (lf 13624729795) (lf 132506789404841) (lf 3547567))) (node (node (node (lf 900799099506311300) (lf 3375473) (lf 900799099506311300) (lf 900799099506311300)) (lf 3959840803) (lf 5436465227) (lf 62129856897103)) (node (node (lf 981886983818403986) (lf 11275395112) (lf 981886983818403986) (lf 981886983818403986)) (lf 105016045559987) (lf 123709890977997) (lf 1007667)) (node (node (lf 8412490009117514285188) (lf 102266661453876) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 140200686117047) (lf 15772442819) (lf 141304358887647)) (node (node (lf 1053937981860438178) (lf 16107864176) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 125907840344261) (lf 8855486620552901755048) (lf 3522845))) (node (node (node (lf 647185) (lf 3375485) (lf 647185) (lf 647185)) (lf 169328347856932) (lf 123709085573321) (lf 140203907735783)) (node (node (lf 12819112095) (lf 11274616849) (lf 12819112095) (lf 12819112095)) (lf 35738222026805) (lf 9298167940976811344028) (lf 1144050661371723958)) (node (node (lf 127005875298467) (lf 1736886) (lf 127005875298467) (lf 127005875298467)) (lf 1581121) (lf 128108474179749) (lf 141304358969585)) (node (node (lf 12685025453) (lf 2031840) (lf 12685025453) (lf 12685025453)) (lf 114912455614661) (lf 131407411765419) (lf 3309873))) (node (node (node (lf 1319057) (lf 11275378728) (lf 1319057) (lf 1319057)) (lf 105015777091751) (lf 121510330785989) (lf 9372026984762097385646)) (node (node (lf 2886000675) (lf 1835025) (lf 2886000675) (lf 2886000675)) (lf 106115557187741) (lf 123710025212113) (lf 8523833403)) (node (node (lf 101716705222823) (lf 126456320278586) (lf 101716705222823) (lf 101716705222823)) (lf 141300197728441) (lf 131407143526599) (lf 9482770506747171700960)) (node (node (lf 11745452199) (lf 138554169589866) (lf 11745452199) (lf 11745452199)) (lf 113813212455107) (lf 68727060930605) (lf 3473729)))) (node (node (node (node (lf 1597603) (lf 3539301) (lf 1597603) (lf 1597603)) (lf 106114751766697) (lf 7315628109) (lf 9298240007368016167116)) (node (node (lf 87421711769747) (lf 15436128358) (lf 87421711769747) (lf 87421711769747)) (lf 136902151184553) (lf 122610245001371) (lf 132507057856689)) (node (node (lf 88255274378863047984037892) (lf 13423149096) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1564735) (lf 6778806307) (lf 1153060608667254972)) (node (node (lf 10994736874783114616866) (lf 15302459492) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 15235375299) (lf 136905372803301) (lf 3244301))) (node (node (node (lf 9887797121271134814212) (lf 3482023) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12148170915) (lf 14966989007) (lf 69826438324327)) (node (node (lf 10805813403) (lf 12886007872) (lf 10805813403) (lf 10805813403)) (lf 103916399648923) (lf 139103053766869) (lf 2023635)) (node (node (lf 1368103) (lf 119858847760436) (lf 1368103) (lf 1368103)) (lf 105015911309471) (lf 1603340847750594628) (lf 140204310388927)) (node (node (lf 3288703019) (lf 15034171482) (lf 3288703019) (lf 3288703019)) (lf 8412634141899923931268) (lf 1925227) (lf 3211559))) (node (node (node (lf 1433745) (lf 3473789) (lf 1433745) (lf 1433745)) (lf 103915996995733) (lf 132506252353741) (lf 140203907735727)) (node (node (lf 14966841503) (lf 1490961) (lf 14966841503) (lf 14966841503)) (lf 33539064504349) (lf 123710025195727) (lf 141303956185273)) (node (node (lf 8486322021408760414342) (lf 15436529766) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 175926223028272) (lf 1044961022799544484) (lf 141304358904001)) (node (node (lf 15906349229) (lf 128658162139236) (lf 15906349229) (lf 15906349229)) (lf 128106595131529) (lf 1071986469458493610) (lf 3424565))) (node (node (node (lf 12013707411) (lf 1491077) (lf 12013707411) (lf 12013707411)) (lf 135802505322663) (lf 120960574963860) (lf 1657386792662171728)) (node (node (lf 12013838499) (lf 15435874321) (lf 12013838499) (lf 12013838499)) (lf 139100906021045) (lf 123710025113761) (lf 2072701)) (node (node (lf 101716705222821) (lf 138550948364346) (lf 101716705222821) (lf 101716705222821)) (lf 7121298999747529801888) (lf 9076870068535266394310) (lf 9482770504547611443392)) (node (node (lf 16040452263) (lf 139654083887216) (lf 16040452263) (lf 16040452263)) (lf 129206375243971) (lf 132507057873125) (lf 3162443)))) (node (node (node (node (lf 1122437) (lf 3457383) (lf 1122437) (lf 1122437)) (lf 7084346957107568115856) (lf 15906480331) (lf 9298226494919463764140)) (node (node (lf 120407060603027) (lf 16107217008) (lf 120407060603027) (lf 120407060603027)) (lf 1116998273120780456) (lf 999920078253801626) (lf 141303419314353)) (node (node (lf 99517413499043) (lf 125355600674856) (lf 99517413499043) (lf 99517413499043)) (lf 69823216705583) (lf 7181459523) (lf 1720444884832075838)) (node (node (lf 102815948431523) (lf 2031816) (lf 102815948431523) (lf 102815948431523)) (lf 1459208065340948484) (lf 136904835899561) (lf 3162383))) (node (node (node (lf 1286277) (lf 3424627) (lf 1286277) (lf 1286277)) (lf 12282388627) (lf 16040714443) (lf 69826438324271)) (node (node (lf 10805813397) (lf 1835143) (lf 10805813397) (lf 10805813397)) (lf 105015911211163) (lf 123709890928845) (lf 1728691)) (node (node (lf 96218610196643) (lf 128654940913716) (lf 96218610196643) (lf 96218610196643)) (lf 140200551833775) (lf 1603340847750348836) (lf 1153061708850118846)) (node (node (lf 4094042157) (lf 131956025983066) (lf 4094042157) (lf 4094042157)) (lf 113812943986883) (lf 109412288176132714901618730) (lf 3522857))) (node (node (node (lf 1695879) (lf 3408255) (lf 1695879) (lf 1695879)) (lf 103915996881045) (lf 8855446076609906966672) (lf 140203773485263)) (node (node (lf 123708011454621) (lf 12885426193) (lf 123708011454621) (lf 123708011454621)) (lf 35738221977645) (lf 140202833862815) (lf 136905708339384)) (node (node (lf 26940786663461) (lf 16912924796) (lf 26940786663461) (lf 26940786663461)) (lf 106115691421857) (lf 196819964190818) (lf 141304224751809)) (node (node (lf 4228259887) (lf 139653278580836) (lf 4228259887) (lf 4228259887)) (lf 1044945627757707400) (lf 62129722712165) (lf 3391803))) (node (node (node (lf 945853788618653843) (lf 12885991488) (lf 945853788618653843) (lf 945853788618653843)) (lf 1107986675685277862) (lf 1794139) (lf 1657386792661942320)) (node (node (lf 15235080355) (lf 16107044881) (lf 15235080355) (lf 15235080355)) (lf 106115557138589) (lf 141302345474209) (lf 1711436586065690684)) (node (node (lf 128105521225897) (lf 119859653066816) (lf 128105521225897) (lf 128105521225897)) (lf 9445602264933327044768) (lf 9076870068535266164902) (lf 3195139)) (node (lf 62125695688745) (lf 129207314800843) (lf 139104127639781) (lf 3211601))))) (node (node (node (node (node (lf 1335429) (lf 3277149) (lf 1335429) (lf 1335429)) (lf 91880723694654925561987088) (lf 1053962173398212802) (lf 139104396091621)) (node (node (lf 810733704834072708) (lf 14630469637) (lf 810733704834072708) (lf 810733704834072708)) (lf 136901614297269) (lf 122610379350219) (lf 141303419363561)) (node (node (lf 55528088969251) (lf 16912621692) (lf 55528088969251) (lf 55528088969251)) (lf 139100905971869) (lf 9445746397716005126304) (lf 141304224653533)) (node (node (lf 8560118009301034123400) (lf 131954281152576) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 13624713411) (lf 128108608659625) (lf 3416479))) (node (node (node (lf 1368199) (lf 3309933) (lf 1368199) (lf 1368199)) (lf 1466419) (lf 15906480325) (lf 62129856929871)) (node (node (lf 120409073868947) (lf 17046683653) (lf 120409073868947) (lf 120409073868947)) (lf 94905178124558541550665770) (lf 68725718605853) (lf 9445818464107209818288)) (node (node (lf 125906229469349) (lf 138549740404776) (lf 125906229469349) (lf 125906229469349)) (lf 140200686117051) (lf 15772475619) (lf 141304358953199)) (node (node (lf 129205167055019) (lf 15302557796) (lf 129205167055019) (lf 129205167055019)) (lf 125907840311491) (lf 136904835670185) (lf 3162395))) (node (node (node (lf 1679533) (lf 3449251) (lf 1679533) (lf 1679533)) (lf 33538661834789) (lf 1712209) (lf 140203907735787)) (node (node (lf 14832607389) (lf 2031751) (lf 14832607389) (lf 14832607389)) (lf 846779546229620890) (lf 139103053717709) (lf 17114783975)) (node (node (lf 127005875314855) (lf 12483739706) (lf 127005875314855) (lf 127005875314855)) (lf 9371810785588751483038) (lf 125909316706469) (lf 141304359002353)) (node (node (lf 12684992683) (lf 15436873830) (lf 12684992683) (lf 12684992683)) (lf 1035937878814244998) (lf 130307900137643) (lf 3457325))) (node (node (node (lf 401425) (lf 1106053) (lf 401425) (lf 401425)) (lf 846777897163456660) (lf 14698569923) (lf 9372026984762366017710)) (node (node (lf 1335331) (lf 1736849) (lf 1335331) (lf 1335331)) (lf 68723570810909) (lf 1144037465621479582) (lf 8389615675)) (node (node (lf 97318121824421) (lf 119859250413626) (lf 97318121824421) (lf 97318121824421)) (lf 141300197744801) (lf 131407277777063) (lf 141303956250817)) (node (node (lf 11879702695) (lf 139653412798566) (lf 11879702695) (lf 11879702695)) (lf 58829979639883) (lf 68726792478765) (lf 3375425)))) (node (node (node (node (lf 1597575) (lf 3391845) (lf 1597575) (lf 1597575)) (lf 106114751783081) (lf 5436448837) (lf 139104396091565)) (node (node (lf 1269787) (lf 15301640197) (lf 1269787) (lf 1269787)) (lf 106115288703145) (lf 121510733373595) (lf 141303419363505)) (node (node (lf 55528894308389) (lf 12215189544) (lf 55528894308389) (lf 55528894308389)) (lf 9298023808194401632412) (lf 6913040483) (lf 140754468831452)) (node (node (lf 58827831894059) (lf 1736904) (lf 58827831894059) (lf 58827831894059)) (lf 14161600707) (lf 136904835915977) (lf 3383707))) (node (node (node (lf 237585) (lf 3408241) (lf 237585) (lf 237585)) (lf 1378133375302656034) (lf 7449747535) (lf 62129856897071)) (node (node (lf 6241361947) (lf 12080701492) (lf 6241361947) (lf 6241361947)) (lf 105016045559979) (lf 139103322218715) (lf 811059)) (node (node (lf 8412526037914533249156) (lf 105565196386356) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 140200686117039) (lf 15772442787) (lf 141304358887615)) (node (node (lf 1053944578930204834) (lf 2031828) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 125908377215173) (lf 9150634525732254580904) (lf 3178789))) (node (node (node (lf 647215) (lf 3391869) (lf 647215) (lf 647215)) (lf 1387141674136125476) (lf 132505178595529) (lf 132507192058063)) (node (node (lf 14966595743) (lf 11275477032) (lf 14966595743) (lf 14966595743)) (lf 35738222026797) (lf 9298167940976811278492) (lf 141303956300009)) (node (node (lf 127005875364007) (lf 14631223386) (lf 127005875364007) (lf 127005875364007)) (lf 1441187619047702576) (lf 130307497435301) (lf 141304358969569)) (node (node (lf 15906250925) (lf 16913268860) (lf 15906250925) (lf 15906250925)) (lf 128106595147973) (lf 129207851638955) (lf 3277107))) (node (node (node (lf 1450129) (lf 12080021509) (lf 1450129) (lf 1450129)) (lf 135802505339063) (lf 121510330785941) (lf 9372022478413690945710)) (node (node (lf 6644129827) (lf 1835153) (lf 6644129827) (lf 6644129827)) (lf 139101174472891) (lf 141302345490653) (lf 8255266907)) (node (node (lf 128104984289447) (lf 128655343566906) (lf 128104984289447) (lf 128104984289447)) (lf 141300197728417) (lf 131407143526567) (lf 9482770506747171700928)) (node (node (lf 12819226795) (lf 139653681234026) (lf 12819226795) (lf 12819226795)) (lf 120410416455883) (lf 68726792429645) (lf 3522881)))) (node (node (node (node (lf 873787397950718084) (lf 3359079) (lf 873787397950718084) (lf 873787397950718084)) (lf 132503030833321) (lf 14027432139) (lf 9298240007368016167084)) (node (node (lf 102815008792731) (lf 15704342533) (lf 102815008792731) (lf 102815008792731)) (lf 864792845495992488) (lf 120410684874907) (lf 141303419347153)) (node (node (lf 95119098552483) (lf 14228455464) (lf 95119098552483) (lf 95119098552483)) (lf 35738356244527) (lf 7181492323) (lf 139104060407996)) (node (node (lf 10994736881380318601250) (lf 15436677222) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 8338874188302428700867) (lf 132506789388489) (lf 3260685))) (node (node (node (lf 1286289) (lf 3539313) (lf 1286289) (lf 1286289)) (lf 12148170899) (lf 16040730831) (lf 61030076833871)) (node (node (lf 10537361557) (lf 1638535) (lf 10537361557) (lf 10537361557)) (lf 103916399583387) (lf 121510733455517) (lf 2023603)) (node (node (lf 56627600613411) (lf 15033860148) (lf 56627600613411) (lf 56627600613411)) (lf 140200551866551) (lf 1603340847750594596) (lf 140204310257855)) (node (node (lf 3020251173) (lf 125358956118106) (lf 3020251173) (lf 3020251173)) (lf 8412670170696942895236) (lf 109412288176133265261609034) (lf 3408169))) (node (node (node (lf 1695889) (lf 3539325) (lf 1695889) (lf 1695889)) (lf 103916265447589) (lf 132506252353737) (lf 140203773485287)) (node (node (lf 999903581619609754) (lf 1491089) (lf 999903581619609754) (lf 999903581619609754)) (lf 68723570860085) (lf 140202833862875) (lf 140754200477928)) (node (node (lf 8486322024707362447494) (lf 15704965226) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 175926223011888) (lf 1062975421309026468) (lf 141304358772929)) (node (node (lf 8707709976289488486564) (lf 131956697071716) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1044949476249747652) (lf 1062978719843958954) (lf 3473717))) (node (node (node (lf 14161191059) (lf 12482723845) (lf 14161191059) (lf 14161191059)) (lf 855785096552530086) (lf 117112082825364) (lf 1657386792662171696)) (node (node (lf 15235063971) (lf 15436226662) (lf 15235063971) (lf 15235063971)) (lf 139100906021037) (lf 141302345490593) (lf 68727732019261)) (node (node (lf 101716168319113) (lf 139650460008506) (lf 101716168319113) (lf 101716168319113)) (lf 9445602264933595545776) (lf 9076870068535266394278) (lf 9482761497348356702400)) (node (node (lf 16040583343) (lf 16913465468) (lf 16040583343) (lf 16040583343)) (lf 129207314784459) (lf 139104396091627) (lf 3195211)))) (node (node (node (node (lf 1220741) (lf 3359083) (lf 1220741) (lf 1220741)) (lf 8855234388183685070992) (lf 14027432133) (lf 9298240007367613317292)) (node (node (lf 120409073885339) (lf 2031621) (lf 120409073885339) (lf 120409073885339)) (lf 1116998273120764072) (lf 990912328639266970) (lf 132506789224625)) (node (node (lf 125905692565667) (lf 126455112319016) (lf 125905692565667) (lf 125905692565667)) (lf 1432179870104240174) (lf 15504023779) (lf 210015244730430)) (node (node (lf 129204227498147) (lf 16913072252) (lf 129204227498147) (lf 129204227498147)) (lf 112713432342723) (lf 128108474212521) (lf 3211535))) (node (node (node (lf 1417349) (lf 3473779) (lf 1417349) (lf 1417349)) (lf 12550824099) (lf 14966972615) (lf 69826438291535)) (node (node (lf 12684894365) (lf 15301927012) (lf 12684894365) (lf 12684894365)) (lf 102816351084699) (lf 139103322218709) (lf 135255098540210)) (node (node (lf 100616656707747) (lf 131953475846196) (lf 100616656707747) (lf 100616656707747)) (lf 140200551833759) (lf 130307766132963) (lf 1153061708849987774)) (node (node (lf 4094009381) (lf 16644784218) (lf 4094009381) (lf 4094009381)) (lf 127007083520195) (lf 131407546245323) (lf 3162411))) (node (node (node (lf 1433759) (lf 3441023) (lf 1433759) (lf 1433759)) (lf 846777897163571364) (lf 8855446076609772716176) (lf 140203773485231)) (node (node (lf 864779649745649808) (lf 12886089792) (lf 864779649745649808) (lf 864779649745649808)) (lf 68723839311925) (lf 140202699612367) (lf 140754200363192)) (node (node (lf 1333091880732508196) (lf 17047142526) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 141300197744829) (lf 1612349146651181094) (lf 141304224686305)) (node (node (lf 3154468903) (lf 128658296356966) (lf 3154468903) (lf 3154468903)) (lf 1044949476249747592) (lf 68727060930667) (lf 3440955))) (node (node (node (lf 99516339626131) (lf 1638405) (lf 99516339626131) (lf 99516339626131)) (lf 1107989974287311014) (lf 1558312547454246986) (lf 1657386792527724592)) (node (node (lf 15235113123) (lf 16107315312) (lf 15235113123) (lf 15235113123)) (lf 139101174472885) (lf 141302345375905) (lf 1711436586065559612)) (node (node (lf 6789194545579406164104) (lf 15033958464) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 9445602263833815416992) (lf 9076870067985174806694) (lf 3219847)) (node (lf 62126769446959) (lf 129207314768067) (lf 130307900350669) (lf 3342673))))))
set_option maxRecDepth 524288 in
private def p2477428 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x272437789b50dd2274445e88ef14b20ce43938a2114a61cf2510c0e513921b8c4e786e914422742512c623138d1cce20e849e8e4f28ac07289c90dd2274437189cf0dde26d4477888d0e4e1cb438982f905ee0124387841d0e661af415a849e8e6703944e486e913a222f447786ef136a1c9c52c873903ea1ccc51d4727945603944e486e913a21b8c4e786ef136a23bc45e87270e5e28b421e849d05621c4a393ca2b01ca272437489d10dc6273c37789b511de223451e8a2505f2012451f86b50e4e1264522c41d0e1d290e35e82b5093528fe07289c90dd2274437189cf14421cfa51ec0e513921b8c4e782f7144b28ac07289c90dc628944e74a2d86760ce40324a2b81ca272437189cf0dde26d450fc4b51349282e29286be903b194c3a3873a8e5720d440e42af9416000a072c9a51456273c3958a1f034223bc44680e50836132402440e59456273c51689d1143e1cac2e785c7034e06a40d088ef117a223438b870f148a0acc15b82af05de0be400b804908ca0fc435f80650e52039406b4a2d9456273c3958a1f034e06a40d088ef117a22343758a3f136a0ffc1fe83f7145a005c0328049014e090425d8a3c94571cac50f81a70352068447788bd111a1b8437289d1136a0ffc1fe83f7145a005c03280491456029c120833b1483031c1614a3d8586035424d4a2b8e56287c0d381a911de22f444686e10dca27444da83ff14b2005c50ec0a709351cae50f81a9117a2234521872b0d7a28b44da86eb13a228ac50e82c294631e2c4094a2b911a22f450f81a90e5628b44da86e5139e1ae451585d111de286c521807b012e29344e64a2b911a22f450f81a90e5628b44da86e5139e1bac4e88a430b8228aa395ca1f034e068447788bd111a1cac51e89d10dc21bac4e789b5014a029c04f80651462286c02485d10972110c24c4a3d8e56287c0d381a111de22f44468a41139e1b944da80a5014e027c52c8a3d1462012424c84290ba1290650f872b057e290c52087170b8a294c35f4a418e5623bc44680bb1436290c515ca210e211cae5158a1f1486290425089b50dd6274437289cf0e5629443838a1d0e8129465158a41094226d437589d10ba21acc50e8742945722f44778a43148212844da86eb13a228f419d8a2a8e571cac16186b70e2e17043a1472b85721c4c39587170b8a1afa520ca1f034e06a40d08a41136a1bac4e88a1d148628ae51582c2948323bc45e888d093e29644e886e1139e290425d80489487287c0d381a911de22f444682b71486274452889cf0dca26d451684a114b3138426f806494a3290c4e88a1f034223bc44682f9148e29440244a578b961cf252ac6c70a4e1afa529c6c912a11df63be800294a328843878a4f898e2692525c5570aa216740954a43943e0adc0d481a111de22f444686e10dd6273c4da82f90092290625c849f145b11a42338016943f23bc4468a1f145a1ae435d82c71482290c4e886e10dd6273c4da82f905ee127c524c4b90091290e5208a1f145a1aec16382c90d7223bc45e888d06760ce451e80650baa291c4e786e5136a137c2504a41943e28b435d82c7059223bc45e888d147e274419d833900ca0fc41fe8a42945b287c47788bd111a28b44e88a49147a176452082c7058a08fc1208a4b002d290645e88ef145a27445248a3d0bb2174c50f888d148e29144e786e5136a0ff4032833914820b22524ca2d13a2287c47788bd111a0cec16282c90d7a08fc1208017148a175c52389cf0dca26d427084a0948f0be450d4a4591de22341ff83f5148726d437289cf05f20bdc0244a2d943e23bc45e888d0dc21bac4e789b5145a0ffc51f82c7148308fc1208016947f1b844e782f9148528b62eb8a1b05f212ec16386bd093d287e47788bd111a287c05c8a2d014a029c5188a39147a27443708a43139e286c5204a398ba617640ea841d009128b650f80b911de22344da8a450dca28e250fca1f014e09044da82c10dd628744e84a1f91de22f44468a31143e029404f8a3f002e08fc1608a470ba6176450d83fd139e01943708a48943f223445e89b50dd627445168017047e287a516ca2d111a22f45188a2b0582291c52585d8945b26d437589d1067628b251fc8ef117a2234052809f14660ffc50d85d9139e1b8451f4a4d936a02ac37586e5017627444e787450e25292e47788bd07fe0fec4da80650dd6292619c89d0948f034447788bd111a07dc032865d087a274452086e10dd6273c4da809f143529164da86e5139e2904477888d01720bdc024841b136a1b944e786eb13a228843874a4391de223437086eb139e26d417b83f70091290647788bd111a175c2ea852d0a5e005c05380a1136a1bac51fc9d1147b197c32e806494770a044a8479f8f3e1e4e01a877f0f2528e650d89ce946f188c2af4a358ef61de40014a338a5a0ffc2eb4a318a5a14bc00b4a2f800600d43bc88490f211fee02884490ff61e72516c2c1145708e44a84a298d82289e3a2873c944b1ba44e88a238e2628863a289cc8ff721243fd4a1f8582287619b895094371814301804894330ff426f8498942f08cc17482c2942b1aec35b8a00942717a4508c2df0df9283e1de8a0d87f20e5a505c0510efa212c3cf4a098f3e0142503c78910a528161c583870ba1280e0a0857a9403051c2bd49ff8232098a4fec1270aa9) (q (ReplayFast.packedGroup 6 0x236c11c82c1058602ac5ba8011002606b420085210ba21afc2fa86c50edd2dee5bd890294eb01c40358a7496f72dec2cd88e2906720d44194b7b96f61b5c3ad88ee977710042eb4bb98eb2240a5dbc5dd16d111ae008801508d52ed63a58b1e975f1b8c2ef86fa9753004c0538b66945b28b42dc4ba78e9e240a52bcba71206235c52b8ba90e622ab25d4c8d714ae2b5c4814a5791ae2ebc5d389030d822ea4029803b007200dc4698313176a236c3e98239066e12240558b75099e0044277805500721afc1608a5703592ed65d48907175e237c16f84a3155608a45d9c8530f131e243ea824a9763040c29b4baf974e240c46b875100de01b4196828b06f92eb637382d70dfd2aae3738aaa97570cdc39e4ba991ce015c02984b5097e13925d3c8e700ae014c27484ab09d52e96533884c9747215c5d0c7d904912e7e33a8b9d90b22e6e42d882c973319b42e84b97961e1bfa5cacb0f0e352e4e36e828b0ee52e4631185170ab92e3e11c82c0971b020c1324b8b96fe1afa5c4c10f14c52dbe3748b6e970f176c29a4b8590be206e423881a970723dc47d8b818a4e17425bfc011002614c2510c8ab10d214a45104b7d8462147c35f4b7b8d8a235a5bcc10f04a12dde0878a8295af1b1456b4b7580a600dc5b9c07b01552dc6102867696df189438d479d85261b623bdc77b0f3a01425b6c14d14dd2dae0a6857e902712bc389478b8f16204c29b4b698a2214da5b3c40309412d963a3870e8fdf14c435f478d8f1a1fba3c7c8590f1e203429b4b638c6a15725b0c789102214da5afc15d0ced281e503881096bb0a1c118825e96b718d42af4b5985060dfa5aac6e316a92d5e3af870e96ab178437e4b538eb21c3a5a8c5110f6b177429a479f8f3e01423bfc7b50efb1dfc3be4b4f826a157a5a6c33705011e463c8803496970c541604b498bc21bea5a3c2df0dfd2d1654385368e430c6439047f590921fd2186c38708320ee2185c30d00860c2a5a1c46109352a763b08b41151e183454e4b418e261c442648aca967f051c0c34a8f86062a3a59ec423083e154259dc651029615da59bcb371673130c308870e966f2a8c3878711098a2a3a59aca4508012cce39d873f066228aa598c4290092131430e4b2f884a0eca596c42507712cae32886a8964b2c84308861316492ca628f8554964f2c84307860d164b29240248b2386061c4a590c70f0e220c04524c4bb14912c7e196873e963b0bfc1304b1b878215d258cc6ab03d61a8258bc4bf075e11ea58ac1d100912c4e3c788590e492c4637d8b0f950a2132586c64714452c2e54382508fc7299c406431f80a20c7c3d088290fc52c26225842a960f148435f4b0588e209923d2c23305d2097a3c2c0510f0a1e92581c2d705512c0657a871a95ff1aec2e94afd814e128257dc63f0e3521fe14386dc8f0f1e1c43f887295f3029c16446098c12012257bc2ff0e251ef63c687bc8f73211c3dc4af5950a2032540caeb0dfd21fe44f888b10fe2a045704af3803600645414af1875e1542577c32105852b2e3068aca95db1b241968a9695d7281c3ea4ae98c562b9e287855c95cb143c315855e95c70c845584ac1828e15da3e9c239066e0b0a3c3c8730032227c445887f0d8a2b843b4875b0eca1d3c560887b1146226c453831506322ab443b886f04720b7c13d8251051a1f4c4358787040a1fa41ab4ae18d8a006c00c86db0dae0a3414585a10b1e166c435887b1136224c44782050a1e059429c8adf901e1eda560c7690eb61d943a7887b1146226c453871f10b21e3c3f3835306aa0b7c1028ac110dd2b76330873a95b707cc0324ad98b121b5a56bc2870db52b5656687e895a704d45374ad1885e1c6a567c2910db52b3642887d2901f21444074acb8c1e0122564c62b0e392b1e2d086d6958b12f4561c3ab08e51e9e42487a6958321ac55fc5a715152af611982c28f53212c3d44abb8bd2298a55ccab50fa12ade318871a956b1e3c42c871e95670bd41614ab1847209ea557c3b100912ab63628231050e09ea555c2d10dfd1eee3c587ba95531ac43e8885b10712a9e1fe84a0954b0e942394aa38c260122550c591052a1b6254fc64d0e792a76263870e953721444274a998ed21b5a54bc231050609ea54ac6210aed2a462308a9095270ffc2504a918956126a3ecc78d0fb12a3e1808048951b1d7436d4a8b85261b72544c539150f28c43eb4a8590b62162541c50f0a712a063a7875b114e1b844514a7f847a08ec00b4a7d8eba29ee14586d894f30a9c3edc78f0fb529de118828304f929d61d783e094e7160c36b4a718bfa1c42537c2310d8a0a1c13e4a6d8eca1b5a535c5170c6e1572534c22905ae0922533c85b102d2996212804894c7143c29b4a61818e133c20d84290bad297e17d8048948b106c52241d983b2064a52ec5550aa6109c305804894b715542a98427076528ae2208a2a94b306a42ec4a518a2217742dc4a4d828216442bd4a3f8c8a176251ec6c30d7d28ee28885e10b6d28b6426881f90b6207a515c1f700c9288e360874d0e75288629580168e4f10740e4804881cb03944e486e3139e1ba44e88a2b144628843938a2b01ca272437489d10dc6273c37789b511de22f444682f905ee012451d849b093a1ad41f78a2d0e8528ee07289c914421c9c37489d10562294c3a14a2181ca) (ReplayFast.packedGroup 6 0x5a414c8c1002d202e45f8016901322b400b48059166005a401c8bb002d1f96455801680b7016c00b405980b2005a014c029002d009e0138016804b009400b405d80ba005a01ac7e50069014640480508ff320243fc479790521e5a3c1c8290f05000e41480028f0321143c047b1908a1ec23fbc84b0fed1f0642587c08f7f21243df47ad908e1eb2400c85110751fc642888028fbb21443ee47a390b61e8a3f0c85b100107063f881c081671fc405947cf8fe21f823e4c80b10091e6e41a879a8d63210c35847c790821ac23d6c83d0d611e8e41c86b08f4320fc358422f8f9e08ba0e0c7c903811e6e3e381c081671eb405940518f4601423cbc7a100a100d63cd80348f2b1e5401a47838f2e00d2001c78300051e063c0800294b314bc52c47e38a1e1f8a60ec02918392e2e03c8b8a975311a45d44b3380522cca593c761164d1de600c87788e431bb43904a9f8d8e2a7a60dc02918350d0e2c2834297c308ec5f04c8f8d96323a615c6cb18552ace1198ab296fb1b2c5be4b3b8a562cea550c6c3154128fe2938a3e840f019c10341138032044a08ac019022911260348448949b14ac5264c918dc2284251dc6e3147531560e28c5498af1d7462b4c4585221e925dac28f18892cbe0118b2e965b1b245da445f80462cb21e5c02907950f1601483c4878f00a41e343c980520f221dbc023076d1176038845e88b301c422c445b80e21172112c07108b5021e00f80868117007c0454089803e022210fc06f043d0876037821c844701bc11141d980de089206fc06d01bd038e03680e280570094015402d804a00b20dac1b503b1038603680e0945700a45154157804e055a0a8c02702a10ece01183b2811b007c046422180de0882099c02102650556013815482b3009c0ac4153804e054a1dcc02307710ed601183b48777008c1dd4131804204c2096c021025904be010812e825700840954c3f80da30fa5fac41917e90c36011830c8f5f167436e47798a1e146428d8003022a1de442487ae991f08e46154c8d808e0c4a645c3fd093132261fe85d6990f0bbc4094c85973a1c72641c3fd0ba1320622184350d5131fe35184370d5531f61fe85270cb2174263dc3fd0889209641a882498f317042a94c778b8e127a63ac2490fab211c3ea482190a22082639c6c10e7931c60cc81f898df034c1614c6d8bf217ec0244c6b83420b02634c1c90359319e20c855698cb0b9c37f4799806a20243cc4c638d7a0b0a630c6e318bf177c37e4c5d8d46108c3544c5b96de2c3c5d74c598dc21bf257fcaff05811fce42587f298af0bbc3884c3d987a253262ac0f30261314e07d80f9058131465ce8676909f0b2c428884f0df9313e0e282c0989b195c3a14c4b8c6a1c6a624c1a90581311e2ef89aa988b049c3d24c4385960dda620c2e906f130fe06580b501c130f661c8c3b8d8a26ba5cdc59d0db1205e5cd881698730a245714c378ed6115c3544c358cee1bf4619ca9b105d30c61d68550985f0b2416080b91471185e2fe85d28c13182c30446158c2a011c30b4b8b80f62e2a616c6e314a10e7629b853d0a260e72615c14704f130a638e8c2786322522612c04500861862611c461096a1c4c5a183458932075405c8a4500910d0e28f83c10af509fe1a2805f068509de13f86b704ed2b063658ac09843246c4e589d112d2307e102831906a12dce11c86bf05820b1c19a8b72983b0f1421984410d49306e19a8a2a983313242638048982f130c2628048982b01140238308982703541a34c1184c6097c0618088981f25bc168898494b7296c606c0230aa920ee41d86b09817046c2a94adb804e2b6a604c65506721cf2603c2110caa1aa2602c01f004611da601c5950ab13006114894697ef043c5fb8b8897ff231c0324bfd802600545c14bfb893612741c9840297f3143c28889de97ef2a1c1244bf5870e100a3f1c55d0fc614d25f9c01f01862b2a5f8c01f004611e25f7c22904912fb6360874d0dad2d263718b4897d71b8437d4be9840a19fa5f3c25b0aa92f96118826097c71b1411c828097c305341404bdf806e12ac4734bdd857e1afa5edc6570e752f663b288ee97af08e435f4bd5806e239c25588ee9023211c4084bd38ea21b6a5e8c76715b12f3e3b38ace979b173c2504bcb81ee14c25e4c6e10bd22ba45d286fa978f1ba438e4bc58b9e0b225e1c62b0c4a23dc29388fa978301e40544a7f90d222ac53f4bbf84621afa5d3c50d14422e9c47b403791ce00dc25f88ee9707090c35f4ad98d862b625bacae9170a1c7a42ccb850e3500de5ba88eb14ae01c403680370076128c26785091206241c37288f3007200ec3b2874f11fe187c48585e90df6213442d880110b211fc38d8b6f07c618843158b82977b05042bb4ba78c5615725bdc5830aed2dd652b807100da00dc01d8b7b099e14245ba8ba712152dd6475803700762dec26884a3177a2dd253ac59b14e92ef616589070dca1bfc426885b10b21c6c4718a750b0a165c47b862b11fd2dd652b807100da00dc01d8b7b099e14245ba88df0ed2240a5bac8eb14ae01c4036803700762dec267850909a2241c37284a316ea2174428884f11ae2aac46d8239168e234c48186c5050e1b74130825f08de150c35f4b75869a1c6447589070dca01540298039006e015c01d871f0e360c5418c862111ae))) (q (ReplayFast.packedGroup 6 0x35fe6bf84989b1f155c6c6c8890bad362e2348d89847a1afa6c3c9eb0a2227625bbc4731ac20e645bb89d89b0b08ec6c1c52f0d7d3606069807c9aff034c24f4d7d829e15fa6bdc14904f135e605b8073010d35de2fe871697df28243e0819485ab08a416a824a95730aac0c585d28403080449b41b985b21bf40dc82a694f30c7450448698be221a2403c8d30016003c00688348403274448d8a7904020a8465388071572201c4e682d70542329c5f782d3117e040c08289c51ae62f864da88ed111608a41508ca717c22eb42ed8415094e1e5438f885f0f5a14342a985830f0214644e34d758a3e2bc26b9cb0f0e3d29e653c89d09ae31b144af4a7988fa0a841008ca71236201c476888b04520b5c5d987df84520b5c5d686fd082a29e425480af0552092c3ea87de900f0c644bf89510f362732254c4a90f06201a6b7c00d101135b6006883e94f308a453c4d6b8b2a29ea6b4c2190d55359e31a89e29acb0ebc2ac4d6388c211d26b0c3af08e5357e1d4847294f30b4c0dc8a790fa1357639587a09a5b12d4387871308c234b41a24d5b8d8615fa6acc5111279355e49f862b1275355649e8625127d354e38987110c2629223fbc7f71411354628a85130ef9080610082a1139e23bc5f889a49a9f18d44e44d4d939618944e44d4b8a42154a6a4c0f90355351e11d823d1079059603381649a8b18ac4c14d4393ae18944ea4d41930a18944c34d3f89762c8a69ec52f033e174a69dc0cf06f516f6007800b004d10362dc840d0b79347e2aa855101e2347a699c51f0bea34ca69cc5210c02155a69bc23d00f934d628f8d338b02154a698c10f0a7934b61818a8f148a109c24f8d2d08f10d16389870f068a126a67dccf3097212ec67d4d2f94361c42611c43b17e92fc625a87130e1e07542308bf1184634ac0618049148a127c696c073197534ae23084b508e934a60e8812a9a4f19142ba4d258b0616544e3862b13950b4e11482d29a47160c594451d8a3a1e0247ac8f50f3d147628e88009a4315542a88d1f83a604aa169c2d31a3b042c1244b358bfa2cd460c870e9a3725e468ac28b12952cd630985210e2207440e385570ba6175c1d4843d166908064d28201139a34544e74d198f1a219268ac9d1126e33d415082291a2a25fc18c82cd0e3e217c43287d50f5a1e345f7850d1842040c3038d178b2a154a68ac8ef111a33f44e48d0f138e160c53d89509a2708141a84d118d8a1b5a53dc6c514f5343e28b86351002343642e871a9a1711041e24d098a3e160c36185749a0f1b2c4ad4d058a3e1542100c9c5134a08044e64d03863a1e7a67fc8a1120633f44f5479b8d8a0a2c36d4201939e24dc67a8200859f1b0c67f42018452274444688ef123633a44bf8cfd13921444400885d0e362dbc31a89cb15b2271a0c6c10d059e08040c6879a9a030a2c4af4cff8b1e1b5a67eccf30992131c67dca1b151e1c42475c8eb001e002c006880299f308a44004cf78d821cfa3d4c7a901251e6e2f1879a99eb1bb437989c299e71c3c3898303143533c611d815299df200442e4ced8bb61c3a675c6c912b533a618c8ab911651ea63d48a0891670b344594ce78dda1bac4b34ce583361752671c435087e0f7a670c1a9185d337e371895699bb021417e826099b7255c2f0895299b3033c0704cd78762155a66ac1f103ea0402669c14b0afd33460d48c6d0ba5333e63685d0999b018c21d8ccb8bb222940d54cc98dce1b8c4b74cc7887e0f2a662c6e50dc626ea5adc51716b5330e4a38c270e3d32e665c8cc193de17844ee4cbf92b22dbc4ab4cbd8c4616da65dc0d3015132e64f78cb113b932de5fc8cb58bc214d2659c83b101632c628885349937326c4f485e113ad30360108c0c995f110c336805f09d132b6010801f04c5139e29782350d7d138e273806109c532ae02e805909d132a634386910ba1329e37386e112ed3296231852d0d7d328e1d583d899430e841ec4c9f8a5215d2512ca251391327611a86bf01ee097a64dc5df0bd2275264cc92512e6250446389d8992f254c45f892a97c32cdc5f08968992b324c2678472992711dc062847298ab08dc23286be917b295c25988bc97c31bf416b8936966f1b943738966949b087c0e781c30ba5232e1c383a5118122ee0088237117523263738bad0df617a449c48c785ae1b9c2f488bf15d61bf2462c0450151230e01480270afd23062e888a50c3d22260798888917f043c53448bd890e12dc45280489177020c45cc26304c2074409648b788c20ffc1fb8487076a11ca45ac58f0db922ce114810f049122c64a5823b047a20e2457c52108c20ea4456c3ff072d22ae2cd86dc914b17440e485d8911307140954869821a298a433c763166d005e44e801690932214424484790fa211a422c8751089210e452884290832234420483f914220fa41ec8a9107920ee44c883a9073220441c483590e220d2414c8951051202e448880a901321b4404480590f22012401c8891005216e3658be090a31b0c526406590d201923f2c8690fc9009600e80249097008462a402b803a00aa016c01d005901964338064801f003c032400d801a0192005c00b00c9005e4628016909322e400b4847916a005a422c8b1002d210e4648016908322f400b483f918e005a41ec8cb002d20ee4618016907322dc00b4835915e) (q (ReplayFast.packedGroup 6 0x3400588408827145411587ac83bb149c69341bf85ca17c437e40e98dc217a4287862b01d21c740ee855d0fc62f2440c881b0036104c4078a9b1062298c37e8db70cea02c40df879115a21dea089c28704f103a6315850f0dc217a442f885d10c2204440d8a9b1066298c29a8af315ca2d7c37d86fd1b6e19dc0df80e90826076c05887930f321f2c3d982071922044a0eec62b0bd207840ee8ae5102f205c33b4ab98a5214ac41d4aaf828e0a340c24a5f8ece35aa51bc47508ee031c557487b99ba297a435c517146d1f5e2a5854d08551e2635d8cca849f19142bb403786322624127820101de1dac52b8037005626bc4ce87890fae128c4298bac8faf1f5445f89d88f13115c3b58a5705ae1bb428e85010a1603743ff87d70fa21f645188a8510ae1c6c37e86210bb61a84353858b0432278c0248b771946118c663451d803e008c23d424f840203bc3b58a57005600dc28e87d910ae2eb425186ed05ae1bf42ed899d0ed6295c22b859707be142c35586a1049e110406d821304320034095451d8ffe00da127cd350d561a842a98213088214843374037863203bc100851d0eca00dc4ae879b13150936145827a806f093418c803705961d941148daf15b2093c3c48c2713061b1436b8595130233b45fb4827873211ca3c4c76514ae2a72126c319049a093a01bc4bf098612bc01b8885151e25ea2f9c4550a15147618c80ef1142240c4fb89af153a262218ec2190d4d09363af8daa81df0804126804f12460c7407741b781d606dc0ca40ef90d6233416b86ed04521c7c42f885d0faa2a6c3ee8bad0dfa35d415382a9015e17ac2f487990f661eb4077811514d10c7618c890f12263754492404f849a08040278ab885ab02bc254424f92f604166ea894c809f0b5c37682290a3a1f9c16a871f10be21744308a9b0fba20cc5d686fd1aea0a9c15485eb0bbe0c743ea822905ae29a408280af049e1e643c987c50ffa0654027863303fa112433e42d58a3a1f9c16b8229063a2ecc16a431d91ba375446a42d58dda0b5c37e85df0bd62eb46ba87e7063a08a416a8d030c621e2438d431d90e6375443d42d5863a1bb411482d5015e1f5c3e887bb0fb62a14155871b0c6219cc5f7810501da058228ec2d70dda08a444d88fd1bae1c7c42f885d15361f745d686fd03720aa405784150f32209c3ca87d5045222fc53485f3020a14726ebc31912b2261c6eac7690f35374e2f48674957309344f88ab90ffd372e42687e108fd32663e7885695730b5c376822905421f443ec87db150a215c38f871b16de2eb437e8d750c4218c44f585db0bd6227c4808c990a42340c0578ab88fff0b5c114824a849b08043ff824d1b96249a6e8c1ff06a1372e6e58913059a373e18c86ed045236f26e6c75b097e11ec23a850b0a0a1ad421a841f0dae0f4c1124dcb8eb61e6c4874dc983aa0c226e3c3cf070a0ed26e2c461095611d2679c80d0546207c528424d8ffe0804679824d13e61f9c4c54dc1871a10e41e24d1b898a1c4a126cdc10fce346c4c0810f0dda08a46e2885f0faa09326e2c75b0e3618ac4c182cf12f1370e282850b086a089268dc7e712921d6c6e186c50db61f9c68d4dc38b361b5c36287e7129137063768229130e0c641668dbd8e3e1e263c4885e99e71ffc1008cf31b7a36fe3b4879b12b92ede0878bb69b7b36f43b4879b129529ce3618a729b7b1da437682cf14ae2c8c3cd8953021e21d41808c0d17f2217c40885370bba255a606c71b16de18ac4ef4b238ed2295c2cd86d70d66303443384c5164533ce3b4879b12b11ffe3ff8924860333cc262830096a32d446ddcaf516dd1ffe3ff899c9b7328c43d04db780d2019c33e4aa38c222a8a6dac165021e23c26d8c5210bfa0084011855694af295c6d84daf803e008c44284bf08f5295e036807114ae142a3ffc7ff1b5d0c066798d2f0602305a6d8c06d00e214226d5c4bf0e251ffe6d589f11b6227da01ac449006a1ffa6d9c85d16dd36c610086ed045236c438d885d135e240c45084bf19fe2004687851113c627643ef8611151e1c4a6d8c62519fe26ba6d5c2011b5636be4f889890fcf1bb418c87e71b2d36b625584611ac136ae3b189f68403080449b4da98d86162436e4d7b847635ea6bac2d91a4b17b437e4b5f95ca17a45af8a6299d3160c2a94c218a3604dc2af4be1870e1fce20c83b4873b1fcc3c9810d07392ad66bc84788fbf16146ba420184022742169cd790935080610089cd12362ad44e78c210ece25fc18c88ed11161bb438f8ce910be21744e287d5153629a416987df0206041423e8be0984308044e68ab5139e272c61082d711da222c37682290e3e217c42e87d515361f745d686fd03720aa415385db0bd6177c2f480af139227143c885210f5a03bc51a8519138e160c2a9810314d130864e68201156a1dcc4a8828b0d8a272c4e782d70dda308442e8a9b0dfa17a44e288ab132530864a8831512361b14376871b0c56271c5b789c90a4e188446389c51a4a34242bb814d1a420e146ce8840956b1bb4150875d0eb225fc18c82cd18421f9e55a87e69b4f106424f4da58aa6155c2cd83b29b472bac5d6424f8032093a6d0c8330cf5367e36186c512a9367611e827a9b3708f411d8846916b1b0c45a4d998632365e1668d129b2b0c6438f4d938866116a6c8ccbb093d) (ReplayFast.packedGroup 6 0x224437a85e9113a36bc43c8a699b4629a26d7c64710ea1b2419b873d0e861d4c730488d800a002400388490a3a128c4468daf1086389473bc8530faa0942737c51d003e22440048007000a17844218e6d897e2232713c5270cb6389a733c6570e7939963a3873c9cb316345604e1f89462d1a70cc2cd04522fda6ffc2e704a136c607480169ad735ac0a94885910a21c26b5c1f51cb1348e1bc83750d3a1db25e3c635178d225643a86c5000e00140048885106a007c4488daf1086225436e4cad862a09ea640c74f0db52d2e375871e955f1d1c39f4a5f8eba1b62442c8851959289e2c88aae9133146c3c0424d8932013e22185d08083197426f8742807f1d0c343873e807b0cdc3a1402383ea0a02010c0df0a11007e0118021114200f400f889d0c0e300a00fc009000a001c450804f105200f46d8889910ea1b1401180210ce2188c02085590bb600fc36c875d10fa386400f8808807f008401180410ab2176c01e8db11132002400280071142013c414862310ea0a34145880910fa007e1028677000e001400488a1003e20d4027803f062a00f46d888991052188c43a882d106e2a143c68d97100a0cdc4548e650e3901960f98152809f008c0108d22807f00fc43e8671007a36c444c88a110ea008c01080410ab2176c0278065051a3862032c1350012001400388290c4621d4362880902a608140fa86771062206c5ad8a271151013e43a86c51cd90106450859b110100fe43a88a10d8a2214126403d800e001400488a1003e20d443a86c5110a00fc01180410042210c03288a91cca00f400b8e7b1bfe16742c18809105218ac0278e7d100a211c145832104f204d40a9806303ea07b442785570c362c1c2ec82c9092e1002427c50d0abe0b044278818807b01944548e65000a001c00488431142007c41a8875110a00fc01e80230042297c601859510fa0c4c2ed85f50aaa2ca464888990a1a20a442a884d0c6a209454287210b722f1c5a5880480cb21d445086c5007e008c0108e6f113a1d346b585950db21554594828d1cce0cf419f821d00ca387c6408a229cdf39bc18a8e769cdf00240028007114219c473d8583105239e440488431bfe007c41a88750d8a221401180211cde155c29088990c461b8c73e884705161d4413c873d1cff07d40a94e7d840a0b7c61a401f90ea221400f8021050e098a737ce7b0b0639e443a86c5110a00fc020853f0c361afc1408009000e01040a9806303ea07b43a18e6f0bb139ee01f8023008200842ac85550a42186a73cc8750d8a0a345cd859d0ea2386273bc005000e00244218dff0ce2228443a8885007e00f400f8021065a0cdc43e830f10f2099437388351422215c3c68d9710da0a342ce8e189ceb0d44739c6fd1ce32a6c3f44e6f89221002736c885050139ae0a782809cd31b9c37e4e678d6621d444280070e7a19540a982809ccb002400380050dd21b8441d8db11085398e31186769cc3221401e8041099e122427084df1caa01926ffc009000e00146ff4ad98e9a2b6272fc2f504c937fe2ef85e91bfe20ec29088909a3b1d9456c42dd85ba347272ec1a70591396e3f48a9b168d39660f685d29caf07dc1a44e55834e0ce41644e5385be0d42728c1ad058d393e3128bc6803b008c00e85a51c4539362c886dc9c97168c14b4e498db61b5c2ce82969c8f17a43824e45807a008c00f804108ee147423084ce980b163c6024e438d661b5a720c7670b421b7a71fcbb30df938f60a8857e9697062c5a54d2585ca349271dc46108f138e6131835904c938de1c183ea9c6b0d8c2824e338d6a1cea718c4e1093138be0f5821e9c5b1d2439d4e2b89ae1cfa714c7630e2537fe01180211bfd389e0d385d29c4b1b845a34e2388ae0f82710c0d501a60b1240ec4db1039387e32a865300c938763b48ace9c37144c28a8a349c3300fc00e8021030a06240f382209c2f08140b048958012001c00287690e9e1d9443e88a9002e1b8407485e91422225442985911c2b37644044e138dc218ac61a4c059c26005a442c8850d7a3012709c0e910513846087820517de1fac1a84e0f87ba364c1f04e0d8aee15fc705c58f078938263a888469c0f0c9c702c7510e7d380e06884a09c0317a400b4dff8bb617a42ab88909bfb1e8c4264dfb8876127a5b4c11116d137e630085ff009137de02280430c3937d62d083e09be70e3c21983ca9be30c14183804894cb1c443878305060e299258ac7110e1e154c0638b149bdf0bdc17c8c190092109c3874ded97e212d4389870f05ee0be421380489bcb07446f24deb88ae0f7a6f4c3850795379e22b850a9bcb02e41894de383920b1a6f0c6b705860b240e383129bbf0b0c0e382c883bf032c28140ed83be03b40c94ddd957a0b1c0f78c689bb7049c2a94dd985be375e0878bee904f143435c88270a691e9e2f4820510ba218454d88330f4e19fa6e6c5110c4a14d46dccb711aeb203c4174d278a2236e45db439d88920e743fe4ced85c60d5a3d3c5e90dfa0b8417182d10df600d4208842d085e12a43c88b710f4e20bc3f88ccb8126120a01ac6fd0df60b8c170841100692fbe40887d50a6e1abc1244bc988c237142558d79093622dc24f4b5f897e1c3c38981d516be012421185010a160dac5bbc0cf01bd2d7e05f80c31b992bce19b82c08f9736e429a47b391de)))) (q (q (ReplayFast.packedGroup 6 0x118c1da48f3959e021a477c013010d239e5cb871c91c737d46f483de807300e447748d78a1e157a038c133020101b6118811280d717842888b550a6e0b2c081825e80af18946428b7080a717dc387403991ae239c0368bdf00e2238c2818a5712061d3c02b80531786241c53a88f312161d9447f80e911ee13ac230806b0b1e0f841d086c3007229fc35f48cb8752232a773c66d0ba529960ff8a6499e309ec6788276963f1b2458f4ee5866e2ab2771c34901f20b22770ca6f06913b6e23386be943b11a450e4ed58dc21c6a5ecc6e705a21bf25eac08904c92f0e52b875b12052ee6234808895d30ffc24c4a018b0e2802510c20506ad23ee1c486be91b70e441e548d38e921c4a467c2cb06a105ce140817304f500e601c89028fcb029c16347d98bc214da037c6bb0d660a2413d405585be092a01dc5e91db614d201ccbd50d7201c4037806b00aa014c01c80570076239c239847507162f0c47f8bd911e60ed43ec85270a5628842c788fb01060f7c40381310ae22ee40c188cf176e043c58547d98d722f54473847307162f644798bc311fe11d41cc8ed50a1a0154029805711ee234c29787e50106201c3ec890b11b6237e42f881b15d11f663a8874511be241c2f482df0a6a205451887d910aa092c5d3c6ad1425234e5ec88f3178623fc47b803b0d722f54473847307160ed41cc8ed50d6623ec5bf85dd0c462e9c48587510e8a237c48386e3196e28c44078855105e284c5b888d3157e233a5d3cbc311fe2dbc42f881b174d2f6635c8bd511ce35844714bc397b23b52475c38b0771236e5e18b6f0e3623ec37688db0a5e14b43f286bb0d72015402980570e361c8c375831511d6029c5e2849e9dbf029c24f4edd970a1c7276dca3110aa1bea76cc38b07693b5e1c58e149dab295c4774bb9807214ac28f852700aa06b45ea82cb00763b5448387130e2e2ee430c4ed58d760b2c16f82d711be236c160832111ad08be6778b4a8007000c1174ed388c6357a2bec6b30af93b4636586be9d9f0f7c6f483e09d9b17fc1d385d108820e5a50bc3211d9602dc50b4ecb85060982764c2330462252416889469d8f086c3514e8b8b0e3a2a5a2c10f168a22ca762c28d0db13b0e17a82330581399e3638e669d8317742db47f3940a1fca75fc8651d7b1e341a84ebb84fa019413d4eb98026022275bc1a90bad20ae131825f018620aa75ac23304be3ace17882f300913ac611a852504c6097c2a985550186109c415c1d500911e163c2882a9d5f08fc12088449d5b0ce40d3865f0e861acc2e94a8b8b222a2a755c6b705860b2406381c700913aa6149802a90c71f244314ea783ee0d2c030866a9d4b14942ab4ea38a42149c4a980e912a93a86234846710893a7e21480c700913a7674d84c5182e2b2c3d4c2f70e2102be241847f015e1ea274dc7130e1e0be45654e9994360c1c3894e9788f2153c1324e9588ae1402749c1450aed3a46198873e9d1f235c006800b001e2112746c5230a4a2112745c58d0c3d3a2622b876b0a15006600d80190a793a1e36585770aea0efc0a680289d0b020c04280aa9bf711846fd8b429d071af435a827c9be70f846f983dc9d0301dc0454e7b8186021a73cc623127939be131807718212996101879e800b00145324ded800a37b26f7c0051bdd21ee002887a9be300146f84aa3800a2a8a6fcc0051bf134be0028d2e99fb001467e4b15800a2c5251bc005146d2d7e0028b5e868b00141a24d53800a354a67dc00519f52c860028b208b7b00142de4d2d800a34b259ac005166933460028cd099c30014670405b800a016a667c005199d22f600288bc80b3001402c405d800a0172013c005004d00a60028028918700144614c19800a3062304c0050c11305e0028c16985f00146174c6d800a31b2608c00518212d060028b40966300145984acb800a2b2a54ec00515392c960028b2490cf00144334a8f800a2a3a593c005164d29260028a488e4f00143934a5d800a2972525c0051495012600280489473001451c4a1b800a286a523c005148d398606380bb0589391604384789c2b109c1da4da3800a39bc7308e450d7a1f942398427076a39e45658a1b1b46385273cc6bd1cc211d40618e159c2a1c4a737ce610d7a358441c4e6d8dd61c6a6d1c1d50d7a186461283ab1b4611e2722ce451cc312fc4204e458e1e385641f875b108136be20c84009b4709540434cab800a32aa647c0b9015122a60d881d6914312fc5ab489d838a06aa43cc00510f1225605e837a912303040704885817602aa43ac875107d220629386c70afd21f6118884490f3188431588c3105121d6002802714de2112438c26104ca0a4c0964301800a0c02436c7490e1d200e16f870486031d8c180451d85120c84647401f8d922d3200ec28904ed002614680078b461b7a002c8750012001c002801d10e2007c143883e803f221400ec01f112221d40048007000a212428e84a31b46210c6d784ab10061b9400e86fb10a62284436828b051a385443e486d90ea1b1444a86da803b00140048007109236bc6d18843003e22442f4889d10f2043c436801d110122362d18a6c90f3007c4488005000e00244248da3108617a444e8e6f1076147443c88a91c8a21f416f888c9c8b36bc43a8009000e00143b5879b107d36be7228da39cda147243cc4a3003e) (q (ReplayFast.packedGroup 6 0xa3436e4b778a162ddc2804fef8de21bbc4b34fed9d0604fc0134fdb96823f6c7f44feb8b422fb27f4c7110e1e131c6f84fe7976e22fe54388be9fcb1b2c19e8f6a9fc7046c2aa48598c6a21645ad4fe18eba33f27efc11904bd3f76389870f1fb718346f84aa99166143c5544d0b8aee342c2bd4fd98242155a152c85f10ba20843d682a50b713f5e01583d8834b06940064fd5897e21b27e9c6bd023a0c141324fd18afe15dc2c283c49f9f198c39e4fcd829a04fc2d84cd79f9a0c141838cd69f9b1af41328fc908de2a8c38b469b8d3614127e5c2c701a202aa7e4c6bd010a09927e3c2ed05d601227e2c6b90aae0ec42368fc38e2e3f0617c82f700913efe389870f05f22a8a30bc6b90c2d3ef61f2879e99af1ae40248aa319ad3eee35c8a590ba6291c0ea841d0c3d3ee614e825e9d3b1d7c74e4fb7864209e27dac0ab0092034417b8fb3833a0b027d8c73d0e7e07c4221800a9d3f1924325800a807300e474f4ea980723aa2755c0391d5520ae01c882a9d6b00e475a4e9d80723a7274dc0391d353ac601c8eb0860300e41804005807200126f6c0391bd937be01c8dee90f700e443d4df1807237c2551c039154537e601c8df89a5f00e46974cfd807233f258ac039162928de01c8a3696bf00e45af434580720d126a9c0391aa52fc601c8bf099f700e467d4b2180722c82696c0391a592cd601c8b3499a300e46684ce180723382667c039199d003601c800c801700e4005400f8072003a60cc0391831182601c8608983700e460d4c178072305a617c039185d31b601c8c6c97e700e45f94b4180722d02598c03916612b2e01c8aca953b00e454e4b2580722c92433c03910cd2cce01c8b32951f00e45474b2780722c9a524c03914911c9e01c872694bb00e452e402b807200aa016c039005928ae01c8a2a809300e40244a39807228e250dc0391435291e01c8a46910b0b1c16080d111093ebe1e085789f5b00e42de800b001e003401485789f5700e425b84b300911f6628887d89f5307440984fa7807237c43888fa583a609926b6c039001e35b25ffc03909be13845ff42dd8efa1e4c11582dc9f471cf46e682809f4300e460c861a9f3f00e40938ddb0aaa109c4154f9d8d661ad47ba4f9b8a0a142421082249d6700e47594f9983aa074c1334f978a5214ac4044f958072286c2e94d6f8072003c6b74f938d9609f27c8cc330ce931be06a8c6e9f1f1adc35d857b193e3e360fa81509f1700e425e84c100913e263918b8511ad3e1e259849e9f0b3e144fd86e513853e1637086eb13813e0e01c800b001e21d27c0c5d70ba207c40d54f7f88d6139a7bec039001a002c00788049ef717442ea852f03de06aa7bcc039097212ec6f88d2e9d3300e474c870e9eef00e43ae8cfa9eeb00e41d78d610aa21554649842903a60122726c6c31c992f4e3608bd2800f0a543b380069b031aec35c8d809ee710e41c6840087f700541fd81ac9ee300e41fb80490962026424d4f6f8d8616442bb4f6d848208fc41a4f6b8cc61d0a7b4c5050d2e140a7b3c5df12793d962c285769ec7027c1634f618c6a24f27afc0d501a2126a79ac0d51e693d763b58ec69eb70cfc19e88069eb30b8410183509eaf136c7aac6530e753d4e2d286aa91c7238c7a8c03902f600aa7a7c3c50ae93d3611285009e9720cc33b4f4981d224fa7a3c6a31e8b070c10e4f438e422c3c5ec4f41887e13a279fc14f0aed3cf63718b9516913cee0e882c08fc718d43f14f39867a24aa79bc3e30bb13cd626a88069e6724b4798cbd91e5f2c3c6ca4f2d851609e2795c08d00f932d62888cb49beb00e42d084571c82140414a802b1bea0f7c1c2845e9e53106c2014f279bfa1bea792c96b021e244264bcc97121d3c8e2508499017602a2790c04309a53c7e4b885e912d53c7628785349cf324fc73c893a9e37068c1604f198862105c22d4d5d861a128424c80bb084a134a5c8cd5d17213c5e0a182789e2b030c1894f13851a0b2407c81529e2322cc56a8d969e1f0cf47854f0d8cba1cea785c65f0e793c260fb86689e0f00e4006800f0016210a6e6c1f50b7b00e42de4cb7804e0a0201bc245006d2da62ee8dcc81df1c6407743ed8a5a0fb2333c5b5196d19962f18b688afb00e405b80488af315f42bc44cd8cca018c33344cb89960114266439d80d20e7201bc15b006d3b362f48c3481df091407741b98dce06e2687c6e91a1d0fb61f68ecc91970e2c46548f5912623d2614c6ed18513b062888ec09b2b1bb46ca4ccd888633325b1c51716c532163738c849e0b1bac57d4cd38a56334a75bc52f1d6d32063608c809103195c4404af384722bca76bc6c11ae135260f68d488a8b151476b489d81e6227255cc52715713c0e1ee843307c13c0601c800d0016003c4144eff80720034005800f108d2c6e58d8efd8072002c007800d11853bee492814713c52b6e01c8ada8b7b00342de4ef985de1c4a77bc5190ab93bd6008812118213bce11f86be9de31d74387439387261002777c6c904720cdc13c4eed8022021a775c2311822004475d4ee98dce0b5c71f4a03878a280a642c2d70df92f7e36386be978708e45834a7f81f6054253ac1351529295e2c186c30db9242e079812c920f0bd438b49038352174a3c2c0110f0923fe3a58af68f0b03c460846438f0a190a47bc47b08ea) (ReplayFast.packedGroup 6 0xc341db8045008e02a413a834b068e26bc2d0858f093a13542218f7b0f362fe43ae89cf194e326c4e8871f10be204429a89a68ad71c5c1af870e84eb137c24e411780c608fc08b856b1bf6118415e90750a4a15342cc858104e941d62b58dfb05621c5c2308117047e005418a839920ea16842c483b5008e106420f8eb70a7a424c08180f70d7e1b14855c95f214642bc5fc88110a722652849c461093216242218eb70b4616846fd82b10e2e08fc031831521261acc07e90ab064231144ae90812163257c85690af90be1c7a856c811214e2652855c5a300c601841a4821d0d4e42a636a827ca14f2fe4852c5390cce24f40878920a0eb41fc83a4cb593d6276465a89f6a1471b8437489eca0eb045c2b58dfb056241d4230801509320fbc1fe83b50b160e6438b90a1862a42564fc89eb13b2278c4fb8bc715ea199a6b3cd6713d542464ea863513a541d66fd809f08c2005429e83ef076a169419b8049064e41d2844c53912a541d623a829d1af2047475a456b822e00544d785a10b2a0eda29ec4df0ca641d21b3c21d0ee21a9a08bc23f00c60d9c2b58dfb08c20af483781170a4a15342ce90910d7d045e11f83670ad611848378dfb05621c5c04f82bd022e00441cc90950876135475b909d0b4e0eac23a80492112040c07b86bf0d8a25744ac8c9b2102257c29e8c0ca13b42744cf509f85263f7a84ecbf9193642043f189d1181a426e42f9099902214d44ca50978526097a3f1cc9b13ea27844f487e313ad42561b3856b08c237ec158809f057a0054008849907de0ed402485a708ea422408e8086a113018c0eb8223188a021a837c52b147915ae1b3906f0b3642242b5485993ea278442c89e8a12708fc24f86bf057a4246362908f82ae0402846c9d513a6422e374885897f32fe44ea851713a5422626a89a48a7b217c408853d12a5421e42f9085902214d44a942758202055c13a86bea10730344e850818dc21b8c4f74367822e08fc03083670a4a15344d78dfb08c20ebc1d882bd0562027c35f8101009215a47e6906903ae08542d850739d6e1334222456b8a9a149408b823f002a0ecc2b584191d6e127426682bd0ace04021b3c117002a41bc6fd908107de125421883b5139a1404281836720e542068378461093241fe26a89cca0fb1c7c83ccaf50a6941be1cc8117061a3adc7e1500793e627ec4f68b5113b53f0e4d389b313562d444d64117847e018c00a833709be3f0c08b86c1200e14942cd854d0b06167435f815708c204041d982bd08321272803c4df1f86045c3608327047e00448378dfb08c20af4158809f09321afc1f7843d01ee3b6439d85a7200d41be00a84df1f86045c1dc830d076e107c83a858f20de26927e1c16f07de3f0a0b7c49d05621c5a08bc23f022e14942a689af1bf611841d783b1057a0ac404f8bdf0b620404024816f03ad15ae2a68525047e00541d98419083e127422282bd078e15ac080411789be045c158849d1bf60c3208bc4df20f22b742d585a9135e137c11f8dfb08c20eac15e809f0932012421e81170e76075c359816f020141ee508897a95bb1b1c56e507989be0c9c03080150e5e1ddc83a8431061a37ec04f907781be140a83ac49908c20ee41db841f079e1112839c3ef047e0054008907309360af4158809f0e2e1dbc367859b0b4e1afc07b9006a0e711841dc859b1f861dba838c2f9009141be0fb902f0a061404066872f001a13341fe8eb690f321e43158625157220a2836cf071b6336c44054ccf80920fdc667506b8466174c2fc8c6d1ec73acc7b1506983e60d22188c045008e0c4268dc24105912ba62338ae890cf1d8c68d88668c7304e431c855ea063003481845f38ed617ca5c8c5171721419e10d858d030d4196182860f0e21397e1198e5ea0c711846fd906197ea127a82fc4b508c2354c38785fd154602e40618dfb093e2fd423c505d8d76098a82dc11b14b541660488a2ea0af14ac2948844a0ab08f411d8da2a0a70cfc26e8742a0a3177c73e504f8a3e16147ba504d976e17746dc504b81a608e41648c6f038e06b2824c2d7190a3264154504784760162822c1ed0501399632a8e64a087050c1405041867a0cfc007503f88ee324c043503d828609da50ac593077e285281dc4ef08e540e626d8e2c9f5f19847d750379b9a15ea500c51f140140d610c8cd906f540ce0f486a6a063002c007883ca05f110c06a81f7001929de1958adb14ed40b635486a1039e0872815c3ff1f0140a616885df204f081461a5025817e037a811c231050a40227a5c5df1e9508860c3818503960882810c65d0e85407e11882851e2d407602483b108e5406e60880892033010c09650178396087a80ac26304c222e43eb9002a0271ddc39d5011825220ac2ab4f7189b23dc2807c0fb01ea060a730c4290eba39841bd80c10092072416282c1187e032c12084af0155398621481cf009202ec73082c303ca08fc10f85f70359403614a837706f208540608048a01717542e880ff035540260a38f92a00f018c030804901560ff480282230c2a075a802c69d0d22075a801c2fd05f60122800c42700913ff67fe849a9fff11845a18ffd8932027c1fb80489ff70b7c3f583529ff31ae42ec88a51a913fde233846910512b561a88ad504913fd6146802a98d70bdc63548d3897e234a7f9c5a71fe3))) (q (ReplayFast.packedGroup 6 0x433c86f8315073216842d18589076e0eec233800f0716011c24f8499088604b415d87610d4e08741908c4521622572897c00b1ad943d618690cf21af0cdc85dd1331d1d32d61ad830d022e0c540fb833903d2447424f80a705620aec02d87170716437c1cc8fc30d4e1d8458ed08121ae32d23b0c6cf0d7d0d6e18690cf21be045c1cc90bb225e43d41a58347226a2314898849908860d6c7e1471584622c721adc761224e0d6c38a50f5861a433c89988c521ea1272897c30d219e437c897834b068e44d488190c1118a44c424c84d5135e0a2c2d0858f0b4e273c8628231202944d686f830d093e127435a86bd08ce11a46558027223609f2897c30d22662314897513389be1264898c46708d20172897c275225b003c895c00b10912316007800b118a0ee2894c35d0a15449e3b086a6a23f323c38b50bb80be0c3408b911d2176126487a81e903ee018c86f8399223e3f0a891d1230dda1ba44b7512392ee1bc44f7511f8d4e1d7c27450f58e621c3a85dc05f061a045c88e849f2206126418a8399223e448c87a83292176443e2c790f0a177017c03190df062a0e64274911b212a017c88185930732401c64d8329199243040f981f715ea0c54887857f0d6e22e44af871f10be21744088a9b2176250288dc3652235430603990c0a21f0c541cc850d13f21c7c42f88110a6a276287ac30d223a127c24c912300be440c0f98063062a0e6413f91270b1e169c5fc90f519921c7c42f88110f6a29bc8875127861a127c24c90df0ede13a42859125816a037a891ccc900be440c88e833d0e6e26bc2c79122999333244ba86f113d9448e4ae8bf90732326c5c591230716016a891c6bf044e1f2c4a9511f80be440c0f481f721be0e64353858b0b42447a890d0db09d1447e18a873121294476233846900b5446e1b1850a8f6b276c4f687b513e5446664d86fca22f017c88ac06309d1444e07489f0a223199c4a95109997227ea881c3b70776004c46250df87a6107c1dd50c9883e1a9a850c045008e0c3a57ac3cf070a0eda08bc117214243f400690c920f2437c57a50798a4a15348764af5a192045c85090fd001a0ce483182b10e2e118404f823f06660c8c0f481ef03ee0c541cc8af520de440c5fc90812212168c88789db13f627b44f9871f0bba41e2887cc9b22161c7c42f885d10222a6c29a86fd221b260416f8938a21727744a289f5131a32e45038a12a21342044ae895f0e3e254c42f8811214d440e83780152206441484f85ad07560124883c11d03ad44162d086a7083e0ed2881c6d50d9e327257ad0c92142418c1588717022e43f40068339062a0e6484a90c9022e428487e800d0a5643b419c906305621c5c081831513ee42044ec89f913d61c7c57a87d8a193045c85090fd21920032880c9611cfa244287fccc91292251c4ab890f05a2404a87ec0d501a22d0a87dc205130143d687a90e2a1f3037402450f78bbe321287ac32912bd43ce1e28cd2a1df326c87789daa193432486fc52f21a9432602f90a108c200448649062a143045c00a90a121be14942a690e721da003405280d5093a2fd41fb81a90766174c2c285970cd943b611f81f321d7068c08050e786720cec00650dfa14208fc08b8015062a0e641dc830d076e011c75b83cf21be03540068adb03460ce419990e721da169c2d090f1120e43ac03850f1a1022fe44af89530e3e217c4088535193643be4f685dd13e543b606a800d0666256a875c6b921d31c5c158849ea1cf162c7e150df9d6e08fc18a816f093a126405282bd0d721ad40068adb03ee0c8c19c83330202334c08190950b4e16844af831197f2254c29c90df101a27b418889e4a1bf14e44068a8521be434448f50df81d22f1c4f450d193c2277c5b48982a103420486f50a1802a004485086b90a820ee418680451b221262850c11721a242842cd89aea1cb08044b950e1994e1bb44ba50d583ee07bc2e950cd8402251a850c11721a20f3c00a839907720c348678045219a040c0238011001a02a40fb849d0ba2435424f86b519a613a485085a70b4204cc70e827f15ae1d6c8708bf9062a0ca4871871f10be21744088a9b0a7225ac4ea89db1302275c1688c5ea1c7438449489fb13ba279c4bb89ef131a27d4102862305a23b32850d0a10e2e1c3c3af87630b56046460a50e1994e437e85189faa1bb14e44068a85181a26ca86dc76b0d4d43662ef8f30a1af2034542871f13f1435600880a9093a432c869c4d712a1434600a83b7076614942a680450832433686690cf81aa034424e50cd8022003456d80a903de127c35e8100a1970cfc19e800ca193430423a50c7a17a4316100897712d625b40748970a18708ec85a8085023a0122860c0b7015142fe2ce90b8a17b08044ba4311950a2f1a08bc311022e01840088dfb015202dc6b150bb993632144888d3112d541d635f81010d92055a188c01520ea14942a6831107de424a857c9e3124a25cc4c489eb13ee1bc4809c2050c46177c61a4ef18d920cb48094311a0ea1534292811700c6018400a8011215e0d2c1a3823b135e369414580450152127426a8ef10b361674188825f217308044b150b7951e1c5a85ad00321670a0c12f43119dea0c42857d0750a9a149408b8061002a004413a80a9008a424e6d289aea0eb045c0318061002a004418a83990772) (q (ReplayFast.packedGroup 6 0x45c64580d5199a003c2b5859b01aa002c007883e991705bc0bc854121aa045c57487f3109211a4645800a8fe7034402c8469093515ae8b1856b076505e60b781171ef643f40bc87f30e2e1c3c1ea835f0e620d1a3f9c179022e05bc7bd90fd08c20f543f9800b216237ea3f9c179022e05bc7bd90fd0fe60d2c1a384611dbe0e8402e8cab1baa35b276fcbe1093e02a402280431db23e023f9c179022e05bc7bd90fd08c22864783811702de3dec87e817908c22864007800b10162b6c7be83d50e721cdc39887f3107e16842d386db002e2024463880714de0a441a047f38fe63b7c1da43d588c242c424d4179822e05bc7bd90fd08c20e6403181f703de07a486a835b140a1fcc28686b30d76149c1fb805b07aa0f4c23a90c1010602045a180491fee13a40bc85a7025e075c8448b770eb6457a844c769225105e62308475010605e438b90b70596373e4b989f91312373c4a0417983d207cc0fb831502f209fc86d911b0b5605fc0819088a1af27644fc89f72226278a844d08910be257c870871ea11320448444179810607a40f781f3065209f48af8179053d3fde04181e903de0cbc39884d70e1e457c09785a713993dee18690cf06b623148988499199a110c4758edf808e3dea462c30d118a003c24f83b90d7215ae0238f8086b707dc6728f7a82df045c1ad854d229e15ac87b8ff70e1e1c5c15882f705f20ab41779063009210641d683a7163a05bc24f80270e621ad41a4827d0daa3b7a7fbc11706b615ac7fb83a9075e418c05388389fef045c1ad854d0ad643dc8a78541135e16542c1859d0b36458c58e90d71fee2114233800f227e13544a8515b970a2f1a7fbd08100ca08e419086c50d7e119c8988ff7108e210c41e883b002e202431a85df14de39f4403513f943a452424c50f780c607bc0f4911d17ea2c7424f805b0562027c1d3915aa1b3002c21d8b1c9dbf458c602c83f163b11a476f456b980a15ac8a7913f163930ee4b989eb13ee27c487b8940971b08dc5c6487b84620a0c43d825e963b4364602914f06b6153408b8315163a0d2c031911d17ea26bc2ca859d18761adc8b4849e987730ec8b6d16b12bd30ee8a7834b00c62fd488e829118760d7c5675169811e430471c916922d724ac0778946a2d333244bb89fb128a42ec824c22920913cd62cb899c9877099c860849e963b30ec602832921b2453c1ad8117135e16542c1859d0b36054c58e8a6f1e6a42fa58ec5830b3a054c145854104fa1af458e51678b3e267279ac4d51e6a40c40778f7ca2cb19ac77e4d559aaa251271ac3651c69458e20c8387076545864b6862b12e145764b989f901de250286ccc05229e0d6c08b913f065e0cb42a08ea121b21b044d750d9a29e2c746c4c4df1d1d30168a7835b0a9a150408b8315180a448c13f834700c644745fa8d890e1e1c5c24f82cb0172023c86080a9047a1afc3b0826f228e34ac4d9871f10ba1f744b9894104520aa26c4d14f180a0d1c0318bf5022e44740f481ef04fe0d6c2a6854121b20ea41d8805b22be3624137849f228e02748ae515f810602048aec30b22b7075c02450d9a29e30141a381f304fe0d6c4d785950b3a29bc86c915992ea27ec0778942a1b326ac4b2897b136643644d6515780fe01f28aacb8516c542ee4f785df13e930161ad8541022e30141d4846120c642ec26b87370d7e01e442050bba1761b2458e4c0586b615342a08117180a137c39b8bf5135e454435f849f00f232ec0228da522a741044a6515188ce11a4424514f80c22fd4867514d84520b34154514b840225da602c117180a42ec2338469223a01641a050bb893612640688bf520fb018c1a04c0586b615342a08117067e1b2458e86bd08ce11a4013914904fa127486080a9008a02e41d98da504ca167c14f4b1d8d7e126c24c807922910d6e08b831507320d6c23090fd180a418c05382b1013e0aec38b914909322c741918321064e420483e90ab09aa1da4818800f1e0e11d4479883b10161b0c3338f01101a18d458950ab873213a46558443087e10d41d083a50716012471e8761063a427283ed081073241f44e64b1d86b61184602811720c6029c8a4849905621c5c15d809f057a43f418a8399229642ec1a48e5720d207a402d838507420e941c5804903ae2c746ad8103215542ee19c90baa2970c541cc8333066e42048a5907d89aa40c4007907ca29711844e686c50d7e0e2c655514997ea0e1c02e51478462098a792cf251259451614190e4a287118424c4f619ec224ea83ecf07101620ec28885e120f945063b3879aa27f118489c513d8106016a89dc3cf221d44e623a90c120c544de8608dc4a2672fd424c510f870a0f12874c63513c942c686084749ac70b7c708445987a6107c22c4c0586b6418c06890c11ac50d6e1ad830d180a05bc387873107323f0c1ad830d180a05bc3878731022e1d7c858846721d143d654280e50e3d42c61868cb5996a11a46554cb5893e029c6554c05996a0d6c18690cf15ea045c18a839921ea26bc8588c052266443c007838b088643c471ec5910d8638f2887c399221e0eda89ac00b002d44ce87a89af04721b14899846707161afa899c3b70b1e14c45eb84691fee210c6d8883c97af1b145eb4c05861a287424c8467076e210c41e8c05101542c608b835b196a26bc87a9081061a) (ReplayFast.packedGroup 6 0x2c7be8f070a1a202c00b8a778dce00ea39ac0d519121cd443ec4e9069632ac894807c8e6b0354398873909be0c7443e8340868f109422f88eb002a3334007406584e6045c2128dc70e6a0f4c7bd8461095611c425a8fab074245e48c080652066169c2c7834700c2017c06890891a7a016403e8237218d0d1e7d58461069607dc69e917e80cb34dc4e685a70b1e1b1453b81f721120d1c64491290516019413e4a778d8a31ec69e9189068e3c1c53b90c49a6f018402f8d37047614bc69e8ff70d7d32260cf800d0a5e32228c0c5a1206545fe8c4834a9a6f034469b8058a2f3045c13987351ef60e847d584b508e20f4c2128dc709460e648bc918306620cbc8c5858f23021974006917ea317463c32e800d2315463e63d8d3d2317002c41f51839f5612d42558461230640cc36085a7231607dc39783410db6034414b84a109ce172462a8058a3171b047d584b508c2128c18a8d3d0e761b548c580d100b201f445d86bb044e174c0c5895d1256251c16b8bad0dce463664c82a6a3170d048c4d0d506b6016c35d848f00f9461e16b82d1125d461603e8058a307128c19f833d139a163c8c0865d219645fa8c0cc7b1a7a45fe783800b1efa3c0400b880b22fb1b9c8bdc50f007545e608b8273084a191c50283b90956191c51189cc94a725ac555898090fb0cfc19e87b28e6b10948bc83ba84e7045c2128dc709460c541cc873508c212ac23884b51f56294c43e80d522f613a4031843508860d1c1a5917505161b143cd835f04e60e842d3858f225209848a2427387323b6435f82730afe42728bdc1170e6a40ce25589cc97cb07dc819487d94a6045c39a8fab096a11c4255842509460c541cc8be522f60e842d085a70b1e45148b78291200622ec1338261023a21f28b7c27f0ee62b5a8a2ccc9040225bc4b589750bc2322a5f2d16f022e109439a846114a612d423884ab062a0e648bd909512d2164c100917f200645f48a28be4a2ff43f41a3517da1fa0d2a8bdc117084a1cd48bcc46117c245e41da516f822e1cd4230806317ea45bc8bcc013222545de645899ea2eb1d9c18e51738daa3aea8b7c1170e6a12ac0318bf500be109423084b714a63eac25a8399076a27342d085a70b1e45bc13f917522ee1b4c25080a9117645ca8bbcacf22e545d613f81e903de0d7c1b281d722e6047445d805aa2e743144ae516f97f207a40f78cc9062a0ca43b990e315ae1c7c18590c510be075c4ed8811020614e28b4c0630695294e08b8735096a3324255842509460e6452980d50e621ce439b84df22762b6c22c916922de45cc007800b1e0e00341da880b0b4200ec00b5173a2d207a419e86a707322574842d0ef19921bec8428852a2e31afc8b88c55052d45c602d8235052d45be39c873117fe07a43538b82a2d314342bf8bf894a71cd4230811714a6004c8a7c3872225294e39a846121fa045c7d584b5096e12ac21283b514a6449c4e686c10b42169c2c7914f0ea21cec21e84a1171602a28a7c341044644a435f853101fa03fc07b81d714de0c2a894c23b047a01720bcd0ef02f1449e87e8bf50016444e0b784a0a1fb01840688bf50941294e08b8735096a12dc255846100c6017c0fb832f17ea12840548a530e762e2c2c7858b0eed2e0e4ec89f7007627c239ac117084a0e6418690df08be23ac009846702de1cd45c184a0a1231d743cd4b83970603545249091001e0d1c2218fc30432449a848c0d5095e44525c1c467002a004c398873709be41043888df117051cd608b84250776117c86f830d09460c541cc8cc90e6a424406a90fd001e26bc26a85a10b1e273c8778c8aa1a3247c86889d2a1fb07a40fb806301aa13a427786a71f85424608b8f7b861a117c009816f08ce1282645cbf90df6214c4268811150a442429a90910e391cd6009816f08ce128426f84d7208225420bcc80f15361bec3da416f817603440544117822e05bc0bc8c8b0a82153486a8f7b075243f41d7873521b220e239ac73508c2435450e8fff168601740d082b10576174c0eb8b070d163fde2b1866c8e6b118439a87390e6e174c15c86be8e6b11847ff8b4303420aec2e98735160d3dee0b78c8b0a8243540bc81171ef6035486c8ff70b360e8c41f4ff79ef603540bc816f1916150486a90d9022e458c7fb4f7b82de05e408b8ae9143a21226d3ca1d108936267598264991705e464584611b121c5c17b82f90562369c0244d899b12322c87e817922263dec86c816f022e44a41d0880b00ba20f4421914f0b42163c00b80e91e01453e02e8d6ca25343f486c8be11fef3fdc221911b801e20e26c4cc8b21fa05e48898f7b066e36227bdcc8b08c205e40b7811703ee0ce40f7833321aa3dec7fb86bb014e0fdc5f082c708ea020402482f712b616844ae895f1d462562889cc8b21fa11840bc816f022e2ba450e8fff1686126402d880b00ba06841588be10e2e3c1c889883d2236174c2938f0101d2005c2d08d6ca237016c02e90891ad9444e08b816f02f22874574805b00ba43f487bc3371d1d322e0bc816f022e0c348678b1d19163dec7fb87390886003c1db805d107e42262d0858f0cd93fde2e885d50d720af424f4f7b83ee281402d4c8b8932127435c82bd0bad05e60bc8c8b0752045c1d790fd02de150486a83d5199a3b7e0058838991705bc0bc854121aa))))) (q (q (q (ReplayFast.packedGroup 6 0x548c7811709460c541cc8bcb096a0e8413990ef15fa4204645800f22ee2f5c3618e3d0d7e110c8734c8ba10243bc18a81f703e6356c8bb427380ca463c56484670716045c5e58bd71f5611c4255873521fa0e141c380150b46322c836834905d609cc8cb812f17cb0a441304273822e2f2c7d58065231e2b24233838b17ae1cd487e8387070a322c255906d0692086425a84b7002a004c13990ab17c941b62d181e923321d848cb827299170ce48cf91a7144610dc0074bcb80ca2b2439a846721fa0e2c1c3918f022e10941cc83bb0b42169c2c7801508ce2bf45e584a3062a2f5c8368c8aa0f313542224c8ba10243bc645506d97ae315c17b83490e2246c48cb876097970c545248049013e031c72890f095fb119c8d386c123492b268c78065022e10948da8ac915fa15042a685830b3a36942308fab179644a257ecac9022e10948c791b500ca128c18a8dc707720ed423084ab096a3eac1e9858f034241e489486bb0a5e2bf41fe848f058e0b2c8de8335066640c4780800b20d946f64ae895f23771b845cb871e95fb17540fb908908862bf402e507986720cec63d87b29593045c212918f236a019456485410a9a16746d2846108e23eac87e8bcb17ae41e41a482eb1d5e46ec24791bca37711842c18bd71d5e3eac1a482eb0956166c22e83c7237612248dec2c7033a01f442251bb899a11145d4800d108946e611f8844a0f301948c78117084a46d456485410a9a16746d284611f562f2c2559078a36f1b1435f50e7857612825e5c339064e1b0411182730d7d2b2608b8425231e46d403284a307320ee41da846108e212d47d585a70b1e43bc8738ac9066e0c9c5e5895d07c646dc37d916f0dc6200c4c251b797f2214c42a8811104a14d44ea89d713a61b8c65e50e784663acc6c48261023a1b4c3f74ac9a1022fe487783151591322e645895c97970ce419386c10446439c8cb8bcb0d7d465e1199196a1cf09cc35f8531033a439c0eb84df056212828dac5950b420ed28d9c4af139946c60f781e903ad46be2ef898697cb119c25082bd0562075c34f8be49ca30ccc11c8e50a35b128405d84d28e6b0e2c1c384670bae435450282bd0942035439a4ac9991605e44f289f313f6217456451ab93b227ac2888b82a35314d4518880f10aa20bc33b89f3169227a28d3c33909be003a8d2c4a105761afa8d1c2391da146860d085d697cb40140eb8be50d161114007519f86720cec00784df0ca611128cec5990b4a0ed28cdc34921fb035487e507980c6017c83c84e91752016a8ccc06308b22f928cbc23f025d465635d852f230931ee26f865d18f536261198d88a25343540d08e398ba6175c69bc3fd0cd90d2e1a589f6991306a441f4acf92ae177c4ac434b93d624944f189f11312250415cc6e30bbe0ab63118e7c84e70ae415681d680cb045c21280650a82153413990d5159e46548c7859d1b4a118425584711f56322413f834b1c724332644c4610b3a165486a86c51a6e2efc35f8c891a8e44a411e880501de201a8cac01506b2333406a800ea32711844d7518f822e40cc4d7518d890e1744221866c9c733fdc35b8e38a2271b347fb4acf84e601942a090d50a9a045c21284a323260d648c785950b3a36943608461096e12d47d586bf044e4654567918d06623224889518d862a0c2c11181d7031624ac4a3895d0dce461c8c68bac959f1b047fb83410ea22b3a8cac315067e0cb45df9129047608f46cd8f7d1e0e461c41a80171012365c3738e710dfd464e24387390ba1463e13980650a82045c2128359139a12c42558049231e11a424585d7033e21228c7c049231e256a8c8c973175a25028c7d0d5067e1b2464486bf047a21228b8c25f04ce08dc044511384862f04553800a86b3119c1ac4ff78d7e139c11b805886c31b245df435980260ffc889427380ca15342a08117084a09cc24280d506b20e8c1d483611fee16542ce917109aa12c4277800f009207bc0f481d721262b5c801827ea2e3035427491690d8a2efc85f51538eba2c927fbc06506b222a61d1899c8e6f12c4024436180ca0d641d4827309be454a1acc27301aa045c032854d1fee12ac1d7847106b20d8427490bf22d20a1c8a34361822e40cc7fb4359822e3fdc7d58065095609cc06a84850a9a1504398873709be27342ce86db22e20cbc1ac8361001a22a28b8c6bf04d203548b88340a317016c1a05189846208d411b8844a29f016c8974273822e09cc0098467229d460e1438eeaa2ff2eb48b7c93f175e24f21a3c0c5018e0992139c0650a9a045c2128ff709560ebc23884b5068e45fc819916f04fe09cc85f516f875e153485f887b22dd45a60309168a3030a148a3517f822e3fdc032859520650d1e08b8ff7096e0194230854121fa0d1c8bf86c10d7e2f042508bf5087a018c39d8751068145fe8198116a2f32ebc4b7512783ee1cea1a3c33d0d920d1a7fbc0650a9a15047fb811686c70d8c1b2850884e738e41398235108942d611890b4a18b040402d509392ca26cc07789329fef10948494f7b85a2262243ec92513e225048288988868f449c89486be84e708dc71c4065822e09cc03280d5090e0d6c1a38a050e6b110c007434784e6045c032848706b603541a38fab191211c42558489090a10941cc83b507a61cd443e84b501aa128c39c84df117a) (q (ReplayFast.packedGroup 6 0x8f482351e78bd232128f2c59318fa149c8f08be1076a46942e88f87008a196c0699176a3c7478c626c6c71899478e2938c7d1cce138439688810d8e174c0f68efca3c3149c63e845f07720c3402385d71afe06947c04ac9a3262b228e1c49d0a06032c0545043a086470a8efc5352017281c6424b838e862e0424c4ac984e233241cc8ac91706322c80551dd8246097a8edc811237d47664aa91d792ba254c8e5c0e912b1471e0748986a26f083c1bb50b1990a24da805d00b07323f0a805ccc90732402c5c1c4a3084a0ed42c98bf91705402e13989ae959309c403283991592322c2518cc92355322e6459063226e11d25c0c43d17e92b262d5845f07720c34022849f1afe2f04580895a84e7322c831847509c24302138c27304e21cd45c08ac9233a169420c83b7195347446954b818d721184029830d19512b261398b810b160194138873516ca014c59387170d0e1d7c56483ab1a5637c48e891cd01860c241fe8d3d038e3e5435986bb09d2017c0a9828121992b2639a83b9061a011c24c8d7f222a402a138d19304e242ac4e6427184e242c41398ac91afe0fdc1868be1233a471c34585cd239e43948e58474a39f036c74451cb810a020c8018049220e01628e3c273159235fc1fb919d061a42c48e3519585022112564d1cb159143e62ea911503553a7e16b82aa959309cc74f827317020f4c13890b115920eac1ea847523a20ff4274876b1d120c7487c51218a5e06942e94ac987720c3402384990ba2175429781ab00c6084c8904271a16209cc564842508be11c47d590ab076a46741e9858b239e017c8ca91d7091e17242e690e51fee09c435b918484e308d408e810104c609c40ab51d7a3a6016405190e5046e01f28e9c52f033e175a8cad1cf0ee2472435381c3232a174a8e7c771239e3a7e3258e9f0c92003441f51cf8d4e070c10685d507fa44ba564cac9239746742d28419076e439e8e8847486cf35fc1fb805f23922d0c26c807d21ce0d9a8e4c0990146439c024511385023a3a564d0b104e62e042c58ac92392472c6bf830d0b9211d48e784d9222643928e7c49b016e01cc3668ff7010d472e8e4827317020f4c85891cb0756471e8e38474a397017c1dc830d008e126426c8366a3932b2413991c90c96192474751c984e62e042c590b1159201948e583ab08ea47441fe91d70a5e173c8e4912f02aa012410681f8a397257465383b9061a011424f85d11782143429791cb12be2d5c6778cc2959342c41398b8100ca473c1d584751592471c34391d309b227328e9d1c11399471e8e684d923a64392564c273170242c45648065239e11d48e883fd07560f4c1ea84e923b2474c8eb830b0d6614bc2e791c7025e01248028b76a3b3192c74f8d6ca3af174c0d291d5033644ba8eac0490356020402d51d3810a020c0248d3d107d474624c9137093d2e065f085af0c8a2e028e7c3b9061a01140238499093e034c65d8bc100223a7c7c085d50d66352414050b184e642c42128dc7076a0f4c63d864708be3eac8e784e1090e339489751cf84e610946e383b507a631ec032864708be3eac69e8471007e1d0435986b71952174c247819b230a44ba8e6c49b07aa15f403990e79a7a0162858d0b107a6439c4e651cb87720c3402390a1093e04b48608264a39301141dc847501022112822c30d118a41142ea51c7808a0ee423a8085053e09ea858cbe1076e127c71890b096af30044954273a32609cc39a8b5713994716087890ea34f418c695913781a64302580c6cb0d7e1584140427384e644dc2c5839913f2448c4ec89eb13ee278c3338635160144de8d389cd21560edc26a8bf509b244dc24f51c38b7a0a028d3c273234e46942d291c30ed642ac8e051c3a386256a884c9dd13de27ec8848a071691470e8d28d5d07562b2487290030506322c2388260a3830f4c28051bf92a6255c66d8cb0a37b1264645830ca34f46942c58273212b0e6484a89f8a34b2f841da84250931467e4ba8319131542564b98989063242528ccc96f06322612139d19304e544e635e86b502920a0257ec10f128509ce1398b650e6b12d422f42738e6a0f4c8738afd00ca09cc3aa913917fe19548c7c2130d4d44e63aa85a51aba1d041d586550ca61a2c6458bf5096e128489c917701960a6c1be5177801602a289cd00321e330fc1bd50e789ae1d4c28090ab8956117a139c27321ce13844ae8399135e42ac89c50e792ba0e646ae8c8b2157128c664811710a620444ec866713d5322e24c83d500c22fd257ec06504e61b2401f84e109be2bf45e5c53101fe003407e86550e7a1a740fc4afd8d921afc564c23b047a20fa39ac06504e62f841da83b70b5e011420f84251f0e14f471884990152002c32a82110d4e1ca45c542738b161b1c3268be1076a0edc39e8743008a011c7c3869d09c2137c0548bc10022002c0d781f90ac21afa08bca530dfe2d246074065862a045c2128065231e2b242338387070a0e2c39a90fd04e615341d183a90b2a160c5eb8afd099a2f2c0218c8b001e0d2462b82eb09a6420426a84a1088a0af422381d703f6257c855906da0da18ac31289dea1571c7443088330cfa266a836c9e10c6a27a2645cbd709460c548d882cb05ee42044ae86ff109a2a1438f895e97970124258895084e70194564873508ce43f41c58385070e) (ReplayFast.packedGroup 6 0x98c5dc91d0a2e701145e0859d0b2a428485390e7a1ce1afc362916ca1cf16542c184cd0b36167423490bf078e41e48b691d5234d429e5e08bd504ca231623491d0879f066c46283cf0b06163c5f083b5076e3e1e2128b0b88c2439a462c19b0e8a2fc43878711084a117c52481d10a8236921e7c06503361b04921924d1f0e172c2d383cf17a61d44148828b118a128c4ae89471616275c4918c97927e043c5344b0b9192214c3ea8c96918b1cfc26f84e10e7a11846458475118a4744544c5c90d7d172e2308be1076a109487343cfa49a01940cd92431f0e0f3c1cc85a70b9625d44ed924713c9172e0cd85a700ca490c9268f87079e0c2c23086c107322a242518fab1616172c4b58f2512da25c478f892d12c22aec50388028b970c2c373923710a620443ea8d9b0b96275c4918987116624fa6cdc9d3123e260c459893a8b971b9c8bd85cb21de429c4ea891d13020ab449c45cb99ca474c1118153025e075c2e58d9b047a202c40488b31069172e36086bf04f2172c36a873c9617121c9288743025e2e042e480f50d7d2a262d38f87079e11841cc8c8b08ea4744544896b1e4a25b44b8892d12c22aec16f8b0a95132a244f089d3123e231c49d4a89a2e6275c4918987151224fa8b9d1731256254c28785e923bd494e5038534a2e745cc03a823b101620244638834a2e71b0435f85c90a5e45cc39e4f8788c21b042d091b50e9a00fc5f080451f0e1cf427084df0caa45da1e7c461079e2f841da85ad008a109485082931782474413043cf88c21b042d383cf24a611c492b895ca4a71184645847509ce020c42143cf8b4e1184360839924a60f3c251847124ae25544ac917b8dce45ec4a9525784620a1c8a386bf24ab03dc45c52538d8225ac488896d12e23c7c4b0850f0a6a203c4178b710c42188c39e896f0daa139c45d8804879f0f4c1e784610d82322c23a8c7b09ce020c02d8059155a3a3a462c46108ea474403a88c50486197c0065251890e1d0c5c0865f0b9a493e11181d6a49b066c360924308c2150435f80651c56254411d823d1081492e48b897b126649262f48e18a48f249c4c589431513143c0878a89116549161028ecca48701940cd92419c5626925e0c6bd093e35fc5e04e2b8d821d3c7154f2f8f1a365a555cf2f155548fe65386fea47b18ac390523b994e1bfc8c38977125a38944b0523999b22c7a91bc6ff230e24b45a38960a46b461c8a7892ca4673324607899ea4631bfc3738962981f1bfc37d8c0f0bbe48be4b88aab130d48b602c8e8ea4573afc3904d199a321c8282ac6cb20aa1afa914cc29128d35163768d951a8a1c6a912c49d244a02a2913c71f244348848cc522588d21262911c5bd04ed488631a9210a43f321449d521d8bbe19da0cdc19b1339486e4b78b5b12d9486623491a6a42f25c4077893ea15f25bc077893c9ecf3d9c49f4f7ba15e25cc7bd89f6a42b257c6138946a42718d44ab521192da0c644c1520f92ee27ec4c690bb17b147ce8f9871aa41b25fc3908968a41703bc49552098e42251a903c4d9093a032c283417d9a4605f41bd520589ce2112126c3fd0499480e10581d6a4030694862404f87fa013a6a2cd45130d47fe118828504bd47f673d84748ad7458c1d9856b0ba2175c564804500224484030866ca3f702e45e0419ba3ca066a6a3cd470d7d47be8fb84d923de126a6a3cd47047608f440280ef106947de1fe84d5093143162e98dcd218a19b28f2c3af135d47866e68276a37b126c24f84df17e9469e35e86b5050216f489c80269d3f1b9c74f4e3189c20184032803f0d6a38c424d841917ea191c8e4514f85be258287dc2811d4142de28187572249334e6698964a08b1af466a911c912b030c44a4dcf89be453a669c2d7126523165fa8b8109be1d020cdd19303350b4e33b8271a1f624720efcefd19a6230a0cdc19b0e6a09c446280611afe2fd41fb8be10e2e2a3c1e9870f05a61dd426c81df09350b4e0cd8735118a35fc1868d2b00c22fd41fb87171be2138416948c583361cd48d388c523ee411438b8301059637148e883f71be2373a822d1a7118a066c39a827100ca0ee418691e1008a011c24c849f0b562f0405484d500223e04359904312b523168d3819b0e6a09c403291bd0b5216ac4628717075634ac38783d5216e37c4061877506121ca439681c71f2a1aec0b9895a918b1cd41dc830d008a011c24c849f178202a487c801109be23147c0865f0d6641144ad51bda34e066c39a827100ca31f48f091e50b660f541e791e309d1469e0cd8735237a469c4d751f992a6255c5a889588337464c0cd51d589b2470a890c0a9034a110c24e419b939a42ac0cd84d9234a126c1e981de833709c44e691f70336435a564c5d103e2175a0cdcac9139a47dc8fc84d504e242ac03291e123ca16cc1d5819b001600347be903101de20d442282311601066e293865b2242174c0cd91d508e947e64e690ab09320f5418651f7a156135c8d2849909360f4c186850323eb032c1ea51f392aa18ac4ac4db180163c1c780800d1b6240c287cc45f07720c340228047093e35fc65d8011195e43e2672c65f19c947c6890805aa3df017c33691c8a39b12641fe847507aa47348f6c05f0cd947ae38286ff0dce3c7a5d6c971175a24fa8f4c0a300b145f64b989d913ee278c8be89f0a08f))) (q (ReplayFast.packedGroup 6 0x1afc3698eb4a1d747e44d04b01939a0c442308475010602140cd89070466019492490eb24a2162c5f083b5234a35fc20f8b01108a1354917800d0d3a084c5bb525180ca066c188890721d6118423a9249010649445f085b3234a35fc26a8839046614ac08c814119514946875846108ea4924041808504660e641d58eb300920b040d0819d1076202c89f80171602135c5a8895ea1d7118423a9249010649448758be10b5e00b48d28d7f09aa496402d8845050a488a92cc233023200340d1813d04220b0412c817ea1d7118423a8083010a08cc1d590eaa4a34924041808508c208cc2d483ab1d66012416081a1033a439c26b913ea493020c0428233076243ae75980490582067441f4311833608cc0328311084a117c759854d157a09941a380a701110c460cd806506222c74483839921d60ee41db90df15ea011402389af0b42169c2c7924910923adc92882cb05d22fe487789a70a6a28c44078855105e493449389e513e627b44c592558c462dc2928c233058203cc5ea524d81ca4462924cb1d120e08cc71590f921ce3adc5fc9081099a41e46d881a305820b2c174905d03b241b486881f9026a05242af895d10322a6c88c524796d2211a917c2330a5600340a581a303f20b242b184930d7d199e3338a0716a947be0068ca919aa079c3535111801a052465450f9814a136424e50eb833601941888b1d046615042a689af0b2a160c2cd8da5008a011c20f8bd5134a0b2c58e8907046638ac39a90eb17ae127c15b90f8a1d70f1c71584cd20f20b2c58e82332222136424991a7059243ac09a8ca9239b44740d65111859638ac35a8b1d0466127428082b70daa09ec87cd0eb026a040442250eba10221ae4358956a10b217c42e881b1536267c5ad8c5f13c121ae4aa895912ba21ac5d28c5ea0bb42044fd89e713ea24a44c689ef2176188c8134d3d8c4a2562654d0eb00192ee611982e917a92cbe3238cce8e6b3adc02e85cb8ba22b243364311846610641868eb30a9a0b0455e8d89014e15f40d0819d2291066e0cd83cf0ad60c4439a870f0e2e1b3c36a87590eb61d742e58c1507720ed42308d2b1916169c2c791d10186473421d8049219a32bc2748d3d208e3aea2e5c3110ad61cd438b8df10832172c2308ca88b970c442b5873503361c5c1838df108322f04182870f0eba1d6436a83cf00ca0e641db85a7155a172c3b091d124aa41722e5c5a712be1ae45978953121e25244ab8b6912b10c462b5819b0622172c5dc4f87840242bc90b896b122224b44b086252099172e2c785ca9773066c188856b177216848da8be11f0d351e87c8cc297730c442b585cb1a8e15ac1e7819b0b4e431c5dc83110756066c2d3856b079e0a4480188bb210a11c47d58267023a439e02d805d00b236c2842c31108c211d487391de9773066c2d383cf1a8e15ac86383cf1a8e1dcc0cd83110ad60e6456b9111094611c47d591db12ba2ee45fc908497731dcc56b895d08c20e645dc51db8d6e1b4c8b981d104c12ee64af90e11986217454d8bb90a1a271401d922ea24303a44b55111879e351c0cd877315ae257c2b5839921ce41b490690f992ba217c40891111391439e18883ab08c211d404280490106351c1e791cd195632bc69e4d4783360c44230856b215637146a3858f1af543760778938a02b053c13c4d4783360c446e2856b215611846a385a11af5351e1888dc50ad642ac2308d471af72f848e84d4783360f3c2d390151a8e37548b64d47a02a066c2d383d3062237142b590ab079e019486e8d47010202f428585030d9e1b5426a84d91b62016c6bd916a9a8f15ac1888dc52156477c1e7856b0336169c80a90dd06220eac1e990ab08c201948f791f71b6245ac36290e71a8e35ec35d8ebaa1bb27744bb89fb13ce27d449489452492263280ac3110756066c6e28065010a012480a829120061da470e83770d6e072c12f501583360c446e28083010a11842b590ab07560f4c1e78b770d9e477c8f791f709ce016c6d84b2f8b1e16845648b990ba23e042eb84692112018489043118622066c2b583b70b4e16841e790928623066c2b583b70b1e169c2d083b9008a0c3422f83cf00ca2cbc18886b30d72126424f90f9171632ea188c399008e01141868311155a0a444d990e11782405412f8103025a03cc2eb8bf912a643744ac5015a1c20b2c80a91c3a1de257437e90a7a3b6214a80ac29117322b242eb8469113a3042188c047008a42843b98ad7214e040c09680f30bae438c1888c2712d12cbe0cd856b076e163c2d385a10772011c022830d21be117c1e78065202a428459790a701ee04b280ac5a705221da470e91c10d6a1adc8e8849f202a004465d4b2f88be0c341dc8047008a42840ec90a7025a03cc07880110bae47548e184cd09aa07e46d8456b833615042b58b2f08c212d482f871707621d846f88475018601d40434b2f8ad6066c2cd8b2f24871c3c902c75b134945ee56b894aa2e71adc36982628ad745cc2b5819b0b3a16542a083cf22f5477e23091d120c62fd403090c0a2f711848b68d478d8a351a5cccac9049a2e628b9c0650336166c556894a97733154902456b8336166c2c185950a9a15041e780651b4a2cbc2b58bb8a1cf1b545bb4bb9883e01142cd9163165e16742ca854d0a822f048b990e70b36458c5e0854d0522) (q (ReplayFast.packedGroup 6 0x66c57a849907fa126c0528ffd034215042e98dcd0a9a287452191c1107d14f63aa819b1f9a2bd40cd853d184635fc926823f00ca32e416081a320fe003265cce310ad247ba5ffc9dd13de199c4fd4b838596479229ec7550a7a066c926823f1c622bd403291a50932126c92d83d31702029404f819d05820bdc0e682eb0d4e41dc3b8453995fa14e23aac5691c6216a429e819b249a2bd418880650eaa308c24f809f17061c5c0cd8af500ca0c442b48e31249a14f43aa8c23093e027c2d4925d170708fc1cc9081200e2e0c88c82cb0582067492c4b8390a621344088a8519722d96836871a8eab126424d830d013e0044394c08708e914f69268e3115ea066c03291bd014a41d439485a517c214f40068655034604f410881f88e5341d40cd8af5249a38c42b4831100ca16bc1e9872916ca46f404f823f07322ffc32a81a305820b2c3aa8313041a07e40a4895d12ae199c4a947558caa1d548c74729833608fc57a80651706496c359819d1e761ca283ac19b15ea46f404f80a5249a08fc718856900ca16a483a84df001a068c160925124bb0bdc92cc049075626ba928c23f237a029483a84df001a068c16091ef85960e648f2c9eb13ee199c4ec507599d62e0a7e6ce9d139938c679a8fcc8e53066c57a823f0d7e38c483a84df09ae1ca422c91eea0eb08fc24c925b17ea067403190749f9b066c57a924d0ad249442a0823f0d7e15348f2859f24b2496c6118d7f1f9a41fc6544fcd9f9a1b3292dc4990936106404f8048a4b308fc8e08fcd12b549460cd8af524a249328f2d1e50b6149462a0823f19d61afa926caf5033644fc6118c0496a347e40244569833601942b48c7d1c4e2d4411f81a9001a491e05282c8a1d72bd40cd91f91ff92d462b48b510336149c57a806521d6490435b8563180a174c20c830d092a0684024847501860b0a920c83f230b090435f50eb943a20fa5a8c5690a4e2bd40cd806516a208fc6708563160d2d4657a85690336389c29391a318fa01945a88c050832125487586b705860b240e380490186461474750eb960e369e120883e96a32bd42b4819b0a4e468c6d3456995ea15a40cd8b510b1646945f08d7f0622163458e883f076a011c099823f20fe2e525a8c56915ea066c0328399135e418c05280a724822d449238593249a1b2c8754c5196de1894628524d8a563bca924c43f088615fa923c23f20c6027c2d983d3075601240ce82c105ee0bac3b78b7713992d461cc8b50a4831b1c5c184df227620fc295800d0cc6077a889c23f172b14ac654814b00192d46405801710762d4441e456995ea066c2a0854d0b0226bc83183b1014a029c04f8049222641cc35f856923822e528fcc2f70e2d47060ce8100972b41cc02e8b94a227029c5ef90fb847e20fa839c6b7047e44125cac6bf0ad232a441f4af58336019435c86b50d7a118423490fb061a2bd475b8ac9004e017402c911295eb11848c9924308c2464c91791f921f60ee40238311076e169c09985a1008a2bd418690df08d21af40cd8065073243bc87390812382273c5ca924105860294839524185960c4c37e879b214d2e561cc8461232643ec1db85a123f247044e7908108d248bc87390ef06220ee402385a702662bd418690df0d7a1ad40cd80650daa490405282c304f60b2c4af86fd20da2e52920c6bd0d6a41cc16586fd10a6204413d91bea38347e423490fb08c2464c91783b70b42439c26683b9008e0c442d38133008a2bd418690df0d7a066c03290f920f241cc6d8831303461da41648493238147e68c98065248143ee230919308d21af435a819b00ca166c8b191f92326118492186b9232611842a68da5083e48bc2cd83c722c616540cd806521f64904266908108c2491c4d250738d7a1ae41618c53092641cc65452478d7a1ae487c90791952444409a8c53059621aa920c461248128b637185df145a317a87dc4690d7a1ad487d522f8b06163c1db416b82d607e257ecafd124d47e675b90faa20b016c02e805922c943ee01390faa10f20842dc4c4f8dc6260c4f08c4185be317a5e5c9e9130a28844904b0183520b22188c19b00ca08cc1888b01084a11c47d58eb3189e3622580c19b06221184580823308ea020c5e5858f20de20e25e5c31108c211d4041924703362c048fc890700ca48bc5f091a5179632ac580839903360c44483846123f2491c0328475245e46945f08bcb1d6e421c0428cd9076a011c6bf823309d22ab40318443188203fc16082cb12a62664333895c9883168c11986bf0ec21b4c8828c410439421e8408bf90b5a27448778293023241b43d2877315ae421c38d4bcb88c235fc23a808304661b0426f86bf155a2114360890704663adc07f8bcb0582257487782cb12a6209c5188855249948be041808523f208cc1d5922f1d66012436082c10d7e06740d08530a48f066c1888461160247e4119806507323714715808324921b0c2c48591147a41bc70e88091572202c00b9247107949261888b011b8a020c04280651c5611840cd91f9120e0e649178be1076a46946bf8047083e1354556924921ce168c3b2812d188a2dda924c02d120e08cc75b800d2102068c16082cb05d2097412c8b770eca1d842d6895d21de03f40bf87e303f626848368c34a45f08cc1d585a11d6601247d990e6a3f308cc2a0854d0762) (ReplayFast.packedGroup 6 0x194106907f001e194457a8047083e463c1894af58a7a03fc23383871afe127c04f838b049a22a42c68065041a41fc0078651056e01240e681f9029e256a106c015025e0e2c1c2820d0092107c8d18af50ca21a9c0f281e705821adc2bf4af5802a003c0d6815105821adc924420d871615a4106836703ad15a6007872903860b0435b823914fe492229ec0ff070e119c24f8d7f07160934454809f00ca15a4119853d073e012475982c10332070c394800e8a7b08cc03283990b5e41fc00782110a7915a62b480ff070e119c6bf907f09d11ca621a84430d4d15a607f838708ce127c6bf838b049a22a404f801507321354007899d073e1694024812f033208345c181d68a7b0d9c5c182c086cf06640f890c9009109362338d7f049a2b2400740ff86ce2bd40cd83110a7a03fc2b48a1d0932126c89f925b14862fd415b906f03a2018c39491fd06191ca62a0859d0b3115a607f853d06ce066c1888c23163a15a4387875b134a39ec6954569833603fc57a853d1846127c15a809f1afe2c741658367062201942b487290d82137c0068a37165e47f41dc804706261d443cd8cdf12b92cbe43582cb073247f41dc804706261d443cd91c2946f150435f486b8d821d34604472983362bd41b380ff0a7a308c24f82b500ca0c44165856920de0adc1cc872910d61ed68408bf917fe41b438d885f10ba204454d91190f6921ae84082cb0a8215342c18bd7020204d4435483ba102216482e8c0d210a255a394c53d03360c4457a83671846127c04f8b1d0b2a168439483b68b332f5c847456998462c741cc883b106a017442186e30ad228dc00b88292232177c5038cb28ad3308c2cc856881ff14f41b38af503360c44032871701fe44fc92d823f1f6503fe6118b1d1afe03fc71584df108208fc78d800c905320ec00b85df0dc6016c2c1859d105219a4404862318e639f47044a378b4220e207fcc23093e027c6bf8399210228dc2b4823f18a60b040ce81a301fe0124006843f088613546ad8b2f213a2fe42d383ab139e269c4d690a5101a2a148414b2f80920ec44d2456998462c742b490e70b1e20e22b4cb1d0a8215a251bcc23073216542d085a30b12166411f82c101fe2f5c4ae89552102257c856885f24261c6a2ccc5890b2a2c74298856997ae211229ec36715ea066c03285690a7a287424c849b1ffa43ac52180a5056e07442cc86c10e7e1d0c2e487608b3310648da83fd033616642978b952401166620c91b507fa016c59785d30a822f7229ec56906ce066c0328bc50a7a0be417b870f00921d143ad8419196914f6032819b178a14f42b483670b3238ac6b688408b3301940cd8bc515ea166451b8b1d1c622f7629390e6946f1664032819b178a0d9c57a8311083210ec24a85cd061a2f847e3858f08ea0acc0618de10d7d1666032819b178a0d9c57a83110a82160c2cd824d1c62458c1598419092a0b245838fc7034237840618a368a7b15a41b38af5033616542d08be1076e127c15b85d50d0e37b429e456986ce2bd40cd8065189215a438b8599143a12647fe805b00ba068457f8b2f1c562102597c66d2112160c5f0459980ca066c624836715ea16643608d6d004e2cbc24f8ccf15052cbe24a82c30fa63aba3aac541160e2f5c75745998ad201940cd8c4906ce2bd42cc8755163a127c87386c30a4e2a0e5ee85d68eab12545f082c30b1e090487345998ad201940cd8c4906ce2bd42a08583049a2f5c5cc849505860b1412081a7245915a6032819b18921c5c29ec3670b2a066c2d08be1163a202c2d188090b1220a41cc8311106a043c541880d150a210c02e805b004e2bd46bf91b5008e01140328b2e86cf14f42b48af5033601943aa8bc506ce32e480385cd18090d9e032819b0a7a1d545e28ed5197201940cd853d0eaa2f142cc856915ea16bc1e98366978b3adc24a8b0086cf0d9c35986bb0b9a2c7401391948b9b1aec24a8bc486cf38c420c830d1f82373c71884951b4e0b240d081a70b9a012417680c3107e0d9c86c4cb98a7a066c0328c4919713b568ce841918092cbe59786b3199f1aec8ca4b2f965e333c81886211da9312611f8c4899731d540cd80651971373e6b6883e8b331d5429e856915ea066c03285410a9a09346e785991f9a401e718841920ea38c424a8b01049a0acc16481a10092030c03e883e856709041598ee780b63b9a7e6cfcd200e41d626b89cca00f172c24a8da70585373e2a685410eaa14f40cd80651b9e32e47e6c23f0352314c0804cb9980a125416182411971373e2a087550a7a2bd40cd80651b9e165c7188419092a458c5808da71c62125416481a10092030c23a4e31893e0adc2eb4dcf8a9a15043aa853d0ad22bd40cd80650b620f4c1d68fc1049a373c2e584951c622c0611f8b009c63490435b82c90342012417680bf01861dbc285807d1955373e2708d6d1b9e08fc7184d6d89c209040538e5521b11d5629e856915ea066c0328a1d0932126c7fe90eb08320ff40d087551f9a46746b690fb058135b60d080a5143a290c0e88d6d218a14bc8734d6d814a3ab46b64fcd8eaa14f40cd8af51ffa068424d80a509320ff42b480650b563f341608aff232e1a2c0eb4fcd943a290c0e8883f0a5e38c66708cd500191d560cd853d15ea3ff40d08a1d00ca1d54160823f197308e442247558a7a)))) (q (q (ReplayFast.packedGroup 6 0x217454d86672466082c3cd837b02aa071c0fc46678b3a1ed22bfcbb901fe109403291b50afe1d34333457f81fe2ee42ca84250b420eec25584b51f5611c425b91b5002a168c76c8589091212140328399222e322c65981b10afe476c5e7869e8aff1dbc09782010432075c85e82cb0afd32ce2518bd71bbe08cc884853d0ece3f1c81a4c8b81fe2ee42ca84250b420eec2558fab08e2168c8da8485146606840e290b922e6495c4a54c71939e25a4555897e965f07b45974bdd84622f525dcc9af04e740cc07f41af9bb2214a0bec23f033a0b220b5c2391d5d03fe07f801308ce0e1c1c5817d035e05ac24c41d98b5a42e45568e3c835f1c5c387849f1afe1d8415a8c8e82d703fc1c3838b049a05f4233801300ca05ac0d78e2b03b209cc1d089a48d372dc449345399c5e1cf2139d1bd1976011413983ba83b338ac1d489a4835f05ac29c80ff070e0e2c126817d00ca322c031805f09d231c4645838708ce004c1cc81af21be07642d3858f1992127c8e88cb3177222fc3628b6524ae2f720ecc05f0d3506be6388c8b07160e1c233801500260e8c1d38063044a16742c189b3199232d45b2885f1036133424f8cbb008606bc0ec81f9026a055490d86c5177e03bc4984cb5893e32ce3b48cbb016a142a645cc0518e22692036c6c500d931c62338c8a9887110c3354c0589aa136400748f384661afa3e5c38b070a00541cc83a907422f5c3e5439f91e6005409785ad073e21aa0b5c16b01fe05f4233838b17ae25423e5ce3d21390d9e11982e905221f2a0b5c0ff08ce0e1c6bf84d5001e0e2c126806502fa38ac840849f013e14e41cc836702d630142d3859d0b2243bc5fc89b321362d92602c467070e35fc26a800f1c56127c04f838b07321ed48408bd717721b0c35f823317ba32fc88589fa97bb43bc42f885d10222a6c5a989db17ba275a5a9cb53196224f25eec9d5127231044c04bb992be475c86847b5871600541d18583074e2f5c26689b302aa012465f906d033221840fc883303f6267c4ac86770413177c4ab416b87160e141cc83a907420e940248b830b220824266816b05961ed25c1c1990b5a1b0c35f82b5232e075c2d9c1eb03ce356a1b3c3990ed223cc1b38591052a083c62187b486cf16cc1b34b53996234c449047cb858207941bb436791e60054009836704660ba45dc82c1038a04b21b3c38b11e643bc8408015025e0d9c361858f0d7e089c1cc89a7133214443e5436791e60e642d687b5073e0b2c1b348f38a9a0e9c435cfc706cf0d9c02445b38ed2004c1d284750b66066402446678d82137c270873d0caa003a29cc17d01fe004c23383870a72199a34fc69f155a1dbe45f8cc9133e42b442f8bdc8d3f22fc6648d468ccf16842ca8b0b077601146c8457f92de199c4b5453982fa2d4c29c89a501fe0e1c233849f013e0e94024838b02fa2f5c6bf876f049a14e40098065073211d434f857f12bd1dbe26f886b001d15fe38c85890b4616842ca84e90a7a08cc75987610582070c394453d92a6428c4ae90ad10be1c6c4ab857f0a791a7e02487671f8e086447986d306ed14e60be87650e1e03fc0be85390d3d1db656b895e8d3f0e1c23384d90b421654585869ba206127a2d7c89511e514e607f84d909aa003c0be838708ce127c04f80651c560e2c56485890b2a168c2d08015073216bc27a869b0776011c09680df21022fe43b28213188a1a9c4d986210e36217c40890ad0a72265234dc76500260e9423a80490332037c2d9cfc711e61adc16045af870e119c24f809f09b2135400787650b2a16bc86f850a8b5f1d942c485a3071600541d28bd70a1601240aa869f0d1231c20bec0ff070e119c0be8498841b1a6c281417d81fe0e1c2338013041a05f424f8d7f223d15a63638fce82fb41d407f838708ce127c1068013197602d4022838b049a35fc0328399115215a40be8b830ede273426a82250a1505f60098cbb016a323c1cc817d170616ca0bec5af0eda05f22d7c4d5001e083c60245698732019407f820d08ce0e1c6bf838b049a127c0098c8f197602d445485af00860e1484a858d19661dc488a856899671354007865112b62ffe3658d7c917f25dc4fd8bff05a226322d7ccb31a4616bc2d290e50506256a2d7cd230b5e16344b989f713d62764492895b0bc20a0c65888bf128132ce3b584d506f6084c00745af8b5e086c602c3750512256a5eed2270e352d46499810f122d083607f820d074a26ba106c0ff070e119c24f809f16a241d41064b2f83ce075a106c0ff165e08325e2ceb305812e5617583678332480a106c20d01fe0e1c1c5824d07320d9c2d48b8387423f0a1b3c0ff070e0e2c126820d099a119c24f809f1afe01941d183a70b6241fc024800f041205ac0cc81f9056a050c3668a36841b03fc1c3838b049a119c6bf849f041a0d9c597c38b08ce468c4ad4367813e0e641b382cb115247921b3c36715eb16944ce457f9ec218d44f282df130514f633390e882d706640b581d686cf0d9c2d783a1135d0d9e2a683a720fe012400781992009083607f838707160934233849f013e35fc1c280650a7a1634106823306ce3acc17882e9083e15a432886a703ce341c2bf4569801e0874394436787160b042b481e506cd15a600a85690359083629e858d01fe0e1c233849f1afe0e2c12688a9013e) (q (ReplayFast.packedGroup 6 0x276c0bec511235105e6429881116a626520aac467001e0294250411782fa03fc33380ff084a05f40aa83b908ce082c0328459022e38ac6ae411782f205f407f842502aa0eec22c85a710520ee423380150026437c475830d0416128c03283991aba128425880a900c2017c06585cb02a6142489186d50ed209dc4ae90a7022d05e60be80ff084a05541dd84590b4e20a41dc846721be23ac1868dc70416128c03283991aba128425880a5009246842668445001e06640bc876906ce0e7a0bcc4cd21de42045fc910902f241b48688819105e157c09a81f903f646a433b89d68567262416f894082ab03fc0aa84af02fa26920aac2b302aa15ac1c3846702fa082c07f842500ca14f471591ac8d172cbc0a9453d81fe1094105817d0a9a05542b58467070e0e8c15988290b3a005400985410946128405d80a90092134c030805f0196172c0a981b10a7a1da47cd453da246088c0eb830b14de257c4ae8c0f20da2134542920912f10f3e3678f9a85670554454856a82ab15342a0817d041603fc212806502aa11642cd8da51c5633dc8b184670e8a46b2104c6bd091a377a0aac2b30a9a15040be820b01fe109403284590b3a166c6d291630026119c1c28bd7094202ec052804923420aac33380bb099a012425184d302aa3f1c435800f088a111c27d8bcf12b207ec4d882090cfa19fc83690ba841320bc54d8baf13310556266801502aa0f3c222800f033207e40fd895d210224c44bc82df20ba2564836820918690f3e251844712b226c48408931079e2154419897905be417483682090ce911660be89ae879f1bfc37d916f04e60b7c8d742b38b2a3cd2155c0891b1109ce4f7893d1c4a26120cdc45120f105f610580ff094601941cc8461096e11c47d584b5095609cc0be86c119ee00fc3a186d50ea218840cd82ab079e004c1c3838b0742128435f85ad011e02a4113806100be19a4519802d0316071c0e181c504ce05fc09a89cf08b214f44f08983127625b416f82b31c8d14f628788d71032203c54d853523d61bdc91b4459927225ac52982b399323a7a155c273041603fc212819b1b8e05f403286c119ee1d4436a803f096a3eac23084a307320aac1e983a10b4e0acc053848f08b243bc29e87610a62067416082cb04f6257485387048a7b465c11f82b5057e016c9274459814a029c7568c7b23a6488c42242b382d6377a155ced917ae252a0cdc17d04e61b0423083a9146e05ac0cd417d841603fc0be82ab096a12dc23084a307320acc0cd8013070e0e2c1d084a1015201842e58bf92102267c3f1803b13290ace07f817d055612d4251806507321a7c7d582b3034228ca0bec27301fe12ac15584b51f5612dc230820b084a01942a0854d0b3a166c1d4845d033605f45eb84cd1916029c24780a5078e1164222805b10d6066411f8ca9058204d4165883a88b313341e384450f650aae139820b01fe10942ca91b5002616842d18ed917c212ac25a8fab08e212dc23084a300ca0e6425082ab210214f4054806100be11643379175117e351c55691452442325a29ecbd70d16281429e895e940b362411981c517891a2e3b382191f8e43c2155c2730b2a16845f084610416128404780ff084a168c76c91b5095612d47d58471094601945028a331592468431086490d16062c0e381c5001e032c5e78c9704ca273c1138c971d92329c91f884d150a1f6c90682ab12ed325e85e914b194e48dc587920c856712d47d5817d0d7614bc6ef80a721cd05f68d081a1091e0ff40be8ddf05660b12645c4a102fa377c1209148943f160c2c783ba905316542d083ba8f97071c2eb4755924627cc4eb8c9712e10c467e382c484172ee407f8065041638ac50f83108aff245c4d589a712f64134499431180ca2ee41058e2b134a082c26f913b09c201945dc8e2b0d8215fc07f8489090a1094251839906221d542c7859123c60ed476c90ef001e1afc3318d5b1afa07b43e58cc9139e46fc51888550df6273a3e5d0ef04660b1416587cb16a6254a3e5ca3110aa1c144e747558afe082c18880ff1f5611c45dc84e109be01943608489090e121421284a307321f2c1e78013002a0e2c1d0800f0d7e16b467288290526048c8c0875504cd20a68778bf904860a345e992332132214a3e5cddf047205f412086bb23421f2c1d088448f97377c11c8399076a003c0cc82c50eab0b2c8778bf912ba254c9298704862303fc7d584df00ca2ee43608489090a28dc1d4819b062205f41208f6d10861d5441447b59f0e452a3b7c75d1641082e07f820b096a199e25789a484171dbc4d2876f222e03fc212820b1b8e15fc5dc848508e23eac333801507160e843da86c30b22322c6218e3d0f96495c85c4c8b8ede03fc7d5866717720e2c25180651466013c0d081c7038613a40678c71979e31c44e84bcf86f61b541ba47b58ede03fc7d586670742082c2bf84a3195e1ed44cf89d1133241b479e89948ccf03fc24480650ccd1ed607f8487140a17540d0819a8edf082c2bf8bb901fe121c21284a3073242ac255838b180a0eec564858f0d3f44245fc908116ca05e442e420b8416269407f848900ca0ea47d58667833605f46ef82411955082e5dc859b0b3a160c2a0857f01fe121c24284250946019425584b109aa136427784f1076601242e5800f002a26cc84084cd16ca) (ReplayFast.packedGroup 6 0x114c2805071935a03a44d850358bf23b52306c60d13f140ce11f91c0a05708fc1634d3b81aa34ea813c1ef0585404611487a2a01706641604bf3896a2d04029870f15962fcc05c9007a0c638ea802c00f0f653ffe7e3832306f53f3e008808898971ba46254fcd963a21227e1c969045224da57ac9990c6a455438d460d95ea1832718cfc71b8d281e03284728ccb115471841bf8cca281c0df4fb382463e1e8ff895a83c3235c0f0871c8ccf17ec3334f6d85e2048c119825e9ec73eac638849907ee15f471d4f61802a14b48154f5588c211ca7a5c09f0e0a32d405f85069dab0fdc75b4da7848201f265ccb5907ee175a5acc2331ec6012234ac6b909164682348c4551b4d199e17882170342048c0eb460d8546278c4ec89250cce176c34886950bee183c30689eb14921ba431a871b10be20445c4894111d737c4389469593ee23ac65c89f70546199c34a86910bb6276463689cd12e63cc44c4892513c603747aa82fd16b132e64fb88eb13ee199c2ed8925054627644f185fb18da17e44d78fab1daa250465c8b891e962622475c9e313d618d437088eb0e353d564a0900b17113d2e5038c909e77377c6384ce18a5e08fc67044d38482134a79ac7d51ff53c8631f855c96b32d644ad486990d2281c7044f1b9f563ffa0cfc19f220d32e604f82ed15de32e276acfab1d5f118404284749d5b08cc7598dc69c8f019c1aa4d6f801635ba722cdc718d641c271ccdf10e2d371e16182c1013e371a718c5f900ca369a704c5f105c23162456c52d1159373e09c864111ad285e80182310642285c1608dc7834201226d3c5f907ee12b42154b8787ee10aa29ec4610a79045e1cc8b87022d364604f80a717aa242e0e2890a9afb01ac35e8a0e80d7203c54d806a9adb12ac74a4d6b821e1f62507c82115362d245078a3a9abb032c8924d478e4208147a5886099bf048475d4b25808e4042151c2a313f128de0418e3a919f2c946ae42a38546313451b8cdf119e14842fe855713c627c4315916712e624946a383011ad608026a3c97313e217f44c48d470e420c6459288651e5e25026b5c2ff1abb04a45248d76964b07442fe8521024237c41fb8f80919f0a8c4678b250ec62732467ccdf12e628dc836898906321c84430886510661e348b3898913e20a8c49282050cee176c4678d478e2e354c25787749a6f018426c8bfa99bf0a8c3338aa305f2027c51b85fd20da176c4f189eb0dd2145c4ad8239058e0b0c0c583150b722f1c4128860946f0a8c3038666854727e48b382a28697128405d8df88547256c1a5897313ee3cd44f8892501de250466f88650f1a0a8c141898905a2307a151c95b1e6a0d2c4b980ef128208c41518521189a32245978ce5025204847c0883f07ee11a451b804899bf256c15185211e6a0d2c4b980ef128208c44f189f10c56438438e8721062a26241418c8919bd0a8e79a89f7069643844b989f113d6177c4f185170c560a8c152c85d15360a9462f42a393e227ac4f185170c56240444f871d15f60a8c40c80fe85472a6c41082a318bd34c616890269a4734dc2e94ce58462155c35985251d75337e16d82769913152c2ff882a85b735ac16d81491c712ad66388fab156928de04e9156881b11840428a3685b703e46b542d985ae08a415342a385b20b6c151840d1a0531362a481168697199c2ed8f35069617fc6fc809f12b608e465d899d0b3e313464482cb13c627c44fc89f7124a2624667c2051c2532ee7e38aee99130b1c2e38c8899733f1c64485c707fe0b1c3f291b899132c7424f86bd08ce32241634cb59ffa127435e85c7058d32ce8f987a58dc225721a5cf350cce152c2ed834b12b626742cf89eb124a32cc14187a4996727e44f88989195f081462848bfa0da1c721a5cf350cce15241a5895b04720c8464b861b008a10742148b1d117e26ba64bc2eb19170724160434b9e6a459c1a54c7b92f228444984aef84722bba638cfab1685313625b89ae981f436450e4bc586763a3a5dcc00d03592e0e26f8f5496a70cd4199800c8fcb09043f24b2f88ce0ffc1cb85d10882172a541ceb7035204041fe85d303ea19b2529cb110e3923ae475885e946f3eac23c4a1f88ce126c24c809f07e60122507c4a307c61262269c0a7143a377c16184a11f561c14063841b09a523ae40d80fe917f11847d58e449153283c02e436f8a020dbc2814179911205e4095483b8e0a3ff23f1c6bd05911cde0b582c08e0b12b439b46f79e7604aa333c66713991a7e6ef8faa8ccf26bc2b5c46100ca14f6255847288b30fe4007439f808e3c8218ec34717a9082e55e82c703de06b20ecc31d009105f60e8831282f3074416240ff93c62d8c4f5406581fe109408b8bb90b06082c50f84b50b22162436184a300ca0e640bc81d9189a33dc3a186d50ea218842b3827721de0e7c4f6892713e6276c4c5820502f90e7e66490a7181d076608b8bb90b1e03fc2128a1f096e11842c18be1041612840bc83b5002602a4065805f00c23b6400a8dc7095612d47d584a300ca076451981c7038631c20ecc5890b22163c2c1866b03b105e608b8bb90d8603fc2128a1f08c2160c2c78ed90d7e2f8410584a1076a005425a8fab08e2371c2c88589094601941cc8a8317ae2e0c5029197056a0afc8778e3d02aa075c310866103f642040bc86fb13da))) (q (q (ReplayFast.packedGroup 6 0xfc4f886e70bd21bec429881b15ce278a2d4c0ff007e16a423e89f112e626243fb87cd8f9a27322d4c1bb007e16ac07f85a914761ad435e846708d220fc59691b912b52cb6524848b0c0a474a51dc5a9037603fc01f85ab2366197c32e912f15d23d7c411d17112b516a60dd80ff0cbe1974897803f12b61b2419f873f0eee44544d741bb807e16ac07f85a9170e06ec103cb2d12b506ee4f180cb0d6a38cc3a187571de2256a065c9f7069a27644f889eb0bba188c4b986f102b611f4507882f0cee07ec0dd84a3093612641f18a3b104620944088855157630ec62f8103051e0b2c13390c10662032c1ba41bb93e227ac31189d90bba19dc33a89f70de246ac5d7840f10a621544088825157632f452881bb040d2e1e8c980ff007e25cc23e89f10b5226243fb8b870936470c4ad4b8788fa00fc4f889730b5226248d987f793b227ac2ee89e30c461bc448089f717b20b4442a91e5240620cc4128675197a103c21687f71c6d16a62d491a9135d16a601f85a901fe2e1c35c86b51c661d0c675877704ea43c25c3c03f01fe2e1c50c90f192b6414e364914520a643c43a14b87807e128c8be8399170e4802901c1ff0c5e3b32900c03f01fe47f68a2895aa3df184c08f8556a3d32dc449751e392e224445b88960a3b710f420151bd824e46023e6c749095e46f48ca91db0d6a11a4409873f191e1f3478451db895e1d241a247cd887a1272103c42d031e1f3410351ad860a46b28e1c6c923862e2c64780a9184a1c5a83ec06120f94726364833d0e85470e364833f0e854706030801307f202a425051bf9aee126c0e880b9009146f625787491c660d128dcc65d2372286c2df849d013202e4821872f0e2546e6387872f02e533ee3a58cfaa35f24e4287893aa35b048c8ff51a988c212d424d83d515d2126404c83f7143647228cec6230bbe39f44b0519580c2017c334518f8eae2c7a748c7571d2145de6fc85bf096245da8bfc72f01ad09d632e83fd22961c1413a51798942474c8f44c838cba320a8bbc099093945d6230834b0c0234e48b9c1c5146545c682386c902e50d2e1ff8ae906963d827b1c4611ec645be0928d38997b145c65e5155896e3eac6fc8d39038a174a5d6d17f22f22eb28a5c3fd114945163648ef10e85446e3648b1f0e7e07dc820833f22354346364873f03ee434289dca39038e0c3a88fcbd91291446e7be8eff1c022f6278fc6fb0dfe3c7c2f482d1130d3806005800d1c02202a88ac461095612642df856a84eb11340308275244a02d428150498dce4122885c04508524892884c33b00b2134e23484d2a20f032c86050fb8836128216cc6e705b138ee5a18e3b01a243023d4ca490c1e1ea278dc3fd1e3533ae196895a807f03fc4e684d70ea600fc4ad86c9067e0cf45c1912e807f33ac01f50f1867a44ba808c6f120213e8e3648fa2a1d70034007880aa1d30cdc872c6c904723e8a34fc4890d3d00f6364803ca1bf0034005911a96cf45dc0078b66a1b30cf439e50d1867e3c1a864c33919c2016a787c6c91e1d39a68c38e68a18b118424d90c108f10e461c883c6a17b06848534bc5866e2f12126c52d07fe09325e6c6b9014e2f343f250ad8d7601f2853c5d30d760b22206c0430819426635b8260915b0cc427087408ff3119c45640ff81fe27e20edc72b106618bc46b81db0ced183625a84610e261c3c17a8df1084e1074151d1d11c7503fe15189d9139a183407f9099095e3fb44d747cd9c6e1fe43e64b878a7a26ba306c60d139912ee50d84bb10eb291c389460d93c618344f8862b01fe426415185a910ea286c4d78dc50a7a0c046bc80810742262441f88df0e421c8c4b98315160121d684c84af13c618344f880ff054616a40328b870e2e0c047e088751311429623a8fb31ea942766bc84749fdb371429e8fb39af2418a7c3cf1908b610dc2e84f8383421f927bcc4b91f821c42686c6ed118a3432722c18b14a133e6053805c918b1bb467c48758c56143c4a089730dda08a467787208eeb12e4387471583a207340bf40ffa1320a8c30685ab01fe0bfc85287170e2a42f47c34715851e0bfc856828f02321c54233846910e91c56853871512b503fe3069099054616ac7228f7912b60a1407f87750e261c3c17a8df1083a42f48a38fed23a103fe151860d0b5627c4722895b050a08c484c8f7913d61774374898913c618ac28780ff05ea25cc390885f10ba204441081170a6e16dc29e810307c6451c4628c1081ff0a8c30685ab23fe18344f889eb0bba03fa7bcc4b9149237c47d94e459312278c30689f10c56143c84c82a30b5216ac7bc8775095e42740228e451c7225cc2ed872110be204429b81031f0542f64f586e90bb6278c28781030a6e20345428b6481ff278c28781030a6e203453380fea15b097c35e82ff04be099c11a90a785fe1c5c3018a1b0c0a31dc03f91d107fe21d263bc09f18ee2d62852c28f05fe12d452484bb024645c27c1c3071f0d391625780451c720c1c0218233013e39145ac8cb503de06a426a84d91f05428e1f783f3079542762578a1b00ca1c5c2578e991be21c245c3c453170d426e22d83d89ef33de474c50998546183486b4f1b914a3c6a84acf6d1f55423e07489ca9fdb119c2348feca11306a408050858a5e0402841c9f3131648f44ba507f817a02fc1305075895a) (ReplayFast.packedGroup 6 0xf542d38891218e1c542f48c3311922444496896105be37645fb8853174d232601f8c330bd2143c36085a708c21b9c734885310aa2044419811708ee337c486892f16e2188473c8743067e365c7ad471592e2248c49f87151866256238ac10f08c2261c70c871514d12246255853d07a6140c8fa8a9087ab267c1ea89948e2b128c2ed8a0687ab327401f8275187e08342d681131afa251c3738b570bd2143c1ea8dfd1cd10f5664186c10ea20a5467b873b005a0cc431083d51122128c7d588c9042a214c1bf881b169e1c526becc9d007e09d461f81131af9365e8608aa69afb30cc641896319f717a428786e71cd2214c49b8cdf84521eb264ec20d133530fe4cf899504ea320c1068c3f1395320e23084ab0a7a0f545f08d7e987f03a44d04275929a35f401f86c10226083461989a51c561d3c18a873b131e169c13a897513b6249c4a1898b21a2386432e90ee84eb188461f89d712d6247449c89810dce34c46cb8c9b0fd209d454d911a987f26b49258964979f0ca413d4b2f936226b467d89a6964b27cc31589fa8d1701848f6435b8a1e254a1acc4290c3d05be345835b0501044e01f816f0b36044c4a5416f822605bc01f85a7129505be0898c83007e08342d6816f06b21854032853d12a11b3e1488bd286b31b0423084e706b201941d583a10c3e07540e98b8d10890d66360846109ce14f423984770056128c259808304aa0d643a186211c0a25644ae895315ce17a4367881b0dce3bc2367cae7174a3c7a12ac02900ba426a0b7cc83007e0834089846104aa1854032840d0a7a11cc2598fab164a0a44801816f0d6e1b3c12f81cb06ee0dfc06680e0964b475c871416f990600fc230820d0b5a095430a806508ee020c23984b3005614f420690ef17f2044c36d87732006327487391c108b60f641c684a1187e05bc5e781fb12b221ec40bc8170ab921ee836862313dd095610685ad08c200fc12a806507560e8430f81d503a62e34873823509ce1b4c4154255841a00fc2d684610a7a11cc23b802b09663eac04182550d661adc369887b04be20ac0e38f87165e175c1ec83fd079521ee0e9811d165e439a12ac46108ee020c2398fab0a7a139c873852d194a0d641ff8b2f04a6095425081cf0db630fc1ba87728227320c01f86c5050e08c40898c4d0b3a10346728b2510f60c3c66f825e90f708c41438b251f5628dc20680491e6a04842ab841d10f53cd611882870d8a3aea672c5430a7e3392089c231007e1b146418461041a044c35f8f350c2a01942068f5f0a6203f45374f5fa38241045564f3584621b1423084e7172232942d391a508ee020c0138a6e822708c414386c508c23cd430a80650a7a044c7f9847308ee2b5c259877321863aea089cf35133e265408989a09e6b08c414386c508c2139c5c88ca50b4e46948738a3701063eac09191469deb166c4a54edf801a44d2641c03f190616742cd8edf12953bc641891e29dbf08c414386c51dea3aea71dc2351de938ce0e581cd04c9320e4d889a5041a320c30a80651c6635f66be89a69c6700fc3608e2b0e9e1cec8ca8f09145610dc7198e3785261b6a719cfd70b5935f610690711365320e4d3803f1906169c4c74cfb81d226ca641c9a5041a00fc64186c11c561d3c70e8ad70e76188432f8341019a141428484a3088e251c37389590bd23e4437d4cbd8dce245c698897a990700fc1068c829047208c4bb4c8396ce472c4af4c5f801643aa619c751163d208e890897082270a1c074811313d116a65b38954841b00fc2d085a9104608342308b0d0b46258c100894b17231b1457a4b87922e24cc4bd88b306323cd25b3c6c5050e2bd423484671dd63a0c596c0f1004d2bd614384e7107f08c475d45a9907e271c41f85a913a200fc2d08cc915e921ee43d84b3093a02a40688aac82271b1431a82311afa206442e8b5b178e04d418a8112915b214c62c4775936225ec4b289ab134e26cc3ba88ac947716844a548ad8bc23d0a41fc03f0b42263c106c46109562a44106910708e9208e01f85a1131d1f36006912c8eeb26ac31a89b28b5300fc2d0874d0d8233dc5c1873b0caa1a0403285a908c238ec25984b716ce0cfc4a545a9807e1d34360873b0caa2e0c67b85a1129a0cfc86590411dbd09d632e82750d661cea0ddc461096a0d120aec6110ee9032e8ca88ac807f032c8b3803f03761f340658c4d0b52465449289f113d627dc2ef89e30c4625cc37889af218a128c2598fab104626240ae812910f6256a0aec9f113d627dc2ef862312e61bc428b8c3b1282214c11482d70faa206c61a855f02ba0922411c2d116e230cc38045a9807e06ec3e680ff104616a48fe48239ef627c23e6c1bb007e1f3407f47f784522e420ddc0cb189a00fc07f8521037617f46418557119e1fdc2d888891466174c2eb895b0cbe0fdc364912f07960cfc39f87491f0e3f5a3fbc5210bfa155c8b7811b14923d8441f8f8108d20fdc8df41bba32606ea2d4d18f12b506ee07f80cb189a06ec32e865f225e26bc290917512b61b2482386be8377032c62681bb1ec626ba0ddc0cb0a4200fc07f85b112b6451413a90528197278c01f80ff0b5616a40dd87f72326032a3fbc5a9040e03fa0ddc5a901fe33ec2d480ff0376197432f912f066200fc2d587f715d2208a3fbc9d913ee25cc0dd86210946)) (q (ReplayFast.packedGroup 6 0x2e1c36f41b988fa06e2441c7650b42115c58c441584222c820dcc22912f6239444189b313620b343768aab06323cc46ca841510ba2a6c3ee81b89d8b1b147624f0b9712248a647c32f1e152e2e24f8b8b191d43c6360832f21d71d3432a873c9d8b169c76250e3922e4386004894c9ec71d642ca8f62a197108c22d5073801a08ec86591390d7d2c862d186a2940f281c590506590ba1c8282fc2a9135d0a962ef82a48b3308fc2cc4d478c4a351a02bc5dd00ad33963629256815b0044056422f8dd608ba5afc75b16bd15062a08ce49cc309048394c5781aa3982386c70d18ad21ee338887a96d71b2c5b54b35a0be2cd259cc75f20ca305c7ee48678ec6219c59c8a8ea1a3195c360874f0e76135c29384db0e7a035456d8d5b1dfa07bc2ec90d5083a3dca427c6bb109d0e7600c839c854b1bc41524599a0de166201ac069006931de63b80489b4f029c6d350c9a1f247527dac6c90501015e3748056974f28cc5d34255804a0952698c6e71a613d2e0218f4a815b3ed405640378e3200da672c51f19c941ce35d907298831b8c620420b8466082a825c373247136c60078db09f7706a47dd4e6180be412a386c70d1cc137d63b38df49f4f011c7d34ddd84663772700c00f1c0106fe37181bea18f13648bb50c58a4245521b3c32306cd22a689888a8940b011c50250bf88e2477a3f9c0d50fe5427e2339218a13708ec8884ca9847e32a231cc5170c713e3e00a8f8e9dd308a4774508f8cbe4322748c4dd1d2121ee2ad887aa02b1b2c80a4e9f84523a7a838c235213d2dae2958b6a9ecb147c7b24fa188523e827b5c6c71ed533462978cd0a0a714948f74f55896a3d52822c6b9208928063658a00a08f1b147f943fb80c60fea15ac2b523f540a638c90e09b5f0e1c6d7403983aa00e27ebc06706ad0d162fe8d4a855300fc15489a50eb612bc1a24f1f8a4217f42a88f1f0aa5233e29085fd119e154a7ccc6b908ce296a7c8cc330935298e20e8618861312bc44888130e1e07545038c1514c60c227b1ce431ec50d161a286b50dad3e1e12590110fa13d8e0ae860716293cd63b486de9d6314845df4c2782423ac2154c2a9007e2534362828b0db90aa64d8803f1e6a0aa41a5c6c510fd0aa64a38949007e0aa44d28f351ec63e1c7c8834b12be25541688c2712b2243c315820524550d2e290829306963e7c35b8abe9f23257c8368acf1e853e1e01f8765197a253279ac9651f0e00fc4a68f3512661b144d98ff101dd3e1e7b189a49ef7141c892849c9ec700fc7adc74f0d821b5a79ac9a5007e1d94688894c869714841a54ddb8242296a1a5c1271f3e376c52d86bd0c020d2a78fd1631de32b2444e85d69c0b41f43a14d978a4615426bec65f1d1d337e3608b33807e1b5a3d9d041067e1eca154c2a913610b563b288e30dbd0aa64d282d50ed200fc53d898f134a0b543b482a9007e1b7c148829522da1da436f829500561b047158b331d220cbc71a836307ba113400790aa997b1b1414386d885ab0aa44d289651352269c4d6907112f61b9c28785e913660b44360874f0e761bf4310885310361572154c2d50551238e3b284570a121404060870501be018402f88e30d561aa42fd866e85ab0b545c3c28b12990b564b2897b05a2269c4d4894d050e0a344998b87122e08a45fb89b30bc22c344d542a9934a253401f87650d8a1b620dcc1b905aa0aa264ec9cf138a271c84789d0990741c44d34c47850e254261fc1d100913046118846908ce3a0c5968c10986701cc05b808897f708044b242fd8d8a2542065c2fd018a426201fc0cb007e118425a8475168611cc05b80651436477a5d3d1790d72175a5a7d1e912192c0e14b86da94d3004c23491db09411c5619f90410e29298e05c80bf17f6127421885069193354c0ae8df0807f00fc06588c9134a1d6c25788130e1e07545038309017e1412503c813095e34fc5478a450846481c91248c9819600fc4d288918eb612bc409870f1be210742119207221508360e98f99041a097a3e7c75b15ad0f5610285dd18a109d64f785dd16e235d453141138eb241945248fdc819709d40658113189a14f44e342758196044c4e384ab0a7a22445f09142841b01d404441139352032e503895d0226281c5ab803f04ea3134464853d041a166c1ea859d14d2332449b89590196255c5a785df0c464402065c03f08c21b043a880cb19ee1cec86283151e12128c21e84a1011e251c16b8b030f9e215c9184a69807e09d41ea8a070226313446484610d82148435f846108e611dc7d580751a72047c1214a07807e09d42cd899f007e09d462688c9041a0f5461986c10b3a044c5348cc9140e2d3c4b88911233a25ba5a7ca0705ae08a4230847309462ecc91b4a07927e39e45034a6988c214848ba86bf047608f48238805106a43142518fab14d2040c69c48c9841a00fc13a83d5022631342ce89a5129a26c461986c10e9e1cec31089ad119233245038b4f12222584828896e969f311c65e4a07925a243449e9029125d2326360874f0e7638ac19f8a2b03ee19743fc8715a19644aa1eac03f04ea166c626811307aa14f485f43d5841a044c01f82750b3a424a13ac27507aa22444e783d504ea22444e2820d022600fc1ea85a704ea224486387150bd223244a38b5712560b5c5fb890e919300fc106811304ea) (ReplayFast.packedGroup 6 0x473483bc1a31e2532de50e8ef3196e2f5c2918838996f3bcc24d809f093228741e789a5108a0fe41f9822520ed319e779823917ae148c65b4695934a493c2908c6709621c146fc8695234206848948ef307fa123c1ff90a709a6016c3364c678a42269450e8ae918ce497404f84971bf21cd292ec9a518ce2ba450e83cf093a0ff492d894c949714845808ead1bbe0b242e38a4aa4b7469c773cb531071319e5748a1d0a4247dc24d8ffd1de62c1c15f86011dcd0f3e4d2924f00c2029492b8c670d661ad424d84a1095a1c147559163019a0f3c8ec92598aaa074c2a84c67934a493c92b8c6723b347644af50cfa17a02942698b0100b142f602f80612259319e4d2924f24ae029403090bd2102257c8368c67062a03344a4871d10ba2a6c4cf925924b6433a92cc4a3095a12c43828b470dfe2ea40448931059608cc094826498cf493c92b80a509a63a3406b80d924b21af423382c91bbe0164382804901e643e420e8c66a4b3126c35f84fd0466392285ec06100be19b405283ed24b203640668df9217a012292dc503082e34da92cc06100be19b4052852107da089428184b10e0a37e40d09129214d495e052805f066a3c4a928c0450625493e3ad84af10263de477c82f91f82108c522850721f2037a8e1d0ef2386275a80dc8b90d7e2dfc80d4f49927625144a18f491271493602280430c3d492e03e9219a432409a5d2cba516c51e7e44b88f90f3d223e44788f10f3d4906214861aa47f0a543b385a30db11c363ae870d1df13bce2928ef2a04f409c163523d8d561a840f5821ca36746cc2ea523998b227242f089a69b0708fc6c1523787be0f7420f845a830b16741498184a46729bc56d8aac844316f41104b9b851a2e6a794c4a11e52126a915c9ed1286262c4f9904d124d15fe11c89ad237215fc18a82f519ca30cc1615183a456277a13ac9e7131a27744fa892913de21ec8268275128a040c8c1523181fa0a02916c9832116261278bc23906663c5a8add15b16c548ae4f0891f244f17745b852219256255c4a48959209a243a90dc95312ae17744ac521981860232909c9551896255a657c95712922564657890ea41b0ccc19a8db085b70744099427983520b6c75b85d304f20ff40fb866ca413074c09952018dea1b845cb8cb2a3fb075418951fb83aa1cca25dc4bb1ef147d6013827ca3df14845cc85cb093d47b635a86d8a3d32ecc37f51e592160b028f1c90b18660b1a193c3270ea20bbc77c84b9201a1c328efc3fd2262127a76ad1d512990fb676a83ec8b97027c6fc43ed8a4217fc1fb83ed2262172a76ac5ff1da9475636291d385162b8a8e5c06b10b9470e4e98981123a276c4ea82050dc6188c61a469b93161a6c4f951bf862a46e64bd89a7135a26cc4d58057122d41ae4e289cb1392015c48d5035846614bc0d491b920d6192400680a5058e40d47594bcd814e1ae45e691b309411e963d2871aa373192c0d3906aa21344248b84ee1921604b40e887e498d708cc17a91b91f0631ac013805b00b23b828dcca49120e180c63b4b2f965e26a28d9c3f71d651cce30f83590e6546a602291a8a357154c2aa8427055646a6021861aa33b148411981212111466e11980a70416096403e51939d66012404f820aa31f08cc7598eb504c204a4619820a9f9b10641d384251f9946363628287046645f475d4ac98bbe32ba1f6c5210bfe0fdc56485cb173246341f684a1014e1cd28bec59d05263e7a8bcc5ff16b145de8cd8558a2eb155c0328552a2e316f40078e8f02d62d328b7cddf035945b6146895884f31b1411c8278a2cf027c164515589c2450e19d873ea27305747e05125847244926dccdb9171144d611c801ea11f2dfc6c54f799ef21c3a72ad08f0482029c72a510980be1384884912d87fe0552847c65f034e423c29683ff0bb144ae1cf8358a24b0cdc890c28d04f51ea63ac87a91d35446e1208c6f1bbe3c5403e4f138d8a08e413d8f130501445613d8281051a054a888c71f0e360c543108ce09db714b476d4b8b87fe06a402c45a98b361b7a089c9651266044c4a686c5050e22ac4c744158eca115c36f8ea91d9d044e4998113130610544f28b8b12a910564e982a909ae279c26c84d51e023cc42ed85e90bc227844ef87650c9610542d44113822624ca5c5c75b095e1c4c6f88a451d320aa426c86c5050e30445c54c838f9e257a5bac6e70dda27ea3bad1c71301044e15484d712f626cc4d386ed06321dd40898b7513591dd615484d909aa1f3426b89b312f626c43ba8c831e621d9432585db082a2d9c4a64185824e309c0c251079be61afa875cc271d7506160c4818503ce056282fc2271e5a2d5a609d11718262ab281ec731207a488a7b1c6c1067a43aa69fc13500d92f3e14a85a70dbd2c9e2cd9100964327742fe89ee91071d942d086df08ae220c3558553001a072c0ba812a837326a44b2905f134a135c26a84d9037212bc3ad870f0e26075459091531eee2c9c69f8a6317821f344a686c505162f3a590c75b16423d8a880ced70dad438e36b86df0d8a0a5a7b1c97b136626b437683190c561c94432878d1b32245c4c78ec512992c863ad84af0e1e176c7b1897b134e386487141b9a0be269426b8245164206e2003c457000e2e1e0158ece964326cc3b48b211906424c2ce8b189643263c3b485a11633)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x66c08981f703ea2f8c4a641138336044c199894c85571b8438f8b0f18b1044e0cd806307923b9c08989a5159e1d9487182ab12961b1411c8281026a26844cc908b13510aae0d38665072220a485380a705550e462fc8c6d0776027c68d82ab99c21fe402d419b9dce2b3c08989a51d3a1d94348861d033608cc24783910d121c9c1a484d318c612b42588eb323ca0aaa393c68100ca1a240309043079219bc06690350cca1fe42818eb300b23e0c3824391934a044c5678ee70336123c348861d0e4e115422886931d1e3acc11980a507220b1c2588705121606845d48bd48e4f08cc74e87650e4e0d24269907718c61a9c25684b10e0a31760e982aa8e4f1d9465a80a5046641dc55e8ddf05921a9c17987050e4e43e2247c2330d8a2d9c1438c111dd62f5c07b901a8337269408986910c3a1d9462e819b0d12123c1a48cb5819a1422247c9a502261a4430e819b0d121d9492b90df087a00867bd84b10041066e7738acf02262694348819b12950e460528a1d21f234dc24d8b8b0d72174a0cdc9a50eca08e492b90df08a20e44353821d039a010c0e1819a8723114474e92570eca08e465a8df7196e47f40cdc0df058e140c247848d03360e445eb4c5d934a044c74e8ee70d2218743b28c5d0d12410c63187050412252c362823917ae0a0407e815298bb26940898ee70d2231744a54cb798d21c9c00a800d078e066a65acf4b18d931764d287650d8a08e492b907721be11441408c630d4e054c01c8c528d23135426c90de8c3b3b9c5678113134a3a743b28cb7197a31741a48061014a187433790bd206a0edc3f980590d221c147598f828c3b08cc81684551d660b1c7a381c90e0a32d430e4c5d934a044c3b28cb7197a08cc7738acf1d3a134c83b8c5d20863a3c2288c7f0c92318c6fb87050112281262ec23318ba1a8c7598ead0c3a37dc0e98bd4996f3b9c0898cb71349239e37088e6a0ef08740e181cd0581410e03090cf0cdd1f8e68887e309353aae35a8eab09353f3602f806303e2373416482c10306027c0be4ee7934a044c752c76521c13a0e0f486a89c7700546904acf959e2532631c5071aba037c24d80bf18c5344650e81a30332287c02d4cb78eca438a567c1130b2a26943b28d10879f08e43628bd718ce148c0539077163906e636284d3213e319a089c9a5079e04160dc810502250f3e4d28105079d15fe14a91368a871354747448582d61afa1e7c9a5079e13542a18489095e1c1424291d9047248346ef4485934a150c1e784ef09621224242857f129520e629081a11bf2175a2bfc6c504722b5c046807d1071150e4a68543165e2b3c1e78543134a1d6c389870f1f8210744d9906d04721b144d284d909aa38ec24f82b1208615fa567c2390d8a150c4d283cf09aa3b6c525920d196e17342978b1d21cd292e3ad84ba8a87269466785430d661adc3628a4b12ba26cc8368cb3159e21848be883312b225e44d585df17bb2dc448b4acf92ba42045678bdc9497150c36286b70d6a1acc4d28ccf079e13641f691ef22c61254525834921aa409c2ed82cb12be32cc42e8a9b18b226c22a1c54312992f765b2885d15362f722a1c9a5079e136426a85431c77119c2348ee7213d150e4d283cf09aa3a942a182390d7e148c41c8b1d0806105c0228b76907308e435f85231de620e22a1d05d1d060a1c71d8eeb0dba150c8c64e83934a0f3c6678ea5210241744d98b65133e25e442e8a9b09b213544988c910bb63a0c36a91390d72119c2a8909f07662d4c7e65139934a0f3c82e823909aa3bcc35f85231f9a100c58e88389f9b011c0958fcd0ab13a0e11c86dd189a44e435c846708d23a0c2ab80f123e944e611c8ef31d7541de2018ddf24a1417614687ae9d4b148465b4ccf8eb644e43894cb7934a0f3c26c84d504722f5c6c58edb24b50f3e5d283cf23a6252a2e5cae9143a148439a85cb09392f769308978879f0f3c5d2c6c512950f3e4d2924f079e2cba3bac23920ee0b2234ac7751305112e11c8edb1b06439c05384d309420ff490643cf934a0f3c34a8ba50946493c2254ba5934a0f3c38284ad04722e9435c846708d21234752819d023e0b1c01c8da4974b2e9418a89a5079e12b4251924f0d2a42047798bdd196e22fc4d04cb790ba2a6c4bc899f168e24c25eec287231d2e964d283cf0e0a128c34a924f09a60824633844b92be25744aa895912ae2e945d743cf934a493c34a9081079e287465b86b9199e0c54752844b069243b4090895f12ba2b3c931444b934a493c50e83151d4a119c1e386bd0d7213348408b5324ba027c24b82b120f2112c1d98049023e49645ee8da50b3a176c931898d20ba27ec16f8944a4c741b438e885d153625e44cf9261992224c292eca1d249e12748b1843107de4974021819d023e0b1c6d282ab23f94976024861b0aae140c07980bf058d3a962338838999f32dc23383c70d7a287434a84cd079e2694927925d108a498404f8497199e0b040ce81a3009200342259078999f119c35c82cb199e0c4c0be91fd008e3692667c6bd0d7245f40908f99189a3a942ed905d129225544ae8959199e243a930c49d1bbe0b248b181a301e6003475283ef0c35497623383c70d7a28744d2925d013e125c92f91a720f2112c02483b3033a047c16081d51d49497e2339131234d497635e8ddf0592) (q (ReplayFast.packedGroup 6 0xa3478b4105808e12b47fe4007934a04144d28113027a05ec72085a108ae0a4400384d51bea0d8c16a417b934a04f43b48113179e05ec1198c4505d20a442d483eda3c609820bdc9a5027a1da464381131baa05ec8ec8323064a1da42d4854306460c941b1844d1d1d0e463b48bcf170d05ee09e89a50ed2044c5e7870d02f637548ec417b934a04f43b48113179e166c36b802b0d6e05ec16a84d509b23b3c22984f51f8e0dec16081e503862ee216ac7690b361b5c35b86b3179e41d47e38eab07220b0404f83a31112012464b8da482f70fb4718413d934a044c09e87650b42115c36f86d70d8a0b540bd841509aa238a16ac4fd09b232d20bdc459134a044c09e85a10eca1b5c36286b70d661b7c74e845709fe0b5426a84d91d9e438c2d0817b1d1e1aa435581f11bee47f416044ff8b421d9416a84d509b2220c30586090e0a027c6f380bf058511664d28113027a16843b286d70d8a115c22c82d509b213f672b8e83069111664d28113027a16843b286d70d8a1b7c74e845715f20b5426a8ecf21c616840bd8e8f0c961aa209ec9a5027a116427e91d90eb612bc17a871289fb044c09e84ff08b2166427e85cb0e4f176c657895e8b97166c11987270d661ae42928e8d1156029c8cd82f10252409c8bb44fd934a292c2e584fd0e6a3acc30f80431f06317239ac4ad07ee43e458e8e57069229640f790e70a5a176227ec5cb046613f4297852d21ce029c5e684d509b236c472b81ef2366409a2e5c52107da13f4300870516b2069c2e390f9069113f686a912909fa32e41a4870508d22e2c87c459988b213fc09e859903360bd48ec459988b213fc09e89a50226166c39b85990b961acc393873508a60eb43bac02b07c11cd61198eb31916186a393c5530aa2048409483ad2325199628b85b88b97166c11988ab0b96004423480a71bbe466a2e5c9a50e6e08cc74686bf1d4204848d5459987da3ab222cc4ff027a08cc4d281130f9e1b1414392571156166418a8333241a2d9c26690ef210211642e5866513ce27d44c689dd125227bc43d8b7100d620ba332c287046622fc42e8a9b22322fac16584a304be303c5968a6e8b9727ec4ed89f31316249c02b89ec8b331b14143823304f513fe09e8233134a044c2d38abf208e0a4c35986df22fa1d6c8ec44fda1aa44a41a4870509b23ff2225c2cb055509e6102890e84eb409c3f2823f00b504f64a6813d062a269408986c5066a0ccc82384fd0b3236c426a827909fe09d213cc335066636c411c86c5062a3b6c22583fd04f21ae4234913104da1cd40d49209020116664d2811309fa411c015813d06660cd436283150b3622ac13685992102172c33289e713ea26344a28929217621ec73e4665805622fc42e8a9b0cca2fac2518c0f0e4e135422683df0a0610e46ae849c8e4f003c39346659356177c4d645cb93ca27ec8ad89ec8b3308e42908b071db6362c6f985990cca176c30087050b961c9c81845cb89aa0ff42e547278dc2201c0068eff1ade005c43c8e7c8ccb14842a987351112348a2ccc5211e0e210c1fe81a90202153c75b44ffa1de41b427f81b884f31b1422583fd0d7244c452c82790c42176c0dc84ff13ce27d44c689dd128a36e449444ff8dc21c7442e8861153620cc62c910d09760b7c5a7893e8977471c4c141b993ca276c4f9898b128636e4493413d837204f408989a509fa476222cc44d077a116483c41b9827a269408986c5208e06e427e84ff210209d483684ff21de017c031904704721b1484f828117ae04d40f682c1059612ec8e144ff80be018c11c86c5034e3b6c16480a7234e360c02d44fd8eb612bc38982f91f82114c5bb44bba456213c4c189e1127639f448f41b9a08e08e436281b924ae36c426a844d1e260a0404f8d5d02a6314c07880f90626140c07e82090b3106e63ad924f0976135426c8c05213e00342988bd6827b2694089859b0e6e04f401590e309fa018c02f8ecf09f213cc50e81b9105113f609e89a50e6e044c2cd84ff0e4e055c27e8e8f09aa134c33247278e6e495c39384d309aa002a393d2570d8a319c789909f1aba1234249861d889a140a27fc13d134a1cdc29083ed15f21c9c5eb823908d2497c6e387750c3a027c6fc8a82827b269439b81130b36411c27f813d08d20904053924a827b04f4291852500b504f602f8063189e016c09e811b1951313e1d185510bb6257c659895d1817217454d8949192224aa5eac93b189e277a27fc113134a411c39b859b0e4e13f474784d509a62f8c27f8bd5023646a4454855518a60eb4819804897c7148c292805c97ab302c27f48a9a35247f227fc8a90746017227ec7370b36136405280d701b2378436b84fd09fe34dc87c83ad21460f5a393caf91d1e13543934af989b2433a247c7050806123a414ce8d105208fc0d182c10592187404f91fd0aa52b3e1208af8905334841d1805a8e6f12bc667472787fa172c25888390e09199674687270e6e0e441d183ad0a9e199402e43918aaa348444483908e6f15442a983a311121cda393c7270aaa15448d4817c8e4f0e8c1d6816b00ba18742a98665a066186a30ec88922ce05f2089c9a502260412247c1a3056e473424f43718eca0864382850709320dc48f641139daa044a1c8c23f0581044e0898acf1dce123c4a5419b84662af46c882c08227) (ReplayFast.packedGroup 6 0x67610483ef1f8e0672104c2090e090afe3b482bf000d066e2d982a9047e005400389a5011a06640318061249e11042c88583245e1854246860907de3acc0cd834918c60a1c24e825f04c204742be43ef87de2c22304c007134a023415484410b0616440cc8609237e216a414d22b13b5182600389a5011a018403182a90b66123492781990882160c30a8015245e164411f83490c12067416d8101056e127421c843d1ab5067611f82c10586067404f849716120122304c60918a5123611f8705091a067410482c7069207440a6903288830aa400a8011000e2694046819900c6018492786c305aa0534078834918a6182422088a90aa5182616585cba1de42044ae8cb70df916ce64b82a8879b172c4d642a9800e023489889a50332493c36183cd0b0618540328a0d05510f36003808d2262018c36182d5079a2f5c0a843cd828e25321dbc3df02e21b721b3c9f516e224a20cccc8707fa19648a5913102ef1c1424c408d800e1b0c046858914da26920aac1a10bf6174a046c9a5000e02340aa801502ee1da455082bf0b06163c1e283b7001a444c1b382db03310ede11f80150022017c192866b0a850afe36186d682ef055411f8015011a001c0bb858f078a0afc0cc911300be029433582c701f2356a0ccc23f01e203cc0cc8d5a857f055400a800702ee163c1e2808d0b06164411f8011057e444c02f866b237e150a15fc2cb02aa005400381770b1e0f144d2924f011a160c30a90ef0022420407881d11ab61c143108b8b076e216c223895d0dfa2154419867512b105de0aa823f011a001c3618177057e444c02f80a50cd60b1c07c8576857f08fc07880f30aee06665c582c082ef001c36189a502aa00540468829078a1b74008924f033205dc75982f304ae3aa42568453222643245fa83e082ef43bc16580150d8620a41e2823f002242040bb82db2226017c33585991d0e0c544ae8cb30dfa20ec42b878d057e30fc4fa42bf96ce255a0bbc23f02823dbc33581eb19aa2e2c0bb8fcc8333269400a8011249e001c22088a90aa6154408f817d079a1c1405f850282ab023400386c317c6269492780070d8602345d4910502aa16442c188e3025e1854877908114862a0c11c895d0332029415f91650b66128c65b86fa8b67287c24c81d7071a16ca0ccc6c3175244142c8858311c604bc92786150942126c1c687050c1206648d882c494872694927808d21020b2c54182391486128c4ae86ff196f21345428cb6950728f40034155811a269492780070d862f3441488e3175200a45418385071a12b438281550942017c5dc8d3724b218546918769172a3f1c806812e9a4726949278615000e1b0c2bb81eb0e0a06642518bcd11c6420469182c103ae089c11c81031a7a25744bd82df126534f64ae86ff10a61f54124892a9a47001c361805f1a4534de0cc805f11c61b0c0f381451a42185409781d71a470ad435f4d1b933634463128998996f32fc4d9483b9a862772046c0070d86023400880151076163c1e28cb7001a196c0ef4cb7800e2694046883b199e160c9278cb716a606a411f80a5058e0b2c7dd86211a45333e11f906e9077001c4d2924f011a32dc0d4823f0d8620ec5dc8335014a0b1c1658ccf0c42344418a8d1a996732cc4a28d37127132ce4a98d3713ea263465989289a6f1b8438e885d12b22a6c2f48c589a37346c4ae4d23862a26c468dc95f0dc21c7442e8959153631642f489529a23001c361924f196e2ee40668015002200848638eb70aa6154424580f10a060f342bd4ccf835208fc361924f196e2ee405282c7019a005452c85750aee3eec24583c501e22ca465ec3cd0a0532de86787369077325c046d15101191cd6233846900b2041688e90de811b001c39a858f0b06269492786c3020a20ec0468cbd196e196c86f4cbd943a3e0c00580391c4d32de46183ff1181023641d8043000e238c0464735934a493c00386c3179a041441d88e300861cd4046d0bd00b202346d347359772134c39a8af90c020ffc007865b118132ce2f48e109753029c5d48a1c991b01146464caf92be0aac4ae4ca98d8615e413686dc990f0ff46434c97847e41bc0034c8ba1de42044d9899f1ae61bea643c65914b1318e21e843916d512e611f84b914923f0462ec19d058d2ea687d8ba8989f1dcc36b4c3f931a344c4944be388ce11a48824bcd88ce11a457c4bb988b22b6c5158576971707dc3354b679a7a48825acc46923092be601380290af52a0e24c849b014a11641c680288ec31d841bb4a0d87862832471c233147922fe386875d1541220e88c895c909f1d7477c484190b6253239ac4d3219e389c007800d00521cd2414c57b0aea07d433547e38d8616440a2857a876f001c3618e61220a0edc35f85430cd61f8c6889045013e125c160842b187d1cde670865b00191cd681b81de8c1319ac71e45cb8c4a26aa2d4cd4d13a116662bb814b01f2491c7d645438d86356c0ef80f9248d0f6e50e8499227e00a40128f1907b513fe302871689fb14ac294884088b315ec6e685748883160c28f86c32356048488240218a3e0f140108a5a882b10f421c857485ab15dc220857a8553398435f4021965a15ea003c9a5000e135c15486c10e9e38ac70384d70e760cec09e843d086e00820bdc4a1014e0aec5f186be827b0cec19c91708227))) (q (ReplayFast.packedGroup 6 0x14a435d86c302260234190828b202a47d4053819c811b001c046858f0336044c082851f0a4e14ac29486bb0032445c65580a7181e0674251831519161dbc1778c690fc902360cd8113000e0414293852b0a521aec00c86c309d2445c655843f0886029c6078579033a054414a8aa114be0d7c1cf808c8337044c00381050a3e14ac35d86b9003213543b48dd51542415c0538ee1001601f462292188227001c0828113033613f41dd8019222e303c08286bb000e149c2c7851f09fa029c2958019222e067418a84a30ac21b0c6458a4905ee1f9463490a91ef10eee003810503360c3627e80a70a4e14ac35d8019222e0d240ce419b800e041408985610b22149c29486bb003213541dd819b014e002c81380a7001629bc1868333191a2b3c6ef848e8777006426a80070226164408286bb0336029c0059027000e041428f85270596172c186c75b095e3f04154ca451639066e28f852b0a522ae47cb8017107a202c1ea8846822700640898f41000e0414293852b0a521aec00c819b00c6110c02e80a7033a32a41a44113800e0414293852b0a52006426a8113078a066e0cd8adb171615e20cdc19b1f5a15e402d81ed159d066e62181f1159e016a089c0070d86006408282a90336135428f85270a5614a435d86d70dba1d6c089856d00523eb40538b1d204e308c20183e11d523232089c3df07ae00941868b1c820b001c0898bd102090dc602f80590482067215acb3b001909d614a87ae837b1b845cb871a834710941dd41058032110400c8007056a09d42338469020a32ac64384e8820b124c23386bd000e1b0c26a81bd0346163c082427582260ad47bb8019000e0dc41f7858304ea1044643800c8823001c00c8113056a3ddc1b883ef0b0609d48028f770b0609d42c886c3249210ec2218c7d229605442ec8a4d0e660c8411c828b056e1d821f7c6c3033213a21b8c0071eee1b0c26a81bd0b06163c13a90de837b13545dc84590e6e13541b881bc856b044c00c80070d860ad445f884f06420c8c2449165188612e421f8e3d03310ad600c80070d860fbc2c782b50d7a119c2348493220a068c26a8992856b001c667800707de163c4c9800707de16442c188e3025e18542c7811300321b0c26a916506462e5415a9105078a104456742b58e0a044c00386c3003213548b283230ed20fbc2c1861500ca43bc2c7848d071a127c04f8049085613d454182b506f626b40fd899918a226ca246c32308220e5c24a83f306210fbe00386c3003206640898a9909d1044e00c80070d86044c2c487a903320fbc11f8b3b001a136405280d518de0b24580859910b60b2c079862112be42043d2885d1536257491c86fd0bb634d21f7c0070d860064089858903320fbc32281dd08822ee41b88fac87df001c00c811307de315c4a643ef8d8616240cc8bb907de2be40058209159d0fbe36185890332003c2748651057e1d9415486a8833310fc22185748227006400386c303322d640898015047e41bc24981a300be0354580866b0b32382c2a14113800e1b0c0898b5900320fbc2339105149632aa1f7c113003206641f7844189b226921f7c01907de292c27443ef800e00643618b590d7e4414274875b095e204c7e082b507e6127a089c1990032001c36181130d7a119c24983ef0346017c06a82c9160203e43358e0c83471b0c00681a305922ee40fb858f21e50fbe0898199000e1b0c5e6858f0e69044e0038ccf000e238c0cc80190d86044c2c8858309e6110413a848d014a0fbc02c83ff1afe44ac2e880650aca1fe2246c00b001e1232279c0070226160c2c888e303320064361844109e609d6713865b034e176424a83ff23f609d2279c4d9180a002c246ceff100e3bf48188f071ade005c31086e11c0239f2220c0070226160c4718bd7125625748408cb721de41ea208c1ed03e2356a089c113000e1b0c62743ef81aa446a0ced16f0591044e00388e30332006436184d908b22ee40de83710412044c5678c6700520e142a885db03390dc632d81a70bb22b3c1ff8028837b1364602800b15f1044e00386c30332006426c8bb908b2238c8b28209159e00a41c2838d057e044c0978bd70c2a43bc8408019000e1b0c65b895d0df6446425182cb093e075c04f8049055210aa089c00700321364361819922ca044c0de42bf83d6079c2bb42a989e61b5a104c1ed03e215da0ded0ef000e238c0cec95d12be302c65f419b89de1b5a0ccc019000e1b0c0319249087e110c2ba859103321afc5eb8a7e8333018c03086bd2262124c0a68ee2811b06b43f24019800e1b0c4d280190b1229b200cc9a5000e0064293851f0a5614a435d86b9011a1da45508199175221220ccc05d014e287477084b1188a3caa046c0070032149c28f89a5249e43bc29585290d721b0c0468ba91572016c02c8017108620f440588470cd621e47d68a0f0b2220bc5b88d6e811b269492780070032149c28f852b0a521ae4030806300ba029c26984a1062a0d2421e8439195216448dc4019934a001c361808d003216243b2864f08a2105435486a1039e1c14283849d06e2357200cc007134a02340cc924f08fa0aa400a85b303360afc2c1858f245e18540ce8315064243bc84089b1135a26cc6888a530e3a217c42e886110222a6c41991190cea19dc6db80b1082206f44a980190951) (q (ReplayFast.packedGroup 6 0x2ad2156c28d0b9642fc23a84a3175a215c3c68bcb1396177c4e382ad1235172e23984a323d208a44b145af8476282a1e7c0f701c21d1403c8461066e08e42d780a709a61f4c26f869f079e418c51b45af8d820cdc633449580f203843a7874d12fe03dc3a286c1004e24dc24a828d0b5e16ce19b8ab08b5f1b0407080f700f21d3c3a2874d12fe009c49b8495051a166401f86dc8b33137c270903c892b0b7c8778341092a2f545aa8a11124215163568bf6892b214c6ec891a804f03dc360846104620a1c35f8b7f14de03f401383951d76050c1c5840d090e3d7c84a8498890f137c270800e86bf0e148d242ad8dc60ab2134c46104d10d0688691c2857b203c54d882709462d22134c4df0cba0ff478d84a10a5a33e20f7c5211ee906e62308c711f5642720c2c6010aa503de070874f12a1038e2308d61075e3dd425988db08b60f5a070c0790d8203840dc826901ee2fc40718f0f17360a3436c8c81007e137c2708f071e02002c2de800f1efa003462f801714de33ea07bc6c106be0382071c6c116661b0407084df09c2038c6be873c81c7135c03c86c104d213840718bf1057a0c2c1dd802d01c2118439c834101ee07bc0f485210d7e22f42e985d9030a37e424a8075019103de36082690776038439c807909c20d040f782bd17e2118445b85d50bb603dc23984a300ab257402a817b92c23ba4497405582f62d5c42987d500aa24aa15ec2690d8238da134c0e10d820af4787826922aa0cdc243426988c21b0407082bd1e1e09a4715873f00821662134c6c11e1e0cfc2a2873b007e197436c800b04d22a247914545867e137c26b9004857b1b0407082bd06bf39548aa835f090f01048b8435f9caa4554243835f0e75121e32e813c857b1b0415e84d716650af6360807916060384360848700560af2243c73f0e7a01042708d7c857b118407086c109ce2fc40dc807920fa0af436b803f09c21ce41a081ef090e11cc23a88cb2279121e7d584b3090e22f422d85d50d76236c1ec84fd8072074c58242bd80f241f423080e10d82139c1e482bd0a4222bc62a8ff723150af60dc86c10b5a1b5a15dcbe101ee17520dcc6c101c2191c39e8b0d09c23fac5c181b9067a437a0dcc0e121a62c320bdce69100624b207bcbe10a8a1762070c0790d8211840dc806100c6137c5c18cf70e7628ac21b843d093212847d584fd066e05ec15d82b1057a1afc07b85651af203822b2c2931ed903de0dd86150446075c07b8531005632844a544fd8372137c66f41b98d8213f40dc85650cd2166439d4565837213f42b286c10f661cfc2ccc4e1200915967f5894a837313f40dc8f6312a1150e6cd896c89fb1184255853d09ae44ca0dcc6c103721cf419e8950864f37b47aa40e18dae1184695847701c215fa0dcc6c108c213f435f807900be18840fb8dcd064e0fe44a8823920e62ab413b8cc900b60a34247824321de06e4774893684870ea481f41858b3a0614807824289fb017c0fb8dcd0d763ed44a843f988c212d430687131bda39ec23c43278d8201e41938c551b162c0c4a583bb8b4e1b5a193c6bb1f462542070c4610dae313423b40798ea201e407084df15b903863a88079010e13f42b28e8e810f0cbc2b440798ea21b0403c84df1c0e2cca03cc3f900f21aec1938087077613f43a886c100160cbc647873d1f622dfc6e681eb159e3cb407045078b361b5a070c6d712ba33242308c4d0b32225404180e120be0dec1658473094647a449b43f989fa1d4436084610a0e137c70383f88a0f141c03c8327010e0eec27e87510d821594747832f0a861cf401581eb11b6252c91b85af0b310c9e3a883271a59141e03c852f0a5a01742b28844810f12ac26b8e2b1c6a320203cc4fd0ea21b0423086bf00f2004411f8087001a137c1fcc73b087a3c8a043c6c10ea213f403c83f908c21afc11f8bf1046a00441dd832f0e7a07ac2d98895010d0fe6647800d09be3c3203cc4610d821d4427e83f90d7e01e4283824117e201d41dd85b38dae16662308477189a15fe30a80648a0f323c00584df154d0fe627e86c108c2141c26f805d07f2381c79145078a0e159627e87510d820cb414591e10e79150e14a87510d820cbc2bf820f0e7e0df405f8cd88a0f118427e8e8f00b6252c1d086cf207d0eee27e87510d822e0c878923f001a003c00583bb108a1b04196828b19e10eee2c483ba89fb1d44270833119ed13d611b8a3c89e7196c7494459878a11621d9ca5b1a4204ac02383b28973051c1468f9289271d6c36b43b78d860b541e0844d076d0c263ad8308891f25844b8891112de25d4828892c891b10541c6845888831b0c2c88147051a3dbc2bd8a2b04ed10ae23383ff1e45104632d85d887df00a4013805b15f215e4293866a87ab128424c80bb23810eee3268fac873f0cdc42d435f89be45c2186c3390ad1066e331805b077e327a089c3391ed5023604689a4820b09c41a8408d803238ac00384d70e9e2b74361813c8033001c00c81050a5214ac293808d014a03541b8408d800e02342c4819b02261d9c53d41138226066c04687a9000e162408285270a5614a435d801909d2445c655843f086a110c0538c0f0af206741cf8147043a394401c86a48337001c04685890d86066c3b386d68337044c003830d0209044e0038d1d011b001c08285270a56) (ReplayFast.packedGroup 6 0x166601f84d708c212ac84e8a908153017c32f80a900b614bc2cc45b380b216cc4ad45cb80723e922e1c9db15ce27922d9c6c91b0902a602f8e550151166602280431182187c1ff91f08aff167c7f1454986c2118401f84ab09ae2a4424c854917ea018422690b70a01152629e803e8a8f161428f9258887310e41c68f288a1b4654068874289c30ce480544df8a5214ac02d4495825234e2244c52124b1121e25a860523f110ae8b886c91d1d0f6e016818287ab149408f8552879f2a8c024871703a2154a1b0c02713390d7e6128dc884ab37bc389424381463ca20ddc19b140601620cdc5290a560162089c54900c903ae3a481ba81c303842bc4079a16225a202ac529141a003a01fc027139900ee4f589d90bc227da013c6c1007e009c2c786d70e9e118445a803b0a4e195c52a857704d6254201dc113004e00fc45a858f00f21b0401d80550cc203ac7d7826d0e85015601d803f004e118482786c10b1e1b5c3a28feb21de044c3a788b500f201541d08f290336028c0058fe512a1066e230858f04aa038c4a8403b807e009c230904f0d82163c36b87451fd643bc089874f116a01e426f84e10e5a3eb402a83a10076016c295906f01f615da01dc4610b1e22d482790ef00aa42fc23a848909460e64664819b1b16411c43f850d0eaa090c4c5803b1301090e3aa90ef0486249c4f689db12ea250c156c8b3150e2eda121cbad10a6215c408878d04860b44510891a8487090c4b5419b8b1e22d4856819a84873c9429d419b9f5a15dc62a8145052d01562308473094612cc22d83e11d523fd402a41138d8200fc013858f0dae1d3c7f588b508c2333c121819b02260ab4030866107823ebc58d803d193e054435d83db00ba05c405383dd08e201f2156c4611752095612a83a1004a00a491b425588c211cc259825508b60efc1eb419b848611840138ccf0d8200fc2c786d709be1384398872d1f5a066c12080a70d3e09a683184728487009c2308a550cae149c3608d831caa090413488c3090e44b208bc1450af100fe01f894a822b08cc6c482f1038a0b1a07bc38d193d03ae3308e0481c314a41e240418a521afa01fc0270d821184071803f0a4e195c52a8d8b17ae230c1ff8789114a3c3c7b18fab0e8a232c151403f88c2009c07186c1007e0a1c020851f0b06362c1218af8808300fc013846100822f8407080eb09be443c07b84b3161503de1da8ed9090e198c5ff40eb97c21b041af91a50a520f5482086bf0e7e09ac36a857a81c32f84230802701c61b045eb85291db2469425984df09c22c7402d917080830a1c146804108c2009c071812f0d823d542398477207e12cc6bc823d01c2137c270800b067a39aa070c01300f211847948a6900c6288c0d882230c2a457a020c287066e08e42308f5508e640fc34f84d2807f118401380e30d8200b401f851f0b062df46c58af90db20ea469085990c1100fe013803f0d82010485f8da90dba34ac2bf4041807e009c36084610dba038402084df09c248cc81f40e3847641ba070c0270d82118436e8c93008240fc1188f5f20de47d2020c23d1b16158413e403f8d8216ca013c0f701c21d343a2874f00f21b0423080eb208e038c013836115ea00fc36a8ff5022e0e640b78a190082128c18a8755022a262c49389db12ea3c444a141b984522b5208ac115037225844c088c7122506e616f91eb10ae05ee3c6835282df37a491b411781ee00fc7fa80e10daa1b043a7874d01d6038c8238461004e2bd46c2812f207e12541ee8013198d00fe07087450d821d3c3a680f701d6038c2309047004e2bd46c2836100f21b7401f84df09c21cc4911816f0742019402d85db1b1614342e18b0b09461d541568399022a045c4b08a771301045e03285db1006214c4088117138905be6ce903e81c722ac2cd83af1fea3c0c071402781ee03ac82380e10e9a1d1403c846121de05bc143802707320e840bd90bf08ea128c3aa81b9055b27944c5892713b625d470c8942837333245fc803b068105ee360833717ae08e4918853082df03843a687450c2a1b0436e8065004f1b0407b908f08c2009c81f403f807e00f45eb8eef01fa39fa075c0e10e8a1d3c4e780f70d82118415680eb1d62148435f8d8b048622c2075c4610d8203dc1568d8501c21d141b0874d0e9e01e41e7828d050e04bc18580eb09be138439688b71616128c7d588bd0d7614b4206800b02de176c0bd89371dd2200c4b581af122103ae070874501ee0a1c23086c11b0a0a34097874d06c21d3c03c81b9092a0e648d28be1002632944658ae9094210ac11386210946023c3aa811501d625fa08ac92d235e29dc49c40eb836616d416f91eb10a6213440887d50fb6092479286e71b36453474f8317031603ac0db8ba70f86176c3d88e7d1e3a045224ac1b900f2118436080e10e8a03dc1b0830b0e9a11dc81f8d791b1612842e485c30b9e1d0c0eb833d04450f3e36080e10e9a03dc2308745055a0d841e786dc881b005c404880b106a231c40243cf8b5a166401f4361866e39546c1804122110ab607b80e10e8a01e43608461092a0f3c2d782ad04620a1c1b0852323ea020c8a382610252151c206830e855b1b0407b849501c21d141e78cc90e9a1d3c03c897f126e0b7c23082ad05be118436e8c4d0b95182630481250312073c2ac460988c2)))) (q (q (ReplayFast.packedGroup 6 0x1f340b787590eba0bd44018707062a07144e847cd82de004c008805b0e8a1d7400c84611016287458e8a3718d6308a383c16f002208cc17a8ab300e6281443841c5934a004c008823301062e34130887105260a1c02381d3038a045454180a10692018c20085d520d50fb61f6825e82df016c0b79204863b1bac31589bc82df0c74483816f1546021472f842b8a9e11ea0b7c16f063a241c02d875904660bd438388070856012430c8085035221c2215c05b084e108c7aa842b00561f3436a83e0900f016c4838759100e18642138f5508561f3436a834b1295201e50d8603010a23da383c05b02de0c7448387590e8a1d743ad823305ea3b0c16380d10e0e09844138e85084e3d52383c233058e03441438ea90daa1b44541834920d2018c86585bd0d72118c23085771d9e3a1470a847a8b7b11cc23a84270af905be18e890700b61d643a2875d0eb608cc17a8047008607243098565104e3b0c16385bd00560a1c36a86d1014a11847aa83490d7e3b6403184df02dd0c7602d87450eb608cc17a87071016221418e8c19038a311c12f431d863a03cc0e28059100e031402e82610a461b5436888fb0aa1201e02c80890092098443884250daa365a02dc2f50e26201c02d8845804e202e25a8018900f0bd4388871308520fbc119801100ba34bc0248ddd00e63e9a02ec043018a21c202dc2f50e221c4c21483ef046622140e48c1900920c7406280f310e1016602e805b00b2002a2dec23305ea16f2401c75d0eb625fa3e6c23305ea097c13088bb121602142decfcb1d8510ae11982f5052641c48ee8261104e020c04286031bba02ac02f80d1035a3b0a206cce3246d0fbe11982f50e221c4c5388aa30c2602ec1a3812104150eee685838f0af508862fe85211b1d00a60148a0280a7286c38b4029948e28aa012c2291551003e25f805280170884401800b001a003c8978029004a437c5e590048443437c33887cd225e0034007800b0052009411085bd07761b541ee923709260ebc3a783ef1b610eee4038f070ce208842de912f0a0e003c006800b059e439c1dd840d24663a3a206c00f001a002c215840c900f1f34897867104422d7c80245bd8f9a44bc006800f001600a401288490d861b4c360923716be36c2110c671225e1f3445a8bd504423bfc5e98db10eba1e6c7474221801e0034005912f0f9a2f5440586710b7a0d341108d6f17b6211453791f504ee201c6d18315159e3c1a5edc6c51d1d0886007800d001600942d3822097ab21244554bcb8b4237aa5d6c8d3097e07544364ba788a6328a5cbc4bf08e92e5625f8d609707010c0d08f9496ff08c47cf4b67862a34fa5accf8d0af52cee35b86b5010a3a5a599cecf00c2338c586c5010a122c2606080de960b1b1482e463787ce18dc2db4b038ed22f3a3e5c039018e14b42ab8425070e1f2c0244af98dca257c013894e95cf109c5474adb822614f2456cbef11592b3e2f48d629573010c26748c38e3e1c6c6618957062a1884119852719c2329462a88c2956b03dc55884151e9d2ac6295819b09be01747d64aa788c228f2548c6b908ce11a457c81411a152a2668e8950950f14444ab4a83858e0b040688e5694ff0c54160921494ef336c4ae4a69998227ea52fc9b7138217844dd470185a21c0204ac237012a455a52ec5890d861b5c3b2887f12a1296e774914f1c7d294e6ef8f150585293637486eb1375292e11f8c5c948747740244a2b8e26181460b4a2382520122510c47707c21ae4232868d1d0e37ca50fc3af1ac21ae42aa810304a1286608785e917dd283e2c7859b13ce27740878aba8ecf1d9c5634a0b8eb6280e388870f05ee305a471c0391fd1232e36185910db1231e5b88b9d185122fe20a840289d301245518c3089cb139401384e8877b0ef41ec40ff804e03fa45ec80f0fb22a6c2888b55048e200245bc51f0b0a1542458c70f0846142a457c4370886142244acd71112a15344af483d88c6119441e454d810a0a1c43f914704c21534063847a912b08c44af487985223372424c59b1f39211e143895e90871d6c388870f1077130c6f84835851a257a413c23304c23ad404281d3009119d6361851f0b060b5433a481399862c3c91d472d85be081472d83508e2b03ec35b86bd0d760b542bb865b0b7e35fc006460d8e5a45fa304c5211bf2155c09481211f02106c02444d791a621b40618aa286bf45cc7b0402786be182426b874f004e001c3d887150c1920260e781d506f520163638bda9007003c76f47f98cbe47223f2c44717d11ece36483370e7d00d601a8be88f631b1c331873a8f53461c496479d8caa050a3c4c5910f391d860528f288eab147c2c085748e6f03e40a8473583421752399c52b11711c563648add0e2a1cfa367c12117991ab60e281ac8d3314ac0a082d48cef297409280488ceb147c7e844f38a4e1644279460d804e25320a1c6c921b1007e0a1801e8c13009c4d241178b26045a1b0c9c9138a24dc5db891a86bf009c4d7403f8e260d7c387402786c2009c01f84d70ea635b22e7c69903ca174a2d9c1471f5d10e621c84a08b3306b45794549963a2c2a075c6c9067a052411d8280815323446da88cc804f00fc26b8a91004e01cc6e240278a92118401f84d7095612641fb802706c236b40758a9115d228642cc84750b6602a486090f71d59) (q (ReplayFast.packedGroup 6 0x3ef21adc5271cce195c40280d509ca201c666843f16d505d60ac8b5f0db5056640e81590eb21e6a0acc1591d3a0d6c4d241598bee05642d085890b4605d43ac8991131e258c3798fdb0c1d207640e87591fb6253240ec81d06b6253240ec1590b1225544a6881d0bee05642d1890f129e251c49586f3004a2a744a4481d82ea254a3e8c9450cdf27744bb898d1252279c67a80248c1f26544988963122a25e401289968c0f269c4b28917135224cc012897a8bef05642c4875917e6001a1adc75919f62d020acc75902b21b5a181c81d0c0e1e7444242fd92fa0c644b3415982b22b2c3ac835b0e260c0c7ee8e9b0bee05d43628b570d862fe4360921522460bf203ec07d00b1066e6c0819a8c0f39946cb8aae8a87356449c44c38e7a035439d43db927225ac11487d086d33fbc4b786f313750bf617e895e86b705643078c1902ea17dc59889a485fb33bc362872512ae18d46cf41e7852609820acc7590e1e05642618a4e82b30da436286c30d822d843ac870f0e22031c0ba80491be22a3c7e081c703a2073490a86ab0d4631fc31082fd095e115c76b8ce702b20f6c0f3885f0e49079e5ab87d506b6150a0acc1e702b219bc00a8bba86d31d6436b41758eb216543038b1511f61acc36c870f0e22031c0e68369009210942108c0302ea48f247dc6070b2a1d6447d4b158c0e16543ac86ab162a16545b0c7591c852c5659e8b1483cf07d40f386a2820f17745b88831102241342998941125a041c49a8ddb07322da2083d04d00ae0c6c46885dd16e21ba4417882114a23b041f38a090f822d8408681070325376e2da871902b6006429e836096c314442ee8b7116c220c26e5cf9b008a03047a64db18f3a2c7a0f2c239043e07941604b1f8d922c7c7488db09b93149c7684b5996b215d21c3c235070d371e3108a389b63136c00547cb9d3221c401c8842844308843e54863802a14946ed447f90c611fa1d3c3a70091105677884151b5d29c606a84e48c131d6c4218da5060e2a8a1f7c525025500161f785fd1d3229c400280c70c11369638887130c26305a03fc07f00b1365e26d8d969b4711ac7794d9d888613926cdc6b30d6e45f21c3c233046e3e041c380589a2f14842fa8d168f9714842fe8a710e1e031c02481d10f963692110c6030e1e2914212822089d3166c2744d9789ba002a6c8c6c512992fd62398bf50939363e60d82809afb00542958d0a9a03411c4d04b219ce20d5a30bc61703de268230bc617160a257a30bc97708c233d41148521048a185c4fd82d71642176c680855502062e8c37e89fa9a030ebc4d04b218a4215442a98ef1111220f66d7843d0ba5185e29085fd068a154477888891b5e10f430b4835848a3b5c2da89dd106a0904230883d1afa30fc59089fa987f091476b824108c220f46be89c30dca340461f4d7d835214842a88d2d1b5e3ada61fc98d05be176c2fa8df913ea284442b878d187e0c5462480b9160109062908d83160e348412083a900b135be36e86db0b421dca6b6c2d50af6342c8878e3a8c971924325800a9ac71d6c3874d5f819a0a026adcdcb0df534fe36185931fe134f6316855c9a7319c41b38929085e2fa218ec06106390e6e3be839b0f2534de11982c68997132c0644b0f8e3a2c3c7344d35909a2a14392895e9a5b1ae42e9843d0bad348e2e985d9083a10021b2c6bd06ca0a441b68d79058534461998e5c99f73f043ac84c71d35304e1438c1116fa016c6728c131f2133e63ad910099e3411c4af483b9d3220ec4384cdf9336267c4ca80e9132d336e16382c101a20d2266cc62b1cd9330620d8f7297371b145cd4cb7896e001a63ecc7d08ea357c659c08100b128765748a1d00b132ae8408b6499530a1c6138127107f1b1441f4a9388ce2a4a651c1a92055146628c8800992f1d4c35a8f569917119423180590d720ebc2bf43d7877e0e841eb4c878016052c0d2865b03f13206295814b19aa15da63ecf8b203931ae04284c108e9319e60b85011d321c3c211861887b3117c27683d8825b074c0964c0f8b0e303a62fc6bd1cdd2f9e293841d1ee62f9a30fc1d30c3d317659b86fc988f0c941604c318cb2196c005420f864a002a0b3cc31188e0ddc1078167189b15dc16a866a988f03348b48bb898630dfc1bc81671d4e15da614c46908ce0162607c51f1f3d302e35d8235046e44125ffc62513e1290e1478cdd2006290a5f3c5bf0ae9105e32285270bf21a9420b85d097c7026424f4bdb810a11e2425c84b03052f2e36581470b1a093a5cfc6510c9e002a127c527049d2e364fb81bd13f1021e3ab808696a3004c81f4b099612140258ec0f102a116ce19e833f0b66002a567c7e110990a8e7d582a283c71c6c0f1871e95671b04748874f191e2aa600584db1e190be65018aa3098a0be43894a3785223cd2461cb6f118528ae2cd8bd5075e21242838ea907c213e46b0847b0d722f9a502c5210bfa23ee3878551084a2c5247bc921051a255a45dc67306ad221619f800a90e31c4c2628d2e8fa31e8c3e8897b048a0b341248b51134d1a9e2ea8a390d4e0e54228840086b70d6c3d64807a0fa1cf4221873e90070a445464723884e11ca383cb9f24510c760318348838b1c8c18e871e82df0a1c130405b838a016c0b782f508ca020c5c68129183211d202dd20500b5071602d875b0e8a) (ReplayFast.packedGroup 6 0x371429e84ab1af24182070c59102d2018c0a280e11edd05a600c85910d861b5c726828d052a008407d8461004e03940ae895d0ee605a435d852903be05b41a4818317c20ed42598548830711dc6bc8a5316ae254c4e4892b0bc2296a0b6c1df0a561aec01080271c9a0a54146895d01f6118407280a301ee03540cd819d217e11cc251881312bd05a623085770aea05040b6816900c20f140bbd10f16a105a6013800b20d206641e18059183a134c2ed8b5702cf296c495415d9b8a14f42558fb282632a4403080f703be2ff40dd4055944e2cfc0e58130803300640038d1d1349006602a8183000e009c00c802101ca057411e84b882bb05744ae40f788d2004c030824280ab0aa4010895d004e00641068015000e077c0d18f6f028a06c44d28c0501ca0aa43618591193e257c233838500aa03dc010861521de060c0b4816703121da406d81771c060df20c4d215161e251a0b3c183004243bc30a80070d86164410680f7004e269400a82a903be068c7b780e50032327c1df895f028a30140d88169005a119c6aa8167031207ec0bb92151a8228447388e5282ef08540bb41679aaa2d5c2c886c301ca040c7d482bf1a821da40b342bf94220b7c5d14169804e006401080e5052a05a40b6830b242a075c382849d011e251c58790491aa9068e0138007041a269415480190306077c01090ef0b221b0c072862103461f8c0a282bf077e00b44af8187052a48a442e8a9b12f6257488c8a110f51068e00386c30b2203dc23381df004e0064602866b00c228341db81a322061272154c00703be164401384411582018402f866a82bb334c0ae420d800e077c2c886c3004e016434c81410aee2e2c420418381f6001a07bc02707e603da0aec95f197e217454d8882808308c44a64021804212bc02040fb8d862a2a044c28d1c990086010875b00830aa44d240218082008400982a9000e1b0c38780fb0b06147c464815d15461b646c588bf01120a5a07dc1590552001c36180270042010400c803f0f1211a4387871303aa298c8e88ce50e4d0106010846902b20aa400386c3004e00648a9876f0eba30943898a8f148a2f0435f8b190d8615844a6828b04f900860ac82a9000e1b0c0138019041a077c01091530ede1d745508c250e262bdc5e082db0d7e119c02c80410b1e2fec35f8467140e1a4426a8cd521e501060ac82a9000e1b0c0ef820d004e006401091530ede30945e086bf08ce01643ae8713151e108c5508af705b629ec64080410016481c866404180c2066488540218552001c0ef820d0d86009c00c80410b0600845518bc1079e1c5c2a986bf0d9e3052010c2a9000e01042c181df041a1b0c01380190112060c00a802103320b54184849d01f6053459680b7017209948664021841a0aa40038041030600544d280070b061b0c3ad82cf0041060e2c181df0d86060a044c1590552001c2c186c3004e02240c1cbcd093e35fc24c80b90332354c3ad84e48113160c36180150eb2046c34c814110a215fc7b783d10cd60afc0c1404182b20aa400381df041a009c00c8041007e1d6c0448c250e2e02e424e849f08ce445c02c8c43103a1ed2044c027055200640ac8041007e1d6c00381df041a02243da41df8a5214ac02c408982b20aa40038591004e00645e086c30d7e137c5e68699028219ac7b74041841a056415480070d86009c00c83f901122f040ef87cd00810fe60228c251c71077e10682a9000e1b0c01380191782077c020c05908ce01020efc20d004e0aa400c8bc1011200ac00386c320de3f4c02481df0e261c5c1308265084e108c36a80f107c235f20efc2a9000e08340138019178241bc361852b002a03941fc858f091a210c44885db09aa13641e292330016077c90a895f208a18844a981030e4a2a1c3c7448d8552001c013848c89bf009c02f911724490fe615480070d860fe438486d687f30aa4921420d82b20aa400386c3004e006410687170ede0fe407b804507e6305404480591816137c3e6c29313fd137e0ac80270552001c36183f901ee08346b1871700321dbc60a848d982625421fcc20d0e1e1b540ac82a9000e160c2c880271ac61dbc36183f91c720fcc02c8c0b20de30444a8420d82b20aa400386c3004e107407b85910b06186461281d50e261d6c36a820d0eba0fe60ac82a9004e00643da40f787f203dc55888be87f310f433591db00be137c24642a99eaa0aa485f8d2a855312d43e683f881cb23ec013908122460aa43ad80e487f3118485242a9804e202c04687131f820aa41fc48fb86d2270c47d874517761ec456e85691b2e039256ec36913860cdc56e86ef12ad2b761b489c3066e253a3d8ccf715ba1ec45e248fb998a23ec4f64bbb93861b041b481590e8a29344ab89c30d8205641b48745149a1bbc4a74a4d84720cdc3d9873d088646547d149c3949a27bc37789c285f31d6c17c41f383e6055a5b5c1a90d7a1ae4080854b1a59286650982df1432214a567cacf09011a5634a898a961324f4497893f00ae24e2457c8af086e2c22557caaf16c303347cd4b5f8fd236625a0c93f0f522434922893896631af425c4b158bda0b847094acb9bca0b22557cf9b1b96037a527c6d71c961b6a47dc6ef138120760a08f6e900b14842fe8551068a3c7c8b1805b1b191d66292905a8c1f20cc3d045f787ce))) (q (q (ReplayFast.packedGroup 6 0x8cc29081a9024231248768cda818b1484040823322fa17fc7598df90bea21e41488c4520fe0832040c5fd001a3e146fc85ff0bea176c0628085112a020443c829120061af411882670a9e11e4251895d162247ca040c0c5010237e42fe85f504fe08c42a6427f84fe1dcc283894a84ff485444a80850bb6130423d8c6b12ba153c2258fc8818b0104062421585261eba06bc2910db90316040808b19121b72045c287129902062fe800d1f0a37e42fa85db0d6e1b140408039018a0984148808a81031adc35a800d1bf217fc2fe85f50bb60204415854f17b61adc83f8d9b01ae400c106c14b03971da44d2414b86fe072c1bc40d78d8a3e14045c95f12ba1b148f9885d1536447c4a340818d8a1ad42fe800d1bf217d42ed852105223aa436986d112be2544635895912ba02042238b330a02142c4318ccd01b213aa040c08112da3cc44c140818c561c1a006cdf9001a005c040808b134a32dc757408b8102005c04580998522295a045c0810d86160c01385fd0bea00346274081801a273200bc0270a42005c04584610c02013c04c8079001a4334300808b1f56005c02785ff0bfa148474580810e2a046c0a081010b8e2c2a040c601009e022c04c8fab08c237e402c808108e901e63658d8b1b0a016200bc0270bfa17d4006804f013a18042ed852100f227cc4fa89f112e224fc4d28c8508c202644268a8523e61b1410a8d8b002d01e601385fd0bea0034027809d0c0237e42ed808b08c23eac04c847508e635840408113139a0164065821523e6217454d896312ba01e490f408b801a269203cc62b0e36217454d8078801b00340458dad133902765ba8ca712e9026623083ff07520a8a045c9af001b1804382804f1bf217f4290800d0022004c234809d093647dc63e84d9000e1b0c2c184f508b21afc16780750ed213dc18580c8801b18043828521001a01642338ae907fe301463e80070d86160c1048410801b013c0138df90bfe022c0068235024220ac148828704fe026400380851b89026609082350a421b0c51e8583190211841548f9903f6036406b408b8c021c140278df90bfe14842be80991b8a001c36185830e2a1afc24b820d0cb23fe416a400d8c021c146fc852101161ad423080070b060aa424e83fd0b7e2ad45bd8d09029603c40068b2901b232f2154c4d909aa1244106c00b034a1042045c6010e0a127c8fb8f710b7e002c10a814b000e022c6e2414b802a052c33a408b9bf202f4300870523ee013c01385ff0bfa17d42ed808b1ac22b6c112850b0ed2032c10689431e6624ba10ac6c50b5d08368148c0114b62572065c6171289013e3008df9013e013c065808d08c23eac1068dc518fa020473d8ca28197032c6fc809f004e18044e6870509b2135400582a907fe05ac688895f0196273426c84d51bf2027c300870500160aa41ff816b1a2217f410a895c8553090c88e849e84872c048178a58842b176c1ff85c702d60b241638315089508360658df9013e18042308fab093e37ec1ff85c702d629c416440cb9bf2027c01385fd0bb6032c5808ca3062a0b2c063849d07fa2d4c65740cb9bf2027c5498a1d00b203142348da6809f37e404f86010bfe3acc1068ca30b8e013c2508a9308d20162027c601041a17046fc809f0bfe3acc6518233204e009c637800b2262013c8ef843f160e2ed450b80cb068e2c74148854b0af21b32106c52122f232e2027c5210466009c898804f160e17fc6fc8eb31d5a31dc062909904de0c720fdc00b0cb22c6a0fcc32105de3be438881e988520de41bb80c1039e01220efc6b30d7609f407e8eba839707a480b41c58a0a142c26d82248377118c02c41b1862a2a140e241a383360bdc5238c190e1d066e38984c91a5d062621d8a5883072a0412441779ff60b7c63a417181aa2ee20b6c0e10b5905a6680895e82bb05a44e3401981c2168c3b286df00320a4c0ae41699a9e2742098c0e1014618d44e3876500122552070c0a30032008430a80e100ca009c010853d1939038601080a3004e038436e86c50042028c01391d881c30a348ec40558b220a3402a40a3803216443618021004e03ec72686d7052a028c070813102ba1dca098c6510c9e05b2070c0a30c4200642c886c30dae3934146829501f61184010802701ca03844ae87730c9e2e7c0b481310af605dc6854131804e118409880d3030605c425182688307213454287a512bd05c637d86ff04e629a479e910c8263050409880f788c203dc2509149207d04c6052813082d3028c2c886c30dae00840138e4d052a03843b9868d02d205c42b983de82d3164400c80a30d861b5c01080271c9a0a5407087730d1a0f5c3478b9f01f615ec0b484610d7e03dc02c903f07a2403a0b4c5910032028c36186d70042009c72682950ee61a341eb8b9f051a257431080fb08c2039406a80d302d2128c0c18ccf06e1060e90a8d35247505a6230826881c3028c00c80fb08c2371429e84ab1af22e0424f40a38032393414682950042164436186d708c2009c07081690306002c0b685770aea05041df80590146254425584d917e9060e1e0857902e20f7c226844f0ee505b60b6800a82d3038400c85910d861b5c726828d052a03ec2308021004e03940318145022e3dbc35d81df02d225743b9911704222ea413f818303f20f44425416988c2) (ReplayFast.packedGroup 6 0x3b4c7ad89770d1a15340d9896708c201e44b78625091d06ce28f84a30d86129c2528e6d0c4218c45bd8a09029a1e4c0d984688d1b15242c189650946217c3ea8a1f12c5139e27380588cd703c409546378ed20b3a2a4c965128e18042a48637008214844b1864f8b362bc231bc96d0a92251c362864f0ca225c4335874f12ee18ac3ad8637091e28ac4b146758d8a06ec133466b8a92141c4b146518b2a29b2327c963128e18dc2a48507075e166c015834b07c20f7421983ef0d2e236c57843ef875e432c22d8af10ab2011c1f745079092141a31bc947160a15222e7cb7f237a309c2bec52300b115264b4854912c237544a345498b9e25a43a786c10afa18dc6cb8cf70e7615244a3457d92ca173c4b486350e9e25ac2be894715ae24b231bcf63128d18d63a786c102e9066e0cd88e31d31173e2e789468c0337544b445cf8b9e180430bc76512d1180636286d70b42258a2e7c96d104625d42e3c96912ca12fc3ad85c70d6a2e5c23987130e1e030c0ea90008b8f16f44b245bf8eb612fc35a84730e262b9c38745bd8eb605d22bec96d12e214cc4ba857f10462864488896312d2169c3a7857d0dbd06be0d78a108afb0a344a3450d8afe15f41b4c50d06d115fe4ba809d004e2cda2bec94709ee25dc67389730eb62fc44b244f78d9213da2b9c1470d9608f4140456199ae048405543038d920c0a2a6c63306361c722a4c33f0ca63df2286c027224513de3a481bb1e1e13d66cb873e85b3321464c82d889bf158426bc14d09a702ac35f44cb8de21fda247ccc9091d0cc60558330893b143c69e44918e3232aa1a0c6f5068112360138b9888d302ac63e446781a6143204ac0ab012905b60b680fe88cb145c31b44638dce1c0222cc1eb0b9d0dc60508370889730a489f427f846a09fa21bc4bf09ad10c611c8d10847b285404140ab88c608f2041c23b0155016604180588137026c02c40a181420162053c0a700b101d603a805880f701ec02c407780ee016211ec46500b101ce0398058815708f402c4013802602aa008c01101550f262ef8d3086931d244578e2c868f018c02f84e50ff10afe3ab8f0f163d08de0ab804103df2c144a641e582ae01044d2859d1eb5032e0b58b06808308dc0ab81e50b3a010400686011bf217fc2fe85f50bb60afc1a484c1012a11d42de8b051eb6030c6518f85133e07bc06542bf82ae2c144a8423782ae167458282371eb6254211bc1570b3a1ad43d78295160a0794020800d0bfa17d42ed85331f0a267c0f78945044b20d406541efa3e6217454d8c7a83cb16740c4cc8b03dd055e1e482bf046e07942fa85fd0bfe37e40ab834707920edc00685db0a42062411289e5164a420c5ce869a844b14842fa85ff1bf200340ab8347079208dc0c481e50bfa0edc7c280410bb60892121c93501de259a112d235044a217454d8c5c844b1c6c6a2916083131304362823917ae32942328059016a06242818225086210dc52c4189835208e412180b9012e0b04275902f0311090e580824308762d4a05ac0bf016a328a11bc1e50bea17f40ab83470d8a0f241db800d1f0a01042ed85210ee6141c85c89cf04722f5c652846500b2444442e8a9b046e25e20f2c5f50bfe37e40ab8347079201043008dd5057e079485c43c9876e0d1c2fe800d02ae01043008df90bfe17d42ed83c913ca2704592915903ca1a6c220c82d08572a1473641e585160c8465d8fc7016a07941ba43c9808224cc1a383b70d8a17f400681571f0a01042fa85db135a26a484989170c5639f41e2d1d312f50ede0ab8041128a26841d9c5fd13f6166c4d98bd5187e185a1a3c94b057e0d1c4a589a50b361da436b884912990e5e8b58ed686e7166c45586d706e60db43b484ca86931da426080dd1b850d1e2fa81570bfa010400685db12b225744958f8512be25544a4862b1cfa243a198c3b30712348218ec7510d82323c39d873f0cba0cc4005415782ae26940ab82bf13250c263a8879a85df025c58042bf8b360ebc0158df303dd0a8e14b8bd4846f284449b41578d821d3c133815703773c3c19f8aa882af0104559874f0d82392204ac4c118f901060408235046e016435e8df9008202141d4847680830104040c0810d8217fc290917d012a06ec75982a9057e0a8c2908121233a33848768156857f197c32e85c100160cec16042a98d821d3c133833b06722aa20ddc0951dea02540dd894a854703144d2427f82420402133c74f0d8233dc39e865f1b2d06ee0408f5b04ce0a44290917d012a020436085ff0bea06ec13f907d170d09fe2fa85ff01021b0404a8267052206ec290917d005609fc6718ece84ff14848be802b01021b048108ece84cf020436086dc8377116c21a907d2041031662a8ca500b1025629080810d8245f41438c8921d502062ff808104663acc04a828716ba32246544095818a1484040823322fa17fc0068df90bfa17d42ed80950376257c4ac89550c563e148f9886110662f744a4420d889a0f820ddc085098210ac6c440958a4202042ff8eb3018a083404a86b5134a31540dd40958bfe020475982331bf22c1c04a8267157902560408233160e03142ff8eb3041a37e418e827f034e171c1a4809500b20a8c6c4808513490a8e290854f0a960e5c1e481ef134909fe2ff80811d6608cc6fc82c704cf02ec59d89a4841b)) (q (ReplayFast.packedGroup 6 0xb2475982f3204a004c229850b07960f62129c2a106c607ac186813d1b2e07c40fa86550e720f6c31a8253127e13cc4a142538e9e1b0436d8f5b04660b04178825705e63e2c1298b7686c709143a7854303d60c3409e8d970cbe198c072865507b60d8c0d983d3007e12fc1b5c2450c0d0d8e12283498e9e1b0436d854303d61ef414b430985960b5c16081b283d70c243e6830d027a365c33183090e9e1b0436d8bcf1c3a197c07281f103d607d432a873909ba188401390ef0c2a0d2482f87f686932fe41a4822702d6465c1b1804501ba3ffa1b1c01310d60b1422982cb06d6142c25187a10f461cac42687030b850d2616082c905da004c008831d80f61fba09ec30d0e9e1b0409e831d0db62b1c167873f06c61134784413d861a14340fb874f0d821b6c56382cf0a8604f433483490cea0a5a1a4c6c11e1246541a4413d8e9e1b0428684ed027a0cec2268b0c89db1d3c3608543059e2b1c186850d07b61d0433a84ec8e8306cc0728f0907a62b5c83e450d8e9e33da276c74112b90f4e3da82290a190c361e9830d0e9e45ea1e9c74f0d820ce418682939c3a2b5c7ad86db05262b1c2c783db0e821f8a129c4ed07a611ec23982530d720404055474183661d0418a895512b2099c87f4741929209e44ac84c38bd22f6213cc2d110ae1e344ac827906a10c36186874112950c363a786c10db6150c3a0830d1452130c81c800b065e0a5a186c5430e9e1b0436d8741061a2acc14b430d8e821e6c18687f781ca150c7ad85a107b624ac8778bf90f4620348e285368f6b43bc5fc87b50a1b14344a147b58f521ed44ef89e51fce247a3dac7a3101a213429b8b8915fa284c48947a9930e248c01289e08f371b043a783390e822d5a19cc73d0e760ce46cb47418e9e1b040a1c73b0286365a286c92f1cf22d02186d0d101ca0f6c3a786c10f6a34743fb879b0e820c3449e89ed0a1a27a23a0d0390986050c005430d8e9e1fdc3cd8d1d07b61ed418681b321a243bc3a0892f130e3f9c4c547418a220c340d98b45061a06cc3a7893f12861ea4102923517b21d0442b83151d791fde68e83db0f6a0c340d990d11256255c4ac8fe70fc725743e6c63512991ed63a78f5b059e164448a450d943226121edc3db0612254a1edc74f0d82254c1ed833d1b2e1cec4a983db067a0cfc0058d970e9e22ba1edc74f12a633dc2b48d971ec62654762874f12a619d45fc87bd004e26dc28687b506820f6c31a89da8f7b1d3c19b87b309ba136c872450d81ca1bcc154850c8f6b1d3c56b89528cd3016c3a786c11c3a2b5c403884302b2365c39d8aaf18ce1804302866880ef28f445c8c5f00ee406475c42218bbe4952002c00504411ec61c28d208ad31d3c2b48d9719ed1ea63a78d971e7215a2186c74f0f620c346cb45438b4e3d6a279c6710a6624b437a84f31e923d6c15485a71cf2243449682a9004e33143a786c10a8624bc184892a8a8708144958ecd066e1ecc165873d1b2e07c457944f3925a1b0c2c782cf15323d6c3d4853d126a150c27986bd02d611cc27c83d68a87251437085e90ce214cc4968d55127a150c7368f3d10be217425187ad1536208423d82270dfa30b46bc82cb03160b1a3d4c9450d86163c54c892f07320e840b584f3127a2da44869047125513ce4a286e1125e1b0c2f488d110de149c35f80ab0352444442e87a71536243437e904709e60b2c66d478fa42e06cc38c915921ba17a4100878f1baa39a23c7c1b3242e03bc48688570f1a37543c79235183d1e3e077892e8edf149c5eb80ab1d6e318c5a9885a8ebf11045b84759846201ac40c885d16b62d9c5e346cd92ae254451d8d1d12aa2fb44af8b630e562184625469b99361bd401d869b0eca1b3234dc6f50076326c34d85a10dae1b1453b46ab8b42115c35586df1ea22cca393c04508aa10945bb47258eca002238ec76b0436115c7a94715894e3192383c7531812365c39d45798b1a051c2bc470585be06f2380c23d20111bc61448147005a419a369c2871b511b3e10081b28d9b1b344e245e18bce178444746cd8bc2272234dc9990bc22652194c3290656002a34cc76b20060de41bb80dd0432012234bcd970e811a461418ae28d1f1ad4239400f8ebe003a30bc58701fd091e287880f1536200455d82470df918063ad82ce8b8f163c3618b93059d0d6e733832d06b506ce0d9896486bf003403c835f0aa515261458f3484d71d6c41d41b38a9209ac2c1868f125a18044b081b30d8625a47ad849312ee25d4712923510a61f544b183af143e15fe2a38f8a84d709ac4a3828d04d639342a4426b84d6251a03cc52700f109ae3478f25122225ac30089610a9215fc09a826b0f7a385c34c861712e109ae2a4814d01561a3c488892d12d61b0c40a88570b8e05644b88bb712de149c35f826b0d2d171e30089610d1e24b40d9854912ea1a44712897115b225da2bfc68f125a18044b081b30a921b0c2e389750afe1a4491a89710b12093c4b785e10e06375c4294699859e258a300c601128d1a5e45a89628d2325d42bf8a188d1f251c24785488d1b08c436180e30d7e14a402c448f869608c4361848e836715243618965128e06cc1a58231091f137c53741b38a92251c04489110b8e25944b489471baa25d491a85491a3a24b44b089710a1a128c43b88d902b628644b585830a3e) (ReplayFast.packedGroup 6 0x23ac8ec85070115020616083350666002a02ec039005615fc226845304aa0b3c36b90e30d661adc362808107ba0f2c1c6805d24b2055c6d2924080bb005401c84a30bb604f402e812d009209940e48eb914fe12fc30a88a5150606cc4af895d0d2a09e423140818d6e0b3c01c8453027a134422f84cd010221c41dc84fd06b1134601c801507460e8402e812d1d72099222fc2cf09a217b4304845e89a3113422985a90a0e055c00391a909a116a6359861506b242ac20088a48aff00ac1678b3287a7018c02f84ea84ab115c3b285a100563474599403f93ea27bc01f8853102209544a283d3134233c44948bb713ba166c67c89d087a726cc1e98255128a27bc01f88530faa204407289a119e227ec4fa85a9131a0b7c49481eb141e0ae41d78a1f0afe279a2d4cb030ed224a4507910087a726841e98cf112510f4e12a894513de27d401f885310222edc4ee810b1365095601f8855106627bc4fa80931ae2095449483d313ba17741b38e1d13a10d9e4fa8b71131909566b88366807f35c412a89d11c3a00fc1b3cabf134100fe01f89fb131a27d42e189ef13ba177412a920f0466024c1b3882f108e01aa12ac03f13f627bc4fa85a913a100fe2e189b313a217342de84bf0eb616fc3478255007d17b625f875b0d1e36ac42184271be1173664189d08b8726cc4e885c30eb6257c36281748b8727444f789f513f60f4c2d4c945188226342b8cdd512bd10361a5895e87a727444d98a2b1341042e2838bd50ee60a4414a802b0619024e11e813d02161b0c04985c312be0f4c14587690db10f4e11e813d0126257c19f810b0b86188407283d3069625121e9c13d12be1bd41e98d3f03d60f344d943d3827a268219fc093047a04f408586c30b86124c4fd423d867e264c08585c30b5225442d9828d047a30aa19fc33f12a10f3636183cd1ec90cfe04989d11326042c2e183d3067a0cfc0058faf04da22d21e9c10b132618842e1802b0d861d0c1e986bb0d860a042b8840c87a71b0c31085750aee0efc0a680830d7e02ac4d243cda09e0ebc05580f11651070635d852b0a520164399410b8216024c2e6863482170f4c049c09301c2197c4f940e1879a1c642e1906d0d8603846a08a990b510386049871901c235542e1834b12b10386049906d0d86170c36e916d069a024c2e1906d0d861b7438c86f50dae1dcc16f82450c420a5c070851f16f60534055904f1a35024e1e6862520da1b0c2e186dd11ee18c4319862511f2197c4f687190b8641b436189c91532350436e81c11aaa042c13988570f1a1e5c3d5884d0fc203940ad820514321cb46cc829719da350c8cc80930a3e08e414984810c0d07062e1906d0d86189432a86dc8217170c83686c30c4a1b7432a810a832f14a429580588217128c2e1906d0d8618944e486dd1532350438c865f13da23e444b86310c66355416f866910a6215c3ea878d0bda3fb430384a5094e1e7c532805114123d643e2831911ee0b740858001032e07022f6c6730bd617b4676879e8cd3189432f89ed05be41b40728c912232176c3ef8d1a8cbf170c83686c30926353232ac28712ad181e4de86251375170e303899b0caa04f430389990c4a170a32ac607132518d643d89e686c70d8c143893e8c0f181c2c7906d07a70f4c4fa46078b1e41b430385cd13dd181e2c7906d0c46279c2e6c13d1449170e4fa887b13ce163c4d0456b8ad61b722bec68d19c915a614387588a1b1b1411c8edb0a19150e59289e48a1b11843628bd71b0a28740538431093e37ec00587f30b9900a63ad80288373260c4f086c51fe6247c10284930eb61f3c2cd893b13a6043c286887100520b2c0d99211037114364f0906d209a277a279c5831a0913b632285d289bb1ba43128ec087b71af423940e19baa091409e89f509da27cc26e89bd07b6038490b44ed8d8a16f226ec9e913ae039409e8b5510a621343f08a850a2240444fa88fd1136104c73681e30c76282405783e90ef90f6e4c382df048a02341ed87d5139614f42558dc509ba35e4491895920c6411c5828bc889bb023423082450a7a12ac6e28d7912b209448318bd7021e14844eb43db811a261c12286f51ff60c544ac8239139637141eccd7914a50d8e1b183d3827a272a1b1c1b313ea45b4077434999b22e14572430d875e166c1f083dd08660fba154c59315810a4e553808c82df08c40b742678a4a15f2129c3a90aad07de6cb9143001507c60748a19123d07ae4fd898d13ba27d450c892883cb0724162413d827a0794360874f0db63d6c2cd8d1483cb04f47ad859b0e9e29cc360865103d60aa4133867503ca148483e90d51b2e2aba0f5c1eb027a3d6c2cd8979027a3d6c2ce859b122a04f47ad859b0e9e1b0432881f1133607dc4cf8635131d07de15c917b126107c609e8f5b0b3626620f5c74f027a3d6c2cd8a73132d04f609e830d0e9e07ac32686630cc215a46cb800b00c22d820f5c30d0e9e3d6c0f58cf703ee07c43298689196a002a0f8c74f0d821b6c7ad813d061a16b414a8aaf00c222ba0f5c13d061a365c32a874f0d821b6c7ad85ad051a252a09ec30d07b61d3c09e8d970cbe195433180e503d6150c0f881b304a60f4c01f84bf0c0d094e0f8874f0d820a4a0f8c74f0d821b6c0f5830d027a365c0f886630e72136c26e802704a60d2475482330582))))) (q (q (q (ReplayFast.packedGroup 6 0x18bc0e4888f0c8a234400289050a4e074c09a815f0f6e1fc420688d9058e28fc04783e30ba631b40fd809f0d8e23a47c2848283f731b404f8be682bf043c033815e83a718bc31a405d91a2149c0ad804d009600cc017803111120174447812f02660b6c07a80f103a607ec27688fc83f70014482862f0a4e019c03485e912021b0c2bb82d50c42196c33c800b106220bc6ec840d11ba311c46c405d82b622240818005120a2344317852700ce017446e82df06ae24043f587e90d861ee43ea840d02be092446c813511aa089c2bb82d50af6020460d8aca8393149c0e4405d82b62224293805d11fa07262fa84ec80bb23440ad888900ba0014482862f0a4e019c03489010d8634842798d1f01ea176c2bb82d50c42195c32d8035001619ec4178a9b081a316446c82cb188d01762a784411202149c0ad81c9004e28cc2eb81fb08c201748b141fb889a23520e4c5270ba6175c32c8dae800b18bc13588f1140a001446e875d1201001613588f10c5e056c1a68901140a17f41a285270d8605640028745082a08944448a3303f6005c0e444158d86149c2fe8551068a016c467841484d7240432a826b11d9197e317852700ce1fac3f687b91066058c53a8db68cab18bc48086c30cbe237432a88fd0a66149c0ad806700d2234405487b70f761ee456687ed106222cc7eb867f1b6e236416585db0c422e0c38b85750ba22924660465f94fa235232ac1591201193e09a86358b86093a317c9010c5b163c470460785962d7446a45cd94de23522e3c75b10e1170e36588d48b7f08c446a45ad8f623e3a2d4c03513f115fe1188eca8ae3036c27d864b21b515162a284a7094a1e622a2c6ff0df60b8c2f787988a2b1ad456244fd80923e2c56140958aa2154c1d8811b024a025402444d1901a213429b86fd02060b2c84b4497873211ea247c7570d8e195c197448b8ea636c2231c89f055d0cbe39e873b065e365a0a1c6c90285117e09e89a482d310ec2ea403582d200d20b8c19902e1113629081ca8897411c4c944418a4e13b2206cacd0ffd0ee62c68ec6875b1d8c67e43a3874223bc23b401d828e0ca400e43979852112c611849e870f08c485943738aa2496430d436b8a4200348ba43658a2a08b43d1435f90ea1c3a193cc29018e030c5f183ff00f909e625580a509b22d0a11bc0150a5e09e20e8c1d1018601220fdc461004e1afc07a80751a5611dc3b980650dad072e04191b6823f047c2c7836a823f01fc59740999b9e190418d8edc80ff005c0e580170b362c6202ec01700fe0174003808d03f606ca02ec01700ba01fe290859b0522309c04c81570aa6154409483ad07460e1c801807f0091017608f80170d86148402e859b03f606cc1ac8da31bf234841d180cb01361b5c52b836506e507ee19382ce823f166c0ab8358802f0e5c02e8035002e03944d88933135a25ec16f89ab0bbe0ee45b74017929a1b141cb805d0b36148411b8007011a005c1af830b22ea22dc7408c291112047c77883ad0ba6012424b848b0cb603242e380d903f508de1cb909300ba3e14290894d0d8a0e5c2cd8bd7047211ac1ac8d210bb608dc6fc83a3013610c40fd833505860b2c4d6897b1362245c10283cb96421bf21dcc85d15361bf44d843598a42154c1ac8550872f166c1b5c34b12990d9e22983ad07c10d6644483ad074609e2112c521068a17f44448551107a175a02ec9a50b361d6c591805c841b14841a285fd1de215446d783ad0746018c44e827883e714842cd810b0bfa2bc20f5c23914420f846bc844f14a610c419a800a806b00d44e841c98b06201203fc07f17c900d601a89a0820325144ee8583044a295a04ec6c517ae08e465280ab035209e469681c8800b1d6c59a800480ef0a1c1188b6d00ed00fe1a5848f0b5900d6494890906d6279c1ac89dd072e1d6c3b4876513f626340f589f5007e251404e8233006a3e1400384611b8a31ac29e8b9107560e840248ead00b206840f9852f023a040201ac3970eca27d41ac89dd0eb627ec2f48769131a24a4453820d1462203c42a882f1a7200d2106c36b13ce0d641cb87650eb61da40f58945121224a44ee89fb131a27d404e82330bd2143c55d853502060e641b386fd0596097c36886d51d5208341ee88db220d0d9e49489f5131a08144fd85e913ce242442a883306ce19fc69c862f0771027610285e90a1e06cc04e82d117b234c4901885310aa18b440888330a6a19fc1dcc40f0ff50e5e1cb876d12890ede0688010876708cc06281a91472328a1cbc36b13ce0d641cb85a10ae207ac01f8029011619ba0f5c929131a27d44ee89fb03d617a416f8544872f01742a4895e86b32c9c1b58765007e14841db835886d70dac68e803f0a4e163c361849313f60e5c4af854903d6329c7c2823905250e5e2c7839686d7163c1b58397881a25121b5cd1d007e149c1d983598c9e26ca193c769040109e62e985d7087a10020e4cc8d010106e612a805d0b36163c0d9813d19ea0c9c0e4827903710c9e4eb87a9127d09e64bd862b04f20c6439080ef10ca24343c68d1284f30b2c438827906320b34584890c84f30dac49741c9a4161f4202ec25500ba1b5c36281c91406210c1cb41c9827a095436b86c5059e253428391d8825b110433e408b864e001a02ec57f08a61b7c12a813d00ba0b3c36b90e30d8a) (q (ReplayFast.packedGroup 6 0x257402d892b054205644ac88731b3e1b0401a800704b6253c11386eb19b2217441082bb12ae343c1f4822b0f021f0c1848a0b12a104ee4ab895919b22184315895324360d2408381db02750c264ac862b0bb619940da8c5085771b140d5895d04d700a44a8425b82b21b0c35a86b30042211450d848c800f1b140d5895d02b225646cf86c1006a1b0c1f18227000e00841fb84870091089e4a786eb08fe33620d5c6c512a21b146c88227061209ac362825b12b21d946c886c10d6e1ad43668c6d0bf613046498475018602f47b4850b1bce11443428e15179213ac15d801507a631bc0d543098d8a096c4ac87650d860c245d284570d561b34350864907210c26362825b14762562135c6c504b6256451d86c504b625646c886b518d61b3463687650d8628dc355894a84b7364437a86c51b3e1b0401a867123ae089e424894a844b110c2754209841211ca0ddc6c90c8e3c3c0dd869684131c9c1da41fb8bb210ec69141f78dda47ca0f9c6e115f1077669d850881070ea4041408b8eb6022a0c2c1a90342028404b83f5009105be02f80610102336a0b2c9bd02b226fa0b1c2390971057e01a8f4901af2afc66f40059202001446688e1208e2352054c6b9077501a6645904e80cf1d4c3838c090ca607da026cc8b1ac1012e04d804880670a142cf85ce8063020c1d083da800b0014480402f84723eda006c23105fe42ca002c8ed027a242400689050eb6001404588e9009600c4026802f006623d40ac88fd0c56019c034812c801b012c018804d005e00cc00288f502b61bd400688fd0152234447088ed027a242408f80e9145623c2054c8e1001a23f405488f10b36035c081815f106e1e3446a86c511560a2c46e82df1fad057e47e806700d219fc33e85db1a96024a06bc00d11fa02a4478859b048a012c018804d005e00cc00288f502b6019c03481650f7220c433f867d0bb6024c3158909004e0d62054c04b006201340178033000a23d40338069021e17a455d8d750cfd003600688dd22822352006c00d11a202a47238315155a2352054c00d0fd61ee4468806702c604d42e6400d82b6091416f8fd70fd61ee4054800d11f20b7c7eb87eb0f72345c0818164801b0b7c7eb87e915361fac3ea834d00960134017803302b61b8c0c285e1168e2384251859504aa287c4d24005809a012c019802f006200143cf80d7044e0774468815f11ba2404072800d02b2241416f81851fae05bc3f5810318e900364808005012623f40af88dd03ba234406b86bd0d7600c40268033009600bc3cf815b209a003447888370b061e347eb82cd11b2333c8d185ad02d5057e48081dd11a200c40268033009600bc002879f17a223f40af81f30ed223b20f9c58314f623520eec5bf01ad074e1d0847281af240400280310066012c026802f03a6223c06b810300620134019804b005e1e7c033806902ca1edc3dc880f10621f64482815911fa024c2ee867883a7238447281d311fa161406b851f000a019c03483af0fbe49642ed8fa11202024c16788b5079a358423d8461015619ec12d88e901e620c441688d10faa2a1450f8e6d12121d1439783091209074e4808d1d11d907262c282cf079a1a0c3ef40d781ae24020afc04d009600cc0178031111e36d456f8bb681af00c40268033009600bc002879f039224140ac88fd01ae176c2ee815f11e1035e00281c9120a056404988fd0d86035c46881d3092623b20e9c031009a00cc025802f000a1e7c03380690b0619e40e9888e8393035c46881c911d9074e6ba8bb6839300c40268033009600bc002879f02de03940c288dd0d86019c0348d1d11fa024c33d883110222edc47885831531061616f8e731fad05be026804b006600bc2ed85e102bf147c67440d792021b0c06b82910c5a1b7206bc00514ba23f400688370f1a23743038fd6801b19c40498db6800b18bc006800512021b0c06b400592020014476405d879a195c0f94005801a347447e86c311ba001448285270cbe3f5c72382cb05a20c5446c8c4911aa3b24062816f18662af2006c005120a019c026804b006600bc034803102be23f4006888f0bd219fc468800d10621ee46da400d80ba0014482862f0a4e019c2e18185059624040e985530392071c2ed800d1bf215dc6a488e905da1b941e588dc830b061448081d382be23f402e8005120a2344317852700ce01a40e985530c42195c2ed800d1f0a19ec4178a9b1422237454c88ec83a7017431785270aa600345f385d8830b057c47e88d1000a2414317852700ce07242bb818511ba0b7c32f835683930174317852718f10616293862f041201740ad80f902a206140d08aef039219642e08dcd0ab2028404b83a68393149c2ba81c91bf2026c04b83c3001507262ac85d1070a10640538f72830b03e40c281aa82bf01740af8d3311e1057e0e488d10b860014482862f0a4e056c1278209026a03e40a8815f03ba237416f81d283bb0014482862f049e04d40af87b7081a23648e9890083a71eec3f68fd6839319144688005120a18bc293804d009600cc01780310392223c0ee81d303f6193c0af41fb8596019c3db87bb081a1fb446c8c2f14720c54176834f11b90776018803300960134017862f0392223c00289050d6e07741278a3f071a04d40b5815f11b210343db41d3806200cc025804d005e) (ReplayFast.packedGroup 6 0x26dc4dd8093020d015659880e300a9087e10f847f12fa1da44da448d850e253a1eed2590aa20f841ee8b3d0c350f762a883e107ba17fc6c9447f88fe0de401a447f88fe1c647c2821f136a1d944de848d137218ac250871a89531d9421d80168943087c1a6871908fe121c48c89b50eca26f4246894f137218ac10289c110c220cc5b8921d0bb626ec29084a1048a090c04e807f132112860038935050e22ac4c8448d934612343ef8990891b176c4a789b514ae160c2438919043e1d944de802b08fe2704143893505be324442988570faa1e346cc81b3091a02a41d78a1f09f20f82246c51f17ad072e28f8595039202a40e5448991121bda0abc52102ae0272243c991208e253a23fc21f0eb626d210fc94f17360de410f80070b2a1b5a214c33718e6110c7b190e901a63c4a1bcc13d1369087e4c8850700fd081e190894e83d3018c02f84e481831d2c3898711043e33ac3a580c1182e2024278820681831d2c0f4842906f22764551861301820dec4ad86c9051214e21bcc533184a1864404904b12b5087e3a587130e2234bc30280c119d60de41bd895b1e1e0a2410f4463921e231c4a44129850e04a4759825e889b1d9456b4441847609f221dc59b083110e60ef86be88673fd420cc3af07ba0f8421988db1be63dd220ac007046606a426944038ebe24ba1fac0070b790fce1d78d610b3637cc645802a87b702ac23c43d58c56237c73643d38c561d7a1e7c047157108d611a852b0d7d0f3608c9180872f016423a43718a4e0dc21cac57d16da02aa1b8c6590bb1015602a904700590cf63ae8296864f02a482a4325800e341a14ec2ff1c5109e68d8900a84d3001c272800b224e33da126c47b08ee306482980aa81531b2c055814d015106460038650820302244ae40b7a3523bb202ed04f08c227041e686210d7a147c57889f3128614cc0038df90cae040402e80c3016e39b454c82c710ca262c8cf8f2f12e9063e51190b482f30cf444241518d723f640554127824e167c6b241318b2e3592089c14d04f903560c78191055d028e0498112809f02c412d403984d200e400a80a5009e12d40108b4318ae256a027c2690072005402780a500be1184013824d0146035462b819d0d7604c442e8a9b02a20e5c2394151a102128c0bc4131804e00d40038957242632fc3d2813102a2162454a40a3814a09a4126804f007200542308b43094210e4251839517ae2574013908101fe21345428027006a001c9098cbf014616245ac424d849a09a601c8461217a0ffc2968d7f1f5606848d081d51c41093601c8015014a017c4ad8239066a06720bcc95d01ff1a6c37d4039849a02940bc8c7103422d0c013816b1bbe0c940b7803901fe1acc2e98621066a09a425a82cb062a128c013895d11ce27e207fc0a502f22d0c25a827902d631c46ef8325004e09a43b8824d034205bc0e68039066a1184250804f0d7e149c2e480ff0d464762134c0a502f22d0c25a8c71004e05ac6ef8325049a06840b782cb066a0c542518035237625720bcc24d02d6118406a869f02f235fa126c46102d601843b080d50d3e0294134411397fe27aa07bc9f716aa2762027c0a500c2118408980f7009e05ac0658ddf05921acc7d58d7f02f2100c1b8841d01e645d20bcc0a50586377c1fb8b01064e0122027c179009e28cc12681a11f5505e61d48523002a044c07b80a500be06741198179053a31c20bcd2590c2e05e214ec01500be11847d581ad1afe11e471083f31f82030c7e383128227029402f8461000e3bcc0898fab18e235fc06a81e508f2032c1f983ff009206b40618e2081973bcc065837083cb11841d480cb20c5044e00380a508c2044c1d4816b019643f46ef411388c2001c77980a50226377c35d823324b216740bcc1790aae07540f24113804e00d40038279014a0184230831501aa0cd41928b43079e128c25a85830b36165434590c50ec2257487a8523109a23cc49b8e2512f103de23080f708ee029406a8c7108c2044c87e83a9009e05ac1ea807c81ef029419a832501aa2d0c638829d08c211c41e780ff08c202946388b4308e20f3c25b8eed11de03dc065856321890f3e03092590912148c3b0429d896604540948eb5053a11c413386170aa90e3613e827b026a0e321e5c1a921090f0e2f385e502750eee085807e871b0c541c643a793ae05644ed439b841a04ea1c8c91f01d224721c6cedd11ad00160028544870b001423142af800a0aba1acc0050bed0c7e002831e86af00141cd434f800a190a1a2c005145d0c26002905885bb001416e40af800a02ba17cc0050f4d0aee0028a7884d70014681425b800a12a2113c00514110836002877a80a3001402841f7800a1e0a0edc0050f2906ae0028792827700143c840078d8a1b0c0d5895d000e022c4a840078d8a252c36289510d8200d400381ab12ba367c09d86090b362d5c1068d0f12ad04ee36281ab12ba056436080350d86001c0d981f710ba367c4a9850f02762314495413b8d8a06ac4ae89510bda2532003c6c5035625740038045008625440ac8a0b00520be430c40078d8a06ac4ae826b0d8a06ac4ae80070946213c4a4805b12560a846cf86c1006a05644ac862b10e603940108957129e1c6c28b885f0f5a206c115894b03b604ec77b877e83b71acc274859b008e0f3a003c6c50356))) (q (ReplayFast.packedGroup 6 0x6f2157c29303de064409e80350dc2091437a89e1123e0ae40d981e502ae0aba15cc40d16bd0abe070905113bd0a4e0f78191027a00d407781b303ca0a4c4aa41e5800e12ac29e846103ca3b4c77980a6852704f401a81ef03220b7c14984a324010a4e01a80ef03661b8412280070dea3b4c0b58959121e18ac15c8e7d12ae176c29084d3035208dc2e98c8d150507be0f7829280ff01fc4c74293827a1bd45978ea50dea04f45978255131d07be4c7813d000e19440f7807e8407080c58a427388562132138c0070eca293a134cbaf04e5072e0d980ef0069072662481a9037f0edc16341b98e9a2a7a0dac74d037d05d60478aee820f36544bf40d59cda00d2045ca851695000608080010eb6001c0ba898e80531bb42db85b907ce0fa406a40018202001c24985a7000216f448b40018202056400080070b7a26b2000c1590052024c0e490910f9e001c24985a70b36180409e80350002277c4c289d5127a42bc6dc85db141500a60e490910f9e001c24985a70eb61804045813d006a00a41fa81b880031d6c0038ae121221f3c24985a70b3604f4300808b09ca000401a81590b6a18945fc8107039608ac11481b31416176c0da8271102e274a0dac625176e2034407881f105e137452883e707d20f943be87810ffa1f0c22481b50cf1041e31285b5161224e44978319020d072e09e8035000e424424985a70b36180404584e502b2349c4c081cb01de06ca0e5c13d006a001c249859b0c0216d45fc86250116139450585db0c1e2dc20e4c0070926169c2cd813d0c02022c27281590392200c180809312aa072c18a870d03662d5c4ac8957243624ac4a9890f171233cc5fb41cb82b225640e4830112ae001c24985a70392243c00384930b36254c0ac8601011604f4272800710060c04049803512562edc589880c839304f43ad80070db6124c2d3859b006a056414b805b0f9606cc049895912ae254c2ee84628273078c1134101820226c209bc13f0795040602e8007139e1d94563899e80cb31b40d080a70baa10c41fe800a80bb273c6df805d020201944ae839503910406080806593e601744ed826913f6228c4f285430a1e019400081cb124e33641a4885f027204dc40d8f211dee0aba0e5c1cb133d01964e7826913f6017466f8543000e14f40e582930c2a01942b58a9912ba0a1c414429384d227ec02e8cdf039614f41d084ab1b8a118400384e722b214344ae41cba08e25720e4c05d04d227ec003878f05e608e43b78527249a47f4269829303522dca085c3a9039501764cf895d061e147c2cd826906f20a347fa8287124e26c40e483af0216151c59483671f1622241b9805d08f50de645a830f84d20c2c4ae859b04d2001c4e788ab051a3fd425486d68617166c18580070ece09d41dd430b800e2a62131d047005610620e3c0270a4e195c2bb857507820efc69181ed0e6d06fe09e8429037d01b65c8806d1dca071a036cb910d72242c131806d0e5e17642e9841d0c3d098e0788152838f1ae4118802716ba098c06190a122760c3c415865d038e0e4c2eb42fd866e3382179c093105109a609e89ce848727dc4f589f113c6145c3118a2c840f017c19d819c83fb1aec0fe41bf800e06fa0fec523014e3cea0dfc73f0e760cec329826883270eb47f089cc82ef0a2438040cf8e1212fc06181d5009222c42118501019e109c23980ab204a23fc77640ad898e306425a8fc1015a292a0b2c6b908e9038e1e0844f07bd01ae1bc8001800206cc01a84871232087c4db806b02ca2704071897d05fa064c49a810f045205da0c9c9b500d626f4226894e80d719c44da8007032638740354193800200d4243824280d701ac00081b3136a139401a84871232087c4db897d05fa015c4dd85c713820b44017406b80d6038e4da8dd5129d01ae4a782cb00d6000401a82fd12fa06cc4da84871232087c4db86f502ca05643ad820506a21fac3f687d5106622cc49a87cb13760cfc913406b80020b2c185897d006a270400082fd136a13942438919043e26dc226802f137900064a789b50002121c8ea825513210006000893501c627044da84e5090e246410f89b7000e26f450c897d23a6253a000c48d000100be2f482051ce9000610f8487136a0004017897d046626dc07189c109ca00d448c800700d61b6c3b289bd0bd203a410289b90a4e10540c982611a6e05bc742419385960bcc6e38c3480d7087c24380010466001c0358f7f117101ae10f8487000201ac179800704ba3ae462f84850a4e3bac4a7406b84660fb2017c0071c3900064da8007000224d40178e1d12f900be00089350466087c4db89bb01c6297c4e089b5006a121c48c84a1137234744de809316e220bc246806a8003038c10f8a5f1376270401a8487123226dc6b58a3110aa0004648897c8003087c4db80e31382121c48c89b5000226f46b5880d14ce00d40038d1d13722d6c4a78135051600ba000c21f136e038c4e082a1136a139401a84871232221c3128bb7037e2034518880f103e21544178a5109ba2ebc630921d1ba6102c17381fd085a04ec3df87f5032600041f540e3854226d401a848702ca016c01480e312fa081c38644e5806a03947c2802919cd128610f89b70ad2253a23fc631044d01c611c805b000e149c3b784d30c0a05340d4807081c719c42438919043e) (q (ReplayFast.packedGroup 6 0x35604980d484ef217c408836084eb06cc4b9427387d20f941a242719832074a134c23104fa1e1475d425d8a5e240a129c52304a5090e1a38242815b1324056424d94361c247e4423b81720042089c6cb0476044a103c0d3040d090e0a98b4c83ef3acc1d88557024209741ed41d38156074c0fb41698b3e05a20c2c0ab03a607c2025c1a70342061400583f107f6012a107c323041d08de2f781aa810f1b1c3ab80871d220cbc330800a83e708c452184bd03221dac2f9850103e60d74112813f04ed08960558aa503e107ce1188a4304360ddc12f832902321ca4055872283a3365c3bb41898b3e06220e3c7790ab9008e11c802282cf1d2436484f70672293439f86631b2d0336013806b80d626fa05ec23f211101762c2851f00ba3dd205bcd7903a20b1a02ec6b519160ebc2a38585165208943358f650a3e2bc405e805d191600ac1d785470b0a147c126847b1f160f7202ec6bd0b0a147c5788c8b0d6a0ebc2a38b29044a19ac7b280cd016e08dc237834311121184055802b1dda35e41f080c3058e111c1f7805d07ea38a414f405d8c42176c8d4865702ce152401a805d00d606cc1b18ee903f624bc73682051b4221820b3c29f06520a02066c3af017b1a143ba40b78d6a322c1d785851652089444486bd0a3e2bc405b861103e600ac6bc8e0f019a0b2421b915c816f322c2c283af0a3e02dc01583dc816f16141128c8b016e04f418582a2816f0ebc2a38c8b0d6a161459482250cd63d94717834308c202ac35e851f15e2176c06681c71f0a02dc2ff8df9190e074405e82ef05362d5c8ac837502cd02de2c282250156147c05b8af0838f161428f8af1038e02da066c46f19160ebc2a38585165208943358f650686147c578817117721dd406680d111122cf4342845b03a21414163860d22b908de7c983af0a8e16145948147029a19ac0558b7c844b0ebc05581211651087e2eb85d30d1610f46e642098566090a0fdc0ef121907de055847308ea0eac659804883e302ac1cb41418282257c09e8950828307dc003895103e225540a086f523ae1d94563894a828325340f88141005610ec4a541f7800225420f9c8b5067a0b3a0f8c1f1129618dc4a841f1951225444a58001129a04f44af81f3129225640a0890f000e21cc45a82971456254c17c88c282832544034c00103e2253468e895901f624ac2c88007153225240f9806912a6284c4268a85027a257c38d80931d46252c3108575077e3dbc0a080ab090a330a034c1f1129a01a44a541f1800e2544000813d01c21bd48ec8275042a002449541ef8dd62d1c57582df04a107361188dc88363278c1a689c70033006400041258b2e0ebc22b804d07c20494015404d8b2e0ebc22b8f8b009a1dd20c8c28308aa1144194869881bf0f6423a80df08ed05a60928d6481bf109426780bb1481019611c803908c2001c6c1864b0a1a329465b80651f5502564bf80098dea04f401a81ef00320254004869512f202d6582813d000e22ac2838ff50951002604a80190eca002412a8978812b00644a44073835231246468236803301cc4aa809500e6274c09e80350dc2006482381f104aa278200cc073012a006409e803503de064403580b5036648440b440b5812a01cc4e982df027a00d40038239016a038414689e10bd232b415540b583de025400c819100e6274c09e80350dc2091437a891f03e206bc4f085db039a1ae404e4073803202540f7813d006a091400386f503ee01cc3b282550dae037c0c881b1036608e465281cd0d7202ac04e81a918da1a0434981fb098202d428141cd800e08e465281910eca2f5c10484bd09823e2c76c8c6d034211dc6bc82c9058e0cd40e6864b0d4d06c6035831902d310340b2c85d1695037e039824504e101ce09e80950dea476400c813d006a07dc07781b3012a07bc12280070dea01cc35c8461015602740d4924d23fa2dca039c1ef003204f401a81f701de06cc37a809500e605a466f4073827a07bc04a803503ee03bc0d98019000e08e46528d8317ae01cc37a80df19bd01ce039803481bf08e412286f50862059423a8cb314a60cd400580df0c3905a65eb80071b0608e4652813d006a0b7c12286f500e610c40b2847508e614346598a5307560c5419a80490556002c11281a10bb605a20b2c4a31f1612ac7128ddf03622132039c6e1011e029c039806b02ca128c5678e2483ef04f404a86f501c207dc82391d883ef038409e8035012a1bd466f4191895614f46e284610a1a35ea070c0071119006604a813d006a001c37a869b192221345428019111a04f424880348033006409e8035012a1a6c6488853102209140708255068203a478540e1932a2e2448a4019827a00d404a869b1922214c4e980191bb2247a00cc095048a00643b2800904e1006600c806b027a00d434d8c91109a2a140708e6c812b07bc0fb81910b3a01042908094832307dc582819112b204f401a81f702b6001c58287af11ee31044268a85242507de0f7819105be04f401a86e1048a1bd414982af01de06cc0f2821f02ae038415c8273112e248410282031c2617ac736885d10c2219454d87f110661e34134867d1ca6129c18d81f70f3e1eac2168cca84e709cc62042b983de0a4c09e8035032203bc0d986f5048a07940ab82b907e6266a15cc13d006a064407082df0946) (ReplayFast.packedGroup 6 0x20cc6248ca304da023c24183e30bb2188403f838d05a60e9a03fc983036224ea03bc10102b200d4375833f16ca48b4846885910c20d2441991828083008c00080170472001c08080fd0d7e138c07c80f1029a02b400a81591f7e01041f98fc5099a0f1c38486110102117420284448047001c8e980228083005c11c80070082148426981a9043d008e03b80230dea01fc64e807f004601dc04d869b0dea00d403586eb000e027442e8a9b132602341438d6e813b00d403586eb0e3e0c5434d80350dd62ab4046884d150a057438d409b80fe01dc01186f5002e08e40038ca501aa026c04e852f01d2323408583ab17c2107c27183c702520b040d38007222904a619a83330251042e074801701aa1bd404d809d0d72001c11c8ca500ee008c085847301be108420d83350666138c1e381298c96111400540e9802e035437a809b013a1ae401180e9192a005a085c017000e35bc2d08ff503d61b5a074c01701aa1bd404d809d0d72001c11c8ca500fe008c1da91b51ade411c7fa80df066a0ccc325800b089e0f7c3528f730e6a087204dc0d5004600d403586eb0bb631b4046884d150a005c0038239194a00d4888871f09a6026c18a85c50591035600b828701d203542fc8eb3104d03a600b80070472329403b86b90a5e139c57a81e704722ab4158807c81ab005c11c800709a61afc20a8d2d16a62ab203fc0770dea005c11c800700fe0104290809d09a603a40908d1680ff1bd4011803500ee01ac03f87731736272c4bf89c9138e246c2ef83d280ff008c03b80171326165413140778046005c11c800700ee01742c1851f015212e458391d500fe1b4c6b6810b1a3d01fe01a806b047a272c4e4891b12fe177c3af4077800e474c00b8239000e01fc2c48077049e149c26b407780d600d43758023039201dc046884d0fc22a1442987d5102201541508e6d126e222c4e2891b12fe2724087863b0a2218f40f7853b1bfe04e405784a507060b72046c6fd126e0b7c4bf407f802e01dc0118055006a01ac11c800713960354293808d09a6260403f892e81ab09dc06a407780461bd400b80070da61a443b987890729008e37a803500d6005c11c80071baa01dc01180891a3a04a44c081c9123a275c0aa828703821d7c31080a30ede1054269924d147206fa0aac9d701122604046c1c9011904a600b8dd50dea34740448035000e01742c1851f14ae0d2c0548241012635b40a7814d04da347c1d4815508ea128c09489870e0a24fa0aacd7902ae32cc0aa855282af31a445482c482ab22240be82c4825305540948c5b130904a609487051ecd055662d892082531bac73e84028047005c6ea86f5006a01ac003800900462c1432881291aae24fc48681571ece100a094c017160a001c3288dd5016a01ac01a86eb04720a1c43f854101d2024c0948f8b08d2048412f81f70bb629bc48a813510b21d7c91641298472011c09440e9802e08e40038041082a134c10f827e8047375400480770dea00d403589391302274c22689d701d224741e98017000e176c34d8af50d7202ac20a825d1a5a008c33640e992721134003815e80ef14cc00b806b006a1bac03b80e902aa06e468e8923072a24fc0d781c9802e176c3b7869a83731bd403b80e902aa14cc6ea801903723d2412a893083731bd40748155006a08e4143844d13c206e44f491cb092106e61438533006a005c11c800715ea1ae4055841508822ab409a821f01e20c547c4924d1b8e097a0aad04701c2266a074c03500ee14cc00b8dd50dea01ac3758239000e19c42f480e9011200647a485651f1605545fc8c0d150a13420aac239194a07c408c813681d317a401a80e90ce201dc29980171baa1bd403586eb000e05541c8801911261d7c7a480a315ea02ac17c911082ab17a429980171baa0e54046c6710dea01ac00b8239011a028c3b78dc9249a02ac8fe81c8811b39b442e8861153620cc6488b4e80ef375401a808d0eca261c25d8017011214cc6ea803500ee1ae4055807f072a24ba03fc14d122614cc00b824500fe26143b792090179023629980171baa1bd401a80070db62b5c146892f122600240878d1d130e17a445682cb00ee02ac03f89850ede3124651924d076d01fe6dd8d6a80ef17a411c91a31b92261415e8db2802f0a6c0dc801700fe01dc499407f802e001c15182f280ef04041a680091349005e22f829b020206e41a68007011a01fc15c82a3122e01ac37282391b92149c00b8a5d0c8a05542c489331e7e15d4095821d1a2e105c4d38f730ba2176c0d74017869a040448b86e5135a01dc14389330616286400b89a680ef040437289ad00ee001c36e40778b1e160c03b830b922e24cc50c89a70b060cc20dcc007078906d619b81b480ff117c03f41b5837206d203fc2a30536269408080351356245c003807f12661a44185897b159226b203fc2a3006a26944d58917061e26b45b7885f10222edc03f89a6861f001c3b28ac7131d0c2e0038d1d05e70a1c13442ef8e8a1eca011c33300450ae62358d8485470a6c15142938e8a0d7c14942a385461c944d242af9e0a04e2151cb05054604f40448b2e85472c1461e828d05461dcc4658b2e8547001c892429b8dea00044d24297939625fc4e289371392413448d41bf837e0b02149c159000e1d1452641638002264a038c16300e1)))) (q (q (ReplayFast.packedGroup 6 0xe40b4899c80cf000401f8239066e0b2416586c904f60a04003800900ca019c2338fa306da27ac4f889251312404c4f1406784720cdc364827b10b6147c02a855280cb0cdc11c86c9004e0184031802502a6198428f81990079015612b848880831b240a9864d0eaa160401e843f18ae3eb201fc0010d92019c4e64039800226ba01ac00110fa27aa012c2c104760b22004c001001201ac37289f68047000439e81d10e85005e3648baa8013001c37080270b51001e4fb80018002001c4c98dd50281001e0008017000e18dc16788b50ea20a5414886ce800f001c000876700120a2c0a040098002001c4558bd30db62a343b48c9c800300e402080010046005c0d98201000225fc011891b006a272c012802b00120c344d24025804e01ac00b81b30de624dc1668fc3040a271408782ad14322b544e48101062a1d147338025138d00d601f885f006a3fac00440358002005c01a81b2807f00040ac8101002e06cc4bf82d100721f544a882871f86092c49b4035820e00d201cc001000e00e401f89cb02b235bc4c9403f800200e401a8017036625fc18c86ed0e3e008c01f800112fe246c00b81b3007200d410289c50632217c43287b90faa1e34459895106a224dc1658b5d02062b4c0b0403f807200d40008017036625fc18c86ed0046246c01f89cb0e3e0814432878d06a900fe00385950db900e60008039116a264a01cc001007e00e45ea8992807300044e380170366009c03586f312fe008c48d8007138a009449b805502020504537883f02921b6c3a6806d007101563a28ad7028100fe00089a48073272c00b81b31392024c1e440238002112c0008950803336643158d188013264c000c0090046006449980fb00021bd409e800701c208545974019804600244bd8019011201a2011c0010012005c0d9897b004624cc09e8035005f10343f4831905a20d4a011c001001204f437a802314ba047c4c7402380120504143800704d100260118009089a0502004c0010046347400480070eca2b1c498402380021bd409e8035000e008c017821501f6035a017c023005e00e402a8140805f008c58281408047000409e8035002e06cc003802f007e03bc011921703f6351c49e852100ca11846e284ab06d63b4c35f80f500e90196102813d006a005c0d9800105a20c640324023807e00bc0118915133604f401a8017036600041688319000e08140a0887f15b601960358ebf169500fe0118978805f008c4bc802f002e06cc000813d006a00fc03582d106322d2c79888650bd21e34082403f802e008c2308dc5095635ec29e402f804604f401a8017028200fc90b40238046005c0d980010dce1bd409e8035005e22d434a83190e3e000437a813d006a008c01788b50d2a005c0d982d1063205ec432402f805e01061438140805f008c000813d006a005c0d99235242e072c373890d125e24e418c802e8073000437a813d00123d22011c0011456017400480b51255005e00b8140804303cc3564017800e08e400b8023004e11840108ca50a1a01e458384b50956019464e40218046005c11c802100820a1c145803907b201c46ef8fab200d01c601180210472005c00384610d7e0104145828700720f6414080fd014e0e2c23b403980820a1c0118021020201c4072801708c2009c01a8039062a0ccc00580731af201fc23a4073804204040728027011a00d2038c04105160a1c01180210202039411c8017000e118435f8027006a00e40f285250a3e148c0538071062a0ccc87a800b126e21346fd8e1f012901c62918525014e06740f481fc8083005c0118239000e118435f804100e2147c0ef40718046008408080e50472005c00384610d7e009c01a803900e214ac29480a700e60c54199800b011b37ec03fc4a31ae603fa039c239202a0672038c041004608e400b800708c210e2020c023000e411c14686dd0b3a168c2c8816c804708e40038023066e4484020405b808602e42cc404180460cdc00b82390082016c038874514520bbc60c81a30886081c17b84e1001501c600b805b01560104011833723aa04f400383cf00e22ab403f4071866e08e4579828103da054c6e481ac80b7010401181b5066e475409e80170472001c05683cf00e2016c039807f0fa6119c05d801080ff031c18940739dca008a038cc490a5e06a4530404180460cdc8ea804100e201fc6248b0101722ab48fe807280ff005c0118007047201c409e80ab14aa090a038c0710046005c11c80ab00820cdc8ea813d155a037a038c023036a0cdc11c800700b60a040758c531e2602e4233801080b70e7c0114041866e04f400b874514520bbc14981a31b3a216c62b402380fe008c080805b002e010402a815900e20cfc8ea8001052d010601181010002010403f8993002e001c11c84d30156475402d8159208e04bc1388043011a0e8c298408d85ee18140d081d704f2088a03fc017000e08e402084d30a3e01fc5ea859b086501fe01181628083008c08080170472005405680410a4a01fc1f9816280ff01742c1832680830104003807f051a110203fc041002e08e40118101015a475402d8159000201fc19f829680ff01dc16d84ff026501de29780bc8083008c08091d500b6056403580350dd608e40038135029a03f407c813f008201dc888821f10ba21842ed8a470fe2) (q (ReplayFast.packedGroup 6 0xdc2067c06b1846053a009c0270026033c032812d09ee00f2096cdf103361c2c1d582f50e120c1c1828231007a003c27e8515030a11ec35c825904fa35240a6821e819f004c0cd802700e2019401e84bf001e13dc38b80531aee01a42d4818518d6176c3018085002a14bc1e68105049a01cc485875f07a6188402d85d918c6055a009c013097e00f2009c03d01e2009c038816d00d2004c6f88305060e01941d584fd08f6041412c80cf027a00862d4807301461d7a009c155016a015446985a9014601a4078806f002609d418c872100ae056a009c05511a616a4051806f0dd201a41fc801300e6489c02b882f062a20847228ec28027234c1188285235a47fc08c8261025a082c0108013026105ce112804882ab15840aa416d967200f20adc85f00e620445d891fe82a732942738264827b1ad40558135827e1102098c085020a04f417a8f6d02da1c4c0968049083a0e9481d8152825f18640248c1908ea030c38b402d82fe06042d2802c825b46247ef80588257027c0958cd1014d04ae08a852d0ba1049e2958bbc81270624049411f823e083a07ac11f02b23adc07a41078c6611fa069c00b034a034a07ac12f020e03a608f813702a502de09481051ac1011612283af008a02dc433803c816f049c23d4045875e00f443381271ac21ae40558eed2352155c0498889008a010c09580f5016e01fa049cc8b01262e5401e4093991635840748093024f128c2d4806f00d2316c00340e98b3e322c1d7812713fa1aec13384790b964902049c06301d2017402d806f0a2e00240968dfd012504b6114827481e300f409a8131024a001c01c80f102aa322c03240f18bb600f4013813502620494003803900d204b402d8fd510ce01c42d4807302aa1ad435e856100c60064078827482ab2e54032412d9faa219c03884bf0b52028c034805d0a3e1b2c2ad85a9025a01cc03d858705aa05ca096c05d0e2e056c102817b0156158408280a9002a018c09687e7088e09d47e28fc10fae318c0aa417b8a3e1b2c82a8b7d0b5e34a412941738a3e28042c3910f0aa1050e364873f0286194c0bc416f8d6a1d4c64b879d02f213d209ac03d0072176c450816f007104be0978135009105be01e803b009b0134032416d8266241a0b4c6cb028e31320b3c1052345046e053806a81e302ac7e280f1023601d413e416584ea03a600b802680bf094c053402180be008407441638fe20592098c06f00d2177402a412580de177c034404d824a0134305813082c315442ab859f1111057e1148f86800b1b9400240cf819e3f520aec6c706b5038619b80e082b3010c41c401188fa0042009c47d0025055e23e840082ab11f4203406b893e01aa0a9c49900d5053e24d806a814f029c0354149896601aa0a0c4b700d5027e04f806a814b0294035413d896a01aa09cc4d900d504de26a806a826b12c40354133895e01aa097c4ad00d504a6255806a823f0ff4035411587fe01aa085c3f700d5041e614806a820b118403541018dea002450940ff8dea002437f40fd8dea00245a340fb8dc622f2067c0cf11a503de3728d5a81e71bac15740ef851e07ca075c6cb09bd03a6623816e8037006c1ab40e5808e0452071c23f026d038674e816681bf162c07140818472020206bc5930b650356377846481a7149c208404b8352012a065c7470605031e5cf858d15821aec80440c18dda1c7a000c0011acd02f600080c0817700041c240b58002361a056c001171900ee000803a813b00048a2409b80020aca04ac00121ad024e0008c3a811b00048c8408980023ee203fc00122b901ee0008efa806f000401b4079800233fa03ac001053d01ce000892480e300044c4406f800227aa036c001053101a600089f080cf00043bb406580022672031c0011281016e00089e280ab00044ec4041800216aa01fc5130611009e000895a804b000401e895b0ea606ea00bc017066e08e43648027004a017c14080eb03da053c16082c9063a02e40094025802e0cdc11c86c9004e0a040128147027e067401f8467063a016c009403d80022732012c0010d9208e419b8281004a1afc07e81530ade00f46cb89cc804b00043648239066e0a0409a8017004e01040a98bf901f2314c01282c90596034c01e862113d6278c07b88531036157a020c001066e216c05589ae802f0cdc11c86c90502005c6298af30fa607b463480210082054c28f8bdf0aae0e2403d4041800208e419b86c90502005c6298af303da31a40d680470086070c020818b04f6001c0a3828518720822020c239066e1b24140804102e619dc35c85230196002c329803d086a1a9200bc239066e1b24140801701f207b415b819c802f1b2411c833704f60a0401f806303aa186c213806510b6051c00b805516510196000802704720cdc364803f0592119c01280b9002601ec03185db059609ec00380090d7e01948fe86fd050a215441989eb13e2278c492822113110196364823900c6009c19b8025059202e4009807b00ce09ec140806f06da019487240678a7e1afa031c03f00ce018c00bc6c904720cdc13d82810ace053c00b836d0045018e000803f04720cdc364806702e60b2405c827b0502009c23385b1004a004c0a9807b00c607d47d1803d06da1ddc2778d610071019e0008239066e0b2405c86c904f6019c1428c390626) (ReplayFast.packedGroup 6 0x1e1c190823915de0b040d0804b006e10240ad8049012e30c201bc5e9115a0b9c04f81ab027600dc70d806b8f16055201bc5e90d5e14dc406880f150a20bc0cc80c2803b001c02a80630b5200a40348095007a1e1c01c827500fe08a48f3840d10a621740d88027003a2d2c0a28d5105750076082812901d20072014c03d00721dac0358079001e09d401480db00c900a6322876b043616341dc86a9005231b2007c063000e0b5c1558027006e003a03cc0070bb604cc097806480d700e401e805500c6016c04680c104ea01ac1a680dd00e62e244068a8514ce2d2c0b68079063d037601e805500c61dac02d808d018209d410d81b318da0374176837f0512009a035c12900d50306003850f045204ac642408d80aa016c287803d00c6001c01c85db0be217bc060808d027206cc039810f0262053c0c187c9004e0b2c0ba8126826301cc0038787004e0c8409881b5017e076c173801710a61f545bc41318ed63e2c10c82eb026106ce0d9803c8273001c2f785f10bb6016c287878709461be425381db036601cc08781b5017e2e8409c41b5870201943b58e9508ae3a248e78cc701ba192c0158ba703b102362878063000e1e1c13a808d04523434253822f0c7e09aa060c007007a018c01c812900d609d4206885d036a01cc01b80c0836b00f42ed81b38e3a0192046c063000e09d404682290257051442940e78256009a004c00901cd005e0048714801b003400b4035801200d2011c00d004506c60048ab6835f00341ec41ad801a49320d3c00906c9069600482468133002404c41838012060a0d1c0090a9906760048a18833700240d740ad801a02b20ccc00903c5064e0068c8c8077003401d4189801244420c3c00924050276006809c8303003489d4095801a02520bfc009223105f60048f26815f0024057417b80123b020bcc0091d9905de0048d2482db002457d416b8012104a0b4c0091421059600482f882b70034460415580121e820a7c0090f8d051600487ac82730024358413780121c6a093c0090901047e00485ba800f00340034067801a019a08dc0090df5045e00486fc822b002438140ed8012312c845885d01da421a088c5f1046d01ae08280190222047c0354111806200647e38311058606840b58049022a05040354031829217e401840db8b16115c088812f1f1607540e786a9173e036c0ee40cf828e44d2036c105025202945cf811a802700e40828129014a2e7c2c68457019e04dc00581450422045c595801300da061c1e8903a819f04a408280cf0a05004e5e5858d08ae0f5c0828129014a2e7c3658127014e004a08dc58d0d9639642bc81270a52370408d410d8a4e19142e9858b08ae043435284591e8904ce2c685db0d3619147ae412f8ed6162c08884571ad23e2a096c58b1c4502c605882508053114406e8028825705dc37841118b16473c0158b9f01be30dc109800a821b115c2c586a08177127405d410b801202d405e87a2820f147401340d38012153406140c785ca04445f740c38012089c0838ad11ba502f6006822902c9027e1728111115901e6004864103c1006604f8c6d0031003e007807280530bb4095400f8ed6086c144812d018d0026004800d801e00f4433803d00f2042c013803d00f2034c08680bd018609d40078763107616a405180b500de03c402a8787001a040c29b880d103e00a2086c03d167201e6007803d0ec6043401c84bf075a3be41b4807300c6015403c8275045204bc6938068826315c41bd410d8072003c54e810c825f2a74007410d821a00e40078027051204bc01e876303f209d4098810b00c504c603780690996016a086c10d007102f600782ff017904be007802702ee0192096c0db06560df2095c20f06f504360c9800e8187003c3b180c31df1034e00781330539030e262800f06021d8c06180d28217003c25f829c81f303c4731806e81cf146444c880081c31b2426d8d9702f2407a06cc231050a303a06bc5110bc6043429b40d385ea1c42067cd5d029d02960528139029d032e1f480ba81870bd41198c170186172a007c00f00710326218800a81873f3c6198ddc817f08ac3c04075862e3742029c0d70ae5010e37480af0c7616da007c00f007900c6085806b003304ac052864a8027033c239400f802612fc013800f0196234c0708bad10da1d2427b8c150092186406180bf162e30540e2400f8026006474e800f06d201c42d4806304ea08a4096401980ca12fc02183af08f6024c02e80d301561ad40138031002601d46bc8eed0882030c07c82c700e216a4034806300b601cc00c82748087034c08285a90dd60154009806300d201c43c380ab01ce010c13a8229059a0c646ca822f10be217443285110a261f543ee878d0f02092415383510f8607fc0db404380aa16a400980d30156005408284bf004e019401880d910be20440978043035211ec1cc83ab1f821c5c02985db01923c7402d412f8b520154034812f07aa016a097c6b50d72053413e80750b2605a4199885a81a7019400980d304ea01c42d4806304521bb4096c2cd063236f403140d3897e2e5c5ca847307420eac0218d7901a503663758e6d2222028a069cfc102d604bc6f18716808735e402180c305ee3bb4138404380a6328c021827081a3033c23c40c9825a055c06980d90192034442d412d98c6))) (q (q (ReplayFast.packedGroup 6 0xde0368037121602e2065c6c700f2149c32b825d0185032603c81050d7d002606c8008818f054400440c582a60022061c0c50011030624a8008817f065c00440bd846a0022019c18f0011002e01980088007002c00140b9870e0022058c3b30011016602c8008815f31ac00440ad9a6e0022055c0e5001102a63338008814b3db400440a1a3ba002204fd1810011022604480088137097c00440979d660022046ccdd0011021e45c8008810b2df40044083952e0022040c283001101fe042800880f708c400440798466002203bc2f1001101b6174800880d704840044063850a0022030c0090232038a02fc009015608c466e801309fa12f417d90b5077e328427c84fb029500b6004813d030a31ac09f811909fa085c016405d81de002200ac009032200547c584bd05f61a6485a857f0652047423883bd00b10056004876b1d2a004c00a8cc7174e400c861857e808b0414022404f822602aa025c0090d962efa022c1cd0011010e004803f04621b2c22b858b005604b46f580df00863e2c23684711c66172c35f856d0d49010e00482310d96115c2c580130a56053415a8d5f0a0605c442d403fa046002201dc009050a04d201ac4a5094e0e6a014c20d0051008e00480e10ea6050a00fcaed0011005e004801308ae13f4297819f16ee3b3c343818080270614004400f8012048c08c8f8b02e5002e1228009804e00e400580430011002e0228071002601a4031800700aa040442687db10a600242ad819d00f601cc2f4800b0b5203343c3810b02d6149c32b888105523704063815b0bb210240c580cf04ea08a474f803f0289002e013800f0e32004c00f801700fe00e411c80090d96147c022806b00761afc65280eb015601dc0d48b6b0a96020400585d6803f002428f85871582188400f82750472051c365804a803f01140388063000e1034832400f8e32003a00bc007008a004c05180348017064c0ab4009804e00e4004805b002601a40038045013601c43648063002e0cdc11c800b00aa17a40ce8101034a01cc4298819003e2fbc06380230c42071a00bc007008a026c0318275045210343f488191766016c0098069000e011404d80710f0e002403180cd02ee05a400b85eb117604ec77b8a350a361572005c239008a003419b86c9019a329402e80ab05fa3124580865d032602e40ab804e8013009c01c85a9002601a402d862b012a00f403c813710ba01140388063000e004c54d8acd02d203f42ed81250946148400480170162041407a800b0206029484d805f08610026003801300d201140388063153605a42f580fd040618ac3c3825b03b6336442f881b001101160228061010e00f2030c045007a018402d8063000e09d416b806d00de145c0af406d808a00f415f802680c3018401340458072003c02180390026025401e806300da0114032406d80ca01e402d8013012a16a403480b719b2217454d8027002602541d785210b5201a402d862b064201b42518d6108f602ac6bc8b0080f3004c04a807f01260192036c5a9000e02b45f582cb0bb6058401b406b8a3e059a030c2bf0019002677b80bf0011002e05280e9001501763648bc30019013e0ac80488097363c500404380ba019201dc05d0a3e1b2c05485af0d7e020c690402f80ba00e2009c039007a01340094029878604ec252811a803b00340134013800e018c02a800f007a009405a803b003a01cc009809b00ca009401d8753000e169422b8c071b2e1404251810b109a045200ec025017a043c0354013801e00f42458026801f16a40078013012a009c01c805500c600f40388007013601a42f488ad021204044268a8510aa20cc069809f0f8200745b7806f0a4e09d401484a302523e2c0de80f70342188479b40298072001c031807100d201542f4809f013622b40848101109a2a1442a883301a61f0400e827504721e1c6a88060803b068c18c82d91c9e0652009c027003a001c02a8063001e01c401e801300e6066c2ed80f1021a0192009c03d001e001c02a80630b5201c404d802f04ea00745e580f100de02d40b488ad01f62154426810910ba20943f080131cda066431d80cb0085004e01c801300d9007601385a9001e1e1c003805500c601c404d802f0052016c2878275007a00e400e8079009e01cc087819b0132012c253811101e6217c40d807d9e42089a03cc2750b52001c2518f8b01fe02b42fd81a1109a188431f86410baa1f841f180ae809f00e401e800700aa018c038809b005e09d4014823900b6143c030804f00c901860b482ab10a60c5440881af092e14d2027c01d0472176c0278061066a06bc23d83a10756055c75b80ab014201f2027c5a508ae176c325825d0d4a085c0e9404b9cee03fa00ec10502520072014c05b000e018c02a806f01f62174625401d814a006407480c8801f16a40318055000e007403780fb10ba003c5b78068801f018c3c3803d00aa001c03780fb10ba03c404f80b5005239b40cc80010c76003c0738073021e35ac456806b101a0b9c11587e104e602ba014c03d00c61e1c02a800700de03ec42e80f1013e02d4014800f04ea039c039810f1ad622b44068a310596207c42a8b49009e102c08f818b004e00de1908b8e805301bc625805a803b16a40318029012a0074013800700aa01a42f4810700e6043c45682cb0a4e) (ReplayFast.packedGroup 5 0x5c07c882f153600340094017960e030400b80c68037000400385db024a031c583401980720004002803d00b616a4007801500e2024c05b807307a6000400383af0bb6049406380c1015e13f2007c00f00c9004e5ec8274801f00e40008005000e003c039801500e200ac102804100b6015428785e9012a006413a800d066e004c429885510ae204440d88330f1a14d424e8be919da103c1ce4013800a001c02a85e9022e046c16584a31892004a00cc007000a17a403884c3012e21541cc88330fca0f82007c0390002001c00280950d9200f401d806300b6015428785e900f60054038813d015e004c27e800f09460284052809f023605f4165827500b2214c11681870702206c05d4015804e007c0328015004d005e6fc8f8b00fe11ea00ac001007a025401c8001010201ec049808d005600cc0238453174e12f427e81d3071e01ac663836f017100160348001800200e2001c6cb020a011406480bd009602fc29481490282029c05580488003009c01e800100860192000c039007a013401c8027000e015400080cd002a01c402d802500de03c4006827505a2001408a885310aa213442b8811103620940d380d5000601cc0c68cb10c72089c00d809101650016000803d02de128c0328001007a1d4c00a8457015e2dda001c001004600f2000c0390002013401e40018072001c3c385a90032005c150801500e2016c02a850f000601bc07880011896217454d8e09000a1f1407640038f0e16a415080550a1e00c4039802d1cda217c40d814518423bdc001402d80aa00f42d480710c4200b42518f8b00ee17ec0d080ad15fe023c18a8163024d00c6054803d1f1601940098061004d00b600380311c1218fc3208035023603fc171802c806b001c3c3803480632134542818900260192016c0070f0e00c200cc039000e005c150801500e2016c02a850f0b5200b4039801910d2026403780f10002312c076885f0f8a206c5358050805b00f4094802d004d005e0038787002a01c402d80550a1e16a413a8319011201cc4348099002e2d2c7988aab10be17bc253881b035601f200bc089005600f400a807104ea017401c81050252019407484571d9e02bc6368b770d3a005a04bc00724a62f62044c039000e00f400a807104ea16a45558027094600b6031802d00c9017600385a901e200047a14015807200f402e80270056020400a806480bb00f402e8026806f00dc01340118d8e033403c85270196195c06181ad19c202c419d801080db1b2c0408ae280970414365804b017a02fc29480a701a100c60888226803301e408280310032025c05682c31216022404d826f0189)) (q (ReplayFast.packedGroup 4 0x3c3c380070012004c00680710c52189c02a8b4902fe129c1708028802b014c013400d804e0034001832d0105003600186c7001500260668003804e003c00580010022001400a8071000600340048020801b002c00a8071000600fc0078001000e1e1c009800500aa16a40518073040a489c02b8179105e0c6c17082e310420d640bd4003801600340018038802b002c036800d8016001c00280130b5209d400a800900e6005c040807106320b440068e7118c1005e00a80390016013c042401584ea000400780070026001405a85a901460a945b74013801e01ba008c0f1001f0194005802f0002002c00a800f002200e2007c00b000e00140078275002a1c6402a85e9002601cc2da8017091e01c426182d11a62215442b88330f1a2fa42178075069d005e00a80270002002c32b86c7013a0574398808300cd005601c8787000a001c005801500f216a402a801300e6149c00c807102ca005a00cc015002600da00bc189064a030a00ac03900ca001400382750b52015400a801700e20c64261808b1099005e013800b0002004c03d8081007a044c015808700be016200ac00b008a009a009c027007e002a007c55b0017009c0058064801b00146898070801700e4002800700321b24007807b002a01c402d800b075e01cc102801b007a) (ReplayFast.packedGroup 2 0x65001600bc0328003001e00740088005000e000c005800104ea00340388d31002a01ca000c0650006002c0098011000a001c3c380550002214c4088cb110ae1e3442a8833001a01c43148627004e014c03980d7040a2fa41138ced081e06aa000c0050002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477428 : (runProg 6 (evenMask 217) (s2477428,get4 s2477428 0) p2477428).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1030 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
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
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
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
  intro h11 h12 h43 h44 h52 h58 h59 h64 h122 h125
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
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
  have u10 := (R u44 (R u12 (R u11 Z531 11) 12) 44)
  have u16 := (R u44 (R u12 (R u11 Z534 11) 12) 44)
  have u4 := (R u44 (R u12 (R u11 Z536 11) 12) 44)
  have u28 := (R u44 (R u12 (R u11 Z537 11) 12) 44)
  have u107 := (R u43 Z2170 43)
  have u41 := (R u44 (R u43 (R u11 Z2174 11) 43) 44)
  have u47 := (R u44 (R u43 (R u11 Z2177 11) 43) 44)
  have u35 := (R u44 (R u43 (R u11 Z2179 11) 43) 44)
  have u108 := (R u44 Z2223 44)
  have u42 := (R u44 (R u43 (R u12 Z2227 12) 43) 44)
  have u48 := (R u44 (R u43 (R u12 Z2230 12) 43) 44)
  have u36 := (R u44 (R u43 (R u12 Z2232 12) 43) 44)
  have u60 := (R u44 (R u43 (R u12 Z2233 12) 43) 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R u11 (R u7 (R u1 Z99 1) 7) 11)
  have good : Claims4 f s2477428 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),Z3733,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1174,(R Z1900 u69 69),Z2786⟩,⟨⟨Z454,(R Z3916 u36 36),Z454,Z454⟩,(R Z1374 u75 75),(R (R Z2299 u41 41) u47 47),Z2886⟩,⟨⟨Z840,(R Z4009 u60 60),Z840,Z840⟩,Z1522,(R Z2482 u108 108),(R Z3182 u64 64)⟩,⟨⟨Z999,Z4095,Z999,Z999⟩,Z1640,Z2674,Z3321⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3803,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1213,(R u70 Z1946 70),Z2806⟩,⟨⟨Z618,(R Z3934 u60 60),Z618,Z618⟩,Z1428,(R Z2328 u125 125),Z2906⟩,⟨⟨Z880,Z4043,Z880,Z880⟩,Z1561,(R u121 Z2519 121),(R (R Z3235 u47 47) u64 64)⟩,⟨⟨Z1039,(R Z4112 u36 36),Z1039,Z1039⟩,Z1721,Z2690,Z3386⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3840,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u121 Z1261 121),(R u71 Z2003 71),Z2824⟩,⟨⟨(R u70 Z674 70),Z3968,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1476 u125 125),Z2368,(R u121 Z3026 121)⟩,⟨⟨Z928,(R Z4060 u60 60),Z928,Z928⟩,Z1581,Z2570,(R Z3261 u125 125)⟩,⟨⟨Z1079,Z4138,Z1079,Z1079⟩,Z1778,Z2730,Z3519⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3884,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1318 u122 122),(R u121 Z2096 121),Z2849⟩,⟨⟨(R Z787 u76 76),(R Z3991 u36 36),(R Z787 u76 76),(R Z787 u76 76)⟩,Z1496,Z2424,(R u57 Z3106 57)⟩,⟨⟨(R (R Z973 u28 28) u52 52),Z4077,(R (R Z973 u28 28) u52 52),(R (R Z973 u28 28) u52 52)⟩,Z1618,Z2624,Z3305⟩,⟨⟨(R u7 Z1127 7),Z4154,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1851 u108 108),Z2758,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3756,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1190,Z1905,Z2791⟩,⟨⟨(R Z469 u76 76),Z3922,(R Z469 u76 76),(R Z469 u76 76)⟩,Z1406,Z2306,Z2891⟩,⟨⟨Z854,Z4013,Z854,Z854⟩,Z1528,(R Z2486 u108 108),Z3199⟩,⟨⟨Z1003,(R Z4099 u60 60),Z1003,Z1003⟩,(R u65 Z1675 65),Z2678,Z3333⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3823,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u57 Z1223 57),(R u70 Z1951 70),Z2810⟩,⟨⟨(R Z627 u69 69),Z3938,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1451,(R (R Z2351 u42 42) u48 48),Z2910⟩,⟨⟨Z889,Z4047,Z889,Z889⟩,Z1565,(R u121 Z2528 121),Z3243⟩,⟨⟨Z1048,(R Z4117 u42 42),Z1048,Z1048⟩,Z1727,Z2694,Z3443⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3866,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R (R Z1291 u28 28) u58 58),(R (R Z2033 u36 36) u48 48),Z2835⟩,⟨⟨Z682,Z3976,Z682,Z682⟩,(R Z1480 u125 125),Z2374,(R u121 Z3038 121)⟩,⟨⟨Z935,(R Z4064 u27 27),Z935,Z935⟩,Z1585,Z2579,Z3293⟩,⟨⟨(R u70 Z1093 70),(R Z4142 u48 48),(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1797 u107 107),Z2738,Z3534⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3902,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1349,(R u121 Z2109 121),Z2855⟩,⟨⟨(R u1 Z795 1),Z3997,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1508,(R Z2433 u107 107),(R u57 Z3116 57)⟩,⟨⟨Z979,(R Z4082 u48 48),Z979,Z979⟩,Z1624,Z2629,Z3309⟩,⟨⟨(R u71 Z1144 71),Z4158,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1869,Z2764,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3778,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1196,(R u6 Z1920 6),Z2796⟩,⟨⟨Z590,Z3926,Z590,Z590⟩,Z1414,Z2313,Z2896⟩,⟨⟨Z863,Z4034,Z863,Z863⟩,Z1532,(R u57 Z2493 57),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z1022,(R Z4104 u36 36),Z1022,Z1022⟩,(R u65 Z1682 65),Z2682,Z3372⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3828,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u121 Z1246 121),(R u71 Z1988 71),Z2814⟩,⟨⟨(R u6 Z653 6),(R Z3950 u27 27),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1457,Z2359,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59)⟩,⟨⟨Z896,(R Z4051 u36 36),Z896,Z896⟩,Z1570,Z2537,Z3247⟩,⟨⟨(R Z1056 u69 69),(R Z4121 u42 42),(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1736,Z2698,Z3491⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15),Z3875,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15)⟩,(R (R (R Z1295 u10 10) u28 28) u58 58),Z2045,Z2839⟩,⟨⟨(R u71 Z726 71),Z3983,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1485,Z2380,Z3085⟩,⟨⟨Z945,(R (R Z4069 u27 27) u48 48),Z945,Z945⟩,(R (R Z1609 u28 28) u64 64),(R Z2588 u122 122),Z3297⟩,⟨⟨(R u70 Z1100 70),(R Z4146 u48 48),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1829,(R Z2747 u125 125),Z3563⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3908,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1357,Z2161,Z2859⟩,⟨⟨(R u65 Z821 65),Z4001,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1512,Z2465,(R u57 Z3123 57)⟩,⟨⟨Z985,Z4086,Z985,Z985⟩,Z1630,Z2636,Z3313⟩,⟨⟨(R u71 Z1152 71),(R Z4162 u60 60),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1881,Z2771,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3786,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1204,(R u70 Z1938 70),Z2802⟩,⟨⟨Z610,Z3930,Z610,Z610⟩,(R Z1424 u76 76),(R Z2323 u125 125),Z2900⟩,⟨⟨Z873,Z4039,Z873,Z873⟩,Z1538,(R u57 Z2502 57),Z3211⟩,⟨⟨Z1032,(R Z4108 u36 36),Z1032,Z1032⟩,Z1693,Z2686,Z3378⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3833,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u121 Z1255 121),(R u71 Z1997 71),Z2819⟩,⟨⟨(R u70 Z667 70),(R Z3958 u42 42),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1465,Z2363,(R u121 Z2942 121)⟩,⟨⟨Z905,Z4056,Z905,Z905⟩,Z1575,(R (R Z2565 u52 52) u58 58),Z3257⟩,⟨⟨(R u6 Z1067 6),Z4134,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1744,Z2722,Z3510⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3880,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1307,Z2059,Z2844⟩,⟨⟨Z769,Z3987,Z769,Z769⟩,Z1490,Z2412,(R Z3100 u122 122)⟩,⟨⟨Z950,(R Z4073 u27 27),Z950,Z950⟩,Z1614,(R Z2593 u122 122),Z3301⟩,⟨⟨(R u7 Z1113 7),(R Z4150 u60 60),(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1847 u108 108),(R Z2752 u125 125),Z3570⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3912,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1370,(R Z2168 u122 122),(R Z2882 u52 52)⟩,⟨⟨(R u65 Z830 65),Z4005,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1517,Z2475,Z3178⟩,⟨⟨Z992,(R Z4090 u36 36),Z992,Z992⟩,Z1636,Z2643,Z3317⟩,⟨⟨Z1158,(R Z4166 u60 60),Z1158,Z1158⟩,Z1889,Z2782,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),Z3735,(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9)⟩,Z1178,(R Z1901 u69 69),Z2787⟩,⟨⟨Z457,(R Z3917 u42 42),Z457,Z457⟩,Z1402,(R (R Z2302 u41 41) u47 47),Z2887⟩,⟨⟨Z845,(R Z4010 u60 60),Z845,Z845⟩,Z1523,(R Z2483 u108 108),(R Z3183 u58 58)⟩,⟨⟨Z1000,Z4096,Z1000,Z1000⟩,(R u1 Z1647 1),Z2675,Z3323⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3805,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1214,(R u70 Z1947 70),Z2807⟩,⟨⟨Z619,Z3935,Z619,Z619⟩,Z1430,Z2329,Z2907⟩,⟨⟨Z882,Z4044,Z882,Z882⟩,Z1562,(R u121 Z2522 121),(R (R (R Z3236 u47 47) u59 59) u64 64)⟩,⟨⟨Z1041,(R Z4114 u42 42),Z1041,Z1041⟩,Z1722,Z2691,Z3388⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3841,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1263,(R u71 Z2004 71),Z2832⟩,⟨⟨(R u70 Z676 70),Z3970,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1477 u125 125),Z2369,(R u121 Z3027 121)⟩,⟨⟨Z929,Z4061,Z929,Z929⟩,Z1582,Z2571,(R Z3263 u125 125)⟩,⟨⟨(R u70 Z1086 70),Z4139,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1784,Z2732,Z3521⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3885,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1319 u122 122),(R u121 Z2098 121),Z2850⟩,⟨⟨(R Z790 u76 76),(R Z3992 u36 36),(R Z790 u76 76),(R Z790 u76 76)⟩,Z1497,(R Z2429 u107 107),(R u57 Z3110 57)⟩,⟨⟨(R (R (R Z976 u4 4) u28 28) u52 52),(R Z4078 u36 36),(R (R (R Z976 u4 4) u28 28) u52 52),(R (R (R Z976 u4 4) u28 28) u52 52)⟩,Z1619,Z2625,Z3306⟩,⟨⟨(R u7 Z1130 7),(R Z4155 u60 60),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1852,Z2760,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3763,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1191,(R u6 Z1914 6),Z2792⟩,⟨⟨(R Z471 u76 76),(R Z3923 u48 48),(R Z471 u76 76),(R Z471 u76 76)⟩,Z1408,Z2307,Z2892⟩,⟨⟨Z856,Z4014,Z856,Z856⟩,Z1529,(R Z2487 u108 108),Z3200⟩,⟨⟨Z1004,Z4100,Z1004,Z1004⟩,(R u65 Z1676 65),Z2679,Z3335⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3825,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u57 Z1225 57),Z1952,Z2811⟩,⟨⟨(R Z628 u69 69),Z3942,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1453,Z2356,Z2911⟩,⟨⟨Z892,(R Z4048 u27 27),Z892,Z892⟩,Z1566,(R u121 Z2529 121),Z3244⟩,⟨⟨(R Z1051 u69 69),(R Z4118 u42 42),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1730,Z2695,Z3446⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3868,(R u7 Z286 7),(R u7 Z286 7)⟩,(R (R (R Z1292 u10 10) u28 28) u58 58),Z2039,Z2836⟩,⟨⟨(R u71 Z714 71),Z3978,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1481,Z2376,(R u121 Z3040 121)⟩,⟨⟨Z937,(R (R Z4065 u27 27) u36 36),Z937,Z937⟩,Z1586,Z2580,Z3294⟩,⟨⟨(R u70 Z1095 70),(R Z4143 u48 48),(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1798 u107 107),Z2739,Z3546⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3905,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1350,(R Z2112 u107 107),Z2856⟩,⟨⟨(R u1 Z798 1),Z3998,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1509,(R Z2434 u107 107),(R u57 Z3117 57)⟩,⟨⟨Z981,Z4083,Z981,Z981⟩,Z1625,Z2630,Z3310⟩,⟨⟨(R u71 Z1146 71),(R Z4159 u60 60),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1874 u5 5),Z2767,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3780,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1198,(R u6 Z1923 6),Z2797⟩,⟨⟨(R (R (R Z601 u5 5) u9 9) u15 15),Z3927,(R (R (R Z601 u5 5) u9 9) u15 15),(R (R (R Z601 u5 5) u9 9) u15 15)⟩,Z1416,Z2315,Z2897⟩,⟨⟨Z866,Z4035,Z866,Z866⟩,Z1533,(R u57 Z2496 57),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R Z1025 u5 5),(R (R Z4105 u36 36) u48 48),(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u65 Z1684 65),Z2683,Z3373⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3829,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u121 Z1249 121),(R u71 Z1991 71),Z2815⟩,⟨⟨(R (R Z656 u10 10) u16 16),Z3952,(R (R Z656 u10 10) u16 16),(R (R Z656 u10 10) u16 16)⟩,Z1459,Z2360,(R u121 Z2936 121)⟩,⟨⟨Z897,(R Z4052 u42 42),Z897,Z897⟩,Z1571,Z2541,Z3254⟩,⟨⟨Z1057,(R Z4122 u42 42),Z1057,Z1057⟩,Z1741,Z2699,Z3495⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3876,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1298,Z2048,Z2840⟩,⟨⟨(R u71 Z727 71),Z3984,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1486,Z2381,Z3087⟩,⟨⟨Z947,(R Z4070 u27 27),Z947,Z947⟩,(R (R (R Z1610 u16 16) u28 28) u64 64),(R Z2589 u122 122),Z3298⟩,⟨⟨(R u70 Z1102 70),Z4147,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1837,(R Z2748 u125 125),Z3564⟩⟩,⟨⟨⟨(R u65 Z399 65),(R Z3909 u27 27),(R u65 Z399 65),(R u65 Z399 65)⟩,Z1359,(R (R Z2164 u108 108) u122 122),Z2863⟩,⟨⟨(R u65 Z824 65),Z4002,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1513,Z2469,(R u57 Z3124 57)⟩,⟨⟨Z986,(R Z4087 u60 60),Z986,Z986⟩,Z1632,Z2639,Z3314⟩,⟨⟨(R u71 Z1153 71),Z4163,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1883,Z2776,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3787,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1207,(R u70 Z1940 70),Z2803⟩,⟨⟨Z612,Z3931,Z612,Z612⟩,(R Z1425 u76 76),(R Z2325 u125 125),Z2902⟩,⟨⟨Z875,(R Z4040 u48 48),Z875,Z875⟩,Z1543,(R u57 Z2503 57),(R (R (R Z3232 u47 47) u59 59) u64 64)⟩,⟨⟨Z1034,(R Z4109 u36 36),Z1034,Z1034⟩,Z1699,Z2687,Z3380⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3835,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u121 Z1257 121),(R u71 Z1999 71),Z2820⟩,⟨⟨(R u70 Z668 70),Z3962,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1466,Z2365,(R u121 Z2943 121)⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z4057,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,Z1576,(R Z2566 u58 58),(R Z3258 u125 125)⟩,⟨⟨(R u6 Z1069 6),Z4135,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1745,Z2725,Z3512⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3881,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1309,Z2060,Z2845⟩,⟨⟨Z775,Z3988,Z775,Z775⟩,Z1491,Z2416,(R (R Z3101 u108 108) u122 122)⟩,⟨⟨Z951,(R (R Z4074 u27 27) u60 60),Z951,Z951⟩,Z1615,Z2594,Z3302⟩,⟨⟨(R u7 Z1116 7),Z4151,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1848,Z2753,Z3589⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3913,(R u65 Z412 65),(R u65 Z412 65)⟩,(R Z1371 u75 75),(R (R Z2169 u108 108) u122 122),(R Z2883 u64 64)⟩,⟨⟨(R u65 Z832 65),Z4006,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1518,Z2476,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z994,(R Z4091 u42 42),Z994,Z994⟩,Z1637,Z2644,Z3318⟩,⟨⟨Z1163,Z4167,Z1163,Z1163⟩,Z1890,Z2783,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3739,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1181,(R Z1903 u69 69),Z2788⟩,⟨⟨Z466,(R Z3918 u42 42),Z466,Z466⟩,Z1403,Z2303,Z2888⟩,⟨⟨Z847,Z4011,Z847,Z847⟩,Z1525,(R Z2484 u108 108),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z1001,Z4097,Z1001,Z1001⟩,(R u65 Z1670 65),Z2676,Z3328⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3806,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1215,(R u70 Z1949 70),Z2808⟩,⟨⟨Z622,Z3936,Z622,Z622⟩,Z1433,Z2337,Z2908⟩,⟨⟨Z884,(R Z4045 u60 60),Z884,Z884⟩,Z1563,(R u121 Z2523 121),(R (R Z3237 u47 47) u59 59)⟩,⟨⟨Z1043,(R (R Z4115 u42 42) u48 48),Z1043,Z1043⟩,Z1724,Z2692,Z3390⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3854,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1269,Z2005,Z2833⟩,⟨⟨(R u70 Z677 70),Z3972,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1478 u125 125),Z2371,(R u121 Z3029 121)⟩,⟨⟨Z931,Z4062,Z931,Z931⟩,Z1583,Z2573,Z3291⟩,⟨⟨(R u70 Z1089 70),(R Z4140 u48 48),(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1794 u107 107),Z2733,Z3524⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3886,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R Z1320 u122 122),(R u121 Z2100 121),Z2853⟩,⟨⟨(R Z791 u76 76),(R Z3993 u42 42),(R Z791 u76 76),(R Z791 u76 76)⟩,Z1499,(R Z2430 u107 107),(R u57 Z3111 57)⟩,⟨⟨(R (R (R Z977 u4 4) u28 28) u52 52),(R Z4079 u42 42),(R (R (R Z977 u4 4) u28 28) u52 52),(R (R (R Z977 u4 4) u28 28) u52 52)⟩,Z1620,Z2626,Z3307⟩,⟨⟨(R u71 Z1139 71),Z4156,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1860,Z2761,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3775,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1193,(R u6 Z1915 6),Z2793⟩,⟨⟨(R Z473 u76 76),(R Z3924 u48 48),(R Z473 u76 76),(R Z473 u76 76)⟩,Z1410,Z2309,Z2893⟩,⟨⟨Z858,Z4032,Z858,Z858⟩,Z1530,Z2488,Z3204⟩,⟨⟨Z1013,Z4101,Z1013,Z1013⟩,(R u65 Z1679 65),Z2680,Z3339⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3826,(R Z189 u76 76),(R Z189 u76 76)⟩,(R u57 Z1234 57),(R u7 Z1962 7),Z2812⟩,⟨⟨(R Z631 u69 69),Z3946,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1455,Z2357,(R u57 Z2925 57)⟩,⟨⟨Z894,Z4049,Z894,Z894⟩,Z1567,(R u121 Z2531 121),Z3245⟩,⟨⟨(R Z1053 u69 69),(R Z4119 u42 42),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1731,Z2696,Z3458⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3873,(R u7 Z287 7),(R u7 Z287 7)⟩,(R (R (R Z1293 u10 10) u28 28) u58 58),Z2042,Z2837⟩,⟨⟨(R u71 Z720 71),Z3981,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1482,Z2378,(R Z3050 u107 107)⟩,⟨⟨Z939,(R (R Z4066 u27 27) u42 42),Z939,Z939⟩,Z1587,Z2583,Z3295⟩,⟨⟨(R u70 Z1097 70),(R (R Z4144 u48 48) u60 60),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1826,Z2742,Z3550⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3906,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1353,Z2148,Z2857⟩,⟨⟨(R u1 Z804 1),(R Z3999 u48 48),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1510,Z2463,(R u57 Z3118 57)⟩,⟨⟨Z982,Z4084,Z982,Z982⟩,Z1626,Z2632,Z3311⟩,⟨⟨(R u71 Z1148 71),Z4160,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1879,Z2768,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3783,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1200,(R u6 Z1925 6),Z2800⟩,⟨⟨Z607,Z3928,Z607,Z607⟩,Z1419,Z2317,Z2898⟩,⟨⟨Z868,(R Z4036 u36 36),Z868,Z868⟩,Z1534,(R u57 Z2497 57),(R Z3208 u125 125)⟩,⟨⟨(R Z1027 u5 5),(R Z4106 u36 36),(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u65 Z1685 65),Z2684,Z3375⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3830,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u121 Z1251 121),(R u71 Z1993 71),Z2817⟩,⟨⟨(R u70 Z661 70),Z3954,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1460,Z2361,(R u121 Z2937 121)⟩,⟨⟨Z898,Z4054,Z898,Z898⟩,Z1572,(R (R Z2562 u52 52) u58 58),Z3255⟩,⟨⟨(R u6 Z1060 6),(R Z4132 u48 48),(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1742,Z2700,Z3500⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3877,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1301,Z2051,Z2841⟩,⟨⟨(R u71 Z732 71),(R Z3985 u27 27),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1487,Z2410,Z3096⟩,⟨⟨Z948,(R Z4071 u27 27),Z948,Z948⟩,(R (R (R Z1612 u16 16) u28 28) u64 64),(R Z2591 u122 122),Z3299⟩,⟨⟨(R u70 Z1103 70),Z4148,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1841,(R Z2750 u125 125),Z3566⟩⟩,⟨⟨⟨(R u65 Z402 65),(R Z3910 u27 27),(R u65 Z402 65),(R u65 Z402 65)⟩,Z1366,(R (R Z2166 u108 108) u122 122),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u65 Z826 65),Z4003,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1514,Z2470,Z3158⟩,⟨⟨Z988,Z4088,Z988,Z988⟩,Z1634,Z2641,Z3315⟩,⟨⟨(R u71 Z1155 71),Z4164,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1884,Z2780,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3789,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1210,(R u70 Z1941 70),Z2804⟩,⟨⟨Z613,Z3932,Z613,Z613⟩,(R Z1426 u76 76),(R Z2326 u125 125),Z2903⟩,⟨⟨Z876,Z4041,Z876,Z876⟩,Z1549,(R u57 Z2505 57),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z1035,(R (R Z4110 u36 36) u60 60),Z1035,Z1035⟩,(R (R Z1715 u36 36) u42 42),Z2688,Z3382⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3837,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u121 Z1258 121),(R u71 Z2000 71),Z2821⟩,⟨⟨(R u70 Z670 70),(R Z3964 u48 48),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1468,Z2366,(R u121 Z2944 121)⟩,⟨⟨Z925,Z4058,Z925,Z925⟩,Z1578,(R (R Z2567 u52 52) u58 58),(R Z3259 u125 125)⟩,⟨⟨(R u6 Z1071 6),Z4136,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1773,Z2726,Z3515⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3882,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1312,Z2061,Z2846⟩,⟨⟨Z781,Z3989,Z781,Z781⟩,Z1492,Z2418,(R (R Z3102 u108 108) u122 122)⟩,⟨⟨Z952,(R Z4075 u27 27),Z952,Z952⟩,Z1616,(R (R (R Z2615 u35 35) u52 52) u59 59),Z3303⟩,⟨⟨(R u7 Z1118 7),Z4152,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1849 u108 108),Z2754,Z3591⟩⟩,⟨⟨⟨(R Z417 u75 75),Z3914,(R Z417 u75 75),(R Z417 u75 75)⟩,(R Z1372 u75 75),Z2276,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u65 Z834 65),Z4007,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1519,Z2477,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z995,Z4093,Z995,Z995⟩,Z1638,Z2645,Z3319⟩,⟨Z1170,Z1892,Z2784,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3746,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1184,(R Z1904 u69 69),Z2790⟩,⟨⟨(R Z468 u76 76),Z3921,(R Z468 u76 76),(R Z468 u76 76)⟩,Z1405,Z2304,Z2890⟩,⟨⟨Z849,Z4012,Z849,Z849⟩,Z1526,Z2485,Z3198⟩,⟨⟨Z1002,Z4098,Z1002,Z1002⟩,(R u65 Z1673 65),Z2677,Z3331⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3816,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1216,(R u70 Z1950 70),Z2809⟩,⟨⟨Z625,Z3937,Z625,Z625⟩,Z1450,Z2339,Z2909⟩,⟨⟨Z886,Z4046,Z886,Z886⟩,Z1564,(R u121 Z2525 121),Z3242⟩,⟨⟨Z1045,(R Z4116 u42 42),Z1045,Z1045⟩,Z1725,Z2693,Z3441⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3861,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1274,Z2011,Z2834⟩,⟨⟨(R u70 Z679 70),(R Z3974 u60 60),(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1479 u125 125),Z2372,(R u121 Z3036 121)⟩,⟨⟨Z933,(R Z4063 u27 27),Z933,Z933⟩,Z1584,Z2577,Z3292⟩,⟨⟨(R u70 Z1091 70),(R Z4141 u48 48),(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1796 u107 107),Z2736,Z3531⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3898,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R Z1321 u122 122),(R u121 Z2107 121),Z2854⟩,⟨⟨Z792,(R Z3994 u42 42),Z792,Z792⟩,Z1500,(R Z2431 u107 107),(R u57 Z3112 57)⟩,⟨⟨Z978,Z4081,Z978,Z978⟩,Z1623,Z2627,Z3308⟩,⟨⟨(R u71 Z1142 71),Z4157,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1866,Z2762,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3776,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1194,(R u6 Z1918 6),Z2794⟩,⟨⟨Z580,Z3925,Z580,Z580⟩,Z1412,Z2311,Z2894⟩,⟨⟨Z860,(R Z4033 u27 27),Z860,Z860⟩,Z1531,(R u57 Z2490 57),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z1019,(R (R Z4102 u36 36) u42 42),Z1019,Z1019⟩,(R u65 Z1681 65),Z2681,Z3341⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3827,(R u6 Z255 6),(R u6 Z255 6)⟩,(R (R Z1237 u9 9) u27 27),(R u7 Z1968 7),Z2813⟩,⟨⟨(R u6 Z642 6),Z3948,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1456,Z2358,(R u57 Z2927 57)⟩,⟨⟨Z895,Z4050,Z895,Z895⟩,Z1569,(R u121 Z2532 121),Z3246⟩,⟨⟨(R Z1055 u69 69),(R (R Z4120 u42 42) u60 60),(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1733,Z2697,Z3488⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3874,(R u7 Z297 7),(R u7 Z297 7)⟩,(R (R Z1294 u10 10) u58 58),Z2043,Z2838⟩,⟨⟨(R u71 Z721 71),Z3982,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1483,Z2379,Z3083⟩,⟨⟨Z942,(R Z4068 u27 27),Z942,Z942⟩,(R (R Z1608 u16 16) u28 28),Z2586,Z3296⟩,⟨⟨(R u70 Z1099 70),(R Z4145 u48 48),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1828,Z2745,Z3559⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3907,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1355,Z2150,Z2858⟩,⟨⟨(R u1 Z811 1),(R Z4000 u48 48),(R u1 Z811 1),(R u1 Z811 1)⟩,Z1511,Z2464,(R u57 Z3122 57)⟩,⟨⟨Z984,Z4085,Z984,Z984⟩,Z1629,Z2633,Z3312⟩,⟨⟨(R u71 Z1150 71),Z4161,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1880,Z2770,Z3619⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3784,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1202,(R u70 Z1935 70),Z2801⟩,⟨⟨Z609,Z3929,Z609,Z609⟩,(R Z1422 u76 76),Z2320,Z2899⟩,⟨⟨Z872,(R Z4037 u42 42),Z872,Z872⟩,Z1536,(R u57 Z2499 57),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R Z1030 u5 5),(R Z4107 u36 36),(R Z1030 u5 5),(R Z1030 u5 5)⟩,Z1687,Z2685,Z3376⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3832,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u121 Z1252 121),(R u71 Z1994 71),Z2818⟩,⟨⟨(R u70 Z664 70),(R Z3956 u36 36),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1462,Z2362,(R u121 Z2938 121)⟩,⟨⟨Z902,(R Z4055 u48 48),Z902,Z902⟩,Z1573,(R (R Z2563 u52 52) u58 58),Z3256⟩,⟨⟨(R u6 Z1063 6),Z4133,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1743,Z2721,Z3509⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3879,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1306,Z2054,Z2843⟩,⟨⟨(R Z735 u75 75),(R Z3986 u27 27),(R Z735 u75 75),(R Z735 u75 75)⟩,Z1488,Z2411,(R (R Z3099 u108 108) u122 122)⟩,⟨⟨Z949,(R Z4072 u27 27),Z949,Z949⟩,(R (R (R Z1613 u16 16) u28 28) u64 64),(R Z2592 u122 122),Z3300⟩,⟨⟨Z1105,Z4149,Z1105,Z1105⟩,(R Z1846 u108 108),(R Z2751 u125 125),Z3568⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3911,(R u65 Z403 65),(R u65 Z403 65)⟩,(R Z1369 u75 75),(R (R Z2167 u108 108) u122 122),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u65 Z828 65),Z4004,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1516,Z2471,Z3167⟩,⟨⟨Z991,Z4089,Z991,Z991⟩,Z1635,Z2642,Z3316⟩,⟨⟨(R u71 Z1156 71),(R Z4165 u60 60),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1886,Z2781,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3801,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1212,(R u70 Z1944 70),Z2805⟩,⟨⟨Z616,(R Z3933 u60 60),Z616,Z616⟩,(R Z1427 u76 76),(R Z2327 u125 125),Z2904⟩,⟨⟨Z878,Z4042,Z878,Z878⟩,(R (R Z1555 u15 15) u27 27),(R u121 Z2516 121),(R (R (R Z3234 u47 47) u59 59) u64 64)⟩,⟨⟨Z1037,(R Z4111 u36 36),Z1037,Z1037⟩,Z1720,Z2689,Z3384⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3839,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u121 Z1260 121),(R u71 Z2002 71),Z2823⟩,⟨⟨(R u70 Z673 70),Z3966,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1471,Z2367,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨Z926,Z4059,Z926,Z926⟩,Z1579,Z2568,(R Z3260 u125 125)⟩,⟨⟨(R u6 Z1074 6),(R Z4137 u60 60),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1775,Z2729,Z3517⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3883,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1317 u122 122),Z2063,Z2847⟩,⟨⟨(R Z786 u76 76),Z3990,(R Z786 u76 76),(R Z786 u76 76)⟩,Z1494,Z2422,(R (R Z3104 u108 108) u122 122)⟩,⟨⟨(R (R Z972 u4 4) u28 28),(R Z4076 u27 27),(R (R Z972 u4 4) u28 28),(R (R Z972 u4 4) u28 28)⟩,Z1617,(R (R Z2616 u52 52) u59 59),Z3304⟩,⟨⟨(R u7 Z1122 7),Z4153,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1850 u108 108),Z2755,Z3593⟩⟩,⟨⟨⟨Z453,(R Z3915 u36 36),Z453,Z453⟩,(R Z1373 u75 75),(R (R Z2297 u41 41) u47 47),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u65 Z837 65),Z4008,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1520,Z2481,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z998,(R Z4094 u48 48),Z998,Z998⟩,Z1639,Z2646,Z3320⟩,⟨Z1172,Z1895,Z2785,Z3696⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477428 ok2477428)
