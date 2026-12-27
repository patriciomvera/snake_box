import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s1866941 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3457393) (lf 155653) (lf 155653)) (lf 89464347826477860678582308) (lf 47834058006599) (lf 62129453998121)) (node (node (lf 1187977) (lf 12483354682) (lf 1187977) (lf 1187977)) (lf 1450033) (lf 14832738501) (lf 9445818464107210014928)) (node (node (lf 7896026205551422750854) (lf 138549740404776) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 31339638497305) (lf 1540282755513507910) (lf 3514795)) (node (node (lf 10671579287) (lf 139652607492186) (lf 10671579287) (lf 10671579287)) (lf 4228309039) (lf 1135028616763703500) (lf 3391803))) (node (node (node (lf 1122437) (lf 3383707) (lf 1122437) (lf 1122437)) (lf 58827831894059) (lf 57729259987013) (lf 61030076604459)) (node (node (lf 14161240211) (lf 16912449543) (lf 14161240211) (lf 14161240211)) (lf 12148170899) (lf 14966989007) (lf 1153058409375531192)) (node (node (lf 7969822186296669536392) (lf 116560447045686) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1414164371881811994) (lf 999917328870719638) (lf 3326223)) (node (lf 1335331) (lf 140200551833775) (lf 52232909938719) (lf 3211591))) (node (node (node (lf 79791760605864921497911300) (lf 12214255621) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 90673421238059478307651620) (lf 8560262142083443769540) (lf 139104396091565)) (node (node (lf 117110136283283) (lf 1187940) (lf 117110136283283) (lf 117110136283283)) (lf 103916265447589) (lf 132505178595529) (lf 210015244632158)) (node (node (lf 120409073868947) (lf 16644522042) (lf 120409073868947) (lf 120409073868947)) (lf 4094124077) (lf 136903762043033) (lf 3195163)) (node (lf 55528894275619) (lf 4765294659) (lf 6376071201) (lf 3391829))) (node (node (node (lf 253969) (lf 16107217008) (lf 253969) (lf 253969)) (lf 3154468903) (lf 119860593524939) (lf 16175194287)) (node (node (lf 84022336846697872777953286) (lf 10201415704) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 101717107859607) (lf 1744981) (lf 141304359002353)) (node (node (lf 12684861589) (lf 131955623329876) (lf 12684861589) (lf 12684861589)) (lf 103916399665309) (lf 122610245066955) (lf 3309867)) (node (lf 10846892702916925472774) (lf 46734412128323) (lf 59930162274341) (lf 3408225)))) (node (node (node (node (lf 1204359) (lf 3252619) (lf 1204359) (lf 1204359)) (lf 128104447402149) (lf 113812943986883) (lf 16712016073)) (node (node (lf 1204243) (lf 14228185172) (lf 1204243) (lf 1204243)) (lf 62125695672361) (lf 1695823) (lf 9445818464106941382832)) (node (node (lf 31338296188949) (lf 109963242962996) (lf 31338296188949) (lf 31338296188949)) (lf 136901614297269) (lf 1540282755446259734) (lf 3211529)) (node (node (lf 14966579351) (lf 16912449636) (lf 14966579351) (lf 14966579351)) (lf 8523341855) (lf 1135028616360984732) (lf 3350935))) (node (node (node (lf 73735) (lf 3506559) (lf 73735) (lf 73735)) (lf 102815948431523) (lf 99135754527523827993837576) (lf 62129722712141)) (node (node (lf 46730922074131) (lf 10200743953) (lf 46730922074131) (lf 46730922074131)) (lf 12550824099) (lf 16040714443) (lf 25502392380)) (node (node (lf 50031738724379) (lf 12214681654) (lf 50031738724379) (lf 50031738724379)) (lf 103916399648923) (lf 48934106603545) (lf 3227925)) (node (lf 2886000675) (lf 1144019321196298398) (lf 122610245099727) (lf 3408201))) (node (node (node (lf 7379454313395251101828) (lf 13422362629) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 15906218155) (lf 8560262142083443769480) (lf 138554371571884)) (node (node (lf 117110136348821) (lf 2031633) (lf 117110136348821) (lf 117110136348821)) (lf 846776247694688404) (lf 1080978823360086160) (lf 1720444884026638398)) (node (node (lf 2214830107) (lf 117661166649416) (lf 2214830107) (lf 2214830107)) (lf 33539064504349) (lf 136903761928345) (lf 3227941)) (node (lf 88255274378863047984037892) (lf 581699) (lf 1585318751787155488) (lf 3539285))) (node (node (node (lf 9961593105864873607174) (lf 16912523388) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7449600047) (lf 5167996997) (lf 17114718383)) (node (node (lf 118207768879251) (lf 139648178307096) (lf 118207768879251) (lf 118207768879251)) (lf 828762948696850582) (lf 1531272257522401300) (lf 141304291885296)) (node (node (lf 2214846491) (lf 119861129461846) (lf 2214846491) (lf 2214846491)) (lf 139100905971885) (lf 999920078253867210) (lf 3391797)) (node (lf 100617059377319) (lf 55530505183301) (lf 15637995687) (lf 3514795)))) (node (node (node (node (lf 1597587) (lf 3375485) (lf 1597587) (lf 1597587)) (lf 101716705222821) (lf 14430052551) (lf 136905372803241)) (node (node (lf 1234000593027235859) (lf 819207) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 132503030833321) (lf 7449747535) (lf 141303956185305)) (node (node (lf 84628054252200188107194376) (lf 12080414772) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 136901614280873) (lf 122610110881943) (lf 3244301)) (node (node (lf 2214846489) (lf 16912449642) (lf 2214846489) (lf 2214846489)) (lf 69823216705583) (lf 8523604059) (lf 3473729))) (node (node (node (lf 1122439) (lf 139269) (lf 1122439) (lf 1122439)) (lf 102266259726498) (lf 119310502125765) (lf 68727060930661)) (node (node (lf 46732801155093) (lf 12214255633) (lf 46732801155093) (lf 46732801155093)) (lf 11363464596172608667668) (lf 8781650092566125297862) (lf 141304224653501)) (node (node (lf 10404368998033204142098) (lf 139650191573046) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 105015911211163) (lf 5973385241) (lf 3277079)) (node (lf 11476967587) (lf 4228358177) (lf 140202699612319) (lf 3539273))) (node (node (node (lf 237573) (lf 14362001413) (lf 237573) (lf 237573)) (lf 12684992677) (lf 58829979623499) (lf 62129856929839)) (node (node (lf 7822230220957885309060) (lf 98966247473176) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 11437260579666835849238) (lf 14295916739) (lf 141304358756543)) (node (node (lf 4093878293) (lf 131954818023496) (lf 4093878293) (lf 4093878293)) (lf 4094074925) (lf 1558297154224209946) (lf 3309863)) (node (lf 99517413531813) (lf 13624729795) (lf 193519952724000) (lf 3473751))) (node (node (node (lf 1433759) (lf 10201653272) (lf 1433759) (lf 1433759)) (lf 16040468655) (lf 12249124497688531386436) (lf 13577312605488510992464)) (node (node (lf 100615985488019) (lf 109962437656616) (lf 100615985488019) (lf 100615985488019)) (lf 3825655861) (lf 121510599237781) (lf 3219847)) (node (node (lf 4228112411) (lf 16644751446) (lf 4228112411) (lf 4228112411)) (lf 1135011022429913244) (lf 999919527894007962) (lf 3522869)) (node (lf 11745419427) (lf 117111478853827) (lf 130857454583974) (lf 3457381)))) (node (node (node (node (lf 73733) (lf 3473789) (lf 73733) (lf 73733)) (lf 8560118009301034123400) (lf 7896134315035445444742) (lf 7315742795)) (node (node (lf 10403111059) (lf 16107044871) (lf 10403111059) (lf 10403111059)) (lf 1080961228892078224) (lf 7449731143) (lf 140754200363224)) (node (node (lf 101715094446217) (lf 138550545711156) (lf 101715094446217) (lf 101715094446217)) (lf 1531963) (lf 999917878962176198) (lf 3211535)) (node (node (lf 270365) (lf 139654083887216) (lf 270365) (lf 270365)) (lf 105015911309471) (lf 6376054815) (lf 3178821))) (node (node (node (lf 1122313) (lf 11274616837) (lf 1122313) (lf 1122313)) (lf 7315267629) (lf 119310502125705) (lf 68726792429645)) (node (node (lf 83418980840616371656237060) (lf 14227767313) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (lf 1387141674136010772) (lf 5436448841) (lf 140754468700348)) (node (node (lf 120409073885339) (lf 119859250413626) (lf 120409073885339) (lf 120409073885339)) (lf 846779546229620890) (lf 136903762043093) (lf 3473689)) (node (lf 12013887651) (lf 1441185969645944864) (lf 1004422578034032798) (lf 3391821))) (node (node (node (lf 1417373) (lf 1089636) (lf 1417373) (lf 1417373)) (lf 1433647) (lf 120410416455883) (lf 69826438324271)) (node (node (lf 47830836387863) (lf 116558433779736) (lf 47830836387863) (lf 47830836387863)) (lf 1396149973036613654) (lf 14430134419) (lf 140754602934462)) (node (node (lf 14832345243) (lf 117661971955796) (lf 14832345243) (lf 14832345243)) (lf 8389107741) (lf 122610379350219) (lf 3162411)) (node (lf 810742502202318980) (lf 1613893) (lf 876611) (lf 3391835))) (node (node (node (lf 139273) (lf 12080701492) (lf 139273) (lf 139273)) (lf 12819226791) (lf 15906480331) (lf 13577312604388730732592)) (node (node (lf 6715326495144419672198) (lf 11275108392) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3825655833) (lf 972894631594852500) (lf 3350935)) (node (node (lf 10805829787) (lf 14630600794) (lf 10805829787) (lf 10805829787)) (lf 4228341815) (lf 139103053766861) (lf 3473719)) (node (lf 1384489) (lf 954875284410613892) (lf 1908841) (lf 3309935))))) (node (node (node (node (node (lf 286725) (lf 3482023) (lf 286725) (lf 286725)) (lf 89464347826474012186542088) (lf 47834057990211) (lf 16712081641)) (node (node (lf 1319057) (lf 13422362631) (lf 1319057) (lf 1319057)) (lf 3288719401) (lf 15906480325) (lf 9445818464107210014896)) (node (node (lf 1253401) (lf 139649252048936) (lf 1253401) (lf 1253401)) (lf 3825541145) (lf 12617996333166656798742) (lf 3547567)) (node (node (lf 12819095707) (lf 868452) (lf 12819095707) (lf 12819095707)) (lf 4228309023) (lf 995415378645057692) (lf 3440955))) (node (node (node (lf 1220741) (lf 3408255) (lf 1220741) (lf 1220741)) (lf 58827831861283) (lf 40136939708425) (lf 1941613)) (node (node (lf 7748434236364146507923) (lf 16912539772) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12550856883) (lf 16040730831) (lf 2072701)) (node (node (lf 7969822190145161576584) (lf 117659958689846) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1414163272302936090) (lf 1777753) (lf 3424531)) (node (lf 2617548835) (lf 140200551833759) (lf 69825364451359) (lf 3227975))) (node (node (node (lf 110512261243017) (lf 12214902838) (lf 110512261243017) (lf 110512261243017)) (lf 11879686315) (lf 7969930299079227113608) (lf 138554573168844)) (node (node (lf 99516339658901) (lf 868369) (lf 99516339658901) (lf 99516339658901)) (lf 846777897163571364) (lf 132505178579145) (lf 210015244632126)) (node (node (lf 837756402579759250) (lf 138550948364346) (lf 837756402579759250) (lf 837756402579759250)) (lf 4094124061) (lf 136903762026697) (lf 3244315)) (node (lf 29140078370853) (lf 5033730115) (lf 6376005665) (lf 3424597))) (node (node (node (lf 385041) (lf 2031621) (lf 385041) (lf 385041)) (lf 7449468971) (lf 119860593516738) (lf 140203907735759)) (node (node (lf 84023517438318590189256710) (lf 131951596797976) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 105015642742935) (lf 186922882998340) (lf 141304358969585)) (node (node (lf 14832345237) (lf 16644735060) (lf 14832345237) (lf 14832345237)) (lf 139100906021045) (lf 122610245066907) (lf 3440941)) (node (lf 10846928735012479320070) (lf 55530505150531) (lf 13134568226422339960868) (lf 3440993)))) (node (node (node (node (lf 1335431) (lf 3449251) (lf 1335431) (lf 1335431)) (lf 101716705222823) (lf 118210990497987) (lf 16712016041)) (node (node (lf 1543675923) (lf 14362001415) (lf 1543675923) (lf 1543675923)) (lf 7583703085) (lf 5436465227) (lf 9445818463007429755056)) (node (node (lf 84628054252200188107210772) (lf 116560312827956) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 101717107875993) (lf 122610110882003) (lf 3227913)) (node (node (lf 14966841503) (lf 17046683748) (lf 14966841503) (lf 14966841503)) (lf 34638576148527) (lf 1826911) (lf 3375425))) (node (node (node (lf 188423) (lf 3539327) (lf 188423) (lf 188423)) (lf 102816082649251) (lf 99135754527527676485877768) (lf 62129722712109)) (node (node (lf 46732801122323) (lf 10201735192) (lf 46732801122323) (lf 46732801122323)) (lf 12550824083) (lf 14966972615) (lf 208915598770236)) (node (node (lf 50031738740763) (lf 131953610063926) (lf 50031738740763) (lf 50031738740763)) (lf 103916399583387) (lf 5973401673) (lf 3277077)) (node (lf 319523) (lf 1144019321196232862) (lf 140202699612375) (lf 3424585))) (node (node (node (lf 237585) (lf 13422862408) (lf 237585) (lf 237585)) (lf 11879686309) (lf 8560262142083443753096) (lf 1957999)) (node (node (lf 6641530511650192507012) (lf 16912449553) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 846777897163456660) (lf 1080978823225868432) (lf 1720444884026638398)) (node (node (lf 1946378261) (lf 119860189937736) (lf 1946378261) (lf 1946378261)) (lf 68723570860085) (lf 977398781112287384) (lf 3162407)) (node (lf 95119098552483) (lf 614467) (lf 193520355442720) (lf 3359063))) (node (node (node (lf 1302663) (lf 17046683653) (lf 1302663) (lf 1302663)) (lf 11879702699) (lf 5436448837) (lf 1144046262788145326)) (node (node (lf 100615985504407) (lf 98967321215016) (lf 100615985504407) (lf 100615985504407)) (lf 855785096552431766) (lf 186922681532436) (lf 3162371)) (node (node (lf 2214846487) (lf 14362116182) (lf 2214846487) (lf 2214846487)) (lf 139100905971869) (lf 999920078253867162) (lf 3424565)) (node (lf 11745435815) (lf 55531042054213) (lf 16040648871) (lf 3539297)))) (node (node (node (node (lf 1597603) (lf 3391869) (lf 1597603) (lf 1597603)) (lf 8560118009301034123428) (lf 13893165251) (lf 136904835670185)) (node (node (lf 10134659219) (lf 1106020) (lf 10134659219) (lf 10134659219)) (lf 797232803100295312) (lf 5302214727) (lf 141303956185273)) (node (node (lf 119307280507029) (lf 12080463924) (lf 119307280507029) (lf 119307280507029)) (lf 136901614280857) (lf 119311441649815) (lf 3260685)) (node (node (lf 270367) (lf 17046683754) (lf 270367) (lf 270367)) (lf 69823216705567) (lf 6376087583) (lf 3506497))) (node (node (node (lf 1237127) (lf 1187845) (lf 1237127) (lf 1237127)) (lf 1417261) (lf 128106595147973) (lf 62129722662989)) (node (node (lf 46732801187861) (lf 12215001142) (lf 46732801187861) (lf 46732801187861)) (lf 1387141674337476644) (lf 1712209) (lf 141304224522429)) (node (node (lf 102815008792731) (lf 109963645616186) (lf 102815008792731) (lf 102815008792731)) (lf 855787295844221098) (lf 48933972287513) (lf 3375385)) (node (lf 12013838499) (lf 4094107681) (lf 140202699579599) (lf 3195211))) (node (node (node (lf 368669) (lf 14362386518) (lf 368669) (lf 368669)) (lf 15906218149) (lf 58829979639883) (lf 69826572574799)) (node (node (lf 1237015) (lf 100065759117336) (lf 1237015) (lf 1237015)) (lf 1396149973103861798) (lf 14295916691) (lf 140203773386943)) (node (node (lf 10805813403) (lf 16644636744) (lf 10805813403) (lf 10805813403)) (lf 4094074909) (lf 190221820583962) (lf 3424553)) (node (lf 774711505958748292) (lf 14161600707) (lf 876645) (lf 3490135))) (node (node (node (lf 1695903) (lf 11274616839) (lf 1695903) (lf 1695903)) (lf 11745452199) (lf 14027432139) (lf 13577312605488510992432)) (node (node (lf 118208171532435) (lf 116559507521576) (lf 118208171532435) (lf 118208171532435)) (lf 31339772813353) (lf 121510330671253) (lf 3227907)) (node (node (lf 6375596059) (lf 138552827412566) (lf 6375596059) (lf 6375596059)) (lf 1135011022429847708) (lf 121510733455565) (lf 3359031)) (node (lf 12282290339) (lf 117111747289283) (lf 15570878630) (lf 3506533)))) (node (node (node (node (lf 172037) (lf 3506557) (lf 172037) (lf 172037)) (lf 8560118009301034107016) (lf 1646665) (lf 7315742763)) (node (node (lf 12013723795) (lf 16107233392) (lf 12013723795) (lf 12013723795)) (lf 12282405043) (lf 7449862223) (lf 140754200363192)) (node (node (lf 6789122479188201341064) (lf 139650057355316) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 34638710399003) (lf 999917878962176150) (lf 3244303)) (node (node (lf 270361) (lf 16913465468) (lf 270361) (lf 270361)) (lf 140200551866551) (lf 8523604047) (lf 3227973))) (node (node (node (lf 40134926082057) (lf 11275378728) (lf 40134926082057) (lf 40134926082057)) (lf 4094009381) (lf 128106595147913) (lf 68726792429613)) (node (node (lf 99516071190675) (lf 14362001425) (lf 99516071190675) (lf 99516071190675)) (lf 101716973740181) (lf 7583965261) (lf 139104060407996)) (node (node (lf 102815008776339) (lf 12483067962) (lf 102815008776339) (lf 102815008776339)) (lf 855786745484361882) (lf 119311441764505) (lf 3490073)) (node (lf 801734203301724323) (lf 1441185969377509408) (lf 1144036915530088606) (lf 3457357))) (node (node (node (lf 1679517) (lf 868357) (lf 1679517) (lf 1679517)) (lf 3288719403) (lf 120410282221763) (lf 13503521126143666798638)) (node (node (lf 47832447000599) (lf 117657945423896) (lf 47832447000599) (lf 47832447000599)) (lf 101717107957927) (lf 14698569923) (lf 1153061708313116862)) (node (node (lf 10805813397) (lf 119860995244116) (lf 10805813397) (lf 10805813397)) (lf 68723570810909) (lf 122610379350171) (lf 3195179)) (node (lf 1368103) (lf 42336097181763) (lf 876579) (lf 3440987))) (node (node (node (lf 270353) (lf 12214255623) (lf 270353) (lf 270353)) (lf 16040452263) (lf 14027432133) (lf 132507192107185)) (node (node (lf 7895918115861830975622) (lf 11275157544) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 31339772715033) (lf 990909030104334484) (lf 3416479)) (node (node (lf 10805829783) (lf 131956025983066) (lf 10805829783) (lf 10805829783)) (lf 4228341807) (lf 139103053766813) (lf 3506487)) (node (lf 26940786663461) (lf 954875284611965060) (lf 62129454227529) (lf 3375473))))) (node (node (node (node (node (lf 548883) (lf 3506545) (lf 548883) (lf 548883)) (lf 89464347826477860678582280) (lf 12027628456416746422278) (lf 16175145161)) (node (node (lf 1450129) (lf 13422878792) (lf 1450129) (lf 1450129)) (lf 7583703087) (lf 15906611405) (lf 8892402629997261095088)) (node (node (lf 18143619768341) (lf 100067638165556) (lf 18143619768341) (lf 18143619768341)) (lf 101717107974313) (lf 1540282755513507862) (lf 3383707)) (node (node (lf 14966579355) (lf 16107044964) (lf 14966579355) (lf 14966579355)) (lf 8523341879) (lf 1135028616763703452) (lf 3522875))) (node (node (node (lf 1351813) (lf 3441023) (lf 1351813) (lf 1351813)) (lf 10994736874783114616866) (lf 57729259986953) (lf 62129722712165)) (node (node (lf 1220629) (lf 17046683655) (lf 1220629) (lf 1220629)) (lf 12282388643) (lf 13893198023) (lf 25502392428)) (node (node (lf 7969822190145161560200) (lf 119858981978166) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 105016045559987) (lf 5973401685) (lf 3178773)) (node (lf 2885984291) (lf 860289795624386718) (lf 69825364418639) (lf 3342663))) (node (node (node (lf 6198790635083801870468) (lf 12482723845) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11611234469) (lf 8560226109437932765320) (lf 138554573168812)) (node (node (lf 117108525703317) (lf 1187946) (lf 117108525703317) (lf 117108525703317)) (lf 846777897163571348) (lf 941365585509941392) (lf 210015244501054)) (node (node (lf 981871590655615122) (lf 139650460008506) (lf 981871590655615122) (lf 981871590655615122)) (lf 8389107771) (lf 119311307448473) (lf 3277083)) (node (lf 55528894308389) (lf 565315) (lf 5973352481) (lf 3473749))) (node (node (node (lf 647185) (lf 2031749) (lf 647185) (lf 647185)) (lf 4228243495) (lf 1679437) (lf 140203907735727)) (node (node (lf 84023517546408279781031942) (lf 16644243480) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 855785096552530086) (lf 1531272257522401300) (lf 141304224751857)) (node (node (lf 14832607389) (lf 138552693194836) (lf 14832607389) (lf 14832607389)) (lf 139100906021037) (lf 122610245001371) (lf 3260721)) (node (lf 100616656707747) (lf 55531042021443) (lf 16040927431) (lf 3473761)))) (node (node (node (node (lf 1597575) (lf 3187075) (lf 1597575) (lf 1597575)) (lf 101716168335497) (lf 13490512067) (lf 15638012073)) (node (node (lf 1812111379) (lf 14362402902) (lf 1812111379) (lf 1812111379)) (lf 7583703081) (lf 5436465223) (lf 1728691)) (node (node (lf 84628054252196339615170568) (lf 117659824472116) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 136901614297257) (lf 119311441748167) (lf 3178765)) (node (node (lf 8191210140627843104918) (lf 16107044970) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 34638576148511) (lf 6376087639) (lf 3408193))) (node (node (node (lf 319495) (lf 57349) (lf 319495) (lf 319495)) (lf 95669055742114) (lf 99135754527527676485861384) (lf 68726792478821)) (node (node (lf 29139004497941) (lf 11274616849) (lf 29139004497941) (lf 29139004497941)) (lf 6863008549520194945170) (lf 16040714439) (lf 208915598770236)) (node (node (lf 50031738707987) (lf 16644489270) (lf 50031738707987) (lf 50031738707987)) (lf 105015911276715) (lf 5973401625) (lf 3211543)) (node (lf 352291) (lf 1144019320927797406) (lf 122610245099679) (lf 3457353))) (node (node (node (lf 368657) (lf 14227767301) (lf 368657) (lf 368657)) (lf 12685025453) (lf 1663051) (lf 69826572574827)) (node (node (lf 7822122132367603810436) (lf 17046683665) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1499191) (lf 14430150867) (lf 141304358887647)) (node (node (lf 2214830101) (lf 13422592072) (lf 2214830101) (lf 2214830101)) (lf 68723570860077) (lf 1794139) (lf 3211559)) (node (lf 99517145063587) (lf 13356277955) (lf 193520355377184) (lf 3408215))) (node (node (node (lf 1433735) (lf 17046741118) (lf 1433735) (lf 1433735)) (lf 11879702695) (lf 7315529805) (lf 1974385)) (node (node (lf 118208171548823) (lf 100066832859176) (lf 118208171548823) (lf 118208171548823)) (lf 855784546461073558) (lf 121510330785941) (lf 3187075)) (node (node (lf 4228128799) (lf 14362165334) (lf 4228128799) (lf 4228128799)) (lf 851282596235411612) (lf 999920078253801626) (lf 3473717)) (node (lf 12282306727) (lf 55531042086981) (lf 15973810374) (lf 3391845)))) (node (node (node (node (lf 873787397950718084) (lf 3416479) (lf 873787397950718084) (lf 873787397950718084)) (lf 8560081976655523119240) (lf 14430036163) (lf 7449976939)) (node (node (lf 10403094675) (lf 868359) (lf 10403094675) (lf 10403094675)) (lf 1080961229026328720) (lf 7449731147) (lf 141303956054201)) (node (node (lf 119307280507017) (lf 131953475846196) (lf 119307280507017) (lf 119307280507017)) (lf 136901614182553) (lf 122609976631495) (lf 3326221)) (node (node (lf 2214830105) (lf 16644964464) (lf 2214830105) (lf 2214830105)) (lf 69823216672799) (lf 6376054863) (lf 3522881))) (node (node (node (lf 1368199) (lf 10200743941) (lf 1368199) (lf 1368199)) (lf 3020251173) (lf 110514274869385) (lf 62129722662957)) (node (node (lf 83417800140907063963435012) (lf 12482723857) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1387141674337476628) (lf 5436465225) (lf 140754468831452)) (node (node (lf 120407194837147) (lf 116560715481146) (lf 120407194837147) (lf 120407194837147)) (lf 855787295844221082) (lf 5973286937) (lf 3408153)) (node (lf 11476983971) (lf 1441185969646010416) (lf 140202699579551) (lf 3244363))) (node (node (node (lf 9887797121271134814212) (lf 14630469637) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 15906349229) (lf 58829979607107) (lf 69826572574767)) (node (node (lf 30238247673875) (lf 102264782405656) (lf 30238247673875) (lf 30238247673875)) (lf 1396149973103861782) (lf 14698602707) (lf 140754603065566)) (node (node (lf 10537361557) (lf 138551887888456) (lf 10537361557) (lf 10537361557)) (lf 8389107765) (lf 190221619118106) (lf 3457321)) (node (lf 810740302977712260) (lf 14161633475) (lf 827459) (lf 3539287))) (node (node (node (lf 1695919) (lf 11275395112) (lf 1695919) (lf 1695919)) (lf 12819226795) (lf 13758980293) (lf 13577312605488510795824)) (node (node (lf 118209782145171) (lf 117659019165736) (lf 118209782145171) (lf 118209782145171)) (lf 31339772813337) (lf 990910679573217476) (lf 3260675)) (node (node (lf 6375596055) (lf 139652339056726) (lf 6375596055) (lf 6375596055)) (lf 1135011022027194524) (lf 139103053766869) (lf 3408183)) (node (lf 12282355879) (lf 918844288368394372) (lf 130857454583974) (lf 3342701)))) (node (node (node (node (lf 303109) (lf 3539325) (lf 303109) (lf 303109)) (lf 32438747504683) (lf 44535120453701) (lf 7449960523)) (node (node (lf 14161207443) (lf 2031623) (lf 14161207443) (lf 14161207443)) (lf 12550840499) (lf 14027448523) (lf 140754200232120)) (node (node (lf 7969714099905612644488) (lf 102266795671606) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 34638576050203) (lf 972895731106496662) (lf 3260687)) (node (node (lf 88521290514576) (lf 17047683198) (lf 88521290514576) (lf 88521290514576)) (lf 140200551866543) (lf 8523603999) (lf 3342661))) (node (node (node (lf 79790579942186610048679940) (lf 12080021509) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 7315234853) (lf 128107132035269) (lf 110016382146554406048989228)) (node (node (lf 117108257235091) (lf 14630469649) (lf 117108257235091) (lf 117108257235091)) (lf 103915996995733) (lf 7583965257) (lf 2089087)) (node (node (lf 120407194820755) (lf 12483117114) (lf 120407194820755) (lf 120407194820755)) (lf 1548349) (lf 136903762043081) (lf 3522841)) (node (lf 1351717) (lf 1441184869865881632) (lf 1144036915530023070) (lf 3244369))) (node (node (node (lf 1679533) (lf 1089642) (lf 1679533) (lf 1679533)) (lf 3288719399) (lf 120410416439491) (lf 17114734831)) (node (node (lf 47832446984211) (lf 119856968712216) (lf 47832446984211) (lf 47832446984211)) (lf 101717107957911) (lf 14698569875) (lf 140203706269886)) (node (node (lf 12684894365) (lf 14227898452) (lf 12684894365) (lf 12684894365)) (lf 95509714816837451367415836) (lf 121510733439131) (lf 3244331)) (node (lf 30239321546787) (lf 46734143692867) (lf 7315693637) (lf 3318163))) (node (node (node (lf 401425) (lf 12214919222) (lf 401425) (lf 401425)) (lf 16040583343) (lf 14832771277) (lf 141303419363537)) (node (node (lf 7896026202252887867526) (lf 131952670539816) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 3825639465) (lf 1761367) (lf 3449251)) (node (node (lf 12819112095) (lf 16644784218) (lf 12819112095) (lf 12819112095)) (lf 4228341791) (lf 139103053717709) (lf 3522871)) (node (lf 57727649128485) (lf 1630279) (lf 62129454227497) (lf 3408241))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3539313) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 89464347826477860678565896) (lf 12027664488512300269574) (lf 16175145129)) (node (node (lf 1712273) (lf 14227767303) (lf 1712273) (lf 1712273)) (lf 3288703017) (lf 8707854109071898132676) (lf 9445818464107209818288)) (node (node (lf 48929945346069) (lf 102266661453876) (lf 48929945346069) (lf 48929945346069)) (lf 101717107974297) (lf 1540279456911376406) (lf 3178761)) (node (node (lf 12819095703) (lf 2031716) (lf 12819095703) (lf 12819095703)) (lf 8523341871) (lf 1135028616763637916) (lf 3277117))) (node (node (node (lf 1613957) (lf 3473791) (lf 1613957) (lf 1613957)) (lf 102816082665643) (lf 99135754527527676485877828) (lf 68727060930667)) (node (node (lf 29138736029715) (lf 17046757502) (lf 29138736029715) (lf 29138736029715)) (lf 12282388627) (lf 14966972619) (lf 208915598770236)) (node (node (lf 1269787) (lf 12214632502) (lf 1269787) (lf 1269787)) (lf 105016045559963) (lf 48934106603593) (lf 3195157)) (node (lf 303139) (lf 1144019321196298414) (lf 69825364418591) (lf 3375433))) (node (node (node (lf 7379382255801213173892) (lf 12483338298) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12684992683) (lf 8560262138234951729288) (lf 131957301805228)) (node (node (lf 117110136316053) (lf 16107044881) (lf 117110136316053) (lf 117110136316053)) (lf 828761849185206420) (lf 1080978823360118928) (lf 1720444884026638398)) (node (node (lf 981886983818403986) (lf 116561655005256) (lf 981886983818403986) (lf 981886983818403986)) (lf 33539064504365) (lf 136903762026649) (lf 3178789)) (node (lf 55528894341157) (lf 5033746499) (lf 193520355442768) (lf 3490133))) (node (node (node (lf 647215) (lf 16912449541) (lf 647215) (lf 647215)) (lf 7449468967) (lf 5436448843) (lf 17114718415)) (node (node (lf 100615582834835) (lf 138548666662936) (lf 100615582834835) (lf 100615582834835)) (lf 855785096552530070) (lf 186922882998292) (lf 141304291885304)) (node (node (lf 1302559) (lf 139652204838996) (lf 1302559) (lf 1302559)) (lf 139100906021021) (lf 120410684874907) (lf 3375413)) (node (lf 11342766243) (lf 46734412161093) (lf 16040927399) (lf 3490145)))) (node (node (node (node (lf 1335443) (lf 3219847) (lf 1335443) (lf 1335443)) (lf 128104447402121) (lf 13893181639) (lf 136905372803273)) (node (node (lf 1812127763) (lf 14630469639) (lf 1812127763) (lf 1812127763)) (lf 91882494582086001678942224) (lf 6376005711) (lf 1720498)) (node (node (lf 84628054252200188107210760) (lf 119858847760436) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 136901614297241) (lf 122610110881991) (lf 3195149)) (node (node (lf 1318945) (lf 2031722) (lf 1318945) (lf 1318945)) (lf 69823216705591) (lf 6376087631) (lf 3440961))) (node (node (node (lf 581639) (lf 1105925) (lf 581639) (lf 581639)) (lf 102266259734699) (lf 114912455614661) (lf 68726792478797)) (node (node (lf 46731190542357) (lf 12080021521) (lf 46731190542357) (lf 46731190542357)) (lf 1482805) (lf 16040845519) (lf 208915598770236)) (node (node (lf 10404224882845128286226) (lf 138550679928886) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 105015911276699) (lf 5973385289) (lf 3227927)) (node (lf 11208532131) (lf 4228358193) (lf 140202699612367) (lf 3490121))) (node (node (node (lf 630801) (lf 14228168788) (lf 630801) (lf 630801)) (lf 15906250925) (lf 43435877294147) (lf 62129856929871)) (node (node (lf 7822230220957683957892) (lf 92369177608216) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 34638307581975) (lf 14698586323) (lf 141304358887615)) (node (node (lf 4093911069) (lf 13422641224) (lf 4093911069) (lf 4093911069)) (lf 68723570860061) (lf 190221820584010) (lf 3227943)) (node (lf 99517413499043) (lf 13624713411) (lf 1585318751787155488) (lf 3424599))) (node (node (node (lf 1695879) (lf 10200743943) (lf 1695879) (lf 1695879)) (lf 12819243183) (lf 7315497029) (lf 62129856946225)) (node (node (lf 118209782161559) (lf 102265856147496) (lf 118209782161559) (lf 118209782161559)) (lf 1515577) (lf 121510599237829) (lf 3195139)) (node (node (lf 2080595991) (lf 131955757547606) (lf 2080595991) (lf 2080595991)) (lf 1135011022429913260) (lf 990912328639266970) (lf 3506485)) (node (lf 100617059360931) (lf 97926681079912863791333380) (lf 15973810342) (lf 3424613)))) (node (node (node (node (lf 1089541) (lf 3441021) (lf 1089541) (lf 1089541)) (lf 8560118005452542083208) (lf 14430101703) (lf 61030211084363)) (node (node (lf 12013707411) (lf 1106026) (lf 12013707411) (lf 12013707411)) (lf 1080961229026295952) (lf 6375989319) (lf 136904835801273)) (node (node (lf 119309428007063) (lf 16644472884) (lf 119309428007063) (lf 119309428007063)) (lf 833265998702641304) (lf 122609976533143) (lf 3162383)) (node (node (lf 2214830105) (lf 138554572243056) (lf 2214830105) (lf 2214830105)) (lf 105015911309487) (lf 8523604055) (lf 3547567))) (node (node (node (lf 1630343) (lf 10201636888) (lf 1630343) (lf 1630343)) (lf 3288703013) (lf 119311039013063) (lf 68727060930605)) (node (node (lf 83418980732527781374738436) (lf 13422362641) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1387139475112755220) (lf 7583965263) (lf 140754468831420)) (node (node (lf 120407060603027) (lf 117660227125306) (lf 120407060603027) (lf 120407060603027)) (lf 855787295844155546) (lf 119311441764553) (lf 3424537)) (node (lf 12013854883) (lf 1441185969646010400) (lf 1144036915530088654) (lf 3260747))) (node (node (node (lf 1286289) (lf 819205) (lf 1286289) (lf 1286289)) (lf 8707709976289488486564) (lf 12175328513094859710530) (lf 69826438324303)) (node (node (lf 30238650343447) (lf 109961363914776) (lf 30238650343447) (lf 30238650343447)) (lf 1396146674501730326) (lf 14430134467) (lf 140754603065534)) (node (node (lf 12684861595) (lf 139651399532616) (lf 12684861595) (lf 12684861595)) (lf 8389107757) (lf 122610379350227) (lf 3506473)) (node (lf 810742502000967812) (lf 945866985711370435) (lf 827427) (lf 3359067))) (node (node (node (lf 927837191354318982) (lf 12080021511) (lf 927837191354318982) (lf 927837191354318982)) (lf 16040452267) (lf 14832738507) (lf 13577312605488242360368)) (node (node (lf 118209782210711) (lf 119858042454056) (lf 118209782210711) (lf 118209782210711)) (lf 3825655849) (lf 990910679573217428) (lf 3326211)) (node (node (lf 6375858207) (lf 14630551642) (lf 6375858207) (lf 6375858207)) (lf 1564735) (lf 121510733455517) (lf 3424567)) (node (lf 6715398561535624495238) (lf 954873085387358340) (lf 15973531814) (lf 3285391)))) (node (node (node (node (lf 565253) (lf 3359103) (lf 565253) (lf 565253)) (lf 58827831877675) (lf 48933166964805) (lf 7449960491)) (node (node (lf 12013756563) (lf 2031751) (lf 12013756563) (lf 12013756563)) (lf 12148170915) (lf 14027448519) (lf 136904768684216)) (node (node (lf 7969822190145161576596) (lf 109963377180726) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1414164371881812010) (lf 999917878962077846) (lf 3293455)) (node (node (lf 88521156264080) (lf 139654889193596) (lf 88521156264080) (lf 88521156264080)) (lf 140200551866527) (lf 69825364451415) (lf 3162439))) (node (node (node (lf 79791760533807327459983364) (lf 12080685108) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 7315365933) (lf 128107668906181) (lf 139104396091597)) (node (node (lf 117108525670547) (lf 819217) (lf 117108525670547) (lf 117108525670547)) (lf 99517816152213) (lf 101553901283135817486237712) (lf 69826438225983)) (node (node (lf 120409073901723) (lf 131953878499386) (lf 120409073901723) (lf 120409073901723)) (lf 4094124085) (lf 119311441666201) (lf 3162395)) (node (lf 29139809902627) (lf 1597507) (lf 1144036915261587614) (lf 3375445))) (node (node (node (lf 918828892453732484) (lf 16107044869) (lf 918828892453732484) (lf 918828892453732484)) (lf 7449485359) (lf 113263389532354) (lf 16175194319)) (node (node (lf 47832447049751) (lf 10201366552) (lf 47832447049751) (lf 47832447049751)) (lf 105015777091751) (lf 8043744303020015894674) (lf 141304359002361)) (node (node (lf 14832378013) (lf 14227947604) (lf 14832378013) (lf 14832378013)) (lf 103916399665325) (lf 121510733373595) (lf 3260715)) (node (lf 30239724216359) (lf 55530236715075) (lf 6778560549) (lf 3375457))) (node (node (node (lf 663569) (lf 12482723847) (lf 663569) (lf 663569)) (lf 8781505959783715651750) (lf 15906513101) (lf 141303419363505)) (node (node (lf 7896026205551489900678) (lf 16644374568) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 3825639449) (lf 48934106488855) (lf 3482023)) (node (node (lf 14966595743) (lf 138553095848026) (lf 14966595743) (lf 14966595743)) (lf 8523341883) (lf 139103053717661) (lf 3359035)) (node (lf 89462576903014139050622984) (lf 47833655337027) (lf 57731139051561) (lf 3441009))))))
set_option maxRecDepth 524288 in
private def p1866941 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x26b43b54a5f86ee049c17f8a35067a0c6c42282a30669295e4d687c28003034c0b7819b002e036c420852d00021da617f8303107a20e40f689f88003006400d81110e721bfc3aa87330e0a207c39b86fd0f1e0004418883d0e6a1bec3b4801d056d29060f685ee9063007400c89f90612076c34d85f904062902416c2a307360cd2028c5970d89000609383b70776000443586df10ce295c1a2839b108900060288831000220b436286c30b4a167c12f8a5294bb12b434447418b661bc633386d4859f10442f6401780a205bc000882d002e0b34072872d0de21d04097819b01a6218c1678377063628fc41e8a0705fe28d252cca0d0fbd28d600e801b0032044415887ed0e690b3e431805102de00044168017059a039439686f10e8204c409788510336034c5038a35059e296252dc27900ed2966177801f00360bfc181883d1072271434d85390a7a1844426884910be139425e8a498f86174437e87e2859f28d400f801b05fe0c0c41e8839147e0b3c43586df0da2219c4f88345109a13943e386a90e02206a167c01f00360b3c42685910d8a13944e4c9c9103d28d600f801b0032044439a87370df61bf43b487c10f1e1f8c504883d149228d44e24a49876e0d1443386df10d6290e2c885ca940f034c503885093b7180c34c49c586121a72419c7ed0f1920be24886c08fdb20543b4473b902a1fb2214c64100bd102e3f4873a859f007c00c8539099a27c4507851d0b1617e430983fd0d8a21242148828802f2104428819b01a60b3c41989db06f2211441780170a6a14c4424884d099a27ec20589c50d1d276e42089db05f2218c291801d00321a642fc85351092183c309885f1072080c146875514860eea51cc60f0d31276e42088511472210417c885113b614c4428886310d629644204a078a6a14c45034a39824e0be44318a4910ce295c51c4a49949221ac2988a59909a27c42c58a4f8d8a292e41286fd0eee0b4a51cc2d3076e280e3b989f790421e2a419c85110660b3a39fc80d0e7d276e29186d10a361334298884c9067076c431853513ee212238cc613141d0b3e42082f90336006c00c81110e661c143b982cf06ee0b4c1bb87370dfa1e3c3998705103e05bc501886706ee20cc41780511062000441683b707760d1412e8845025e1d04378871900d212244ed886b09371b1424d86c294071cdc37e878f0e6a1bec3e087330e0a207c00f801b149e218c5018a358a72287e272884c859f1cdc37e87e30f1e1ccc382881f0ee605bc09382cf1472219c51a8a590e6e1bf43c787350df61da4419882f003a006c52b82b1107a0edc1bc8845053a1b5c36c833b04ee287a51aca5902de049c0698051106200044168a57076e0e041bc812f0e821bc438c806910c61b8c42f84b7146a173c2c788549473292c51c8a5990d629361c282d29497292443583850d860eec12f8a4c859f05bc1678a4b10ce1cdc37e878f024e0edc52bc33d06aa0d1441e884514ab0a7419a4a4b8e6e1bf43c787330e0a207c0288831000220b45278a3910d60eec36286c304ba292a529c06902621c64528c80f0e81280e39c86ff0eaa1cd437d8769003a006c34e869914a220e41888a0294a317e400e8019040e0a34301885e947320cc41786d70db216d42d98a38949f0eec12e8a4d149221aa526c0511062000441686c50d86292e24d80690e321bc43a085910261292636f88628933140424c86c0948f1c1440f86c483ff0c340ff8838948b0d8c19a4a438dfe1e42520c1ed107128fe14d830905cd28f61a286a894771bfc3aa4a398cd201da51bc65d0dad28d626a85ab0ad615c429083d108ee129422f4813902a204a519c6fb10261aa2518ca0d0ecd28be29c869e945b14e434e474f861a07b430582e90e9e10544d34a2b803e006c2744a298a721a62513c53d0d3128962c886c49447162c28d4a218b5a148250fc5b30b6a01da50ec64b0bdd1dc63818770943720543b482b694331c043e34a1789d2285615b87c714271fa43b747a98f52284640a87c0941f0c4434f4a0d9042207a505c5ab0a411d3e4178017054e0a9400a40039062000c41681e380d2078c38d88090e9d1dfe382877e9413007400d82b6940f21344248a05882227ea3abc7af0ead280e15b883c885310a43d7c7010f5d280628086cb13ff1f3c40588248f4720243d149fd87fa17ca4fdc4cd0a6e14724fcc29b06120ba24fbc4110c1217ca4fac7450ebf1fdc3af49f386960aca4f0c47713c127c626685390a3527be40f88250e0a1bf43b3878b0eee0ad41db810505a927a625689e893db19a4256807693d7079c30585f293d309f403b49e78dc61b524f2c4790492017a4f1c22b0675278623c86b493bf1a34194856a93bb089c19b49db873e0e7403b49d98cc61b8436a49b19362001a4ebc0a509cd27561cf85b50db9274e0b2833493a305042b547f18dfe1fc24e7c0db05a927364e487ca93971bec3b482b493931c143df49c78af2017a4e2c2a9055600524e1c7190e1f0154378870e93831bb405586eb8dd6001a4dfc00700aa1bac406870c937b20843b949bb871e1b0a4dcc631136f0d5435349b588221462204c409136711741eb49b180d21bbc4078718935f1c6403449ad8dfa205a4d5c1e70be526a6077851c934f07b42f949a5839a0b1a4d1c0c709f126864b1852512e1) (ReplayFast.packedGroup 6 0x2e4e3e08afc9723259c5bccb7912c11bbe37780068f3720243cd4b8f814a0ad25c6c09502aa033a5c5c1b103ad2e260db81b506652e1e40f8672970b010c2a481229707036c46c4b8192ba2dfe2e9895e96fb1f043534b7b881a17b25bcc64d12bd1cce399810e96ef19cc353864590261ff2321c64300ba1912050c0a10d1d1e7e406879e96eb07b41724b738c4a257a5b8c5fd157d2dbe1c7832096db07cc1764b6b80b601643234b69899e15d435c8a8713ef15a412a815713c2017a1d4c187031627c21d3c3a900e20e9a3e5c2f903362b041db89f70f952d9e40b87e30d52053c2e545a78b4e1b125b2c19b02152d8e20c849f095a1a125b0c57f0afa017a5afc05b00ba0db25aec18b07552d6e371869896b314942714b57858e0b0c0b080cc96ab0d1449e4b5388fe13125a8c37905a52d2e3088ab28beb2d2c3fc86e30cba1b844ed86030dae16d428785f514b700d452d4b4f8cca2d361ce86d6969716cc4ec4b49926a24cc5a3c52f157928e629e8a38968b133429c84f69687061c29043d58ad615b41ea845e9683055c2b74717901a1c5a59fc3cf08bd2cf64be854312952cee0118161002d2ce6011802709f52cde03480e10e3a1fdc3984b3587360bb23d4c7a909c52cce36f86d4966318b43524b2f851a19e2596c63107d62cae3528b2994ae138a3e1c80b0f852c9e2968ad4964b0a8c3474b238f9e2ae23f7c80b0fdd2c861e8845e8e6f202c39b4b1f862e1a7a58ecb0d05e22c7257fcb0d15f3205c4058af88f57202c3d545378a6e2bfa58ec81716371ddc16a477d8f2e1df258cc09f02851b86370865d0da92c5e0088013162b0ab43474b13960e1e42588c5350b952b3e2958ace961f079c2f74b0d86aa1aa2585c3fd0a012c264138677160f200c4004427897a109a509c4cd0a311f1e3e38a1305692c161bf86c29607036c17c8ac1070a2b1c16a44df801e004c26f471b8e3601a2580ca590b951f9e3f487e695ff13344da4afd8c4e1a9257dc01102822aaa57cc76b056910a621482b295ef066c5608af30b952bd61a586a895e71bec3ef4af1838a2bbe40e877105652bb6338881f903e20843fd4aeb818e0492574c7c10d512b9e3528ae58f821b02571c29b0d1d2b862e58adf8d522b7640987e095b70c3c09147018e021f9a431c54110c52b6620886090a7a112256bc53115ab066c2e54ad381620ada568c52f159f12f42e34a4f870a293a566c8250eef202c3bb4acb90522b2650c84e28e032a7c3808804958f1f4c3f4877a958b14044e684e28dfb1bf42734ac3851a0812560c0db0a092aee55d82b4957f0a343394abd87d6138a55dc6fb0ecd2ae632686c0956f13740a14ab587fa1112559c3110d352ac60f985f6955f07cc2f941ff833607fa556c45f0ad12aae22f8570944b0dfc5124795876e1c0e38187949553165c3604aa789ce295c3564aa5833600ec1818110935b26b43f74aa386120a6c1614aa1897a19c254fc4bd0cf12a7606d8a9b86f20b5254cc62d0d4d2a5e30186e50d351dce3b988210e652a560ca80ad02151bbe40786ee9387270c0344a93847608dc1de4a9183260e0c1dd4a8f815a0ad2546c0b109d1231619f83b68e1b1c3402a46ed8162139a375c6ed0dd5230605882b48ff323142e988c08cb701a432d871f0fba1fe210fc21f0446154c2a78129025a115422889be95170dfc3634371879e11d41fc436f86e201641b74a89835e0b841634a87899e15aa542c6b90d6e15fc00b47058d522044382881f13752a0e0f68218950319840f885ee94d7105c5354a7f802610542f685f30cc207da53ec48107f129ce5398a7b11e217f44a64a7b8c0217ec47c4a798cc21a2253bc9570bfe262a539ca73130929d64ba853912cd29ce4a885ff11f9271e2bd89c694e3198c260868894df103c2f64a6d8cba17b23d6c8030f5929ae32f85ec946b07cc1744a1f87fa17da503c38f00a1218e189869c90630c4c34d482f83b60ba23e7c6a50f832834408476990ae174c42d47558b2e1d3e1c286c48e73165c028872193fe140237fc80b0f9d1bf64e685008df720843e546f9831e048a000c00110c5123e247882e875f01a437c872080031d3c06d884101a61da4000420986960c820ffc4bd0b9d000e267868e8003281c069874f01b6210400080d90006066c00f801b0032044439987350e721c1437d86ff0fae1f043aa8831107a28d40ff833d10ce1ae4272884d0aea21542c6855283ff0d5451a40039082000c34a819b0032006c08887370dfa1e3c3998705103e07fc51f82e7107a0a8c51a833f108907fe1bb83b700a221ac36f839b10ce0d1442240038336006400d81110e721bfc3aa87370dfa1f8c3c787330e0a207c420801d041220f451a8355067e219c42286e50dbe0a8c42f886b0b2e1b142e78377070e0ebc25b82e7000607fa104c01d003228fc4fc829b06120ddc0ed869f076e17e419e82030586082441c474f90a2034c50f82f9060621043a7883894d30bbc34e4a4994921392533c7c1102a1f8250fc851140e034c00f801b0032066c08887350e6e1bec37e87c10fc6299c4f88a1e94cf162c2e54a6586121a7a503c52d140d298e0a0833a8ea7202c3a94a5f831609e41d5442994c21aa2000c00110c5005e31f84288003066c00b852d01b62104069800106ee28fc52f883c94c3)) (q (ReplayFast.packedGroup 6 0x20f443b88af121e24342928c0714221e0427185530a9e0fac1f2812b025a3024280871d10521b143608391092a2f92604c5d718012fde5c08be117ee224445f898b12d625dc2928c0714221e0427184e70aa6153c1e280b1015604ac2348c0b0a023024607c493181b0fbc3cc879f8f3e1012605c71d10522f0a604c5010a0a124c20e85c70fbe28343628b8507222cda5fdc72f0e352fde5f08bf917f6240c456883910e623d42928c071422138c1f585df11e22fdc30482ef0d35301e4118bc297f72f84603852517f5301e5f08beb17f530164f083d70906120435a4c038c461ad25f5cc030f9a1f8428085c70ed20bf403f848d005e07142ea85d717fe1efc3e4873d0ee2154c2a782b3025204b42338bea97ff175c2ea802f09c6139c1f580ab17fd300e3f6880e980300bc2498bff880a2ff600387a497f728c44ba4bf98ba625e25fbca110fda0adc15985d50bae02cc05583470dd61c345fac3ed09c5250636c89408f6b115c37987b497e7243c2c6890c97e3256c2c6895897df174c2c6896c92832f844ce88ff130e2504518891697db17545f24beb868e26fa5f4c5d308ad28c61bf880f14621b125f3ca51135d2f962eb89b097c726bc3c28456901f0cfc4074be197c216442cb896897c325d42c6898097bf13e41e6851c97bb16cc2da800c97b71284255844897b30de41a283b497af12ec25b89c297ab24f41bc832097a724a4316892697a309dc13d81ba979f07c42fb4bcd8c0a17b25e5c037006614725e4c18901fd2f1e0cd85cc978b2edc5e1c37f0d892f064c9862d13152efe0c28142977b264c5ddc5d313152ede3a7891c97171ee42e984c8912f225c4c6862d13092e161c786c496db12f401d842a8b7701c42df45b78b7601cc2db4b6380de01ac2df4aa783120402453c5fd130d228e14f868e81030b14165829f03a501260408048913f226c47682f9119d226e18182f711a5225e31386311305224e29685ca911b249c42789049113237406d8924910b13e40b184f491030a84269868e90fb03d41734847801e0a84423487995ea21d63528631122121c61a58631109e2984353486d855a00cc01a82ea90d3016c0a14865806e00d42fb486191a20c3c482484f838a27ca425c927061e237a423c0c110870b1c162883f84a2074a410c543102b182434f480f85fa0714159480d86f20bdc1da480b83360c0c1de480994060ed2401c5cd100219e23fbc525154d005643080148fd3214c40447dd909e200a3ecc8430fed1f5e43487e88fa721943ee47bb90da1f623dcc85d0fad1ede42587d28f6720fc3dd4789906e1ee2264c8590f6d021641d87b28063211c3c44021804200c2012c025099101de135808480930084024404580420112023c021008d00fe03c803e807b01e401e404180f2010201fc029007d00f6014803c808300a4020400d801a01da005c00b00ed00260048076802b226c00a4809911a0052401c88900291fde43e80148fd3228c00a47dd913e00523ecc8a700291f5e44b80148fa7221400a47bb90f200523dcc87100291ede44980148f6721d400a478991020052036c06d002901ae0358014806f00dc00a4035806a0052018c031002901be0378014806700cc00a40558f120152003c789000d01a63ee80688e271fdc38946f78fee1bda37ac7f70de91e5e3fb87b68ecb1fdc3b246f390121bca3a4c8090e911cbe404872e8e532024394470b90121c2a3c2c80f0f651d6e407875a8e4f203c3934759901a1d623a5c80d0e95024640580908e2b205438a4781902a1f623b1c8150f011cf641087d68e471e5c3c2471f8f2e1cf238ec7e90fa511c640187bb08e11c563dc847084831d8c12040918e460242034c71f00d11c4e38e806880ab1c5402a47118e22015237bc71300a9001e37b80068deb1bd400346f38de6001a4f7c2f513dd29fe0068a7e96a700dc5b140a1813e028257dc4dd15f52a5617f8a9495130a945444a7d854a2db2522c315170927b614e8a44899700dc4f640e38056038a147c07d051d02de00d80b6839300740e440e580560392070c02b01c1078601681e0880f00bc2034405805e10121f7c01f07dd00fe00c803e807b006401e40b9803602e225fc07f097d010600c8040816b006c05a44c9848a2e2a042c085176d021e0438b52804f009c53e44c7810e132220cc03708310fde01383f6809300c402444c5810e132a14cc0870989032e04384c68047008c06540cd80460332067c023019d0a4e0428292852f021414b419f810a0a62022c0310089020e041819e808f00c402349e9806e27a207cc03301f103ee01980fa81ff00cc07f40fd806603f20fbc03503ed0406019810081a3008c0684295810a0a520ecc02503b10676041819c87f3009c1fc43f5804e0fd21fdc02707f5075e01281d683a700940e941d5804a07525c6c02317192cfe23a8b3e86e3009c1b84bb9839a07441164bb784860a525dac2a316e92ece0cd82ff076d2ec60b28589175f01741ba4bad903e1b0a5d5c4af09421a225d4c68309461a2a5d3c2f5139d2e96159876b90161daa5d1c59f12b52e860c283348e2f1c5c0344b9f849208b21adc35b0d51099e134826705a50e561ca8b9d8b3a1b12056c0ad06b60ad25cdc59f0a012e6631386a695db12f45768aa89003200440187e4972f204c3e64b959572) (ReplayFast.packedGroup 6 0x69409887430e8a1d2437987650dee07241f2828f089e18cc25d871498ff0d2462ec0b3056930fe60388f897cf20ac38188230ec620943b5837f067e0c8418f82b5076a0234098825b17cd015e02b8b68987b003400480348eb70ad40a58320864729443ad8225064602340984c33807610b24fbc37f067e27da5b4c98f0ba6261a59cc1c50bc5015e1c8805712ca24044cf8b390b16165c4b9853913e2034c4c4869d05fa0dfc407833f0ece1fb44de878d05aa2ecc497830f11cd2ce659c8988968320ac38188230ec620943b5837f067e30fa59cca311201015e02b8b8094a7098c52949f7856a0c841da8bb3076e02340a48283016e1ca438d497d8d721ad44fb856a8f6b023461e40578632015c210475d894e2cfa02bc5750d721ad412a831900ae0db2210c5750d721ad412a84cf16722da4210816100be27842b78095177d108612a84cf0aea2ce427b84fb0a86120c1fa805f079e2d021c8cc5d0722246c48b890b0eba242c487842112211d76291852f0d32182448444218b2221dc41e8bc3104a208c41487c30f021f9c27185d50bae174c2a9854f0b8e0fb4096848b0f690e4662e8421072226744b389031316071461988e90a821a6434e82ef061e24c41bc880f067e1fb43c683b5051a180c4cc439198ba10841c8875d178616444ad897d12ee164445e888f10aa166c2ce81c5186623742a0869d05de0c3c4928b0506fe203c19f8767137a1dfc16a8267064217542eb89af011e1bba63ec4150a3931ee1f58c798f86138a619c301142b02c450a8c708ebb1d744be85911462261a3aec75d0b2230623aecc19146230cc415870310461e043b188250ed60dfc19f82fd06420acc18f83b5141204b40df81c3050608943ae854f079631de44886f298eb2b444714c3390561c0c41187810ec620943bb876b06fe0cfc17e8bb3063e0ed41598a0900fa07ec1698c330a8221bc10f4c73897a14d42e3439191ee16441c888fa98e314c4376439190e620e44568bc310461d8c3c085d90bb6087c2a9854f025204b4095845108a61bcc388871b068e0e4418f4c5d98ba31b660a891098bb2ef462e8c6d130628c42c8897898df0f042034c6d91f6317662e8c6b8ba623e262ecbbd18ba1082634c5d31311317662e85910ba625da633c4bd0c9a19c262ecc670bf228a44c388a70bfe254c62e899498cf174c4c3853917861a644138b0718ce18244a64c6793b6261425e864d051a19da62ec60518b931962e98992883f202c40688e9061e24c220ec41f083a171a29dc4cd0a76318e077851a98c30cfc15a4c5f8972171a62ec537140a0b3c25781890b79316e14683b498b303bc1734c57851a202a62ac98d097a253a611c525104a20a43e186ff1845314e53384e298a31f9c2e34c4f8f061f6c10f831e8e6305942c146f58dea1cc2626c50115e62b3a625c5250a56251a624c9ff0d81311e0288bb3188b1c0c4154c43896a270a620c28d05fa0ed261fc2b506422ecc1db8149011a05a461ec131016e1ca43a14c3b871e0b5261cc4ad083130de560892a986b0a3454f47598eb21bac4a0c5d9044910865f085b7063210844a088f91222262c4c38bc3104a20ac3b587770e060dfc17e833f17660acc1da88df03f6151c1698c3390961a724a0cbe1128130c605b86f50e5530be301869a985b151c615c30f0d3925064a08c14985304b44df49419282301a613c4bd085530962a18c1a969301fc03d85ce9283174c5188992884325041bb8b4908422fe649d8beb8ba624f2210c42117d62fbe4b5858d12ed2fae5f58bef12d12fae2c68bf8884310845f5898698471f9c2808c0d0b8d2fae4d0896312e2245c4be8beb11fd10862108c0b98162574292896a98172dfc29185250a5e1a6430489488843302c4ae8989122225ac4bb8b33184a28443c084e709c6153c1e580ab08d2108428086fb0fbe224442b86e1130a260c56885db000f0fbc003879c8843138c27380ab184630343f28b070796192c42b86e1130a260c2ed8619180210843384c258f9a1f842808c238b8e30343df873d0aa6153c09683c910ae1b844c2898315a2176c6004c0d87921234271841d08d63032605cb7f181630862e9896c983f139c27180b107d6236c4a48c1d8a92306e304869898172fe46058c158ba6244a605cbeb180f174c47d4b49982a2f8449a8945108a24ec4838939126e14943628c07104a28443c086ff16922d64273854f08360f940558c0a982b2e045f08c1512d625d447a8a311219305660a8c1997f225da60acc15131614943628825104620a43e186ff0f021f9c27185010792153c2e38469083a303a60ac525182a246c41e86c5104a208c3e186ff0f02138c60bc4e70a0214142a783eb07ca022c6044c1597ca1b145f5890297cb209441187c30dfe1e0451585010a9e124c5ff494192821b645f24c13931230462e9899097cb2f845f28935128a211443f88b51276241c49c89370a4a301c50887811692138c27385530a9e106c1f280b30156302c38e86fb10521f7c36286c10b9605b424a826917ce04ba605cc090a01301e49a8525127222d443f87cd0fc2208c28085050b8e172c36286c1091a05ac13483af0e261e943a28c0b0aa61f6c3e18c06981705ac0478149025d301e49a8b4909c6106c1f2840497ef0c3c34d4be597c22fdc48d890b1222))) (q (q (ReplayFast.packedGroup 6 0x165c48685390d3a0bbc534c37f19290d3e084890b185a151c482838f170a26ec503858b069e24344098a6914c126d6086891682130424496ccaf144a243a084c917125a32b451e881710361f9c29887c3136a172c08484e6936b1f0c4da4cad925a23ac656884f85ee24121a7c6a90d4a0d341a7884e995b234448b837f195a32be4118813147932b602886c5121a162c44e4bfb89aa2fea496c91706fe28f440b881110261f0c50680510d8a24342c58a6111a214c448684d50b1624b264ac34518fb066c1db4a6189aa22742a08a231209041608284e6909f166c2ce88af10ee20f453089af109e1c3a530c659122526d6298858b0b2e243426a892d92222af448488538a7a26d2427c6391221043602b810d19291d6e4298902821b043402b884f05fa1d6a436c4cd01de0b9c15282a718fa21b23adc10d00ae1d6c427c8f706fe0e423adc10d00ae0dfc4728391109e25da1c8c591195904361c8810d1206259c3ad82f3060224c44ce8c2d11d123963b8881d15e91d6e086890310a6015a0bbc1770b2a26ba086c3910a9a015c1bf810d11e61d6c17788ff11ca0bfc46748e58a8e1a723afc00b01091d6e656835b10e622b41a5859d0b362bd440b88110ed61dfc50682b506420c7c361808d14a504363ad875f05de0bcc1808cad0b2e043400c869c821b24b408688e48ebf1d7c1adc34b06b51d7e2a6834b15ea205c408876b0efe28341598347056a0c8418f86c30d8a06fc04682630b3a1d7c098475b92c60bf41a58a61124232941adc35b102e20443b5877f0eb532966528cad8d8a208c655c81315e9329644388b90a9a165c57a8ca912b2204c46c84d50a82288a530c8871172153453080510d8a32940568ca894c320943b5884f12b902b61ad8a61015932a62cd859d06962bd440b88110ed61dfc50682b506420c7c3618ca7814e294a652c2cd0a9a327c2c58ca396821b12650c81b0fce172a4b8c58b0b2e14ec47a44b5896a173a086c58b0b2e14ec4b840198a72151c46d400180360064000810c993f248446c889d12b1326e0df89be9933023c282439180ae0e4464ac90305fa214a464c16d0b95214e57a88170ed6213c4c5439180ae0dfc1c84225893e1a02029c81710221dac3bf8321063e06b430f822500a6070c09880ab05710e461a58af510221dfc5068321063e1b0c362805104c6162c2ce88530722148c29788c911ea23c426a89b49193205c2a6834b05fa098c3b582b3068e32740df875f8e8a1d7c30f822487232bd44088a0d0d8a166c2ce86c306961dfc18f82630642206c3f388170f86204c2a68a2b0b4a0e44456887311910e4617e839091931c4c3a28c98913b13542a08c6287231f0c2d286c50b3a162c361826300a21dac2a682b318fe0d1c15a8c9d037e02c43a18745192a0e443af84d50a820894511851b0bb203bc43d86f290a7166c2ce858b11fe2bd440b876b09c215341a58c9b0a46268429884d5113a232447289af14a232741798852993b31fc15a80ab0261326e57a88170f86227446489af14a2169464cc131192f02cc27345a58156139a24cc5a509310e4644588bb07213256454886f07230e44247c59b091d0e4638b8391135d015e02b8c6c992719344894c91815e0442647c19b11a10f8630282ce87231c341f086ee81d3165c28240578722015c0748901133e323c473830106fe321a50cc76f143214c455e4c8f92020bf4480899b06fe32344078988991b1d9c3f68a0d00a21b144b9858b09aa150428d8a2301de24ba511c77510460b5436280d3144503a602b839101d22ef2643c33f0ec932161bc893098ef1f1c2734c1f8a8230aa5fdc0ef0a7e104428e4b2183e6105c61e40e981d22da24a0c07900fa081a1f0c3e109c5099e133808f0641099e16a826717f6038a429cc631259123e24785c6906f1d0c3a286f30ebe2502074cc3f05fa03a22e0c7e115a103a661f8c7716421fe4646858b0b2e1afc6478c85190e1e0c3c780e90d720cf415983210ede049c50c856b09aa0edc2e08c1e81d30c642bc857b067e2ecc074801710a620dc2a089da991f0c6432586b70d6a0cf45af857b05660db43f6824d0f1a323c074cbb3076a0a340744c8f8c061a0a646cc3f164232144128bc299170fac2f14c838a7a306a590cb21038a2f0c2c585970ff2320c643c85912d613544be857b002e2f9a641c3190d6e2d7c35b86b50af60cf435f85970b16071418c8c870fda1e345d98c82990f1adc35a857b067a071418c82b50162320a4fac13113ea0892074c8e301d225ba641c96b01d2237a590cb210726320a5f3c9850c9a260a590c54d1642166c5f34c7798ee321c5824c8987d61392643c825190b1dac19f82b298ef2c1461f8c770b3616745f3c37f104a1dac63f81c50a9a20ac381833f076e01ec4488be698ef1b04415870318ee0e4c2274c8390561c0c2274347868e32060e182b298ef153461f86c116432094411876310561c0c59041fd8ce207f433a4b218ed631fc504837f067e28c41da82b3056a0c8418f8283050e06fc05581310e861d143af82250bb231da419cb070f891d960588bb30e2b20cc15a40e989aa150428d851901da03a40a18571094a2c82033c37f00ce1b12227c33f051f064c1db4067904a1dac63f882b0e06208c3b1837f067e2f9c1da8321063e0acc15a8067011a) (ReplayFast.packedGroup 6 0xbf43ad43ff95ba17420bbc05312062334452886b00ae267c1ff86e513320cfc17e828d0b8a262c0e2880f0bfa1db43f68b0714761e341038201101a202c1de841f076a00e4132893111d2063c0cc85c3113219e44ba86330c6a1c3c0bb45c592061b944cc828d05fa0cfc466886b1316071440785fd0eda1d9c3f68b0714761bec3c682070402203440583bd083e0ed401c81db126223a40c7819906ee2264175897501a614142e2852b0cf200fc31986350e161c4229dc7030fd50ffe029899c86b70ffc28040ad8116038a033c4cf0aea13da029cb6900ce0d2c02988ad10e602b44798af5102e20443b5877f141a0dfc1c88321063e1b14028849b0d8623dc0b982630b1623d44d78a51193a038417888cf113a23b2056c05300ce2da41bf80ad0d8a01442c588f513e2034c1ad88cf12e22c74476435b85fe3254655878c815b0d2c411881311f22a6447d4079897a23c2029c06706962da429d837f072201e40568af5102e204440e87770efe283438183210d8a014424d86c302e6162c389805300fa20343d340ad80f20e444ad82fd16820d6c3628051194a162c37c4079869602b4180839100f2328a389c02b005a223c437888b05b2227443d405390221dfc18f826300d21c4c3b0874500a502b647287b480f30c0403c80ad0722221c65447b5860223023d3c8bd115222c444e88ba8df3327c4ad4079917202c429880788a77019c1a584e10a7616442ce837f0df20bf41ad8af5102e20443b5877f056a1ed419046f98df22bd23acc4cd099e2f8237cc301103a1c0c64a453b89c20dfc1c888ff0d890ea657a8add0b8d0d2603f8bd6821b1bec3d3406796d20434456887306fe0cfc1d488f300ce162c2c8859b0b2e23dc47a84d501c2233c2a0889d0a3623b406982f114460b543f687630efa31fc1a4882b0d85038617f8c8680cf0cfc1bf8873107222b436288230ec61e0418f806711ee087c47d406786fe1b1441587031976233c19f88230ec60c7c190882510e620e4456854d01c223d4033854105de0bc4476889d01de2fec2d680490242048c0ad819c80cf0cfc1bf86c510461d8c18f882b0e0620943b582b3089e08d403340e18dfe1dac19f85250a02326428283c902de06b437786f30e5a1d0c07082f119390ea65b4810d12020c641d4858b0b22165c47b88f5099e15d429c89f10ad613dc0c0809918de03140a143a989c2043402b8b6912020dfc37288fd10e620ec41c83190d8a2094411882910561dac37f87e70e0632ec4678547106e23dc3ac88ed061e231c02488f1097a1be447a84cd0a7621b4077851d075232da3acc33f06fe1d8c190812d02520c7c1788a4f05660ad413081a9046a1d62463c30f102920de41587031976233c2a3833f06fe208c3b18321024e133c2ba83238ade15ac3ae84f4821b2da402b810d0646304a1a3c609059d0c8e3728837118e0dfc19f82fd051a0ed43c7878d0f161dac3b18a0d056a0acc1a383210d8a1b0c24d814b037e05cc2c886550c9a223c45e8323135d231e4bd85911462261241bc54d125a231c412882310561d8c3818ca7106d22660778541024520562a4881490bf03bc2a08ada906f1dac4b0889910be0dfc19f82fd089e0ed415a82b306420c7c1a38283011a06fc41b8c9c918f15344638bc30b3a0dfc19f82fd051a1b0c1da86550c9a1e3c3c6876b0ec60d1c15a82b306420c7c046814b037e27d2463c54d12c2226446388e306fe0cfc17e86c500a21b0c24d858b12de135444e85411256288c3f6876318fe0d22496c30106fe24b43b58c87101e2572496c78f19750436270892d021a2284433897f0b220dfc19f82fd0d8a2094411882b0ed61d8c38182b3056a0d1c18f832119760ed40df8129025a0a0c3ac46f98a5614142e780d30df104362708b6900ae1b940868c27104a208c415876b0e063234653c37f18830cfc6204c8d8ec6226442f837f067e0bf41db83b5056a0acc190831f068e0664141808d037e1d6605b87590e49309e086805716d21b94613837f067e0bf414686c5076a162c2c88be10f1e23744f887770a76034c16a8924984f28944bd410d80ae2da408689f790561c0c65d410d86021b941bf86c50d86126c2c8859d111e22f44bd833f1976309c32a878f0e261dac3a2810d056a029c098492d96d213842a6837f125a23fc46588a1099e138436280510936162c2ce89730a7227c40698ca711ce14ec49782f305aa288c64689bd0ec61e2c4fb4ca78d8a167424d86c3119622842a68301067e32ec613878f0f1a1dac3b1810d056a329c18f492d86fe2da42a684e10632330447f84cf0aea1b14028858b003215a454384f709ea31bc06280bd125933062ba854d09c223fc61386c5024e162c5434cbf879a10cc1fa4cb1996215a265ec4dd054e1a3a600c3cb180132ee1bf8cb9867e2eca65bc4ab0b7923fe17e8b40914f229c47f4cb58252154a659cc6f0add32c60c2856e995f0a943474cad83ea17da637c155012a008a613c33f17660c84547c7630f19294e01d842b18de10b2014c02f0052309c44149b582aa0254496c143069f0f3c23a807308bd0d2615a8321063e02ac0b98a52821b0d24547407980fe01ec03c85d102221cdc3f141098f8631c202bc057021a246c4968057195e043402b891b136a0424485834f11a228f440e87031786)) (q (ReplayFast.packedGroup 6 0x1bfc68a4da786b21aa26d2c3e709c5355e1428d569b470eb40da833a8df7136c34744998df6283424c49d189ba27426d0c3450d4d367e1ab83b49b3b0e144e74d9b851a0ef26ccc2c701262d5a6cbc141067136561aa82b49657189c5954d9384ca0eda6c8c19b1601363e0a0856e9b1b1f345604d8b971207da6c4c1250246024c0804d8786ee1b126c2c0c709ed360e3088d81861a1a6a6bfc363053a0cca6bec379101a2a3e547831e9aef0b1c16181611aed35ee14e82c31af30d7c1b0805e9aef095402f47d985520aac3ec4d758c16283a6b9c311062601126b8c4cd0a7213d26b7c48502ca017a6b6c29d19452fb63c0854f0aa61b1424a8171011a09a45f64d6b8d721ad41b380168c0f181c6b4c1eb0bdd22ce459800b001200343ec4d678a6e28140c480f8803f007c00e85e29acb17bc2f6840d03e600da6b1c0c10192051242ec4cf10ba2a1a3cbc5250166357453384e68e8b115c3cb8744915722ac005800d00121e226b0c2f105a5357e25d8d469abb06642e54d5b8d1a0b94174818701f535660b080229aaf0a2c4e14c9d8782140242cc8591939327e42c8c9e942f216450b497d90b225f2590c859164130f642c8c3c80db21640364b6390b22d8a035c85900d500ce42c803280df2164037403590b200d25e5c859179500de42c803690cb21644324b6190b22d825abc85916ad2a1642c8a84802f216400b49c790b2271a4f2c85913c9017e42c805e9aab1e641f74d5382ca056419b4d5189060fd26a7c59f0d8115162a2811c9a9b055c0a14d4b82b205126a4c2c505920c440e94d478b2e171a24bc507092e14126a2c0db0215350e058884e91cb23944f94d41830203ea69fc59f157134f63038a409a7716b428d4c27984e205a69cc0f705d920be069882e9a6f167c2824d3589aa1a3a699c5cb1a632b745864d2f8712270a696c59f0d8934ae2c685049463182c5184d298bd61482693c26f052934961da8d238d4e0996409878c84bb099412e83b49a432b1c2834d1f87ba26fa68ec6e313b5346e2948ac09a331b944ed4d17941a1d5268ac8250ea9344e14684bd0ced32061a88c809a230d441598237846e0ed2687c6070bdd343636f83749a171c3c3964d098f1a341e4098b0c9a0b09f41d64d0386aa0e141788825105634063b587770e060acc16981fb19ff0d541da4cfd845a0ce267dc2f10706037c16a4c9b8386326a62ec35318b923161788379118905ee0bd810099f3182c34f4cf786aa02c42988c7699eb09dc19d47c780e208b2376c0b10a521f1c3764cf38c621aba644c533191128660588a1899e32be43534cef83ee17da676c6570e2d33ae26784fa99d31644362855306ee049c19a47878dee1e1a464c59911912e764de82d695b702c456d444f8b161b721bec37d089d0e4e1c98b9c829f0eec0a783b4829b33a41db814d09cd33a60a884e699cf16345674ce590261a9450885dd09c5338e0c58185066d33863d7879299bf17b42f9866103ed3376076819c99b717542eb86ea9433071450c82b699b3150466bc3150d393356146880c957714a40588abb15812c0e2948b0299a707141468cd1974a1e3c1da4ccf824a04840bd819c999b29645674ccb8a4a33260cd86ed198f299c2e54cc58bde17dc661c6090831330637f8500996f184c34f49cd8a4a2b044e68c7099571a340ce817902fe15aa5f2c75517ca308a654c5d30f712176253856e8a7714ec1db485990b2174c42e4ca7954e046c0bfc17f033932962cb8bc48c7718ec1ab86ae9947031c162464980b601643244c9f86d20dac02f4c9d884215d435c86b506ca0d9c241805e951b14a45464c9381b623a24e5c9cb0ee9323619a8247067531f652a833904ea2e7a613c35505fa2fee0e28ba497af1cec3fe4b6786b206541de4b41861227e41728093073203ea58ec39b06652c2618482e495b70d2c63b4a998b66199c36e4a61830203e2529c2d504ca0b5a518c1ed061a085a50bc00b001a00ca4e0c3eb131125c62e988de909f071442749418dfe141a496c10f122f1c7c3ea48ff90221cf42a747238e462072460c2ff118122ee46f889d8ba6238244cc92710db174c494484f87d6285a41dc98d106f174c4c247b59282071445f47138c9a1b0a384c9c10e190fb61f68633167105de4078976807f05dc48d88eb007e1c4c1bf87090b1616442cb890f121a28f440e88130e061d84468889d109e2982384c37f0e121b123d3c6030d3d1d861818a688e13208c409834512222a6448946798a6a294a144c2890cf118de3f18b6718be1c321a6c34d0c6e1a9a082c6ff0f860414282405795ba1a9201fc177123623ac02b89190e261b9448a837f051a00fc2c585910b2e243c48684d510a6242430084bd0e122c2436147098dca077e48a8c93123500fe475828d06fe1b144138b07007e077c177837f051a1b1441587030eb6234440a8908807f0dfc3628827160e23ac146803f03bf180425e8c930ced00fe1bf86c510561c0c475828d0776064c1da834106861d6c4688827160e20943a988af10ee20f448487610f4e19dc25d8bd70e1e1c2401f820503be218440a47a78bfa24423b0c8af10ee20f447586550ca626bc1a489110e1e17f431986788eb70c0c0cd83ba8e2705dc48b45c5879e11d41fa45c398de13ea20fc37f18f905de029890302ee) (ReplayFast.packedGroup 6 0x18241fb4ec59d8a149429688d89d8b256429888da9d8725644b78b2b12d93b0675f84591cae1aea75fc56d1d7b0c9c35d4ebb8b5e1bc42d780130d9e3aec2b484cf07f20fdc23d843309613aee154800306e13ae614e8c6e9d6f09e41d64a6d83020264080438d8c0629b21c5c38b071a26ba75ac1910b9605d40874eb386d2190435b4eb1899e217459f856e9c2707347094e179c2e0eea614c129185139f62088e7c9d5f09e40fb4ead9d1e17b2755c37108893aa629b8a050b6a16cc50b4b2987d62ca2753c2a7054a2e2a123c18505460cec5d0824704593a961328c4096db239c5b68996846f16d42d98ea503ea08dc1528e8f0bed08de0fa82ed046e145c5e74ea5854e00240fa8e249d470d2c6df8ea18e460c8274fc2a500d53a761d083a300193a6e27c888500453a66306840d134d3a5e3068e4a9d2b0e8c07882ec9c97199c7254e9387463a4607582ea9a1f19746874e8f882a00da746c0f71ced08de69c82ed1c4a39dc11b80329a730e8c69c4c9186aa0eda11bc4150bed081e11b8287040d06560ca8c909d1703d426c85208f77136426b87ba9d131a24340824f05251d1e2da80f7074601c453e85eb0e8e148426c806a860b0a6c1828b7496ef0a345bb4e8785360c1473a40e581160392742c345192a28cc3c64e8382c60332740c219042e092c14a4e7f96ae033402c81d29cfb18342f84e7b893e106273cc1f507420b9273bc6670cd2285a5eec04902451d1e5ee84d70a41098608d8153033908d61cd86dc8347068c13082350e8d33b60db81b30429196632c8cec9ceb07b4174474783c21d1c0e44e73902e2c32738c30f061a0112509c539142539be30985431cdb0c3434f4e6b8a86183c5ad4e6987d6314c7004e678742388a732c28d0eb5398e0e682c29cc31ae435a863f193d397e4b68e5d8ba625aa61cc5ef187217ca72dc6690dad396619c81830289395e1b38e5586ca017a11dc451138508de11d82369ca70bdc0ee8a4c9ca3051402f818306ca393e11483329adf1b5c36c8277095e00223fcc7f91add35ce3fc8d729aef1fe46bb4d7b8ff235ea6b5c7f91ad521663fc8858993f1fe464f497d8ff225f2210c7f908412c863fc8b2080171fe400540098ff20022006c7f900192f763fc8bdc96c31fe45b04b3b8ff22cea542c7f91509005e3fc8016938f1fe44e344cb8ff2132a4f2c7f913c901163fc8044808f1fe402349e98ff227a202fc7f900bd352e19c83330306352a726c6050cbe392e20785f09c931fe461e8009001a002c01b85f09c8f1fe42bb857300bd328e063815d02be328c34684f69c8b1fe464f86b704a60b22721c3851331081614682050ea61e3c6e14e4189b203e26bcc7f91af138fe0b283729c7b095412982ca9c7709946d04e398ff2182422284410a9201123afc7f9001a1d7a6f1c7f905d217cc6f185ee9c6f19143384e3589aa15c450585691c6705646fa4e31812603e25d0c18b174138be2f985ed04f607da716c2a7001e27e41848093108538ae2b9856e9c530e1436447278e4e1cb2713c60b0bdd389607a82ec9c4719a436e4df5830237d23a5c18b030615aa3a3c74b0e8d0a2e1ab828b0769388614082188cc7198c36a4e1f8a4e2cb270ec13d14fa01aa70dc6a51c331f043a74e1783260d2270ac7c11b41384e0f382169c2307d42f74e0f95ca2cc2706c18b0bde17b42558a5a9c173684704c7c11785196e506873d0d8a1b042a78269092a196a703c62d122538162e989109c0711dc22f4e018a4a16342e34dff85e22a6a6fec93b038a23ba446c88d11d937ee17882fd11d937e62b8856902b2050a6fbc0590b1137d604c81429be7241446889071be30be41bc8c949bdf2c3448844278bf60fac2978426942f1fe40048a16893b11cc2b8856902b211f42c44473893a11cc0654ded86e215c42b48159090216226f5c18f148933262988cc883d307a41724de981620bfc5b2416182c20dd26f3c2f10a4a036c058819b139e1dcc08549cb9396273a6f2c7f90016003400487d69bc7061c4f44de1808608626cec27b187b1fe461e4a1986022862029c2af00a521f617c8d9c8b0b0a9c43e45818b02016c2c24cd385fa334a3e5c52d0f95041629481049bbf0abc01f40538d7a014a5a0c2a316812aee17a8aba97bf13445ef4c8185fa32021f6c5fd07d9317e2978c5e98130f2c60446078cc2181a58ec2a31639298604c8a6094df29bc6ee4d41813235026eec7f900120034005886494b71fe452d4c3d801630f26edc965133e03a44b9482f871e0b4a101c7370ea6043c41782029bb30d546ebc2f10565351e52c8d469bab13343474dd38a1a1a626e8c6970239373e2cb8ab89b9b0a8c1cd82e49b970a6c077830705d1319e3008c669b93137c3474dc7869633c26e2c0b105ea0ad26e1c34519a92bbe1aa8aee9b8310644d54dbf86961a9a6dec3851ac136ee0db81f69b7306c40e9478786c61aea1aec78706b9282e26a8a0a83cb0794172444f86ee113c2e545e18bfe00ec181819b051a12f42e787e30fca1d4c3d58b07040e30cc2f08a9e80af015c2e54db78a8e1e9a6dac5970a022e5c3524239847208fc1de4db388da174225ac59b096936c60ec81ba99ef0bfc67b4b0985362c22074c52501d136be31a870c975b19345d68b709b5b0a0c38b4dab8f9e36a62c8874e9a2b)))) (q (q (q (ReplayFast.packedGroup 6 0xb0c18980cc96331a342b78cb1163138267048a3c89ff13fc2714f8f947a1f045824f8d8d520d1458689069f170d141aa8906973b2e743df4f8981d6285a7c3c6a90d4a2d543138a3d127d3e16753868e9f0724f44c888fb0ec223827c0c37f12653dfe271895e9efb30f450b82ea9ef724fc02989149ef324f40298912900b026401947af8f5e2012642cc851289288626a8a209eef06240c0856c9e772c1479d4f7582a62c627b9c56b0ade16bc59f4f7192da2b044704f6f91b2315c47941ef8d1a07bc1764bd18d1a2f447804f6d86f224aa7b5c37912413da62f18f678ce63d9614688f890cb37745e788649ec7024c0194f61927626ec4934f5f839606ea57ac93f15ea245274fc2a71d3d3d560e882c2869f0d3c7588f5509ed3d761a78eb109ee16c47704f5b870a24727acc5691eaa15ba7abc96d1e9601427aac1851dc13d4e0fa82ec82f70494423817b02413d461bf893a9e9f17141fa84810ad13d361bf89429e970dfc49e4f478aea009a771c00902850d3e2b4834f1dc53bae21e86a916622d521b8c3711dd6136c79083cd079e004c5b48f25001a2c94677868f095e3d1a7a4c60907f53d1e1978570864b0e7414b83249e7b0a7479e4325864a1a3a7a2c27504de095a67ec397054633f27a1c39d0b5e00327a0c59712d93cfe34782ab05522f2a790c18b1e413cf615481d49e370a7478d432d9252189c4954325865a0c9412b4f3b955224da79cca031cc91c8e1a2872315e93cde63988d89e6b00fc4a24f3392ce246c66488e89e6329645684f2f831616a452d800d04fa17da796caf510eb21d448a4f2b85920b0c18380cc9e4f058c0b282c89e3f2bf449e4f1d963215c2760c59715cd1c8e391831e887b28f449d437196d23c7421e8481197e0dc42778ec10aea180c1d583a70dd201cc34e866b05be17da78ec43d090232fc7924eeb887a120477583f49d833b040c586d30b5616bc2198f1e9d830dc4267843d1d8200441e78f1c9d830dc42678f21087a3b0479383a50d1e3ca615282a700dd3c9e7908b3f00123c7678e85709e4301cc0c18b3f0ae13b0621e83710aee133c03a8071167e15c4050814286e310f41b88ec1004e004426d8f1d0ae23c840c583ab1e4b09f4791c2790bed3c860c586d30b5e3c7e52d85f69e3b05640c181429e3735e41644ee3899e15a42b585c51dc23b8a78cc9d1087e15a26c7c4dd1b1d3c5e5a285390126147278ac5210a3215045304f138cd63772788c0c1017e0dbc12b805e9e1f24dc029890c8003000441a4eff9326189c4cc4ef9867e0c823e9c075074910f63e9843d1d620cbc0014ef7801a2e2a21fcb3f079e01ba21ec7d31df2133c21e86bb1d621ad4770815700ce050c21f809f0b8a15a436883ab00ea34d42df4ed985360b1a6fecdfd120d319e2f18869929a260c47c8c6713091a1e267856d1dc213da21ec8690fa63be41d583a71db210f434344338866258a343c0750b7e1ba42c58b690a722714616860b18263bdc01f8bea887b3be443483ab04fa09bc03a843d0d0e180c3734ef79276262c47c88df1dee2f0a77cc0731df13b663e984cf00ea2cfc2b44963879a1062434c7d3099e258c758818310d216bc3698a5b1db23bfc1e685f69dff01b475fc09f0d1d3af648a8911121223ac2f088d0887b10f423d829890d31f4c75881831dc2133c2b48475079e3b8c1fa47d390d20dc43e98ebf0d6a1b444b18eff09b63af42b74f0d83aa095a77fc37107ee10fc77f84d509ba2d8a77fc56f028226765e58b628fa73bfc43483711dce3b044b187d3133a3c34763800d095e33be3058cee9e1b1f4c15186fb1d8d26761b8856909b63b1a3e9cf0d06e20ddc4ce89d10ad2136c3e94f0d86e23b9c7858ed9801a00245c5486992c63bfc1b88ee71d820eac1b88f0b10d23b62785c5af0ad23c2626d84dd00dd3b6676c856d14b61b4c2fb4869801a002443483f89e0f00fc5fc4f058ba624ea4cec58b133a1b144118813130e263c598899a9dc302547704f03813203ec77081249e03136c26e806c9dff09e413e8ec10bed3bf644b86a69df7250c48c880f12013bbe1fb83fb002221a21b9c05b00ba0dca760c433079a0fda4b1c9631d823bba77ac3551221258e4b18ef91dea002a77cc18b03062cfc2b64ef7988a1d82776c8971dda262277ac27d00e23bbc009800f1d62050c02d83f508662f3a779c22b03753bc61ce839f00153bbe0098eeb07ed3bb64c88625132d3bae3048b689dd31c0c7324ee78316060c2b64edb87460e84005496392c63b6c772c07300ea0eaa770c15502853b6e76d84cf12c601cc00785af0ad2217422c814302aa3b84771c43f09ed3b8600983f49dbf0484091815b019d3b7649f891501c2238a76dc96300ea01cc1b8800f00260fe402d814307563b662d7856c92c7258c76bc60316d1398e1888e629dab0c4416149638552000c4b14ed3933e165c4b94ed18b2e25aa765c9990b2e25ba4b1c96300263b1a764c97516b2259a4b1c9631d83133c75dc2a90d1d2bb63268aec92c73aec1ec83711d921354760858b13423b2c4b14ecf92223b3667b88de9d970ddc7654ec187b23aec1b88ec909aa3b044cd89a106ee3b0c766859717793b262b4856f0b520c9c35d899b1d92258a766c9a112c63b2e27187bf141a1b145de4ec993422654595898e9d8f) (ReplayFast.packedGroup 6 0x252203dc07f00f617420f2c2a503c93f56037845e9ecf28f44994d2f85563d9a1c3c3871a5d01f603d807d07751d7e004875e9fa7327c35d4d9f8b3616744d78da70e1d0d761438d9e851f1c3c1ae828f135d36e61228db89a5f369c6974fd181a6043a7e7c0c119d53f364c68c550ce13f2e49f89bb12552dde1a28b769f8f039c01949a3899e268a2e1cfc71c8e170a7bfc4cf01923dfa7e4c34b063d196632c870c9f8f391c5434fc588be363a5cbcb9716193f0e2d786629f7b0cbc22e85709f6b0d944e34f9587320e5c0054d978556365a3e7c7cf0d853dfe72384fa9ed3136c2b585690272116c02f4f678282274464683350ae2391c0b284770b111026204806e9e7b1a3419d47d985461f62766cc8d1c8d37de22e800c97ab01746fb43719ce626421a7c25106e908161a7848116d218241fa8013002208147a485751c8e15dc267860b0b8a180c1b883d90bf215c40938f3d1bea050c0388ecd0db21b7411886930c96179c175829717a91ebe3d78c3297ab304c7768f87102e206440887ef160e1dfc44c8f69037a095c19e8bd50ba63d9c4c24ecd96d218241a784811e9215dc26785c5040a15c479e8df507ea00440a1807100e6004c65f8a130aea0dc4301860b0c1219ac7664f3d96d20d3c2408f49099e18242e282050ae20fd400985751c8e13cc65f860b0c060dc41ec85f9164a3cf43f98eed19de3d743338bbd1ee63dee3528c129ee7205c40c87ef160e350c4344f5d89b6003409f85709e6f3b447634f2b8b2e256276bc37f19093636346855d19192bb625e8946954f2c3448947f39e360a741228fb4879f15c41e78c8d055610fa102cb690c1208141a7855789020fea16ecf37128d081610285ab069e156c2ab837109de391c16e83f11f2a32341e782ab13390b761a7857509de2da410285ad0b563b5c2ab858b09020f642fc8cbf07ea1474008868f0c161ba416e443391fa265c4c2893f122a238c0e2830111c90b7634e82dd01f20c4c7e1420596d20d3c1b88aed040a271c36f86b706ca3bbc7ca420596d20d3c2408f4915da16bc21985b106e22da476b834f0ab6155c2c5848107b217e4277857709e6182430583f500920044006868f0cd217dc656817f03b609cc553811d0fe608146c68f870ba6226440e88fb131a24f43818dc29b1b25544808973132e3d744734205927623e44c4894d130a249c46f889b007608123f9ceed053a0cdc19e87f31a8636323f9c7f30fe21f9c40c86af1e5536364c4894d12d6249c46f86af0a562d8e4098d8c95db2da41a7848115da15d47a44aed96d20d3c2408f490b760d3c2408cbf1dae2da42ab85f91c8e2d8c00983f10c163af46778fc715c62bb27aec52b0bc13cae4aa8973159e265a5b1c34f0ab60dc47ca83cf191a0aac5b14f0f84ee09cc2fb4eef8b5e16c472d800c93bb0d944ee44758fce2b3a1e7c2a904520cea1a7c4750022136c1e78329069e15a2766c5f915da28fc6774c67861e3dda591cfc912310ca635d856f19621a3c1948d4c869f11d45b484db00220dc4591834f0b5e16c400686091ee62efc02d83fb1eba1a4472d434f96463b5c23a8b69069e319c1e784db0c1201c4777856e98cf162c75e834f1d9a182c2fc801300223f1430483d918263bb41fd8bbd1f262bb402d805d05360c240e98f2b18ce0cf435388170f863dfc55c88369d9b16a42d6800c869f0f3c26d8011069d2bb67768f35007e3c3c7bc8f7b15da24ca75ec4af0cd50d3e2b78cb11eb20d3c5df8d4d0d2e01643058bbd01023e7a591c475079e136c2b7813919623b5c2c58b6906e205fc59185af0b5600347de860b079a0f643048eed0bf23e4c02486691cb617dc34886930d1e07d46c4829d1d7a3b347e4c95512ca24044c48a1911cd3b364db88170fde350c766895c964711d426d8ed70b162da43058eed07b217e4347829d177a20ec6098b231a861fc440c86a496472c8c4c14fc7964a3f161e6801319dd2aee4b0896f12562aec4714fc39f7e3f067218bbc9f7f3bb441288230fde204c6a189891f7e26126a1cd4318293efe4c18fa312213ef61e683f300be182c79ec2270d1e0ca479e825704e209b42fb4d438ba62ce447d4527929e23ec4b6891312be23846a185270a52235a7a8cf510ba63d2a7ddc5d31efd3ee61bc893a9f6f242c0e288f29cab1aec1f98e549f6b35e41994e438d8a393c55c8e429d8f1d3c4934e4f8e9e24a24efc91512de258449589cd11c511d67638f9508ea393c4ef868e9f671b8c5a74e4f9f2a3b1c23a875d0ade0ca434744759d8e3e541b88fb31e3211d41548e4e9f671d746588fb305522e24199822b1f5a002a7d9c75d1b1e2e2a23ac5690ad611d409c805e9f630e144944faf827e0cea5c3cab90c9a2e1a7d6c4ab095e17da779c2a91de63eae0f8800a9f5308a40dd4fa785523e92763cb69099e3b1a7d2c06d00de01ac7894e439c8624aa761cec312e53e8e1aa8b989b3726346cd88fa9f430a740e681e71de73bcc0054f9f807e3c147bc4f9d899e3d6427b4c67904a208c41387ef10262c1c77e8c67067a06f41614f779eee03ea2ddc0750b753e6e7bc8bf90ba6014c4884f9983ea0b927b4c5e31ed226127cbc92b188223b24dac4cf1eb226d47584f9596d218242e283f507ee016c24084cf16321a3a7c9cc4b129214bc4ac4f918592)) (q (ReplayFast.packedGroup 6 0xb52860c9271252189449550bf925224ac45988eca17b2c1c3bc432986521aec22d8e56a177094c0ec50b984aa0dd285bca5b05d1292e52586c297732ee46dc47958b2e1b144e484e686b30e141ca874f135e367c387881d03320d643ca50b58a4a42ce4c589271da22bdc46f4d9ba002366a806d00d132d1fde3fb8988a1630e6c0f250af8c8a2dc2856c00f0af6271c0e78f90970f25744b0896712be2eb44794b358b623fd2459c28d170d1f6661e800d142e22cc3ec8b34a1570d441a44381991a08b2142c381050a0eea854c2a305c938a62cb8e28a14f16c4852c39f0db10ffe1ff89b6a14719cc58983bc951b355c38183ba832f065c2e5403d87d61f0c3d58a8d09d210b4055803d19b61c1a7dac6b51f6a1ada810c39d1de20e7c0069020a1431524820c61320811f761ce87dca13f0aac5d08c8d02c2028a84ec60f0a921a7a84dc071027e15ac2b8847717622f5419c845f002608b284cc95912ca24844b38755212f1f04586477383360be454e87731a894256494908f11c1424e18886130d35424646f8927211f2b045638a9ca11b2b745684ca183363282834c61120d1422e46088dea1131a24043c0870d05421e49e89430c4e015a842c6e30cca1b5a3dbc009001a002c3db4c3185e2375c15a81c11861420e2a5869c9b03184c6c05063867e230440788ce8e931b9430890628573004400982ac83931c3438886eb0e9202ac15a82b905fa0722734c5251cd12eb63128bac828f003c0a345e18a6a17826adc4d51ab53e9e1558fa6846f0e8411b42478316091a797c4151e5d42063348e109d2b0a9c74a4e25854e38927b9c6130a9241a2147c07d051d2fb600d8bec9ca329cc7b942619dc20982721c6bd1c851d9617f876490130bc440444438042110a0a3ce51028d3c0e0c08f02846f19a411b424780e2091a722c05d1c89403e2928d5e98fb0a7463e49b584fa403a204cf0908111fce02e87f289e713cc4da4de98a6237a283fc0131c5d38d62d58e34994b0c646524f1789a63c5a7a1c18b1e85398e14f8e629c57133c7154b2183ea2c8276bc3191dad3f5e2ba8fd69eeb05e47ba47f984aa1fe283ec59920f7064c2e5507987462aaa7c0cf811212038446b5077921232ec46b4c379d8a25bc4718ecb186d41d64ac88d9153a24823e5c96f11c63b2c3e5892aa0e711e4323507186fe3b72837c5410d3d406680c891aa0db261448a88e312a2286447e502fa05e262a835c68b17520a62581c597160540f681e890c940732e45018ba6990f24844828c8711a52e0e5c1895894d328f41328a68a07f259c48d903f133d272e05882f5139541a618a86a0a0cf0bc417c88d0a0cb14940cd80db05f22a743ba877b1422102c38e8b59021e141c1ec80391569418e18a869aa0c323641bf8cbb188a014282fc3490ba141763e986dca0b70de446950599ed6248446c82f912b2248446c9057992a41565018a9ca0a70c4c34f505186121a6a54ec2f91539413e1fe84b308814136316895ea0972574485896110e223ca824c81d0e0637c2823c2f1144527d682182c5058e0dcc4fa504584a2017a6adc29b09ba136c6ad900916ad410e04a81550199410618a869e8727066c1bf878f0fc6209420f83bb091e17441c98b0506820d0c12f84b91385275e4eb82c4a07f33dc474503d926e256407088daa02f2d7c12a86469ff323f449f89151ff20bf480b503b92221894489503992222dc44754edd9dba258281bc69d0236152a81ac01109ba40142b850338af2271c64f82530d6d40c63818f6ea05f246c4ab8903143223a2816c93b1222262c4ae88df06fe0382815c3eb205312f4813c0b103362922615c5491855014e49d891100a6262a71ecee7156d33861298e3d19c20b0a812c95f01d225b2759c6e51d66271c7304ce1812e0332404c8091ac12db64cb828d11ce2db4670880aa047190c10250218012132280fc93f11fa245480ec1c505fa239280dc3eb12a13d364a18965133e239c48c8f4d01c140664b389750dda23a280bc96f12c21bb4471501580d601bc0368aaa888700dc03784429ec33d844c5501380fe2b9a808c3eb12ad403e1d18d9d142e27e271bce370d4940364b787f712c13fbe0048feea01706f40528ed8972726144c1896b1726373a0bdc0c70626151c0bd5009835e00d2803c01101f138ce2b48e330ae13a861a28da106f23a82802c4a908bd400e4b689cf11c140060cd88e09fff258448a8de911c53ff65b586ba8fa701cc3e9445d80e6004422e81430ae127d6128815700bd096e1da83b704b605a44fa4ffb9242241463888d29e8b3d141d24ff9867e2452796c4ad09520f5c0374f1f9e5a3c7c57a4de58db209f46f24ff782fa061c0914ff5873e01ac697c4dd1a5d3fce23b8570950f2a1c7708cea9fe32cc44b94fef801600342644ecd8ab63b327f6c01108bd3fae6758843058e073c7234aab9dc600345554fe987421b5a6f2c3a31bc93f9e6d0893a9eff01647bf4f679ece25527f2c973147a24da3eec39f1de2003400487dc9fc715d426786b90d6a0d8c64f848308f23d646754fe189ee3f5c6378eb09fbf050403744438196110a7eece3d1c8d3f6e0ad815d05893f6646a8a3d11cd3ea61548fa884eb09d419a4ab78ad22adc2b64a858aea2a1435a80171676055c7588cea9faf133c27a407f8b2e) (ReplayFast.packedGroup 6 0x3d021a7c03d177a304c5c986431dda278c1fb89d100de3e9c2ef8e7b094a121c2b6813900be08a4199833d069e1aa47d4881103ce07cc5068e511c861ac403f86bf07d62e1a2efcbbd18262e4c77689eb17a229cc35881df136e205c72887ef0ba6177c4af8b919916253a358ceed14e61ac46098b9320262e041f583851f7e1b0a4f1c07500e6136c6fb8568858300f44e88fa700de0fdc4f18e7b094a431c2b682c106c60d9673190fe858301cc5b5819d07fa2e34160860b0bd201241b286b90d221a4c09290a91a8d1ac64918597217d0b0688581db03ce2e240f9833d0d621a6c1778bbd1f260b040ef8b9112de3b2c28089ff1c852e465c88c671f62334c47d4b919da2293c49349e393a200f403789eb13c60d8c87f49e3807a01cc4e88fa700de2f4408089e313d6012467a85e7095215b409c8b8d033a0d945c886b886cb0d941958db099eb00f403989d11f4e01bc5e8810113c627ac02485f703b62e2419e8e5706ce11640ce80cf096211fc35a8691023a149c55d889f205e319e32682c097a307cc5588a7d05ca12a463349e393a200f403789eb00920fdc039910b221a17b455781db171215b432584a302020d8c1b390c7171a0674358903705de2ef4160c227203221b2113ced1219900f601e8d2f044e0b04304824f081a3e9c7d2868f1f5e157467a866a858300f41138d2f1f263bb45de8c130d4a2e4c4088a0d0582106426d8b250d1e390c14e8ecb00fe2cb421342c1977a304c77686a5102228345c9824f0c160b0426d8b250d1e390c14e807f1ca20fac213d09912150b067d38fa50d1e3e842ae89e30cd5089e01e8d2f0dd2089c304869b049e10347d38fa50d1e3ebc3358bd11e7a43dc09c833305820d3a127c5f30bda09ec3354227844e10641e884db0ad1089e263803d0c8634bc374822709b63da4592868f0ad6016414e8cab027e29b45c6800d049e012483f8d471ba240da127c60b03d617ca113cfa71f4a0fdc3478fa10cd63cf487b8bd10272159c1998487208900f601e8de1138e3634592868f1f4e089c304840d20fd089e6f089c71b1a1a3c7d382a90af615e457d803d1cae43fc0678b2500920fec21387a90bd217941e88f5d0ae201c41138a6d033a09fc12786b717231a4408e8d468f53271c6c683d70abe2774390c66b19dd109e6f089c71b1a1a3c7d3803d164a41fc1fe8f930e422e4441d84270c9a2eea213c94f13060fac3d48426a0330e1452547219f26397c44c872118ca446a6f0c03d13a2378430491090d1a136c7d28faf0cd643dc5e8833306ca35fc0ec4faf8bde07c40da8faf1c9137864e8803d098e378434684db08320fdc7d28fa10cd63cf487b8bd10ace431c6bf90ba9f4317dc43281b51f5d378602489d1164a1a3c4be856b22120a74348813914da1a4c06781211a8d149e44f85269a8f227c2938f930ba642ca01ec03d0c1637844e38d8d0d1e3e9c2068d470be607ac7ae4de19c5200f430589d122121a3426d8fa513d6079c1fe85ef0c9619ac03890f717a209c47d08333037a378419e8ec508720bbc55d911321da4064390890d142a236a876c9231262241449488d321da373a88ac96b13161c84493511392b2259c390892095773b2c55d89148e43165c39050b3a16625aa21cc69f08720862884c68f0ad215ac8898fa69c530c345da403d8c1644542bc89c707f63634592868f05520aac14e9109007a351e4e383d10abe17b44ee866a807b182c0fc8f5d07ae07ac1fe85ef0c963e4c01e896f1d962664390892a807b3e4c44c911b007a25644b38aed1a8e38a201ecf930ba6244c4b6885b007944762e989268e431c84714403d912a264c4a78c551c5217ec01e8824a23725744b5898b1da2308c7145119884e253a88bc96b13163b4428051158c16274488784db0ad215ac889c3d1027e44462f98d9d0bd9443e305841913d64422886c4a9094a17b26c5c579138e395c6c68b251b15442e2f784ad0be5442620c80350be5378630983151bc107a618681e8a20f010c18a8edea20b410c19c5103933e26244cb8901175a2642531c2ab14c5149e2938982a20335e419387f908f215b287fc29d14aa0ccc09c81411b723e425becb7d0d8943f61c28bd2a1f70a4c121824d066543e612981d69e7b43dc79e856a939725d449889cb123543de4e8822b044e3da403649cb939623a287ac2f115fd42be497892b11da42bc3574af580e6426a43cc87915e9270e42d88951186270a569c857112222fc4e142f585ea2b4a879c53d196d42de077830f216e3162878c61121b509d613a833894670cf451950ef8d161a0413882929f6b1b947da8d6b0af6005a876c109104943ae35290e9961a2a9c3168910a1cf1b946c150e5a1ca251c29888d6a1cb14bc29a88d8a1c7234c67b890488f724bc5868904888f1124223847b019543860cd88cea0df0c4c83750df870a0b5220fc41f11a1437630990db862a41ba86cc8d905f224827c0cf811265435e861890a987b30f474050d5861a32da817d02f12cd434e11683369c0715c4701856a8f5f26344a788e111f631541f587af1a2543468008c550b9d13162b484b10af21312867c98d129e23842f088faa19b29cc4c28983129a23e455c881f1a2507a6151839703d1432e3128b70a1930bc417b88eaa18f1aec2438e56a18b40ec48a50c385e2))) (q (q (ReplayFast.packedGroup 6 0x440a0e6c5d3129d01fe0a0832f13a100f603f8603007a089c54081cd00e6442c0f983ac839b01fc301822715020aa40098fb5007a0ddc18c83fb1f2a04fc39084d5084e0a3c20c81cd0aba35e41af910108ca130c14982870bd61a12143c33d055e06842f7864b050d1576154800f067206c47c8805b1e4e0f520e6c00f062207345ce428f855e0aa40d08603063217b44f585f30c9606d419c833d1af21194143cbbd0d862094411882910561bfc40987e70e061aa4769897310ce232c450892f1202376c1608d5d0a020bdc1da80dd05060a1c147870d08061baa213c227007a3e5403f8fb50552180c1fd872109aa04fc1bb8375067206d42f985ef07fa192c5de86c31046204c21390eb05830b044b24427977a43ac5e8437597620f54198c05b175d0b062928972844f01fc3018abb044e197c88685ed0ae2104c7ef422780fe3ed401e860307f6061c1cc813f06ee0f3c3908571055601ac1e885ed20fe28843258427177a397c11385231896441c76242278d86278c4118ce5182104365ea8589045a05946cb407f821a0dd403f807500e600f41bb83ad03e6272c885860b0c12089c26a8f931dda2ef45c38c1317261a9440b88110f86283427183eb0581089e15483cf0ad215c45ea83311b61043601e837505521a3c69a807f00ea01cc1bb83ad03e6442c305860913961f2c19883270aba06ec35c86bb0d26094c174864701a611fc113864b09620ff45c38bbd17ce174c251810d2049089e5de82270d86209437f85d320491f2e3e5856c939712a42528ab08f970aa42bc89c71cae08a6114833886eb00f403f8f0917121a3c7de806e865f3fcc57d407f86ea1f2c304860b007a0cbc1548013001e0ddc2628eed177a304c4e584d51f2610645c98b8710ca17dc09f81b506720cf43548b7d102e01fc3e183eb1f75272e1548013079e1c8477981d900ba2f5455647cb807a0cbc7ca82a900260dd41bb83fb027e1ba439084d50d321a6c17784c5049e17bc20c81e7036a152419c8eed22060cf435387cb1022207450687031b361c4c62d89028e430f3c84d432f865e11de26d84dd1f490cbe01e8477065e1a3a23bc3cf007a272c26283750ae215ac23b8bd51762117c67e83d11e461c824e5c375007a0fec12789cb1577136c26e8a6c939704fc1e78af50ae20f447d343fba222296c4f485ee86eb00f41bb8b8906ea004c1548f951a6a13141fd860b0c12012420c88650bee04fc0c3817d03b606d419c8b87067a0d9c1b18e57019e15e42b689e10d2204742938abb113e319c4e543fb807a13142f78a5b027e0fea262c27d0cd50fee01e8375055234d47ca837703b6079c0da8339067a0d8c1fd8999123624c4262890286eb2e241ba8d1589b63e921bacb8906ea1a3c592832f0ae23e941e88f250e412e2626e87a985561a3a1baca6d09b61a3c197857107a2093a01ec03d0c060dd426a8a6b1d761ea21bac03d1f6a34bc301837500e601d432f910b14de17b4209806f0552079c0f98b89067a0ff430190fb16a6188c5de8f9317a21aa440b88110f861bfc506911719ea36d427183eb129133d64ac87551241322e7c984e697a33b4c4b9892f1a2a14023fbc7f712d50dd67da8d2f0c061ea400982a91502002c09f8c8d066a0cec0d881b50be610641ba805b02ca0f521bac37516122e74189808381fa020c0c64b9da13a2d5a3d4cfb51a5e180c53684db13661ea41e88f5d0ae2198409c85ef0b1209b4242847d0d0929b601a80370be526ce2b4856b027e44441e880368f533ed45ea86030be617b401a86611b3a136c116813f079e177e5d883368947263488c89828813103c71c43f9882626ca1e7c29d0d1d0d3e4b68ec113210b064a489511b9e253a01ec03d09aa0b046978ded07f23aec5ea8fa51d1e0f5c23b85891aa63c3c11642c1807a0fe426a82c1082e146429e834e8583271c2bc84d5164a34d457d82a91f4e0b0474783cf0f52093a1fcc4d513a215ac160c68f164a0aa47478f14807b00f403a8073058218242078a6f09460fe42ef8d2f0812004c4f580271c7110267848ded0811177e1fc803d00ea01cc16086092216076c886840f0af6271c6c5819d1b1a38a44f5868f0ae229b4155829d148a102476283d90bbe259c4ba893111d2138c83380db1739177e2ef85d313c725744b58ed118463cda2efc95f12da3ec449489131bce23821fcc03d00ea01cc160860914de128c325910b03b6103c4e889e31f4e01bc5e88b8913d60cf471c83d907f2120c2ef87870dd21a6441885231916259c4cc89931656267a645ceed1d861ac48578eed070a440c2cb8b7c8d6342d44ae45df977a0fee1fd886d0ba6177c48943fb87f6249a2efc98d1f6223ec262c28d10110fee76890c9149d0b067c9803d05820d3c6978eed177a304c3528b93102228341fd8413006e3e9c347855d066a0cec5d881b51612390c765807f165a2dfa1fdc34f18263bb43528819160e34bc03a807307f6136c6fb8ded07ad0fee7d3806f0d1e27ac2ae8a73067606d42fb864b06cb174c7e6434f80ea01cc2bc89c707f6363434782a905563e9c79684131bee1312160c03d13a2278c7d3806f07ee0b04321834f0bbe39ec25284871af20d922efcbbd1826190c77689eb17a229cc87f833d1af21aa422c8487103220442598b07141a390c76586710c9a) (ReplayFast.packedGroup 6 0x96a4d1c547099e361406383131fba151c18989a3040a1a7a501c943125e0de45014ca98a861c62645c8e3125625bc49f8c67a0aa37c25c4c817103a1dac3818b891be5316e67f8df29407250c49788e71232280c4b94c4d8a561dca5e8cbd11823205c40e876b0e0636546f94bd19b4226dc48346d3874a1b4c0c18b171c052f3e46f892712761dcc4b54b99913e415a5c6c8591fad2e261aa82b296fb133c2ba8fe30d7221646ac84fa96f7150c3098698966b0a340cd90a2963f16bc378410d8c060432540c2a10d1d298e20c91108fef07b41868de316e91c86326896d1c3e253a23bd10d07a244421bac72104090d9673f884286c324dc49a891d1a362352193c5710ad2056422e4101807a040403985b1073e04fc85386dd0dbe1b8c3258d2f064e004c154868f066a0cec26a833d06ea06c40da83611612020c574831308320b1c2f980a50bf22e0477687f70663322c3e28b0706c90c9e09f839f0b6201c40398b350702136c14e856b06ea2f548694101807a040430186e31f663f0c086c65d1c91040601e8101059a0a8c1cd8477064e00440a0810d14c60cd42d78d6f0fb21b7c73c8309066111de1cd8a7d03e639dc6e685ef0d261b5a193c03d02020e6c15182cd064e2df42d787d91cf21a4c72d432782020b3401e8a810b5e42043ec4101807a0c9c2d585af08ee18242ef8b890201277e48089550bc2239a2efc013001610643348bce820300f419385ab020211dc304860b009216bc2c58ef7073a3c0472d86df0d221a4c1e78edf13be149e59185df0a4d2bd6479894712ba178446c45df8bbe174c77a45df9732205c3b585d30abb109c4884477807a0c9c2d785df08ee00241ce855c95d30c4c40a4439862210e22efc2a900163bc43348fae88ef00f419385af0bbe1b7c23b839d1cb5177e01e83270b562dec08085af08ee19a41ce8f0100da17b436b83d10bde09dc1e781eb0092177c57a8ae88bbf177c2b74af582722e3457a817f163d2dee01e83270b5e0cbc23bc00d14d90cbe3348b7b00d90c9e01e8afb021a11dc2fc860b0c1201245be82a90016199c3788b330dba1a44349868f1dda0ddc26a81011f260c9c5d889ad02462d5c0d781b10bee0ce41fe833d065e2db44c2898311f2237c7b28b9904ca1d6a197c32f16fd26b67ed819c865f00f433382a916ae06f40d781b10bee0ce41fe833d16da0cbc4d686ae9763012476f8bb0864f012409c8327033a048c82182c517632c8c29385d31d9e25725bec10d007a2bec5be8ef6972332a47f74b7d807a199c784806f07f22ccc6f6410d807a2bec00784dd0282274400485710cce1164599810c95f70e7471144779502002c01e86670bda105c5378f9307fa1b741bb910b036a06bc0f38b3305523bb457d8b7d06720cf45c88313058e029423b87f712b911de776900d14e611dc4798aed12ca33cc5d7c645165d11de64587c50f5a11da5c8ca731dda2d5c1778b6d0d5e205c40e87c30e062e742718b91130a2e867b283b4973b3dbc4b04b91970e406a5b6c90116da25525c3c6a5165a20744788ee911ad2df609c83271f212bee540800b007a199c2f684170202442c0f38a6f009206d4599910d0de20aa45748afb02722e3457a819d163f1a5408d4afb8ada2ec419c4af582722e340ce811c95d3152c58f4a81807a288653689e307f6388c00649e38cce104c2f647b9873a3bc400680090f72174c81049e183ea17c2198c33117623f124eec77721851f2e4f08d8e8acb3aec2b1c07100d60aac1c043299502002a160cae90d81089e6dc8338807b00f42c582270c063ed4115832905522a0400585ad027e062c0c48ba106763ebc53e833d036a192c2f983fd177a1b0441188130d520b045e8447b870a24ba194c2270c062aec1e78fb5007a0ca4038813f144229b423d83d119622f545d8822d19c511ee01e82270652091c7da860315760f3c2c585ed0be6192c0ed8bbd0d8220944118777102611ec8758dbd12310ca6301822b07f60ca453680090abb09dc53143298c0608ac0088aac845712ac25785ec844f00f42ae8b89044e004c154868f1a6a158c1158071031619ac7d78cc31f41089e5c48d15044e157401e858b164a0ca403885ad0cd61f2c677860907fa15923e5c227164a00f42ae83290b5a2e24035858b049e0ff420685659f2615944ba8999189a255a2b2ce4313c620943d584778ba6128c4af4329807a2e245568fa51e2616fc7478f2f1e1e0ca44ee8337138e11dc72b43299712156c2b2832907ae1c862418f4888ef116c2b742278aba00f4113868d09b613542b18477045601c40c5833b036a19ac662422b801608ac19d83fb04fa182420c8bce88ef11dc113cebb007a1f2c30583cf0b162c9411387211dfa3bd457a89151236244c48288eb070a2eb257ac2270e423bb44db4aad8b7e3a3c8884a218312062c84f47cb8aba00f412787cb00e216ec13b83fb14c63a3a3e5c55d007a162c7898247177a390c41188130f950e061c0833a8f973bb47bd427184e209b42f74721902228347e0427784e609dc2f7455d807a01d47d684ab095e17b4305855d0d1e2c946dd455d80ea01cc3468f090ac607cc6d144c392d6249c5d388de88cb25d448d8931174e23a2213d08b12b90cbe2e98b90844f267c113892e851f2544326894e850f2f9c4c54227870a)) (q (ReplayFast.packedGroup 6 0xc4434c8e9b0da20aac7664325862e0aec060835f04ea1d7a118c5b10b5e1a5434b808509964442042cb4d1c9100a614e8f1b06be091419c4015802a1edc26785c5010a13bc65880290ad216bc4b182310d36108481142318d224442014c4cf002a17143db808509de32c42a380471d763c64785832512c600a2042c69d0d3e1b7c8114029899e3aec2e284ef1b1e1d7c334839d00da3bbc34885ec802b00543db8031099e08c401489df010a182c67c869b0a4615dc36f8eed0b862a1c338c64b16da24bc4b989551312250c47384bd0bf62a7485e867096db3bac40c881b103a2c1c3f3870316da12f433885d10bf6066c46f4b6d923e235c6f88932950f1b740c18e030ae222161e885ec810b1edc0148231002a00c42678a870d3e3f5c27a888509f23bb42e18573014a0214497897312aa250c62688e6810b3bac40c881d160e1c0c3db8a730062277c267889f010a37cc4238bcf16da30f603886dd0306380c2b8801307a233ba5e7c5df155637e480a86691c460f447914a878462005401884cf0a462a1c27d80a5179e174c494896d127a1dcc4704a87802a1edc014857700e200c44ef82310aea13c477685c3150e1a4436a864b182619ce5398eeb10322c1c3394a878b862a1c617c92f12e624044a188e706f2304682a8e64950f170c7768a731dd620645838a871fd636ec2f78b6d8c9601e63388abf00f12a1e40c8b070c863bb414b8d851aa6004c32588ab883217b22bbc03113be133c54385770ae622aa4efc66720b922ae55586691c461b543ecc69107f51ede3718c2e805308c402385af0b620c942c58015006229cc0148fd71dda170c05fc1d51dd6206440d881d160e1f9c3818cff051a2a7c48f8dc3126500a611880470b5e16c419285df0b16005405f8f7f108e2efc3af806d00521b7c7f140298cd209642918031099e1edc3488e5b04f217dc1e880288f6f133c23b80298ade391c1198a730b86227c01481d593be2622014ceeb102e206c39b87ab0fce000401485cb0b8e064c0cc8348817f148c2d785b10bbe162c01884cf03aa2c54008800908321edc2108e5b06de190c7a280be8f6f19a42918031099e1b7c348836f0c8617c4139826d04ae02fe72384fb014a02fc2e1cc8b132d02fe776889f179e277c8678c111b423e8c4834015802a16bc2d880bf1f66043205fc231002a170c02385af0b620c9426783cf00622f242d885af099e1edc15581410012028c13a8669073a02fc36b8c8d1a191ede2678ebb03aa148c2d8858b0ebe19a41ce8e5b00da1b7c34884770bda09dc13883fd0f6e32cc27d47b78c863bb45398e4704ae0cf45b686af10361f9c86887b715aa238a3dbc5d3129a31cc46f475f8b6216bc2c58cc51fde22ac3af8d8d0f6d170e267869d09ea1b4476682ab053a3a6a192c60b0d361b8c3668c3d01ff07ac7134015802a00d632e89e6802b00c411880470fb200d426783cf099e3aec01885c313661b7c07f8014846300c42678547046233e444285b1009205fc6c440158dbe190c02c81d5064a3bb457d86dd0c96199c6098cad001a0c9c00a49b395f6133c58f90a70db23bc403f8ef6806b2bec267860b0d361b7c3718e8103ce03fc01a8cf313c615dc4d940ff899e004415581411fea03fc4e884f1014533ce510839f195b04fc04147d98462133c1e784cf0f531ea474d478986aa33c2118c031099e151c4d187a719f23f5c27c8eed009202941188ff70dba192c6098cc3064f354c3fe8813136e21d2118c15b1b1100c601884cf046217143c483270b5e16c44b187d900b615cc7158f9d1dc61a546c547d987ea33143348cac864f171412d8f4f064e3a7434786d905b61a4c2f9423186120c3418784cf195e1f641188695163e362c679858b0b62331400488ab0ebe1edc7f7810d1b1933ce6c58b1f099e170c36c805d00b241e2118c4cf195e07547eb84f509f23a6c2b98c6f054e024c11885af0b6200241d08f52846300442678e03206a01d44f38231052e190c78847d986120c3c166839b054633cc34a8b1f214e362c3ec4cf3899e3f5c27a8e9b1d9a34ba018c4cf19e62c9465780310b8a13cc68a84ef0ad232c47858d9d1b47258c8884d158f4e1a7c03390228063133c6798b25008e32bc68a80310b5e16c46ce869b0da21b347088f7c9b3b16c42d7858b0c16180c3488d8b198a22ac3af87b71fde00246c6c5e10029362e1d08e5a8063133c6578e6700621a6c36f86e30c8626d414b8ae31b0b0dbc2e18d6f84623c3267eccfd1bf1354e53986739f9a19cc2e98f64936b07b474040318c16180c3488b1f0db2108436a8e9d1db60e8c4da8de5001200c268ac4cf197a2b8c74d4cf3899e151c61689a30f4e33e434f86df1dda190c10284f5110a13e42b980a5017a1e24679858b18263c7c40b881b0ed61f9c68a893f130a245440788fc9a2b33fc68a8d47921a2b3c4844d1585fa021267fc8f5159e23c2679ce6719e61b741d18df9155633f66fb89cb1fa933ce73386670bce3a4c5554789899e2c92264cd4105d902166e389b71276309c4774031802a021426487890f6600c4181887099c70bf446745c3899e170a662c5af0b620032661c92b122a32461aa90f495f30d544db82f115f1096e1e68f4e82b706740ad815f09ed082625e87e10ba106961aa8c911f9208240cc81a5011a) (q (ReplayFast.packedGroup 6 0x16bc0428e0300da18241fd406d80e23b8403a86691c461b5459989e70742177c0d983bd00da0124349809f04c2210c29385c2900f204c7758c128b6311cc755407d80fa355c3878341076916be00885f709b60f446fc41fd83fa33142d885af0012002e0058b908f2300ac59b46718d222f7230fca3d125d07f60fe866516d242143018e0c8b5724d482c896483fb20ec2d58b69002a07f440381010b16187c4f28ae91d8a1e443388871136325ac2fe88f490e321c42fe909090e3233c84788ec8ce32da40fe8671100d1e462fc893b11aa17f40cd88ef210e1b7c559461f8c3e1e444c1461f90e217e40d986690c3d21c649d81b30bfa23ba403c1b314e507f641d8a1d002a2da408085ab0b1607f44b68983127a1494403879113ca2ba484a4791927a244c3c881b311f5201e4c185ab12da149400a8101127a230c44a885b04b2162c4a781b311f60a343c8891313ca24a41bc8807153e188c77686df0d6a1adc1b489c68f230a3419f81c505fa21c4668899106ee1b7c72d41fd943a00545b481010b5607f43c88a031f251e465b480150b56040450e81fd13ca162c3c88ae91e0a39742e990908ce319a4338479193ca19a40d98f050f223972403c2f70ffe201c3bb86ff0e060b54169835b0a022a4406e81dd080226c23c8c5d3129a23e449382f706f21e443f18ace8f231ddc37f89df05a507f633481fd1f26182407f8e110f221494486896b11ea248c19f837919a51e46292893683fb19a42c581fd0c123c140d9861f9c2244741bc85d30bde24447b281db07530cfc40441fd83660ea436f8d8b03f90ea61d48909129a24cc478901d12a90ea678285d31222262425e83a883fb07f430dc5d3129907f678285d3122223e47b28927067e37ec25e837919aa35f466887910c36187c58381fc943b00545c04a0395d23b124f2c309053639e20d9c60b0365277e0ed8a1f0a010cde306833693672bb44b049a38d72405c35a499b8022110c555498f83da392a4c3c1830f671ecc2b84859845a2c723dac8af0f6a22b23f6ca5b07f632fc2fb47d7930a237c47c8f6510150d361a689108f6712941e88e028287016c22d806b02851ea60cd82f91a8906460c883488ebf10d410a46af853a3b32235c46b0b8d19c63068d68898710341eb434d924e3ee4261428b869a0994145421b8522074410d45778092046a195c32b13ca1aea050c0a11a9a3ff45df455b84aa41ca2a2c5ab00ea105c4ef8e8b19f9110e09e8e02877b1b744ef83fa865f01cc54343258dba0c941d081ed1c9212942f8432583660e92191c5fb130d096e6e0806a84af265c55f890084633bb44098c131dfa2d542e98fe6840b12e462141b98fda204c7758efb131106ce3348d6882330fe4006407f85522e2a01bc915153e2422018c98f130e18b44cd4021899e15d427d401596d2005401085ab0a6d008601880151042182403f80210cce277c72582df0db9008603f8015099e150c30486990dbe39ac7768031104200dc1f88e031d7e008205fc92f12e624044a18c1111cd00862a184cf0c122084776803709e613dc72383f11c06021459f864305de00846fc868f037232bc0d981b702f20a7c2f9836f086a095c08e828114063c7c40e87031be6316c1aa83bd0336416c46a407f802a133c2a186090d321b7c7358eed006220842d785b10d9a392401b83f100fe01b434781b70bdd01fe2a184cf0c122084776803709e6056c65e86091042392434791110bde220404d843503d6151418b403785de150c26784f509f215cc05280cb089635cc738811917a2280a018c0150a86182473584cf1d7600c457d803700e6199c5374037899e01fc010c0bf07e2008401b8446817f133c27a85730886032c20684408063133c75d80150a86182434c85af0b621b443668e49065e0aac0a08ecd0645005626780150b5627c45098417082a00c4042ce3308be380c02d8df4806316ac5098415082e14e42678ebb00fe2f2a00ac0bf0462021400a8031099e0814192825b1e9e0044009868f20fe0c4415642318462347404285c5002a133c102832515f63d3c4f18f5c864b005404282050b5e16c46d142058d26081442c86428463021400a86950d2e2c7c8538da2810b021405fc6e30c0619741184085810a005401884cf064a3f5c27a84f90c86391c05f89a3062a02f41b78b150d1e06e40d98257052e01d403885de817f133c19284f9010a005401880bf13be156c74d8c6f0022380a2adc4cf09df0aec34740bf899e0c947eb8085002a00c42c585af0b6202fc30583110d323a6c36680110012106419bc1eb0be102fe2e18eed14e602fa192c085002a00c429185470d2a1a5c2108eed0b8619c4118cb1f0daa1b5c2d883fa810b08c43718fc30c06197485380848463133c75d8015006208c457d83251fae13e477680a5066e268c18a89b303ee1a4c6098cc3143a0c9a19bc4cf04620c9400a8031066e0c443d4435f83320eda19bc3cf062d0c962678ebb002a1a5434b8b1f214e01fc5104231899e3aec00a82ef006208c47eb84f509f23bb40528325134602f419b84ef1e860d7c3eb44ef9dde2e2a1afcf430f121eca19bc55b1dda16c42d7858b002a0bbc34986d10d9a392413b8337067a0d7c3578c1286bf205c40d876b0fce0ad46a38914864b133c27a855b1c8e13e475d83250c16) (ReplayFast.packedGroup 6 0x21455d80cb155e29f41fe80d301d6397c6098ec51dd6250440b40cb802a2da408080cf00121b8c776808509ba1a3405f86cf0c96039c30481fd1702032c5748ec50b8604644fa86951ae60c446178f87102e206440d87c3160e1f9c27183d9089612cc33a85d1051a4382065c01516d2040406786e31dda021400484dd017e1b3c32580e703fa153409e81270232205485082ef019606e46098bf90f1a1ff47c383452072205c4088cf111ca1dac3bf888d06f2370c1458c6b0349046603980fd0106063402d815f07a9021605f86cf01ce033c5b486e30012005408081fd1bda127408c80730286054c0428e1d1c05054e304840d0fee38e20a1ce9f1d32103471c411996d21b8c0fe8015019e12746f680e7001201cc08081191c06049c09eceed18262fe4750889882331824371840d08821524118878d17f2304c44c8df1117502fe5b4801501ce1824371800900e6033c08081fd0dba0204191837707461a3426d84dd0bde076c80480bf0197265c2e1898515d2407a05fcb810c1204645748ec5008a2d5c05f86951f0e205c3e184e309ce0f64052844b05920dcc065411983721dd43c68119027a3e5c482413da1920b4a08cc91d1ac2241a073c0cf16d21b8c0048073002a046407384db09ba443c3258101026f29cc09b41359e4e3e42073c1190d9e2da437180e7002a033c0fe8ded0c963e4c5b4800900e604040368153026a380c2b8856b08b608c42c4873502be063406980eb0a9604f45718ffe827b08c43fe8eed027a17cc53281ed064e304a09eceed0bf2182c3398256826b190c0c0813d026a28fc53e836f00d60f5c0a1805f052e0e9630589a682a72da4004864b002a033c0808eed03fa17ac3d98b0903020bac187830d08660c9c59140e7802a2da437180cf1dda046432588990d9e3e4c0048073020207f40a980e707ca0c9409387b30ae215ac11887751c06116c1bc85890be6057c0ed818d01a60b62192ceed11323a8460940e792ca25844ae89b301ce251a0a9c015019e04643258b690dc604042fc860b026f3bb411887fd04ae19cc41d411996d2002403980cf002a07f436e83a3030e020434684db09ba443c20c80490bee17b480486910d263fdc5ab8bb081031b741d18073187a2a1a004c01516d2040403683a901021b3c00485451bb9020603681fd0de2002a004c3a916d201b4367800900df18245374009802a2da4080806d07520e9436786e3019e07f4004868d09b613746ee806f03e6272c558910b1c4e0ff4348869300920ba408c8bd5045e38fc0dd81d9010202947c98b8109ce1f143e187ad102e128c7758c68823315b471e81531e05002600a80091701039e2fd8e36801300545b4806d019e07f46f681190dc612747c98eed02020ea41d286cf06ee0f942398ab1026e2f5471f80091e5212c403784590abe16240b18d4901460b8c07385f11dba182c0dc8b230f1a0d145c387d680130024701855b1bf104de3218015020215ac2b4855b00de116409b805f064a2b8c1b78296864b0054080860b06490a5e14b8d6e8ab700240a1845e88e700545b48101019e01b40fe8ded02320ea41d28419094a32f46fc43e5927e24ec4a18b2d12650ea603681fd03661b72067cb6903fa1b7c36c8a1f13be287c3e8801516d207f436f86f10db21b84239868d09b6137403589eb0ab615e41d48f47019638e406743a9938e0da485640cf802a2da40fe86df0db2287c1d186e108e6137426d806b0fa227ac5c0810117f201247c981a102fa061c1bb89a3138e15ec11980cf206e0bbc18b811d0d2e17cc0ed83e5130a249c7b283a912210f9672f8a7310da2d443ba87790ef61ddc5088a3b0e3a1e3c5158bf516b21ed4017814d0e1a0f941f586eb0b4a2422239c1fd16d21b7c36c8a1f03060e8c3e88377002a2ccc32586f10dc20404036897d1e421b4c2b889c7206611cc1b486b70c460cc48498e3886633e4c5c083310a961a6434e85f90c160bbc3d7898512d6237c58a89268f5f174c3d74331862620c416585f90c1602947c98331130a253447c84e71066344a50fcb6903fa1b7c378806d00151f4600a8b6902020ff40fe86df0db22ccc26589df0746179434c852303061ecc37884db0832307450f843706ee192c37087d1151e2c3a2adc6b50d72156c7734b0f9256249c86088d301c224148498b0f11d92c5647c8f39139d2a3e54788ba961f2dc45898e64951f419472f47d1926e24f449f891d1276235431280db1bce141c48387d121262c1c510cb7111dd287e4ac893512422e0c6909074943b412451e454580e6135420b854508b238d2501d0d71241149e29389ae93bf13540c381830f66282a4a9ce8d0e8e282c53e8e251d1d21c64858cb911b10ef6388870d0de60ef406e8a52864b1b741d1809f064a3c2a3ecc14d102628445fa863b0dee1cac16a89cf01ba02d22efc14f1c2d16be19f837b04422a3c6204527829e01f2017c02f0056141c445449783da3a5a1dec7170dd6037424b432f927a0de449443238c1a0cbc5878aba84c3066c46b41b38cce002e004800a813f079c885400d8646254a005c00d001501b65b481fd00da135400a80710cd2040471182790b5e1b5403a80850fb2146a036c1fd16d2388c13c806d0cd201c403a8f010bde18242ef406d80ea00545b4866903fa388c13c80710202)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d541c28825104620ac3e187770e06277476288a9106a236446f88e7113e1f6427349dd90521f9c4118813104a1bfc3e1831315d23e4c02485050b96034c0c7811b014a139c4b289cb92ba2cc44af497d86c204041138be10933040c762819b0b961f7c506849912ea1d3c49144998336040c76285cb0fbe28343f088130fc61f0c3588af710f621044588921126224bc24c8bf50c760e1c0284227853a1b946b583630d6e005c7938159044d0d864be8ae906c23acc30fc8bb17c23b1430f893715ee247230fcec517c2397c0cd908f12622c04652436192fa2ba41b088e911aa236c47385ab8b2e38221b0c5ab1d8a22344e586b106c2267c49889451be233943c643618b56165c028882510461bfc40983611a36187a4e5c97312ea24dc44f8a6892fb25f41898a97139625044cf49cb938222340288807900e208a4e0cf9312d625644a48b291fc925f62a58d190f4e0bbc4be897311b625d4534893692fb3e4c44686b111322ef42cb8051104a254e37f85d31ee125060dc89451d92295c51e491786720ccc0c18d048f4b106473d80750f4922366428ed71eb521b65e9892e90672f044cf47d192ee25fc31689788f8327044aa47af870a24923d2c65f1d111e2e56a88da8ef709c453c476f926224bc4698a6912391d46361882510521f0c3f384e512b623640cd8a428e7718445074161991a058419a45e38e9e0e144ee88248b1308c42c589f101a616247c645958b2224922c4c8170bc62072079c539099a03cc27b84f909020fd400883cd17be03e40c4851881e714e426680f30b16284c4f880931d36008c1e6805b07e903ce29c869f05de026c2ca80f30ece283439d899f11ce24bc48c819b070a16241db473b81e61dac40b876f0fce1cec4ab88e90a6a2b5239dcb0d0e7503ce04d85390d3e0bbc052859501e61cec02382b506aa239c497819b070a0adc1dd81bd050208540ed8a4d0eee20942c4473b92122344482819b0a6a1c76580874e8b2b02943c7878b0ed6283407985950e9e24122cac0a50f1e1dac079878b141a0ad42c4c3550e9e24ba079c91b1b2a267a04dc5390b2a1b7c305869f21b6283c18680f30b1215f42ba8539099a1a3c04d822b0b7a062428e841507ea13e404b8e9a813714e42668a1313e2105404d83f51d35162630590db0b2a1b7c29c869f061a03cc50784cd1ae22d142c483cd07ea016c01186d3812e1a3a2c4c4cd0a3a14640c485888ce72c147ad86c28bc71ddc38190df0b7324144698cbb123908a615482288b33311465c45958c1628a22c4ce3101f213dc008857d07e9156e30886e51451151606d852d1a5503ce6b38a050a6e024c07980670b7a2f6c257820d1cf9128e66d849d8c6636ba03fc2ab00fd11ce2708547192629d221dccc9122110ce21d8048884b336c2ec863c8847175c2ed863c8817182c34d44038c161fda1f2ccf903da39d430581151d01044e0898b091512210a1ebc81f16090f561438f60875f443422f43a983120caa1b7c3af0f4a14142808b37000a1012198c68d07ad0cae2dc80090b7d0c9e2428582864b0a0c1bd875a85b30324189854719460492135c29304d609bc1994257923623a44b388a510d6066c67b8c710a62267c7998a150f92284437285930ee21c0c3f0899918ba0a14549905e821724c44a2891b09fa0cfc1bc825680fb24c447482f90336036c27e88cd114a21ac7598999064a042c4a28a9d0ee6423c3ba877b0eee02942ca85990e76102c38e87e70f1e043c28382851cca0edc38d89af12060cf40a8870b062201f402082cb1b66109421181bd0bc6262a085ceb3133223a40cd8363007a15d47f186bb05b20c9c18886951206019c73280a50f1e1cdc0854327853a0b146bd80c904a6017a16cc03d06c615d435d84cf11d2120c16c84fa864b3acc1bb8c85053a35fc4f68363007a04e40a08575099e2df419586bb0ad209242dd86471772120c161869509e90c8e27e8be115ed0b6605282970216245c6954297930200f4145c4cf079d01a60f0874d0ea21bbc03485950806140212bc91b08ca23a43bb878f176508c65e287c11f1907f61aa828d1a120ed20e9c355070a2c347398d011039072648e8dbf120905b600481c882d705b40b582d4839316a4208824e8373259c808898a834b2ddc61f413d82022fe209bcb0709662cba073c39b0db1033e19f8c7f0391032e1a28906810b19947f44081886e17c2036d04b126900564b289351242258447983451a46370a004cb6903fa002403684d513be02044a9801516d207f4004806d09aa020432e80cf1132277c36c810117f20c941bc81270f66282c28c80d30d2208c42f9877503b60b62036cb690012033c00a810103fa021436c86d506ee0e8c036860901962aec304869b05de19747768c1d0b86192c0738c2f1dd6206440e8b070e0604dc64a88ba826f288449d40e79702182434d82ef183a306c55989eb086e2fe45478c8681972da400a806d0c12033c00481fd010a1b6436a865d03063c8424e87b3088a38e42f9820d0d3501b600a8b6903fa021436a865d019e0024325810100e601b426d84dd221e04da036c01516d2040400481fd010a1b640c1856b019e2f5471f80731c06004c36a865d1dda0e8c325837700da1b4c19881d3017f182c559408596d2002406780150202039c30480bf0d9e) (ReplayFast.packedGroup 6 0x14045ac802f083a0e141b742059dd6180c04886a9067a1e9c291829d058a02944e584e70dfa1efc1fe8a0d0fb104663db8a970f4e148c048811909fa081424c88d2840b180c3db8a970f4e148c0488119040a13f42a5829b0436172c0cd88e911b2382446a84f1052e0c140f68e7503d20e647268a1689e307cc6f190a8852f0a6c0498843147e02941bb8794843702443db87e11026086c4c582279662264a10dc7df141a1f84409829b0d52014419e837705862dd45848a3f035e024a102c4fd11ce24bc4b2819b0536172c3f187c30dfe139c6ed8501014a034c1fe8ed9058a3a1c557883e823313f416686b1023218dc47341198ae60b3427880d51c361f0c46c85dd16b1024608c8db71042011c30180911c26086c3d38539152e1edc102858b17c23b4c2a68e47044e25d4491801905f229a431d8936844f165c49888e9052e18e2102c1190f4e14e46db8523152e1edc1028323044e24c42b9caf711d10c8e2b988e6844f1edc3d385231b6e14e408c82050646172c11388231026066c46f8b312001089e5e28051044e0a2c3d742279b52089a191c7e10fbe204c5068ec700a22cc47d8420592ea248c3c5820394b21d3a08cc7330123180c15787a70f6e2a5c6db88210a720464048829b17c2148c102896b11ea00644a4878b060600ec0cd85ff0405081630182af0f4e1edc54b8db7104214e408c809117c2148c10283230b96066c46f85cb0ba64002191c29b0fc61f7c39b86ff141a1b141bb8b09147e07cc06988431a6e02943b942058536240c53b88e912ae0c0c0cd803b0b96080e3f187370406402c08840918a4602444988975064623a2048cbe109c2148c102809112461e2c0a4ca591b5102465f0889f072613c437f850107fa1f6441188290f021f9c2a785530b96171c23381490336024446947d98d82192c2f644f18fc620942e58755044f066c46941198f4e14e46db86030a462a5c3db8119044e192c2788003053a0a6c83f888d07fa157c3618825104620ac37f88130e063e0c3ec8ff112d51f662cb85008ae718dc497455f911a24c44cf897511d22e644a244f1899e211c2784227899e211c11384f1914629b2113c4cf0a72004c2f685ef079a104c7bf82270656000c14e8f1c844f211c29c807103ee0a6c3ec84f11fd504663d385391042180c08c8885221a22aa08cc8210b8a3dfc26788470f4e14e46db8a970f6e192c32f866110820a2c1d38227014a33ac2af85730ab2046455542278a72148c3f48931044e25d2420c64b10421714267829b1fd602941e78bbd0fd314e42918f3b104a20ac39b87031f061fa42e988df11f21d8449d47e991ce240455289548fb33ddc7738a3e8ee7237447b830316c91cce301868785361fda049c84301260d92288ce750ad615bc28884a7075119e626d84dd14da079c61c463b9ed227443f44637933e3b4c31b463998ce251206ac0d50ea918de06a874e8783279c744839f09420caa1c9c8e7120224bc4bf895512e6066c2a2803b01b624b21adca0d1b510356412877710f901ae267843f133a01ac78c8686817300ec0cd87370eee1eac0878e53085630cc33c80d507822ff2048c3850eaa165c412882910561cdc3bb86ff0fce1c0c0008b4910fa233c43788d71ca60d741ad87110e521bcc05c80dd193202421b0c0131871089e4748773128908164c0892511ba1ebc17c8204840f0f3466f42058a462cf44c0896911ba23dc444803b148e066c399417586c201ec68c853d0a462a5c17782271d66180c837817511a623a446c88df11ba235c0cac6371b5105d60cd81751242259c382895a82eb05d44c0888f10aa25dc45e8939129631ec1c94175833622340ba85910b961f8c3ef87c3141a138c6d48ec707d6247a0bac86b114a2334481894514ee255c0dc803b09c61f143e48a1114761eb438f87030fc230cc0ca8325040e3ad4102407b8c060d84837804502ea1dbc03d896711d214c40cd8283093720cc352428392ce205c40d87c30fce138c2e881b909662b6203dc60320de01ec46988df11ba08e66d5862d11c101ee301906f113e066c03d89210b2a14c42e587e1102621b4352407b808a01ec4ae895b209a36aa03dc385033614c403d8da90e9e126c361888f10aa25dc45e88f7047217443f087eb10261c0c352863b077618e412f8358847322f442a888f0a62066c2598ad912960fac25c8ac910361e4c31d8d9f05060eea03dc825104620a441587c310261f9c3818a2b1b4e1a942e585d100f60eec23682390b22166c2ce870d111e36b447b476f91ce24bc4b2899f12fe066c29887058b22099e5808da882eb180c1b0906f09aa04040ba8817104a3f6477588cb10ce2284480892f12ca267c4a1889b0e9e14c42c5839310a63d9a0bacc130f86223424881751dd624ec422891d128a21fc45a88ef11aa227c2988811103a2834381849b0eb60d741418bf506b105d60ba8931143a23a20bac77709fa223444f8345147a1dbc5348705102230ec43788a9141a1dfc70481750936099a248c8d912ce4364534893486c325f41b0810117c212444b5895911b625d44918ae90e9e3e4c4a4863798f62092248c36102022f84113897d177a1f6443d884111622484493892f11a624942928ae913ba247c0288aa907d639a4134838909222d6438b87c30c6e205c31d47d9855e)) (q (ReplayFast.packedGroup 6 0x1f1450887ad0fc230cc481826b8b222b420bac02f061205d212fc53906260b64063812119ba04920bec3130536217c62c817d1359094625e85fd0bc230cc3d887ab0e061ffc73286bf1a2508fe3058686847338ec5ec4151926e0b4c3bb882500a10156498897512ce23a44a28529211d00164098a110d521a94271823f02a211bc38686f700aa1cac3ce87f504a2001405a8425047100160028ce507dd094650884e308de1e041f583dd0c7a08e405a808d0c32155211cca1109c611bc2d284230dd502462cb858d12620024492405798a220a200cc0190d4600bc18983110612015c2c5803500f602443ac84fd079e157a113c29900ba0a4a048c09100ae162c00c86a3005e0c4418482ef00f6262c4818975033614dc4f8895701a614d401d810f044e1cd202bc019005e35cc02b80910472262c4ba819b04a21f84113c813044d09462e585cd0a6a12cc56c89568473015c0488603001208e41288977166225e2128c603005e015c048823916b6148c32e86e306221a9431186830d0212cc2e387e10f021aa419e8553024e3bac14e8339048609aa11ccb5b0a463282048c019005e0c4c30188e911be236c04886e316b6205c51c8a290a461f0c46b8abd11b1015e00c802f06260c44301805711d21b8c5ad865d0a46024440b881b0dfe1f9c28085c707fa12cc2f88e8904da1a22048c02f0626237c59888e080af14b427e8019005e0c4418486030336172c3f08813147a015c498891d0dc619747d983c10dad015e3f186ff0a5a2b0200cc6a3005e0c4c18883090d7a01ec02b8239003202444b588df01aa249a11cc6bd06260bbc2c587590b2e14dc46d8a69079e24da048c02f06120c4c00c809111a6248c0cd852d0b961f843ef8813141a2cc47274091805e0c2400c83131c322cc472788290fce40044b6889311c10066017831106121a8c35e807b00ae150c4ed8d7306260bbc30184cd15b214dc2088a051ace130433e85f103123c5c52d85bd0d5e3bac4088019141a2eda02bc02f06120c4435186bd00f60244145831305de088402b88dd0472234a02bc2510b2a247c5e9819b0a6a015a128c2210d7a1a8c128894b11ee1f4429a819b00761a9470d88170b162f8439b8fd113e109462c8874f104620a440987e716624004588894e8443237c4a68977124e066c29a870482a7151446f4091805e0c4418486a30d7a01ec18982ef111a02442678eeb1022206c40e8019141a1f9c38188d5126622d443f8845123a23bc29a819b0eb60d742e884b50d86097c25c835880331af44468811103a204c506870300a2054c46d80191446234a0a9c6bd111a3252048c02f06120c4c177809111ba23542c88e08812302442c88a691271044e4088a0d178902465e2882310263baa017c6030f4e1edc54b8523012200bc089815317c20464837853d008e08842c888dd04a224e2110c8e9128a066c1418a3c82a71edc5de8a9702a6304a10dc221063d054e54b80910c06044c0a98eeb1022283440b87c30f6e1e9c017906f0a7a011c10d829711aa24cc49d819b191202941b786730d860a6c1bb8a3f16ea2c24544809286df192c35f836f067a0b1414f82a11d590dbe354881d0e060ee41db828105f20c0c48e8a8311dd0a5e54b81130c061e9c3db809102a641bc29e80470436148c51e88170f86094446f8abd11ad094654b80910c0628f440e87031022283440b87c3068a0dfc3db81130f4e41bc29e80470436148c0cd87611be20ee41408251124e2af448f425185362a0c47888f919122c14052864b108607cc2f7421b92ce259449a849111b228f41bf834514d2066c40e83030e0623cc1dc81ed1c41054e3db8091005e054c795896682a71edc0898a97005e3b4c048815315d225042cb89c082a72a5c3db802f1da61e9c04881130a96086c2cb8945147a204c40b87750f86054a10dca970f6e00bc7698603022625d449b88db14d20be418189230d0e23d20a9c7a70f6e2a5c048802f0226162c291859716b2139c474894507b202940cd8a9d12620a6c10d8ed91ab627d416285d106e6094471f84b30a2215b40a9840908bd044e0178091152e1edc3d3810117c213f429e85230226046435288170f8630642c88a750372138a08cc99f0b2225fa089c8330b221f42017ca970122180c3d38523005e044c4b2895920de23640cd85cb0fc2204c4e541138c061e9c3db8091005e148c08c897520de14f447481b90225081608089808233180c3d38a97005e0464291820514221f0c3f088170b96171c352846d1dd6180c3d38a97012200bc08c87c3102e1aa411f852314221f845a487bf0e7a2834080829720de1f44800854f08a62cc430b889110ae0e1c36342978f86205c4b58ff112d9081630187a7152e00bc08c8523040a25ac14b829d09c6139c1f580a512920b14574833d15be1e2a14bce09126d081630187a7152e00bc08c852320de14f42718205053a0dbc1f5829711bd0dbe46b82978336139c2e580a50fc228cc1624205840a0fac46b8ca11ecd081646f8ca108790466291897320de14f447387c10227066c62985ca805f2a5c609811915d22a5c04887b7005e259c0dc8b590f86205c24d402f8f4e148c0488119020613f410288171022206c3e186ff141a1f9c2478aa900a22d241348377005e33d414d8a3f16ea044a017c8c909fa) (ReplayFast.packedGroup 6 0x2bc0548d1e848723fc35241cb8396090c7af4441881a0fc422042b78a3a0adc28c449191d21934470448d84564442242c8e911ba075446d4483900219d223fc59112ad11b64c5859112ed007e00f885688af17b4796824e88973a3c2fb8a5b03162d0a21ec29f05423e92219c5410d411096330865f0015101e2078bcc801b17e42f683fd1482101c5398d65059e29bc153800d074603c41738a3f061e109436b442799922432212c0090dbe1094219843d1362112c29684268897237c2fe88ce887b25dc2fe88f6884f16342138cc1102d10ce4c485fd1201109e1b98dee884b25ec4b7891511c6265c296858d0813066c699400d932a003445381ed092e3a5400544078bf24202202c5b30b6a104419b800a87c33d6475c856e875b076c52543638cba0f8219cc0111d350b2669689ff1a6d0b0e1d083a3131e002a13ac5b50b66002a016c56919622ab2015c02b005a0b5c43d42698d8209a43624273897a38da124c8fb061a24a2122c3a3001506c6157833f0566109c8318fb682ef05dc47b40c392d6424449d40958fa61b5c25786d880ef0fac46b402980ee0a7401484d90d1d00a60c1807704ea1b7c0618029012a0ddc440897517c23b143c58a470fbd030618482c4805309d436f818317c201dc37280c3053a0d8c04a8377005223a40cd852d0182259c57b85cb12621f8c18487c313ad030629680c1058a0c2457b8930830701dc13a86df007a10744e88d8f0eba3f3a04ac077001e0a741b189ed012a1fcc6a4402997c2022414e83190052060c18482c503622d020c1cec5030623744ad8b03124900a6007829d01820b146a48311061201740148127045a091447181b5125509166e7882310561e0438182450aa623da122cbad1cca237a116c8e1125206d62968af683633b1414e8319030623744ad8b03124a0c241718e8705860b146dc9104830734b44128823105220ac37f87810fce1c0c280850501a6032446c8961170639944908e8711e503266ae8e0120fa154c2a785cb091a04bc1e3819b0e86238c3d18ce7080901de13a86e501860a741b182450f0e01dc06482c516d60332064c27500ee040412287870dca0a741b1831101922dac7c840c99b722dac2044077849209143c382750dca060c03b81b1036a191c13a80c3090611fc7eb8407008a0324349844a836b09d43c386e50c8e120c6b88fd709ea101c26880c90d2630e20d8c273036a2e7a03bc2750dca01dc061829d06c61a5434885430586011c0d88db9045a09cc10c418384ea1b7c14e83631afe0ce40c182c9058a000c6b142c9853a0ce40c183090d26245c75b85ee849309143c3829d00b209240018408848b09d436f80c3053a0d8c20e8d4b075a2d8412282c909da1a3a1d6c135036209140b180cd1a9109d61b186b9075a09d4004841d8aea00f21d6c3630d6e1ae4242829d001e058c02f8c7d012a39120b1c05902c6352213ac3630d6e1ae4242829d1a9609245b0805f026a058c0d88d4881870a741b183131ada0b0c1628101018602ec204824500be09d435b84850d7109d614e836306260b1405d82c31ada040406184090362091436f841d0f8e0a740a28275075a2952204c29d06c61022211c6df1779107614e836306260b1406182c31ada040405d841d048a06c46dc81e90459107614e83631afe0ce41cc814487270e4c56840c9853a0d8c16182c5108e36e406484099cb235fa203c29d06c60c447318f55058a03040648c7d028a01c40c1822d1afd0fb629c84110c1214dc1e0cbdb088d0ee63f087df0f02283467443b798e60e4e5338b46870f30e41e985f286e718c4352436f833614d42e8420fa0de15040be8dcb01de083c219851e86bb0da435b42bb929a18944a7425196e62572121c2430429075669b859f1891042608487e281732b2c6d44097862200ba03dc0970ede00f47a68d75012e1dbc01e8f4d11ce25942988323133e240403d89970dd2320c4aa89890f82094204bc323125e13341ae80b90c061e9c04b82bb09ed02e648084fd11ce0be44cf83851142219c4cb86e91cca28a4641878f0bf225540ea8535097a166c05c435d99f2182c18a869906ba1ba2101c4f909022d1204bc3230a721a7c26688e7133e24bc1ae8097008a29fc27c848107ea14dc56c858b0966080c5e3435d8c0624bc188891906ba14e45ad899f01e6281429b80d30b16178a1aec92f05de239c4b9835d0d2a0c8c004897f0a8a1f543be8a3706ee273a1aec60306b9025e30182bb062214e45ad84cd0d1e025c6b380f286bb2d6c19142bb85de0aec0048e6b16b6148c29c839285770c5c15d8dd506470c8c4b94227a112089c74443599212235c14c86df19ee25520e6c1cd1299021e3bd82710cc2021a15bc517031244420eec2fd051a07141c2874f149e209466881dd0fde1dac1a8835307da0adc2ea87088533255c48484e111ae3e0401e894b0b22332214bcb6b064d0a2631582888507218c64190e5017e19b453984fd050625344c588df11f212f42c8803b18e61f8c3f087df0f561e045068c330856153c1f383dd0926101c3d087851572115a141c8631906439414b83eb0506138c4748a110b22170214bcc8310c6439446b89570b220a5c56a409383e6024a14bc591110622dc3f187e10fbe1f0c50684e705172fb436042838a6229ec1f584bd09c6))) (q (q (ReplayFast.packedGroup 6 0x61c0e883ab1a4e09f421c85f0805733841ae40278202160401480270dca1b7c359802b12162454487891b0b2203243f087df0f0228343a7804112090326568890921422b5c468402b819200ac0808581004e1b7c37280290772095c14285d106b2332447143598202160401480270dca00ac06483b90dbe095c1428359076e439427243b798e221bc41a84fd0a7a43cc86a82ef1ff60edc2f18823149e1e040d5854f0aa60f2c0b7808f0dea038a1acc7bf142228343f08ad106b21b043258346876f1d3c1db42579302266447482ff18e2095c50889310fc20c3428890f306b10a162c8897b11ba02c42c882ff033614c444788550b3a0eec4a5853d21aa16543d7876506a60d4427387c914221c0c3f0828520bd0eee08485108773035c01542dd92a22d1c4c240c98056032406bc3150a8233e2064c10112b6160401386df12ce1b944b0802b0d66032446c82ff0336164442688b9110e0b745e3853d097612dc86a8921070a36a42f1882b01ae1c0c5d9855507750326080895b0fc21f7c3c08a0d1b522484020c2a319d100ae0808581004e1acc36f86e500522f840158ec51e660ee4064895b12b2236457b819b00822482064cbe10ba2119c18c83e5104a208c41487c30dfe1e043f385a501910f966968377070a38a41db43b99d8a242c468890f121a2c0c0cd89050083172c15183b8805704042c080270dbe2f843728029062a00ac4858915121e243448d8525008236a4696890506ee2ed2020c82510521bfc3f38505159e172c0698deb121100ae18a81010b02009c36f8be10dca00ac1f28cf9102a148c020896112b2259c4a38ccd1b9d01060808581004e1b7c5f086e508020104260897b17ca2662020c9690082122c4a444c189822b3c3ef8a0d0ba62ae44c54401925624944918931123e100456744c19296247c5f2895687cb04042c080270dca0f92245ca590889100652c8d3e805704042c080270dca00ac1f2c2a303d20c541f2402b92be24a408089790202009c2c086e50dbe040c5f0802b0f9a1f8441180410a4a14142e580d3031e29146d48999159e255a020cda912e900ae0808581004e1b7c5f0878100562144445897505e2178c2a9854f149e023c0b780e3079606ac37a402b8632040401385810dbe2f841788a110a4a325c2d28b5914561e042a9854f078a11a402087e30eee1bfc67d802b0a0204bc31c84010e89010683e85c7025e122c3a240278aa204042c080290982009c25c861121ce07e42c183b7020216040148041097f2434233ccc911b5010608085810052419c762866d0b3623444878b0301b615140cd891b0f9a1f5437f8b5b0f021c7c3f1854b021e172420d804112261c2c3de854f08ce114c25f459b939a22ea2c1c1010b021d2401345518202160401484c1004e12e430890e703f20c64485895b12421d244ac82f11172221c76288d917062b040cd87cd0faa1bfc34c87810e3e1df43f1854b0f52043c54a8cfb14a6172420d80a700821c1c39f8717025e122c2a844b98c22439c66c85f50d32148c25c895b124223644b38d911b5112e630886990a461a6c17785f519b213b427e90e7076e0a6479983850e9e2094414882b0f861cdc3b587770fce1c0c0008d5d18be2d242e5819b0326234486185a51a22342c07143b7920a33244694027820216040138cd90b3612e427684c1005210ec1db89091992235a272c43b076e0a6221dc43b11bd0ede2c184e5076e2452272c3eb09ca160e1c988e289cb02c40cd8cc709c9009e013859b098204042c080290b06182c2058699062a152a2c1cf731b02234c4828ccb12451116568896e804f166c26081010b0200a4305840b0d320c5429185dd0a9618dc01386d70db2396c333832b030a1114154c2a91b9111162c08563070210343468c050b06395c5b586b6804f0e7c1ce800b1d2e1bc425584a113c6083401384448c731e042a983c5025e1d0c3cd86f30bae0fba31bc10106323ccc2e8874f104a208c41486ff0f021f9c2a9878b1932032606485008bbb04042c0840b062a166c260802909da173479983850d8a209441487c30fce13c46388c75039917464878cc911b917363a085bd073e1ee22dec7410b79166e260810112b625842cd860b08161a6418683151242152c16e87df141a36a44b387410fba16f636c8e5b0b6a002a2cdcf731b0213b446c8ec512422bdc4ac45739002171a2aac3531aad1306080858b0982256c2c8858d12ce256436c87410fb913062c584c103671b5436c827d073e06ca278c91511a2144448444c18b1604042c0802917c2130448d8cd911d231c417aca110fc21f243b8871f09da255c47480471bd2034c29b90e712620bd46e281bd067a13c435b45379332144625e836e89e313b4308869b14d613c410581e721121eec69444f1842a19ec2f744c1820216040148591044112e6276852319ae4392110cbe109da243c4a5852f0442360c60f897b11ba40ac236422189da252c297859d0b36223c45e88550b2a1ebc17884c112f61d2446e80b103361d941a9835112f208841f58a490ea212e432c44c18f5e13b44a5852f111e22f442a84bd09820c5446e80b103361d941b78a4906a61fac1f38a8c89db184c51344c1929614bc34e8541044223741f590268937164457344998d4a125e52b84e6815f14cc27384e31b4a) (ReplayFast.packedGroup 6 0xa1413786cf01f201b40afc1e71c4d03e676d8417156101b613786cf04f6133436f86d10dc613641428b2300da3bc41cf841701f2147a036cf8d102e206c3e1876b0fce3fec278906721ca06340368adb02bd09ee348850d0bd909be14287411db609bc18b869d0a16173436a80350c96135413784cd062e1a6c2fc8b8120da073413d829393460a5c078427b96463bb4139426f850a182c6e989ea847731c44b841d983b2257a117c299128d08865338510840f108c27641d991c231c448941958dbe17320c6c93511aa31c4483417785360a847478e2e82cb114c11d41638a6a23520afc8df119e203c468415d89c20fac03b8c71121103c635b8b5f091502166148ef880a716444ad40338a5e0652000c6030001009e446893711b6243449185990e9d005e72f85d3125224f447d82fb11c1000637280271ad6398400b8f9b002e1b940138e610d36059434c80010a920c5c3208bbd010a0a4c029400180021b9434c869b002e009c7308d6b01e205742a0830f00662ef20aec54b0bea40ba078c6e5004e398400b86bd1ad63e7a000c6e50d32148c34d801702ca009c35c833d1cc235ac3118a850a72150c2a380f11ea20002078c0170dca009c730869b02ca1a642a383170a8619040ae898b010a0a4c078865d044d05762e98993010a197437081178456089a000c6bd17c2000436240fd80a225aa000c317059a0bbc412882310561cdc3b187030002045c0ae80fd02be23bc2ff893282bf41dc2ff8cbb119d057649d8cbb1095045e20f890681fb1d4c3da876b0fde2e946fe81c1038e07146a1832120ee05dc43983e907be30a2051c0a31715005e37280270d7235ac6c18117111a1a6c17787490d32398419e80170a7a150c0af80fd0ece058a07ec9bd040e0d3200bc165002e1b9401386b91ad6360c08b888d074e1a6434d82ef0e9239840ae8157067a03f42a5815f14d6181c00581630ece26f416a82d301a6076c0c6850f0be5058e636855d0ba62384460895e82bf321c48e40fd82ca005c37280270d7235ac6c18117074e1d24730815d02ae2cec542855b02be16dc26884d3171603f40c6809f14c5045e37280271ad6360c08b415f89f62c5c6a841178bea00ce3728095022d009e0b286410dca2d84019867b02be17d436b86d5028609bc1958293004e360c04a415f82ca19045b089c70dca057c11080271b061d2430f415f8dca1a642a0816302ca19045b089c702be08840ec84b8844300cc0b2864104e20a4a0afc6e51472246c4b388e9205e31c425c858b05e900ce0b2864116c2271c372869b0d32148c0b180330e92009c186815f0c3e14f425c858b03b2246c4b381b905ea138a0ecc6e50b2208844ad415f8dca17d40788117822e19740a1c6d703161b5208bc00b065619944f340f197562762040c46d08762572019c1650c821fe400b81590dca1a6c08b833517ee058c177869902be2d844e3827b0a9600cc029c0850cba1b84538800b03161b5a019c54b03b22f842db805301020b6c206843708621a2453c84250bd608bc0c68143037603c401942db979a10940c682e10be50206291837705be020432589fd05b63192040c0810d1109ee3208b610bea09ea19ac2a3066a0e6416f84250bdd09ee81685d304f6257a08bc1630dca1a6c0b2801702be05643208b61138e045c18b427b982a301c0e28a151139081e2e99002822f1a64291869b0a82307408b827b0d1a081c75d82ab1c5e2e2c1fe84132112192c32e842517c216dc0c68377177a0b6e5008e5e84f709ec009868f07a638ba13dc3e30d1e137c717420785720f8c61c85ed04f636ea0b1c6e50d321a6c0b2864116c2271c3fc80170c7e0c240148b4b106205d42fa80950a96058c230868d053e0a845c582070985058e6e48162858b24a46d48978855b0c44162424d8aee152a0b2c6e50d6a1adc0b2869b0d320db4177805f193e395c126868b0d062ea4325906b0a92150c21b848b0cc217cc25782ad0d1e2aec4f58aaf062d0ab616d81b7055912be0ed8009197a13744cd888d0b162ef4365882510561ddc381847d85a616e21b6c6e502ca01742be847d21de009c5a5836c856f14f4304841110a612bc15b45c98a7a320c30484110dd21b3434f851f1d1a39dc0768316806f0a3433689090c0200da2cec78f03631dac0d8453391fa23c447c88cf11e6240447d83eb0a662caa2cdc8fb0c5a23e203bc07711b1160e1bf8a25188a1d6a2aac7010a210f960cd82f907c915462c68af68a77339c40084668a4f0de43bc8777160e1e3c54f8a910c52149a0c8c5cb0322171a193c6b9064e1ada02bc0571785141e4868bf30b2e002448d42fb81b60bec5608ac7187513060db8dc8888f0f0422385190a3e01cc720448b8d6a1cc435b4307853e0a845c540bb81760c1c16244678c02344a21cc0d303a91006257832a87af0f5c68943e58a7614421f1c4191cf629721ddc4ab0312002a185c30b1d210ee634f869d0c1e1ba2107c29b061e31646e58a5f041d0ede0078aaf1aca12b4335435d921e246c482890d0b3e386a1acc6ef07c61c3a182c81710221ddc50686cb08c90a1626c84d7171509f636a86d7169e062c00542578a02141c2c6888881930a342fe820080ab015403ec3091ab62b8a02ac9750052015403e8be0808300bc574861305363a1c18281ed1b32)) (q (ReplayFast.packedGroup 6 0x5c066820f061e002401e837507f2094c34889a284a73b7c1d4856b1eea3c0a107c30f001200f42a080d701de083c0248cbd1dbd016e0048021007a005c129800101ae033402d80a1906e027e4468bf9177629cc04f864d0ba6028202dc001002e0334010825301ae0124004803d111a150426a8993130624a447d895f129e0bdc29783eb14463c1c508831300b613a40528d3519560492129c0090002008401e8017019a2ef40d78f050002008400b80cd001200f45de81af1f26174c4c2894d03e33b4425e8056835f3e4c0b6c93d18aa25b40afc59700ad04e649e893f11de24cc3268713103e119a085c009177903360108009007a2ba48508f068107000430484d502da214a00bc01709ba2a0404140a187ae23e204fc94d129e2eb44784083802e13740418ebf0add02661868cf881070024010803d205a005c26e801100fa401422f84a7094a15ac04c85211e0e182c2f881ed111a40f408585d30142257a03ec47916be1aea02fc5d3050d005e000802100be002401e801700fa2dac35d81570ada15bc26a84db0b762e2c75e815f1e0d01f60048021007a005c02f8f07000200843058009007a2c6469a868f02722aec04f81e70cd6389a00bc05f00020084004803d00b6033458c80170106015202dc05b16d63f4a02ac6fb1715005e02f8021001200f458c8d351d8a01f402a8e5f0b2e005c0614139801201c42dd8ab6814325b44708b031251017e0008021001200f409c86bb0142008c02d845b16be03345c5843d00be020e18889a480bf000400480210142008c22c845b1716093c1fe81390d7600f45af843d1a6a3b1434785670ac2016c19e807d074e020c005827703e2017c02a864b0ce6445441587030ba6227c6cd40a18012008401e860b1e0e028409c86b50d260004010860b0c121aec19e8009007a3f4c1b5845b08b203345c5843d058e1a3c69a81af1ab63e4c20c85f70c96227c02a8673104a20ac37f8703186e1f5c3128d9a814304e435a86930002008430586090bf21aec19e8009007a02847e9836b08b611640668b8b087a0b1c3478d35035e356c7c984190bee192c02a8673104e20ac58387031f9a060e2e987d682730004010800908f2008c305864716d6095435c869319c20286010800900d700f47834023804622141d74067882a17b2011c4a90cd640140388476804315d4267806b00ce00847ac81390d7611e47eb85470002060c63780a10045060e00080671fae151c03584210d2215d409c86bb099e00847ac84790c8e094c34a8fcf1aee228c14b413980ce3f5c2a384cf00d600840008139057a1a3a09cc575099e3d64637802316be028642e8fec80cf01ac27980670a8615d475884cf0002171465880a10ad101ae0c184cf001201ac48989930272151c03380a5130609fc04d88fb05fa071459289291f62286c511427f8aea133c09c854709ea3ac409f8067017a00040048ebb17163c6459283cd0b76123475e8cee827301ac00489930306133c00081392002148c29c854312da31542cb85cf0fbe28345928e4e80d700040358836827315d42678fe080d7060c2ba800100d614e42a381390042008c2ba800f0529008e0118d591ff904e613f806b0a861a4429c8575099e00040048eb1027e17142b485bb06563af425585ec80d715d426784f51d6204e409f827f033a019c0c18c6f02820a640048ebb1e3201ac2c583f11caa0f345928623091a17e4349860b0092048c0698e051166178c476429980122eea14bcb8b099e0024010845707a20f8214ac4cf0012050415589d110ba16ec2df874b070109fe004841d02022e3435c85471cae1f2c5be427b862a102a0eec5cf15e62b02019cbbd14e600cc4bd892b05ba27246d440338066247c2ca8393124d00ce019894d12ee11b47988da88067432413d81dd121e00cc484427b91e200cc47b41dd84f6220c42488b7129611fc0ee427b838a0a340f283530a5e0fac63c884f01721ffc00d80ab111e22f42518a9e845f14bc59641d385fa074a0f2c38519a1042617e89b906aa2bc2040c28513d6143467c4025815e009426684d501022344487890b123614c413d4081815e009426684d5050a43941178109010209fc14a88d91366256c029819b0b9e1f7c5068da912420c346c381e4852b09ec1f5897b20522372084c96711d2042429b427f845e4394817808104fe236402988f30bc2258213fc27b11ba286447b427b8b22139208cc497161902be01284cd050a13540d08001015e439408c88d912ce014c20489648233068400080af04f6239c08c8cc884f700040d080af03961f0c40b90ea815f22bc43b883d11a2243c485890912362464298859115aa1f8c3f087c3102602bc1ab86a884df0e3c1c841cba1ca31c4271807711bd06ee3468402833f067c67188d0833f0bfc18188ea831b32e462088ce826716cc33140cb89e224640658ade80db265c473851112a9017e13f81bb0496067a012c06d0b7a2a6409980250dc61b7c266805e8267136426b85150b6a1b34432405f964629cc36e864b0a663bb45c086a5102e20643e18b07157e0b72012c06d0b7a133426a86df0b021b8c54c84c7008e135c142868d0c1627ac0f387f703960fdc28685151c4e33e471184cb05de0a542318643042a121c0de802500be0634099833a831b304c5c48f8680db) (q (ReplayFast.packedGroup 6 0x6720a8c5490c121a8209fc609013d04e65778b0c826b182464182cf0dbe1722085c60908220b3c2f9864b075903be18780ef02161a3451a828482170c3c2a08c63135204d42c2810a826b15044d4841718c6062c85b89e9054a0a9c225410b9d1e145c53e40fd83160fea066c60908222abc142809e80ab026c02a40a1818e333a03dc5430771017629c873a80ab1ba45144021802e00243058055012e008202ac02b007a01542a180470a72182c00b800901420d8403e807b0d2a033402e80fd019903fe21285f081fb011c10a82911c8e133c2f78c390be610941e88cb080bb084487c81d700ba41aa066c009064617bc3258bbd1dda1a944088a0d0f9e1b047d885d31da101ee305840b00f61ba203ec60b061a01f2050c055005600f40ed81ed0a72002444c80a100e6246a050c009002e14e41918091113214e400b800901421dd43bb8813104a0d5407f86a70e9e0dc43168ed081430b5c52684728123419c46982ff120901ee10c821706c20a440eb407391a20354486405b8122248a02ac05b0c9600ac305869919f20c346ba803d099e005c004807b0dd2197c21280cd00e601542f980a11871015600480550b1603f405d40ff923620cc4db40fd9022283436088e912ea24c42968b6281771a943548aa71066383c77a405583ce02ec26780550ae210fc74d40bb827e02ea066c05b0c161a6400b800919f21ba433e80cd041a17ac22440cd8c1600ac02d8699002e0024374867d0882133c15b867f084a00f46ba85f3019a133c347805517163a6c21a8cec819b182c015805b0d32005c0048cf90dd219f42208425061a00f403d864b1aea133c2c5818b030a159444683051f19016e0158cf9061a0bbc6ba860b007a133c02d80ff013e17bc2f681db03ce082c2068b8b00121a6400b807b0dd2033421786850c46192485c8b9f1b2e223407e8da1039205444a240fd911a205c40e87770e0611f423240cd9716133c36984f880b700ac03980ff00b501ce67c830d1aea00f4305800901e5016e015860b0d3233e418680171aea00f4004807b0dd20bbc26785ef0bda082c02d8073083202864b1833880b7133c005841316a6188c6a884f9014a1e24636403d8a8e0c5467c402b80560c5440a860b014203fc520860b00560c54004803d01fa002c02d8017111a028453585ed1f2603345de40fd801200ac08580a10c1600f400b8009177a3e4c44685ed019b0ff4066882310261ce47f240cd977a22347ab85d301f902ee33c807300aa2c5c12d40a18056002401e80170c960284330842501760332085c4d50a8203b469d40cd977a201c33940bb8c1600240f681bb0616269c5ae8986814300ac18a801700121ba4205405b8012005c374843300b5027e15b82ce80b72ef46098b931dda174c4c6895f0e420d3a015c009007a027c015805b09aa020c00b8e270c9640fc7a68eeb10222834339409f801200f4015805b09aa020c446801703b640fc7a68eeb102e20743bb87030b7235846f940838c160c348798caf008e01f65188a830496075a02dc0170056042c004803d205a3d347758811141a174c7ab405589ba004403984428057005c00480970047182c010c6e91565005e0108017138e008c02a8369005607441888ed505960a84741402b8042005c4e3805506d201f4011857b0002002401e809f0c122b8c02d80830056146c28c8a610f6500ae1b486970d2200aa04fc021002e271c02a836900fa0004004803d013e0284347405b8012016a050c009053e10f414d8e2f081a016a04fc0551a6a0a7c0bb40838106008400b89c700aa0da403e80230002002401e858b0b5a16a4005809f061207d4716829b195e0d9204fcbbd1c8620a43f390e521a2172c04f819b11c5015608580230012008401e902d17d6008c0048021007a40b41bf85d311c2257c0708912805b2664838893e8047005c4e3802d06d20004010807d11460334004868f150210f42ab80230a823a3c28c85590661008e0008021002e271c016836900aa0024066803d0046016e5de8009014206ba011c021002e271c016836900fa002401e857b00021a3c21e80cd00b6015401182cb017611747c9888d0c16093c5de83fd0e72397a05dcf93014a00042c585bb1d7a02ec30585ed177a0ff409c86fd1cbd02ee2dd8ebd0b163e4c0528bbd1b7604e472185f710520ff43f386fd088a2522011c021005a005c4e3836900fa2a04347805500b603342bd903303a20afc0248ccf0a82329c02d8017019a15e40008021001200f434880231bf238cc2b88179049901f634684db09ba04d40e78b8a80ab0a6c55180bb039e0152016c0cd00020084004803d005a083c7c98bbd00fa05b209ccf9312b226cc0af893480fb2ef441b8f930ba625340f8893a805b03340008021001200f401681f901ae2ef400481af10763814782888d223a1c4c41287771ac2208c3b1876b067e375c18f85d30345016e0668009004200f40008315061e0c4c016c88d007e04e479a4017802e0024066805b04a632bc03e8049197a182c0f68b8b074a442c1e8802c84a7008400b80cd00b6083c1878001001200f434684db09ba2e2c0f982e905ca03ac7728419098a219203ec05b0d1e0a6c02d8021195e002401e8cbd04a601f42b4822b005901f6000807d0045094e02d8001004232bc65e8b8b0d1e) (ReplayFast.packedGroup 6 0x168406c850480bb364c35440318dc63ecc09981d68057184402e90f101e50046351807b10da225c008865d1066192c1c286c31046204c87486a3112e006401840118d4600c403d886d112e00ac41980110fa236a44118813161a02ba008c8970d4600c430180f7005620cc03d886d0276004406a82cb0a721a7c0108019062d04ee351803101ee225c015883300f643f44368603007a0a842cd8313030200fc6818bf90eaa36a436282cb0fa2162c3ac806714263aec0a087b281ef1a8c018889700f621b4015883302ea0c1487587d101eb0d6c40840cf8a8e276a057c019030100ae44b86a30062180c31186e30d0202ec5fc802b03021edc41880af002102ee37181b3094209f2057c2ef0d4601ec0bd886c80f71a8c01888970c0602bc2f68897005e060405d82cb0d46033c419807b07fa165c29580f4819f02bc44b86230d46033c1d183a1001600c430186e3044a0e32067c0af00f6106c44b8623019e061c30186e3071a1a0c25582711a7a089a067c6a3015e225c36d86e3006102ee06784151d4e04ec05d80f705da07b42f48a7d050a0b9c0388417015e01ec20d8897030e03bc01780110302089c0cd85350d2a146c2c58d32817704ec06784151d4e225c3518b2105da02ec17b413b912e1a8c05d80cf0d46105c0ce800b07460e64057807b0836225c11e81ed044e04ec373423d815e17ba0cec0af03ea17bc44b86a3017504ee0178bf900560602075c2e30bed033e44b80af0d4617b405dc603006102be3518031112e109405d82cb01ee01ec20d80ef005e02bc008818100562fe4151839905da17ac28e8cf70a720b1a05dc897030e00bc351865d1066192c2cb8aa91046204c05d407b912e067403d865f080d01ee0ce80cf0596225c30286a300f610342f6864b0cba20cc0c3802f1552208c40990ea80f7225c0ce860500f603ac21289e1001503ae35180eb030204ec018802b17f104ee44b8605155e0e6409d40eb912e1a8c017803080f73a9c0ce80eb00f6225c3028187005e0c3c0c082e700560fec1cc8bf8830f1a8c01840eb87fa067435180110062033c165852d112e1a8c017818101d639ac419859701eb2e5c28040eb99ee0b1a03dc0cf0d46225c302807b07fa103c20680eb00223504018802f0302034c16586a3075214b40158bf901ea1f442c68b970a0503d608084cf1c0503ae07583291f8d01ee06788970c0a03d407585ed0be6192c32e82e10022034c16586a31066225c29681d50fa200c403d830481eb225c2128bcc819f225c3028411155e033c07b80f4819f1a8c44b860508222abc142851d0a7a00c2015c6a30056061c2cd834b112e0c843e886a90852205c408801d047a07140df876b0e7a260c44888bf0c5e0c8c136826f058e033c22a854f17de11b42a08b5a84df09b419188970a8e2d6c137426d80560abc008826d04dd0c8e3018896864300ac1578009007d09be6ef802b912e1a8c18c8611064220cc2d582cb04de1f4401585391cda0a92190c6a300121f4444b86e30c220d2c18c826f06460b2a137c26f06420bfc00843238d4600243e886a910221cf444b86230b1a153c30c865d1a1e1a0c69e81db050221b419788088643225c30886a306320c840ce826f002214d456d82c70a722d6c34f8833061a0a92137c8970d461504077906910da1b8c137883286430d2c18c853d15fe0c8416380b120820042190c8970d4639ac73782a5106509b644b86e30d4606041a581870c46180c32e86810d0617b42f7826d093e0c8416586ed058e39ac11343218cba0d8c113410d8c061b8c6c5865d006a28dc34083a309420432017c309005d0c2e5668a06860b002417dc175020200ac78340f5884a019c07a42f7882a105c07b832901e903b617a851d0a3203b424642f593560a1216dc4151d4d0b2e4b6862d12d50b1e4af862d12b906764a7862d1299061e609859b05de3bb417e8031005e060670389108023238431688de801f00440c0800e802320140c080108243168c1c486c4810708fc04140c78612208401e8547018e012409082d915d603ac0ce40fb86120a6c0f982e513f2061c07d42bf8c022cba15ec60909aa027a15bc3070d1d0aae1b98add0a210a9e3718d82854b14e4878873b01221622150c5470d3d0a6661389b6852f14f438c80450c1210445328446852b0e242d34005942200120a7c5fd051a2a440a785df0e2e1274597421b8de61bbc38d838b04350a4636f86d6850707cc13fc1450d1d048e00d8122841314ac10440278d7a009a12fc4e105050106737804084b728ac5ff42558a4a1ce20eec52d03b9079617881e483fb0bf40fe42538a5a1ea2125cc0b134104ee09d8562843314946da4175812e05d210ace991d4d05162688144827704ec5c540f581ea2e2a05ec0bd171505060a08b8a828b134c5c5409d813a2e2a044c089171500460088144801f003c0a240fb801e03ea108c8e3119e310446a420f92fe16344b9416398ce24e40b1855111a9083648789051212243446885350aa107c623d899e83af09d4852800a83a3191454f41cf8336239a0d7c94b11ae247c0d1c52d0aa105ee1bc8e8482f3265c49f88e31eda3a120bbc965126a3a1446c416d8b3e0e14491416382c624ca002c00509cd057e024825f02f5048e2a9854f02960f0c4df40c585ce048c0908ff7018a))))) (q (q (q (ReplayFast.packedGroup 6 0x1ec00f80330a8200dc0428bba806f0c4c18a803303ae01ec634807b1076189c0048313062a192c1a380ef0c9e0bbc02b8bf91f16025401b8839115a21cc47b88f111da23ac25e8fa30e463a8c02e823910322044310822302d204b40948d570efe086c1ed8470806f189c1468187076a2c4c01b409597f20de447681c90596247a03dc83b0066007c4c9807b01de0c54189854111f6244c042899100ae0cbc0fe40858dbe1a6203dc83b0066264c00f864b11c20214489809513220a440ca807b06ee32e45fc40958c960b3c138408591c220ec01989930c960c4447d828d00f61d6c1bb829113220a5c155894e80f720ec3c6879310261f9c03d899106e6260a03dc0331326007c32586df16661a64641858b0a46434202bc64b003e17b4325801f13aa015c20b800b15f6143c00f864b00ce3cfa02bc2850bda17bc20b8faa80ab27dc512403390761934019899100aa015c5bc803d0a8e23ec03d809480af0154326803313221af402b88fb010a02540848286812b1af400f905303bd015e326803313221af43258057068e0a3c117828680af1934019899112da021404c8eed00421a9402b88110b3e2834727408580aa193401989910a920a3c1178be680ab1af4248864d00661af400f86e900aa23ec04281df20a224a47d880d51cca25b43c98c830fce0a3c62a836e810b193402a88fb0066264403dc10917cd015635e80330dd219344c8801f03f202fc0ef8cf716f228a434d896d01aa0922019c64d0d7a007c325801700660214248805501e6007c326801700661af4042849100aa0b3480080570b22230c42d88950ca6195447d8045051a0c0c04a83ed0a8625b4532852d03be0a1c2fe807b0f1e1f8c412880b0b9e065c14a90aa80f707143a986ff0bae080403d81e2812b19348678be680ab1af416289291f6220ac06a870312da399402a88fa810b005c35e801f0066194c32a864d054200f4187831311f6077c05e8be68067005c02b86530caa19345bc8033010a25b404a88c7051e31547348be6812b14942c888c3112a0b144948fb1104a208c41480b905921bfc3c087e708d6327406f8be30a9d02165bc801700ae00cc2c8864d0c9603bc1a382c51e620a3a019c01700ae2de432686bd092240042c885310b9633243ef87eb03be283438180291c9e3d2c11f8e6511f5007e00f86bd050e174c00f898d0ca6195430588fb00660b6400b80570c120a3c35e82870092164404280a10a8e077c7bc809512da14ac05e830f05460a0c06282e501a60ddc16440bd85fa071414688c310b6225416289291f62209c41581e5160e1c0c1a8814e812b151c26680ef12523cfc2f1841501a6147202bc97b0c9a25e2019c01f16f21af4019805703bd02164bc8591219d015e16c802917f2007c3048017107619344bc894f0b22315429780568067007c305860916f220ec32688fb0d7a0a1c4a78a1911c20abc16c8017010a03bc01940859076007c5bc86bd050e182416c80170c9a25e44b6894f18aa39a200fc609039a0b64325829f05222ccc04a827504f2007c2fb84150a2a0ada00fc2d90c960a7c1488b33012a09d413c82590dbe09b42d986090c160124144858b0286005c2fc89a310760324266853916c215f434e823305de0c5c2fb87ed082a145c27c80bd014a068444c801f107a244c475890f207622bc43b828d097a0afc40187fd0332064c3c081650a9d007e16c86df134603245b0823317f2192c1488377002e17e419f871518820ed447b866f02b631843b687670fe22c1c51d877f003e350c3da83df07d230d4439808482b723e47b2833f153e2c4c40640c98dbe005c14940958c12073441d829f0c960b6436f814316660cac14480950512226416c829f0c960a4436f81431666182c19584ab06ee032447c891105e60bda05ec54702b602f408e42f78c1623e44c184bd0c9618542fb81db05a61de4176cb07057d032616c829f0c960a4436f81431666182c19584ab06ee174c47d891305e607142fb81db05a61de451d80c8812b00a404a42898c960a7c16c86df02860a4459980171fd20e6c13a800b17f212241768c2b107630b460c8e5f039a182c16c864b1666162c2fc84bd1f260a247348b7e851312f44c1895d11f2194467387e30fc21f943e18781160e138c65a8553057e0a24237812b15a50bb630582d90c960a441cd8b330dbe3fa413a83770b160bb430482f717f226144b5894d1222063423a879285ef2ccc36f81431fd2002c2558275138a152c5718ab102890bb616c864b0c122ccc2c585d3219d0b66776860b0c1217e416c898d1322260c4a788fb06e612f45d742d985b220ea171cc6b051a31a405781d183a22bf216cc6090c1617e4163cc6b1dda0b1c60942cb897a191415f42c7851a1a9440c8b07153e186a050c3130a8e0b6405042ab8556260a14fcc65050d0a6619e80c082c331bc0b0427191c2253c4898d310a2109be001810081830a6c060426d8daa1b5c1ce827484cb066c0eec4bd03b9075e48d899f1316075c4cc423d9c62401c1fa84f8844b09946e1415582aa003a0ebc109120506763188da0830f3a947d14181853e37220a0c8d712120cfc17f86ec827723ac4798adb119d04ce484894715b6235a07bc95f11c2244c47d830115b503ce3058a4081b3187412140af929a23c414c890880f7) (ReplayFast.packedGroup 6 0x3b6488892711f2074c4c440658c1a104429f80ec80c722442e9889480c318143bd404f845e247a026c5010f9a1bfc40987e3159e0dcc4a6404b809a01940278063009601844e185d3117d008e0ba802282531a7c27b82ef171d044e1e2854f0a0211a46048c0e821f12dc2c785c681fb164c83d40d99f323e2417340958dd2320c06c86090129036606c8be1177a2ba43b780331dda2e4c707834e81ef044c7c340d98dd22ef4080860915d2320c04a85c300660362064c6c101921b0a06ccbbd01b2227c0808bf9111a19cc411882b10261c0c0ce8345174103664b288e703e224bc4b986c301b614a441281d50eee25fc54e813c819725845ca895e819305b43d7409f9746256204ac6e920a101ee5ac852507b2171c827850080cf1824266809e80b7066c181810e80af133429c8a130a3a062411e403786660e641cb800a803f2ba40af400d806e397c00f803300f6003477f899300ce00844c0401f801a01ec02b80371076007c044805b062a04a403d800d00b60c5441d80090c960254064405b803e015c0068089001201ec01b883b0c9620848508ec500b6032c2c688dd012b0be407b408985860c3410a8b74801b01ec41d8033001a23ec4818009012a23da006c07b0d463bb401b800d0112002407e805700f620ec06c810915d2243c033891281b325dc5f780d9130503f60068089113e20ec03d803701fa04a6469852d00b503f6004864b01ee032606488e081ef002429680db0336068c4bc8afd102e206c58d87e7089d032e11681b50193189c03388dc817b01d4038832b15f5016e494805b11a6328457e408980f61a8c02b80370066007c4c98eff0dd2309434c854900ce08142af400d80f61a8c02b8033003e003400486e9184a1a648288549207d003603d86a300ae00dc019801f001a2f843748c250d3241442a48f32801b01ec41d86a300ae007c32588c7008a02241cd83a10746002c2078e4b001a3bb416f88210d363bac2d886d1103204dc258408980ae192c00f807b006e20ec36e858b118e0b3432585ed0bde384453783fd081a0eec0f981671d4e022451f82470d1e2fe47c581451d8a3e3407b881710362074328864f0dfe1f9c38185031692315c3c8407b8c96007c01b8c13017a01ea062c949018a25ca02bc64b003e20ec01b807b017a002402b894912e6032448680cb11b614443f0881306e625aa064c949097a25cc586881b01921f9c7c989590b8e2cb45f740cb92e6252418982a11f2603164ac8b2d12d5015e325801f006e01ec05e8c13107601ec0048057129e252c04ac62700cf163406c40578c9620ec03d8009012a007c02b852b00ce032c4ad8b2d12ed019e295858d19ce1f8c37f806680af20ec03d8009012a00dc325801f017a03f40d780570252152c586869f10ea0c4406240fd92aa24bc10788e7039e077202bc047003e20ec01b807b012a00240d78129161a08340a18979124a237402b816311ee0c44709814501f9050e41d807b012a00240d781290b1a2bf411641298012206c3f38ce7102623740cd820881fb3e8c1e7890e819725e4313894b097a00f40af88f7121e0afc3228b0c819325b44a48973097a189c57e881910362c1c3f382bf0a2223d401e88da817b2ccc148818b04560caa04ac07b003e192c05e864b006e0254079807b001220ec062cf93018a03244af8991165a260a064c0c911ea23dc4808afd15ba339a064c4bd051a1804064897312fe083c67387e10fca1e04583854f0c2e0afa064c62703a103164a78883116e251c4a4894b12aa19443278b2b0b1a189c57e82431036115422887e720f61c5c2e98d54812b01ec00480371076007c325805f01e602f404a894f1106212445b88d7129223c44a589550ca214b40cd828d0606163431385cb0fc21fac40987810e061aac2a9854f0eb62d9c1ab817102c90256325801f00f602f402f80f3001200dc41d84bd012a238446788db11ba239c673862705da1f9205ecb3305221b7c1d0818b0d36002c16f84ab0be1025629a883b097a192c00f80f3001200dc0cd805711ea23dc2c685cf0fc61bfc00488f70b1a019e58585ec80af20ec29a84bd003e192c01d83030c0217b42f783fd03b6015a02fc30f054100de01b801f0d3e007c3258541068e00dc02f8a2f00ce20ec34d809500f61b7c3478eed00fe01b406581d90476050a04ac037003e192c033805f056d01ee0198bbc80bf17b4286869e806f20ec00f864b00f6025401b82850bde0d1c0f380c4806f032402f8095017a00dc03d883b0c963bb407e81291c0a01b40e5814280db28443e187e1102e1a940364143a1ca259446c8aed03360ffa094c40510a503f601b809500be0324776807b1076007c3258045062e003417184110a7a0f0442940c98622025401b883b00f60a5c062ca73058d02f600f805f006e192c03385ed0bde02f44f885b504ea375459081eb060e0c5a05ec539099a007c32580671e7e2fe42f781db068e025401b883b00f6193c32882ef01a60b8405e8f6303ce0314064890111e223b41a2837907c9032614680c9125e0cb448f86010aa903261bc8f3905a10316454883510de235c46988cf20b60a34300852705a102f629c84cd003e192c0338347168a13e424083f4812b007c325805f0dbe2ccc148874101f9017e02f807a80af10ac3ab8ac2806f)) (q (ReplayFast.packedGroup 6 0x1be01d80050dc620ec077821515a20e8c0ee8377061e0024270806f1f26012447884e70b96171c0fe80a5031e12cc484811b04120a6c347818108260272030c6dd000900ee0028061007603e611b82748077138400280610126013c27e82cd00123064075823517f20d1c872803a81d7199c3348e8d03ba002c53e8747050a34e416d85208127279413a809303ba199c059409386120a6c0278a3f01262c22059c1dd01f2105c14280eb0a410186002800900c21aa419e80fd021a02cc7c3410d800a018407e81058d5220ec1b98ef481fb1a94311810c80c31384762821510361f9c2e384b3000a03f441d86e30c062d6c15380610a9503f640d87e709c23b1410a878b0b8e12cc2e58005102e12f43e184e307b21bfc082850111ae0ff430480891c7103a600286e30d52423441d40ab8a4a14046068e008077067c270813b02663e2c7c68817103620743e187370fce1c0c0558a2b09c6369407e858f07ba00ec46888e50b4a325c0e740ab8156323c57040ab961a0d546648119102e204421488cf11ae02ac3e1873d038606fc6d2812309c5013e0dd80ef010500160a4866d009e1a8c2708bbd02c630640748309000a148c29785310772235c0778f92800b0abc2c880050d8a09a409082490fc2172c24783b102be1aa439480b4800b209441188290f861f9c5158004816b205c408881b0f861cf43f384e70aa62b5c6ae808d016903a65de81631832164470482670d8a04841bb815b009e2ef40b18c190b2238245fc82a3029219b448880e915ae1f843ef88131662064a074c591059a1384468886118b2231c173890d1f26034c0e580e882c7052427082fa82b716445868355102e204416087c3141a1cf413481210a9e154c24a815b02c61e64528878501ea0464275852f078611a45f483ee846320a43f38ad1184625220a4c14900d701ac5de414989c22ef42c88c1902022fe40068f8f177903d6046814b025d013e5de804f1832164407a81490cda075c40b88110f86283439e854f002208641ca849b0c3a064a10cc91f168e249a0a4cbbd02631644035c00d15ca075a027c0f5177a13840808bf90262099c0358175001a3f2c4dd804e80d70084270806a8263099c270810117f204c4010803e826304040ba83d481ef04c45288162800b172c0cd800481eb2ef407a82bd068e30643258011093503d607a841b177a1a8c2708215029203dc04a8101026e03b441d8c190a4a18c4121835d043212642eb801b015630020a4cbbd0d4613840ba813701da08c429281011832072c5cd87690022090c1ae84990156302207ac14901ea428412242679046092640981d681eb13841248101183205245de806501e909260a48bbd1a0e208c124859104b3008460c4249978a2ef20a4c021029100ce01986c0829330648508613177a1a8c0a48ab304921ba20a4c59111a224140a48ad6849313840ba40f5855e2c3407a90e2848b0abc5de8b0d19ee438c4088d1711b5053e336800d06f214441f287e30fca0d041a187c3160e138c2738a2b08ce0f741f380a911f6053c2ed816c83730de417c8e85182600040dc82f906f23a1412241b985f213841bc8e851826066c87280e1044206e405f86df177a11fc13341b985f213841bc8e85182614443f187df0f8628342718da903721b7c05f407d837601f2110c91511a22424485891104422d1a122cc13000220ea11fc30d081508f63748c8283971f3437f8a11104a072c273423b824209a40b14239861630ea119c543196d08be20886e314263aa41f686cd066e0112114c6e30cba0e34708822708261e9208bc65d006a01d408b40878dc6180c32e87b714d617bc04390890416089a111c6e30cba276c36d850f071905563348a2904ea1794509407180e20e7c1c040c182ae003a059c0c1073620b40aa8a3e809702ac059804a843f182c371830d210207b404c8089136a011c08a80f30d9e0baa10ace5f00b7165c2c68bbd0012306201dc03b064a085402d421b83662f820a3c57d16c215d472b814704510856397815e80c3181432e80611d11084635b8b6b064d083e318828d1a4908365978bd7167101ee40b881b0f861bfc03d407d995e01f20f5c1bb195e07aa088c315054103961f58c530a2101d603a80710655016e0cd830300b6039408841178dc6045c4f3420983ba1b3c36884b0840b20045504201929a33545898466828b0e6c264882c81f72b8c07d814483ff12f42b98aa083e3236c0ff894883d701f4737804682a725dc0a9892683c7078c7c2407380e624120f3c4830b9d07965fc837f197608420f1c145099a07cc1c341df83be05120d7c1a30c0206bc4a441a391c625bc4bd81a31255077e0f3836083bb0e8412241d9898e190c24341d780221a9203dc7e700f5050e41287c304b6308a031c35306bd012e0b48142800b018c025800483a7018c025821a82cb012c03181648247018c025812283a3012c03183588323018c0c841cf8096018c64d41cb80c6012c145406980c6012c03441c980c6012c1de41a180c630c2003c063000d065e031804b1851064e031804b0cb5062e0318348830f018c37741718096018c627416d80c61bca0b4c0630dd5058e031804b135d057e031804b0e35056e02580630e2d053e02587108287012c386413d80c6012c10f4137921a23d44b981d31245) (ReplayFast.packedGroup 6 0xe00582a300060072005c2a300160e6c018830d03d242c41738381001e01640ab885880630074151827f0016013400580311826007415181f31baa3734177830f028a0cf4008802f0f1a060c6cd404d8736007436f829101ce05543338401075229f4123400b803a0a8c005827e806f00f40f5400b83e60074151800b18260304009800118323aec00684cd037600dc41d800114e601340298c02806f002c6098ebb03e6000430483b722160e5c13b803703dd014e72f8001177a078c026869305760ba42958438805f204c352400b98322ef4008802f0d461a9440d87e710220074029860300be07ac18c800b042a28340cf807111a22c9c48640718272027c47c80711305027e0e280b511f5002e00e860300be0a8c26685390146180c00e8a2f07320e5c16f80f70015014e5de8131183101360068065021100be00886a3177a0074184802f10421ba434e8c2d145a03fc05f8523042a003402680d3147e0ddc3648827160e3f342e98868809b306424281d512d623d44a485e112dd00c61cd80c4803b007460980050546014c1cd8031009a03144b0404d842a0404002895f18322bf4408873d0aa6049c05e8117070100c6002895f009a23cc0188961001a2bf440c8b0708ce03344a34053803a040404f8bbd182600140298bbd000a257c5ca8961019a001407790e511b2066c57083550155027e18c8101009a00746098005177a027c4af88f31832032c03880ab8032242a038cb0d06aa0bf440882c1141a02aa00ecb81021a04041518117003a1b7c1cd86d701ce01c4200401d803a2ef2073c6df01cd045e08082a8804b00943c5403380021f7c50680328117022c696410d820206545de801d17010136186810118320a8c027809903da38a473a85231b9a0ddc0698bbd0592256400ec0051826000400682a300523064270801d118e18240668be11d8a01341868e7501a607542138484809b00146098001001a011472f802589c23b146a7882510521f0c37f87e709c60f64026401d800a304c014801d01de0094592401d800a304c000800d09c230645f08f931cbe07546a78769104a208c3e186ff0f020b745cd8231182e13fa00dc01b003a0ac2084c00d177a353c72f406580ca209a07fc5f90d361a64186854314e503f61a982b481ef105c07f40c18afe051a038c18500e100de151803701820cea074c33f0f1e1e343b58763056a0c7c77c826302e602340a580f681b3399418d8c56816b0d5470582c10157195c05540af90221dfc39e85530a9e04ac096845508a6176c0e940ab961a204439e86c507120d5411d8a510156154a051c16109ee028c27c40ab81ea2bfa051c4810b0e05644e9408b93fe2e6a03dc08b05a901d631880ae80df24344b5810911e901b64678bfb11bd01861c29046809b138476285c70f1612cc55a8500808f05ec467403b82a625aa002c005009a13840238ec5042a00ec00481d7102e206c37f87e70f1608b42e98152808f013400280090d4613842c080610c16004403790e5008e01d420b841507ee118c043806d0156076427383111aea384c18380a50102144c15680a31af227d203ac00500c201bc008804d00ea197403d80ab89c24394351806d09c60574767407b800a01d4030860b05ea19740378011009a00ec0048c190d4601b410c83cf17f206e445d407580c2182c2f6406f8c16320c29e841105ea1464366840480c3001401d804d008a0184043800d0d46004453981d700da206416e8065960e01e2030c609190614f420886e3088d0136002804d15d218242a48b5b00c2019409a4061842a013430485491cbe01ec0eb404d80de0014026883b0dc61974301822304f61b6c1158075044d0136336809d000a002460c806121b608542708f930022075c02680ab0486206c05a8493078e1f9c3928ad10f3d01863368060818b1b8c51b40ab89c23e4c351804d018a00440eb8243102e206c24987c30dfe1f9c12d80aa80df00ec002800909c201bc36780d90c120d1c85085ef09823aba06cc00500de1b8c41d86cf01b203a486d82150bda0ff4026c4e11f261a8c02680c481d30364002806f0d9e17bc002806f0dc6138401d80d9001a20ec0048eaf036e1a3c26f906f14e6004413980ae81b3001403786e310760276305800d03ae19142fc809c80df09ec60e800500de180c5ad8541022d01be41d827b183a018653980110d4a2064583800d00f100ee002803b061e0184037839b0da22fe40a880110f6e102c41d8a73001a0692037c0050076018403780f3007603bc27088c71f26001407486e300c201bc10a830f009203f415180d9095617b444b86910d4a205c40d87c30fce139c2e580a5031e049207ec03b118e03a401d80ef09c23e4c00286e3107608540048c191f0e205c408881b0f861bfc39e87e71456139c271855315a20234089894881d3001401d830f02a2102c3db800d14e6004441d8273039901be077830f0d9a10045fb85e71d25018601d80ef042a0c3c00280091832138473380610cba199c41d81dd01b2002c14d82a302ce3a4c46386d91e3e3e2c5fc81ed1f26205c40880e915c21dac39e884911e2253c48481990a9e32042d7816480c3001403081dd0de2001403082350076399c077821500123064371821f1f0e205c408881b0f861cf43f3854f089a01ba04ec01100f1))) (q (q (ReplayFast.packedGroup 6 0x29403f807707d60364478407f82a60a643eb405f80be09ec000883b15d200d401d8c19001a2e04035c1cd00cb12f429d8e6911f1017e01a84fd15d23e4c000883b062600ec60c805b00062fe436f8bbd00be22644468bc301160b24412882310520f241fe80d30ed2037406f87770ec61f9c2e5818f00ca17cc0ed882f049e12241d98d5f16de0c7c0d6816d032e08740af40658c1619c202fc6df00022ef401a84fd15d23e4c1898003007630640068d4f03aa209406986ff13f228fc7438b9b03ea3b941d5804907fa3fdc348824e807700d402d800902ea005c41d8bbd00062fe4609800512ba18c47054023806a05d401d84fd00460254374908280bb001400b8c1280772ef402d84fd00062fe4177831106260c247628899111a2f0c11c8825105220ac3b48b8301b6037c3e187770dfe1f9c38185011076233c0a6900f1ca633541e48341039100d6018803509fa00245de800317f2005c776800d1826385479d4035806a007e063803d003d00d660c80350a4614b42958d7511c2233c46b8031104220ec18488df0076226201ac4fd01f600d444c80db117501661a28627015e1aaa01dc66d0c4a00345b880710ffd00d60018c1900b613f469587cd0dfe204c3f18825006a02fc04b8ca9001a43446a78bbd00521b7c2e18afd182500d627e80fb183234ac3ea877d00062fe444c889f153500c6000802f8032304a015c603045100a6186821f0815008600180f0803b23ac488837f041d000e010802b0c4600a40018899063200446098001002e1adc8628c190dbe2ef42c8801c804300ac31180590022304c72b857d0d6a00bc3488021099a35c41f98f3e804300840178609009200ac0088c130c46016472b857d0d6a1a4c348800311321b7c5de8001001a005c60c80290b221b04412876b218a0d9c19e808d199e029486482b4805f00ac0088c130c46016472b857d0d6a000c44c86df177a000400680171832008401485910d8220ac38188250ed6431419e802f011a20ec15082ef070a0ed47b2828d0c4a23ea017c4cd0a7204a2015c02f1832000c010802b113200d45de80011826180c0188a7f042a386a018c07f04dd00be017802b0002304c3528817006a2ef43018029004201640018899062e03b45178071026d00be014802b0002304c3528811141a1534301802100b2000c2a38b5b177a0b142e980ec8057008402c800d005600bc00b80310dbe309402e8e5f14e6073429581ff107500c60178017183200ac00680290042000c44c8319177a2f843608827160e20ec00e9038805f00ac6098215005e0024035402f9832016401d882105de00ac60982150052003401084e10006226418c883b0d4a00bc40b88110f1a1ff4121876b0e7a40e42a98a0906aa2be40188dd8805700ac60c8009002e08f401dc02918260034010803b0ffa204c082402b80b2133400680210056065460986a510322c1c09f803b94e601e441b8fcc80570164266813f177a00340108a730b221b04032883a80530a74014826f183100a6014802b1826000c00c8bbd0b22099c721402b8042000c02c801f0052304c14e8009183200d401d8dd5001a000c44c8215034600ac313822d12d900ae0d1802f0f9a1ff401581af00f100ee0148035001a002460c8c130006008402c801f11320a5c008802f0f9a1ff401d802b16e2068a015c8cf0a8a23d2010c0590c16008414e8d75195214e40ef868e8043016402f8021013e019c02c860b1452000c01586e8813f016430580211452017c609803d0006024401a822f00221a9440b881b0ed61f9c2788057014a365202bc539099a002c27c83f5079a015a047c5c70b9612f413040218042016401e80031132017c6098c1900221a9440b86ff011e24342a288d0811f000c44c8059007a017c60980110d4a027c0ed881b0fce205c37f82150c16397c2f983fd011e142204fc0031132304c00886a510361f9c40b82150122027c48681b511a1027e3bb82d7011f1bfc0088c19007601c446d878b020e2be2038c6ff00e1017e02c803d0136017c046c00311321b7c5de8001001a005c06488250dfe306401d8c2100e3151444e405f802e00040068059013600f400180910c16226461286990a460174038805f122a242413288d080e325b44b7896b129207c431285fb0409017e02c803d000622643b4809b0c16077c00b8c1903f222ec06d85450faa1a3c38f877d00fe294c16b83bf035607843a68187014e094a02ec58b043501665c08005182601640ca86df0366162c02e827b000a304c0148003113212fc0da89710459017602c8b81000a304c36f81b30b1606541258117017a000401481011832000c0fb821106ce05fc02e883b183a01240e6805f014a01c408e811b0d2e397c04683fd1c5d0236562850107d61bfc3f1800e80e30eec0c48e770bed017e2738a110b8101760bf83171792034434d869d0c12093202ccb81000a304c0018899177a00a40808c190632164400e8c6c806b180c32e80350dc63ecc13e80bb1d121edc34484ab041617c2029c90b05e2280c031807b176602dc39380e2809b05ac1c1805c8063052c04681a7079605b40b487430e4a03d405b838317650076178874f0bc6293c41288230ed206ac3b587810aa6153c047816f079605b43a180f501fa04ba007c96b19ce2532005c5390405) (ReplayFast.packedGroup 6 0xc5fc8899177a00fc86e8091111a042a00cc001002a000c00bc6df0525001e003801709c203340778001002a088400a8001002e001c077804f09c203348368a73033e43943b4801911be233c46b8077097a08342ea85d70c6618d4025884e8033000c5fc8007002a005c27080cd01de013c0cf90e5005d005e003801500062fe4007801712160cfc077804f033e16747b74017800e005c07c80eb01661b7200bc00f177a001c000801500062fe401280ef033e005c6098f8b003a341c3c681e4802f001c00080ef004a01141f68bbd00062fe400b800d0075003e000883a800f003c5c080070002005400c830f004200440f6809901e601f408a83a505d612b42624021800220ec0028c130012306436f827b001a01ac72f4019800e003c2a58099000200540018bf90022002460c8ff9001a397c0328140800f001c007800317f2231c00c8c1900122ef402e906112b1006600788c71d8a153430480070002000c5fc801912c225645f888d9067e066c01585cb177a1fac04490308033231c007801918263b142a6800317f2001c000801500421b7c5de8be1005a12fc1bf80330d8a022c08781428043231c0078ec500062fe400380151b02067c01088db005f02c419f8c768043000c00a80011ff2016c0018bf9002a067c3b4833f19921e5c467828d03621e3c3ed87e3031a0df42a98e0106f60c740c588e10c56070c1204007801e000400a883d1216243448a8507000a1494609802f0012306436f80210c4608fc475828d001a244c29d8909118e234456b819b0fc61f940f387c3160e12ec27384e3219617642ed80a9000d00be00a890d001e242c0018bf9177a0dfc01f825507fa0e92007c025001d00ae1bf8c46804b005401b400f801e00460018bf9002a00fa007c001002a000c5fc80091832003c4638c250dbe304c41d821510f201bc408873d196a000c5fc8001002a21e440e87031f1600444758c5711a1004600a80031f1600045fc8879103a1c0c3eb881b0fce205c3b5819f085201b4504818d038e14b41bd8190801f000c5fc80091832000400a8011185a20ec36f8c1310f201bc40d87e719ce01d400740118022009401788da804b14ac01240118002003441d82150061000602087b705de00046098005002a000c5fc80111216341c47287750f1a00ac44c801f16a22f6418a81fb11e500ae02087b70002304c1878019019a021a008c0410dc6180c7358a2900220a9c01540118002304c30180410dc628a410a80cf16b6148c0048c19002a000c7c58bf91132030c00886ad102e207403887031be2236a020c00317f2005401f8bbd0002304c002800317f20054020890b1a0e0dfc3c68823072221c465d8bc300a230642c5821509aa1be42a080608083005401b803d177a000c0008c13054a00540018bf9042a01cc84b8bc2806b00346098eed000a09cc4a3402f8a6a2522012c52d11ad007e6098025000a436200cc00500062fe451e881b0fce23640cd8ec5042a172a00ac0150002003400a80011076006400a800317f2007c017906f10c62ba406b80ef0bf21b7c44c8bbd1376209c4148b070fce01e400b8251057609ac60c402f803e006400a8001052e439400b8c19008229cc01a802f177a024c2de82111132227c1bb833d008e012446b88f105762cd2024c00317f2053c45d404791b20f944a3403180622004047402f8032005400082970d7a00ba01ac017183200040018bf90dbe00d45de4041802a005c60c801900020a5c00f90e500062fe418880bf0102020c36f8899177a26ec2c888290fce023a017c25f0b222bd200fc00317f2005401786df177a006404d8001003e0a5c00b803b983200d62c880310ff62834545403194e601e415d84bd0cee3d9431290ce805f006400a8001003e0a5c2668539145a271427780568047066c38e40198032397a00ac01900062fe46098005004600544a48959042a007c01888db12de14d40f887e1102606744b54015804600d43058049002a05f40178093099a2b8a017c023005e00d400a8309182600143748a2d013a2582014c00d1609005601180350c1601240178c13000a000c01480a1107625743188014805300d43058028806b304c002800317f241bc01d8035062228bc46c8f6b21b23a1201dd06f005e0c248288a2f01261ba201ad06f005300bc609889f1132000c5fc8179008e089451e4025982600140018bf91ed605da011cae9004600c414b402395d2304c002801900062fe44ac88db10420bbc184817b113100660018bf909fa00d401d8c19004a304c002801912c20d1451e8817103620743bb87e70e06339c4a38ae900462e740149074804b000441d84fd006a017c762803b1832016c0018bf900fe182401288d9211e226418490510dbe2ef402088f3051a160a012c03500fe182420d84fd00be3b1400080030076306402d808d004a35cc022869b001a1b7c5de8041039634dc36088990ed2037441180b90f02044a046c4fd006a017c762805b0006237c0618ad720a200cc21140258076306430484fd006a017c762800100062fe402d8025177a1b7c828821111320cf48478953106a238482d8170804b1824000805b09fa00cc006802480ff13f401a805f1d8a00040018bf90076306402d854b1aea2bd404787e30fc21fac3e186ff0f021c0c27384e30aa6)) (q (ReplayFast.packedGroup 5 0x2fe4003889906f2003417880170eee0b4c0ed800918322e9c02d833f0ed6006c37f80011076238402c8c13010a148c4fe8256802f000c5fc800700222ef40048c191132003419f8379001e1e0c3c787db102e0c7c65c88c50d52304c36f801300b609ec80088350279004e00588db001e1b7c13d401180062fe40008011104a00a2008c00b042a002c000801112de001c44c800d05e200540018777149a076c5fc8c3b01a6004c19f876b056607040e381bd06f20ad403d80a500361eac0078b85004e20ac4f783150e060df403188c5076a0974056818b031e0a04850872d023e046c109894903a2148c01c85f9085900460068013000e2264178800317f20cfc3b582b303820de43bb82b500f6293400d800f03f2002c0158a0710561c0c0318017002213842ea81a0802f001c44c800d05e2000c5fc8379067e281c4158703076a0a043b582b30eee29340ed81bd001e0c5430582128027001c44c800d05e2000c5fc833f06f2003c0fc800b12d63b4442b80d5140e08e452788df104a208c41580df01ba1bfc3b18703063e09740d490a1129a14ac0344011940e20ac38182f1067e097441286ff0472037406f8ec500d1003e008801518da00040018bf9000e20ec44c833f001e335461f400f8002002c41d800f0f1a1e4c68387e718261b7c6128e5f00b62b3c0e6400f804a304c00880090031002e000800f10760044007801d000229cc004800b003a000400a8003002e00d2007c00317f200540038899003a002c0078bbd111a035c000802d0122004c81690e5003e242407288d0803f000c5fc8015000e226400e800b001e2ef444680d70122004c81690e501c201dc05c825880274394485894710e2236419f87930336008c02a89ef0fce12d40748b04801f002c003800f01ae007a007c0090032002e005800d802a31b2005c01d0006001c44c800117f20cfc1788021001e00bc53988f9001a0ad4052800a801b0074000876d160e003447d862500f1002e2668539003a001c00a8003001613e41fa8013057209fa017c0071132007404d8c131922029401e80568043000441d80071132000c5fc833f06f200740008c410f1e1dac407800d040100760338021003a009460986df19050096003889900062fe41bc8001002a00144b0890b03fa23ca010c00317f2007435e84fd002a001c44c8207182600147c586a9102e20743b587770e0600847b5890b05e20ad402680528043000c00e86bd040e00546098f8b0d52207438188170eee1dac309853d000e22645fc84cd046604441778df313e60ad40de83791ac237fc5ec80a503b6034c14084f90ebe27ea00ec007002a) (q (ReplayFast.packedGroup 2 0x2562000c00900020054005800317f2001c0088bbd1076003419f889906f2003c46d903d17661e343c98d070fce304c36f8b7b0a222522004c00317f2001c44c8379001a0bc400b877705a6076c02d86ff0ed60cfc007860b00120c5401e82b3037a17cc10b83fd0086312c280400980222ef4007860b0006) (ReplayFast.packedGroup 0 0x2da4007800b00222ef400480010206004c6098005007a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1866941 : (runProg 6 (evenMask 217) (s1866941,get4 s1866941 0) p1866941).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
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
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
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
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h32 h46 h48 h49 h60 h64 h114 h115 h117 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u49 := posOk (f:=f) (i:=49) ((cell (p:=z) (x:=48) (s:=0) (by decide) (by decide)).mpr h49)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u112 := (R u48 Z2435 48)
  have u113 := (R u49 Z2488 49)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u57 (R u49 Z2916 49) 57)
  have u59 := (R u57 (R u49 Z2920 49) 57)
  have u61 := (R u57 (R u49 Z2923 49) 57)
  have u41 := (R u57 (R u49 Z2926 49) 57)
  have u25 := (R u57 (R u49 Z2927 49) 57)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1866941 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3829,(R u1 Z5 1),(R u1 Z5 1)⟩,Z973,Z1751,Z2666⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3952,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1163,(R u70 Z1949 70),Z2906⟩,⟨⟨Z526,Z4046,Z526,Z526⟩,Z1389,(R (R Z2191 u41 41) u59 59),Z3337⟩,⟨⟨(R u71 Z723 71),Z4139,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 Z1539 32),(R Z2376 u112 112),Z3591⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3881,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1019,Z1802,Z2716⟩,⟨⟨(R u65 Z412 65),Z3975,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u121 Z1252 121),(R u71 Z1993 71),(R Z3103 u123 123)⟩,⟨⟨Z577,Z4066,Z577,Z577⟩,(R (R Z1451 u25 25) u61 61),(R Z2222 u123 123),Z3390⟩,⟨Z792,Z1578,Z2395,Z3644⟩⟩,⟨⟨⟨Z164,Z3909,Z164,Z164⟩,Z1079,Z1846,Z2794⟩,⟨⟨Z457,(R Z4002 u114 114),Z457,Z457⟩,Z1306,Z2043,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z625,(R Z4087 u60 60),Z625,Z625⟩,(R u32 Z1483 32),Z2259,Z3443⟩,⟨Z854,(R u1 Z1644 1),(R u48 Z2442 48),Z3708⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3932,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u7 Z1122 7),(R (R Z1902 u69 69) u117 117),(R u115 Z2839 115)⟩,⟨⟨Z495,(R Z4027 u117 117),Z495,Z495⟩,Z1356,Z2117,Z3292⟩,⟨⟨(R u70 Z676 70),Z4119,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1513,Z2313,Z3524⟩,⟨(R Z921 u51 51),Z1698,Z2560,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3854,(R u65 Z25 65),(R u65 Z25 65)⟩,Z981,Z1773,(R u115 Z2681 115)⟩,⟨⟨Z368,Z3958,Z368,Z368⟩,Z1176,Z1958,Z2910⟩,⟨⟨Z539,Z4051,Z539,Z539⟩,Z1405,(R (R Z2196 u41 41) u59 59),Z3352⟩,⟨⟨(R u71 Z730 71),(R Z4151 u114 114),(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 Z1544 32),(R Z2381 u112 112),Z3613⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3885,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1035,Z1823,Z2756⟩,⟨⟨Z425,Z3979,Z425,Z425⟩,(R u121 Z1260 121),(R u71 Z2000 71),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨Z590,(R Z4072 u117 117),Z590,Z590⟩,Z1460,Z2227,Z3415⟩,⟨(R u1 Z804 1),(R Z1583 u96 96),Z2419,Z3653⟩⟩,⟨⟨⟨Z190,Z3915,Z190,Z190⟩,(R u70 Z1093 70),Z1850,(R (R Z2804 u114 114) u117 117)⟩,⟨⟨Z466,(R Z4009 u60 60),Z466,Z466⟩,(R Z1320 u122 122),(R Z2062 u112 112),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u6 Z635 6),Z4103,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1487,Z2269,Z3491⟩,⟨Z868,(R u49 (R u1 Z1656 1) 49),(R u48 (R Z2457 u46 46) 48),Z3715⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3936,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u7 Z1130 7),(R u6 Z1912 6),(R u115 Z2850 115)⟩,⟨⟨Z504,Z4031,Z504,Z504⟩,(R Z1372 u123 123),(R (R Z2141 u41 41) u58 58),(R (R Z3314 u96 96) u112 112)⟩,⟨⟨(R u7 Z688 7),Z4123,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1525,(R Z2323 u125 125),Z3564⟩,⟨Z929,Z1705,(R u115 Z2630 115),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3873,(R u65 Z32 65),(R u65 Z32 65)⟩,Z988,(R u115 Z1780 115),Z2691⟩,⟨⟨(R (R Z391 u25 25) u41 41),(R Z3965 u114 114),(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,Z1202,(R u7 Z1968 7),Z3095⟩,⟨⟨Z553,(R Z4056 u114 114),Z553,Z553⟩,Z1416,Z2203,Z3375⟩,⟨⟨(R u48 Z746 48),(R Z4160 u117 117),(R u48 Z746 48),(R u48 Z746 48)⟩,Z1549,(R u48 Z2385 48),Z3617⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3899,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R Z1056 u69 69) u117 117),Z1827,Z2764⟩,⟨⟨Z437,Z3985,Z437,Z437⟩,(R Z1290 u25 25),Z2005,Z3199⟩,⟨⟨(R Z602 u5 5),Z4076,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1468,(R u48 Z2236 48),Z3427⟩,⟨(R u65 Z824 65),(R u32 Z1590 32),Z2424,Z3660⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3919,(R u6 Z258 6),(R u6 Z258 6)⟩,(R u70 Z1100 70),Z1860,Z2810⟩,⟨⟨Z473,Z4016,Z473,Z473⟩,(R Z1343 u25 25),(R u121 Z2098 121),Z3247⟩,⟨⟨(R u6 Z650 6),Z4109,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u32 Z1492 32),(R (R Z2298 u41 41) u46 46),Z3505⟩,⟨Z882,(R u65 Z1679 65),(R (R u48 (R Z2461 u46 46) 48) u64 64),Z3721⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3944,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1146 71),(R Z1926 u46 46),(R Z2880 u64 64)⟩,⟨⟨Z512,Z4036,Z512,Z512⟩,(R u32 Z1376 32),Z2156,Z3320⟩,⟨⟨(R u7 Z700 7),(R Z4129 u60 60),(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1530 u96 96),(R Z2328 u125 125),Z3570⟩,⟨(R u115 Z937 115),Z1721,(R u115 (R Z2643 u113 113) 115),Z3780⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3877,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1002,Z1794,(R u49 Z2706 49)⟩,⟨⟨(R u65 Z405 65),Z3971,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1215 u96 96),(R u7 Z1977 7),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z567,Z4061,Z567,Z567⟩,Z1428,(R Z2217 u123 123),Z3384⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z4164,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,Z1572,(R u48 Z2389 48),Z3632⟩⟩,⟨⟨⟨Z141,Z3905,Z141,Z141⟩,(R u6 Z1073 6),Z1834,Z2770⟩,⟨⟨Z447,Z3993,Z447,Z447⟩,(R (R Z1294 u25 25) u58 58),(R u48 Z2022 48),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z616,Z4081,Z616,Z616⟩,(R Z1479 u125 125),Z2252,Z3436⟩,⟨(R u65 Z835 65),(R (R u32 Z1611 32) u64 64),(R Z2430 u112 112),Z3672⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z3926 u114 114),(R u70 Z277 70),(R u70 Z277 70)⟩,Z1110,Z1880,Z2821⟩,⟨⟨Z481,Z4021,Z481,Z481⟩,(R (R Z1348 u25 25) u59 59),(R u121 Z2106 121),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u70 Z668 70),Z4113,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u32 Z1497 32),Z2304,Z3517⟩,⟨(R Z897 u114 114),Z1693,(R u57 (R u49 Z2505 49) 57),Z3735⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3948,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1153 71),(R u70 Z1941 70),(R Z2885 u64 64)⟩,⟨⟨Z521,(R Z4041 u114 114),Z521,Z521⟩,(R u32 Z1381 32),(R Z2167 u122 122),Z3328⟩,⟨⟨(R u71 Z714 71),(R Z4135 u117 117),(R u71 Z714 71),(R u71 Z714 71)⟩,(R u32 Z1535 32),Z2363,Z3577⟩,⟨Z951,(R Z1744 u114 114),Z2647,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3830,(R u1 Z6 1),(R u1 Z6 1)⟩,Z975,Z1757,(R u115 Z2678 115)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3955,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u32 Z1168 32),(R u70 Z1950 70),Z2907⟩,⟨⟨Z527,Z4047,Z527,Z527⟩,(R u32 Z1392 32),(R Z2192 u41 41),Z3339⟩,⟨⟨(R u71 Z726 71),(R (R Z4148 u114 114) u117 117),(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 Z1540 32),(R Z2377 u112 112),Z3593⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3882,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1022,Z1803,Z2753⟩,⟨⟨Z417,Z3976,Z417,Z417⟩,(R u121 Z1255 121),(R u71 Z1994 71),Z3158⟩,⟨⟨Z578,Z4067,Z578,Z578⟩,(R (R Z1453 u25 25) u61 61),Z2223,Z3405⟩,⟨(R u1 Z795 1),Z1579,Z2398,Z3645⟩⟩,⟨⟨⟨Z187,Z3910,Z187,Z187⟩,(R u70 Z1086 70),Z1847,(R (R Z2800 u114 114) u117 117)⟩,⟨⟨Z459,(R Z4005 u117 117),Z459,Z459⟩,(R Z1317 u122 122),Z2049,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z627 u69 69),Z4088,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u32 Z1484 32),Z2263,Z3445⟩,⟨Z856,(R u1 Z1647 1),(R u48 Z2444 48),Z3710⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z3933 u60 60),(R u7 Z286 7),(R u7 Z286 7)⟩,(R u7 Z1126 7),(R (R Z1904 u69 69) u117 117),Z2840⟩,⟨⟨Z496,Z4028,Z496,Z496⟩,Z1365,(R (R (R Z2138 u41 41) u46 46) u58 58),Z3295⟩,⟨⟨(R u70 Z677 70),(R Z4120 u60 60),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1514,Z2315,Z3530⟩,⟨(R Z924 u51 51),Z1699,(R Z2567 u58 58),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3861,(R u65 Z26 65),(R u65 Z26 65)⟩,Z982,Z1774,(R u115 Z2682 115)⟩,⟨⟨(R u1 Z370 1),Z3959,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u32 Z1178 32),(R u7 Z1962 7),Z2911⟩,⟨⟨Z550,Z4052,Z550,Z550⟩,Z1409,Z2197,Z3353⟩,⟨⟨(R u71 Z732 71),(R Z4152 u114 114),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1545,Z2382,Z3614⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3886,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1041,Z1824,Z2757⟩,⟨⟨Z431,Z3980,Z431,Z431⟩,(R u121 Z1261 121),(R u71 Z2002 71),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩,⟨⟨Z596,Z4073,Z596,Z596⟩,Z1462,(R u48 Z2228 48),Z3417⟩,⟨(R u49 (R u1 Z808 1) 49),(R Z1584 u96 96),Z2420,Z3654⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3916,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u70 Z1095 70),Z1851,Z2806⟩,⟨⟨Z468,Z4011,Z468,Z468⟩,(R Z1321 u122 122),(R Z2063 u112 112),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u6 Z638 6),Z4104,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1488,(R Z2271 u112 112),Z3498⟩,⟨Z872,(R u49 (R u1 Z1659 1) 49),(R (R u48 (R Z2458 u46 46) 48) u64 64),Z3716⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3937,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1139 71),(R u6 Z1918 6),(R Z2856 u117 117)⟩,⟨⟨Z506,Z4032,Z506,Z506⟩,(R Z1373 u123 123),(R (R (R Z2142 u41 41) u46 46) u58 58),Z3317⟩,⟨⟨(R u7 Z691 7),(R Z4125 u114 114),(R u7 Z691 7),(R u7 Z691 7)⟩,Z1526,(R Z2325 u125 125),Z3566⟩,⟨(R u115 Z931 115),Z1707,(R u115 Z2639 115),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3874,(R u65 Z33 65),(R u65 Z33 65)⟩,Z999,(R u115 Z1784 115),Z2693⟩,⟨⟨(R u65 Z396 65),(R Z3966 u114 114),(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1210 u96 96),(R u7 Z1971 7),Z3096⟩,⟨⟨Z557,(R Z4058 u117 117),Z557,Z557⟩,Z1417,Z2205,Z3376⟩,⟨⟨(R u48 (R u32 Z749 32) 48),(R Z4161 u117 117),(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,Z1550,(R u48 Z2386 48),Z3618⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3900,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1057,Z1828,Z2765⟩,⟨⟨Z440,Z3986,Z440,Z440⟩,(R (R Z1291 u25 25) u58 58),Z2011,Z3200⟩,⟨⟨Z609,Z4078,Z609,Z609⟩,(R Z1476 u125 125),Z2238,Z3432⟩,⟨(R u65 Z826 65),(R u32 Z1599 32),Z2425,Z3663⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3920,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1102 70),Z1866,Z2814⟩,⟨⟨Z474,Z4017,Z474,Z474⟩,(R (R Z1344 u25 25) u59 59),(R u121 Z2100 121),Z3257⟩,⟨⟨(R u70 Z661 70),(R Z4110 u60 60),(R u70 Z661 70),(R u70 Z661 70)⟩,(R u32 Z1493 32),(R (R (R Z2299 u41 41) u46 46) u61 61),Z3510⟩,⟨(R Z894 u114 114),(R u65 Z1681 65),(R u57 (R u49 Z2493 49) 57),Z3722⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3945,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1148 71),(R u70 Z1935 70),(R Z2881 u64 64)⟩,⟨⟨Z513,Z4037,Z513,Z513⟩,Z1377,Z2161,Z3321⟩,⟨⟨(R u7 Z701 7),Z4130,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1531 u96 96),Z2360,Z3572⟩,⟨(R u115 Z939 115),Z1724,(R (R u115 (R Z2644 u113 113) 115) u123 123),Z3782⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3878,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1003,Z1799,(R u49 Z2707 49)⟩,⟨⟨(R u65 Z408 65),Z3972,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u121 Z1246 121),(R u7 Z1978 7),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z574,Z4062,Z574,Z574⟩,Z1431,(R Z2219 u123 123),Z3385⟩,⟨⟨(R u48 (R u32 Z758 32) 48),(R Z4165 u60 60),(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,Z1573,(R u48 Z2390 48),Z3635⟩⟩,⟨⟨⟨Z161,Z3906,Z161,Z161⟩,(R u6 Z1074 6),Z1835,Z2771⟩,⟨⟨Z450,Z3995,Z450,Z450⟩,Z1298,(R u48 Z2025 48),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z618,(R Z4083 u114 114),Z618,Z618⟩,(R Z1480 u125 125),Z2253,Z3437⟩,⟨(R Z840 u113 113),(R (R u32 Z1612 32) u64 64),(R Z2431 u112 112),Z3675⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z3929 u117 117),(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1113 7),Z1883,(R Z2829 u51 51)⟩,⟨⟨Z484,Z4022,Z484,Z484⟩,Z1350,(R u121 Z2107 121),(R Z3262 u123 123)⟩,⟨⟨(R u70 Z670 70),Z4114,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1500,Z2306,Z3519⟩,⟨Z898,Z1694,(R u57 (R u49 Z2506 49) 57),Z3737⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3949,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1155 71),(R u70 Z1944 70),Z2889⟩,⟨⟨Z522,(R Z4043 u117 117),Z522,Z522⟩,Z1383,(R Z2168 u122 122),Z3331⟩,⟨⟨(R u71 Z717 71),Z4136,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1536 32),Z2365,Z3578⟩,⟨Z952,(R Z1745 u114 114),Z2659,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3831,(R u1 Z16 1),(R u1 Z16 1)⟩,Z976,(R Z1769 u51 51),(R u115 Z2679 115)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3956,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u32 Z1172 32),(R u70 Z1951 70),Z2908⟩,⟨⟨Z528,Z4048,Z528,Z528⟩,Z1403,(R (R Z2193 u41 41) u59 59),Z3341⟩,⟨⟨(R u71 Z727 71),(R Z4149 u114 114),(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 Z1541 32),(R Z2378 u112 112),Z3596⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3883,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R Z1027 u5 5),Z1809,Z2754⟩,⟨⟨Z421,Z3977,Z421,Z421⟩,(R u121 Z1257 121),(R u71 Z1997 71),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨Z579,Z4068,Z579,Z579⟩,Z1455,(R u48 Z2224 48),Z3412⟩,⟨(R u1 Z798 1),(R Z1581 u96 96),Z2399,Z3651⟩⟩,⟨⟨⟨Z188,Z3911,Z188,Z188⟩,(R u70 Z1089 70),Z1848,(R (R Z2801 u114 114) u117 117)⟩,⟨⟨Z460,(R Z4006 u117 117),Z460,Z460⟩,(R Z1318 u122 122),(R Z2059 u112 112),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z628 u69 69),Z4089,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u32 Z1485 32),Z2264,Z3446⟩,⟨Z860,(R u49 (R u1 Z1650 1) 49),(R u48 Z2453 48),Z3712⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z3934 u60 60),(R u7 Z287 7),(R u7 Z287 7)⟩,(R u7 Z1127 7),Z1905,Z2841⟩,⟨⟨Z500,(R Z4029 u60 60),Z500,Z500⟩,(R Z1370 u123 123),(R (R Z2139 u41 41) u46 46),Z3301⟩,⟨⟨(R u70 Z679 70),Z4121,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1516,Z2317,Z3548⟩,⟨Z926,Z1701,(R u115 Z2626 115),Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3866,(R u65 Z27 65),(R u65 Z27 65)⟩,Z985,(R u115 Z1775 115),(R u115 Z2683 115)⟩,⟨⟨(R u1 Z373 1),Z3960,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u32 Z1181 32),(R u7 Z1965 7),(R u121 Z2944 121)⟩,⟨⟨Z551,Z4053,Z551,Z551⟩,Z1410,Z2198,Z3372⟩,⟨⟨Z735,(R Z4158 u117 117),Z735,Z735⟩,Z1546,(R u48 Z2383 48),Z3615⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3895,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z1053 u69 69) u117 117),Z1825,Z2758⟩,⟨⟨Z433,Z3981,Z433,Z433⟩,Z1263,(R u71 Z2003 71),(R (R (R Z3183 u46 46) u58 58) u61 61)⟩,⟨⟨Z599,(R Z4074 u60 60),Z599,Z599⟩,Z1465,(R u48 Z2230 48),Z3424⟩,⟨(R u49 (R u1 Z811 1) 49),(R Z1585 u96 96),Z2421,Z3656⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3917,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u70 Z1097 70),Z1852,Z2808⟩,⟨⟨Z469,Z4013,Z469,Z469⟩,Z1322,(R u121 Z2093 121),Z3245⟩,⟨⟨(R u6 Z644 6),(R Z4106 u114 114),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1490,Z2276,Z3500⟩,⟨Z873,(R u65 Z1670 65),(R (R u48 (R Z2459 u46 46) 48) u64 64),Z3718⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3938,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1142 71),(R u6 Z1921 6),Z2859⟩,⟨⟨Z507,Z4033,Z507,Z507⟩,(R Z1374 u123 123),Z2150,Z3318⟩,⟨⟨(R u7 Z694 7),(R Z4127 u117 117),(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1528 u96 96),(R Z2326 u125 125),Z3568⟩,⟨(R u115 Z933 115),Z1710,(R (R u115 (R Z2641 u113 113) 115) u123 123),Z3776⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3875,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1000,(R u115 Z1786 115),(R u49 Z2701 49)⟩,⟨⟨(R u65 Z399 65),(R Z3969 u117 117),(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1213 u96 96),(R u7 Z1974 7),Z3097⟩,⟨⟨Z562,Z4059,Z562,Z562⟩,Z1421,Z2207,Z3380⟩,⟨⟨(R u32 Z751 32),(R Z4162 u60 60),(R u32 Z751 32),(R u32 Z751 32)⟩,Z1553,(R u48 Z2387 48),Z3619⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3903,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u6 Z1063 6),Z1829,Z2766⟩,⟨⟨Z442,Z3987,Z442,Z442⟩,(R (R Z1292 u25 25) u58 58),(R u48 Z2016 48),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z610,Z4079,Z610,Z610⟩,(R Z1477 u125 125),(R u48 Z2241 48),Z3433⟩,⟨(R u65 Z830 65),(R (R u32 Z1609 32) u64 64),Z2427,Z3665⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3921,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1103 70),Z1869,Z2815⟩,⟨⟨Z477,Z4018,Z477,Z477⟩,(R (R Z1345 u25 25) u59 59),(R u121 Z2102 121),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u70 Z664 70),Z4111,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u32 Z1494 32),(R (R (R Z2301 u41 41) u46 46) u61 61),Z3512⟩,⟨(R Z895 u114 114),(R u65 Z1684 65),(R u57 (R u49 Z2496 49) 57),Z3724⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3946,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1150 71),(R u70 Z1938 70),(R Z2883 u64 64)⟩,⟨⟨Z516,Z4038,Z516,Z516⟩,Z1378,(R Z2164 u122 122),Z3323⟩,⟨⟨(R u7 Z704 7),Z4131,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1533 u96 96),Z2361,Z3574⟩,⟨(R u115 Z942 115),(R Z1742 u114 114),(R (R u115 Z2645 115) u123 123),Z3817⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3879,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1006,Z1800,(R u49 Z2712 49)⟩,⟨⟨(R u65 Z409 65),(R Z3973 u60 60),(R u65 Z409 65),(R u65 Z409 65)⟩,(R u121 Z1249 121),(R u71 Z1988 71),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z575,Z4063,Z575,Z575⟩,Z1442,(R Z2220 u123 123),Z3386⟩,⟨⟨(R (R Z789 u96 96) u112 112),(R Z4166 u60 60),(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,Z1575,(R u48 Z2392 48),Z3641⟩⟩,⟨⟨⟨Z162,Z3907,Z162,Z162⟩,(R u6 Z1076 6),Z1837,Z2776⟩,⟨⟨Z451,Z3997,Z451,Z451⟩,Z1301,(R u48 Z2028 48),Z3211⟩,⟨⟨Z619,(R Z4085 u117 117),Z619,Z619⟩,Z1481,Z2257,Z3439⟩,⟨Z845,(R (R u32 Z1613 32) u64 64),(R Z2432 u112 112),Z3691⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z3930 u117 117),(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1116 7),Z1889,(R u115 Z2837 115)⟩,⟨⟨Z490,Z4023,Z490,Z490⟩,Z1351,(R u121 Z2109 121),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u70 Z673 70),(R Z4116 u114 114),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1506,Z2309,Z3521⟩,⟨Z900,Z1695,(R u49 Z2547 49),Z3756⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3950,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1156 71),(R u70 Z1946 70),Z2893⟩,⟨⟨Z524,Z4044,Z524,Z524⟩,(R u32 Z1386 32),Z2170,Z3333⟩,⟨⟨(R u71 Z720 71),(R Z4137 u60 60),(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1537 32),Z2372,Z3579⟩,⟨Z964,Z1746,Z2660,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3832,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z977,(R Z1772 u51 51),(R u115 Z2680 115)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3957,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u32 Z1174 32),Z1952,Z2909⟩,⟨⟨Z531,Z4049,Z531,Z531⟩,Z1404,(R (R Z2194 u41 41) u59 59),Z3351⟩,⟨⟨(R u71 Z729 71),(R (R Z4150 u60 60) u114 114),(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1543 32),(R Z2379 u112 112),Z3602⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3884,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1032,Z1820,Z2755⟩,⟨⟨Z424,Z3978,Z424,Z424⟩,(R u121 Z1258 121),(R u71 Z1999 71),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z580,(R Z4070 u114 114),Z580,Z580⟩,Z1457,Z2225,Z3413⟩,⟨(R u49 (R u1 Z802 1) 49),(R Z1582 u96 96),Z2401,Z3652⟩⟩,⟨⟨⟨Z189,Z3912,Z189,Z189⟩,(R u70 Z1091 70),Z1849,(R (R Z2802 u114 114) u117 117)⟩,⟨⟨Z463,Z4007,Z463,Z463⟩,(R Z1319 u122 122),(R Z2061 u112 112),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R Z631 u69 69),Z4102,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1486,Z2265,Z3488⟩,⟨Z863,(R u1 Z1653 1),(R (R u48 (R Z2456 u46 46) 48) u64 64),Z3713⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3935,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u7 Z1129 7),(R u6 Z1909 6),(R u115 Z2849 115)⟩,⟨⟨Z503,Z4030,Z503,Z503⟩,(R Z1371 u123 123),(R (R (R Z2140 u41 41) u46 46) u58 58),(R (R Z3313 u96 96) u112 112)⟩,⟨⟨Z686,Z4122,Z686,Z686⟩,Z1517,Z2320,Z3563⟩,⟨(R u115 Z928 115),Z1704,(R u115 Z2627 115),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3868,(R u65 Z31 65),(R u65 Z31 65)⟩,Z987,(R u115 Z1778 115),Z2690⟩,⟨⟨(R u1 Z379 1),Z3961,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1186,(R u7 Z1967 7),(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z552,Z4054,Z552,Z552⟩,Z1411,Z2201,Z3373⟩,⟨⟨Z739,(R (R Z4159 u60 60) u117 117),Z739,Z739⟩,Z1547,(R u48 Z2384 48),Z3616⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3896,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R Z1054 u69 69) u117 117),Z1826,Z2761⟩,⟨⟨Z434,Z3983,Z434,Z434⟩,Z1269,(R u71 Z2004 71),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨(R Z601 u5 5),Z4075,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1466,(R u48 Z2234 48),Z3425⟩,⟨(R u65 Z821 65),(R u32 Z1589 32),Z2422,Z3658⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3918,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u70 Z1099 70),Z1853,Z2809⟩,⟨⟨Z472,Z4015,Z472,Z472⟩,Z1339,(R u121 Z2096 121),Z3246⟩,⟨⟨(R u6 Z647 6),(R Z4108 u117 117),(R u6 Z647 6),(R u6 Z647 6)⟩,Z1491,(R (R (R Z2297 u41 41) u46 46) u61 61),Z3501⟩,⟨Z876,(R u65 Z1673 65),(R (R u48 Z2460 48) u64 64),Z3719⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3943,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1144 71),(R u6 Z1924 6),Z2863⟩,⟨⟨Z510,Z4034,Z510,Z510⟩,Z1375,Z2154,Z3319⟩,⟨⟨(R u7 Z697 7),Z4128,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1529 u96 96),(R Z2327 u125 125),Z3569⟩,⟨Z935,Z1716,(R (R u115 (R Z2642 u113 113) 115) u123 123),Z3778⟩⟩⟩,⟨⟨⟨⟨Z35,Z3876,Z35,Z35⟩,Z1001,(R u115 Z1789 115),Z2703⟩,⟨⟨(R u65 Z402 65),(R Z3970 u117 117),(R u65 Z402 65),(R u65 Z402 65)⟩,(R Z1214 u96 96),(R u7 Z1976 7),Z3098⟩,⟨⟨Z563,(R Z4060 u60 60),Z563,Z563⟩,(R Z1422 u96 96),Z2214,Z3382⟩,⟨⟨(R u48 Z752 48),Z4163,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1571,(R u48 Z2388 48),Z3620⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3904,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u6 Z1069 6),Z1830,Z2768⟩,⟨⟨Z443,Z3991,Z443,Z443⟩,(R (R Z1293 u25 25) u58 58),(R u48 Z2019 48),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z613,Z4080,Z613,Z613⟩,(R Z1478 u125 125),Z2251,Z3434⟩,⟨(R u65 Z832 65),(R (R u32 Z1610 32) u64 64),(R Z2429 u112 112),Z3666⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z3925 u114 114),(R u70 Z271 70),(R u70 Z271 70)⟩,Z1105,(R Z1875 u5 5),Z2820⟩,⟨⟨Z480,Z4020,Z480,Z480⟩,(R (R Z1346 u25 25) u59 59),(R u121 Z2104 121),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u70 Z667 70),Z4112,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u32 Z1496 32),Z2303,Z3514⟩,⟨(R Z896 u114 114),(R Z1687 u113 113),(R u57 (R u49 Z2497 49) 57),Z3733⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3947,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1152 71),(R u70 Z1940 70),(R Z2884 u64 64)⟩,⟨⟨Z519,Z4039,Z519,Z519⟩,(R u32 Z1380 32),(R Z2166 u122 122),Z3327⟩,⟨⟨(R u7 Z706 7),(R Z4133 u114 114),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1534,Z2362,Z3575⟩,⟨Z945,(R Z1743 u114 114),(R (R u115 (R Z2646 u113 113) 115) u123 123),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3880,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1013,Z1801,(R u49 Z2713 49)⟩,⟨⟨(R u65 Z411 65),(R Z3974 u60 60),(R u65 Z411 65),(R u65 Z411 65)⟩,(R u121 Z1251 121),(R u71 Z1991 71),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z576,Z4065,Z576,Z576⟩,(R (R Z1450 u25 25) u61 61),(R Z2221 u123 123),Z3388⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z4167,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,Z1576,Z2394,Z3642⟩⟩,⟨⟨⟨Z163,Z3908,Z163,Z163⟩,(R u6 Z1077 6),Z1839,Z2793⟩,⟨⟨Z454,(R Z4001 u114 114),Z454,Z454⟩,Z1303,Z2034,Z3231⟩,⟨⟨Z622,Z4086,Z622,Z622⟩,(R u32 Z1482 32),Z2258,Z3441⟩,⟨Z847,Z1640,(R Z2433 u112 112),Z3707⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3931,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u7 Z1120 7),(R (R Z1901 u69 69) u117 117),(R u115 Z2838 115)⟩,⟨⟨Z493,(R Z4025 u114 114),Z493,Z493⟩,Z1353,Z2112,Z3291⟩,⟨⟨(R u70 Z674 70),(R Z4118 u117 117),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1512,Z2311,Z3522⟩,⟨Z903,Z1696,(R u49 Z2551 49),Z3758⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3951,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1158,(R u70 Z1947 70),Z2894⟩,⟨⟨Z525,(R Z4045 u60 60),Z525,Z525⟩,(R u32 Z1387 32),Z2179,Z3335⟩,⟨⟨(R u71 Z721 71),Z4138,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u32 Z1538 32),Z2374,Z3589⟩,⟨Z972,Z1748,Z2663,Z3828⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1866941 ok1866941)
