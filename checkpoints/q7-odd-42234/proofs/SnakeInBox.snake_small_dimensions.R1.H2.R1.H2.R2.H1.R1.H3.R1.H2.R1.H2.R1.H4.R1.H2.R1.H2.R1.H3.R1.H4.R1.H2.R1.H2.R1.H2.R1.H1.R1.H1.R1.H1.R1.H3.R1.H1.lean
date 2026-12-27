import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2439461 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 140204310388959) (lf 548899) (lf 548899)) (node (lf 1080961229026328744) (lf 128655343566906) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 58829979623499) (lf 15772442787)) (node (node (lf 837756402579759250) (lf 3375385) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 34638576115739) (lf 139653681234026) (lf 34638576115739) (lf 34638576115739)) (lf 62128917192783) (lf 59930565173291)) (node (node (lf 95119098552483) (lf 3211601) (lf 95119098552483) (lf 95119098552483)) (lf 69823350956079) (lf 991321) (lf 69826572574799)) (node (node (lf 837765199746654370) (lf 3219847) (lf 837765199746654370) (lf 837765199746654370)) (lf 46734143692867) (lf 69825498701903) (lf 2023603))) (node (node (node (lf 1679517) (lf 141304358904033) (lf 1679517) (lf 1679517)) (node (lf 33538661834789) (lf 116561655005256) (lf 33538661834789) (lf 33538661834789)) (lf 981897982156300482) (lf 129757741859012)) (node (node (lf 10805813397) (lf 3227943) (lf 10805813397) (lf 10805813397)) (lf 855787295844221082) (lf 1080978823360118984) (lf 1071986469458493610)) (node (node (lf 96218610196643) (lf 3178845) (lf 96218610196643) (lf 96218610196643)) (lf 1581121) (lf 136354006204616) (lf 132507192058031)) (node (node (lf 11611234469) (lf 1376296) (lf 11611234469) (lf 11611234469)) (lf 125907840344261) (lf 1144037465621381278) (lf 1693419988264353848))) (node (node (node (lf 3557007381) (lf 9482770504547611443392) (lf 3557007381) (lf 3557007381)) (node (lf 103916265447573) (lf 136353669906516) (lf 103916265447573) (lf 103916265447573)) (lf 13758980293) (lf 1071983720075411622)) (node (node (lf 1297089473536073756) (lf 3359035) (lf 1297089473536073756) (lf 1297089473536073756)) (lf 68723839311925) (lf 1744981) (lf 68726792429645)) (node (node (lf 92919941079177) (lf 3424615) (lf 92919941079177) (lf 92919941079177)) (lf 141300197744817) (lf 120410684874907) (lf 62129856946257)) (node (node (lf 4228243499) (lf 105565196386356) (lf 4228243499) (lf 4228243499)) (lf 113812943986883) (lf 123710025179297) (lf 8523833403))) (node (node (node (lf 5972959253) (lf 3211529) (lf 5972959253) (lf 5972959253)) (node (lf 66524816023593) (lf 138553498501216) (lf 66524816023593) (lf 66524816023593)) (lf 7449862223) (lf 7584129065)) (node (node (lf 87650737709102135901454371) (lf 3178821) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 106115557138605) (lf 972894631594852500) (lf 139104396091565)) (node (node (lf 32438613270563) (lf 3539313) (lf 32438613270563) (lf 32438613270563)) (lf 5033730115) (lf 68725987057749) (lf 1085498367919390896)) (node (node (lf 1450033) (lf 1785946) (lf 1450033) (lf 1450033)) (lf 110514274869385) (lf 6778806339) (lf 16980476092)))) (node (node (node (node (lf 1597603) (lf 1153061708850118878) (lf 1597603) (lf 1597603)) (node (lf 3959857203) (lf 139650460008506) (lf 3959857203) (lf 3959857203)) (lf 12175256455500821782594) (lf 6778806341)) (node (node (lf 1946378261) (lf 3522841) (lf 1946378261) (lf 1946378261)) (node (lf 94905178124558541550600218) (lf 138555109113976) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 12396716465226540220488) (lf 109412288176133265261412394)) (node (node (lf 125905692565667) (lf 3424597) (lf 125905692565667) (lf 125905692565667)) (lf 106115691405487) (lf 66526426865737) (lf 69826438324303)) (node (node (lf 1053944579064422562) (lf 3441021) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 46734412161093) (lf 8523604047) (lf 135255098540210))) (node (node (node (lf 18120032302) (lf 141304224751841) (lf 18120032302) (lf 18120032302)) (node (lf 11363464596172608782372) (lf 126457259802696) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 1679437) (lf 129757741613220)) (node (node (lf 10805829787) (lf 3244331) (lf 10805829787) (lf 10805829787)) (lf 1548349) (lf 696403) (lf 62129722712165)) (node (node (lf 95668787273890) (lf 3211615) (lf 95668787273890) (lf 95668787273890)) (lf 35738222010401) (lf 52233044189211) (lf 131407411994831)) (node (node (lf 12685025453) (lf 116559507521576) (lf 12685025453) (lf 12685025453)) (lf 1026932878649893058) (lf 53332690051105) (lf 141303956054201))) (node (node (node (lf 99516339626131) (lf 3195139) (lf 99516339626131) (lf 99516339626131)) (node (lf 846777897163571348) (lf 125358956118106) (lf 846777897163571348) (lf 846777897163571348)) (lf 15906480325) (lf 7584145509)) (node (node (lf 123708011454621) (lf 3522875) (lf 123708011454621) (lf 123708011454621)) (lf 68723570810909) (lf 51132995510293) (lf 139104396091627)) (node (node (lf 101716705222821) (lf 3359083) (lf 101716705222821) (lf 101716705222821)) (lf 141300197728433) (lf 120410617757850) (lf 13577312605488510795824)) (node (node (lf 91277957943850287122169894) (lf 123157382692916) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 113263121064130) (lf 141302345441489) (lf 2072701))) (node (node (node (lf 155035032059931) (lf 3178765) (lf 155035032059931) (lf 155035032059931)) (node (lf 136902151184565) (lf 131956697071716) (lf 136902151184565) (lf 136902151184565)) (lf 14966989007) (lf 8121098313)) (node (node (lf 15235063971) (lf 3342661) (lf 15235063971) (lf 15235063971)) (lf 139101174472861) (lf 778323) (lf 9298240007368016167084)) (node (node (lf 58827831861283) (lf 3473779) (lf 58827831861283) (lf 58827831861283)) (lf 6644392003) (lf 68725718556749) (lf 1007735)) (node (node (lf 62126769446953) (lf 1917034) (lf 62126769446953) (lf 62126769446953)) (lf 119311039013061) (lf 6913024035) (lf 69826438225983)))) (node (node (node (node (lf 145140367032329) (lf 1148553160883421374) (lf 145140367032329) (lf 145140367032329)) (node (lf 12550840499) (lf 123158187999296) (lf 12550840499) (lf 12550840499)) (lf 129206509478091) (lf 7315693637)) (node (node (lf 4093911069) (lf 3277083) (lf 4093911069) (lf 4093911069)) (lf 105016045559963) (lf 123709085573321) (lf 131407546245291)) (node (node (lf 125906229469349) (lf 3408215) (lf 125906229469349) (lf 125906229469349)) (lf 140200686117023) (lf 6510288969) (lf 110620845065368920025317422)) (node (node (lf 4094009387) (lf 3359103) (lf 4094009387) (lf 4094009387)) (lf 11953940561512800755778) (lf 123710025195679) (lf 8523800679))) (node (node (node (lf 13825851550) (lf 141304224555201) (lf 13825851550) (lf 13825851550)) (node (lf 11363464596172608667668) (lf 138551887888456) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 7315497035) (lf 61029808365639)) (node (node (lf 14966579355) (lf 3244337) (lf 14966579355) (lf 14966579355)) (lf 68723839311931) (lf 680003) (lf 68726792478821)) (node (node (lf 1384489) (lf 3408225) (lf 1384489) (lf 1384489)) (lf 11806208975238779502624) (lf 52232909840411) (lf 140203773452495)) (node (node (lf 15906349229) (lf 126455112319016) (lf 15906349229) (lf 15906349229)) (lf 1630279) (lf 53332555735073) (lf 136905708208312))) (node (node (node (lf 98966516703378) (lf 3326211) (lf 98966516703378) (lf 98966516703378)) (node (lf 1515577) (lf 136354072559706) (lf 1515577) (lf 1515577)) (lf 5436465223) (lf 8121098343)) (node (node (lf 123158188531868) (lf 3277119) (lf 123158188531868) (lf 123158188531868)) (lf 106115557187757) (lf 12544200349672429617172) (lf 130307900350669)) (node (node (lf 6789194545579406164104) (lf 3195245) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 7121298999747529801888) (lf 68725987057755) (lf 141303419363537)) (node (node (lf 16040468655) (lf 131953475846196) (lf 16040468655) (lf 16040468655)) (lf 1646665) (lf 1013431976446263456) (lf 14020088513050138345532))) (node (node (node (lf 120407194837147) (lf 3293453) (lf 120407194837147) (lf 120407194837147)) (node (lf 136352328261812) (lf 128658296356966) (lf 136352328261812) (lf 136352328261812)) (lf 16040714443) (lf 13282196226605658701896)) (node (node (lf 8338730055520019054755) (lf 3342663) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 9298023808194401697964) (lf 5973385289) (lf 9298240007367613317292)) (node (node (lf 129204361732267) (lf 3375481) (lf 129204361732267) (lf 129204361732267)) (lf 14161584323) (lf 105181121517887267174711324) (lf 1007699)) (node (node (lf 106114751783081) (lf 2080894) (lf 106114751783081) (lf 106114751783081)) (lf 972891882211819716) (lf 15504023779) (lf 14093884496544365527102)))) (node (node (node (node (lf 630813) (lf 141304359002305) (lf 630813) (lf 630813)) (node (lf 12550824083) (lf 131954281152576) (lf 12550824083) (lf 12550824083)) (lf 120410416439491) (lf 130307497681093)) (node (node (lf 6241624093) (lf 3195173) (lf 6241624093) (lf 6241624093)) (lf 105015911276699) (lf 132505178579145) (lf 131407411765419)) (node (node (lf 1026919682631049378) (lf 3359067) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 1144019871287689390) (lf 136903762026697) (lf 132507192090831)) (node (node (lf 4094009381) (lf 3473791) (lf 4094009381) (lf 4094009381)) (lf 117111747289283) (lf 140202699612319) (lf 16712130791))) (node (node (node (lf 12013756563) (lf 141303419248833) (lf 12013756563) (lf 12013756563)) (node (lf 103915996995749) (lf 125358553464916) (lf 103915996995749) (lf 103915996995749)) (lf 6241755205) (lf 131407143297191)) (node (node (lf 4362346525) (lf 3391797) (lf 4362346525) (lf 4362346525)) (lf 68723570860077) (lf 14295916691) (lf 68726792478765)) (node (node (lf 3288670245) (lf 3539297) (lf 3288670245) (lf 3288670245)) (lf 106115691389105) (lf 104576584825607806998102042) (lf 9372026984762097385646)) (node (node (lf 3288719399) (lf 138549740404776) (lf 3288719399) (lf 3288719399)) (lf 6912811079) (lf 12986944728738332016672) (lf 8389615707))) (node (node (node (lf 270357) (lf 3514795) (lf 270357) (lf 270357)) (node (lf 3825639465) (lf 126458870415456) (lf 3825639465) (lf 3825639465)) (lf 6375989323) (lf 8121016361)) (node (node (lf 2886000675) (lf 3440961) (lf 2886000675) (lf 2886000675)) (lf 103916399665309) (lf 119311307415701) (lf 139104396091621)) (node (node (lf 828759099802173576) (lf 3309935) (lf 828759099802173576) (lf 828759099802173576)) (lf 9445602264933327044768) (lf 51133398294557) (lf 141303419347121)) (node (node (lf 12819226791) (lf 1523770) (lf 12819226791) (lf 12819226791)) (lf 5436416069) (lf 1153045214162190496) (lf 17181941996))) (node (node (node (lf 102815008776339) (lf 3244303) (lf 102815008776339) (lf 102815008776339)) (node (lf 34638710399019) (lf 139653412798566) (lf 34638710399019) (lf 34638710399019)) (lf 8781650092566125297862) (lf 61030211084387)) (node (node (lf 29140078370853) (lf 3260747) (lf 29140078370853) (lf 29140078370853)) (lf 9298023808193998979228) (lf 8120967257) (lf 62129856929839)) (node (node (lf 102816082649251) (lf 3473785) (lf 102816082649251) (lf 102816082649251)) (lf 14161633475) (lf 53332690034767) (lf 679987)) (node (node (lf 132503030833321) (lf 119859250413626) (lf 132503030833321) (lf 132503030833321)) (lf 972891882211803272) (lf 15772475619) (lf 141304358953151))))) (node (node (node (node (node (lf 17314627618) (lf 140204310388927) (lf 17314627618) (lf 17314627618)) (node (lf 1080969475564880044) (lf 131953878499386) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 50033081278531) (lf 8634112179769926238370)) (node (node (lf 981871590655615122) (lf 3408153) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 34638576050203) (lf 136355548954736) (lf 34638576050203) (lf 34638576050203)) (lf 53331750395977) (lf 109412288176133265261609034)) (node (node (lf 99517145063587) (lf 3342673) (lf 99517145063587) (lf 99517145063587)) (lf 69823216705583) (lf 53332287332425) (lf 69826572574767)) (node (node (lf 1053937981860438178) (lf 3375485) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 46734412128323) (lf 6376087631) (lf 1859795))) (node (node (node (lf 1679533) (lf 141304358904001) (lf 1679533) (lf 1679533)) (node (lf 33538661834773) (lf 119860189937736) (lf 33538661834773) (lf 33538661834773)) (lf 1053955576194228418) (lf 129757741858980)) (node (node (lf 12684894365) (lf 3309863) (lf 12684894365) (lf 12684894365)) (lf 855787295844155546) (lf 1080987069898670284) (lf 1062978719843958954)) (node (node (lf 127004935774371) (lf 3195229) (lf 127004935774371) (lf 127004935774371)) (lf 35738356260921) (lf 136354476007624) (lf 140203907735759)) (node (node (lf 12684992683) (lf 102265856147496) (lf 12684992683) (lf 12684992683)) (lf 125908377215173) (lf 1144036915530023070) (lf 141303956299993))) (node (node (node (lf 5704491029) (lf 9482761497348356702400) (lf 5704491029) (lf 5704491029)) (node (lf 101716973625493) (lf 138552693194836) (lf 101716973625493) (lf 101716973625493)) (lf 15906480331) (lf 1108012517094375590)) (node (node (lf 106113677910173) (lf 3391803) (lf 106113677910173) (lf 106113677910173)) (lf 68723839311917) (lf 51132995625029) (lf 68726792429613)) (node (node (lf 101716705222823) (lf 3457383) (lf 101716705222823) (lf 101716705222823)) (lf 106115557171377) (lf 122060489244874) (lf 62129856716849)) (node (node (lf 7449468971) (lf 109963242962996) (lf 7449468971) (lf 7449468971)) (lf 127007083520195) (lf 141302345490641) (lf 8255266907))) (node (node (node (lf 10330573028833030733832) (lf 3227913) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 8120705081) (lf 139653010145376) (lf 8120705081) (lf 8120705081)) (lf 100949364644900102929465414) (lf 8121000009)) (node (node (lf 11208532131) (lf 3195205) (lf 11208532131) (lf 11208532131)) (lf 106115557138589) (lf 117112082825364) (lf 139104127590605)) (node (node (lf 58827831877675) (lf 3359091) (lf 58827831877675) (lf 58827831877675)) (lf 6644342851) (lf 53332555767837) (lf 9445818464107209818288)) (node (node (lf 62126769446959) (lf 1835104) (lf 62126769446959) (lf 62126769446959)) (lf 119311039013063) (lf 6778806307) (lf 140754468831420)))) (node (node (node (node (lf 13020446866) (lf 1153061708850118846) (lf 13020446866) (lf 13020446866)) (node (lf 3557187619) (lf 109964048269376) (lf 3557187619) (lf 3557187619)) (lf 12175328513094859710530) (lf 6778806309)) (node (node (lf 4093878299) (lf 3162395) (lf 4093878299) (lf 4093878299)) (node (lf 94905178115550791936065562) (lf 139654620758136) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 114912858317001) (lf 109412288167125515646877738)) (node (node (lf 125906229436579) (lf 3490133) (lf 125906229436579) (lf 125906229436579)) (lf 106115691405471) (lf 5973385289) (lf 69826438324271)) (node (node (lf 1417261) (lf 3473789) (lf 1417261) (lf 1417261)) (lf 55531042054213) (lf 12913288357932669026382) (lf 2023543))) (node (node (node (lf 1433759) (lf 141304224751809) (lf 1433759) (lf 1433759)) (node (lf 11363464596172608782356) (lf 128656283091016) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 5436448843) (lf 1892455)) (node (node (lf 12819112095) (lf 3309867) (lf 12819112095) (lf 12819112095)) (lf 35738222026805) (lf 6107603027) (lf 68727060930667)) (node (node (lf 126455112851618) (lf 3318163) (lf 126455112851618) (lf 126455112851618)) (lf 35738221944865) (lf 51133398278171) (lf 131407411994799)) (node (node (lf 15906250925) (lf 119858042454056) (lf 15906250925) (lf 15906250925)) (lf 1026937276696404162) (lf 53332690018337) (lf 140754200477912))) (node (node (node (lf 117108525670547) (lf 3219847) (lf 117108525670547) (lf 117108525670547)) (node (lf 828761849185206420) (lf 126458467762266) (lf 828761849185206420) (lf 828761849185206420)) (lf 1062963875027697860) (lf 8121016421)) (node (node (lf 105563922088092) (lf 3244349) (lf 105563922088092) (lf 105563922088092)) (lf 95507501207548606221221916) (lf 12544200349672429731908) (lf 132507057873101)) (node (node (lf 97318121808009) (lf 3391851) (lf 97318121808009) (lf 97318121808009)) (lf 141300197728417) (lf 999919527894007962) (lf 141303419363565)) (node (node (lf 11879702699) (lf 125356405981236) (lf 11879702699) (lf 11879702699)) (lf 126457260597442) (lf 123709622460577) (lf 1711436586065690716))) (node (node (node (lf 155037179543579) (lf 3195149) (lf 155037179543579) (lf 155037179543579)) (node (lf 136901614280873) (lf 136354743648356) (lf 136901614280873) (lf 136901614280873)) (lf 16040730831) (lf 8121098281)) (node (node (lf 11476983971) (lf 3162439) (lf 11476983971) (lf 11476983971)) (lf 139100905971885) (lf 12618104422856315781190) (lf 8855504637150434525356)) (node (node (lf 10994520702001000833058) (lf 3506547) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 97322144410151951708749891) (lf 68725718556701) (lf 974947)) (node (node (lf 11216124826914795126824) (lf 1966192) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 114912455598217) (lf 7181459523) (lf 14093884496544902529118)))) (node (node (node (node (lf 1376393) (lf 141304359002361) (lf 1376393) (lf 1376393)) (node (lf 12148170915) (lf 125357211287616) (lf 12148170915) (lf 12148170915)) (lf 120410282221763) (lf 6778560549)) (node (node (lf 6241394717) (lf 3178785) (lf 6241394717) (lf 6241394717)) (lf 103916399648923) (lf 132505178595529) (lf 130307900334283)) (node (node (lf 125906229502117) (lf 3424599) (lf 125906229502117) (lf 125906229502117)) (lf 140200551866543) (lf 8120967257) (lf 110621361578709332299202606)) (node (node (lf 7315234859) (lf 3383707) (lf 7315234859) (lf 7315234859)) (lf 112713432342723) (lf 140202833862863) (lf 1040503))) (node (node (node (lf 10403094675) (lf 141303956250849) (lf 10403094675) (lf 10403094675)) (node (lf 103916265447603) (lf 139651399532616) (lf 103916265447603) (lf 103916265447603)) (lf 5436448837) (lf 108203214782563297027211302)) (node (node (lf 14966841503) (lf 3309873) (lf 14966841503) (lf 14966841503)) (lf 33539064504365) (lf 6107586627) (lf 59930565189709)) (node (node (lf 2751782949) (lf 3440993) (lf 2751782949) (lf 2751782949)) (lf 11806208975238511067168) (lf 104576584825608357357961290) (lf 140203773452463)) (node (node (lf 8707709976289488486564) (lf 128654135607336) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 43435608825923) (lf 12986944728738600517712) (lf 140754200232120))) (node (node (node (lf 116558702747794) (lf 3350935) (lf 116558702747794) (lf 116558702747794)) (node (lf 35737953542185) (lf 138553095848026) (lf 35737953542185) (lf 35737953542185)) (lf 6376005711) (lf 7584145481)) (node (node (lf 1335331) (lf 3350935) (lf 1335331) (lf 1335331)) (lf 106115557187741) (lf 119311307530437) (lf 130307900350637)) (node (node (lf 828759099802173604) (lf 3309933) (lf 828759099802173604) (lf 828759099802173604)) (lf 9445602264933595545776) (lf 53332555816989) (lf 141303419363505)) (node (node (lf 11745452199) (lf 136351522422836) (lf 11745452199) (lf 11745452199)) (lf 44535120453701) (lf 1153045214564909216) (lf 14020088513050138345532))) (node (node (node (lf 102814874558611) (lf 3326221) (lf 102814874558611) (lf 102814874558611)) (node (lf 136351858458792) (lf 131956831289446) (lf 136351858458792) (lf 136351858458792)) (lf 14966972615) (lf 13282196226605658472488)) (node (node (lf 1351717) (lf 3424585) (lf 1351717) (lf 1351717)) (lf 9298023808194401697948) (lf 8120901717) (lf 1957999)) (node (node (lf 102815948431523) (lf 3408249) (lf 102815948431523) (lf 102815948431523)) (lf 15235326147) (lf 105181121531399715324264476) (lf 1007667)) (node (node (lf 132503030849705) (lf 105565599039546) (lf 132503030849705) (lf 132503030849705)) (lf 936859236700815496) (lf 15772459235) (lf 14093884494345342271550)))) (node (node (node (node (lf 630829) (lf 141304358969585) (lf 630829) (lf 630829)) (node (lf 837768498751226002) (lf 136352327729216) (lf 837768498751226002) (lf 837768498751226002)) (lf 129206509461699) (lf 130307497681061)) (node (node (lf 10805813403) (lf 3227941) (lf 10805813403) (lf 10805813403)) (lf 105015911211163) (lf 132506252353741) (lf 129207851638955)) (node (node (lf 1026919682631073957) (lf 3391835) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 1144019871287689374) (lf 136904298930377) (lf 132507192090799)) (node (node (lf 7315234853) (lf 3506559) (lf 7315234853) (lf 7315234853)) (lf 125907840311491) (lf 1144037465621479630) (lf 17114783975))) (node (node (node (lf 14161240211) (lf 9482770506747171700928) (lf 14161240211) (lf 14161240211)) (node (lf 103915996995733) (lf 126458065109076) (lf 103915996995733) (lf 103915996995733)) (lf 7315497029) (lf 135805189808295)) (node (node (lf 6509830173) (lf 3424565) (lf 6509830173) (lf 6509830173)) (lf 68723570860061) (lf 14698569923) (lf 68727060930661)) (node (node (lf 2751766537) (lf 3309923) (lf 2751766537) (lf 2751766537)) (lf 106115691389089) (lf 122610245066955) (lf 9372022478413690945710)) (node (node (lf 4228259887) (lf 139649252048936) (lf 4228259887) (lf 4228259887)) (lf 6912794691) (lf 12986944727638820388896) (lf 8389615675))) (node (node (node (lf 466965) (lf 3547567) (lf 466965) (lf 466965)) (node (lf 66524279119913) (lf 128657893703776) (lf 66524279119913) (lf 66524279119913)) (lf 7449731147) (lf 6912811049)) (node (node (lf 3422871587) (lf 3522881) (lf 3422871587) (lf 3422871587)) (lf 139100906021045) (lf 118761551708356) (lf 132507057823949)) (node (node (lf 828759099802157192) (lf 3457393) (lf 828759099802157192) (lf 828759099802157192)) (lf 9445602263833815416992) (lf 68725718605901) (lf 132507057660081)) (node (node (lf 16040452263) (lf 1572928) (lf 16040452263) (lf 16040452263)) (lf 99135164195684672269221896) (lf 1859683) (lf 140754468831420))) (node (node (node (lf 120407194820755) (lf 3260687) (lf 120407194820755) (lf 120407194820755)) (node (lf 34638710399003) (lf 131957099724906) (lf 34638710399003) (lf 34638710399003)) (lf 1712209) (lf 61030211084363)) (node (node (lf 55528894308389) (lf 3342667) (lf 55528894308389) (lf 55528894308389)) (lf 1564735) (lf 794713) (lf 69826572574823)) (node (node (lf 129204361715875) (lf 3506553) (lf 129204361715875) (lf 129204361715875)) (lf 15235375299) (lf 69825498701915) (lf 13651140118577370775602)) (node (node (lf 132504104607917) (lf 123157785346106) (lf 132504104607917) (lf 132504104607917)) (lf 1663051) (lf 15504007363) (lf 141304358887647))))) (node (node (node (node (node (lf 1335443) (lf 140204310257855) (lf 1335443) (lf 1335443)) (node (lf 1080969475564863656) (lf 136351925076026) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 58829979639883) (lf 1876069)) (node (node (lf 1286173) (lf 3424537) (lf 1286173) (lf 1286173)) (node (lf 94905178124558541550665770) (lf 138554572243056) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 62128917192781) (lf 109412288176133265261609002)) (node (node (lf 125905424130211) (lf 3375445) (lf 125905424130211) (lf 125905424130211)) (lf 1432179870104240174) (lf 66526963769429) (lf 69826438324327)) (node (node (lf 1053944579064430763) (lf 3391869) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 55530505150531) (lf 8523604059) (lf 1859763))) (node (node (node (lf 13691617436) (lf 141304358772929) (lf 13691617436) (lf 13691617436)) (node (lf 33538930286613) (lf 123158724870216) (lf 33538930286613) (lf 33538930286613)) (lf 1053962173398221003) (lf 125909249589412)) (node (node (lf 12684861589) (lf 3162411) (lf 12684861589) (lf 12684861589)) (lf 846779546229620890) (lf 1080987069898670280) (lf 1071985919098699946)) (node (node (lf 127005338443943) (lf 3277149) (lf 127005338443943) (lf 127005338443943)) (lf 35738356260897) (lf 1794139) (lf 140203907735727)) (node (node (lf 15906218155) (lf 105564391079976) (lf 15906218155) (lf 15906218155)) (lf 125908377247941) (lf 1843297) (lf 141303956299961))) (node (node (node (lf 5704687637) (lf 3162371) (lf 5704687637) (lf 5704687637)) (node (lf 103915996881045) (lf 139652204838996) (lf 103915996881045) (lf 103915996881045)) (lf 14027432133) (lf 1108016365720617126)) (node (node (lf 123705863954589) (lf 3440955) (lf 123705863954589) (lf 123705863954589)) (lf 68723839311901) (lf 51132995624981) (lf 110016382146554406048989228)) (node (node (lf 97318121824393) (lf 3178857) (lf 97318121824393) (lf 97318121824393)) (lf 106115557171361) (lf 122060489244826) (lf 7584194641)) (node (node (lf 4228243495) (lf 116560312827956) (lf 4228243495) (lf 4228243495)) (lf 127007486189767) (lf 123710025113761) (lf 8255266875))) (node (node (node (lf 1269787) (lf 3293449) (lf 1269787) (lf 1269787)) (node (lf 8120639529) (lf 126459138850916) (lf 8120639529) (lf 8120639529)) (lf 14027448523) (lf 8120999977)) (node (node (lf 11476967587) (lf 3227973) (lf 11476967587) (lf 11476967587)) (lf 139101174472885) (lf 118761551593620) (lf 139104127590573)) (node (node (lf 32438747488291) (lf 3391859) (lf 32438747488291) (lf 32438747488291)) (lf 5033746499) (lf 68725987057741) (lf 1153054011731607728)) (node (node (lf 35737416605737) (lf 1867876) (lf 35737416605737) (lf 35737416605737)) (lf 114912455614601) (lf 7181492323) (lf 2089087)))) (node (node (node (node (lf 1122313) (lf 1153061708849987774) (lf 1122313) (lf 1122313)) (node (lf 3959840803) (lf 116561118134336) (lf 3959840803) (lf 3959840803)) (lf 12175328519692063703115) (lf 59930162520101)) (node (node (lf 6241361947) (lf 3195163) (lf 6241361947) (lf 6241361947)) (node (lf 94905178124557991190806554) (lf 139654889193596) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 123709085573325) (lf 109412288176132714901618730)) (node (node (lf 99517413531813) (lf 3539285) (lf 99517413531813) (lf 99517413531813)) (lf 140200686117051) (lf 8120901717) (lf 69826438291535)) (node (node (lf 3288703019) (lf 3506557) (lf 3288703019) (lf 3288703019)) (lf 55531042086981) (lf 123710025195727) (lf 8523817079))) (node (node (node (lf 1695903) (lf 141304224686305) (lf 1695903) (lf 1695903)) (node (lf 11363446580124630417428) (lf 131954818023496) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 5167996997) (lf 6913024071)) (node (node (lf 14966595743) (lf 3457327) (lf 14966595743) (lf 14966595743)) (lf 35738222026797) (lf 5704933443) (lf 62129722712141)) (node (node (lf 126455515512999) (lf 3342687) (lf 126455515512999) (lf 126455515512999)) (lf 11806208975238779568176) (lf 52232909905995) (lf 140203773485263)) (node (node (lf 12684992677) (lf 123156577386536) (lf 12684992677) (lf 12684992677)) (lf 1026937276964839618) (lf 53332689952801) (lf 140754200477880))) (node (node (node (lf 117110136283283) (lf 3227907) (lf 117110136283283) (lf 117110136283283)) (node (lf 846776247694688404) (lf 128657491050586) (lf 846776247694688404) (lf 846776247694688404)) (lf 1695823) (lf 6913040457)) (node (node (lf 123156108132508) (lf 3277117) (lf 123156108132508) (lf 123156108132508)) (lf 95509714830349899919622172) (lf 12544200349672429731860) (lf 132507057873069)) (node (node (lf 101716168319113) (lf 3441003) (lf 101716168319113) (lf 101716168319113)) (lf 106115288670369) (lf 53332555817045) (lf 132507192107217)) (node (node (lf 11879702695) (lf 126455917625396) (lf 11879702695) (lf 11879702695)) (lf 126457663258823) (lf 141302345375905) (lf 1711436586065690684))) (node (node (node (lf 87421711769747) (lf 3244301) (lf 87421711769747) (lf 87421711769747)) (node (lf 136902151184553) (lf 138553766936676) (lf 136902151184553) (lf 136902151184553)) (lf 13893198023) (lf 7583899689)) (node (node (lf 12013854883) (lf 3211591) (lf 12013854883) (lf 12013854883)) (lf 139100905971869) (lf 1777753) (lf 9298240007368015970476)) (node (node (lf 10994736874783114616866) (lf 3539315) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 13356277955) (lf 105180088500219139439820828) (lf 974931)) (node (node (lf 97318524526761) (lf 2031736) (lf 97318524526761) (lf 97318524526761)) (lf 119310502109321) (lf 7181459491) (lf 14093884496544902529086)))) (node (node (node (node (lf 1638537) (lf 141304359002353) (lf 1638537) (lf 1638537)) (node (lf 12148170899) (lf 126456722931776) (lf 12148170899) (lf 12148170899)) (lf 129206375243971) (lf 59930162274341)) (node (node (lf 4093878293) (lf 3211553) (lf 4093878293) (lf 4093878293)) (lf 103916399583387) (lf 132506252353743) (lf 130307900334251)) (node (node (lf 810742502202319010) (lf 3473751) (lf 810742502202319010) (lf 810742502202319010)) (lf 140200551866527) (lf 123709622493385) (lf 132507192090855)) (node (node (lf 3288703013) (lf 3408255) (lf 3288703013) (lf 3288703013)) (lf 117111478853827) (lf 140202833862815) (lf 974951))) (node (node (node (lf 12013707411) (lf 141303956250817) (lf 12013707411) (lf 12013707411)) (node (lf 101716973740197) (lf 119860995244116) (lf 101716973740197) (lf 101716973740197)) (lf 6241787981) (lf 131407143526599)) (node (node (lf 999903581619609754) (lf 3227955) (lf 999903581619609754) (lf 999903581619609754)) (lf 33539064504349) (lf 14698586323) (lf 59930565189677)) (node (node (lf 3288670247) (lf 3490145) (lf 3288670247) (lf 3288670247)) (lf 11806208974138999439392) (lf 104576584825608357357961242) (lf 8855513644349823500462)) (node (node (lf 1433647) (lf 131952670539816) (lf 1433647) (lf 1433647)) (lf 4899528771) (lf 12986944728738600517664) (lf 8523849851))) (node (node (node (lf 116560313360530) (lf 3416479) (lf 116560313360530) (lf 116560313360530)) (node (lf 4362543157) (lf 139652607492186) (lf 4362543157) (lf 4362543157)) (lf 7449747535) (lf 7584145449)) (node (node (lf 2885984291) (lf 3375425) (lf 2885984291) (lf 2885984291)) (lf 139101174472891) (lf 119311307530389) (lf 139104127639757)) (node (node (lf 792726454291169416) (lf 3342701) (lf 792726454291169416) (lf 792726454291169416)) (lf 9445602264933595545760) (lf 51133398294605) (lf 132507191877809)) (node (node (lf 12819226795) (lf 138550545711156) (lf 12819226795) (lf 12819226795)) (lf 48933166964805) (lf 1153045214564843680) (lf 1711436585126035516))) (node (node (node (lf 120407060603027) (lf 3162383) (lf 120407060603027) (lf 120407060603027)) (node (lf 136352328261800) (lf 136354877866086) (lf 136352328261800) (lf 136352328261800)) (lf 16040714439) (lf 13282196226605524254760)) (node (node (lf 29139809902627) (lf 3162443) (lf 29139809902627) (lf 29139809902627)) (lf 9298023808194401632412) (lf 729173) (lf 62129856929895)) (node (node (lf 129204227498147) (lf 3424633) (lf 129204227498147) (lf 129204227498147)) (lf 13624729795) (lf 1826911) (lf 811091)) (node (node (lf 132504104607919) (lf 109963645616186) (lf 132504104607919) (lf 132504104607919)) (lf 972888033719779464) (lf 15369789635) (lf 115457101795695841518534718)))) (node (node (node (node (lf 147339658756124) (lf 141304358969569) (lf 147339658756124) (lf 147339658756124)) (node (lf 1482805) (lf 138551351017536) (lf 1482805) (lf 1482805)) (lf 129207314800843) (lf 125909316706469)) (node (node (lf 10537361557) (lf 3309861) (lf 10537361557) (lf 10537361557)) (lf 7010609527555859234970) (lf 132506252353737) (lf 1071986469458690250)) (node (node (lf 1368103) (lf 3440987) (lf 1368103) (lf 1368103)) (lf 1144019871287591070) (lf 123159866671304) (lf 140203907735783)) (node (node (lf 7315365933) (lf 3539327) (lf 7315365933) (lf 7315365933)) (lf 125908377182403) (lf 1008928926708908190) (lf 139654621749478))) (node (node (node (lf 945853788618653843) (lf 9482770506747171569856) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 99517816152213) (lf 128657088397396) (lf 99517816152213) (lf 99517816152213)) (lf 7315628109) (lf 1108016365720846534)) (node (node (lf 53330676293661) (lf 3506485) (lf 53330676293661) (lf 53330676293661)) (lf 35738221977645) (lf 14698569875) (lf 68727060930637)) (node (node (lf 97318121824421) (lf 3391845) (lf 97318121824421) (lf 97318121824421)) (lf 141300197744825) (lf 122610245066907) (lf 1974385)) (node (node (lf 7449485359) (lf 1474612) (lf 7449485359) (lf 7449485359)) (lf 6912860231) (lf 123710025179345) (lf 8523833451))) (node (node (node (lf 466977) (lf 3383707) (lf 466977) (lf 466977)) (node (lf 8120639541) (lf 131956428636256) (lf 8120639541) (lf 8120639541)) (lf 6375989319) (lf 8121098341)) (node (node (lf 3422904355) (lf 3547567) (lf 3422904355) (lf 3422904355)) (lf 139100906021037) (lf 972894631594852500) (lf 132507057823917)) (node (node (lf 1400875) (lf 3482023) (lf 1400875) (lf 1400875)) (lf 1597507) (lf 68725718605853) (lf 1153054011731837136)) (node (node (lf 16040583343) (lf 1638472) (lf 16040583343) (lf 16040583343)) (lf 114912455614661) (lf 6913040483) (lf 17181941948))) (node (node (node (lf 120409073901723) (lf 3293455) (lf 120409073901723) (lf 120409073901723)) (node (lf 33539064487979) (lf 136355146301546) (lf 33539064487979) (lf 33539064487979)) (lf 53331750412361) (lf 61030211084331)) (node (node (lf 55528894341157) (lf 3457359) (lf 55528894341157) (lf 55528894341157)) (lf 35738356244527) (lf 8120901705) (lf 62129856897103)) (node (node (lf 129205167055019) (lf 3539321) (lf 129205167055019) (lf 129205167055019)) (lf 8338874188302428700867) (lf 6510338127) (lf 2023651)) (node (node (lf 132504104607913) (lf 125356808634426) (lf 132504104607913) (lf 132504104607913)) (lf 50032947060803) (lf 15504007331) (lf 141304358887615))))) (node (node (node (node (node (lf 1597587) (lf 140203773386943) (lf 1597587) (lf 1597587)) (node (lf 1466419) (lf 138550948364346) (lf 1466419) (lf 1466419)) (lf 58829979607107) (lf 7315693667)) (node (node (lf 2214830107) (lf 3490073) (lf 2214830107) (lf 2214830107)) (node (lf 94905178124558541550665754) (lf 139654083887216) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 62128917192777) (lf 109411845445267746617638954)) (node (node (lf 99517413499043) (lf 3391829) (lf 99517413499043) (lf 99517413499043)) (lf 1432213954964701230) (lf 6510288981) (lf 61030076833839)) (node (node (lf 1053944578930204834) (lf 3416479) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 55531042021443) (lf 69825364451407) (lf 1728691))) (node (node (node (lf 647215) (lf 141304224751857) (lf 647215) (lf 647215)) (node (lf 33538661720085) (lf 125357748158536) (lf 33538661720085) (lf 33538661720085)) (lf 1053962173398212802) (lf 1062975421309026468)) (node (node (lf 846764701413228692) (lf 3195179) (lf 846764701413228692) (lf 846764701413228692)) (lf 855786745484361882) (lf 1728595) (lf 1941613)) (node (node (lf 127005338427555) (lf 3342685) (lf 127005338427555) (lf 127005338427555)) (lf 35738356228129) (lf 52233044189259) (lf 140203773485287)) (node (node (lf 11879686309) (lf 109962437656616) (lf 11879686309) (lf 11879686309)) (lf 954875284611965122) (lf 53332690051161) (lf 136905775325369))) (node (node (node (lf 46732801187861) (lf 3187075) (lf 46732801187861) (lf 46732801187861)) (node (lf 846777897163571364) (lf 123159932829786) (lf 846777897163571364) (lf 846777897163571364)) (lf 15906513101) (lf 9076870067985174806694)) (node (node (lf 123708011454623) (lf 3506491) (lf 123708011454623) (lf 123708011454623)) (lf 68723570810925) (lf 51133264076821) (lf 132507057873125)) (node (node (lf 101716168335497) (lf 3309929) (lf 101716168335497) (lf 101716168335497)) (lf 141300197728441) (lf 122060489179290) (lf 7583965233)) (node (node (lf 7449600047) (lf 119858847760436) (lf 7449600047) (lf 7449600047)) (lf 127007486173379) (lf 141302345490593) (lf 8255135803))) (node (node (node (lf 50031738724379) (lf 3326217) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115288703145) (lf 128658162139236) (lf 106115288703145) (lf 106115288703145)) (lf 14027448519) (lf 6778593321)) (node (node (lf 12013838499) (lf 3293509) (lf 12013838499) (lf 12013838499)) (lf 139101174472877) (lf 6376071251) (lf 9298240007368016167116)) (node (node (lf 58827831894059) (lf 3424627) (lf 58827831894059) (lf 58827831894059)) (lf 6644359235) (lf 68725987057693) (lf 1153054011597390000)) (node (node (lf 62126769446957) (lf 1884262) (lf 62126769446957) (lf 62126769446957)) (lf 119310502125705) (lf 6913024067) (lf 69827243532351)))) (node (node (node (node (lf 4899282953) (lf 1153061708313116862) (lf 4899282953) (lf 4899282953)) (node (lf 1378133375302656034) (lf 119859653066816) (lf 1378133375302656034) (lf 1378133375302656034)) (lf 120410416455883) (lf 55531981545509)) (node (node (lf 2214830101) (lf 3244315) (lf 2214830101) (lf 2214830101)) (lf 105016045559979) (lf 132505178595533) (lf 131407546245323)) (node (node (lf 125905692598437) (lf 3359063) (lf 125905692598437) (lf 125905692598437)) (lf 140200686117039) (lf 66526963769417) (lf 69826438291503)) (node (node (lf 3020251173) (lf 3539325) (lf 3020251173) (lf 3020251173)) (lf 11953868503918762827842) (lf 140202833862875) (lf 991351))) (node (node (node (lf 1695919) (lf 141304224686273) (lf 1695919) (lf 1695919)) (node (lf 11363464594523139899412) (lf 136352864600136) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 6241755211) (lf 7449927751)) (node (node (lf 12819095707) (lf 3178801) (lf 12819095707) (lf 12819095707)) (lf 35738222026781) (lf 745555) (lf 62129722712109)) (node (node (lf 126455515504802) (lf 3375457) (lf 126455515504802) (lf 126455515504802)) (lf 11806208975238779568160) (lf 52232909905947) (lf 140203773485231)) (node (node (lf 15906218149) (lf 125355600674856) (lf 15906218149) (lf 15906218149)) (lf 1026937276964864197) (lf 53332555800609) (lf 1153058410315055288))) (node (node (node (lf 117110136348821) (lf 3260675) (lf 117110136348821) (lf 117110136348821)) (node (lf 846777897163456660) (lf 131956025983066) (lf 846777897163456660) (lf 846777897163456660)) (lf 5436465227) (lf 6913040425)) (node (node (lf 123158188531870) (lf 3162431) (lf 123158188531870) (lf 123158188531870)) (lf 106115557187765) (lf 12544182333624451366932) (lf 139104127639781)) (node (node (lf 101716705222793) (lf 3457387) (lf 101716705222793) (lf 101716705222793)) (lf 141300197695649) (lf 53332555817037) (lf 132507192107185)) (node (node (lf 12819243183) (lf 128654940913716) (lf 12819243183) (lf 12819243183)) (lf 126457663250626) (lf 1153045214564909264) (lf 1711436586065559612))) (node (node (node (lf 102815008792731) (lf 3260685) (lf 102815008792731) (lf 102815008792731)) (node (lf 105565532881064) (lf 139653278580836) (lf 105565532881064) (lf 105565532881064)) (lf 14966972619) (lf 8120770601)) (node (node (lf 15235113123) (lf 3227975) (lf 15235113123) (lf 15235113123)) (lf 7084401006900703232156) (lf 6510288981) (lf 9298226494919463764140)) (node (node (lf 102816082665643) (lf 3252619) (lf 102816082665643) (lf 102816082665643)) (lf 13624713411) (lf 105181121531399715726917660) (lf 1007715)) (node (node (lf 132503030849709) (lf 2064508) (lf 132503030849709) (lf 132503030849709)) (lf 119311039013001) (lf 106993846205060452603936802) (lf 14093884496544902398014)))) (node (node (node (node (lf 368669) (lf 141304359002337) (lf 368669) (lf 368669)) (node (lf 12550824099) (lf 128655746220096) (lf 12550824099) (lf 12550824099)) (lf 129207314784459) (lf 13134568224772871192612)) (node (node (lf 6241361941) (lf 3424547) (lf 6241361941) (lf 6241361941)) (lf 105015911276715) (lf 123709085556937) (lf 130307900137643)) (node (node (lf 1026915284316102818) (lf 3490135) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 864796144299262110) (lf 136904298930389) (lf 140203907735787)) (node (node (lf 7315267629) (lf 3441023) (lf 7315267629) (lf 7315267629)) (lf 125907571876035) (lf 140202699612367) (lf 17114800375))) (node (node (node (lf 14161191059) (lf 141303956119745) (lf 14161191059) (lf 14161191059)) (node (lf 101716973740181) (lf 123159530176596) (lf 101716973740181) (lf 101716973740181)) (lf 7315529805) (lf 135805726941383)) (node (node (lf 1318945) (lf 3375413) (lf 1318945) (lf 1318945)) (lf 68723570860085) (lf 14295916739) (lf 68726792478797)) (node (node (lf 3825541159) (lf 3514795) (lf 3825541159) (lf 3825541159)) (lf 106115691421881) (lf 104576584816600607743361050) (lf 9372026984762365821102)) (node (node (lf 3288719403) (lf 136350717116456) (lf 3288719403) (lf 3288719403)) (lf 5302198343) (lf 12986944728738600452128) (lf 8389615723))) (node (node (node (lf 116560313417877) (lf 3449251) (lf 116560313417877) (lf 116560313417877)) (node (lf 66524816023605) (lf 125359358771296) (lf 66524816023605) (lf 66524816023605)) (lf 5302214727) (lf 8121016393)) (node (node (lf 6644080675) (lf 3408193) (lf 6644080675) (lf 6644080675)) (lf 103916399665325) (lf 117112149942421) (lf 139104127639725)) (node (node (lf 828755251310133384) (lf 3285391) (lf 828755251310133384) (lf 828755251310133384)) (lf 9445602264933595480224) (lf 68725718605909) (lf 141303419347153)) (node (node (lf 16040452267) (lf 139650057355316) (lf 16040452267) (lf 16040452267)) (lf 4899528773) (lf 9445746397715736690848) (lf 141304224653501))) (node (node (node (lf 120409073885339) (lf 3211535) (lf 120409073885339) (lf 120409073885339)) (node (lf 1531963) (lf 138553901154406) (lf 1531963) (lf 1531963)) (lf 16040845519) (lf 1925227)) (node (node (lf 55528894275619) (lf 3195211) (lf 55528894275619) (lf 55528894275619)) (lf 9298010295745849426076) (lf 6510288969) (lf 69826572574827)) (node (node (lf 129205167038635) (lf 3449251) (lf 129205167038635) (lf 129205167038635)) (lf 14161600707) (lf 6510338139) (lf 811059)) (node (node (lf 106114751766697) (lf 116560715481146) (lf 106114751766697) (lf 106114751766697)) (lf 972891882211819656) (lf 15369789603) (lf 141304358953183)))) (node (node (node (node (lf 1417373) (lf 141304358969537) (lf 1417373) (lf 1417373)) (node (lf 31339638579221) (lf 139650862661696) (lf 31339638579221) (lf 31339638579221)) (lf 129207314768067) (lf 130307497435301)) (node (node (lf 12684861595) (lf 3162407) (lf 12684861595) (lf 12684861595)) (lf 855787295844221098) (lf 1008921229322191048) (lf 1071986469458690218)) (node (node (lf 1324083581899038754) (lf 3490139) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 1144019321196232862) (lf 136354476007636) (lf 132507192058063)) (node (node (lf 11879686315) (lf 98967321215016) (lf 11879686315) (lf 11879686315)) (lf 117111747322053) (lf 1144037465621479582) (lf 2039929))) (node (node (node (lf 1220629) (lf 9482770506746634698944) (lf 1220629) (lf 1220629)) (node (lf 103916265447589) (lf 131955623329876) (lf 103916265447589) (lf 103916265447589)) (lf 14027432139) (lf 1108016365720846502)) (node (node (lf 6510092321) (lf 3522869) (lf 6510092321) (lf 6510092321)) (lf 35738221977629) (lf 981901281160872082) (lf 68727060930605)) (node (node (lf 101716168335525) (lf 3424613) (lf 101716168335525) (lf 101716168335525)) (lf 106115691323553) (lf 122610245001371) (lf 7584211053)) (node (node (lf 3154468903) (lf 102266661453876) (lf 3154468903) (lf 3154468903)) (lf 12027736546106405347394) (lf 141302345490649) (lf 8523833435))) (node (node (node (lf 3825475605) (lf 3178761) (lf 3825475605) (lf 3825475605)) (node (lf 4362543145) (lf 136354475212896) (lf 4362543145) (lf 4362543145)) (lf 7449731143) (lf 7584129097)) (node (node (lf 6644129827) (lf 3391811) (lf 6644129827) (lf 6644129827)) (lf 139100906021021) (lf 118761551708308) (lf 139104396091597)) (node (node (lf 32438747504683) (lf 3506545) (lf 32438747504683) (lf 32438747504683)) (lf 4765294659) (lf 53332555767885) (lf 1153054011731837104)) (node (node (lf 8781505959783715651750) (lf 1736788) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 119310502125765) (lf 7181475939) (lf 140754468831420))) (node (node (node (lf 120409073868947) (lf 3326223) (lf 120409073868947) (lf 120409073868947)) (node (lf 33539064487963) (lf 138554169589866) (lf 33539064487963) (lf 33539064487963)) (lf 62127843434569) (lf 59930565173323)) (node (node (lf 10773348923201055662114) (lf 3178833) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 69823350956091) (lf 729161) (lf 62129856897071)) (node (node (lf 129205167022243) (lf 3187075) (lf 129205167022243) (lf 129205167022243)) (lf 1613893) (lf 8523620447) (lf 2023635)) (node (node (lf 864788446912544936) (lf 126456320278586) (lf 864788446912544936) (lf 864788446912544936)) (lf 58829040083011) (lf 15772442819) (lf 141304358756543))))))
set_option maxRecDepth 524288 in
private def p2439461 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x3246022823090d321a400e4c8f84a22bea646c5750ba9322e30984ce991309745d84c878952321602284cc990709743d04c8185f60a7a63fc3b909d531f635887ca98f7011463cc97b10b2133263bc2c10f9d31d6014871110fa24ac4ac4c7382c605a429a853300ce101c2008ad898e30bfc3f848f592fe23d2179c36f08820eb2178c2f3003e0bc262dc82f18b531be2ee85df14ea1c5453e4bed89362fb25c1c2e9170531b622384450c4131ae3908c69824e18fa632cc6518cf1b8c3ec4c6597461f62631c809101a0c445a44c5398a6318c4d38661144d318e336865f135d3186390876498a7314c5344c5f8fb2316637186e518b131762f8862498b71f6437086df18b3009462bc2e90fb9315612c800f00c5314e5168667136931466288a290cce26c2628c64d0c9e269a627c57b14a1313623884650ec9312e39184930ec931261728248988f0f1431e4c458f061382621c731006131060fa831e987f15d43f74c3d84ae2ec261dc1f30ec930e63b38c3783a21d7261ac1af004930ce0fb815a986304840ab4c2f8d4e1882616cb7912e530ae0d68024921f17e431e485d90ba243c2754c298f96309e5b88982984b1c5c5994c238d4e1d22610c85d13222f9a60fc57f17ce30765b084ea922725dc4894c1b960e13aa60cc993121d305e014830511a321ec4ab88d0982b1df45d6448d891a112a604c2ed05d630225b3c49d16cd304e2f98788982301fc01e4c0f822230362f98c0b8d8e188a22ac45308a92e461338b9098131b7c0124c0784220b3c123487f84ce07f41a848538052214c43f4c0584a21eb2601c2b7050d300624385b897ff12bc2bb853497fb1e1434f4bfb80fe152a5fcc907130e24c2386c7910e1a1faa5fbc07f054d2fd636d802497e70b943ee4bf18db22fbe1d1862097db1b6c3b34bd98dbe2f625f5c97b17612ae655c88ba97d32ae44844be78afe1e4c3f74be58e6220225f1c7eb17c32dc44974bdf83b200c242bc85712652bf657e899097bb22e446b4bdb8b0216e422ac4550fd522e64c388b8927b261c49e4bd98dc20092443c937110d2f5e1d1862497ab1c143194bd3873e136a5e8c85712e92f3e457888b92fe222a5e6c97512ee23625e5c0b306392f263f784610fd92f1e10882a0978b00a40358877111b26044464bc38a321ec25dccbb9116d2f064c8885d12e22ec25dfc41f0a912ef6275845f0fd52eee38087ea977321744c887ee976f22e442a8bb592e62ec25d9c2db05412ec63c787a0975f09143134bad8222188a5d5c4a9099d2ea615887ce974f1dec45b899312c52e961cc84da97471b940124ba184da1eb25cfc71d10152e764b98b9b930e26125ccc8370f552e5e13487ac972b0c345644b938af61fba5c8c1fd06b52e3e25a8544971b08a45c5c8b910aa25cc3d04b89883e152a5c3c82b0f5922fe42d88be970b07f40ac4b8385ce009242cc85912152e0641587ae96ff08b45bec90b16f724dc45e4b79930e241a5bbc26b0f612dd6133811102a52dce4b88b71932626425b7c5510f9d2db628b87aa914325bc4504b6b850a230642e88c096d320643ec4b6787460fe25b2c6cf0fb52d8e28c87aa96c3244c4bb899696bf09a45aec8350f592d6e43c88ef92de23ba5acc5f10c852c6658c88b896af20cc3d54b5584120adc1144b53874a13645a8c24d05c30b8c1708024969f0d842168409072223d44bf88e0969b189431184490dba00925a5c6250c4611241d34b4988ea2cd25a3c73308ea00c25a2c17f0d492d0e2ef86a90d092d0638a86a4967f1e643c44b3d8f1a1fb259dc5df0d621a0a59cc5df0d622b143418b37930625264c98948966b07740184b338f2e206c4044b3194b2194452e4b2f959e2972592c5f516492cb657b8179054d2cae22185489653110c3ec4b278f0e0a4c2a24b258bee002a591c07d00612c8618a8b1f862600c258ec5f70f112c6e391881510112c664c38972962f01144e4494392ba250a55fcabf00052c5601f84cc962708a4588c0f30c4d2c3e06880b4961b0a840598544961701fc2a24b0988de00c2583cafd121d2b5e07b8ad6960b0a843c0880a96071664580c59700612bfe3cd85f90f112126424800295fb21744824afb808a08aa56bc00301fa2b5a57cc54915ef12f457ac4bb00152bce16f8acc95e30b7c16e802495df085c576c21900152bae34f86a503622ba6221802495cf01dc5664ae5882e0092571c72f15c31cb40184adf90ee2b7600e884b10d52116423884500052b6e2ff841f0d452b660018ad7803a21144bf886895ab000c47f897f10892b46568887495a71e5c409880a95a325fc47f4acf8cba295a566c6d70daa0092565c41d0b2e150a564c211059e0a82563c6bb158b0b043e64ac387822b0620c837c957f00a4424898110ed2af643b8028957700fc01e4ab990ae262255bc37306de1a7255ac1230c852ace1d18a249563040c1254aaf8ca2197452c85f114ad2ab654787a09557098c3d04aa987462a9e0888624954b273432889d0952f2a5c54a4aa384ae276a54bca9702222a864ed8a9f84c2268254eca3b0ca228fa54dc4ed151e136c1d18a9989f213f45124a9784a2091c54ac9db04ae26f2549ca9314d629d43248a8295272a4c532865114d12a4e325865d14e52a4627c8a56951f2a3c27984f9146d2a3e52084ef14bd) (ReplayFast.packedGroup 6 0x247a456c937122d118e4ae8462839325740e4477b92da1dea44bc96b0ef521f64b3877a90f7258c3bd487392d21dea2f7c93b0bdd118e47e846286d7237c1b5420f916a083a0e4c8ad0391038644b80e0805321f4014486f90f600a200ec873003921b6436801c90a321bc00e400390a2000a427c84f0005213642680029c23194432c89b50222195c51683a30c4a1e0c707c5f50bee3836005804d09c52d163008b4498e71f146394bdb8f1a2f6a705caad14bd180e01c860295371e7c54d4b398f6e2ce26f2c5f31bc935163c98d4498e31f046384bd58bca2f525cfc79b173d2ece1088bb298d717f46354c3d89f230f2704c79917412d062fc8b409c0f17f455a4e058f6a2b12701c7b516792cee3db8b3a9b5f06846d74e0184d2301a6cbc2671b2d354e2208d529bff040c08681829bfb067c1014dfb817e09541974df980460be26fbc2d50fb937d620e869c9be711dc23487649be31d7c23587669bdf10742fc87290d39253e4ae894e930b26143d04ded82820fca6f5cb71198137a634b8548917725dc45d494b930e252a6eac79b101521de3cb880a90d71ed46ec8709005221dc4c0886b1baa1ae435b801c9bcf0e843144de58da21a742208620930b26144b94de381620a826f0c6cb0d9a00926efc177053d377604b87ce9bb706940c14dd98ace375e16487ce9bab1f343e582c9058e159400e4dd380820b241154dd1812e08aa6e7c0e5053d21c600e892b10e137362c28dcb895e13aa6e4c7870541371e3db8dc58d561f326e1c551146937062e587669b7f1d7c22387649b7b02b41ac4dbb973624426dcccc11b6f309c67d4db581920d5a6d9c7b50f992346468802891cf24ac4734bfd97fa0a7a472c96f11c936c601f822a91c726044714daf81ca04626d6c0ed01d60a7a6d5c7850be617dc0c1829e9b531bcc6d3c3b10c7936963dc8da38aa21f2a4c2c987130a1f326d0c7271021367e24b85d09b3b1c143f54ad189122b440144d9b82fe0a7a6ccc3970c41365e0888c069b2b02a404d80cc9b27031c03e80b49b2312bc51a4d8f9072363624e87649b170e843104bf5854e0a7c04f8aea8dd31b745fa46e78dce008c37446038076180a5a1c7b7168523ae4bf88ea9b131fb46c3c2ff13b536163c989f09b071e4c53c4d818042007c3754d7f896a1f745c78d7d8a8606c46bdc09f165200926bcc577138d0c6e2f883c50c850c6618d802b063135de4c489330ace1f3c04885b49aeb0f2423384750ec135ce0eb8182971b1da43b98b8c9ae315f42dc845109d535be010802305dd35b62778cc49ad7092c12380a500a535a650082b1142d359e223849e92cb25943bd4d65820a188a6b1c7251ac30c4c4054d5f83e61c943b24cc98a0612ac6644d5d841227626adc007001234726acc5450a8e0de42114d578bba177c5384d55813e15226a9c36f084535460528bd8920f1dec48384ea9a9f2044404830d1085353610482289323133402c85b49213265c4c88977132624244978d4b8b6a352602c8cb69a7b204c69e4d478f2e206c3d54d079a0e264263ec7b718f935163da8c929a871ed43e54d41930a261c4988ccc9a7f090c3124d3d8f2e202269dc6bb071634e63e58d3797d2132a69ac977121134ce3938808927f25dc49f4d318fd60ec460e488592ee2212697c8351a3134b613787b09a571a6c2a548f392ee23ca694c04d0491349e3de87ec9a4b1a6c1534d2380720202690c6f30d3d344635d89871a21347e40a871d19fd24564a189149a3b086c3c44d1b817e0cba68cc7990f55345e05f833299a713dc6694d158f321ec2689c1230c7d34464c287ca9a1f0ec4275495b92ba256a686c36f0c41342e40987aa985b30b42654d09842a1e22683c993125e33325bdc5f1154d242e4858b7b0455341617f87ec9a071bec1dc8c1d0fd534060028009097d21e643c802899ff1e6c4044cfd97c216d249ac937126933ee3db86ab0f952cde59b8684952f09441a88a9699f30e743104cf78a261e8267ac2a90f9d33ce3dd82b70f9d215e3c7885697531eec5d44cf184c62ec2677cc19125d33b637d87ea99d7263c45f822899d31ce434e4ce7984e1f3a672cc270fd5338e2da87cf19c32e6c4984cdf80ca14d266ec2fb1015336e026824c864b0c942da48578a26215a301c6030f1133063de8cc096b72d6c0144cd98a0e333266bc045045933562818cd3890e16ca4a0c977128133464cd88590995333e2fc869c955714345554603800a001c30149079222261c4b24855920e215449885b492eb1e5425483b9071613ac58384ca90af098c05f87a10b6a215c4ba4c1b983632da666c0bf0b69332e60c897099930e2c2654cc78de61d82662c4a90995330e2bb85b299831bdc3f54cbf8de61faa657c7bd195d21d613587ac908f211c43a8028997b0ec41f94c01817e300265dc6eb0fc132e640a87da996f12a42664cb5902a1f62659cbb7046132c6301878891b72674197885b90b6236a657c6f70f26324a656c4a90ac21334655cbe90fa532a605f800f04be018a653c4b11089329635887d299471edc35887cc994312b456c4c9f904e1eb264ec3b107e6147264dc0bd15bf2b7c01441998332065419a4c998d1a1a142188408992f1edc3588ac497570104115484b808a2eaa424c84b1091325612b8209055608a2649c57f0fd5)) (q (ReplayFast.packedGroup 6 0x1fbc18187eb0eea13e45d88971183213ac1b3845f1cf93bae1048ea51dd626b44db89ab09f212bc47e89731cfe1e82775c2091d4a3b8447e8ee5895e2782770c97313da096c3d0866b09f22a6432c8a5d0746296436c8edb8be21882734ce6913c93b5617f8ebf855637ea73ec8791d9e03d44264e699cee3a9473e8ebf14a629844ea8a8913722a3425784f91cd203ec7724ebf9d7e39dc7528edb1daa3b844d5866514a13ba61818ade9dc30824257887b12e23b845458e6913753b864d080fb1326082425788fd132a1fbc44b88b510f622dc76789069cd3096c7344ed59db639dc75285df1daa3b844d58a4d1d422ee45074ed5951626ec76a896b163230f2770c5df1dc226dc4d98ea11d02269473482ff1dcf30844b84ee18eea03ec5dc8ee11436096c27c8e691dcb25cc4b888b911be30645b884eb1d9e1fba770c5df1dc6096c27c8e6916e63b82771cea114f93b8607d85df0eea3a843f78a7d04b639a44b989711172237c60c8ecf09d53b6e1048e771d4a298c4d68a4714be2ee4257825b142239a4750897314b6177c47e4e7d9cee278473e8edb09f6298276dcedb1dbf13ec4e44edb89da12bc75284fb0412298c4d68bb914223a8452d85df11fa26543f587051a32296273ec9e3137a12bc75282091cfa26ec4dc8edb11fa265476ec7ef05fe269475089b318b633044da4edb8bbe26cc75089a51db30bfc768c2ab1d472f9c745c99d10b637ea73ec209095e3a9473e8e8b1da22a345f389971d4621f2768c209095e3b4476c4ea38bc617842ee84af132e265448988df09d63a8c2994e8b841212bc7458ed991fa265476bc7ef13e13a2e2a7855301f617842f18ed1151a2f9c4cb88bb04b23a2c6a64ed18bbe3b4476a8a8112d6094c15588b90fb2235c364832d1da707a45434ed181f62f9c4cb88bb1da139f607d8209095e3a9473e887b112e23f448388b7116a26544f88ecf86061fac22f88471d9e3b362a9854f10d20acc7664e7d93de39f445c8ed29d9f3b3c29a4ed595023a8450f4ed381f63b463ee82a91d993b2e7658d869d9f09ec766c2591a9939f64ca85df13e209dc73e8ecb9d4227a2764c3030fd6117c5ad83be9d8f15dc4f04ec584b60824254854d0f4225cc4b8897b16f223f460c8ec3926a13ac760ce9d0b653afe4cf866513a53af653a8ebb8cca26c275cc4f509f628da75bc391000623a275ac5ed1d293a761b3845109960f4c2198e9c9d67082447e4eb18f2e2032742ce8500d13abe1058ead909a223a755c08700d13aa63c98a449d4f1e4c5374ea58f821f1c52a4ea38cce3a52750c7d90fba3a7e1748acc9d3b0e4447088eb108a17a41df4e9b91fa265274ccd4d1d2f0aa43ee4e9588ae0efc00188f09d27157c748c38d09953a3e4fd857713f13a3651b857714693a2e1598ad89d1334d448e4bb985fe2ee44b54e87934619944fe4e85911a2af2741cabd11ee102a740ce8104c2095c4cf4e81934a096c4e04e7f9342096c4de4e7d9cf639d24b5c2ab12d539ee3e087bf13f139e63e08e749cef39dc2bf8585148d39de531857714a939d671d89d89ce7297c2a88a509ce311a423983f69cdf0ac41964e6d934a198450c4e6b82fe2fd2734c7a11522199427c89ac9ccf297c54185b50b6602ec732c48509022b7a731c7b713d139861f487609cbf013c17182489cbb09944d04e5b93d21ac44f24e5994c6154452a4e57815a033272ac6e9004a394e1d286269ca3075c0ed80f09c9f049c3234e4d82fe378434f4e4b9bc21a72724c02f08de391e3528963030139163dd87b71401390e239846f06f9390623983ce9c7f276471d8e3d8f22279a71dcd870fdd38e654086b114dd38de4f58e35998227a2719c6f50d0538c605880809c37386c53d86b114d138be23b873900561682716c6010b3f084c3c4459b8b3e00b42cd4e2b8f761ed45044e29896e17fc3c44e279532297c2888a2e932714044c94e258bf618f2711c6610cd629aa710c2130f1203a41234e1f8492093c10981169c3b097c4d04e1b8d561aec5334e1989f616d270bc9b7140a274c4c08a6a9c272f5470986bb14ae15445244e0793ca25dc4de493b9bfa24ec70387ca9c2b085425c87889c272f54703c7cd056e27242a889c69bfb1ee43dd89f8995b08040d58c65833e1a7a4bac005042a25d25eac7bb19e61f2c35d89ca932713ec52f4987939213e44e94981856e1eec35d897715721f324bfc69d12c61bc24abc0e512ad25de07d8b5492eb01344b7c24b049206b408b496d896a107c20b83a909b524ee49d89f90f721f2a4b5c20904a625a607d822892cf17cc25a839d12cb107c1be49638d3a0694352495d817e097c19a4957834204524a8cab70be60e94210869c927727ec2a889f8926f13bc656492b90623192491c4f112e9247e3c88bd492371e6470348d3839637f200ec8d30039000e469800290cf234c4334029925600a2432c92b10c921be4ab886e90a3255c428484f92ae213a47cc95711f1083e4b7820e909b25bc426489b92de226a431c96f10c524664c08950922f260449148f7930223da453c981114d22664c08898919f25fc46748a592fe229244fc97f113d21f64bb887c81c325dc07048fd930e25921b5c98706d5237e4c3891a9187261c461487b932621ea46ec9931231232646e88c89113237444448b5926e) (ReplayFast.packedGroup 6 0x29a437b8a669eb3267442d80fb1daa284c3ec86cf0db23d5e50b86f714313d562bf87eb132e22ec10487dd05522bea7a9c0451bf62f741154f518c0205d434f4f4f895221f27a6c25513493ce610482b5008e08aa5dcc00304ee2ee43e087c513762a345228a811aaa1f6454586cf0cca29ba5dcc0031e722ee44f74f4b845602241434f498d0a10c43464f078c4a18840718f069e8f22344538f4582da3cde035828a981717c46054edd8be61b4c3134d7f8be2188a5dcc277177226ec5228a8b096a1f743ec8d7d036219945378c5f0d9e3cdc1774bb997723b746bf825b04a6286c62f8c5b1c462a0a6bfcedd0fb23d1473685751afd39b676e82770fde0bfc7368f470cca317c7508c5b14ce33045344f479dc6316c6608a829cdb1f743ec81b1096a0bbc6be809f014a1524271846f1aa61b3c3648e6d14253d163ee82a9096a08244cb8f3f11763d0c50d8d4d18be03ec5354edd8fba0aa43ec84b5041209dc4db8d7d1dba265c7a18e811e630ba45c18b290892152479884e29dbb12d46be85751db93d0e45d8bd104561e8401f8f4189da137a79cc0031e7227ba79fc99d10b63b5279ec5b50b7210d400e89270ae13ce613b8f391aaa291279ccf39177326a42bf8bb89e77070c5e24d7d8fba1f646be854497732ee451c8c5f141a0bfc745c2ab1d161fba5dccbb9141a316c3308a3e9e7309dc6aac7dd0fb206c425a8d7f1aaa1b3c37180251e6f027c052854909c63cd62378d529e672f9c79582869aab1f743ec81b1096a35fc6aa80a5004a2ca42a48f31806638c26aac1b1096a137c271851908920ea4012836f1aa931e663c87a09e5f12ac3d0897312e22de446f8b71099614cc3f787eb085a116c7744f2d8e2a18f2795c8c913393ca669a8f2786fe133a792c5630abe2b72791c25b1d8b08247624ca181ea03e46504f218a9a12ac1048259008a3214482890d11ba22fc29a827b04553c7e12c8b7f808a2dfc6424f1d895a2112642c50719090f563378a2687a70f541e985b29e33188c78c8a109e3717ac25988fc9e3303cc64a4f178a9e3c5624185b29e2702dc1ab4f11992a3c3e09c832c9e1b29d44d88f0b84b61e82784c6250c423c1e0d781149e0b31b424f4f03936e3b2c5414f0183d20cb2762c2b31d8703e41144eb591d62382752c1e912b939a62598abe98f729ec2438a2a91db23d443440039cd2000c47689ee953331ec3d0499189de12a44cb899b1a6a244c761887c91db181473b8ea511da2a3c4c88a8b14c626ec5228a551d8a275a4c8c991137909961328bb0932339dc4768a8f1dde27844f182090c0a3a94257899115322fc44d9865914f926462578997133634d44898bd110fa24d42758eb51762096c4c889a8953312bc1048ea50fd61bcc4f48cc1153217c44ef854d1c6e1b643ae862108f60dfc2d98bf90995217642e8970953329d454c89b114e6096c2a686d90eba1e8423d897b1d8324d42d94eb5948226462a68ec091db39dc75288ed14c6291452a89d709de153425482091dde2a0475a85e511fa21ec498890513213ad61048a450952298c2a684ef14f21e643d5851d008a0f4465b89051832237443d84eb0a6617ac75a4c7398e60a12476c9bd1dde39dc752820911da13b468c8a99095213bc52d8bf114b12a6651a8a3b147a12bc5f848ed93c2278c1048eef1cee3a9425788ed17e227a2476c4af1cee3a9478083d111da24445bc8a9913bd23b64f387990be212bc10484eb07623b3432186f303b61fac4cb887d06ce04a40ed85f101a6038c31188490d9e1b644768737089a0efa780c9e71dff1e6428e87aa9dfb04a400480e316953bee6778cd29df33bd451b8ef789e2289277ac4ef09ee288254cc0450a9a1332001ce691532000c4f74ef390b62672001c00313e13bbe36787d8800726f400189e29dcf1b64311400389f6000a765c1e904a60cb2001ce771d4a278400189a097e3179438288fd0fc726543f540039db22fc42ed8ecb0bca17ac2f68ee70f321eb400186d90c420e943f18b8304dd3bae23a83c8800719dc257800309d622b44cd8e3680071e641d88ecd0c861bcc0ed87eb0e6e265c4cd844d117624d400189ea9dcf2fc42f28a151dce316c5394ee78bca12bc6608997133622ec489893509d60ec47758ee714513bae2f285ed0bd60edc0014ecb9d963bac770c6d90fb13b2e2578ecb132e244c27583b10cda3b845058a1707461b3c3104ee19dc23b9e28c83a300260fd2770cea114553b2e76587ee9d9f19b45054bf1895e082448388fd10f6225c1d88995116e22d43f787eb1d9e1bcc0798ecd1dc22fc477386fb1dd729ec7508a189dcf28547508a7097e31b645f886290c460ee41d185f314553b86660870517e229ca766c5f10f3218f25f8c6d90c4617c462d8a14953339a473b8ea51532294c53089d5151226e454684af0412096c27c87a112e625c445c88df11fa2dc473e4a999d4a2a644eb899f1392274c4c38bf113823a0417f8ee70f412fc662d866b13a12a6654c89f08007000c42288f1077e334c2a9854f1d9a03e44344a99934239dc77585db1dc2265c5e88eef14be096c3d0866b15322fc452e4ef18db21882777c99717a227b412d8cf69ddb12dc1ce837c9dc33a9477088df117227b44f087ef05fe0c0c3f58e7d14223a8452d85eb0bda1c2455f4e7d84b6))) (q (q (ReplayFast.packedGroup 6 0x376455c8dd29e77160410482b71f52260c4608b71050e0a1479d87ec9f53160410482b719e61f342b28b6b15ba21c455e89531f521fb47d5c997132a22ec4618f8d050d3ea610482b70e16070c38182850d8a231445d897696d708245b54fa79482096c7d2ccf704120adc4b98b9b1172230c6798dd91f3b0a1c2b28f8c87ff0ffc4d04f81931a3c5649a85b49e1b159478a46718606082415b85130f4225cc4b88b9b1172230c5b88cf31bb21f346a68565033615fc56e885110d221c43f58abd112222944a9886b0e0201ac362828b01ee05b21ffcf8104ee000c715825907fd120e23e85b887ff003c27d85251e1a0adc10488bb1ba6353407a89771d8a1e7c1818fa51316260c4c6894f11822dc449a83ff0fd6120c7c68869051622947ce884689071fac1818209056e15947ae85b300522af47328483128e19c47a343ff8606082415b85810fd221e455e884d15ba3d1c1ff86b70bd61a0a7d2c2b7041222ec6e989771d8a35341818cf30f9a15947c6886910e23e4c42389530b023e9414588c9133a1fac43587010d893e9645d8dd30aca21a445280f51f4612c443e4fa38d0205b2786c8c51312265c2bf87eb0de60adc3e686a7060614944358f0d089a1c3438089df13d227ac4f385f91a321a743ae85191f3f105c24f4f0d860621bc55e889119e6159415b87cd1bb2082456e88f383263cda007c2b704123c344c488bb045600fc4bb898d126a260c5b888c117a223cc00784f91f3d3e861d186289f3f13b45208a6b096a13841d18e269f3b1c240b6400f8412374c3d082b71a9a03d44bb8ec50a4a3e742b2800e9f3b0c0c10482b71eba00a455e894715ba3d1c2bf85b30fd6330424186718e0a19c2786c209056e33cc6ec85651e1a22ec4798bd1045600fc00784ed0a263e6e52083db896a137a007c2091d8a0adc115803f15ba25dc18187a1148229ac25a8abd09c60dfc1d18a2f08fa003c7c983b307b53c364cb82b70f9a1a9c67985651bb20c0c2928f97117e25f44c987a10afe3514379886b14fa3c343618a6b0be63e6634f89570c453c364cb87eb0de6231435383030a4a082456e8851157a22443868f0d0bf21a7c0ae8f369f2f265c4628cf30aca37641818209056e35347628f8d01ea2b74438828b157a22ac2c0816d10d61faa7cac3a309b53e4e6a68ec51f2303d456c4f8f873a136a7c6cec51e472144448806a97172e2c7914f8b84120adc7c48bc9132e265445d8b9b11863ce47628cf3050e15a47c2888b10d13e2610482b710de211c4488f8919e61f342b4856b10d22dae762819316d622da7c4c2091312260c45d88c11f0a0a1a7b7c9ad04120adc52f825b0cca295c7c3897312e22e6c4618b710f9a0a143f686a70cfa05743798f6f0d3e296a7c3c4c11c15308661089829f0716042b08cf313122f447c189b704ba3d627c1c4c10a4a2a3c7c14f859e7201aa7c1c56119e6262445d8d3504120adc55e888d00d6011c11784cd01ea12b21c1c56119e6262469a898d126a260c5b888bb056e353479c8ec501ea0e0a7c0c0031efe278a5dec589177930762c48c1d0e193dfe2b08cf3131234d42778c869e8b096c10482b712e625c45cd88b9118633cc3e68f231a9a3ce4115843d01ea1314434886d109a21ec44588a50bd63d127bec56119e6262445d8209056e2bea1c1c3831ebb16047ae4383908e0e0c55e4003800626f2798c7d90fba12d47988d7c9ef739942d94f7990d20e1c4224f778f32191a7bac9d10df627327b9c9cf0dee27427b8c505108e2af47928f71095a31e27b8c043070721a41c188489da7117c2754e6d80b22f6a0f2c5e30bc22122001c00304ee08240f28a6314c226b43e08ed3146e12d46aa87dd1afa297c154857504b639b47a189969da7298c4d682090a4a3b4c50882ab04a63dac57d4f6f8be217cc52c8f6d8e0a296a7b5c25305560bfc3e08209116e22e44608b7111ae0a1c14287ed0fde0cbc0e18461010e2f12769cc5f14ae316c3308a5c9c77297437b8a5a83cb07944f74bb99e4a3214256c4ad10912e9e2f9862296cb03ac0c041e5977208240f287c10f8a26ec5408259008a2d9445c88d71d421f743ec8a1f05521b24769895c96cb08ac11682a901f62d9453741e59c7626ec12c89bb041207940228ba7143e3da61558f52974f12a45d341e589de26ec10484a9008a2e9c50f82ab05fa02fc11588b7117a22e460c8859126a235c65b8d7112ba158c2af884703ca21a25d3cc5f18ae1f645378acd01f62a0411685df174d3d9e4858cb68c13133c304887a9ec701942a245ef91fa133c1b185ee9ebf14143d0897316f23d7a113c5050f4225c45b887ef0b021fb44b988b91e72230c5bc80f504123d8c4618b7901f203d407d82090abe3c946508871157a23f4385870f038617bc1b18285044e133a7b1cf63095a132c1b188fc9ec7213c426889110f201ac7b14f6598be29aa7b1c1c305193d7e4238879157a21a4792884d070712b41c184ca9ebb11542d94f598a0a1e827aac2871e760a1271dc9a104b226847aa8f591c7615fc7ae8c5b1d4238da7aec2091d33265c45d8cd69c773d542bf89a11eb23a644cb8e3a9d3322ec74c4f5981f63d747ac80fb0afe3d7a7b0c6fb14293d7e3f782ff14261f6436786d9142e330450c4f5981f63d647aec7d918ae317c62d8acd1eb7) (ReplayFast.packedGroup 6 0x5844cb88bb0bde29844d68a5f0cca19643358a5714b229742f886d9105e3c62650c9570d45130e65084c3090a16ca7f2c4d1099e157c6504ee78be23b9a7eec5531fb93f8656e8869157a2114380840308c53c461558f109533121c66980930b7117be0b089ed132e2f447d8416182c22a6453089ad0bde15d47f08e769fc718043c44fe194be12d42a28f8509be138c3328a571fbf0e8c29145ef94be26b43e085ef00053f760338534953327b454c89ee9eab02c401e4a999532268273ec0b10a912a660b0857f00062a6473e4bdb8b7210d42da4a998cd6166c2898c8312f624d44b988b904b61f043f782ff0fd6082454c870917b60164115822d055203ec3f08f55105e1b2450b4f5594f612b45344a9985fe144c54c866f1ea92a667e384b504b6320c4b988b912e2306417f87c104122a641d184e3007e08b407a8fdb909212c447e8f2186ce13aa73ec57f02c2000c7908e7c9fb30fec34e4e7d8f821fbc17f80030cd639f4507882f149d39f62898c8312e6237c45c87c1041212bc73e88fc9d9318c47644f2184b6082413b84b5171e144c641897311723c8433587c10fde0bfc7c284e30a460e8c54cc665153229a27c2c09d0066014254cc6590cca20bc54c8a131f5228527bdc209055637ec1438f719186235a7aaca0b105e28b2790c4b509b6137c5c78543007e0274019808106de1104115802d0552108c733cacd0fc137461048dd0953320bc36c8665142505860b08a611532297a2f7c7ef05fe17ba54cc9ad04b628dc1048003008a14347858973117208ac15585ef942220bc3358a5c844f08247aa41618006058411385ef135626dc4d484ab0a9a141412e8a988bdf1f043f782ff06061fac12c85ef1486290451a8a0d0a26320c4178b8b12e625ec51f88b9126a1c045d58fc715ba39942a785b28bdf1f043f78f211cce29442b1855f0bdd089e2bd89ab146a089c52841618f82000c2928f7b0afe1fbc3f5830305fe05844dc89b713522694282882f136a1c0455e888d1e4a09746418b19056608243d08d4d1f0a25cc0c788c3051505863e087ef05fe05845218a41141a20bc304c66b147d12b636787e082c309643e087ef05fe0c0c3f585250412141c2b1855f008a17bc5448a1b105e2a0c66087010df629f455e8a75111a3c942fc82b31d8a22dc45e88c110b23cdc379815d02c21a7c25686cf0c1229aa2f7c0450a0e09643e087ef06061fac1048c83171625cc5bc88b9045a03ec07a8f7110e21c343848ca10bdd374615a8dd09faf10f456e4fd3914e05b2113c5811ee20c0c1134f7b8a4a1f0410480030afe1fbc18182ff1ef626e44db89a9134a09742828c83008a20bc4b9897b136a22e449a8f39045616cc1598e649ef71f043f782ff060609647338a43148228342898c83171620bc4b9897b147e22e449a8bab1ef5399e12c87c10fde0bfc18187eb04123f4c5448a1b105e2a0c3808fc7111a399c15980f91d8a3c7c45b84ad11820584145801700d5399e12c8507008a399c4998d3511762ee47eac0f504593f4e28387c119063dc44bd89351eb92eae10482b517553f461048f68844f011428382590f82082464189731172089c1164f71808a141c12c820919062e2c4b98b79117208b407a8f709f9f0a2c7e6c15d0d3d3f2e12d87a116323ce25c5c25b17153f2615c87cd03260a127e3c30315793f1617f8e0a8007000c4de4fc38096029a7e0c7ef06061f3c3e585b31eba0ae421b8ade9f7f01ac1444fbd887e127a705c2b11a35000e00189f087fb0ff42994003934209640014dc38ac2370a001c003134133de67b89ac8007000c4f14c4f989e137a1ffca4704ee297c3328a5707fe382c45f898f12761a9c32c866f14b228947d4c5f117dd382e15b8a5f0cca295c52383ff1a9a03cc32c866f14b22894215c3a318b90ffe51b855719e626245e88e0a80070ffc13b80031c5610ac7a58aad1f7a22dc45f8b71131e3ea43f74fbd955a3d2c10482b704ee3cec3f789951736230c49d8cf3050e10f47c6442b885622fc4c78cf31f7715444f0442b8606082415b8d4d1d8a03d44f0855119e6260c4c688dd16e224d47d684fb08553ee676280f51f5a264c215c57b1eba16cc55e8add109210ac25985329e8729447a18fb793123e5e5e88cf69e871994524827712761a9c7a188bf12fa33da7a1c209056e35347cb80f31e86313e3c18622955b15442bd8cf3184e1fba1c1c56119e626244c18bd116e23d6462787ee86d30da451a8a410aa233cc4c48bd115590da61818209056e15841c18cf30a0a26244c18a51117623745b8857b095635343f5853310fa03d422d8369157d0ffe1ff89f09f6b19bc51943ff87fe278a5b5c209056e33cc3e6843d16d63c8c0468097050e08ac7d9c8bb11893c8e2b6885112492ace51b8209056e199452b8f23131222ec5e8822b0f4200fc276866f15661382791ca37056e199452b820919e61f347a188c511e6025c11588bf12fa1e84276866f1f2a2892479c43d04120adc2b68921124e222c479801c87ff14941048003056e09dc71583ff0afe1fbc4ca8b9b118633cc6ec87cd050e0a142b281931e453eae7d58f4b84120adc7a54fb18a26320a7d7cc210a4a3eae10482b719e615942bf8fab0fdd3d2e6ec8989130622ec4608f4a9f3b265c4ca88bb1736230c7ce8cf29f5b)) (q (ReplayFast.packedGroup 6 0xd8c62c866b151216145288f311eca290407d84a904b2011411688b710f6177c7714ffb8dee1fb262cca8318b22a12764c5e511f9316662f866514d10d8e7888ec906c63fea481c01d12050d8e33582590f82082413b900f0fd6265c4ca8d3511763b145d5825918b2290402284f5190e12a411684cf11fa03d41b1843915b131667718f3114a212bc47e8bf10bbe29d45358c591f51403e37986f70df629f453a8f991c4540161d18f950be23174784877f01c618fa764c7c115062a1476487ef132e2f448024ec99d9225cc8024ec987a21f0410482770a023c2c4b88c1916e21fac80784eb11fa0d9c764500f895212bc51f8f31149d3c467889007a00e19ac806c66d145d402e3e082ff20123bcc3f7500795063ff63378a2c9e233ee47fe8f039e22401c781500985563c02781c259041219ac32a8e2314363c0c53a82ab11b222ec6a68f8701e610ac520500785fe19ac50d4f1194320bfc7884fff8b0a13cc5278fff147d3c465418f11200b14047854f119506096c4b9897d1172216c7885003808a133a800c5151fff12d47ca4f0394360aac7814f1195063c4450c4ffd90623fee544866b15093fe64ce885b1fef097c7e24ff59fe23fcc43485650d7a1f2a7f9c56705761f3a54cc4f715323c3456f4ff185723fbe35f87cc9fdb16d46a4cd351a913fae69a8fe9926a352a7dccfb913793f9e0cd87cc9a2f097c68b4fe593a219ac4cf4f998bf21b3c7cc4fe189b63f4e1b7844107513f467c284e29a370bfc68d4fb9800627c27dbc16d05090ed61da84ea988b0e8c62286249f5f13bc522486390c621b27d6c37f1f5712ac2654fa780ca0a2a7d2c5eb10993e8e1da89809f3b02f404b85b49ef7037c7d14f3b917608aa767c2b70f8208247c388bf131e33cc3e685690ad61afc2c48ee897af082415b8f86955b21c445582b704122f5a23fc2b70f8222dc45f8b71131e1fac67987cd0e0215a42b586bf1dd1000e00189e287670c0c10482591d9e374c5aa8fc71e4621b407a847f109a0ecc7f048c791b2235c46a88bb11862dc47628d4d050a2f243f680f50386130e55e86f71fa5003e2548d0e80072684261800f0006231c7bd87c1155a3e7479d87ee95732ae46794f3b84b21f041048fad155a3cea7cec25904123eb415b8f9c9ef70adc10482ff1ef628342b08cf3131222ec7c3c25915f53dee41a857f1ef53df655c822a9ef70adc10482591ef6262445d822b008a277a7bdc7c1041209647d68303056e33cc3e685650ac2154451f86ab0d7e3ba4438870111561fac4cb89951176230c5ebcb551f1a3e1a463c4c3118e15fc5eb4f6f896a39da5ebc7c104b2361c55687ef132a2e6c7d54981896213aa463c57f0986003c0018f7b106a0adc3e0820904b23eb44f5898117ae231c4cb89951176244c5cd8cf30aca3e4c27d84b11e4221f2463c7c10fde1fac66087010df63e0c7be83030f82082412c8fad1ede22ec7628e65118e15447cbccf319c216ca709c55119e52f5e41a82b70f82082413b87a917ae265c4ca88bb173608ac5aa893b1c2600fc07986a7189d2f5e71b89e113ca17cc2a88cf31312263445d893516aa334c0798bd713b93e1e14580f502d93e0e3cc89e69ef7149426182b70f82082412c8fad1ef6265c4ca88bb1736230c5aa8ec519e63eac3e680f50aca0c0c7c68869051622947d188fd09623e4a7bdc525001e000c41a8f7b09853df627687b09ef71f043f587ef09f627ac6608701118e22ec7b748c784b22d5407a8ec5056e082418187c11f5a3f1c7328ecf1e8e159476088c69edf0c0c3e0820904b23eb415b898919e61f3442385650d7e21a2745c2551fa1130e2bf84c30006003c4dc882b134a0bfc3e08e8a8ce312bc47e44c3801e000c33884c313dd3d2e25484ea898720ac41384c29e871bdc7a38abc95670d9c1df44c38f82082412c8ab31e86265c4cd899d117624d442d8bab1daa28342bf804504b222ec69a8507045a3f941bf80fb142603cc261887d0bb618927a1c7c11b0e2f9a559ca3f14320bfc7e846718ce22acc4f74f198f322f0a767c25917563b1456e4ecb85563b2a73ec2ff0fdd2ace001800f104e20ac5598013133a216c76a8a191d9e14644ce885b1daa286432a8661142a284c1d185f107f218841fa844719ef119c2514ab384b2209c4158d870f821fbc3f68bc90af6283c5278ed51ef61c0c46c886f117622445d5806a8ce327bc3388003001e20ac4ed87c11e7e3dec3f780650aea2e3a338c003001e27bc17f882b104e286425a866d0cc2282c50985ef8a323e521ffc46d0845058673e8542801f05841ff89b704b2003a1c1c6c70c41003e52f89b7056e1f0410485ef001e29041c1856119e6260c4608b71050e0a143f686710fdd17be52f89b70f82082478c8a511ce62ab467983031312260c4c688bb11ba2dc449a8fb916a90ffe0b087c10bde26b412d83ff0a4a2acc51b8f871ede0c0c7a24ab38982096c3e08525096a2aca2f7c25d0bdd19c60e18f828bdf17bc7cb89968bdf05842f7867113561544679898917a233da338c7c10a4a19c45f345ef82c20da43e085ef001e2ab47d343698ac23d645ce8cf2801f1f041b48f7d001d17be0b087c10bde15ec78c8f431f493c6626087c1001e3d2c26087c1001e3eba2f7c4c10f821fbc0078f430aa23edc67941618006) (ReplayFast.packedGroup 6 0x32439f4e178b0a2922641c1fb06ad2f5e255853496d7199451c4aad83f61d8a3a2c7c10a0212bc2758fdb08be3f1a39fc3570eb6176233ec82d0fb913a61b189a089871434022840399062c64115418f81aa063c0b643d780b608ba1dac0d701fd0ece079862286c70d8c7dc83b3076a27ac201825907ad118e0468f2287af0f5c15b87c10412118c26183d70cfa22dc274467d99e6155c7a244e997ae0f5a231c7c1004e161c7c543d7856e1f0410485a508c6130c1eb44638f82161c5e48c2716d5100e4f583b508c6145c28d8ecf0805118e1da89eb1d9e09641da89eb056e08244ef8463131222ec115803f07b611fe2c289e088c70c0c15b87c10412169467987cd1fe21af435583fd1ba2023445b88c1051616247e388a702da037c274887a87fb3c8c2c38ee887af1f042c28b6a876b0adc3e0820907fa13b428b851b07ae118c3f78997132a22ec4898b9b118633cc3e68ff1050e1af412c808d10da2d5407a8f8d109a155c29583b51441118e12c8209056e118c4c488bb1f0e277a231c40319e6155c23f44038cda28821ebc2b7041228fc5168f87008a12a445b88bd1832216427583d7099d0ff615b87c1041227ac80583fd0fde265c4ca8b9b118633cc3e682870d4e1af435d82591176082415b8b5501e602343e08f8d1f2614ac43e85db0bce3e0c31187ab106e284a1fec9eb04b20c0c15b87c10412100c4c489831176230446e8b7116aa08ac76287eb198203d43808abd114e05b4145808915ba3d1c424855b1cd20ff2201c7c1056e1f3435586bd19e63fc418182090cfa3ba443687010fd6265c4ca89991176230c5aa8aad01ea2134259840310fa0d9c3a2846288ff0adc67987c10f9a3fc4355867d0d7a0c0c803847f0e022ab479587ea8cfb1f046e888b716e21cfc3f543b386c63ee41d9867d1e86161412c866b1c2e3e244c18f451ffd3e263358f891c2f0adc1049009131222ec7e58e16a0133ffc2c490089fff3f2c5204f4384b23d0c33e82b70f8208247ff8587201a130e4c48983117623045b88b551d8a0a1462c87ed01ea130a806c587056e1f041048cf31fe214a42ad855d050e2b744648abd133a31627ffc67d0cd60adc1048a511ffe26244c188bb1e8a08ac520803f07b53ffe33e8f89856e1f0410485a516d63d1445b8f869e8b1f045b88c5917923e227a1c2590cfa19ac3e08f43117e263c6798ff11e8a29442c390049e8b15d47a28589200d3d165208f9b1f0a2e3a7a1c66b056e1614104822b007e29441ed8e179f0e290233ec2b70f8208242d28a8304b6199470b84ed1e162e2c4b98971173622e44618b7119e61f346e8843d10e2254c3628f2f050a19f43f64f2f92e62e6c67987c1056e1f3421e88b904b6374446183031dd2161c7a288f29c2f2a0c3328a691c2e22fc4be8f0b0cde3ffc5164e17856e082470b8f87147d385e12d8209056e08ac01f83db20310ece1b18fb9076613b479782590cd6385c7a18fcb8a2a4032797c2b70f822a0c12d86651e162e2c4b98971173622e45b88cf30f9a1fbc3f58dd1087a3ba4438870912a61b12622c30304b61f045c58f0b1f963d142ab8f2e87673ee41b18c4504b20eca804c7c119e63fc4803c56b0ad23ba2802c55b0aba3ba21d9ce1707663d0a7e7c98311ba14ca7b5c4a910b93d0e3358bd714813c3e464898e9c2f0adc3e0820904ee22dc45f88c116e2263c3f787eb198233cc3e68ff10cd61bcc3808a7d0d4e1af470b85f31dd202347e743b3856e1f0410485a504ee08ac01f83db07661fbc4cb89951736230c3358cf30f9a0a141438e1714a237442ad86a70d56057429584df09ca29f47c9887d0f0612dc1d285e70d461a7c53a872908410ece10482b7045600fc76284c104ee3c3c4ca8999173619ac6798e1714a2156c27283a3076628ba787c7c10fd61c041818b5501ea3b141048dd31e1e12bc7a1898311ba21e4774884d0ab60ff27a1c2091ba61c041818ec519e6156c56f4f0f8cd62942622ca83056e08246228a3f09e63c2c4b988b91f0d31163328a69188a1f0445b8b710fd61bcc3378659145a40145394c4584b60adc3328a6904122d5411580f3007e19bc6228a2c86c70d8c4d04afb84aa2bea46ac82909be1dfc3d548c7895226a21b1c3630f8208247dc8f0f200e23545428a1d05fe0aac12988c691ab15d413b88291ed6405c28d88d50fb21f746b781b105de027c05185470baa119425048d58f8208242c48585141e0bfc15582532012236446b88d51176230c5b88d4d04563b141438c590fda03d40448f429ed7082450c82ab202e145c51f8f870b0a3daa80bc8290aea09dc80b50198b0a293a80bc5d30fb21f74051901183620bba787d0111e1d404e1ba846d07913c3e8098f0ea02b174c2ec84690941404e4ed900b84a6402a787c7c114320bfc15582530fde265c4ce88bb10b63c3c6a6501186c63ee4803c9eb200e27ba807c66d13b9401e7888f658cc22792788c8371257315c49543638f820d8c4dc89b7136a3c444d28e8105fe3d943f686f30dee1bec4d989b10cba3e644d74f65855608244cb899d11762f4442d822b0f420184197400f801e26a2788c36313723ee441889b5136e26e462f8f038cba26ba771c03f099d231e463900886c70d8c8034c598f820c0c38187ec97471b8c5d143639e063c443e0820904ee)))) (q (q (q (ReplayFast.packedGroup 6 0x2ee602280bf21e243740318bb910c20042887c05109c5443622483a8a2171efc2c287eaa213110421051078352080a882c09f0101440e0898b4ca20306840c050ff81420d5a68bc1e91a2d43f62fc879b0c8d43ee124824d04d6045a87cc57f0b6543de40b87d88fab0b043ea4ad7871a0e1c56b50f581961752879c8311d4143c607b820b045943be28d8d1895732ae45aa50ed8bf21cac82e50eb8e4e202a874c8151015439e5be82c7171943962c28cc0a1c71d342ea50e19052437e28d87aaa1bb0af407e823091a312bc2bb84ea860f234418350dba04213aa86cc2c9008208c286bc0c706b143560f08760a1a712543ae50d18a361eca867c5610afa1de464250cd8f7e16143f750cb902a2032864c5611989431e38c869ca18b146c1fa50c38a86430623b869ca17f1cb42cb8810a17b011485250bb931242e65e890b789e62ec285acb9b11ad42ce3dd87cca1631edc3e741b9838a06e419650af8b76114c24450ad87022b62855c2db049942a63db8ec8a14f155c3dc87cea14b12ac2ab84cca14720cc68c4ec3857a3b0a850c313053d065615e8229032a0cb284fc5db0c7d42762b08cf2a137158482c5099857a08aa84bc89b01fd42560ee831ca12705f418982a6a1230b041964f9181f23e42847cbb1179a0cba1dbc589076e13aa846c6f71a4d130e16084c28afb0b0402285610a0e08ac45e88bb10b22624266877118ed120e2be8482a117011427a8f66a11320d43d94f7d9efa1f32843c6f716854216094863ea1071c244234fef858e3fba309c8970ef6216445f84cf0c2608b2840c4b509c541fe2bd87bf0fde14d417d8065054141f62b487caa0f72e747ac5079895641e2466c77f10110b2e42888cd059541e602288f2a0ef21ec4b8507585aa0a7a839c2cf053d41c60e88200a0df0974261506d902e202221ac433086a3312835c099012a32da834c1f103bd419e2c7880ca0cb15dc669506390621f72830c2b71309417e07e82bd045141760be869e9a0b1f0468244c9899208b282dc22d0c2a134282cc7b518ed415e05980b1054541562c98b1aa0a707f40ad50518c7a413e3218721025141362f085e31089412e0ab815b039a080a824c56915b1411e2548c7f19de3352822c6c90d39410e3f58be119a541061fa8cf707f140fe27780bf10aa321a81ec0bf058216ec67087d4a0770c3440f880ca07315d44065037808e3de61c68f78a06b21ec4c1503385fe3a2a818c72907f940be2378548a05b02bc18b502b8afe39e263fc79518fd40a636182c30fa9409e36986d100494096010801f0ddd408e1bb8467079d40861dd83bd157d407e17582ed0049407622487d8a037355480bc7dd201b1f6416e82df08920092801c4a909ea400a805c0770a914026363875c921712a427a80451216133a803c49d07ed3ffe1b683ce9fb712742ec4f8b895e21f2797c78105420a9c0d182f89e5b0a840d182a6837f06fc06c816a9e172f1c15281d51bb53b3e3bb822892db12d41ed8f8512da152246ac7d90fba06c446a8025088e173c2ec83451c8f02b406548d5814a2352216c42d071d31be08886d30da2091c1258c45814a00925d5c5e3041621f25c5c5f91e592df616386c30f992dae2f1820b11f923ce15b855704562df426648938bf61cfe2fe800a87fb1e1472343d59f161f242748fb904ee1cfc178883911260ff45c58a6b056e1f04104825911e625dc45f8b6b07a92e2e27685a51e162e2c7978c4511e50ff613b87c905e220e44f687c1056e13b4785897317361f34353820912e22dc45c5825b0b4a130c1fe849d0eba1bcc79787ea9127224c13b8f8b0f921cfc76782f0912713a47dc82771f161f2439f82f110720adc17f83030412169412c801318de130c0228f87116e22f445f8c19110e263c6798bab0ad628bc2858c55016e03042e988930aea211c1db8f4a98df31bc4f64fcb8b0e1c32637cfb904ee3e2c3e4873f05e21694637850107f931be0098259175626245e88fda97570adc27487c11f721f343538fca96d7263c24e87cd0d4e31ba39fc73f1f160adc1048259098627b23a2c59100611cfe7c58fb90e7e1d14479cb6b0a2a0f523a2c4ed056e1f0410485a504b23ffc5208f0b17163cbc4b98971173622e44618c1916e233cc3e68bab16aa1fac47980f50e893ffe27685a50a2a0ff44f64b678e2a18fa1fec259056e1f047858b8b12e625c45cd88b916e233cc3e68bab16aa1a9c21e80f31afe19bc3e08a291dd20ff4386473f85fe13a47dc873f14360bfc3328a13141a004c5b3866f14151cfe39f8ecf9f7213a47c58fff07ab0f547678a2e87ab19941ea4b6b96d629027ffc49d10720adc3e085cf0aea3ffc45b88bf16e2263c3f587cd0de61a9c3ae4fff84b2381a39fcfb909d2004c7c5873f117e263c3e082b70f9a1a9c7e5897d04b23ffc27f88bf12fa3c2c4f64fff945e3f6e28087a09f9720e424e83f70bb21d9c3ae8475018e313e0fa80308e7f3ee4274801304b23e2c15b82fb04122d5411580f3007e3f2c7ed873f189d3f6e520866f14413f2e41c82fb093a0fdc39f8d7f0ece1d7431181f508ea17cc39d4f8b89d23e2c4f74f8d8cce27927c5cc5b1b0d31be7c388b7095221ec637875c9f130e943104f47905a3b827a2c5870fd53d0e2c4870c9d9f199c5354e698936176239fc8390dd2) (ReplayFast.packedGroup 6 0x12a43c887b5132e26544cd8d3512262e6c49a8cc5196e13ac6a187cf21f20e3404a83bd0d86240a670c7650ebe11ec3538ce10b65498e0a780129f7b11947de5261879218f278ac507017e3c5292fc19f03fd49762e280c91bc21d8a92dcd05184e467292cc12302ad495e23985a0a4ab23f44ca87f4a4a71edc6728c7ca4a313bc8e2506981c641a408d524f835a0a7a926c9bf24974674924cc271cf9491e5b888dd0fde1fac29981c708b631d2922c49d0a36173a661c4ef1985490e25489c4a48312a491fd0350f9548f64fe80fb1345381e70389a0a477280c35d89fca47327444e692378ca6270a91ac64f0c9226d26e1cdc3146e155c523523387c20f9422552318a8648be232843f094548b6179854290ab141c05f8855190948ae05282f8a453225c42c8c84a44f1cb440452258e5e202a911c1dd0e6948861fa83f7088a0eb290fc1db006148762be89daa437370c3e54e9d8eea3a72182c2c106090f5610e83d49feb1eec7fa436382620d8a479c4ab11e540ae190902a89d31f942744003843a000a5f8c79117e1191604e80248c831914320430585920c121eac13107a90d8e3f283629a731edc69c50618f764182479c20911e540ae3c9902a9a9313d46a444e9843a13a27e4c7bb1f91000e3f2800297e31ef45f84bbd8f262ef283cc20920f1130e13184c29cf309dc73c4d898f82362290cc78d0fd5458e2ef91629cfb1f0473e457d84aa15f2241c4f709050ede3c983b69d87094c7614ff38f763fca7c4c6db1f113fc63dd8ff084cb14041324fdd8f8e3f7274ac3651d293c6e3e18f1a9c9311dc72451eb8f7647aa8afc70522bd485e390912ea2ef13cc65b50cd8f2643327e5c7bf1f95393e2fe8e4ea2b718048ad50fd8e4e43f2216c36108593dee3cb89f08327064c7bd4eed8bea3bb25b2c1d316c9186630c9176a203039488052159d16296269dcd3b13b9484e6238030a4231cc45a38bdf0c85483e12d8bb0a41b0e8c271520b8ac235b2904c005021635aa903c4a9234548160948642a40700fc2685201842e1e228ffc57b0aa216ca8fec957053d47ee271823d0f1147e61bc8420a3ef001402851f58f1a16045dd51f397a22ec283dc5611a861e3483d4feb93123fac4c651f19a021e228f7c37f01e618928f6c7bb056e3df27efc4e31fbe137a55ac3c9156947ae15b87cca3d31e6c3c451e781da04a28f2c0e5022d478e16d87e0a3c305fc34f41bb865e0cd40dd81eaa3bf1c5c41191dd861a202a8edc377079d475600291d4a3b31e5c60251d790322fca8eac0e31ad5474e46f8532a3a30f0c31e51cf8f361c7431f51cd89ca137c25b83a8a39700d43c451c9800e01428e3c5611a8533866708d42a38b1e4c2bf84a90ac213ac6dd8d42a38702fc5ed51c1832e067419a50cf84aa433a8dfc55118f946f60718116a3771b243ec51b981260cba8dbc4af0b0a31fa8dac55d0ab62b728d9c005010146c616291af8ad61f3a8d6c5690712132a873c1e321cd46ae1fd86a70d3946a625d87889da711847694bbd98322dc45de4b0b897a2c2a8d3c10b0499469603483610a6d468e4cb89951a6a2e6c26591a18f9630be1bf8c2ea33f2fa4852519d8f76466e15887cca333014c1265197883e150a8cac1e90669464e0cb832ca323205c3ee518f879e0fca8c6c07f0549462e15b822a9bbb22e45cd82c904622e346ee51898a6619ec3f551879c820fca8c2c52309b5460e160822a9207240c24449019202122269cc6ab1a7146061548230a2ff158467d517d80fe15228bdc12f02a945e61b983a8a2ef0dcc886517584ba353274dc4af1d3643327eac20b1fa945ce60c8b71076e1c043b887eaa2e312dc7c7516f86fe1882322c77d0c8945b63878adea2d70fdc7ff83f8a2d30ac44ec516783fa1d7a8b2c2db04220a7a875c79b21d5458e3548682a2c3267442d832ca2bf1e44693515d800e014a7b8cf710509456e0bf86a2a2a7092c12380a522a54566108824722af0b5c16c8024a2ab084c2fb824b048e188c31280a50892454e0d88024a2a317cc31186250d8e31bc5398213042a19a400583971451117e3c7857f0fd613ac22f83bea29f1df434f514d8f961f3c35e82bb10d1452e1358012a29314748a3c01307e5451613489bd190f13d4643514383ba0c7c0168736a28317dc313513f8be617e489ec9e5227719244f344b389662132437c8df0f7e14cc5eb87ef08b602240e3886f10f22af4448884d03ca01a410688fca27314e4299808d1d0944de3ee87d905be2f6289acacd05da1f72899c4e30c3e0932898c49d0a2a173a897c1250c7d44b67c187ac919f20d4467835501860092467c83503f60d4a182c2b7058e0c14467886888fb3c342d985b508fa024456f512b86222032894c8190e660c3c4054bcd903e38223d0c6510cd6279c5bd89a08b5716ac3e785a90b4e0cbc5e687a08b5726244c78bd110b61e842d5832ea24f1fb45e481bd15790ff610a85f90f02084c005821107fa0dd431e5125893a20e42ec51238876448600e89550d89447e3068ecea23b01340278082a05f12d48178b8e97f313bc023911917f232da47cc40b11f2224288dc4850abe43e288cc0bd0ac616d2811c3f920460fd288bc03700a944560528050a227270c32989d0a223092c01b8d6aa1cf079c56f498181fa439a1afc35f1301)) (q (ReplayFast.packedGroup 6 0x4fde518865714ed4fd605980af171d4fce0f48a12a7e31aac8f553df9c364f7c53653ef842e07649f6c17901e14fae18a8030a7bf29fc3548a84a74f4e9c9ef53e99c561f0450353e78fde1fb49d986fb27694f96502906f13ed4f8e0ee81d50d3d4f867dc89d8a7bf4ef454653dd90721d8a9edcd1713414f6605980af0a8d4f5e04e8080830b007c0c24c038412300a9eac79b0c8e03b43c453d394b227fc50a8ebf13994f465018a1913a23a2c52e53cf8952277a9e6c4a9147d4f2e51e85e514754f2651f884b13a14f1e5c187e0a78b12a44fb53c38f1e1e5453a5397a72e28e29e0c5970a8d4efe4cb87eea77b1ed43de8a7ea777299c3828a649dd709ac77553af94624ebc54253b984d6091a9dbca8d0afe29829dac57f14b14ece543857f14b94ec62fe8b3e9de73bcc68b53af8ca629da9d6ca631466291453c8561208d4eae53983b914594ea65198a870ca629e26abcd5714ce17945324faf9f5e298a9d3c7b50f6e2a029d1d3a315054e96531920b14894e8e53e8a412726297a6c1c7951b054e862bf8a5ea73f2a44535539d8fc21f6416a8840a73715844f153998afe295a9cbc56114ad4e5633089a8a727158469c53918f2a279a9c7c9dd13d64e3632989e6a71719a44e15389958a1f2c50693878ac228429c2c78f13d92f963cd8be4a7070b7c012538187d24dfe22283a6a6fb08447c2537b804a105c725537984221a7c3658de124ff455c93f537783b20c729baca770aae292a7acc78f1eb1465e25d9196a6e70444133824e9cd320e473450ab842242aa9b8c4b5205e4dbe6a98548a6db4c4c12644038f1e138c26d803f09da100a9b5c4b50fba1f643678ba3013e029481785491aa6138a1c9c39307e610fc1be5369820649629b3c4af0aee13e427553658a2a3e529b1c7a113794d869898788a6bf0854005535d8f0a092a9adc5f10c794d662f89357820a2d2a9aac10d049d4d4e2f8863ea6a3019c56c534f84c23c029a6c1d902514d2e17983f2a69320543c653478be2484a787c2b723d63c3c143534590d24d0e4458068a683153464250e98e4a43a299fc5bf09b54cf62c9906ca67703bc6ed52d38e624b4a479c04513e623cc50e533985820cba99bc1cf0ec52cd623b80b316694cd63b2875d035607fa999c47b0ec94cc644d886ca65f1c74411880ea65b028c065532b855e3992994c66b13613d8e7b18286a64f0ac470588d717362dba992c01307ed4c8e0ac8157034e080a990c72d10214c7e01283a509b508060d38200a63b119c1e4531b8216092a947c591251d4c6638d931783e61d825f1cbe30b6d4c5607680e702a94c4e10a821300154c462548793120d420e3859082864b0c44405432389f215fc3da856126221f3c19190b712e225ec5b88935064a2f9a191c57f06460ca467e8be6a62315843da857f1312260c4c68bd116e224d485b8be7064e16d2572cae50a893f5e25a8b8f15cb150c03b8ae4832f0b043da88d91312265c848832f1c0a31dc0cb912701263f5a987c263017e423a986c7830d4a4c2e4b18b64a61312f40054bdd865a2f741144ddf85ba377a983c26313b5391e2ec8e470b9d4c163e287c313f14c0e28c8d46851b0a34144820d05760ae456c51b5820a1892802c6d11d9a18fc94980eb0d493bae08182468f1b1f7460487d88e0318fc77586428b0f1e343e3897312e22e6c5b88c59236a40143808587243140167f887c7200a211c8a651b592e22dc462c897317363fc43e38bc9108e2af48da914ca60305ec01852ff8f0e041c175824ca5fb1ccc4054e53a5fa0bac1768e52a5fb4be45d187e0a5f70a940578082a5f31e1c027824ca5ef0b4c1688024a5eb1e0c31383a525e72bc43f052f18fba1f64977c2df17454bb62008ade9ca71e0c0128ba31ca54bae3c18b450d3e2bcc0d884430de14ba640a9136a5cf09d412352e5905a44da971c5df19461ac459b5193833a464a970c80b101a075c96fc47700614b7614d9298a5b71c6438d803096df14946fe8b6e9d773aec4d7865914c93aee3258ebaa5b329b433289b8a5af06741655077895241dc85b52d58e3e4b4e1e28640a5a312bc2bb8c7ea59f06b408c52cd8bf6002a965c1af04994b262cc80309d87212456e820b1d854b1e3c192c58892138a961c111175a18942249152a5831dfc7ca52bf8a022f0295ec1b1035e093a85acfc5216a467295dc5b31f3a240a95cc56118f94ade25d80250826150a95ac2df05ba0a4401284170a8d438e3a590e2a567044412552b193ce27b4957c65113d5378e0598de2a55b1e043c286431c4a4aae0ed8128a553137c271851507514a9e27b8c7ea54b1ed44f852a395ee4a869508a8d0f722952950c7b50f7e294a94fc6a30d3a075c0c0529d9a0238b2401c77d10061a7294dc7171c961a844058601253307540c05135a26a1f6294bc82b1d414a5613687b0a11309b48444f558f0a1e0c7aa529388da0dd421052918012106c0c1528f882e00940388544a51b1e6431f528b820a3942944c21700154a1e3998810a50b174c3ab85d0a5071aac4e752818aae350a93fc077054949f632589cca4f71c144e7527983fa363a93bc0b324eb02bc2a252739072459a938c2b1214d49be2f28682a4db079c196526b8a3e0fc2934c7231011499e188830f0061499605985d4871b15842bf892309de) (ReplayFast.packedGroup 6 0x7d41ab5599ab1e00c2a4fd105293d565e510850f146d4bf63cd92fcaa4b54943f540fb938a03ec4d453fda7fa28aaacac2930f11564e8ab829e8a13142451253fd947a29c49fe9591895231fa861c4bb02c2430ca6c8030ab1f1e5c40d8d629a4b1e1429f8d249b37085c6cd558d8a920a5614a86a2aadf085cab7558b8242077aac4c9b10e0a26caac3d47f0fd552163928823290956162a185450882560e03b8024ab0301f4153557f84321e22abec47308ee191aabdc2170bfa4fb4093803082e705cc078557993d655de33089a099cb51fc6724b378f6e1aac59b8dc4aaeb3e9443c5541aa8228faab9c7b7142a29ccab8c2c11b8955a63c387832ad1465653d8a17232a26caab7c17f054d55b61d29440aad708442fe810302464fb2ab4c03102424fb2ab3c5611479559629e82a6aac729f433289b2aac301f42c88546a7db4fb4018555f89fa28a2aaec211059e4662aadc71726f555668ad800aaaaf1a74a6c8738aaab3ee4a90955393fa19844d15551896a528c26f554f8c9227f2aa6c4e91395552e32789baaa9312d4a5193711aa600b49eb4ce9a9b2430c6745547a9ba28eaaa2c9ef2a874e6c4ef5541950a158452e54dda9ba29daa9fc7870a92058469150678f2e20748335249a4922ea2a9ece2b0f9d54ee5d48c271a0954e671587cf28a628244df905913e554de3e79453137e31dc4f95535a8a653d44df55338f9e1f2c6b486ab14062ea450c55319b122762a97c7c11cfa3d843f5552d9a0a2702a95ca0114fe296c50b8ff7136554a64fa82ff1415549e2a39527010154963f79525290d549e25e8542aa4b1c14a8a5523a3d62732649cc9313c5548650184e913a14a0e94189d0aa3f27c46c389d8aa3b1c144f4551b8efe0582a8cca0713f615844fb55178a421742a8ac9ff05fe28529d0d3a11515544e5048a8d143e50948ce55118d564672a87c4a914895436a6b87eaaa1717141ab54a5a94a34145038d4513f5542627489bcaa0f16442a380a90ba9430e20e90c2a183107486055058afe27ea7b0cf611431540e6a289e2aa03027c69154ff883a16342a154fd80ea00f2a7dca0d143a432450854f98a0213d452054f785160a1c0e0816ca9571eeca5554f5858227caa79c9ed29e32774a77c65713cd53862c7882129c253b638b880ea9d7277463f89e6a9d317444129402a9cf28ec51b92a71441538ea7189f6a9cb1e1c7288af6a1ff029487f54e3856e2712a70cd532966165c40753e5a7ca26fa9f9d3f3135d537e0188e4f0015531e2c894c6a9bb158452c54db84ce092aa5ad4b51471536634e81d70d45535e4f386fb13d553568f589d2a9a752a400554d19486212c4ea54cf820203c2a66ca0319e62742a65c72f02e21a7aa64c6bb23d536863cd8da0a98f151c2e880a90101531640894b30a85530e0868246a983279ca5fc9e5297b19244f554bb8c922862a5cc1f106a552de8f589c8a96b28fc3248a3aa96711c46a954b18afe278aa57c0c7224952b615b89bca9570adc14554a98c024c0434f54a7842a00f2a50c07100f6528401254a5943e28449f48c92a947150ca498548a9433d44005549fa7ae0932a4ec0cf014d526e53b8c7f146152666ae89bca92f296ca438be6a92b14344ef549381624f5a65fcb71197d524655189bca91f29ac5178667136d52364fe82ff1425522e7e98542a913281c17f8a1ca90f280417f8a16a90b07d43b15483805a354aa40d44b0f9e31f46b4547fa8fe1bec37b8a70a8ff29cc3828a7a9daf260c5b88ed6a8fb09a4124547b8b1a11e25fdcbfb00154b7e0ea81cf03650a6e1b9836f09761a8c9f18ab70536152c05992dea88702cca2154798e2e1a7aa20c211288151de9f181770d3e1a8c20e8738a8eb27a435589eaa8e733ec50c547199f627a2a37c7891c5a4d7a62fc82b18bd51b64dd8f8713ad51ae5bc8cc4a8d312a4521546799e651964e88cfb139d511e0169446a8c733ec500546185c24dcaa2fc1dd10115176691854aa8b70cec19e85d6a8b327dc52284e91389515e40c8c5ea8ab0ac45065453856e0ac44e05451807a002aa27ce811c3a286aa26c7bb13b1512e4fe8ba9142551261708248a66f077499b5447805e0c7aa22c5db0c8e355aa21c02d015e354c2a55441a2ae0932a1fc0af001612f42a2543d9616506c2a1543b806211bc8bec4bd22f94fc65028a7d15122a0c9f889d2a87328cc32b8a7899b7085466d54378f9e158451e8dc5147d3c3e1048f0ea86b13f42798a20a85350a45224f739ee6275aa19c44106de0e9aa18c9ff0df6280aa17ca07151a2a244dc89d50f1e0d8aa16ca05151613a44e9542b940e2a3427489d4a85313c45195427809200f2a12ca810d562a1aa11ca0b142a194c50c542184120aac143541f9f722822261ca451412287c4eb8a8b0412130aa0ec02f062d506e1b7800aa47b48f44df527ba4f62732a0cca0323da27427fccff91cf9505e6a98542a82b0db41e4541394fe1c1453b541193fa281432e8a02a81f1ef44f44aa3954627b2a06c59728172bdc2a1540994de28cc32f8a86a80f501c3e087bd1401501e50487c5150150163c7879315154f5e01993d6a807026c06554019c8a281c3e28a7ea7472a3c5208a8909524e8a70dce1b0f994ffe015802f0b414ff6515850914794fee010802305e94fe650982c11395))) (q (q (ReplayFast.packedGroup 6 0x5c6e0109526ae33290c64389d4ae2f2054b4857158e4a0c3c40757139616002a7cfc5f3218d200e38b86c71f3e200c3ae571194765374b2e570f880626f2054c5450baa02a4018570dac2e2e3ab85c40f00495c2638b86c72e0958163dd9604ae0f2e3c84080af27ad5c162f993e30d3e44043134fd7883a3f5ab81c6c919695c066f090c69f9b0ac43dd8b9b1186467414286a71f995a563e29694adff0c4401856fd85f6203ab7dc25b12ed5be69348030ab23564451356f787762132b7ac0070845559eab38a7eade702fc0dd559194ca564451c56f193fe27d49e28c7eaddf00b40178723062e203ab76cca711f95baea0094812a324e5cab386b1233a283495c8a10add3287450389d52dcf0aac12b820908055b9606485d4adc70c4cb70ce6b001542cea2990b2adbf12d4b6ec54527ae138a26ec52309b92f3e0358bcf03d55b6e3c0803ca89b5134a9b529b80ea012ca4e48039006165c24f4f9f8042008c94d48038e2e2024407877d1006431c7cf50c38bfe107c8614d2b8f0601fc695918cabdf1e04124555b861e57ba94dd55b25360092b6cc3110b32203a4b2c4bb12c95b5e2cc943ea5371df420b929aadab28445d489faa5bb1ffc96e854aada712d43ee87d905b6407c22484432da3528c84048db91b6457a579caf30fb95b3e25496c0ad9b137cb65967e90cf219c47456cb9f0a4dc2b64c8410fb15b1e12e89bead8b05dc8c656c383a603ac09756c18f823acc3f156bf80fe002a759c7c11d655af61808e64ad77107c00556b9942a095c4e648c58f820bfc1558209118937a603b8de924fd5ade2078413079d3f5e4b18fd6ad6b144c52c56b38c9229722b7c01d124e15bab58c17f01e15abe05080a304915ab624b85cead57192451f56a981ee59c2b53cb9b2a795a963659656ad47045c07480e52ca505ce10b8172ad43035479b569f87760daab4ed6650062002c0be918cad37085c1525699ac860a82b4bc1d505415a56104887aa4bb07d438d925cad2706bc8a956918fba46ec3ec8bd91aa2027c9b89080ad1f4bdc1848356ad1b0014029415184ce04340a8568b9452367451550f5893643d26cec7bd1b395a260329420ad0f0aac12b832cad0b27ec10489c8ad0715fc5125681937e39f44e0567f896a136ab3ec50b145d59ee4cb89132cf313c4ac85635acce58d2b3bc1fd04ce20e41708352aceb15943608d42ace73d3c4c4567180d653dab37c4ff145d5936366964cacdb01dc028566b85ae04341088246acd3273c15b8a00accf1b0c15c8db2accb180486380310e3652a2b31c8391721598625a9184acbf0114268565d93fe2ea450a565b9072031c5c8565980ee580c05185d4acaf105c8ad5655843200f2b29d27f082e1a8ab28c5ff083e431c82e95c6ac9f01dc2a5527f842249fc012564d85ae07e40bb810d0365592e80f87dc9a37097c68d5649a23216cc56e8451157939ae30082171cd545b64c489971bb21c348b687eaac8f456c6cd841725ed59163da8989032e589e1809626ac870c24b20c30b006158fe10891572c6158f636584172c771264b1cc39f08954e0eb188ddf270558de80f87e0ac6b3fcc774563388a22b42b18c2a1053e01dcb16562f8d860b0c6d949658bfe2592b16c177004946e64be885b12e62e6c16291b90f9d58ae20b844aa35f0b248d75629896a145426d51e583424792b13d1b115bd58962b5906b0f9d577e4a595df1675588e0549402992f273450a8c9714c95886209800aac3f27fc3828a00ac3b0134840561b895a06b436785f30216407c20b929eaa5b54b44df561993d627a465789e2a69f27ac4d0934f13b5585e25a8fd0ac2b00b42c88d58ac27253c4cc56118ad615a4434560fa8ea27ba588c8b9173647ac5aa86a7162158364fa865713fd582e25e803c9a1312f46845609896a3482b03caf71a12002a690c04f09c523164628997050a1fb40ae8d20ac0b0adc1048284ac072b942a387872c031a5c15255ffaa1a57f63da89eeabf71bec4f355f985a223b60d2829e881323b420455f797361f2c4f755f5abe228c2af9c42322f957c65108561144950eea1d8b0aabdf1c940fa81deaba7574ca0655ed98ee276a934c59724d157ae14c84190a951d8e3918762abd3085c15381df1645463610c918cabcf30a43f655e580fe5744122803cabc7577c34155e1897615142a1807708260092aefc3fb0a85443e25a910e95872b0c005434b8b9e0d2c2e855cb92ae572c08a55dd8f0e0a9aaedcaef053d417638d905ca49f493c08a50c7883a431aacdc3092b35576616387ceabaf1ae456c486b8e1621aaaead15f13d1574e20c800aab2f10640184509ab2e141428455d1978e0a940ea8182955b2ab401255cf977a2b7aae6c1ad05f1572e0d682a2ab9309a44b755c7897600c403e854aab8b286c16089d2ab87361c4f84c8399060092ae0ca37090e2882adfc053288151ee24a947aab27510410881a12b2556f61588a08ab77242c4e455b9a5ee0a8aaaad555283d56de41587d8ab6b19844dc55b3a80250dc52d94012a663714aa055a5ab4a2a12ad8c7931f7156be23b8736ab5b16343a255ab84221e22ad4ca311372199c53655a78ac2277aad2ca310cbe29b2ab3d56714b5567e10882cf04d2567aad1cd832b0d568635589e8ab3f0a7c0e58352ab3b28ac33389b2ab37) (ReplayFast.packedGroup 6 0x1eeca29972d0f06129c25e84bb2b66232417d8811217e1cbc018800b2fae52640798105137a278c2b0857d16fe09644d248c98f764e44a29972d094e56cc88b8783119252641788285050e057403297dd1022526446487bb28a60a1c03285470d1e18841bf89e30ac243245f49536afbb1e0c3fe869f204e5f66053975f8156033aad9d4992b66262445d887d0bca26f457d8a16ae5b514c3dd975f05f620442a297d92e5a42fcbedc72f00615cb6ad98989131634d44a789bd2e5a321abecd73700e201ec2f99197204e002c3c480e70c455d7e464949928a61eec7b148c98f7623244c795432a6d51bebea879702be1eb475888092f1607742f98317015e5f64135812d28de1e1c25e84bb0016042cbaf8622a8df17cc8cb946eafb317cc1378545097a12ec00581052faf5cbc31157d590363ac43cb815f0f5a2ccc3928317015602bcbea818590363ac43cb8b330e4a309443a812d24ea1e0c3c384bd0976002c0858b4d030a03c2beac2f104de15143c184bd0976445c0058105014e2d32be9c51b2fa1057e0af89e4a97b197c514415f82be279a78fc2b104123c7a0afc15f29795f3e1d8847b07e1314662889e482bf279c4f2815f2f9e5de4be8c833093a173abe7c15f0a365de2be6c64f1351185602282b704121eec254887b120a260c45b884b23d6185411757bf83fa05640ad80e3259e04641ad81af1b815ef60fe815902b6038c09781db03b21d942e58358aef70bfc78f575d85121512231cfc908c60a1aba2c797103e1eb2b94ca6d2ef629da0afc9e513ce057ca5e56cf9a6a433ab59c387157d057e0af879710362ccc75892692e5227bc0af881b1d621e5c3d6825105f630944f196eb131e216c4ec96ab9c16276a652c9f31426285ca298ca4acbb28e459d8a3c9e9f19248194f3b9e9e265a0afc15f1e764fee52b96b314b13cee79d89e69f8b2a349db96ce9e77057c79d977b14d93cee0af97771e763ae4a5e89098ac25e549cc89091a893ceeb558a389e672ea44c7885b1f893c7e12a80451d673cec0cb415f82be278a610c4a91cfa213e759899482bf3c7c0af8a7714f2551ca8a965d1c563082144d7730492092c9fd974482bf3c7c2928d831e66281c5218a6d151a4edc50e94890bba4fa427784a91cfa265c4ca899b1a6a244c43e88c3126a3a4c275820d22320eec1de884f109a2244436806b055a0a240af88789e67550c6c18f1f0e7a5d7278fd7c91e3e09441368d8313c65ef44f785612f7d3c7e4f188352f92360c5ae877f0a8a150c0328f1f1b2a27bc2b08f3313893c7e6c188351e3e07f46ca8c4d06b60d6404f80af05ee2f7c0d681529e6754641048e2b0ac20adc52297bd03fa0d6417d8f32af9320d45af82690efe1ecc2a285430a3a5dccaf782e1082e110c24c840f0eba1d9c0e8873aaee700cc04e8052962b081c3bc8b1504915d76bb989d8ace759cc5468a1f2eba275ab39d3e92f820824b3997c8af832754be089c0af875f0c4fb57cb97d2433abc8ca8d2f222872be4d3b72f8f40fc50e5673ace654daa36c77b117e51b2be2c57f207d5dce4f897c313de5dcc4ed838d20555f0e5218a45141a5f062bf9248af7f5264bde8fb9278a26fc91e8b7e9e3f526478f8a61146e27ec4e489ad056e09648454f1fa9325ef47dc93c5134626fc91e8f1eaf7b3ee44fb57bb8a3a1ecabdcc8131a7a1f643478546af6f19844cf53d1a7a228fabdac0cd06b55ece04f80a31ab2151c23285d4af631f74633901eaf5f1f7462b8b831652111ca839526af5b28cc33389baa067284c4fe89cb14de28e48198a56af5719844dd57a990521f743ec901f0886111ca83971aaf4f58acb1b57a590562fcabd0c1af257a5e8412357a3904e1e32604cc090fb95e8601a8052af3f040c6b5579d856e2762baec5612eb95e6e32789a0af3329a43268a2caf2f2a1437d8a8caf2b29a437d8a6eaf2717744f25791a9123a2abc7c64913c95e362fb859eaf171e5c7588809283a488abc4d47f0dea2a02bc3c4b50a2e136abc2c2e12f075abc1aa578184264822bbfc1a703520932bbec65314655dee3248a84aef319344ee577794de19245434db794d2299c52b93971b6e32babbac0e300155dce50993992491307e17f87910772307abb8c0bf00c55dbea4b870529495db693d89d6aed728ac3828a32a7774eec5375769947a1c14522576789e628fabb2c7172db200c2bb1c4b51af95d86b9b96d8aebf1a44078575d85621eec3e7975b93125d6669a8c86aeaf083481052418ac24902baad3c31e9d5d4e2388422aea34204b048ba3175e1f82ba7c02108455d3605f8a5aae97205cba197372e9a1dfc25e87dd101a4414ba59222ae9b205c6be574b88e2151aba4cd810fc15076016941cae8f12b42a29745835a027c0125743902e5d064668d7cae7f278c4ef973d990a26f2750c8191d415cee4e585dd13995ce623a847106fa002ab9bc02d00561cd2895c82522555cd63fe80b49beb1cb46fa5733a51e150ab98d47113d55cb6aa095472ace150c355972cae5f409c34780710a8d5cb61fd8e338bca38caa31d46728c653324b1c41d12c55caea3a87caae530774b7f57278d7627aab92c41d12fd5c8e8ce89daa477512c3e587cf24761aec1588a18ae43099c081824ea893099ca24571f8f761f2ab8eca03233a2862787c7bb1e1d)) (q (ReplayFast.packedGroup 6 0x317cbd88af701a652641288d83280e09bc4ec81052b863b64312837f2b76602ca3f8d890afe265c4ca899d1226230c42d84eb050a4f4c4f481672041602e4eb8e8b143d60260af8d7d0efe1eac3d687d90fba06c425d8c4d1b021bac5948449088e549c01683cf301235bc1359148b01309b48a458079c3a276abd6d7ad14dd31360af8c4d300b209c8dd4c4d82be316cbd18827189a1f743ec8d6f17b2028c04f85d5092a3562c00c8271dc15ee63b38df1093d31360af88271dc2209c3ec8d7d0fba2f6436f877f0976027c3d687ab075a151c6ac851d189a11b4232926307e55e2e0af88131a7a3ac40ee978b252e0c5c05797b8aff72764a4c97faaf17057c3cb881330021eb4758978b066e1f72c01c22b2d2a22dac00c15f18b65e8cb818813293235f42538ee113b2355c9c889df13b626f44f482ab2fff5a5445b8afaab3b567453357fb93b63da64ef89bd1ed2278a6e2c34902b50cee19d865b0ca626d219dca2d0caa269a0c2d1550222056c0ab81f1025d057e0af8185067609a46e28837172e1ecc3be877f0f02146cbfd82e10a8650ccbfec4430c415fee12497e3aee615126e2c9ef2fc63714a8189dea2ab042c8aa550393ce3ae44f586fb2a06265c4cd893513c6550c2bf8fecafc7061419d82692e8a27c2be4c11125865dbe3128397262537160c2833b04d25d14be44c63aa8e519a570c9911a890cee0c2815f18c627bc4ec833b1b8a4e444f8883713d654241368ba10f66146c4ee86531f050cee6e288370f2e419c89588090f5a0c3c19d8ae1244611ac2ea4dc59b8a4c962f986c711923e7c310851b093a3ffcbfa93249b8b27644f38dc513be38aca4c89bd095220dc9c882b713d213d402285e50ef621ec45f89051f0e08bc42589a101e60dfc5d0877d0c495bc638290a9132a349a6e2c8370f2e44acb8a96f898c727bc0af96f118c638ac6e285f32ede27dc4fd979d14115dbe0af96f118c637142f98e2b2ede277c4f1979d89de12a42b091a329ae3512bb7ca63148a3dfc4eb5467aeb633ca6e2ce2b29323714bf189fe9b8b4e444f39467146e29144e28a3f147a5da46a282b7184e3712a33c4a92ede51fca818995173642a4ab39466aedf298ca128a810bca4902631d6f1030a1e5c40f8eb110121eac3d68ba118c60c3c28e976f0e5a499abb7c01329321cd44de846b07e60dfcbce890b84a2242c4ef56f1a72206140af96f12ff25dbc4f357f98be61b1c31088c927c25fd641a908903fa0fa43b3576f830a5264b78976f2fc727ec9e28a09140215fc5f8576f82be0614b7893911f7220d45d081fd04da1df43bf85430a8a31346ca8d5306b6188404f86e8ade320d43cb8eb11b0f49a49334185830a27ba464d7f52f8506164ec89db02be2324bb781852fc6360cbfc96f113e2279c70e82b11b0e27ac4d086fb03d2458468256f18be609acb7892c30a361e045bb57f99b065fde4f8947f28ea496abf1d7d32fbb0054bf197dd13cd5f8e088826b22aa056c0ab81f3025d5f764ee97d58cb626820c2c79720ce207440481dd2faa061418b51ef808a13d469a88bb109647bc11857d78ca6282a617c209185e2912bbdc99711762beabb7c9db2ede360cbbd576faede2324bea815ea8071754a018546afab20743cb87ab0a36419c40481dd2f160c5c2f9972f0c42188ca1997dcaedf2324bb7815eaf8717cc36386210c463286a198ca0aedf5dbc6c197c2af8b1dfc2a24f1f85fe3c7abe1c9db2ef752644ec945313be27c4bbd89bcaedf20cc3cb90671666351c3d687250a360c5c13780af0a8a1e0c25e84bb26ae002a464c8c913dd5bc62f997e2a8df2a14792c2ab041212a427780bf008a09547458afb1ece0bf445b88bd1172306449a88d71ae20cd455e81e71e4923264f388c91df25f54a3796f113ee27eca8c8a0913ea280c2bf9046ade3278cbea97d713bd51bea3797d51b0638ac4648ef902be59ccbe189fb141215fcbb78b612de15f0e0af88c92faa360c77c89df2192278ab39c5f30d8e188431194330226042c94f50c9a19217ccbe250c98ac238ac4ed8ba9131259cc69a86c722de4322a37d7d51b062324bfb946f2f855fde77c89fb2a322824a9c857f1312244cb7857f58be61b1c31086232866043c082929eaf8728dcaa197c2afe750cc31057f18ca6280a617c04504aa242c61791ecafdf14746a357d5afaa2324bf6c9eb2fd7194c4ee57e990fa5f9e2f289e8afcb042c5a557e38222465c5a557e1a8665f7ea6c97dda2021a8a464c9d91192277c4f197d78ac2276c5d4898316e240ac4f857c58ac238acb39973d9752276ab39c98316e25dbc4f8546fa93248c42b095392ce626243ba8d352e7948264fb89fb2a3227cc50497c5137d34de7158eb91db234dcb4292309a6f38ac2b092092ce617cc36387750c420dfc69b5231a8a628444e4977b14c5482671585612a7259cc4c185e516e2525c5404ed9946e28345228ed9138923264ec97d50f2e057ca3789df24121ec491897d72296232269bcd372a6d232675c88c8a46348c43c18c6d094611acb9657d787ee0fe47ff84752e5b5074408520982be1e5cbea89df28de13b43d488c92e5a1e0c3c384bb2412581ab96d78d2e5a17cc8cb9606ae5b5e34b96854505121e1410a8d230042007c376854328361882b96d7372b6749d440848c9a722) (q (ReplayFast.packedGroup 6 0xb9e1738c57019960f65009401140e5464355983b990e2fa43e55835b06e165c2cc9835121560e61879224b06b207c2cc8597043a60d462b8e5700620b9eadb929718be207c3cb830f101607441ac835704da2e0c173811b088653942a486032209242e40f879713ee00c4187880b0de60744397890b18be315c51c80cd06b209b4be6490b947a1f141048a37147e290c15b8b370d56194ca1b81691312262c43e894f194e38cc470842d12165d12c1bc79513b2316c4ef983593c627bcc19c4a9206960c62cb8599305f00c4c16c797061e60aa2c5c7950b1560ae40d98258e4a202a2c5c58b13b1213e427952e8b17162cc1289deb0533c9452d5825b04a276ac13ca690c9e26d2c12c9eb1e4a278aa37ca6128de2872c11c6551351162e2c589d89ea717cc71fc6c727c5162e60f89df0b1615d47a98e3eafff277479dc64d13c9308650e8c21151938fe1049791300a501c4f88f3b1c7d5e46bc88a609ea7307c2c589df103616642cb87971ea65ffc4ed5821916e3064b3c57ff89525ffac0fc20915f55ffe40d82ab041246ecbff89e89ea708245308a1d00620aac7a9872519b924b60038009043524a622384a28b171f242c5888f93ee27cca8c89fb0c5b15d481f458b93be0874a2987bb041212a443d9035116e2bec50844538bd2179c2f287bb0952223c35f81e71fe226244c589831226256c460862d09d6114c2c586fb24b5114e23084530e91162e2c58929125a2234429806b05fa5082447d0490f760aac1048c7713062304426888f115259c2b82c6c710421c5c407875d0d3a5c1424e94328ac7011c2b184ccb03b515c549581b8df65b02c0cc047099921be255886e9ebf1e3c7af578b8f2a5e2a9d6d429275945367f8914c994b391465253e78fca4f9a993c277264d40163cc90048b571e3c2d55069a0d204628b9c79322e53a6e3df8e9a91ab20a446a4c1d8f2a30725c9c78f17255e2639e9788b02f20b43c6492b906224aac0ac7270f2e2074404858f0bf2164c40580b317be3ddc01881d50d4a4f8c2219292977309545dc422788c2089a923c7bf248d589e3da962688bf13e422f55099c7a5422146c7bb051945363dd914c8c271e3c30957bf90725efa6f4cde90049595603f9654a98f5584a6353e79b064f9aa52c7e5294940162fe90049a071e4c6814f5384aa3d4ab78c7912de1568e3f295a2acb3007cb2c55339c8a54caa40ce45290141a66d79068a2e716248b951518222454274dc7931d350f563f283d491ab145c46a50478a06411a60ec3bd18393d9e2778f669e571f0479555718f6e55c2ae8c2112ba1604e3c7941ea61f13e498753d58bfa4f52975c17f25d5491641a9244a0ef1e3c83b4bf98ac62fe288dc4ef223541863c79060930b1e3c4c24f0b84223c2a1b1c21d06c531e63c78c789f3f1e447cf4c4d8f26313292ec5c724b95cbe2c8972eab3f0c24acf4ac395ee2b0aac9c0232b2550fe059943ea7db085c9f6535980124d62971c7b725c52e4e3df8b92a55b00249564cc38a9a330a908c79b242147b610491eca05709dc815506f8f1e41ba1b4c78f06d136763c88d9cadc71cbcb71512b8b2a44aa0a8c1f702a15e263159788a9570824a554c038f76300a775c2131dd54d9e3c79366a68312ac9a0528b8bee4a2a968c4f725a1604625a8548a50f1e6c9434fd584b63f527d8c78f1f6139363008e4c95571e3c555571590465c52ba1c58f2e8553963c194e4aa0311cc1e4531b84264c6a948c02f252144a63cd91289f1317c47c44293852654029f4c7e527d144261b79108a06b08242b087bb206a33cabf0c6cf174d3d9e02385631ecd5e2e2d690daab77082c8104f9f86021c3c3f94c4d8afe367260fc15f13d924063638f9e82bf057c62695bb183e240290aca2514163b544e14c1fa52e20a4bd487dd0fb235f46b78acd0efe027c05187ab0a8e175428d841d09412406626815f2b764a5cc088901183e460489e4c1f9df2280c53987c1183d46062f986cf0c423d3ebf086229203057cadd8f4f2c360f44c08978b252e313489e8eb91b0629745018a73147e4f3450c93b314d21f042ee80bf1cfa265c4cd8d35122621f449a8e9309d608342dc8d71077621244804f4fb0225e2c0af95bb189a3d3c425c5f30d9e188431180f306fe4a5c9e8884b0f82604c76c8f611eea1bec17f921490973ae44fb89f3137e011412a884b121a22fc8c084acb0271b3c2f9862106fe360c94b87c11db23ae46c489971a6a212c4de4f4fb0225e2c0af95bb252e31346c193d11e9e27fc51d8a59142a3c944e64f4f9e9e4f469e88a02ac3717cc367961b0c456046bc589f0983f297450193cd1432307c5164f2b85fe34147959420b017355c47e57e38f0612ec5a555bb93b25e2c626815f2b7620a4a038d831056570c4f893e7132e244c4f589df133a216c75c98110952602c414882b13b6278c68b857f134253ac088826b2fc61f5c6f3901eafc7091c12787872fc5602ea038d832b8627c49f3899d10b651fc9e997e73015604662694c0b017602ca4c89d91db23cec6c4580f88861baac06c5b5017e276ac05ca452f662822c04c65f14154f4650c82ff27a15ece4eb8a1f14c63c9454355bb82be56ecbd7d7a90fba1f640d897af1ade5ecc17755bbaf1631340af8d7d0fba1e0c253877f05521eb43d584ed3012) (ReplayFast.packedGroup 6 0x16442d285750a4a118c229803114f2285453b81b52a2a492492587ef0ad215ac4ca8b9b11863f24b0288711156064a229c5250aea16942c78d8308c61ddc3ba85db0ede163410e85dd0bca18545ea84532a5e30bc4cb8913098e59e451844c79b0654bc4ca8b9b132e22ec10e82b719e642cc35386210c4650cc0799557045e29ec51584c71a05114e231876f150e287c5468a33285259e42298911173646c25eacbd5185e2324a438c05145530bea468a27180b59ec3f74bd594de232454046158bba14942ba85a50b1e360c231821d05e21ddc2ed858d0b221854602952f09d2265c4ca88bb1736230c61785c717aa3b641c08a1c9db3087415b90b30d4e188431183a1072e03cc0878105045e0094005803f00ea029a5eac5e90bce17743bb876f043a29b4a468a6917aa46bc7e49048985f22ec28d87b304a230bc4f782b723dd30be53682b71215301650f8a8d14de0aac61746158bca177430a8c051d5a1a9c3638a7f2496285a756cc39006130162ee8a6d1e3e284a30ac03114de2a04206c6c718710dae60f858b0b1e360c1b58a3b13fe29e425482090f8221ec45b840d106e185453b8c5f2b6e316c8318a6514e62e0c32f84471d5a28a230ac837147612a46c189ff14f21f04104887b116e0adc022822b1f063012206c209147628541c0c2ab15f50dae60f858b0b1e360c2c685910aea18549e28a0900620dac41b838118be56dc83189fd170619342238ead13e90e064fb821d27d20e044fa83b909e252649884381a7d24f1469b8a030df61fac4cb8d5d10f90dae50489f7043a14941b588290fb21f740d882ef01460e044fa97f1300219344fe43819052282410e884f14061bec7bf94070d9e553a1b5c1b5140e4fa476c89f5077213c4b3c9311183a2444489820b16f2265c8d68d9d10a62af447d8849081a0e041b54ed9a7d2087476c8a0324631bec7bfc7eb18c7318c4cb4ed993e6281c9f4821d18721a9c702898918c7526443e4615983e162c2c78d830aea082430a88290fb21f746318c5f252e316c5c19407088e277c75684a92f32225c45696790c92289a756c51b0bb20d143d94c6390521f7415482091b063ab44ef8f7f1db21f04519982118c53dfe41489df0a3648c42548f7ea4631f04904cf7b0f553dfe4ef820910f623f445b89951efd40ce13787b29eff082463195c313d61bec3fa4ead90521f7410e87d903620bbc05182091b061b24a0389df109e12a444b88fd115a2654b3c8a0b14665dac17f87f4909f146c7ed4615983e162c4f785910b1a163c2ba884f13be18547564ed99b0612a476c84f12852606c5164ead8f7620dc6c185751d5a09b43d984ed0a363b6610484a9120e0ee49d5981b14653ab63dd82b704120874274950f28d918563dd821d109e277c1048d830c2a34dc6c184a909ea225c47e8907115a26541dc959114664c94b454d378a3612748448c21802645aa30ac4f50c292fe613697bf2111213e6c185a50a4a118c25482091b06087461082b70f76225c43d88fd115a260c45b89952cf242cc01886a717f230e44278c6395f6287a61cc833093a30e25fcca0b1cfa28ca485cafb1425223e0f9875e88c708245068a4514860aac3e0924905fe492c73e843d132a2e6c46184628b17307c2ba85250b161dbc3b587750eee223c52c8a3b13fe13bc6319841142a0aac4858a792a2a39f45fc8997132a244c46184eb050e0a141b3806b01be3ab2485c9ff3082285451d8a590ed65b044854c63911e28ec4ff8c6314ed223e3bb876b0ede15d410e85dd0bca223c69b98411db227dc4fd8a0913fa2804a8c89910fd61becbfc8a029db31dbc3b58775111e34dc2ee85e51db2277c2f485e70eee15d47bf8a632a0629827bfc21d1d723dfc5468a852f2e340c3f58997132234d42af8eb729a13b664ef8c5b043a3b64bfc89e89b7b20d413681fd1be616840598dbc9db329b49cb94669a6f223c2f285dd0eee1dac3b78575043a3b6469b89fb141227f4500903314061bec3f5899110965462819d80124113e5e880869e9a6f223c10e876b1a6e1dbc76c85e50bba3e5c10e97b320664f444259829142d3e5e10e876f1db217742ba87770ed60874a378f97246134de44785dd0ed61dbc69b9801300a355a69bc21d1db208748198d372f213b6676c89f6911f17943cb85970b32223c40f983f306e610662f92971aad60fe71f8a00b06f1e5c40f98370bca00c4187880b0e5e29fcab39466b06f4f2c71fd8390061223e2cc85970f2e17942ee85db13be38fc4478813306e27f45009835006160de40987970bca17742ed89eb006260fcc1b8a57306a296ac1fca17306a284ac1bc76b1e4960d6367872f27c6202a447ce3f13be223c29298349f2f1dd43b5876f043a13bc2b095371f2e262469a89131d3a13aac1ac76b1d7251bc3b58f7f14ba2844229856b28cd38fe4ef85990b2e5b042f285dd0eee176c71f58338eca359e6b3875ead83206c7e2d8012376355a71fc03113de27a462b8a130afa295a62bc7971c7e60aa2c5c58b13cd242e7928a728b17307c2c589d913be242cc1b85750952360c62b929713d65e24b6089f098af12a462b983314ba606c5314c57af2e3f12485c7950b32165cc1b890b306a280c62b8030b07b28044fd9401140e54643558f810f95315e40f8797061e202c397821d307a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14ec20b8113021600940058049294d412650b97f714fd3f167db815f0aea3dfc2c7858d13be3f142f984a91b0654bc4ca8b9b1b0e27ac47e89db13de08345d4919d23623fc42b486a710da1884aab884d06fe0fecb4f4fc59b0654bc4ca8b9b13b627bca3a919c9f6f057c2c697dd1f0f20cc28d849d0f66452c8b54f7f82be163c4f84e3f8a361ec22f4c9e7081a057c2c78d830aea277c2f497a310521f643ee91351b02407ca0384472eee51fcae187f5132e244cb3c89dd0a36391a2f4c15f0b1e17a46c3c7bb0f822a322f4c5e9297d30e6a5d8a128bd3277c0af858f1b0616342c885752b8627c43f7899713b600c44f78913249659e43538c3913b910360af858f1b0616342c88575139a27144e0803113ae06d43e082ff1b0e1ddc2ee85e50bd25cec4e78615081a27544e88f75056249249258c710d7e15a42b5899510d2230c4528fb69b0f057c2c789d70b22163401881b5139a360c2ba89c509525a044cb84f50f82244c43e975709d532b62b08b79173646849054c63a5860e5c9af4c09904630249348b0324ce6092604c8231b0e20325eac11122aa24260ad8157039a04ba425cc0919690b9e17389ec870717cc1c14435817e0fe423d85ba85cf279c21a845305ce61044f78453086a0b9c4258bd5119217943ba85db0ede24244ef89e302be15d42778f7f1c5e4ffc13491552f3a2a04be48cad1c9237942d082e1016602b41a849098bba4fecbbb8a3909de24225eac453086a0b9c42588c90bba61043ba876b0ede057c2ba8bd513f654645048c6313f92f56229843505ce212c71f88c90bba1dd43b585db0ede27940af8575106a09a43d984ed16be278c2b08bd523460aa415d95ef007e13345bc8d35126226247e089f09c7f23242ee82690bb6057c9e58a390d8e240431085a12ce60e8405982e1119d212e17398410eea1dac2ed876f02be27344df89c513925cec42589d50bca13bc2b089cf234638fc4eb8f751a8938fe3cb85970b32207c71f4c05a44a00c2173c9e705ce5e9460289ee99eb19544dc4c059192301467a89de9eff3dfc4f58d0313b93dfe9d68a8699eb540c4f84c6393ee13bc41a826916be1ecc3be91a3189a35143f78a010de60bec3639673185e315e1f48620980b5e9460289ee985f20d41348b5f0eba1e0436d97850dd130164ef8c2f02be23249ff831f0b4211dc2348473106a09a42ba8b5f1b7a1ecc6f9875d0f0207ec2769149180a11241549783004930be4ef883511925e94134815f016602b41aa82a913de057c2ba88350f6613b4602c9e317ab15847f5953c919309a4ba242e782be15d44df89c50f2a12a442589d105ce275c3e0923085cf057c4df8795109627444e289c909521e5c2cb8599103e499c018880b0e5e273c3e2949905ce27144ea887b0ac2260c67d484bb06236f47dc4435886a279a228c451257510d64ec88c90bca17743bb87750ed61dbc0af857508a63014617884b086a2794b0d8a812a4a5fa44cb443582be38bc2ee876b0bb61dbc2ba89df18ae10d45088a1f2f3a287221ac76b0bca1ddc2ed95c3086a298c52d8a611cfa3f344ca484b8ed6275c4e28bd52e76212c4e74c2f82be15d42cb8599185e318c40991352f62355a631c15f0aea277c4ed89e3086b27bc27785e90bce17743b782b10ac21f3c4c4898d1a6a244c49a920b2cf216cc21a8eb6985f1e5c2f285db138a27244e0973b139e00c40da8c2f13aa204cc1a4c2f89de17a43ba876b0ede0ac42b087cf18c62622602c15f0aea301461797a313be1dac2ee8c5713c613bc86489ee98af29b45378a1314ae15849244c2f8ed627145ea98012e7530160af85970b321794bc985db0062315c4f448c993ce27644f18f7f08a6057c4ef88c9185e26f460295c31b0615d467a961b280e27ac4f8950d133a216c9ed89da9eff114c4ef88c9185e26f467a826b02be4ffc0889155025e054c8838203048e06ac3c28bac99eb114c4ef88c9297d30166178d83180a057a617c8c9185e204c4de97b1297d30be0af8575185d2c565bc8b9b11fa33d458a4ed989de307e2b08c1e98c7244c86d4c2f93de4e6c4f184ef13b6307e6a08ba89193057c2ba88c91b06307cbd189d70f825a042548c62983f360c602c57513de276c4f8954324912f564eb89c913aa1584be048c991925e8c4de48c982be206c3cb87ad04a227bc2cb859910361e5c464982b0061232617d8b35062e073c46486a70ebd2326464890b8f7646749c387ca9193263c42d96ab13c5162e397882303ea1b1c3af445393da0dae60f858b06d6114c4ec461590523bba206c40d17a9114e2c7858d0aea114c4f398410eee176c3b785dd0bca277c4f886151192242c4f782b71b0627ac4f486fb0fd626545cd87cd0d4e5fccaab490b8bba1dd43b78a69144e13c468148c9843a242c46489e89217005410e8a6d144e0adcb3c891111723e1c5fc89ae8c2b20dc6c1851b1a6e13a4263c26d0f65114e3bb858f1b0616342ba821d08a620a43ee87d9055206c46b782ef01463f142638a3b14f22854bbd952e898f20a43bb87750ede17742f28463098e185425085d909da242c3678a7b1a0628aa485c5dd0eea1dbc5348d03144d18562318829109e185436789e88c2b5e545098c71132e22ec48544c7a7961b3c51c446394de1b3c54044538eee1dbc2c78d830b1a) (ReplayFast.packedGroup 6 0x4564124811318475dccae8490d8db62432608c4a913de27a44f3856123463132583cb151329243631084411219251e8ac86db1bcd2456440879f05ce000437f8211107e251c4f389f1122a608c51f4915922a278a4a3c26b11061df43d649159b0615fc71b8995173627bca3a91c691031e7c17380010be622041c186c70c46042c08989152c7e009414d800b097a0124b2a4915882e24361cd889fa2fa002a440c0010f3e0b9c2f986ff1b062202444c5f30da2105c674488384d64b0a440c9ef13be278c4f885610f6a12a4277857f234657fa432c6d124fd1bfea1486fd05b6478c5d186e30dca01dc93f8bb31e1605e418e80b3005a356237ec6cf23c5000600089e68c5b26442d8c35f1821118e1968333055216c461187e0826702fc6b8400193c61e7c1739049000204cc4ef8463143a27043168797244a219450c86f5142d18b627787950952287c2bf870f0f6a1c147b08a170be60e0c656837f1222482c27589050c624084105887a88c71e7c1739049000204cc37989df08c627bc37e8c2f0ac218b459989ea8dfb26f42b084ef2d9e1bf437f893313121f543a086bf0d7a326c2dd485fa4d24b22231c9df08c627c44de87478afe158481f44638f3e0b9c824800113de04ce37998012852118c543947f0be61b3c0994463a8521bcc30286f50df65e2423185f302671d1cbf9869c8003277c824879f05ce04cc4c489970002284442f8a1d0ac2351450f879710ca285c912947290cf00c42cc880c90cb17cc4328b210b2e1cb44b1841d10122d143528af725b9219684990bf2759217e50898012852286450f8caf142e5f5c3a3c6cf0be619d631083a125e5000600089e283733cb40c140018f3e0b9c0dc80010cea267c32a8c2e8ceb1e7c1739049037250a400081331312277c33a8cf52ce506e64de89df026606e44cb898910be2a3433ac2c10ac215f43b987ce8373000409989df209206e4277893311b219544dd857f0e8d00064de9049026624cc4ef800107a2194c33a851d1a8e27aa33ac653037219d242fcd4513dd19d625488e7254e2c1c27789ef0ac2482c1ec85b2837360044f5400193be04cc4c490490f3e0b9c8678133126623644ef9049017e0954022813109de1e5425486050f3e0004482890d183222246b880630022217c4328847128e19d40f18333060227c2000c1310c0a239c643855f200612a42778563017e095402287950372018c4338001122a0d7a0dcc883110222e460c835f07223adc474820b21320072000c7950022219c42f886100020eec2f3889f15ba18cc15e81b9023d433ea1490cf121a22fc4f782c10ac231dc3b98afaa19f50a486789ee826704cc4ed413b990e571c8014133937a278c4ef84ef0266194c32a813b1226221469a8795209218140228255017e321c80180630abe219c473835e9823082c75b48e78afe27c2433c01110ce0e4209dc9bd0f3e0b9c824942913de51bc4ef41339a6a277c25490490f3e0b9ca438133139227444eb84ef300227542b08d450f6a32dc8d1803f0f061e142fa85f71822002a099d48713be4124b4581332cf641244ef88e70cb61e5448984ef1a6a094c45d88850c0a5aacc0093c92766011405f8c8706be04eab55c91309de34d412988bb110a4edcb8c94d106be011405f813b8abe0e4403188e1027621141058cd68267250445d8d3505825b3c53189ad04a6011464391ef15f608c42b4856b0be6082c07c813314b65a7e43696f7123d5a2ea4389df209204c4a3788e791ce59ee52e980114c1239e27789131a6a1e5425486050f3e59ecc0093c92766239c643567b89de244c69a879509524edcb8c94d111cf4a9c1af855f0cea0e444738946a90f277c824879f05ce50a4a438c2eace71e5c542881b2c9f09bc3d64c2f8f2e30baae3c55f1d6d570e03b82a6985f30bc4e85591a4d2553e01895038b3252ee18a880ca90f27bca37d6cf13c51d1e12a80bf0b721d1c19a8333057a0afcb5e546d97361f529d6d3ad006150a640992f0817702ec2da5049a092279289dc655135d4126824913a977334d444288bb177144ee89d89eaa81b19844d853dba64a4f4659093ad270f00c4849d387043201fc84953ad8056166403e8b0b2ade002c9d5c41f2b8d4e1e397817d2dc617fc20f86a4a64b10743968b45281941263cf82e720924aee4139136a46308646f18f2d245600f2824c9bd13de277c91892bb095241245098a5727324e5c42a504989521ed46c1932514b22854aa384ef18ee26244c18bab16e22ef45f3830120914c9699289e2a6bf1fbc3f582fb0de639aa992c9db0afe13bc2b084a90f6a31dc4c48983131a244c5d58b71126a3e7c2d9978b0b6946a62ff91a8a57729145318a1f25761dcc2be52bb948a298c2b097cb18ed48c63cf82e7244b1e5c617d58f103649a49648c2ea3435d6c82c50db883a593cb8050c9808a24da824c56120b2262469a96b324153f1603e85449eff107c0bf800a985f206cac793eb1d610c7e0af85910b1a09a441b858f1f0e1eccb3985c10b7a0c7c0fa835903ba1d9218fc73b063e30ba2f4d4c113ce057c2c68f872ffd10364ec840d0bd23edc7bf89e69f6f20a4bd84f7f9f8a3edc0af8f7f0b1e360c2c785e51b0e163482489ef2b8615d4a97899513b6230c5cd87770bb6467415886a7050e430caab862300ca)) (q (ReplayFast.packedGroup 6 0x4e9c41a89e913e21c146a28c11132e1df469a91450f5926462f9890107061b1c82e862313225f0c4ab9099072e4bdc8c6803100160c2cb234991906a07f4bfa8f050ecd04ee4f3800102761e5c40f8ba1111327ac35ac655134104ee35a800118be222409d89de91134e9c52c8a7314f229c453b9547195e1aac614413b8002317c35a8d8313c64e9c09d89d7151a50942b0983a827713bc254860528fe15fc3f58997132a34d44898b9b254e13ac1dd813b0ac250dca328cb70446264209dc57f095218144ea8a7f17e2082c09d46b580021e7c17386b50f2e207c18690932a06217e85f80308d6b277c4f389f10d6a278a37fc6ff11111ad642f86b5000217cc3cf82e7244a0bec57096471c7255ba570c0010be61ad442f922505f6360c3cf82e70c0a222497b9631040e15fc2b089eb0df62b82912c56109de12a48d193e69c7301dc813488995ee222242fd2a50d691bfe36896568d6b000462f89ee853704449dc420f87360a6cb1f40018dfe083c0008a3b2f9a28e2000d3790f3e0b9c912820f0dfe00049bc97a310be279c4f793a713c627942b086b50f96260c5b8954b189a27a235ac6b113d1083e37f800126f25e8c42f8d570f3e0b9c10886b31b064e9c1078a3b146e283451c8a452ed228f4521857f1a8a1ac49298997132a15942b3893f1736252c32687cd2c5e5974154886d27722394079842d0c2d1ace3cb881b10e9083e4f3800126f25e8c42f826b0dfe1cf43cf82e704ee14944f193a7272212a46ab84ef041e27bc2b08b15132a1acc4f8420f89de083a359d1c50c5e3512107cd83272a083c52d86b114c1083e6c19395274e12a46ab821d041e38e435886c10d8615842bf8a17162a0e3448889311f3e5924275420fa74e360c2548a1d151a4edc53f9413183a1fac5f886b50d66265c4ca899b1226252c49a84eb22320eec4368869041e23d406e8c98a72b4e9c2548d5714ae29bc53693bb0ac22c1c6a25195942e5d348ca513ba276299249bca5714da24dc53353798dfe53028a4c56113dd4306bd58a869c8729b4ada8a849bd328e49ca8a3e9a4b295c52e86611359220632494bc90bf1e7c1738001110234ac69287972126206c42f8c249a570844300817f21824de438c803100fa0a94b5291569a4b00043cf82e70422390c3be8de91a564ffc3cf82e700020844721877d1bd23494a1d4ddf83fe1d82692cd2b016634948be4d2b80fe1e0c6958ddf0a954126afe87ea9c87000444086ff0f3e0b9c86091492092001c25e807f287635ac9d68e43287e2f1a9d6d159082e45f28d4c4ef13c5306e2548c1aa2931e7c173800111024304108826b2c9a412425e943b19d24ee48ac86cb082e5632674c211229209146f18ce8a29301fcb0550498f3e0b9c0008881218208446f4800b0efe4122860c71b02fa4de2824c41f000222043cf82e702c200c418e9701004258fa6f4d1a9001522063cf82e727b61bfc3cf82e7000208446c188810efa1e0c2ff8601122a4fec41f800b296a01fc277887513de35ac2b08de91c8634ac5e393ff1bc60c72721c07f042241226f4c78326ba456401f8417196e152c482857516e257fc4f84d6ba3ca045c0d6918c922b0b6c48a96c5001524568f186d51bd1220637f879f05ce00041088881000a05fc48a80f11ad604b40ec81db17e935ae3cf82e7042209ac6b549158f3e0b9c00086ff1102245441f817f0206041cb51927f08862d147178ae50a8e1dfc03e90951b3608fc3d6491582fe001410882db22ca3bac1528077159a4664a3b96a291031e7c17380010422220472190c1049a5dcc1528bc702ee05f418e8915287d43068ab82d7082e245400584bd00fe2cac2a590c12aad390e3cf82e70422390c08b91e5035e06b4a3b829e9c871e7c1738211021a245400584bd00fe2cac67490c10b42555c6f18ddf882e455a595cb2b0de133a625e8ae4922b107c25d89150de211248cb81611c86168248ac4bb083e33a2440c21105b644d444082470f4a1e248d49308910308444408117035e51dc6ef4881821a478c36a8af71bd11bfe3cf82e70002084444087970dfe563c40d97ef24d224548a485f50bee00c496fc5992e2545261088789193612ec84c8025084600c403b85990a8d426636d8d8a922b206c6a3879723520e0c38b938120111bfe440879f05ce000448a86ff25be17dc2fa87830f3e0b9c0008797164a4eb48a49099004645f4585846f084545262fa879f05ce45643d8851d16160e847208629088e45229d6c07f0f2e084413587ad1616165c2cc87ff00620a9c0e581d302a54b7e37f85f70f061e7c17380011102245459281130f3e0b9c10895e48dff1e7c17380011102245437f879704221e2425e8af70216433a4a3c021128d4b763298a30a20727bc49b89e8a19f188c31284492b7e251e00f86ec926f1edc49b49158f2e08442f990931826220c0968af7121b17cc108810b2d6122063cf82e7000208444408915128e24343c185f50bee2c9403f90991e5a1b7408982d7287e4b7ca1d5099842201fcae89049848200f2486cc9b121a00240858b4d00420b6403b927f178e05e418e802d08464f62486cc9b121a30ba64dc01f220530be8ab802500ee57424a3c001110224543cf82e722aa30bc486877d0bea1ec428e89470742126408891491c825c4a617c21122ae) (ReplayFast.packedGroup 6 0x57321e5c39707422bbc00583730c460e9e0b986ec86e7255cae195cc863f00043cf938f06e60dac20689bd063e17a21b9c001271e0e9c1b982111c020b3c134824907960054bb982a52d8a47921e5c2cf1c022d7c08581130efe5dccae8854928660e0a1b9c3a7271e00041b9830b0612445c0008833006212542c6833f08e204ec6f886e90192438a19fc4950b1a1d9419f85d486e74e3c00083a70796445c0fa800110660dcc5f681d725ee5a3c14f80c90f021ba46e087aa87974e3c00083cb074e36d488bcbf918a136d60008833002a5b14be1873b092a1634238813b17da37c497b8d939b6a1ba209dc8330baa150c1a6813a87974e3c1d3800106e64b9441995ad222e364c01884950eca1d740fd86ef2bc2103c1e55117ab5a597401884952bba1d725fcc01517f10dce0008833002a5b14be1911709364bdcada875f06e607ec4ab81152def085c14f55b589364bdc374875b019201dc87f80a686e718a41b98622a22f1d7436d86e925ee032403b80a70baa585402a91170b1a56d2b62c83304da5ef48445651a2ae0a442218546ac931ed43f78c271b6551ee3c0877d02fa2fd27bfc07d16165584b0a85451efe1e0c34f43cb879651eaaeed6591bc1521e0ff819f03520a7a93fc1af02313a66b7195dd0a893726015802f03ae487c153829f02aa01dcae64c37893658521d3c3a72ffe279a1d3c001271e20cc1d3858d0b2237240188e99186e42540e781d517da1d7c36e927e986f521c03b97730dd2564c012849b186e2fb2a43c211178e0a9c8ab81cb17d93a662c8883304de40cc3d685bd1d3242548fec1cf0ec943d60048f089d331e043be92e51d3201dc5a695cd23f93a663c0877f0efa0a9c0bc854928663c226e4d38f00024b941d385910b1a20cc00a9395006237249d381f317da594403b857513e243d484a9377111e05640aa86a704a203cc0828e9915ee15241fd9648a1eb4e3c00092e5074e15d44198015272a16442c680311b9227c49d381f317da594403b90f50d4e521c3be877f0f02152415383fb2866074c312815901e6094474c964993be1ddc4f389dd13d259e4382868312962442a43c575106627c401881f30f561eb42de82510eca075c90f82a702aa081c0798e999d32277a87ac1f310661d9c44785bd03ae1eac3c082a69b931b1c2f9905c874f4e3c00088332c920e9c0178495063a1754b1180cb0a8a028c6e443a780024e3cb2483a72d8a00c44198b0b21ea521c08581132d9d5b8e585817902de5b3eaf0800aa1eb455c16c90f4ad8b20cc13787ad0efa1dfcbe280770dd21884a198542874f00041d38833002a00c40f98bed2ca201dc6ac565183e61ba4012888f021e487c0aa43a790660e0c36394332ca20e9c24d9402ac930004b2483832cba50cc9ec437386e60e9aa5cc26d29715b062c68030ad672bbc3c456ab93ca5a964f596a38cbe2772b4ec82925e15a5e00a815aaab350cc574d67315d2188271cd1971616556471c8546987330e450a568ba8fe1fb2b3dc9010c4559ce31281af0c41591e03e96472ac147be3da8db31312260c5b887ed1eea47bc4ef565dacae01f4585956f0015595e015802d2755592603e95610a8a5854a1987832ff9591e2e8843f2c2958c641487dd0fb237dc16f8af1088e2ca42ea95610195582e186880cabcb5dcc12655c783b61a92672cce51a8556febb48a3aab6b086403f80312b3f00f4ac8d2a528dd552e1368b5caa8f20ac6fb551dae2229daa5eca1718fa284aa43c211233201dca375477848251baa39c5f7240151beb4b82a4a8cb1d9c3ae81d103fd50de5dc8996a84b1ac44e7540d8f9e36ccab386b1272d4fee0f981589fc7085c7f153db82322422031c04500c54f264f78c7713794eee1fb83f5088a128a1c0c9fb146e28441c089c8a77339e44ec539584d62f5263dcc7b142d0cee19d8a73136219b45144c7b94b65d3463d85b897c3284c52b8a6914ce289c05f848717c148d691a9394a75b0fd41b99220a72b5034539537993ca27a435489ea97c316e45f08d9ca54b029402b522593ce436e6ce89e89d3326f44f489e71d3236726ffc6210fc20e6c5784af3821e188a570c1ad023524060d882f8875f11241d7420f95e61f6209dc77f0f590006000879f05ce04ec1078901042238041678ae1061a1acc8f2829e95c3240400082690f3e0b9c10882cf0492083c41a959f1c0204ec5708ce92ee60a92674cdff23c92b861348211059e0924700977316be0a943bf90db23c92406000820f106a1e7c1738ae113ce2404000820f18b6277c4f189ef13e21584254951d19d1240648089e6a1b720d40fe826d1b7a2b942a2801f05a201f4bda4901841e04ec000879f05ce2794480979a99d335144cb8c239a6a5cfa480c83504da36f43d691970efa1dfc86d8ae50a8a1b34168807d2d39083ea60813b80021e7c173813b1c020b3c085811318462d7c41a877d2b3e083cae88c2f00fe1b6c310839b0015083e089810b12020e0c363820f001633a40184c23800204ec1349745000204ec134879f05ce084416782491c02044c0858c23059e084437f96310c8a0c2c1848991932200c28a2c7b50ac215fc3f78c1195fa32da4c8c41d15f104ee000879f05ce04ec41a899115c31e5cc1695909323000409d8c5f0f3e0b9c4c889df13c6279c4f7856109de))) (q (q (ReplayFast.packedGroup 6 0x570eabc89e4aad30a54ab59568ab3f15fc36b556b805e00b425d95970a8555a60af829516161bf400587992ac336d40918c52a9bf2c2c39491972dc10a560af8b0b11260a52a1bce372766197cb415383acba43b40184295852a2c2c41f815f0f3250dc9c187ad28b60f0c577800b0f124f8c39b94e51d325b8c03b829f047e5732a2dc6430c7a076c39b5383a7060f241ba84bb0a854e0e25282950dfa50dc3738b0b02be30ac25d854500fa00c46298799024a190a615c15f0f322bbc00583ab0f124e0c39b8e992dc6539403b8541053e112c61554379616057cb2e91970016500e735872b00610a5614a93eda5de057a848c3c3255938ee37b8a3c8daf38ec5314295a1221bf40af879916160a5436b87870976002c9f187372dc6539414f82dd22ca046a9f1c63f024e03acac08030a7071e647bb94df01d65602945c9ad0cc2295a848c15f25de057c94583d102621bf43cc8b0b052a1b5c25d800b024618fc39b802b2ad63ae44f589db13be278c4f289f1137a27a4a1b8cae964f1ec41f381588daf1e242a1854521222bba14ac6d70f0e4e0c36a84170fc20a542a346d78f122b9459386d70fc14bbe5858892a5171bf4b5552458cbe2792867ca3914de4e647a5509186ea01f4797c643243e18f2561c3c91236002a37ec15f0be21e6437e883f16161eb4797802d005e36d484883c51586484c48d80e30e52433c1374f2f82be1e6437e883f0f5a2c2c2f890911e5e09bc1088b3f09764914944c5f1219e042c0055245ac7e0e843688c6d2c5547be1e1839712c93cbe585815f0be21e648f78d3700fa00c4797812528e6150c32191fd86ea002a8f7cb0b2cba465c018928b0015424677f815e9eff12ec004943c9d5b17c41e48ead16951bf60af85f10f321bf4016802f1b6a3d846ff83c5268e11ac7bf914716160e845618af11b593dfe091940a9ec311c4236863c9bff2c2c2a184bb2eea5f8a6dac63f08ea190a650cdb525de188237ec15f0be21bf465085f10ceb34dc03b8ba30ce9328636784ad0c4223b61d08af08dfb057c2f8879911da37fc37e8ca09bff17c45858d3700ee2e8c31186211bfe5054756d7750c8534de2a38d5908825ff2650c6cf2fc2328431048ed82be175e2f893591616002caf086e51bfd057e000814f0b1e057c83383150f2e40ec40e8809164211c423594028533152c03f8299164a1e22206c2a92c910daebb58a28863f008c572414f80021e7c18f814f06d610344de8373906e175a0a7c001063e053c1b98d370b1a49121b9c001029e20dc18f83730baf09a486843738002053c18f837306120c2c41b851b21a25b04184830b28b612440184373a98200040a78837063e146c26387ab00261e041b9858d0b2245ac24b85c525ee0d5c14f81cb00610dce28d88370f561e043be84c72d5a4bdcbe2829f00ee255c01295f90c45053e000831f0a360dcc419849d0bae053c7c3858d2fa1175e71c85910156175a0a7c8ed00020c7c28d837310661eac3c087b325ca127475697d30b1a16448b59033029e00c43b2876703ae4094480829e9d5b20ccbe9858d0b223ab43748077109e028c15048ed80020c7c1b98833093a23b4be985911c7342548fe831c91db000418f851b06e620cc3d9849d1c725f4c2c6916b2066053c018871b0ec90dce1b983cb879627aa39cc01307f11bfe108915711da1bb235ac5e50d090f2e35a89e686e70dcc1088001063e146c5bb877d110653021d3c41308950dcea60837305f6000418f851b1b065a741e589ef13e21ed41d3968b132a47bc5cd831d005e0754a3a87cd055246345928dc100124fbc1e78f7f021201dc012849707420fc21d3c5f305f61ed41d381dd03aa4f8c35286a70da6409c20f80771efe0aa4b248db30aea260c4c78ae516e2216c3bf87ed1c7e3dd47b0825121210e9e3da86ff05f60c74016859100fa1ce41d386a70da65cccb01877f055238fc6d982511306263c5b8885b0fda3dd47b09091a12227ac0f489a087970004b4e831f06e6146c1e591ef063a075479793ed043201fc8c692a5007947be2c880ab2c8d0f2e000837305f65a744f78d830be60f2c0ee81d527c61a943539027083e01dc79785450aea3dfc154964913e13dfea37918d25113cbe015802f15ee0414ab443cb8dfe17cc000837305f65a7418f89ef1b060c74016859100fa1ce41d386a70da65cccb01877f055238fc12891ef13e10e9e2c88f7e86e75304000831f0a365a74ab0801320660e9c017916b0b862c2c1b943a7aac20004b4e831f079604b479780310b1a2c2c1d343cb87960002ab0c0012d3a0c7cab093ed097a086403f959ea7db2c94015802f2b86002c090810527d9570e1cb86212ce61a9caf0857513e2360caff89ef2b6b26545cd89db1c0a26f2ab9c9cd2ae629c2945c217251639aaab0c31f00025a741e58f2f006216345858b25158655840828947222e18946d683a102e60092ab0cd651585445e4a38900958717a45614f2fad3a146c2c8807d016a031479787ab0b9a5854ab083a12d6e0fc21e5ce39006216341e54e398b2259721b9cb251b82085c0bc829f054e0dcc03b967a97ef08645fb4dc19e1217a61cb800a8797107471c43a7964a0f2c2f48db5072e0e8430f83a7001536d63128f0912ae5bda2f4c6210c460e5c4ab95da87970f2c3128621128e) (ReplayFast.packedGroup 6 0x57c08d8057186e00bc01696310f3236d409180e3063a36b49109289222e188a910cc530a360f140099220a3fb57f48604e3b9c7628fa860c15f00ae2bdc3cc8f610a853fee6438a44986f57ac20e940a80af046c0af879900ae20cc7fd91fd0012085c635803100fa1eac28d8c370792190c07582a7015617527fdc8330f321c545c58dc92bc23fea6e4c1770d9a1a7a02bc11b02be015c8fe80091b9220dc3cc945b1ff71eac28d83c89b9347f410b805702be1e646e48ffb2af600ac03e8737054a03ac31f4ffb842e038c072863f29ca0a7a6e4c15f0f32046c8fe800900ae516c1e4851b0f620014b188ffb1b92455c16c823f2296125cabd94c71aa60fe26e4c2a90f32085c6e48ae12af600ac39b93e305f636144f790c12af22b926e4c21702464a3439b81d11ca253940a68dc89ff7046c28d8009000a58c40af9289222e188c31095cd07ba028c2e84f5b845226f2572cf5b14dd0c7e10b93b080af057c08d963100ae2b940bf82170f320c7c864807d054a0aa47fd86f324660bec9c150c193ca43043da87ed132a27ac5cd86bb1b654e0e6c2938313dd500eb9389e4a70727c43da87ed132a27ac5cd8db325d71aec4f2523382be1e6457290c9015600240028ead2e5e146c311862101c617441ee86429ff705fc10b879915ca432403e82a50156002431e863f25d60f240718c5d0a362b9e1ee85d095cb5974a01431fabfa015e08d963102be1e6457b831f15ca1bf400f8ae72cae002c02b965495cf4324585938300161b4c20f80310e5625fa08dc15f25de057c573811b0f323fec0048c6b246600b438f92130c7a4c7418e88350eca0ce4bdd5233aad2057c3cc8ae71ff631ac10b80092576046c17d90c9061601f4abf95a50792576c69b923322ae0b5cb28849903fe567c31c8760ab3f0aa43cc863f0de6567a919c217000a0a9407292332331576e002826b2f3d569610b87990c7a190c37980e301d60a9415482d9169a567e4f88d85274e1fb44ca8b9b281a27baabfcffb02362b9c95d821702be1e64864830b1b0a01f4ab493a705f6356415280eb0c7e1bccabf89f09ab335646fcc0211bf155a67fd821715ce4aec0af811b05f61c540bf8e4d0d3e01dc35382a5055227c46c289ef29bf52c4b244ffb82be2b9c3cc8af71ff61c7c7b0863d0a960f1cb5f4ffb8236057c3cc8fc521912b9e0af92ef15ce046c17d8ffb2ad2537cb09815f2bd64e9c6c284a7005e00b43cc8db50246038c70096472b3e0f1490986f308d6451c1bf95daab3f567caa195a4ac8f4e9c6c284a702be1e64bf18c5d268e0dfc37995db9d72576c75c87ed132e34d4b1594d0abd71074af556139ff657f610b93b102bd349e2ef86f71a4d567e6c293df274e5024ad287cb13062dc43f6959f0fdd57ae3948b44aad3551ca6fc11b15ce4fb6017802d06393fee08d8ae702be1e647fd5107878e0df27fdcaf7068a1e24af5800a95cf4fb408d94df042e002457382fb02be1e64864830b00fa20fc7e287ab0f5a36141289107274e5394a2d863f07920f7c09180e301d6317415293df1c860aa43e689eb1306263c5b8885b232a3fec50f8f011375441e0af8799219201f4185802b042e0bec0bf82a5220e4f6441f815f1b0a105c8ab956925d61bcc4f895fd2aff1fb4ab5c99527932e6c4ed89ef2a864f22ab4c7990f5a1eac00480051d5a09bc48d8123020a0f9c0aa54df8236057c3cc90c915ee3f12864cf2f17be2d2431f4ae7a7da046c0af90c915ce53943cc863f17be01f4a6f54e583ba1cdaa6fc15f0236432457382fb1a6e151c1fd89f129be2792693c7bd1a4d537e6c289eb256b27a437b87bd0d52177c693c6832c26349a573c217256a05fc3f08ae7054943263cc90c9068b12f4abf411b82364aec585815f0f32224c1a2802d005e1c7c6da92130c7a0f1c233800b042e048c0758dad054e01dca6f88350eca0d0c3d654df8762521c6ba86a70dd25eb477c89ef13be47144f1434582be1e64a6f883523fa085c635803100fa0a843d683450169537e0af879923fa085c63593e300621c5403e9393961e48ce0108d58a3fb2c2c0af90c98f32002c25d8faf8a86151403e91fd1e5d30ae1e2914695830f1c56046fd84222cfa14ac82b1c11046e14a815f0f322c2caa393ed0236537cab5800b0dfa1b9c6158543094e43241e28dff12360dfc9198a4514c63ebc9c9523393de55e46db50c9aa8e1b9c3cc83ab1bff36d46d692f7089611ac233863c98571e647b046fdaad62c2c0af87991b6a3d84bba8dad1bfe18941d092f682370a54aa38b0b02be1e6437e8787097655a400590c90dce30aca2d93e30c721cdc0e894e503ae3a6414f8541059e4bdc1689233023609b40ac4c2b852a551cab490c90dce1bf425d8b0b094a0f2461550c982be1bf425d8799161655a400582952a8e4e9c3c384a71d5a4a2469b945b27c601dc1d8873729ca075c084829f004a0aa41d089eb0c421a9cb238a4514c6275c8648a8cac8f3ae4aee89ef1b8e262469a962baa865cfaaeed5dd147955a637e8b0b02be5974a018af48dfb2c2c0af85430dfa55a457793b10015580e70d89eeabbb296c8e28a7eaad31e641ba945a8dfb0a54585919715ca0b446cd800a852b057c977829502be55a41e286fd161655ac005891b2b85576e5228a6327272a1c54093931519)) (q (ReplayFast.packedGroup 6 0x4dee40f937b2ac255962cb8be4aac3207c9bd93e3298f4bbc01853e3861e4bf29bdd2ef103e1e5c25a937b0062165c40484710a854dee3cb881f26f60c3c83393e2a97343fc02853e3a7c64fce3d5851906754f8e136881f0f2e0c3ca5c81f1101a0d640518e56a707146426d537ba5de207c3cb9269305d4bbe40f859906223ac2971c215167d44be395912ea5bf0f24797503b90521eaa6f4c8292f5d35667b083751e5d34b6353862127bd2efe39586a48533057c3cc8293053200b42cc831500fa540c81d8da120ce204c5df82170542356416c8b0e977f01f42cc92df0976151214cc29302be1e6414c881b2b1e5be214cc2990526057c3cc881f061a40ec97e8b00926f002401883c90e66393a14cc2930532165c5df815f0f324a946968007043201fc018946f0e660c4c84992fd05522fdc409815d0396074c2468d6b0c82176c2f883c9164e37a49ef807f043212f401e803f126e27a44f787b71946262c4a7868b07f645f2593c26b164d4a962fe821700622c8439993e2a5130494784525786264bf2696cbbf05260a6492b859702be1e64018873315ee002c2fd863f0dfa0494696525785260a642cb815f0f3200c4919c73300160f0c71242998526057c9008b0b0531480618992868533057c90085fd05261e6401887311b6a3d84408921301c648ccbf18298a4674804018815f0f3217f4149873124265582918d3f3065934b628e8d2ca4030a4c0af8799259a002c71c90c9250e00c271cc731078e18f25dfc29320ce057c2c7881d0b8b2f94590429382be015c14985fb0bfa17e42e2807d01661d122e2c15f177e0a4c2fe80570f32171471c88352a961eac2d093ff0a3a04a496a4e398b8a057c14985f90bfa1e1402b889300fe48026b5cdf92be517160af8bbf00ae20cc6b585c52b5935ae0af879900ae2efc61b88330b1a38e46b5803117ee072c6304d6b82be224c1494bbf977e057c14985fd0bf6015c9ff943b00152efe5df815f052617c42fe87850f06015c2c688371c12224c03f8d6b006200f47009590a4034ffc8fe4dbd965245f25dfc057177e495c0af82930bf217f42fd878500ae36f4017800b00fe47f618e81b8977f057c14985f90bfa17ec02b858d177e0f246decdbd17be53943204dbd9b7a00c4320800b210b074c5fb4dbdab5e075c5fb800a977f057c3cc8057052630dc2c685f90bfa17ec3c2851b0f561ec4414800b006201fc8be946f1e6a108c1fc914b1bf10a4e02b857502be1e6409d8bbf257620d408d82930b2201f40598dbd0f0e2bdc68c87ad1bc60a9cab793e309da36141a182a925ee057407586f30a3a27c44f790990c8612641d887670d4e577467392e3272d36f602b82930b22057c5df813b1b7a02cc03e802b0f3247f438a956f210947f60af813b177e0a4c01580570b2201f40598dbd23fa1e64900874580561d128fec8350f320024094864307863bfa6ffcc6b0061171639081f518c236fc2e2968e977f015c149807d01662efcab78af700ae0a4c09d80b300fa2efcab78ac91bfe002c10c803d254a378a673c7b519ce1faa6ffcbbf083e05841494bbf80ae0a4c059807d0056057c6ff81b90f0e2efa6ffc02b005a1cdc3cc821727c52efe02b829302be00ac059807d03722bbc016879925110cde29f84132b710a4e02b815f0f32046c01890c9091a0a4c3c395648527057c18f815f0f32015c08d90c9006212345fb8dad1e5e04ec00585a106ea20dc14983570b821eaa149c15f0f3256542a4413b80ae15d40af879902764aec08d8293042e31ac018859100fa02cc6f182a72ade4f8c15480e50de627c46c293a7209226545cd89ef281a1f343538d7e8527057c3cc80570276046c95d8af70dfa0a4c38a8dc926f601dc918833695eb265c4898345a79e13aa19bd0c91bfe00c2149c15f02762bdc37e92bb00ae0a4c03e91fd00160eac0af805702760a4c6c292bb0f322bdc37e8591274e15d431e86f313e255ac82442938f32046c01885a10e4236b44198c370ec904ee02b815f0f3204ec1498217276214f4919802b016655bc39b93e28527057c3cc834515ea057c3cc8337068a04ec149807d00162efc19b813b0526057c3cc834500164a261d5945aa1834f34275429382be015c3cc83450f12002c2d088290fba2bc414984130a910cde09d805702be1e6419b87870a7a4304919802b01660a9cab780eb0e6e18fa919c799006205e486482a6a1832bdc19bc15f063e0cda7bbc1d303ae3dda19bc3370276015c2d090c102be1bf402b807d246347f40059221883e05828fec0b32461445e3e786bb27f1430619b813b00ae057c3cc945b27fe04ec02b803100fa02cc1d5874595de06e60dc82a687570dd40b0433782be1bf409d80570f32164479790c90e8a37fc24683ab17ee002c1b686210d4e27bc2ba8d85066d37fe395817d0d4a2fdcb5d4dad83a2073431f4c378b7a170c3d5448d83a6075c31f43ab80ae36149ef815f0dfa15d44f7833793e256d471b413b80ae057c3cc811b88e611dc31e405782be4bbc08d815f0f32015c19b88330e3e12547b087650baa151c09d9622866f057c08d8057186e58c486091fd1b5a20dc10b800902be1e646da87ad0f56038c075851b2fc60eac3738dff066e0ce40d982a500ee12340124dff9ec237fa246c40f091936b68608009000a) (ReplayFast.packedGroup 6 0x59849d591970e4e17e43cd84b52ded1376b308fd7096a1374a45967aadef2b2c930567bae0e368226ed6610e4e17e47eb879b1006166426e95dcacc33f5c3cd84b52cf65bdcb9696612d065daab96c79b0e3a5cb4404576b8a865da62f88f611aa618844a38ae8acc35bdc2f8967b0f36200c25a85432cc23d846a9574f93da5cee9838bb0adef200cb7b871d2bd55bdeb3d8fd70f3612d440496f72e5b208cb7c97118f362044acf97110bf64322b93ce8117695c463cd8811062e567c0ec83c90c815be63cd95b2adef200caf5d6e12bd52ad64498ab500155b864ee866313c95b160fb8351027e06cab60d53313dd5aee5cd948113dd5ab6542865d14d95a2e3cd8733250e20241878842ad07205cbb1567ba756200c2cc8597006259b6acc948f2bc357844f244dd896a17ec6ac8e2529460db426e566b90464f8ab2bd0b31d0d57f633289a2ab331e6c39981250c7e52deacc8640a7571e6c2f893ab073a57729f5d4b713f53f5eafe85f90e4e424c5818fd727d63682b28c04d2729591e2fd8ac1006158c6b369080abfb1e6c25a95fd15da58c4a454aed8be20e74a398aed0f1158c6afe879b0b2e166479a92a5282a3cbc2fd889eac27150c58595f29c731e6c2fd8e38abfb4eac90084b5171e150c585807d006257ce3cd8f610bfa574aaf5ca2f1506197c53555e18cc619944d35429824a4d4a9d5c58f100659829bdca8314d219944da4faf94fa33be3348a2a9603297c561c6651359200e3cb8ac30a32200c25a8cef0bf21c9c57f863d0c7e0f0c076800b006a137a3eac9e316021f52677cac319de3eba966c0ed0c7d3ebe28c84b51f5e552426f4fe3937219845364faf8a3259fa677cac30a32200c25a831f19de2c2cb3f8f77872a002a677ccef096a200c18f8797158614642cb8599006248cc03f8d61a6e2136a561c80326f62b0c2fc872719de3ebc2cb85991ac200c4a0a8f771d9a553c34f4faf8e4e17e43cb959f232e49826b0cac319de200c25a8aff0f2e165c2cc893709c6528c01a96ba99df200c25a8aff0f2e3f8c849821919de002c58193aa9587200c9bd8797096a3ebc6b085f10f124b34a14839d2bba567c2a2941525be00e4321802b1586479aaeec5970b324b7aa14c4b50c4a08d407384e3271f00d410d52cd8f2e12d440185f10f120c7ca1486fd0432002c1ce86250c423c2409f84e3239e251c0284d619ac212d4a458faf1ac24b347e9880326f61e5c2cb85992aa21ea40188733271d4b366b084b52916358425a8803063e3f4c2cb8599282a45f43cb92cd1e5d358625a8d6109b5576e09286409ac335847d7880326f61e5c3d49565271e1ccc01885992e0e3ac29c7d5651012202c2cc831703b24e3c8644d6190061e5cb55881b24d21c74a818d60ab7302f41974d619ac200c29cac21128820b5c0d082a49f5f200c3cb84b51f5e4e542f8839d0f124dc401c800b01da36d4a0a8642a72b3ebc40184b51fa605842a18597299a4e527d7c803299a1e5c25a8faf2b7217c4b3986210f5a204c27186ed0886528aadcd4cd2d5556d61ba8e24ab3f1cc4b9655998bf60f22a66c79710361eb2a25c5fb0f113ebe4018797096a0c7c7d785f10f121bf43d682191e125c343fd93532ba6166409280309f5f3ebc2cb85992b323ebc40185970b324e5662987970f5a1fec0188125251a4e3e32085fb2a013ebe4018faf26471c745994faf802a314c401920126f61e5c25a87ad10364c8c0918b0b001617ec71c8faea4eb01f45874fff9ffe4eea8c1ca710ca628aa677c4b50b2e1cb420e8fd70a9617fcb5f4c058ca627d2580c98f10b626f41608dfa95b73f4c2a4480395b6200c25a85ee9007200c40d938e95b7200c40d94c090cf14645bb480390061e5c580886692cf33bc2dc48038f2e219c9bd84b510063ac4404872f100f49d418b47d5a896533435d87d490071e5c43385970b3230142c7937b0f2e259c2cc80cf1aaa567c1788b63002a219c25a8807062e200c0ea81cf0be61e2434f86a5272a409c29f8035014d200e6aa879716c627bc9bd89db10ce4dec2cc83170f2e259ca0e8bdf03aa073c00a95b51006500c3cb87ad002a567c4b38867096a09440aa8119035e008c56d83a909c600fcab09499131222ec8c189bcab6b12d430093150f11567e4b3879710e9259e3cb886712ce2c06849950310be424ca81959f16022022acfc72d1641259e3cb937b2c9e219c3cb8967101a202c85f85992fb5259e3cb8b6326f6507425a88670f2e38b41e6959f0be6259cad2ce150015567e43384b52b3e522cb83559f896a1e5c716937b0b32201c18b81d512ca56567e9954f0d4125964b2957fac3a002a401c8670f2e49a49818717184a16642c78803306607cc01848038f2e219c612859924d256644338c250b1e4c0c4018c50aac346744ec47d5a1661f544df554f9fa6186435248678f2e219c9349560a59309acb3548678f2e55fc433873525922022433d57f0f2e553cabf937b0f2e12d4aca8867062e201c93a55958f2e2ccc4058599062d55feaca957f26061e5c392982b039e60ca99bc6a7266d32964c489bd194a0b043e9437b896a138ca51805106f65d3aacac4b52f0e163ca0b55918dea279a80dd01b2cfd55fe3cb9560a72b4e5498a821aaad744541515569896a5b4c3ee901b222a138aab0cb63271d)))) (q (q (q (ReplayFast.packedGroup 6 0x420457f94a3006a107c966800aa55b16642cb938702f145060bc8803096a4204bdd94a3082e4504b048acd2c6d45067508d1d93da1a264ec89bd2dce276a0bcc4dd096a05e42c78515171e150c3448d53005a1244a7485ce8d1305e4b1484dc846f274c54495c515463df20bcc80313da200c26e8237074605e434491411526200c26e83a3073e3474b459549096a348e3cd8543298a52cc6a99443062e2024af982e1067a08541244d1daa9212d42a285432906348a11bd1410d1205e4bb182372c12137425a92ad1a3a1df457485429a3b12d42a28d1d2dbd4ab63cd8a9b0be25e341bd95a4846f200c549879b2ec61a248a084dd02f2200c25a85430a8a5874b8390811b2a224c40687891086084c11b823b2c42002c1a88645078607dc9565763a2821a240bc8803096a1514b6f97631a3a1df4ba88a92aec712d42a183fb2102200c4c997072c3a5d8c3cd889310225d443c486f304764c1c3f086a7176225cc4a589e513b227a42ef87c50d05450640189ed09ba45041d1979193ca5b3e32e89eaac63043c0a9557f8be259ca8a0c1792e193476b9b80af10211a260bc8d1d2c6213741d18b0b096a150c2a290810d12191422196cf0216450268ec4dd2afe0e7c1ca8179100612d42a1943d084611c468e50a1adc64282b69c77d101955fe40196311526084425a91e90bfa17ecabf563182f25b4c26e83a3096a15145859630af0729ec32e8a66ada712d40bc854500ee150c5858803221e50f46a994b31a3b11b468e417982f25ab2344c4dd07462c94b39417989ba05e41d184b521021a24b04961d2da6528cbbbcb2515d15b4e25a81790d12084494495918be247a29b5d77713fd1a260bc84b509ba0e8c8408f850a921a2454d928993d6370632889e695371e6cbb44689896a05e426e83a30b32515c9b587fb0fee1a2454d97c10ca2274450c96e714052a6e62e935301c64a22344c5990b2e00c44f589e909ba05e49b587ff074655ac0ae84b521023e142a485990ff61fdca39928928ae0fec01f8a9b0d120864a3787890552176c54a973b12e622e44a595910d1a1dcc11589bc8d1312d40bc8a9b09ba0e8c840936b0fee51cc3ff956b0396074ca2b803f10062c941388dc1001b0034b9d46878d0e1a22006c97b110e2a540ac800d2ee155ae5fb956aa51317c49a99289268d348eb1b8d810dd6348c965417982f25ab640189ec82f316642cb8031100605e43998a92aaf3455cbc1556ba1023e14ab54c698f36224c634459f9cfe2ec44b98b9b0f964b620bcc5990b2e00c42cc859709ba200c25a81790b3e0854b0e804d2af20dfc1cf937109be01d41ef802525962a4c9ef89930c822f7c09292fd1cba210c5d88b5112e603cc49e861713c94b2eb1b901f2595167e40181791526137425a879b2466224c2cf561786ea3902219c439086616ca9eac125246617f431f4f3194fe177c536437b87860df20bcc17909ba12d41bd8f312a92137c1ef93d4aaf3176c8f48d56a7ab200c4f28a930cba1904092937a9e63200c4c980070b2e12d484094a30846110c79894012d5a504412e93d5176950464e8865d13954f565cd8e1b056e50429d5cb9b2cad3cc679890699ade1f821bdc17909ba200c25a837b072a552400584df07be34769ea8a9286f7165c26e8b6902f2200c25a908129460dec211800915261e6c68e4b6980420e7c88741798b32165c01885990b2e0c4c0bc821116d2455cbc1829f02de30ba5b4c803096a1374108839f2c3a2a4c4c3c89323d105e6401817915250cde4e789d11b8e27520bcc179062616642cb84dd10061e6c6ea8843066e261c21192f72f21261e42193df096a008c1cf90692af6002c10c807f17ee51bc0e981cb05520d1c0a98b69139e261c9d54b699cfe4f7c96c84db080613b43b98984866f12d41ca83c30bf6191c1be81d3066d05e60bc831309ba200c5b491e30fc22bc416e82df073e443c0028bf70232234c0e9827113ca054cabc41798626200c25a86e71b02585c108916517665b4c0bc807f0fee002c3c485fb15255dc64f1977113b5585e2cc859709ba5f74b0b842315e25e468be9790ac2f12d41cf84432c2e1522beec007072a443abedc30f0e5e203abebd027299552868cb85430a8a105c0388de129415f4e0898edcafa319744f24ff5908e3fd2be6c6a70d415f2e514866914e55f0e7e983a90d421114be15799af32279abe1c1cb0ec15f0650a89cd2dce27fabdfc65713b95ef62919550af77424c58157b5821a0552bd9c6510cae28b2bd7c2c113095eb64c497ab97a25ceabcec1f9021a056a663c47b198d5e6ea0093f72a6e26245e88bb12d72195c5058257138552f65388c7d14c9509654a8bb112e62e6c4f794bd152a2ec44b98b9b1cc61f3c3e58c77284a4fe2084c5f70212188abccc64b0cae289abb5c6512ed55e565d180250fc206b4311576390325d8abc9ca2f14ea19345354c97992e29c2bc8d78300155e2e3928030af0b01dc052946f16055e0e10b803102f22c8414f44dd90061374a79577ba3e62622bbbc9cd056e29dabb5c66914515cb64018a92a023360480856f78c064414ba48e30acf706c4c074f3190323cc2b30ca2f1506194c53a53ab9cfe4b643db89849faf01ec2a246878ede1a1a26ec4b52cc213742c78b8f1596465c6d080af07922f7c87e44dd89ba) (ReplayFast.packedGroup 6 0x9494d800a963f09c44c982f120c225cc5cd88b9231600fc053853f0d4a53640e986a7160a595c4f7498780ea3f0a301c081100612d468e41798096138a040c5990b2e4e1c006c1712e2e137425a800d010205e41d1839f189505e600681710102208c26e81792c1212d42a185451b2a180c96697070e3a261c1708c82930f126422196b70ece0fcc0fe80128c0713740b888232e2a0c34167807d10fe4cbc40783572b2e004c3918755231d02060bc800d09ba12d42a185450c06354c016802f130e552426f83ed163e020418b94c4810355246a9802d09ba0e7c1d1817110061e0404082752bde25d488240819aa600bc016808100ea506c081949e81030094040810d03f200148bd4b1faa9212d426e85431aa600bc1cf8d22930f200c25a84dd001a150c3018d5307462c7a301c4b502f200342a28543100605c4b8b961d2c12136c27686030e4a1c8c5919777130d180e0bc84b509b613b4b04800d0a86200c0b897170c065c1c408877d15d2261a301c1792c12587425a800d0a865ddc0068179096a200c3018b1fac264502301c4b50a8a01f458f84b50a8a01f410884dd2c3a150c0b888110f3600c4850860322ae004c24c96b707e5180e10896e3214207ccac5962122ad05e600684dd02e25c5c25a860307460e7c0bc8c4b8a86208ca598d530926312c3ae81fb0ddd05e640184dd001a12d430185431aa6264c9d583a302e25c5ca0e94c50f3605e29d5c00d09ba180c1d1880302e25c5c25a85431616354caf9899302f14e7e5d889e504ba49f2966c17110465b64b6f52ad94da451e3258a76a0c32ec4b5c8c890c96272a634c79b1c49180eb86800d89ba05c42cb8599001a00c43928c691e6a180c1cf937122fa554403a802503de451c7304693a73e192cb5a460398d23cd426e839f02e2165c2cc800d00621c949b8869300ea00940f7860310461d941f495509d0329ac53a864f136d180e0b885970b32003401884dd18d20e7c9b88075004a07bc34988032e2e0e8c79a87252aa2264c1f48e610eca1a9c0d287ff0fee077c301812513da38c6b9d92d9275625ca634c00d2c3a003463485970b3238c40184e579d022ec2718c17109ba1c940038005096a1a4c840804b29461ba421186290046126498b811498d30034b0e8c68992f19944d04c6982e2165c2cc800d00621c9400384b50d2631a441181f51b7e108cb684c698b2e00342cc80310d26200c4c981712e2e261a349c00702e25c5c26e807f22fa086418982a10846126422194851bf100365818693001a165c2cc84dd073e0e5400595792a92084c79a83a302e25c5c40193711c624414aa8949f204a09241f48103290a09d2349c69316052da638e86408d270034b04817109ba1a4c59286e917dd1a4e00696090b3203340b890810d26208c0fa830f06b209041ab4693801a200c4c981712e2e12d4349898793ca27b4b9d8973173627a44f789d90d625c8a349c211130e450211bd06113c9003658181710e4a003479a84dd073e0e8cb8b8237104607d4187876510161d7c1f487810dde57e4aa84237801a13741ca800b02e21c941d188032e2e264c634817993da27bcb9d897317361a2c64b400d9606165c0b884dd096a05e45928f9517de189484c967309da1a9c37490811f0a44542a48423001204540f9800d10460c3ca5c400d896a420401f880302e25c5c0069401293208dcb748a952a6a2612006c17103e63e1401f88032e2e0c4cbc282a304e2081c0e9800d14fa274c54495c515461a4a582c1531b5e077a349c7b71ef905e60b8859709ba200c25a910f16d2420488a809d0a92108c1ba81791a3a208c0fa830f21fd1a2e32589e482f312d42a483fb09b613b40b8872510065c5c189946f2ad62c143c0815d03a6208ca2289ed2e7625cc4a589e513de27a435887b70d1505c60b8858f09ba2e3c28a817900660f6a0bcc179096a05c42c7880309ba4004b418b8f232e2b2c34993f51b422a4a349c03100561cbc72b800b0c021a4a8a3c1b1035e336a0b8c80302e213741d192ad02f2451c26e81710746200c54985970b3200c439784dd096a1e6c2fc8aff006a137c1ef863ca28f200c26e81710746451c956ca9302f212d43cd8da10bf22b2c9fa90c8a28f200c26e817902e20e5476e83a315253b763938b0318d2002a595c41d0a8505c60b88179100612d456591970a86151420b8b2b2c1258740128e5716465c1c0058da1020e3b748a0c9e513da418632589e69caf00ac849808096575c340b8d2ad02f212d496681712c124204a518417004a5f4cb9646938042007c4bf86f1083e534a0b8cb03259a4ab425a90812946585c9178179082e107c26e81710efa1a4c595804b2fae0092595c00b236a451a349c171100a1fdc3be81790e5e4b3495684b52102528cb0b922f082e107c26e91410b32165c40191471656347402581f11cae00941ab81b1299505c60bc92ad096a4204a51841f02e217cc3c480350016039c312468994ee273483089fe82e305e439792cd255a12d484094a32c2e48bc20b841f09ba200c8a085990b2e451c595804b006a395c012878902e21a4c4f681ed29321a2418781df2d8a0aa4b87948384ba26f2595c4b521023e148878b2b00154b3695692cca317526454a89bd13b2462c4f74b2b803e2caca5452cd82f21c9c2fc879b096a)) (q (ReplayFast.packedGroup 6 0xb0c23e43d3955e200c13b800d02664d2410e817127862a3c39e857507a62a3cb9d43d3895225cc4b8897b17a22de45cd8c19126a4ff426e8f4b2936158490587b71aee42c43e585b3196e10cc1e986b908a24b5a557c00d02e22ee2401c171278600345478575155e0b9c37f880327ee5004bcd95f52ace53742b084a907721794b42890690072abc09987250b2e2054c1981f31dc2200a557c171026615d40068bb925d22abc53e8a5f14ea28bc54495c52cf215846dd90b0955f00340b88bb9155e31a654a90b6955f165c0998c69155e0034974857502e22ee4547897312e230649fe8ca109b92abe3be8aaf164932862ba84a929361edc6564c6982e25e4c006813325d205c42ba8bb9151e509454a95f529ba1a4c66596789773290437fca3b0cae28820b8c1710f3617c49c2800d0b2e166479783b1151e15d44ef8f6b2e9d05c63cd800d026615d40b893490dfe31ac9198b0113ca2a3c4ef8bb914be286c5448ed914092ee63928bb913de19944d689a51db2268a5dcd5db07621e3c7a58911165b2e6cb7589ee96031c94189807f17ee2f1c0e5915709321d84221917c8dff165cb3641718f3604cc2cb800d02e231ac9198aaf16021bfc547949913b227949c295630f8a177c25488fd2e4e27b2580c79b18d607cc0928b0104e2054a580c7251b5e04640ef81af0ffe1d7a557c007062601fc10c90e91ad651ba0b8c00d0266165cacc81711007003437f8803293256745578a6b1396284c55dc2ab20dd2abe3e2944f0bbe41dc4f64803940a27f433189f48dff29042cfca390cca26a20b8c79b062643a454781712b3a56a44f287b70d622c042b0859f291d05c65208a3d141a28e44e28a4304ae1edc35897ae826727ac0998171129a00342ba8133053205c42cb815f0dfe200c75c89df155e1ccc3cb826b10ea4f5440984bd042a4f7c144803d007e276c4f189ef0562440a557c79713f627cc4fe8661017e268cc1e881310e91bfe4ef86ff13b105c6006815f0e661e5c2cb85f11d9a05c431f8125024e3c24a0a83df04de34524a6d57713c91bfe4ed949913c626f437f921d126f204c4f746ffa5fa0bec7454171801a057c3998797053216642cb85f102e23b3486495dd282a4bf425d8d590c42204c59f89472a7d04ce2cc800d026624dc5578a8314ea0b9c189853d1526194c32a894d145e26dc3be87f70222188c31292f107421bfa4a6c2110f1225345924aaf926e4a224a6c07f17ee2ecc42192e0926f27b4099874393d61ccc3cd85990b2e19a4335865d13ca05c4acc89a682e317c49a981271e5e2bdc1e19360826727b44f5800d0e864f0c0998a9d16622a943288a151e4a27fa099c00d0aea05c41e8874315264f0c54783130a7a2a74552865114b2285461e84a912e625c44bd8b791736306449a957314ee4bc43fb81331e9612a40da947316b60efc1ae835f0016133c03f821915751d0e4f687430e661e6c0068a8f0b32165c2ba878f126e4d4c2f881251e5e395c1d88120926f1e3c399879b282224dc52e93cd14f628645348a03187a177cb4a8970926f1e3c32e866b1472299c52b89fd142626bc61e84a9024a25c484f96948e8705c40068a8f0aea2abc49b8a7d1506297c7118a8314d61aa40068a411436274c18987330f360f444db93d5024a01fc10c8bf722fa51bc0ae88d307f60aa45828251177202fc46c8933129a16e419a87430d0d2abe189853d0f3616642cb92a524660864ac849378f1e0c4c399879b02e2003454785990b2e15d4a0892a524662fdc24681d30c820ec449b8a5d143243046658c3c926f1e3c32e8aaf1472284c7b58c3c82e300340b889370ede0b9a58fca2d07a643024c3d5c1147d25963ee90110fb124de39985970f36166449b959912ca17c431e94151e1125962cb8803ab32314a0b8c1710e6653ca0b8c1710f3653ca3b7d7b32f9505c63b781708a7b1e1c29e8b2c8edf0c4c2cb876f000e2fdc1e481d30c811dbe2cb8599126e5664189880b1086002c4498c69282a328462944dd94b228dcb3c8a24868b32dc51b4171a9e25982090c97118320d12006c4dd02e200342c78821226102063cd85f92425003625a800d010205c438b94a102422b2c01846938d262ec2090d6ad09ba0484040800d0c060e8c11b4603805600bc3cd8da10bf24322090c00d212600ac25a96dd010300342cb8599024202021f5c1fb0ebd0486018817110461374b1e8717096a07d41878d230eca43fc84083e909bd0206581800d2126020440184dd02e258f438b9717096a264c0908d23003e013cb0484df06fe0e8c1f4875d0eca357c35381cf04ea202c70f89ef0f020aa48a980f313da5cec72e898512e61dbc3dd893d0c2e27f2090c4b50102137400681712c7a1c5c3fb8e2d02420e540058215009a137ca7e8de1004a07bc7304121896a38b484984dd09c658744b294a32466585a040cb0302e2003438b84dd2c7a200c58f8d232e2e02041788603072a0e8c2cc8993019e09c44c38edd001659943538e311abe07cc09083eb02b138c67188e809a47378401281ef0ebd347698086a498971d640e5869e963f5ab42cc84dd02e200343018395019e5c5c04082f118961ffc1d188030e2e34744c38edd0016180458f4d1d89ba05c40068603074658f46f080252996320e2fc8236989758f43ac81ef2cca) (ReplayFast.packedGroup 6 0x4141024b05926e2a4a581c725102a5d02557d22f26952aae1568adc926f003c94381d91a3e1ccc3cd8693a6a61666bc889ec8b2f17c4797405d8e2e4022007cb0302e246a42cc800d0aea0174849800f02be165c875881f02e227644ed8c1f13c5166602e800f001a057c2cb893721d5165e006815f0bf21e5c2cc85972191162e32889fe8267194453b400f95560174849800d02660b9c0078ea1061e2a3c397857513c64ac441181f50b1636fc3af876505ee11ec128869312f624d48a485b295570174849800d02660b9c54e800d00ba424c007813314760b9c2c58bb8826727b402e85f90f3600345478133176244bc72e413382661e3c02e85f9001e00347508a8f0e5e424c2ba897312e22e6c60c8f4b076243f40e9869f0d4e27644f189ef0ac25c7a099c05d001e59ac3cd800d026628fa130c5611941003e006805d2126003c173826113be276c4ec8aab12e62e6c3fbc9ef2a862ea2130c05d2e06017400782610be62a4a130c05d2126003400782e7151e1cbc2cc859715261b3cb0d97e129521f6455280f315ee1fdc3c484ad040e0aa454a8bb70451003e0068a8f001e27b402e8aaf07621e6c2fc92170aea1e3c1308f6b15422ec2557c79b171509863cd97030bf2485c3979093001a283452189f713520ac43dd8261130a1a9c34f81d3239d1d0e8ce89f6801f003c4f6453d8bf244ba007c05d0bf21e6c0068a8f0e5e003c897848d0c7e395c3528127083e581a007c9eb12e230643c7805d0bf21e6c0068a8f0b32165c2ba866b1e5e44bc00741338bf219ac89789a880bb0034099805d02be207c9f1405d82660c3c2cb8575001a149429e93c300ba29d41738aaf0e861c9441181f5181236fc3af878125ee57e4ac196988e8729f454487b71482297c5478a8327461aac8bf86531312262c489894f1e9638cc32483bd169d01760068a8f02660c3c2ba805d18b61c9441181f51b7e1d7c3b286a708f60bdc1288bb112f61d0c49a8a5b2ace16ca17bc35306b24bdc17081b101460bda3a1c9ef0f6e278c4b9897b173624d43e685b905523c4a02ec53d2786003454781330aea1d0c5828b1f14ba29ecaa08a8514e62a4c32c89b5196e24c44b985b500ba42da65bc4a916f22e6c8548cb7216200fc154822326e62a9258fcb1f0ca229c2650c97312f62de47f44b1f8ca2296453b94dd1fd645fa582c1330a7a6072557c8191bed1d0e0068a9c8a7b27b40b8853d001a04cc399966b0f362a3c1878aaf216e09443a18b0526a6049473f4b05a822483c5828f0326f52c160f8812516092abe3c784a9026644a4a00966b0f3616642cb857512e625c460c8f4b07623cbc2ed88fd0e865262401c65d147114f60068133225259ac3cd8a8f061e16642cb85750a7a05c44018a7d1506297c54486ab0f6e15843e58989131a34d449a8cb719a600fc51792a52caa48ca401c17102660c3c29e87332cd61e6c2cc8597100642dc12892a5155e48cc5fb807f03a6072c5649353160a39fa557d59918a639fc108959090071e3c0b8800d026644a4399966b0f362a3c187857512e230647a583b11c9e200c91990850c81200e54788031f5e29ea401c97b126a1e3c4b88c1912e62e6c5bc83d313de15849058cfb163d0f4e52e8669144905c600689de8267165c00681330e4a05c40af87973056206c0ec81cf1a321904c1983e318c105c60b8800d07a60b9c9e18a8f0aea14944018aaf2e7650044b9897b1ed62e6c49a951d1942296c50b8a011db229fa650c3bb16f22e6c25485e511fa328467885611a9533c60da9757140d328650889fb14c25b54485820d236215a4aeb4aafa80228dc51e93cb141a28ec4fb8a4319e20ac44b9897117a22e6c4618c191aee467435c86b710d2328447e84eb041a2aba650c88b0ef2329c0b48f3696031584a9b480382e200341e982e702662a3c9a48a95176227a4006813302e24f0c1e982e7102a4d2440184a912e22c047708ca0999727ccb4a89c0994312a44de85e52d2a192c4fe4b0192e627344ff82090f8a3b84c0548039476192c7708a3887a70f4c1e88171278604cc0068a8f0e7a06d42ba92e9100629f452f8a1b14ea290454485e50ac212a43db8ca113a62c0453592b91312263469a8913126a3a4c7a585b3077a2b42650c56114ea4f0c63b898912265d54add8f4a98d3095cbbd8c769007003409992e907a605c49e18a8f0aea200c580973b185e06d44b9897112f62e6c60c89351e964ab463483bd1942192c5334ca197362de43db864b1426295c9cb91b1241642c421982c315bd31a6a6e94bc985f28ec5dcc64b14712c0658085990b2e2c9484c8c9b2af230ba401c00d02664ba40b893c3151e1cf42ba880318d200342ba81330e7a2a3c0b893c325d2200c1e983d1036a25cc4b8897b16f2306449a8f4b13c62ee42b0920b0b6610ccb194bb982664ba44f74803946e28f49e58a0d1476271452182c104ae30f43db898512e625c44be8bd10d721adc45c8c1910b635dc43888691166200c43d84eb04162abe1dd884490071de4653822901ea5bca1e9c00d0aea05c4099880326920f4c17386ff08a22abc32b8a0b13ea3b645184aaf942a29dc76c89fe88a3296432b8a2487a700340998803269205c454781b50aea2abc1e98a7d14be286c53a8a2f15121584b3c87b71222244c5cd89330f9e))) (q (q (ReplayFast.packedGroup 6 0x177c3414937801a087c0af800f10262f9449b4acb8fb21f74b3d93d8953f276c4f589e51d1626f443a957695371b743b04803900628fa42fc123239d1f164f489e50f8a458c4f5421f93da003c10f885f15363284565872d0cea2cac40490bf06820cf420e800d151e27bc54f85f312c637d435286a722022d9494c815322aa39fc5d8862512e60dfc5bc8b9b27d6482c4ef4a9f843e217c650800f15962a7c3968b2b1012208c5494b2b8efe2caa54fc21f10be328420e872d0f362a7a565d41d217e1dfc5654ca18cea3284b7f821f1942003c33a8d4f19d24ac26b5cff12c2245326a7d6ff1b41328610f8ca1001a2a6c42f8a8f001a277c2f989ef13b21eec6b589e29943328411b4ce9904653b2650c00d1536217c10f8a8f0cea003c6d080310622328260fc0eb02512a7e2fc89630d4a2d9431f4a9b843e217c0068a8f1536515cb0d97e129322a540798bb112e622e425682a91eb52a6e10f97032f21217e10f932510be0c5449b485f843e217c3bf8acb001e087cb2e89378cea00c242fc00f043e597433a885e8baf5da462e810b2815087e4f6821f1536175c49b8675256205c44f7823713d212a43c789e70bca19644f189a113b22a7c81a89bc96eb038c0974a9f83fa099c5ba9155025d2a6e006800f151e175c49b821f13be0c345858675153e353c54d89eb10462034407877d0efe1c8ca0b8ce9183e1882674c30d1046203c379880d0f021dfc0068e63059e2b2414f807719d25572731c56109521e3c6ab939f12e62de48bb8e63173623f476587cf0446273a765d5df13c92a6e1868675001e2a6c52e4d4f843e1cf49584a9f861a19d40078a770ca22a1454dc823101a203c391803100fa5f1210fc00f126e3a644f5800d151e175c00789371d3205c4765821f153e278cbe88d4f04a227a42f884a90ac245fc69c898906fe34d48bb803f153655fc98d86210dda2bdc0b0971a9a9f2a3c5d8897317362c8e8bf89e8953f003c74c89e30ac2518c4c48d350ac20034254973e843f3b2c0b8800f126e3a643cd800d0bae2a3c33a8d4f0e62087c1678211153e00c210fc00f1d3219d410f85f1164634da10fd3df13c65e0c2b0878f0f6e1f2c4c48d3517a245dc5d889e52822177c10f92409d97175c4f74e998f361c7441188088c1318244d44937926e27b2740c6591359393e2fe896e926f00342eb8937151e328665089ee9c4704443144ca1aa86328254fc07d062a0a8249bc937001a2a3c2eb800f02e208dc4f789e313d21edc54f8d6b995a2c964b9973a953f2c2c5924937953e00342eb8a8f0cea003c3cd8d6b2b3e27ac38e8811062e40b471189371c6317c469b4e238f362ec4ad9878315ee18fc0918aa09ad71e6c0078d6b0e3a204418a800d0bae19d40b880311c7238c49a38e23152a42dc4b989ef1cc64f22718c6750e3a1e6c0078811062a00c471c89e50cca268465b97129c4717c43cd800d2b562d2c70fc10b15ed2a7e6e085d70e7a210c0068a8f001e1e6c4068d6b2fa227a44ed89e30cea0c5c00689df1c3e2ec41288a95153e45545bd8af72885387e4b98b9b22fe27ba6b5c5d71086003c3cd88090cea540c62145d79ad6175c62d89ea8baf175c6b594570e7a2a4a6ddc1a1030535ae4f689e91ad6175c0b88dbb13ce27ac4ec85e526921f14705ca95293241da6ddcd6b25d227aa6b5c5d71b81352e03e83152f8a20422ebc675001e1e6c2eb8819101a2f94b7f4d23855608243e282fd02ce3dc47654b278cba27f22ebc00f1a3e27ac4f6800f0cea175c3cd959f164e00c4007879b2b3e352c5fd85f1175a348c69b4d4b8be234dc0388ba320d25e52691c07117452c9e0078d1f0b312c163cd96f90f06344c57b45d7801e347c3cd8675001a2c9c18a8b0525e21ff49a385d713da2fec4f54cf18cd219ac4d34bfb8cd62682582cb27062a19d4621800f1a3e27ac0078d1f164e0c546918cf10f3619d4007800d0062484c71c83c5196e1e0c5828bfa9a47003c68f95ea996f17f40918db4964f2c9c3c3879b001e204433a8cb7188533c67118f03136d32de03e82a105be49d2593c79b001e204439886751f8a00c233ac00f001a19d40af928703b232dc3018b26996f00340af87330f2e1e0c31f4b27805e003433a815f0e66003c94381d90f2e00ac14c93531a7a2ccc9ef81cf061e0bec2a2806527ae32dc86486410f0a17f44ec89db13c627bcb758f0f131e26f442d8e0b164e09444b74cb780561ccc943830f2e212ede1588f62960b0bcc917926a8ceb27b40068675151e003c5db89df160a5c544f789e30ac232864ec973b12e62e6cb9e4b05960a4ac2604cba913b12ede582800f21260c4c5db872510221df43bf8c09046d307e37480772f8930260178e990a8601dc5fbcd5315d12ede5829288965b2d340878024960b003433a8a8f001e1e6c94392010e660c3c0ec93530c065d3c49bcb2d12e519d6006800f126e2c0c33a8b0505ce2edca2b8bb9963e28525dbc937001e2c0c5494b05801e24dc5818675160a285450d8b1f8ca22862582c31310320b544068781214119d64f5800d126e19d46e082e68ceb27b41899093064224dc017800f160a2c7c0eb8bf7164a2edc33a97b2976f29cc334867514512c7e9788313005e20443be877f0f022c2c85082df0fae0b74b719585256e189c00580e32bd2) (ReplayFast.packedGroup 6 0x2a414c858f02be419c40e8733100d02a64f680a9001e163c0b882890e5a2cac4044289815205c4144800f0b1e1f54bed976513d51f5605481710512003c2c7825327a200344f5871710122334407877d2e0a19d4b998317039e1d9424e97988ceb1b34632875e867f5dcc05a42918226188a144c0a902e2003c2c78dc104a71e6c6994171815205c40078825005e4c94016858f16560c5c85f4171801e2084944800f104227ac054800f1042209440b800d27a2163c6d082fb0bf21c9c4f789db13b2277c158817112e625f45cd8fcd10b64674a4c934f0d4e1aec5d689e482e3209498390b6815327b4007858f052202a40b882530e460cfc4074253852202a4ab2928882e319d4007858f052202a4ab296ef251102a64f48aff04a60a443ea8289001e163c49b877f00621df44ed817106225d8406396d90de6279c2f28a9f04a20d643aa80a8953f003c2c790b712e6252caef8b03153d2bfe3ea800f04a61e6c49bc9db225600c23eac2890cea0a4412987d5001a003c2c783212512277c27989370de62bfc406877d0efe2764592800f0b1e2e6caef919d16072794353862129c2150a57fc00d0f920c844ef84f3280240b44ec89e7056217947058aff0f062bdc581930713092c0e35387c51cb52bfe007858f0a8924de007858f06422334403880e8fab0a24148867502e2003c2c7879b10121c74279832113d64c1c3ea467584a60a4449b8675006227ac007858f092a49a4391875d0eca1dfc0d585d50a86151404d970a95971adc35c886c953f1edc007858f2bc524de6e08675126d0a464f48291001e20944ed42918522003c41089ea85230a2414882630a021f5635587c9280245a44c247358d7a41f2349c4f315390a46007882113d63704148800d29290a464f4800f052220943498aa104a600b4a1d95d30f3632da349c291001e20844f58253051200b4a1d95d3001e20944ed800d176225cc5cd8dc70552085c398800f0f3600b441295710cba26f44f2934702164d649734291801e2084129858f05221cd46a580308523094c018800f104201f42c78b0b112627ac32e869313c90a26144829113dd19d6007858f00fa5f14a8142918faa19d4129800f0b1e2a7c148974b20aa00c2148c7d504a600c4007858f0cea2034ba1847127820a443ee4a9f8faa094c49bd56500611f56007858f0cea203405793d9165258523e2c10b0c451a4e007858f1a6d094e4f6800d001e163c12986930faa1ccc3e289df126e5c544f549379c8a4a24392880f039e1d7c35384f32e7625cc5cd89db233627623e2c2530f891f564f68253001e163c189880f0e4a27ac3e2c00f0b1e1ccc6e046938d261f144f747338f361ccc40447c5801e163cba18b030e665d2a349c253001e163c189880d13de19d63bf800f0b1e35f22ebc0ff046110d62f8936084a727b4129800f10424a22144c00f102e27ba129c00f1042163c3cd8733250e0764349421f89da3462007c00d043e057c12985f90f2e1c9c144863f001e202440f8937053219d421a812901d6038c34f8c5d0d4e0dfc2eb8a0d142228744f9920b17d2242a2ebc21f05121e5c006815f04a61c9c14c85f90c7e19d421a812901c631741bf80eb0d3e1a9c8f38aff094e24dc4ef89ef2736277c75c84cb1a6a2624ab04435801a087c0af82530e4e0a640078da1232e19d43cb8809103e0c5c2fc863f024650fa144c00d043e0a6433a800f02be094c6d087970e4e202440f893726460c5c816919705f617e431f93d90a8a5b5c20b8787097a03ac071869f0de2007c0d891990532276c4f795430faa27ba129c00d126e5514006821f02be24dc00793232c1e003c10f800d02be19d41448a9f086a2b2c97789db001a087c0af8937001e4c8c1448a9f0cea10d456587c50f0e1e5c57b8b47160a1bcc25392ef053250044ef89ef0f9626244c5898f1176256c42d89d90562094c2eb8eb913d638748ca837f1a71094ea4c89eb0562278c4f489a1137a094c0f48ec51a463d9c7328748968f17c40918105236a188c0788449034a1bb2582c00f043e00340af93230cea0a2454f8acb0f2e24dcbb493d910212b2e2f8879724262d1c2cb4a9f801e087c006815f264610d4006821f02be0a243cb87c5097612f475647c5801a087c0af8797126e0a24bb4800f0a8510d63cb800d0532057cab2881f2b3d0a2610f8acb25de1e5c006829902be003c1448eb110120bec3cb871d13c627ac4ef8435153e554a21ac7970f5a09444ed887529323da44ec4289926e0034aa2800d043e0a6449b8acb25de206c4ed87c50f0e129c58287fd17ca003c4ef8ca51d72278c6a782890f52452c4f795331312263469a893509960dfc21a4ca5801a087c14c893710362b2c9778ca49a9f00b49c947c5926e0034aa2821f1036003c0068937245a2c145f28acb25de0a640af87c50a8a01ec449800b167e084c652d3df280227bc6528d35279e58aa3e2c6f310360f0c2fd837d07f62764b60898b129e1f12582c21f001a057c40d8acb001e2c14ae14c4386ea0f225f2c21f10365aaa565cacb043e00340af8675001e2f940184acb9596087c00682990cea207c18b4acb843e1e5c006815f0cea003c6218810926f003410f815f001e204c69e8eb117ca1c9c49b80af1c6224dc006821f02be003c69e872710263ac468f8aca9943)) (q (ReplayFast.packedGroup 6 0x42d42a8879913c212d426f84db1ff2013400585fb219d3fe625a823984264ec2119c79916be2bd442597a3046608e44f789e31b0a27c44ed855119b626844f088930afe12d47fc86fd13b108e642585190f3204ec11c80090bf612dc828836d23f53836ade8a1e847308e43c185fd022e008c1d48e0c84731c048de80e3034e06bc6ba90508467212c28c813b0f3208cc3d490bf048a08e40d6896f1c9e46f40048700a17f212c09d82330f5225d44498799109608cc3d4813b12ea42fc11d84d50f1142fe125935d0f0e084c271905106da002a119c84b0a322bd409d879916be1eb41208233218242fc88686190012433e1b69050a17f42fc011977f2f7143064258af52f4642044f18fbb13dd42fea3284452f7245e46d681fe90972bd43fb800d1036212c78950b987162772716c7990bf238b4971800a9def3bdc26547f78fee0a6409d92bb25422bd4789879916be364473b90b513b640a605f8eb90b6a24bc5b88931173624cc69a89e513be27c44f78bbd1d2640a4b138be68fef5e8c3cc8b5f15ea1fdc85acaf513c51fdea8f89f127d22f9c4ca8b9b13b21fdc4ed50b18afe2f9c5b08f4aa14316147a55095aa1e00346c8509393ca41f62ef89e8a0cf276c8b489eea0c30a9414f80af2129413e17d829f2a3d3cce72d89ee9de3155caf34d1b8936519257ac79910661eac28d887502761f464f2829d9342199c4ee423588fe1faa09dc7990be208d4004810b1afe04ec9ad874b0f560a7428d851716950a763cc813b26b61c7411a85f1021635fc3a58d850f561b6437986db0d4e084c312888316be278c14e89f113de15fc6c29049132a2e6c8e389de853b13644f8824d288254c41548995133a2e6c42d8db31a3504ee1d8829d106604ea14ec5f1046a042c312821311061e64635800916be1eac1ef931d07921c7c99a413b846a042c6bf86db0d8e1b64353915504a217c45a682130f3231ac0048b5f10361ea43a593a726a603ac2f888831b0a04ec02789f109be0934a2084b51ede0aa473a8995133a2e6c42d89e31a363eec3e8413b8be21e645a5934713e2278c75c8d851de204ec0378e77053a0bec57a87ee9de33ae484989db216a27ba11acef1209e0db45bd8799046a17c4310874b26a604a401586e918ba209c40d8383274e0ec485890a110662d7c85c8d1504a208fc12193ff019e419c02b90611e6627ba830d06104693cce4ef85611e65419e77c8d8513e2029c032907ca09f17c43cc935b20ce413a85cc23510661e6477890b1214214726c8c4a91b2142c61cb83c316f6413a850cef10be2326c7c4839d096e348401242359de217c43cc88750f5a413c1b6837718ba08d459f507d93c2161425784eb1222237c29a89df0aae27ba82aca1d0aae2832778c5f10f32002c10a888320aa1eac82790a10a32146c1ef8ef120f9428698e83c9211604a46da507d8f3217c400582151106415482787ad04a21eac64d8b5f0a3a426401283df078a0f8c1c18c5d047e422c018812900da473c83e84bd2ba23c4c799508b9b5a3182827c5f1209d41562f88799001608544418c9b21161ba401286210742111482a871f0e420f24902508b8be21e6400582151106422c827d04f26b5427e05f8a0c9a3726e450e8d1b140d422e41988270be21e640058e15042a1e2425e881b254600ec01b84a716be422c06780a705b23c4c73b85f11d72277c4f88d8513de468c73a508b8be21e640058e15042a1e2425e803b110600b401583c90252422a849c9f7238a281a845c8330f32209c789881b0be2326c5af863f0e2a1d2c6bf862107be3454128823f2ba23cca842c02f03fd3cce4f189db13e227bc79989d8853b0b6414e507d842a01b4a135069872e1472833c8750e962eb2830c83313c5415631f87611b5a04a281dc26b1dd6092481ac04d001540b69508a8d2f2e1faa808d1ed29ea3df2804cf2d24560a827fdcc711fe3267442d8ed498e327a44f589db13b21bdc6384fe995e22bbc1504ed59daa278a7e6d46f06393b564de89db1daa27627e1d4c300493ebe28b903a9ee3044c0124f6bb0262a2a7b4c0f304613d9e2ab8ffa9ec720d43d540bb8aa602ea7add1350fc20b944204f139b86294c530854d14853bde77a8ef69e1f2dac10586c50bda23f2759c2c11d653c0e3cc87ac9dbb0f7c1e44ecb86ea3b167b084229d172d94ae34e63948a543c2674e45a77e38c648990c10cba433a705c3c3072e0fca6c5c0251746362a6fac7850f0e0df26a7d79d004916762ce800d0b4105460a880249a7312a469c84cc9a9704940f8815889170f1424583f29a73370c2a68a529a670b849aa80249a471f6422385d8994b042c64fc4b70972002a632c2691cbd30d628c92c097d320a43ec4be58f32327a5a3c211049245640278c34964b2b5c2674b058fba1d2c3f04b038f324d4a57fce75184e54e254fc557211524de4ec91eb1379201e07687810f0e1e146da863f0e561a3c0b080308ff728148f689d28fab1fecb9a4733a32243dc0528ba28b1f136404e8f85159a5e9a144c4f3141905c685b89de815342e44cb400f93e200360b880a9001e163c40e800d02be559439994c682e30034054815f001e2074ab2858f0e660a64c0a9067205a38c400780a9001a163c40e815f0f2e55949918171097612f43d5851b156a314a0b8c00f001a) (q (ReplayFast.packedGroup 6 0x452c3d4802309c259441d480791ffe00bc18e429b8d2a1fc417d9275122a204c41484bf007e0a6a34ac083000a0b6c58e84ad0d292c7604180731746478a3d2c997122653aa34ac21105b60a94ae881a523c512fe041800504220b6c87d8023259503a693a882b097e03a44ed44bf810649d410882db097d03a616d821124ea20a440989151cee27c434a82492ee62f1c17d80e88d2b49d441488130106245473b869513e2001c3d289e701d20bec21a803b17651a5693a88291026245404182db25361fc417d869513e124560418007000a49d44098293096a2c2c8be961d122a3cd23f8c083000a084416d8bb30066564c87d46959cee03a410884bf8972013412487a909bd03a675c89e313c243344cd893513be15346664083a4ea204c414821105b6020c0748249007e5dcc5e382fb05320a6e75c89e313e2277c4f0854d18224332074d2750536020c14c91e3104e204c415821105b609ac8a587a90f4a03a412691992ee6008400f8d81054a51bc34a869102fe04a43c4863f00160dc48118c5281d3084416d81af23ca045c8b282a520c21fc400480e9015e00846c0831d0d4a00bc210429ba4ea084416d84bf04921ea414d44bfa3c61b9436782db0422020c14c92752ee6574400497810f4a12fc58e429b85b6084414d801323c649d4413824921561e94085861f0c36002c3c48377220a0fd419d4083a3c649d416d808317461b8c0278b4721561ea43f9c61f09c9020e3f991e324ea209c10882db223a4a948e68083004a1bac027817f21f5020e22484472cfe020c39c51cda4ea478c41391cd0dd61124b3f808318a5473656686d5009e4732952d275104e20ac469821105b61ea428c8247168e005407291e50daa060c0e98158a23b49d43f991e3104e204c415882904220b6c8b282a5015e4a941248b47223a110c25a854327fe0c72955ca7314b2300451452a584220a94057914b0f521e94830831d26ee00bc49492a30f0612dc25a863f22d6447488684e4a547136c26f84490c891fce8f19275104e204c415882904220b6c011801f034a1b949648b4722ca0a943f880130f521e9403e84b52cfe0c743c49179005e224c7ff47f184220b6c95147698fe61da43f852a3a5f64592041c21105b609ac77594c304922d1c026804f0daa3c2c041802b015e060c8b2529b9056276a943c4b7001549d616d87dca4d71aec6d252698af639f26d9c6b9058e36ca930c56924671adc6a1522f8866132a803c515200d3b263e18ec8a43b03dc25988fca42f06ac101520f895e161489c84eb06ca102a905c78f04ae065a05cc0b90375067e0cf815496ff15342558b7ea3371e1c8cd52058be21e6c3214d03895e1efc2c28d02a3f702943ee51c58aae468a8dec5191ec546ae61a8bc2a3370c34150518fa32206c487b4cb58db232d28c5cb73189945ee27c8bb0a2d346ac299514d896217ac47e514984d608e25bacb7502b5111622285d4a28329142b08a8c9acf422c6d687211acd21be3df886f0fd544ce15490a6a25308041a851058f3217c47669103a556190a34ac78522ae510432282a528de1a5499d50d18222187c39c50cf8f021df413392c2a1831e043bf804f22653e1e8b58e710b9d11d63cc851b093a20cc7c390d1005e09a48a5933508ea0fda85fc8370a36131a85ac4b720770e742714ff98f723fe2814c57f0aee3fe64f88ff7801a27825f2c9e713e2360c37d857b0f7e1faa555c51707b525d64ed89bd13be13d478f804513b2429414c89e084672bd44f18975046615d499189f084671e645af89db09f625d411c826b04662bd43cc8b5f017e16d44988b9b175227c44ec881b0e3a563c7fc880a92eb04ec85a857f13ca42d43f287f70f6a08cc3cc8b5f1b0a276c05f84fb0b6a24c44978b9b16e231f43f787eb1cea27a417d86f3042217e473588e79c525692442c2a919cd0abe1578aaa84732bd4a66823911ce278a11ccaf513c61e645af89db02762bd411994cd17ca08e44f793cf13e21ed4814423995ea278ca6688e717ca53344f789f10f322d7c11994cd1a2a13b46c28239301a1ed4119813b0f322d7c498892f17362dc473a89e5042231f43e789e9055238a481d42399a2a1e645f294cd04662bd409d8b5f12ea08e44f889e309da27846c28e77095e276c442891309d60ec46838d8520921bcc449863c910b24cc66642398f322f94a66823315ea04ec5af88851fee1bcc38a93a7047217ec59d82112a3e36144f887ed2d762652828cd850afe494a11cc4b512ea08e27fbc4b512ea3fdc11cc23900153fde25a8799001217ec712863f06da0f1cb048ff70b3a2cec108945c9fef00ac0944885827625d478c8799110a32a6ada873f1ec24982442c13b1e323f4c1fd8d150f322f94a668af516be1bcc38a8ca9110a38b601f908099533c647164885910a27c259dc4b5167d22162768793294a265c4ca899d110a252c42d952b19522cec52b8a13135e3fdc4fe4ca99372298450e8ca91461396672c8a8c90971e0c25d84bd0016048c380423384661acc6c2879904d62f9457a813b16be278c4ed89f113de15fcaa1855110ce278425a8e2d13b2492c353884b1e6538b625a8211167e224cb0e8fd322f9212e8618e2c84672bd4bd1823313de212c4f14ff996664cd418a84690b39212e0068fba84675e8c4f7884b0466) (ReplayFast.packedGroup 6 0x12e425b800b09fe042c2158a2ea6471404a7c84ed1f2a59ba962c6230c42044c1d28024a223013c26f5107806204a4abe4eeb82363cba637c787222107de3cc91071dd607dc63790698bf2110c94992c498df441c77582670f321ec45cb88370bf20134637844920d21e1c10a800b257b0dec28e50698da2008c0108eeb0bf243ec029803725c531be8838eeb0f322e5c41b853d019a013413392bd20d2091c63781af0de141a63cc87b1042a002c029801f0de241a45bd52658f962a320fbc799172e207c29e85f9009a0a4c57b92e30f12002c91081f6a20f17e4066804d04ce1a9c17182e1059e110c883953f167e12f4bcf8af6a20f1e645cb82cf0552099c3d884ed106e207c7898e7713de36446c290311312244c88383b10c7a1bcc67389f0a20f36142755053a0a650d45205053a86a59f2818cdfd0f9932ae85285571955397e3c082469c8b0c2c14f4e31a5320754b204c498c7a5ce4a2d45998c7e36d439b40cd97e620bc7e180cd219e1662418c9e10c6b15344f140cd9f860334367882f0b3107de2fc80311ab240c2066c0cd106220bc40c8fc305ca013413386a703ee518401f8635130f17c4961463596f604443c293130c6a0e5ca0a945a8c6b1e1c3c2940529f23d8408d83c70a8618f46fa8e771b221bcc1bf8397002a056c0f089f11c6e265c4cc8d3512b6133c4f589870e9107de6c097a10dd50336224844303ee03343c28787220e4c4a066c1f70daa32dc371844708920084418804d1f86147c417881905ca099c62482472ee63c2c06695eb02960fe20fbc04d1f861b8c36a84470886112401180211062147c40c940529f220bc172826703ee0fe41f883b107864c4c62482472ee6014c0818141029600dc7188f0b0f121524a0381870c6a39dc4f681df05f639144f84e31a80a53e401881611cee27b471889971c6e0bde4f2865d150d07de7e195ea809b099c0fb823d0892110c223804d05ee0b941238103001617ec25b837b06fa00541e38d4b0062397c8c28fc38f323a7e4158b969cbf20c4063926506a9371637b8a8285ef07dc11e8449009a2dec13382f70246040c2fe80f118661b9c3488dc50efe18fa6e2d28d09b657ac0ab83e70c8130ce0fe8152809b013425c84e285ef0bdc0fb823d08922dec2218267001617ec25b837b264a091400a8c3320a657aa619c2670f3237145cb4b878f9a27ba17bc1f704ce0924123804d0206002c0fb85fb096e2cfc0fb84b7047a11245bd8267088617ec1bd84db06fa00546a583c700620bdcaf543fd96e23a7a17bc2670472596c291423d84ce397c1708fc283ef099c109821500160ff40fb82f7073a11248128d33047a30ca17bc1f707fa0854109878500161e1c1338b7b0dce07f417b844306f6138c11e969685ef07dc1fe8b7b0dce07f48128781042a084c3c2800b0f0e099c17080252f3a00541e1837b0c7a35643a582f683ef0ff43c0821504261e14005878704ce316c5c3933b16f64c8c37581af03ed4c8e3c3878508860dec99141f78dd607dc0ad8153002a04941e1837b0c7a3d8439b800d08494cee133839d0892360437581af18654c8e3c38bf310624612066c02d288e0d441a9883101990bde1ad80ab05ed3a7e86689e087fb3a7c11e82130f021e1c027804d0bf2099c0058c3307fa00940fb815b002a0f0c1bd92c58d1e18f2619c449072a009400a8c3287fb1e042fc912f0f0e110c1fe837d06f618e400a81569d3f17e499193250f0244bc74f92c525794c969629448a6471e1c25c84b729b6040c00552bd84ce4af4a3094490de21c541fe4e9f84ce17e43678acd1d3e1b54624824f2bde5c845a38787042a002c88084e3072a0db4aa786430e5204f490f80c3014e02bc1a8531b8a461392985c7150bf21b2c3b0843f0d394bee0388548a5df1b2c24d875ca5c336bc0aa52cda5ee0c2c1ab4b75802a2dd40ac52cb9482155c52852c18e421c7c01852bb8baa174c24e8520a3bf17e438f88230f36094c8ef846f2afa4c2c5a04b678bf22d9a7f8c7e51cee39ec10e8ff11ce94ade27f84f514414ac6524866113553e0652789d114ba2a1427d8577017e15443dc8f8118ed4a96a51937d0a914a6e0278024a4eb285432c89a4a31325c45b8897311be462291ac0e30251489e255923ea39b1f043e39199943e0034507516596ca1a9233fc67f0a65458600691610d3e1a7494c80232525458600686d10da64a4c94c86a491a31e54468512b8fd6071c3f7511d89f216d2855c79722562074c1c90618062164c9134fff93e236148854d3f93e2276c833951f22c254c2608c269106e1eca5c0d1ab074617bc27287831a7d22f62808bb08fe343cc45e87f113b522f687988290fba0aa41078d5d163a22f442c804513ba1304414838b0a16133c32f91bb27992c7657d89da8fe320a43ee82a9041e357457d88b716e2130428d8d1902be2764414851b1a321eac3d992090f161fc417f85dd219a292a3f8c829041e1fc43cc88d502be2c747bd8e7b1aba08746c890f30f4e1f743ec81b105de028c2e9857510fa265ca864b1da1e620a410787972a3e1e640af91351ef6526474d89c68fe320a48dd4695a83a202c23b880c897f09a45c0429ba46a2792074c44909b5020e16d821124ea20a44158813104e020c002800701d218ac34a87f1053612e4026824921f6))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f745788dbd2ad117162e28eb0a99727a43e189e0a987204c6fb53db854a51bc0c141d983b204b28cfcdc3233e31da7a6ca4f145a2744501850b20f1097e12f82591e99097e4e0825f133d4d5e5068a0b0a1623ca744ce8914b523ce50689c111e6283a102c1df01e2069c10252ed80de0a9a89bc12325193a267448a3ca1d317dc9ab4ff18af63672744ca4d2682273a580ca1d1c5628345808a10987710149764b338f26287a4b4d0eb04a602cc46ac6950b3922fe28b88d50f5d216628889fa904f3a24299478d9aae4c1447e477b89ea277a1c0c02d00561cea0a7c381104e1e340a787ad29862f643ee82e904dd1b865f389ac829f0e04a618bd9104e1f740518d5105d20aa43c691370d9260043bf8797280e547ca4c814f2d22137c28b89f113b6532c70e8997117625a20a7d4990f32355c3cb951f280e1e2c0a78d9110fa265c4f894cb109e31421c0d4c30d92209c89b83810f2e501c3c6949930021b843ee8d5116661e646ab878b029e36443bd88bf17b20ba4154885896671e643bf84df0a32138c3d38015221a00249ed4381904e530c3ee8d510f1a44dc36f98011666129c1c08b6321d10e0661d8b33094e530c5ec88270fba0ba489b83810d921e3404f86df21263fc27aacf551125424e00085490a8a11bc21185fb1ab530ee59988270f5644dca6186c90a2e36446f4859102be163461b92c1187600c2599d4c317b2209c3ee82e9226e0e0436494070f561e34a4c82a930022ccc28b8d8510b222dc849887a90b3526442c89de9667530c5ec88270fba0ba489b83812a3e1eb412887ab0f1a2ccc28c97fa9667209c3d58b330a39539e76a89f09667530c5ec88270fba0ba489b838106321b24a0387ab09da1e34a4c80a3013e354436f98012d2243a42cd8783096e12e400580b51666355ca734b33996e4b7a1c0c8270f5613b43c691372932530c5ec87dd0146354417486df0d9260040068695260a2ccca6a838129b64c0c38e8d5721d2129ca73d39113ce278c4ee83b92052241a874c4e3221a45e46ad4b33a1d2438c59950e9a79a30dc6af50cba1d24f3486543818fca425400688270d2a6004a6a94db0e3a355c9c8838113bd216658e89bc87035264982877b117e0e0442c94e18a9a278242cd499260a21627f8cd85137a3fc44f854db901602cc40454d5806216743928b32a9a7282410489d6a60b4c1450087c71499533ebbc89e6a9971e5c73b878b0fea27a43828f8290b3225c42c973ea98f09ac12454c58b0a292a4b4c9bd13ca25a44d054c3904e1f620e6c1db039a1d7a8eec797103e4772a5ec1f5061e0d62a5cc7b91736237c3e785350552019415154a184ba267aa4fca2d145654a4846532b85fa0ab49955103a20618f2a4dc3a100294a7e109929e9af335e42bf800d13ad52560769392a8c70ec4a3150478aee411a825c5f104d604445d6815b03560444825548f801217dcbf254638de63b32680cd012f195176059859ca88b51142bb8a4ea88b00349d954438bee0452a1fd19105da2e8c87b543b842a012412654258092002aa0bcc6d28c94dfe1ee937ea79b164c9e654119a0251caa05ceb110165cdca00c4770b394ff64158ba0a7f31df43c08882a7ef1e5c40e87aaa7b320dc5cb53d5809201cc1248bc7014e09a4baf529f84220854a0d929ea7a32f543d8862507da00529e6c59500614f2e26d8d530a8d4f26537866314654f0e00485fd0e014f0630e84e2a1eb4424238869e9d7b36d43218701282a43d2703c009000a5dd43114b87a51e0582118d0dd21e208c415f8f7892ef3f3c3e5474f8f62146c41f438590920e1456e412f8d9204bc4f7452f84220a92097c71713e21c5c38a86c91bc21b1c347871b0e3200c45c38d83015602cc057874f0e961a4437986a705f61ed44bb852f06324d84152812f0f0e1e0410882190a9649fc0058e070f5a1fb4af389951736438c3e68e730c964fe2703c78104e21eac1378155002a0f9c1f68df48a5f1ed405580b3015e1d3c3a586f305f60c2c1ad82511d7a52644ec93c11312260c45d8b7111821fd470189e50bba21f4253854b1c0e09b44e98a510a5e300a9e0c6a7278247ac4e553c18d4e192c9e0826d29a94f0632786a723d6267a75ec7b50de61a9c17d95e7015602cc05780a727b2438c0278f1292ef02ac057874f0e961bcc35382fb14ca4f04185835b13fe25dc9e18b9104d23af29e1c9ff0d4e548a4bbc2511312260c45d8b711c0629d4134826d139a25dc4d853c18f6a360c17d8319142a0a9410887ed139a26545cd8e04a1671fb461390b2970f1bcc35393d925420aa417d8b871b06260c5b887ed13e14efe34f86a508861082648c2c119213b1e76384eaa7571e1c19e8269068e3e1415053a3aeb2265a9cfc8df16e241fa9cdc2a5053e02bc18e48f98df6442a227c5b300d2113c47c53939a024ec29c3c1550e9e18fa7c7c517263e137c7c7937d8096002a9bbd1972e2540b69d395869a7340b453b44dd922634d46c88ef909ba34e4a735373a33e4a02856c4ab0a16429426591ad008642b25c4c4bb17114d860bf969aa6ab1c3c1818b3ca69f15447e78da4a69720e4b72533b897212dc0058783033f0e8c8da41018202067ca6743f187860e541f853258062049c980872b03bd39462fe81271ca218fa991c5012cdd10aea7c85012646) (ReplayFast.packedGroup 6 0xa4c4b2980f0dd621d40b08449088e08ec0a7805102be1e6400687370526259443a8c528e6f081425e805102be003462f95b710561f746be8b831652112422381611c1208ec70487d0847730ac87785a0840b053c028815f0f32224c102800d052608ec62f95b71b0254fc3c484bb001620ac3ee8b83088e38245f98ae11ca2361439b80312a0e4f8239bc02d02365c6a11dc05102be224c1028799001a0a4c11d8737174654fcbca87e10c461e2470f8d6e8e6f01440af823b112608143cc800d05261aa439b80090e7e046c6da8de90a8e03b4bba809d013e361412693e08e7f003402882050476057c39b80090e7e1e6444986a905261e8c2a18d370f0e01c40188e510216547c12f97fa8f4708140a7805102be224c11d873700121cfc3d188811d7200341498f7f0aea16749ff8161015a01c4ad784a7014e2c0c6c2951f13e2277c01f97750fde317479489969103053c028815f001a027c3eb85470c464ffc07195af16051e8e028815f040a08ec44986a90f325ec4b27473f82be1e6441490ef1d591cde44987990e6d1aa60a7805102be1e6400686a90e6f2bdc2a481610a86027c08d87dd10521672354c799001243a40828cb70246246c8da928d07c21cdc6d681548477053c028815f1126081400682930476259441486a91b021f8404f85470a9212ec9ff800b2b5e361489b95548d5300340288293029e08ec4b2882902be224c10286a91b0a5552354c14f00a2057c00682932a7e1e643c4873f15ee32dc0918737251908ee102814f00a2057c3cc800d05261e8c029953f04760c7c35447a380423604b1b423b840a01440af8799001a0a4ca9f823b0d53002c25d944a847708140068051052654fc029801302be1e649d892ff004a08ec3ee87e10492093422484470f52038c1fc93c284770144029815f040a0034149953f27624bfc012814f00a2057c00682930f3217f4354844917d23ae4a8f89df13c627c411d802d0236549a39fc00d00564ffca9346a980a2057c00682930f3217f400486a9088e1f5c3d587a3001a0144149951f1b0a004c7bf89df13c61cfc4f847a38f3243bcbd495070b1a4b7a39fc4ed0b4a327485846a9829e01440af800d052617f45f4844b1d72547c4ef89e313e208ec01684692a4d08ee6c287991efe516c1d890b0840b053c028815f0f320034149823b0fc256dc03f8021082635bc029800b262617f418f844115d2081218fc26b156108160a7800d00a2057c3cc807f081e104c00585fd04762fa43f082932b6e35bc98993b10a8214ec01082a907f63dfc6c28319161e00c42468127040a27c4379953113ca26544ce894b10b627ac8b18a171c3a465211dc14f00a2057c3cc800d088601fe03f95b50e7e3b1203fc4710e6e5d4c01588931ab101460a7800d1efe12d40288d55105620a403f831f2cfe420427685190f46528c1fd823b0fc21a9c3548ba3009e012cb86857527fe56bc65493a928fe568c4ca899b129624d463d926f25551aa625a8051063e4204a51823b0fc2110c0a789151f0a1aa44404915829e0c7cb3f851900a2355411d87e1096a4204a5184430dd606bc3d486a707f61e8c415800d2c3a454c71094e91b0a547c4f289f113d6349c8c1423b863e12d4028908129463554415814f0fae197c31489152c3a58dc11d841300164ec4a604915896a528c7c288811ade1aa681796f48cbf02940d6824505dd0c7e03f80511aaa053c006954926e20f6c03287a90a321e8c32f83a5063e360c48a901f0d5124560069371063e360c03295490fc2187c12786a9a47227c44ec947f1e55197e0288d552a920f6c3d1851926e212d40a78fd302c2150cb7b84b500a255241ed85191fa6150c6aa882902c2167441585750f461ea41bf814f0236176c30c91790fc235bc9ae80f313d200344f88c7113ca27ac4cb893f0d52185a03fc0511aaa20ac0a78a1900fe55249b883db0a321e8c5059423063e197c509431f896a0e741d285f10e025e543c480ed043301d4005407f80a23554415814f001a287c7ab88291422285c50c84b51efe59fc84085190f46528c65783fb132a252ca119163142631742f897510f1200d4073821a80a312d40a7800d122a36f4aa3882900fe086418f967f210214643d18f8500a22204a118549004251cc2f88ecb18910c7eaa3807f1b7a20a40a78a19043212d49b8807729ea284c324865f142a282c18f8f7680ff01fc5f0c14f13d501fe6de8829122a12d40a7800d29961e8c03f90812e1a3e149ff902f0b4249dc10c8051222a220400f82a328e6060a10cc0050431220602891152e9101fe6de94cb0f4614642768eeb1052551c25a814f001a3dfc9b8807700fe01f4a7a8fd30a8615d49ff859d2b5e11cc5f095a3133624d44404be1863e38940054881a55622045f054cb922a53f2775c915096a5b340068dbd105212d40a785190f4628cc3298a79063e3baa7bfd4cb001a4e9ca03814f0532540c28c8f7f23061ef49d45183a30629eaa81d4cb001a4e9ca038083053253f625a96cca9eb0e945d192f2a9e7285c3de8a1ea9db273c3de89d69eff532c0069407053212d49d3831f0f3236f4414814f1dd7086400585fb0f1253a41b6941b1efe058477554e9801617ec25a800d210231241ba92a4843312d4006807f04322c2c81793ff0b4249dc0dc4dbd8532)) (q (ReplayFast.packedGroup 6 0x12d426d84df26e20e7c32241df94b23db4531417984da422441a81fd0a322dd40179832827b02f42dc407f80a200e40068f7f0f32014c28c8517002a01fc8a4887504d64da49ef86e7107e352c09e815b02f20aa4a0489ef1b0a27943e6898316e250da0bcc179042a34a20bcc119021a12d4006800b047605e4840836d0a8656bc31e4179896a013c26c8025158212941d3413d896a00341a481190b3204f41238cdb049e4c4c11d92a482331e14694889280ff0144029879900fe552c28c96aa80ff01440298519002a145c3cc8039001a3dfc0ef93c309221ea403f811900fe00540aa81f3278607e40c1817883db4b043204179802a05540fc84b503da00940bc863f0e02190c1d592c082f3224c8bc817883db00540aa81f303da4e1c22192c71f0a60420f6cdf903c200340f687850bf64e6c10186f30c824c743ae4203878e361469f41ed8c7e1c043aa8399074d04660a4927f0232008cbdc407f801a27bc9e1801527be07b40aa80f31b5e4b3c08c8023003e13843c28203273652644f5807f0e6e0814c0444e18e02190c003836d221d080e00693ff22f25c320f6c1ed040600bc0e894b71b5907b646993df001a27bc1e3802303da06a42cc878522f24e6ca4c807f1c5a4042248c7991e06055c41f41df80a6014408e85170a3213b401c800d1efe077c070c3c71b0a27bc4f88f3313d2278c4de89e513ba276c03d85df0e161c2405f8ac5058226244c6898f122624d442d8fa31e1a16d419a908310f2159c434884d01fa063410580e0878f26f412a89da82af05640ab93c303f204620efc039001a145c7bf89ef1e6626f44ed807b09222b1203dd02913c5014e02887990072003439f8d150f5609b403d805303be0a4c41f41df8e421c7c440405380f601443cc87ab1a2a09b439f84b5007200340ef883f0e3e4b041e380531096190a029c4b500a602c46b044919b0a260c5b8904913e1014e0918053096a1aa42a5941b09b5014e03e8052878f01ec3cc87ab0072003468a826d03be20fc3a883c7028e18e41fb43c780a201ec3cc87ab0072003468a826d03be20fc3a883f10ea64b0432183c7096a1e24354800b09b60f8498a43c780a201ec3cc87ab0072003468a826d107e4b0405884b51ac1077e03d80510e7e12d455597871f0a52cc2a4407b80a2345413680390e7e1e643d584b5001a0f1c0ef84910062220431f863d0246050c1e1800b00f613842c893ca89c3002c00687ab007227bc41f84e107ba1d8435390251202376c8c68937131e216ca7344e1801612d48e584e089230f14320814707ee1244249883e9103220401841df878e01443cc87ab1a2a09b439f84b50072003401781252bb64a34449891b107e4ffc0f98b0b0632136c0ef83e125c1246e25a8aab2f0e3e149b743c7878e00bc09294b725190f1e02887990f56345413680390e7e12d40068f7f052627bc41f83c71126136c7e9917d2aa1220644985fd0f0a12d403d86a901663d540dc954909b50f1e12884b50c7e18f40918143078e00b4425d41509b50f1e25a803102360f1c0058d7516161a9c886949909c200fc3d1d01113790a4e55596cb2f0d014e425802d0d52224c6ad8ab480a3057c3cc80512a96014c006829300723dfc4de89ef13be52644ed8255008a396c808431f8c7e050c3b2405180a6003414980391efe01444f893df13de1e8ca4c807f063e01147ab825520211e8e5068a4513ee3aa471d82ff21651cde5378a1315ca3a9c92d89fc80ff27047b989d7137e1e4c92d40518e6e20dc029800d052600e47bf89f100a227bc03f96688e6f38240af46a9897a3f5a18fcd852a3e42cc4ec4205958a0b0412a8cea80ff52646c2805127be36dc2ef94e300fe0adc92089c880ff27ec4df9519278a48a2029c15f0f3200348a4873f04d6081444986a900a6046ca2d851d07ce0f0c9b4800a80a7081402987370a8d014e0af91490f32003403f823b0042014c18f4737840a057c8a487992ee60c7c11d815f040a5dcc18f84bb0d52224c39f922d25790c7e989831f00151aa6135815f0e7e1e6443a91490b7e146c00a884b26d2002c2a1823b801a104c03f420584d6057c39f879910ea00341498039097a085410285bf106e5d72102c00d13e2057c8a48039001a27bcaa289eb13d2278c4f286f720a101464f88d85296238dc4ca8b9b2c0500e60a7805102be18ac00682931efe08140038737047620a401c86a92626547c3d1873f09da22041e889f11b0a27ac48d80650066259415494c69237003402882930e6e053c102803913e212f44f5854907f6246c4f24965922a2654461896513b20a1c9bc89e513d2083474a8d2692cb277c85889e292373614a8f92b4922b4234a4b488180a2057c35487a30e7e08ec414851c8f4701440a7815f040a1cdc11d882900721aa40068007262612f497180050526220427687a912de528c28e80132a3e1e8c55748818026003402882932a3e053c62993ad1d721e8e6c283b113be27c47bf90b11a491cfe3cc8b768d531cdc11d8829029e0144006829313e2278c2bf8ffa807308ec4148205097a01440af8799001a0a4c2f892e30f1200e42a4854521263cd4bfe423b8e6e0814003805102be1e643ec823b0be25ec46338ba30f5a3b14354826e84771f643ee81b1040a12f46be8737029e01440af8799001a) (ReplayFast.packedGroup 6 0x219425a86d300ae00f401a800d204e1e642f7878910ba201c10d8075171e1a242d0404b801a015c9c2803527c2219402a803500ae17cc0258807020a048c62e80f107461a5cbde404b80ae219401e84b5006a409c005804b1fbd2196367800d006a015c35389e313de21945049141148a519c4eb48658242569c75c857f0f96263449a89891fda277a42ec41d0e5245946da4859951a1e4ca154689a04e01c497d85450d1e54047664453a25e1d5202ac6cf0d8e00d402b86a700aa114c099858b0d1219444e646e798b23fd2344d1eb13122f443288fb114b1114e5428a5d140627448f581f18dce262202ac00d0d9e1b1c01a805702421a9c02a8a8504762a1c50189d123d6260c5b893b32a19015602a81f085cf21644fa41f1806a015c17340558d9e00d402b86a713da279c25a85ef001a5df425a85ef001a048496e8c050f221bec25a85ef192626545cd91eb246d00d63638005006a114c800885d00aa29d43298a2e80ab114c25a80050d9e2194363902700ae00d401e90012646217400a86a700aa002c02584e30c3e07c412889091cb907c6328868880ab1b4c22984b529fe2e1c01888650d8e001401a900110ba015407381f080ab114c25a85f300aa1e220f8c01519e230c413881f12629219602b8453007a12d40028035001a409c432800b0f3a5e32432c04f096a01d4a53485da0022a0cbd98a72897b5e3400544538d8e27ac25e8251000a00d402b85f310ba29d422989d30caa194c4db97c9145d217625e8251006a1b1c328866b1362454441dc25d1549191e3288a78897b001400680350d9e1b1c02b8121204e021435384bd150a2a1c51f8a8314e6280c32387cd1a860ae42b48869107625c45b893551126211a41dd0b7147d191e85d8a3e897b00d400284bd14ea28ec85d800d006a1b3c53b805713fe001453a81210d4e1f348ce936b142a19ac4d8826722a112f600284bc8b8f4554a128248897b19444f641219b0e38ac5034055800a00343ce80358d9e1b1c00280570be600d409084bd083a1a5c34785c70062049c00686a7280a4d4c3c080f102160414a17942d28b239fc2798bb100aa25ca2e3c4bd0d1e048401a80090da6409c2f980c50b224a3c3bf935301c62d2c62e863d07ba0f7c2e844bd824200d400286d300ae409c2f984bd0b8e1a945b2883b005a16342a38b2b0136191c9a384672a2d20ee018951b26a5171e394972f006112f60bd8bbe824300d481385f3096a53fc09092fb10c9048636984b529fe409c800803500124a3c34b868f0062049c09096092e1a540432041218be6187c40380f0806b1b4c02b90270be600d425a900129fe00f400580750096152494796db25bd00f625a841f073a5b4201ac0050da6015c81385f3006a002c25d9197083e56b48f785750a923a2c3959053013e026c32080570da617cc20f8bbf25320034a0283b113da072c2468781152e04845d84035897a53fc8138075000a152434786cf0d8e015c35385f300ea12f42a28591006200342ba80350f02509ca0285c70c820494784942d28b239fc1bf84a909e642dc4b98b791dc600f22e3c3b113de50144ef89ed09e63d2c4888055973624da01ac031001a501425e87891e5e50a410a83b1285a516473f8007895213cc42e90b6800b1b4c02b90270d9e17cc02a8005000e12f403a854529fe3e3c2c8815f0f324b8c96f878921de00d441b85c705e2029a02ac6d30be6015400584bb232e107cad68f8f02be1e642468bbe80ab015c00690270da220ec02a82130216454c13483191202057c0278aaa9203042c10985f30f322cfc72884b512025f8c3aa80c5016920ee3698057204e1b442f9864500e22aac0af8799100e1e242a088650e524c346da4055a04e17cc02a877f096a057c4808547083a1a3c654863f1d9a20ec28d80e3006231740628ae6920316442c6853b10cb00c49808bbe80ab1b4c2a4854529fe4a3c3478575006220ec0af8055155520ee0938b0280ab409c050803f29fe015c00686d10d9e1b1c35380550bde5e1c28b84a1282a176476688371b0627c441d89d5249a270241dd3e91aba0f1c80889ee80af1b4c813807710ca015c14c84b510762aac7c7804b222a4d8202bc00d13e2015c813807712020034a0286cf0aea10344f7490195f255bc59a8b44881b1a9c20f869715de0a9c15282fb081920ee02b902700ee20ea469c6cf13dd20ee25a8549205e107c34b8aef28ba0a9a02bd02700ee003436786a7171e015c9bb956f26c20bec154883b11a627ba41dd02700ee4ddc9b0800d0d9e1b1c5c780570da24bdc41d80a305522e2443286a70be659642e984ed270246d4312944f13de03cc48087b515162e344eb4901930a27b2469c9f1280a537a432d02700ee1b4c368915710ca4d8434b88d30a962e2498448d3a04e01dc368915726c20844a378de3132121962f988652ca5224e25484f31779220627984a9185a42da425c7e10c520aa47b4475580621ca490940cd819a1f8239bc7790a0a1332373cbd11f611aa62d294448c730b9406687da8b3308b4267835f1f2108060e7820084c313e413040918122026488e44e1809a2eb21d5c3ab150d12962a88c768923174c2ec859309410eae0068a4e874f1e642fc872721d66054129896929b60c4c883859d08de2d121ccc0b3219108ee3c98a868407))) (q (q (ReplayFast.packedGroup 6 0x2784257857729d6244c49989dd0f4f15dc24390650b7215443d34aab897213b4432896500021b1c1369745155629745238a59144a340c5314aab8d8e1b3c000886512ca09b4ba289691cee4a8435389f91b4a260c5b889f127221b1ca8649f9949e292c3298a229323273468189c289734e444328965002a12dc02480010d9e1b1c35384db0c3e12e413697450f6624240ad92a11cee0d241a089691b3627c4a868995173624ea25cc6c70d9e000402485e910ca25944db44b790ca259402480010d9e1b1c2f9877f097212dc00581050c4a134c3d8826d13224fdc4fc4a978f7227824fcc5e9136f5fac4f3499190ca1dfc2f984b9096e002c082862509a61ec413684a712ca012400086cf0d8e1a9c950896913e225be23f93912a1a265c4ca8913173653ac27f89c3158a282a4b4ca85151a29dc5298a3109fe340a4b2d33b0bdd246e3f5952f2861242e4e38f751de22712480c98d126a16d44f1434f8f621eac1a78347014d234e41b851701924052432c6c707951ea650784ab14191e9e53080bf14391a46037956e8bd33e0450c43cf938e47b44fc421599ea29da02ac26f2355012636385f300921e5c02a87a727ee146c19d405580aa084c10a800b0f0e409c1e7804f20750f3e3678055042201243cb83cf103e2e5a1e7c9df00f6278c4ec89ef06ef3b644ed405580921e5c00090270da21b3c36385f311061e24253801300aa455c42e8691079e219447385e91e2620249ea800b06e20ddc81183f30f5211ec124803f13c6234c35485771356195452548d39d72278c2d9893311a634d42668a3e91a724cc69a84cd3046279a432c5f30216243473593ef025917a636891571bc6409c2ce847308d24f542f483f28d231cbc396869100620c5414f485d8f2e20741e0831506264182373c0a30142093202ac055079f17cc44186c706750f0640e87971d62202c39793cc80ab012402a851b27ed015602a82690be6220c00980490f2e1e2400090270da21b3c36386a707820f3ca0e8c2109da146468089df1e261b9c30f91db07e51fce5218a3513ee28349938a36897b37f43e543cf8d8e1b44024879700aa09a41e085f31106004c00090270d9e1a9c25e87f30f5239c41e747f38f2e1eac5b1880b09da277c78994011a0202c405686e7047e090c05346e78c4a0dfc1cb8cc5001634d4a1d8989055240c44f744bd8be6220c00980490f2e203499083cf8f5245aa02ac5f31106004c02487970f121b4436391530f625d148aa87ad0c3e2074473851d07820fcc1bb83cf1c8201521e0c4a308d20156a0e9320809317cc02a821111061b4400090270d9e1b1c3538049078227c44f0858509791a262e887a90ba912f64f589e71b064a8425e950c89bb360c95089eb13e2279c37d87ed097b26545cd865508f326e44d492811355026e04d80c51f990f0602785170fe65102024c5f300aa1b448ab80490402000481386cf0d8e1a9c25e877f08f20bec1e08e15250d0f064f792a1078111e63bf89ef1cee166c10892a10d4e2f1c14f807300de05f434b8691001600c471483771e263ae423c87cb08f6263476089e2897b012436880550d9e17cc8ab820113de00046c1821125421b4c81386a7182612f45e3829f0c8a01cc34b90c12882002c7898d911d72187c3e5837d1312278c1d889131d8d12f602a821118260bec36880550d9e455c4f786c700024a8481386a721820f0634489f0840308442f9817f0216366c9f7939a809317cc02a821111061b448ab86cf00024a8436990270d8e1a9c63282691c025abcbc082490c3e360c100803f0092191441b800b054a0a8478986970d220bec71884bd0efe0df473b83c109ba26244cb87cb1a7112f66c195ab06ee166c23c847b13e239dc78992a10d124f9c53b8a4314c2265cbcb8d4917c5015681386d1097a013c02a8c6504d20b843c3824f0c3e138a02ac4bd00aa1b3c36385f30dce20fc43a93f28dcf145c5c087a7067512f602a86cf00021b1c35385f30dce12f2403c55713bd12f625e883f10ea00f43d644bd8f4e00f425e47a784d604449e846e78d9e27bc02a86cf00021b1c2f982691b061eb43d8883709da1b9a25ece3f067500f695082692a3e27c46c189ef097a1e844ef8557007a293a3d0d375147512f6a6b95e680ab1e043bf8001204e1b4436786c70d4e17cc25e91530c3e34843c096af27f21e2c02a82e1040220dc75c89ef0dcf27c47898e771b224a84a8691a313bd08061ad820106a91a269f38f13185101563c5805513e11686b9189d8897b4fe43c5877f0d9e000481386c70d4e09a43d389f1222201564f589ef00aa27fca62924b1429015637d9531132a2e6c4ef9281007b19544d54001a04e015c01a804b00aa12f400084b52c12013c01e861f09be1e043d3824a897b0154025803500ae17cc3cc803d1a1212f41348d1522aa002c8f7851c897b015c02580550f3200f42f98d09001a1b3c363803502421a9c41f87ab13de14746c2951f13e247bc005810b18ba0f7c76686f32a86579a03ac0752a31086e17d835480eb46744858a0c807b17cc25a803d1c2a12f202ac8d3270a00d44c989ed001a27c402b89d900961b1c2f9805504a227ac334866b0f4227748aa8c631341015600686cf0d8e00d402b8121176225cc4b88b9b16e227ac4f191f50dcd012e02585f300aa) (ReplayFast.packedGroup 6 0x225e2f287e5212a13b44a28b39112d387e4f789e113be268483c887513792ce6a4c86b31341225e3ca862b0f2e225c456903929d5251632d89dc8ccf2074ac786668ce74bf4333d3cd1d61171640e85c524ae4f32263c20313b208e4bdb829d8f2613a211cc7e51d4e5532101c7e5047654820abc7e513822ccc274405393ca014c41a81571c12257c14e4157906a279c326864f13ba268428c84c681c320cc28b87b280a7279402980e11342199c32789dd1e32279a070c05313b627944f48f7f1cb6038498185191e3227c43d989e71b0620cc38289e300f6496c6a2925313b226542a88b9b13c22b1410192c91379038602989e913ca3dfc3e489dd002a19347c1912d13ce1ec440d8833047201fc27689f113c627846c2815700f6154408e80e124a5014e4ed89e51cb6387402989dd0c9a279c667807f13c6278428880bf0aa236944c6893500f616d2029c9e51c3a09ac4de89db1cb64c0c28c89f11c0a260c5b880531a3248942ba913100f5014e72d826b137a276c702898f10b6260c5b883d1058227a439e883313c637ec6268301026227a44f2879f13ce19cc029894513c2420c42384051671387613789a10c9e08cc4f34d25893a146c3b387b324c63e1a387c70f1a49385685f8bf89207240c2dc40918aee15444b9897b173624d43e7819d11be1e3c257809111fa14d4434827f2685380641c81fd093a1d9a6ebc55d1bad1d8e24a87629bfb20846b193cd101135be2ca8d6e9bd301f45644ddb8126025c62a4dd588e611b42a14dcd8f2637326dec4f9178235126d7c8bd16e625a26c3d2c117be19023b1c8230ec51cee3af8df10e7535f65b08d449ac320e496090d31ac135be188932e9ac34b040188d5d83ea1d7a619c1031865356696087609a7307ec0124d37a79a203a694c8230e3a0c346ea41cda6a6073491a4d2793be4a044f04d2586022cf2684c82d237533f65b3867516c933d65b990cc8c1f0b0485344c98c1e1322676d177206e132a675ccad1261336e3ab83f8999f145c8514cb7a6763e52654c51907460fd41fc83c518592e6628b8b9892c30864a28495f8a3234624aec1e9017e257c4b0893510b616e44ae8d17194b0af4b5e4c9d81c60452648c83721dd2eee2c48bba88c315ec67e8460990b321c57e88f898f701148cf4c718a9a411a616c3a31252128c5f786290046510a5c6cc3516c52c9e2fa9034923715fc3c8916c8b9315dc2ab8feb24d5163e96889f488c339ec2bd879112350d1e6169304806b1f0450187e5280e39ec9f484b5068e27ec87980350fc21f642308b272fc20e94ba3865f0b7e137a230c4b5210259fc99f85c90b1e151201ac035164d0d1e73d93e9096a1f0450187e5280e1e7c2d28513068e4204a51841718e211821a3ca03280e1e7c6388f5b0fc21f641a389bf2d8e0aa44208b8d17060d24079839f074a00540ad923c98e3000459343478fc21f641a3884088c34f1cb64432988c206f44234225812a0ca411292d698cf32947294c638ad6317e0218c78989742dc4b98b9b0ad2220421d8d42989346c493088692c4e420c59e4c318e060c043f64c2d801a501a615c04518f130a61c5900298434f344064c058f36347c38e8b9f0d2a536c9e6839917be357c2fd8641093a4c725f9d02725892f8e74a85ed0d092ede64f8788972f1e4c9074b898f6a3f02113cf39044d2e1e3dd8bb695ff38ac57f40758f9201d259ac7bd23112cae9de940c961f1f24b75438d8c920e32585c7e520592c0e71e950c95f31c6cbe14ae78f3e0f5247cc79111f12b8664f8f8e800f1e3c0034ac1801243a255ac7c126a907de8a481f6956309546484aab8f2643924bac79321410206393808083a30744625421f843e2a3a3a2c0790e8925be57b943c92d31e4c88544bb8976591a485c727199d234e30a803880e74a5c01c400b80e6002a036c06d001501e603c800a807700ec0054037806e002a019c033001521764d58557135112e682a8a0e82db194432c89b48093000481386d10d9e1b1c353804910ca0f3c25c80df13de360c950816d217e26f44f889db158a262469a897482db4a846c889df13e205b441b896e82db13d44f8816d05f636444b7826d01920d5415492f720622624489847f29d505b64f88d8302da01142bed37313c105b648589d681bf1a9c36386cf204e0214000804910ca0f3c33b84b91b224fdc85583c110ba13b428d83c705f652649c8935713de37f4a9a90311312260c4c78d35117621f4460885b13b2277c142832d1e9a037c0f181e702da22ac43891ad15f6270a25ccf130afa234c3b989691556271c52984b9148d2aae4f187b913aa2874480903e92d3290c3dc8a3491a715f478988d3148628d45068a370f9615dc4c689351d723332469cf1311a624043e589891a6a364475c84cd162e32146bc490194a615dc53048d38afa3c4c46987cb13aa5f1c53048d3931234d47898d911d72133458b8eb91fd515f6136974513be278c2778e771b064a8478988d30f96260c5b8857d147e29146768a3a91a7360cb8c8afd1a7115f673b89891a92240225cc57d141d12de5778c12879f12dc43289650092000436990270da21b3c36386a70972234c28b8f8f09be4a8c9fb803f014a4d841e392a112d227c41e784af12dd12e643289650092000436786c7097213b455585e913c6)) (q (ReplayFast.packedGroup 6 0x276c7c6854d08c607a44d54f8d9cee33327c3c5f32fc21b3cbef862122120e841cb802f22022e327c0c15f15ee2cfa7bbd09126253d3e14c80011e9e3b6a7bac6d1204e0b847b9d42528f934be68a813b1a5e09ba7b6c49b1c8d3d6e06392cc9e0320dc7dc4b8d8d3e1a8c2388420842b0bfc68284e9133a267c42d8f00807b00f45f490ef08ea08545c6815e842b0cec4f8847513d643bcafd89e121de085419d92a10a361eac8778f5b137a3db46c884750efa25a4a6089df09ea47127b6c4750a362e04a604f5b88ea43bc7ad8b8d971a53027adc96913b626545cd82c11903429c4ef44dda036057a01ec6a71eb6125c28d87b308ea0cec87787ab20661e04b2594c1171a21940af86ed007a13740d281b119013d6e28d801321de3e1a7a2cde3006138e6017802b0b4511d6419851b16ae11d48194dc3906e2e8269ec04d1ed1308e5c691ab107e09a4136801318592b4e0179414843f3ca410f833b13e1087e79489f113c6087c5698f4513d600345e689db13c2154469e47a79846262210fcad30f4e3d143798e391b861b5c50889ad001a477440f88c9148e27644af821f139239c483c8a369eab238c1c84dc39e52003c5698e390f4e3d1479486f31b8615444f889db23ba207c46489d912be26f4a3389de9b87295450791dd103e23244ec895f138e370ca338a349c733d6c0068ad313c63eec71c4c018f3230049a94e3993d62b4c4f18d3d89f634f26a0c02f005616749004d3d93d201ec6a08cfa95a71bcc7a287a70f3227bc7aa8f5b1a7a342c56988130a3202cc3d6859d005e11cc08d92d31c7211a42fe8129028e0fcc80e83ac9eab1e9c7a28f290de617c476683c51bf627c274bcf4b28d624426fdc7991a7a0e645694c018a323e541d18c9f01c631723d3c9eb1eaa3d6c3798f45180227bc7ad800d13c21bcc4f58f451eaa3d6c60089dd0f4e278c2a894708f4f00344c6893513c2278c27b87a698031e6469e8d0b15a6204c2ba82fb0166167434a808313c613b44de8dfb1272276c60089dc9bf7216c4ed8e971bf5368e3558da29eab3d147aa8bcd1eb53da62f88bac9eb73ca44f84f559c4227aa7a6c4731a79393e3c285fd0bf640d47274f4593ce27ac37a89e89e7f3cfc9344f299e5227aa799c8371e053cae2fd85fd20691d062bf90f90b6a1d046a48989238d3ca637b89e89d5b283c2a88a1c9a575e2453c4c3f9d5a34ac17d8c3f26ed3bf6414820e9de31c5434f4b0da84a5142584cb0d28de15145848548961b01f45864eeb8f7a1bdc8b14ecf858e3f9c7674c218f3620949f18c209dc7211c8418f449db33e148044ecb873a4c4a732ce6504953b262bb857f233130b61d1851907f20fd42338c2c96772cec14c4ec18fca43342c2951f26be38da756c4b52c7e34ac20b86cb0a92430cb5f4e8b95de5642732d0b526252c9e2fb8b269c830e743134e2d8422319c8f18ba30dc6013c860944127821e22714c57700b244722ddc5512bb1010613b85bb12fa010442d800d29cd16ee3cf89932e7501061558a9504ee52644b9897b12fa22e449a885b192a08ac4f089e313d601042898dfb017e0bf419a81991cca16e42dd85790a9e439a710d00f1341387e9e694bb00611b7631286290bee17d437486dd05a6002c9ed4a23949e4d044e8481d821e05523cad47f0ed119ce2ae886c8ccf1aec8ce46159016202418993cc86770cec9fb45c5818e00c219dc5c50cce2bd428d881d0f2e21d419d8c528783084c9c9433b8b8a199c57a83c10676146c40e87971e0617c413486148ccf19cca668251029e199c1e089d90a2e146c276881d0f2e00344ee8f8d1c3d19ce333851b2d55199e2e283c10676145c28d881d1e06199c339941d04de1e544f78e4113d51e562f8871d239e3b3409f941518b919ce2f88797061e382471d46678b8a17c440e8f0307820cec28d8797029e24ac30ad41d21920e640558689094331b425045c5878227643f28517212a146c276881d0b8a199c48894eb0aea18543cb800d13ba279cbea813110ea2e841e38e1e8c2b0f0419d881d0f2e053c404892b0d2a185491146678b8a4e441e089d90fca145c84a851b001a2e6c4ef89dd13c2279c33389e92156276c938861513dd199e00689e10f8e3b247109499287e27ba2e2c9e50a36533a1e0c33b062a0c4c018881d0f2e4f34404872313d617149c687948677145c28d84ed103a1e5c1e085c50cce19cc43a833a8ce71f9484a8eb10aea53ac4888b7913be19cc91c93af25e2400c85c89e48ce71f9484a94eb12222de44ef800d0ce6444c44bce29190d19ce3e4800d139a28ec3d08c87120a3064a7543c18a2e146c276881d112e0f04716867313b200348ec8a230ca6292e4e68a4b1cf741e451d4e7184b226f2720c7c913b213b43cb800d04a2387c0068e409ca73af471d802f0056049c96f859706da3c22720c66d144538ee77e8ebc9447288c4e19079144138b63ca881d112e1e5c43a8e2b8cda2682714c55713c11e5628d89dc8783225c39e851b0ce64ebc71487950ce60f047bf87e50a2e425428d84ed103a3ac42ba94eb122238ac7db97fe9c575264bf388fc9c53279c339c81d0ce5225e44b89ea9c43155c5bc8b9b1d92083485682b90d721f4a44bc3c113d2388444b89e69c4320745cf489787823dfc28b851b103a225a59cc0451469) (ReplayFast.packedGroup 6 0x150429d86f1016a007c06842f393d60d3c076801303d243bc7bb87990a3627c41fe86f31e5217e431f846305323e0418c8b3f024e4c343aa82f30a8214ec1fc85cd0169118e4f883fd1e521bcc1a780ed03d236143cc812113de277c6c88463132a2e6c4f286bb25024ac2231c5f90c7e278497585f90b0a155c7608e7512ee04a41fd817d177d0ff607681e91b0a04844f889ef079608d44ca8b9b13ca1aec3308478879727c44f798071b0a0a644ec951f2a6226544ce8b9b10b6276c33382b124610d3e09080ed13e2057ca5a83cb07fa11fc23187eb132a2e6c7f1834f2275118e3c8846288ff1bec231c9b10cc229921fed82714e50f2e4f8815f203203b44f8815f1c2e1924a6241e981da07a464894c0869f192435d93751a8507a607681e9068b1e64a6041e981da53040f480ed2f4a3ddc1a7899712260f2c379807b132e244c6c285f904d21ec427683451f022cfc8ea84a71a1e190a1a2cf1313e236144f58345007e51f41548ce713dd0d167898d91132a2e6c4cb8d35099a0d145218a3524d628e21e5cf770bf209a43d884ed0c7a18fc1d891d51f0236146c88e7709d50d3e7bb85f904d21ec427697a502420d3c379863d0c7e0ec48ea95c91f02361401f8e771e26306c4ef434f80f60d3a090d2a1053204820f4c9f101da5e940f48f7707960a644ec807b1d7227c47948f7f069e2654721894b17364f7c7948f7f1b6e2cac3e582a92ace5504a3e8b430f2600fc13c928b0cc245144d4434f869e27c21e5c9f101da4f7c7948f7f1cee3c4c7218d4313062dc41a7cd850fd507a67bf815f1cee38f49ef8f1319ca5ca2076c9f104be00140768f7f03d20d3c1e583731cee3c4c4f795a3132a2e6cb9843cb800a07a4134834f1b22455407689f11e523dfc6488eb91cee36146989104869f07a4002826922aa097c07689f102be17c46488d15220a0ec41ef8d2d13de278c92889de83d300144f883cb04be03b4009800513e20d3c0f48c911cee3c4c231879307f9118e51f8a3d1d5236e21fecf291efe39dc3f58997132a34d45cd8e8919f6288c52e434f84be03b400989f103d226f44f589df13c2279c2ab8c8481db00141a789f101da0f2e0af829913b21e4c1e540ed800a03b41a7c5f304d245541a788650c46188408983a1072e4a7c1708f7300490d3e13491551eee345488283c307be3dd476d40ed842a00143cc85f31b0a0f2c4ec80ed2822409c7849105072e0f7c25b800b0f5634549d5834e87973ee478090ee842b21940764201984e4a020f4ca53150a290c53f8aab09ea265c69a89132e3253446e68f1306fe0ec4862415793e23ca44ec88590406055ca298793042900f62c29248800b001412f89f1137a09bc6c284e913b20a6401e80ed00921e643a78f0281db17cc31184630c4100f612f800504de004c4f8803d0a3634541e5400584be27c4c0380051e5203b414c89d92a3e36146c48995133a2e6c42d89eb13b627bc1588dc7065a07a44d940ed84be27bc4f589f108fe00144f88f7f1b0a38dc4ca8b9b2e56026c3558d26813729342ab8a3c807b3ca47bf8f1313de36146c88e771c6e265c4ca8d3517363e444f58cfb14b5001612f89f10be616643cc8f77000a20fc3d587ad013600f44ec86fd282244141e183df12ba00ec3108625204e08fca3782a1014e02ac3aa403d9d7227bc01e89de813717cc00087c51f0100f63da8d851e2639dc6c891a31cf1001612f85991eee1e642f989f1013600f408586231ca2409c3aa802d018a03b42f9810b0c4600143538625001227643cc8e3f26fe361434485751cf226545cd8d2713dd00f612f809b2a3e2764009851b0b6216643cc8e3f007a3ddc2f989f11f0244141e183c52526361448a895d049a0804089802500da00c4395848d0d3e1a9c4f783fd097211fc92543fdaa3e350c1fe898292bb17cc1219425204e188a100c0130b623ddc10049159b0a17cc4f882a9047e1894311937f0d4e409c05186890aea59244f7485d89ea290a100c5f3049a044cbef802521a21734053409b8026146c2d885990be61bf48ab8201220a0f0c01b803b013516c624b83a107f1026e7bb9157272a0a84012809b014d16662f988650c461884089810b0b620e84012839727da16648ab800b178d166612f85988b63057c88495568b3327640af89f1300e27bc4ed89eb1b0616644d8885d0df654ea2cccd8303d257ec69f4597a20200bc88440ed8f3217cc88286431d9a165c0768e072e5e4e4a231c95707420e5c5c6425f93e224544d58fc11e523dfc7888f8f0c0a0f446c88e771d72097c57e8463148e26b451b89c9162e25a42aa85590f26265c69a88bb122616642d8900288c7538412f8a3f141a28f44d489c5146a3aa466081e9017e154c4cd899d12ba24d442d85b91d4a32942314fc18be65f8436789570c4243d43514fbb9ada13bc1bf85b32f9e3d2a316c99b126a265c4898d351ada13bc88d862c95fb39dc6c8801315fa291c51b89c9274625a257ec7930fd62bf47c8ceb90fd6265c4cd8913126a16d42d984eb08f60ec41f9837f0996427a7c7d547122a27647888f8dab6227c2788c8291e2200f24d5c91513e2234c14c95b113b1245604189152c3600e248ad7a51f6e020c7c389f11e522764c03951f0f8227ac75c8d85122a278c4cc899b133a256c49a885b13be)))) (q (q (q (ReplayFast.packedGroup 6 0x55c4f0439982360e620abc2b701f6055c1d9833b08f3183423bc55113c50ece5cd8b790f92295423c85171ece291212cca5d1c26293a0abc0fb11722e6c3dd82b70f9208240ab92090f6209448f587cf16aa08ac35380f3007e188c3c185f10be6137c0af809b1e261aac19d8833150d055e7bd80fb91720adc10480fb04b2145c1d9822b007e11dc07d825902ae20dc28b8d1912a608745d09508876709640ab80fb0a2e20dc12887b282af254c0ab88b917360adc10e8a1923d6371c35d86a7142e284c2f983c70765254e07d82590a2e22e415b820910661ecc128822b007e145c5ab84778efe137a1d4c21d1ce2268212cc9e304b203ec0ab88c317361eec15b87c9041237648f587cf0d4e10f41d4860508ee03cc0cd8d7f0c5230344388e3d113a000c098896f01fe3ab406a8fa726e111de12c83a917360adc8f586a704ee2dbc07d88b904123534117803f13c209448d5821d21020e941e387e5106a5ee46c281fd00050ea64f28b9b056e09dc5b789e1173647ac72d82b70d4e096407d88b9041209dc25a90c312a608bc01f84e309be14641d48fd315f2522c01080230c9260440b0847723660604aca4953973647ac3dd82b70f9e2df433b843d1bb209dc5b788c3041203dc438885111562244b38491593b625bc4d0425997360964a6489ea84b32e6c3dd82b70f921f943e791eb087a1a9c07d84c11172082412c891514b2295c52e87911846371c7f78003144a296c2f9862301e604141178c9f007e025c26f8f2309da340a48ac25917360adc3e487e523d61a9c07d88b9041209dc5b789e5184638f400189f9096a216427183a5073a24542f982f30c4638bc9ff8f96922b2e6ca3a91ea84b3278c4f289eb01f60adc45c85f117361f243f291eb0d4e188c0798d4d04a23454104822f18461eec13b8b6f04b2017ca3a8edb073a13b41d287e513c236144d0807b13ba0bcc24395010b723b3465f892e81f722e45cd82b70412087448a815f01f6277c4a9909d14ae17c48f586a70c4603cc58b822e92a703ec4a98b9b299226ac41a8b9b01f653244d58605122a057c15b87c912d617e459549ab8f925504679496b922a057c5cd860501f61e6415b87c904ee47ac59586a70e2a33f434f40fb92a624540af8799043a20dc4b580fb1472324470485f11ca503ee4b5895311722e6c10e8605299228fc70a80fb04b226a24b5c953122a057c45c8f33056e08246474953922a055c3f288b917362de415b87c90412087413b8b01141a254ca648a19106625ac64787b292d7146c6148a0a92a728340af879911722e6c15b820904ee284c2f88953143247ac6e386a7142e3b6c31180f32fbe3534a1982511c7d254e4198c8f1e0503ee15b820904562d5410e804501f5245648a89e0924f3c4c679491593be08e65bc8557190d055e4618b9b0f76082470282ff20b21a9cb028c0302ba055c11c86051cb6249c3d089531476057c3c885dd122a28d24a9c2ff11862e6c70282390c0a396c4a98209096a2e1c2ba86a72c0a05740ab87a1064222e415b821d04ee26ac71e8e7d133a216c523851712d5291e3d884df04a236c24d5c575096a0bfc19082b7041208743be878b0d3e39f496d899d0b22216c52389ab09bd291e13b896b8a3225aa4a9c2091736381435388c305fe58140ae81570472181472d88b9056e254c3be877f0d3e1a8c38c91091356138a4a9c15712a6288e4198b6c92a7055c5cd8e050d4e230c17f960502ba08e43028e5b0f421f9471e8e7712a525ae9e9864d2429254e73e899d10b60c8410e82771da9249e45c82b7303d1e862fc8ef08473055c39e8b9b20b2230c17f8c03011a381421e86a704123f2445c82b70f9209545aa822b10e203cc4a986c50cee396c6bf8239098213140af96f10f4108e65cd8e0502ae1cf410488c305fe3f2482c843d1806023445c825510e2254c36286771cb61a9c5aa80f31afe5814340889d01aa03fc098801d124e1f946c18b9b20b2230c17f8c03011a381421e87bb0412000c47e85a50a5615b20abcb9b1c0a416421e88c305fe300c04682091f921eec45c960510e2227443486a706421f943e4821d04ee09545aa80f301aa288c098896b02ae2e9c11c4a2381fe0ed435d823b2dd926ae01f8255045525be844826d03fa1464b4b49158a5623f242cc03f045e03cc31186290be655223efc8b907670ecc5aa460d973633ca1dac60d07691d561d1851509c91d3e1c88eb5077d1cae32b8a3286fb0df4a2846fd8cb229e2378c65913751a2657b896f1e6a1522333c5f70f8915e61118736890312042bc85b28ac72de45cd91af0ee2158a179c5f305e6188a324c1610b3a150a2e6c04f1745166601f8c788a77319c1d184e3164e013c5d18baf0fbd12363c28207162511fe428886d112246944264479a54239643e78a8c88c7105c36a958c87fb2bdc05292fb083e51421e0c1ad18890bce082810f004a08645c7412781da53044f58d85024e0bcc73b8f1303d2048407689f113de0d3c1e083cb9e5236dc92989e8878327bc3cc8d851cee3c4c09089f10bf256ac1e083cb0de641244f28d1113290f2e2fc8f770c7a18fc1e1803b025251bc0be82d915d50d3e91d8c271ce9049e0f482f301da27c40af82990f323ddc4f5831907961bcc79485f91f0218fc59f80eb024e4c3434f8755082e) (ReplayFast.packedGroup 6 0x371c3dd8fef0f9e47ac21e855d10e222ac0c7852b113a082410e827711fa0ed4098866b285901ae03584c117361eec15b815701361f3c8f5843d1fde22e410e940501aa0234098825b1f7237442d28f22811b03541818b9b23d61aec3dd82b70f9e3fbc6e388c30119035613b821d0f922e6c0ab873d23d61a9c35d87bb056e1f3c03584c1087a3fbc45c820914a24fc453585f317de188c42c80f31f3608bc04b8f230b4a148a035c157013650145cd815701aa026c5208d6b114a222c3dd91af151611e415b87cf23d6230c45c820900d608bc26284b311fa064c14340d588f22e6c04d873d23d61aec3dd8fef056e371c3e788c30f1e0c0c25c8a4506c60236035808d2956063c06a9097115101ae5cd91eb0f760adc3e7843d1fde371c461885110e22244455806a89730c0c5cd87bb056e371c46191af1ad6222c452806b80d6063a259cb9b0f7646bc0354303856e22e48ba41938606064c79b447997361eec15b815701361cf43e791eb087a3fbc45c8525214e15749658a4510da1e3c1b1917504b32e6c3dd82b70f9e15748f5843d1186082425987548137230c45c8b9b0f760adc00684b923d61f3c21e878d04ba2d546e8819b10a221c444888ab013609646e3818f0a5201aa12cca4f214e28fa04dc8b9173611e425c809b0f1a09743dd82b70f9e37448f5843d16aa066c00e895510da1e3c2d284c11e461f7c50c860d04b21b123efcb9b0f760adc3e788b90f1a09746e891eb087a2d540cd88711156230c6e387df031f1eec15b8209050e52ac0e0818e8fbf1eec5cd91eb117211e43c6825d16aa066c15b87cf1ba2082421e84c10b4a3c8c3c7852b11fa0adc45c8b9b0f1a09743dd91eb16aa066c3e78dd1087a21c444e866b076914a615b88b917361e3412e87bb0f9e37448f5843d04122d540cd8871115622743c788c3095e140445e88fd12e20ed406b8c1929ee14a47908f928f1b1e345cd84b90f92055c8f58a830d7629ac10e827727e217cc35387de8f1b055c04d825514351d564a988fc8e4b1e6c4128c2112de1cc493345e7904a1e6c393896e8137055c4f68479104a12e412e878d279a026c12989eb001a278415b88b90f762e6c7f787cf1ba2230c10491eb087a21b45aa878f096623f406b884d0bce279a04dc47911720adc10487bb173612e4392825d045600fc0068a7b1c361f3c04d875519dd1e3645c82b704121eec5cd847909721c9412e822b007e2d543c7800d11861e3453d8a4d1c3647ac3e78fef087a374404d886d0eaa12cc51588fd0cde254a3c6c02f08f20974412872f30721df43bf88b9056e08241158045097200344618b9b0f760adc10491eb0d4e249c8848403162228fc35d8a388e4b097400684b9056e2e6c6e38a4f0f1e22e45aa860d97361eec15b91eb0f9e15744fc44b988f2003445c8b9b0f760adc104873d23d61f3c353843d09721e3435c87d30f1e1c945aa822b1ba22b2c00e8955141e292c3dd82090c1a28d42628fa511f9292e35c843d0f763c3c30684c51469283e23c8b9b23d61a9c25c878d0fa6283c392c821043a094412d94a103fa1d8c3af872500620c4486b4a0f973647ac260878f0d720adc3dd87cf087a169445c8b551ba23c8c4fccacb0c1b10f446187bb056e082430684b311f912e63e984b913f22e6c3dd82b70f9e47ac21e873d117208243c78257192a23f46e88ecf223e035c4368fa5224112e64fc8b9b0f760adc3e791eb087a1a9c23c8821001a055c46182091436283c3c788fd0bb6292c3068a170d3e057425c96fd050912e610482b70f76230c23c8821173647ac35389f902ae286c3c78a4b0f9e10f40068a0f11fa183450b89270f9212e42c985952952442464f8aa3080518363dd85ed0d721832525c7170e3a285c8548a1493f300344fc84af141d27e65cd87bb056e1f3c8f5843d08f216940068157118622e410489f92596095c64a822b1ba2066c2628f23096621b24fcc4c108f21694006815713f22e6c3dd82b70f9e47ac21e88b904ae32546e8819b095e3c8a4fcc4af14a126aeb8a87230b8a438a4b7c80b10120c3c9e647d382ae27b23c6c479001a055c46188b917361eec15b820904ee25bc4d58a7d1cb6293453389f90f1e1f4c5aa855b0aba03f443684b30f1a35bc6b049ab88f2208400687e502ae237c46188b90f760adc104821d0e2e249c1fd8a531842202c6748d3713564e143bf85750b2652141289109093a16f411584db212a4c8c59c8a4b11fa14cc2ee85571471294e17d830f2c0a4f340ae914f101126ae38b882119d234dc92e94bc92df11e4410815711720adc10e89ab01e635344b789f8949317cca3c49f984ba29f24d5c479104226ac188830f00621254391875c935711e441089ab2da6188a4d5c47910424f343928d5c92df17cc38b869f22ce255a4b5c46f2212189a306c8c31e361a0430644b38a5612cc06a94aa88f311e47fb49278d421a740ae877d19ba0a12306d351051509663c788b90f760adc1048257192a447c90e41578c1a055c5cd91eb1cb61ecc19d88c30d4e249c12c86bb14ae384c524495383364cc41da49278f2e0cec40d895281f71ecc07d8b9b056e249c52a90a71489249e3d98b9b0f920cec4934953984a1c5c40582fb016658142ce815d08de1a820abc1570f670034306c0fb13e10ece1d297b882af)) (q (ReplayFast.packedGroup 6 0x1f3c17d9635055227646e48af90ea90126070807b13c611d44f580bb0f2e27c43da8f830f321df461a89dd09ee0a4c4f4804905e6431c38c89e11dca1a748db855107f6474c48842f38f320a4c4f4804908ea27ac1c180bb186a277407089e31f061e5c4f882f309ee27844a891b70de635f2179c0bb08ea27ac14989e907060e741d2879900923034070877f0c9225143c0877f05e6043c082853f004a0ee69be9450852703844f180bb186a277427b8f8307721e5c4f8807b0f6a1e2c3c0877f0efa17943828c4d132e26544cd865b122625045cd894b126a26849688fa30c663c3444189e1137a1ecc6ec8db310e2007445588fb037e1a3464c83fb089a1922070c47513d602ec3cb89f10f6a3e0c3cc878b0f021dfc28b883301c213c43178c350dd201244ee89e905260ee427f84df0bca278477280a50142161494285d9120e38e424a8f45293118be27880e108ea27ac41980bb0a2e1e5c3c0877f00a6378436684db09be029405092850bb2213c24a874d221a25b42d19595001238e46f1818089e311d44f588330f32349405d8f830efa2774278818f2fa913c64ee8f3b1f05038623a89eb0176145c3bf91110efa13c44f280e1182209ac70e44f18dd24b1223acf830e7a52fc05d8c352fd502ee3cb89f10f6a3e0c3cc878b0f021df40af89df13c2155c2c284f113ba02eca5f89eb01da23e437d8883132a339c4de8cad0582278c85f89da81771e2c3cb89f10f32057c27889dd13c2277c7c180bb137a11d44f284f50c5e278c1b9c38d06e518be4ef84f502be2784419804526e61a9c69244758f2e27c43cc815f13be27842ab8d910f6a1df423a84f5234511d63cb89f113c216147c187990efa25a46ce86f313d20e0c0248a9706fe1a744f18d6d07f6209a05dc4f113ba1e5c4f8879902be27842c289df0aae1ed43c0877d0176276c27a862f13ca220c23a89e319d63362317cf830bba02ec3c5879713e21e640af84f113ba277c4f085571b221ed41b98995071a2c544f1826b08e90dce2c2855712d218bc60d8f4b1d2e244410dc38710dd02ee27889dd0f161e5c4f8879902be27842c289df0aae36443da8f8306420dcc13489e32352307410d89e50bba0e3458a87ef225624c405d85b5182e35244c48b88843720d41b991a904d21e5c4f887b50f161e043be90991936468c17080250fde51f4050821a89e31e5c4f8879902be27842c289df0aae36443da8f830f160ee427889232cf22f4c74b891112260e245cd88df132e14d404485850f6a340c3e787cb1b3a2baa5e9c3b909e2306a4a2c9a11f0630d44a24baf859e391203ac0750f952e9e94d92a890ef21dc1538b87816250025b6ca05000e27da5a1c7c11605114e2fc8452967f099c3dd4b39904652f2478c02f288e44a21dfc8f1077d2c4e2798b12965742dc3044b13a0d64b5a588c7b51ff12c06255854d0a0a31e22e3d3130b8d2bf69be806d80da029a57cc7191cd52bae0ce912095cf189431487850bee17d4374942504992aae088826703fa056c55587bb00292aae133811103fa056c17086db293618a2551c2a90f752a5e41985f300920e0c3ae849522121a72549c7b90aa236943e785330a6a0674218808b22412a2e1bf838289bb057c28b882909b9299663081cf173d29566bc89c894a71884549441582fe05dc03c806f082a0092527c7eb132e34d47898d912e7d293693589e4941f155c507497f8bf218f4b928c4312fd292e4ec8c93132a055c4f74a3591f6102a507c95513dd0d261a4815902b6048c96749f9a22e350a4d5c235053254c24b0c62506da2d2a4aacd3b13c9254e2fc8727124e27bc00689e106761c9c5e685f9124e00344a98ee500f6276c4f18551017e13ec2da89311736237c29983fb1b4a1a9c4854953952e27ba493c7990c7a3d346fd48a98ad23a42431c86300212276136974490b31e6c3e9482597821faa400c4e3074a0e7480f936c8fbf12746af93cd24f21c8c01880c70ba91f4e4108dfd1ac61c8c70f47bb8222091c3c2976e8f1b20044d5475585421a0600580248ce71ef43f7460d808a142c62a452b872a136a294c55120b113165e882648973257c600874b1f5112ce2fc86c71de111e6bf086cf0c425f7c220963687af039431143d595ee2582148c5f305210ed6989823c86c742bc2da430394c6141452240018be600045f7425b8a2a1dfc5e9425997a60092117c0771611064e2868c2a831f188c082810f15c103561078d548137107c577408d8136000c4f8406b8a2a4492001c0d50fa61e3c001813103262e6c3dd82b70f9e1e3c001813123d610f4046819b118622e4104825d1ba62144436806b1122226c65196a101fd01ae5cd91eb0f760adc3e7843d011a066c03588c31172082412e8dd310a221c4890889111565aa206ac15713da169445c8b9b0f760adc3e780d504ba37443c787bb041202345cd82b70f9e47ac21e895311fa066c2d288b9045613140c98f2281ab02345cd91eb03361eec15b87cf087a1e3c03588c311720824b7d8ae704b6300c1158dd122420354262818e832702345cd91eb03361eec15b87cf087a0964339418f8a563c8a06acb9b23d6055c46187bb041223f41ea86812c09023645c8209056e0232035c8b9056e0824035808d87ae3532035c1570136501403588c317360adc0ab809b0e7a) (ReplayFast.packedGroup 6 0x502a511c0bb0fd525b627d94ea92c701247d745ef874617bc811933b002525461da823d072a37d24a2c02f0e46377a4a0c5f317e5035606a8038924740d426f49158bf21ca43524907805e1e248f38db4920720ac13748fb873a2bba47cc0490b3a00c4a2f8eb0903b20744d245fb8bf60dea462c6df2c75127ea3297b9210a127a455c77f109e327a27bc3a509ed21be0248a22903b282c3368a18835706ac40e484f82464f0a413c01f1536069c5a647b3928e47da3ccc1110e7e09ac5bd84d91cc91e5e0888fa08c4f197c31347558cb2269a37dd68113ad1b9e52b8a9119991afe87383348d13098c05f90e706664cac19a465b938647ac4fa4645ad7e1a22231c21f08c518ce99d920c89ef1b6c3144475a2ae51ba22bd7b52bc10ff604c8f2281df00ac03e80ef00120ff423a821108ad11d623a84b502c20ff4077802d096a354c27b445788ae06e2317c7810f0a474229fc07d171e0ff41858de901de002403e84b50d1213de27184f1003e47221fec0ef096a48821ebce5b0f9503be03e8b8f01de2bbc25a80b307fa0582077caef00fa12d47e280b3054e1d1407783d700921e221ebc4b515de00b47e280b302c2108c010807d0e8a4dc46f184e309b613b48fb800d05520f5c03e8de917664e9c4f78e5b0f9a26245e8974e896f47dc27144639b8a29f21ebc07d005a12d423184f715de12dc153877d02c20ff4211874508860f5a1fec07d05423cb420b956f07fa009227bc4f700ae430a27bc39d0bea0024231807d005606e41089673171e13c6004802b096a060c0b084e320ae104c57880a525ee0be225bd473096e1d1226ec4b5073a12dc9b84475896a3f12231c07d08af02cc5c7444d95ee4bc43eb8af108c61884344839b2d7d103635c86b710d10f5652f93a10aee003452843459cfe27b2179c4b516110a4e3c08c1502221ba437385d4850324d47dd422f8df6410a0bcc8df17363c4c67d87cb0f9e14d429986bf0d7a022c1b28457003a28d2097cc2301d9047615f95b881c31bcc3b440bb9d922842024c79713e21e643c58f83009227bc0a789eb0df602ec4ec80e100e600e426e8d89133a216c097961b023904be03994e681c33e0c02489ef029e27acbf580e113c61e5c4f889e10b0a3b9405d804913de3e0c08e8fb729323e1c5f889e881c301244f7814f13d63e0c070978e823b01244f7814f068903864f0804913de053c3cb89f10b0a1e6405d89d91686265c4898f8325a227742d28d351dca1e043be8c3501da277c4418178817701244f7814f13d63e0c3cb89f10176008400f811d13c604bc4f088f9132e244c070879713e23e0c02489ef029e27ac05d812f13c223e44cb8d350f32020c010801f023a3b94a608c3513be05e6418973e825f0b7c3c0877f045d04760a78be91dfa5a7437540e1a5a2277205dc04913de3e0c0a789eb0f32194c4ee94c10efa362c011979480933e0c3cb89f10efe1ed405d80e113c601ec140811d13c23b942a8804907f64424299891d12264b449c189dc809303844f1811d13c21544772804913ca02ec23a89eb00a61e5c4f8807b0f6a1e2c3be817913b204bc0bb82931c96009437984291a8a339c4ca8b9b11be369429a86c301164d12149c281017611d44f5804900a605e44ec812f02fa00c40bf817701c2278c08e89e10aa21e5c4f887b50f0201bc14987cf05520a8471889db058226f402790fa852703844f1811d13c21544772879713e202ec7c1878b0f021dfc4c4898312262dc446e92d120fe2774052851909bd04be3c0877d0d461a946f0812f25da4b6a0bcc0e113c604744f08551009202ec23a89eb00a61e5c4f8807b0f321e2c3c0877d2492276c0bc8fb9052631946f086a282f305e4844826d03fa1c6c28c8b7485271e5c4f8878b0f021df47dc91e518ca09a472582470de6221208ec28101c21dfc32480bb00920a4c23a89eb00a64b6c3c0869927ea0474ac089d8823b02ec024844d08ea27ac02982930d32107c4f286f31f0603844f1879713e235144cb89410c9a2774b1e899b126a26545cd871b0bba01ec3cc878b0f021df404696671fe626f481a804f004a041c27d80f1023a04b43198131077a245405f8bdb12050a4e1798049017611d44f580530f2e03843cc878b0efa1a7c34e8417083e0a4c0128f5102ee11344ec89f1206a26f47dc815702f2235c76a4293817611d44f5804900a61df4179869d083e1a7c7c189e50bba1e5c4f880e10f6a1e2c04283d513b20a4c36086c310d2103406980e5194e113402789bd29323ee443e8131118a2452226c77f2102137c28c8fd2881b007c0c0821927fe2e3a1eac78102fe4df41ea42f38502012405d847513d6014c3cb89f101c201ec3c5877f0d4e3784324868f0526276403b840c85271e5c4f880e100f611d44f580bb0f321e2c3c0924b13b605e46328fb8850302ec23a89eb0092014c3bf877d0e320a04863970112c6107436585490a86191403b92a32102392428c800922190a0605d847513d601240298719089a3e0c4f285dd0f2e27c407089e300f61ed43c5877d13c23b942a882931c961a7404286a71a8648fc4c18b7111ba2f9c895853505023a12149c0e113c627842a88ee5017611d44f5804900a61c6422689e50f2e27c403d87b50f021df41fd841b082214cc4bb88df116a1b044ca898d17ce))) (q (q (ReplayFast.packedGroup 6 0x84417d8383181a304c1cb823f00760a821b9d5ed13790d3e5b888dd20fd086e26080ed298103ae1a7821b0692278c4f887c9098204842b0804900f636141b983cb024e17e4263829901d60f141e183e70fd64d7c379863f277e05f409443e78982278c4f8834f06920dcc3e48127098e0a643a389e081d717e4881863d0c86085c07586f30e52487c4428e4486e736141a7834913c627c43e484c10242158402487f71f72276414c8d9106e62e2c3d383d686e70ec41e283c324a21a9c72d90ed16ce1c5409485f901d64efa1a7c21b0692278c4f887c9098204842b0804901da17c409787f71d7201ec6c28c8f13b20a646c891a30fd61bcc31e863f07be3c1a10dc34913c627c43e484c102421584024821b01da17c43fb807b1b0a2bfc27784a9195a0a648d1891113c21fac6d48974843718ac1a483d113c627c43e484c10242158403d8d8504360d3c093829913ca17a44f08d9124d61aec4c4934f137a0dcc928421b9b0a18ac4f887c9098204842b080490fee279457f84ef09520a644f0821b12ea0ec45c58e5b07ae4d3c4de898906e72eac74a434986e61bb43a08d8513c627c426085c9053227842bd8373043a18b43e48121009209b43fa83cb0bf2114c3d687b106161d1c3f5935f0de618f41e183e715de01e41a482a08797278c2b084c107951d06316874129821fd66c289e313e213042e4829913c215ec1b9821d0f9204842b0908903fa20d42768ce10de6293a3a0c6ed06e517264ec89e306e642744c48d35098208742b093cf2e7d0dce31684c113e2278c1b9815f00f63ae42e487f7137917262b089eb0e8227921b9c0490c5a278c26089e106e6552c75c89eb0b9227923a3c995173629344f5437380921f244de8875107e278c4f889e1009218b426087f716ee13b46c189e706e62792316c9e313e21f2426081210ac20124316954b0dda1d1c3fa89e10af626f428380bf04d62a8c67147f582be04ec4de47478092552c4ed46ed93e21bb44f1462d80921f244f889e30c5a20fc43a89bd0ddb1d1c4ed462d87a2278c4f887c9098204842b0812f04da13b403d8d850fea057c6c8862d0dda468c58146ed8ac21f242ed85f319ca2c2c58392828c5b13046c2860513e21f24090856113d61bb42f9862d16151fd61e885f10f7627ac37689bc8f771eec5bd83a105c11bb630285610c5a32b43768d44842b003410a47f18092254c60f47af80922d72381c2bb1dd1034605080d08a1727bc02488290e06142c3fa87f1103a22fc4ee89bd067620a489a803913c2053c10f89f113b21f04190804912c61ebc2768d911b0a26ac4cb89130b0a3c0ca75496384d638aa469c33b1b0920765f089ee8fe31fd428589ef0e061fc419d89f113b20aac104814f12c6460410f87931a0a265c45d8afb13bd1fc628587f513de20a402488bf13ca27643f8833b007227844f8820905fe41f474d47f18fe2277a3fac9ef0e061fd2285c9ef0e06142c3fad69d029e5aaa285c9ef0e06142c3fa892b13c91fd641480491742053c3028c528a1720a428588d3007235545099135141a1fc44e0450b9052053c024850b10ea2072285c9e1029e33dc10f8a170a1620a43ee450b94160124154850b1f5e2832285cb3313b22704104833b13e21f04255850b163a22dc5b88c19199617ac2f68585076e21247e387f496670cec5994cf7938220a44b18eef141a1fc4509470393de0124870421b8f2624444898b79132e331410d84cc8503265c140899a81bb01e4150405b932a237c4cb8d350ab21334044853480b321a469a879321ce2af48268703060221f406e8f79099e016c02c833299df44ac55e4ad1a10621a222ac45515a12f0e0248bc299d717e40249787096a03bca7f96b306da3cba66ecb7112d13336499892f12262dc46e6946312d12cee59d853f15de2bb425d412f999a01247b19295025d3336024883721bd17be28c85ee983f00342fc87270c7e18f41e283c3277e074e0e98c1e997f0724408880f0092210a652c02b062a06e264cc5f51a19084e10991a6991f20d40248ba11f190a0e141868698cb0124aa546038be6012439386031d9a18fc6f292930d3a401409446a98d52297262ac3a30a320fd2622c2fb05090fb6088804916ee412c62e879907da242256cc04715b10bce02482f282c3008420b9527261a0582179c80d10120c5439188f8813712d473380772016026c17941c5838a305a61ad4831965033617280cc970718841d285cf970612b2056c7d7014a06c40128d23088e173c056844909b6327c99691d723ed1e7e3cf899298531e0c26f4c2589320fe2610c0ef08a530561e2849307ed304616191c11309300e38e8a6526693006a3d8d3697e305dc87d4b87903e0cec0248b952c162e1c8ee4be9a7ba125424d8f5b00610a0669a891305012f4e02493fc8e831aec7f58d428ddb24c43a043f5ace618841fc83f518da1bb21fac62107f20fd43688cf692132b0400a890894a314645284bb392ae493a484c11104d6412c4844b8f817e338a241c7b5058202fc67185670aca1e4c4c48983131a22ec4898b71126a3e8c89584831d862af25bac5f300922d0e129839921d52c56243896792ce4a9a584cdf515dd2be61089072839300bc015859c81bb036c06e81c89537237c4884a918aea151c73b4a518746408c7ca4a358092) (ReplayFast.packedGroup 6 0x133401f84cb06fe0594043939100f6012400982f30ffa564c14d94111ae652e448889310693130475c85b308f632f47a5429b82ca021c14d42f3ae6e28d447c8b4908d60fca10ac4c11d72059403d89e30ac22de469a89311312276c04585b522fe5d320b2c065010e0064024881b0d66059400988c9069208441798d63042a378c059915705ae202c43b849928ca1c5c0c184490012461a1a4c065003201ec46489e306870ddc4ec42158092206c6b182f329aa5004249933482cb006426097ee80cb26f42608eb9010e01ec00c800d13c21ee425589e30ac201240229341120a34d460c88dd1312279c299853518ee0fec03289db103e05941d4907913b24774186960b039250044d082150503193c4f24215a72200342608049282200344f084ab183653ac1d8821503721d141cb8b0882cb006400689e113c64d042b087b91a6a262463b889d13b5021e140808700321fc472d816507190a060438019001a27844f184c10a3a351c1a189ea82cb00644648233010e0f2c260807b003200344f087b913c615843e483d9001a012439385f9069a0d2431f40878796006400684c100921f242f8816502762324043872716ea180c3ff834c810f00640b288c90276130475c807b001a27843dc84ab13c61584043837f09962de469a893113122c8c04540878f9217c42b08d2d010e1f2a0b2c1650982006440f8eff0796004c75c807b001a27843dc84ab13c615844de8281120a2de469a88dd1262262429a85b3214e33cc032847b05522764705919b1d150a0626084ab0ac25cfa0b2c6050796130475c807b003200344f087b913c615844de826f13b631dc16094cd131226344f58d35122624d40b2876b05010f2e2608eb9003200344f087b9079622741f389db18f626f21f3c13b07d90f2e00c895300f600344f087b913c615841e588c907b30f5c043c08713b50f2e00c89531cb60e3600689e10f7212ac4f1856109821e9c90d434d801a32fc31f812923ce47c21a1c7b9095615841a14349a92a4d321a1c4c11df225520b2c7b90956158485389891306263469a88dd126a133426585330a6a12042198cd506c20e4475b88e1111623d442380eb08161be40b28b36850313bc7a58e9d1985022e66c8a18810f3c544c6403b96e223743f787eb225614cc22d8c168033361426089e3010e278414c89d902be27c42b0804900321fdc7dc954b00f62bfa00cc07b0982006401d89e3010e278410d815f1df217c44f887c90242022a11fc37f2405086e0af85f11e9d022e2b092071c6d021e4f1856113e2021c4ca8b9b1a861f2426081210af612ac46f853308621f3c0ce85350116266c49a803b0c0a086c1b0801d11d20e4428183d923fd086e04389971a6a278c25580190982158477a84ca810f278c4f8857b095600ec00c87c90ac2021c10d823f09960dfc140838324490a064f88d832bfd08fe2608ef88437278c00c803b010e27c42bd84ab0f92130409085611b0a1fac3798ecd0762086c3538edb06fe3bda10dd25113e103ae0448068810f27c42bd84ab0c0a1f2426081210ac201244828b791a6a237449889890a6614d46a187cf00ca1a9c154805b1c7a27742f88cd50c4627ac54987f70cf60dcca5687692a96276417d89570545016e0ce8535011614cc21887eb2256116c56f403b8076279400c96a518ca1f4201dc01913c627c43e484c1024200ec02d89e10532547c5f3405b807627c43e484c1024215842bd89e513ba140c6648b791a6a24c44c48d430f9e016c0ce8d83225611f202dc7c9098204842b0926b010e27aa01dc561132a2e6c02d803b13c1021e3fb837280b71f2426081210f9e057c14c95350fee48ea01dc7c9098204842b089f1132a2e6c1eb86770f9e350c0ce899b126a237c255857b0a6614d4218808b0076289c66a9120807715844f8857b133624d44cb8d3519923364505401993c627c42b084c101d6057c6c189e10af600ec02d80191cf2492450a838d142500664f1834901d6086c39e89f10982057c4f0857b0956360c1e887c9024215844ec823f130626345b888dd126a1fac89585330a6a116c55e888d00d2006404384550b6d08fe26080eb02be27844f189f1214e0aa43e48121007615841eb805b0af6360c75c86ed047e26f43f7935f04220bec82782a102ee5dcc87d405b80761304075815f0b36278c1a4821b13e227842bd8d830f9204842b0804906422d7c41a8fb91d72276402d87eb0fde1bcc17d8ce103f607d41a18d43214e1a9c154875d05021264249834d119e00c21a1c4c109561e9a140cd430d4e1d7424c8493004a00c403780b480b715ec2558561132e265402d8d35173613344f28d43214e59d41a1403b93c60d24075821b13e213040af89e10af612ac3e48d8302421584024803b064204bc5af8835191e1ebc27689d90502265c4ca805b1a6a2e6c66284cd1a86429c21d8343808a4b5a140c4ed0af612ac2b087eb0fde1bcc17d8ce103f607d41a683431b56426401282810d4e36949b98983007e237466f80a68503315c3ae403b93c60d24075821b13e213040af89e10af6360c3e481210ac23ae437689bd007608fc9dc87eb0fde489410886f305f60e0c43285f305222fd4730817d03fd08fe2b0899b126a603201dc4c113e2057c4f0857b1b0601243d8828100924ee43f7922526be)) (q (ReplayFast.packedGroup 6 0x1444ec87b5058208743e484df09b60e545778ed905f63a8c4f1405b8aca48ca028c9f10f6a09dc0ab89951ce9012e4ed804b0a2e01245ab94c100960144045805b13cd022e1e785f3031d016e025886f13d60cec4f887b5009621bc6c189e90bca3ca4355957124b6262c4c189d9129e2dc402d8e33244a30c44f08407080a14b42938abd247e082c424405180a2279a02dc51700925e1c25a84dd22e251ccb5f4051809621bc444404b8032277a01ecf611885006600c833b13e200f406f80d10bf23ca40768e5b00b6012c260804918a62ddc02884ed13c24a04045898314d2299c70b8ea71bd503b626080df0be2057c4f084ab00320cec4f8803d0be63ca4025858512d213d43d240df8092006402d93d901bd022e2ab84c11b22022c94086bb145a0e2c668896881bf03b400c833b01be012c3e484c1024213d407d89e11b22283a07dc0190676361406f803d098227c414c89d901f6396c794925b13b503ee00c833b09820a64a8f89d902be012c0768d8501be00f43e489f113ca276c83386bb2c92496c2ba86f300924a340b0897e81db00f44f540df807a27ac025805b098200f44848e2081a313040af89e10f92012c01e8019067627c425584f51b061614a758b612bfd021ea8f90cc807b016c3e484c100320cec09089f100922bd40af89e10956155c0438b5716be13b46c1803d234626ac3798a970b0a489201ec05b003220cc04380490f5a1304025948f16be2d5c43a8af506761e0c3c285f30bea00f406f80ed01a251dca2840d1aee6002c37480d11ee25102076c031063a47f4a43800b0dd237c206fc02b07024cd424d938122ae4e6c03c8ae70342574201ec0190676016c57a80491b062d7c260815f13c2155c4f889d9007a276a068c0231a35022e66e8982810f016c00c8af5009220cc43a804b18a1016e00c8087106e016c04580d11c125302068c08b00b6012c629408b80b6021c025801917f21f42043c04b09820064024808701a220cc04589e102be17e47818715171609bc18f8c37232e4c72068c9bd00b61f2400c833b098227ac09083c701a20a64a4c89e50d76011480840d181162782043c05b0982006419d89f10092361404589e1053201444ec89bd04de13a441987ac80b7021c4f085570956012c3e484c100320cec09089f10092361407680d101be2d5c276858529d624444898b9b11be265c853805b1a85037e04389e101be03b600c80491b86022a06fc0ed010e012c26080d101bd03b604389e10032012427687ab106e022a06fc9eb009627842ab8019067627c44c88c8513cd00ee01d8904810f012c260815f010e03462f880491ca5021e00c88d3003201246e184c1053227640af804b067627c404388331e06034437981271b1103462f8804926a63b3409f8960810f130414c80190092370ca9a89d90096086c19d89f1043e021c4ca9530810f13043e48b9b01f60cda025c7c90982006419d812113e2012428d80870f622d5c076812f01be03444f0815f053227646c2804b1356049e4ca80fb1379012e2f880490de63ca49a9804b027e188a068c7c90032146c19d8087025e01245ab84c101be022e4de855713b65d6c30740878032012404387c90982006419d851b01be26f43e484c100320cec28d80df01160344a9a89d9024e082400c833b13e2011409682551e3e47b435d8ea6825b006419d87c90982048450986bb078e3df2093c019067627c411d8f1f143103463e484c100320cec28d80df011642fc26389f08117006426082770532022c068832100320cec6c289e10f92130409089f113d627942c285570d76350c4c184ab007503463e484c100320cec28d808b01be0a644f08557024227c406889f9131234d444b89bc81a327440688a1881bf01245bb812681a3006419d91a113e1022e02480879066437a032c12b025a07640ed8e6a803300644f1807b010e0d0a00cc06511920062043c16513d6021c4f38019001a27844f18c7113ba05940328019170e084403d8087001a27843dc84ab13c6158426080d101be3ae410a84cd099600fc1bf81af02f224444898b9b12661f2cad0808a82f3130475c93910f7212ac2b087c913ce27ac1a4893102f223420d7c01322964aca06fc165010e01ec00c800d13c21ee44f1856107ae263449a913d01150346068816500ca00645c3821100f600344f084ab13c6158426080490cee4a7406f8eb90536092c266803f049243ec126914b004605dc0d786a125262aba125c16500f6006400689e113c615845bc8d35126226244f2926b0115037e02484c100320034032929d0cee03445c38211010e01ec4f089e301be17cc6098de505360a4434e8025193247e401b800b005a5272068c06500322e1c108808700f600344f089e3098201241258677253a1cbc3968031062a034406f85f318260a6c3108bc706e201e2068c01904961cbc3968031062a0124260800d00ca4a7433b8b87042201ec4f089e30536378c14f80d117e10a6e2608eb904ee1ee425585610552455c3e784291312260c4c68d3511ba24d426684cb13b614cc29a8f9d06c2113a068c0d1067d092e0b2806500322e1c108807b010e00344f087b90956278c2b084c11d720854266803f053609aca63824b0552044467180bf18710a6e00c800d13c212ac2608eb913c615840328b87042a) (q (ReplayFast.packedGroup 6 0x20c400682991b0a3c944ec40518096278c007800313de0a544ed80bf09f601ec02483d1090e16e449989391a6a216c02b89df279e147439f8d0b2e7e0144a734057809601ec4f184fb090e003c00189ef052a276c05f85b91272216c4978b7100920f4442792450f3217c402b881313e2539c6668caf13c227a4226809a80af003c00189ef052a49143cc83c7137a17c41e888ab009601ec4f184fb090e276c05f85b91272216c498894b11be1cf402487ad01aa3bbc4f08ee513d23dfc10f878925e2276449682ab1d7e0bf47ee8701066a04fc0f3862318761a9c141853880071cf400189e52d4600644ef87c9009601245e18b6304da0bcc41f40038032277c001896513b9000e00c89df001e1e644de8b110e7a012c4f184fb00f60f442438015115603f44f88d8502be09b46a5805719a6333400189e080af17c43e480490aa2278402b8b3b1495015e2f880490de63b3401e8dd50c91000e498892f00062dc44ec8d450a7e087c01880571bdd057e24389bd162213ec4ed83c7017e0b042dc8ce3125e24e42b2856722e6216c35f40fd8096278c27d800f001a254c5e689e128ea276c2a8903c80a30a64418404b801e0124285801913be2e6428b873f137a0cec4f889db199e27ac588804b13ca2b1c4c18b711b0a30c45dd8abd0a16003c00c89df199e27ac28b873f137a01245cc89db1622012c4f28ac713062dc419d89f11b0a03f410f913f2d561bcc31e83c3251a048c64f96b31cea52645dd898903ca0144273887c81fb0cec6c28049173208d4a988ceb00fd0146285800f009200644ef8b9913b6145c39f89bd199e27ac588804b13ca2b1c4c488bb03ca23dc471833b13e2260c5b88d851862345412896ab07a223744c5894f122624fc35d8051040a436430b8b5504160dfc1c2842d2c52006c7758b9713c10146285800f009200644ef8b9913b6145c39f89bd199e27ac588804b13ca2b1c4c481e5114e0cec4f8898316e23614618898b129e03f407b8849096221f41039499041205ac84389e9227e33ac4f08ec1176d012e00780490a1600644ef8b990a2e1cfc4de833b13e2276c68a8251162217c40c786a7158a260c5b88989117632dc4ee82c1199e27ac098884f1b0a22ac27f8c3122e62af444c86050a2e01245238ae109be082c0c5803f0bad003e024815f001e278c2858517252a2ddc02589bc801f057c4f38049001e09b4aa58bc32fd9003e0af8049001e219c28c85ef137a08bc4f782f300a108be2f7814f2981003e27d93910b4a01ec4ed80bf13ce2774007814f13d6121c4b383130b721dc4006892f13e22dc4a86400f93ce277400a85a500f6003c0af89ef0aa215944f0822f04d62f5479d422f93ba279c4f7800d13e2194c4f58b1109f6276c05f89bd078e0b04751951f0c9a279411788d91312246c8e08ac4845f12d402494731176244ca758779045208ac079803f181a42041ce8644801f08bc4ed80bf001e0c744f78b110b4a057c024807b09f616d4499893112262e6ca75886706e508be00785a502be0124136954b178627ac03d89dd1df625b2007c31d13de2c442d2815f13ce01243b6831f04da552c5e189eb13ba01ec772822f001d0c7e2d2807b13b602fc3b6831d13de2c440af89e709f63b9467185b5001a419c160892f13e226f45b890db187e57fa18ec5a5029e01ec9c884fb063a1dc4772800d00e627c44ed8d072a190c760af84fb0b4a01ec0a789eb13ce012418f89db063a02fc4338b1513b90c7e0af814f13d609b45e189b6863b26f40af84fb2722169403d814f13d6279c02489db078e02fc2da8933125e22ec4898b7129d613ac5b18519077a0eec40989f117ca3e7c4f08965157e0f6c4f2803f21e1057e4ef815f0032278428584ab13c620c418e89db063e26f403d8854863f277c0af89e10032142c418831d13b6278c05f850713de053c4f3804910ea020c409846113e10c764ef801917a627ba189c9e300f63b944b342f393b60cec4f180bf001a27842a8801913be279498189eb24d6263449a807b1c310a6e4f386510d162aac4f542558f6a24cc4c489971aee16cc3e587cf171210dc96b424b8bf256aa11dc7750bb62e6c46f91690979086e18a831300621c8c364823b163611bc10d86a084771b243be869f04370a3c3ed42158e3a536c46a8d1e839b35fc38e879b039907de3e587cf23620674891418591722ac20a8c495093620e4b3b82e1172202ac0648bdf02a1033608890cf175a4b0c31286a708921e1c9899461072e0e748ae836f06da00fcbb98015030a056c2a480cd1c4a07f44a3872703ee27bc4ef90530afa27c20ecc5a90b4e423a0d7c997133a2f4442d8bb10b5e0cba0bcc577223905963c0896e82c315ec42b415789c600fc425412d8746145424e8cb70e71049e53b8a5903e2369202dc7bd1f6209744b989851b7a2e6c6ee82c70e161c2402d8ade82432bc425640fb8802155429940ed86a21d641aa40df907207f46c9916681a326c46ce89b281173b6426f405193e21ed402589db003201240458d830f061e1c4ef8bb7096a3dbc4f0805113b203444ca8b9b0a52278a068d35f2449022e025801913be022c03d804b1b0601444ec801913b60b044f887b513be087402489e313ba02fc2888ce30aa2137c26d89e11f0a137456d408b8096360c4f889db00f6) (ReplayFast.packedGroup 6 0x279c38e885913b2019c4f78bd921ed019e03387c30aba0aec29b8535080e10142ba880f05f60a1c146820d02ce2afa06ac00d1dca277400189ed010600344f084010f86000c4f6894911ba195c4f3885913b203544f7855b0d6e14cc34386830b0605a40b3957481ab00344f087c321ee32d43538ca113c902de0068ee513ba27843e1800313da026c4a488c10cae279c3cd871d10b227640b180b713de464402490cb0552311205bc1630f86000c4f6878f0d720ae434286870eee177c14589e50a62343c9ad409b93ba000c04189ec801f015c276800313da01cc4ee800f010753bc4b888210f361c744b7807f80065d3a007c851124a01cc00680571dca16944ee89e1007227a43e184c1000627b446088dd0cae279c3cd885913b2003c68f90cb0f924644024857505f615cc1548c72801f01cc00189ed007227a44ee80570cae279c38e879b104200344f087c312de4c1c4f7882109da000c4f6879b0e3a2e7c42c800f101202cc18b89850b7a4cda039c9dd13d6000c33489ec80b34bf49e64049a6924ba4a4c403b92e6237c5cd87c30aa2369433f80908073000c01c8523007201644f3803b134213b4024800313da17cc3454049801a278c4f0807312e62e6c02489e50006192c4f6404980922fba039c00313da322432589bd1552279202cc03913c600ec4d0800d13c213b400189ed0f361c9c2fc80590c7a18fc1d883c302464d9c456897b191226f4037d31311cd016601c80578006148a01cc00313da14544ee86690cae27ac4f388210071014647d848c8077000c4f6803b13ca17cc02886c717de19bc4ee40538f364d4a028c00313da19ac4f540498d4e1b3c6d289ee8077000c33289ec807317e43cd8b42801f25bc30a90668007000c4d0800513ce0a0400780050006004c01c8a5113b900e600289e700065f52007c003000a279c4d089df003227bc0a7865513d5001602480050a1600644ef8ccf17320162002c00300f6003c39e8039001a3b9400289db00a227bc40983a71efe00ec4ef895f00ae1f4201dc9e113c6000c4d0883110aa33644de89311272020c46f885b13b214d468b827b1d49001601c800d1dca278400789e300f6001400189a10622207c87589e91efe00ec4ef8019106227bca6189d91f8626f4738973f293224145bf88dd01f203d4299853501f6101c9a8403b903e000c4d0895f201d00e6007873d0006012401c89ef0076014c02b8e9f009601fa01dcd850e7a01ec001804913be4f3c037832100e62784418803b097e07a428e403b93e21efc0018fb900765cfa037c9df13c6276c0378083053226f4418903e80df276c4f8800313422764a8f8ef31cf1014e01c89ef1b0a27c4007807b13c6000c4d08053010627643e08fc313b6547c7798e7480a727bc00187d100973c64481895e8073003c00189a11eca00644ef800f0e7a1f2400189a11846403a007c9e309f601ec002802b000601244f5814f13de08cc00c89df001e27c46c28fb913b203bc4f08ee50aa2012c69785f1097200e46668ebd0de616d4783812901c6339c05b84d9169a0aa403780a6809727ac0a789ef0aa2000c119800f13e200644ef8b110c56014c33b804b248e260c1b9400f800a000c024881b299a1c74192826e800b026c4ef801913de00140078fc31379003e04d89df0032142c03d89e3000a27bc03988311056003c4f580031342321c5bc893119aa277433089e50be2097c47c8731124d026e002800f13d6000c00989a10136324478c8269185a3d9204dc00f00fd0016007800500b3016403fc9dd13d6000c71540598a1600644ef851713d6000c4d08f1904de2e047b24005800a003c4f5800312990016007805113de27ac00189a10be2015c33689dd000a249c409873111f1015e001805113de27ac0098057195214646338f9480af000c7104051800627ac00989a10f9200644ef80510be2315480740518032277c3e489eb13ca5a8c179883f12bd003e0018049029e4b044f7801913be333c01c80530bf22d9c5c581d30466012c13787b11e3201ec27689dd007a5f34007404b80922d9c0e98b8b0bf246f401e8b408073053c4f7801913be000c024813b1a5e17c425c8ecd26a63c1c26989072829003e0a78003134226f44f7801913be333c4f18b1113b609bc56294cd090627c2001c049001e012c4f1807b09f6000c4f5814f2292552c4f789bd13b62c4400c82c1017e277c671855113c2003425a805901de4b0401c807f09723b3457694291baa12ec1e44039809214f42fc8b8b2d660db425d40038096278c27d807b001e012439e800313de0a5402889dd00ae2f0c5b188670a32204c4de89f11b0a016401c89e10f7e026c2fc8453005a03541d883c31b9a2bbc4898bb7132e4d7a06ad3bb028e190a04dc00313de01444ee804900ae2d8c40989f1001e012c4f1829510ce26f402c803913c21efc7728519196e27946c2873d09f601ec31589e9043e38dc4cb899512262eac4a58dcd1d2a458a01cc049184200e202cc9f113b62764a8f87c11da1015e02589e3001e000c4f7829513b602fc27d807b0092277c9e78057137a21d4041881313b2547c4f88d850f8240ac4cb899913362674489893510b633645ed91191ae220c487380390662586c15682af00b2279202bc9df001e000c4f7829513b6012c03d89e3207e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x362c02a8ae9113e4d9474589f11f0a2a449d3940509da1a9c17d87ef132e26545e88b9b13de1f2c0718e7280b701542f8804b074600045bd957f016e18cc7c2815f18ba0f0c1bd91c9028e03b402d81411ae611c4151920529c9015602a82fb00020e8c5bd815f0be22fbcabf80b70c664e3c1a3804b1f0a4d9435387890f161e6c8a180ed26fa2ba46c5981115223b5c49d89ee81db00041d18c5d0786051c0a0864080ab00041d18b7b02be18cc9c7805481432ec43fd4055868e17c40258f95074600045bd8bef2afe18cc7c2815f0a324d9462e80f30d4e1e243cd80a115d2362cc088054814300042f88bef074602dc319815f00963e5428c936518ba251c02d937d01421f740a38841029a052c1a840b78002057c1d18b7b0be2012c7ca851926ca3174079957f17de1a9c36c86e900b602dc3c0879b274e05a4076816b0542015602a89ee82d702743194055830e27b4a41805481db05a42f88bef0db202dc3cd93a700964d943c5878100021ba402d83a316f6057c62e957f0d4e5c34319857527fe4df40508183078612ec27889ef02d6413c07681fd06ae04fc3a5864082d73b5c49b41698be22fbc05b879b0f021ba47c4800102be0e8c5bd804b2afe3174319937d07860dec0b48d87084a02ccb864169a88e4a440b440b78be22fbc00086e902be02dc1e180e7a6fa18ca071d483176102de00083a318ba17c45f7935b16b21d346f6405b814a18ca000c5f100963e5428c84ed26ca0e8c62e80f317de1a9c00086d91f121b1c9c280b70216039407180e7239e016c0b4c4e31f0a0f04152412f8aea5c3473b405b9f72016a05bc5f117de0004374804b0746348478440018be2012c00983a318ba2fbc0a380011746138c9be80e723d217c40258f950a324e145f7800117460e8c271804f068a1b3c3718013028e13b49b28c5d01e602dc4de884125e2526409740b7809e09cc9be80e712ae02841e08f85054a23c47b59385068a108c54889ed178238da000c5f100960e8c00080b71a422fca0a3c04b26ca0e8c2f88bef1c160dec2328928816f0e8c62e810b009617c45f7894709c62ba41bd9034800317c40258013074655fc62e8bef193a3c244ab800901ce00044a384b6800317c4025936507462fbc00080b70c820f149df40b78e521e24494863707e5012e1d1804b09ca146428a85f10746317499d81690efe55fc64e8643270a13b41d884b5094e278c05b8c191d8d016e5028a09137e281c500805b13f501560b58e7313a62ae4502404b8be22fbc99d877f074655fc62e8169193a4d4c26a804b07461d3439c404b89aa1dfc99d83a318ba05a44ab878701e617c45f780550dc6012c0098f8520820d149c28147054e24ac3999499137a04be01f942d045a140458c8e5680ab135499d83a30be2015400983f480ab13540b4933b031e0cec0978054831f0e8cabf933b0efe31740b48c9d26a641c401f831b096a327c3c385f117de1a9c1a29385028e063c950819f0da2409c99283c101421a44139949928560d443d1419f82d2327c2f887b317dd063e2f88bef183e1eca0b5c79f176226144b982a917360a7c49d414789aa4cec1d1957f18ba05a464e9353063617c45f7839921921ce405580af007e4e141a289570d4e31b43a684a30782174c15287d529320c64831942b285a506433589bb028e268a0b4c3a3193e042c62e40cd84ce03320afc5f7033d053e0829258828f0a744cf413b8e2a1d8207ecc9f09b6137c1cf937d004903d664f8922816f13b400189ed12e202dc4ee8bb10cc6195c33789e513ce2684a4180ef8be2138498340b792e213b400189ed191226f44c1973b1762094472e829b0f7601344f2979103fa03544f480b713de20bc31c40d583fa1c54985823d0c5e0ed205bc51500f6278c00789f1237e278405b87611cc20fbc24c96091a9d02de63e8567000627b48df89e10d62328c2ef967516221e3c37992c11a8a03bc4ca89d91296599c342886902d209e413e8ca724a9026e0fe83531722459c05592c0801f13b400189ed001a278401c89e90f86003c28a89e300ce260c4b88c89137a026c4f785511b4a09941eb86a70f2e268204dc00313da32244de934913d61944b9d8bb113ce206431c8e5c80cf01ec4f189e900ce020e4f5800d1dca27844f487c3000627b404189ef1b4619744c489e517a20e8c6449362810727ac00189ed0f1e00344f08c1926ce25241e889e90f861f94041881913b64c1cb9d80bf10ae25ec4be85530a9e24d442d8d710b72439c3448333066a0aa43f086a7060e1be40e086b517c61a1a041c00313da00344f08c1926ce0ec43c789e90f86020c43d979125e214eca4c408393d2176c2ef85e513ca279c1d18fa90a761e6c31296731746190c64e91fb0c65019e0068ee513c21f0c00189ed0f1e019c4f78815009221ec2ef8ee113c9019e4f1800313da00344f08c1926ce0ec446e807b1dca1f0c2a888570a66276c1fd8401104600ec1328c89134226f40fe829b12a21c746df400f801a00e44f487e509da000c4f689dd00ae3b94039873d1042003c379809b00ce06d438393cd19fe279a033c78f18323b4c01489590cae1c4a007c07300ae2774276800313da003c60c8082801f015c0398821001a3b944ee803913d22784276800313da02dc06a800f010a026c46088dd0cae) (ReplayFast.packedGroup 6 0x1ec09580390f3e1c5c4118037052a1e3c00689e10aa205944988ebb0b6607f4999416591be14d45cd823b16de09fc47e412b904600e438b879b1d32477c192859c8073017401b882100722e7c11b4039825600e442c89e6807304ac38b8821007250744f38147801a17e412980b3279a2f7c0ea90fd177e0dd49df412b800627b401b868a819f000c98389ec8117000c29040398e4a00e401b8ebb00b900e601c9267092a1c5c410896f100a07f43b1934b1bc100e6001803710421c5c4b7877f0efa05943928ce91a6e49742c981f516720d5c04586a50d3a392c0bd82e321fe027c06782730fbe0ebc01c84de819f000c13988210fbe0f341be408b90421c5c69b8ce90b2600dc392800d01161b2c34b89e70842556c004812b0fbe5ffa045c1f510421d7a02ec00313d900de01b88210be61c5c363869d001a1d7424a910900ba3d4c01883152e11017601b87170d8e0aec2f9869d001a0a6415f4037859600dc15d87170d8e09942f9869d028e0034186882322ce2e5467495cb12d500de1658205052a01743cf85f30e2e1b1c34e83fb0c0a00344f087e50cee1cf401b90951e265cec4b98b791736237c29989011d1a02ec0fb84ca806f000c01b87810efe0aec38b86c7059609942f9869d028e08145f7826b0a461fe426d82a1011611048ab40378e2e17cc363869d05960aec132814702fa00341798811062a0a3c14b8031019e304c20d8411006e029c0b442f3801a17cc38b86c70d3a11bc8848382859717cc38b86c70d3a0aec00682bf8d8e17cc3118597070501762f987170d8e1a74006805d087e119464c842080bb000c4c985f30e2e1b1c34e83fb0c0a003433b873d05e60a5454482cb057e39cc48e88b517de34d44c6805d1482331441181f714350afe0018a2f14be0fec00689e107aa12bc15f8a75254e2a6c16542f38d8e1c5c40a875c8597000c00689e1095e0f5414a8a891ce614ca15fc79b007a4d6a15dc6c7149109f672d827c855f34a4a43876081bb2bbc06e42ad9b4e4d9a14ec69f028e1a7204ac00321d602546d0429b80064b645444299904230043e94295962227ba146c2b1171d03960728dba851715ec14187e2850f1a9c1fd8976850b28342a68a108033180400c428397363692140d157168d09f66d287cd13920b04508427ba48e260a13cc7911f9633ba137cb2703d1095e3cf8bb08457095c82f411d8ee60afc08e822b0fce3e720d9c1f90365025e5ed85b510d2025c15f822a84db0b6c80f86d5068d07a62718801074a187cb1b41978582095c3c78c69176226142b3856517a21ae40cb8add060207a2135c6c70be62fbc134c69d1f7a1d72132c60123c107666f28af0827b12242d9813d0ae1063617f91270656223456e818d1f7d06be17f878f035e076473e425f964e1874ab642358f060e9470742339eaa2af2117c5fd10bd087e219838e84371f841548402842f17d472042058e2e20543648cb90436202c57882df0efa2ca472541e983ce160455e41e792e625c45cd8b7110d61faa0f2c69d1f7a1d820e1c2cf042209341248267022d06de35c82b9130902c60588ca4836b0934124811104e903f664f852b01f9067e24e88211805063e64f852b01e9061e8c890f70a2a02b426f417783e61a9c0b5c75f0b861d820b4d62d171905360fe8bec829712743ae414782fa05dc20a803108224a4434041398d0a1a1c2f5842f08b21022076c839092a126c01882e12e2a0c3c0fa950a81cf099c3dd40e3993e2e9407a40b798b2211c6b54095a79a210a047c09505950226155820911b2235c45d88c304560a14a1081c301122f1203fc2ab0412095c4cb8995133a22ec461885b192a08ac1429421065e06541968139011e06dc5e7404b89e615a412b8881176210eca36897280832ec44b887b5177a312c56f4019842e5ac2002c0010be200343cd804b00321c749088311062a00145538111175a34041d0839726261e2401b824d203e06c44a382f4800b00042f8801924220c5418887310e3a001419d949913da277c4de89db15762762002c005000200341e3807f0762010203fc0010a3e2a3c9dd9205028231741bf89ed176225cc5bc89df00b7400c4de4055948629046348a0c8033012c2f8879b073200343f2800126a618f4a149347212a048c1e283c301560c4418a834700aa1e1c01b88cd00320f0c00085f1154e04445d6888306fe4dfc1ef824d08561f5c4ef85d11e26132c5bc897300fd01563cd85f10c7a0f0c21a804b0f3650a49a38315068e17c431e83c50002006618a83110f3618f41d88399001a0f1c00c8dfb1a3e41b4020c055137a276c155804080ab3a3c5b64041a70a52649f2804113d900661888315001a0bec00c833b270a53e44ef89ef078e5264a9a89ed27ca2ec44b98b9b011a429c4e34019878e1fcc02a801913dd01561e38eb911e63c4c4f789ed18d226f2025c79b0be21c9c22993530c7a0c540919160800317c45f7800102be015481380e70be22fbc02a86c700960e8c1bd868f01d90156000815f07462dec2f8804b1f2a1464276936518ba03ccabf8bef0d4e02dc319803f1f0a015402d937d15de3a2c5748d8b280a4e9c54889f101c60a841548147151230d44ea41478f9a260c5b887eb08c6520c4c240e38be2012c7ca8519074600045bd957f17de18cc0af805b26fa)) (q (ReplayFast.packedGroup 6 0xa843c384788a3b09cc1aa41db8bd6076a28dd59b0061146641c81fd018e2fb496643ff80e20cea1bac37507fd076e2f68ad882ab20e40fe9167002a1cec0ed81548a2f48d432045118fc2142e32f84e287672fbc0fe83b30c41119e1b88d5a87bb3da42f8879b1afe014c38e862102164d34094935b08ce36b43b083dd1e090cfe3de8b7110f619e43f542a38be21c8409281f30c821d8419f862083af1d9c39d875f03ba075c151829f00ee1e146368b2c868300047c484fb25ee35fc285830b06124b0491a81ed263a35d41a0875c8a1713ec5778d7f1b9e13ec57785f117660a8400592c48a0f11443de87eb0a0715d423c44ff8bee359227dc5f519f113d62f88af282bb10a40ae8f4889e3589c8af44ef82222eb412f862882bb0574578829e89cf1abc356886889c315ec12a44ddad1a084a26ac24704925dcc269c52f28de0392264c47b292611f20dcc1b9039211e2233c73108ce4d6a263c8211a6d12fe67884c688cf11cc233932f097d131e7fe89b48987205c02c44bf9ed2326c4a244bd851e001c52140958f3614f404a40598f36016440641478e4e1e6c40b933d028e43aa25dcedf23e512e64e28001271512de3c786711fed12d609684b18cae270a0c4c1d7031100ee257897300761adc14144a58c8e2a1a251c2093005123628082be815b02b487b42618afe0982216c7c1085912263bb84c8890f0d1ca4b429d84ca0a720f4cc6703d103ee3e180fa890714942d144218a4a1082213c525084d11f62a489e088f7150c4f044798a8a278223bd6bf13c1086610c89e0883310644f0407180e2278203bc07713c101f603e89e088d715044f0441388262782232c59113c1118e2c689e0883b10744f0440f881e278220fc41f13c1105e20b89e088c32bdc4f04451896a2782227c7c9052a3762226c7c9052a1f3a21fc7c9052a31da21ac7bf172d02463dc8090832f1edc0cb44338f7e33ba04dc267013502b6056919080731b9c01c442d85fa324a215c3830db910963de8ee2883720846024415805e359a205c0cf2ee110261a3952481434c4c050428b8f720a2a13cc7bf04f1101615c8702836f1edc0db4055852a0152200c0211ed90fd63dc85ba87df143463143ed852a49921b6c36d1db90f9e17e953087b73ae4a7d43d985fa38da1eac2fd1ce9096628a825881f712ac07d43cf8f262eea1e6c79b183d0f2e16d8e2c878f008c9ca43af85fa39e21d4c5f308f10e9e1088bae871f208c3ef438d8be2393a1c5c71f188d0e1628a8d9e86fb099c69940538e3a014a148c6d305210deebc8805c86ef5d9c14c4373801a27c21b7c803050d0d4622882ca869b2cc4165428985120afa1a4d55f00f10d1654e828686872a940bd426d84da0a5219fc36d26fd0cee2a389e08267152c4f04117950a04cc14740a1804a50945a89449022d000e00180a0836b000c0da40558006015219bc00307a90cce001931a8663000c529432b80064aea192c00326450c7e001842a863b000c9bd431b80064612189c00327c90c4600184c2861f000c97342fd80064e1217ac00327390bce0018e2684eb000c13a42cb8006297a15fc00314350aee0018840855f000c28f42ad800629f2138c00304e109ce00182728533000c5414297800620f2147c00315110a360018a2e850f000c520417b8006274a040c0030f3901e60018a748073000c5354037a256211a006c00d13c200e4b81803700f20204143805d02f611dc4f7417b82f6192c52b42878006296453a8a7704a715440bdc57710ad05164de84a513c502060bd87170bf2242c3cd803d000605ec12990ed0e2e099448585f90f3601e419097030072003462391cf0c7a02041e18b2122124a4c57780dd261637e421f82af028a239c28f8c24807b00f431e425382f6242c38b85f90d3e1e6c006825316ca008c9498b8a84a717e48e7423ba02643f20bdc00d0d9a05ec11d879b20d22d9c5b28b40847705ec3539703007201e401b800d13c208ec12992ad0476094c0fb898904ff2f4412542538006264c14a8a89140a39cc1ea828c8497098c8bd423b8006297c0ea8a5683ef46746d289fa82f7017401b8c8300ba00dc0bd823683ab192c52c417b80ba00e4353970300f21c5c00689e10f3618f483483b1168a05ec59088110aea1e7c3c7832103aa372c14a95f712210756001879f0f1e3c4c64f84af09d6092c456949117d505ee38b800d0f3600e402e86a72e0601e401b829513c2311c0ea847702f50756518866314d905ee3cf83212f5a1f2a0b4c003132501e6001970313da00dc0958a1300f205963258a1480f300e409580bb001a2784257871702ca17e46e481d503ee0874006816902563ab401c8a1d006e284c14a89e102f601e4102c663141501e664f879b188e18f46a08b2100620f0c03c80dd15de48aca2841d5825600e401b8a130c96285405d879b0bf205a40958a0d0a0a00343d481f71d5a287401b8a13052a1e3c38b89e103aa1a9c361890b07f614cc48e8d35175633b20fbc00d02d204ac7568039143a00dc509816504ee0a5438b89e1138208443258a150f3617e405d84af02f6239c50681d50d4e1b0448583fb0a66247445a8d35131a2c4c3e741d5943a0a0c48882ac82f72d141438264825700dc095823682d300e44f141658072278c4ed89d9001a2784257803913de) (ReplayFast.packedGroup 6 0x2ec44b8815b02d2547c17e8b71046909b622880a5013e16dc271415bad560084228801504e21f743f0826d0dca09bc7c292a309c616fc1ce861f08f6108c017921702b612fa137c45108f216dc99f42358b0627c20b4c45115e209b4594900d1fa211f2071c447001e391a065ca6305fe27ea011d50508110086010823500ba008c9a497908047008480f82db00ba033c011913501960aec07188c502d2165c20b40e38196008416d805d019e160406580230042407c16d8451082e13242a540cb8046008411a805d1a125e42011c02105b6547c154805d019e0d1c0118169176225c45b889e317ce4c3c50f40238042032cc0b80228197407c17682eb073e145412c849701c6114472380090fae112c213846f005a032c1c241e988421a92010c26f004207a42b3800f031d09be0108e67009e1f84364913503d20aec28a826f09bd0f2e3c383cb193d0086010919102d207a402e806702d225c4b9d40d9978225a2010c1e90b4e16a406c80210b5e2c1413784df09c60e541ef9313049a092413a8103027e19040408cb084df1e1c64f826f25f103662d480d88b6f11f479a84788b5314542d4818f09be139497f839f302e32ea2d7c5af01b1169e2d3816900ba5cec2d3897116e2013c02e854f13c6547c05785af97b21f82057c0af13e1153e2a791e28b4f07a42d385a998ce4d922d3d81706f5168e4b88b7107b227c22cdca250cc6295a2cbcbb112e22dc4a8f90cd13e1164e3798ffe83d307a49a480228b2327ec36b8d048b1b39f47ab87ea8ae725c45b8840885a3106416841e98ae61f84c0b81e92d55160e4f5908d13d10f662c283d883d317340f445818b0227c22b9c0210fc21f7415d8bd9009e015c2b9458185e6278ca8f8bc1172500863ee8021057508d680f82db18ce1b8c1d282350c4e138a2bec0e30049008e01196aa8ae70ccc26f83712219159e00493131cce013c1e5c24d04df092408182748047319c0f4826f0796013c5d196370fc20e9431340218db2319cb1b81e904de1f840108023048a39522a7c7dd17b20aea220c413206908161028a1284db11441368f8508fa11e4220933e84db114426f84e30b7e110423d40af972609b405782d5006a2f9a057cb9304da1f943c7857f0fde1da4339854f006a02bc2b3879514f6000432e8ae48ae30e542fd45678fc2114473386d500ee06fc237841f2c863fa2057c78f0afe1fbc01a8b930fc2114405785671cce1b5403b81bf083e3fa22b3c78f0a8d02762288e67095a02742aacfd309c5153e5c984510fc211e43f2878f0fde1da4339803500ee2e8c7338ae50cba29ea057c2fb172602bc136c4510fca1e3c15d87dd0fb20aa407485750fde1dcc1368035152a405c107840329d903a63ec87dd036211ec6bd8478815f114417d87e50f1e03a401a87ef0aea11e405793d70a97015c26f40e988a20bd4b218df7067a015c26f80e905023e1423c846f08f9152620e847a8a8f19cc4f44545801239345a28021084106ae0278f6916f60e941ce8025206a048c0d54543882e1a8a2a0c557244d14fe167835d21da590c018807d178d14f603b853b1c9a11da29dc41f0bfe1a7229bc5fd1a2514d620e9642820b17c422c83fb2fe611ea00cc10502460062298d4d922b600c4230846508f50d0e20e915b068514b687685f904ca1a7420e841f082e590c01892f701b90d762fc872906b914ae2ba847a88bb117434e44f98d3a372422ec4170049116622884fb09fe14a2205c7eb198e16ca038c07108f10fee56084608783208c0fe91671be25e2a1aec41d0d390d0e23082e9883a0b46231847a859b0b44169931e855b0ba46c54299811a27620dfc07708f9064625787bf09f21e3c4b4912b08be3b4c5ad41278dfa26ea08bc45126c9004600083a32676057c9c8811726ca05a426d8633007e049c5f78aa70c4a1a9c5d186e301e60f049be81bf00220ab403c829902f60cdc2f286f50322515c4f887bd2b46265c4ca88bb1226252c34183fb1dda08b41d8877909d5064600780d985761f72008c1bf02be045c319812717de2e8c9be835d074618940798aa7007e000499d9365026203641a1816907a22ec44b9897b1172221c116820b10922184008840a81b306fc0af81170c66049c5f78ba326fa0d7404283a30c4a03cc3538aa7007e000499d936502d21f241909457068632cc5d8897312e222e44a58b71045a1dcc3bb82090416213446582cd0322116454080d90d09116609795a2837f00041d18127154e20ec02e4127822e4cec1378137022e057c31985f526fa2e8c3f082a9074618a4079933b04de00fc000936502d2049c6598342824f045c0af86330bea4df45d1933b04de00049b2816927220e8c156829902f60cdc0ab88b716e2330403389f0822f000499d8127022e4d9431981691f0a04dc02e89f128fe0a549c88bb112e22dc4ac3857512d211e2093d33b0746383c55341179fee00044de811700ba06fc000933b14e229cc3559365024d06fe957805c826f26f412e805c826b194450140d99a562a1a013c0270bca117422c891f0d1a06fc06c82b105fe047c09a8137065914a623b8478851b0a3419291b6839f073c0ee816a8a4f13ec57e44f19312265c2784525818e4b02238c839092a11c49a58aac829b20e40a6452390721194063832a8a43125423185d48a3f))) (q (q (ReplayFast.packedGroup 6 0xdc0c88ff103334b445194191945612bc63f40378f3e2ec44bd893512e230645b88973117215dc3c78a7914e228a43df89690e123c5c01b8fa322562b7c43c82bd0fc22bc41d281650452100c07992f482cb082c426413d819600241a840ad806a003c04186d90042002454a845105d61f841548af1074a138c26d803f09da32cc0798fa1015900d60108009152a1e3c4eb89c91dbe00d44df813d178249a209ec035001e020c01086d9019611443f080490746142c7d040358012003c04180210db23b7c4e489d701962a543c7813d0f7e15ec01a89c317de17ccbb68824827b0024007808300421b6406589cd1392275c54a845105d61f844e782a90cae270c5f78785046a04f417d88da8107032c01080090f1e003c4f882bb01063bbc97880111fca13a42c58202819700840048a950f1e003c00085f101061b647c48ee709f603cc17780af012e032c64a8fb9117213fc59688ab12e64df47a08bb081972a5450489fb05ce1efc2bd80ca815f003c36c8f8925e5025e36c84fb1dce3e242f8800108a21f84bca81ad04da027c3d0871508f254045b286408107002400789f105764bc404182ff07a602bc13f89968107280c33489f4801f017400781910372008400789bd02ca020c0048a95012e3fda0b2c19102ca064401080090106003c0cc81b9801a53020ccc3471aae075410a89730372066210acc3d137906e64de8209096d066632589fe81af11b421040978f3e2ec44b988b912fa216c4bd893512e20d1c3c78a1314ae27f45338577095e082464a9695229a035c42280bf0332025a0c8c00f0012020cbc8815b8f36205410a40bd976225c43cf80668107017400792e9298200243cf878f00422a545d889711832003c7fb84af02b613ac1d880bd03724ba40c88bb1010625c20c8c79b032106e69748b2e83231c9c487415b8012003c9748ff70d5215dc56740bd801e4ba4b554037817a154c0bc400f93e200dc0108009001e11446c2811d057e05ec4ec8f3f0595047622887bf1ede2a543cf80cb976225c45b883d4801f0084007817b057e00dc4ec82ab05fe1f040048ea30595003e0108009152a1e3c01b815b07a21e7c5d8897312e22dc460c811d0f7e003c8668969291a032c0e3819113e608249b384af1da623f443c85dd11de2aca0c8c1c70fd21efc46f878f1cfa4d9c2578ed316d6083c8108190823b00840048a950f3e2ec44be885b12f624d44b88b7112e6230c45c878f006e13043e480d30df606e43b989e30f8227cc4fe811d045602fc79e41b98042002454a879f176225cc01b897116e2230c0dc42dd883e15c2069d5050f82034a0dcc3d501a715d452a80bb2a0a11e417f9688806f27c4010800904ee00dc7b78d8500ba11443df8c9f01a6129c54a879f176225cc4b888df16e230645de912b1b9a2af41078848806f27c402e8037001206e44f1420f86ca44e20dcc00900422a543cf8bb112e22dc4866878f0f7e25a40e387e9183225cc46f827702b60f444de89e5095e37345b58bbd005225640dc8677041e0aec39e90210e2106e686d89e90f7e12bc0c88407227100de004815b05d60b7401b82ec827b0bac010813d15e20b7c1cf84e31f0a47dc0dc413d8b5e01dc1504037a81e00243cf8021152a2ec44bd893512e22dc43c7815b07a21fac4f486f70e12276c26087c9006e23fc49091c302790bae10782bb0d920bac3f042ef804226f2176c00913c50bae0c38af085bb00842ba847900ee16bc578839f025d08d605f89c08197032c5084187882e11f40b4c53d00fa4b6a0add6e100b9051e33189dc81c7048c32040ad80ae3e142db84da814b01dc2db831a813b198c4e14049938600d632b89cc801f36142c286fa801300d48c890f7102e00245ec80a3001e14547ed400f80ba00d40048d0925ca0d1c0108cb521ee46446a886df00920bf409b8325176225cc4f28665001e129c47e8d570bbe106c4d9400f93ca138c954861908ce192c3cd89e6801300d440b90f7231e46447fb800f0a2a03f40c380ad09ca30a4004877f07460e7c8068695004a1bac21080a30ba616545718d1c801f00d487b800f028e1b3ca60400f806a43dc8c88817013a2e8c37180a3001e124204ec035102e43dc8c786eb1b02038a043c4511fc211ea01ac09d0a2a00d4416849d1c8e1764051867c806b01744f88021046a25c401a8b7102b6027428a82fd010e1efc05284df193e16149af40a59f0a05a405282dd23ee03f20b4ce6726c2007c07e403596e2056c04e85150042114426d84df072a3e1423e8479083a15d4232803102d227c401a83d482d305a4577946e82b7027428a802102b6168c11ac5012e75056e22884db09be3e142db409d813a342441692e500ba0c94a8f834700420bf409b8bb112e22dc44f887ef0aea4334074c45101d1027602e815b013a5aac25689f10d9e17cc0108137064a2ec44b88b71010e2bc41d28edb0661056e04e8021026e0c942d18bb0813b008409b8451064a2ec44b88b7102b6027425685f30d9e05a44f8803507aa0f9c2ba86f308f21a7c04f81a305dd02760108137064a2ec44b88b7108a202740b489f1006a0f542ba847908f63e142aa409d82b6008409b8325176225c45b884510fba399c11a89f1006a0f542ba8479013a11ea11ac451037e01dc7e9933f08f1056e0108137064a) (ReplayFast.packedGroup 6 0x2794325857b0a9a49a44f389950e2a17e446f8230845308a402e42319fb214ca114c2fd13e204dc33b873d0b0a3ae45d8897113be279411489e282af276405c805b0d92478a070c05d13b6002405c805b0d9203840ab83a900e60bf44ec8fb909fe11848c085f30c420e5c84c8b2d043211e42ba951f13e22a5439e87c1075e265c03f84ba81c3038402e41578172016c364815700b602e436492f282af105c0c3915b08c1038603980091d7227c411b8231152a2ec43c780b900b619dc39e862b046a547c0ab80e0846b016c05c86c90e2a17e434e84170a7605a4876826515de2bc41508bcb006d08c611b80b900b61b2438a85f9208a105cb1b420f8abe48ba02dc05b00b903ae46f87c3095614cc07584071d5d080e2a6857b0f7e2e4c13c888d01d624c44b985b5064e2ec2075c4ab16f203aa02dc07300123ae402d89e8832328446268a1480b727c4039805b00f60644912405b842a02e410786d91db60dfc1018a95176225cc5bc805a8407080c05c86d91ed2601c5d8897116e21ef42bf91e307a9083e107805c845722e45bc8cd7008a322a107c20f13e103ae46f84cd01d62f5a114c4ab0a9a192c923420f93b627941078203042a02e439e8009049627a4282897b126a25cc5bc897116e21e3c3de912b279e3a4c331821b817e11542dc42158012277a107c07300f502e605c807305763bbc1bd420380e6278a05cc0b900b907665068505142102e63c78073001202e45068a110a0a06440398202817302e43c780730f3e06444f88591090e32bc1a386a90b1a280a05cc07305764bc400481d923c602e20ecc0091b02076405c420393e23d5ca798a2283b301cc16d854e83ab00243bd41c5808a2c9465941b989561564c0c41a3841204f6022861280e701cc02e41218de6052c1b5409fa4fa272a039c09f1a1201ca070c97112fa2dc442d83e71792276c09b8c75037a0cb44de82ab13b1027e0398f4713e2002404f89db026e5b8417e807301c2055ca8f9499027a048485b8e9b147a177c51c4199ac4611e209ed49902ae1274416873d00121f743ec82a917b2028c2ea857507aa26f403f8312824325c45b8858507a903869728072819725c45b88ffe815301f42328478813f605c039c0cf00ba27c400481ad00e6055c18c951f06f602a41f383d50de615d486685f30d9e1a7c34e87e1082e10740d18025027a028c04f80b5295101ce4f880a902422ee4054837b01c209dc6c2807307a200244ef80cb13d504861bd86cf00e63b6c1d08120819712ac3df90b70b0a19444b98971000e237c5b8889318620662054c0cb13e200244ef80a91e520f9a065c9f12512002406583d9035b265c5e88170819701cc1bd81ad13d64bc46c2800913be27a485b897116e2423466082fb0aea032a0d6c7e111da3b6a08fc1c50fd9036e06d811e8333214c10783be83235eac4cb416d99ea42da05cc05d05ee5f4450c8a7b147e29a418e89d10f7a13cc2ef8131152a2ec483b897312fa2de445c885b200601141c3823121ba05941108ad7116202e20adc465006104f62f986cf0a7604f4230821908f1055e3e089d8827b2b3422e411d80ee4d82074c17f01b903862f986cf06861f84298841715e103662ac8c5e81972e8c3eb80770a3d02beb4697731e1500de2308528806b1e6c59087310c29003e17f82ab041208a45ee88b703c22dc40708760801301740078035001200dc0008cb5177100de0048a0b0012003c01a8cb50cd22862004c035001e00241d18001196a02bc0078035001232d401b80110002025e3289328806f0044000802182da29ca004c0372ed600840048035006e0d4454a800f0f3e2ec44b88c19196a025c5164037810600d401b800902b627aa041c66913b900de01a800f25d200dc1d18001010602be36785f30661020e01b8035004226f400480830f3e02bc61e40bd8f3e02f2057c06712e1020e007803525d200dc0008009069900de01a803725d2032c0108a95006a00dc057808281975ecc51440afa5d2143c5d889711832025e7fb92d12f9500de01a879b001e4ba40048037193e213c25f4083806a4ba400483d2806f3a2c02b9170806b00840048a950f1e003c01a89c1143e020c4f98209006e282c08e83a30002100c3cf80bb05522ec42568572806f00d40048021143e020c4f991cd14222a542878bb112e22dc401b857b07a900de3c78035010627cc0048a11143e008454a850f176225c45b891cd001e02bc04b8036815f003c00482bb1dde03a42ba858c8107002401a8a11143e00844e0800f25e20aec36c80af142a020c5058bef0be6285c8c58fb0810700d4004800f25e20aec05780378cae285201ac00f01061b6401a803707462fbc7d087830a2100de01a80cb006e50e40108009152a03644b8825681b300241a8878f16e2306493480d38b1e27fa01bc0cb2872008400480cb006a114454a878f0f3e2ec44b9897111862dc40698e7d2c1900d601a800f01061b640108009152a00dc1d18bef0f061e7c5d889731172055a056c79f01b100de05680350106032c0108009152a003c09e86d90f3e2ec44b88b71183200dc0c881990db225a43f086f303b1064601b879f176225c460c8b710aee1e3c53c8a290f7e25a43f0935f095e3b4c7d1912b15e2327c43c83a502ca086a01bc79f176225c460c8b710aee)) (q (ReplayFast.packedGroup 6 0x27c75c827f000a027c09e8bb112e62e6c1148ff7001a09f44f7422984fe027c09e8bb112e622e45cd8b79137a08ac4c08285045241da142c27f000a2ec44b98b79173646bc4c0877904163de44f883db099e426c58b422b800a027c09e89bd143a0a140028a61176225ec49a897316f225c41e8873d0ef23a4c002827f14c22a345b8878f276e44ac10d413d813e26f409e8eb9034709fc3c7822b1fee00346ab82bd1cb615040d182bc845700145d8897316f222e415e81a30c962964a6e8a7920f6011482d41a384fe00145d88973173646bc4c08b790ef2082c7bc864b29ba132a09ec09f1d72027c4de822b1fee003469484ab057e04f40d142bf800a09fc1049685140e2c0472d8223130908ae4de8bb112e62de45cd88b904560afc4c082db04531dd42f1822885b709fc83b42d58d4e0b2e38a852c857f08ac04f89bd050b001413f8a8d176225c45b889730f1e4edca3484bd22562dac47e889306ce2afa114c5e1115208a2115c27f013e2ec44b98b9b16f226f43bc820b055a26048d78f790996133c2b08b16838b09fc655409f80ba027c0e28c2e82d301dc6f08168813f279404f81c504fe1dec15e825d117a12a44b98b79173608ac8018b7d05090af60029146813f071404f429584fe1e3c62588932c8a276a09ec27f095641e44fe8a010bbe04f20d1c00504fe29b47988a0704ba068a0e2c1c500b9019e1698066838b277c4f289bd052a04dc3bd82ad008a0af413f8bb112e62e6c8d78b7913b64f3c0e242bd8ef604dc5d8897316f24294b7082bb90721c542fc849d1b1e4bbc33a81f5004a03249a5852102b50a564de89df0ef60ab413f8e5b026e26145d882c7059225cc5cd83d70ad221a44f28bb112e622e45bc804521e23c74267848905290ab600289ee838b0b040e2429584fe04f4142c3ef04163de213fc005052904f6286813c84f3268c32c89fe84973ee44df40359586295a002c03518b6001201ac03500b908d63b295db092600c2033d64306ad00d6002803523ae019a118c9a10cb2279a033c035000a515c03341d58a2a0fe20aecc9713c9019e4f594c100ce04dc01a80051fee1f9431587250f3e42544f18bb112e625c44bd8b79183224d432e823106dd019ea608137006a0014392879f1d422ec44b88067010504761ce8218806b00d44f840e18cd6268a01ac9eb006a092c72e80e11d722ec44b88b712c32001408e82e5095a5e4208ec03501c23ae41258e5d176225c45b8811d03aa15fc0ae411d849600d43c78fb9046a04744ec4235af221b3c070824b006a1e3c7dc8eb91cba2ec44b88b710f7e08d42bd92190de63e645f24235806a0bd44fd40e18496397401a879f17622dcc07082352f21092ebc8800504960b9459f80828497092c01a879f026e2ec44b88b7101c1092e01a879f026e5e445d8897116e2370411a85f30d9e001427a824b023a460415684ac849700144b486f31bca173a11ac5f30d9e2e0c0024215867a58c20f1c375037d075601a89e2837312ac2a6834e82bb1e3c71a41578a9211e403e8030823b001416a81571cce04742304157800a0b543f08e67037e107c20e869715de590c83a40eb8a262972070c0352c31028e22882dc80b71e048e88aee806b00144959790801309744e5400583aa01740028035196a016a002c0e100b626f454a80a3176225cc5bc80051fee4d0400483448147278c10a805b006a205c3ee82a925e20384a4c906f1379001601a805b196a276c02d8ff701c226f454a8bb112e62de410a81b9095625ec49a897912b61e3c01a8605000a1534265837f014627ac4f484810f8603ac78d88fd0bda21244228abd09ce078c37c86690e92121475b40eb80b63fdc3e180e1137a2a545d8897b126a1534240897316f212ac26581b912fa216c4bc895b1296237c3f282070eee5264104820b0af203ac0ab81e30df20cd419685ad05f61d240ae86af08fd055e7af830724d9028e01a86cf1db500164f1803500b632d402d84c3102e00d497880e10fba1e6c34a85f121ee1b945d180a30732174c2ea84a107c60fa40028643193a189201ac05b006a055c00480e1137a3fdc16582870a9a0afc19b903e8463153424084cb0f1e15dc9b3906506be083c3a7422995b2182c1164157806a002475c8009006a277c004805b0fca42540708a951fee2ec44b9897b16f224d40ab89e2806b017411b805b006a5e4420d819f2bc100d640b80350985080e108827509a90386070805c83b319644d441578a9a055a070c9db00b60384a1f822903b2080a114c05b01c250fc4f141d980b60384a1f81d882af38a426640e181c2055c4ed89e3040701ec42b41d99fee002431a89de82af085402d80e10c6a3fda070c9e5302e5b3a05cc54d00e715ec25587bf12e625c44bd8b7911be2dc49238935041e132c299912b1f960d84741405b80ba27c44ed815700b60bf407080b90cee1cf403980091d7204dc5d8897116e2277c25589e30af6153492392690405055e02e89f105fa0384039800902ae08a45068a11050a27cc0ec84ab2e760b6c1088973273e25c20abc05b02ae09dc1d4422980e6002475c80b900b6055c607980705fa038433b873d00e600245d8897116e2277c25589e30af61534101924682af038405c805b0d9201cc004822902ae017417e89f113be276c25587c713c6) (q (ReplayFast.packedGroup 6 0xbb613f8be685d709fc38642e784fe1faa172c27f0a650b7e0028a7e85bb09fc3f74297800a0a5a147c005051d0b560028a1c859700144ea42c9800a290a15fc00515090af60028a7684fb00145304269800a2a32132c0051461087e13f868c83e7001417841f1800a0be20f5c0050ddd071e13f87ca837b09fc342419f84fe1a0a0ccc27f0f99061e00289b882ef001450340f781ee279200bc27f173610fc702843d011a237c4b88b7118323d0c3878abd11ee245c48c86c5002e15b4280843480c3018475940a39072028a0aec45102d2057429a847c82bb03e40b492f705422bbc20f847c828f15ec15f40f98d96061a07bc64b0012279a075c29b12e1028e9ee8be9093605f497b8bfc812b13f48db409190724b6c3ae875f092a313a035c3eb004900264f2865d0011016e002879b08a60c5404a400980123fdc156805b00d629740488da513122f440758bb0812329747fb86c10c0e1e7c048406b801203e4035405b93d6001400482ad0cc6016c4de8ff70f1e1c7400688591042396ca4c80a313122f445d884ed01ee27d41c7849d029610043b281f90ddd03de13f88bb16aa182c7c540a384fe196c3e6838f2a69016e1568009137a016cae1866500d607c44d6406b84fe3fdc0068e5b04fa369469493ea80b70024ae195e10e4a067a007c71d1046459a004d7d113e227944f5800502ba01ac00789bd001213041568147052e016c05185f90e2a09a4353879f176225cc4f18b9b038d028e00484c10cc603da02dc27f08a213041e8879f176225cc4b8808d16e2056407b85f90e2a016c05186a71bc226140df807705525802051c0a30e2a17e422884f9053a09941dc40f784fe1e7c5d8897317362df44bd893512e2306449e878f1cb60f5c4c28e050592284450b821f2cea177c30b80f710d1056613f950507a9051e0bb8159028d065627e8a0a82b3002422880a92582145424e808908c600c409281f32bb63184138815907c24cfa0bbc009137a1e3ca9a819503321c54a8f9499037a15d423284632c9205dc01841bd88a211ec7e98402833309fc72d87cd130a263c42d866313ea282ca9491ed00c3018499c41958a2a1274a8f80890aea1194231964900621a9c98c8e5a811311440cc85d08037001413f8a1d0f1e281ca448209055601fc6828e7d17920224b43832f037a0ca445781eb002e006c0ca8fb3031908a638a869f0cea1d7c0e581fe83a317e438a869f093a052c3b081d124bd075605385c108f101ae4f281d5001e26f415689eb00d60024260879f176225cc5cd808d04520af40e3d675038d0af603589e2845308844ec406b93d60024035814683ab0014004800f137a1e3c0ea8a6d14d226bc1148fb913fa0884002827f14ae29b43c793990f3e2ec44c2897312e225ec16382c9173622e45b889351a8644ac2b282bd10d2329c7ea8e6d15bd0af613f95ce84431a9c1658e5a83ab570c3c782bd1f72003c4de862b001213040ea82d50cc608820e3c27f176225cc5cd87cd1a862df44b88b7107fa09fc0e3422184fe1e7c5d8897317361f346a1809916fa25ec49a897118322dc449e878f0cca26b410f967510d223ac07b86170eea178422f40f784fe03dc30582212dd9071e5f38dbd038e0c1210fc09908720ff4436857f11ca0d7c10f42d58d4e396c38a852d2bf90af6ae1800904530274af0400f93ca27c445e82ad137a25cc4b8800f011a237c5cd827f16fa375c5b882bd0f96156c1148ad112d10af6358822880e701cc4ee422984fe2df46eb8b710c561e3c1148ac5091a0a6a114c62b0f1e1b04438885112b222442c2827f0fd644ac1148710801f0ab400789eb057a07f44b88b710f1e25a43cf90cd0fd2278c15fc27f12f624d44b88b7112e62e6c6d285510d4e102a15ec66306f6002403589dc853709fc5b884af0b0a25a45de912b18e90a163538e5b0e2a49ca13dc0dd006109764b884af0b0a2cd4923400f937a002464b8a6f135e003c12e800514da284c70284c5131109760028a6914da578404e8a571b4a03e64c48bd104ad003e002827f14d229b4315878f00121a9c72d86772bc212bc2c2825d013a1274509800f04f610f42188fcf087d003e09d8a13135e062c07c81ff001e43b44fe427b84fe161425791211bae157413d425d800a16142578a6d0f1e295c3cf85511762491c4b8422b8f1e109484183011c0508a622d8069095e14e20eac0050535068e24e81d4827b1194038406b80d6149493c412b8192019a048c0911761027e5b88073210625a204ec515295e004c9608c15189e363a039cc1916e213f425790cd12d20edc0e38c7480130dec02e8009147204ac3318a20801301cc00480730256097404e4073800a09fc04f812b0a121cf40398a6d272e295c4e58a27176225cc5bc8b9b0ac60f5c3e787cb0cee0b1c89083892cbd01ce04f812b0a12027403995e1027a5e643cd871d104607f4c19876508d22022039c09f0256142404e813d00e6068a09ecbb112e62e6c09e859b0cc6158421f8a0a827b001409e407384fe027c0958509176225cc5cd809d0f1e1cf4114808d0b36198c2b092b9146627d41eb87cb00e60b52114c005025604f63318a30825704dc4ef800504fe027c39e89bd027a29b49cb8a571eb214144b98c691736158c50987cf07ae1f2c1638677025644846258a6e827b) (ReplayFast.packedGroup 6 0x27a40cb89da80ab03cc0528eb902ae09a41e9805513ad055e05280f3055a055c4e283231381055e75c8bb112e62e6c5e8897113be158414a82c708990296079827f004617c47c4800108a22cb4052826913ae0dcc50f8a330582143c18d8bb10d4e25cc76d808d03be2822052c2ad04fe008c7c485f1165a114400080f30f3e2ec44b88b7102be055c052415f8f3e2ec44b88b7112e62e6c0af808d02b1092e11c8972844736cc04f81e7881a21a42ad81c683b728dc75c81478aae12ac61540f393c60ab413f802301e609ec1258eb9176225cc5cd8147148a0f4c4eb8a81212a31e422681c70d6e088c0ce81db05ed051e75c8bb1028e3ae45d881e704c228f20f3d02903cd092e079827f00461e7c5d88973173609ec125829d1b4a1a9c1a042558aa225ec49a897116e22f442bd82e707d60c1463a81e704a90a76000845106820294374424b84fe008c079827b1f721e7c5d8941f04962804a8281e684f712cc4ab8c0a81e703cc4f88eb9176209e613089de828f09844e240f383fa09fc01185f11f12000459688ab0f3e27c45d8827f0002051c07980a5176210e44de40f38be21c5407940238046017210dc3eb182d07961e989d7060601561db8a1e804701540938055045a015401182bd017f19640c340238046015405c8505017d02e60ec8a3a80ab0174011827f0c0a015453c8a4504d2298c1e989d706060da47ac83b7141225cc4bd8a1f16f22e6c2b1893507da11340ce82a90af202e45409095215102e639e8677224210dc21d85b3099615d425384ab040d01564f1873d04fe008c05c86051d722ec44b9897112f62dc460c893500aa02fc15e82d5080e2de41b283d92cf2083c10d40bf84c22ec202acbb112fa216c4b98b9b138a0b245068055066e113c0cb8565224202fc20d4191859202344fb40b993c6008c75c8bb112e22dc40c889df03fa09fc0f28eb9176225cc4bd893512e22dc45cd873d0cee1b1c05c82ad02d21584226840b055215d49b08461040d079613081e4842f05a4ab7869f0d3a13e429d817d083a0b4c13d420782d204cc20f841d15de5a620c8c023040e3ae45d882170322271413082ca83233ae45d8897118322dc41048191057a0d941648f4b05ce18c416d421793ee09840bb4207939209f44fd8191811a25cc75c8bb08047008c02e40518d8e17cc173805105b902b604082068047008c09380ad00463ee413f82790f3e2ec44b8822d16e21e7c0ab819103ca0a744e6819714e1055e14b8157193e3dbc1d4415784d61bcc38d82e70aea15ec0ab40ad8046049c3cf8bb112e22dc419080231f7209fc10b82a504fa02b40f242a580463ee4116827f06421e7c5d8821712e22dc405682a524f636f2152c79f176225c415293b503ce29c2152cb71053b196462689b2815b02b40ae422d9d02296210bc97116e254144ff82dd07d60bac60b42158cb22682056c57b0d8e17cc5c982e700a30ea417d86f31b920a7408a82171caa2bbc16982a0804709fc05682970046275c16589c91b7a1bcc135927a80471e7c5d8897311722e6c056827f004609a45318a1f011a0b0421f831514121544353845908a213fc27d805108ee11f4237859d01660f6ca284023855a1e7c5d8897116e225cc056829704fe0234011808113c6081c0c8819713d1081e363820709f62bba011c34d00461bcc13541e5857a0d946ce82de8323064450b415f9382272416589bf2a6a06bca2640ad84fe07f405689d7059627246de86f324f617cc3638bef03c902b613f80ad04d20af41b2879f176225c45b88d9d05be17cc3638bef025f195c13240f38d8e0792056c1fd04fe111c07980810f3e2ec409783a5073a2bbc10389f102be02b4374845103bd081e3638c1309fe327a097c0f304fe07f41c1812f13e1077e03b85b682bf2bbc97b81fd09fe5ee40af8477054a51bc15096c3042a060a0afc14713c504be1798bb112e22dc41998f8513ce278c4f481470e0a141a079c9f104fe111c3cf8bb112e22dc44b988b901020e8c1c1815f03fa02b407987850bea10ac23b861b025e151c17382fb0de60a843b0849925ed02b63cf8bb1028e077c05640f3a6760e8c312878901e6081c116803f0c65111e3cf8bb108730a644b9427f81ee017210dc27f0435102e13f840a804f09fc013443584fe2ffa08fc27f023d109613f8dd6800b001425e414584fe05120c6c27f0319079e13f81e680ff09fc03f413984fe04e21e7c27f079d01560028054883709fc60843d784fe0f5a03ac27f00e9102613f9624880f09fc387440384fe224a1fec27f18910fe613f86e087df09fc92a43ed800a0fb21f5c27f22550f8e002905487b7001480443d9800a51a21eac00520cd0f4e0029140877f0014aa243b984fe1cd21dbc27f18d10ebe0028946875309fc9af4389800a21721c2c0052e310dd613f924086df0014ae6436b84fe46e21b3c27f235d0d9600293b686c30014aa0435f800a504a1a8c0052a250d3e00294d0869b0014a524347800a522219ec27f26210cde13f9388866b09fc8fa433184fe46c2197c27f17790ca613f85aa864f09fc7f7431d84fe3d0a18dc27f13090c6613f8bd6862b09fc5624313800a4092183c27f1839089e13f8226860b09fc7ae42fd84fe21ca17cc27f10f90bde13f88fc85eb09fc1ea42f184fe35da177c27f1679))))) (q (q (q (ReplayFast.packedGroup 6 0x6e02e827f0036008c00e803d00fe024c054407f84fe01fc03e84650be202a419d877f08c20de484c8ec50d8e00640e8403d812200f4049c77f08c2114463580d0807b024400a92c100fe17c405a8031012609c407f827b020a036c03b81bf04da00f43c0946e820b11e423d807717ed03fe09293fa816b17c424a8463016a11e47c48077104e0092048c5f101221dfc1c580fe8123127496085f1020a004c705909904f6209c0128077037e024423c410580024b0408280310546576c36386e90db6078a082d2d508c60b44091803681a30fec06840ff8efe37fc2304093a58217c4018809300fe02d406d8077037e00f480987810c82361c0e982a681b717c4374816b039e36b40f781cb0f0207c414f40d18be21dfc71d40b58be211e423d80772ab1024e1fd80930062049415181ed0dd2404c0df409388c6041423c80770dd10246231842280ff019c0638465061601f405a406790724b0403f80c900cd01fe41c92c10052019e374875d0ebe126c69c402990720b4c290851a803b26f400d82ad003a0a640344027a86a2ec200ec27f00020a641928bb48037017403f801b004609fc302801d14f2291413489d7004e287c1609095009613cc85b83b7063625cc4be856b1172216c0148a810d722b2c854889b04162ac432c80fe80531a9c302873d0cee17cc1a1853120ba448420b841f0062062c8c98465004a0bec3488036804f29e404880670de100764de807f04ee006c011827f003a034401382bd14e2285451d82c1189613cc85b831b12e625c45e886b91736100cb13920a804f009c16a82c907b20e2416f90b7060e17944bc897105b6250c5b8820b080e40840148659123e228c06d40278c0a1cf4049811f216e25cc4bc897112fa2f445cd88b91296250c5b8885b06ce0c5421f843d02ae1c146d98d9d1596103427888a1114a009a08fc289142e12a462590b70bca1c14183897312f225c416d8b9b12862dc410583671b66047cb4f40938b4a1cf45068a3d02e20b044b9897112fa2e6c5b8885b062a10fc6d9831d080e10f40148f231166024c32c81ba82af448409ec19b1561034600e807f0036008c13f85f30d8e05a41a1905d0062034415e8a15147642dc5e8920b01520becab7846081a3008c13f801d0036034416490b712e62de41c4827f0d8e17cc8b7834e81a3181433b813d01a242da09ec5a50e7a283400b817081a325cc5bc8a8b2005005e00b8972803b01fc00d80230b4a09fc30283210122019c06882bd14e226c451d84a9189613cc85b897312e225ec5bc8b9b12962dc4201888706ce36cc56e8869003a010444a908311d2030470181c1027a1834514413d87a2400c5a783910bd6087a068c27f004601fc048806702be01fc13f80230122019c05f827f004601fc048806700361dec1e8827706420764302806916f2252c0228659176225c45b881d901a2562446389b30b12380c26785e5182e2d3c0e0821e812317cc36381690686590c10b956f25b61184054407f93e2017400d807f01e60124a1a809080ff006c011873d027a055c16582d5059205dc1a390b7055601fc4b98e7d1a0a22e4461822682af54d40ab89c5139a27044df924305fe13cc85b836b063625c44be8b7110b62ad48c9804082af055c0b1c08d00d1055ea9a89f3278a27fc4fb8c4b09e642dc183831b12e62f44b22819b030904f62d2827f02ae0b2c15e82c907b205dc104813d06be0b7c2f2969505fa241445b894f1e7219640c38e010d4e06f40cf8163070a10bc2b7413d9072127409e4157907209fc24e806916f22e6c14c89c5139a26fc92190b709e610244b88b71156a01040db89cf027b011c06384650ba901a64b9817080ab02345da401b80ba008c13f812d28720154011827f025a006c0798049027a04b403480a512f6221c4b98b9b09821694192815702bf196432b89a682af28a453889b1142a36cc21f8315087a376c791413d88a202a42f986c725b6020429d96b280d311440968325176225c45b880ad00d21ba403b84790aea4892034c4510152116427f84fb0aea118c23b82e7006209bc379888e80370154011827f025a006c052897312e225f45cd88c316e2216c03482cb138226fc4e195352a72066417f84fd211e10f41b5818d065901a603480f2803707cc13f812d0e7a04c409e8325176225c45b8801b24f654b200dc069003504f622885f30d8e0e0c27f84fb074a2cb49be821903aa137a02ac05d04fe008c096805501e704bc15e4055804609fc096805501e601240968069014903ce41c8451015203cc01881f50256590c374808128e609cc1ac8353059a4bdc2e585c1074a112c209803681e7114424a8463269611ec374840f08e102965d8834909fa1d52048c06917610156011827f025a01540488bb100ce01a44de406783fa053441c92f703ae1ba4064852100cd0246096832480d325cc046960c80ab053422885f3008e04f459640478d8e0242011cd8500ba278c07980230e7a01540ab804703ca09a2023c57b014a0b2c16a82c91eb21414580854d12e625c44bd804711be2dc449a831924d20c14034888d0865029631580a482af0154079802304fe00040ab826913ae287c51985510a1e0eda0abc2ad00460154315873d014b15443cf8bb112e609741414055855a27c413f802300aa09ec079879f137a) (ReplayFast.packedGroup 6 0x1f4c28c92f707821e3406f4005855a1cf413f860500063fdc00689bd003e0014257879f176200f400d8a36800b0ab43cf8003137a00347fb80051a520072022c9ad0cde2892002c27f00063fdc4de8045000a011c02486a70f3e2ec44b98b9b1b4a278a024c30d104600341d983c109fe1e1405896d2808f057c4d8866f14510116001803b801a02f200fc79f14b615442bb84af176225cc5e88b9b11be0a0c17883f505ca10c4890401d976225cc04689fb1402006e2bb803a800b1e7c5d8897312e2023460c80d313f5000e6c289f100ba001413b800300360ab44ef85570ef600741db89bc803b01743bd84af176216144b88b71065e086c866400580060014315801b0e7a1dec00e8045003d007600e828e808b1deca4c84af176225cc4b8858505362e6c011833f25020ab201ec5570325008e0c889c4803f09a402289d6803b27640bd9079050d000e13f80050be218ac00d80230e7a3e240008003003a00f400f80850dd22d34012836f008e13ec0d0802b15de4e6a023d2c100023e242f886e9169a009427d8109034e209c5778d75092a361c5d9403d800609fc00280011f1217c4315801b0e7a2cb4042801f93e20174192973b12e625c45cd89bd055a27741118072803b000c13f80050002006c00f827b2a3e0c9400e89f0803f000ca8f827f000a00047c485f100362cb400f8325002a09c44f880ff029e0604259801d8b0a00f2001c00504fe3e2401188390006031c00e8519061602fa00ec05d04fe008c00d8005000600741398001064a2ec44b88b71055a164c063802b005a20e47c4804700921a9c18d82a906b60d543ad80b32695012600084fb1afe0f2428b40478dd201aa00ec27f000a000402e8325176225c41568b7112e62e6c011883900363ffc37991670d4e24da001c023107209fc00280011f1217c402383250006007497b83410dd20324acd809300621d6c9a5857508e6046c0f6878103a60a7c17d803d809225c401e404996e2151c4f8401d800609fc0028001064a09cc002802304fe007401ecbb100b9007641c897317360ab46b086a70dd2066406482a906aa31041ad400384fe0014000802300360c9496088391f1217c445581fd165a459c3b280c90d4e125401884830256049494281ed06da0ec4271803f003a000c156401d92e230646e689f0802f5dec2264005800a0172003c20105cd001600d80230b4a09fc302873d003a00140798049000e50d40308bb1076e25cc2ab80ad002e2912003d4390e7a001c160803d14520d245d883b7063625c42ae829b013e103201ec00709821694302873d064a005a003ca150cae282a002c01d0036008c13f860507a204b4257800513ae0b2c4e689c1138a155c2c28c4b02da13cc4408007060201fa002c12d000a09a450f803d1489001609684af012a0af416a8389059216140b68307000a01e418083bb0c6221e40b282da812b04b40308095007a28ea04ac12d00c204b404a85570ef60eda04ac12d0b4a181439e877b002f2ec46d78705002d01861448147141901562ab83b680a310ec1619120807b155c28683b6803b27c400e801b004609fc02882cb139a195c4e180610079014600e801b004609fc02a80f301461464052897312e2306402880ad012a08e4510405181e609fc28c80a512e62e6c212897116e21cf40688519018e20e402880db1919028e00d805501e6028c05a40ad847228ea051c01b00aa03cc00e802304fe02b413f83250e7a2ec44b9897117362dc421280a301a3057c514822314e1028e2f986c725b60144051869d0aea104423840ad9072053405681fd01ba0324b4780d081bb05343748025021e0552068c1fd029a20e401880d1092a37cc9a540db8616031c41c849b017f4bdc28e40b5a56e02d2051d2db107200c4b2181f502561ba405140b5976225cc5bc90bd13bd024e139835a80ab01541564079a16e2dcc1734055804609fc096801d003600f402a806180460c2c13f8519018e20e403090b712e62e6c853928105521a9c1ab814b03f60e046cd80dd022a0e5c3144061825a076202ac0b5147500f6023812d07a220e44ef90b712e625c45cd8b7125021a9c0908968803b00744ec828f02f60234488807913e2006c011828d13b20a3c0bd82b7041209fc0968a9f050d0076011827f007a007453c82690cae28cc0968310803b007415e812f003a0b2c4ec803d05aa0aac104802304fe04b483782c8803b276401e801b004654d400e89cd138212c417f827f093a04b44e28557214e54ec4c786f324f6216c36390d5065900764ec803d0036008c02a808d132a00740488194803b015413f812d003900f600d802304fe00f453c826913ae2824a6982b70e5609a40968a9f148900f600d8023007a0b2c4e689bf00c22714255855709e6312c85b816d060e25cc20296a680c3273425a827e807b008c00d827f012601840b182bd025e01840b182bd007a1b1c70080be80c304b403080f281a31ba459685f30e7501860968060812705dc04989f7016b092c85b409384fe04b4b06409185fe433203fc307077608ca00ec50d003901861928054807b1dec01e8269008b282483c8a44807b1dec257803d0412015415e82c906be0b7c2c280450bca0cf425182f907de0ef415a82b3123a03ec774403dac3e36ba00ec08d11ae082450682ff00c1)) (q (ReplayFast.packedGroup 6 0x2d600187150bf2127428a83f10d963784888877f16ce0e2c210930c8167000c28a8451222237840e840b1809200ec03680a7257e3ffc37980ad8006127428a83f12626000401185fd0246038c29b877f04b6136c5d383e1020102a696093170061029e001849d0a2a0fc498984510112137c888802308ca3cac00d825902464b0407881f9034a05aa052c49d0a2a0fc438a8023000617e49898001024614dc081877f04b603c40ba8ba681230f8c2ab8a45012227da051c46507fd027e18d8099176225cc4b88b7112962e6c3c7809f233a0ae450684a900820fac38581670271027e5b889f313ee27f4b17809d88060ff2047c515093a44c472385d9018a120a036c03b00921c940018049007601a43bd849d176225cc5cd808f01ce004c705806d0d4e071c40380030be2326c84c8025019220e403485230a424b0401881f51b1901b600185f11936426401282e10b8e03246b08d7f0216090c036408f809200ec034877b176225cc5cd897116e2023c72d83d706360264154809300263a1c15c80950a46155c2ad8a3d10d229148418ffe812b4b046b08d8f062607d40fd8025006211242454093800649e42929662811f20e403487150576052c353808d900e071a034c003013a0134700403b800601240348ff7001a00ec3cf807b0d4e0f7472d407b97622e74049403b807601a203ac1f71b4a2842034c04900d2023c3cf8bb112e625c45bc8b9b16e201d4353808d1db60dfc9d2807b05e902363cf8bb112e62e6c03a86a712e22dc4046897d10b6547c14b8049161e1c543af837303c20bd473780ba811f01a4a8f80490f1e00043cf8bb112e625c45cd8b71011a023c72d8199233a35a450f80bb0ce5023e034879f176225c45b8951f06e60bb44f1408d82b22822034c0691d72020e5d889f104f2278a034c003009200043cf8bb10f1e25c45b889d912e62e6c4f889e313ca01ecb33842d2cea3fcc1f58adf0e1227a406a8c9680934a2415694f1009201a40418237025a3fdc3bd8bb112e62e6c4ed89d924e2277a041c06900923fdc3cf89db176225cc5cd89e30aa2302202cd19d07c501261568049094a01240468083046e02544ff8a73011e161c5d880970ede016404f4095800601240468083046e2c7c09a82b10ca238441a2855706ee005a024c9f113ce020ca8f808d046e01244ed89d90562028c04a89831901028e0018c0f0429012600180832a3e023411b80a313b202940248bb1012a13b44c1919d0d4e13ec33380f4814b000c2f986c7181e2fbc02340a38106276a024c2ff12e625c44be804917362dc442d919d17523f2c55a9193087a2b7a046c08d13cd027e2868a3a811b4abc4f889e70106547c046809f012a25c40b8409f810202340418237013e1bcc0d683e6813f000c36385f30a764c4c3c487c508c102565b895d4811b08dc04681172872000c041808d046e045c1928bb112e22dc40238c0f2a3e57544f3408d93e2020c046808f8f1e27fc50a951514b20ac40d783292491023611b8083052e1e3c3cf8bb112e22dc41a686f30e0a09ac243408380d24a2203fc2a9063501e6711800280e74b140014069800608dc555823080c71144031800308a20324171804f014e138c109811c80c7000c37492c509f61e142fb8b2701ea138c30e8b5280b7112c22084e280ab0864a28404b80061ba4170802502260a4464d86290f0a57942db4009800a0022024c2ff06d5008e0018515031d007e00290a7011e429200dc003021a040c2be40098aa21382002c21d000701744de82ad000a2a540018055003e002400d866b0cd227c40348ff70582012400180051736008cab8860f147a26a402d8a208037006c1d54009803e001454a8069003e1dec00f8009000a2e6c54a8327176225c45e8829513bd007e0248005152a03dc0008083003d002602a82c1000a2a543c78003147e5d9c85b804b063625cc4b88bd11172100c0044055800a276a024c07300b9006e51f976700a9002609e9644800b01741568137000a2fec00f4005937a007c0418073000a002400f81310b4a0c841e880010ef62ec44b9897b1736221c19389df00f20ee41b3889510c603040314005855a01cc03f8ff7137a04dc004860500920bcc5d8801b000a278a024c13700123fdc00180011d722ec44b9897b1736237c046893513d601240ed40939b4a071c2ab8a36800b2ec44b98b9b064e3fdc212897b126a023446f85510009006e0018973173610944bd89350f3e297451686a907ea369478b801b224101262128551009101fe09b879f000627c40398009176201fc4e489d104c212e203fc07313c61e7c5d8897116e225cc5cd800913e21e3c03f8001003e0c9c19a897b126a25c45b8807b13ba0fac54c407f84f227c2039c07313cd01e619383b906ce2b72039c651003d01ae05482e90061016628a8cb680930c9c002c0051b49007e00189ea800b1af4434888b086a3aac0bc4003826e0174001827f000a007c2f888210e3a00f63cd80590732202200fc2ad000626f47fb801f095e00f44ef40239736429c011401f803e001600280031fee1e7c5d889731736012415640618aa228da024c14513b500763748de70049001602e82ad000a000c39282310092001400189bd1fee09fc1c7801d286a5efc73d960c8093001400fc27f025a53c200ec14d061a) (ReplayFast.packedGroup 6 0x1fe1cd8eda8093009c02480ce80eb26944d683231351012602480719cba009a02fc46302b50126024800280a7000c17096772cc6511c0ee85c480932aac11b404589261c643b0403d8ef2083439b8e930996017c1c38ad506c500ee0018267130d009e01382ac80571c2c1774027800602ac02480530056009c2d0402b800600f4024802b015617c401d86a71ed2011201ec049015600ac031871d0be201c4410803c80e3000c0158ff7004e02ac024805300e9018e00186a71ed20f7441081cc805700ac013803b00c650d45d88973173601c405981c680e3012401d80ab0056018ca1a80270d4e3b6c1bf8807095e02ea031c03b0056009c03194350151018e00180ab007600ac024948f004e1a9c76d9433286a2ec44b88b7113e2118429582f480ab0a5ca0b849e8057009c055803b009200ac02a84bf00063da45bd83af08920e7400a8025262606ac0d881b480ab00ec031802b009202ac25f800316f604444a0839d063e013c02a4063800600ec01580ab00c60122015c003004e02ac02480bf1f120094027802b00a6000c0cc82a90426327c2718ecb036900ae001804901563e2405f8025010a00ac39e86a71afe042c64f8071176225cc4b88b7113e202447ff86b921062e6c0f34071800613b4888402b800602ac024802b00a726245e8831f176100ae03880530056009c055803b00921e3c1a8971d016e2ec44b88b710cd2527a038c003009202ac015803b00c71a9c04140538006114405580530d4e409c02784e309be0e7430f84ed00ab4c4c03f824c80a7000c02480ab005600ec041402b8006114402480ab017e3e24012804f09c6137c1ce84ed176225cc5cd802b0216084c6bf82a90d4e0662015c00326260152013c0b500a600ac01d8049004e25cc5cd80631fee179ca3a808c80c7014c01580ab00760124a1a8bb112e625c45cd80c500e2018a020c4a9008102d6015803b00a614245d88973173602d435381c72be219a41b040b5800600ac01d80ab0092020e7b484be80c703845014053800600ec01580ab009234f425f4045a8ea242c393869f03a608ea015c003015600ec02480b5018a0114a47805300c6028c041802b0d4e02dc5d8897317364a04016ca210cde26a2015c003009200ec0558045291e014c05a8063018a020c2f886211ac200b40159415025250d43208bb10de6032a051cfb51375020e00180a30dd2032441c82e30a46148401881f506ae0bec1958575286a1e3c5d8897116e2151c0604063800600ec0228509009202aca478053010501160018049015602fc2f88f8905c200940278213193e011406484e3073a4c4c57e878921823582022c049007602ac06280b700c62ec44b98b9b017a1a9c6d280448183000ca47805313e1028e2f886212866028a029c003018a17c43cd88230182014a068c2fb05ba27c2051c5f10c4202fc41c8d6108ca031c05184450049031600185f101990306094802b082a03b484540bd80063e2417080bf004a013c10980bd1ac2032429340bd8006327c05f8f89004a013c2a540b7863e000a031c0031f120b8405f8025009e084c64f80630a9502d605f87150966302c1c18b6522022b4c32040b18006013400740ab80765b82048c0490c561e3c14d406f948a095451b40618aae018201dc049007601bc055800101223fdc05a80b1165625cc5cd95330aae0f8c51e89f72a2228fa05ac0030f363fdc2f88727052237949a9863d16ca0f141e181e88163000c037804901563da4353831f015102ae01d979081433ae403d406f800601bc024803b01220004073831f079a3fdc5d88973173651d40e385570c1101be024803b012201bc3bd8ff7176225cc5cd80a10bce201c1eb40a1a80601ea037c03b2b8601240488725009202f4001879b0bf21c9c31e8537078601ba04fc4dd00050246048803b00920004bc840918ef600ec5d8897112e62e6c4ec807193e22dc43c789eb079e02dc4ef406d821a028202cc00308c2040c637403b809200ec24e806d00b21c744108a65279a131c898831701560caa02cc06d00b21a9c05880b480b3012403880b100da00ec0e8877b176225cc4b88b71013e016476d837f095e024405d40599736396c74380592901027e001806d009202c43bd8bb112e22dc40388275002600ec0e8849d013e27c42f89099017e382c8aa82f5004a118410c8502817f000c2f88c9a813f396c04f40bb976225cc5bc8b9b099654f4a2a89f6813f2ec418d89731ad22e6c0e3809f1c1901c603886a7016201b405ac77b01530f5418d4071800602c403680491ed201c472d877b17620c6c4b98d691736520405480b387c6155c3a140a980da02c43bd809f13e101c6058806d00761274024873d0c561e3c33b83730ef62ec44b88b7105ea15d414d813b03f21c542fc835d0d3e1a740548b65082e2d9c012877f00e102c6001806d0076127402480010a2a0fc498980b1016602d4009827503460e7cb4981ea816b000c024803b00da02c405980011cb6127428a83f12626004c13a81a3200e0e341cf80b50ec218dc3c484d707960aa4280831a816b000c24e851507e24c4c05d8003093a14541f88001174e07fc011877f18d50226001849d0a2a0fc498984512222008c26d8259020e09d4044839f061e454c23281a91ab102ce05980b503a102ee0d481a7061d))) (q (q (ReplayFast.packedGroup 6 0x3eac2268029800a071a00fc007017a148c00f86e9013e0194230847700bd007e0648028801708dc004800b000e038405c8047004201c41908277045a3ae45d8856112e62de45cd844d038e06743538065008a3eac21d801e808b001c05e80c5008a02ce08f80cb08ee02cc07b4045800e02f40629773008a051c06d40658bea3662022c007018a00fc05a84d106fe10aa005c237000e03840238021017a17cc07d811700ca1b1c84c80ff1b32009408e80d1001600c406983390089002611b80090102035c3b780110041035e0048237000e05140239275074604b4116807304a611442714073809e045437480728103035c11b4009846e001c19080e10042011c096822d0f3e020472e800904ad03665d8897317362de400386770092155c7d590a72502036421d861115d5053e85289de828302f406283572b3607ec6d580e50196013c72a410f800e038405e80c51f1202fc012804f0682047c065861f193e138a033c0070a46019a038c00701c23972028c07100a228f2038c22b03ce1034038405b80b6283206bc007018a043c060804f026500ee062803b0be212cc363871503a60e0c0a0869d0c82379455b80d680a3155c853928100a23eaa0a2c09d028a13dc374814d809e03ca09cc55102c1001621d800480132f443c7800913e102062288081029604e408a84e281b312ac28680d880570c040154125800e057404b40958a46025202fc0c528de017c23c4119817a11840bf93611b3611ac48a964280d7001c07d81410d4e071c03583be82132dc43c7822b053504160478427019605cc3a5804f04b2009426b844a820711dc09282d1006103e638a8515004630542a240e98bf2001c114827501f1025e003809701d103560698c152c85026e96a8c1509260f1491a83f309b2032a046c07d25aa07b4abd83c308ed013600380bd018a04140fe804d011a026cb21883901aa0a8207cc6cb020503a6062845101f205a4076810923ca03c2068c0bd02320c2c0744059800e020c05e878f00b205a410380d30aea034207dc30902fa048206acd9501a9025e2288007018a012407d80f902d203b408280250542013cbec4021812e00820a5c0c508a21e22001c203000502be0578002828f134c001414589de000a0a0c53f000504f60d580028277303c001413984be000a09bc18f000504d60e180028137026c0014133836a000a098c987000504be14980028257115c00141299e56000a090caf90005047e1098002823b171c001411b95ce000a08cc3a70005045e1488002822b2c9c001411392ba000a088cb950005043e4a08002821b40d4001410ba91e000a084c52f000501360268002820f3da40014105847a000a081c281000504061e3800281ff243400140fbac9a000a07bd5d1000503d6ac9800281e7510400140f1861e000a077c2470005001600292d681db455c00140e7a2b2000a070cd970005037e5e3800281bb2dec00140db980e000a06ac87f0005013e027800281a72b2400140cd8482000a065c24d0005031e1248002818b084400140c385ae000a060c2d9000502f616780028177091400140b58486000a059c113000502c608380028157042c00140a9821a000a04ec1110005022e08180028107099c001407185860662036cb71013a27a202dc2611421014e11581e68093000c10881690066118423e806b082e11d201ecbb1173a0f5a019c00302d200ca013c003000e05a40198003000e05a41088461004e14bca378bc7179604cc34c869b083e1a5c04884f8806705fc9b0860122ae1b2c2a140278006001c8ab80f9000f009c067800700e1003e5ce844c800f000c00380c515564a22003c9e52d9e001c00789e50e4a0e3ca67400f800627940038ff7055a00cc4ef85571d7219744f5800d104607f41eb89890c9634d44f390a5001e1c7401f83131b7e0df2019c003004e00cc0778aab1c22279a019c007046e02c4bc84007800e033c0134007804e397401e8007018a0dea003c049007a009c029805b0ede000c08882510f1e2cfc4f882ad2f0231bc4ef80cd05520b842fa85f326ba0e8424b803328fe00fc03c86a7088611f40e2800709da15d41a5405b807a5302029c003007a279c70894c080930124062803d06f5012601e89f1004e09443c782ad13c653043b7800302222cfc06682e10f0617cc9ae83a128fe01e435384430516132201ec027019e009c72e8003009207f401e8839055a016c00a81510eca1d9c9608053009a031c0458e6880b70314142809324f201a415486f32582066402d8522807b0124062803d2dc1016e6138ffe807b0124062802704a21e3c1e889f1055a278c02d82af007a1c54036403d804e278c15689df0ac227943cf873d0f1e396c1eb8989131a34d449a89d913d2177c01e837480db000c0fe930b05c202a403683c3171619040a08e5e80db000c0fe930b05c217e404180c500da18f45b383e502821d8412794251bc101b600182e100da397a054c00303fa4c2c17085f9018a2e1407f979d182a2d94018802501862e4405483c30d3e0eb466d40a987ee1d5c3d04091961a000a02dc003010607f4062804d01aa396c02d82e1047a0ed408c809b0f020f0c31783950ea2190c1f98189028206cc94d824e80b7000c64f8499073e1d84379828b00b5023638f848f0ec1020e00181231865) (ReplayFast.packedGroup 6 0x1e7c00d8321052e03a2005c009000e0314005800f002e027408380dd002a5644224837101da0064079400f8012001c00b80b70be2038404e810701ba5cec224897301da03cc5bc803f002a5dcc00f8b4b06e2053c007401f802e0054003809d0012041c06e844901e6002c0768397003300641d780ae8033001c04e8009020e037422480f3018a04c400c8112802b001c04e8009020e037422480f30002005409e401d8056010200bc37b0017002400380c5001617c405f809d020e051409d8b4d0db603040799773002e08bc9ed4017801600242f8809d169a001c08386db01e60514bb980c1027602fc00b935901ed005e003800b01c2002408386a7016e5cec4b98b9b038e2de404e86db01e600fc06e837f028a550c73189df26e60112005c009000e002c7fb8d2910b2003472d80cf0142005c2cd82f30aa200f200bc0070012002c694800d019e396c42c879b045e031464f87890f3e04a418d82a9026e138c06380cb07be04fc5b4400b8016005c00e801f1cb61dec067973b007a0c6c4b989710aae0f8c2ae82c317362dc452280531479007e00e801700160dcc33b873d0f1e0024315877b003d007600e8e5b002e002c3bd80cf2e760c6c4b989711736277c4ed82c300da27c200ec027002f5b8400380090016277c05e83210ef603143c78093002e155c00e83d7130627c40dc89e2803b155c255873d000e031413b878f06e6006c4f181b90af624144c1892f0b6a083c85290a7044a350a00dc0090c561e3c5d8825513c5005e00380bd0012024c041800b0442550c0e3898316e2016400380bd018a036c0639773028d00464b98b9b00d60022005c00b0022007400b82050042098c192803c802f0074008800b019e005c01e84ed0f3e006c004849d07e2002c00380c5026e02b42fe808b02461c7c082401b8016002400380ed018603041cf84010036139407e80ad019a048c3a98152802f002c1b980170272276a00ec01100161cf4004862b0aba156c00e8205064a008472d80cf2e760c6c4b882c310d204249e44021864a002c39e80090c561e3c33b8373003f03acb9d401d8aa2002c0048007002e278c28a849d004602b41f885fd0116048c38f842702e6023c3a59639029a009200bc009014a278a008c00b0012025c0678011007a1e7c05383248023002c0038009012e033c72d84510982004400a8205064a0c6c15480990586003c03e8077002e16947918429004a07e409581230205005e00480070016114404b800f00fa4b04062829700ae021c0e4859d08e637cc9cd80e303f2060a008c00b019e11440048007018a029c14b879f06360aa4007807d2582004426f80c70196138c1f481490ec900462288009000e04a4027814b002202a4045802508ee104c2b840118012001c03e92c1018a03bc046863b028608d2007c0c528de037c5e5847880170134004c007018a08dc0048ff700160af432886590cae0afc0c38265028a0274164801d0196007cbb9854d28de09f49e687d310421274097400b800e00247fb800b0042003400880170172012400185572e760aa40074017801600440038009004239740238ff7046e0314039812d026608b412b82a90aa2003a008c009004200340238007046e031405e8111061a208c09080112ee6032c08f80f501ca35cc0fa97151b1e0722008c007025a36540a0400b80123fdc11b8007018a038404e800b00220d1434984ab0aae5eac4c490a7019e0aa400b40118ede08dc00380e101020042005c0091fee002c2ab84ab046e001c07080cf028a1dec0628070803f00247fb84ab046e001c07080cf028a1dec04e80c5003a005e2cc80ca8017001c11b814513bd002615692890016002411b86050e7a007c5508047017249d40198557006e049c0248bb1002e25cc4b882c516f22e6c5b880508093143405c4037800e17cc08b86c721323664076802504ea0472019c00b003e002405c8047154208dc00380c5009200cc03c80370ef62ec44b98b791736017c0e380cb023e1a9c0a3806508ed01e600380b9008e08dc062822d1d723d644b98b79173611340e382a90d4e0194059805f800e031401f977309a2051c1bf811a8067001c06285f3022e1b1c0b480332132366423080910049012600380b9008e2a8411b80c50ac208b4024877b176225cc5bc8045006e032c08f814700ee11dc3748064806f1274009800701da030c00e86db0b6202ac03294650b7e00da022c0070ef60124062803f2ee6011402f8147094e3c9c08d40458176007200fc00b001208dc00380c5003e011495b86ff0956155c0678071ae7631e44b9803f173644cc0994045803e08dc04e800b000e031400e80cf019600fc03880450956143463c4045846e002c067801f027600240224071846e002c067801f027600242ab8045948a56fc6d7401f846e002400f804507f6042c04e8007018a01c4065977300bd01c6003813b013a03b406086db169a01e42fa84770b6d011611b8009000e04ec04e80c5003a032c08d803f2ee60dfc00580090ef65cec4b98b7913be16dc25384ce803b001c06180c10039007e0048eb9046e02740058007018a5cec4b98b791736277c00f844d0552032c11f811a803f0024aa1400b801208dc00380e1008e0084005801f0ef602e42ab84ab00e20c8413b8bb118f225cc0218b791736)) (q (ReplayFast.packedGroup 4 0x1c0338077055e0352007c00d00160024003803b006d0006006800b0012001c0628001097e3e2403980ed018e043c13a400d8016002400395c3001e3fdc6948859001a2a8400b400f801627c40078e5b00221dec2cf801515420c6c5d8803d12e202645b889db192e0b0c00e8a66802b002c008859f00121dec0078e5b13e25784ae180131cba41ec01e8557012a00d2008c00b2bc2570c0098009000e03140088275002a145424e81a307e20e7c07680e7018e013c26b810d0162096200ac01500160044550800f002f1e7c01e85510069005600580111542003c72d89f12bc2570c0048007018a02243cf831b17620aa44b880f116e247944f2904f0cca0fe2008c00b13e22534af095c30026002400380c5064202f40348e5d0f3e006c008801500fa005c017809a802f002400396432af647940904015ab86001c05e95e10012004c06280d328de026cb21401188a2001c09b8011026a138c080839508ed00462288007001204a402784d9021a17ec1e1839308320094b2180d3024201f40b78030801f002c4f8894d2b86003c3bd859f00222a8406c8bb100ea25ec02d8665126a4e5c9cc80388023002c007859f00121decae1800713e225341908e5d01b22ec400d81190021003e00595c32bc200244f8894d0026001c0928e5d01f2) (q (ReplayFast.packedGroup 3 0x2fc00085f100aa1a9caa181c6800b003c009800b1cba0004004800d016e001c13b83211a52028c5d8897316f22e6c00880670aae12ac85292810996429c021800480270004005802c8023001c0068009007634a405e83210002003c08580bf0026118407b807708ee1ba403f804a801f0044007800d001217c484c800701da000400580028023003400480bf0be2426401280850642004400084af00163974004800d016e001c13b8bb112e62de45cd89df0aae132c01490a68027002c72e873d0002002400680b70c561e3c03d806117621a9c4b9806f1db62de47d64011801a002405f85f121320094000800b0026) (ReplayFast.packedGroup 2 0x174156800b17f627ac000800d001600240038e5d00063fdc42c80630141000e007800b014639740098009001a02dc002873d002203645d8897116e225cc5cd8001000e000c4ed82a913d20cc40cc802b0d720102008c00b1cba002400680b7000a2ec44b98b9b001e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2439461 : (runProg 6 (evenMask 217) (s2439461,get4 s2439461 0) p2439461).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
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
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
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
  intro h11 h12 h43 h52 h58 h64 h91 h110 h122 h125
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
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
  have u107 := (R u43 Z2170 43)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have good : Claims4 f s2439461 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),Z3254,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1212 u72 72),Z4085,(R Z1212 u72 72),(R Z1212 u72 72)⟩,Z1860,(R u121 Z2532 121)⟩,⟨⟨(R Z627 u69 69),Z3432,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1440,Z4161,Z1440,Z1440⟩,Z2019,Z2707⟩,⟨⟨Z872,Z3690,Z872,Z872⟩,Z1543,(R u43 (R u12 Z2233 12) 43),Z2814⟩,⟨⟨(R Z1051 u69 69),Z3868,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1695,Z2390,(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3298,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1274,Z4102,Z1274,Z1274⟩,(R Z1900 u69 69),(R (R Z2588 u116 116) u122 122)⟩,⟨⟨(R u70 Z670 70),Z3501,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1477 u125 125),(R Z2060 u72 72),(R Z2750 u125 125)⟩,⟨⟨Z925,Z3742,Z925,Z925⟩,Z1587,(R (R Z2273 u76 76) u107 107),Z2839⟩,⟨⟨(R u70 Z1089 70),(R (R Z4033 u27 27) u91 91),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1731,(R Z2433 u107 107),(R (R Z3075 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u12 Z433 12),Z3315,(R u12 Z433 12),(R u12 Z433 12)⟩,⟨Z1307,Z4120,Z1307,Z1307⟩,(R u70 Z1938 70),(R Z2643 u116 116)⟩,⟨⟨(R (R Z763 u8 8) u15 15),Z3589,(R (R Z763 u8 8) u15 15),(R (R Z763 u8 8) u15 15)⟩,Z1494,Z2117,Z2770⟩,⟨⟨Z980,Z3787,Z980,Z980⟩,Z1622,Z2320,Z2862⟩,⟨⟨(R u7 Z1124 7),Z4050,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1773,Z2468,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u12 Z540 12),Z3352,(R u12 Z540 12),(R u12 Z540 12)⟩,⟨Z1393,Z4145,Z1393,Z1393⟩,(R u7 Z1978 7),(R u52 Z2660 52)⟩,⟨⟨Z814,Z3632,Z814,Z814⟩,Z1518,(R Z2167 u122 122),Z2794⟩,⟨⟨Z1009,Z3832,Z1009,Z1009⟩,(R u1 Z1647 1),Z2341,(R Z2908 u116 116)⟩,⟨⟨Z1163,(R (R Z4068 u27 27) u91 91),Z1163,Z1163⟩,Z1829,(R u57 Z2496 57),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3258 u125 125),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u57 Z1223 57),Z4089,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z1874 u5 5),(R u52 Z2544 52)⟩,⟨⟨(R u6 Z638 6),Z3439,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1452,Z4165,Z1452,Z1452⟩,(R Z2034 u8 8),Z2724⟩,⟨⟨Z878,Z3710,Z878,Z878⟩,Z1562,Z2237,Z2820⟩,⟨⟨(R Z1056 u69 69),Z3876,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1704,(R u43 Z2399 43),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩⟩,⟨⟨⟨(R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8) u15 15),Z3302,(R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8) u15 15),(R (R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8) u15 15)⟩,⟨(R Z1291 u58 58),Z4107,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1905,(R (R Z2593 u116 116) u122 122)⟩,⟨⟨(R u71 Z714 71),Z3521,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1481,(R u57 (R u43 Z2067 43) 57),Z2754⟩,⟨⟨(R (R Z945 u67 67) u91 91),Z3752,(R (R Z945 u67 67) u91 91),(R (R Z945 u67 67) u91 91)⟩,Z1599,Z2280,Z2844⟩,⟨⟨(R u70 Z1097 70),Z4037,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1742 u66 66),Z2439,Z3097⟩⟩,⟨⟨⟨Z453,Z3319,Z453,Z453⟩,⟨(R Z1318 u122 122),Z4133,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u70 Z1950 70),(R u52 Z2648 52)⟩,⟨⟨Z781,Z3596,Z781,Z781⟩,Z1500,Z2135,Z2781⟩,⟨⟨Z988,Z3801,Z988,Z988⟩,Z1628,(R (R Z2327 u110 110) u125 125),(R Z2883 u64 64)⟩,⟨⟨Z1132,Z4055,Z1132,Z1132⟩,(R (R Z1794 u67 67) u107 107),Z2478,Z3158⟩⟩,⟨⟨⟨(R (R (R Z601 u5 5) u9 9) u15 15),Z3372,(R (R (R Z601 u5 5) u9 9) u15 15),(R (R (R Z601 u5 5) u9 9) u15 15)⟩,⟨Z1414,Z4149,Z1414,Z1414⟩,(R u71 Z1993 71),(R u52 Z2664 52)⟩,⟨⟨(R u65 Z828 65),Z3641,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1523,(R u43 (R u11 Z2183 11) 43),Z2801⟩,⟨⟨Z1022,Z3839,Z1022,Z1022⟩,(R u1 Z1659 1),Z2346,(R u57 Z2919 57)⟩,⟨⟨Z1181,(R (R Z4072 u27 27) u91 91),Z1181,Z1181⟩,Z1836,(R u57 Z2503 57),Z3231⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R Z3263 u125 125),(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨(R u121 Z1249 121),Z4094,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1881,(R u52 Z2553 52)⟩,⟨⟨(R u6 Z647 6),Z3446,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1457,Z2042,Z2730⟩,⟨⟨Z886,Z3718,Z886,Z886⟩,Z1570,(R u12 Z2241 12),Z2829⟩,⟨⟨(R u6 Z1065 6),Z3880,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R Z1716 u2 2),Z2412,(R u57 Z3010 57)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3306,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R Z1295 u58 58),Z4111,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u6 Z1915 6),Z2606⟩,⟨⟨(R u71 Z727 71),Z3547,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1485,(R u57 (R u43 Z2078 43) 57),Z2758⟩,⟨⟨Z951,Z3759,Z951,Z951⟩,(R Z1611 u64 64),Z2291,Z2849⟩,⟨⟨(R u70 Z1103 70),Z4042,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1746,Z2450,(R (R Z3102 u116 116) u122 122)⟩⟩,⟨⟨⟨(R (R Z468 u66 66) u76 76),Z3327,(R (R Z468 u66 66) u76 76),(R (R Z468 u66 66) u76 76)⟩,⟨Z1375,Z4137,Z1375,Z1375⟩,(R u7 Z1965 7),(R u52 Z2652 52)⟩,⟨⟨(R (R Z791 u72 72) u76 76),Z3610,(R (R Z791 u72 72) u76 76),(R (R Z791 u72 72) u76 76)⟩,Z1509,(R Z2143 u58 58),Z2785⟩,⟨⟨Z998,Z3811,Z998,Z998⟩,Z1634,Z2332,Z2893⟩,⟨⟨(R u71 Z1146 71),Z4059,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1799,(R Z2483 u110 110),(R Z3182 u64 64)⟩⟩,⟨⟨⟨Z610,Z3378,Z610,Z610⟩,⟨(R (R Z1424 u76 76) u91 91),Z4153,(R (R Z1424 u76 76) u91 91),(R (R Z1424 u76 76) u91 91)⟩,(R u71 Z2000 71),(R u52 Z2668 52)⟩,⟨⟨Z840,Z3651,Z840,Z840⟩,Z1529,(R u43 Z2225 43),Z2805⟩,⟨⟨Z1034,Z3858,Z1034,Z1034⟩,(R u65 Z1675 65),Z2354,(R u57 Z2924 57)⟩,⟨⟨Z1194,(R (R Z4076 u27 27) u91 91),Z1194,Z1194⟩,(R Z1846 u116 116),(R u121 Z2516 121),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3294,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u121 Z1261 121),Z4098,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1889,Z2573⟩,⟨⟨(R u6 Z653 6),Z3489,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1466,Z2049,Z2742⟩,⟨⟨(R Z896 u66 66),Z3733,(R Z896 u66 66),(R Z896 u66 66)⟩,(R Z1582 u91 91),Z2263,Z2835⟩,⟨⟨(R u6 Z1074 6),Z3884,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1724,Z2424,(R u121 Z3027 121)⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3310,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1300,Z4116,Z1300,Z1300⟩,(R u6 Z1923 6),Z2639⟩,⟨⟨(R u12 Z751 12),Z3564,(R u12 Z751 12),(R u12 Z751 12)⟩,Z1490,(R u121 Z2100 121),Z2762⟩,⟨⟨(R u52 Z964 52),Z3764,(R u52 Z964 52),(R u52 Z964 52)⟩,Z1618,Z2302,Z2857⟩,⟨⟨(R u7 Z1116 7),Z4046,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u43 Z1754 43),(R Z2460 u64 64),(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u12 (R u11 Z528 11) 12),Z3337,(R u12 (R u11 Z528 11) 12),(R u12 (R u11 Z528 11) 12)⟩,⟨(R u12 Z1389 12),Z4141,(R u12 Z1389 12),(R u12 Z1389 12)⟩,(R u7 Z1973 7),(R u52 Z2656 52)⟩,⟨⟨(R u1 Z804 1),Z3616,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1513,Z2158,Z2790⟩,⟨⟨(R Z1002 u116 116),Z3824,(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1638,Z2336,Z2900⟩,⟨⟨(R u71 Z1153 71),(R (R Z4063 u27 27) u91 91),(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u52 Z1811 52),(R Z2487 u110 110),(R (R (R Z3205 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨Z618,Z3385,Z618,Z618⟩,⟨Z1430,Z4157,Z1430,Z1430⟩,Z2005,Z2701⟩,⟨⟨Z856,Z3666,Z856,Z856⟩,Z1533,(R u43 Z2229 43),Z2810⟩,⟨⟨Z1041,Z3862,Z1041,Z1041⟩,(R u65 Z1684 65),Z2384,(R u57 Z2928 57)⟩,⟨⟨Z1202,Z4081,Z1202,Z1202⟩,(R Z1851 u116 116),(R u121 Z2525 121),Z3244⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9),Z3255,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9)⟩,⟨(R Z1213 u72 72),Z4086,(R Z1213 u72 72),(R Z1213 u72 72)⟩,Z1863,Z2537⟩,⟨⟨(R Z628 u69 69),Z3433,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1442,Z4162,Z1442,Z1442⟩,Z2022,Z2721⟩,⟨⟨Z873,Z3696,Z873,Z873⟩,Z1549,Z2234,Z2815⟩,⟨⟨(R Z1053 u69 69),Z3873,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1698,(R u43 Z2393 43),(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3299,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1275,Z4104,Z1275,Z1275⟩,(R Z1901 u69 69),(R (R Z2589 u116 116) u122 122)⟩,⟨⟨(R u70 Z673 70),Z3505,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1478 u125 125),(R Z2061 u72 72),(R Z2751 u125 125)⟩,⟨⟨Z928,Z3743,Z928,Z928⟩,Z1588,(R (R Z2274 u76 76) u107 107),Z2840⟩,⟨⟨(R u70 Z1091 70),Z4034,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1733,(R Z2434 u107 107),Z3084⟩⟩,⟨⟨⟨(R u12 Z434 12),Z3316,(R u12 Z434 12),(R u12 Z434 12)⟩,⟨Z1309,Z4121,Z1309,Z1309⟩,(R u70 Z1941 70),(R Z2644 u116 116)⟩,⟨⟨Z768,Z3591,Z768,Z768⟩,Z1496,Z2122,Z2771⟩,⟨⟨Z982,Z3789,Z982,Z982⟩,Z1624,(R (R Z2323 u110 110) u125 125),Z2869⟩,⟨⟨(R u7 Z1126 7),Z4051,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1775,Z2469,(R u57 Z3122 57)⟩⟩,⟨⟨⟨(R u12 Z553 12),Z3353,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u12 Z1394 12),Z4146,(R u12 Z1394 12),(R u12 Z1394 12)⟩,Z1979,(R u52 Z2661 52)⟩,⟨⟨(R u65 Z821 65),Z3633,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1519,(R (R Z2168 u110 110) u122 122),Z2796⟩,⟨⟨Z1013,Z3833,Z1013,Z1013⟩,(R u1 Z1650 1),Z2342,Z2909⟩,⟨⟨Z1172,(R (R Z4069 u27 27) u91 91),Z1172,Z1172⟩,Z1830,(R u57 Z2497 57),(R (R Z3210 u110 110) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R Z3259 u125 125),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R u57 Z1225 57),Z4090,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R Z1875 u5 5),(R u52 Z2545 52)⟩,⟨⟨(R u6 Z641 6),Z3441,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1453,Z4166,Z1453,Z1453⟩,Z2038,Z2725⟩,⟨⟨Z880,Z3713,Z880,Z880⟩,Z1563,(R u12 Z2238 12),Z2821⟩,⟨⟨Z1057,Z3877,Z1057,Z1057⟩,Z1707,(R Z2406 u15 15),Z2999⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3303,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1292 u58 58),Z4108,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u6 Z1909 6),Z2594⟩,⟨⟨(R u71 Z720 71),Z3524,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1482,(R u57 Z2070 57),Z2755⟩,⟨⟨(R (R Z948 u67 67) u91 91),Z3756,(R (R Z948 u67 67) u91 91),(R (R Z948 u67 67) u91 91)⟩,Z1601,Z2283,Z2845⟩,⟨⟨(R u70 Z1099 70),Z4039,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1743 u66 66),Z2442,(R (R Z3099 u116 116) u122 122)⟩⟩,⟨⟨⟨Z454,Z3320,Z454,Z454⟩,⟨(R Z1319 u122 122),Z4134,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R Z1952 u110 110),(R u52 Z2649 52)⟩,⟨⟨(R (R Z786 u72 72) u76 76),Z3601,(R (R Z786 u72 72) u76 76),(R (R Z786 u72 72) u76 76)⟩,Z1502,(R Z2138 u58 58),Z2782⟩,⟨⟨Z989,Z3803,Z989,Z989⟩,Z1629,(R Z2328 u125 125),Z2887⟩,⟨⟨(R u71 Z1139 71),Z4056,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R (R Z1796 u67 67) u107 107),Z2479,(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨⟨(R (R (R Z602 u5 5) u9 9) u15 15),Z3373,(R (R (R Z602 u5 5) u9 9) u15 15),(R (R (R Z602 u5 5) u9 9) u15 15)⟩,⟨Z1416,Z4150,Z1416,Z1416⟩,(R u71 Z1994 71),(R u52 Z2665 52)⟩,⟨⟨(R u65 Z830 65),Z3642,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1525,(R u43 Z2191 43),Z2802⟩,⟨⟨(R Z1025 u5 5),Z3840,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1661,Z2348,(R u57 Z2920 57)⟩,⟨⟨(R Z1186 u8 8),(R (R Z4073 u27 27) u91 91),(R Z1186 u8 8),(R Z1186 u8 8)⟩,Z1838,(R u57 Z2505 57),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76),Z3291,(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76),(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76)⟩,⟨(R u121 Z1251 121),Z4095,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1883,(R u52 Z2557 52)⟩,⟨⟨(R u6 Z648 6),Z3469,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1460,Z2043,Z2732⟩,⟨⟨Z889,Z3719,Z889,Z889⟩,Z1575,(R u12 Z2242 12),Z2831⟩,⟨⟨(R u6 Z1067 6),Z3881,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1720,Z2416,(R u57 (R u43 Z3011 43) 57)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3307,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1296,Z4112,Z1296,Z1296⟩,(R u6 Z1918 6),Z2620⟩,⟨⟨(R u71 Z732 71),Z3550,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1486,(R u57 Z2081 57),Z2759⟩,⟨⟨(R u52 Z955 52),Z3760,(R u52 Z955 52),(R u52 Z955 52)⟩,(R Z1612 u64 64),Z2297,Z2850⟩,⟨⟨Z1105,Z4043,Z1105,Z1105⟩,Z1747,(R Z2456 u64 64),(R (R Z3104 u116 116) u122 122)⟩⟩,⟨⟨⟨(R (R Z469 u66 66) u76 76),Z3328,(R (R Z469 u66 66) u76 76),(R (R Z469 u66 66) u76 76)⟩,⟨Z1386,Z4138,Z1386,Z1386⟩,(R u7 Z1967 7),(R u52 Z2653 52)⟩,⟨⟨Z792,Z3613,Z792,Z792⟩,Z1510,Z2145,Z2786⟩,⟨⟨(R Z999 u116 116),Z3816,(R Z999 u116 116),(R Z999 u116 116)⟩,Z1635,Z2333,Z2894⟩,⟨⟨(R u71 Z1148 71),Z4060,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1800,(R Z2484 u110 110),(R Z3183 u58 58)⟩⟩,⟨⟨⟨Z612,Z3380,Z612,Z612⟩,⟨(R (R Z1425 u76 76) u91 91),Z4154,(R (R Z1425 u76 76) u91 91),(R (R Z1425 u76 76) u91 91)⟩,(R u71 Z2002 71),(R u52 Z2672 52)⟩,⟨⟨Z845,Z3654,Z845,Z845⟩,Z1530,(R u43 Z2226 43),Z2806⟩,⟨⟨Z1035,Z3859,Z1035,Z1035⟩,(R u65 Z1676 65),Z2355,(R u57 Z2925 57)⟩,⟨⟨Z1196,Z4077,Z1196,Z1196⟩,(R Z1848 u116 116),(R u121 Z2519 121),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3295,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z1263 u91 91),Z4099,(R Z1263 u91 91),(R Z1263 u91 91)⟩,Z1890,Z2574⟩,⟨⟨(R u70 Z661 70),Z3491,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1468,Z2051,Z2745⟩,⟨⟨(R Z897 u66 66),Z3735,(R Z897 u66 66),(R Z897 u66 66)⟩,(R Z1583 u91 91),Z2266,Z2836⟩,⟨⟨(R u6 Z1076 6),Z3885,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1725,(R Z2429 u107 107),(R u121 Z3036 121)⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3312,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1301,Z4117,Z1301,Z1301⟩,(R u6 Z1924 6),Z2640⟩,⟨⟨(R u12 Z752 12),Z3566,(R u12 Z752 12),(R u12 Z752 12)⟩,Z1491,(R u121 Z2107 121),Z2764⟩,⟨⟨(R u52 Z967 52),Z3773,(R u52 Z967 52),(R u52 Z967 52)⟩,Z1619,Z2313,Z2858⟩,⟨⟨(R u7 Z1118 7),Z4047,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u43 Z1760 43),(R Z2461 u64 64),(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u12 (R u11 Z530 11) 12),Z3339,(R u12 (R u11 Z530 11) 12),(R u12 (R u11 Z530 11) 12)⟩,⟨Z1390,Z4142,Z1390,Z1390⟩,(R u7 Z1974 7),(R u52 Z2657 52)⟩,⟨⟨(R u1 Z806 1),Z3619,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1514,(R (R Z2164 u110 110) u122 122),Z2791⟩,⟨⟨(R Z1003 u116 116),Z3829,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1639,Z2337,Z2901⟩,⟨⟨(R u71 Z1155 71),(R (R Z4064 u27 27) u91 91),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1821,Z2488,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨Z619,Z3386,Z619,Z619⟩,⟨Z1431,Z4158,Z1431,Z1431⟩,Z2011,Z2703⟩,⟨⟨Z860,Z3670,Z860,Z860⟩,Z1534,(R u43 (R u12 Z2230 12) 43),Z2811⟩,⟨⟨Z1043,Z3863,Z1043,Z1043⟩,(R u65 Z1685 65),Z2385,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z1204,Z4082,Z1204,Z1204⟩,Z1852,(R u121 Z2528 121),Z3245⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3256,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1215 u72 72),Z4087,(R Z1215 u72 72),(R Z1215 u72 72)⟩,Z1866,Z2541⟩,⟨⟨Z633,Z3434,Z633,Z633⟩,⟨Z1450,Z4163,Z1450,Z1450⟩,Z2025,Z2722⟩,⟨⟨Z875,Z3707,Z875,Z875⟩,(R (R Z1555 u15 15) u27 27),Z2235,Z2817⟩,⟨⟨(R Z1054 u69 69),Z3874,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1699,(R u43 Z2394 43),(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3300,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z1281,Z4105,Z1281,Z1281⟩,(R Z1902 u69 69),(R (R Z2591 u116 116) u122 122)⟩,⟨⟨(R u70 Z676 70),Z3517,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1479 u125 125),(R Z2062 u72 72),(R Z2752 u125 125)⟩,⟨⟨Z931,Z3746,Z931,Z931⟩,Z1590,Z2276,Z2841⟩,⟨⟨(R u70 Z1093 70),Z4035,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1736,Z2435,Z3085⟩⟩,⟨⟨⟨(R u12 Z437 12),Z3317,(R u12 Z437 12),(R u12 Z437 12)⟩,⟨Z1312,Z4122,Z1312,Z1312⟩,(R u70 Z1944 70),(R Z2645 u116 116)⟩,⟨⟨Z769,Z3593,Z769,Z769⟩,Z1497,Z2124,Z2776⟩,⟨⟨Z983,Z3793,Z983,Z983⟩,Z1625,(R (R Z2325 u110 110) u125 125),(R u52 Z2871 52)⟩,⟨⟨(R u7 Z1127 7),Z4052,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1778,Z2470,(R u57 Z3123 57)⟩⟩,⟨⟨⟨Z580,Z3357,Z580,Z580⟩,⟨(R u12 Z1395 12),Z4147,(R u12 Z1395 12),(R u12 Z1395 12)⟩,(R u71 Z1988 71),(R u52 Z2662 52)⟩,⟨⟨(R u65 Z824 65),Z3635,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1520,(R (R Z2169 u110 110) u122 122),Z2797⟩,⟨⟨Z1015,Z3835,Z1015,Z1015⟩,(R u1 Z1653 1),Z2343,(R Z2910 u116 116)⟩,⟨⟨Z1174,(R (R Z4070 u27 27) u91 91),Z1174,Z1174⟩,Z1832,(R u57 Z2499 57),Z3211⟩⟩⟩,⟨⟨⟨⟨Z141,(R Z3260 u125 125),Z141,Z141⟩,⟨(R u57 Z1234 57),Z4091,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R Z1876 u5 5),Z2548⟩,⟨⟨(R u6 Z642 6),Z3443,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1454,Z4167,Z1454,Z1454⟩,Z2039,Z2726⟩,⟨⟨Z882,Z3715,Z882,Z882⟩,Z1564,(R u12 Z2239 12),Z2823⟩,⟨⟨(R u6 Z1060 6),Z3878,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1710,Z2410,(R u57 Z3000 57)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3304,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1293 u58 58),Z4109,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u6 Z1912 6),(R u52 Z2597 52)⟩,⟨⟨(R u71 Z721 71),Z3540,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1483,(R u57 Z2072 57),Z2756⟩,⟨⟨(R (R Z949 u67 67) u91 91),Z3757,(R (R Z949 u67 67) u91 91),(R (R Z949 u67 67) u91 91)⟩,(R Z1609 u64 64),Z2287,Z2846⟩,⟨⟨(R u70 Z1100 70),Z4040,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1744 u66 66),Z2444,(R (R Z3100 u116 116) u122 122)⟩⟩,⟨⟨⟨Z457,Z3321,Z457,Z457⟩,⟨(R Z1320 u122 122),Z4135,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z1958,(R u52 Z2650 52)⟩,⟨⟨(R (R Z787 u72 72) u76 76),Z3602,(R (R Z787 u72 72) u76 76),(R (R Z787 u72 72) u76 76)⟩,Z1505,(R Z2140 u58 58),Z2783⟩,⟨⟨Z991,Z3805,Z991,Z991⟩,Z1630,Z2330,Z2888⟩,⟨⟨(R u71 Z1142 71),Z4057,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R (R Z1797 u67 67) u107 107),Z2481,(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨⟨Z607,Z3375,Z607,Z607⟩,⟨Z1419,Z4151,Z1419,Z1419⟩,(R u71 Z1997 71),(R u52 Z2666 52)⟩,⟨⟨(R u65 Z832 65),Z3644,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1526,Z2223,Z2803⟩,⟨⟨(R Z1027 u5 5),Z3841,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u65 Z1670 65),Z2351,(R u57 Z2921 57)⟩,⟨⟨Z1190,(R (R Z4074 u27 27) u91 91),Z1190,Z1190⟩,Z1840,(R u57 Z2506 57),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),Z3292,(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76)⟩,⟨(R u121 Z1252 121),Z4096,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1884,Z2560⟩,⟨⟨(R u6 Z650 6),Z3470,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1462,Z2045,Z2733⟩,⟨⟨(R Z892 u66 66),Z3721,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1576,Z2260,Z2833⟩,⟨⟨(R u6 Z1069 6),Z3882,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1721,Z2418,(R u57 (R u43 Z3013 43) 57)⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3308,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1297,Z4114,Z1297,Z1297⟩,(R u6 Z1920 6),Z2632⟩,⟨⟨(R Z735 u75 75),Z3557,(R Z735 u75 75),(R Z735 u75 75)⟩,Z1487,(R u121 Z2096 121),Z2760⟩,⟨⟨(R u52 Z958 52),Z3762,(R u52 Z958 52),(R u52 Z958 52)⟩,(R Z1613 u64 64),Z2299,Z2855⟩,⟨⟨Z1110,Z4044,Z1110,Z1110⟩,(R u43 Z1748 43),(R Z2458 u64 64),(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R (R Z471 u66 66) u76 76),Z3331,(R (R Z471 u66 66) u76 76),(R (R Z471 u66 66) u76 76)⟩,⟨(R u12 Z1387 12),Z4139,(R u12 Z1387 12),(R u12 Z1387 12)⟩,(R u7 Z1968 7),(R u52 Z2654 52)⟩,⟨⟨(R u1 Z798 1),Z3614,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1511,Z2147,Z2787⟩,⟨⟨(R Z1000 u116 116),Z3817,(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1636,Z2334,Z2895⟩,⟨⟨(R u71 Z1150 71),Z4061,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1801,(R Z2485 u110 110),(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨Z613,Z3382,Z613,Z613⟩,⟨(R (R Z1426 u76 76) u91 91),Z4155,(R (R Z1426 u76 76) u91 91),(R (R Z1426 u76 76) u91 91)⟩,(R u71 Z2003 71),(R u52 Z2673 52)⟩,⟨⟨Z847,Z3661,Z847,Z847⟩,Z1531,(R u43 (R u12 Z2227 12) 43),Z2807⟩,⟨⟨Z1037,Z3860,Z1037,Z1037⟩,(R u65 Z1679 65),Z2382,(R u57 Z2926 57)⟩,⟨⟨Z1198,Z4078,Z1198,Z1198⟩,(R Z1849 u116 116),(R u121 Z2522 121),Z3237⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3296,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z1269,Z4100,Z1269,Z1269⟩,Z1892,Z2577⟩,⟨⟨(R u70 Z664 70),Z3495,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1475,Z2054,(R Z2747 u125 125)⟩,⟨⟨Z898,Z3737,Z898,Z898⟩,(R Z1585 u91 91),(R (R Z2271 u76 76) u107 107),Z2837⟩,⟨⟨(R u6 Z1077 6),Z3886,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1727,(R Z2430 u107 107),(R (R Z3050 u91 91) u107 107)⟩⟩,⟨⟨⟨(R Z417 u75 75),Z3313,(R Z417 u75 75),(R Z417 u75 75)⟩,⟨Z1303,Z4118,Z1303,Z1303⟩,(R u6 Z1925 6),(R Z2641 u116 116)⟩,⟨⟨Z755,Z3569,Z755,Z755⟩,Z1492,(R u121 Z2109 121),Z2767⟩,⟨⟨Z978,Z3776,Z978,Z978⟩,Z1620,Z2315,Z2859⟩,⟨⟨(R u7 Z1120 7),(R (R Z4048 u27 27) u91 91),(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u43 Z1763 43),Z2466,(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R u12 (R u11 Z533 11) 12),Z3341,(R u12 (R u11 Z533 11) 12),(R u12 (R u11 Z533 11) 12)⟩,⟨(R u12 Z1391 12),Z4143,(R u12 Z1391 12),(R u12 Z1391 12)⟩,(R u7 Z1976 7),(R u52 Z2658 52)⟩,⟨⟨(R u1 Z809 1),Z3620,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1516,(R Z2165 u110 110),Z2792⟩,⟨⟨Z1004,Z3830,Z1004,Z1004⟩,Z1640,Z2339,(R Z2906 u116 116)⟩,⟨⟨(R u71 Z1156 71),(R (R Z4065 u27 27) u91 91),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1826,(R u57 Z2490 57),(R (R (R Z3207 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨Z622,Z3388,Z622,Z622⟩,⟨Z1433,Z4159,Z1433,Z1433⟩,Z2016,Z2704⟩,⟨⟨Z863,Z3684,Z863,Z863⟩,Z1536,(R u43 Z2231 43),Z2812⟩,⟨⟨Z1045,Z3864,Z1045,Z1045⟩,Z1687,(R u43 Z2387 43),(R u121 Z2936 121)⟩,⟨⟨Z1207,Z4083,Z1207,Z1207⟩,Z1857,(R u121 Z2529 121),Z3246⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3257,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1216,Z4088,Z1216,Z1216⟩,Z1869,(R u52 Z2542 52)⟩,⟨⟨(R u6 Z635 6),Z3437,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1451,Z4164,Z1451,Z1451⟩,Z2028,Z2723⟩,⟨⟨Z876,Z3708,Z876,Z876⟩,(R (R Z1560 u15 15) u27 27),(R u12 Z2236 12),Z2819⟩,⟨⟨(R Z1055 u69 69),Z3875,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1701,Z2396,(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3301,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1286,Z4106,Z1286,Z1286⟩,(R Z1904 u69 69),(R Z2592 u122 122)⟩,⟨⟨(R Z682 u110 110),Z3519,(R Z682 u110 110),(R Z682 u110 110)⟩,(R Z1480 u125 125),Z2064,Z2753⟩,⟨⟨Z937,Z3749,Z937,Z937⟩,Z1593,Z2278,Z2843⟩,⟨⟨(R u70 Z1095 70),Z4036,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1741 u66 66),Z2436,Z3088⟩⟩,⟨⟨⟨Z440,Z3318,Z440,Z440⟩,⟨(R Z1317 u122 122),Z4132,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u70 Z1947 70),Z2646⟩,⟨⟨Z775,Z3595,Z775,Z775⟩,Z1499,Z2130,Z2780⟩,⟨⟨Z985,Z3799,Z985,Z985⟩,Z1626,(R (R Z2326 u110 110) u125 125),(R u52 Z2878 52)⟩,⟨⟨(R u7 Z1130 7),Z4054,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1784,Z2471,(R u57 Z3124 57)⟩⟩,⟨⟨⟨Z590,Z3359,Z590,Z590⟩,⟨Z1412,Z4148,Z1412,Z1412⟩,(R u71 Z1991 71),(R u52 Z2663 52)⟩,⟨⟨(R u65 Z826 65),Z3639,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1522,(R u43 Z2171 43),Z2800⟩,⟨⟨Z1019,Z3837,Z1019,Z1019⟩,(R u1 Z1656 1),Z2345,(R Z2911 u116 116)⟩,⟨⟨Z1178,(R (R Z4071 u27 27) u91 91),Z1178,Z1178⟩,Z1834,(R u57 Z2502 57),Z3227⟩⟩⟩,⟨⟨⟨⟨(R u12 Z161 12),(R Z3261 u125 125),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R (R Z1237 u9 9) u27 27),Z4093,(R (R Z1237 u9 9) u27 27),(R (R Z1237 u9 9) u27 27)⟩,Z1880,Z2551⟩,⟨⟨(R u6 Z644 6),Z3445,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1456,Z2040,Z2729⟩,⟨⟨Z884,Z3716,Z884,Z884⟩,Z1569,Z2240,Z2824⟩,⟨⟨(R u6 Z1063 6),Z3879,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1715 u2 2),Z2411,(R u57 (R u43 Z3002 43) 57)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3305,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1294 u58 58),Z4110,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u6 Z1914 6),(R u52 Z2600 52)⟩,⟨⟨(R u71 Z726 71),Z3545,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1484,(R u57 (R u43 Z2076 43) 57),Z2757⟩,⟨⟨(R (R Z950 u67 67) u91 91),Z3758,(R (R Z950 u67 67) u91 91),(R (R Z950 u67 67) u91 91)⟩,(R Z1610 u64 64),Z2289,Z2847⟩,⟨⟨(R u70 Z1102 70),Z4041,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1745 u66 66),Z2448,(R Z3101 u122 122)⟩⟩,⟨⟨⟨Z466,Z3323,Z466,Z466⟩,⟨(R Z1321 u122 122),Z4136,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u7 Z1962 7),(R u52 Z2651 52)⟩,⟨⟨(R (R Z790 u72 72) u76 76),Z3606,(R (R Z790 u72 72) u76 76),(R (R Z790 u72 72) u76 76)⟩,Z1508,(R Z2141 u58 58),Z2784⟩,⟨⟨Z994,Z3806,Z994,Z994⟩,Z1632,Z2331,Z2889⟩,⟨⟨(R u71 Z1144 71),Z4058,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R (R Z1798 u67 67) u107 107),(R Z2482 u110 110),(R (R Z3181 u58 58) u64 64)⟩⟩,⟨⟨⟨Z609,Z3376,Z609,Z609⟩,⟨(R (R Z1422 u76 76) u91 91),Z4152,(R (R Z1422 u76 76) u91 91),(R (R Z1422 u76 76) u91 91)⟩,(R u71 Z1999 71),(R u52 Z2667 52)⟩,⟨⟨(R u65 Z837 65),Z3645,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1528,(R u43 Z2224 43),Z2804⟩,⟨⟨Z1032,Z3854,Z1032,Z1032⟩,(R u65 Z1673 65),Z2353,(R u57 Z2923 57)⟩,⟨⟨Z1193,(R (R Z4075 u27 27) u91 91),Z1193,Z1193⟩,Z1843,Z2511,(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3293,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u121 Z1260 121),Z4097,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1886,(R Z2566 u58 58)⟩,⟨⟨(R u6 Z651 6),Z3481,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1465,Z2048,Z2736⟩,⟨⟨(R Z894 u66 66),Z3722,(R Z894 u66 66),(R Z894 u66 66)⟩,(R Z1581 u91 91),Z2261,Z2834⟩,⟨⟨(R u6 Z1073 6),Z3883,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1722,Z2422,(R u121 Z3026 121)⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3309,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1298,Z4115,Z1298,Z1298⟩,(R u6 Z1921 6),Z2637⟩,⟨⟨Z739,Z3563,Z739,Z739⟩,Z1488,(R u121 Z2098 121),Z2761⟩,⟨⟨(R u52 Z960 52),Z3763,(R u52 Z960 52),(R u52 Z960 52)⟩,Z1614,Z2301,Z2856⟩,⟨⟨(R u7 Z1113 7),Z4045,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u43 Z1751 43),(R Z2459 u64 64),(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R (R Z473 u66 66) u76 76),Z3333,(R (R Z473 u66 66) u76 76),(R (R Z473 u66 66) u76 76)⟩,⟨Z1388,Z4140,Z1388,Z1388⟩,(R u7 Z1971 7),(R u52 Z2655 52)⟩,⟨⟨(R u1 Z802 1),Z3615,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1512,Z2152,Z2788⟩,⟨⟨(R Z1001 u116 116),Z3823,(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1637,Z2335,Z2899⟩,⟨⟨(R u71 Z1152 71),Z4062,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u52 Z1802 52),Z2486,Z3199⟩⟩,⟨⟨⟨Z616,Z3384,Z616,Z616⟩,⟨Z1428,Z4156,Z1428,Z1428⟩,(R u71 Z2004 71),Z2700⟩,⟨⟨Z854,Z3663,Z854,Z854⟩,Z1532,(R u43 Z2228 43),Z2808⟩,⟨⟨Z1039,Z3861,Z1039,Z1039⟩,(R u65 Z1681 65),(R u43 Z2383 43),(R u57 Z2927 57)⟩,⟨⟨Z1200,Z4079,Z1200,Z1200⟩,(R Z1850 u116 116),(R u121 Z2523 121),Z3243⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3297,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1272,Z4101,Z1272,Z1272⟩,Z1895,Z2586⟩,⟨⟨(R u70 Z667 70),Z3498,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1476 u125 125),(R Z2059 u72 72),(R Z2748 u125 125)⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z3739,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,(R Z1586 u91 91),(R (R Z2272 u76 76) u107 107),Z2838⟩,⟨⟨(R u70 Z1086 70),Z4032,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1730,(R Z2431 u107 107),Z3052⟩⟩,⟨⟨⟨Z421,Z3314,Z421,Z421⟩,⟨Z1306,Z4119,Z1306,Z1306⟩,(R u70 Z1935 70),(R Z2642 u116 116)⟩,⟨⟨(R u12 Z758 12),Z3570,(R u12 Z758 12),(R u12 Z758 12)⟩,Z1493,(R Z2112 u107 107),Z2768⟩,⟨⟨Z979,Z3778,Z979,Z979⟩,Z1621,Z2317,(R u52 Z2860 52)⟩,⟨⟨(R u7 Z1122 7),Z4049,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1769 u3 3),Z2467,(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u12 Z539 12),Z3351,(R u12 Z539 12),(R u12 Z539 12)⟩,⟨(R u12 Z1392 12),Z4144,(R u12 Z1392 12),(R u12 Z1392 12)⟩,(R u7 Z1977 7),(R u52 Z2659 52)⟩,⟨⟨(R u1 Z811 1),Z3623,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1517,(R (R Z2166 u110 110) u122 122),Z2793⟩,⟨⟨Z1006,Z3831,Z1006,Z1006⟩,(R u1 Z1644 1),Z2340,(R Z2907 u116 116)⟩,⟨⟨Z1158,(R (R Z4066 u27 27) u91 91),Z1158,Z1158⟩,Z1827,(R u57 Z2493 57),(R (R Z3208 u110 110) u125 125)⟩⟩,⟨⟨⟨Z625,Z3390,Z625,Z625⟩,⟨Z1434,Z4160,Z1434,Z1434⟩,Z2017,Z2706⟩,⟨⟨(R Z868 u2 2),Z3689,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1538,(R u43 (R u12 Z2232 12) 43),Z2813⟩,⟨⟨Z1048,Z3866,Z1048,Z1048⟩,Z1693,(R u43 Z2388 43),(R u121 Z2937 121)⟩,⟨⟨(R Z1210 u72 72),Z4084,(R Z1210 u72 72),(R Z1210 u72 72)⟩,Z1858,(R u121 Z2531 121),Z3247⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2439461 ok2439461)
