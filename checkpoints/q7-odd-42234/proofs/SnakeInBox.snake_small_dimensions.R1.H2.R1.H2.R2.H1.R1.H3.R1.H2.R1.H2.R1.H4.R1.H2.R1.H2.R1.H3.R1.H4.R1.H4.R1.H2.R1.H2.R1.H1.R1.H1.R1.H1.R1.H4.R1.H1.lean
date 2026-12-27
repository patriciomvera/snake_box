import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9372026984762365821102) (lf 155653) (lf 155653)) (node (lf 56628540137507) (lf 3178845) (lf 56628540137507) (lf 56628540137507)) (node (lf 139101174472877) (lf 15705047104) (lf 139101174472877) (lf 139101174472877)) (lf 6510256201)) (node (node (lf 1695889) (lf 208915598639164) (lf 1695889) (lf 1695889)) (node (lf 3020251173) (lf 57349) (lf 3020251173) (lf 3020251173)) (node (lf 141300197728441) (lf 17047568510) (lf 141300197728441) (lf 141300197728441)) (lf 9298154428528259072156)) (node (node (lf 18143619768341) (lf 3514795) (lf 18143619768341) (lf 18143619768341)) (node (lf 7084346957107568115856) (lf 15436144742) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 4899528773) (lf 57731139264549)) (node (node (lf 14966579355) (lf 3391797) (lf 14966579355) (lf 14966579355)) (node (lf 66524279119913) (lf 100066832859176) (lf 66524279119913) (lf 66524279119913)) (lf 16040845519) (lf 136904835899561))) (node (node (node (lf 1089541) (lf 13577312605488242360368) (lf 1089541) (lf 1089541)) (node (lf 8486285992611741450374) (lf 3539301) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 69823350956079) (lf 117661971955796) (lf 69823350956079) (lf 69823350956079)) (lf 52233044189211)) (node (node (lf 1204243) (lf 210015244501054) (lf 1204243) (lf 1204243)) (node (lf 15906250925) (lf 12885991488) (lf 15906250925) (lf 15906250925)) (lf 6644342851) (lf 105784551419033653416149022)) (node (node (lf 87421711769747) (lf 3326223) (lf 87421711769747) (lf 87421711769747)) (node (lf 33538930286629) (lf 12214255633) (lf 33538930286629) (lf 33538930286629)) (lf 129206509461699) (lf 1892455)) (node (node (lf 864779649745649808) (lf 3309885) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 136901614280873) (lf 102266661453876) (lf 136901614280873) (lf 136901614280873)) (lf 5839167571) (lf 68726792429645))) (node (node (node (lf 1630343) (lf 9445818464107210014896) (lf 1630343) (lf 1630343)) (node (lf 89464347826477860678565896) (lf 3457393) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 140200686117047) (lf 136353804124246) (lf 140200686117047) (lf 140200686117047)) (lf 53332555817045)) (node (node (lf 46730922074131) (lf 141304358969537) (lf 46730922074131) (lf 46730922074131)) (node (lf 11879702699) (lf 16107044869) (lf 11879702699) (lf 11879702699)) (lf 55531042054213) (lf 9371954918371161129118)) (node (node (lf 4093878293) (lf 3277083) (lf 4093878293) (lf 4093878293)) (node (lf 30239992635415) (lf 15301640209) (lf 30239992635415) (lf 30239992635415)) (lf 7315628109) (lf 1071984270166769830)) (node (node (lf 29139809902627) (lf 3227973) (lf 29139809902627) (lf 29139809902627)) (node (lf 11584834533905444192282) (lf 12214403126) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 6241820693) (lf 139104127590573))) (node (node (node (lf 1679505) (lf 140754200363192) (lf 1679505) (lf 1679505)) (node (lf 1342104577880981547) (lf 3187075) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 11806208975238779568176) (lf 138553498501216) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 123709890978005)) (node (node (lf 30238247673875) (lf 9482770506746634698944) (lf 30238247673875) (lf 30238247673875)) (node (lf 62125695672361) (lf 12080701492) (lf 62125695672361) (lf 62125695672361)) (lf 56629748359235) (lf 141302345474257)) (node (node (lf 2214846487) (lf 3408169) (lf 2214846487) (lf 2214846487)) (node (lf 104465886920854) (lf 12214255640) (lf 104465886920854) (lf 104465886920854)) (lf 7449747535) (lf 62129454227497)) (node (node (lf 99517413531813) (lf 3211601) (lf 99517413531813) (lf 99517413531813)) (node (lf 68723839311917) (lf 119859250413626) (lf 68723839311917) (lf 68723839311917)) (lf 122609976533143) (lf 132507192090855)))) (node (node (node (node (lf 548871) (lf 62129856946281) (lf 548871) (lf 548871)) (node (lf 88859811120685952352403462) (lf 3318163) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 9298023808194401697964) (lf 139650862661696) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 5704851481)) (node (node (lf 1433759) (lf 17249050861) (lf 1433759) (lf 1433759)) (node (lf 4094042157) (lf 1187845) (lf 4094042157) (lf 4094042157)) (node (lf 106115288670369) (lf 138555109113976) (lf 106115288670369) (lf 106115288670369)) (lf 53332690034767)) (node (node (lf 3825410071) (lf 3227913) (lf 3825410071) (lf 3825410071)) (node (lf 8855301943827363070096) (lf 16107233392) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 5436416069) (lf 13134550210374361710628)) (node (node (lf 1318945) (lf 3522869) (lf 1318945) (lf 1318945)) (node (lf 66524816023577) (lf 116559507521576) (lf 66524816023577) (lf 66524816023577)) (lf 62128917192783) (lf 1117020816129425576))) (node (node (node (lf 565253) (lf 132507192107217) (lf 565253) (lf 565253)) (node (lf 26940786663461) (lf 3457383) (lf 26940786663461) (lf 26940786663461)) (node (lf 69823216705591) (lf 126458065109076) (lf 69823216705591) (lf 69823216705591)) (lf 12765570287955625000986)) (node (node (lf 5570207763) (lf 17249067231) (lf 5570207763) (lf 5570207763)) (node (lf 8707709976289488486564) (lf 14228168788) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 6644392003) (lf 123710025162959)) (node (node (lf 120407194820755) (lf 3195157) (lf 120407194820755) (lf 120407194820755)) (node (lf 11363464594523139899412) (lf 12885426193) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 1053962173398221003) (lf 56631493189671)) (node (node (lf 6644080675) (lf 3309887) (lf 6644080675) (lf 6644080675)) (node (lf 1116994424628740264) (lf 117659824472116) (lf 1116994424628740264) (lf 1116994424628740264)) (lf 6107619411) (lf 132507057873125))) (node (node (node (lf 237585) (lf 9445818463007429755056) (lf 237585) (lf 237585)) (node (lf 101716705222823) (lf 3391859) (lf 101716705222823) (lf 101716705222823)) (node (lf 105015911309471) (lf 125358956118106) (lf 105015911309471) (lf 105015911309471)) (lf 68725718605909)) (node (node (lf 29139004497941) (lf 141304224751857) (lf 29139004497941) (lf 29139004497941)) (node (lf 11745452199) (lf 16912449541) (lf 11745452199) (lf 11745452199)) (lf 97926681115943859833552900) (lf 6510338141)) (node (node (lf 10805813403) (lf 3211553) (lf 10805813403) (lf 10805813403)) (node (lf 11437260579666835947542) (lf 1916945) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 14832738507) (lf 62129454243941)) (node (node (lf 55528357437477) (lf 3375433) (lf 55528357437477) (lf 55528357437477)) (node (lf 1548349) (lf 123157516910646) (lf 1548349) (lf 1548349)) (lf 14765695124) (lf 9298226494919463764140))) (node (node (node (lf 918828892453732484) (lf 2072763) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 129204361732267) (lf 3416479) (lf 129204361732267) (lf 129204361732267)) (node (lf 11806208974138999439392) (lf 131956697071716) (lf 11806208974138999439392) (lf 11806208974138999439392)) (lf 121510733455565)) (node (node (lf 47832447000599) (lf 3195139) (lf 47832447000599) (lf 47832447000599)) (node (lf 91882494582086001678942224) (lf 12885426183) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 56630687883331) (lf 1153045214564941984)) (node (node (lf 4228112411) (lf 3522857) (lf 4228112411) (lf 4228112411)) (node (lf 31339772813337) (lf 14227767320) (lf 31339772813337) (lf 31339772813337)) (lf 7449731143) (lf 66528037642313)) (node (node (lf 6641602578041397330052) (lf 3424597) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 95507501207548606221221916) (lf 15704997946) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 122060220711062) (lf 140203907735783)))) (node (node (node (node (lf 9518817198302440767492) (lf 62129856913457) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 100617059377319) (lf 3162467) (lf 100617059377319) (lf 100617059377319)) (node (lf 9298023808193998979228) (lf 15033172040) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 8120967193)) (node (node (lf 139273) (lf 16980353213) (lf 139273) (lf 139273)) (node (lf 7315365933) (lf 11274616837) (lf 7315365933) (lf 7315365933)) (lf 9445602264933595545776) (lf 69825498701903)) (node (node (lf 84626873552489231146975240) (lf 3260685) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 3557187603) (lf 17046683655) (lf 3557187603) (lf 3557187603)) (lf 50033081278531) (lf 130307766132901)) (node (node (lf 35736342732825) (lf 3473719) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115288719541) (lf 125355600674856) (lf 106115288719541) (lf 106115288719541)) (lf 101553310987325458780586000) (lf 15906726059))) (node (node (node (lf 1613957) (lf 132507191877809) (lf 1613957) (lf 1613957)) (node (lf 26940786647049) (lf 3342701) (lf 26940786647049) (lf 26940786647049)) (node (lf 69823216672799) (lf 138552693194836) (lf 69823216672799) (lf 69823216672799)) (lf 14967087323)) (node (node (lf 5570256915) (lf 17114718431) (lf 5570256915) (lf 5570256915)) (node (lf 4228259887) (lf 14630821978) (lf 4228259887) (lf 4228259887)) (lf 13624729795) (lf 140202833862815)) (node (node (lf 1286173) (lf 3162391) (lf 1286173) (lf 1286173)) (node (lf 101716973625493) (lf 14227767313) (lf 101716973625493) (lf 101716973625493)) (lf 5167996997) (lf 13208337187768711561254)) (node (node (lf 3422904355) (lf 3440961) (lf 3422904355) (lf 3422904355)) (node (lf 34638710399027) (lf 126455917625396) (lf 34638710399027) (lf 34638710399027)) (lf 6107586579) (lf 130307900350669))) (node (node (node (lf 368645) (lf 203416228479026) (lf 368645) (lf 368645)) (node (lf 8560118009301034123428) (lf 3252619) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 9371810785588751548590) (lf 136354072559706) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 53332555767885)) (node (node (lf 83418980732527781374738436) (lf 141304224555201) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16040452263) (lf 139271) (lf 16040452263) (lf 16040452263)) (lf 125908377247941) (lf 6510321745)) (node (node (lf 10805813397) (lf 3195173) (lf 10805813397) (lf 10805813397)) (node (lf 105015777091751) (lf 16643981329) (lf 105015777091751) (lf 105015777091751)) (lf 15906513101) (lf 66528037642343)) (node (node (lf 88255274378863047984037892) (lf 3162443) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 33539064504365) (lf 131953610063926) (lf 33539064504365) (lf 33539064504365)) (lf 1761367) (lf 62129856897103))) (node (node (node (lf 253959) (lf 1925339) (lf 253959) (lf 253959)) (node (lf 129204361715875) (lf 3539325) (lf 129204361715875) (lf 129204361715875)) (node (lf 141300197744829) (lf 15705358438) (lf 141300197744829) (lf 141300197744829)) (lf 139103322218709)) (node (node (lf 84023517546408279781031942) (lf 3260675) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 132503030849709) (lf 14228185172) (lf 132503030849709) (lf 132503030849709)) (lf 118211393151171) (lf 6913040483)) (node (node (lf 6375858207) (lf 3260715) (lf 6375858207) (lf 6375858207)) (node (lf 66524816023607) (lf 15301640216) (lf 66524816023607) (lf 66524816023607)) (lf 14027448519) (lf 132506789404901)) (node (node (lf 8412526040113757855876) (lf 3473751) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 106115557187741) (lf 139650460008506) (lf 106115557187741) (lf 106115557187741)) (lf 8120885333) (lf 140203907735727)))) (node (node (node (node (lf 1335443) (lf 13577312605488510992464) (lf 1335443) (lf 1335443)) (node (lf 127005338427555) (lf 3375461) (lf 127005338427555) (lf 127005338427555)) (node (lf 69823350956091) (lf 16107044936) (lf 69823350956091) (lf 69823350956091)) (lf 12691900407449786056728)) (node (node (lf 1187977) (lf 2089087) (lf 1187977) (lf 1187977)) (node (lf 12684992683) (lf 12214255621) (lf 12684992683) (lf 12684992683)) (lf 9445602263833815416992) (lf 69825364451407)) (node (node (lf 50031738740763) (lf 3211535) (lf 50031738740763) (lf 50031738740763)) (node (lf 3959840803) (lf 11274616849) (lf 3959840803) (lf 3959840803)) (lf 129206509478091) (lf 129757943210148)) (node (node (lf 87045020344130017658339344) (lf 3391803) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 136902151184567) (lf 136350717116456) (lf 136902151184567) (lf 136902151184567)) (lf 132506252353741) (lf 62129722662989))) (node (node (node (lf 581639) (lf 132507057660081) (lf 581639) (lf 581639)) (node (lf 89464347826477860678582308) (lf 3342703) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 106115691405487) (lf 125358687682646) (lf 106115691405487) (lf 106115691405487)) (lf 14967070875)) (node (node (lf 10403111059) (lf 141304359002361) (lf 10403111059) (lf 10403111059)) (node (lf 7449468971) (lf 15435874309) (lf 7449468971) (lf 7449468971)) (lf 55530236715075) (lf 140202699579599)) (node (node (lf 6241361947) (lf 3490073) (lf 6241361947) (lf 6241361947)) (node (lf 101167217803412) (lf 14630469649) (lf 101167217803412) (lf 101167217803412)) (lf 6241787981) (lf 128108608413863)) (node (node (lf 11476967587) (lf 3424579) (lf 11476967587) (lf 11476967587)) (node (lf 11584834534455804051498) (lf 138550545711156) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 51132995625029) (lf 132507057823917))) (node (node (node (lf 630829) (lf 17181909224) (lf 630829) (lf 630829)) (node (lf 8560118009301034107016) (lf 3449251) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 9371806279240076607646) (lf 126458870415456) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 68725987057693)) (node (node (lf 117110136348821) (lf 141303419248833) (lf 117110136348821) (lf 117110136348821)) (node (lf 35737416622121) (lf 1105944) (lf 35737416622121) (lf 35737416622121)) (lf 8412670172895966150788) (lf 141302345490653)) (node (node (lf 14832345237) (lf 3211559) (lf 14832345237) (lf 14832345237)) (node (lf 104465954168998) (lf 17046683665) (lf 104465954168998) (lf 104465954168998)) (lf 1695823) (lf 66527500754985)) (node (node (lf 125905424130211) (lf 3490125) (lf 125905424130211) (lf 125905424130211)) (node (lf 68723570860061) (lf 105565599039546) (lf 68723570860061) (lf 68723570860061)) (lf 5839052823) (lf 69826438291535))) (node (node (node (lf 647215) (lf 2072701) (lf 647215) (lf 647215)) (node (lf 1053944578930204834) (lf 3441023) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 106115691323553) (lf 139653412798566) (lf 106115691323553) (lf 106115691323553)) (lf 139103053717709)) (node (node (lf 118209782210711) (lf 3350935) (lf 118209782210711) (lf 118209782210711)) (node (lf 106114751766697) (lf 15033171975) (lf 106114751766697) (lf 106114751766697)) (lf 963883583311200390) (lf 6913024035)) (node (node (lf 12819112095) (lf 3211569) (lf 12819112095) (lf 12819112095)) (node (lf 35737953542185) (lf 16643981336) (lf 35737953542185) (lf 35737953542185)) (lf 14966972619) (lf 132506789404841)) (node (node (lf 30239724216359) (lf 3293529) (lf 30239724216359) (lf 30239724216359)) (node (lf 139100906021021) (lf 119859653066816) (lf 139100906021021) (lf 139100906021021)) (lf 6510272537) (lf 140203773452463))))) (node (node (node (node (node (lf 286725) (lf 9372026984762097385646) (lf 286725) (lf 286725)) (node (lf 56628540203047) (lf 3277149) (lf 56628540203047) (lf 56628540203047)) (node (lf 139101174472861) (lf 131954281152576) (lf 139101174472861) (lf 139101174472861)) (lf 8120967253)) (node (node (lf 1302663) (lf 1711436585126035516) (lf 1302663) (lf 1302663)) (node (lf 4094009387) (lf 1105925) (lf 4094009387) (lf 4094009387)) (node (lf 106115557105825) (lf 136355548954736) (lf 106115557105825) (lf 106115557105825)) (lf 9298167940976408625308)) (node (node (lf 1677910037) (lf 3547567) (lf 1677910037) (lf 1677910037)) (node (lf 8855234388183685070992) (lf 1916935) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 40136939708425) (lf 59930162520101)) (node (node (lf 12819095703) (lf 3424565) (lf 12819095703) (lf 12819095703)) (node (lf 66524279119897) (lf 102265856147496) (lf 66524279119897) (lf 66524279119897)) (lf 8781650092566125297862) (lf 136905372803241))) (node (node (node (lf 73733) (lf 13577312604388730732592) (lf 73733) (lf 73733)) (node (lf 8486322024707362447494) (lf 3359079) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 69823350956063) (lf 119860995244116) (lf 69823350956063) (lf 69823350956063)) (lf 51133398278171)) (node (node (lf 1543675923) (lf 1720444884026638398) (lf 1543675923) (lf 1543675923)) (node (lf 12684992677) (lf 589829) (lf 12684992677) (lf 12684992677)) (lf 5033746499) (lf 123710025195735)) (node (node (lf 120407194837147) (lf 3391763) (lf 120407194837147) (lf 120407194837147)) (node (lf 11363464596172608782372) (lf 12215001142) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 129207314768067) (lf 61029942616163)) (node (node (lf 1008894837821505680) (lf 3162431) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 136902151184553) (lf 105565196386356) (lf 136902151184553) (lf 136902151184553)) (lf 6107603027) (lf 68726792429613))) (node (node (node (lf 40134926082057) (lf 8892402629997261095088) (lf 40134926082057) (lf 40134926082057)) (node (lf 97318121824421) (lf 3482023) (lf 97318121824421) (lf 97318121824421)) (node (lf 140200686117039) (lf 138552827412566) (lf 140200686117039) (lf 140200686117039)) (lf 53332555817037)) (node (node (lf 29139004465171) (lf 141304358904033) (lf 29139004465171) (lf 29139004465171)) (node (lf 11879702695) (lf 16107217008) (lf 11879702695) (lf 11879702695)) (lf 55531042086981) (lf 9371954918370892693662)) (node (node (lf 6241361941) (lf 3522845) (lf 6241361941) (lf 6241361941)) (node (lf 34638307581975) (lf 15302008932) (lf 34638307581975) (lf 34638307581975)) (lf 100344827939109294114947140) (lf 127558852591782)) (node (node (lf 55528088969251) (lf 3211591) (lf 55528088969251) (lf 55528088969251)) (node (lf 12819325083) (lf 116560447045686) (lf 12819325083) (lf 12819325083)) (lf 12544200348022960848916) (lf 9298240007368016167116))) (node (node (node (lf 1417373) (lf 2089213) (lf 1417373) (lf 1417373)) (node (lf 1342104577880973346) (lf 3219847) (lf 1342104577880973346) (lf 1342104577880973346)) (node (lf 11806208975238779568160) (lf 139653010145376) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 123709890977997)) (node (node (lf 47830433718291) (lf 9482761497348356702400) (lf 47830433718291) (lf 47830433718291)) (node (lf 62126769446957) (lf 12214255623) (lf 62126769446957) (lf 62126769446957)) (lf 56630151028807) (lf 123709890896033)) (node (node (lf 4228128799) (lf 3424553) (lf 4228128799) (lf 4228128799)) (node (lf 1515577) (lf 12482723864) (lf 1515577) (lf 1515577)) (lf 5302214727) (lf 66527500738633)) (node (node (lf 125905692598437) (lf 3342673) (lf 125905692598437) (lf 125905692598437)) (node (lf 68723839311901) (lf 123157785346106) (lf 68723839311901) (lf 68723839311901)) (lf 14899929286) (lf 140203907735787)))) (node (node (node (node (lf 286739) (lf 62129856946257) (lf 286739) (lf 286739)) (node (lf 96218610196643) (lf 3342687) (lf 96218610196643) (lf 96218610196643)) (node (lf 9298023808194401697948) (lf 14227767368) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 8120868889)) (node (node (lf 1695903) (lf 17249050845) (lf 1695903) (lf 1695903)) (node (lf 7315267629) (lf 1187973) (lf 7315267629) (lf 7315267629)) (node (lf 141300197695649) (lf 139654620758136) (lf 141300197695649) (lf 141300197695649)) (lf 69825498701915)) (node (node (lf 2214797333) (lf 3178765) (lf 2214797333) (lf 2214797333)) (node (lf 3691421747) (lf 16643981319) (lf 3691421747) (lf 3691421747)) (lf 44535120437257) (lf 13134568224772871192612)) (node (node (lf 35736342749209) (lf 3359031) (lf 35736342749209) (lf 35736342749209)) (node (lf 66524279021593) (lf 117659019165736) (lf 66524279021593) (lf 66524279021593)) (lf 62127843418185) (lf 1117024664621465768))) (node (node (node (lf 1122437) (lf 132507192074449) (lf 1122437) (lf 1122437)) (node (lf 31338833174565) (lf 3506535) (lf 31338833174565) (lf 31338833174565)) (node (lf 69823216705583) (lf 15705210964) (lf 69823216705583) (lf 69823216705583)) (lf 12765570287955624935450)) (node (node (lf 1812127763) (lf 17249067199) (lf 1812127763) (lf 1812127763)) (node (lf 1433647) (lf 14362001413) (lf 1433647) (lf 1433647)) (lf 97322144410151951708749891) (lf 140202833862871)) (node (node (lf 837756402579759250) (lf 3227925) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11363464596172608667668) (lf 12886089792) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 1053962173263995074) (lf 61029808136231)) (node (node (lf 2886000675) (lf 3350935) (lf 2886000675) (lf 2886000675)) (node (lf 1116998273120780456) (lf 119858847760436) (lf 1116998273120780456) (lf 1116998273120780456)) (lf 5839151171) (lf 132507057873101))) (node (node (node (lf 368657) (lf 811091) (lf 368657) (lf 368657)) (node (lf 128105521160359) (lf 3424627) (lf 128105521160359) (lf 128105521160359)) (node (lf 140200551833775) (lf 126458467762266) (lf 140200551833775) (lf 140200551833775)) (lf 51133398294557)) (node (node (lf 46731190542357) (lf 141304224751841) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819226795) (lf 16912523388) (lf 12819226795) (lf 12819226795)) (lf 117111747289283) (lf 53332690051153)) (node (node (lf 10537361557) (lf 3277089) (lf 10537361557) (lf 10537361557)) (node (lf 11437233557518980268054) (lf 1917073) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 15906480331) (lf 66527500755045)) (node (node (lf 55528894308389) (lf 3424585) (lf 55528894308389) (lf 55528894308389)) (node (lf 35738222026805) (lf 125356540198966) (lf 35738222026805) (lf 35738222026805)) (lf 14295793812) (lf 9298240007367613317292))) (node (node (node (lf 253969) (lf 2089195) (lf 253969) (lf 253969)) (node (lf 102815948431523) (lf 3441021) (lf 102815948431523) (lf 102815948431523)) (node (lf 106115691421881) (lf 136354743648356) (lf 106115691421881) (lf 106115691421881)) (lf 139103053766869)) (node (node (lf 47832446984211) (lf 3219847) (lf 47832446984211) (lf 47832446984211)) (node (lf 91882494649641645491191824) (lf 589831) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 56630687948871) (lf 9445746397716005126304)) (node (node (lf 6375596059) (lf 3162411) (lf 6375596059) (lf 6375596059)) (node (lf 66524279136309) (lf 14362001432) (lf 66524279136309) (lf 66524279136309)) (lf 7449862223) (lf 66528037642281)) (node (node (lf 8412490009117514285188) (lf 3359063) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 95509714830349899919622172) (lf 131953878499386) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 122060220711062) (lf 132507192058063)))) (node (node (node (node (lf 1204359) (lf 62129856716849) (lf 1204359) (lf 1204359)) (node (lf 127005338443943) (lf 3195235) (lf 127005338443943) (lf 127005338443943)) (node (lf 1564735) (lf 15301640264) (lf 1564735) (lf 1564735)) (lf 8120770585)) (node (node (lf 270353) (lf 141304224653533) (lf 270353) (lf 270353)) (node (lf 90673421238059478307651620) (lf 11275378728) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 9445602264933595545760) (lf 69825498701855)) (node (node (lf 1269787) (lf 3293453) (lf 1269787) (lf 1269787)) (node (lf 3959873587) (lf 17046757502) (lf 3959873587) (lf 3959873587)) (lf 1486230763086635074) (lf 128108474179749)) (node (node (lf 53328528777241) (lf 3522871) (lf 53328528777241) (lf 53328528777241)) (node (lf 101717107974313) (lf 126455112319016) (lf 101717107974313) (lf 101717107974313)) (lf 101553901283135817486237712) (lf 1071986469458493610))) (node (node (node (lf 73735) (lf 141303419347177) (lf 73735) (lf 73735)) (node (lf 57727649128485) (lf 3211631) (lf 57727649128485) (lf 57727649128485)) (node (lf 96111964126363120197550110) (lf 139652204838996) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 14832853195)) (node (node (lf 82814444134824463330082835) (lf 17114718399) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7449485359) (lf 15033171973) (lf 7449485359) (lf 7449485359)) (lf 111063963566275) (lf 122610245099727)) (node (node (lf 2214830107) (lf 3211543) (lf 2214830107) (lf 2214830107)) (node (lf 103915996881045) (lf 14228267092) (lf 103915996881045) (lf 103915996881045)) (lf 6241755211) (lf 13208364209916567142438)) (node (node (lf 6644129827) (lf 3473729) (lf 6644129827) (lf 6644129827)) (node (lf 34638710399003) (lf 15704948788) (lf 34638710399003) (lf 34638710399003)) (lf 102157552558725185994768402) (lf 130307900350637))) (node (node (node (lf 630789) (lf 2039929) (lf 630789) (lf 630789)) (node (lf 8560081976655523119240) (lf 3375481) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 9371810785588751548574) (lf 138553095848026) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 68725987057749)) (node (node (lf 99516339626131) (lf 141303956250849) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040583343) (lf 1187847) (lf 16040583343) (lf 16040583343)) (lf 954875284410613892) (lf 6510321697)) (node (node (lf 12684894365) (lf 3227941) (lf 12684894365) (lf 12684894365)) (node (lf 105015777091735) (lf 16644186232) (lf 105015777091735) (lf 105015777091735)) (lf 14832738501) (lf 62129454243913)) (node (node (lf 88255274414894044026257412) (lf 3195211) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 33539064504349) (lf 136351656640566) (lf 33539064504349) (lf 33539064504349)) (lf 6376054867) (lf 62129856897071))) (node (node (node (lf 647175) (lf 1925307) (lf 647175) (lf 647175)) (node (lf 837765199746654370) (lf 3359103) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 106115691389105) (lf 131956831289446) (lf 106115691389105) (lf 106115691389105)) (lf 123709890928797)) (node (node (lf 100615985488019) (lf 3285391) (lf 100615985488019) (lf 100615985488019)) (node (lf 106114751783081) (lf 14362001415) (lf 106114751783081) (lf 106114751783081)) (lf 127007486173379) (lf 6778806339)) (node (node (lf 86441664369572614550798358) (lf 3309867) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 31339772715033) (lf 15435874328) (lf 31339772715033) (lf 31339772715033)) (lf 14966989007) (lf 136904835916005)) (node (node (lf 1368103) (lf 3490135) (lf 1368103) (lf 1368103)) (node (lf 103916399665325) (lf 12885491776) (lf 103916399665325) (lf 103916399665325)) (lf 5839167513) (lf 131407411994831)))) (node (node (node (node (lf 1597587) (lf 13577312605488510992432) (lf 1597587) (lf 1597587)) (node (lf 127005875298467) (lf 3391845) (lf 127005875298467) (lf 127005875298467)) (node (lf 35738356211759) (lf 16643981384) (lf 35738356211759) (lf 35738356211759)) (lf 12691900407449651839000)) (node (node (lf 1319057) (lf 69826438225983) (lf 1319057) (lf 1319057)) (node (lf 15906218155) (lf 12482723845) (lf 15906218155) (lf 15906218155)) (lf 1597507) (lf 69825364451359)) (node (node (lf 50031738707987) (lf 3244303) (lf 50031738707987) (lf 50031738707987)) (node (lf 3959840787) (lf 11275477032) (lf 3959840787) (lf 3959840787)) (lf 120410282221763) (lf 127558718357668)) (node (node (lf 87046200935750735069642768) (lf 3440955) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 136901614297257) (lf 138549740404776) (lf 136901614297257) (lf 136901614297257)) (lf 1008921229322190992) (lf 62129722662957))) (node (node (node (lf 1122439) (lf 141303419314385) (lf 1122439) (lf 1122439)) (node (lf 89464347790445215167578120) (lf 3375473) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 106115691405471) (lf 126458199326806) (lf 106115691405471) (lf 106115691405471)) (lf 14698504347)) (node (node (lf 84672462880915) (lf 141304359002337) (lf 84672462880915) (lf 84672462880915)) (node (lf 4228243495) (lf 15436128358) (lf 4228243495) (lf 4228243495)) (lf 55530505150531) (lf 140202699579551)) (node (node (lf 2214830101) (lf 3162395) (lf 2214830101) (lf 2214830101)) (node (lf 103366241058964) (lf 14630920282) (lf 103366241058964) (lf 103366241058964)) (lf 7315529805) (lf 131407143297191)) (node (node (lf 11476983971) (lf 3490115) (lf 11476983971) (lf 11476983971)) (node (lf 11584834534455804051482) (lf 139650057355316) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 51132995624981) (lf 139104396091597))) (node (node (node (lf 9887797121271134814212) (lf 140754200363192) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1400875) (lf 3473785) (lf 1400875) (lf 1400875)) (node (lf 1581121) (lf 15705309280) (lf 1581121) (lf 1581121)) (lf 68725718556749)) (node (node (lf 810733704834072708) (lf 9482770506747171700960) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 62125695688745) (lf 11274616839) (lf 62125695688745) (lf 62125695688745)) (lf 1026937276964839556) (lf 123710025212065)) (node (node (lf 14832607389) (lf 3227943) (lf 14832607389) (lf 14832607389)) (node (lf 104465954168982) (lf 17046839422) (lf 104465954168982) (lf 104465954168982)) (lf 5436465227) (lf 57731273269289)) (node (node (lf 99517413499043) (lf 3359055) (lf 99517413499043) (lf 99517413499043)) (node (lf 35738221977645) (lf 12482838586) (lf 35738221977645) (lf 35738221977645)) (lf 52232641470535) (lf 69826438291503))) (node (node (node (lf 9961593105864873607174) (lf 68726792364093) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1053944579064422562) (lf 3473791) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 141300197744817) (lf 16108044400) (lf 141300197744817) (lf 141300197744817)) (lf 139103053717661)) (node (node (lf 819742003734659206) (lf 3416479) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 132503030833321) (lf 15301640199) (lf 132503030833321) (lf 132503030833321)) (lf 1035941177349128326) (lf 13060754226330580041762)) (node (node (lf 14966595743) (lf 3244337) (lf 14966595743) (lf 14966595743)) (node (lf 35737953542169) (lf 16912449560) (lf 35737953542169) (lf 35737953542169)) (lf 16040714443) (lf 136904835915945)) (node (node (lf 56628003282983) (lf 3359067) (lf 56628003282983) (lf 56628003282983)) (node (lf 106115557138605) (lf 123158187999296) (lf 106115557138605) (lf 106115557138605)) (lf 8120885321) (lf 9372026984762366017742))))) (node (node (node (node (node (lf 155655) (lf 9372022478413690945710) (lf 155655) (lf 155655)) (node (lf 88858040197222780681601030) (lf 3342685) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 139100905971885) (lf 136352327729216) (lf 139100905971885) (lf 139100905971885)) (lf 6510256153)) (node (node (lf 1433735) (lf 1711436585126035516) (lf 1433735) (lf 1433735)) (node (lf 7315234859) (lf 1089543) (lf 7315234859) (lf 7315234859)) (node (lf 141300197728433) (lf 138554572243056) (lf 141300197728433) (lf 141300197728433)) (lf 1826911)) (node (node (lf 18143619768329) (lf 3383707) (lf 18143619768329) (lf 18143619768329)) (node (lf 8855301943827497320592) (lf 1917063) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 5436416071) (lf 13134568226422340206660)) (node (node (lf 14966579351) (lf 3473717) (lf 14966579351) (lf 14966579351)) (node (lf 35737953443865) (lf 105564391079976) (lf 35737953443865) (lf 35737953443865)) (lf 1712209) (lf 1117024664621465828))) (node (node (node (lf 172037) (lf 132507192107241) (lf 172037) (lf 172037)) (node (lf 8486322024707295297670) (lf 3408231) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 34638576148527) (lf 123159530176596) (lf 34638576148527) (lf 34638576148527)) (lf 52232909905947)) (node (node (lf 1812111379) (lf 1720444884026638398) (lf 1812111379) (lf 1812111379)) (node (lf 15906218149) (lf 1089608) (lf 15906218149) (lf 15906218149)) (lf 5570617411) (lf 123710025195727)) (node (node (lf 102814874558611) (lf 3490067) (lf 102814874558611) (lf 102814874558611)) (node (lf 11363464596172608782356) (lf 12482723857) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 981897982156300482) (lf 61029942616103)) (node (node (lf 2617548835) (lf 3211583) (lf 2617548835) (lf 2617548835)) (node (lf 864792845495992488) (lf 12080185396) (lf 864792845495992488) (lf 864792845495992488)) (lf 5704933443) (lf 13429734148748914294828))) (node (node (node (lf 79791760533807327459983364) (lf 9445818464107209818288) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 101716168335525) (lf 3539313) (lf 101716168335525) (lf 101716168335525)) (node (lf 140200686117023) (lf 139652339056726) (lf 140200686117023) (lf 140200686117023)) (lf 68725987057755)) (node (node (lf 46731190509587) (lf 141304358904001) (lf 46731190509587) (lf 46731190509587)) (node (lf 12819243183) (lf 16643981317) (lf 12819243183) (lf 12819243183)) (lf 97926090784102505085681668) (lf 9371950412022486253726)) (node (node (lf 6241624093) (lf 3522847) (lf 6241624093) (lf 6241624093)) (node (lf 93694038668630720082395158) (lf 15435874321) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 14027432139) (lf 130857387475110)) (node (node (lf 55528894275619) (lf 3227975) (lf 55528894275619) (lf 55528894275619)) (node (lf 12550758555) (lf 117659958689846) (lf 12550758555) (lf 12550758555)) (lf 121510330671253) (lf 9298240007368016167084))) (node (node (node (lf 1679517) (lf 2072811) (lf 1679517) (lf 1679517)) (node (lf 96218878664867) (lf 3375485) (lf 96218878664867) (lf 96218878664867)) (node (lf 11806208975238779502624) (lf 126459138850916) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 139103322218715)) (node (node (lf 30238650343447) (lf 3162371) (lf 30238650343447) (lf 30238650343447)) (node (lf 62126769446953) (lf 12482723847) (lf 62126769446953) (lf 62126769446953)) (lf 56630687899719) (lf 1153045214564942032)) (node (node (lf 6375612447) (lf 3457321) (lf 6375612447) (lf 6375612447)) (node (lf 35737953558581) (lf 12885426200) (lf 35737953558581) (lf 35737953558581)) (lf 7449731147) (lf 66527500738601)) (node (node (lf 125906229469349) (lf 3277139) (lf 125906229469349) (lf 125906229469349)) (node (lf 68723570810925) (lf 125356808634426) (lf 68723570810925) (lf 68723570810925)) (lf 14899929238) (lf 132507192090831)))) (node (node (node (node (lf 548883) (lf 62129856946225) (lf 548883) (lf 548883)) (node (lf 100616656707747) (lf 3490145) (lf 100616656707747) (lf 100616656707747)) (node (lf 9298023808194401632412) (lf 14362001480) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 8120967241)) (node (node (lf 1695919) (lf 17249050813) (lf 1695919) (lf 1695919)) (node (lf 4094009381) (lf 196613) (lf 4094009381) (lf 4094009381)) (node (lf 141300197630113) (lf 139654889193596) (lf 141300197630113) (lf 141300197630113)) (lf 53332690034719)) (node (node (lf 1677893641) (lf 3195149) (lf 1677893641) (lf 1677893641)) (node (lf 3959857203) (lf 16912449543) (lf 3959857203) (lf 3959857203)) (lf 99135754491495030974873608) (lf 13134568226422339960868)) (node (node (lf 53328528793625) (lf 3408183) (lf 53328528793625) (lf 53328528793625)) (node (lf 94300641436780481776779288) (lf 119858042454056) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (lf 62128917192781) (lf 1117024664621449384))) (node (node (node (lf 1220741) (lf 132507192074417) (lf 1220741) (lf 1220741)) (node (lf 31339370061863) (lf 3539303) (lf 31339370061863) (lf 31339370061863)) (node (lf 69823216705567) (lf 131955623329876) (lf 69823216705567) (lf 69823216705567)) (lf 12765561280206010400794)) (node (node (lf 5570224147) (lf 141304358887647) (lf 5570224147) (lf 5570224147)) (node (lf 3288719403) (lf 14362386518) (lf 3288719403) (lf 3288719403)) (lf 13356277955) (lf 123710025162911)) (node (node (lf 981871590655615122) (lf 3277077) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 103916265447589) (lf 589841) (lf 103916265447589) (lf 103916265447589)) (lf 1679437) (lf 13208364209916567371846)) (node (node (lf 3422871587) (lf 3375425) (lf 3422871587) (lf 3422871587)) (node (lf 1116998273120764072) (lf 123157382692916) (lf 1116998273120764072) (lf 1116998273120764072)) (lf 5839151123) (lf 132507057873069))) (node (node (node (lf 630801) (lf 811059) (lf 630801) (lf 630801)) (node (lf 128105521160357) (lf 3473779) (lf 128105521160357) (lf 128105521160357)) (node (lf 140200551833759) (lf 15705260122) (lf 140200551833759) (lf 140200551833759)) (lf 68725718605901)) (node (node (lf 46732801155093) (lf 141304224751809) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040452267) (lf 17046683653) (lf 16040452267) (lf 16040452267)) (lf 125907840311491) (lf 6510338129)) (node (node (lf 12684861595) (lf 3359011) (lf 12684861595) (lf 12684861595)) (node (lf 11437260579666835849238) (lf 16107044881) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 14027432133) (lf 57731273498697)) (node (node (lf 55528894341157) (lf 3457353) (lf 55528894341157) (lf 55528894341157)) (node (lf 35738222026781) (lf 126456051843126) (lf 35738222026781) (lf 35738222026781)) (lf 120960574849172) (lf 1957999))) (node (node (node (lf 385041) (lf 2089179) (lf 385041) (lf 385041)) (node (lf 129204227498147) (lf 3473789) (lf 129204227498147) (lf 129204227498147)) (node (lf 106115691421873) (lf 138553766936676) (lf 106115691421873) (lf 106115691421873)) (lf 121510733455517)) (node (node (lf 47832447049751) (lf 3227907) (lf 47832447049751) (lf 47832447049751)) (node (lf 91882494649641645356941328) (lf 1105992) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 98530627489893313900199942) (lf 1153045214564843680)) (node (node (lf 4228112407) (lf 3195179) (lf 4228112407) (lf 4228112407)) (node (lf 35737953558569) (lf 14630469656) (lf 35737953558569) (lf 35737953558569)) (lf 100949364644900102929465414) (lf 62129453998121)) (node (node (lf 8412526037914533249156) (lf 3408215) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 106115557187765) (lf 136351925076026) (lf 106115557187765) (lf 106115557187765)) (lf 6510272597) (lf 132507192058031)))) (node (node (node (node (lf 1335431) (lf 62129722695761) (lf 1335431) (lf 1335431)) (node (lf 127005875314855) (lf 3228003) (lf 127005875314855) (lf 127005875314855)) (node (lf 35738356244535) (lf 15435874376) (lf 35738356244535) (lf 35738356244535)) (lf 12691900407449786155080)) (node (node (lf 401425) (lf 141304224522429) (lf 401425) (lf 401425)) (node (lf 11879686315) (lf 12080021509) (lf 11879686315) (lf 11879686315)) (lf 9445602264933595480224) (lf 69825364451415)) (node (node (lf 50029725442067) (lf 3326221) (lf 50029725442067) (lf 50029725442067)) (node (lf 3691405347) (lf 196625) (lf 3691405347) (lf 3691405347)) (lf 113813212455107) (lf 130307497435301)) (node (node (lf 53330676293661) (lf 3211577) (lf 53330676293661) (lf 53330676293661)) (node (lf 136901614297269) (lf 15704850472) (lf 136901614297269) (lf 136901614297269)) (lf 123709085573325) (lf 1941613))) (node (node (node (lf 188423) (lf 132507057856721) (lf 188423) (lf 188423)) (node (lf 57728185999397) (lf 3285391) (lf 57728185999397) (lf 57728185999397)) (node (lf 96114251527134608856825886) (lf 119861129461846) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 14832853147)) (node (node (lf 10134659219) (lf 17114587327) (lf 10134659219) (lf 10134659219)) (node (lf 3154468903) (lf 15301640197) (lf 3154468903) (lf 3154468903)) (lf 1613893) (lf 140202699612375)) (node (node (lf 1946378261) (lf 3227927) (lf 1946378261) (lf 1946378261)) (node (lf 103366442524836) (lf 14362001425) (lf 103366442524836) (lf 103366442524836)) (lf 7315497035) (lf 131407277777095)) (node (node (lf 87650737709102135901454371) (lf 3522881) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 33539064487963) (lf 131953475846196) (lf 33539064487963) (lf 33539064487963)) (lf 1744981) (lf 139104396091621))) (node (node (node (lf 368669) (lf 206716307046456) (lf 368669) (lf 368669)) (node (lf 8560118005452542083208) (lf 3408249) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 9371810785588751483038) (lf 139652607492186) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 53332555767837)) (node (node (lf 117108525670547) (lf 141303956250817) (lf 117108525670547) (lf 117108525670547)) (node (lf 8781505959783715651750) (lf 1187975) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1026932878448541828) (lf 12986944728738600452128)) (node (node (lf 14832378013) (lf 3309861) (lf 14832378013) (lf 14832378013)) (node (lf 101717107859607) (lf 16912449553) (lf 101717107859607) (lf 101717107859607)) (lf 15906480325) (lf 62129454243881)) (node (node (lf 95119098552483) (lf 3342667) (lf 95119098552483) (lf 95119098552483)) (node (lf 68723570860085) (lf 138550679928886) (lf 68723570860085) (lf 68723570860085)) (lf 6376054855) (lf 69826572574799))) (node (node (node (lf 385055) (lf 1794235) (lf 385055) (lf 385055)) (node (lf 1053937981860438178) (lf 3383707) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 106115691389089) (lf 136354877866086) (lf 106115691389089) (lf 106115691389089)) (lf 139103322218701)) (node (node (lf 118208171532435) (lf 3293443) (lf 118208171532435) (lf 118208171532435)) (node (lf 132503030849705) (lf 14362402902) (lf 132503030849705) (lf 132503030849705)) (lf 127008023044291) (lf 6778806307)) (node (node (lf 10805829787) (lf 3522861) (lf 10805829787) (lf 10805829787)) (node (lf 66524279136297) (lf 1916952) (lf 66524279136297) (lf 66524279136297)) (lf 16040730831) (lf 128108608659625)) (node (node (lf 30239321546787) (lf 3178841) (lf 30239321546787) (lf 30239321546787)) (node (lf 103916399665309) (lf 116561118134336) (lf 103916399665309) (lf 103916399665309)) (lf 6510272585) (lf 131407411994799)))) (node (node (node (node (lf 1597603) (lf 111225344864161882050265136) (lf 1597603) (lf 1597603)) (node (lf 127005875364007) (lf 3424613) (lf 127005875364007) (lf 127005875364007)) (node (lf 35738356211743) (lf 16912449608) (lf 35738356211743) (lf 35738356211743)) (lf 1794139)) (node (node (lf 1450129) (lf 210015244632158) (lf 1450129) (lf 1450129)) (node (lf 11879686309) (lf 12483338298) (lf 11879686309) (lf 11879686309)) (lf 4765294659) (lf 69825364418639)) (node (node (lf 10404224882845128286226) (lf 3260687) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1482805) (lf 12080021521) (lf 1482805) (lf 1482805)) (lf 129206375243971) (lf 129757741613220)) (node (node (lf 123708011454623) (lf 3522875) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115288703145) (lf 139649252048936) (lf 106115288703145) (lf 106115288703145)) (lf 1080978823360118928) (lf 68727060930637))) (node (node (node (lf 1237127) (lf 132506789224625) (lf 1237127) (lf 1237127)) (node (lf 89464347826474012186542088) (lf 3408241) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 106115691372719) (lf 15705227350) (lf 106115691372719) (lf 106115691372719)) (lf 999920078253801626)) (node (node (lf 1220629) (lf 141304358969585) (lf 1220629) (lf 1220629)) (node (lf 7449468967) (lf 1916933) (lf 7449468967) (lf 7449468967)) (lf 55531042021443) (lf 9371954918371161194702)) (node (node (lf 4093911069) (lf 3195163) (lf 4093911069) (lf 4093911069)) (node (lf 846777897163456660) (lf 15033171985) (lf 846777897163456660) (lf 846777897163456660)) (lf 6241755205) (lf 130857454854342)) (node (node (lf 93469629776035) (lf 3178821) (lf 93469629776035) (lf 93469629776035)) (node (lf 11584834534455803985946) (lf 102266795671606) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 46734814781461) (lf 139104396091565))) (node (node (node (lf 1286289) (lf 17181909176) (lf 1286289) (lf 1286289)) (node (lf 32438613270563) (lf 3506553) (lf 32438613270563) (lf 32438613270563)) (node (lf 35738356260913) (lf 131956428636256) (lf 35738356260913) (lf 35738356260913)) (lf 68725718556701)) (node (node (lf 954848892909928580) (lf 9482770506747171700928) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 62126769446959) (lf 11275395112) (lf 62126769446959) (lf 62126769446959)) (lf 1630279) (lf 123710025113761)) (node (node (lf 1302559) (lf 3309863) (lf 1302559) (lf 1302559)) (node (lf 101167352037526) (lf 11274616856) (lf 101167352037526) (lf 101167352037526)) (lf 5436465223) (lf 66528037642341)) (node (node (lf 125905692565667) (lf 3457359) (lf 125905692565667) (lf 125905692565667)) (node (lf 35738221977629) (lf 116560715481146) (lf 35738221977629) (lf 35738221977629)) (lf 52232641470487) (lf 13503521126143398363182))) (node (node (node (lf 1302673) (lf 208915598770268) (lf 1302673) (lf 1302673)) (node (lf 1417261) (lf 3506559) (lf 1417261) (lf 1417261)) (node (lf 141300197744801) (lf 16644915320) (lf 141300197744801) (lf 141300197744801)) (lf 8265136760400524181660)) (node (node (lf 963857191810515078) (lf 3449251) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 132504104607917) (lf 15301927012) (lf 132504104607917) (lf 132504104607917)) (lf 1035945575395639430) (lf 1876069)) (node (node (lf 10671579287) (lf 3309873) (lf 10671579287) (lf 10671579287)) (node (lf 66524816023605) (lf 17046683672) (lf 66524816023605) (lf 66524816023605)) (lf 14966972615) (lf 136905372803301)) (node (node (lf 56628540153895) (lf 3391835) (lf 56628540153895) (lf 56628540153895)) (node (lf 106115557138589) (lf 125357211287616) (lf 106115557138589) (lf 106115557138589)) (lf 5839069209) (lf 9372026984762366017710))))) (node (node (node (node (node (lf 286727) (lf 1974385) (lf 286727) (lf 286727)) (node (lf 88859811084653856798556166) (lf 3211615) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 139100905971869) (lf 138551351017536) (lf 139100905971869) (lf 139100905971869)) (lf 8120868937)) (node (node (lf 1695879) (lf 1711436585126035516) (lf 1695879) (lf 1695879)) (node (lf 3288703013) (lf 139269) (lf 3288703013) (lf 3288703013)) (node (lf 141300197728417) (lf 139654083887216) (lf 141300197728417) (lf 141300197728417)) (lf 53332690034775)) (node (node (lf 2214797335) (lf 3211529) (lf 2214797335) (lf 2214797335)) (node (lf 8855301943827497287824) (lf 16107044871) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 44535120453641) (lf 13134568226422340206628)) (node (node (lf 14966841503) (lf 3506485) (lf 14966841503) (lf 14966841503)) (node (lf 66524816023593) (lf 11274879016) (lf 66524816023593) (lf 66524816023593)) (lf 62127843434569) (lf 1080992019110461608))) (node (node (node (lf 303109) (lf 141303419363565) (lf 303109) (lf 303109)) (node (lf 1384489) (lf 3424615) (lf 1384489) (lf 1384489)) (node (lf 34638576148511) (lf 125358553464916) (lf 34638576148511) (lf 34638576148511)) (lf 12765570287955625001034)) (node (node (lf 3422724115) (lf 1720444884026638398) (lf 3422724115) (lf 3422724115)) (node (lf 15906349229) (lf 14227767301) (lf 15906349229) (lf 15906349229)) (lf 6644359235) (lf 123710025195679)) (node (node (lf 120407060603027) (lf 3178773) (lf 120407060603027) (lf 120407060603027)) (node (lf 11363446580124630417428) (lf 12483436602) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 1053955576194228418) (lf 61029808365607)) (node (node (lf 2885984291) (lf 3277119) (lf 2885984291) (lf 2885984291)) (node (lf 1116998273120780468) (lf 116560312827956) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 5704933395) (lf 13429788193594314162220))) (node (node (node (lf 79174032212100) (lf 9445818464106941382832) (lf 79174032212100) (lf 79174032212100)) (node (lf 128104447402149) (lf 3359091) (lf 128104447402149) (lf 128104447402149)) (node (lf 105015911309487) (lf 123159932829786) (lf 105015911309487) (lf 105015911309487)) (lf 53332555816989)) (node (node (lf 46732801122323) (lf 141304358772929) (lf 46732801122323) (lf 46732801122323)) (node (lf 16040468655) (lf 16644087928) (lf 16040468655) (lf 16040468655)) (lf 97926681079912863791333380) (lf 1843297)) (node (node (lf 85837127663781805736280084) (lf 3178785) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11437260579666835947558) (lf 15436226662) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 13758980293) (lf 1908841)) (node (node (lf 29140078370853) (lf 3342663) (lf 29140078370853) (lf 29140078370853)) (node (lf 855787295844155546) (lf 119858981978166) (lf 855787295844155546) (lf 855787295844155546)) (lf 14765695172) (lf 9298240007368015970476))) (node (node (node (lf 1679533) (lf 2072795) (lf 1679533) (lf 1679533)) (node (lf 102816082665643) (lf 3391869) (lf 102816082665643) (lf 102816082665643)) (node (lf 11806208975238511067168) (lf 15705342052) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 123709890977949)) (node (node (lf 47830836387863) (lf 3187075) (lf 47830836387863) (lf 47830836387863)) (node (lf 91880723694654925561987088) (lf 12483354682) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 56630151012419) (lf 1013431976714698912)) (node (node (lf 2080595991) (lf 3506473) (lf 2080595991) (lf 2080595991)) (node (lf 31339772813353) (lf 589848) (lf 31339772813353) (lf 31339772813353)) (lf 6375989319) (lf 57731139051561)) (node (node (lf 125906229502117) (lf 3391829) (lf 125906229502117) (lf 125906229502117)) (node (lf 68723570810909) (lf 126456320278586) (lf 68723570810909) (lf 68723570810909)) (lf 14430027926) (lf 132507192090799)))) (node (node (node (node (lf 548899) (lf 62129856913489) (lf 548899) (lf 548899)) (node (lf 127004935774371) (lf 3514795) (lf 127004935774371) (lf 127004935774371)) (node (lf 9298010295745849426076) (lf 14630469704) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 6510157849)) (node (node (lf 927837191354318982) (lf 16980484285) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7315234853) (lf 1089560) (lf 7315234853) (lf 7315234853)) (lf 7121298999747529801888) (lf 69825498701911)) (node (node (lf 3825410069) (lf 3244301) (lf 3825410069) (lf 3825410069)) (node (lf 3557187619) (lf 16912539772) (lf 3557187619) (lf 3557187619)) (lf 50032947060803) (lf 130307766132933)) (node (node (lf 53330676293663) (lf 3424567) (lf 53330676293663) (lf 53330676293663)) (node (lf 94300641436780481642561560) (lf 123156577386536) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (lf 62128917192777) (lf 16040960235))) (node (node (node (lf 1351813) (lf 141303419363505) (lf 1351813) (lf 1351813)) (node (lf 31339370061861) (lf 3309933) (lf 31339370061861) (lf 31339370061861)) (node (lf 69823216672815) (lf 136353669906516) (lf 69823216672815) (lf 69823216672815)) (lf 12765570287405265141786)) (node (node (lf 3422773267) (lf 141304358756543) (lf 3422773267) (lf 3422773267)) (node (lf 3288719399) (lf 14630469637) (lf 3288719399) (lf 3288719399)) (lf 13624713411) (lf 140202833862863)) (node (node (lf 981886983952629915) (lf 3293461) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 103916265447573) (lf 1187912) (lf 103916265447573) (lf 103916265447573)) (lf 5436448843) (lf 13208364209916567371814)) (node (node (lf 6644097059) (lf 3408193) (lf 6644097059) (lf 6644097059)) (node (lf 1531963) (lf 125356405981236) (lf 1531963) (lf 1531963)) (lf 6107586627) (lf 139104127639781))) (node (node (node (lf 237573) (lf 679987) (lf 237573) (lf 237573)) (node (lf 6789194545579406164104) (lf 3539315) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 7084410014100092207262) (lf 131956025983066) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 68725718605853)) (node (node (lf 46732801187861) (lf 141304224686305) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819226791) (lf 17046741118) (lf 12819226791) (lf 12819226791)) (lf 125908377182403) (lf 6510338081)) (node (node (lf 14832345243) (lf 3178789) (lf 14832345243) (lf 14832345243)) (node (lf 11437260579116744491030) (lf 16107315312) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 14832771277) (lf 57731273498665)) (node (node (lf 88253503491431971867082756) (lf 3490121) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 68723839311931) (lf 15704965174) (lf 68723839311931) (lf 68723839311931)) (lf 120960574849172) (lf 69826572574823))) (node (node (node (lf 647185) (lf 2089147) (lf 647185) (lf 647185)) (node (lf 102816082649251) (lf 3506557) (lf 102816082649251) (lf 102816082649251)) (node (lf 106115691421857) (lf 139653278580836) (lf 106115691421857) (lf 106115691421857)) (lf 123709890928845)) (node (node (lf 84023517438318590189256710) (lf 3252619) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 106114751783085) (lf 14227767303) (lf 106114751783085) (lf 106114751783085)) (lf 98531217785703672605851654) (lf 1153045214430625952)) (node (node (lf 6375596055) (lf 3244331) (lf 6375596055) (lf 6375596055)) (node (lf 35737953558553) (lf 15033171992) (lf 35737953558553) (lf 35737953558553)) (lf 14027448523) (lf 66527500509225)) (node (node (lf 8412526040113556504708) (lf 3424599) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115557187757) (lf 138550948364346) (lf 106115557187757) (lf 106115557187757)) (lf 5839167561) (lf 140203907735759)))) (node (node (node (node (lf 1597575) (lf 62129722499121) (lf 1597575) (lf 1597575)) (node (lf 100617059360931) (lf 3260771) (lf 100617059360931) (lf 100617059360931)) (node (lf 35738356244511) (lf 1917000) (lf 35738356244511) (lf 35738356244511)) (lf 12691900401952093700120)) (node (node (lf 663569) (lf 1153060608667254972) (lf 663569) (lf 663569)) (node (lf 11611234469) (lf 12080685108) (lf 11611234469) (lf 11611234469)) (lf 9445602264933327044768) (lf 52232909938719)) (node (node (lf 50031738724379) (lf 3162383) (lf 50031738724379) (lf 50031738724379)) (node (lf 3691405331) (lf 1187864) (lf 3691405331) (lf 3691405331)) (lf 120410416455883) (lf 129757943210180)) (node (node (lf 53330676293657) (lf 3359035) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115288719529) (lf 131952670539816) (lf 106115288719529) (lf 106115288719529)) (lf 132506252353743) (lf 68727060930661))) (node (node (node (lf 319495) (lf 141303419347153) (lf 319495) (lf 319495)) (node (lf 89462576903014139050622984) (lf 3309935) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 106115691405495) (lf 123159664394326) (lf 106115691405495) (lf 106115691405495)) (lf 14967070923)) (node (node (lf 10403094675) (lf 1153061708313116862) (lf 10403094675) (lf 10403094675)) (node (lf 4228243499) (lf 15301910628) (lf 4228243499) (lf 4228243499)) (lf 42336097181763) (lf 122610245099679)) (node (node (lf 4093878299) (lf 3424537) (lf 4093878299) (lf 4093878299)) (node (lf 103366442524820) (lf 14362484822) (lf 103366442524820) (lf 103366442524820)) (lf 5436448837) (lf 131407277777063)) (node (node (lf 11208532131) (lf 3547567) (lf 11208532131) (lf 11208532131)) (node (lf 34638576115739) (lf 136351522422836) (lf 34638576115739) (lf 34638576115739)) (lf 5704933397) (lf 132507057823949))) (node (node (node (lf 630813) (lf 141303956185273) (lf 630813) (lf 630813)) (node (lf 8560118009301034123400) (lf 3424633) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 9371810785588483047582) (lf 125359358771296) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 68725987057741)) (node (node (lf 117110136283283) (lf 141303956119745) (lf 117110136283283) (lf 117110136283283)) (node (lf 1450033) (lf 196615) (lf 1450033) (lf 1450033)) (lf 1026937276495052932) (lf 123710025212113)) (node (node (lf 12684861589) (lf 3162407) (lf 12684861589) (lf 12684861589)) (node (lf 105015642742935) (lf 16912621692) (lf 105015642742935) (lf 105015642742935)) (lf 15906611405) (lf 66527500755017)) (node (node (lf 99517145063587) (lf 3457357) (lf 99517145063587) (lf 99517145063587)) (node (lf 68723570860077) (lf 139650191573046) (lf 68723570860077) (lf 68723570860077)) (lf 6376054807) (lf 69826572574767))) (node (node (node (lf 647199) (lf 1144052859522465978) (lf 647199) (lf 647199)) (node (lf 1053944579064430763) (lf 3408255) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 141300197744825) (lf 138553901154406) (lf 141300197744825) (lf 141300197744825)) (lf 139103322218653)) (node (node (lf 118209782145171) (lf 3326211) (lf 118209782145171) (lf 118209782145171)) (node (lf 132504104607919) (lf 14630469639) (lf 132504104607919) (lf 132504104607919)) (lf 127008023109831) (lf 6913024067)) (node (node (lf 10805829783) (lf 3178801) (lf 10805829783) (lf 10805829783)) (node (lf 66524279136281) (lf 16107044888) (lf 66524279136281) (lf 66524279136281)) (lf 13893198023) (lf 136905372803303)) (node (node (lf 56627600613411) (lf 3277145) (lf 56627600613411) (lf 56627600613411)) (node (lf 139100906021037) (lf 117660629778496) (lf 139100906021037) (lf 139100906021037)) (lf 8120967255) (lf 140203773452495)))) (node (node (node (node (lf 873787397950718084) (lf 13577312605488510795824) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 6715398561535624495238) (lf 3457381) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 69823350956087) (lf 17046683720) (lf 69823350956087) (lf 69823350956087)) (lf 52233044189267)) (node (node (lf 1712273) (lf 210015244632126) (lf 1712273) (lf 1712273)) (node (lf 12685025453) (lf 12885426181) (lf 12685025453) (lf 12685025453)) (lf 5570601027) (lf 69825364418591)) (node (node (lf 10404368998033204142098) (lf 3293455) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 33538661834789) (lf 12080783412) (lf 33538661834789) (lf 33538661834789)) (lf 120410416439491) (lf 1062977070777794724)) (node (node (lf 123708011454621) (lf 3277117) (lf 123708011454621) (lf 123708011454621)) (node (lf 136902151184565) (lf 100067638165556) (lf 136902151184565) (lf 136902151184565)) (lf 1080987069898653840) (lf 68727060930605))) (node (node (node (lf 1368199) (lf 9445818464107210014928) (lf 1368199) (lf 1368199)) (node (lf 89464347826477860678582280) (lf 3441009) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 106115691372703) (lf 131955757547606) (lf 106115691372703) (lf 106115691372703)) (lf 1810525)) (node (node (lf 29138736029715) (lf 141304358969569) (lf 29138736029715) (lf 29138736029715)) (node (lf 7449600047) (lf 1917061) (lf 7449600047) (lf 7449600047)) (lf 55530505183301) (lf 9371954918371161194654)) (node (node (lf 6241394717) (lf 3244315) (lf 6241394717) (lf 6241394717)) (node (lf 1499191) (lf 15033573472) (lf 1499191) (lf 1499191)) (lf 7315497029) (lf 130857454854310)) (node (node (lf 1351717) (lf 3195205) (lf 1351717) (lf 1351717)) (node (lf 11584825526706189451290) (lf 105565330604086) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 6241820741) (lf 139104127590605))) (node (node (node (lf 1417361) (lf 16712007864) (lf 1417361) (lf 1417361)) (node (lf 1342097980676988962) (lf 3539321) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 35738221944865) (lf 136354475212896) (lf 35738221944865) (lf 35738221944865)) (lf 105180088500219139439820828)) (node (node (lf 1237015) (lf 9482770506747171569856) (lf 1237015) (lf 1237015)) (node (lf 35737416605737) (lf 12080021511) (lf 35737416605737) (lf 35737416605737)) (lf 43435608825923) (lf 141302345490593)) (node (node (lf 2214846491) (lf 3375401) (lf 2214846491) (lf 2214846491)) (node (lf 855785096552431766) (lf 12080021528) (lf 855785096552431766) (lf 855785096552431766)) (lf 6376005711) (lf 62129454227529)) (node (node (lf 125906229436579) (lf 3178833) (lf 125906229436579) (lf 125906229436579)) (node (lf 68723839311925) (lf 117660227125306) (lf 68723839311925) (lf 68723839311925)) (lf 12617996332616565440534) (lf 13503584176538181550126))) (node (node (node (lf 1433745) (lf 208915598770236) (lf 1433745) (lf 1433745)) (node (lf 3288703019) (lf 3539327) (lf 3288703019) (lf 3288703019)) (node (lf 106115557171361) (lf 16913350780) (lf 106115557171361) (lf 106115557171361)) (lf 9298167940976811278492)) (node (node (lf 963870386419851398) (lf 3482023) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 132504104607913) (lf 15435874311) (lf 132504104607913) (lf 132504104607913)) (lf 44535120453701) (lf 59930430972003)) (node (node (lf 12819095707) (lf 3375413) (lf 12819095707) (lf 12819095707)) (node (lf 31339638497305) (lf 98967321215016) (lf 31339638497305) (lf 31339638497305)) (lf 16040714439) (lf 132506789388457)) (node (node (lf 56628003266595) (lf 3440987) (lf 56628003266595) (lf 56628003266595)) (node (lf 139101174472885) (lf 126456722931776) (lf 139101174472885) (lf 139101174472885)) (lf 8120885273) (lf 8855513644349823500462))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x104c0b6842101e224d44778361123607cc03d845d0ab235144828a7312c62ae44b2c7d91139258e5448a83043a35c2010c85d07362a440108859004e008c3a3877715820b942338d83048122ee52c8962804336245598da3150600845518609154e17942f386a909f6006c25685cb0b8e19cc06d48af9a122a645558109020e037c013802500022a04457841302da35940788a95126a23bc48d8965159a22fc45d8ab315920f7c19585e513061ad447e8aaf14d6347a4b2c4131aca2a545438a810842106403d8a9b0ab234441ad81f307362a4422e890514e635144b2889c9ae3353c04749658faa2b046c488d31565117601380250046257c4bf823708ba0caa457c027004a259456688af117635946e48ac892cb35c454a8d8912c935c6680839510be1d1c0f980270046371c548823d12be24145398d45114134265558d711b96037c6cb810901be362c1a08d089ae32aac084810701be35c46e5c415083e2a6c4378acc9af336fc4404d719af22b3445f8d709b932a541ef84631b420caa6c1cd8312c535e66e48a95061635e24b2cab31196234c5648965158135e601380250bca1a146bc4dc9804e008c6e38a911b122acc4698ac105ca119c4d888fd12c609043b68aa29b8f00a40138d2d0e8e1e0c3c0877b15822ad455c87cf0de2227c539890514321c2268dc029004e346a6e2c7bb0f7a05440344dc38f6e21226c8c7bb1b2137062208d429b7f329c4c14dbd8f9e36ee378872c9b731bc43984db78de21f3c3a4872e9b6b10dc1ad4db3842a1cfa6d8c68f114136be2fe8aa29b5b286c4b04dab8ab6144a6d4c2cf011d369e3be88589b4b1ddc42c4da3872a21726d0cd9b135d367e2b0889c9ad7009c0118aa30c1e2acc6a8885d0e8e0e8c6b54d9d873e21726cdca691301366635185e49a17009c0128d0b10b9364e6c98d979b022b326c9cd931b2b2b143098aa29b27009c01285e50d0a21741cf8d791529286e5348a1a9b231ef40344d8f9972257a49cca0f127134a665287cf1a51363630786131566235c5624d8b8bca217442c86850e8e2284013802314e629e448288fd12be263c11e834715220c2c1d08a949ae33624559498b931629d44d64d098bca217442c86851ae234226c4c60f15453606551860f1b01361e47e8a569b0b25dc49dca61127522be45785e49b0729644d84d09804e00944af897f1a1136066a08ab2917722ec45c8ab30c222b126bfc18708ad35f6450856b113d246603d811f123224f6531893c9a1335f454883a11a1135f63a38027004607f41208ab905ca1ddc5604d7b8f2e1d246784d79864e35de6b8897e8a2b14542594d759a4e22826b9c7d5113935c64828a73114135be17f84969ad708f45484965804e00941ef832b12fe26046b5898291ff259423088ff136535b651487309ad7241447d88fd14e626bc535889f08c2203443f4d6994b628a43974d6789a201a26b2c39506b5358e1e788809ac323fc4b24d5f90a225fc53a8a469abb132c2e347c18f8201a26adc77b1ab30e8c42d4d579102355652a8d5394d2299a6a8c8d710b1353e35685e49a9b0e7c42d4d4b917a21626a4ccb912fd351e34588a09a8b1a142f24d4387220d6a6a0c6ab0bc9346668c89649a7f1adc2f54d3d85fe126269dc7cd0e7d34e61e583b89a6f240c4c44d35920a29cc44f4d33880201a2698ca5514d226041934d2f919a21724f3ca6913cd34b61d0885e9a57287c4c24d29913e349e5298d2594ea29ca691ccf514a53486479811e9a3f19144404d1d89c61cb268dc6f10e1134665218a5a9a2f239c4b5825e92b729444ad4d158732216a689c3b9132f24144cb4d1186c22a245418449088e023a687c30d1a1b009c012832692cf0e6442e49019202259a685c39f1a130c9c54a49cf8ee62162480c901139d341e1cf88d510b5271652889c49a0b01ec48c8d0391d625b412f4cd999b226024b8c5a3154d23ce4a088f312e2097a680c39506b933fe3bb8cfd91a6216267dc94119f328d44b84cf7861a0f541914cf594ea288a679c4c10e1133c6378870699df22fc42e4ced81ae1722675c3fb00d133a61858a7314f2241447e897f135a263c192846302020d22673c71b0e3215543dc806899cb1c6c38c855509a533862bf8ce099c71fe42bf808e99c30b4c0474cdf9446337653a895e99b7286c66cca6914a9335e4c88a29948628a266ac1bf0e39334e2f78c10943f23fc50f4cd181d20d22667c1fd068d333647d89810649332e474801099931c7438b878103d1331e3a38858998b12d42e54cc39232330602d890d91d62432472c8e5002132fe008805b11ca29844854cbd868e32ee5298cb994ea262a65bc9d114c2277a65ac429113d32ce3cb8cb187be21fa657c201040632b6008807b11d2298c48c4cab923201ea654c87d194f23f45354ca58ea22152651c2150e8532863ae8854992f2ec43a88bb4992b325c64a4c9d86fa2efa64bcc97193a07945df83871701327e61487511859327664b837506e207945c24c9b81b201a458b8b2306de2caa2fbc5f7186e183460645f78bee17ec6084c99978217ec5e24c9786c60cd464acc93177e0df45cf4c9386d60dc45d14c91992231ac63a8749190532466488c650ea231a2648c74b0eba31ca647cc8f192230842fb8c249923180c2f88c36991f30bc62085ed18bd) (q (ReplayFast.packedGroup 6 0x358c5358a5914ae38b442a48fd96762cdc35a809f013601740308e2f0cfe1bb434a88fd16a6235c5958e5d0d6a027c04d805d00c238bc33f86ed11fa2d4c46b8b2b16ae18fc741cd631cb123f647e8b369d03349c42a4e7f89ea178a73ec0b90bc939ee53d88211483290c5204e798832227a73bc84d068d246e48d807a9ceb1dc438b4e738f9a2112730ce37069128365078a0c9ca726bc2314e5194aa3292713c4cf0e2e1cd42594d8b9b16299a66ec7950e312d2e1ea88808d6b1ad44358b4a920b06fc70a48fd8bf62cba47dc851047a337452346b58d6a389c040807d0d86198436246b59cc223f435a885d16a51ad673088fb16461ad47298b5716b61a1431f8e51120923f673088fb16461ad47298b5716b6389c342863f06c623f44828b529ce31f3c44e4df999421e5c6fc49059ce2241453988a108523962738c09f013a294c532885510fa1d1c3ca8849169e393e3b48b2e91fb2c8c42c87471c9e179c26e88fd16861df43b98781169e2d1c58d87cf03fa39b644e8e6b9c661cca47ec8fd1b0639ac595839f163d23f63a38a7314f2241447e8a65144e21f43cb8b4f0f061ddc58d8b471c0b1bc47024e4f90b20d8c59180df1cda393a737ccf514c939b63a3877d0ee61e045a78b4716361f3c0fe889d14f223f44c78a27069621343974e6b86160d8c04e809b1142360c2098b2b092a0e8c1e48b1b1102072c734ca711a6e0c8a730c6b5010201f47304e6794e6397e53a8a3a9ca30ddc58b48fb8d6a2d6c7298b570d0a18fc72f8b5311f60d8c7168b2b1ca2027404d84970932104c1e488a11caf363444048fb91f6395c5a786b51ca62d5c72f8b5316b61a1431f809f013a21543a38e511092211c3ca87cd1ccb21f4731cd8d1139394672f8b530db2394459f48fb9cae2d3c35a8e5316ae2d6c342863f013e0274040807d14a6295448288fb14e6299c44e887d0f9a1e5473088449cb737e442a4e578d6a394c5ab8e5f16a62d6c342863f1cae1b6473183631cb62cac1c88397163e2c6c3b5885514aa23ec53388811caa0f545934e5b9cb60d8c5298a6510aa37d43b58b1f07262c6a731c09d0136398c539890514ca22041e4849916962cac43983cf164d398e04e809b114239542098b27092e10645954e578d6a020403e8e569cbf1ad4040807d1cbe2174730c6d91cad397e35a8b5b1ca62d5c342863f07320e545958b1f07be220472eca651cb7241453988a10832396672a8b269caf18c43604e5590e62d2a729ce27010201f433586710d811ad6355805d00c21ad4431867e9ca3184458b4e4f80fa2b540308a8b01f6006c05a84d50b95393618583229c4713747114e4b817a3312724c60f162d391e06b833a9c8b072c6784e438f9a2272720c229103538fe3ca87049c7b03341934e3b83fa1cba71cc3471c6f29e471aca59131d38ce53c8e3194b2289a717c865169533ce0e583231a5633ca713cb4b10ca389c030805d0d061a8c3404e2d87122c5a715c1cb065538a6172823e9c4f2ccc59b85f3162d3896172881a9c471f343964e219a920d226f5c09d01320e6c6f54e1f8742216a66dccdb0e0d387610d87449c37086c3a14d478832351a4dac4631207240c4da4e198d1e227270bc3130691329e6538a1c9c2b0e5419a4e138b1e2062708c58f1045383e31f85cc9c1b12fc3824e0b8b562392704c0e91c0f10541a44e0583fa1cc2665c3c9066923a653188e891d723ac25e8cca9987330c03d4e0381d20d2a700c30b069137fe06483249bfb0f2c2314dfb86fa0c341e583229217242c02d4df99952295a473c4c10e09239647388e49bef110424b4df587be22026f9c0cd064937c603d87dd123e282451b4def9a561c1a4e8c4191145136653089d0881712bc2a384d88813102c03184089bdb0c9c1948363079212626e1c5991b8537ae10a82569a67100c6994de98aa2153438b4de78fda086439f4de5872e0d626f1c19f0cee1ba26f0c76d183536be27b8dae9bbf048c31e4ddd8aa6134a6edc4f51bb21cf42f587ed0fd603e40474dd9803a13d439e87430fda087a6ebc55309b1373e6e78dd59baa2e1c3b08c129bab1db43af8b909b9f373c6344dd38e8e00bc0188aa50ece1c6c55b4dd186160c345de886f17ad373e60c8767172d37366e68c150ece2e4a6e6c74d0e9e2e1a6e5c177030612524c0cd8b1301372635486e49313296c42a49639312258c42a4dc7842a0d724e6ca43139936be3f5873c9b3f107c44f4d9786c621726cacd8d10f9364e1b1885e9b1b34945324d358f9e34d26c5ca6912c136263478d83883e22826c0c027004607f43ad823c93df29644f749eb94ea27aa6b8c02700461d546b7c2e5048135ae67a8a189a8b1d1c3bb877d1a23344455c4d3d80022a32688cd1b1569342e03d8433134f247451a89a69a1313943964a8983ca1dfc3d48718950f157c6cf4a83873a35ba4b4c39d1a79258e4818a5e87db0fb419a4921941623e603d88f9124123be1ea83ba915f12b427d445d86160c9a1a1c39510bd00066d780011b2903c63db80688043240c4b44001955604240008a9f0042367454a896715320c2c07883431ad6258447d89811a1503c606f81090042367454a830b1b2500866c68aa280032aac084810701be2a1c0008a811a122a64457885d1b460e6c54a8a911b122acc6c08acd0042) (ReplayFast.packedGroup 6 0xda467449a78f9e269a679c76719e535ae3788d6a9bb7005c6ed4dd9802e3762657c037195d3af60208ec68cfb1d4c33e4c9b805a326a722c6f11d79378e0208ec49ab31e046ac4de18e9e3912671c76b1bc123464688de28b23010467140ef806a03ba175c09505d50ba604a82e885db02541764199812606620cdc0930335034601280d085cf025417341d3804e074a0e7c027039d074601381d0840f00dc1034205806e0812104c037041113b601c84ec89df00e427744c78052131a262c0290989132601484c8808b025c2c84023804601122c9c0970b253c2e14b8f0a9eab0e7c1f64deb813a3d522a8c09f0aa122be02088ae9bbb00c46ee4dd78ef637aa2cfc0311bad13e602084f889fb010427e44fb808213ea26bc03109ad167604f859e8b37027c2cd4309813e167206dc02d01b5037601680dc860702741814301813a0c02183c09d060d068604e8308808f026c0d0403b8076011a0d1c09b034533860208ce081f700f407d40fd807a03f207fc03d01fd088e01f8222843f00fc10f44d38062134a182c09d060907c601781f0844b00fc1124221807e088226ac03109a9136e01884da83df00bc0f741eb805e07aa0f6c02f03d907a601781e89d33151c74c440b8062102a7aac29506093d4e0cb837b08c53d4603384109e9f235477b4f4d8bea302a7a5c4f70e893d26733889e9e8f21042ba88489e8b13fc40c4f438bea30827a0c77b10bd3cfe1b48cd09e7b12b43a14f3b8646260e52c89829e73078c38c4f378e8e217a79aca6714a93cce2d48c209e631eac3d68068922f245c03d4f2f853609d2796c6591e570f9c4404f29857e0af41a34f2788623c9634988a09e4703241f383249e43050c192491380b628244894f1f9b0e215278ec7950e393c6e605860d18493c663228c229e2f0e8c42e4ee99dd2206278ac78110bd3c4e3788c2691d323a40084f1185ce243602d890d12f1270652889c09e1f0ac415783469e1b02f419249bf94c626fa785c1b903dd3c262b088229e0f399c40d4f058c8a21f2533ca6914ce21fa781c7cd0e793c0610086f90e5d269e3e887d300f6269c21a4eff90e630aa77ec6850bc53bee6108ef98bfe2da277bc78310b53bd63c0885a9de70f2443f4e5f8f2e3baa511ce5f14453bc635485e29ddf13c42f14eed8a4212ca775c81b1dd321fc773cd5314791f163ca882281e31ee407847c38f86019c3e24ee58e0e1c3437984c49dc708541ac4a2794b2289c3974ee18ec2389276fc31308520eea76eccb5113e3b6e20c8bbe9db3086c1b044538306061c2f2445188a602242284ed788623b5634f88a09da72134768c8fd113d3b3e3998ecd944e296453c889e9d972e3c62e8c6317c63b26172841908c13b1e27c85710afe210a762c44919c13b0e66c83229d8319ec33c80688cef19d433b80688903120423883589d7f061c22a4ebd8e96215469187309d770ce419a815701b93ae6436887517e13ade5f483cf180133966728eb580621c6a2a8c5510b353ace1b68eb186263abe20a83469d5b1e0c70f4a4994922142755c1d90e313aa645e8da49b5300fc6d44ea78982305a752c02d0062172a751cbdb0c022f8a750c78310b13a7e186830b17793a6e0e58e9b1c893a763788c709b5b36b411e491794c2245a74dcd2b06453a6625785269ad71cb46b587049d2f0c341914e9585ca208a654c705143b32a450e49e994b227a2749ca59143924de52c893691fb23f453d4e9191822172747c41f1d013a3646a8da49d0b0e9442f4e8391aa3672740c30b1bea0d947164e6f8efa217a72ec7971b7a39bc43e49cb94b2272a716ca6b167738d41a44993936e264a47eca290e59239e0f2824e8cfb1bc43cb88e680bb1ad404f809b00ba018447e867d0d02222c3764b3789ba178a56ac1cb064d2a2e693889c94e73a044504a57948226ca47ece2f11fa2d0c59d86b5013e026c02e80610c7e2d5c33f86ed14ae0d8c5398b4f0f2e21f45358a59144e3a145a988bf11ae2a2c56a8b5b16562cdc2f1885f09ba36f45a3877b16360e1458b4a7391b2234c5958e2d16a5295e35a809f01360174030867f0dda23f452b8ad514e62d4a56acb4311a62d3c3af8b2e94e7295c47e8b430ec62cba52bc6b5013e026c02e80610cfe1bb459d8b5711fa2d0c31f8a73166e2a2c52b8b5295172d5c5a188d3117e235c5a78b5b16561e5c34a8e5d10f929ce35a809f01360174030867f0dda2d5c47e8b4315162b5431f8e8316a6234c45f88d70bca2d3c5ad8b2b0bc61e5c26e887d14d629945338a5914ea29a45138a73135e36f45a384f51caa135459385cb08320f3c05a889f08c2007c3e682e516361dec745c20f0e7d3a0e35a805d00c219fc47e8b4316ae18fc04f809b0dda295e42a8df914aa2d3c53488d914ce3a0c59548fd8d6a027c04d805d00c218fc7178b570cfe1bb447e8a569d13358c4c7cd5510a923f6717805d00c219fc5ab88fd0d6a18fc4c78e87165d3a167428b2e9d0f2d4c742c613162d263e04f809b0dda234c46b85e5131e2caa72cc41306b1263e5a7898f1cb1393e3b9873e931f037c20c8d6314d6299452c8a75131e29cc44f87cd0f9e2d1c3b9873f10be07cc1b18355069a2c8a47ec6b5013e026c02e80611c5e19fc3768b570c7e23f452bcb5b117e230c463886f16a62d3c5958b271c9e))) (q (q (ReplayFast.packedGroup 6 0x402638d8717200f0a940f450059bd2166a801c2e508c140067e4860d1f693ffe2e3889709a234ca7fec3d11ff7071c1914ff7848208fc0d282089f8f216442e877d0ee63f1c6298c6117722e6c6468c8518ee1a2c7f187cf17aa22741cc8a7f180e2dec48183cb1fdb0b945274fc79f8e3e6c7d6868b1f293f1e7d288590ee61df442e8ff718c63fb47f28fc69ff3183c5be4ff790ca3fca7fac5b10b5e04646564ff3982e3fc63078b749fdf1dcc6384fed86c60ebc5c78c591fc62f241cc8bfb07963b2a7f5cbf307322f027f4cc7b0b1e305a7f3c5c90b8e02f438783250792225a7e3cfc711393d366188c610bda310a669cf4d19a630927a6c5ed1e993f964818a7e9fc72c24214836703fa3f7a7f0cbad1f533ea45d44fdf9c6e3dda7eec77d0e313f6e2148cce9fb30b941bc84609faf1dcc60a4fd586ce333a7e9c32507763d4c2318133014a057c7e8c11f01a224ac49f4fcf88520d227e6ca7711393f2e2bf84f89f93219460b4fc79f861f3c7e2c86518f53f0e4328c709f831dcc39e4fbf81a2345c4934fbd8ae2166a7ddcc6d1f7321946334fb7885a10ac6614fb590ca31f27cfcf9f1f67310c7d8c86518793ebe6298fad90ca31327d5c77710b53e7e7cf8c610bea30727d4c5f916bd3e7e7ca85f91f3d3e9e42e839916c93e964328bb29f47046c65f4fa190ca2e527cfc86516e93e76495890e9f3721946404f9988523e5e4328bce9f2b219462d4a4b85ca292a7c9c993068d3e4618689d89f1f218c7c6c86b18fd3e0e7c1811c926b24d448d4f8b83e608fa7c4cb091f0f276453b4f858de227627c0c6f31f0135de20c8d7714b13e0e49e8caa9f031bd46564f7f93a6144a7becf7d070e0df45bf4f7d970a0e045d14f7b9ef60dd41c08b9e9ef72dfc1b58b8094b30f2c52c4f799ef23dec6238695186d3dee345868f18693de66318c450d0e31527bbc313068d3dd62e584ad0bcd3dce62f864518a13dc620a83cf08c116262c6858919853dbe06c83fd066d3c2e7858b7c9edb3db45c0838b16c13db61bb837516b93dae5c78f698c1a2e1a7b3c38b008609027b2cc630c8a31527b1cc6f0eca2e727b0c17b03453d7e268871c9ebb0b3416881bc9eb708643a24f598afa15e42594f57808200f42f34f0b96c62c245b04edb9bd62fa2763cb771d2a2d7275acc5b0c8a31326dece051b793a6e20c8429177d38164508b091db537ae5848bce9b7b2f646c18bbc95c32b8463d402f805e3ad2589cbc9161f2d843078bc0961310a44504b0597c62c065ed860f16c52bf65be8c6315eb183c60f46bf98de2e7463c8e0517ad1af635e85810d8202240c288030e6a179a35ec6bf01161af2578c18501f92bb65768af10c1a184c5b74af1982218445b34aed98be2de43078c1a953b17dc54e4ae795ce2e041b78b5c95cf0e141b68b6095c31e5c6334add97322fb45db8a9718d52b6662b861116e12b3e5e58a63173d2ade5b680e9178d291e5238ab710f92b2e561867f0b8d2b0e2e581590b8d2aee07b835a956f21fc1ea8bad0c8a2eaa556cb4b10fa1e5c5d74a9d98be31042fc8b78952f0f543cb8a631b7e21fa549c065025529d6020803f0e8929360dc8a4c94d31dac42a4a63839633da530c339066e0a8c0f54a47948e21f252cc30d06f2072c1914a51882a0db423045238a4612ca527c197070a11a2526c29703d1292e189841506da07f41a38a4993161182523cbe30c8a2f82521c1c919e128d63a78e9a942f1d246de401f9586007a50acaad1429284e5548a1294232b2c5084a0f959e283a504cabf141127f655289fc93f72a5c4fd49f9951e27e24f9cabb13e5279655b89e493bb2a4c4ee49ab953a26aa047c02f1e1500ee1608dea805700ac01d4023812200cc0114017802e023a00ac015011d004e009808e803f2c2400f4a1595ea007a509caf1003d2846587801e941f2c4c00f4a09960a007a4fecaed003d27ee570801e93f32b6400f49f39602007a4f2cafd003d277656e801e93572b9c00f4085810a007a041c083003d0106020801e807f00fc00f4087810e007a01ec03d003d016e4d5805a802326ac008407b941201ea47aca0911e9276e50489f8925f28244974943946a250a488ca35122123de51a88f691e328d4478492594a22492476ca5111d9254e5288952926b294449a492b94a224aa484ca5112111bee53186fa93a7298c4e9496d94c625b24a8ca6312a124a65318928928b29844a249a394c2268a4b5ca6112d5255e53089569263298449849b994b226e2255ca59095527665348a48816729a405949d794d227f24ccca69133125d653a8974924729d449141b594ea06d24dbca7513f50a4e4db829282e726dc0b94147936e051a4cec9b71339247e507891e923b283c48e4915941e24524ddca0f13e515b6521856c8a87290c2a14851949e21424dcca4b10a125d65238850929b293442846fb94261bea4a2ca110df5250e50b86fa924b285437d45b393ca16ca2b6c9dd0ad9248e4ed856c8a87275c2a1491f93b2150a255c9b9095524764dd84aa852725d414941b5929a06d20b9c94502e5051e4a181468167248c0594915924a02ca03dc91f00f5244648e807a80b7245402d490f921e016a47bc91100b5004647b801091eb23d400848f191e20042476c8ed00213b163a88757183139763a48e5c99d3) (ReplayFast.packedGroup 6 0x1c8c3938238a17b29ac1868d0d2179433e215842d061a0f5434890cda0c632aa865c5c9185d42f64cd8b4b0cae3cb4215842d061a0f5474b8ffd205e070448990bd077d43260e08cbea18f133c2e3502f861a3ff419288f7014a250408f45b38016003c2d948f38a5e23cc6318b9d205e43161bf8b7ca05f194c5a58a6b13060c341ea8325019a2df2479c52f205e23cc78550c393060c940668b6ea1830c341ea87d70fb60ae462e8c5907721ddc4cd899d130629c474b8a6310fe06fc66e8c56a17f0dfc5b750bd92e6097a85dc30d14d629944c189b9132e0eec1dc81b304be01540e3811f2173031c1945079861a0f5485b8d7d14f229dc4c18d53133241ac7fe8b4b0776196c83c893b121542de18683d51222245c4a090b7169621fc32d865d1216344e7fe82851a2625fa85bc30d14d629944c1899720f20eea785c87118b523ce18683d50ca62d2c53289971a4a0eec1dc889f11421a4c78586010c0a2e1c535861d07aa23cc1b38379214923ce15c898311e542c6067832891e73a5c7fe9079038223ca785c6031e1541e6186906b064a031c08f502f8a5e10a420c902f20f242c45e450b594522532858c96717f541e620c8429216241e45c050b1a1620dfc859c41908524292858c653169629ac4c1841908520c341ea8325019a42967d38b60a05f42948178b8ea14b429462f90af8c162dba856c381061a0f5452a8d531b3626645a5887f207e3a5c83583250a820704063890b127625ac08f90ab84be0efa852d0a521530e04853c37f16f142963298b4b14d6260c18683d5064a03343018b78a1472ed43e78bb0a1430a141df48eba13e25d4384831911d5427e37a86f311d1282e1bc83cb08320c344bf8d9b132e34944d783bb0772227c450846302d60ae42b58133122e23e44a38a0b033617cc350509d8c0a2dea2d2c5a50b4e23a284dcfc109ea339284cc77d0ee6321463b90978f9e3f7e0fe8fdf113d42560dd8272a127263453b83491f5e2282838c3cb20e142462d08c44a11f302420a8bd6a11b25d450c8706a117422410d85eb0d66419a844c21b09ee419a843c091012a0902842c2b3057a08e249ac3491e5224d40775083896a1c72367c6cf08c54206260870ca0ff1f3c5ff507d8c0a2d9283dc39916c141e63028fa6a0ef3e9c5df5075903208cc40f50739036206416d8588a0e303347a9906f9b420c92836c0e916b941ae18683d3019e0c92297c52f20d3219c82b5067802e004c01f5065864a04d41dd50078e361c5c0db9006a0c724f44b6825f077e029408f506192da32aa82fc7a920b141763d9871ca0b703c482cc7710e31415e4388c7ea0ab1e642c68818a05b072c3788de10fb640b2829c1990da9258e0e5876512c63a5a828c1cb0e19413e53c904d9306412e1929049817a17227e9ca7f120629dc4cc8a7913060c3420c83cb1fa5411e3078c1c9fa30ae448c4f99814a3f42297cf990a5e2eb45d3860516bd14be2979000a08b1f8439e50438ee61df4820cc590f9e3172297cf990a5e408a81dc7af1901408e61986558c0a2df2297cf99204640ec29746518caa1944660503f87023ff61868ffca077180c81245bd909616f43845025a06230c2321c61116d114be3218c3118a63224345852f11422c246d5c419204914be34586410b462b24586830d14f229dc53e8a7f1372275c50689030c0a189c3148117023604642978c6d10b2217481c877d06c610641e5846105ca3212321c6431b561a2c81d8c22a07b1f3c65a44c78942131a81dc60516d936ae6d58c2f1e1718145bc4dab914210641d78dab0c0a3e9c7854dab914210645848bf512ce2f0a321c6431f6914be2548d770dea23a4008894913aa066436a852f1b55190e321868b1f59190e3218faca06b16942d388e48c8740d432190310c0a40e642c8fa716e22d843b98fe316e5190e53f890314ee275c4cc8a7913060c3420c83cb06f23d4c1dd8e97064a118c1dc84611a1a045c08d81c1038e024c16c825f12e625bc497891301a2190c2d18627137212a44768865160540de5fe877317fd40d66cb81cb14f2260c1868327206603343008b66a0672da43078c0aa0632194615502f8c062e62811cb890c0a2d727e3c0cd16b93e667cc90009f5f1a1406f85e49f333e647d2cfa517713e7e2d888ec94e710641c38a729f333e6c7e38f9f1f423e647dd8faf03960e04186876510aa29546cd832314a6349445083b3204640ac629502d8e1232ac29f8cc0a057366c19380bd13ae172480c863f109618a2811c1cb07021d946cd8327017a275c2e490190c7e212c3148faca0431e9c02d8a309f333eec7d78f990e8e1d9c7e490209f33408c7cc9029983a409e3078b7a9f333ed46bb8fc303960c3442c8da510ba3f248138a7711423e643078fa6a04f0d8c6cd8327017a17242e5867909aa00742568f750bc6061435e86c10e8a02341aa821ea04735dc7f1902319124096603896717a9408e7da86f11aee072c186885d06c6406453b88a11f320e648074fa19f422e6a810c8591911407e5a28aff198540760e59018a0371dbc60950199436366c3848e4b064d3ebe3458faea02f16bc4ec501583f607dc6564f9b9f363232809c3cb06493f1e7e390019f2a3182545ca8b10a93f1e7e39001191240463068c1ca01f2194600500d837e1c62805c60d1829)) (q (ReplayFast.packedGroup 6 0xc341e58f53077644564cc89aea1430c341e882e11ffa26144bf8a41132e428440d51138eb207f442a8cbb1eed3c861868f208e471c8c1df4f2187a63c82886c541198141c60e083269bff0c341e98dfe9f3b0c348384643800e097a297c52f0c862eec5bf8bad1f3a2eac322910d222629e453b8e352229444e5d68bab0d16444a886cbad221a2eda88cc3d710fe0a141dc5117885a10ac65551159aa6358c5d1885910ba0d8c1cc8b9f08523ddc0fe8bb11b4a1dcc5568bb49f3b190c7ce5113961222845cf841912ce2e8a521c7a314853f3e1898fcea2231064861510d8c222d7a871c3b9077a0c6c08f50d18852424a65ec75903fa32f442a4f8194d629944db86290c4e046c1db85651f0226e2861c3cf032e118a7e8c313212527ee58f8013002e00544fd4f9d90e22eca321c64315f9280628786268c87190c1b18a011fa13c666a98b4a9403190c1b1885d2152190a4a1c6531e31190e321852f12862e3c5c69109085210645c08b851ed6438a4a1c643061a14bc1ea8f9d188e28044a1897f1a6e265c6928a71077622843108b4a928728044a190c3184a0c341ea832514c602f462b910114ca349444f904310b1430e623830d07aa430a4a1cc47061a0f5462f90d112862d2c882897f132e4432887ca5514a62664886cd250776188445050d198be42bc6124a01885210645e48bfb12ce317c5008c5f12860f547fe8c5f12c6311c215842d167a2acc57c83af148e2d2c2a0864f1982244c6558a2f0d321e943b587d5151528164cc8a04a18719245a590c314d53e76321852f21a241948848aaf15ee2ce4886897f1a6e34945388f9d114144368848b3915ee2abc832830d07aa0ebc74b8ffd03822db487288a114ee354c4cc8a4716960eec1dc854121d94346214841915da434469b8a711696191488650d195da1064214910f0d16444430790d0a223298c81c510f883210a4886cbc712ce2fe2885c7470e314426322868b1696441e6c688a08023144c4ea805b15a200420b3c1670156047a882c3d5061a440e19280bd22032d2c87fc63f0b91190e3218afca1fb1bc43a78708a1f705a481750f98c1a307a878c30d2095281605283bf11e70adc12f464391e618742978643171e43c485f8919967a2acc57c830d07aa281462f90f714d629944c189971a4a0c941dd889f114235f409a80a5218205ac48c50f7861a0f545a5887f0a82344c690813902860eec87ac32521e7260c4cd4a05984a2cf4559830d07aa28148798a65132e34941dd816b114143ce18683d5169621fc31f85411a264134690899b02720eea878d0bf08322fec2148bc9085a28144b38c5e9a43197c47b8a029303071c7fe828b13020902502ca05128729ac6c38942940b30941ea8963167a2acc1868b4b10fe18fc826899b0df6050c1928a019a6e297c4a1c8550ede304237dc541061a0f5432f8a01140a280c49d805b1ffa0a144bf8d37077e297c08f8855001600340588759128625d2321c8f30c3a14bc37d86431a420d8c7e8cfd121d30e0c5ae4fd190ba2e62690ca9116320c341ea90651a42228453c8a771306354c4cc8e97064a2d2c1dd83b90502069c0528657122623dc4b9894121d2047a690d06515b62c6418683d50d261a4485e8a6b14ca260c4cb8d25064a0eec1dc889f014a3f42321c64306c60e041bf885d16f1190e321861d061a0f548328d21209f0c341ea8b4b0c7e42f482788a0a1db244c8764e219a7a34347108a98a1df26344cc83baa0cb0c341ea9064a1db40bc4b990e89a4329ac5328983132e349474b8ffd064a0eec1dc889f1142070405282b90d263482874c07504bd42f63648b4a8c87190c874836706f20dfc85e50e9861a0f548748bc321da41967968a6b14ca260c4cb9064a1db2cc4553861d061a0f5487688a114f229dc4c18e351aa626641a48b4b0776059c32b902ea1db2bbc5988aa70c3a0c343478f9d184243ae6a99092a1d32bbc5988aa70c3a0c3487488a116d2439c87250e99fa6259c5fa50e79e5a36fc79150e58d221a4c18683d51f3a29ac5328983132e349419283bb0772227c05f8fd09f3b1a44349830d07aa2d2c43f86571a2633044898cab145e3e7444f8a7914ee260c4cc902f07753e7618683d505721f5c1dc87a51336260c5314d13861a344a7b4cf9d01a1190e3218c2e8df710a420c86fb17022e147b490e392ce2e6286cc1a70502097a37dc8f30a5e1bec1b1885d21b14386653887ea1bf1e8c3cf8c27185a43763be8d14a1b314bc47990d90df5436e3cb8ee4a1b30e0486a50d792224334496800b01a143564388c7ca1a7412419450b3838e0ca237dc41908522bb437d8b2912ce2c8237dcaed085610b430e830d07aa1bec4c18e971ffa0c940e080bd21663c8c307810b1816172431f8b4b14ca29bc4cb8d25141a2bac86786d5150e433285ecfa7178524961ea89831d2e0704531830d064a3ff4686842b085a2d2c7968657205e23dc487890b125a25ac48b80d1001a02a44dc825f077e267453f896512491bee30e899b14d629e485e8b4b130a25fc3648d610df6183c20c842921a33fac42e46fb951a10a420c8ad7113a187437d89650faa3e9c5e88da517991c8e0e0825e8df710ac2168911195625045a5865707aa21fc796842d061a33040e382850f460a2c1df811f0162002c00689750df6) (ReplayFast.packedGroup 6 0x19145538b3115de30b43cf8fb712261f544b9889d14f229dc4c18999099333dc87d8722809f06541ea887915da0c3429785b5009e238467c86850d161a4c34784c915423f4c832904f14d629944c18997064a3e641dd4fd386f22d92550c37f209e0c341bf90e70d160f545358a711306240c85e90c316522ba487244c988322a845958bf917ee178c5b284c906fe18fc3368b4b14d6260c5318cf717fa06fc3be8ce699f316d41ea830d19f2459488488a114f229dc7e989831aa62d2c31f904f0b920d8c05e83290396217c3be8bfca2cb10645b24e4b9c960ca247ec7d909c623f44b24cf986fe33e44508a771aa6413a67cc41922892b464388c00809f2bb40ca852f11aa013c3458cf9189e2b445b6515f9b36424a568c68b16722bdc55786910d260c341bf90e721ca10a444d8ad1222e2f1c5358a6d0732260c5208f3722363ff43ce907299f333e48af516380160294859825ea2c321c45e7515f90e22dd28aec8af0b9545564388c3ca1b70b843cf881aa17b0094013832899f31a4c34588d507aa0c341bf90e720a6436c85e8a6b14ca260c4cb832519ee3ff41dd83b9017e070408f894119f2349444f87d704bd436e1bf830d21ce0f5486d86c9169629ac5368a65130629044cb8d0d064a33dc7fe81c122aa456e3078aeaa2ab226c21586930d16162486780951e6e20828a9d1171f6e446c170879f130a290440f51418992178a86dc429061a0dfc873868f0d161a141ea83991d4a2b8c5908b23178a178c264863f0cd219b45a5806914d6299413e8983132e0c9467b86d18382433a264c5e50b9202d48a0404f832a2bb4297804f09921b4453b8d5321b62d2a8a7c5f5181d1b462978aed032a132456b86d093ef27bc2ef46d18da222743ea88a1085610b45768195009e14bc264845b0b6a0f54429830d15a229ac5328a6f1306265c4db8a0d21b62db48a186179222445c4fb896d13a6185c8a981988c2f1b542c7858d0c2e16a44dc86270952144a8a1c09701261b5286dc64516d92b461d78b4b1e5a291c32b86450f3e2abc59c8fb68da314bc5768195099223545bb44c991aa0f54186837f20a61324881837f152e22743e7914289df19145a544c988b60f5418691031612183c7f5404f95da14bc46a85b5032a0f548a7804f14f229dc53d89831396354c4cc8a4116963cb443f863f0cae436c3cf879722aa13bc01c8a8115a20024019890f13822bac264858f0eda1432277c3d510fe1e7c5a586570c7e3cb418684ef209e0ee42e480bd065208d4117863f0b9202f419481c1004e45643688820a2b31f5c12f89731226455e4388b4889df0f5443f879f169618fc796830d085a10ac54685c90b1202f41928329046a08bc41087d50f9e13ba2c4c0970b1145561b1907b0852413a86dc30d15822d342e480bd21660ca448981cb1faf28bc3d2404f95ae2c2483d88a1085610b444e88d508b6214c5bb87d50f9e013c2778a6b14ca29bc4c18997141a2c54215842d0b6a0f5488b891712da27d47eb865921b6454e02a830d027604cc39183289faf245c4fa85b503323f5c86dc6d50b1e185a7ebc63f0cae172454680bd21663302277c85f07aa2d2c796887f0cae1e7c3cb8a8d203e1dcc5b8404f961241ec46a8b77114222743ea87cf22a627bc4c18e930b6a217c3a39155222e13bc4df804f00ae17d47eb8c130396436a8aac5f5165913be42f8747085610b42da83d5061a445c47c8929138e17d47eb8c1303961e5c1948707109613ba8a9c89d0f9e1f54450842b085a0f545358b4b1e5a21fc32b879f0f2e217c8a98ab50ee62ae28a9d01f0ee617d4609514f832a0f54186837f229e440e53c8a771306354c8815151817a43fa8a7caed032a14bc46a914f10e237aa8a7c89d20a61f3c1bf8a970732450a8a5c77310bd450e307885f1fae304a829c60f183106560ca8fa09f3b0dec7ce419595da14bc0ca9053213a30c2834c58f0f9e2062829c30d119a23244338fc5201e10641e5837905ca11844d889af135a260c4cc8d25064a3a5c7fe83bb1142227c6be8135038205ac34587d715ee2ce4866465199562444328894b20a5065683481952051446e1bf8dff1ffa33020cac5b515da14bc46688c92236452c53c8a7714fe260c48181952286453620c8fd987963f627dfc6f1137106564cc830d180610641e5837908c611841928e9707760ee47fe819505b202947df514ba236452c20c88a10d162db28a5c52f15da233488d8b64a2931064450511b8a5e2bb488d8a7f120644dc8a151478bf22fda88dc37f119223348a3830d1142227c6be868b0d262bdc59c8bf9189e0f2c89b911b0fae26c44888983128237fc19280bf023d451e4668419201d45163078bf2a1670c341e890b2a287233480751418b92171c88e80db095a18f40328871227f15dc293513d8f521c5a89dc38307022d72896cd5516953efe0e08fbe8c8f191c89651399982242c65588e50faa14442b64ad5817a2b5289bc419226b0f2c7a9492f925e25f27e9c3791fa544ce2148cd0a26334dc3b78a5f10a944be88e85c8a25b045c31445338c5214cc317512b9f6a3222277c0d1001a028c27785dea2530c346cd89d706520344006811b224f144c3175125830202ea829c58920a506660cc91239222252a890c21d0e89447e10b8358a23b052c05b80daa237)))) (q (q (q (ReplayFast.packedGroup 6 0x2fe48b2ca591891454e4338faca28706ac12f5139a01e301a894c77710bd1b4e3698462a2470e148884e7b8fae0b6c73d51038cb20f644404ff99ff243ee5d68ba521f3183c5af43d787ae43d63cf887e9c8336dc3cb8e4119e143b6175828b21cf0f5c43f507ba0f62eda872c23f047a0a1c17550cf885610b46f850c194721f7273dce7b113d42ee1c2819708cd42e60fe8f76a1671be40fb872ea143171c841c4af0a8e135283dd04f10a941964df8cc103923b92827c38b16bd3fe60278afc9eff18046314ecb90e23202725cff918c536fe50686d4941743e46314919837e420a391c0bd0b99169605180ee8a5f072c824832689bf0ac411f404f861a14bc576804f15f22acc59e8b8f0b4a31841ea84df11aa2fec20c83790e46309448c88a11afa227c8608dbf141629ac5328a711306265c481906b0776118c0b58cc5a246066a505cb3d06f20f5457c8b4b10fe19243ca8a0b14b233dc62b81bf1fb924661bc83d5061a29e453b8a7f1306354c4cc890320d62d2c1dd84630c92196c0af902e8e470de420c83d5061a16d4391891912122d2c5358a711306240c192846302162dba391c37908320f5418691031141137e027852f15da16946308b8f167a2acc57c88e118ba137c3918c25198a22846be889f0fae2dbc6dfc3d5061a0dfc116897f1a6e265c53883bb169605ac32490b6998b309453b8d53169619247858c46954306cc12f4723a17e1c8c2da83d5061a2a5c48c8c570c3a3de44848b4b14ca354c6929093113e2f2482189258732217a484c30d0c7e18842e483bb017a43d2407c98306491c8e2da83d5167a2acc57c830d114229e453b89831aa626645a5887f22320eec1dc87950f3a1e5c09c8d21121e244c02d8c571216046c311892b12e627544dc81b304be239403c86f718b21dcc38c81bf19ee0dfc89444df809e137c368cc2516de18246084651839642e484f44c9922625cc1ea830d0991185e1ea897f1a6e3494538889d169621fc3ea865b0cba1e7c7db44df8a5e2bb402785a518ba31845c784df0c2e2d2c5358a6d1306272c5208b6f11360f5459e8ab315f20c341bf8f23064a3ff405e8c110eda010c3288fb70b161b363ce88188ca3159c2af8cc50a19185e30b8b6e8c8f3c2c7bc461791362cf45598af906fe30443b686170d321884327864d222e428466046178c7e1a1462385fd228230da26fcaed0b6a14bc02785a511c210a45e4839918ba31841ea8b8f167a2acc57c861714f229dc53d89831aa62d2c43f879d0f3e30445b7842b085a0f54186837f22363c8c67b8325222e348448781c1017e161c47684df2271185e1ea8b8f061a2274608876d10be410c62b81cb0f2e21fc5358e931306392c82845a5971e2cf457c830d075e23344648bfb08320f2c1bc8ecb136226bc4d68983133234947fe8e9707760ee4450825d9afa227c0e0816b057234120cccd531319013e0278b5d009e183c5c34195971a21c45ca404f832a2bb4297804f033244241ea825d0c2e1a4c34886470ca62d2c5328d25113e2b5c58a830d14ca265c1dc82b9077629ac4c190bd00f624446558973128242ec2d385a5023e0704858464784ba2da230bc8a114ee354c5a58653128616de4388c2a898f134c38e425da2120f5418684c711420974329822d0b1336fc5a5425d86fe097418690e722122a9c57790e4898f0dfc12e830d21ce0f5453c8a771306354c4cc90bd19ee3ff45a583bb0772070432b90ec83330f54186841903322fd43298b4b14d6260c5b2822d86fe37ca0ccc8d5033208b42c48b69162a2b5c5bb830d07aa2d2c535898314ca265c5368a411136131c30b85b70f3e0b84366881e8b6f0c345a58a65132e0f5421680cf0d22445c49e868b018e047c1df8a6b219e06cc2db89b88c2f0ca411a822f0d9a18044108c18898f0c341ea868b19ee0c947fe906b0da108b61ea830d06fe09741168aef0ca603345a584a99b7e0c9212ec605166108b6186837f21ce1a2c1ea822d169629ac5328983132e33dc1928ffd0da108b6186837f21ce226c34886570ca61b2c55391531859066621483d50e4641ec1168a6f141a2a840cc86451f322994692889d061a29ac4c190bd14de28344db8997083210ac216885304ba168c30086471372189c3288925095201647bf911684bb22744c18419085610b41868c2d0faa185a0cccf99045a29bc5068aa114ca349444e899714d6260c45d8419085610a421683d5061a131c02a8059038e42cc2c48b69018e18047e9911711f2246c0cc893d13c624244ad86d5023e008c2c983bf0f9e0b84407825d041208ea7e9c7d516ed16263298b68898f08b45378a0d15422994692889d061a0f545358983217a16245b48fd300ae033c19481c1039618042638925222d131e4f489bf0b4a26e426385c29fa7227418683d5130642f420c842b085a1804328c9250ca230622c4c6590b113e665778cf98c022baa550cb310ca6450a492c7d51831162632b86531f6e1f54616422d885610b41ea8b4b1e5a21fc32b86530c8a2a9c5988aef185a1e7c3cb85891f6e309c3ea889d14f229ec718892514823cdc42f88210ee6302c1168c2909c61cca391c42907aa0c341bf872314d629944c18d2514c60c9444e80cd178630b461383990f9e452c6144723861a0dfc873842b07aa2d2c43f86570ca6) (ReplayFast.packedGroup 6 0x3f5c5a88b0b158a197c69b8a7116960f5c86a8c510d32418232fcfd711362d4458583d50d8e197c5368a4114061a6488b8b51158a338c5bc911b0f3a306c2c5881894070c3419280bd18a2425c7f78c2e8cbf3ff45a88b0b158a0f541868b4b10fe3c843ce88f71f6e280c34c865f1fdf08b45bc4fd787aa0c341c0876b14d2295452d8a531aa6366c4cc8a411a4a2d2c43f83d7217a0c8c7ff8f210f3a07047eb83b90776227c887816b205e456459c4fd79e420c341ea90bd1136462c48584c912d6188485546fb94aa354c5a583d510fe15046cd83811e4226644b1842d08563edc34c90ad0df53ed66f58c829cf70c341ea8df38b820c926f5cb770c26306256ecf211243150448fc9131fad12de07583d5061a3fe43638921096e228453c8a771176260c6c38d5313322d2c43f83d707720eec3ca879d215204e418683d5217a0ebc67b832514d206fc0e08b5115ba330448588f713c225ac496871904be1d1c03a807905b639ec15a902f008a08fc32480431a6912de854842b07aa0c347da8d0d064a3ff405e84b714f229dc6c38d53133229a45a5887f16a218fc790879d0992192486544b7861a0f547da8325017a10ac214842d113a1f3c25b8b511bd629a47f78df314a912de3ea830d07aa0c9405e8cf7038234348808b0b222e306c5bc80cd017e446c61788e90f3a162c25b909710fe17246288a6f0c7e143c48f51018faa1f3c7fe830d1a1a10ac21483d50ed629a452a8a5b1aa635845a5887f1e421e74406890f1f6e433e4ad80331fed433632e865b1f6d4186326864f1f6d3fbe5a88b3114d219248964fd394ca26dc3134deb99ee07047fe8b511bd629a41048a551fa625627f3c99d14e13f4e18683d5064a354c4cc8b4b1e42418a7dac3d512fe34dc6928a7114be228444e8b4b10fe0f5c53487d518fa1e745628b0b16a23edc327887118a137ce6a991009bd7024404a8b510ed629a468c823e9a6b046c08b80d0920324042864d03811603f2490cc83160e2d341c08d03185a24844bf8d371a4a297c450889d10aa1d643058fd3219d24861ea830d1241340e1c083d5061a340c19280bd0b9218fc5a58c1914d61dbc78f4d03870234dc52f885516771dbc60c40eb81d63e82077c37b1be503ae7da830d1ff237ac07580ef161a2d546428c0708320f2c1bc916c81df340c46588671b2e03bc6cd89af201e24ce20c916a81df3f9c465830d1a6a1a6434d8fef20c245a42d180ef079629641168b7081df0c346868b2915d22ff40e5876122f20c9c4998cab222e033406380ef1ffe3e9c53c8b3b177d4186186906107960c9405e917ea0c32ff456a917e9fdf1a6c34c8ffd11960c344e7900f08320f2c8b58e97135e26b40e089991a4a0ee47ff889f0f9e097c57f8b4520c134d65fc9167083245ac4e789ad1a6a312a7f3c30d0d3e1a7434a8bf915ee2ce420c83cb06f245ac4d889af135a260c4cc8d251d2e0c947fe83bb1ffe070409a90cc9a07300c1bc83cb08322d34583830d10ce313c34c869b1fce25fc6cd89971a4a26bc1dc83bb113e118431282b905be25d465581b31a053f9e465885906f20f2c1868a5918d23f9c6168921845a2dda075c8d7124232147f78c6d039603ac62188d70d0a0c344b3885d17aa2dec1b18429232e457c1935197817a033461885e3232b17242e5866f232312b426a516f9956445c73d40eb8d2a314c34e869f11ae3fbc6368ac916aa2c34186896717aa10a41b3916f12fe32e469283491ffe03aa8b7c1cb061a0c9c05e9097186203345bd50978cc217227f7c967139e2f5463b842906ce425a490cfc511ae259c7cb8367061a235c4b38fef1f2e10a48b78685124225fc65c834901be21942f28c3c924321948ca45dd92421a82075ccab0bba03ac84f89749fdf235c6cb88d7139e1a141868fef14f238d48b7919108520d247bb80df03fa179461d519190ca235c4b38bce9fdf219446b8967179e32d46a887cf1fdd37ae6f59191190a426460351919f8a426480751758dd21bbc2b98308a1330de48ba4fe78ce23f9a6f5cfb51ff237ac84c8c6d0396235c186896717aa10a41b38b0914f2260c71a8327069202f406f8b7b019a03a46188c430b92172c7ba866f09a9426646b896717aa10a41b3909910b137ae8c888651bd629e44c18865061a465646b896718ce2f3c5ba81cb06ce0c9c05e80cd22fe30aa6f5c8d712ce37aa8c8d19310ca235c4b39190a327235c4e7519198e23f8c5e7518f913a1f3c63851738d5a1aa4833516da2da45aa7dacfb522e545e60e5830d1ffa41ac1938cc1018e45e484f8a1f12994636019803715f6072c11e518b812e025441047c18d0a1f044328abf982e181c61547c18ce21f0404d809f0dd51f064328abf0f813ffe21588d18fae227a3e0cfff11a21efe3df87c0a313421c0e58b40a30f05443774fff8ce23ffa7dacfb510ca460660b861316e93be62f88ef88d6b1ad48c05185805a00c455486710b9d1ad604d809f0d6a1bba8c1c5fb182d460604d809f0dd945fe33885c8a2fb090411e82af05d545ee2f88c2ca1630c341e990b0a2f3130c3cc9050a2ef3f146425175883245ac7f288a0a2e73074644861316f545c61c08379180945be34a9152a2db26c44d789ad130626646928ffd1d2e09761dd825d077145ae1e59002a2d32fd452c8c26a2cf)) (q (ReplayFast.packedGroup 6 0x12822a1c3d5061a354c4cc8b4b10fe0f5c4ce83bb0f3a04e469044c98a86132430a83d5061a18642b684c90c2a190c4bf861a8c872d2c32e83d70cb6244c4b983d50c920c344cb8d2519c60ee47ff86428c37132473d8b4a8c3301dc03980790d3241e2264c6150a86132230ac30d1c42343419f8d9b215626bc4994543952e0f545a08543168a273c3b988d7165224cc4d889af1306354c67b887f0ba706fc66e45438eaa1f3c7a4918a89930f5418686c70992150c2b6ca6b14ca29c44c18e35132e34944818cf71ffa0ee41dd8fff126607040b5825f12e601ec01a83492151150e1ea8b4b21ee26744848aee89931a646be8d8d21ed08be00680c3045e150c44d8419085610a442983d5061a1b1c85590a9094e15b45358a6d14ca260c52089971a4a08b48358cf7064a3ff40e085d320ea1e747db86990991174e215842d150e445c48b8fb713ea162c30c869520c515b620c8429169619242b68419180221c45fc456d91ae186c4b39160845f08bc2a1c419085212861bf856c845f003420c842b085210b4061885307aa0c3436390ab2152129c12e822f14d629b44c18a4119ee0c940e080bd212e174c30d86990d2a445c48b89f50ada446c3ce80bf11d2143c2d789b90c2a12842c585428c372fe430bc65f178d174e7fe8cf711363c84115879d0a7241d2117c4290832097425390a9215610ac34283d5061a1b1c5a5887f07ae18fc3ce822b0262193c790813912fe265c1df822f0d3a445c4b6825f0366174c4ba456d96ca235c852425d97ea197c5e1422f845e08ee2e485e5046b02d406d422fa2aa30d2115cd210d323eda061c00d1fae2d345608b0701863ed41ea830d04560f541868b4b10fe196c32e8d131226330451787a514c625fc4cb8d2507720eec44f8d7d02d60ae465540c39f6a2d3458383d5061a1b1c061822b94d629944c189971a4a33dc7fe825c818730b45a68ac107aa2d2c48490f6801b0f5418686c71fde426406188a114f229dc53d89831c62354c4cc8a41217a2d2c43f83d707720eec3ca879d0f2e04e411a88f712263304485822b128225cc4f08367215208bc324823b0ada097c81a80750fae0ad44dc811f001a25143aa873322de1414022456d930607040d983290b7626e211dc07700f2458c08f422fa1320d9c8548139046a242c718830d0d8e15b469087550f9e42cc117423580d601b40378b29094e2d0446b8fe3139e407a115c983061a0f541928cf7038206fc09c90bd11761b1c47b8913198224b44b989e104be01d403c87d705b60ad481786491a6a08ac3a38821047e010c022422b8e32216446b8bfc81873fbc84c8429094e030a086c7971045030e7f78429213242a411580c314ca349444e87d5061a0f545358983217a3a4c215842d195604340e587610f2e1944383410d84562994692889d0f9e043484c856c81872994692889d0faa1f3c5368a41021a0dfc2158429085a42641ea856d0ec21e5c56b80c3012e025441140c394d63a4c3b081cb0e0e1bcc425905113060c3419490bd14ca26dc4cb8a6d148232ac061892913a63e0469a853d224d030e749876103961c1c37986f520a2260c1868329217a22ec655891b137e427c4ad80c30412435c02c82e1098a208c285823a845704341b1842b085242641ea830d169621fc1eb879d0f2e42a485584a70456193c830891312161f544b9889d1e6e15b453c8a771c622664859825f077e08be08d862311ca1bdc4dc422ba13210a41ea887f0f2e129c85590a90f3a0f5c5a5810d085610b411a865d219a185c47b8913128225cc3ea889d14f6290453b899914f238c41b19099061a3cdc2b690b304be0efc08f80c7065208ac11787330aba208211ad099094e42ac8548363061a1b1c690814302723cdc2b687cf113a29e453b89831c62266419490b3077e08d4682456d86fe0d8c2b69038846b08bc0e0823506fe214c18686c70faa227453b8a7b133229041df882104be161c4b989db0c3515b642f88d7206d04362158429085a42641ea830d215242ac253810d14d629944c18997136e349467b83251ffa22740e087d5195625b412f83bf026a0294660906311d219347fa8a00894f2ca432f8b20821b0f5443f879d16960f5c84c8429215642a4215830d214e3edc47b890f12261f54496895b12e6227453c8a7714f622ec4c1899919ee0c9426481c1140a192447680d10b5e14444dc84a70dee15b41048815102e043411f50ab9532197c54f50a995d2197c57150a7885610a4216830d1e4204e44c2897f1ac2265c69283bf113a1f3c3ea880d1012429c12f897312de433c03d50a7838206ac11c4fef87aa0c345608b4d1fae228453c8a771aa626645a5887f22320eec7f78fb586f20d9c7da4fef827215044898a2f1306298c3d24fd7885210647dacbd11806197e46b8966896f03ac7fc84b71f6a3f5c853865f1f6a3f5c5a88b0b158a0f541868fef0d321a6c4ce8a6b14ca260c4cb8d2519ee3ff41dc8fff038234124cec69b0d320f541868b4b07ae1884326864f077633044ce8cab14fe3ffa7f7cfb51fae2d445858ac507aa0c346288fef14d629944c18ce3064a30bc05e90969fdf3ed47eb8b5116162b141ea830d0d8e43dc671897f1fdd338e1ea830d132e34941dd8fff1afa05ac85b465f9f6a3f5c853865e94071e5c40c465f9f6a) (ReplayFast.packedGroup 6 0xc3469289750c8617f46208af318762cd442a86f70df623a44b291168c87306c30ac5ff181908be46c86b501e219cc117456d985e09763098c0a8457236435a83d5061a425c2e4863f0ce619bc5a580f100d229ac53282fd1b0e265c692849505521b8c12d8849108a0efc3a387cd10aa22743128c50805f030c7fc802f0456234c2148daa845718542b6841904560f244698429230a369412e86431d362ffc7d3885906fe1df45fe81cb1d2e261450f90fd0ca312d42e3464391a61ad469985990dde11fc42e456d883210a42b6861591a610641868da50c2a3a6c5ff8fa710b20dfc066877d17fa2fcc0e584c10c370c9c30ccd2b21f91856469842912ce3e5a2b6c8d30d6a461412e917f0ce2225c6c8885902a214be41a86ee896f134473a422b8ce219d4332805d155234cc5fa40eb8d2a30e2017c0c31ff208ac89580eb0c162dec1c083c90c16258c0178b7088071664377402f91220c341c0841910ca300446786b5080621543a3802f1a6616646e184830ddd100e46787b50d6a0f2452a8a531b36349419181bf0e3a00c469985990dca1bbc34284831ce62272075c38101d6258c3058b7b16e20c341c084190826219460088cf0f6a225c35a85b508061d1c42a8a551b360c8c0df871d0062377430c84ad0c0e17c434285e3181903ae07583b38c162dea117c8d9045e03c2075c807085210ac20c83d101d60eca117c19f045d03ae1c0830d0dfa072c3b2885514aa296c5298a1b1b3635846868327231a031c2de88eb13b225644bc86f50de203aa1d9c8cf0d6a0ecc7dc88650832300446787c08807233c3da8897005e19dc17e84950dc621221d9c38107662154305874716e2106420987b5005e18645b243b3919e0ecc20c841314aa275c25b863f0cca14bc62487b5080514be2d1862888072fe4558861884571064214841301863fe41158ac716a632246178bd3180a233c33885c90a5e34cc20185990dde11fc11a835a8a5f233c44b852f1b2108ae0618ff9045640943428419061a18542b685430702233c33891850d6a1b942cc85c91a6602f45f99131064918561e4856d8d0a150c4678671230a45fc35a86e91b8a225a115c38101860c347fc822b16aa2cc4467867110ce2ce42b68963168218543da88968adb0e0418683c90766225c3da8b4103961d94815840194aa2152115c381083210a420980c31ff208ac4b1856d18622ccc5548bc317ea309c46787b510ca18642008d330cee166437786e508fe120c1ac8dc3108a1cdc16885811009186646788970cee0bf424a86e3108a21243e68747151515b61c080c3061a3fe42b686150a87150c5bd4615919e19c48c286b5111e41342e48a79017a055c44e83250f9a34dc52f88550e8e210441f829f0b3201a22b6c38112c615b45bd86710c2915b61c089630c2615b22a1c613183914ce17e884484570e0420c8413061a0f2429985430456361c42a876f0eca15b46054615919e225c3da8b708adb30744678671112e1ed4609454387022b245538d0d119e19c469b889714be1ed442a8765156914ce5428ad3161a2bbc57488cf0ce2225c6c885c90a5f0544117c49510721bba115c381045621543b7819484570f241158b6914f222744ff83b307a20f4c1c0830d14aa366c117852f222e3edc49485330b6216bc068907111d114be1c085650c5618fc2978b7b119e12de44b87b51f7108be115915316f508ae30981959f923072075c20905d608e2061cff901d600345cb80c3032906ce86c83b8832b2b6c5488b1907aa0c340d9822b173206544508fff113e35f43e78b95172608bc5358a651306265c1dc83bb02d6244403d8cab128225cc86c8cf7065242c41b180c7023e168c4dc909f22962e420caca771aa62d2c3248194845706cc56d8b1907aa0c3411584b714d629944c18d87132e34941dc83bb1ffe35f42b644b795b62a4458c83d5061a2d2c1eb865b0cba330425b898321d237ca25bc99b14f20eec7ff8d7d02d632aa250ccd9064908ae0d98a9116320f5418688a114f229dc4c18d871aa626645a583d70772196c32e891312aa12820d9cadb15222c641ea830d0d8e08ac5cc81b30a8629dc7ff8d7d172a08bc5358a651306265c1dc83bb02d6244403d892d12e6436467b832906c6029409a80d110ba0dec46b8b84845f2b6c5488b19133a12da0d9ca9116320f5418688a114f229dc4c18d5313322d2c43f83d707720eec09c879d0f2e348447b89130c4624b44aa89b90366074467b8329021e34d2115cadb15222c641ea830d0d8e08ac4508fff113e35f42a18a55045e29ac5328983132e0ee41dd856d82d6246c4a984a1a1d2328419181a705020742117c3d510fe2024874885484570f541868a7914ee260c6a98999169621fc1eb83b907761e743cb813911ee244c690892d12aa188c4dc81b303a20c8c19483831a69030e214841917022e1432f8b9901862e5c874822b0c162d72115c4a115b62a4458c83d50d8e2d2c43f83d70f3a08ac7908d3714be08ba061cb99172e43a406141a983520742264cb8b0bf62e1a25bc8711719030e06184a194d6361c117c8550ed22e1a061cadb15222c641ea830d169621fc1eb87950f2e2e44061889d14f2260c6c3832310aa06fc88540c38f3a1f544048fb710aa3364790400d81d63fe425b800d018608bc264837906ce))) (q (q (ReplayFast.packedGroup 6 0x215286ac19d0dcd433e1c98338a1930aec86450cd835a069419150c9855e118285ec95b12f542de0518cbea15b03a41a650ab8c922202854c8c91b49362653c8d88a14f0b947fdc58f10410f6e1ed8ffaa14b0f6c1919079850e118283ac281197d41c64a981d0a0cb159c3965063935e354c6fa4f9390a207f47c9505b92b6081a826c63f0dd140e61ef841f06160d9453c8a7f130638d44818323068e08a481b4aa58c921a548838df4951f2a94547503787be1182817c1c7219137f61b284151bf93a964508d7d0bb92aa63c183a4954b3a945528aa8a05712a443f4ffd843e1d127f7c63f11013f8e2b2862e886310c41a4816f11413f5e3d090511f7314f443e4fb5814a04727c0c3e521e93d2621880e506913d1632d887c9e6f07d412f4e7b867211ac19d499f93260d2a1f4c8f7133e0fa26b4c1fd06ea35a45344e75885a3c92739c467027a118272ec2dd1e52206a720c1cd07b60c8a716c42f1e52227a710c41f068d336e3b281cb19b621526f9c7430fda087a552c6091549374e37986f511c913fe27f872c9b930b9411c4dc58f9e3baa6e1c1890dcd36ae1728a509acf235c6ce4d13819e130c25e8cbe9a0b25d45324ceb8f661ec40344ce380ca018c3e44cd989d213ac6564407880a101c0344ccd932621425a9c5fd16f92d162f98b7c95bb33344c64ad386161d243788de1146a07f450c83df19ea32e4397834b158f0d1c0b689a695630f3c5254a8583ca1c62511c2e50ed62082502c3df06f2072c4ce4a01883e0c2c7168cb093eb011483289e093b70f8c0c88468933b3a4c4c189818e0e258e426832282f705ec023467d83ca1ecc3d883350672055c03445d583e639622dfc3e50f4621fa29bc6f5061e2762282c7970de21d243e7867d113a14143968d6b1cba289471880290a7a286c6a98a3f19e221fc8c58819028a0a3402d8a870d96278c28480448a0b1f3c33e889d0e921bc43cb85050ace14dc51f8a3d1d26354c382887d093a16fc4e185d509d916fe29e89bf0b7e13124a2c39506b124ce01c89448a6f1f3c33e889d0ace141401c889f126605c43a486f10f2e462c40c891711f2277c4e385370e0a287c536887d0a721b2c02245378ace127429b84ed0d1e011233ec7cf0e921bc43cb8a7914ee29ec7498e311aa6290467887051a3636dc720887d10fe462c40d828d034a14f415781451982244c4bc895505ce32c40e745058f9e1d2437887970a0a227453c8a7b1d2629047a287048a0b1f3c33e87cf0e921e5c4b185051031258e01c87cf0e921bc43cb8a3f147a28ec7498d531a4a33c43828d1b10fa21fc44f828d097e051449989459982242233ec7490de21e5c8c58a3f147a3a4c6a987050cfa21f425a8b310c7e171a499c7cf0e921e5c15d82b11b6e288c40d492182fa03ea484c56711d705c4655488f817e0c44192483987be0dec4c18e9306560c8c06480bf109a0c3c38387090f421e8c25c8cbe8c87235486e450f8b92172c0ad8d6689573dbc675422b8eca2152017c015002e00f2016c02d005e0f54115402d805a2de40168891070200b40178b69095629ac6c3850e89570e042558d3714be143e2b68b6689572d2c1ea863f070243c2016c83901863fe41d7802f10f200b420488d90d6a0dfc1ea830d0c862b145638b0b16a230bc60d888f14d629944c18d251bfe33dc7fe8325037e070405e80bf212e31442e485cb0ce612d4078905918ea233c88b8fb711d216bc28784e10dee12aa467c69912c9223e6178c1b111e1992321c37f01863fe41d7802f10f200b420488d90d6a0f5418686130bfe2a946058c0d111e29ac4c18d87209a33dc3218673037e416a447c3d510f20ebc5a5887f0c7e1e542e485c702ae036c20780b5054617942f390590d5222ba016c02d111e2de4448c60716cd223e01688398c1620563048c1a8f830e044b146fb8fc21cfa016c02f07aa10640618807005a45c45948c05153e258c5f9856d14aa354c6cd8b4b10fe3ff456e402d805e0f54016822b8df62dc4115896316f11bee061802f083210ac40386fb06fe0f54186898512fe34dc6b0899714e2297c5a5887f0a821f045628b51183631ac02181cb0ece1e8c11e824121da25dc4bc896b198204e48a183be8f830f544b1856d18251bee1bf8a6318d6184c609402d805e00b45b48b6704562de42b68a551aa6366c882456d8ede2152115c38116f100c618683d5209500b6017837f045600b40188ac71552173c31f8dd3131e2d2a115c56d1ff2030c46c802f045634dc5388b4b0c7e0f5443f879514be0dfc37e8807075e205402186650b92171c88e84cf09a21bec3e0874710aa26045628b5118a2193c49047c180860f5469b8a7110fe1e545a5837f0dfa201c38c8a4d0c262b145a88c510c9e24844c08c7d0f821d6c63a47c19b5e14943e048158c8612dc82c8771149a1c5c26785c9223a205237dc6a30df6165c37248178b2e372240ac8791836190c2ff8c0d1b5e1bec29288770f831f843c946fb8d4619de4388e990c7919d62f3857d115d199630986648c87306c60a822f8eb22152115cff90186236435a837f005e0f54209830d0d8e33dc85e8ffd064a06fc0e080bd017e15b4115822f20b217242e5863f0ce619bc5a5806914ca0bf424a86db0dc61c6442287470c86178c2bf88ae8ccb17f4620464386fe) (ReplayFast.packedGroup 6 0x2daa833c05d20cd00b618e802c801b089c00640c39132030a027c31d009d47d61b791f4a1371dcc84d47fd80ba052c03447fb8ff602343fe49f5812e27d2016c2270059003644c800c997f009c65f4d698eb235a266cc03919b1030e18e80c2809f22640275015806e4052500c3651401336e1c08cdaa03f2ae480f515986f245621edc37907b512de3db84b69ecf1dbc7b34a438e9e290a8dac7ed236923ae04b88ea921300e44844aa1850a2a8284ac2c9212902062bb8080a32f06e48cb4921817224824f9c05d002a004c00b89f2a2c302e48b0524580ba004c00b801514e936a602e8da8a0cf0054833524388523dda920c01903be3aea726c3df06ca393291fc88d11c148f606d85c8a47723046ce523986460cac18880d0a46f02fc193407d91a201f291ac043070a0902919c01901b548c675d91ef00324742917c77d1a9548b61ea902aa45703341b48324a4530f3c6d55227883e33a46c152258d222592911c3d510fd48861ce8334a43f172405a85e4a43b107c8d24d3b83e634ea90dc7330616267e4cf8a2ca4330f3c8fc91fba1ae36aa695c367039641446958e96a3e306e40f54a0587be28148f1ca6b10fd262650f8988a38b08341ac49819436366c4c04ad38f2e2b4a79fc46308d20ac41744e878742217272ac30b0695392645c88589c5f25fc65c8f769baf1bd40d287069b1f47143ef4b3f88823792597c7db113e0aec58d405d965e01747248b3e99ab0d2c6c7823c99370c2c79f4b5b9b3a036a5abc01b01b52d3e72b889e968f1e0c42f4b438ca621f2599c0fd23a12cae4ac8208964f366c195428985120ba2591c0f701752c6e378872e962f0f240df83348d6b06dc0f5422b870e08aa083c79b1215027e20f86f10e9e07f4766872e813707f451340998d16360a040c4b109f501fe3c18d2c80fb1f5c410405d80ba2cba030c79519a9017602e8e8680bf04fc231405d9c5e2d5c5958e55164e0f3c35a805d23f62ccc04f809b117e1b9c5ad86850832172404c8b2316120c4c53c8a7f1c6a240c02f8b170692041c231405f9646116c03f807d00be02040308c9b06ca27ea04cce55164e2cac35a88bf16b6106404d805d013e1b9c34288d3169e38bc5ab83cf16862c5c58d809905ca47c25a1c6b511a62d3c6eb839b168e3c545a1409981320dbc5914b43a3c62d0a90bc3df06160c92595c6b51656235c74352158c9e19346605213808638a202ed1fb1666198402e521187c6483e32e8880a41b0dc41a64a8f85ba2a3a905c79f05c6206a904c1f32349481e35586e6963f1dcc42d409d86de03341ef830b15ba47d204cc09d01320d8c1c2837b16362c7c6eb8b470a0a2d0c0f2878104b148163eb842f113d480e066832aa4030e5c77151ff8fb6227a8fec76d1adf010c1c28d6ea3f72c5c3048b2ea3f30f3c43f51f787c211822afc55f0ad620628fac41f19a135d620c8d7499471dd465151f385ca11a28f8d1d5114147be19c80b51d7547b6145846084970d84125835aa3d7062c23151e993c2164a654c7971951479e324887ca3cb435c23151e3919622fc5ab850516b547861b38a34a3bf27648eec98d19a13e1e2d48f87224d476e384884d064d47661e78bbca3af0bfc4204def8ece072c6f78a58a3ab29fc8e9c90308c147461ae910106b5473e0ac8ddd222b006c06e4a51882a0c4c52891150771471e19c833502ae471a8e6c33523970fcc1fa8068a3930ce419a87190e36055c2aa91c7854e01a28e2c8f91471234615888d0a3871dec69651c190fa22043ce83d9121546fe38187a4a37b0b4c22c808b100146ee2ab815b00d13e7e2d78f9e829318f443a8175029204aa7c1c62f0c4e05a409c8f82a373225c2e68715067546de749898312c61c228dac7792367084c39f4e0d8f4238328d8c8d505fa12428d7c8c11ab51b3e36786c911011b3e53889030d9d46b644f8d7d22160acc6554eaf980e2fbc7578bd4a35700a4013870ca3531c0c4b151a781ae036409649f9962e005400b801313f146961858365068d468e0ab80daa34342e41a3834903fa03a45b950b9987642e45ef4a8f85c6330a255ca8f0955101e5478406a2e72a3c8b9402f951e00ba3dfca8f0f7d33ae5478cea8cfb2a3c33e450f951e143a844ca8f2111419e5479066a1172a3c8454085951e0212041ca8f010500f6547803c810f2a3c043403f951e00fa7abca8f1ead0106547804094eb2a3c53a4ec1951e3b02078ca8f01e13cc65478f309d772a3c75d4d91951e3642699ca8f1a65339e5478ce699932a3c6644069951e01a2569c36715a5467e2aa84d4a33b1a5444e519b8a8e14928ccc14d0255465e14b8272a30b054424a517983d60cd2761c36b06163b0c42a48e7873a239a475c55f11d545be19b833b074207aa443c3df110d32fe0e481c3197d45b61cb84371dc545a60e2830f064d0d7e1cb835e9def0e6c77b51678f0633f22c4c58919ed458e34a8a72a2c305f407e515f8ef236ca0b9c8cb10b1051e08c841702e5032e0c880cb028d45661e5830d1469454e34d88a0a28703e41b0401f8a0a007a898c4b90de61c22896c597107d44ae2118cc2a24f1a54450511b8dee1be4476510b82c605944505107858a0c12882c0470dd944061678220a1ef0b4411050f185ca0f7c77550ed85ca4376230887f21af354c4d74f359e6a)) (q (ReplayFast.packedGroup 6 0x4e063ba873e9f47045c7d1536982c6331298ac8b7262a0d849a29332916b1aec35c88b51162491410e836126d217847ad537f80260874952537d9fce0eea9bdc8270e314de6015824ea6ef065c1ef8cb31e7d4dd62e58ac301b54dce36c85c6a6e34ad42e4932501b54dbe6aa91f89167450c9b4844b11664cdc3a2536d85e6093a9b5c4f500814c5607c9314a6d3450c1b092a5262a4d8401e48918c1622428a1c44d22854d9e1ef8462a6cb0eb41ae535189ee10fc21e9350a6c71e5c43e536189ea1d129afc6ef0d520c229adc215072e1de49ad535d86121bba9add24d24014d661628844941f004c00b8a0ea69b086c70d87450b024d6476c818524aa4d347ae81df0f194d662c0818705a600529abd07905be09029aac2f904ed4d4e21f8da9072210f492a835ca6a3005499b534f8fea1fcc92a534d8fd61fb492a534b90d630029a4c953121d4d1e6b0823ea68b1aec07c873b0bd54d0e0788842a68321ac626533f8fd2231445b51d3a3a629c299ec3931dc54cee0c58cc2a6730b94775533789ea13dc0098040a66b086c00a87f71e95285600b8013002a28526e3c3931b8d4cce10e90890bd54cc63f7924aa65f0ff40d152f9879e430c97c89aea65b095c12a829d06094cae1c9924ea6534ca40ac92b501b94ca699280dd264f01a426885c6a64b01940a89320a6471034032815302b64c8618486e69d773aec06e806303d54c7e6a98f04a63b0a74181531ba56a172298cc1df06714c5e10e844b06b14c563fb87f924a94c4e0f391c70e39255e0d282b50502255a988c2c306054c3e1fe83fb00d144361ef90c908c20c8c852822912af081c4ab81d0a16f107c39386f7216d41361ef89b114d629e481b8463196237d414591ad027e44320c4c3df136229ac2318df503124132986c4611b420c8a985c39b10bd4c261c991c6a60f4c1c5b2837116c14c1e1c48377177d4c165ba8389180105ee377817b0dc94c0e106803ea16f0f7c1b2830b113e29e453b8a7f130638d46a98903068e0d246fa8cb1214a0c9486681430a8242da980c215167d4bfe14c8276a5fb30ec61c85051f654bee6a98d62a5f3354c68f50bb85ca42ea97bc1d706694bd652c86f11abd3f2e39f8fcb0e854bce46b885ca42b077c38e506194aa294c6a98d251ffe485483087d50d322272830c42d07ae418448b91c0a42b294c6928fff14aa354c1eb88a11afa1a6c48b8cab242a4702978c64f198506ae20a81aa84e309c400a52ef811a3d7427c8744a5db086c106878aa5d71b9c41dc83b0dd14ba62cb86e687f30fc41f7806887ef0fe41fb8068a5cf0eac19a52e5886e0d626f8c89f1afa37c28f6c29123d941e61469078a5c70db418a81f51c414b869708b910eb23192970c74b0eca2e4a8ddcc6d0eca2e6a02ec05d2375471e02e91c6a39b01748e651c980ba4722255c05d0955101e02e8406a2e701748b9402f80ba00ba3dfc05d0f7d33ae02e8cea8cfb017433e450f80ba143a844c05d2111422e02e908a802b017400a401380ba004a00bc05d002d3b0602e8ec081e301740784de380ba378a798c05d1e61376e02e8dda9b2301746c84d3380ba34ca2c8c05d0b21339e02e8ce6805701740154ce180ba3382034c05d00d14b7e14883e8a5bb1d2c0e68cf105220c8a96dc6f10e961c1296cc05d0cda19a403452d786fa329296ac37b111d4b4e152833aa5a315f42c08e1c87b723a4660830f07b54b3e02e8ec10f8d4b3602e81e5150a1c6c2aa91c6a59717c462252c9990e107c60152c799ea32e4955884d06954b165e481fd18b106ae1b881aaa5871ba4376854f061106ae0d58854a39701748e552c1a2224afe86b91f8a49b01741ae8743249a1cfa95ecee710314a3e94790c2a577179495cc0b501f536b66d690fca56f0b4410f52b580ba19bc3398068a5672294958ce3316354abe3028b629357017400a8013002e26aa956c5f517594aae0fe875b0e613d3e1d18f4ea55315dc2588524a54f1dec39f52a581ee0d82951c1d91eb94a86044808d09f24a7e00d80fca4bf05f492f48378dd220dc373529d82a2011a94dc7710e7d4a660a886e6a52f0ddc5cf49fb830e27ea94ac8d923ad255e4ab894ea5270f8417184609a2f25ac48541ab94be240c5298cb914aa26646a983cf0626358c8fc83d71eee0eec1dc85410272242c86481ab1a2d3ed6316862702d63ed2948c0f501054a3e86b8d62a51b29dc65a528b88520c4c1a7528986121b92943c19d0dd14a167fc8ba0a50714145da528180ba1b740cf8f31108949fe1088de4815f02bc08e527d9cf236348fc527b841e09526b5c4c11ad549e610e873ea4ef15f46d4527591ae2eb20d8c1b104bd49ce34f88a102da177a4fdc6a513f549c68fc926f9b1a4522936cd25136e228444e8627057e15946f8526b843a0e641ac5269898213946b5c74d1ad5499e5d08313173d381e1b28e06a4cb341443e4ad397d62f945c18be7164a2ef45728ad2a4c72f940e58b82959f2b3c5c0526197d61e5c5f2525f817204aa92ecba3173e2d7c5d0925b86de105486152598e9a1d2460c525797ba03345b1525580ba004c01752538de21cb43a78749172d49464a18c250c92311a927c21106b145ae52c8da122d52b7656e8cd09423017400a801700262842926c18319c1492e1689066a49303e42f252478c0a) (ReplayFast.packedGroup 6 0x517645792b90bcd516e1b58bcea8b31de42e48745095a010406b93e6a8af4f44205867708e610f4a2b9450a86b10f43599434a8af5154a298a9ca8ab1acc00b80131ead514e46a8966a8a319dc2e493af210618f2a27c5e50bc64954a24c0f709e201029e8c86d081619dc20984b50e8e1154228808d05a60b3ca20868527a25124351943b289e1d1474e941b0b92340406b80fca89f0234a1d87450f09512604688e10d8651243c28787289b0e6c42e544991c251246d1877b27cd512e5f5922d176951263a386850e8a17841ae944586c64ea29e8c67710da1154a20868508a2104c25a8747288651143c1877711a6368c9e89430a88b102c33b886d08aa5104209845128861a8c34282cf2889511e9d79096a88b1d1c9d483630b920d7405a80fca887305c7f8cff118b5505ea0b91488cef022c33b544188160234044943f9d3250e6a1c863ca87b1d14a1dc4ad09f150e69d785c8a86f3adca0e540f8a9a166a205c87508154f5e35294349ffb07b41544c9d8ef63ff2649cc9317a60d946024c93992632729e9c5f10c0e30329d4cc81114229e4236cd8710aa31f2205c867081605fc549440ba81e21b4205863d030e115422c847327520e643429427082612d43a384d709b6005c03386a50b0211b46408c7f248e22843bd8a7914ee07ac7498d5327ae50741e48335250911b61cc84130e8e23543c18777108a07ac236833527a54ea60c393a9286b005c504c013141150ce23b9432a75f02dc9d7542f817203f2a07d42f281d50ce23a86eea48f3a7464088a114f229dc7498d5318fe2b84923541d95c221faa07c747096a219c436941d059e0b4c3a28e9d0112102c2098a930c7a1a14a07543190da3202a17d42910ce0b4c43682c5284e11cc3c1884509b62354469885700ce507c0f58335285b3fe47518bdca85714146415429957e31f2549c4d709b6006c54954278a9a136aa12c2c505a64c3c238854d1089508e0a486e6a84347bc1ae541f80ca019c206541d895a135a239c87508e5506e63f8ae11902228453c8a771d26354c382887f28332ff41ef8baea7fb076c15453fba7fa294a9e4c8a118fa29e46c38f7a88e711cc33b8015059636a49e48713037919de0c3817f0ced4f2643893c8a7ef0b945fe53f3887a0d4c470885ca7934fec04482cf059606f400c84731d324fcc9fb886d096a4f229f9d3f30c79505e7f29122a82b307c2fd8c44a7ef11cc74c886d05a6022400e8019082612d43a384d500ca4fdc09581bf0c7a219c3428f5b09f21a8c5768777190250349db541395c21c3443f8be507aa2ebaa08c26f0379503e6408c67114229e47498705281b2b8463f540b988217cc5bc5409a60e2152a03c50518f5501646e86e4a8072e746458bbb07022e7463c8c8b197a2f5a9fdc47327f5500646c8844a7ff34944509395a72a30ca9e4c1bf08261d1c3428e9d279228649fecd25114232029fdc01d09ae134c389854727ef4fdc9fcc18702fe18f29fbc0151b520b2c0de53f5889a112c00a53f3a75e17229f7d35527ab3fe45f88be517ce14145f553af829604aa239c08b10ea0234436845908aa4f54239871309a24f8c96893af0d4a21c49f793f18f024f9a9f7d2ed0efe4f9a9d7c8710116023422c92d108aa00649d792ed27871e0432f93e6a5db00ac97653af811a022c22a877f27ce165c46c86eb029211e42bd8844a6ab3fe45f752ed8f164bb41cb81bd26aa093a968c08d01160064438821b037a4b4413b8063025618f42bb857b1c3911ce0458875011a21b422c8455003a006425a874709aa01942a3854d025618f443888670d0a1acc352858125a24ebc9e1847311aa21729e9cff917422fc493193d2a7db0c3447753d795c2488c5c1905117c934ae1ea8d2aa7ab00749eb871327aa145c263447d8dca11f437353eb985631f49f4c5f118794f7e5f58c03176a31747ce8b76a7b330b42d08c3ea58b4b145c753d5a7ae1c4c43a808d01160074436845908aa4f54263839927be1a9443888670f024f6419a93e79ff22fa29f2c5a118794f8e98793e187220cd29edc01d09a64bb49ed53df81164f7600e80190c7a04ac03284d2a7b706f40338276a7ab21d400e84d3011600649ea53d9a4824e62808d01118c14f5e00e84d6a48f1c1443e9247184d4f56032812b275218f29e9d3d31d3a3a4c9e453d394f222829e8c8a114f24f3e7498c67279b3a749e5c7091766072c5ca4f7b9ef62152239c47708e621129e4c70918cd4f1e18088df10894f163a393c3a31e31fa9e0c3a125ed463e74e8ae118f632049da918ea77f0e8419a53aba77a14149d58c38a77b31643478c3aa777321c61f868f18b94ee67f290ba9d3b3a7463353b7914229e474993aca76b29e49d9ce9327454ec6620868f18bd4ebe2fb8c7ca75b1c3463353ab8d1e315a9d4c6b30d4a323a923c65318ad334e6698c37248e30829d3cbf50c162d929d2c73903794e8e3828c66a74314e469049e5a53a1b9a00fc01f13c94e7e18486e70a4e05229cec66d0b914e6e63b864918954e660328067081d4e5e0e583790479348e3a58b1b1a4621529cac6030be2318c3518c44884b10942138caaa7271ab43548a0f802a283a201c8d908054e462a685530ddd4e3e179938d887a125a9c5c54d06114e263bf92cca70f0c6c4ba538581ea17aa9c1c1d919c9))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e1c470944c96671e0c422885716654ffe09593fb8aa613529f4cc5b0d1e30f222cc08d08b14ece5f78bd5180e31dc6428a4b17354d964668966942704ac2a984da94134fa461549fb9d6e22024eecc7f281a3a7443e93b314d504ae438812a91cf472c19d447d98d6322c644942b18e911ce5e5837716e104ae43a812a86434334886412b82564d94190871308e621b447384cf09a211f43be877313ba116404680851d320c2427d943913f61b0c46b943310b927ee2e480b50bcd2776a0193c288fb0c8447384d1099e21b409593650e2611cc209874713ba11f422c82cf058a021472389fb0d0a4fec5098c7d10aa0d8c9bc49fb864204ac473847310da4d944fd847d899e4d9421e847d28ca2a743528a0888fb10f49b2944f08fa2a7277ccc710f9e31ea4eec32111ce1344267886d02564d94389847308261d1c3bf877113ba116404293ff0d0a3be4723d30f1c8d4ffe9b289fb88b20234a1f49dd90da0c843bf88e709a2133c09593650e2611cc2098747087a4ffc3429403284a228453c8d8728ca31f442a8a9d0d4a27ec009838113b950965f88a0f0d4a3fe2a01c39109560cd29ffc86d06421dfc473812b26ca1c4ca33847d27cd239e436812b06421c4c473877d0f0239f41cf833508e236729e4cc81114229dc6a98c5b18fe22047bdc653185539f66f68c8094273deca3148e790da284c095832108e6104c73e868511ce1d1c5d98c81114229e46c38c7d28b6215277cd3c91df1239e2398321025621b45098e7d26ca116404682cf05a6500c9ff82c5059e1e2c01588e6a7ff21b49b28a1308b204ac190871308261d1ca1293ff0669500e3a284ad09f217846cc8aec9cfb4d9422c808d1d320b3c16987130c7a4ebc73d8e7d27d64f4e45785e291df31f47bd8a5513322ecc74f8be911de31fa77ccbf117ae0c4ca014e7d9df21d1473e936a942704ac21e886d26ca0c843898a130efa1dcc3c0946d27a651c4a3793f0a8e30e6491853d387321c4c31e93af06724f0a509c12b087a4d9423993d328ca31f464786a5002e004c50a85f1142551be35289fb141e030c4d5546990024912a32c43d28a94f4ea3293ea9df74f4c77d4ef98ee21dd477c9420a8af515c5f74ef998fa3be4a225421a84230caa32d365025611cc21e9465289251a2a36c547095e134aa24c5e52892178aa35cbe70f9e2faaa34d255115e17aaa33d3e30722151c19c93af0c7951969b293370bc5518e5f68c8b01862eda85ccbc521722e2aa30d30f067504ae433936510da115423982c505960c84389812b099e134404293f38b924e5606b80d508120aa4034412b82564d94436845506424e543be878127e65102a2ecbef191a515e0618bb8a8a330aca109445288f17bc60b544597be030c5d454419856305c2f78c3ca843307c2f78c44a7e70b3c22886a327e634049db539582561a1443684130e8e4e54a108c8118fa228453c8d8710aa2ecca1ad3d306fa2fd2a10d39510da04ac1908c7f0d464d9422a808d058a0b3c38984130e8e5084015824f1ff22ecc5ec8bed06fa50d2a10c45106a65082a1acd0f1ff22ecc42a8a9b15ca2c945ec8d87209950861d68775115e179a9cac86d025650841904a738d0a4e549e98bdd17ea29cc5c452cba59630caa10d36508aa0b3c228871308261d1ca1093ff86c64ffaa09c0d301754ffe3428c7d10aa4ffc529412ba6ca21b422a808d1d3218f443393af0b9204aa9e8c5fd16c54f165ef85ff16c54d960458e9927f104ae436845106421c4c239841308aa02341678e990c7a044c9d7812b003602e41ae9365098e34049f888570a9a1b929b2c3630e261d1c9b2833b283e134a9b2cc8118fa215452a8d87133230045d9932115362b94592904d17dd4c8618683cb077504ae22a808d1d3218f49d78713010a052409584ad099a053419d85e326ca1df499093f0a6cb11540468c7d26ca237418486eb0bed4d9622a82cf08a21dfca179364a76f343c6f6cbb301862fa2687cff917e119de6878a9a88170234227432190ea219c205867708e6104c43693d11bda4f1422c91bd011a0b3c1629441276e1a8ca1d832111ae1d1442e83a30f0d0c863a384b50d0a1e34a228c81286a31fc4508a771aa629e474993a9282650741908bb2a86b172401580d701b2093c04281e1099601a29dbc677278a50d422c808d0d86172420984b528ba1a14a0687470ef64f5c6409447276d50d633b93c508b2023436186850cee4f1425a8c7f08b20b1416784130e8e1e143c68c81114229e453b8e931aa651149eb9413037e4de29ebc5c92572035c9b585e6a78b19dc21e945127ae514433b94350d0a12d454e839912ce11c49e2940d08261d1c3bd8c81114229e474993ad037e0cd4a23cff924c7498c5d0447d8cee50e474c856f08f937b69e8886d081619dc25a874728ae2364a238459011a0b4c16782c52882211435186dd287a51843c185c9017a359c42e836318fe319c9e68a211a6e2ecc74f8ded064a0f549315461881619dc436944708b20b4ca209457058a4f4446c88450dba1a143a39097058a0b4c422854d09aa006c20993a906c61264a1291a2a8bf2f5c1b58bbaa88f515c9e8867708e610f49eb840b28ae19dc84194470c7951661c88a60a8af21b4205867708e6515c22c94410cee116404686c3059e0b4ca2c85c9011a) (ReplayFast.packedGroup 6 0xa640de5505953a022c2689504aa1309e4436887104ee022c74c84d106122374a818a9d0d6e18f40be85e4aa0f107c5ec53b1a762322a13bc08b1d3209dc3ba84fb09a61534a8494ef2a0d542646e95032a0f323c35b85eb274b05f431e427781163a64389878b09a6153413b94ef15d942468488c3284ef0224033827711ba540c64786b70c7a04a40be8083274a17aaa81c6a72a0618f2507ca0f113905d631e8ddf025205d40348083092a0a540de54bf8dba1252a3cd4bf1cf251e45f15505861253baa81c1750dd5540660d8c410bfa2de2a7fc2ef055132f6189837519790d7e01e803f06bd53f65dd837d181141fe83f8c02a9f70c24a7cc5c9253a1bbaa7bc393066953d601b8732a9e701a406c931aa9e330240d58bd685e70e5c009821105e64de2a77c6a721a94d661dc8169023d0a2e410828b10313bee77d935891e70efc47983baa9db0f7c5ec54eb89ca4aaa85ccbdf178a2fdc20a90b8a9d303a45b7518582ae4612a73cbed173231d46418c0515622f4aa72d349039d538e601841517a15376a6e8bc284f3219c13c54e18e1a206c9fbd3f717213d6e1898bd294eb49147ad8a748943128442a54df816a00f2a6ec41517e909e64388278a9b7194c62c54d186d60e0c5b04a1197ca32d45e54a0f93e61f3c5e88b0917d527ce5f38b091799007e0098a1113e6005400f8a0ea85f082c0de53a983aa06f27b0c797244500be0178211285e0d8213cc279025653449fd84d710da4ea47b054d583c20cd2a5bc6a30bc54ea626a80650a9a4ea2a52c8dd294a1baa9d4c78521061d1ca5486850d4652dc90088dd02f54c0e5e5850517a137961258de5016a4c0a9bfc50518053d8626b886d09aa535464087850b922a74342806511b61d1c35b86b328d24dfc63e93a906c63d8498382f3092d4dfe99e937f01b5535626a806510da1e1484184d70c7a497ca6a54d9a4462eb2a6bce9b17d1535631e85c92872179405b808b011250ec0418801041e1d12a69c24b07260d64123820d007e02d486754d184f21e32a67c1db037953362bd8e98a997076c0de82990675532653a8f5b28461a9c352801484f321c413c54c797b2107c5de54c587aa0efaa61c5e7016a3d5a65ec429197953061d683589c6738cc73c54bf98122fdc70c8bfaa97b4ebc19d5267882a2f5274fce9f24cd52ee61e8c5b293636c2a5cc35b06b200f410b9254a93310a45e14f1f86c63c7a13cc86d29322bb4351868502561d1c26a806704f252de6408c7d27523264833c3771c872dac2fd8b6695e31fb417b940084f31a8c35286a720ce1e2434287470496495417a821106b20d8ca188af118fa006442a827914a60b546928e42a87b08741b05067a87a00be009802f20ce0d82a1ec7ed043a50f2a5ac6b30d6e179c55d9255223e3d5aa59d49b114152c65ed860d17c54ea6a5593a8a95f2fbc2148bd4a95b3f3c5e754ab979e10a45f454a1a9422f3aa4cd4990b3e420c26a84d70a9a52a631e86e702ea50e2a53cbe508322ff2a52c175008d528e74e8705179e27ec43d94a19dbe2fa2a4fc63d24be092aa4cd499153952765f78419180d526e5f484191801526684184d500ca154ca4bc63d24be1792a4ac1cb1771524e17b88448b3f19842cf4ffd97de32245cd8bd5180e0dd420a8ffca92310545fe548f97de31846038bb9226a2deaa46d25d175904ae43a812aa917306461f85fd16ed52263528582a8ff178ca3f85e6a90f1df426a548585960b14154447188e2178aa41cbcb06d62ebaa40cc0104562e52a3fc6b324a951f60c19254825721c4095547b9ff22f8c5ed85f517bd5116a228c44a8f338645ef5113a202444c5a5547797da2d2c5db42cf86ea32f2095c12b0c620b3aa37c60f16d13a8e7fc8ea2a8b7408c63154218cce01a2238c1870d6636a400b82d30e890b3e1678713025611c400d84ad099e21b4a3794290ee61e04a2d85e328165084a2285ef17b6030c5d2545b88f6516c22893e5872a48c2599c0bd166629ac4f48c2b27ca170aa3ac7cd0e8951ce06e833aa8df11c416784cf0efa50a2a32cb4b1765516e06e8e7aa86711bc376447b82b2056c19d4471859e1c4c0958553286619842e2866b10da11eca26847108a239ec9f844718e264fc4a01847088b3022c22c544d8cc22bb223dc86d025650cc2e282cf0cc21c4c3bf87710efa4f9c23d8e7b08a111ee33093e70aa6500c330866b08f650fe2f18a9c88f713ec045857108f550ce6ee812aa8574c3c19a542588ea11dc376540b97ba30cc0618ba6a6b3502c61742cf90e20b3a8dec18302ff05fc05d8082a2273f9c1dc510187aa0f3c5d14ffd97de2f5463b8c8922262e6a509cbe51ac62ff2167c12b0c620b3a4eed30f066d0cf6987833c88f7115446f82d326b111c6228846b91c2368a167d425059e04ac2a99191142621b433592d90b8a198431f84b50e8e135400e846b2202277413d877b08e246f464e447192ce516423d84711ff9440622a845111c2022c42e880106a20e6c3a2878688d709ec3c18777220250ac17e88d510ba36742358ffca857115422881831a024f9aa12ca130256154c8c885e327ff198454e4b33910231fa167c12b0aa64644509886d0bc619ac96c86610c7e12d43a3808d01120b4c16782c5281e4ffc00d801d0e8a2a7459989dd11aa14ca599c4511666)) (q (ReplayFast.packedGroup 6 0x1b942b78e988ff71fec622540f9d3e51143fd889d14f2260c5a980c3064a2e0c1b38bbc96a72e944f2c5fd16bd1fee5a98c1e84f7340c01787810ee61df4436887104f631fc5588be9018644045da84fd97622dfc5d18a4b173d09ee017886d0f024e946818871025613f413d93e68c6f020431b85e284f7366407c827a89fb1df43b987fb27e213f42e484d10efa44744f294230c7a5224353929d0dde215c1ad80b52971279674c8637011615bc4f24d03a74a134401787131a0650161cf942a9a074e9401787730efa1c4c436812b1a06501443887730b920364a079435a92e50a635b86b3257213ec2f3540f8efa1344a1187730f02503c9ee54238612022c2b99438a81f172406c87730efa1e04389817b10ae2fa419a83c918f650266008bcf18e2292c5ca5405825600bc43687130efa1dcc9d28d030f0202044388e99011615e42b785e30b92036402386e727bb31fc5588ef9278e51e2558cbf118f2321c5ce8c0915622f5a681cd65072a0ce406b88711b46238468188db04f603f2681c8710c6e020474c85e31a054e96017871310da131c43893dd27494fce42b817aa7bb1534032946d1bba1e043b9871327ba0e7c19a833928e2359c64083c901ba02dc31e868529564f229eec065283e51cc19d8335016e215c1ca817b0c7a320434293db9b7a4f1e8458a7ea74b1df49cfc7811cf92b4e5698ba09a571e5c695539598ca2e4c5ff8a59176118660e5861914b148663cb9218a69b32f40cc8d62a5ff2e445fe8ab117954bbe62d8c1725db17d4968c60f16d545663cb9158a50f0b9472f526f9852536c63b525fa4de358a910cd631b1a39e2017c02f289a3772759c7cf1cf132f60fe8eb2992b22048808ba11bea2f62246d10129da2e82017c867005d09e67f28e7882eb452483f889c805f21b413c8871005e1dc43bf817518fa32046388be9172a32f45e7417590da21c413c802f0ee21dfc647812b0e2605d42468c94a117240c78fcbe918fe316c6008b9522462dd264ac4d3192a1a8c35984fb27ce01949188391283e179c07b9472992b134c032946d27ba18f492f85eb06c213ec0468220991f21c463e86159c86199430a4a7597b610645f94223827e11a2017c17510e221b413c802f04461234a144a738bce17942be84fa891b2bb413dc6a328723a642bb85e284471c4c3a382232852134413d877519023be463e8bcf153a172453a848d0d0a2a2c1b58bb2891b29d453994391d3215bc04686e7033e122c24680db0056093c00c822494eb4c3c910427b953a088c389874718fa32042688ded261e09ec3428edb14f23c7c19a427b89a2391c987943914e64e7c2b786e709160cd2111c74704461dd413d84d1153a320463e8ef911ba29cc3429307151529ce53986e484f7320463e8ef911ba134c647854d283e1b943428c951515088e11184d118fa2a7413d8a750d0a36f453c8d87281129d6a028a73861215bca1c427b96b22b345f88c8729e23232111c4d30a9a31f464788dd14e61b92017c17510e221b413c8713025600bc13d878b044629d41cb8abb06be447c9764a7591ba2bb484b86a311df4a7437442238f1651b4269854d04460e5c55d835f223e4f6a111c06504462bb213dc713025609ec07b803d25a23a64a348f5d14ea1784a1c93dc84f750f4845836084471a8ca52863c805f21b40ba887104f21c4c09582230eea09ec0178de50b9120ee1c18b74805f320477c874711ba31f4125802f153a1a94a1c856f29f10bcea4d889e805f3a6492a802f042218f41ac868506c62a2a13dc4fd0ff651b4269854d04f6092c179948915390bce1cb82f324aa447c1af427b80ca320477c8747283e53dc5d98c7d04f61a14a4f427ba86a2a2a111c86d02ea21c413c87130256088c268827b280639f2402cbeb01862ed231cc6850c7909ee13c812b0e2621b44388175044613443c588050b3a09ec31c92d10c77537c2e446399d321b0ca34863d043a4bbc05cc0b9007909ee76c943d060e51a413d808706c24e5439c8737017618ec31c8582900b21b413c812b0e2621c40ba822309a21e2c402883b0d4a4b4404394df017218f4a6685770e8a0d5419c8e7c90772374a7d8222900b09e4095871310da21c40ba822309a21e2c76c943d060e51a413d93f3010d088e3c58805044651441c88d4328ce0ce4361857d269a537a111c4d30a9a0194a36878b0e8e088c92f863d0d0a1a94a1d9469043a1d143e6835906c60e44a318a8b1901088ea1e822328d21a941ad848b0dcd201626988dd283e2a74269854d00ca51b43c5822324be18f4352943b28d208743a282cd037a537c19d94c0844750f4a3486a50dc905d6438827901163a6446d81750ee213ec69f8223250e2a72111c08904f205d43bf877110da21c40458e9911b613ec69f87470e2620ec40282230c7a1a9ca0793c711be211414f92e728f5088e0448223022604a404181bd25fe4b9c47794d7211f423c5f852878d4e2364943483b81121dc43bf808b1d32236c09583610442006454e86a7029220ec353942284ef2f9c20c8bfe82eb21c40458e9911b621b413c827709a20c240ba877509f634fc9d294ef15394e9646e95031539236e0c293a482eb21c40458e99025609e4436827709a21c4c3c595092a0a1adc31e8ddf025205f403480830bd6366439c88db02ea) (ReplayFast.packedGroup 6 0x132c97586b50d8737949e046b58f061df46a2912e899b21b443a883d0d0a4eac4388a9d095a007400d812b28fe1ad436184cd096a1d1c26d8b5b0ef65294923cc812956491a5adcc8100ce01943a3878703d62d6ca0f9473274a4f3c10e87450f9a4f5a5adcc8118fe503493593a5073e4eb476d44cd8e261dcc3c084cd27e250149f28c8118fe2fa474d8eb727911b0e35a86a328811ad6a3f8089011a1a14256801d003612d426786b50d86179c5ad943727e62382a1bc85d073603ea9f9c08924fe03ea5adc0890e8e1e1c5ad821d27ba32043a2894507321f349e793d7a936228a5add3d727491ad6a3f808d09960c2426780890d0a17245ad88d727821ad43bd943728351ad69e086850f0e1ad406c93f3286f29dc6a9943718fd2d6e5ad86eea8ff52cc25692ef0d6e51faa5ac581100152ce35286a7002d4276618909d18c152961cd924ea94714146334f7b9ef6316aa50c77b231d519e6168c3f0be62dda9f9d41b27e6272a9e7d40d14f23a4c9e5cc6723632ecc8288b94a2f30fe4a3380689a8b4c3c1cf91b122f120f6438883d2885323e6ce93e6907b219c9d5887102562a7443a87770d46234c35387830efa006c25a8747107a2d6c26d8065008e359c4b38d4496b7006c2e4815116b6011a41ec8d30efa1a1441e8c8e9a8b3a7c9e5483d91a61b1c25a861d0b6a1724377883d29424f04a598a7914ee354c4cc87470eee1df46338e931d3a1e0c6a287050e120a3c9e78da318fe528c4fd87a102722d2469054a1a30a2d6aa4fd491292b17bca49c5f316cd4f2e74e943f279628644ba8c2b0b425246606860916d550fe6098c271e3718245b84c8fa84e1bba54ed3ab191e2a7478d84ad287d3c6e257863d10ea006c0a48f1b2922022c9c586e69e3712b42678f1aa903466473e4f1b8bc63bea54ed3ab191e3c6c2578875095a520431e8a9d29234ebc2e48a92a913240c63f8c0118b62dd45d98eb729363d4aa40c4af10da21c443a863d095a006c389877f27ce466454ec8db1a7e2a728ccd19929793c6e9d5801b095e323c0a492ea991f323c57646038c063c6a647c6a3191d380e5e18e0316d151c6a488be4a8d32e9c0e58b88a8cf099ca7f545197a6107c602543597fa360c5e550af97ee17fc5b246038c0642baa14c5730b022112a0dcef9113950463f888c52925460e8c18c3ca81f15f42c08744a7d309ac0de53dba92a2e6a9e1c30b179d4ef69648bd0a7772ffc20f8bcca3e731ec60091f317294eae43a802e962f2f3c20f8c0093972f3c6c18c008c73005410b833c89af520463e433da8220052017c86704f621b4017812b09ae0cf431c87770ef61fec84184d500ca154c03387770ef612d43a385c901ae21c4a068b17292e1adc3598f570d0a51a410c894501f6179c26e93ab073e320476d8a79275a272c60e8c8517362dec630858f008614329d6ca7914ee3a4c6a993ad037e3bcc19a53ab90e24f6c9e04b178b9221c4a0680d719024bf41cf93ab1aca31fc9dd8edb14f229dc7498d53283a2c5c9d653bb8d0a18f4a1c814902260224181848f079221fc532899729414eae46d80fca5fb23846d193e927b518e619e802f09ae09ec436812b0c721e0c97e93aa9b133fe49e78be317b22ef46c48bdea75721c49f352fda90e1e0c741855300ca420c2e480d725fa525c35b86b309f6179c07d839529694bf64388c811bcb4f1ca5d4639867a135c13d886d025612d484184d50aa64bf431c87870e8e17244388de52852463e6408c7f18f64eac8c753b598fe4ef49dd940f0a0a30e231cc7470b92447431c93c2a5fb420c26a80650aa612d43c387470b9221c4a69943519023a74a068c7f18f64bf4a0793b51db5503e9de868f0a0a315a00fc085010e020c00f4ab198ee31b46428b9b180e2f543e7809e8b3f14145f244899562323219ec02f09ae09ec436812b096a1d1c2cf84890eee1dec84184d50a9a52a4a0786a528760cf435a53a59bda4e9235ac77710e21dec35a53f3a7e64f7610e8358867b425c43894a90d4a1a9ca348685281a0cf406b8d67299202143e68f5d037e4f046de8a7914f63a4c520870d29c231a29e0c87128611226017827b0b3e21b425a874727821e0ca4388d300ca153437286ef0d0a21c442e817b073e197c2448c8128021f349e78a792956229a9e0c02f09ae425c13d859f10da12d43a3908309aa1e1c2a694a90d0a1a94353801f27824f0c46b8f16a78721c46408e9d2836529ca4e940704ed4f0606b8d67010a507c9e053a598de2fc46468c87173a2eec6958bd6a2b32e745dd915918112b4e74f93b31a062b4a3fdc8710d6b37b4a1844d784f6135a19ec067072a25146b386b5283e0cd213dc867005e1e043b9877d0e2621b49d284d104f6171419e87faa7673a7c5f78c77190a2e6c5dc8bd5295e07f43e78cb506ce38e2681c0c3176a2ec45bf8b5f173e07f43e78373085238e465a47fb8cc221c49f8433d8e8e1fec1cf833c8ff719844708da310ba0d8c43893dd067618c41e485e30bca4ecc26e80df15623be43fd8b8317ce2f645de81fd083e3b3a3fdcef90c6f3b7453c8e35295909ee9d2802f0ee621b4681827b10e217249e187fb0c6e50a688e94290c79503e35194a88ff7172405e87810ee61df49f888d7223a50ac3428be90ff63be463f9445281e0f545a9542b8c7a))) (q (q (ReplayFast.packedGroup 6 0x30745cd8c072a9a2f52abbc29d05461252255c4ab29a942d618990b5255555d61b9834aa6fb0c4c1e791f9082a4df216ec2dd0fa6397aab9c1e70e3955c65f58b831c4a2f62ab7cbf5174638f45b25563aac62fa2ab6cc7318062f4465e8b96aad731c46008bcf197a2e52ab4cc3d19a22dd2ab3cc5b032e2dd2ab2c1e5219d558e20a8bce8817022c2054cfb99f6047aa1bc53d286d55865d786f11761557e60183cb1769502675b9408aabb15fc2bd84b3010d1ffe04580890ffd556e1ce93b4aab3284caabc87d110249843cb83cf180527761ce89dcaa8b4f64aa28bd0aaab47e46015553986217cc6215547aa8e31d2aa8c7f12a9f110c45b554d89ca552e65e8cd7255555265ee8a9d1eee2f0a701cc29153a380a8f0c31307aa4782aa3ccbd17a5551618989d899b30e0453140ed81da33621a0c731068225d27bdcf7b18fd113e045808d0fde113c45b55439ef627eaaa0d10110fd361608f8d8505d154fe67b948ca9a7534c60e553d986e310c5ef90c317ed54ee5fd8d6317c52c6e5148a410fa62c6c157881aaa7329e471a91f49bff37fc660553797420e0c5b15535859206ec1124fcd9f223f32a99c2a3053e093aa92d52518595486a908c5caa63141462e552f8bfe2dc2a96cc292a57182c5b9420b84164db2a94c8712839549e4388ef8aa4b182c5bb500ba0163162a91c50518ba1414a90c61116ed3ace6428c071d662fbaa8fc15102a60cdaa8ecb6316ca358c5bd551b985a14146185519987e1414621551781520342707ce0f1be954563098b7ca70f54546195035a06a4e1c47255158c0e307aa89c60718654a0617b87e725013e4e1898f92aa230fe421c849481bb006406e550f873a0784127435f872e471455d835eaa1b0f2c1be8460aa172f8c1868bacaa132cf42ee550590e231f44389180aa0704fc79f54ff838a23caa3dd0e728f553ee17f839d11b24c3c24854f98cae1e8443e54f187e65352873c7a321cd53be2df890aa9c323644b454db8c0e2e9aa6bcbe71ac62ffaa69cbdb1ac62fcaa64d10b0da944ae210912a89d71f64275872ca9830e441ac54bd9486329ca2853fd84da4ff2a5dc02f0b8d52e606c85c8a95721cc5f354a1a9422feaa52c61116c552863088b64a903024c04a8466a8ff1574396547ba2063edaa39c9df0b250ac6842889f05620aec11c54518f460f8443f544d83f61f6c58d54378a821c1202fca5f120629546a983e300be22027dccd5314361e847dc92daa41f00e401b8730a3ef0b7c8fb4e3f87ce483a13dc747096a38fc13d51f1852e47c2895d2112255509e26187a10e09176e2b385db094a13b277ec4dd1df940b63ec902ca84351342e3425d912209745b45405a6a60d6a989c06726254c26984941f29ed4ffe1c3838916b94fce5ee8e7917e94fae5208fe998f6316c7f48818a7af2fac65a8bd0a79338945ca53b78cba196c4855339879e4ce29dac1e50cfa1c728bdd17b187d4eb638887b1238d4eae37b872ca74b4e945e040619b36354c911806119ed4e963098b60a73f0f5418683b8a09f0e0482752fd8c262d8a26fc1fb09bd49ae0c88cc2a4cf1c3c13d5247983a17ec6215199914222749de87cf2775463e77c889e9df751446454ea38fde21126a2c7ef116d2cce6ca889e907b4b642e344878dca121c37346638cc650823fdc1e711cd1b0e48b897705d519ae01786678cc2171a0dac1c1061e07dc0da412b98022ecc5a48b03157a413463f412385461042017c1230aa604ac13d802f0ee61ddc3bd883d232213542e2866b0cc2178c00e886d10e221d433393b7073e2982333c86d10ea21c49e092fd276d00be095812310e221d401784ad0bc64ffc9f5427b8d86048c2a9827b09b50bce60283df176d09ee433886d1a8a1e0409185530d861fec43a827b095a006c389812b096a178c438866705e64e7c98794728ccf199c23d93f085e718fc1798e7d28e60f241ca8b3306710bce17984889bcb05dc96142f398fe27ec77c8a651a4a0bca6c4ce9b211d3516361887504f604ac77d84ad0bc534fe6458bed2442301264ecef919012a765c481fd17852a4e5d98df518011b0e43681230cc219ac0958553096a1d1c3618a9d2322178c438918e8d872a4c09186610cd604ac2a9877d0f0646442f1887110ea1b0c741947a991f1bc46844b5ba4ce2fba549c1230256154c5498a9d2322178a54ec4cf27552a4e9ff8122907b1dcc26d47fb8efa136a35acc5b0c0230aa318cb97190a31a45f58bb516ee072c1bf8588899b3a8ca05448f892a215c247424b97b62e1c60a8bc1197a2fca0a4c2cd05921d12095c631024704ac9d5801b003a12bc2568a9d10e2219c266863d10ea21b409186b502921fec43684b50e8e2a4c640808b0112236c4008d3f107a1dec12593b5248d20f63c393b71aca32723fdc4ad095e006c38993f12332236c69f8cd2829321b443a863d02921b9c2a68309284e022c389878129011ad609184af10da007443a801b029212b425a8747099e178c26586b529421e1ca1c808b0112236c4008c9d1aca1fea35ad4230dcd048e257886d003a21d431e801b095a12d43a3877d0f061ddc35a8a9309b6509c044812311b6019c1108d3f03d60d84640883d16b6507ca398d8896b71e0c46a8c8e907b234ca8146b58f0612bc00e88750c7a006c0a484ad0bc6) (ReplayFast.packedGroup 6 0x23dc489894112e6059c9ec8bca82cf38d41898edf13720ee40b38aa104064a2a0c4d53118d231942d3801f10c20624436915883130d8c5fe8be517964904189947107422dc45d78cd11c6a0622a93d5310b4e007ca938be72b4255f283ad1f914ca265c1e7841526fa0ee40529074aa4f169ca98801f2a8a31cc5ff8c3b16e61e5c1e7887f14d629944c18e351a4a38245e695a3117e31e4a938e78ab4b0f3c186956aab4721846d1839b27293826189836f1c1155162d39531003e5514aca88bf27b3456442f5091a7b21414848515987360e548ac55458b4e54c400f95452a323114ad0c8bf10b1551637885a72a3654c400f9595117e56846969544ab43168474f89b914d655043cb8c8718062ddc5e8809d1769546ea988c29184e546c4368c32ab3f1bb437281552b3b05dc023558b90d631c2a98c5a71daf234caca45ab8de226344c88e3513b228a453c85ab0b5a13ac6dc8ed7195d4fbe20c956aa7bf0d941b48b64a247230442c507d94e2240c92d45a790da169a6a6cbf70be62d92558c313177e430c5b045a78b4e41ac6a685b71a9a49bc83e8bef18623234603949d2b3a0e541d08ab0a0fb3534937957d20fa45641cd93df2b161414811507d86c60e541d0907d224549be6308c5718b254c46314d4d873e0e8c9f74cfbaa36309a2d3cd4d20d616dc2d38f0a8b6f0d8c9378cfa8b4f334c8358d4d0b4e2fbc6188c6d191a301ca4e85b72b3b2ee47ce8b7a8b6f1bc45f7839507422f545cd874f197a07f44c88a29166e1cc22d3ccd320d63534ace85b70caa194c64a8a7112060d8c2f280df0b4e2e8c5d0911116bd56761b183950742566c83e934d90e22fa283ec65320fa30245eb934d173941f6329907d1ac629ac5388e35120644445b08cbd16b9566e8918bdcab3326e48265597a09a564e71a8e06aad70dec066880f901e4132a9fc365212538be06f8e809a9b3534a9f836307460e64ac98c6118ae2f8c6318bad171e2f249628a63085238baa9fc8d52b2d353646a8d4ca55f38d4ab5506b803e217a2d3c61d20d64abc83583631ff20e6cac586f10b4e32346048bd7211e3a02835d59917b93a6e5f9860916c933ee5f38c7718f231645ff827716e6535c86b90c28b4f3a6c2d38b7b180e3e745dc45a79d363a7c64a910114d629945388983137234944cb89030b4e39d444f83b907764974a9f87db21b241ac67d5599986230cc5b48bf5174e325486b9136a24730c461994dd17122da45fa95491316448aacbc01f10c1565600f8858ab27564c7fc92aeab273fe45ee4d4d803e3532ac8c75b1721007e433801eab1f03dc8e8558d879633a29efcc2d277a4f7aac5cbfd17ca2ebc6378c2718ae2dc420c8f9cab133f9489b55879ff22f9aa54c30d1765508ea1194a8803f007c4388c709b8716146e1401f90da007aac0c36706fe2d82524ca492349007e00f95052b021e04ac34cd79d3e2e846818bba9937335c64d4ed182f24b0a6b5ce9d2afa35ac5e58c6f24ce10a47684d6bab12141464e8c331ad6307aac4cc87185a306477c8d6aaaa7554cabe5587825639f64388e7ca117422c609555395a631bc5ce944997ae2eec1b38a96a2b35024a2e957d280e45646375409900a321aa03c5052647030c5d752ff990a1f3c646526798d21f3c63750b597de30c46468c6116f6301c5dc949d1f3920f616388028957554c5bd401fa16a007c93385c7107a541400f8781025642d4933887118fe4b64989839f2645007e4369505003e0e8485a812b10e21f0c01786670b8e217433492d90956238200fc86d003d490697f8be4803f42d4a82812b107a1d1c43887c3005e171c2e580d724820e7c63f866924824c3c96c8e9d0c660cd40df81db003e12cc26e8c7b193a1cb45128a29143629ec6bd8a11942231ba920cc8118ce501c558483da16a54141ca924124ce4c4c41e5241aa0a42d4095886d2481500e044843f27cb08844a2524190e21f0c01786670f0e171c6d1866925b223840f09402a16b21c463f88712a0a56043c0812b248242d46b3932398f650245f45241aa0a5104ac0878102560e549f2924103ce474407b86b5072a359ca24932326520cda35ac871182e21c435a544190e25102ac2c5fd16e93d0e7a18c24ab07537c5305581a0ae21c44368c6710e204aca038c80aaff17f45b852bda57a21f2abec59f17e155162448505172e2f44aa28c03131a32f22cfc59f17d504ae438812aa88f262c65e542b9c6e0d329e6c5fd16b9422e2f78c38825731fc0958833005e541446988d510da1e0c85a85c70c7e32044fd908b14e104ae63895050efa1e0c436812b1d3a4bbc2f184dd17d23fe46d18e83288e305a85acc2b182e180462d412b8256198437285c7106a00ba095cc712a0a1df4a15886d0f061d1c85a8da3190221741b1812b185533ce18683cb19e504ae09593cd18cd04ae749949b025542d6a82877d0f0642d42f184dd182e3a74a23cbe9172a2f3caa58c00a16b42d461e542baa0a259ca2395050efa50ac43687830e8e30f46b385e31b32217426e80df06c631fc6338c2b2afa4f3660b84c1279955f650c8a2119ea32e469b8be90d7e3f3c567557b89f6060cabcc01b01f5511ea829447285719842e48d670b8e4474a155499a9322f7285ace9d1856305c5f485a109ca2e5485a8bcea88f511c615554d97de)) (q (ReplayFast.packedGroup 6 0x84412b55b983fa2e12adbce371b7956d65f18bfb179232f45c755b397de301c5cd8cbd17a956c6ad8946f0c122dbaad8d46f1821495607c92549ef73dec44055af96d230c45d395ad87be33a2a37c601181618145b346018c0251ba992c30b264955b6ab68beaab572ff45e58cbd172156a61a48fcf2a0d16865f8908f1866168463155a78f020e84a3855a597ea56645d355a39a0236a46b245ed8bda31cc5c9876d18293bd61cd8ef4a58f1acc35b8015258d493e223924eab370d941b68b7eab330d947005597a7d629ea38fc1e30e3d56561858b5eab270a9c208558f807a00fc1ae4e399c72227aab5c4a91101559e3218bceaaa73004ab391f2889311240798d6499f733ec614555180ca018c3e3554d80c6079c67355458e3a00bc38c4ffb8ea63fea9d5c84d1c4113a627493aaaa630e6c78a55278efa44f2a03c30b06ca501ca87551b861626e2a8cc90308cd543e185841f06ca5662a84d51918714c0e9818bd499f733ec61954dd9e625002a62c871182d52269bf8bfca8f317bc5e04f8986263e22a38c1e51e86096412a82c3044951961d08f14a8ab219c470544daa9a310aa16c1f3128940ee81d8c6ea80f42dc7104551908e154442053ef94ee45229eccd8d161127f60098017002a27f29c9c37b16c14e3e53b8e78a6ef105c9905075804e41d2816c74f20594c961ef956aa3830f5c8e05113863a444a56ec30b15b94b3e00c958ea58f1adca2a4c8f8e9a323a238c4f508e14abe3fc9278993b201c64e5075862641d2940c37b26ed27d68d589f4a0e7462c8394189883e062293fc89928f142de01b90b6a35b02548d64ee5a3563b92242c391090929261b28a48a2270c348894dad8e9e36b2016c89900590b763a482dc96371d2458d526795f25422361c0950d8549660ac9324a48307f4963522d8e962cba006c31d001907fe37c81fe8dbf1b7c94051cf8e9e51328e4c30d2459381e1858e0685f30be4a874c9d8e4232720dac6f90369466e18694c4a2ab0e5c9c750918aae4b3a844c21d211136261d78d8895a7116c569506b918a55427cec43d24fd324e18e8c928c2b214c30a4ecf8d564e4a73ec5c5239d12be257919a80bb0a9c02e4e77812602542344e338f5e1c620ffc7d303fe1cba32ac7d1195518de05288f28b6f341464a409d90ce02722d0cb7d17763e74604409d803e02742d085e310da354426e885910be1794469836301be16dc1ca83a110e2122477c863717ce2f645f58bbd1706107c0fe87551d9d16de00f85a110be2164469886d0b6e0e6c73e45b7813a16842f280df003e21644698d5110da21c474f8c8117d23be46008edd176629e4ac98bce8b43027400f906b06c616841cc839f074639dcac388590bca178c46a80df09ba4a14a048d0f1ff21f3c5de8b8303fa1d5490d45a1ab2a19544388c7f20d6565443888bd0b420e841ca83631c6616dc8354e33a1222fa47198c0118b6194c5ba91239ac6435c8885091ab363092719cc0918c62df48478bd7173a511c86145a1803e21642d0865590da23822d0c01f10b222f443890b520d602742f280df0caa0e6ca2d9285009e16845ee4655a8b616845ee8aa716622bbc5fa8ba7178652640c4448583ca53dc24282588bdb17b43ad8753172d17b660c8755170d16862f68be30b422dba2f6c5ed0ca63254a448a708bdb1954631409d803e0274719839f0bda3d3646b88609e1730845b485fd181517b62f691549daf0e7c42f45ed9dae17b47854e0b83ca53da2d6c5ad1c153d0e0ef91c89daf3d0c6054e33813a007c492809d1c66007c6a84add819a0da456e4e339e9a38cc76b887117d230f46408ef9212229dc6a98f7b28c9424670c8cb517913b5e04e8e77803e448a719c09d10da3d3ca164167983a17f45bd409da0ae007c04e834302ce4d322cfc75503fa0db473b8e3a82cf2b4400f816719a602742cf8ed710e2320477c8e7924fa29e43ca8a85255d35ae5fb8b650bfa2fca5a2c1e50742472204ed0911ad602745b185f317b90276848801f013a35ac7198b45174e45662f98b5e968b45645a28c32a2b34c2c061409d90e23004848809d187942462cf8cd29c673b5c6694d6b98422f7c5558b3515e62fdc5d48c4516d6335e20c95a495a74f7c1b78b5e813b3a7c5698bdd17e22e845de809d16c52b4e8808ad319ae2a645908ae317ae2e7c9f78b6099af2dd4704898d1b3603bc5d94ad3954e2cc45778c33174e2f0ca6e8b6901d206222d3c1df19c91686a85910115662be459e8bfb175a4fbc63144ab931638220b3c01f0b4e059c2558d5110da178c26e8c6d18ee2fbc00f8cfd180e323464292ff1c66285a255c1670955167e00f95a082cf169c00f8d5110da54c42cf816718ca2ff4637926724fa21c4570416782ce178c26e9531003e21c4436885f18e2503492c91591ad5062618983652b2d059ea9885a7003e059c0c48c6517ca31a446b886d10c231bc1cf83a3280d0626a9881890b3f2f9c2cf8eb8831306242d3953102ce235c00f886d10c231e41cc839f07462b4a0c4c5a702ce235c00f8d150de2169c0b388d72a62007c4308363073e0e8c74f886d2122335c42895531a6e298c5cb4167aa36549c61c85a118ca2f945fe83cf2a6231a45a08ab50b4e007c30e8189117e31bc93394a7113e49f49108a7914ee1e743cf865d1332) (ReplayFast.packedGroup 6 0x22e4b6686850d820234451888b0b915b6e3078baca567183c5ed48a381ee00ac06d806500c61354182801d10d207bc12781f310ca2bf46338ef918024acc4518b72a567526c95948a384ee31645d88be711463f9489a56d990b221743c0877b07425b5e1cd96d58f325b4c33ac6750bc95b4eb6796d1811606149e956cfa57203ec2e4801b0cf21352b66c7832d97232442c47998b964dd405a801b14e5041e3cc8106958f31e43aa8bd703fa0d9c1858b59162221f495e8a6b1c6a2b1cb64cbd718f207f472a56c783ce01a2b62c1b71f955b0e0e587610f2e2672b60c4e109c632b2928ce931863194496d4641a4a2314c63086411861203e1ef880ead7f1dec42d52459c4a399c76e4ddf8c7a377c0939245043200fab5ec5770a4d49ae230846305b249aa6d9cdb3194610fc67042f985f201a2b5dc8c512d15426a848c44ad73075c1068254a46f0e0c1889236ad6f15d42c086ecad6b03640318c1f2d672df42e492b50c1e318aae1c0d9072a0d0c19c83370e26056c2e750bd873e3dba811c5fd18892b762d18c548b433d0404e42af87360e8c2d08875211e30241d08bbb17ae30cc5be8bf107962b741578c448b430e845dd8c3307362f5c5be80cd0746302462a902318c605cc64683df0c92570a157cbbb17ae0c2c6048b7d186621d45f883cb01de25fc65c8e0701be36642d04287834a0abc1438207217a0b9a6c6cdbd1b1a3252b58c3df05ca418c23056af86f6107c8fa96ad9c6a4132b55cbbd24462e7ab54cbed23922edab53cbe10d162f8ab52d5052c96171c04e416182c605841a4567dacfa30bab51c86718fd5a869ef8346ad3f4ce45ca569d90d62fa2b4dc36f16f15a660f38718998b1dd4542413382be04cc662569796c648ac5d05695970a0e2c5b24f458f3a3d12b49c1df0e315a468808ba09c37086c70d885706b15a3e20a836506895a363b8873cab4b56945e1568bab6a31629dbc11f034e0efa8e0c3d7276e4702b44c1bb043d5a1e0fe823ead0b047c1df4297852e09d2b41c21527015a064ab83b8acff1da43b58b86aca3593c6418c690ec63062b27d6512c9e306ab3ecc1b098231aab3dcbe3179210545fd56518eba5942b3ccce703c601a2b3bc7730af547ee1e791faaceb1dec8d9440f8922125c1fc930f054e054c2075673acb23054b38c76318c959be1e587c0acdb3b1460a876918e559ae9708854a3132c748c48b18a7ef0dec8e452d397361e5c5cb4a4f98d2315c5b88b9127ee293c5fe405d80ba4b4ab34cc6d1b7631da94bd4d1252e2d7a698cd3110a90b061609196accf079c82e5665915e1c5a2d6c5ad13b1598e3ca8792acc34014421565facb21d5c3ac87a9150a2e1a86bc3d721ae4a4a4a8c95119555976b238bb88ba7174c67b565b83ba1c62b2cc74b0eae304ab2bc7512cad53ae6388c3d182e53ac5ca56578ed23052b2ad3370e79594e6368bb919b62e6a2a5c5771d321c5caa8854aaca31da4609564f8ebe31aab26cc8517363894603564b8e1e00bab24d1f917f95366a6c8be2ac8f2fbc9908c06ac8b1d8c3b28b86ac87084c9c0562dac5a2fdab20c02f10ce1f0a9f5d3eb14d945ae6038b9b18da2fbc8b58bb8ac7f2a5c5c2563d86f22d72443c3df2b8512a61ef888706160d94254563b9d2635eab1ccb73187617f460a563796ea30f4b1ac5fd182d58ce2fe8c18ac631d84654562f8bfa2d92b16c5f916c958ae61b8b6f2c5317f46085627978217d45e256258bea2d9ab11c5fd178912ae255925aac333a7c5358a711306240cb0c948ca9e30e84a7856218692262c9b3561f8626267ab0ecbff16ca2fdc5f98b85133e2efaa26d44d18ed586e9ca8be6ac330f7c1915617899e40224cfc4e503fa0dcc074899f255546ce3fa91b2ac2b13e42bd561399ca40240f4806709a558469268ee2ac1f2f6c5f5876d170558363bd930a9d773aec5305027983a409c630560ba7ee1182b04ce352b31581e6f380149caf395c44e5605980e107c5ea56038afa160439e5601990e31bc3af8c1ea83322043cb9418abff0b1c161873e859b0b24166873eabfb1b6442c55fb96ee182460c4f5180ca3d42afcc8e110b157de2bd8da919c21cfaafac2d3100100fe01f80410e8557ce4668d5aabe313dc2f155efa102305aaf6cbaf06162f2aaf5cc33183e18245be55e98e861cf41688800abcf0e6c771457b8e86492c39e45778af615dc39e54418e7e15fc3a1539395a64e4a35ac5710dd9027635a94410d4621d404e537fab9a2dea6cfcd9f26fd57963aa8e24949331e46438c0917ae2eec5ce83df05ca07f452455e385ca2e02af0cc77191a301c5ea8bb917364bfcacd830b2bbf07f471c5479a8f22f129bfd37f17fd45668ac8ba8ab275544ac955dd83fa576e3e78e38ab233734609959118c9576645095d79b1a21faaeacc31183a18245bd55d3854a07baae8c0e916c9573e00e9008aa232f945f38bf117d614145f742ef85de54422a5d5c90e2e152c0345509aa1230ea915c30b245557365b98b770a0a2dc2a44d48917fd571e5e795c71525572e8858462ab931c6c1528716ab8f29946928c011b3f3be46cf55c597ae4c0c5e655c386160d94ab55479a8f22f0aae0c16718854a0e5d88bbb17724a0c5d755bf957a2c0c5a48cc2ab7b2ad457d8b41198538f61b48e3cab770e8c78a42f585ea)))) (q (q (q (ReplayFast.packedGroup 6 0x47666a98fd0a15342a45b28b6d16c645be345925ea153183c5f9912317b53d965328d251b793aee44c87b710f23de46de8a7714fe354c481951d29a617f4a9e4dd997f62f245b78e0917c5191e3bb83430c8d29867b28c8c8f7b30dc621864518691ade53080b51d75191e3bb8d2d0eee352c31f8ddf2152191c814863f1bbe191c32286b71bb218fc6ef86470d6e1ddc6838cff215221c443a87b7190230f434787bc9bb3453c61a46b78c7e377c3bb8d0719fe034c6ec85c90b8e035c06c8f571bce467c84184d51b5e019c2a696070602210c3f08eb510ea1adca4b509d90ea3132323c7771a0e33fc06986471bb217242e380d71eae379c8cf84d500ce153418096e11085426e53c8e351f9d423e9e3927e8f7b4f1c45047bb9192225c3de8d910f7603642e6916f003a13526efd46f1bbd40165b18f7b90e62dd275cc8711ef537ce5e4831317f60dbc6c4925f244229ac2b58e351e923ca49334ddf99fe1b426c4d53b19a721cc62d4a85977e47645ea47b7a11e3624a6347b59c6a29e4b6e447b956e30d2224c64916650fd63248c2a81eb2f1c20f8bf881a7369446980d303be41643bb8ce708f6209c07a94b9213503d623d94b919a5034e3bb834301a603d427a8da507ea234c66940f58eee5a3454280f487eb034c3bb954d096e133c56180688253301c3248bf4824f17f45ef40ff9b123dda069c77701a6216207acdf32d19034e07a8777007e5194069808b011203fca0980f3043e13e43a140ff81a6022404588bd119203d43bb803f28ca553407880690e2e151c27c90450e86087c224812910ed034e07a8777007e5194aa68d0701fe049c06980f10e2e50ec75e808d0601049e39f94410fda004a07fd68d0fd659da069c777007e034c03288bd119203d4a32873b22960e5410f80ff011a0b3405d8125024e149443b87a90f2503d63bb803f1b5e4fe407a857b002657dc92595ff059a40143ca87b501e21ea43db96bd19fa154445e877719fa034c925908903e6341c89483632686037c49085e107ea21dc9ce8ddf0c7e4e1475c909d180e2fec5ec8bf51f9e06645a1509d883e0d344c68d53213a2f8c5ee8b4317dd427684e928f879e220a75ccc8d18123ae46318b7d211e4a3aa83d6dd14f238d41a6928b2a0d4e165e48bbf17ae2f545b0912317790fd61fa83c6a68702ec2f281270d814016421884111a6401207ac7771b5e5194aa68d07011203d418093851a9e504c8029342a7f31ddc01f873f0e861fb499b80f51a9e504c07893f8a8270484a0953f98eee5984894538581ea1cec10f9385030e3592094c0f30252359405d93f901a6154c0344a859d5a209c542464790b2234c42f839f17f60d0c6a583632dc22f245b78c3701d2318c20f873f03e60d3471a8a790c8e360ab70c7e118b5598682c8daf03be0cc401f912500261fb4aff9660a24b03d489285e4adb32e948e48bdaada71aac37256cd8cea22bc04592b8a0df0c2c837560983fa138c3e88732967f084459f54eda39253b481552df90fa220429a813725bd4a066c1841f243f582453c4d499d3e487c34285e501be4a0464a863f0b92450405e8d490e3e3cf65e4868b178d3526b698d491e794a0653596e114e1487e90f80bd0b9218fc6c640db81b63dd62e485cb0aa6135400d84ad1eea243607d81850bc5036e48686850bc6179405a937501b612b403284d4921b217c1d1836300825b644868c8d18c22dec5ea8bb9180e065c20f96cd08c52436b71898314d625fc692804110be0d8c1d196d915fa217c1d1822721f650d4b6b85bf1b0632c46fa8a9916422d845e487a10cb2243494056e390be0e8cb718b6517f6217c1d19144adc7010442f8363017a43ecb6696e306495b6605e89b1135a260c692948f2db22e8c6c18b9eadb35b64b71c30b16255b6605e89b113060c94b6696d796ca5b3e5f9860f17f55b361ef9026a91f30245dd8bd7242e323290fce9f243e26c438f8983173e2efc8098bbca43f36f453c89831e7a5274a474f3d9d3e523419283df07aa2f62020d6d911160102449c60f17911c7e4d68d25136238d46de8faf2b51010638f80412db222e442f839b11965b5c01583631a5a2334b6685c70b92219c4498f39095a13dc26a806500ce036c90f86850d820224182825303e621a44328c811d3e272c53c8a7f1c6a240c91e8e21068e10a45ec4f398bce178c0c296ce912709144448f3d09a92226032806701b600640f7471f80825b6438f84d1099e224c2e4888903c6076403480d51ead2226444871891273b044498f38adaf010442f839b2db25b5c38f867511161724b6892b8adc338d448196d28e3f0104b6c85c71d82224c38f506f879641bc6fe56d7808234b4b6b885ea47b48f45e456d39d3e5b4ab6fc18525715b7676e94c7113d5b4e44a95a9247b2e7c5b08bbf226e2ef244acbad17f622545e448a3a77a300c5da959917a1225620f959880835b64020888b0b8d19e63078c1480831decb6c88570f0219d4b69867900823b0444a94d480835b6445c88cd10ae1dec33a80f701f201042f188cb0b92036445184071d7f535403448a38aaa132c01788692b1e1b048e2808d1d7d010625688af008202348e2886908a919e63bd86750f025b4c07b88a30bc6464403286792479228e3c088670ef619d4b6980f92db2215c3a388cb119a) (ReplayFast.packedGroup 6 0x2dba91fd32918c6410c3b98c590eda089c7188e351176201c5fd82e5247e2f24962836d275638ea91fcbfb1b460e545b79235037e48fc19a53298ee61db445d923b17f64ca45e48da3072a2dbc02183851c5207cc4558358a653089c71a833f19a65a2a95fc7db0856227a8e5c87125521e4a80bc6f7202d0a56222844313f107560ea82952751449601d82529a7f34fc64450d593f2086413887f505a9424635690d49e8708647ae873e9c8f13d4591c5e30d522432135c06704d6472c1e3490d8bce4afc2f147118c2a5402332c25d0cca12dc3b8954d00d25c6c57646658e222de412e8aed18365c6c332932700ce079c4868b230b961c6c38e942101ae4daa591c71116f2097460d8665121a2bb4b8d932703ce019c2678b232e625ccc14d82a1054e471c06b8f43010635040de821b041e0eac07d88c71b952c8e12e84cf0e222de460d8665121a2bb4b8d932703ce019c3ba964b2121243612e8aed2e364c9c0f3806710e221cc675905d198a243438c471184ba4ca43ba8aed0c2a5c6c993806703ce1c44438887320ba2436267890d01ae391c8928339075604bc591490d810609b44865327a56a4c9a388c71104ba4ca430a8aed0eea019c0f3871d005e133c848d09122fe51844738339067621dc1d582991a820d540de88b2a123019c12e8aed01ae1714041890d0376099484884f706125ce64fc97378d5a1794b9ac1770dcd42462f187450d5652d2388c25d2652185438787112e66171ca1080d72122155c9b5c29b121a020c9b584b30bc615e4294490d837a086c39c890d0bcd4ca612e8aed0c2a5c6cb988ceb2e66035c7a186ab1a82178c9b584f703be4ca438d80670b8a0c2437386e502ee231c02357338b92017484857318e321c5c0f384d100d15c6e06c86730b913d0e12e8aed2e36020c0ef8f430e361344400873d0e7e13dc10d820f043227e418483ab0d5a51840ce85c50dcd20067ae94b510025cbe2bf85e2ae370074267971aae5b0a940f54815ac0615ea12ec25d16f2205461753d7a7ae321a9ecc68b27b15cae3458b08ae531dec1ce885eae4f1a2c612572598221a2c60f572398de315c3458c48ae4346ac55a571f8fe65c763fa89f8887710ec4fc571ba6d61cf4aae95e8ae331cfca208800ae2f2f441bb8b7684a31de417f8250ae2b4d4c99e57139d7e5c462aa85570b8d3afe1ce8f6f261e3afab84c7e100ce1eac42185452e115c3e07f819923f15c2643997090f25262e6048bd710ca21cc6468bf11ee2262c07f570d99165456a8a8c1eae170fe421d8494ae13425437d5707842a1de437d5705985e192462847ed8fda1fac4fc57038a723a52b80c86b16e95bfe5b58c0d0c123082b7ecbdf06262f12882d6d31a821aac33980f922095baeb758bf2adf745a45ec56f991861aac45b56f79a4a32e4b79d6f316115bd69a58c08ade73ebc7e756f189f622bc9bac01b26e9461e8c3817aaddf547c0235267a4ce1b92b76c5e50dda05dc4fc56eb8c262d928b4c87318013da60e2800b22d20c8c0a08f6899c35a0c01f8215194633840c1835c8d771aec35c89f8add300d401b8e5515c50afe44e82bf11415b9e3bb877b01855b962c7864525795b8e355831d117e57c42f1885910ba4b0c39a877b074a11d445b461b839619c48bf85c7017a12d430d47bb865e1eeab70cb9507362f3ab57cc7d10d6322ab3bc80d08d1598622689f8a2cb2fe48b28b8cab1f18245ed553d873e34baa69c5550b8d021e0468456810b0e5419b4083810e021404189f8a5eb1e5c782437586ea07f4921456792ca1f642b387329eaf2134187831111da405448d87db0e5d0c161508304942b0df4826498783223cfa14ac29504a524563e6879285070f0476f828304bd026e0fe889f1c7229e4426809a81c70c342d4811b01c602fc4478915130d005e18692f4802b0c2cb574013802e0054009958e93fb107c1b2830b101d27e64fe8017002a004c7ab8a150bfa27e2a63c85d10be1e0c47054b990e631fa14fc29f04a5415e82b8c52a92f172ca09c5530b91411e5bd8cfd208d4fe65bd8cff208f411c6304ced830a33b407e53c782b61a029cec54d0aa61baa9c2c08f0076093a757ceaf17de0c4c5ea52bf8bc206142bd52b790e63132952d2bf1ee14a8e7e08ed9a56e1d0a01fcca309ea08543ba94412d064a9401f8ed9254649529a1c6e50dda499e0aa8046a34719c48bf91a3112d355e6ab8854a3c72ce44368b589b1317242e584d10cfd329eb25866695eb21f46539050933b26748f1464799fe1ddc3238af51a96318a57ac6471b123aa457a50a997e23aee4398c809b13191c7548b7c9a0f018c33f4ab19b7a21cc4e54647a2520e841ca889906c6191c67f80d30eee341c55888751d762acc57c8b3d17f6315c5e48b8f16de3044623841f1b12010c3b38a6b14ca29c46a98e93117638d4692890326ae360c6be86851ef21a6c2f280df21260d3442681f91c1a32ac93583e319813aee55888731fe537ce2fc8b74956344a41ca83630c8e33fc3bb8d071d7618746f990a915622c02854c6470eee341c43889fa956322643db8a6514e2354c69289031b622ac48548b6b21262d82854c8990f6e21e4861953d21262efa6f9d53b17c62dbc5358df31c6a376275dc89922520e543bb8d070f6e0d8c3238cff1d7642a4a9d8be31792)) (q (ReplayFast.packedGroup 6 0x3334bb2cb87279b4f345c54ccdad961ddc81c96d52ec61bc474f861b03fa5d946068ba516ce03a41b38ccd06955d96b65877720725b54bb186f11d3e5d945af899f933e2ea2bb2d6cb0eee40e4b6a861b29d523ee02188faaec73e4cb6587772072304c6138b712daa17f461c4f938c365b2c3bb8783207216d47c988632ec65d9443488651d3e5d244c68be92bd65d7c69783630b6a5a5c2148ccf271b4e345c357659f2623246ce5763aeba3e4abafd75f182933ce5d88c6517fe2e4c5f3837919e540c620a94209f27218c7e490311192368c818976310d2186cb6587770f0623243db97651f2e21741b1860916e62d747c98b62aecb1bc4baf576390d2186cb6587770f0640e4bb188c91b455d8e6328be5179656ac189898d10ca5d22818c5b5207250fcb65877720625d7abb0c60916d95d7e3048b72a0635b2c3c19031271b18245ae50318c3616d49c690310c122d7a818c609002e21a45b1461ba062168c433861b282140c630d9030aebb23244b35727ae4e308a8d1cc0f0b46302a8bfcb8d0b462e227d8cb690b462db230dc8c91f62259c4648fb12d961ddc30d8da30f3219d407b80f92eba14be338917f23464a74297575dad9623247d88da310c621a43c1886527cd186e4648fb11b46232443396cb0eee1e0c81c885d06c65d444278c39181a2e2c61d8b6b1752186cba9c60f186d3ec646496cb0eee40e43a3878310d25d4c43397571f625b54432886310ba0d8c79c84dd0f762f3c638975d182d1eee81c86710f7645fabaec7b7109e212cbad8ccf17295d6e4c88e35145229e495586bf18b62e3404c8b849e73178c2f38f39030a4ae42e5575390ce5b2c3bb878311925d4cbab97591b3a2ea2bacd6cb0eee40e474196d4aeaf213c42585a9181e2e345b68bc7133e312aba9c8652d961ddc81c831d2daa5d4abaacbc50b522f1aba9c867187a5d462d4974f981e5d362fe8b6cae9731142d48c54a9d75b2c3bb830b0f0640e443294eaa933526461957499d3a2762a75ce9d13b22894a75574798722f7c5d48bf71716005c61d572d98262e945ed8b8717e6005c60a56ff984e2f745c48c29174e005c5fa4f0badfe52547855697978650d65b08609178150466078b6d0c12308a9c6cb650c122fd299fcbf908322f82971cb830ece2f6a05dc0bb01054a265de969717b903ce5f8830d177500f6079803c95bb2b74619511f98761a5462540eb81d6312281cc8c91b4d3fde16882c3108125462f3878d1b9e1e1c6098d4112a231b44658d4f287e45fc338929d1bff171c9c8919092a32dc46348c6f18ce2ff41c2804305ca2d0455a87210bca353c2f386850afa1ce44fc82ab12a21e7c3ce887317ca529c1e78461136226b445d89831a4a2c24a1a8ff71a0225646ff8bae92a32ff41c2804305ca25446808baf21e232c43ea8a6b14da29c445d8a411206090441189db206e071c2c584232b7925465fe838505ca2d0457d8bcb286a107c53c8a7b14fe40e445d8e351482240c120935725c6206c23381d30faa062c4a84155a58601940aa928899db21ac5ca47c98aae0a9479880f10f911b7622083590dba1abc45b933f0fde492c110819d036e125c9f19231106219bc37546dd8882370417b906b271a447c24886ab0dba054c36d941119da03c4b9691eeae8b354c4eb88810c520f2408983c6a1d343a45bf574397065d064398b94a71b0bdc9c64ed99db21cf2b9fc3732bbd5cf64358bb28cc724842a586630c79573e3b695ce8b4f00742d346b18f02387a357c6af0d61429e3b690a6ae7723346ac56b3895a4a8aa9cd539113d23fe3b6838505ca0f3c20c88ff1add5a2e3d48fdcac23124c24c82c50605573e8538e671cf11ac635889f8a07708543bc961081ab307c5f8830d0dfa03545ce95cf0f2a40ec3d98c8d07aa488c53589832d66431605e90c50649573eae7960990ca3232ae7cb7d17e20f5438c81bf01aa2e7442c8c1f061a0c741bf8323130a35847fc954d91a6235c64391fd181103565f8953117ae553438b871909a2133c0df81e303b201a404180d50b9218fc33d8c8d2b9e1622aa6cbf10dfa1e5481d87b3191a488c5358a7112065532ae7c36916f955364c18c8d1e2a2df45f883d5061a0d8c1cd83a3064a2f5c60480bd24b6172495a8c62958f163c56342c1907e21042cb84af05821e4aa80d4410e863f2ca1d95ce8fcf1f943f389f8a8ff05e40bb83609fa73f4c43e47d18e921f44a3f8818840f1bc437a8206810f022c0434ab7956e2fe45008bc6897723a425d8cc0a8430c4c6668f769e971fcc7a5520387be480a6dac3971b69500e27b96030bc54f96045808d08a94eae60c8c1d1826141460a53a98f9e46729b5c77b10b14ca63458e64a59f053c034523fa64e1724863904381aa020a71ec30b1c793d7e63c8c0917ae2e7465e8bf08a470e548e8808903064f920d1d51f034512063b982270eda38c49948c63208648fc1cf8d9d26d62f2429181f306ba0d642409353066a0cdc0ef871329be13c47ac85e28a471dcc1cf92cf18b2318c8218c5b0e664eb426e8f5f03be1c4ca0180830966148c2f185210d813d7e9188f5f27c54dae62c8c630eda38c4859831d0dfa38d445d8b3d15f207f4b048e3b109a4dac16d82e116de010c1b9823d1e9225440e9536b98b24dac1b98b6ea6d707f445d823f0086) (ReplayFast.packedGroup 6 0x21f45998a6b14e241fc71a89032ada1f3c5f38bcd24522e4aad9c7cf223d557663b95b31c6e5b52a4cc39f22952d0e9118b43174d50be7fc8bbca73b2fc46198b7d173a2eec1bf80cd23912aee55d91c501053c1e7ff82db1e0d4e562ae8732a63b2f746168c3329322f0c61483132bb54c460ec942e89074e545af40d581aa2eea05ad31d261e0fec1ac8dc109060b0c98886af267a471412188b7273a21ac3ff924b2aba02d419c531d86b21244161833504864c722dcc84b10fa16e438256ad81be3952b51d59717d527de4fb8a78ad4321c462753298c8a4ca280ec30b0de20d9c3a7901ca34b1d3c0fe8961131a289453b82390862473c2b386c29f0f5ab48d240ed8de2449c7c38a79062a0c5c71a8e31069a03b46dc4d139a260caaaabc07500ee1f72846c30b039642328eccc6917d64764aab5619ab2e20126bccd790645565e4398c7a9e7741341ef8f3aa99b13d448654b39bea45444fe548d803a13d4951543190d631ea999d5f72882580c9994815a6a210fc3a1881526670d5c99953f18e7225129bac1872bed3b6e020923c87db027442f886d194e0fb443a93f087db027442f964b0b8e4b64433886d10ba4dd43be88e10e8e50c41fd81e71df238541f6871d003e1e5434295971db5516e12a8786a6eb0274653825711a61e1a12bd16704ab095c12a88670f864dd43a3802f10da219c333940d2d46171c31f887d14da2904640940d1df23fa29bac86704aa503412b886d10be0d8c1d083a307364a0cae2830b26ea425c05e8c7f10ea53b29bac86710da48f642c885f0746238285ad0e10e193af65b78369179123264648b61173e0dec5df45a19746107c5dd425784ae1f3412a877b10b23d041cd83a306c6470c433886d216a23843f585a1247a1d0c75e8fcaa47b21b40f988750f6e3a7c6408e39179d42d612b82550ef6470c84b86670cc24474a66863d2c061a9c351943b1029095e12a85a104ae084c95345a19e820e6c8e1877b10da036c35186612281095e12a877b10b23d041cd83a310ce470c4368257204e23841b1873f0e7a09242d0808b09f23af6a1d93748b4327e42798ebd10ea1e548cf8e9f0b9602f4a768bb284af425c3338661223a420c31e94b32c061a9cb0a42558b423d3c4368875013a5d74b0687b70b421dec433802b04ae0b5c12a836319fa42d4aa18a711206523481b903884af00ac91e886d10ea5d7404e960d1d3e16843bd886704ae094c1b181bf19fa42d4aa18a6b2c32260cab7523d90da21d404e975d2c1a1edc74f85a10ef6219c91e425590da21d404e975d2c1a1edc74f85a10ef6219cb6c8255247b07cc67e945b216a550c5358a711c6a240c91e96a129195b662d0809d04864a9c4178faa8b431684433940d2eba21d463f8bb318562dd4066860917e60decb6c539391ae356a2d0c3a30b4139a665883df272639a2baed1c301395d6e27c95e8aeb313d439e409b8e422e8c5bf8bbb2146107c04d4af58eda130457a56c386f232cc1ef96c314d52bd63cb8af4ae9b0e8c7a053838f024e0a884c42922115d2660b974798565bfe3048b74a4af3a7c9428ff924ae55aab7ec08b033a1ab496153998c122dda9aed39908fe4f1c9ae5489a912301ab6aceb318ed45ae8b58c84ad6f4d7c933d6b70aea499ab65ced126bd5a464d7914ca50f2ed4b488b7f250e2ebab1ec60927554dfe9bf8b7c9e3b03342f68df514d627a44c185c32406182425a81bf182a306460f8b870f9e4eac78e90f0ac3f2e9cadac60917494f363cf83e11b8948d6a2e940b20724f3491a8c9514d629944c18d2529d62eec5d090a31cf153ae1ef80ef061a563a9f3d3df16ca58f45af53dfa7be0dfc1bd8b84a7bf2e8c1c28b7ea79b2d7c5be939581862d8a9afd2c302aa011a91ac649155e2bdc59c8bab18aa335c5f050399d362fd27e4c4fb0ae2022c9a14cf3985233cc60a4aa990b22aa442e4f939182259a79cd35f0dd12b4ea3786d091932b4c9ef8ba28f7700acad3461b8f0205cc297c86518b60104a3740e38f765d743dd88c91b4621a446487bb01c6218c7c9861b2d961ddc3c190392dfe1e6433a80f701f2219429793e6999b3fe45c140e390d23f240718b2ba7a22f7a16cc86517d1038e7e4886701c65d3461a40e39f9233343dd833f0c365b2c3bb87830e8e40e4ba38f391572319457f8b9316e62ffc9ca8bb10086072c1bf89851a6e0f2c1868d6110a2038c9cb92350dea427c16c8b2a9e7340e4b6587830eee186c7e48ccd2e8e23243dd85fd002f2dc45ae8fa7002e2d7a666c8c91b461eea47dcb8d0d2a2e723ddc7bb2d961ddc7e147bb90ca2f3c4328c1710c621a4b6587772072219430d87830f763a749e688fb188a2fc4b0f8b7c91f707f474e8b7506e623ec2728bdf0852508247dce9d25562894ba485fd2df91eeeb6587772072232447d8ccd10ca3a74431886910ce1e0c3a3975910ba3ce43db83630f761374bad8f5f2b6a2e540fe92ab1eee28a45ec8be114f60262666c8691f26186cb6587832072309c5c48bc316d22f7454e86f106e65084431949891f721a47c9861b2d961ddc81c88fb17622f3461496d529d523ee74f97631f26186cb6587830e8e1bc46668c0b17122da45d39469153a0dfc47d4ccdad961ddc81c96d5199a5da65e09767978a17f45b04ccdad961ddc81c96d50f06))) (q (q (ReplayFast.packedGroup 6 0xcfc07f539da8b654129c1c01d270544ce1899132a4070dec901412d861a5a3a06bd65f1d89020e06b8082824b049404141218242020a07bc0f7010502de05b808281430284041401b803604b200cc019025903ee00c80fa81fb006407e4d6f97262dcc60a8c731ade2ffa6e4cb87070a37229b8cb6916da42ac5bd5369971a19245c4535d82522fe2944cb7716ca2d747ec8b629e7307649bc4e67991a4bfcb02889e953b399c70947af8ce617240a88f38855f2b741578f0a889317cc5fb430399d2227a157cadd15a60c0c3c095a12a622b743d787a91aa2217c1578a9d10e61edc2248bef2daa2ee45ea8c072b1a2dea224ca9d060654c43c088731d3e2b74ad087af0f52354442f82af06c621c43ca935d004e11243db848d2efe576443f868514d629c46a985e5130638d4481909301be4a24ad296e92902335c5b0535d8f2a1ea44388a9d15ba0c0c3c095a11aa21ebca98885f055e11244398e9f0f6e39a4bbf4449a64a112256ec3030f022a7467587a915ba1e64a98867510d63b6c33985c92d9a4ae435685e295bb0c0c3c08a9d10e233ac3d887af0f521e5496895e12a62568443995c115ba0352968d1752c5549d65b792578bfa30da8bad06920e74b4460650698bf258927eacc0f1e3b183c5b64d958c1e2d8256ecadd17522f1461f8bf7083e56ca56ecadd0d2a2adc5d54adda33229dc6a98add0bfa2e946588bf295bb2d7c6588b64958f2dec4d4c5fd18850c0e18187a90f5e21ac52487950bda21cc4d48c7725fe3acc733964c93531ea4675887110d626a456388730606292454e87b30f2a2b74bb88d951e392b76a228add0d2a3dfe5d580c317c13c7600c86730b92178c9b881510ae21b9a6cac7a910e60c0c5248a9d0f2a1a1456ec48d2bae05d644e817528d52b1e18187a90f5e33ac435973f13510c0e675830313520e64561870f10bd26a63d7886b153a1ea44d4887328b926a652483030f5e21c454e87b10f521e544d48bb517562ec48518b7f174e19248f38b330eaa29b4532841314823494af2881b113a2e8c16b868b073249d420749a994920c0c438886b153a1ecc67587b10f521e542f689a9185a30a4a058c231712302c3e790f12dca2fd4612839911ae067c1fc961093531ea42f68a49060621c43ca8ad3158e2b7432491e714d629b45328e31148234945b980c316ee26a4687c873170526a63e7833f21e2462c40d82db1352197c5ff49a9919e030c599889d02e210cc4d4807b007253d256ecc4f171a312c3e790f10cbe2fe2563c7950f520c0c5248ad30bda182432f8c19182a2e1cbc18bf294930c0c3d7887110d62a7467581310f521e545248add186631546468649183e2eec7bf8c8d10fa29c44818a6d1482321c63c8b9d0eaa2d6458886c70cbe3024bae83df21e20de417296b10ac21f4c78e936908d1292667596d9148f21cc06a44cd971a577462543038606292443587af10e22a7467587b10f521e5426695e1148e2b1c63c8bbb18aa2e745eb8c330c920c2c1b3887d0332333a563ca472bc21124563975f185111265d590a308922e9a563ca472bc22b1c3e78b9717a230b462794672b020c2c87591e6958f235c599863f22e91336181886b0f5e2a743d484cd148f32345dc8c7717aa2e6c97f9784899b21ac3d787a90bda0c0c524845b10e22a743ca8ff9099a291c4508a7914ee29ec71a8d5314822b1c5d68c5917922e3c1858fd4958f3c146278c4b20d2303a523c87110e65a9a181ca4706062b4a266cac719190c0e1818d5114910c0e5238a4910d62a7443887b319d61ec43d787a90f2a21cc20990731a1e13340cf848f0606023418481550dde1a1431f956d273a36545074d0fa0e60f249e381531a1e125c1b1935d0c82495cab6535da6ba1bbc2b986e89a1f17b416b8303011a0c243778d0f2b0e50246e2956ca0e7235c2664a47949221ac3d78871153a33ac09887b10f521e542f695e110e6343c9d98a4714da29945208d25141e3cf40b8889b2bb610a49eb90db15362b948398be2abc3235c3399175833e45d2563cc8717762e7460f8a61158e318a524c7af10d61e543d48871153a17b452488730f6d2926af08a492f0241fc5ff8ba3170a2efcbc2c30b06ce577abc0ca492f022b045838b4d18e62ed45cb8bd127ce07f47c3578194925e045cf8b81179a5e0e3e790f0af03566cad9809b176156ce6588a0107be299406f95d91a4a1a1444f85e52b655dfe83f8bf902522ccab02d60519194c962d08b9ea5932b045838b4d190a321c5da8b7717a24b24601932518595df65e68b9317fe36ac5f3577b97f2168c5fa577985ca3b9c708577794d622ec71457759c2638945f95773975647245f04a9d90d62a72bb8c673247d5dbe20a92f895cf2b9c5b28b8506e62efaa71cc8518ba2fac5bb8c0329c64be4627576d85ca4a92bb5c1df03795d8e34a8bc5083e2fdabaec7551d2a4af483f8c08953b21cc6758a9d217a2a7467587af0f525c6cb9fc8e110b25b663878ac2abb72e3c3458b8c953b1ebc43887a90f2a519454e93ad10bd55b66468bef18ee2e6c5bd94af17aa0c4c97f973ea63b55345be5245989e2e3462a8b6d17c22fe447f8c0e953b0d8c1cf83950f6e1224aae956d27362a743248c4f171a1d549224a9d953a4c72922cc4f171a2f845fc87cf24894e6e9cd8c28aadb) (ReplayFast.packedGroup 6 0x452c0f5801d28261352238c013072a368c2e385cb111611c4041821b06b222ac58284b38cce4ad443b81db2db111c600983952296368c2e3834311162fbc093912924c221f453588bb15862d8c5ed91c31706010cb078beb08e207cc39c84b30c66152433f865f17b20e1471444719b460d0c1ca912906b234044558183253e13d423885e30e8a1b6435e40fd830603f2093c1272d612416482870c824f2c147ae8bdd024e2f84009863f0b8e2fa49a684ad0bc6179c35486ad269e44844d5534d86861dcc2e390830b92368c45f83950cbe020c26a919f043615341ac8d012e6e1154165934f0f252f860098f5d17ba2c14093960d1706197c5ec8cff17d618fc5d082d917de5a9cb618bdf17ca171c3b990c709a2500c5918ef116565cdcafb854ba1120d82093cb051eba2f7431f8a9b164a2b945de8127119622fc46b8bef17e22f642a58ba1209227f22a5cb05024e22fc46580131eba2f7467f96b12e362f843b994390a96236c43b4be180263d745ee8b05238633fcb58863f2c1e2d8c2e384b5177a049c46b8bd917060db445f8bf111962fbc5928ae517ca498484188db17c2193c326934d14f23a4c71a87050e1a21343798cbf01c256a29a6c5c70b9233fc6de8685257657c49c59736824f004c7ae8bdd160a33fc31f8bdb269a2d8c09393d19ace171cb8d817b0a9a3bc29a6c0131eba2f7458288590ef62e0c42e8363139e2f943a38cff17d618fc5d08e9f24c617242e380bd096a0c9c4c28a1f20a22fa43cb886517dd4bc63b68e949ebb0b645f786491ae74d345f44b2b802603dc07c821b0e7e4d3c5f4469d8d3a35ca593c7551213333c4268e3a86075a745f8401397b65884484965f17b62cac5ed830317062f649e88ba106f22c14b9f88cb17de123420492f117d22b7448495df17d62d8c3cc84d1099e19d47788a0f01f2004c38c965b037e4ad48fe85c912c202f4593401390e2577c42b8713060e4ad499385c902a21b9c3548013095e09c47ae8792860f09b415481bd05860c1a9e8d2f1160a2424aef83952b862f6c9e88bdf264e019c0f393131de2385419c84cf0cea0a642e2808301f206f4b7782170dce1aa44d5573f960a4bc4484885917b62d8c42e8da32bbe2fa42fe8bdf0f32134426787130cea1ebc0348a0f06aa5b6613681bcabbf1df467e52b3899e283e07b867492134acc5f58303170624245ec82e5177a0db45f3875503fa2f6c5b180431c52257c6928be910d6262c3e796dc921324246b38b0492132c145f3830317062ef49598beb17425a745f8953917b22d8c3e783671d3e1d540fe92f115362c9457288d717b617f40218bdf10b21e64b7e8ca7099e19d407d8be101be028472a8cd5131a264471a81c1202e35845148a7911d238e411f8733141e234448455398f9e577a959d2b311a62c12959cda725e10c0e97887812db254e45ef804117de0c0c5f58d4b1a922fc2181d73f07422e84a9c8bdf00822fbc1d1848d25e21e0442c96d916c62f9c18188bf25662f8a181cbd9177a2fc43db87cf060554e6b6c973f07423a7c5b183a317b22f9c5de92f10f025d745f585f917c656845f887b70f9e54e2baeccfd16095cfe78a92f0adb354c497846518c7e1942b6ac6750b954bc6b4e92f12d632f7cb53d3d117b5597e32f8b04a69b21c45f052f1aafa038c5f78be717e22f9454d8b2515ca4d345f0965f28a62f6458288d31b463bdc5ed95911742498c5b193e7170620e450294bd14d629e482687a11bea233c211842125e15a3e1cd94c6acbf2f94abe80e317de2fc4b128be71a922e0c3a7965e9a93038c03f8f4f0f06232467e8d48acbf2ef49a68be12c4a55f45f38bf117ca07f4b2f86850d16178c2f28be309ba037c4698db910ba28945168363203a264c5d0834d1ace1edab2fcbe7177a07f4b12957d17e22f94b2f80df0bce13746dc8a251452407453d8ba11d0636f2b2fd57d17ce2ef40fe8bdb044e597c46a8d9d10ba2d8c74f926306c6010c66a565f97ce2ef40fe8bf117b21edc6de836d285555f65f3957d2cab0b645f7558fab1e2f72b26c8d310c15886b108bdcac4b2f745ed96218c122d8aaf0c87107d923be3c087188e532134394834a8ae70c24045857311dd577e1bc830b083e577aaeec6ab0bc5576e2b582b3122d1e6e3af879b03924202aebc17725714cbe17f88c508823704aeb8a8302ee4cbaaebc441072e1242ad8c7db2b61330e7dc922d19853b562118ed4ab671f5cad8c421113d56961be8ca11aaa32caac6d26110f9561e97a8beaa8eb1a142f09475113936ce3ba8db3240112ee84f87070e0a071425d543999d65cc246dcd990d46198446d9438a9eb29ac5328e351a4a32d469d928aa99b488c7f3cfe7273d1e463c896aea8d721ac63e479184ba1c446418c1b2ca253d463e87470ea631d43b68b990f2221c46288865191246cca6685e70bca13d499b86ad0302061c62f80bb28d6020c5e99109176d5336a66934f2ca9533604594cd25211e460ec820f0e321e440de556d807a541e09080baa9eb2fb44398c7c9de30c242b88ef085df19bc95a86d90db60bbaa35c7530eda31d401f8b98a4d70e14935471f867e1c7a7c3c3651f0d39a618e8e68a8b70cfca835445861658826b7c5ed1add1f4637887d0a7af16d4ad853c786f25ac2837c36520dd4ece429802c81ff)) (q (ReplayFast.packedGroup 6 0x1cb2178c4232b950b563228c5a80e33d746008ae12b0a30f4b538c4d00e22f3c5ba836f05aa2ecc1ef830b09b6168c615924d15520bc445e8c8089b72f3c5d9830b1eba30041ef8b751d463a746af89b9185629ac9268df485ab01c45e78f5d18022dd41b796a7189a561461e962115c201fc5ca9747249a0b5442784db07c60bc4640886f002632f420a811721dd0bc65e78f5d162e43ac44042d5ab0a30f40389747249a2f3cb108b9503fa3d746008b7506de3a8c74e8ae105e20f8c0c882d510de320458b91e5a3ca2202926cea30c7e3fc62e485c72d9a19d4b6f85e289b72dd45ca80431d4656440388bcf1eba30041b796a7189a561461e96211d3a2b8442785af0b62136c640886f00261054aa592f909ba577462d44db979e58845ca81fd1eba3004ac68c671c4226445818b491ac20d4e65f823c85e301c45e79621172a07f47ae8c0116ea0dbcb538c4d1d463a74ac68ae118ce1e8c16a886f1902027c58b87db0fb256fc34d80e52856360a16ac0132ac65082038cf5d18023fc45d983df2b0a30f4b7f96a72c423a8c74e8abd2b1a2b8443c8b7506f6183c62d88d32e7e135426d867510b25cdc42e8ef701be03e41a987470d0a1aac3548355172a32044fc804310ee23f415582d5026219cc92685c900d601c4211818b017a413449b811085ab01a45ab82f104ce172416a863f0f9a395ab9fc0650b32154c0bd57378bc612b47e456ff9fe2561461e8ea316ea1e643048c2a9fe32b846d188d31fe15b661ca8798ad4f1e545708ea3013a5a9c7f856b190ea049ab53c66b19f9036e3c1807f01b53d7660b96a7176621e48c08c7d2e922b8446a96211d463a7455e958d0f2a3d3c4b38b951eba56445e781fd06165ac461e885916ea1e64021802f0cea313406f8e5519aa26340e58d9b13b2405c57d8b411e4616c481756b1ab0a305ab53cae123023a0c63e569dadfe305a80ec30b039640748d256719d061e62b2fc609182d3cae3278f2aac433a8c638560f8c7e355a341c5970d054cc61ce82ff08823e746c68df706b206749984d6d9ada26426afc30b1abe48aa751d44315c2460475155c390de2fa24dac3e3113e2d3c53f813f1369563e0ce88d910621664b85558d8f42319aab8c60f18b553ce8558c2aa7174e2c5ba435786ae1d12a09c6a90d5a27e29c5c61318f93a8e67f8c7c93bb5964b384683918a3a8a28acebf1f3a0e5c6a191c501f203dc4fc84f1099614520accebf13ba0564341530ba61635229abc8bd1ff14d3633785c8a5c70bf495a512d91b21fb489692e2a677236435486ad25c71fb44fc82f71081498e27b80f92c0e03da128c1d704a1493663387a32b7d47de46a8faaa0cb10f421f89f89ebb2e545ba838518023d745e78b75172a0e2c63e945328193d765ca837316e9124e46c930f092612440cf82fd00d137de35788b682fb37dc0be80189bef02e40be801a9b1f30ac8f38c4c9b1b231c6fb496592ca1f648324d1da49a0d62677c36b061610c25f0c7d91a392cae20f8a1496031a6c21188a091071bc450d8d5313b235ec18f887e8c670f7c85544718d0a1bb216cc3991e99049e5b181272b1d004e5b1801319fe2f8c093860517b9049e009812719fe2c12093c883170618cc5ec8beb00260b643b98b0117c605cc5b1847117420dec5f781271bea29ac45d93c70826452c1d28bdb2c1e010c71485fd03e62f7c7238b2b06c1220e00982d90ee62d8c5f0861b11052f86582847117422fbc00982d90ee618cc5ec8b63024e2a6c5928ae519dd0b663198bd916c611c45d0812700262a6c5928ae505b21dec5f08bef160a33bead0960d17e22ef400a8d8d1d1e3ebc5ef4be180260b643bd8b630082220e5ef81730bf22f8a16cc47124c62e0c5d08be516c618cc5ec8a9b164a2b9416c888317de2f845358bdb25c620e216cca7105b22f863198bd908e22e840938df517dd220e0108b630c662f640718beb23fa2f6a319c2d9002618cc3b98d51160918ce00986331d1a2faa319c0132e9a2f942388b8324c6597c74f876116c611c45d0837f17de1e5c0938a9b164a2b9443e8d7914d60f941f38e9313061c343838327017e374c48584bf17b511c616c8013160a33fc319839f07420d8c2388bef11061dcc4468be10f662fa25f0c4710c660d8c1d0839f160a004c67f8bef11061dcc44689ab0e361344a7949ab8662079c38a92b50b9d223638c973103ce077cbb8488b80861dcc8fe8e29037e07cc38c8e4f0f2a1f34599488397062f645f582e50d8e2d8c5de85b5024e2a6c5928ae517ca49843b0955914d629b45388e931176290448195711d2a276c2b086bd110647dc44589f51982010c65581f91c51222e2c58bda910715845ec8bbd00261c845928ae5083e106c6c746bd883a062c2334633960a004c5ed912917d62d8c238812715362c945728cef1ace470c8a5885d17e21edc5ec8ae71706583c46582e500862fbc9308b332b1a1f543eb8a6b14da29c445d8a4112064d5c97884671ce6162c99d4471824e004c1ca912908e218cc06c91c31b46452cb0790830d7a38541e4888d17de49844418a6d17d22904582865f283e1034ab891c70532245235ec013072a452c6d1912923862e0c5b181bf160a2f6c5f581270cbe232c5ec8bef23fa25846a9958c8c67004c23881eb872a0ce419b82a32386) (ReplayFast.packedGroup 6 0xf1a27ec0170ee613f44398c8117662f3c5ca8c712a72300227ec12709125174061910109f9026e04d81268cab466453c8e3506960d2420f95b9277511d64398bce813712240618bb101362e7a1a9c64f121d005e45f80172bbe0d4c226886b2c6d113635585e30d6a4b0a1a9c35310d6005c7c988bf10ba273c23a819d089a22dcb1b85e30bca15fc222444d90d64b1a1a9c86b002e22fc4e795df2c6e1aac43783531bee1ffcb5b43538d56005c45f95df15c2178c9af8571268506ee3e98654802f22fc44c80170f9a06ec6b395a110ba1d1c1d0835310d621bc67f8863089a5034b7a81272d3e31ea226c863089a5702232c069256a1b942a685c686a706ec45f885d07420d8cad08da31ace113400b907b10da1e1c3f1886f179e0d4cb1c41bb889a005c3e6907b117e21bc4358863116256846f28e9d08ca1fc43f78783104a20ac41689f90dca1bb40ce8aa9081230f4a3f8221037606dc15492b52baa33cc615807124d2524a232cde5117e2174ad08017116221ac3c387ff0746499c2324de5917e2174ad0801711621fa43fc87f70e6e1dec96189f928fe06741d2499f81163b4246dc2d328f9113645f80172b42113435588db0ff21fdc6a08de513f1236e45f80172b42113435585e30afe119443587fe889b1aac3f887ef10565bb20b3c6ed02ee179200bc8bf10de005c6b38da302ce1aac45b85e31bee113c2f28cff2af51116abc84fa82cf059c45f80171b465da20b3c0171ace21ac600886b187a11144318166888b22fc43780171b46359c83d95a110ba0e84436836306a658e467f886b024e3a8c9438b8b2eda30fa1a9c12706261d1c39086f10f0e58740718415289a11141e784150de21c8418981fd2342236c4c689912eae286c4cc8d61186a303459a8af316d638341dd85af0b62010c08b8352888b2e345ae8b8b0b52477a205c79723f1005e00b924d117e21bc093907b2b4211345d88c15088a2ffc4cf8c3b0d56350445b88630306102c63b886b08ca588474e87831bde2e4a4cfd24d089a30542fe8b72888b21b4926844d002e2f345d895a10e8e22fc42e907b07461e1c5c980e3088a31dc43596f900e23a7461d97572119113645f885d06c6568400b938b249a21bc093907b10da1bc422683a30f0e038c222886b2df2267c5e78e691716310c7ae91e09cd31bc4bab894d12ea28a44bf8e69170e298c60e4e6989ca17f49558b5c933f2e7c5d28b5f133e2dfa226d07b0de2568400b886f024e11345cf8ba5174639a43c18b7f2a96137427295dd175139a65d28017117e21bc5af8df70d5617f45d4444da0f61bc445f885d06c656843a38017271621bc093886d089a1e0c6fb86ab2282218cbaa9751186a30fc5b58bf7181a2cd45798c430b5e0f2c3cb8cb314d640ac7348e93019207147069074a283049ca4597691ad610541e586f1117e21741b193df166a2aac8a0886318854f7e20a89b923be29ac659886316f537de45b840b2d95113645f885d074a005e92688bf10de41ec436886b10c6568442e89670736113422588b70d560e6c61e8bb3189a16a44b38e9d024e005c63b8bff172630540388dee802f259c09380170bfa5cb2226c6af1bee11344fc93430b2e1e1a9c5c86b10de52a4093524d90de049c926830d2e794936435907b117e4e2c9ef8cff2842259c4318bb318fe493463d5421a71621ac5e753df90d622fcb70885ca7174e2c43595a10ef62e529c5c33f27165cf44358c3d19fe5b8a9c5c33f155a21ac5d9938b10c6104c2e8886f024e21ac83d8c7f14c625fc65c9568a71721ac45f88b7258f1aac61e886b250f58d4b80524dad863002924c19d13f11116221844513f21abc2cb94251d2145061b290d7284227644dc8975040608044d7899b14d625fc6fe83b919620c9409d825f0f3a345a83dc86b18cd0c266f48308a0630e148014ea79d4e1c12764c6491ac52ab6ac08b5f06e62e7a4a3cb6d019a308a46dc1fd2061119645f885d2b421e1c0aa92c30746011a118cba1036321cc5d940b391324a0c5d78bb516fe1d843cb8b1d15be2a541d7846521ce550443f8aad07b208c40d88e9f2d5610a47fc88d710ba2d7c5d28363212602cc3048ba68167286c31f83af0b8e172432884b5210602f442586f50de61c3446d97730c9a3e8c65f80e1016508c65da8465175e1e5c43f83d9155a439c44c8bb71ff23b245bf8761174a251c2da86c70ec21e5c58e8adf152a295452d9061143629044e68bab1a4252dc29e858b09ba1c3441182310a193b265db8b43974e181c5d2446594d6361c5d78bb516fe1d84232907a928f413c42a446594e2240c6a983af11322ed45bf84651d3e2e7c91484291ff22e8c46b885d06c6424a232ca7112060ebc5da8b7f08ca197c2468ba327ce3b22232c8991ff106c65d78797024e550455683990c7e197c5d6864516862eac8a086b3258e41949ee4133900a049c44c945d26461e5c7fc81330cbe5502099c6c7024e201499180c317522dfc3b08b1d15be29945388d25132e240c7ff865f21de1234943841905ca3b543ea846108ca245c65593df0266251c4b683bb077a066c02a81b0a1df030c5d14fe79fce2d2a328ca1b1aa61c14328887c9e4b304c5c38bf3140a2e92038c071182d357e2118f24997b0f8c32c8d5695c31ab4924407180e24e2a26dc731057a)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x13f4afe867f00ce155c66444fd8ee61e62043c0870b962b0c5ab94de810f18fc26780f7010e30043c087b5119221e46fa83df14e2240c63d84fd2aa5021e26784d10a5621e4a2184cf0c7e005c95a86732bfa021c2f1450f8672079c28783368c6f034400586368fc71f5434c8a8a8cf71f344098f8b0e89101676084051d82079c33d833a8f97133c38e467b9d82079c33d87bf0b8a1c723dac2ef176e1bbe5af861317490bbe1d282ef16a62d7c377912917691bbe5d48ba5100e587c8a5803b2db50bbe1778ba70bc356d45af42ef973e2dfc5d1959b074a0bbc5d881fd16be2e942fe8ba90f3219d442f885d01be1e1c41988d3117a00bc5d68bbb264a2eac259d42b01310bbe5d881fd16be2c7454a8adf174a1d6c02185fd17521e6442f86750efa037c5da82e51c52257c6b08cb9248226cc1a6834b0d7a106c18b83152d8107be0ee840910ee33ac1834149805603ec04588af0ee6452c1d2820f03a9021e015929101ee232414f8087191a2eec0f78c80810f05f406f808702922ee2043c0df010e21cc0f781271746428c9104087810e2eca14fc77322964cdcaff83a5042608960f18252810f22bc0468087044a0bbc3db93bd0b3e1e0414f81e3224a0f1a14fc123053d0bbe8c78a79179e38d470041ef99d621cc09384090f6e444c2c4825b037e1e4c154857f269e20f20a4d60517aa0c2c1a48e3514f2399c44f8c770f9a31fc99b8ceb04d21e4a01dc1a105de00ec36c866f0ce617942f182352322172a01dc1a105de232c46b802b002e171c2e480bd223a052425684d500ca019c4448f512466537c2f286751a9e1a1499b81ef0ef65834b3a821311925034129910700760f1c0938e9f0966272c53c8a771306354caa08bb92026301a259cc8d23922eea0f7c5c7029212b42e481a109aa019491994df0cea0bbc465801711ae373c0f782c7177507be46b93e70bca353c465801703de1784259945c8bc3172405e85c7096a1ed2259c7ff024d07be354908906ba0d8442b9374829306842e480bd0b8e420c17788cb11ae005c2f185e70aaa1aa4356806500c6055c4fc92b90f96135400e81ef0292217c486839b25064dfc16384b329725172259d4890bc22e446338c6905ca21cc25981268bc3586428296c317250b1e6468c0918de1f8c6434149817a00ac42b81490ef6493c108824f25064dfc093938505ae0b1c3c9940d096632349fb8c0889670c34a4483cb08320dec1928da108c1052688e80bd27ce1e1c89081490fea57d41e38c7f281a12cc09342ef85de178c2f386ad0bc2114495c934c8bc30bbc2f186ad0d5227e42f388590e8e21740d080170cbe0e6c1aa878708fe19cc33885550b9612d489087f5279e51d4640455596ae48cca61447f8b8e172494e86ef27223bc2177c85d06c621640d08017232a02f4177865f07362b843c3929d09ee1ce496189f90bc20d842098447024e37fc31f867122d62544318879709650bbe42e836310b21d1c0d08017017a0bbc25a84ad1cfa4644b66919f00ca4e442a6877b02f611fc44b85550f6b0ebc439940d172a319c8d88a211a6e08c40e593c3064d1556093945d0ffe2e746468c6f17ae2eec6958c8685df02f442e836310b2068400b87990cce171c561877b09ee1cd427a866f256a19c491983a50a4a537cb7e85e513f20bbc093887704d21e4c3ca945d096747240598bba8343005c0d0885910ba4f446d183a10cde4ad4338878708a2464427a87390b96020c19893e9096511462f185e70d5a0cbe95c957909aa172a0d0d71b005606842f185e70d521ab436c937313f2172495c839506860cbc3c3821d27ba236c3a2432f84224cac162824f03c2075c03484cb01ed06864658d67002e06841a1885f1a5a0d8c6e7832f08a218fc2aa8873002e0d0c46595c51ace50346338e9d18fe32046cf865114ed1556ae281270f6e1224aae831329124bec84944518b8e5b342e4432f8342217c72384f7065e171c2e484d50662020c2a68f432e710cbe7238d2d1b9e217c1b1834311965c6c6b380170c7e198436c866f256a179426a80df02fa172c197833101064aec229826b024e1edc259887703e60c1c3ca83050f6a200c2288b6116f653d48fc44518aaa1144af14803990a47645e847b5977e301ca7a95588aab11445ea8a8521b911461a694f513224a3c6b08c1d24262e6a182c825190d0686465971b0056005c42b81a126e6172c33385c70bca4ad40be830515c215543c395f109ea1ce44fc84510106111c2594555a9aa54cc108820d289d0c16333866f25525c6c2f2817d01be4ad4465801710ae359c01592bb0116022422984510f0e4dfc27d94f103c200740938225049e0b5c2aa8803060a00ec3c94555ab8a50342aa8c8d18120dbc95245559df252241b787b51f9d114695a88cb002e13d439c808304d612ca0d0c7471196359c00b84b5232212b4033866f0a9a15542e4866b010633cc34286a90d5a178427d95a30ef61ce40d0845110e60cf4a0681bf12a21c3450c8a211a4a00844e58017183e4c745ce495192a22e42228c45121aa21da679d71b1ace1794ace86e6917f0fd4626459f979e2c5c77c918f14f238d47188c0118e2167c5ca48b190e6319a416c649195120966468c0918de2f5c90c8b9c8fff030c05947e3ad862e723e9c30b083e43ac65846b58536) (ReplayFast.packedGroup 6 0x27491a40d5900e32040f58c6f10ca32340f788d71812026c5dd83df173a0de403082e507c2292418281bf036e21cc079848901aa4c3442b8e5887c331bc3b98a46860b3204439806103de235c0f58c6f100e320438c877310ca122404d840901e6049c42b8c8d18122eec1ef8b9d06f2307c3b68307256a17248628b7d130a366c0218d61135e38a42ea8fd8813701840f788d7100e32040f58c6f10ca307c04d81df0e321c743b9885726320cd40ab830509a21714439932716fa1224136976b042e17f46228ef11d9e33ca182c01d098e21cca0f406183de07ac6378061013657acb5a888d264e215c0f3850f0e3a133c041409b990207ac6378c1f19d65ad435e4061973a07bc46b8c0905ca32040f58c6f10ca323460f876d17760f7c0308795149233ac3d987732ee2584c8048eeb095a3c0a030cc8103d631bc4328c8d03de235c6048bbb173a0de460f8b7d01361c740df954d12c20184480409b96fa32044398c1f07c22e7460f81ef11ae30245dd8379100e32040f58c6f10ca1db426780d50ee6026c507902283df307c0f782c7a0462df20f7c1eb18de57ac4e78c79100e32044328c8d173a21741b181ef17ae0b1c0fe8d672dfa2eec3cc830b0cea21cc06f92b9024e0d2c2e483d50a5626320f7c859194e21744e788650cbe5b646d1887315c2133c2688a0f08fe1ebc0f792b4858f2e744e78c7917ae07f442e836319023024172898a83d73204b0495eb1d76049c4038c1f173a1db43cb88790dfa320433d84b52106327460482c7060a0f3c99c8bbb06860e5485a87cd0f0e06fc0f5833501b2507c2068299238e1e4a33dc6671d76049c4038c1f173a1db43cb88790dfa320464e8c09058e0c148fc933917760d0c1ca8da314d629b43e687871176290498e92f116fa171c0df838500864ad43378335238e19ec95482990f25327675d8127173a359c32f944892a319bc0bd490190e6049a454c8d71ff1228e20c8e79018629fc5bf89032005222e34a8e568d8b023404486c49113235c6ac483daa362f5a35ecb7d07c3182461943db8c1e2e3a1a2c2e5082a0c4c1a28e3513623dc485d8c6084c7021c64080172885072675a8df4828f56246a341059e8627e2043cc7b16ea021cb2f8c2a810f3fcc62d8b75039231fc5a48abd1606051c6a88c0110be0d8c131810517662a4c5388903010e5b8420f89fd1d020a4e0809366810f1f543eb8b031692072463f8b75028e3be47f98c5b1aa2300442f8363020a2ecc1318a9314e2240c456891112820f7c5358983111e29944db87cd044e0b94b6193c7229a0e944ed8c672936226c08e8e4f10ea086c62680870c5216a461e4105828e3be47f98c5b1aa2300442f83a1172a0b941ca8bcf162e098c1b18b75039231fc3e6873f03e60a4ca068c6710fa1d845358a71117638d44818e29069a04142334293828e3be47f98c5b10be0e541d08b951aa22c5c131836318022dd40e48c7f111a305c3ca876d1116362c43e4263828e3fcc62d885f06c6354460085b516ea072463f87d50fae098c1ca83a1179e2c5c5ca82e5052626bc4d68d531a4a0f6c41e86bd07c243d241ec13107c621fca0e87952e611af65a48abd114634821edc79d0c9a21fc62688751d6d0a4e949846113b61af4adf8eb70c9a4272131c1471fe6316c42f83631aa230045ba81c918fe2d2455e8b030faa1f5c5d983df107a29ac53889831206223c44488a9189a1934456864f2b7e2a3c03d8cab252625cc20f84192dc20f6c0e3800f04c60a4a456c42303164d9a454d097017a4724b584889901a1e743cf967713b6062cadf483d839231fc1ef8ef9028e1f34658941d0f2a202c4048fc10c7613747278719182e12d412281bf172a47f402189008393051c0b99442828f04540a385091802072477c4509828e3be43bd8b952e9204544338c4d0ee6319c7f98c5b119600ec42e8c3d06c61a5443481271aee45245d98a791b4638d45ba9133179d07263bd953d10d237b20a3c1c91901039e07381468393218c08ac83d0ee604543e18ff318b619acba44115907a1dcc3bd811518fe2e545ba8c7b18ce313460b81c91766183c62d888915ea1422444cc170c921426615803b0bfa30f20e4cc170c1e359c62d4115907a1dcc3bd87471112005c633940d18f631fc5ca8c4d1802320417287d50fae045443e94511b1e193c326803b2b7e30f42118ed516ea29fc1c2818b2a31045663d80171902305c5358a6d14ca3a4c5208d25136e3a542c585090e0a1c340e481150c9e228e58095be822b1bcc4258b49157a2c0c58095bf11f232ac4ea909f0a26045431645098a12305a444c83d0ee650343bd874718f631fc6338c17172a31346008c5b2ef24bd241ecc7b182e3be45ba8889107a31e2444cc9d107b005cab848338f32171c56181bf1c2a507c33f429f853e0e545da4825a5fe31da409c5e30bce1ab4abc48038ee652323ffc3d5245518ee3b987168a57354c7f7429f96ee0a7c00b905318b90a7e093830d063a300c5a68ac1160e2ddc1b18c870832030c826880f073638d45e888a32266040461f871f1bf9021e43c829f010e431c31d429f8bca179c2be852b099e134433a802b0ee6273c9ba87ff0b92410c03488a911c2353c4fc943d053d1ffe3b995fd0cfe238403195510d7622b438c964303d114ae2f285c71586)) (q (ReplayFast.packedGroup 6 0x2742d687032326309a381c5ad09de366c6a98f61185a3d3c2a2cb690a8a0dfc5c445ad89de0c0404e8d530e063d846cd85ad11ae0c341ea885b0eee1dec5bb822d172d1c0e27788d7060202746cd85ad163e0c747a687770ef64c8a2d6c3d5061a0d8c1d1839919ee0c942a281bf019a1ffc5b844ef86020b0c56843018586354c43c830126ba2d2a180cd530e0613bc6cd83d50b5a0c041b183a3073233dc0df85450f7a1ffe3b9871b19ca0074b59454587aa0c341928cf7063a298c7e394688603354c27785ad11ae0f5458f87bd1ec23eac6a983d5185a0c045608b070c92151444247bd9aa642ac61345ad91ae366c61183d5061a2db44a3822d064a2e341b196be89df0b0c6cd8d5307aa0c3427785ad184631245fc870311ae2db43ff822d178e3bd45c6470390f216f63208b4a8b5b13bc1618d9b1aa60f5418e83af0b5a2fd461385bd0c862f0c5b4836919ee30ac0df968a8b7b226443c88812816222432045ad9aa60f5485544ef9aa60f542778c292156312a2a2c7a10f4600c44cc8d9b07aa0c347c885370de61c0c7d188f32162345a277c2c307aa0c3428286f113b25dec1808c23189e13bc7a7917e89df366c50d81cb0e9e16f419443019aa6168c6168b4b0b46366c1ea831d1e9e51a49b48e9706fe2da2161c9991aa60c3465884191bea1e549cf93ed04b613bc47786fd00e227441618301185202743788def18450c066a98cb111de1bf40388871060113e642f85c906c63c32180cd531bea32c43ca899908324e7c12d84ef11de1bf403882c327da116c18086fd1b360c3418e83af22ca586c3118f84860313bc1d7878309f233f418044f98f064c2a180c4ef0f06354c6fa845b113221e47bc87bd2d1e452453c8e3511de354c6fa899908324fb409c8cb10a824e7c18691190062366c1ea885f06c6343467b91a92dd2242c0d385ac8587116c43c83af0eee1f8437d90450f2621c425891cb0aee019cb848545058620fc18088d32e0e19046a484f893a3366c1ea830d0b6a03bc4388d5307aa21e49b848ef89de201c6a98df5133210649f681391962150418691190062366c4778d0d123d23be277836306f223bc7378b9091df13bc1b18b4689df354c6fa899908324fb409c8cb10a824e7c18691190062366c1ea84ef004a0294489890f121625544b9892b127623bc5308cb313a23a5c1bd80d11d9216ec08f8075154227624e8c1a713a20742530cc2d01de2dda4e8cdf50272106418e83af044e20147ec90d9135a01d43eb8d25023e18844e848ef9aa632c46fa8541133210649f68139061a446401883d51b364e7c8a884ef864a0ca41bc837b004e069c5bb891319662982018cd9b1aa60f541868da1166200c45a88dff165213bc6588df51c021e5431f8b4d19662d042e480bd064a0ca41bc81bf11de2c62277cb5923c6005c2778b3c9c0337fc5948da1166200c45a880931b36354c1ea8879061a22646fa863f1c022c643c185c9017a0c94837836316425934b474e0180de01b4035804d0092012c52c8379168233dc0df8e4a9bff00c45a88d9b1c0223546ff8cf71e9e2c640e58da71681392eb4595be9c0300c45a88d531c962c845a6803116a2366c6a983d524461e543cb8b411c0233dc0df87192a8a1e0459c80c31a3e2d6400b8b3c9cb3141478a8b409c970f5432f8b3d1a3e455c59c4e0186d22c526ffcf4f162a0dfc58c4df792de23ca6f7c62313b137b63bc91d69bd343fc4404de5817a0ca40df95449bbb1e5491140319e3218fc0188383162900c66d08b311b3600c26d0cd531696366c3248b391b422d446ee80cd162937761ea830d064a2c542da809d06fe1ffc58c8dadac1a2c826d0c60b162906a638181a89b3f14fc29e88849b1f193c6ab4d8b90da541400987812a0935de0098b9d0702322a695c5c50a1d344e1e988f299e73b2c62a47bf912e46e406c87be99931bd464ec31912e929864aa81d0949329844408c8c943b0a8c0ab8068941f3d94aac467b913a19ec44f4a05ab2e049a4e9d1cf0fb61084766498b8f422874a134985aa1203ac88f86950a0a314a298c87d1fa629944db86290f2e21f45328d2514d627a444e88a1057e1f540b48cab13a6261429884bd0a252616b1885c3014a427a4a8d19d18791fd62f98bc48d7b3a7c681467baec603d22eacb85177e2ffc83f8fde8a574a44a83448989124bd2263c1cb06f20f7c6fa8a051af229ac3d18311061e260c68991b6891358ec535432fa046307a009cc1f0026392a182c3d52ad507be1cf88e083d7452c0698e8d074903ce746967081ab178c2f38185065d004e5ce8c1f00c2321c07188d3191a57ac67f8c790eb603546d18bd716fa408c74195df18125c6c63786f101e6114426e86bf2a962894009887300e21942079c59912a1035660f82c7173a2eec0308c872bd633f43be8c6f0396038c6468cff18f2234c60f885d06c62df43cc8043096a36b487e81fd1442287c5eb8d3714da197c5318c0900260f7c439832b00e2026e05e90ff110901860f788d7181232040f58c6f10ca323460f8b9d0eda018400e809b17760354079879514921ec43b984d3200e43c43e68e4e81e7320443980d50136018400e8c8103d631bc07987730c761c646ee946d09a629340db87931bd25404a2087f52e7103ce04d88071902219406a81ef11ae) (ReplayFast.packedGroup 6 0x1064602842917a610ac6cd83d506520a141df80a5022605a405480bd1d2e0d8c018837f00562e6412c877f2e0e076438b82f518ea133c4ec86f90dee1bac05d8559007a27e2054c5ad1b360c341ea83291aa622040a1863f244602f474b82b70ba600c44cc85bb015218dc1429119077e05a4311811f127e24ac0688383219518de37e81430a82009448f45ad9b360c341ea83291aa622040a180251d2e16b42dd80a90c6e043c06846379aa60f5444092230a8220d40188999061a249c496893b11ee16fc142911918de0efc2168623023d16b66cd830d07aa0ca46a988810286488c2a080251d2e174c01889d90b5a0e0c05f8b0b18d6374ca7745ad861a27646a9922300e2366c1ea83291102050c2a088bf004a3a5c15b88350ba600c44cc831d0b5a31ac57d8c6f123e0e04a418285223243a4b8383bf18ca029437c86f711e223d44a0892d12e6274485580d08b5b354c1ea88810286488c2a080250062266418685bf0a6e23dc4898941125a25cc31b88f30c9216b245fc2b707aa366c74b85d319060e0c5bb42b7806226646cd8d5307aa0c3491188811f02150445f85b51492193c15b8e970652009447b8913125a25cc0878636856f29244cc8d5307aa20d44038f811102488c2a080310c9e009c4898973056e188c4aa88bf0c7e366c18689d90352089c0068d772095292645f85b51aa60f5441a8881244615047c080311b360c745308a49004e2a8411383811ff23c843638d20954329845248d5324461e5c1ea88811f0226645674a619aa6174c91187950f2e0f54440863f117e16d46cd830d18a231ac6f290ca917f354c01885d315422b1441a8807185e47044b5893b1c7e322c45f83d51102488c4cc8d9b061a003453083290b76031c2d689d913a20eea550c8bf1aa620d440392230f2e3e041ea8881133229245508c33001a2b3e530813923360adc0d3907112dd29860138d5324461e5c1ea88810a823e040188999061a23dc4898703128225544b989d903a20adc0588a60954329240138d5324461e5c1ea88810a823e0401889991b360c3471f91c1122624ec4b58955056e16b4192838103a2002c530c1a726b116b66a98e3f07aa22049118999061a16ec06389d9023e05a42d64a499aa60f5441a8881244615047c080311332366c186831d1d2e0ca41b18381070600940a190e911ee244c4878941125a25cc31b85bb018e27642d6841313a22c44a2f8ee3223631e24e8c42b085a2a84b4245ada73e4fb42d68aa0917f354c1ea85d3106a201c44092230a823e0401889991b360c3430e90ab0c9e5c146198aa715de23dc489890f125a25cc00687ff1d2e0ca41c186368fff354c1ea88810c9e488c2a0803113320c343ff88be928f43649cf42b787aa0c341dd919b056e4362477c37d07062d9245fc70313b120d641a85d328d520d66cd83d5061a354c41a8325017a21b443588810c7e172445f483587065c02414c8c3106a20a4b69485b984e1924624483591861aacb7c8d412da6178c2e381830b2e20d4afb88ae8dd72c2c5628cac8d07230c45b82950d06165c17e8479256a1baa12cc77f05fe0e5c12c47ff8c463e7c0d3919a8f7b21b49a045d38ba60b0c6a9922310d601c2381c28f269206a22e9c4ef05860ad46a983d510f231bc009922314921e5c8b38c868b7b13bc15a8d5307aa16f462a90ab186516f62778d5310f2005c2de44ef856a4f02180d60326e90b0e6cd8d530586217c1b185d324450b0e15a8d5307aa1e040098d8b1102005c4358eb4856b13bc16188d7056a21741d180c285870ad41618d9b1aa6300c91187970f2a2ff418083631e2a030a180c31d19ee06fc38c878121dd0ad627782c3056a0c04aef8bfc860313bc16182b511a6366c8b38b8514c60dfc1b39076856b13bc1808cff006226646cd83d5061a0c7432f8f4f0c8633dc19281bf017a425c3818a632bbe31243de8afb159e3b7c21482b5273d1ef680b8c652d1631c215acd9b0cbe3d3c3218325014a04d40e080bd037e34346a9902f11da14b4326896f110a1e5486c82b505720d1c71a8a79114e3f7484b865f01d6465406a47039b360f541868643064a33dc68680311332354c5c08b5d15b62e4c5c68edf085202fc80b939f0502069c7d188e50c9a253c44287a103a1190e18e8aad17020da45ae44ef8586366c1ea84ef0c862fec46a870318ae1ef474b90bf171e3bdc75e47bd83963d3c5c7470389de0b0c3218bfb11aa369a321c4ef1aa6488c3ca87030efa4034277870307aa366c1868329004a1bf46a98881244615047968d1f100e0b0c0188999123e4464214864310e2559c600464397f2190c5e347039aa60f54440863f244615043ca8f2d1a3e13bc4038301058600c44cc8d9b061a1c0c5fe8c49156a235448f828f22320ca421480bd179617340178d148e07354c91183d5110215047968d1f09de0c0416180310b7e1c0c5578bf9122623dc46a8973125a1ef40e58f4f17191ef62da89991b360f541868e97065218dc1b4837f178e3bdc5c647039aa6488c438807089df354c1ea84ef0dfa3d84a0e8c5d1a3e5a822d6c075023d13be6a983d5110218fc91187950602366c18684ef18ae013c3c08719037e434a277c4ef10f222640278781247913be6a983d51a3e54a462443018602354c27783d510f23ae2277c4ef0602))) (q (q (ReplayFast.packedGroup 6 0xcbe197877316a21d1c1f08b1d07022cb45a88095012217ec3068b35167a178c2f386ad269e21543a28a5b03e64d1a1f0c7730cc90e363a2934f06b90cbe26e8b2d0ee21dcc3a38b51065e0d4e1c58b14865f2d345a880950122025c2b68a5b148235844e68823210e14343ca891886532bdc8ce8af285eb2344173428580ea0e0420042818106172212cc19d0dc61f9ca004207840e193c3268912840f220443e83e30f42244a009c0132bd5071e38b871909a207640f1977100d1004e57e825911ae30244658c8d050232046438013050a34b45dd81c71966291c63741c780262bf4142885f07362f5c6968bbb04b2235c60488cb191a0a040e38a6b130639340df871915fa09644658c8d00260a1442f8b7d1a5a2eec1b1839b17ae0c2c53589831e46235c60483df111e39345368a411c6a3a4c7658281190e089c5668b1116b231bc01d96010f2e073425d8c452e9639744ac80e9107a081c72a4285850a2df2163c87317e10a161408afd00261e0401d832e84b32bf41408c1f002621643c0825885032bf48b38012838f307c0e386fd15fa096601d82c6845b2864532870710fe06fc1e493be838f31bc6408ceb055e5ad41f0411383b2078c91f40b190e2095a04dc67319cd01d641a803d16fa174c41a803d1916184c60f403d807a02c46a983d5013622046cd831d1efa013c1428328807b02c46a983d5013622046cd8227007a23bc790403d9aa6026c91183d51102150401e828f004e00c44cc830d11ee1c0c4a089d9022610b420c8ae905ea01d400593b68227354c1ea8881007a26649cf93ed034e044a058cd530ba6026c91183d51102150401e828f004e0adc0188999061a301420c939f27da069c09c8913145e02c44ec81138c4601d2068d0890e7d02c614791be80eb00f46a99223051e0f5444085410062009c489897311ee25044cc830d11e602c408f807502d2251a04dc2b70ba6026c6418b0716ee003417a860b0225026e6a983d5013603440278227038e08b468f8af905e908b66a983d510f2220432085b502262db20e3c5d32a09044e6a9922307aa22042a0803d051e009c0188d9b061a0e0c79186111a4103466a985d301360f5444095051ee5026e01e82b70ba600c41ea830d04b20d4c04d8b791aa606fc0e58c6b1b3608b41bf888f1e46034466e88850c9a314463e87a92a8903460e58c6b038e2c2c3638027037e354c81780d11a42247c44240d1a02e31d482f8c7c8137174c1a98b7904b2044c5cc80d117a60da404d40d191b20e5c068409b9aa60f5418680310ba600f4089825906a6366c5bc8f23111e0c940668c2f13322f4c76f8429273e069c140809b17320bfc58588d9037e1e548eb802b04a6492c0ae838d0f421c64635438d804e23dc4878703128223b44ec85af023d0d4e12c81131b36354c1ea8881050a0d4c194cf2106510d4e46c831d06c6534406890e886530c34018803d004e354c1ea88812446150438189d9051e244c4b986c71332366c19285bb1a420bd4311800711e50a1601e8d5324460a3c1ea88810a82009c15b80311b360ca212cc6c7007a009c15b80311b36354c1ea8259244622042a0828f050a0ca666c83811e42247a142c5d3050a2b5c17a950516d90bd601e8d5324460a3c1ea88810a82009c01887ff06a50a1601e8d5324460a3c1ea88810a82009c0188d9b061a0e0c3058f23050a348448780730ffd09663a38113007a009c2e980311332286c1ea830d16162de4a828c5104b22e643bf877918d6306c63a81cd038a405c37889d91c1a3e7c7d18df684b3174c01e950518a21d1c0188d9b1aa60f5418681cb06fe31ac791888f0ee2096460d8c751b3e193402188850a7614d417a84e30d321f6449189c90a190bd62e9803d2a0a366c18683d5039631ac6a98c5100620dfc791888f04b219344428795037e31f438e84af038e009c58581c10ee231d480b88ed12de2664479811911d2306c021874711b2445c80a86eb273e0aac15687db04b627e411f8793033a257c4158d2508e2229a12ccb0b004e072c8178c6b0ee2405c63a411391b2165c08986c704b2174c045803d004e0adc0188d5307aa488c44087950a820a3ca828c510c9e31f448f87e70396211417f8b9884b31d1c2ac803d004e0adc2e980311aa60f5491188810a820a3ca8282590b6a0a1456b8b6d0c9e247c48781cb0ffd0a1601e8d5324460a3c1ea88810a821d1c01385d30062366c18683831e4621546908a5b221e28a4216802d1f6e10ac381920f15b61de480f4259807a354c911828f07aa22042a080270062366c43c830d26e20e0c3058f2310aa2bbc6118fb7221d044e2cb88d91aa60f5491188810f2a18fc41f85810dc9034617f9065092e06744fc80a980560bd201ecd9b061a0f541948025056e00c46a99223110215040a185ad0dfa247c6cd830d07aa0ca46a988810b82366c18683d5065226646a99223050a0efc0528113223205a42d6888102861e5445f80bd1d2e0c7405483811bf60e0c87480d1124e24ec08f861d1a3e53445b4877f075e1c6438b81d9099e02ec01e8b6f16ea2d943f388d9058102a66cd830d07aa0ca44cc8d5324460a141df80a5223222040a18e97106a174c6458c2f0852106405480d112522654016838c815322fc6a992230f2a16b42e98c7d061a266488c88351916) (ReplayFast.packedGroup 6 0x3d3c5a6444d87c22d44035806d009601bc024804d0126407c00d8e5916310d4e00d8b1907c22d441d18d2e8127006c58c83e116a21dec0498d2d1639024e00d8b1907c22d446d6801b16320f845a884a706a611c459a844d16aa024c20f84af01d22c52238c353089a2d5400d8b1907c22d443bd8471167a58346968b21163a0c2c6a888c9165206dc38f8873169112be1b2944488e30f845a8801b163211c4253d74d165111c61a9844d16aa006c58c83e116a21dec049960d1a5a2c8458e830b083e0d940db83df136247944c1863f0ca613e4598444d80362c641f08b511e820d4c00d8b1907c22d443bd809501260d8c1d083a307362c7458a8b291642107c1858467136238d48fa8b3502e60104203d46f16790d4e00d8b1907c22d443bd8b5906a639245aa435386a62ca45ac83e116a2005c59e91e30c8a101c1f08b5100362c641b183a1163a418c0db440787c22d4400d8f4116310d4e5ac83e116a2006c8d78b18865f236424a8847033a0a962cb89f8846f01d484941ed8cde100a088c8c70899043620285cd09a2101c19d409183ca0cd2018c21122e6513a00dc01b16a20d4c035806d009601bc024804d0062407c00d8b510eb204345aa885514be240c5a4809103da2ca2048c06b00da012c0378049009a00c480f8b49012a024400d8b510eb204345aa885514b6358411f81fd164204441c88b1d050a138a088cb1500d601b4025806f00920134018901f012a024400d8b510eb204345aa885514b6358411f81fd164207cc52e89390c6e06fc04992e5164a0a1458e835906ba037c08880bd1cf508861c886dc8037006c5aa810d90ca043204bc8652b7d006e1108b1d00362d34035806d009601bc024804d0062407c3aa80950122025c45d84af002e359c5ac8b290f9e462c51d8d25113e2c54209841f070a2c84a16823e83e321ac131409780362d34035806d009601bc024804d0062407c3aa8095012e07c2110c01b169a01ac036804b00de01240268031203e1d5404a8097044207c651f882104c61f3c0f8422180d601b4025806f00920134018901f00362d343aa88bb046e2cb418e8227162a0dfc3078b3d002e129c5ac83df0f9e2d2445184e2836f0f7c73b401b80362ca40db8220846f01ac036804b00de01240268031203e025404883672d0d0886035806d009601bc024804d0062407ca298b2103fa2c74185836711aa02540488b2d0eb608fc4af8cf519720d2c06f8221166a179c42c84dd0efa36e4ade42218bfa2c520dbc01b1d062ca200dc01b070a2c5200dc2a5163a00c411382371cee52041e483cf08262c9400d8b21083e21bc5ac401b9c2a02144a28d65036e088429194df05920f1c43a814b003508de1528b1d00d601b4025806f00920134018901f012a02444d888bb065e1d1c3a78b4108e20d0c0df8b2103fa08da238c06b00da012c0378049009a392a197c8bb126e2c74035806d009601bc024804d0062407c04a80910126421c11f81bf03e607f459083951a020ce406f80bd02222c52152c06b00da012c0378049009a00c480f8227063a0de41ef8e77136222ec15295bd0e9e4622152cb4907be0de473b89b1117601ac036804b00de01240268031203e5a2c0df90870eb62cb2018c06f00da01ac0268049009600c4adf422b89ea204a086c04b00de0134036804900d656fa018c32f0062043476b83e116a104361978b29054a2d441c3810d168208ac5a687a920b206fc31b876f165908ae04a80970ed616ec53481bf14b61c6452087c4821b0a945a88b2910ca2d5404a809704561d9452d8a4108e204345a64471812a2ca41528b51070e02443b2832f08e208aa152c2a5095f12bc59642a5865e33fc5a68d93054a1db459642a599fe2d34594886516aa16b40f6ce77079e138a018c031163a089c435887310562d62018c1ed0062417c5a041f190d62d62018cb1d10ca2d540f881f3054a258401884e2854b072c04a8091046e0dfc58a41f1865e1bea0f6cb1d065e089c037806d00d60134024804b037e293438a95bd03da07c40db8067054a1d845a687e123961d023b0c86516aa0cbc04a80970f2e1d843ff8b510e7e1f3440e8a3d0ba6138a3c7c7a90a8e44f238ac227149a2c7419787150f1e44f45a6478f963a089c5268715037e0cbc3ff8b510c76401c3c7873e8e2b06fc38a832f0a8e2d343ff8b51044e21ac43980131057030c59247ff870216ea2a3c7e110e21e4c2a392a9208916ee3b585bb14d118de42a85bb9a32421a2d6c32f012a02444d889b31176290411f8d3b231511c652d8d61047e07cc37d432f90ca11c4025804d00d601b40378049065e56f43a3809516aa16b459e835316a21ddc5a68b2d0f2e384451e8d5325ea21c459c45ad96aa11c42d6835316a116b6025804d00d601b40378049065e56f423883630e8e025404b8777169a1e5c4118a3d1aa621742d688d7163a0de459445ad9ace2ca48fc84e390e62c92238c04b009a01ac036806f00920cbcade8747012a024c04b83e116a21ddc5a68b2d08e221945aa8797095e359c00b8b290026208c51f8a3d148a22ec6a98903210e21fc23381bf0792107c70a8b20895f2cf43078b1488e3089c1f08b510eee2d34025804d00d601b40378049065e56f43a39189117628fc238886516a911c604a809702190f8658a86131659)) (q (ReplayFast.packedGroup 6 0x441b1800515fe1dcc01b8adf2dd226346a98d9b10b2018457488d700e501866fa8633242e18fc8248aee806f21e40088363000a2bfc01b803501a60e7c1d08b0715ae2ba456d80331622005c437834515c900ce00883a115b6001457f80d3160e0e7c5748363006e00cc01a841f069a26446b08e290eda2baa01ccae300220d8c0028aff006e00d44368b1100c20e7c01c887528b501864338b0d00220d8c56f96e9131a174cb58403981a600864388262802300148a58afe800b00440028cc70022001401b803900421bc45818afb01de1ccc4358b110f9e369c5834021a41e28b401080ef00c2024c030920f145a264c00881b706c60e6cb7441b78022001442e40618022001456f8e8700222b7c9078a2d000a2b6c0308da315c501860088ad71326008401b8033006a0dcc1a5834d047a0c4c0df806081df28b44c980210022001401b8033006a03bc56f86b115b606dc11e81bf1b462b8c1a5834d062601860938f5515d2107c03041b7800a365c00840ef81de28b2095c60915ad03be4c980210022001401b803310b221743be878106c62c1c56d96e91c520e6457440978d72351204ac0f9289d02461ce80910efe07941fe8ce680c321bc5884005800a00465858aeb000f184c56b4005800a2bcc01b8033000e2bec0088b1100c2025458385050e9236dc5868a2d119a232c0108ae915f24e5c56d80411f3102560308011000e2bec07188d511a62be45748b0d162200dc0198039012a36e4516802113264e5c90e8adb2d1e2b8a04ac0350e8e1d3c56d885f07362b5c5718197083e12ba030c011000e2bec01b803915be018458388d511a62ba457c8b03012a06dc6dc409581c62c443908037006a28b4514899314f621cc57291491a8e4a2c3428af715c604ac1a1406180222c440038afb006e14143e78db7161a28a4466886914f62ba473c8ae48023001c57d8037007221b445c8017117a2bdc5868af9160e1d2497a8a6b1c6236e2003c0370066001c56d801115be0184588886d1172005c45e88c115ee2c3457c8b0715d219143aa83792eee37d2030c011000e2b6c01b80391132018446a88d711522c1c57c81270f9e1d543998a2914f62274345887515ed018656f889915b62ba41bc8095160e1df467e8ff900c1025601b803300721f3c3aa873319be38a2008c00715b600dc01c8011161a038c45c88cd10d22c1c5888ae915ca1f3c3aa8e6b1cf100460088b11002e01ce57c806fa2b62b5a008c00715b600dc019803900222be446988d7160e2ba43e787550e6628b40108e29070a2b5a008c72100222bdc04e8ad700de5a9442b964b25b2599c1f6406f806e00d442f834306c60e7c5718ae9083e0d3471a89b1222201864808b02802300dc01a868b0022217c1a18363073e2b8c574841f0965004601b80390e8e1df458387cf1cd9001e3c08007168a2b7a003c00515e6186c586800716221e04390801115de027457b864900c22ba46a88cf915f1018630d8b0d006a3a3ca988ae28023186c5868781006a217ca9895bb06c62b8cb748ae906163a3c4c683df0c7e366c27c40078f022b5cad0915b15f100160028b11000e005c04b8af8800f2c2c003806e80132b0c993400580de001458580078eae2baa002c039012a2bdc2d480350d2a177c4f78a7913da275c6a980730012001c0028a8100c22be47388b0701c62c3432286270c5203bc78288810f461e8409b801081df025457b85a9006a00e434a85df13de29e40308af91ce22c1c0718b0d13da275c6a98a8104f5018601c809515ee16a401a86950bbe27bc53c85d106520254581806f00c21c843e687cf160e03bc57d81b78e9a2baa077c8d3055e549cb458873058101be04a8af70b5201843908037006600d4540803900de2c2c0778b0d036e177c4f689f11aa6275c4e68a291b721ccc57d87cd16060abc38b84b510d62c443e78b0704f62be4469883f0b0a1434575427b8036191478288810c4e18a41488535026e247a0dbc6950d0e004c00b8af881df01bc58580ef01c62c1c04a8af70b52174401a8039119622e45888f7913ee4ea2077c06f1616018442c409590e22c0a030c721006e00e43a3806115f61bc46dc8a2514362bac2f78aef01de2bdc13d8667012903be0378b0b15d600e401b874700c22bec6dc8a2b137600d42d485f50bbe2be434a80170025025e2fc8ad680c32bac03080958bea2be2030c06f16162bac3be8b070f021d1c01b80350072005c03087cf0e6628ac4dd85ef15de329c57b85a90d2a177a049cadb231a0dfc56b406f8bfe2b5a036cc772736535a035cbfb18ba2e3c9628e28809b313c0718c508097012c9ae8cb310b5012ea0c887c80931c6c2568ce480372cb458a801b0bfa2cd200dc06b00da012c0378049009a006c04b8b548037006c58c83e116a2024c1d08b1d07362c841858b1506c60d4c59483df036e26c44d789831aa60c9407780bd1bd22cc2049c35307c22d4400d8b19012a01bc036806b009a01240258093167a101c42f80410e8e1e043c18b55298e2cb4ade8b4d11321e5c8f18e111dce3c12203c407012711341f08b5100d601b4025806f00920134049901f00362c6400b88cb11a62d645aa8b4d1e2a1414ade444d87c221745a8435387c22d4400d8b1907460d4c7488b5886a70d4c5aa801b16320f845a883a3089a) (ReplayFast.packedGroup 6 0x2c9c5c686b12b5a2eaa596c72117f22e341b68853009a2cb459ec869024d2ce65e38ef52682004c6d38da3256e3dfa595d34116562cc66d38c4e9657367459a8bab1ab22cac0098b8d0cbe2f1c1b392b716612cd67ea8c469657214c5954b31824e2cb6189842909992cae4e78c509653148c4ad8204964b5b1438c478f8ee21e3a590d55b09a23afa58fc373199d1cde84a87930e6e43da023c17b008e481c46e44ab97822d9c6068c1109562fca58ed29d02f205dc1ad4b199c6a44ca0f7d14b03de273a32ac89901be1954342959e8afb15f495d4b15a806083c109917313f22c4694885e4888f2e8c47f8ba484df27e4223911d0a96410c0ab826f078d152e2aa82350a9613ea586c39503ce4732585c5e51a0235942f3818724ed2c1e4698da2960703dc8e84affada219d206ac55323220352528c3cf14a12bee36093d295f3019c6834a5798262ff46d58a57214d2bde0eb90ce95e70234044961495df2164020885f119a0e92575c4d11a6522565b78c37179203a444a4ae9824e106489b928895cb47b448f4ae38f9a5a0a56fc07b12fa0ba256dc5e524b208d256bc02b1ab2470c24295a695a330343b68c3e959f30443ad8c589543026471b8e2085432dfc5d2876d176908961508224951f1dfc540c39325992986b6393e28897112cb304a49841a54ca523cd27196928ee06c957300d128be6d787ed24f227e2516c7cf14b6294c5208d2511a2206a2b7cba524462f6a245c661145a149c2b7808b0dca1b9c245929c945b1984a114a2b90e222ce1318c7c8c6b2dc42ff8c388787051432942cba5c2396a153c07110f905fe6458c6f1a4631e20a6d56d2111048662f8c4127621a1c4368c50821b13dc27a82a709ee13d40a6817f2bee1dcc3ba810d01ee143c2e583ab09a21c4ca30410d89ea05340bf80bb078604342e6814f0c6a04ba086c14d09ee13d42688121021905fe948817e829b13dc0a642a78106053622989f91b520b2cbb5410d80d2079c19c833b11ce0434a308299054e3314b9895450ee61ce439a94cb239621dc45983aa824302ec0a6812106761c4cafb45f98bf2315a513d14f188d28562dd852293ff2ea42d48baa93fb3c4c61446bd8d7a049a4fbc7812755242667a8cb912111ca639494908bb330ec61f87cf0bb124464ff8a6b14f218a43138b09122127ce286840693e32d4c5d449ed987227b45b840ed8de207f457384e52556289450d8d1b0bfa2d945b6841f13a603b24f6c5fd182527465558c43122e2ea24e6ca79109a289a4e4d63316ed26165ae85fd170d1ca634a974e8bb307f444e8a791c6a38c43978f010e6621342ec8aab181a2dac1b98e391e921ca421780e1124517660fe84e516ce1764aba4207aa121a544c28c4e8037006c10346eb80361baa381c01b0e05247e00d891e800b001400d8b2a9377006c9d049a7800a006c75244c780360014263495f800a40720ddc005003606ea25dc01b000a12ea4a3c01b000a576a49fc005234924e6002801b1a1524de00d8005198524d6002801b1f0d24ce00d80051e7503b600d80ec9253001400d94b2820f006c083492780363da2491c00500365b0248dc01b000a3d5a48cc01b000a285248bc005003627f2407c0050036203a489c005003649aa488c01b25bd005600d80050029243e00d94e48b57006c2d5490b80363c4247cc01b20410626002801b031123de00d80052a1d23d6002801b280d23c6002801b151d23b6002801b19ad23ae002903491d3006c002947a87d3006c1f446c3800a1b0a2eec01b000a1772472c005003644aa45fc01b216d22e600d80051be1109600d80050849228e002801b1f45216e00d8005209920f60028dd28357006c0d54839803600148304835800a006c936482b800a006c7c1481d800a3e7a409c00523591ffe002801b197d1f1600288ea8ec3001400d88388e83006c4994715800a427a36ec01b000a40b235cc01b000a3eda329c01b1a4118de002801b126917be002801b1fe916ee00288ec8b5b00144724531800a006c6554523800a006c48d450d8036001448b44e3800a006c47c44b3800a006c488407b800a006c03d44af803623da253c01b1225016e00d805a88e3006c487444d80363302203c01b12150fb6002801b134d0f8600d8cae86a72e4c5c88505172d0d163be80f12e610ca63ad8d0885832dfc5c285d3271d0a0eb22901b172109ee3c98549239506de3f896f881fb0d7407e835882573d6c5f640efa7ea0d62055c9f318f1024e6458bed18ea31ac5e986f11f1101ce7a5971c80df006c0028999062632d458484291f9e38b4218856b126a01ec0558973050501866278649185900e63248df8806f006c00286490b461e5c298403583ce34ac38e40338d5257c2003d043263500165758005000e2c2a008c39719c10016575800515e617f456b400595d62b5c01b8ad7000a2bfc0198aeb0022369401d8034806f1824577403395d62b5c01980358c1e2be2019c01115f6005c46988cb11ae2c445838b0d15d21e5c0198adb2d862b7c0d08aeb02562bba019c00515fe00d4b0691c315c6280456f4011800a2bfc3b9801100de2be45708b232666422439f8361269e2c0a008c00515fe273c0028aff0ee60044586817315f200e457b8ae3006a22e44668b1115d200cc345928115bd004601c8af715c6)))) (q (q (q (ReplayFast.packedGroup 6 0x3e3495a94b908120c1c43b41e395c205243c087731f1a215c1ca96d908fe1c4c33a92b528ba0d549f44149980e32147c68c8d10be21640f1801d02922b841cd839517362ee418086d90d5217241378127293a0c341e58fd91362260c27c430190be0e5457085e50bc60d5418096d92de213442b8829b256a01a494c931a85370774b2d829b03790c06af8873f15b64d3c40081dd263505260f182190bca178c07d808b02ee0c2437392b52b92596c0a485c500b9086642c885f0db21aa43568ff113f20b3410c976b26220e920f1c85910be00ac59a86d90d521ab42e490c7247e27e404194c3208613ecaff83010a960e940f18b1504a52cd642f85e5166a0e6c1ca961701ed2cd62f184dd0bca037c42f8363180e3e346468bd52c0a2cd4723929129be4cdc2e4931b059a19bc3398b3914f238d4acc8bb900ba223259cc89f18fe1f3467591ca966b3e346468c85183a31dc41287531da6398444f4b3185925a22596c87317dd2cae07d95792b052c9e435940c947f1dcc51f4ab792da14c2522cab71ef221ac5224ab790e22912557d1f926fa29ac31289b8948b316c61e86878d1e1a1c009886d01e928fe43a801e940321ac62d49cdaeea384c5c3494389e23bb2456c381115924fe62d887317c524a6253897c915b1d940e58d3090c30f7c1958963017a1c2425a8e0e8c2f21cc61e454f90e62f7a266c54f0b8d03d69a0804c81db511c92d404da56e049c00980f5171a00546248853155e21840268c53099a2fe499f80ed1756072c1868379126503b67ea8c4701ea218462784cd181e2fe495b8127171a00546248cff18961bc44948c23160e2f1c076954b1fe213743378450899b3f5462384cd1ace2eaa266c861189e3f5462384cd256e049c4298861009a314c1ea80f5171a0054624845b1faa311c00986410c2d21864038fd5188e22b46b38860915b4adc00980f51efd21865b692b7024e004c07a8b8d002a31245fc933f070a31344328c53079e16aa358c7d71e0d19060e5830b06ce0c8c51a8d9b0f4624fa2d5c79721d903b661a8013178e3f5462380f5171a00546248cff0b56312c0768c0e8b5703d45c6801518921d3c266ccff18950d663ea853081eb3eb407a83590c8213346259393099a312c2d591c3175516ae5fc85ab189e00546248c5301ea0d643208017196629c44818a651a4a29ac4c183df099a312c0098c2312862db41bd922b115a2f1caf385f32b66104c4d345ab899a312c07a83590c82234c9b544cd81ea0d6432080170026314c611801518922abc2828c4f0f06234c70f8b6d175603347a7886117f20e6c26640f596da303c30780f4899b245c5e340f5802a312462380170026133446988cb11ae313c6298bf90f2e141462591c32c1a2eac5e380f507be2adc5008ce901ca56cc4d344cd802e004c00a8c49155e217442c8c0f07460e6c1d087470f061dec5fc8bc7175600ec625830b186a47d427285aa86b300546248929184613345d58359181e2db43588c4f139a1dec6258fd5188e005c01d801310ba30d43e783a30736323c5e380f5193527361ac88588d633a841acc4cd17560d6407188d5117a234c6298bf90026311c1ef8df514e2240c5b68f532d1e03d21acc92918460d6462988cb00821ac21accc4f002a13345d58c49155e1e5c1ac8c4b0ef62db44e68a7112063f5462380171aa2004c5fc960d06f62f1c07a8917052628021accc4f002a31242828358899b24a46118015181e28fc03f81a1099928fe03f8e87074200546248c4f0d62005c465801318a614147a08c4a944f4ac444f49cd802a31249b18c4e890b3c3c485447b873e1e0401584852e5251c200ac47b002a2fe446b8b34899b3c7462341c9802e21ac0e44015802a0d669a08012802b00545c68a2718a611ec5578b6d070a2cd44698c4f05ca291462587550f9e2734ad9889f113a0d646b088bb136628fc4ed95e51042436c3ce844d0f890d665b68015171a11ec22d8b35148a303c02188d3189e312c3e78a27139a227c2098385099a1d5462991fd1c5206fc0f9894506b22eac42b8cdd21e1273623d8a27002a2e345b68385166a234c6278a4518961f3c3aa82e518a62abc53c8a7b14fe22ec7188a41120642ccaf290db13b61e7462684a712aa273418e88731efd273623d88d3189e1bf40e991fd181d133662587cf171a1d545e380f503fa13344e6889e948b2db45228c230c12303a522c77308f62cd44698015144e314c44c845b148a1c640df92b72489291659a914b0ee6005422d8795148a0e94626971b2871291659a914b002a2e3423d88d3189e289c6298395175632c45388903229a4adc0934015802a5042494d761181d0056a98802b144e314c00a8bab2386569a00acb6d178e0dbc22d80f5155e0c2c00a8c3521d624a2513ca27148a1e040f28e331899291623d845b10d24cfc4658c47148a30d46d88a7f1206214c0268b8d21762db2522c869024e11ec4658853009a186c5c68c0f164e573c6234a2788f6232c6238853009a2eac513861b171a2c9c60790a7148a240c8a68b3c964f038c4328262944f11ec46586b1944e30d223dc85316562fe49a0801316720cfc20f89cf18962c9c0268b2d0f9e186c358889f08f6487c5d54b2796624d040098b2b17f2314c4e78c4b16722db41b7841f0f9e227c53c8e351c62) (ReplayFast.packedGroup 6 0x49c43a80f50be6168c3248d512dfa57ec3c3822b10e601c45e782a70ce2045495e830b14d61a1434d8699166616149328e932be217940aa842f0dca5c8407d87c50a1a1a0405089df0a5a1c5478d8044855f012c7a782af155a190c5bf42af924a03d412285b527ae0b0453582af0b4616d44dc969706161782160c24500964f5c7a7892501ea168c00b801323ce42ac14882c119fe17842da8e3f088e5a5c18589b912ea25344288a79143228a44c98431271a5644baf8d1b0dba38ea223c5b5287d0b069eb85b5048a0abe67f975f0de250fa025d3d7055e1784122887927ae005c2da92c900262324025809d10ea049c74f87b70b7a263453b8447068e32d416080c2888f2f2c5b08797019a53b2025c8790b6a4f5c00b801301ea012c2248d531d362caca1a42d98c122d82160c7cd03e64a9a157c8d3155109169eb801700260b0407a864905b2577c2238889048a571c12282d90a124f5c223888911921e0416080f50c92005c00982af10e61c640938c951d3e1edc0df85891aa62cf2122d3d70a12005c16c85b5088e222478a93830f020b0407a80131c8e2c8c12280490f9a1cec0df85d900e64a446a745d98c9216d454985d92cbe2d822ecca651a4a29ac4c188c9113e107c992830b2add111e9eb82d9088e161e8c983a52295111e9eb801700260b64aef84470d7914269eb95df0a120b6416080f527ae005c009885911ae1122284c2d905821d1c3b98781292a4f5c00b801317162f1439485d885b30b643c082c101ea4f5c2da865f27ce178481c877d2bf618cc538890314da2904535898307be1e043be87470c924f5c00b8013154a21cc284920b16824f1c17290f10842108c41084690f3a305c5ba8587032256fa5a0d65f16b92a969eb80170026049ca75914d16b90b6616080f50c924f5c00b801305b233f442f953106c62a945bf8ba3176a0b945d98873024e3254246841923a52a969eb8cfd002e54c400980c30feb049c223c8732d390bbe4f28ba8858316d49eb80170026027443a88710ee6049c3fa919305de0b04a80821b200e584c2568fc10f9a2ecc2de8a771cf23532160d3d70b6a02743b991930fea21d40938871002e004c35185e319fa012440282630186120c0df844705810bbe9eb85b5013a464c3fa8875024e1dcc00b801319fa030c17747f5a7ae16d404e877319fa1fd2122c77327023f0412280488feb21d49eb8889024e21c400b801304c61fd453b95312db91fd62da85bd176511268ac844916d62d945b0841f1549112632480cd0892221c3fa4b3da1262e7a59cc127166b030c00945f3a7ae005c07a86490b6a004ca3385f314d621f43cb908a8be719242d189e913062c7484585f30d2a2dac5c58bc5039638f22f9c037171617cc5ae4b2b8616107ca9f4b1d805200942e14aeb90e6305a563cb5d2ede2e124f1c86b288526a63fb87f913f24d148a149a788960d5e27b83570bd524962da8ddf01390afe3458d25136e228415f92250c5205a449c48cbab763fe244bc0a5026a0472400c5b528dd19c61318e63054d047e08f893d0a6118e653b8d53110229e41d783b529ae3efc50945e790e60a9a2b9d14917f50d567ff89a6809b052407188cb009a116c1aa86710b8e1724183d1870a9a15ca0b9c869029101360a488690292038c80784fd009a05cc01d943e82e7197c0b988650ee65d243388ff0809b0524093900f09fa359c2f38e9f13da005c433804d01c6219413180131112464c61e8695179e10a44538a79060e190c5d94307911238d4a4a8e030ce20c1c57585c68bcf05249b2900e89fb1bf443280e306aa00ecb1b435590ca30ac4328b7510ca597a183c8cb02e619c444b870f0b8d0a7627e819a82930524aea41f98fae07e471c414986aa411c3c18149183a2b1c1838355053a3fc40798bd51736179c18981e281e7035407945e7860e2f5414e8c7703fa2dec1b98c1d158e3fc40a48c6d0de23e346468c07204e3884337899108a228a426e92aa860f2dec60e89a906aa40a463088d31dee2e6c0a48c6d053a197c6038b0727b62ee463b8799096a43f45108d37060d123e543850d28e50a769fc835483470e6401d8b0b01f2068c2f385e3053a10f41ab93530fe652d214ec0f90bce178c85e839910be259c9ee8e1b13f203dc7ac84cb27c64c3c034829d091d179e9a890891289152e2f185e7030a2caa27ec4b3129513e6262870888ff011402d89e286ab05245bd8c1d2b8200ec3078c60860f29640f141498292570216dc773124907066538d50829305243be9046829357546428c1d1f1a323456481492b762e6c3b690271ace354432f88d7177213f43b98ca717aa2ab45bd96fd099e19d463b8825009a07f4185804301be03ec66a8e55014207044c88e351ac228a453c823f18fe1ccc16d8873124652bc34d88a68293321460e8f8d191a301c0a48c6111c221644e78781104a2e6cae781e3a9722fba0a4cf8d191a05243b9878103c652e4aae41e382921e043b981e306024acc27e4301ae360e549938b03099e4c4a0f1cc0716f605243c08b9b070a3214172877318ee3e3464681e32e36077c9938e1500ce2c341e4949d23aa3aca0f1c1e315c205243c08b9b1f1a301c6428c8d177213f426887131de20c042e48b1d0dce1a1435490990c722fba180c14909fa1c4c3878781194e)) (q (ReplayFast.packedGroup 6 0x5cfc8c888730bc6049c34285d327dd05d604380170026059c061890082cf01848b380170026021c00a8879007621c41038873024e05d42e98a76810f0054030887900e232c45328d25010e459c0aac257002e004ca0d803b040d021e638801500e232c45358e9318ce37845ca401587be005c00980612bbe005411395311e2a021c099c78115ba071a043d6e1162e2dd4674918e802b0184aef83df002e004c363831d0266030c0938875002a21cc043815502ce2af45ca837905ca1d540258dc50f3a08ec53b8a7b14fe354c4eb8a4112062a4c41091f3206e193c2118421095e11c4adf894112961a642ad819b14f2260c71890b3103a18bc96a811c84772c04467919d2b662274adf8c3d0d0a04c411d4167802e004caef80c31409055600b80132bbe021c061812710ea00541ef863f256a37d45a7827d14d629b45328a71084222ec5208d251206028463d8b9507be0de46b882e52bca11a43ce840703222dd2099d5df002e004c6398b930182049c085c87318e103061619690810b412448b406180920274614808500c2030206ec41f126901860248bf500c2012406e95df185903760248017063a201c77f940a80c3012400b80132bbe01843e780dd2a622f0a06ec049063a21e420f95af113d030600b804910f233ec8b38049002e309c04e8c23010a1934327801318522fd41ef8aa7063a2e24a348dcd06f2274ca5e8c0b095e101c49680a114f2260c3b0923881432c04467850c810b005c0098049185202746118bf507be2a9c18e88791bea29ac5328e931c62349458088cf010a1bf467d88d318161d340508ef7171251a41bc8d792262246a050c017002637d4538890314d638d40248aa7178623d47478887083e0d941498fb0810b01246138017002630a4aef8c2d0f9e48844808c2a80db0f7c535898325aa0dec7498de10de229c4481874d0e0a1d8470684b9039a07142d68977130e101a025c2e32799012602593d71ace01b402588790b6a4f5c00b80130092527c05080f5013a21d46cc86a32386049c2f195f11b9e21c427a80870182042c5358a79283a32d41e48a8501ee021492c80dc821701c406f804b27ae005c00985b51d2638d4af781bf23de0d8c1ca94ac818301c46e78bfd2d3e31a2050c0490b6a05545358a6d14e227a45208903287e3a6c036804b27ae005c00985a30c9202848e18dcf163a1b1c0998b6718322e1c3cb82e5070a3b8474a89db0fae1f5406084c3008a277c4f0850d089a108c94940c1870a0b9432485a3163a170c65480c102161c5423387c5006d04ce036813327310556324806d00920a9c43995588267130432485a300da012c43c93d7002e004c3cb875f0c12479c6548a8d26fe29ac5368a6523863a4c4f48a411a4a2d742e18ec72b662c043cd8ee10b1615842868531080e031438a40b397ee30e45e28b8b079e0db42d540a381460d22024c04900da57ea024c04b02aa04cc3b985b510f201b4a3285a7254601240f381bf27ae2b9c00b8013293e217c401803306620cb40b380f50b4619241578873024e1edc05983132126354c7648e9a855f21e443b82910bca02ec3429375078a5d1453b89ca852324849489337048b57dc16683c682cf1dcc4388d990d46198a0aac04b072a452c03695fb1d3616d404e80f502aa354c76487f482ab012c2da839500da519491881bf27ae005c009896114ee35bc3e7889f1cf2104c093894503e63dec02585b5072a48c40df806d0bda37242da804b072a48c40df91fd2e8104ce0368e9b2bf64f5c00b85b5013a03d4324804b00da5194009859f10e6049c76483cf244229c43e789032ef902ce5e08b61170223fc5df406da7ae577c0258e830166012c9eb88d31d5a33fcac88da30266165c4fc815d00da3a4c0aa816710e63a747538c6682cf4f5c00b80130b6a012c67f809d01ea234c6d181330166165c4fc815d293e01b40aa91e71aa638d442e83631d5a049c3db824b1fa20b620aac06d1c6a012c9eb8cff0b6a027407a864911a63ab443c807110e6092c0aa8a771aa61824a8e4155a7ae005c3db80131afa5b74093804b27ae234c7568cff002e004c0aa87db05660ae45c98bff14a22f320aac06d27ae012c4698ead19fe201c2718a390fba38d42da809d01ea168c093824b2b561bc430489b906262d82036d3d719fe005c2da809d01ea192443c801314d629e48f390ab054e0a4443981270f6e01b450996dd079e0f646be87a10fb62a7c4f9413381664f5c469949f022a1ab40b3411593f21aa49a140b380963a0c044808d00964f5c67f88d3293e368c05986850bc611142f240b3a7ae005c0098ab10b6a027407a86490b4629dc6a989d7054e18a44398639024d012e2da8245287e178408a80f50c92168c059804b27ae234c77b8245026629ac4f48983271a072c0aa8b672406197c74d4155963a1d9c30484c71f4d04ce07a8649054e2d2c4804115924a02ce025824527ae005c0098879022a373c0aa8875024e04cc402865f01664f9c4388071010e4724b4f80cd16c9055612281151b9e012c9eb81551832304c3cb865f1e49055607a8649022a09142da943f0c122d7c5ae8af516ed028643c80a0822b012c12293d7002e004c43c960d014358f4ae6404ba7ae012c46b8f17055e4f5c02588d7048a21e42da801700261b1c6e785e10186) (ReplayFast.packedGroup 6 0x4a0c3c383428ce31bf4009960d19fe225447a8c3d04c61bf40388695233a19c453c8a770c7e3a4c6a985c710fe12d41e48905236123d667f803a912b1bf46e7422d9a4a08b2449c04911a633fc6d18061174d22260a480491855203643488038292012477f47f5804a009c19547dd8c1e31723d7c12717d91d860098c8a8d930df4720445f8396336c45683230282041a053c44d23d1028e05380a284ff1064409845f127a113413f90e2801735f4189806f001618da157c419055e1b248a446cf879e1b3c45082af24bd1d563b582408e770c442dd47298d26555c44e46dd83960ac2369c2151e96419490046cd8e5e1ccc37b84ec8d030a2c173466390c63fe231cc4a122a2355a2c6c58d0d9918ce21791fe8c0b3bf454542b7856e3942164c7a90fc24a6c3c782c910e6465c82c45f380e247e2294c7330df22ca207ac0f50a5231422f6c4e3218117866ba885486430f7c49a830b064117667e78f4901c20f8221dc30b1c5910e621c843a8b7b504c2f245a791b2165c2cc89f9261e41ac22182f7297d15de17f839d092111be3d0844c88073afc337820711b2100c372857708de47142cfcd5d0501161619985c88aef3afc17f849120ca534ca1445618de2259449b455ba0b6148a156cdd7062a0d1a08fc3cb061a26c44d7898313320c941dc9321057205ac0528135023d057e1e5830d06fa29e453b8a7f1306361c4cc89031bf60c9442a83b92642118c8528461046604ec156815f014a3612294cc0f0c262db2284c97705d113a637c85ba89b731244368c6e8987130c1e344c78aee14a2261c2cd04e911d61ce92cc88d307643ba927a888f01943d7442b81862dfa20ec7e110850c260c2973483430bfcb848ebe82cb1bc46dc84db1651017602e842b17ad017602e804d17aa226422381652a7a21a4a17416580ba2f540718bd1009a2f2444c81651e7a21a4263416580ba219c5ea405d83422f045b0841d00ba059431f8ff12c4501760d08bcd00ba21e49818bc1083a5d9c079c0f31fe1059658981a1179a017443c930311a62f0442e8363179e2f2c44c844717021d3c3788b6115322efca5e8873177a1edc92f9221150a358c8f287d914d629c40b28e9312063834489405d96c22f04b1181a108562f5c1848bcd088e2e0402e877d17a21f3c5e7887308d22efc57396dd150a1edc17291d488d311a45e08b611ace224a234c05d0efa0684223842b17ae11d435e405d888e2f045b0885f00ba0e946a8889280bb10740d083311fe239f4234805d2d3111a620e8bc116c24ad4449433190be1e642e583310e3510ae5e0801709d10c2643c804d162506865b0842b03421dcc5e084c32ed22d8401d88928343130cbb4846901161424a1a8bc3161e2f2435681a11a9e5c6c446830902ee50e499397330dce1714ae44509888e3a1423497691626354446b87772df9131e5df8bd7088e2e045b08bbd0f6e4ee4702446996c210ac2618b611782131c58784691791131e2638bc116c2464c44944e99b2a2f22263c4c3088e2c4c026804917865da4115803b00661dcc8a589f9074a5c6c446943913565ccc7a180828987111c071877717aa191c7468e84888f2c4c222c44519fe111c0268b6100922f0c5e084698076588a224c4b90e09111e222804d00922f0c8e1877b1aa233fc01581c72ed208ac0198b15044a4ad498d923f04322b6a222cb0f1792013400b916710f25714add946500c22e7a215cbc3009201343028bc8883b2f0c024841b9f2e2f521e2c1f12dc90de69ff969486cf25c440e432d8406106c1a3416194be240c5298cb9083a05842314163901a06ec230816308d10be62cb859911b253ec987896902f2067c6d482f885c70e1c3ac81fd10aa32ec906422387c6088a16cc79d2e050b0e327864d27521f3c53c8a7714f638c46a9899913ae290427490b307ae101c451896b09b216b4317831b11e6144c43d855b10310b061b8841f055e1b246c142af94fe240c36942939f8631da00ac0150099095e5b980170cf23162110d331044108ee03d897c840f0e442cc859720ca124a043c01300c221e40ba83df063a0124a63968f06c6081c11d8685148a178c2f287991fe212b406f85530c7e3a3c26a8f3d0f02021c91e423b809201840ba83df0026081c18e823b14f229dc4c18e351aa637d431f8ff10b92225405e92172c4d08ee03081750026360c5894207813a2da45e19727244d05d65f9806117f6059e3078b64810f004c43a8d4880c321e400b8013002a018404394892a6205d2043c061002a2ffc54f95df11a63bdc5fe8fa7170a2fccac88043010e3004469885d06c6072c3788017002621c443980f5024e174c1868a6312c228944bf823d17c2473c4cb897503ee17bc9f64087810e234c77b8bf3170a3e9c021885d06c6577c5fe81cb0de2201c00b801300e21e8c43981270ba610ac2168961144a09045f086c2810f234c77b8b8510ba0d8caef8bfd1bc2288469b8a6302cd018600b8013002a2ffc0308bbf010e2e141b38207100e577c5fe864107ca257a103c015010e005c00981758186059e8b48126810f00540308017002621e48b394890266300200ac087002a005c009816702ea234c42e836310e2081c48080f50832174c1868a772292449c0758b8b1556072c499420782ea234c03080170026021c00a831d0f32))) (q (q (ReplayFast.packedGroup 6 0x2e6044808b10ea2b0c1a288690b9621cc091892102ee061405c80e98cfe2be4b8882750e3a0ccc1e340b9a56a4b0c42b93128033036c091801914e603ec0458185016f13ec2f1408d81b6048c009887300ba2ecc3e981748033006406d8873024602dc06f94df2522172c2e480b900c619b40ad867310de2bec0468275078e104c22b90bd2b7603a442c847710bd03a6091801310e601743be8263113e29e471a8bb30616190c1a440b9816e537ca4b80690ff602dca6f949710ea172c06f80db024602e407487470efa1c4c38788690292362408680610f69043606d812310e6098c02e88d722f22174a0983630bc613745d98c71172a07f490d40e990be2bbc1d28d511b1102e606d8873008256ec0a48d8900c22eca05bc0db14e5006606d8019016e02e4b6a4019829621d40be80190302179206dc123101a036c074810d0f2a07ac0b987730c761c6426884cf149a086410f83c7024a596c3fe92cf0b9104960f580db01d204343ca8173101a1dcc38c8a4d024618ec2678219043e0f1c434885910ea049410e421fa806114cafb421d82fa02dc2f28d890db2172210ccb252a022bcc10f4173821a21cc0b941eb821a21cc0f5817380e205ca0f5c10d0f2a03a440687730c761c642688a1d05460fe41fb829b0b910436439886f00260434434814910ea07ac13184c301e907ae06d8219024607aa10cc2190eee091422d821c848b03a406d81231d09087610c8e8d22d10866254887304c6043406d8869043a0522086c12301d2036c2c3887510e6203467f8263002e004c02680e901b6048c02e88f5021a1d1c60b8219048a2ab45bf42458c86086617780f512a20c2c53c8a771d26260c6a9887d0c7e08648d884b5172a2b542e74219aafe30e2086c12301d2036c42f8d51074903a6406887310d20524122810d01d212a2086c79500e21dcc44640e98c3a048c02e8245002e004c06d880d1ace2b9c4348cff10e6098c0a4831d075e09ac4e58a7914ee29ec53f8e351aa629044818e650c7e19343278219021a0a4426387732296431c4468fcb135607cc38d84d10f8e21fc13e80e9153e0fa2074c0170026107c1a680e916ee2d7417284ac898f21cc43482451ace33fc00b8013024609ac4e58a7b148218740a482631cca18fc10c82911392048c1228017002621cc06d8cff1ace098c13589cb14f629046008dcf279108664398869048a359c00b80130246272c53b8d530292131c40682451ace33fc00b812310e6431c3b982812c060864bad44c79de6048c1228017101a359c67f803b0d8a35fc43994b5098e06048d385c8898f203406d8123078e2cc42e38745281e50ea256c81f1b86119a135c61d048a005c00986850d2a09ac53d8a41052309146b38cff10e6098c06d810d17ee2e2c61f8ad11c490436406824519fe048c2f285e300765c6c4908773264e043444683f30d6909ae0918245002e004c4068d6719fe21cc131867b113e08ac2f295f10bc6104cb8d803b12424c9c3b983f304d60a42122c869029220344398245217a21bc1cf801323ee098c43a80f5095a130e9948c5a895b1e547ae87732e6109164398c5b048a12a643a80f4848b21a443781490246191c00988730d16272c0f78a7700e24c7a06dd1c32e9a21a4122886f101a1dec43981230056036c67f803b04562c540e3971103b308943e340db901a1dec42c812311c2036c25b8daf10ea46d456589f9099e59e4254820f03b24dec9c044a9a08614aa122c77b10b221a4406812311921dec439805d0952005c67f801304c621d433d8a791c6a09140e3802b2aa24c9c11281f30aae0c2c5d48b5f0b4242b2122c1230952005c0098873101a33fc13188750cf629dc6a98869029201c443f83c9054e18fc53c89ef1c6a03d4464877b00ba17242e380bd223a10442d4869509864a7412284ad0e7a15242bd44c381160224af4971909ba07cc2ef855701d25652122c77b0986023412244c399fe005c3bd887302465c6422b820f0986019c26a44a990ea131c7f0812300ba21a40a4887301ea01c40aa858103e629ac4f78a450ef6185c2d4874309ba12a42ef458190e6048c02e814901ea01c40aa8a6b11923f8471a8e55095312a4a748c36895301c407a86451be62fdc5b581030951131e07a880d024601743bd88730b0212dc45e84c7002619c40f9962b11923ea41858aa1180119c694d8fcb104e389a2c0c86910de23822bac97b22f9155e710834b2ba22fda2a4c5810aea1b9a208c9d117ed0d862ab85490f250d46994926e824721d443781228537056c208414f935e554a091c12302e5052e0a5814f0b9108b66a98f0518b5048e43981232885087662d8dcf27d63c120aacf0510fe2eb41ef8bfa824703d40aa822d1162203432f887919fe5834009877322960d0c43982630536540410e821b06a2401c26781230b9218fc1b04123a23a19c482181230e3119c67979593078d048e5268123078d0d866008bb3187a0f7c445429b901a1dcc1a18ae10066391c591933304de422498d8361053603da116c65f00c208b40d8880d072a19c495a923f26320364993467180ce2c32116c8b102ab203432f887901ea1bf443980710ce2018474e88950736459c42f92830e8e08b40aa489590e6203407a86710cbe018444a8b0717652256406865f10e619c403086fd10f2) (ReplayFast.packedGroup 6 0x2c40598019002e048cb068f4100ba1edc1b1803b0183013400c848d10f2005c009812717ee2aac5d48b6b08220ad40c481011ca502ce0268879002e470ca32803b2a1102c60268879002e004c01a80b128ca470c9d585fd26fd02c601a80170026013400c81270166048cb068f4100ba1edc74f836301620302059c035002e004c0268019024e54c402e87b71d3e232405980c181ea449c53c8a771c6a0ad46688b5e816754c402e8781009a21e400b80130cce1344015887104c638e40f981d9038d00d600b80130032049c059815b006a030c060880508560a845d9887105ca2a5400b80130ba20064093804d079e106407a89ff0d2a449c53f890308c20d8c8a590a302e62ec2060c03502b602cc4c289c9002e004c00c8127009a0f3c20c82e501820d0c3a38773194e03d434a85a9224e29fc4818461070a2a345b987cf02e70b0c91040c18032049c02683cf002e004c20c805d1b5626c44d68e351a4a3824893807382962dd201ac0b300e600d407a8ca702fa0d0c5c58181187d01ce0ad80b30032049c0268017002620140608b8b16fe01cc15a8b2b00b901ce0268879002e00645c58b7f02fa0054570807281830064093804d02b6005c00980b301822ea49f3810d176500d630e8019024e01340ad83cf002e004c20c80b302e600d41a18b8b187e2dac3b982e5070a30ec23081998f9e09e20b9c61d0032005c026887915ce06640b98c3e83332b9c0c08b8b021a2e520c0c019024e005c009805d2e360c4c0598ae7009a056c1e788531b56292c4d6871f187634943b98e79287222ca0adc18102b603d20c0c0b3002e004c00c8127194e030c5d1971b287230020becca710be199c2688661218e425c00c86a310e2122a0adcbf3016600640268879002e1874b178bf702b62b9c0b9c10d10ed056e0268879002e00645708035174605d4039c7731646422443b80731c9d00d60268879002e0064b8d932700ce3bc401a8876816700ec6b5817302b600ec00c8127009a005c0098419079e02cc07a817d171616ac61c417d879e106434a912724e229fc3cb89032c1502ce00c8127002e0134009815b02e60f3c20c803b10f2425c05e887100e21f0c8e4866b024a0d0c059805c82e700eca45415b82e6056c6014173807635ac01d804d10f2005c0098019024e214c20c83cf02e62e2c5c892d32bb249f451588fa82e70064093804d079e005c00984191b9e00ec429838505ca2dc45b587971cbe576445986950295056e5bb8385172d052e43880f4816702cc0ad814b16ba2e4489981990815056e5b28bfd22661e5c533898c829716ac9148b71163226c2092cb7f17462ebc20c85aa8247013443c801700c24a0a086c10d002e004c00c81270076048cb8d932700ce3bc401a94392cce01743b9867506263fc432a88571a5500d6b8d932703ce2b841ca834322964eb4b778301006a09b40de86e7042e504a091c019024e005c009804d018612345bf8ba51746120c5da82a100860b9420c8461136226b445d8d251c5239e40f987cd1c9e428a086c019024e013400b801319fe33f4aef88d322ce01843a3885d01e6017443896d91b4603d4b9f919116be2ec4ab08baf091a2dfc54a8ba51746178ca5e84190d0a228492f88fd14fe193448191eb122503ce67e874722ce577c67f8019024e013400b8013067e0c4c21490931fe2354c31f866f08a21374a6b8019024e0c4c43c8d63142654745c286f103fa35b458f40e9867e2b9c00980e30032049c18984292126354c19f8ff10c7e5474b6780e3029200646b18126817321ac05c8c3d01d2305a076c85d10b20e847f8878101aa1e62074c0e91d220e8c5ca40e981d201045ca40e981d2005c43680f51802316c0a486450292098c00c8127172a043494780f314e21d4c48180ec821b0064093841502920cfca0687bb0f322ecc717867481e70064093928f14da29c452089031c2603b692d8b7681d3352c3c18b94817321ac05c80db90c6052205cc0b9002e316a05ccc3d16ea07f400c812706e603b4600923b17661e6403a8675131a5ab2046c04321c901fe0dc8296803300644399636803321cc00c8c6710e6036c638807f10e60234437801301b62e5405c80e90032038c0a4807102463a7402e81fd0e9e300458b865106da263453b834d1f5e272a05cc0b901d321cc04680e3111102e6046801901b6048c079408d90d20064439814901b6023400b80132b2e528c638408d803221bc07484a880ff21cc03f826301b6006440680b9008205240388e9d0246023462e8c5718b21d243288a25147a3fc460888190c7e13fc654408d901a01040a4807f003221cc12a80f5011a01c47828bb314da290400c880d008202e403f88730292098c0388d2d0e8e3fa2074c87304c6052403880db01d101fe046887300fe2eca046c80d0082052406d808d1e9e21bc043408d901a01040a480db003202e4439807104c6095407a808d07463a44074c3510025023600c8873101a01040a4812300ba0c7406d807102ea0d94437808c8173459c01d401990d2200c00c90c70c7e133c2e58ac310e6048c5ab886910de0d140a488750026098c05c91a725761a147ac86c113f24ad413383f303ce0f1ca4287951cc902e600c84cf01b62b0c2e58b57066221d443490c7003a21cc0448453017217946a7818101d1)) (q (ReplayFast.packedGroup 6 0x44c00a846b004303ac3b981130032052400a81010026043401095590c7e04cc438954282671dcc2e388712c81008600c812714ca34940108edc821b004c00c806b01ea19143458a0e820321b4075877b01ea044c08040eb868634b408980eb10da03d4080d34b01e70524035864515ce017400a8019024e538c56391fb1ac503ae00a95f881d321b4bb780f481a704cc06980e90ba221c400a886d002601ac00c812704aa219ca068263029249fc53b8a7b1b9e354c52089cd2aa9034e074886d002600642e880152386034c438826310ce423a074c0e901ea00640358687024e21ac43280130292191492f80ea81d337cc035c0150032049c5fd8101171e01ac0798c5d01d230dc0ad839500ba376471a89b1245204320adc0150202056a074c10101d200540adcbad171e2fec0798c5d0032049c0ad8013229a26bc0a6c07502cd03a642980e902b61d82074c06b072a0174074810d829200547ca40e98032049c189801502022e3c5fd80f318ba0b9407483850e3e3dc2079c101021a00d400c8127002a2fec08080e3029204340798013083201ac0748b8f070a1ddc099950b175a0e9403a8a77029a22943428ddb0bc6498c2f2414d8eee038c0a48019024e0f3c3e6975902e6260c52c832519ee315c05e81bf25365a34673821b029905ce3bb8019024e10640718149009230941e7899b14d60ee46588df504b61e5431f8c5b0a8e171a099c0e30227191c0a440f39d5200d2035c0e9002a044c099914b002a04045c780e902663044021815b00262fec1c28019024e316401a8acf18ba41040798e79175a29e445d8481068601aa099c019024e00545fd815b002610640748101171e0e145598c57026631643a789d3006a317482082e51cf229e453d8a7f1c6229044818a172bca20842338e73020e15740c5850c82cf3e540a4415b802a2802099d129002a2fec0808b8f18ba03a41c28019024e214c42f877318ae316c4328149079e16ac20c886b0ec1040600a810d02660404368814f802a0104a634133821a0054297886d020200540998c57021a17445fd8019024e052402483cf184a217c7a087470f0631645938c5d01721bc443f805d14d63a4c3828d7b096a20ca080c10d002a04042978148820300541cd810d0032012461281010f06352c6a480128203005400c812707422eb403a89af131a0e6c02e83630266315c0748bfb18ba1e5c6fe8101239104ce08680e9002a2fec00c812710a6186c3c08149079e217ca988d2d06c60174b3d950b175a01d44c689af212637f43b0886d039229ac4c1832502030404703412380ea29da089d2571821043600a8c372c5203a2079c199229903a600a8b6e81b7005496840c1a7ce0304061c0150032049c01a886b10c605241e78bb30ba6053a060cba302ea036a059cc15002a316404fc60f16e500d603080350efa0064093922f10be00547fc83950181018600a8ad2806b038c0a48049002a00d48198c24806b005401a80b318b100d60718015006a00640938149013e217445e8013018601844d78a771e3e21c407a80e9119e03cc5598b8f17f62dbc2b994bd079e106458086851226178c2969191159503ce0098019024e351c075c16717e5018600995910032049c0a480151436354c03094a7083229d43788d1b17f63834474869111f901866a98013002a564400c8127029201844388b0b01ea03e407480eb0c8a358c8a2951c81d7006409386f10ca21e840098d5321ce286c68d80f5133200545c78bfb2a76274c1e7801b0c7e193c4b985c7080e12d457d87090ab243642868119077903a65fe8c5717222dc4b9194168187027c42e88bd002a0306074805c813f00d42e88015072a017405c80e880c301c46338e9d0ca100d600a90fb002a0064093803526ae217201ac3a50032049c071814902ea0054b6c84b5006a027c03080b38cf22dca04fcb710c1e304a030c33f003200540938619199a21acb70403598b22e3c30c8c56802b0134024803500c200545d391c3009a012443c801722ce519467d401580c201340248035154e2fd400a8b69009a0064093801700260ad44d7898d079e10641bd8463013e5834222409f86f63f3c080891680c3013402480350032049c5fa8b8900c22e9c00b8013056a26bc8a68c2d19fe0052030c035009a01245c48019024e2fd41e7801700261064553831d18162da41c2804300c230b42d582e521ae1db447f8461136226bc4d988bb1aa629047148d6305b2069461581d310e2255407a864f094d018601a804d00922e245fa8b69070a006409383cf002e004c20c8aa70c8e577c449809d1852309c02e80f52a92027c0fe94bd1c6a1f64b8789b114f21e845808912806b0064093804d002e004c01a8cff2bbe234c8b3885910ba1d1c1b18061160e01743db80f30162263471a8a1b1aa626c453c8e051afa1a1400f80f501d6447c34a869b21ce1bc45c58bf7155630345b58e0d079e244a058c019024e017418991a11f9e41b485c4061806a234c42e8363009a33fc0309167176604344f840358032049c0268017002600d405880b3018654c43c0805d0f6e3a7c46480c10e3e424c15a8ba31ee20b5c01581230456071c58a822504a64ad40894123806a02c4059804d0032049c00b8013018654c474f87b700ba23240609093056a04cc5d940c3806a) (ReplayFast.packedGroup 6 0x1e641b4867501be0d240a6898c80db018403680c3185101b600a8061018601b461695df1e9e5644069406d809a21e400b801511ae0064403806d1ab2502a069c06116d20064093804d174e01d44b083d5061a005c009801511ae03d4027845b185a577c7a789fd184e2e242a2946900860dfc320897f047a28d402e897503ee437c1b385748187005c009801511ae0064093885d10b2197c7f883a30f323a7c33780d5099e521c68140c181ea030400a8019024e233446b88d5118205245d68c59186e3174009807514ee4ea2060c04f01660bbc00b80130032049c0268075131a0c3400a865f10ba01741b183a308524684bb240b3a4ea013a030c049009a4f5a027c0150032049c0278c0b0092052402680e310ce306407a91a300c2004cb9280b3174a030460a87cf1ff23f34b9d810c8183006409380b3009e302c024804d0292018400a95f31ff102ce00a804f18160124a9e814880db05240248cfa809f013c030c86b182d013e5518015002601b4608804f1d060e7ca9e8c1910be05243a38061182a4eac3e795bb170e01ac44e8a7914ee29ec7188a412166163404380f5016319144eb8d530032049c1eb910308e2347c40e8629076a405c4514087802a0e7caf0406b8d0a1a2c51f80f480c301ac60680150026013c1cf885f1d0601b4a9e81491832304400c812703de1dec6098b8703462d9c3cb805d06e60c4c21480612125013e0368015174a021c46688d50162217c00c8127009e5b9c4fb40b18032049c5d28015010e23340a4807514ee26340358c0d08b60d8cb798fea810f00640938ba500da005442e83a3009d01b60358c0d002a0064093804d0cbe359c02e8e9f174a2d9c2148369046d01ae00a8019024e41a46088017009a197c46b8d670026017442e8b671d3e2e94214836300ea4772030d31f298a03d201ac07514ee386200ac06b002a45d2010cc390bf22dc200ac061006a0054043806d17fe00843bd89e31db500860108087269500860108087174600640938035166901b6043802117461744036805d002a00640938721017205d40a480411ff1021e2e8806d00ba00d400a80b10e4202e4043804111c203b2043c019024e01b402e80b10ba21c8405c8086816302cc06080b10dfa17440368021139e1dcc06180f501a62bbc0a440d38032049c036805d06ca0f2c20a80211d3e00d403580750c8a5dbc8f2898d135e221c6bc8fe716ee063c6d59293034e255c0e8812d129e24c42d240c3806a00544369454818300845d290f900d502c6036805d006a008403580150032049c0588bb1018201043bd81491db623240748b5e818300845d78035176a01b402e959b16fe03040a4886500422eca060c06d00ba00640938415004212342d540b1804200640368e9f00ba049c1e583650162030c06980c10649034e036805d0032049c429897f1a4a32e4b798ced0ec1030e035806d00ba0d9400c8127082a008474f88530082052403a90930ec221b407a8645110e030605e8f74816301b402e803500d6006409380b116ee3dd40cb80bd20dd02c6036805d06ca006409383cb082a00d403588531fb226c44d689831c6a349452c96f314ae07c43b0406d80da2004035406d81b602c403688b51352178c2f289a7116e13dc27a80f901ee4cd484480ef10ae4aba036c0b100da095a058c0b100da02cc00a8013006a00840358019024e58349f380eb0292238424689cf024a01d44d78a4f15d258fa058c06d006a008400c8c732c1a02c440280128163036c01a8019116a178c2f2886309ee03e40a489f9053e4c5a036c0db006a00840358019024e02c406080c310da03d40698c0316ee2ed4aaf8ac1185a0104a988149164e31a40368d1e81a7030c06080b10ea6034c06d886d01ea00d403580412a62052459383c481a701ac30080b0818703041cd80db00421c840358019024e004c0a78ba717ea027407a814716d1030601080150032049c7fc872101b6008406040b18e4200d4010806b002a00640938c0b0162052424680d301860e6ca638ba517e630645518c1310da03d4186807519661bc416e84890f2e19142db8a25147a29940e281cd0fa220744cb80f38bde37da061c02101621c840698019029200d400a93d501b600845f993e70185034e06d8021002a0064093953101823fe2058c0db0082218c00c8127010f00540108ff8806b00d47548019024e008400a8ff90026038c0a480490032049c010806b010e2e9c5fa8075135e44dc5b44087806a5834009801901c605246a480f2806b00640718149004201ac0588013006a034c02e8e9f119203cc38f808724b903ce010806b002a00640938a451f52048c70240d3802a5a3a058cd4b0f0600d601a80da8043034c030886501e602c4089814900d600540108019024e02cc6d1805d095617d405c4113822603ce0588019024e008442e8da306c60e84435803500261edc2ea887101e603d2058c021002a21ac47080b10266053c01a413390d6044e0098019024e01ac43880f50226351cb164113829201ac07a86450032049c53b8d531ac6451ca8e40b180260064010801506c60e841ca80350f6e2914adb80b0821b1bc460941018032049c02e831304b647c466583b880430084075c86501a70054a21402181a601ac83980eb00420e5408088b510ba178c45593f08203))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4cb8641f1802659420f7c01304b907ae009866483b3004cb5441d380265aba0e4c0132cf9071e009964e8383004caa341bd80263bea0dcc01305e5068e0098c928333004c23e419780263ff20c7c01309ad062600994768303004ca73417d80264b9a0bac01328c505ce0099170805b004c016416b80260eaa0b3c0130759056e00988dc82ab004c5cc414f8026317a0a6c013158905260098c04828f004c1d3413380260ea2096c01317a5049e0098c82824b004c46f411380263222086c01311c504060098c1a81f3004c62040ef802630ba076c013176d03ae0098b7881d3004c3c540e3802631d206dc0130f0903560098c6a81a7004c3c640c380261e22060c013192102e650d8c30816700ac12940af8c4e18b40b580ae8163020c14093fb0b95027e0098c8917de31b4b378b9a809b013442a409d8026317c6448bed25f22de204bc013260e2f4cb4d8c04810f004c388406d97ca2dc45e58b9106262c7a035c01315d90186038815480bb004c236404f95b201363a5900a80830e245be402fadf2025c3f889f880431aac1cb82ff0882363483580972491007e3f4915e8033004c63e4017802630245ff8c03180a4c1c6944015802623741834013802645d400b8013002a359c0594013802a005c6b380410026316404f804e8027005400b80212476004c1cf953d10be007c0268019024e452c8e181a300ba3dd42a584291612036439a84f50e7229dc0418999020206f40ed80692e2200bc43b8361009342843c9402f8042005c00a839f2296006491d804d2386068c7ba80d90a9613d4041885f0e72004c093805d0852007c5848a77133204040de81db00d25c4496c94ba803f01340108015002e0e7c00c81270d0a0124030885f0bc6179491d953d00261a2c03580f5003e470c27a8739034621c4ac1805d04c61f0c2148cb5005e29dc2e3899925b20404a674049802a005c1cf8853013a0084342889900c2179406f8019024e005c00a8d6700823164024804d2386068c02e8b8f16de0dcc7e78e3514f22644520804f1eea4ae40ae84290626317462b953d02921e5c2e8875f15661ac48498d5321ce21f42af83550c9a193c4f94061802a005c6b38a4480930054a4c80168083013400a80170042359c1cf804f0032049c390806d044e01243c38061016222640208685148a01ac2f1801f18ba410424080810a1e29e406c903d113e01742098a61128a21dc03384d10f62485439b40418082013400a80171ace013c3ee804d009e01b4113872100921e1c00b8087002a359c05880410f9e227453c860f0901021e0278015002e359c0439753008102c600a8017073e214c04ece910ec1021e02785fd008101860108017002a23341ff84050f7d012600a8ed7002d010600a8017073e010442f804d009e01b411387210f0e01840098b77002a005c6b38b6f151a1f3c3ad8149010e01ac07a889d00924ca2036c721002a005c04e80612a7a013400b801516ba01b49bf4087809a005c043937e813b005400b839f1d22005400b8d67009e0f6c00a8017073e1c84020885d009a359c027847b0c1e49ba036c78115ad018600b923b0029013600a8e83002d012653c8a770f3a38c485980b080830054a9e801680432b4c00a8d67002f0064036804d0042012400b8041002a235c0308d5b281501b60108ad2807708a414340218076018400a80210ef646bcb0695f31aa2004c02e809d02910086010804180c23a3400a402180da00847e28853003220143b0801718ba21b407a81490c8a18c2010c01500420d8c979802100822eb485f8b8e808300ec05c4021803200845bf8041002e2ce2020c03b17162e3c2fa804e804300ec010804110ca13f49774041804200640938149152e00ec5d489e5009d008601d806d00322ebc59c8017004100ee0368061002a00640938e8d007603040a480410cc50306036801500c23a3401d8019018221b407a886b235e3e4c7488f7500e2098c6e78e9f06c602f40278019024e4724a2596e5175903060368879002a0184746803b0032049c7fc80151d1a1dec91e406d80c2005400c81270ee6464c03688d51182030476d8ff88183018400a919300da23340a488c10026027416d805c813b29140278019024e2c2453b8075255a2ea2036c9cf00c3005400c812700c221b40368f4f013a577c7fc409d80da005446a8859002a0184436806d013a3d3c00c8127018219847fc40c180c2027443385c90b8e00bc8cf887119c62d5a036c06110e201844368013013a01b406980c30181034e04e801503824e746a840c180c221b403688670292004c00c8127175a29142778a77283501b60308867029221b40098019024e01b4a0d8bb309de29da036c06110da004c00a86c7013a00643428a45003e217c76d83990d790186030806d0c02013a036c06d00c202e6976804e80db018400a80b926ca514c363806d0032049c4658061009e183c9bf40b980320184363806d0026017407a868b002a049c3cc8ff10cea2bfc2a980df2af21354add80b90292442494240b98032049c214801501c62194697826306c6426c453406d8ba200544358f9300ba02e4638406180c2005442980c10ba201b46128c5901861d8405c8f9300b9030e00a8019024e2264061936512ce514c93795bb1151030e00c812700ba10a4a858bad16de) (ReplayFast.packedGroup 6 0x1d743f1883925ea193417083e9080e56cc580850c85c3328452d8d611482295450d875d051a0b8438688230eaa142c4fa40238bfe008a313c1450e0e50dc14686528c3b0bdc4fc45f58bea03b230cd5b305e2186230dc30b0862481430cc53106b22a1c5014617915a144c304c0a50d3618ba300c8e5089a2594543856712b21be4511820485eb01e446882f48bf316845bd45f587e605522f7c5a10226438438545378cb6262a067c3e70cba033cab543e587ca07344ce44a38a6e48b46a985bf1f7201d44eb86951e56449c2038937105616b425192728bc30f9c6ab81430941177e4398be4876716841d9421191b20bfc1cb858d26f21f9c10882a52801175603a8be88ba70dac36e8b808b9b2fdc0028bc48b0f0e642f243f187e2161a2dbc071196230022d2cc7f0b43219428f459d8ece04022c9c1c3047116360ce843f092d161e21c84948b033a7466d8b948afb16cc594457ba0ca09ba2bcc523103a17722bac83b17650a2e2c7828a847b413c11e45738b463cca2b1c6951819157e0198ada89d3405c27489d88a2f1a2428b4387996e164a014c029004a009c8ed8a9483670c341e581b31bf508be1c3822e86cf349465c85572dba35f458095b12b520d1c29182010e561c9c39283670681155e6928cb91602155a2aec4310aaf38b445c45278a4e08da29dc6990ac6189a233c3990bc50a26233828908c511fe1bd814885eb0bd423f41ad835a081222fcca114aa366c50d850d08be2ca46eb853b2199154e6928cb91afa56cc580855b24390dc61b88eb0820f23c4083881a873f0e7c4fc447f88fe20822a5c71506b10ffe3ba9683007e0b4c1ff4549861e1cea288c11926ed139e27385111239151e186881d114625bc689847089db183427645458c262dc229dc3dd020d0dee1bd80ea8a5f08ac29785451d3e1edc6de8a7914ee29fc4c18e351b0e266448196d70c222154582860d038e0a0c5d28c131782089c36483cb264254341928d351e1e24bc174452f84561a2c559950b17f6315c5f18bad0a5e14ec1e5885514aa294c52f89991a4a240c1dd950d08c6046c31288130e2a3e422a2cbfb17c6178429dcc570ec63042224c9dd089114be5fd8c6308322f8a295c9890e1914962a68344858b03ac307814e825f167c03440bb83ae0b12032c06515ee173426580f7157602ec8de812e81fb083407e42c5841a47141ae824f03060b1422a418f9b0e063a10dc21b01f9147e8c080188a371a2c54545178d1a14c2287c08b0af90ede42783b70c5111e60cf847929b913fe97b8082899b132c17f8779099a210a27ec42f0fb6080c51344efa08a5c247de841c89c301d494644d78ea6046408b811b089a11c40dd8f010b761bdc270872c898f01d425d44c3a40a22743e2889e89771ebc258c873003112b603c86a08957052c00c43598fae0d62245d2051e4e0d6444e44898b1e1a047fd43698e0a1c3437a828d05b50d6e1ad929706d203b2241c7d705cd12064398ba088fb1fe4b21447b90d6006223bd127029511b643987ae87df0fbc1f8932688d721cc5de428b8d261a4444d88210516234411d827486b74a5c09642b798f60adc5f4433d81f20e0c5b5426581065c6cbb58265264d09be9ee925506b5085e2e48ae1218e178c94e92e909f5077e1cc86a928261ab435585c90b8e431c45794c3042e0e9c19e81df04dd115e4fc87ed2241114e64e88ea88a31dc4517444589f622bc3e585cb03ce2d5a0dbc44b036d10ee46188b6885719cc3378a610bca178c570823508564572168c2f705a22112215c771225908fe0218373047d104630480ea86d30da40754405896244fa201c8d905fa0bdc95a80690d5e067c374416b866e0cec0f2816a87ff0854b8c40b385fe02ca1fcc4cf0e2d0fde43787ae87e70dfc07541a3903a11c20b9c0ed034605cc8af815487b7192474443c590d6218c1e243d7acfe2cec5cb435788961fdc45a8356878b01c463f43bd8af20e9204ac6bb01290ed618e838304f201d45bd43ad90d6295441d88548757168c68290aa8753086c68e42f5903614ec41042ed872a171a13ac2f505d902d61c880b480070c3c00140af909e02ba0c5c275291d039e0c580e6874f187443b43a58c3a1492097c61d025d03d628f80f4874719a407a43a18a3603d21cfc6a701e90e6e35280f487331a8c07a43958cc203d21bec6b301e90dbe28b80f4803b007427a8ed88007000c493434199ea0d021b5c36b087507e621781f8860f39f4183436da35612ea1b2d4f911d10d86322916e86ab0dbcbb74351873a100a073c69701cd0d16778859c8687150c0894333aca6044a198c8bf01b90c0645a931485e7099c35f42ef8efe59e20c3c187133d0b76110932e85b7009c48742d9a826513a161c365242d0ad601387028443230c11042a18722501214fc3932d71035e3a380d685371fa494d41a9851e06a214bc7b32d310a46a928126850f36443e44279aa6e1eba13ad4fd0ec109b6982801884d746ec08942679ec61d82131cad901a909767b5815484af327c0774255992e03b2122d6eb029108f68748154846f18f407a422b91de2e8c1c48b5e844b2ee4089837d180d05fe3a8872e807b2c2401e8a768027004c0bf412180260482023c013008d04ae009812a843f004c37540938026024a10ec0130f2108660098d3e83ef)) (q (ReplayFast.packedGroup 6 0x47a030c029100e034c0f8854302be1bbc42a8a551aa63e047958a53197234943f18ab51722304c63384070bf630e4019890d00c22f2caf681f9086214320afc79d0c9a396a08fc85514aa354c7c08f2b14a632e46928a5b1482286c3f186c70b6a1e5c6fc804523561934226840712f2047c2fd814104ea2e2c40d8033121a0d640308cef1701050626c885514aa286c8d58a531a4a296c6b089d70396336c15891311096213441e86170a19047e42a8a551aa63cac50d91ab080e13645298d2514b635844eb8b952362072c66d84b90562212c426883d0a2656fc30488ac81a3504c2f1406195c25c7c06840458eba011202cc81d13b101564588be4808b215452a8d531f023cac52d8a4114361f8cad287971bf246ac32684a7089a11c44be89e1138201147728a031046072c24140298b4200a46378c8d00c21bbc60f876310aa295403a84a917e100a60a0802900c201542548058813f349420f8d83113e35f40b785d70c6d0166246814b00e221fc5358d8710aa1d8c60b40558dde0184014809f044e12a42d08c0715922fbca4e830d0796057c73c91491afa047ca8682f108c60acc4a3897705d2015402c90a521e609fa04fc5a100520184377809f18da2e445fe818f196229ac53889831b0e240c42a84a90465097620f832084672ff45f294a72a1a08cc6fd418f8b421574636409f80c200a404f855d029612a4246887f031e29aa104c84d0411027e2d08c070dde12a404f402980c200a412e8c6915b24d6c3bc81ef072a2364133863484bb00a403086ef04ba01aa142c429248635f4156855a84bb097414281f110aa295403a84a917d50a160f783950ef24d6c46c808704cf0e64019836b1c8e161c37289210b32149a12ec5a103de0e54642877926b62f54133811d07320dac72385e519c6467c155402980c21bbc01485a1172231b4141828503ef12a45f24029805207bc03086ef07a215740fb87651ed507de2da88551cb6295450d8d53235616fc43f81f707ce09743298471039618344e08ee487a316840309056865f168482b41f7a9f23f5c5c7402983de0184377839503ee236401483990bc6179437286e909ea16640cf84d5055708d42e741f780c212a4a04402983de1b1c2da828310aa295450d8d531b3600a408e85bf0aba21f443f83c31fae132208ec5a1248d018608e806118d22b64a978c3906d6319a030c1f700d6018442a81f100c221543b1811d010e0dac60b40618a86047437781ef0b6a29546c38d5300ea0aac1e8832f00c25c1c439852e87a32fac60183df10e65072197cd53065e16dc1b5c7791c8e1f8482291b31d164cdca098b10865f0cbc3b18aa3058e5c1c60b432f9b36354c50d8029065e5c1c2db432f858e17ec2e642c797e600145e042ab8a861bbc08e82ab2a420bfc3bc82ab14aa354c15c8f0519a6536215cc79509de01c2116c07104590aae52a8d530b7e294c65c8d2505561d1c3b181f11e564d6c17f88d9057221f443f864d07922a8c2b78bc1089a0dac67785310ab21a6421c889d092a1f340cf92951e62305a155ca551aa616fc7958a5300ea366c50d80292d46349417f88d9057221f443f864d079211340438033058e1a1434c869b0bca14c46e582ab13f10b1e17f8779151622843e68413252a3a2c19795d3042602ca15cc7790f2a01c43f0929484d7168481342678b420bfc3bc88d9252a212460e87cd0fda1d8cac78855148e2fba08ec11d02831514609411d8dde04741338140841312d439188ac8337218460441418b4232345ce8c81050a0b1a08ec6ef03de04740a082830e4216d442a8a5500ea5d0c007ce5b0c9e215452a8a1b235619346a985bf08e22704253897d12ba101c2268cb114a632e46928a5b1ac2275c6cd81cb19b6003c158884b107a33bc22e8531014a1a647f18a8a8283168408e86ef04d62e6c9ed833310aa14ac4268c7f0dea1bcc52a88ad130208240a08c0710e6027a0a0c5a104d621545298d2514aa26645cd845b03360502104c5a1097e30720cdc5a107a22cb20a0c5a102822b24253840712e626842d683eb014a4ecc1e0889f0572097a08ec6ef03de16d410484f905061e843d1872110aa29545298a5f1b0e286c6a98d9b13ae01d469289031e5600a4253844d080e25f44a4893b0ba60f7c42d8df51602001420984210c8a14c42ac8699151615943168b811e7e066c4478167023a09bc31785a9171518b60e58e2b0646225c427862e8ba71e8c3d0885514aa354c79584711382129c4be895d14a632e46928a5b1ac2366c50d8b85001e0dac11c44f98b4208243778c07013e0bae2d094b884131bbc39081ef0b6a116c14188550412295452d8a531436366c6b08d25197200a427c807100ea174c68782398f46215452a8d531e561e84253897d05d611c44e0895d089a294c65c8d2514b635846cd8a1b0396003c11c8ec319de07d443d8531103a1a6441a44f98b422f5442a8a531a4a32e4677836b0e4231fc45c8873295d082619f845b0dde1c840f785b510aa295452d8a531436354c6cd8d611a4a00a42a18f2b00e21e8c3d08075094e11c44ae897d1382343c007c1cb05620bac11c8209001e000c37a8f6709f1150e2d085428657050c0a2832a8c53165c1f8c19f07e115760a580708a1710a42ae42e19bf21e5c6508a551aa621fc0a28a531a4a) (ReplayFast.packedGroup 6 0x15e2d78546801f02bc3a58057001e007c42a8a55143634440a580d110e6066e97e8bda82631e8c43f828d0e0d03463a5885514a6349452d8a2914aa02e41ec8d8e8173354c873874b0de225947dc89370d72454a057c01f00c32dcc3098c1480b33e740684057801e01c40f780570e96396c42a863f0172295202bc01f18e100ee17f839700464de404081bf011e598c67840238bc6504c36f9154801f168400f8c77191a2ee400785a500461d2c42a8a531a4a296c5148a550296168460386f10e96259459789991b362ee4580807b12e621cc02a40238b4231dc3a58855191a296c51485a5023a008c64288250c0a285a011c5a1183a052c2d0880718ee1bc43a5885514a6349452d8a2912ca2cbc65c8a551b36286c01d8cf10e1244c43ca853f00460574677869b00b2071c5ea88a1049a091c21692e517dd008e2d08ac909c6148c5188549004500ee2d0880713ae286c63b86f10e962b240df81c500b212cc291803b1282207402b84bf286e27647c880af0a6a1c1202cc5a105fe2364677869b17aa22841cb821108261eac207403b8b4207340e28a1b18ee1bc456484e30a4628c440e87a713b211242a44023a5ba1e9a007c6ef00c200ec00f92e103de59ac52a8a1b1aa6366c0078b9d0396066cb358a55143631e45ce81cb1af6321c6f0879521fa4b846a98fd700ea2fc42df8d1114b628a46b0845b09523cac011844d188a25e48be80c3183e071c2818ae105e5008e50d81cb21fa35ec3788d531fae16fc2d48f2b13b211342388549120e25e425c802322f9003e2d0801f00760184377966b14aa003c03a88732a21003e00f966b14aa4b8403a81ef001e343c6a980751b36286c0e5886110e62f62007d66b14aa354c2df92e1143634445298d2514b628a436385b511b2003c0d986f112ca3ee40fb80c3038e1e547988e5b19e221fc0988653038a0c7c02c847083ef354c2df815d033a1ab449b86e91e560e520e3c8d90fce20fc42085970c3906ceb358a5500ea52aa007d2e12cd6295450d8d1114a627ac6928a5b1452358403a800f0de225940e38b83171606cc25441c7acd629549708a5b1ac2294c6928a1b1a22003c3788a2912ca01d42a78a551436072c87e84b525c2344452989eb1a4a296c51482ed03671bc42d489d90622128a007c45b100e01d42da8b9317ce072c15884a90472003a08fc85514a63494050840707c6363a030c03b003e2ecc03885808077168400f8c770de232349ed8b9b17722b24970966b0666295452d8a531436366c5148d2521fa2cbc4b285a500763214006882524a634a46db8d69151612740b8891b08be24e201dc5a118ee2e6c9ed90fd0a7e2ee44038b2d0b422b2401d903f11f100a60f980b2803f00a44358c6700525cf400f8ca114aa047c030418f861a34e200fc06b005250c40f7802900c2063c3b181b32e7a1ef43f4886b10de230c038801f1d3e15bc5358bdb13061d1c8e48cf7017a1c042e485cb13724ad42d482fb1082467cbac8c0c83670a0c0308029031f5cf442a8a55023f01d443595c280c316847c68028808b1fa44628dec80770f4c3e040298b421c840f786ef005201146468c6f2b4a1d743cb8df91942302452a8a5b14a6286c6a98075148232e47c0887f17e20f9c03085390a7a3f5ca1b8a0310461c345ce884d056600ec8b682e717ae25dc1a38e55134605b421a40618b4232346508a5500ea2fc46a98f8114a632e452d8a4114362b343ae8df90c7e569460487970e4201845ce916d17ae0c2c08f84851035047e2538a371e52242c78487de80c341441048cda808b00a4377804500c2047c0e381b2823f07bc3778029008a01840c7811f044e16d4ad2875d0f2e37e46508a5514b6294c50d8d5300ea29046928cb92e423e0443f83e703ee53e430684a7089a2f6c5f9897d22da09d45e088230d96122a0fbcf810f2e1d74ad2822729b22fec4dd916d1406208c5e487d70faa09d4677823a8367215452a807503ed047e022814b03de16d43778029008a01840c786c718ce1684403940d044e56943ae8df91942295452d8a531436354c03a8a411a4a32e4b908f81283a189c1e1884d0a7230045018823023e1f5c3ea8275086208ea0c7c045029616840c786ef005201846ea885514aa354c7c08a1b100e07bc2da940d18b60a9cb908f2d0cae11c44e08c6710aa295450d8b9503961834772418f80c2011401486ef0d8e052c2d08dd510aa29546a98f811436201c0f785b5281a50741539721078614f49e541418b420d0a030c045065d01562d08c0717de52740d9404580521bbc0f785b500aa01840228ad92b4a1d743cb8df91942057c322864f14aa296c5298ab317f6354c5208d2519723e04a6c844d22da186c5e440459baa21543f1815f14aa286c6a98f2b1f02063c3cb91ab25ea01142038141171d063e42a8a5d141a294c6928a5502be2ad462b844d0c8a1a2c28d931f06b2202ca644045a5ea0112030c5a12022015601488070dde07c442a8a550a8601d4030805482df130c410406180c2089c014880703e2150c0af86ef10aa29546a98f811e5601d45298cb91a4a296c5208a1b0d8e07bc2da95a50f2e01148d585fb089a25e413a881b06b233bcb7d811f02de1b4c235416f97be45b45e2411f97d245b45e740618a8600a440381f10dde07bc06980612b4a))) (q (q (ReplayFast.packedGroup 6 0x1b4c4598e13020101363b081130a0a1e5c0968e751ffe0a12014c00301aa013414480e30ec21d1c14384bb000603b406a811300ea26349118a6b130633dc53181bf02aa4d6c096802924850a1e06a81130b3a0a1c0aa42898e9a04020c6c075131a13843929242814f36d47ce925480ef01dc0c680a70da90136001801910e6000c0f780d5009a038c3b080ed02261ebc03a898d1ff21de49ad86fb025a07cc921428785fe1de415c41df8b42077a13fc5a1074d09ae2d083b4844b168411242678b422d6a04ec5a1013900562d08014808f168402341598b420562130c5a126fd09362d09604848f1684a4442198b420862094c5a10251062e2d0818a8477168454242398b42103a116c5a12c8d08462d0965c84131684ae242058b42515a101c5a119f507de2d09308833316840cc41978b42065a0ecc5a1295d06d62d0949c835b1684a0f41a38b4251720cfc5a11d5d056e2d08ac8826b16840ad41258b420492089c5a1022504362d0810c820f168420440bf8b421032026c0190ec2053c2da88730b421bc40768113029a1ebc186807507aa289453b8965165e39d4291807b0a6224ac4b9804d017e21fc0ec899d14d6299486c89b9132e466c09a9516817f0f5418687a301923cb432c8a652ad635e44cb813529fd01362d0811301da1ebc1ea814d009a032443f81d9133a29ac05f81cd1d260db2064c7a308dd01361ea830d0cb20324ab540218b4231b47828c568007000c633801f00063194b2c85a1000631b45d7885514aa01d42ef400f872a236423383990dd21b940cf8597115e13ec5ab85ce8007007c007900b0b42000c435874b0f7a003c42a8a55045a31fa001c5a1001e007c00180c124de4a0c42a8a551aa6008463b8c7300ea4bd425495108043168400f80030182003c42a8a551436344452f890314a6349452d8a2914824a0c9378afd0de2259459780212912357c286852312b6013497f8c8520aa227c0bf8107083e117c1ee81ad1fda4dfa026cd530b7e3cb449b40218b42003c0018afd003e030442a8a531a4a296c5148b2f0de225945208a55250649bc22d804d25fe3214545889f2cd21a4c28684e312ee271c01083af12720c2c6b489d90912176a010c5a1001e007c00180c110aa296c5148a531a4a2bf43788965165e49bc0f785b52506013497f8a8b0d2612cc347851b190a05fc44f93552a22089c01084290af90136a918afc8007003c00f900b0b42000c007801f0e96215452a8a1b1a2201340fb8c8c809b16843a5885514a6349452d8a2914aa354c50d86f1009a2ee45d68ba30262357c65e8560809b1684026901080b718442fc404d900e01343a5885514aa366c6a98f2d07ce2fec6ab80af03960caa026c74b10aa29546a986f1143604c45298d2514b628a46c38561009a2fec2118918809b1d2c42a8a551aa61bc450d813114a6349452d8a290ac201d46af96fa8007068c001804d00b606d2009cf290406004a0dac74b10aa06ce0d98a5482d31e8432b8e5a80b71d2c42a8a5500ea1bc450d8d530262007c6888a531a4a296c51489d71b36003c0f785b51f72259491682091e5a158423884a700b612bc20386931e4e24ac4ad89c512e62754450826102d217dc2e88211036a08c42d982051c8a129427642318b5e1914289862a836b213c45681b52a2d0846007874b10aa007c52a8a1b1a221bc46a9813100ea294c6928a5b1452082479685611e4e116c10884a92949084632282be84131d2c42a8a5500ea24fa0dac1cb036a43f491b849f0b59078e32c868b0b5e18ac36a85130c1a0e1a026c00f175a000c3a5801f10aa295450d8d111aa6068c02691030cb2179c5d0404d975a2eec3a586f110aa295450d8d530262294c6928a5b1452158473a82308007068c007801f18f201340f785b5003e003c5d88d530b7e2ae462c94f91e5a078c6cd8471000601d42548be680072074308800283c707bc00f800f176217dc62c81e3009b295402641e383c64b8455c8d531b3601d4a7c8f2d0b7e2f9c238820913b21bfc380887d22a20c9a0f1cab9100e215452a8a531aa601d4a7c8f2d0b7e2f9c2268a3303c612a2104cab9061615245e6849b072e10dc55d41e39a4a1a2c32287291069068e007826a8043168463b874b10aa29543788f9103c5003e01081ef003e003cb9e958b0e961b1c2da820910de10043a58a1b00ea34445f5874b0345008600f800f2b161d2c4358021041201c443782108467112c2cb91048423123479a40218b42003c461886b03de007cb9e958b0e961ef444c820900e2084417f80870d5621bc01085e31ba213741198a251b7236ec0f987cd08761a0c14a8ce31052165c143942526f108ce378874b1436354c6cd80752032405c4ec8d1125b64b745ed81c50b6212d470685ad0b8e101c31f83e71109084643580711186562c3a58211144a08cc35585e309ba36ec3e6843b0d060a54b8885970806030c423423390d630f443785ff16c60c341ea8a3516b9084650d80751bc221bc5c142098b423e3400741a38de2215452a8d530b7e286c3cb8df9110635ec43f9437038a05140d183c283ef2eec0d9c075215102be3a5885514a6349452d8a29165e29547dc86f11436354c0988a5f120602bc885842300be24a414440af8e961bc44b28b2f0ac201ec1f1897d2a06355a007c00f2a29) (ReplayFast.packedGroup 6 0x29dc42a810715c208d4b1c410780ea26bc3db810715722ffc5e6885b13060972083c07514aa062442a40cf81660154035965517422a6c5ec829d278a21546c38ae10f6e216a059d51500aa01ac0598ba116862ec40ce88d900522e943ab85fb10aa2ea452986ad15c232e40f686e9173e19cc1ba82ef16fd02ce02a806b005202cc0f7854300ea295442a8747010e067446c86ad0dd218fc2c481bf013502ceb129655033a23640458029053a4f1442a86ad14aa1ba46a9863f0ce64ad444080f105fa0f246e584450bd10156007806b0d8e00a402a8113029a03b43b080e30f5e0c3403a83d5135e29dc05981070292033c20c9149160239e4077880f12664d9c2309079003202f40df813b05ae251c20387a926360aa4326825b1fcd02ce0f7808700d62364014800f016600640e5c67301e24ad446c87e70a66165c36b89f904d209ec2f140b38b92171c863881709a213ec1d2828700310156007806b005208440598f9b00aa3e9205bd2b505fa19cc07883f910923d1c36b80b680ab0a4c0ca87572caa215452a8a531b36266469292bf119e072c89c805516022ada0e5c293032a1d5c42a85fb1f6629540e586070371072e46c8293032a1d5c42a8a531a4a595433992b501e2072c3bf8fa12766227c45087cd0d0a14cc2f18597088902ce05986ee852b19cc3a38ce68167084431f806b005202cc2468d570e8e0a742c481bf05290a765f3875717b502ce31f802901660f542c48d57037e1d1c14ac09b03dd06263ab81888167236431f802917ce2f6cb1287570cde19cc95a88551aae03c417e83c901661f9c12c82ef2802126424a859720ca04ca0e5c1cb0b4908461088086846b42bc8a487570ac5084600780290dfa201c11a8211152a2eec7d28bb117420a365d28ba30eae106442a8e8914aa297c02f864d1aa6240c57291f88423084463c8f9b05132fc460f80750eae1002108c235001e0a240ad8293227259540da8195061a1d5c42a8a5514a6266469282110a22233c95f91490c4a046c2748522851308d40f7848d001e01ac01485c9017a077c74f87b7064a55ac4bf8d371a4a265c6de86210c3e4fb44288be715362f641988bbc83bf171c26890c70b92085c35481df115e0e941434235801e01ac01488d9046a2e94a6d85c90b8e431c40b88af09a20e941438bb2846b5454007806b005208d40ca82890c0e4092144c8d90b92171c8638817115e13441d282870b4908d6035800f005208d4b12807514aa21543a381cb157d08d646c80290b92171c8638817017a22bc26889f9074a0bdc1438be9061a01d41ea91c914ee12843ca874710821f34169889d230a1a1411a85e8850f1ea43f3879304e2530a007c08700d6003c014877107320a1c0f78e470b0e12dc1ca8921046e052cb5e428795c2114212fc8d90efe0bfc2c681ca819f044c03a8a77135e0f54186814d0292033c47684191cf20bc42318d7d0fb60a72007c00f03dd092e1d9902482a32f645f3822f1705003e035800f02a21d842588113029203b40a683950f5e0c3420c9049101d05462548150832f1d643ab8b8682a3021c007806b072a00a42e48399017a085c74f87b704be0544143819717622dfc1678b9e832f065c2468e9f064a25fc6cd8cb914aa092c2b6861316b90a1e3bf8eaa82a303c40a8883684bf0e5486383990b92537c2f241cd829602ca007c06b001e021a0e5c7a9038d07163c78a4d20bd06e6812807517b906365d98b17123230020c4c18d178102ce2ea8a5480af230c35591050bc615c4b784029800611ec0e28807005a000c3b080ed01aa044c0a68029029206e40e540298052000c06a81cd00ae000c9ad812d031202cc07c41cd8b3a05520e2c003005a035414480e2805b000c3b0802d039a000c08980ed0292049c06a879707ca06e44ce81c5196629946928a71120629b4520861912da12ecad9841904be53320e6c003029a044c06a80ed0ec200b40a481b9100e072e0e584ba822b0a9408a41cb861a01d420c89af14ee228481b889f12660bc44a382b30396073428440578f5e015c00c41898006044c0768075131a44cc07540b38006044c0768075131a00a43bc935b025a3f3c92180df03e6179405994132676379cae9405980b210dc05384f106bd03ce89783c6805b00b404340578fc2236417f87791bda211c3148f30805b000c00c80030ec20354016819910e6049c3b080ed02261ebc0ba8f610da62994b7b812c805b00b4014800301da052c06a846d022605341ea8057133a038c0e5836b02a9015e378830d00ea0f549118a2514ee26745358a6512ca2cbc0e681c51d2626e44cb80f3286e015a016c029000603b406a8113029a1e5c093814b03120dac0aa846d039601d42c4802d12c229dc32788a1113e35f4064869b210a14c20c4c003022603540a587a10f4603b407186f1050e21cc0768113029a1ebc0c4830d0b1229ac53281c51372265c02b428781aa038c08987a10f46053432780c908da1bc403a8a2514ee259459786b922a614c2079c30d24ca20740794029800611ec0144285898e044a014c003029e00a40a4876101da12ec0898075083226bc89a80ea809b044c1ea803d2bb204b4209920080534b4401481f100060354014819901da00640a7846d0226049c3cb8f6100ea2a5c535898d147a29dc0aa8e93009a)) (q (ReplayFast.packedGroup 6 0x29046cd8188820f1d4454c8b61127207fc15d808f0dee05fa03fcd290ea21f3c5458171194a29546a98f8114a6349452d8a291482366c7a28e3f020e0c2c2178d0d0bba01fc0fe856683130c2c686807e820f2a640b78106821702f408580bd00d6000c437833f075e1bf405486c708b61d446528a551aa63e0402c81731e56057c75d8ca514a6349452d8a291ac2290452a8d9b0ea21f3c69488cf15161a6c49c81ff057605fc42686f71a1a101c4d1807d011e2d720b9c4a9017905be7c08f451c7e1132083c171134a281c2568432814f0d7c7ce80a728263bba05ec0bd01525cf45dd8bb3000e095442a8a95174220e40a540bd817a02a4b1c8ca514aa01d49e240bd815201ac05e80cf14aa296c5298d531b3601d45208d611452349465c8f810cee2f9c5c1875102de3cac0af844d020e3a7c5de8be903fa0b3c4358e5517e205b446781f90a61041e3a8815f089a2694363845b000e0cfc083807d8ea21f3c6948a8b0d3610cc03e81fb05ea137c283873282df0734067ca69194a2e4a05ec0a9044e02f4067813b1d3e116c0038751194a057c2f08a5514b6294c6a98d9b00ea29046928f810cee2ef4083807f8ea21f3c902807e819f02f405480cf02772f9c03a8a550267595c42a40cf800e1d44652815f14aa354c03a8f2b019e041e5f880f390d60ada067cca514aa366c33b8d531f0211344bc8a531a4a296c5148a4100ea1d4411380030dfa116c3e78d2904ea2a2c209882116c60d7c3e2849b03fe023a05ec061000e052c15b40b790de321a059c69f085a2282054c0071bd5023e253847112aa074491b85ba81130804780834b01ca06ea042c37d1ddd0206283882080ff1134485816e80af0a4c694917680772f94ac38be28047413c02b40078046001c01d822b02e61f8400c403b8076001c011835b26b617d202bc3f301d900ee003802306b64d6c11e4023810e001c035803b01da11fc076800706b60d8c075837f02aa008c12f80188047038c06a800701da03ac1bf815502021d340898019000e0d8c1ad805904f201d4512802b004500ee377800706c601ac11588d906b608f417f858d0076015c3bf80a905b100ee003806b0aea001c1b1835b045600ac11e805904d6289413c838316e62dc43a585f90047236417f858d0fce008c26e80811b7207cc01d824f143e023c5368ddd0f25015e1068f388053354c8818e750ac1001e014847b000d003e6a990ab001d00a6044800700fe00a402b87e90ee20a6c6d796f91b52060c6a04057800e01fc461886f0d56021402b844f03de001c35596f10bc5015e0f78057000d0216003808508f5026e4358a08810b0214044c00710d6460a042c00710d60064003886b157e01fc0148007118a1aac04285e32de21fbc40b867301e21a0a03fc9e3000d00be570802e80ab15cc5d38c2117ea2a9c5e180b706161a5406e88f7083e260c6c181af1fca4432007c1b9174d001e043802900aa003c03580b303de1dc425b8e47000e02243568ae10bca00ac0a3818302ee4a4423481c5013601fc0ee92b5263601a413f815701e5026e3b89059013620da003c7711c8e36bc3f689f92bee581c8da81c504fe02f407887b9000d02f63b882cd2bfe46d439f8ff720b2210c0f482a30dc203ca059c02900aa01ac0f7808591b21dc46d784b7010a1fb44fc84512bee1cfc17b91b51fee04cc11c408591b21dc40ce86ad0dd2179495a809b030655da02ac0550962021c059800f00d600a406786ad010a31e47cd8bbb18120f7c60f875710aa355c52a863f0c92366c6198217020d02160f78055036201ac0678ae1005202cc0428ab905262ffc9dd8bcd10b60c2c48b8d87126602f442a81bf052a1722042c06b019e2b8405980850a85033e02a80cf1d75041e2e480bd0315033e02a81b10166003c0358029019e041c55c829317fe30545c983df0ada1dbc6ab8d870c7e192442d8c2903be4eea083c0cf01660154007806b00520bac0f7819710aa29546cd8d531b0e21cc60083df1bea1fd431f885b03be2c5a067c0610166003c035854303de00a40678085add6041c3098aa31782107c1ef82c71b0e021406e88550c7e1c945a7410787be2d9c5468b610eae583c04240cf83be19bc33982ee816f2fd45538005178502ce05994150166015403580cf016e4e1a067c0b3005201ac02a8c1f2a26033c0e58c808167021c02a806b016607bc05bc6ad033a23640f686e925c65c2a059c05503de01ac46c802907de02cc0678673256a02dc07882fd0e8e21545298d25020e1b6c37194010f9a227c209849102665cbc21541078932125421b8132819f236440b90c70b9227e427d82f707e21552059c8d90efe0bfc05b8817218e17241f884fb0aa90156007806b100e01540598113029a03b43b080e30f5e0c3403a83d5131a26bc53b80cf029239e420c89330fb611848939079014203e44bb82e915c20702067c0b30f5e03b402a806b0052021c0898075131a0c340f786ad033a2364071876115c207b4374812d0ce63f6c1778154816702cc63c8f9b05122eea059c0b300aa057400780cf020e056c7d28293227206d418681950eae215452a8a531b36266480b8d251bf6063c11692bf119e069c08d8a14820f033c059800f00521bf44038107152a0a345d84107819e02cc02a800f00d600a437e807514aa) (ReplayFast.packedGroup 6 0x232401a8023000e2b0400f8d8700b359b442a4017807a003446480350046001c5ff8c03177e005c3a88b170216052a01ec007001a00f47cd8bbb18f2321c60481b325ad015eb3b8163027e113201ec03d04960034115803d067e015c003800d152a09545d88ba3176a428c5d38855009634a42108a5514b6294c6a98a41145234947a292110c01015e01e806b001a015c05e80cf14aa296c5298a5f1b0e354c5208d2512063e0402c8ab917fe30a45c9885b07be0bc47a2816f05ca1dac4728359150e208202cca551aa63e0452f890314a6349452d8a291482366c19f86c70f9e1d44694805907be37d465887f50a8201344729211150e25945118072817b015c01e8007017a2154652952b04ad02f602b803d00d654b452a8d531f02297c4818a531a4a296c5148d9b044e0cfc36387511a5201641ef8df519621fd42a0804d11ca48444b28073856a258a02cc00d274d015e01e8007052100f6003800d007a089414991771a520bac0da403d801a08ac003803d176a2ec45d9800d174634a420c8480809b0f7c17895b30f9e1d4408f804d0ca60b94111403d807a021a026c11f0ca61784426830f02fe2594594403d80d62b84006822b0006001c09a966d088e21549938a5500ce354c1a2817b268618fc3428df520fe2a2a01ac00d000e093402b4023801a001c5d893251a522ed200fc00d000e4ef442d8c02801b021c01e835b003e00341b180a6803f007c23d8189003e00f40118155001a0d6c02c800d02e207ba008c47b03310036008807300190046026803d06b6003400f814f01da1d8400880f9006a17d2008c01f009a003401e835b002217d2026c00d009a01ce01e835b003e008c9808154809b007c0898007024e03543cb803d06b60034076876100e60484011815522da01343d74073803e044c003812701aa1e5c006814f007a0d6c076810103e2163c011815522da1b4c3d788b307aa3ba2006c0bd003e038c003801f024e1d843e7814f01da044c22d80730f5e01d40068a3d14ee040444e889f0ea60a2a066c96b11e502f600f847a807b007c23d803c81671e742c592bc807b007c25880cd017a02cc003801f0ec203b408981750f5e01d453b817301f21a548ce803d0f9a5a0c0964173822601d44c68775002204b42708d3b2485033600f84aa817b001c0f8802c816701cc00f80b301de03b408987af01d6033405e8649095502ce00f817301f2006400f88730165062600f817781f204042fe80ea81671d84003812701c61f3c076811302ea1ebc113807509c204045128a770ea6139468480b31ffe1a74294417380d601cc0b8c01f000e06643b0812701c61f3c076811302ea1ebc03a84e114ee04b444e889f072e1a1420985e3157613c42678adb0b9500d6089916d2d061ebc3e68034817b0c3418240738962007e00f806b00e6001c0438081918e1aac01985e32dfa27e42c8954e803f020400f836306b602f408e401f800e020400f82eb0345007e00f80810239007e003808122ee01cc00f81950ed221545298f9b1b66106cb7b82eb2ca905b621691528103020404340fb800e45ea040c08106c60d6c05ec07300d6029e019857a81031bbc05380fb017a54549d2810b0ed20224040410b861621542f08a5514a6354c6cd8d2519723e04013810a814f01cc053806a821748146778078820f19242d188550fc6295452989e71aa6349465c8b1d02de4814677853081f702f40038bb517a2321c04496a2817b1bbc039801f0022001c1eb885514aa01d480286130101029e0f78399000e0e542af85c8811f05dc07d4089861601d4868408195d62f6a03cc7e302be27ca039c54300f201cc5d8838316e501f60a58c7080e71bbc03c8073070644ec721807906b610dc053806a80e702a403c807307061d4413583ad16f901ce039807907060e04054835b00fa09ac53b93a9067901f63e78751067e2d8c03a8a2514ee227495f88cf0d0a1a6c2f184dd00f901ce039807880fb1ccc39681af165101ce1c1807280f301e40d880bc80f301f405e807910de31e203cc17300f201f461d80a90d2a02040038ef910e602f2040d657151501f603c80bd015201ac03e8172804f0094013845d153101f622d86c700061bf41d7807d10de505203ecca514aa354c795875102be3e045298d2514b628a46b08a4113ae366c3e78d2927521f8c44e81711556113420384a708e22694298893b09b225549028a2d03fe0aec03e881d02fe074442686f706460c9c289887b1f6901e6054817300f2042c5e680bd10de31e4b2b830b10aa057c3f185e114aa294c6a98d2519723e049028cef203d01e603580bd10de05cc08585d1075e02a4363845b0ea232940af8a5514b6294c6a98a411ac228a465c8f811e5602240478b9d2d922b345eb81fd089a0c2c1a389a5138605b421a83ed00f23c3c26f873301021b32047cca514aa354c7958f8114a634946cd875102be1f3c3f1889d0d36023c18586331a1a27ca047cca514a6349452d8a291ac2290454c8b81089a269403e4089994a29546a98f2b1f02294c65c8a5b1452366c3a8815f10de000c37e8227020e2b345eb830b202e2df4185844d0ea202240474107844e329452a8d531e563e045298d2514b628a46cd875102be0ebc37e845b0f9e34a43f1889d0d36041c6528a551aa63e045298d2514b6)))) (q (q (q (ReplayFast.packedGroup 6 0x17c50d8d531a4a240c68891f908c2118c8f68541089a204c57e400d8012007c006804f004321545298d25004231bc62b972b1795008642a8a55143634445298d2515fa034462c868b01550036b39885514aa296c5298a290296286c6888e9d18ce3494006401f800a55f45f38a9b177a2fc45f18be5100e1bc43a5885502d2295452d8a5314ba361c50d8d5313ae28a46928a0d0262259479389370cb2355c153813d026e052c345800f83c62442004c00900b64002004c00925c259ac52a8a1b1a22294c6928a5b1452003ca58826314160344805400f9ae64b840074009844e59cc42a8a551aa6007c00391f9079e01c4004814a803f000cb39885514aa286c6888a531a4a296c5148d530726007c582800907920cdca5084ff004601c474e800d0041008e0018ebf0996250c8328514803f35cc007ca1b1a22052c74e8c67001b354c50d8c711902316c0988028801321546ab8a5514b6294c322864f1452349462c8ab318c602e462b4007aafa2f9c54d8bf117ca201c0574005863a000e006800301da05241bd800303a6021c0018007043a22640038003024e00340a480ed029a044c0028721001204b40de802d0616245c42d86fd130638d412e89af135a354c6928cb11bea3e04ad98d7d08621e740a189f28013000c004801f02aa003c23680070006049c006814901da044c03a9690803f0014003800d113204d4001814901da044cb41803f07fe00f4075971f08261ebc03a89af2186061c0a7400f80060062004c8990059000e37780030012007c4378f9a80070024007841b06160034115800722ee000c00281950ed2215452f890314a632e452a89991b3644e437e87212caa099c0cf83cb1b565a046fd401f800a0024007841b001a08ac0039177000606543b4885514a632e469291391132107c90e889f03e61f342d2938110e6068a007c009001a08ac001800722ee06543b4885514a6349408e8005001a001c0078f9b06ae00fc1808167021a00cc137400f85d6003489c8005000e59541028ae31cf10026039800f0012026c9654009801e01cc0048023001a08ac07d8035003e26bc53b9479083e227c4089036803f00d4007807301f60024011800d0456000c37e80050e42354c6cd8df519623e043ce8809003e192402a401f804e0f7ca3c841f05860b044da85c10ca5003e039801f009a0094039800900460f7c006822b10aa295402b800f0f79015e0038ebb00ad007e00f807380f2021a01ac073001200341158855006a29546c38d9b004e052c0c6407980f221bc03f8025001a08ac004802307be307c5eb8769061618e203fc079004a001c05b4079804a0014006822b00060024011800700ae02a403c874707ae1da423e8bc117b601d420a814700562634904932c80f3008c004800d04563a7c1ef863880af321c5668c1f17ae2fc43b481aa804b00341158003000a002401186fd0e42001c01284a900ae0f5c11380730ed22f04551830b083e037442d8933034a260c2a989ad04b901ce44c800900460f7c006822b00061bf40028721000e2b049de8bd110b60c2c48b80dd130638d4866910d2b32028c4d68103013d015e44c800900460034115800710aa00d46c38ac1277a216a012c009001a08ac02b80250ed22f040448bda804b002474f800d11321edc01183df045621542508d87004a216a02bc00717a202245f540098012021a01ed6831946378c01f4009801a08ac0018005000e0024054803d14aa21541eb8769007e0d5c60f403d80ea0c0c4378eba801300341158003000a002400380a9006a0f5c3b49683194600fc3e684131bc6227c0918bda806b008c1ef800d045621546ab8a5514a6297c3278d531b3634944818f810fea0bc4ad980788013002401e8f0a801300f4002800d0456000c003803507ae1d1cb418ca30afe50ecae4800925a101363b48891181500f63de800d0456000c0028007006a0f5c0a583fe806b003411584a90f7a008c1ef885514aa361c6cd80750fea2fc442d814b2935008e00680071806008c3b48bf280470034115885514aa01d45ec8873001a300200bc64d0c9e101c45180cc800b005c23d8004801f21bc007401f800e549200bc0051f1e0014006973d045621bc00b813b000a5cf4006822b10de001c0794017800a0034b9e822b10de001c5f5807514aa0162002c0050ec2001c09380e30f9e00340a4801714ee39e425d4017850a03b2002c007001a00f446480030dfa00147cd8bbb18f2321c5668c0917ae1d4496b83df0616295452d8a5314be05846ab8ec30bc2354c5208a291972240c7c08cb1065a1e7402b8471089a3c044a9853103a207f49ca8a22800b003401e88c900d61b1c0118035002e007c0028bf50be201ca002c01f002e00f400688c9006a008c00186fd00d61b1c0268ab918522f349dd830b000a245c30589831c6a031c12e9599013e26b2026c3df001a23243e7875125ae012c694804d1516355c52a8a5b083e108432d865d1aa6366c5208a29153211c422687411962254c3e2872d144606a44b14073801a23240038bff177e41fc5fa875109c2041c03f4017803e16d401e800d119200d4011806b0d8e005c0268ab9179a00146c38132809b0f7c00688c90ea24b5c0258d291aae295452d8a5314be107c6a98a291a4a240c54c804d0f3a32c200fc03d001a) (ReplayFast.packedGroup 6 0x35c42a8a5514a6354c69288cf00fa2c04ad884e31462066c03791f900a2014c3d2407d80125baa032c06519e501e65eb87b706260b3c5ce8a89190101d620b91ea80e7349465c96dd18021c945f48371179d019603e814b00ca1d5c60b40658012001c37e949b00c901be20c802680cb2fa455e80271801018e5f38bff04ee1b3c62c40098012150a02fc0032e3603a4a1c4009aa2a0024043405b80065cc438e81e501d10026004966d00060024003809100af065c60a876f1725015654c883917a1002600481ee805b0e8411b401380060e4403183fd2a3e382cb08400b94a632e46928a550852002c65a4009800621540cd8007001201acb8d932700ce2984026801318e62ae441c401390aa294c6928cb914aa174400980550c2600b202ac0352dee2f3a026c0032e364c9c0338a6107f6079c46c80f105fa1f2c154953528c2099451d941319ce171440b924925d500fe001809107223dbc53080f100ce134490a8b0307f209fc28e89430e6e4194a604009800e01ac1cc8009072a431c2e485e30a1e13ea01acb21000500b65c38375178100a618d85ac804f34a442a8e8914aa297c0078d53120647e4012d1ed003f150448f400f8832017a003c007023a001c4f680072c72001ca0a801f0e96215452a8a1b1a2203447dc8a531a4a1bc46a9813114b628a4014800e803f4f14003c00703dd004e5b0806f0402490a007c55d0e96215452a8a1b0de2354c0988a531cb621fc96d83d9078612f420385b908a5001e0038542801b2364001971b15c20034832843d0d52205ca2784650cde076c9f1400d8006081c1c8971b2982124c033971108ca0b44a094007801e4b8442a8a5514b6294c50d8d61145232e46888025000e31e47af8bd717e231bc5ce82f3007a116c18986f103fa290c6678013069638ec4ec84270ad2129405686c30a46164c2dd4007804a003c970885514aa286c6888a53197234944cc8d53000e17440138dbd001a00fc01a801f179a535c1e786211dbd009e012800f25c2215452a8a1b1a22294c65c8d25000e1744013802d107205b401a8bcd01560c4c65a86991c5a17b2016c02708b6294c6928a5b1452358452a8a1b25c255f45f38b8317ca00b45de8807245a233c0fe8a4302ba2d8c361823f17b5009e52a8a1b001b4b840064025aa2a001c004800f25c2215452a8a1b1a22297c4818a531a4a354c013803f003e0f3c0128e88807f4b8452a8a1b1a22294c6928a5b14522f9c5c18be517b23ee49168a43023d009e001800700122b8400792e110aa295450d8d112e3600b441c803f18e6009c638403f80064b8442a8a531a4a05b452a8a1b1a2220e452d8d6101a24afc4678b9118d22dc428688d9040e25dc01f841320ca227c35487cd18ce11e4376403f8006116ca6081f321ca010c609402d80065c6cabe8be9004f3cc406181c680130e542e480090b8d003e003800f05263e6c7dd86f10e9659540ad86c70ba2215452a8a5b14a628a46928cb9257e2594013841b06262c24921843113b208042bc402780063eec3a5885514b628a43788a531a4a2594b2a92bf14be240cb8d8023044e53dc1e48027227206d405f82f11a52118413e8ade804f009c1974023800607840eb92b5025d008600182ff073a53ec2bb8a830b3219bcb888585033a205ca00924b26f1003eb39800e803f2a7c5ff80d117f9003e01180070042003c42a8a5514a6286c6a98999197234440168c7917ae31bc18986f1202e04c401e8c87003e03fc6048201079e005c6b1403d9bf21e5c31f8c30803f000c42a8a551aa60bfc00f402d90aa295450d8d1114a632e46928023000e008400785d1005a00d60b680d1119e2f2c50883130852490c00590170bb100b6b7b8bcc8047001c010800f004e59cc002822710aa29545298a1b1aa62664688802318f231bc378813118120f3c6b1863f0c9e19342e384b50e120b6c18c8cc9034e188c1df402780060e4c5708f9d1d7e504c4fc866f00ca178c2ca84f1090e13fa011ca5f1206294c6928a551aa620e401183cf1ac600968fc841908c2118c327864d23da113440940238006008c0688bfd06a231a2011c00317fe0d4463940218006089cabe8be715362fc45f28807015e1d2c5ec885505fe0d4452a8d53003f007c2e3863f256a396c15383fb0f2a0964a70401f80061d2c42a8a5514360bfc1ce86f1096a4b6c384879500e206fc9bc908303e654d448a8d22801f001cb39885514aa286c006c3950b8e12d40a580711d3a4e8a004c39915c2119c9d7823702963a641b78404800f00142e88009001a001cb3592e114aa296c5298a5d1b0e286c6a989d7145234945068d11003e0084abe8be7177a2fc45c18be317ca201c4678fb914863c9c68f80990c8a1a2c49b813d026e003a00fd2e12cd6295450d8d1114a632e452d8a291aa652c400f8c7917ae318c26d8b9d05e61bc418981692206290c71d8ccf089a15a4212401fa5c259ac52a8a1b1a22294c65c8d2514b628a400f8c6517220dd45e5401f9aa6439c00f8c59179a02ac0b491031cea0c4c716869113e5007e6a990e700522e3c1ba8bc8801b0a4cb2a8f9b1f76400420d81d90e96215452a8a531a4a32e444f8e750c22002a003c227001a001c00f8ad90e9631e41e78c5916e60abc891401f879e002422d87b710aa3a2452a8a5314be)) (q (ReplayFast.packedGroup 6 0xccb8d8ae11e62115c27a80b104e209ec02440018002021a004c0032e265c547ce8ebf0fe6019c28c879300a209ca000c86b000e015c00080d3001607c442a8a551aa6052c0048039009d002e0018391075220546a1826f008e03da004c0070002015c06981f110aa294c65c8d25029616d402a800b2a2a00140f8885500122a6c5f282e117050156001839107522054a2c826f0106011e3f997588003001c02b81f110aa29546a98a1b044e1b4c000805d10d600e60f8885514a632e4692814b0016002401c8c6e8013294c65c8046800321ac02b81f110aa294c65c8d25000e1b4c2e8814b0002002c01d863f1bf2396c55a80088077000cb8d802300660e742e3802b0a4a42444fc821326d9002e0038721190e01645f5400183e221545298cb91a4a29546a9814b000e1c8457e803b00aa05b402c8fcf0016000441c405780ae021a031c00307223dbc3f088d9040e086c578853328b209cc03480830a3a1e4a02fc0030ef2068202bc1ef0006015c79887ad01b24c6c0354057800e017c141898f00ad0186001806300ca19bc9874057800e018402b8881079201ac032c0030fc2236403192b505fa14cc9fe86d71cfe02c202bc00700be0a0c4358807029618fc322806318c621545298d251972015a031c00300be1f8401985c90b8e420c3c98b310e8a4d848c880830a9a42441384057800e1c845e4805717c50186006806a80bf1de417f836b1b5e1074b84859a80bb4984002887d10fe05140f88beb17b62f745f28f4509820da202ccbd100af0c4c285405380ce3afa01ecc33007a2f7201cc0391865013e5ee926123cd011e02a88391a7a3f3a01ec839185900269308797107231ba003c0091f1e001a009c1170c960f34065400983de01ac0048007002600f4b36885514aa354c04380031a825c6c9938067068a21ac4fd863f0612011a01ec0070012004c060885514aa354c027819b00a629546a98a1b078a00f4b24404f8012030442a8a551aa6013c003405398ca102c5ff405180060e4c07e404f97d6300c1e291f88027013c0358009000e004c0438003118e1aac6a084472dfa119495c81e707f60cea009c003118e0e44220801310d602d4530849109a20f24b36805d14d621fc3ca805a809f0184003806b0012013c02980c100a22152029c003118e30642fd8c3f1a820444b7e808f2af202c2028ca55143621ac01e8c66809f000c06088c70722110443580b509220f2442a8d55283900beaac803b0c8a31745fd840b18ad0026003886b00121692012c3131eee0d2407283e08013021c003800900d600bc02b805111861d1c01286ab089e013a017c02f010d01463bf807c805f000c0128009000e01ac46186ab00a2178c017971b089e03c4222932680a3001c012886b0f7a2fa460083f51d1100be4618233005d013e00181ef0bc65c6c078966480974e240014025800e21ac8c1806b001201340f74009ace60024003886b00e200945f38bff26de2152021ce5b23f204a2012c855000e21ac0388e9d0012010c52a8a5b1aa628a401293c523f242ba012c8c30d5635042f180251f92060c2789579036e0452021c0070f7a013c03888551cb629543228d5317f617cc5f1400983de001c435800918e1009635596f91c46178a007c003073a2314035971b010e00ac01180210d560be4a1983348013116c003886b1d3a01c43de8009004a4b84b3582cb14aa294c31f864d0c9e286c6a98cb91a2221fc0078043186201b2021ca1b0762276480b85b118ce2e543ff8cf0804b59cc00182ff073a001c462886b00e21ef442a8e5b14aa18fc3228d5310fe0f24b5d849102f2110c62d85a70d5e1b92007c00517ca04c41f44009800621ac03887bd0442002416a82ca80130b7400140078a8600240038065001e009463c8acd17e2302457e8c8719021d4465281ab1d1229545eb863f0c92354c61991f90f2a017c013c00303ca559400a871c804b003c032802515722f9c639883900b1009600780650012001c37e8025004e10646948ac11d8a01ba013ca9b17d61d44694815f0096108408f402597b22a7c60188391949003e00180650012001c0078c7917e201e46048003159a201c37e8a8f173a1d641178e8914aa296c326864f1aa635848fc8b7d183e010c48f82df051e0902007c0650012001c02887b7001e2f9c5ff8bcd062630546388003100e2a242ab8b9314a615b2007c00900a21edc0328007004e014c03f83cf004a003c42a807314ca53ca012c00300a60f3c40386fd151200941178b8117120c4c855836714c9014e0318002804f000c00480510f6e0194003805300fe009c00788550e8e01cc53291f91ac61e5431f83f92d260a02013c0030dfa2a2402b8855004e296c54c8aa3152235846c0407f97d2000c0288bbd1536014c00487b700ca001c54481511706015c5ed8a53059e0b8c4848d25109a213c18a831706821f6c580892280c72f645df8313059e2e145448c0080a30194004800700a22f9c031952d00062ffc5478b9300ae458c7448c3b0c7e2b840ef407d9502000a028c00300a201940038a8f00a62fa4007819710a9003e20c8a5514a6297c0078d531a4a240c8fc8d63119e05b495f91ed0a8256fa029c05100123002012c419079e295452f800f1aa6240c85591f91ac62a9c01240518006001c40380650dfa) (ReplayFast.packedGroup 6 0xf647498e3113ae023c23891cf21661cb40df881d0a7643f42808044809f00040a087af0d1619143ec87db009e183c022404f8002050405687db0fb203543a7868b0c8a1bc4782931f14d6299453b8e93136e39d44508cf1076e02a429140458002050405680d50f461e840228a7714fa354c506910300ee029a022c141015a1e843d18e751142123c1b286b914de064c6df4005828202b400087af01aa02bc0a787610d16147c22d80e3044e0114096812b012610a458485b10b5e29e453b8e351aa64c7ca7c910321ce032420389950b5a08047bb834f02120012022d2d100f21eac033802905fe3e7402287e50a321e4c8cb804e816b21cc28f40b18002050405680d50e9e13f40fe842906e62c7c71c898d1c6a1f6450d8d5314f2290ca7c91031cea27ca057c001095502b6000814c8157020499340a9838620744ba40238ef2391c04080a30046083c7458de703aa094ca0992b5105e20c4372400180024602053c0c90a6100064398000800705ac00140a38162000a04fca890005026e10380028133599c00140918122000a04acd2b0005023e9f0800281170a5c00140898926000a041c08300050206b8d800280ff5c4c001407d998a000a039d3b5000501c6a2c800280df239c001406982fa000a02fd3e3000501766e3800280b74cf400140598cfa000a02acf6f0005014e6a1800280a30e440014005800a0e3a025c005039d011e19d80028083079c001403d83ca000a014c39d0005003e1c98002800300f4435800104da000c01e800f00023db4220836300d6231c11080b5092e12440a983fb03de012c043400f83de01040078035000200a45e7400f800600f40008363001e17dc4638ebf00ce00ac02c402986ee2dd2007c03d001e00a4040806a801f0104000800f01820174b8b8473008e015464c4047800600f402388c70d565c6c0298464808f000c000804100de1e5c37880510b6a00f43de80470c8a4bd43068ca914d629b453286111c6249445208b1b136e2d843e88159062614b44ba85af098a26f44df84d90a1a145c08c8230801f003c01e405980064ad47b78ebf004611942cf820b0d5d0156833800080971aac2324041810e000c01e800106c611048e28b3f012a370201ec00100960de4001804b00020d8c04b8041007a559470581ad02ae445426993b504d9010600180010096025c1b1803d03ca559470581f70f9603640158083149202fa01ec0030002012c04b803d00824cf46e393e511b6010c04340418082091c1c48260809707bc001804b00020d8c7b68f6f00aa2984033932700d5015602580011eda016401e836300aa01ac053861480ab01a4ae6838b06a5012e0f7804b00d600f400083630c2a00ee001803b256a0feca6a404b809607ba028c0510001012e025806b007a00041b180550006079419c80d900a64c9a025c05b00963c2a02dc0030096016c0f2806b00020d8c7ce91ef0b79012e001805b1c164c3c1fe803d0095016e01e826100b6182c101405b800600f40358ebf0cde036c015829f0b3d0156104837704c1012e268971100b500f600080550096025a003c003007a017c058807100e61f34994800700f33afc001407380065c4c2668ebe80df106c1bb85f880db000c1078250809700040368363009640ec1bc406d809600041b1806b0036021a031cf3100c5006e001800d26b615ec04587eb09ee1aa42288e1d003501a67d0838b0bf1012e0008055012e0154000837900aa0004037806d1e1600041b1804b00020154039807900020154039806d00d200040208227067e4e9c1c48b6316e22da420c83cf0de219245a788810756497c3ec8a6b06321a1434d8e31166e059203cc74b16e20e245fe406d80aa01b400083630062021a020c041181101ce5b9838917fd00c60018ae12e36008c19a80bf05f64de4106803080db0154000806d00df44e41c485f880db01b402a800129420e245be8b6306c22dba036c05500d300040a5826c80cb0e6c1cf405d96e60ddc5e6405780064c3ca7d94e108b20b4c92440558c2a000402b80551ed901665ce838b16f9015e035800106c60154010889117860ddc5b4402180060bfc46c971b004600849bc84591b5206740f68ebe80ab01ac00681ee80a32d8c1bb8bbc809f42549bc404797920ddc5b7404580064954150400180020502005c00b0da6034a021c003072608546e39361005602ec07b40078746167a000c007005e000201ec0030ee211d2017c1eb000500a600197130089006e35b800307220d746a185eb087e4222000d18110d6006c0f8885514aa354c0a58001005e556431f8649002a2a9c01e40158b9200542e340178c9e19342038029002d006e043800110d6052c00d8047050658940218c0907b630ca021c14b0002011c141885514aa354c00d96250086297c4818a531a4a201c0038721009e358c9d3404f82da1924094887b27e610648a484610ad60acc2f640478036001c1b586028037001c000886b100e052c39080470f6e013c141885514aa294c52f8d531332349465c8903048a01445668bf118de2e745eb91f9079e1e8c00d83131eee25cc1dc90c91e6d0146b6e8dbd1afa2c0434285ed0bca0af415980df069a08ec230404f800621ac3f0877906d636bc37d8e8b2eb204942a880830492090c19c4047800e01ac01cc0030fc2))) (q (q (ReplayFast.packedGroup 6 0xc017887303de000c00280010f5e052c06a8761001a0024096812b001e05240148011029e00ec0434011800e05049ec92f4801f050400380ad24fa4df493881190236152c55740098006017402d8215001e060c1c6971f0012115402192a08013000c002800b001100360038141000600043ca879700fa0352001c1ef0002006400281410002006c009801f10d6001c00281410002000c00880eb001a00f400d80130292038c3b08135037a1f3c44f8a771aa60054055863f0cde0264183928f00de1eba006c1410002040400d812d002605240a780210f7a191400683f68043000400380e30ea6006c0098761037a1f3c54e889e800700040a080050036004c001801f90e60602001c795002200f438e806b10d605040028001015a001c00884d102021e743cf801b025a004c0718761037a1f3c44f8a7914ee38c44cc8015072a1714001806f07921ebc26b8ede8037000400c886b000e00043b080e30026007c07787cf0035007e00084bb0282001c00080e30ec21f3c008801302920f3c20c8e790a3e29fc481806b01d600840aa800f00b2007a010c001000e40c40a4401f800a003c013809500e5006e0a080010032052c43986490431005e0008141000e035407781c91059004600280010021004e000801910d6000400c800500020664080801301d2022c0f7800101560b12009c001006a10440774007800a0004093400583de000400c80050592000423d8001096200040a080ad0ec203ac06a85b50f5e001c363801302aa005c0a483cf08320e1400d812d0256007c07c8e09131a38d46a9899914f247e4a288d631dbe449c3d081390ca5007e0008141025a052420c83cf000a424c6a9899923f217cc6b183b90f2a1f8431f825b0091006e0438001000a001c01c8018802f021c00b800711b2006c13f8081000a3cc4030401b87320e542c385c92bae1ba200bc013000e0014028801b00aa086c0388083002e018c13f4017813600141ca8017087a419403287eb09e603d42c14017800a014400d80530112458494f81850059004e0008141000e1ebc3b080eb002e05240098419025a007c07c8e09131a38d46a98a7908ee17ca00fc0050056008a00bc0050ef20bfc9ad807f11b24a54424859900ad001e00081410f5e1d84075814f000e055400b814908320e14960809d0ab9005e000800702aa053c3d7876101d6035400b812d025602bc0a080ad06e610a43458b0914f229dc71a8d53068e385ca7c90e7220607d4070840708e2207441e8f88802f001c968800500a201542bd87eb09ee38740388083010a09fc79889430a42132c3c991f100bd001e0a08001029e1ebc07580070292004c09683550955004e002800f2075001e0008141000a053c3b0802900da001a002c00108f60012006c14120fa4a3a002c001003221cc000800501de04040008410800b00043d780050ec2038c00f800d0292106473c8a7914ee38d47188d531332147c00980f90002052405780050ec2027c0aa81c1002e008457087e6803f021c0008761003200340a48005013e05543d487cd0f5e02bc00b80ab00ce01043e5802100d20a643c991cb003d008600287a9015601043e5905d00ce02bc57081df0b8a011c14c827b0f26007e1de85e2802f0504000814f0d16505c075400d800205dc00087af015e001401f804d025a04ac0a7800d01d5004e0008141015a0f3c37e8807013e05540808329109a358c8fc9119077604e400f400d80020014048815506e6038c0fe845b0ec2201c2148f771c72264471a87d90fb6358453c8e7500f604044be875b0119001605a8001028202b4002814901c6035437887610f5e106400681550e9e52f44e980eb002603e40578695224e49c492f8a7914fe1e843278e3101ce11342758530802700040a080ad01d603543b080e3000a05240068155297a1d3c3d7851f08320f3c378801301de14dc05786492156086492f8a710fb21a6c4818912802700040a080ad029203ac1c280d50ec2274c3a787af08320f3c378814b0026086492f8d6323ca1f64342869b14d629c40c885e30a623a4c718890301921374230870704521cc2009c0ad02820e144e994bd08320f3c378863f0c9e19342e3840708e212d40508a7914ee29f453f8e931332240c87e80750386244c40e84e7002d003600080e301aa0014113800d01d602bc0a080ad000203bc3b081490f5e10641e786f1075619242d190ab06360c6410c925f14d629c43ec87db0d3627a448180130a4614c410f8953019212f42f785c30096043c83c400d810e00040568141015e00140a487af001a03ac3b08419079e038c06a86f1004204b4095809702021d3427e8025155e1a6c34c85310192193c0c891e4804b000405680e301aa1d34096876102921ebc20c86f11b7a024c47e8a790b6216bc71a80248043003c018400d800a147c00081410f5e05243b0814f06c2052a002c001096207bc0438001000a03ac3d788d901c603543788761001a04b40958081085200840aa874f03fa2c7c4c88d61145238ec00c87cd1e620404061823f05ae2102010c00d00520082002c51f10e62b4c00087af0ec202bc0a780e3100e00140aa8045025a04ac05880ea808b00040aa8761029e038c0758001028202b406a874f0f5e1a2c32286f1009e4ca444e8e570f461e8453c8a770792) (ReplayFast.packedGroup 2 0x87c05280c5080e25cc05990d911360f02005c141000e00043d7876101aa00240aa800b029210641e785ab070a03aa005c087000e00040a080050006052c00480d30f5e1d8406a87971b9e0554005801d025a0044075814f06e600ccb7b80a31432299443e863f0b8e12d4292870d212206fc082400990d6)) (q (ReplayFast.packedGroup 1 0x3543cb80091b9e05543d7800b01de04040e4814b0b4619248f3801714d6299442686f30dea00dc3588e9313d2265c34c869b0f3642042e1850d00f6) (ReplayFast.packedGroup 0 0x28f8003005e21ac4398005000202b40a080070ec2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471401 : (runProg 6 (evenMask 217) (s2471401,get4 s2471401 0) p2471401).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1030 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1470 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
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
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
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
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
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
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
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
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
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
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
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
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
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
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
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
  intro h44 h53 h58 h59 h64 h76 h100 h122 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2856,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z913,Z3742,Z913,Z913⟩,⟨Z1522,(R Z4097 u53 53),Z1522,Z1522⟩,(R u44 Z2234 44)⟩,⟨⟨(R u71 Z303 71),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1063 6),Z3895,(R u6 Z1063 6),(R u6 Z1063 6)⟩,⟨Z1626,(R Z4161 u53 53),Z1626,Z1626⟩,Z2380⟩,⟨⟨Z528,Z3337,Z528,Z528⟩,⟨Z1210,Z3968,Z1210,Z1210⟩,(R u44 Z1801 44),Z2545⟩,⟨⟨(R u71 Z727 71),Z3564,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1390,Z4033,Z1390,Z1390⟩,(R u71 Z2004 71),Z2688⟩⟩,⟨⟨⟨Z35,(R Z2884 u64 64),Z35,Z35⟩,⟨Z947,Z3783,Z947,Z947⟩,⟨Z1543,Z4113,Z1543,Z1543⟩,Z2280⟩,⟨⟨Z368,(R (R (R Z3234 u59 59) u61 61) u64 64),Z368,Z368⟩,⟨(R u70 Z1099 70),Z3914,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u1 Z1650 1),Z2404⟩,⟨⟨Z607,Z3390,Z607,Z607⟩,⟨Z1280,Z3985,Z1280,Z1280⟩,Z1890,Z2594⟩,⟨⟨(R Z786 u76 76),Z3603,(R Z786 u76 76),(R Z786 u76 76)⟩,⟨Z1416,Z4049,Z1416,Z1416⟩,(R u57 Z2067 57),Z2770⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2907,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z977,Z3829,Z977,Z977⟩,⟨Z1567,Z4129,Z1567,Z1567⟩,Z2330⟩,⟨⟨Z425,Z3297,Z425,Z425⟩,⟨(R u71 Z1139 71),Z3931,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1707,Z2432⟩,⟨⟨(R u6 Z650 6),Z3446,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1336,Z4001,Z1336,Z1336⟩,(R u6 Z1925 6),(R Z2643 u113 113)⟩,⟨⟨Z847,Z3635,Z847,Z847⟩,⟨(R Z1454 u61 61),(R Z4065 u100 100),(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R u44 Z2130 44),Z2797⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R Z3104 u108 108) u122 122),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R (R Z1028 u5 5) u53 53),Z3866,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,⟨(R Z1609 u64 64),Z4145,(R Z1609 u64 64),(R Z1609 u64 64)⟩,Z2356⟩,⟨⟨Z477,Z3314,Z477,Z477⟩,⟨Z1176,Z3948,Z1176,Z1176⟩,Z1749,Z2475⟩,⟨⟨(R u7 Z691 7),Z3509,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R (R Z1374 u89 89) u123 123),(R Z4017 u76 76),(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u7 Z1968 7),Z2660⟩,⟨⟨Z882,Z3690,Z882,Z882⟩,⟨Z1496,Z4081,Z1496,Z1496⟩,Z2214,Z2833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z2860,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z924,Z3756,Z924,Z924⟩,⟨Z1529,Z4101,Z1529,Z1529⟩,(R u44 Z2238 44)⟩,⟨⟨(R u71 Z311 71),(R u125 Z3186 125),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1071 6),Z3900,(R u6 Z1071 6),(R u6 Z1071 6)⟩,⟨Z1630,Z4165,Z1630,Z1630⟩,Z2384⟩,⟨⟨(R u44 Z537 44),Z3353,(R u44 Z537 44),(R u44 Z537 44)⟩,⟨Z1215,Z3972,Z1215,Z1215⟩,(R u44 Z1810 44),(R Z2565 u58 58)⟩,⟨⟨Z739,Z3570,Z739,Z739⟩,⟨Z1394,Z4037,Z1394,Z1394⟩,Z2019,(R Z2697 u100 100)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2888,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z952,Z3789,Z952,Z952⟩,⟨Z1547,Z4117,Z1547,Z1547⟩,(R Z2299 u61 61)⟩,⟨⟨(R u1 Z377 1),(R u125 Z3240 125),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1105,Z3918,Z1105,Z1105⟩,(R u1 Z1659 1),Z2413⟩,⟨⟨Z619,Z3413,Z619,Z619⟩,⟨(R Z1294 u58 58),Z3989,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R Z1902 u69 69),Z2610⟩,⟨⟨(R u1 Z802 1),Z3611,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨(R Z1425 u76 76),Z4053,(R Z1425 u76 76),(R Z1425 u76 76)⟩,(R u57 Z2076 57),Z2780⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2911,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z982,Z3835,Z982,Z982⟩,⟨Z1572,Z4133,Z1572,Z1572⟩,Z2335⟩,⟨⟨Z433,Z3301,Z433,Z433⟩,⟨(R u71 Z1148 71),Z3935,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1718,(R u44 Z2436 44)⟩,⟨⟨(R u70 Z661 70),Z3470,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1345 u59 59),(R Z4005 u53 53),(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u70 Z1940 70),Z2648⟩,⟨⟨Z858,Z3652,Z858,Z858⟩,⟨Z1481,Z4069,Z1481,Z1481⟩,(R (R (R Z2166 u105 105) u108 108) u122 122),Z2804⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u125 (R u121 Z3138 121) 125),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1034,Z3875,Z1034,Z1034⟩,⟨(R Z1613 u64 64),Z4149,(R Z1613 u64 64),(R Z1613 u64 64)⟩,Z2360⟩,⟨⟨Z484,Z3319,Z484,Z484⟩,⟨Z1186,Z3953,Z1186,Z1186⟩,Z1760,(R Z2484 u108 108)⟩,⟨⟨(R u7 Z700 7),Z3515,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1378,(R Z4021 u76 76),Z1378,Z1378⟩,(R u7 Z1977 7),Z2664⟩,⟨⟨Z892,Z3710,Z892,Z892⟩,⟨Z1502,(R Z4085 u53 53),Z1502,Z1502⟩,(R (R Z2221 u108 108) u123 123),Z2837⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2866,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z929,Z3765,Z929,Z929⟩,⟨Z1533,(R Z4105 u100 100),Z1533,Z1533⟩,(R u44 Z2242 44)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u125 Z3194 125),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1077 6),Z3905,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1635,Z2390⟩,⟨⟨Z548,Z3376,Z548,Z548⟩,⟨(R u57 Z1226 57),Z3977,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1863,Z2580⟩,⟨⟨Z751,Z3577,Z751,Z751⟩,⟨Z1402,Z4041,Z1402,Z1402⟩,Z2033,(R u125 Z2735 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2895,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z963,Z3817,Z963,Z963⟩,⟨Z1553,Z4121,Z1553,Z1553⟩,(R u125 Z2305 125)⟩,⟨⟨(R u1 Z386 1),(R u125 Z3251 125),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u7 Z1118 7),Z3922,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u65 Z1679 65),Z2418⟩,⟨⟨Z633,Z3422,Z633,Z633⟩,⟨Z1309,Z3993,Z1309,Z1309⟩,(R u6 Z1912 6),(R Z2618 u59 59)⟩,⟨⟨(R u1 Z809 1),Z3616,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨Z1429,Z4057,Z1429,Z1429⟩,(R u57 Z2083 57),Z2785⟩⟩,⟨⟨⟨(R u6 Z259 6),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z999,Z3854,Z999,Z999⟩,⟨Z1582,Z4137,Z1582,Z1582⟩,Z2340⟩,⟨⟨Z443,Z3306,Z443,Z443⟩,⟨(R u71 Z1155 71),Z3939,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1736,(R u44 Z2446 44)⟩,⟨⟨(R u70 Z670 70),Z3489,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1353,Z4009,Z1353,Z1353⟩,(R u70 Z1947 70),Z2652⟩,⟨⟨Z868,Z3661,Z868,Z868⟩,⟨Z1486,Z4073,Z1486,Z1486⟩,Z2170,Z2812⟩⟩,⟨⟨⟨(R u7 Z292 7),(R u125 (R u121 Z3148 121) 125),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1043,Z3879,Z1043,Z1043⟩,⟨Z1617,(R Z4153 u53 53),Z1617,Z1617⟩,Z2367⟩,⟨⟨Z500,Z3323,Z500,Z500⟩,⟨Z1193,Z3958,Z1193,Z1193⟩,Z1783,(R u57 Z2490 57)⟩,⟨⟨(R u7 Z706 7),Z3522,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1382,(R Z4025 u76 76),Z1382,Z1382⟩,(R u71 Z1991 71),Z2674⟩,⟨⟨Z897,Z3721,Z897,Z897⟩,⟨Z1510,Z4089,Z1510,Z1510⟩,(R u44 Z2226 44),Z2841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z2880 u64 64),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z937,Z3775,Z937,Z937⟩,⟨Z1538,(R Z4109 u100 100),Z1538,Z1538⟩,(R u44 Z2248 44)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3211,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1091 70),Z3909,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1639,Z2396⟩,⟨⟨Z596,Z3384,Z596,Z596⟩,⟨(R u57 Z1234 57),Z3981,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1881,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z760,Z3591,Z760,Z760⟩,⟨Z1408,Z4045,Z1408,Z1408⟩,Z2051,Z2765⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2901,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z973,Z3825,Z973,Z973⟩,⟨Z1562,Z4125,Z1562,Z1562⟩,(R u125 Z2318 125)⟩,⟨⟨(R u65 Z405 65),Z3291,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1126 7),Z3927,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1696,Z2425⟩,⟨⟨(R u6 Z642 6),Z3437,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R (R Z1319 u89 89) u122 122),Z3997,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u6 Z1920 6),Z2630⟩,⟨⟨(R u65 Z824 65),Z3625,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨(R Z1450 u61 61),Z4061,(R Z1450 u61 61),(R Z1450 u61 61)⟩,Z2122,Z2792⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R (R Z3099 u108 108) u122 122) u123 123),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1003,Z3861,Z1003,Z1003⟩,⟨Z1586,Z4141,Z1586,Z1586⟩,Z2345⟩,⟨⟨Z466,Z3310,Z466,Z466⟩,⟨Z1168,(R Z3944 u76 76),Z1168,Z1168⟩,Z1744,Z2464⟩,⟨⟨(R u70 Z677 70),Z3500,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R (R Z1370 u89 89) u123 123),Z4013,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,Z1958,Z2656⟩,⟨⟨Z875,Z3677,Z875,Z875⟩,⟨Z1491,Z4077,Z1491,Z1491⟩,(R u44 Z2179 44),Z2823⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3158,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1055 u69 69),Z3883,(R Z1055 u69 69),(R Z1055 u69 69)⟩,⟨Z1621,Z4157,Z1621,Z1621⟩,Z2372⟩,⟨⟨Z519,Z3328,Z519,Z519⟩,⟨Z1200,Z3963,Z1200,Z1200⟩,(R Z1794 u100 100),(R u57 Z2503 57)⟩,⟨⟨(R u71 Z720 71),Z3546,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1386,(R Z4029 u76 76),Z1386,Z1386⟩,(R u71 Z1999 71),Z2680⟩,⟨⟨Z903,Z3730,Z903,Z903⟩,⟨Z1517,Z4093,Z1517,Z1517⟩,(R u44 Z2230 44),Z2850⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2857,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z916,Z3746,Z916,Z916⟩,⟨Z1523,Z4098,Z1523,Z1523⟩,(R u44 Z2235 44)⟩,⟨⟨(R u71 Z308 71),(R (R Z3182 u61 61) u64 64),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1065 6),Z3896,(R u6 Z1065 6),(R u6 Z1065 6)⟩,⟨Z1627,Z4162,Z1627,Z1627⟩,Z2381⟩,⟨⟨(R u44 Z531 44),Z3339,(R u44 Z531 44),(R u44 Z531 44)⟩,⟨Z1212,(R Z3969 u53 53),Z1212,Z1212⟩,Z1803,Z2548⟩,⟨⟨(R u71 Z729 71),Z3566,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1391,Z4034,Z1391,Z1391⟩,Z2005,Z2691⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z2885 u64 64),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z949,Z3784,Z949,Z949⟩,⟨Z1544,Z4114,Z1544,Z1544⟩,Z2283⟩,⟨⟨(R u1 Z370 1),(R (R Z3235 u61 61) u64 64),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1100 70),(R Z3915 u100 100),(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u1 Z1653 1),Z2409⟩,⟨⟨Z610,Z3403,Z610,Z610⟩,⟨(R Z1291 u58 58),Z3986,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1895,Z2595⟩,⟨⟨(R Z787 u76 76),Z3606,(R Z787 u76 76),(R Z787 u76 76)⟩,⟨Z1419,Z4050,Z1419,Z1419⟩,(R u57 Z2070 57),Z2771⟩⟩,⟨⟨⟨Z161,Z2908,Z161,Z161⟩,⟨Z978,Z3830,Z978,Z978⟩,⟨Z1569,Z4130,Z1569,Z1569⟩,Z2331⟩,⟨⟨Z427,Z3298,Z427,Z427⟩,⟨(R u71 Z1142 71),Z3932,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1710,Z2433⟩,⟨⟨(R u6 Z651 6),Z3458,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1339,Z4002,Z1339,Z1339⟩,Z1926,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z849,Z3644,Z849,Z849⟩,⟨(R u125 Z1470 125),Z4066,(R u125 Z1470 125),(R u125 Z1470 125)⟩,(R Z2142 u58 58),Z2800⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u125 (R u121 Z3132 121) 125),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R (R Z1030 u5 5) u53 53),Z3868,(R (R Z1030 u5 5) u53 53),(R (R Z1030 u5 5) u53 53)⟩,⟨(R Z1610 u64 64),Z4146,(R Z1610 u64 64),(R Z1610 u64 64)⟩,Z2357⟩,⟨⟨Z478,Z3316,Z478,Z478⟩,⟨Z1178,Z3949,Z1178,Z1178⟩,Z1752,Z2476⟩,⟨⟨(R u7 Z694 7),Z3510,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1375,(R Z4018 u76 76),Z1375,Z1375⟩,(R u7 Z1971 7),Z2661⟩,⟨⟨Z884,Z3696,Z884,Z884⟩,⟨Z1497,Z4082,Z1497,Z1497⟩,(R (R (R Z2217 u105 105) u108 108) u123 123),Z2834⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2862,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z925,Z3757,Z925,Z925⟩,⟨Z1530,(R Z4102 u100 100),Z1530,Z1530⟩,(R u44 Z2239 44)⟩,⟨⟨(R u71 Z312 71),(R u125 Z3187 125),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1073 6),Z3902,(R u6 Z1073 6),(R u6 Z1073 6)⟩,⟨Z1632,Z4166,Z1632,Z1632⟩,Z2385⟩,⟨⟨(R u44 Z540 44),Z3372,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨(R u57 Z1220 57),Z3973,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1812,(R Z2566 u58 58)⟩,⟨⟨Z745,Z3572,Z745,Z745⟩,⟨Z1395,Z4038,Z1395,Z1395⟩,Z2023,(R Z2698 u100 100)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2891,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z953,Z3791,Z953,Z953⟩,⟨Z1549,(R Z4118 u53 53),Z1549,Z1549⟩,(R Z2300 u61 61)⟩,⟨⟨(R u1 Z379 1),(R u125 Z3241 125),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1110,Z3919,Z1110,Z1110⟩,Z1661,Z2414⟩,⟨⟨(R Z627 u69 69),Z3415,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1295 u58 58),Z3990,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R Z1903 u69 69),Z2613⟩,⟨⟨(R u1 Z804 1),Z3613,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨(R Z1426 u76 76),Z4054,(R Z1426 u76 76),(R Z1426 u76 76)⟩,(R u57 Z2078 57),Z2782⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u57 Z2926 57),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z986,Z3837,Z986,Z986⟩,⟨Z1578,Z4134,Z1578,Z1578⟩,Z2336⟩,⟨⟨Z434,Z3302,Z434,Z434⟩,⟨(R u71 Z1150 71),Z3936,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1724,Z2437⟩,⟨⟨(R u70 Z664 70),Z3472,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1346 u59 59),(R Z4006 u53 53),(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u70 Z1941 70),Z2649⟩,⟨⟨Z860,Z3654,Z860,Z860⟩,⟨Z1482,Z4070,Z1482,Z1482⟩,(R (R (R Z2167 u105 105) u108 108) u122 122),Z2805⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u125 (R u121 Z3142 121) 125),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1035,Z3876,Z1035,Z1035⟩,⟨Z1614,Z4150,Z1614,Z1614⟩,Z2361⟩,⟨⟨Z490,Z3320,Z490,Z490⟩,⟨Z1187,(R Z3955 u100 100),Z1187,Z1187⟩,Z1763,Z2485⟩,⟨⟨(R u7 Z701 7),Z3517,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1379,(R Z4022 u76 76),Z1379,Z1379⟩,(R u7 Z1978 7),Z2665⟩,⟨⟨Z894,Z3716,Z894,Z894⟩,⟨Z1505,Z4086,Z1505,Z1505⟩,(R (R Z2222 u105 105) u123 123),Z2838⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2869,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z931,Z3767,Z931,Z931⟩,⟨Z1534,(R Z4106 u100 100),Z1534,Z1534⟩,(R u44 Z2243 44)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3198,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1079,Z3906,Z1079,Z1079⟩,Z1636,Z2392⟩,⟨⟨Z580,Z3378,Z580,Z580⟩,⟨(R u57 Z1229 57),Z3978,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R (R Z1875 u5 5) u53 53),Z2583⟩,⟨⟨Z752,Z3579,Z752,Z752⟩,⟨Z1403,Z4042,Z1403,Z1403⟩,Z2034,(R Z2749 u113 113)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2896,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z964,Z3820,Z964,Z964⟩,⟨Z1555,Z4122,Z1555,Z1555⟩,(R u125 Z2310 125)⟩,⟨⟨Z391,(R u125 Z3252 125),Z391,Z391⟩,⟨(R u7 Z1120 7),Z3923,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R (R Z1687 u105 105) u113 113),Z2419⟩,⟨⟨(R u6 Z635 6),Z3424,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1312,Z3994,Z1312,Z1312⟩,(R u6 Z1914 6),(R Z2619 u59 59)⟩,⟨⟨(R u1 Z811 1),Z3617,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1431,(R Z4058 u53 53),Z1431,Z1431⟩,Z2086,Z2786⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3052,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z1000,Z3858,Z1000,Z1000⟩,⟨Z1583,Z4138,Z1583,Z1583⟩,Z2341⟩,⟨⟨Z453,Z3307,Z453,Z453⟩,⟨(R u71 Z1156 71),Z3940,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1741 u100 100),(R u44 Z2448 44)⟩,⟨⟨(R u70 Z673 70),Z3491,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1354,Z4010,Z1354,Z1354⟩,(R u70 Z1949 70),Z2653⟩,⟨⟨Z870,Z3663,Z870,Z870⟩,⟨Z1487,Z4074,Z1487,Z1487⟩,(R u44 Z2171 44),Z2813⟩⟩,⟨⟨⟨(R u7 Z294 7),(R u125 (R u121 Z3149 121) 125),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R Z1051 u69 69),Z3880,(R Z1051 u69 69),(R Z1051 u69 69)⟩,⟨Z1618,Z4154,Z1618,Z1618⟩,Z2368⟩,⟨⟨Z512,Z3324,Z512,Z512⟩,⟨Z1194,Z3959,Z1194,Z1194⟩,Z1784,(R u57 Z2496 57)⟩,⟨⟨Z709,Z3524,Z709,Z709⟩,⟨Z1383,(R Z4026 u76 76),Z1383,Z1383⟩,(R u71 Z1993 71),Z2675⟩,⟨⟨Z898,Z3722,Z898,Z898⟩,⟨Z1512,(R Z4090 u100 100),Z1512,Z1512⟩,(R u44 Z2227 44),Z2844⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z2881 u64 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z939,Z3776,Z939,Z939⟩,⟨Z1539,(R Z4110 u100 100),Z1539,Z1539⟩,(R u44 Z2249 44)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3231,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1093 70),Z3911,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1640,Z2398⟩,⟨⟨Z599,Z3385,Z599,Z599⟩,⟨(R u57 Z1235 57),Z3982,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1883,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z761,Z3593,Z761,Z761⟩,⟨Z1410,Z4046,Z1410,Z1410⟩,(R Z2059 u100 100),Z2766⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2902,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z974,Z3826,Z974,Z974⟩,⟨Z1563,Z4126,Z1563,Z1563⟩,(R u125 Z2322 125)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3293,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u7 Z1127 7),Z3928,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1699,Z2427⟩,⟨⟨(R u6 Z644 6),Z3441,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R (R Z1320 u89 89) u122 122),Z3998,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u6 Z1921 6),Z2639⟩,⟨⟨(R u65 Z830 65),Z3629,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨(R Z1451 u61 61),Z4062,(R Z1451 u61 61),(R Z1451 u61 61)⟩,Z2124,Z2793⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z3100 u122 122) u123 123),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1004,Z3862,Z1004,Z1004⟩,⟨Z1587,(R Z4142 u53 53),Z1587,Z1587⟩,Z2346⟩,⟨⟨(R Z468 u76 76),Z3311,(R Z468 u76 76),(R Z468 u76 76)⟩,⟨Z1170,Z3945,Z1170,Z1170⟩,(R Z1745 u100 100),Z2465⟩,⟨⟨(R u70 Z679 70),Z3501,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R (R Z1371 u89 89) u123 123),Z4014,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u7 Z1962 7),Z2657⟩,⟨⟨Z876,Z3680,Z876,Z876⟩,⟨Z1492,(R Z4078 u100 100),Z1492,Z1492⟩,Z2181,Z2824⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3178,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1056 u69 69),Z3884,(R Z1056 u69 69),(R Z1056 u69 69)⟩,⟨Z1622,(R Z4158 u53 53),Z1622,Z1622⟩,Z2374⟩,⟨⟨(R Z521 u76 76),Z3331,(R Z521 u76 76),(R Z521 u76 76)⟩,⟨Z1202,Z3965,Z1202,Z1202⟩,(R Z1795 u100 100),(R Z2511 u53 53)⟩,⟨⟨(R u71 Z721 71),Z3547,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1387,(R Z4030 u76 76),Z1387,Z1387⟩,(R u71 Z2000 71),Z2682⟩,⟨⟨Z905,Z3733,Z905,Z905⟩,⟨Z1518,Z4094,Z1518,Z1518⟩,(R u44 Z2231 44),Z2853⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2858,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z919,Z3749,Z919,Z919⟩,⟨Z1525,Z4099,Z1525,Z1525⟩,(R u44 Z2236 44)⟩,⟨⟨(R u71 Z309 71),(R (R Z3183 u58 58) u61 61),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1067 6),Z3897,(R u6 Z1067 6),(R u6 Z1067 6)⟩,⟨Z1628,Z4163,Z1628,Z1628⟩,Z2382⟩,⟨⟨Z532,Z3341,Z532,Z532⟩,⟨Z1213,(R Z3970 u53 53),Z1213,Z1213⟩,(R u44 Z1804 44),(R Z2562 u58 58)⟩,⟨⟨(R u71 Z730 71),Z3568,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1392,Z4035,Z1392,Z1392⟩,Z2011,(R Z2694 u100 100)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2886,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z950,Z3786,Z950,Z950⟩,⟨Z1545,Z4115,Z1545,Z1545⟩,Z2289⟩,⟨⟨(R u1 Z373 1),(R (R Z3236 u59 59) u64 64),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1102 70),(R Z3916 u100 100),(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u1 Z1655 1),Z2410⟩,⟨⟨Z612,Z3408,Z612,Z612⟩,⟨(R Z1292 u58 58),Z3987,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R Z1900 u69 69),Z2601⟩,⟨⟨(R u1 Z795 1),Z3608,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨(R Z1422 u76 76),(R Z4051 u100 100),(R Z1422 u76 76),(R Z1422 u76 76)⟩,(R u57 Z2072 57),(R Z2776 u53 53)⟩⟩,⟨⟨⟨Z163,Z2909,Z163,Z163⟩,⟨Z979,Z3832,Z979,Z979⟩,⟨Z1570,Z4131,Z1570,Z1570⟩,Z2332⟩,⟨⟨Z428,Z3299,Z428,Z428⟩,⟨(R u71 Z1144 71),Z3933,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1715,Z2434⟩,⟨⟨(R u6 Z653 6),Z3467,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1343,Z4003,Z1343,Z1343⟩,(R u70 Z1935 70),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z854,Z3645,Z854,Z854⟩,⟨(R u125 Z1474 125),Z4067,(R u125 Z1474 125),(R u125 Z1474 125)⟩,Z2161,Z2801⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u125 (R u121 Z3136 121) 125),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1031,Z3873,Z1031,Z1031⟩,⟨(R Z1611 u64 64),Z4147,(R Z1611 u64 64),(R Z1611 u64 64)⟩,Z2358⟩,⟨⟨Z480,Z3317,Z480,Z480⟩,⟨Z1181,Z3951,Z1181,Z1181⟩,Z1754,(R Z2482 u108 108)⟩,⟨⟨(R u7 Z695 7),Z3512,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1376,(R Z4019 u76 76),Z1376,Z1376⟩,(R u7 Z1974 7),Z2662⟩,⟨⟨Z886,Z3703,Z886,Z886⟩,⟨Z1499,Z4083,Z1499,Z1499⟩,(R (R (R Z2219 u105 105) u108 108) u123 123),Z2835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2863,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z926,Z3762,Z926,Z926⟩,⟨Z1531,(R Z4103 u100 100),Z1531,Z1531⟩,(R u44 Z2240 44)⟩,⟨⟨(R u71 Z313 71),(R u125 Z3188 125),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1074 6),(R Z3903 u76 76),(R u6 Z1074 6),(R u6 Z1074 6)⟩,⟨Z1633,Z4167,Z1633,Z1633⟩,Z2386⟩,⟨⟨(R u44 Z542 44),Z3373,(R u44 Z542 44),(R u44 Z542 44)⟩,⟨(R u57 Z1223 57),Z3975,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1822,(R Z2567 u58 58)⟩,⟨⟨Z746,Z3574,Z746,Z746⟩,⟨Z1400,Z4039,Z1400,Z1400⟩,Z2025,(R Z2699 u100 100)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2892,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z956,Z3792,Z956,Z956⟩,⟨Z1550,Z4119,Z1550,Z1550⟩,(R Z2301 u61 61)⟩,⟨⟨(R u1 Z383 1),Z3245,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u7 Z1113 7),Z3920,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u65 Z1670 65),Z2415⟩,⟨⟨(R Z628 u69 69),Z3417,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1306,(R Z3991 u100 100),Z1306,Z1306⟩,Z1905,(R Z2615 u59 59)⟩,⟨⟨(R u1 Z806 1),Z3614,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨(R Z1427 u76 76),Z4055,(R Z1427 u76 76),(R Z1427 u76 76)⟩,(R u57 Z2080 57),Z2783⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u57 Z2927 57),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z992,Z3839,Z992,Z992⟩,⟨Z1579,(R Z4135 u53 53),Z1579,Z1579⟩,Z2337⟩,⟨⟨Z437,Z3303,Z437,Z437⟩,⟨(R u71 Z1152 71),Z3937,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1725,(R u44 Z2440 44)⟩,⟨⟨(R u70 Z667 70),Z3477,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R Z1347 u59 59),Z4007,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u70 Z1944 70),Z2650⟩,⟨⟨Z863,Z3656,Z863,Z863⟩,⟨Z1484,Z4071,Z1484,Z1484⟩,(R (R Z2168 u105 105) u122 122),Z2806⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u125 (R u121 Z3143 121) 125),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1037,Z3877,Z1037,Z1037⟩,⟨Z1615,Z4151,Z1615,Z1615⟩,Z2362⟩,⟨⟨Z493,Z3321,Z493,Z493⟩,⟨Z1189,(R Z3956 u100 100),Z1189,Z1189⟩,Z1768,(R Z2486 u108 108)⟩,⟨⟨(R u7 Z703 7),Z3519,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1380,(R Z4023 u76 76),Z1380,Z1380⟩,Z1979,Z2666⟩,⟨⟨Z895,Z3718,Z895,Z895⟩,⟨Z1508,Z4087,Z1508,Z1508⟩,(R u44 Z2224 44),Z2839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2871,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z933,Z3769,Z933,Z933⟩,⟨Z1535,(R Z4107 u100 100),Z1535,Z1535⟩,(R u44 Z2244 44)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3200,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1086 70),Z3907,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1637,Z2394⟩,⟨⟨Z587,Z3380,Z587,Z587⟩,⟨(R u57 Z1231 57),(R Z3979 u76 76),(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1879,Z2586⟩,⟨⟨Z755,Z3582,Z755,Z755⟩,⟨Z1405,(R Z4043 u53 53),Z1405,Z1405⟩,Z2039,Z2753⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2897,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z966,Z3823,Z966,Z966⟩,⟨Z1558,Z4123,Z1558,Z1558⟩,(R u125 Z2312 125)⟩,⟨⟨(R u65 Z396 65),(R u125 Z3253 125),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1122 7),Z3925,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1693,Z2420⟩,⟨⟨(R u6 Z638 6),Z3425,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R (R Z1317 u89 89) u122 122),Z3995,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u6 Z1915 6),Z2626⟩,⟨⟨Z814,Z3619,Z814,Z814⟩,⟨Z1434,Z4059,Z1434,Z1434⟩,Z2117,Z2790⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R (R Z3074 u58 58) u59 59) u64 64),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1001,Z3859,Z1001,Z1001⟩,⟨Z1584,Z4139,Z1584,Z1584⟩,Z2342⟩,⟨⟨Z454,Z3308,Z454,Z454⟩,⟨Z1158,Z3942,Z1158,Z1158⟩,(R Z1742 u100 100),(R Z2459 u64 64)⟩,⟨⟨(R u70 Z674 70),Z3495,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1356,Z4011,Z1356,Z1356⟩,(R u70 Z1950 70),Z2654⟩,⟨⟨Z872,Z3670,Z872,Z872⟩,⟨Z1488,Z4075,Z1488,Z1488⟩,(R u44 Z2175 44),Z2814⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u125 (R u121 Z3150 121) 125),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1053 u69 69),Z3881,(R Z1053 u69 69),(R Z1053 u69 69)⟩,⟨Z1619,Z4155,Z1619,Z1619⟩,Z2369⟩,⟨⟨Z513,Z3325,Z513,Z513⟩,⟨Z1196,Z3960,Z1196,Z1196⟩,Z1786,(R u57 Z2497 57)⟩,⟨⟨(R u71 Z714 71),Z3534,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1384,(R (R Z4027 u53 53) u76 76),Z1384,Z1384⟩,(R u71 Z1994 71),Z2677⟩,⟨⟨Z900,Z3725,Z900,Z900⟩,⟨Z1513,Z4091,Z1513,Z1513⟩,(R u44 Z2228 44),Z2845⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2882,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z942,Z3778,Z942,Z942⟩,⟨Z1540,(R Z4111 u100 100),Z1540,Z1540⟩,Z2276⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1095 70),Z3912,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u1 Z1644 1),Z2399⟩,⟨⟨(R Z601 u5 5),Z3386,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1269,Z3983,Z1269,Z1269⟩,Z1884,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z775,Z3596,Z775,Z775⟩,⟨Z1412,Z4047,Z1412,Z1412⟩,(R Z2060 u100 100),Z2767⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2904,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z975,Z3827,Z975,Z975⟩,⟨Z1565,(R Z4127 u53 53),Z1565,Z1565⟩,(R Z2324 u105 105)⟩,⟨⟨Z421,Z3295,Z421,Z421⟩,⟨(R u7 Z1129 7),(R Z3929 u53 53),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1701,Z2429⟩,⟨⟨(R u6 Z647 6),Z3443,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1321 u122 122),Z3999,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u6 Z1923 6),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3632,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨(R Z1452 u61 61),Z4063,(R Z1452 u61 61),(R Z1452 u61 61)⟩,Z2126,Z2794⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R (R Z3101 u108 108) u122 122) u123 123),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1009,Z3863,Z1009,Z1009⟩,⟨Z1589,Z4143,Z1589,Z1589⟩,Z2348⟩,⟨⟨(R Z469 u76 76),Z3312,(R Z469 u76 76),(R Z469 u76 76)⟩,⟨Z1172,Z3946,Z1172,Z1172⟩,Z1746,Z2470⟩,⟨⟨Z686,Z3505,Z686,Z686⟩,⟨(R (R Z1372 u89 89) u123 123),(R Z4015 u76 76),(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u7 Z1965 7),Z2658⟩,⟨⟨Z878,Z3684,Z878,Z878⟩,⟨Z1493,Z4079,Z1493,Z1493⟩,Z2183,(R Z2829 u53 53)⟩⟩,⟨⟨⟨(R u71 Z301 71),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1057,Z3885,Z1057,Z1057⟩,⟨Z1623,(R Z4159 u53 53),Z1623,Z1623⟩,Z2377⟩,⟨⟨(R Z522 u76 76),Z3333,(R Z522 u76 76),(R Z522 u76 76)⟩,⟨Z1204,Z3966,Z1204,Z1204⟩,(R Z1796 u100 100),Z2541⟩,⟨⟨(R u71 Z723 71),Z3550,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1388,(R Z4031 u76 76),Z1388,Z1388⟩,(R u71 Z2002 71),Z2684⟩,⟨⟨Z907,Z3735,Z907,Z907⟩,⟨Z1519,Z4095,Z1519,Z1519⟩,(R u44 Z2232 44),Z2854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2859,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z921,Z3752,Z921,Z921⟩,⟨Z1526,Z4100,Z1526,Z1526⟩,(R u44 Z2237 44)⟩,⟨⟨(R u71 Z310 71),(R (R Z3184 u58 58) u64 64),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1069 6),Z3899,(R u6 Z1069 6),(R u6 Z1069 6)⟩,⟨Z1629,Z4164,Z1629,Z1629⟩,Z2383⟩,⟨⟨(R u44 Z534 44),Z3352,(R u44 Z534 44),(R u44 Z534 44)⟩,⟨Z1214,Z3971,Z1214,Z1214⟩,Z1806,(R Z2563 u58 58)⟩,⟨⟨(R u71 Z732 71),Z3569,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1393,(R Z4036 u100 100),Z1393,Z1393⟩,Z2017,(R Z2696 u100 100)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2887,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z951,Z3787,Z951,Z951⟩,⟨Z1546,Z4116,Z1546,Z1546⟩,(R Z2297 u61 61)⟩,⟨⟨(R u1 Z376 1),(R (R Z3237 u59 59) u61 61),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1103 70),Z3917,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u1 Z1656 1),Z2412⟩,⟨⟨Z613,Z3412,Z613,Z613⟩,⟨(R Z1293 u58 58),Z3988,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R Z1901 u69 69),Z2607⟩,⟨⟨(R u1 Z798 1),Z3610,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨(R Z1424 u76 76),Z4052,(R Z1424 u76 76),(R Z1424 u76 76)⟩,(R u57 Z2074 57),(R Z2777 u53 53)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z2910,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z981,Z3833,Z981,Z981⟩,⟨Z1571,Z4132,Z1571,Z1571⟩,Z2333⟩,⟨⟨Z431,Z3300,Z431,Z431⟩,⟨(R u71 Z1146 71),Z3934,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1716,Z2435⟩,⟨⟨Z656,Z3469,Z656,Z656⟩,⟨(R Z1344 u59 59),Z4004,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u70 Z1938 70),Z2647⟩,⟨⟨Z856,Z3651,Z856,Z856⟩,⟨(R Z1475 u89 89),Z4068,(R Z1475 u89 89),(R Z1475 u89 89)⟩,(R (R (R Z2164 u105 105) u108 108) u122 122),Z2803⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u125 (R u121 Z3137 121) 125),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1032,Z3874,Z1032,Z1032⟩,⟨(R Z1612 u64 64),(R Z4148 u53 53),(R Z1612 u64 64),(R Z1612 u64 64)⟩,Z2359⟩,⟨⟨Z481,Z3318,Z481,Z481⟩,⟨Z1184,Z3952,Z1184,Z1184⟩,Z1758,(R Z2483 u108 108)⟩,⟨⟨(R u7 Z697 7),Z3514,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1377,(R (R Z4020 u76 76) u100 100),Z1377,Z1377⟩,(R u7 Z1976 7),Z2663⟩,⟨⟨Z889,Z3708,Z889,Z889⟩,⟨Z1500,Z4084,Z1500,Z1500⟩,(R (R (R Z2220 u105 105) u108 108) u123 123),Z2836⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2865,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z928,Z3763,Z928,Z928⟩,⟨Z1532,(R Z4104 u100 100),Z1532,Z1532⟩,(R u44 Z2241 44)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u125 Z3193 125),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1076 6),(R Z3904 u76 76),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1634,Z2388⟩,⟨⟨(R u44 Z543 44),Z3375,(R u44 Z543 44),(R u44 Z543 44)⟩,⟨(R u57 Z1225 57),Z3976,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1857,Z2579⟩,⟨⟨Z749,Z3575,Z749,Z749⟩,⟨Z1401,Z4040,Z1401,Z1401⟩,Z2028,(R u125 Z2728 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2894,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z962,Z3816,Z962,Z962⟩,⟨Z1552,Z4120,Z1552,Z1552⟩,(R Z2302 u61 61)⟩,⟨⟨(R u1 Z385 1),Z3247,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u7 Z1116 7),Z3921,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u65 Z1673 65),Z2416⟩,⟨⟨(R Z630 u69 69),Z3418,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1307,(R Z3992 u100 100),Z1307,Z1307⟩,(R u6 Z1909 6),(R Z2616 u59 59)⟩,⟨⟨(R u1 Z808 1),Z3615,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1428,Z4056,Z1428,Z1428⟩,(R u57 Z2081 57),Z2784⟩⟩,⟨⟨⟨(R u6 Z258 6),(R u57 Z2928 57),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z998,Z3841,Z998,Z998⟩,⟨Z1581,Z4136,Z1581,Z1581⟩,Z2339⟩,⟨⟨Z440,Z3304,Z440,Z440⟩,⟨(R u71 Z1153 71),Z3938,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1727,(R u44 Z2442 44)⟩,⟨⟨(R u70 Z668 70),Z3488,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1348 u59 59),Z4008,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u70 Z1946 70),Z2651⟩,⟨⟨Z866,Z3658,Z866,Z866⟩,⟨Z1485,(R Z4072 u53 53),Z1485,Z1485⟩,(R (R Z2169 u108 108) u122 122),Z2811⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u125 (R u121 Z3144 121) 125),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1041,Z3878,Z1041,Z1041⟩,⟨Z1616,Z4152,Z1616,Z1616⟩,Z2366⟩,⟨⟨Z496,Z3322,Z496,Z496⟩,⟨Z1191,Z3957,Z1191,Z1191⟩,Z1769,(R Z2487 u108 108)⟩,⟨⟨(R u7 Z704 7),Z3521,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1381,(R Z4024 u76 76),Z1381,Z1381⟩,(R u71 Z1988 71),Z2667⟩,⟨⟨Z896,Z3719,Z896,Z896⟩,⟨Z1509,Z4088,Z1509,Z1509⟩,(R u44 Z2225 44),Z2840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2875,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z935,Z3771,Z935,Z935⟩,⟨Z1537,(R (R Z4108 u53 53) u100 100),Z1537,Z1537⟩,(R u44 Z2247 44)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z3210 u122 122),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1089 70),Z3908,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1638,Z2395⟩,⟨⟨Z590,Z3382,Z590,Z590⟩,⟨(R u57 Z1232 57),(R Z3980 u76 76),(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1880,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z758,Z3589,Z758,Z758⟩,⟨Z1406,Z4044,Z1406,Z1406⟩,Z2045,Z2764⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2899,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z972,Z3824,Z972,Z972⟩,⟨Z1561,Z4124,Z1561,Z1561⟩,(R u125 Z2316 125)⟩,⟨⟨(R u65 Z399 65),(R Z3262 u123 123),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1124 7),Z3926,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1694,Z2421⟩,⟨⟨(R u6 Z641 6),Z3434,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R (R Z1318 u89 89) u122 122),Z3996,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u6 Z1918 6),Z2627⟩,⟨⟨(R u65 Z821 65),Z3620,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1440,Z4060,Z1440,Z1440⟩,(R u44 Z2121 44),Z2791⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3096,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1002,Z3860,Z1002,Z1002⟩,⟨Z1585,Z4140,Z1585,Z1585⟩,Z2343⟩,⟨⟨Z457,Z3309,Z457,Z457⟩,⟨Z1163,(R Z3943 u76 76),Z1163,Z1163⟩,(R Z1743 u100 100),Z2463⟩,⟨⟨(R u70 Z676 70),Z3498,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1365,Z4012,Z1365,Z1365⟩,(R u70 Z1951 70),Z2655⟩,⟨⟨Z873,Z3675,Z873,Z873⟩,⟨Z1490,Z4076,Z1490,Z1490⟩,(R u44 Z2177 44),Z2815⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u125 Z3155 125),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1054 u69 69),Z3882,(R Z1054 u69 69),(R Z1054 u69 69)⟩,⟨Z1620,Z4156,Z1620,Z1620⟩,Z2371⟩,⟨⟨Z516,Z3327,Z516,Z516⟩,⟨Z1198,Z3961,Z1198,Z1198⟩,Z1789,(R u57 Z2502 57)⟩,⟨⟨(R u71 Z717 71),Z3545,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1385,(R Z4028 u76 76),Z1385,Z1385⟩,(R u71 Z1997 71),Z2678⟩,⟨⟨Z902,Z3729,Z902,Z902⟩,⟨Z1516,Z4092,Z1516,Z1516⟩,(R u44 Z2229 44),Z2849⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z2883 u64 64),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z945,Z3780,Z945,Z945⟩,⟨Z1541,(R Z4112 u100 100),Z1541,Z1541⟩,Z2277⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1097 70),Z3913,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u1 Z1649 1),Z2401⟩,⟨⟨(R Z602 u5 5),Z3388,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1274,Z3984,Z1274,Z1274⟩,Z1889,(R Z2593 u122 122)⟩,⟨⟨Z781,Z3602,Z781,Z781⟩,⟨Z1414,Z4048,Z1414,Z1414⟩,(R Z2063 u100 100),Z2768⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2906,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z976,Z3828,Z976,Z976⟩,⟨Z1566,Z4128,Z1566,Z1566⟩,Z2329⟩,⟨⟨Z424,Z3296,Z424,Z424⟩,⟨(R u7 Z1130 7),(R Z3930 u53 53),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1705,Z2431⟩,⟨⟨(R u6 Z648 6),Z3445,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1322,Z4000,Z1322,Z1322⟩,(R u6 Z1924 6),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z845,Z3633,Z845,Z845⟩,⟨(R Z1453 u61 61),Z4064,(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R u44 Z2128 44),Z2796⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R (R Z3102 u108 108) u122 122) u123 123),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3864,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,⟨Z1601,Z4144,Z1601,Z1601⟩,Z2351⟩,⟨⟨Z474,Z3313,Z474,Z474⟩,⟨Z1174,Z3947,Z1174,Z1174⟩,Z1747,Z2471⟩,⟨⟨(R u7 Z688 7),Z3508,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R Z1373 u123 123),(R Z4016 u76 76),(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u7 Z1967 7),Z2659⟩,⟨⟨Z880,Z3689,Z880,Z880⟩,⟨Z1494,Z4080,Z1494,Z1494⟩,(R Z2196 u59 59),(R Z2832 u53 53)⟩⟩,⟨⟨⟨(R u71 Z302 71),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1060 6),Z3886,(R u6 Z1060 6),(R u6 Z1060 6)⟩,⟨Z1625,(R Z4160 u53 53),Z1625,Z1625⟩,Z2379⟩,⟨⟨(R Z525 u76 76),Z3335,(R Z525 u76 76),(R Z525 u76 76)⟩,⟨Z1207,Z3967,Z1207,Z1207⟩,Z1800,Z2542⟩,⟨⟨(R u71 Z726 71),Z3563,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1389,Z4032,Z1389,Z1389⟩,(R u71 Z2003 71),Z2686⟩,⟨⟨Z911,Z3737,Z911,Z911⟩,⟨Z1520,Z4096,Z1520,Z1520⟩,(R u44 Z2233 44),Z2855⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)
