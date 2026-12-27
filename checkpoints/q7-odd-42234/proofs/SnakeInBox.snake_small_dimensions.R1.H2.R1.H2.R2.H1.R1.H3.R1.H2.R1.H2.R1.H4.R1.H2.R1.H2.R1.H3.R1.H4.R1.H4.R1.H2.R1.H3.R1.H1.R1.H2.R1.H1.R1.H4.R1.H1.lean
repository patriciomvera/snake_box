import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2474030 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 68727060930667) (lf 155653) (lf 155653)) (node (lf 12013838499) (lf 3424567) (lf 12013838499) (lf 12013838499)) (node (lf 105016045559963) (lf 105565330604086) (lf 105016045559963) (lf 105016045559963)) (lf 8855378520966094717072)) (node (node (lf 1695889) (lf 70926084202605) (lf 1695889) (lf 1695889)) (node (lf 32438747504683) (lf 3211631) (lf 32438747504683) (lf 32438747504683)) (node (lf 96114251522628260181950494) (lf 15705260138) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 119311441666201)) (node (node (lf 118208171548823) (lf 140203773386943) (lf 118208171548823) (lf 118208171548823)) (node (lf 35737416622121) (lf 15704342533) (lf 35737416622121) (lf 35737416622121)) (lf 1017924579749298371) (lf 12913288357382309134366)) (node (node (lf 6241394717) (lf 3482023) (lf 6241394717) (lf 6241394717)) (node (lf 105015642841255) (lf 14362001425) (lf 105015642841255) (lf 105015642841255)) (lf 129206375243971) (lf 15906676963))) (node (node (node (lf 73733) (lf 110016824881924623227781164) (lf 73733) (lf 73733)) (node (lf 88253503491431971867082756) (lf 3342661) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 35738222026781) (lf 14631256122) (lf 35738222026781) (lf 35738222026781)) (lf 120960776315028)) (node (node (lf 1712273) (lf 17248952529) (lf 1712273) (lf 1712273)) (node (lf 1053937981860438178) (lf 3187075) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 140200551833759) (lf 131957099724906) (lf 140200551833759) (lf 140200551833759)) (lf 9150593986187843141784)) (node (node (lf 31338296188937) (lf 70927023611969) (lf 31338296188937) (lf 31338296188937)) (node (lf 132504104607917) (lf 11274616839) (lf 132504104607917) (lf 132504104607917)) (lf 117111747289283) (lf 140202699579551)) (node (node (lf 2214846491) (lf 3293455) (lf 2214846491) (lf 2214846491)) (node (lf 66524816023607) (lf 17046683665) (lf 66524816023607) (lf 66524816023607)) (lf 7315628109) (lf 15235342503))) (node (node (node (lf 1630343) (lf 9298240007368016167084) (lf 1630343) (lf 1630343)) (node (lf 10846928735012546469894) (lf 3391829) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 106115557187741) (lf 136352327729216) (lf 106115557187741) (lf 106115557187741)) (lf 118761685827734)) (node (node (lf 46732801122323) (lf 17249018073) (lf 46732801122323) (lf 46732801122323)) (node (lf 11611234469) (lf 57349) (lf 11611234469) (lf 11611234469)) (lf 96718788228421268288241712) (lf 68725987057741)) (node (node (lf 119309428007049) (lf 141304358969569) (lf 119309428007049) (lf 119309428007049)) (node (lf 6863008549520194945170) (lf 1785863) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 118210990497987) (lf 123710025212121)) (node (node (lf 12819095703) (lf 3162395) (lf 12819095703) (lf 12819095703)) (node (lf 101717107974297) (lf 138548666662936) (lf 101717107974297) (lf 101717107974297)) (lf 7449747535) (lf 16711983273))) (node (node (node (lf 1417361) (lf 132507192090831) (lf 1417361) (lf 1417361)) (node (lf 31339370061833) (lf 3514795) (lf 31339370061833) (lf 31339370061833)) (node (lf 9298023808194401697948) (lf 125358553464916) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 53332287332377)) (node (node (lf 6641530511650192507012) (lf 140754468831452) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7449468971) (lf 12482723845) (lf 7449468971) (lf 7449468971)) (lf 106115288670369) (lf 139103322218709)) (node (node (lf 120409073885339) (lf 9482770506747171700928) (lf 120409073885339) (lf 120409073885339)) (node (lf 6936804533563976614036) (lf 10200743953) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 12101460473106039078920) (lf 1876195)) (node (node (lf 106113677910169) (lf 3506473) (lf 106113677910169) (lf 106113677910169)) (node (lf 136902151184537) (lf 139649252048936) (lf 136902151184537) (lf 136902151184537)) (lf 1712209) (lf 131407546245323)))) (node (node (node (node (lf 9518817198302440767492) (lf 59930565189709) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 15235080355) (lf 3522875) (lf 15235080355) (lf 15235080355)) (node (lf 105015911276715) (lf 14631223350) (lf 105015911276715) (lf 105015911276715)) (lf 1744981)) (node (node (lf 1433759) (lf 62129856716849) (lf 1433759) (lf 1433759)) (node (lf 10994520702001000833058) (lf 3441009) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 140200686117051) (lf 17047437438) (lf 140200686117051) (lf 140200686117051)) (lf 123709622493337)) (node (node (lf 118209782145171) (lf 1153061708313116862) (lf 118209782145171) (lf 118209782145171)) (node (lf 62125695672361) (lf 16643981317) (lf 62125695672361) (lf 62125695672361)) (lf 46734412128323) (lf 123710025195679)) (node (node (lf 10805813403) (lf 3211529) (lf 10805813403) (lf 10805813403)) (node (lf 855785096552530086) (lf 15033171985) (lf 855785096552530086) (lf 855785096552530086)) (lf 129207314800843) (lf 15906676933))) (node (node (node (lf 1122437) (lf 132507057873069) (lf 1122437) (lf 1122437)) (node (lf 125905692565667) (lf 3408201) (lf 125905692565667) (lf 125905692565667)) (node (lf 68723570860085) (lf 131953878499386) (lf 68723570860085) (lf 68723570860085)) (lf 1761367)) (node (node (lf 1812127763) (lf 1851570) (lf 1812127763) (lf 1812127763)) (node (lf 1417261) (lf 3416479) (lf 1417261) (lf 1417261)) (node (lf 9371810785588751483038) (lf 136355548954736) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 121510733373595)) (node (node (lf 84628054252200188107210760) (lf 70926889525345) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8855301943827497320592) (lf 12214255623) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 125908377215173) (lf 9371950412022486253726)) (node (node (lf 2080595991) (lf 3178773) (lf 2080595991) (lf 2080595991)) (node (lf 35737953542185) (lf 100065759117336) (lf 35737953542185) (lf 35737953542185)) (lf 15906480331) (lf 2040037))) (node (node (node (lf 79791760533807327459983364) (lf 9298240007367613317292) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 100617059377319) (lf 3539285) (lf 100617059377319) (lf 100617059377319)) (node (lf 139100906021045) (lf 117661166649416) (lf 139100906021045) (lf 139100906021045)) (lf 53332287348821)) (node (node (lf 46732801187861) (lf 140754200232120) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685025453) (lf 139269) (lf 12685025453) (lf 12685025453)) (lf 96718788228420168508112928) (lf 12839366271999003951132)) (node (node (lf 7969822186296669536392) (lf 141304358772929) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1387139475112755220) (lf 15301640199) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 14430052551) (lf 141302345490649)) (node (node (lf 1318945) (lf 3277089) (lf 1318945) (lf 1318945)) (node (lf 136902151184567) (lf 102265856147496) (lf 136902151184567) (lf 136902151184567)) (lf 100949364644900102929465414) (lf 16174882985))) (node (node (node (lf 1679493) (lf 16175194287) (lf 1679493) (lf 1679493)) (node (lf 10920724719606218145800) (lf 3424613) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1564735) (lf 138552693194836) (lf 1564735) (lf 1564735)) (lf 66526963769417)) (node (node (lf 7822230220957885309060) (lf 1153060608667254972) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11879702699) (lf 13422362629) (lf 11879702699) (lf 11879702699)) (lf 9445602264933595480224) (lf 139103053717709)) (node (node (lf 120409073868947) (lf 9482761497348356702400) (lf 120409073868947) (lf 120409073868947)) (node (lf 846776247694688404) (lf 12080021521) (lf 846776247694688404) (lf 846776247694688404)) (lf 13490512009) (lf 1925347)) (node (node (lf 123705863938201) (lf 3309867) (lf 123705863938201) (lf 123705863938201)) (node (lf 9150418326558640242840) (lf 109963242962996) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 62127843418185) (lf 130307900137643)))) (node (node (node (node (lf 1204359) (lf 62129722662989) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 3375425) (lf 1351717) (lf 1351717)) (node (lf 855787295844221098) (lf 131953610063926) (lf 855787295844221098) (lf 855787295844221098)) (lf 1531272257522401300)) (node (node (lf 1187857) (lf 13577312605488510795824) (lf 1187857) (lf 1187857)) (node (lf 102815948431523) (lf 3539313) (lf 102815948431523) (lf 102815948431523)) (node (lf 140200686117039) (lf 136354475212896) (lf 140200686117039) (lf 140200686117039)) (lf 136904298930377)) (node (node (lf 7896026205551489900678) (lf 70927023841393) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 91882494582086001678942224) (lf 17046683653) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 55530505183301) (lf 140202833862863)) (node (node (lf 10805813397) (lf 3244301) (lf 10805813397) (lf 10805813397)) (node (lf 855784546461073558) (lf 15704342545) (lf 855784546461073558) (lf 855784546461073558)) (lf 1053962173398221003) (lf 1062975421309026468))) (node (node (node (lf 1105927) (lf 139104127639757) (lf 1105927) (lf 1105927)) (node (lf 125906229502117) (lf 3539273) (lf 125906229502117) (lf 125906229502117)) (node (lf 35738221977629) (lf 109964048269376) (lf 35738221977629) (lf 35738221977629)) (lf 5839052823)) (node (node (lf 12013707411) (lf 1040471) (lf 12013707411) (lf 12013707411)) (node (lf 3288703013) (lf 3539325) (lf 3288703013) (lf 3288703013)) (node (lf 35738356260913) (lf 139654620758136) (lf 35738356260913) (lf 35738356260913)) (lf 122060556427418)) (node (node (lf 101715094462613) (lf 70926621089857) (lf 101715094462613) (lf 101715094462613)) (node (lf 12550840499) (lf 12885426183) (lf 12550840499) (lf 12550840499)) (lf 8412670170696942895236) (lf 53332555735073)) (node (node (lf 6375858207) (lf 3211543) (lf 6375858207) (lf 6375858207)) (node (lf 66524279119913) (lf 116558433779736) (lf 66524279119913) (lf 66524279119913)) (lf 14832738501) (lf 1974473))) (node (node (node (lf 7379382255801213173892) (lf 62129856929839) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11745419427) (lf 3277149) (lf 11745419427) (lf 11745419427)) (node (lf 106115557138589) (lf 128656283091016) (lf 106115557138589) (lf 106115557138589)) (lf 53332287348809)) (node (node (lf 117108257235091) (lf 1711438235534458940) (lf 117108257235091) (lf 117108257235091)) (node (lf 15906349229) (lf 10200743941) (lf 15906349229) (lf 15906349229)) (lf 106115691389089) (lf 139103322218715)) (node (node (lf 32437539397651) (lf 141304224686305) (lf 32437539397651) (lf 32437539397651)) (node (lf 101716973740181) (lf 16107044871) (lf 101716973740181) (lf 101716973740181)) (lf 14430101703) (lf 141302345474209)) (node (node (lf 35736342732825) (lf 3162407) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115288703145) (lf 117659019165736) (lf 106115288703145) (lf 106115288703145)) (lf 16040730831) (lf 61030211084331))) (node (node (node (lf 918828892453732484) (lf 16040943823) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 12416524455) (lf 3359083) (lf 12416524455) (lf 12416524455)) (node (lf 69823350956091) (lf 125358687682646) (lf 69823350956091) (lf 69823350956091)) (lf 123709622509781)) (node (node (lf 47830836387863) (lf 8523735135) (lf 47830836387863) (lf 47830836387863)) (node (lf 11745452199) (lf 14362001413) (lf 11745452199) (lf 11745452199)) (lf 4765294659) (lf 9298154428528259072156)) (node (node (lf 981886983952621714) (lf 3219847) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 34638307581975) (lf 12482723857) (lf 34638307581975) (lf 34638307581975)) (lf 7969930299079227113608) (lf 15772442787)) (node (node (lf 8264866511433774596240) (lf 3309873) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 34638710399019) (lf 123157382692916) (lf 34638710399019) (lf 34638710399019)) (lf 101553901350691461298487312) (lf 129207851638955)))) (node (node (node (node (lf 1597587) (lf 68726792429645) (lf 1597587) (lf 1597587)) (node (lf 29140078370853) (lf 3506497) (lf 29140078370853) (lf 29140078370853)) (node (lf 855786745484361882) (lf 105565599039546) (lf 855786745484361882) (lf 855786745484361882)) (lf 119311307415701)) (node (node (lf 663569) (lf 16175194349) (lf 663569) (lf 663569)) (node (lf 129204361715875) (lf 3449251) (lf 129204361715875) (lf 129204361715875)) (node (lf 140200551866551) (lf 131956697071716) (lf 140200551866551) (lf 140200551866551)) (lf 9150593986187843240136)) (node (node (lf 31338296188951) (lf 70927023808609) (lf 31338296188951) (lf 31338296188951)) (node (lf 132503030849709) (lf 1105937) (lf 132503030849709) (lf 132503030849709)) (lf 97926681115943859833552900) (lf 122610245099679)) (node (node (lf 14832345237) (lf 3162383) (lf 14832345237) (lf 14832345237)) (node (lf 31339772813337) (lf 16643981329) (lf 31339772813337) (lf 31339772813337)) (lf 5436448837) (lf 1958087))) (node (node (node (lf 581639) (lf 139104396091565) (lf 581639) (lf 581639)) (node (lf 8412526040113556504708) (lf 3539279) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 68723570810909) (lf 123158187999296) (lf 68723570810909) (lf 68723570810909)) (lf 119311441649815)) (node (node (lf 801725406134829203) (lf 8658034777) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 7315234853) (lf 3441023) (lf 7315234853) (lf 7315234853)) (lf 70922862567457) (lf 1810525)) (node (node (lf 88520954912905) (lf 141304359002353) (lf 88520954912905) (lf 88520954912905)) (node (lf 12282388643) (lf 14227767303) (lf 12282388643) (lf 12282388643)) (lf 47833655337027) (lf 106390194929471084095537184)) (node (node (lf 14966595743) (lf 3424537) (lf 14966595743) (lf 14966595743)) (node (lf 66524816023577) (lf 125354526933016) (lf 66524816023577) (lf 66524816023577)) (lf 1695823) (lf 1646761))) (node (node (node (lf 630801) (lf 69826438324271) (lf 630801) (lf 630801)) (node (lf 1384489) (lf 3408225) (lf 1384489) (lf 1384489)) (node (lf 139100905971885) (lf 139651399532616) (lf 139100905971885) (lf 139100905971885)) (lf 48934106505241)) (node (node (lf 99516339658901) (lf 141304224653533) (lf 99516339658901) (lf 99516339658901)) (node (lf 3288719399) (lf 12080021509) (lf 3288719399) (lf 3288719399)) (lf 106115557171361) (lf 121510733455517)) (node (node (lf 102815008792731) (lf 141303956250817) (lf 102815008792731) (lf 102815008792731)) (node (lf 103916265447589) (lf 16912449543) (lf 103916265447589) (lf 103916265447589)) (lf 12101460473106039095364) (lf 9445746397716005191840)) (node (node (lf 87045020344130017658339344) (lf 3309863) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 136901614280873) (lf 128654135607336) (lf 136901614280873) (lf 136901614280873)) (lf 14966972615) (lf 13355938164705535279146))) (node (node (node (lf 385055) (lf 17114718415) (lf 385055) (lf 385055)) (node (lf 11342749833) (lf 3506539) (lf 11342749833) (lf 11342749833)) (node (lf 69823350956063) (lf 138552827412566) (lf 69823350956063) (lf 69823350956063)) (lf 123709622509769)) (node (node (lf 84023517546408279781031942) (lf 14093889002892771967038) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16040452263) (lf 15033171973) (lf 16040452263) (lf 16040452263)) (lf 15235326147) (lf 69825498701911)) (node (node (lf 4093878299) (lf 3285391) (lf 4093878299) (lf 4093878299)) (node (lf 101717107957927) (lf 13422362641) (lf 101717107957927) (lf 101717107957927)) (lf 113813212455107) (lf 195720318328868)) (node (node (lf 2885984291) (lf 3473717) (lf 2885984291) (lf 2885984291)) (node (lf 1414163272302936090) (lf 136351522422836) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 132505178579145) (lf 1062978719843958954))))) (node (node (node (node (node (lf 286725) (lf 62129722712141) (lf 286725) (lf 286725)) (node (lf 15235063971) (lf 3359035) (lf 15235063971) (lf 15235063971)) (node (lf 103916399648939) (lf 109963377180726) (lf 103916399648939) (lf 103916399648939)) (lf 8855446076609906966672)) (node (node (lf 1302663) (lf 62129856946257) (lf 1302663) (lf 1302663)) (node (lf 58827831877675) (lf 3285391) (lf 58827831877675) (lf 58827831877675)) (node (lf 106115691405495) (lf 16107913328) (lf 106115691405495) (lf 106115691405495)) (lf 136903762043033)) (node (node (lf 118209782161559) (lf 140754603065566) (lf 118209782161559) (lf 118209782161559)) (node (lf 62125695688745) (lf 15704563818) (lf 62125695688745) (lf 62125695688745)) (lf 1613893) (lf 123710025195735)) (node (node (lf 4093878293) (lf 3514795) (lf 4093878293) (lf 4093878293)) (node (lf 105015642841239) (lf 14362484822) (lf 105015642841239) (lf 105015642841239)) (lf 129207314784459) (lf 15369789637))) (node (node (node (lf 172037) (lf 132507057873125) (lf 172037) (lf 172037)) (node (lf 88255274378863047984037892) (lf 3162439) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 68723839311931) (lf 123157785346106) (lf 68723839311931) (lf 68723839311931)) (lf 118761551593620)) (node (node (lf 1204243) (lf 17248952497) (lf 1204243) (lf 1204243)) (node (lf 1053944579064430763) (lf 3219847) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 7084410014100092207262) (lf 136355146301546) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 9150593986187708924056)) (node (node (lf 84626873552489231146975240) (lf 70926889590897) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 132504104607913) (lf 11275395112) (lf 132504104607913) (lf 132504104607913)) (lf 125907840311491) (lf 8265145767599913156766)) (node (node (lf 2214846487) (lf 3326223) (lf 2214846487) (lf 2214846487)) (node (lf 31339772715033) (lf 17046839422) (lf 31339772715033) (lf 31339772715033)) (lf 14027432139) (lf 16040648871))) (node (node (node (lf 1122313) (lf 8855504637150434525356) (lf 1122313) (lf 1122313)) (node (lf 10846928735012479320070) (lf 3424597) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 139101174472891) (lf 138551351017536) (lf 139101174472891) (lf 139101174472891)) (lf 999917878962077846)) (node (node (lf 29139004497941) (lf 17249018041) (lf 29139004497941) (lf 29139004497941)) (node (lf 12684992683) (lf 1105925) (lf 12684992683) (lf 12684992683)) (lf 96718788228421268288241696) (lf 68725987057693)) (node (node (lf 6789122479188201341064) (lf 141304358969537) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1482805) (lf 1785991) (lf 1482805) (lf 1482805)) (lf 13490512067) (lf 123710025212113)) (node (node (lf 14966579351) (lf 3195163) (lf 14966579351) (lf 14966579351)) (node (lf 136901614297269) (lf 139648178307096) (lf 136901614297269) (lf 136901614297269)) (lf 6375989319) (lf 15369576617))) (node (node (node (lf 1679505) (lf 132507192090799) (lf 1679505) (lf 1679505)) (node (lf 89462576903014139050622984) (lf 3539297) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 9298023808194401632412) (lf 128657088397396) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 66526426865737)) (node (node (lf 7822122132367603810436) (lf 140754468831420) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4228243495) (lf 12483338298) (lf 4228243495) (lf 4228243495)) (lf 7121298999747529801888) (lf 123709890928797)) (node (node (lf 102815008776339) (lf 9482770506747171569856) (lf 102815008776339) (lf 102815008776339)) (node (lf 846777897163571364) (lf 10201735192) (lf 846777897163571364) (lf 846777897163571364)) (lf 119310502125765) (lf 15772459235)) (node (node (lf 123705863954585) (lf 3522857) (lf 123705863954585) (lf 123705863954585)) (node (lf 136901614182553) (lf 100067638165556) (lf 136901614182553) (lf 136901614182553)) (lf 53331750412361) (lf 131407546245291)))) (node (node (node (node (lf 1204357) (lf 59930565189677) (lf 1204357) (lf 1204357)) (node (lf 12013887651) (lf 3309885) (lf 12013887651) (lf 12013887651)) (node (lf 105015911276699) (lf 123157516910646) (lf 105015911276699) (lf 105015911276699)) (lf 51132995510293)) (node (node (lf 1695903) (lf 62129722499121) (lf 1695903) (lf 1695903)) (node (lf 10994736874783114616866) (lf 3457393) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 106115691372719) (lf 125359358771296) (lf 106115691372719) (lf 106115691372719)) (lf 136903762026697)) (node (node (lf 118209782210711) (lf 140203706269886) (lf 118209782210711) (lf 118209782210711)) (node (lf 62126769446957) (lf 16644087928) (lf 62126769446957) (lf 62126769446957)) (lf 55530505150531) (lf 123710025162959)) (node (node (lf 10537361557) (lf 3227913) (lf 10537361557) (lf 10537361557)) (node (lf 855785096552530070) (lf 15033573472) (lf 855785096552530070) (lf 855785096552530070)) (lf 129207314768067) (lf 15906676901))) (node (node (node (lf 1220741) (lf 139104127639781) (lf 1220741) (lf 1220741)) (node (lf 125906229436579) (lf 3424585) (lf 125906229436579) (lf 125906229436579)) (node (lf 68723570860077) (lf 136351925076026) (lf 68723570860077) (lf 68723570860077)) (lf 5973401623)) (node (node (lf 1234000593027235859) (lf 1040505) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 3288703019) (lf 3441021) (lf 3288703019) (lf 3288703019)) (node (lf 9371810785588483047582) (lf 138554572243056) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 122610245001371)) (node (node (lf 84628054252200188107194376) (lf 70926889525313) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8855301943827497287824) (lf 12214919222) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 125908377247941) (lf 1843297)) (node (node (lf 6375596059) (lf 3227925) (lf 6375596059) (lf 6375596059)) (node (lf 35737953542169) (lf 102264782405656) (lf 35737953542169) (lf 35737953542169)) (lf 14027432133) (lf 1876169))) (node (node (node (lf 79791760605864921497911300) (lf 1957999) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11745435815) (lf 3359063) (lf 11745435815) (lf 11745435815)) (node (lf 139100906021037) (lf 14631370824) (lf 139100906021037) (lf 139100906021037)) (lf 48934106603593)) (node (node (lf 83418980732527781374738436) (lf 2072701) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 15906250925) (lf 1187845) (lf 15906250925) (lf 15906250925)) (lf 106115691421881) (lf 12839492372788570325020)) (node (node (lf 7969822190145161576584) (lf 141304224751857) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1387141674136010772) (lf 15301927012) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 118211393151171) (lf 123710025179297)) (node (node (lf 35736342749209) (lf 3391779) (lf 35736342749209) (lf 35736342749209)) (node (lf 101717107875993) (lf 105564391079976) (lf 101717107875993) (lf 101717107875993)) (lf 14027448523) (lf 16711753897))) (node (node (node (lf 1417373) (lf 140203907735759) (lf 1417373) (lf 1417373)) (node (lf 10920724719606218129416) (lf 3457381) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 35738356244535) (lf 139652204838996) (lf 35738356244535) (lf 35738356244535)) (lf 53332287234073)) (node (node (lf 1237015) (lf 2089087) (lf 1237015) (lf 1237015)) (node (lf 11879702695) (lf 13422862408) (lf 11879702695) (lf 11879702695)) (lf 9445602264933327044768) (lf 139103053717661)) (node (node (lf 837756402579759250) (lf 3162371) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 846777897163456660) (lf 12080783412) (lf 846777897163456660) (lf 846777897163456660)) (lf 14027399365) (lf 1859779)) (node (node (lf 123708011454621) (lf 3457325) (lf 123708011454621) (lf 123708011454621)) (node (lf 9150449853405433495704) (lf 116560312827956) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 62128917192781) (lf 131407411962059)))) (node (node (node (node (lf 1335431) (lf 62129722662957) (lf 1335431) (lf 1335431)) (node (lf 29139809902627) (lf 3408193) (lf 29139809902627) (lf 29139809902627)) (node (lf 855787295844221082) (lf 136351656640566) (lf 855787295844221082) (lf 855787295844221082)) (lf 12544200349672429617172)) (node (node (lf 139273) (lf 111225898279995991998988336) (lf 139273) (lf 139273)) (node (lf 129204227498147) (lf 3252619) (lf 129204227498147) (lf 129204227498147)) (node (lf 140200686117023) (lf 138553498501216) (lf 140200686117023) (lf 140200686117023)) (lf 123709622395033)) (node (node (lf 7896026205551422750854) (lf 70927023841377) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 91882494649641645491191824) (lf 17046741118) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 55531042054213) (lf 140202833862815)) (node (node (lf 12684894365) (lf 3260685) (lf 12684894365) (lf 12684894365)) (node (lf 1515577) (lf 15704662122) (lf 1515577) (lf 1515577)) (lf 1679437) (lf 1958115))) (node (node (node (lf 73735) (lf 139104127639725) (lf 73735) (lf 73735)) (node (lf 6641602578041397330052) (lf 3162443) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 68723839311925) (lf 116561118134336) (lf 68723839311925) (lf 68723839311925)) (lf 12617996333166656798742)) (node (node (lf 10403111059) (lf 1040439) (lf 10403111059) (lf 10403111059)) (node (lf 4094042157) (lf 3359103) (lf 4094042157) (lf 4094042157)) (node (lf 35738356162593) (lf 139654889193596) (lf 35738356162593) (lf 35738356162593)) (lf 999920078253801626)) (node (node (lf 119307280507029) (lf 70926620958785) (lf 119307280507029) (lf 119307280507029)) (node (lf 12148170915) (lf 12886007872) (lf 12148170915) (lf 12148170915)) (lf 8412670172895966150788) (lf 70925010214945)) (node (node (lf 10805829787) (lf 3227927) (lf 10805829787) (lf 10805829787)) (node (lf 66524279119897) (lf 117657945423896) (lf 66524279119897) (lf 66524279119897)) (lf 15906480325) (lf 1974441))) (node (node (node (lf 7379454313395251101828) (lf 69826572574799) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 12282290339) (lf 3318163) (lf 12282290339) (lf 12282290339)) (node (lf 139101174472885) (lf 131954818023496) (lf 139101174472885) (lf 139101174472885)) (lf 66526963769431)) (node (node (lf 99516339626131) (lf 1711438235534327868) (lf 99516339626131) (lf 99516339626131)) (node (lf 8707709976289488486564) (lf 10201636888) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 141300197744825) (lf 123709890977949)) (node (node (lf 32437673615379) (lf 141304224686273) (lf 32437673615379) (lf 32437673615379)) (node (lf 103915996995749) (lf 16107233392) (lf 103915996995749) (lf 103915996995749)) (lf 7896134315035445444742) (lf 141302345441441)) (node (node (lf 53328528777241) (lf 3211559) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115288703129) (lf 14631108648) (lf 106115288703129) (lf 106115288703129)) (lf 13893198023) (lf 1630363545496281162))) (node (node (node (lf 253969) (lf 16040943791) (lf 253969) (lf 253969)) (node (lf 11342766217) (lf 3391851) (lf 11342766217) (lf 11342766217)) (node (lf 35738356211759) (lf 128657222615126) (lf 35738356211759) (lf 35738356211759)) (lf 119311441764553)) (node (node (lf 47832447000599) (lf 8523735103) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819226795) (lf 14362386518) (lf 12819226795) (lf 12819226795)) (lf 5033730115) (lf 9298167940976408625308)) (node (node (lf 1286173) (lf 3227907) (lf 1286173) (lf 1286173)) (node (lf 3691307031) (lf 12483436602) (lf 3691307031) (lf 3691307031)) (lf 1663051) (lf 1876069)) (node (node (lf 8265006124671624773776) (lf 3375413) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 11584834534455803985946) (lf 125356405981236) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 123709085573325) (lf 1071986469458690250)))) (node (node (node (node (lf 1597603) (lf 68726792429613) (lf 1597603) (lf 1597603)) (node (lf 55528357437477) (lf 3522881) (lf 55528357437477) (lf 55528357437477)) (node (lf 1548349) (lf 109963645616186) (lf 1548349) (lf 1548349)) (lf 121510330671253)) (node (node (lf 1187977) (lf 17248952559) (lf 1187977) (lf 1187977)) (node (lf 129205167055019) (lf 3473785) (lf 129205167055019) (lf 129205167055019)) (node (lf 140200551866543) (lf 136354743648356) (lf 140200551866543) (lf 140200551866543)) (lf 8265118743802991411352)) (node (node (lf 48930482233367) (lf 70927023808577) (lf 48930482233367) (lf 48930482233367)) (node (lf 106114751783081) (lf 1187975) (lf 106114751783081) (lf 106114751783081)) (lf 112713432342723) (lf 140202699612367)) (node (node (lf 14832607389) (lf 3211535) (lf 14832607389) (lf 14832607389)) (node (lf 66524279136309) (lf 16644186232) (lf 66524279136309) (lf 66524279136309)) (lf 6241787981) (lf 1958055))) (node (node (node (lf 1122439) (lf 139104127590605) (lf 1122439) (lf 1122439)) (node (lf 8412526040113757855876) (lf 3211601) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 95509714830349899919622172) (lf 125357211287616) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 122609976533143)) (node (node (lf 1220629) (lf 8658034745) (lf 1220629) (lf 1220629)) (node (lf 7315365933) (lf 3473791) (lf 7315365933) (lf 7315365933)) (lf 35737953509409) (lf 53332555767885)) (node (node (lf 101715631349909) (lf 141304359002337) (lf 101715631349909) (lf 101715631349909)) (node (lf 12282388627) (lf 14228185172) (lf 12282388627) (lf 12282388627)) (lf 47834058006599) (lf 106390194929471084095471648)) (node (node (lf 10671579287) (lf 3473689) (lf 10671579287) (lf 10671579287)) (node (lf 66524279021593) (lf 128653061865496) (lf 66524279021593) (lf 66524279021593)) (lf 5436465227) (lf 16712081637))) (node (node (node (lf 237573) (lf 13503584176538449985582) (lf 237573) (lf 237573)) (node (lf 26940786663461) (lf 3440993) (lf 26940786663461) (lf 26940786663461)) (node (lf 139100905971869) (lf 117661971955796) (lf 139100905971869) (lf 139100905971869)) (lf 66526426882073)) (node (node (lf 117108525703317) (lf 141304224653501) (lf 117108525703317) (lf 117108525703317)) (node (lf 7449485359) (lf 12080685108) (lf 7449485359) (lf 7449485359)) (lf 141300197728441) (lf 139103053766861)) (node (node (lf 120407194837147) (lf 141303956119745) (lf 120407194837147) (lf 120407194837147)) (node (lf 103916265447573) (lf 16912539772) (lf 103916265447573) (lf 103916265447573)) (lf 99135164195684672269221896) (lf 9445746397716005126304)) (node (node (lf 87046200935750735069642768) (lf 3408169) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 136901614280857) (lf 131952670539816) (lf 136901614280857) (lf 136901614280857)) (lf 16040714439) (lf 1630362445917274154))) (node (node (node (lf 9961593105864873607174) (lf 17114718383) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 12416589993) (lf 3539307) (lf 12416589993) (lf 12416589993)) (node (lf 69823216705591) (lf 139652339056726) (lf 69823216705591) (lf 69823216705591)) (lf 136904298930391)) (node (node (lf 100615582834835) (lf 141304358887647) (lf 100615582834835) (lf 100615582834835)) (node (lf 16040583343) (lf 15033475168) (lf 16040583343) (lf 16040583343)) (lf 13624729795) (lf 53332690001951)) (node (node (lf 6241361947) (lf 3350935) (lf 6241361947) (lf 6241361947)) (node (lf 101717107957911) (lf 13422960712) (lf 101717107957911) (lf 101717107957911)) (lf 120410416455883) (lf 195719848296484)) (node (node (lf 1306066984232058915) (lf 3506485) (lf 1306066984232058915) (lf 1306066984232058915)) (node (lf 1414164371814563866) (lf 138550545711156) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 132506252353741) (lf 1071985919098699946))))) (node (node (node (node (node (lf 286739) (lf 62129722712109) (lf 286739) (lf 286739)) (node (lf 11476983971) (lf 3391803) (lf 11476983971) (lf 11476983971)) (node (lf 103916399648923) (lf 116560447045686) (lf 103916399648923) (lf 103916399648923)) (lf 8855446076609906933904)) (node (node (lf 1433735) (lf 62129856946225) (lf 1433735) (lf 1433735)) (node (lf 58827831894059) (lf 3375473) (lf 58827831894059) (lf 58827831894059)) (node (lf 106115691405487) (lf 16644784248) (lf 106115691405487) (lf 106115691405487)) (lf 123709622493385)) (node (node (lf 100615985488019) (lf 140754603065534) (lf 100615985488019) (lf 100615985488019)) (node (lf 62126769446959) (lf 16107044869) (lf 62126769446959) (lf 62126769446959)) (lf 46734143692867) (lf 123710025195727)) (node (node (lf 6241361941) (lf 3547567) (lf 6241361941) (lf 6241361941)) (node (lf 100617327796375) (lf 1785873) (lf 100617327796375) (lf 100617327796375)) (lf 120410416439491) (lf 130307497681093))) (node (node (node (lf 303109) (lf 139104396091627) (lf 303109) (lf 303109)) (node (lf 99517145063587) (lf 3211591) (lf 99517145063587) (lf 99517145063587)) (node (lf 33539064504365) (lf 125356808634426) (lf 33539064504365) (lf 33539064504365)) (lf 120960574849172)) (node (node (lf 1543675923) (lf 9445818464107209818288) (lf 1543675923) (lf 1543675923)) (node (lf 1053944578930204834) (lf 3375485) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 9371810785588751548590) (lf 138554169589866) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 122610379350219)) (node (node (lf 84628054252200188107210772) (lf 70926889590881) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 7084346957107568115856) (lf 12080021511) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 125908377182403) (lf 9371954918371161129118)) (node (node (lf 4228128799) (lf 3391763) (lf 4228128799) (lf 4228128799)) (node (lf 66524279136297) (lf 92369177608216) (lf 66524279136297) (lf 66524279136297)) (lf 13758980293) (lf 130857051930790))) (node (node (node (lf 40134926082057) (lf 9298240007368015970476) (lf 40134926082057) (lf 40134926082057)) (node (lf 100616656707747) (lf 3473749) (lf 100616656707747) (lf 100616656707747)) (node (lf 103916399665325) (lf 139650862661696) (lf 103916399665325) (lf 103916399665325)) (lf 122060220711062)) (node (node (lf 46731190542357) (lf 141303956054201) (lf 46731190542357) (lf 46731190542357)) (node (lf 15906218155) (lf 1089543) (lf 15906218155) (lf 15906218155)) (lf 96718788228421268288176160) (lf 68725718556749)) (node (node (lf 7969714099905612644488) (lf 141304358904033) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1387141674337476644) (lf 15033171975) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 118211393167559) (lf 141302345490653)) (node (node (lf 14966841503) (lf 3277083) (lf 14966841503) (lf 14966841503)) (node (lf 106115288719529) (lf 98967321215016) (lf 106115288719529) (lf 106115288719529)) (lf 7449731143) (lf 16712081609))) (node (node (node (lf 1286277) (lf 17114734831) (lf 1286277) (lf 1286277)) (node (lf 10920724719606218145828) (lf 3375461) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 9298010295745849426076) (lf 131955623329876) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 48933972287513)) (node (node (lf 7822230218758660702340) (lf 140754468700348) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 7449468967) (lf 12885426181) (lf 7449468967) (lf 7449468967)) (lf 9445602264933595545776) (lf 139103322218701)) (node (node (lf 120407194820755) (lf 9482770506746634698944) (lf 120407194820755) (lf 120407194820755)) (node (lf 846777897163571348) (lf 11274616849) (lf 846777897163571348) (lf 846777897163571348)) (lf 13490512069) (lf 15369789635)) (node (node (lf 123708011454623) (lf 3162411) (lf 123708011454623) (lf 123708011454623)) (node (lf 7084382990303170461848) (lf 102266661453876) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 62128917192783) (lf 130307900334283)))) (node (node (node (node (lf 1335429) (lf 68726792478765) (lf 1335429) (lf 1335429)) (node (lf 15235113123) (lf 3244351) (lf 15235113123) (lf 15235113123)) (node (lf 105015911211163) (lf 125356540198966) (lf 105015911211163) (lf 105015911211163)) (lf 1531274456747122756)) (node (node (lf 1695919) (lf 13577380161132323242064) (lf 1695919) (lf 1695919)) (node (lf 102816082665643) (lf 3482023) (lf 102816082665643) (lf 102816082665643)) (node (lf 106115691372703) (lf 128657893703776) (lf 106115691372703) (lf 106115691372703)) (lf 119311307448473)) (node (node (lf 6715326495144419672198) (lf 2105473) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 62126769446953) (lf 16912449541) (lf 62126769446953) (lf 62126769446953)) (lf 55531042021443) (lf 140202833862871)) (node (node (lf 12684861595) (lf 3178765) (lf 12684861595) (lf 12684861595)) (node (lf 828762948696850582) (lf 15301640209) (lf 828762948696850582) (lf 828762948696850582)) (lf 981897982156300482) (lf 15369543845))) (node (node (node (lf 1351813) (lf 130307900350669) (lf 1351813) (lf 1351813)) (node (lf 99517413531813) (lf 3457353) (lf 99517413531813) (lf 99517413531813)) (node (lf 68723570860061) (lf 138550948364346) (lf 68723570860061) (lf 68723570860061)) (lf 52232641372183)) (node (node (lf 10134659219) (lf 991319) (lf 10134659219) (lf 10134659219)) (node (lf 3020251173) (lf 3473789) (lf 3020251173) (lf 3020251173)) (node (lf 9371806279240076607646) (lf 139654083887216) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 122060556427466)) (node (node (lf 88520954929301) (lf 70926889394241) (lf 88520954929301) (lf 88520954929301)) (node (lf 8855301943827363070096) (lf 12482723847) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 7822338331541218279556) (lf 53332690051153)) (node (node (lf 4228112407) (lf 3277077) (lf 4228112407) (lf 4228112407)) (node (lf 66524816023605) (lf 105563317338136) (lf 66524816023605) (lf 66524816023605)) (lf 14832771277) (lf 1876137))) (node (node (node (lf 110512261243017) (lf 69826572574827) (lf 110512261243017) (lf 110512261243017)) (node (lf 12282306727) (lf 3408215) (lf 12282306727) (lf 12282306727)) (node (lf 139100906021021) (lf 123158724870216) (lf 139100906021021) (lf 139100906021021)) (lf 66526426882133)) (node (node (lf 83418980840616371454885892) (lf 68726792364093) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12684992677) (lf 1089553) (lf 12684992677) (lf 12684992677)) (lf 141300197744829) (lf 123709890978005)) (node (node (lf 7969822190145161560200) (lf 141304224751841) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 11363464596172608667668) (lf 15704342535) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 13893165251) (lf 123710025113761)) (node (node (lf 53328528793625) (lf 3227941) (lf 53328528793625) (lf 53328528793625)) (node (lf 136901614297257) (lf 109962437656616) (lf 136901614297257) (lf 136901614297257)) (lf 14027448519) (lf 1117024664285675688))) (node (node (node (lf 1679517) (lf 140203907735727) (lf 1679517) (lf 1679517)) (node (lf 11342766245) (lf 3506533) (lf 11342766245) (lf 11342766245)) (node (lf 35738356244527) (lf 14631485526) (lf 35738356244527) (lf 35738356244527)) (lf 66526963769369)) (node (node (lf 30238247673875) (lf 8658083951) (lf 30238247673875) (lf 30238247673875)) (node (lf 12819243183) (lf 14227767301) (lf 12819243183) (lf 12819243183)) (lf 9445602263833815416992) (lf 8265136760400524181660)) (node (node (lf 981871590655615122) (lf 3187075) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1499191) (lf 12214255633) (lf 1499191) (lf 1499191)) (lf 14564270277) (lf 1859747)) (node (node (lf 123708011454617) (lf 3178801) (lf 123708011454617) (lf 123708011454617)) (node (lf 9150449853405299277976) (lf 117659824472116) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 62128917192777) (lf 131407411962027)))) (node (node (node (node (lf 1597575) (lf 68727060930637) (lf 1597575) (lf 1597575)) (node (lf 55528088969251) (lf 3440961) (lf 55528088969251) (lf 55528088969251)) (node (lf 855787295844155546) (lf 138550679928886) (lf 855787295844155546) (lf 855787295844155546)) (lf 121510599237829)) (node (node (lf 270353) (lf 13577380161132323012656) (lf 270353) (lf 270353)) (node (lf 129205167038635) (lf 3408249) (lf 129205167038635) (lf 129205167038635)) (node (lf 105015911309487) (lf 139653010145376) (lf 105015911309487) (lf 105015911309487)) (lf 136904298930329)) (node (node (lf 1253401) (lf 70927023841345) (lf 1253401) (lf 1253401)) (node (lf 97318524526761) (lf 139271) (lf 97318524526761) (lf 97318524526761)) (lf 55531042086981) (lf 122610245099727)) (node (node (lf 14832378013) (lf 3293453) (lf 14832378013) (lf 14832378013)) (node (lf 35737953558581) (lf 16107044881) (lf 35737953558581) (lf 35737953558581)) (lf 5167996997) (lf 1859783))) (node (node (node (lf 188423) (lf 139104396091621) (lf 188423) (lf 188423)) (node (lf 8412490009117514285188) (lf 3195211) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 68723839311917) (lf 117660629778496) (lf 68723839311917) (lf 68723839311917)) (lf 122610110881991)) (node (node (lf 12013723795) (lf 712759) (lf 12013723795) (lf 12013723795)) (node (lf 7315267629) (lf 3383707) (lf 7315267629) (lf 7315267629)) (lf 35738222010417) (lf 120960977551514)) (node (node (lf 119307817394327) (lf 70926084087873) (lf 119307817394327) (lf 119307817394327)) (node (lf 12148170899) (lf 13422362631) (lf 12148170899) (lf 12148170899)) (lf 8412670172896167501956) (lf 106390194929471084095537232)) (node (node (lf 10805829783) (lf 3277079) (lf 10805829783) (lf 10805829783)) (node (lf 35737953443865) (lf 14630977560) (lf 35737953443865) (lf 35737953443865)) (lf 15906611405) (lf 2040009))) (node (node (node (lf 237585) (lf 69826572574767) (lf 237585) (lf 237585)) (node (lf 12282355879) (lf 3342687) (lf 12282355879) (lf 12282355879)) (node (lf 139101174472877) (lf 136352864600136) (lf 139101174472877) (lf 139101174472877)) (lf 53332287348761)) (node (node (lf 117108525670547) (lf 1711436585126035516) (lf 117108525670547) (lf 117108525670547)) (node (lf 1433647) (lf 11274616837) (lf 1433647) (lf 1433647)) (lf 141300197744817) (lf 121510733455565)) (node (node (lf 10404224882845128286226) (lf 141304224555201) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 103915996995733) (lf 16643981319) (lf 103915996995733) (lf 103915996995733)) (lf 1646665) (lf 9445746397716005191888)) (node (node (lf 53330676293661) (lf 3227943) (lf 53330676293661) (lf 53330676293661)) (node (lf 136902151184565) (lf 123156577386536) (lf 136902151184565) (lf 136902151184565)) (lf 14966972619) (lf 1630363545496281130))) (node (node (node (lf 385041) (lf 140203773485263) (lf 385041) (lf 385041)) (node (lf 11879653541) (lf 3441003) (lf 11879653541) (lf 11879653541)) (node (lf 69823350956087) (lf 131955757547606) (lf 69823350956087) (lf 69823350956087)) (lf 136903762043093)) (node (node (lf 47830836371475) (lf 8523604031) (lf 47830836371475) (lf 47830836371475)) (node (lf 16040452267) (lf 1785861) (lf 16040452267) (lf 16040452267)) (lf 13356277955) (lf 1826911)) (node (node (lf 2214830107) (lf 3252619) (lf 2214830107) (lf 2214830107)) (node (lf 11437260579666835849238) (lf 12885426193) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 1486230763086635074) (lf 59930162274341)) (node (node (lf 1335331) (lf 3391797) (lf 1335331) (lf 1335331)) (node (lf 1414164371881812010) (lf 128654940913716) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 123709085573321) (lf 1071986469458690218)))) (node (node (node (node (lf 873787397950718084) (lf 110016382146554406048989228) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528894308389) (lf 3547567) (lf 55528894308389) (lf 55528894308389)) (node (lf 35738222026805) (lf 116560715481146) (lf 35738222026805) (lf 35738222026805)) (lf 120960776315076)) (node (node (lf 1319057) (lf 16175194289) (lf 1319057) (lf 1319057)) (node (lf 129205167022243) (lf 3506553) (lf 129205167022243) (lf 129205167022243)) (node (lf 140200551866527) (lf 138553766936676) (lf 140200551866527) (lf 140200551866527)) (lf 9150593986187843240088)) (node (node (lf 48932092846103) (lf 70927023743073) (lf 48932092846103) (lf 48932092846103)) (node (lf 132504104607919) (lf 10200743943) (lf 132504104607919) (lf 132504104607919)) (lf 117111478853827) (lf 140202699612319)) (node (node (lf 8117414157133615939732) (lf 3244303) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 35737953558569) (lf 16912449553) (lf 35737953558569) (lf 35737953558569)) (lf 6241755205) (lf 1630375))) (node (node (node (lf 1237127) (lf 139104127590573) (lf 1237127) (lf 1237127)) (node (lf 1368103) (lf 3342673) (lf 1368103) (lf 1368103)) (node (lf 106115557187765) (lf 128655746220096) (lf 106115557187765) (lf 106115557187765)) (lf 122060287959238)) (node (node (lf 29138736029715) (lf 8120901689) (lf 29138736029715) (lf 29138736029715)) (node (lf 90673421238059478307651620) (lf 3506559) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 70922862469153) (lf 68725987057749)) (node (node (lf 119307817394325) (lf 141304359002305) (lf 119307817394325) (lf 119307817394325)) (node (lf 12550824099) (lf 14362001415) (lf 12550824099) (lf 12550824099)) (lf 12027628456416746422278) (lf 106390194929471083827036192)) (node (node (lf 12819095707) (lf 3490073) (lf 12819095707) (lf 12819095707)) (node (lf 106115288719541) (lf 131951596797976) (lf 106115288719541) (lf 106115288719541)) (lf 5436465223) (lf 16175112361))) (node (node (node (lf 9887797121271134814212) (lf 16175194347) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 31339370061861) (lf 3473761) (lf 31339370061861) (lf 31339370061861)) (node (lf 7084401006900703232156) (lf 14631469140) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 53332287332425)) (node (node (lf 117110136316053) (lf 141304224522429) (lf 117110136316053) (lf 117110136316053)) (node (lf 3154468903) (lf 12214255621) (lf 3154468903) (lf 3154468903)) (lf 106115557105825) (lf 139103053766813)) (node (node (lf 102814874558611) (lf 141303419248833) (lf 102814874558611) (lf 102814874558611)) (node (lf 101716973625493) (lf 17046683655) (lf 101716973625493) (lf 101716973625493)) (lf 12101460469257547055112) (lf 9445746397715736690848)) (node (node (lf 87046201075363972919820304) (lf 3424553) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 106115288604825) (lf 136350717116456) (lf 106115288604825) (lf 106115288604825)) (lf 16040845519) (lf 1630363545428901930))) (node (node (node (lf 1302673) (lf 9372026984762365821102) (lf 1302673) (lf 1302673)) (node (lf 6789194545579406164104) (lf 3309933) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 69823216705583) (lf 15034171488) (lf 69823216705583) (lf 69823216705583)) (lf 123709622509721)) (node (node (lf 118207768879251) (lf 141304358887615) (lf 118207768879251) (lf 118207768879251)) (node (lf 8781505959783715651750) (lf 15301640197) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 15235342531) (lf 69825498701903)) (node (node (lf 2214830101) (lf 3416479) (lf 2214830101) (lf 2214830101)) (node (lf 105015777091735) (lf 14227767313) (lf 105015777091735) (lf 105015777091735)) (lf 129206509478091) (lf 1603340847750348836)) (node (node (lf 11208532131) (lf 3522869) (lf 11208532131) (lf 11208532131)) (node (lf 105016045559987) (lf 139650057355316) (lf 105016045559987) (lf 105016045559987)) (lf 132506252353737) (lf 1941613))))) (node (node (node (node (node (lf 548899) (lf 68726792478821) (lf 548899) (lf 548899)) (node (lf 12013854883) (lf 3440955) (lf 12013854883) (lf 12013854883)) (node (lf 103916399583387) (lf 117659958689846) (lf 103916399583387) (lf 103916399583387)) (lf 8855446076609772716176)) (node (node (lf 1695879) (lf 70926084202577) (lf 1695879) (lf 1695879)) (node (lf 58827831861283) (lf 3408241) (lf 58827831861283) (lf 58827831861283)) (node (lf 106115691405471) (lf 16913219708) (lf 106115691405471) (lf 106115691405471)) (lf 136904298930389)) (node (node (lf 118208171532435) (lf 140754602934462) (lf 118208171532435) (lf 118208171532435)) (node (lf 35737416605737) (lf 16107217008) (lf 35737416605737) (lf 35737416605737)) (lf 55530236715075) (lf 140202833862875)) (node (node (lf 6241624093) (lf 3383707) (lf 6241624093) (lf 6241624093)) (node (lf 105015642742935) (lf 1786001) (lf 105015642742935) (lf 105015642742935)) (lf 129206509461699) (lf 130307497681061))) (node (node (node (lf 565253) (lf 132507057873101) (lf 565253) (lf 565253)) (node (lf 99517413499043) (lf 3375433) (lf 99517413499043) (lf 99517413499043)) (node (lf 33539064504349) (lf 128655343566906) (lf 33539064504349) (lf 33539064504349)) (lf 990910679573102740)) (node (node (lf 1812111379) (lf 1859763) (lf 1812111379) (lf 1812111379)) (node (lf 1053944579064422562) (lf 3391869) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 9371810785588751548574) (lf 139653681234026) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 122610379350171)) (node (node (lf 84628054252196339615170568) (lf 70926889590849) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 8855234388183685070992) (lf 12080701492) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 117111747322053) (lf 9371954918370892693662)) (node (node (lf 6375612447) (lf 3424531) (lf 6375612447) (lf 6375612447)) (node (lf 66524279136281) (lf 98966247473176) (lf 66524279136281) (lf 66524279136281)) (lf 14832738507) (lf 1974501))) (node (node (node (lf 79790579942186610048679940) (lf 9298226494919463764140) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11342766243) (lf 3490133) (lf 11342766243) (lf 11342766243)) (node (lf 103916399665309) (lf 116561655005256) (lf 103916399665309) (lf 103916399665309)) (lf 1777753)) (node (node (lf 46732801155093) (lf 16711884985) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879686309) (lf 1106053) (lf 11879686309) (lf 11879686309)) (lf 96718788228421268019740704) (lf 68725718556701)) (node (node (lf 7969822190145161576596) (lf 141304358904001) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1387141674337476628) (lf 15033491552) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 13893181639) (lf 123710025179345)) (node (node (lf 8191210140627843104918) (lf 3211553) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115288719513) (lf 100066832859176) (lf 106115288719513) (lf 106115288719513)) (lf 7449862223) (lf 16712081577))) (node (node (node (lf 1417349) (lf 16175194319) (lf 1417349) (lf 1417349)) (node (lf 10920724715757726105608) (lf 3391845) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 9298023808193998979228) (lf 136353669906516) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 66526426865689)) (node (node (lf 7822230220957683957892) (lf 139104060407996) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7449600047) (lf 12885991488) (lf 7449600047) (lf 7449600047)) (lf 9445602264933595545760) (lf 139103322218653)) (node (node (lf 120409073901723) (lf 9482770504547611443392) (lf 120409073901723) (lf 120409073901723)) (node (lf 828761849185206420) (lf 11275477032) (lf 828761849185206420) (lf 828761849185206420)) (lf 14564270279) (lf 15369789603)) (node (node (lf 106113677893785) (lf 3195179) (lf 106113677893785) (lf 106113677893785)) (node (lf 9150449853405433594024) (lf 105565196386356) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 53331750395977) (lf 130307900334251)))) (node (node (node (node (lf 1597573) (lf 68727060930661) (lf 1597573) (lf 1597573)) (node (lf 8338730055520019054755) (lf 3350935) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 102816351084699) (lf 128655075131446) (lf 102816351084699) (lf 102816351084699)) (lf 1531274456747122708)) (node (node (lf 927837191354318982) (lf 13577380161132323242032) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129204361732267) (lf 3506545) (lf 129204361732267) (lf 129204361732267)) (node (lf 140200686117047) (lf 131956428636256) (lf 140200686117047) (lf 140200686117047)) (lf 136903762026649)) (node (node (lf 7895918115861830975622) (lf 70927023841401) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 91880723694654925561987088) (lf 16912523388) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 46734412161093) (lf 123710025162911)) (node (node (lf 14832345243) (lf 3195149) (lf 14832345243) (lf 14832345243)) (node (lf 855785096552431766) (lf 15302008932) (lf 855785096552431766) (lf 855785096552431766)) (lf 1053955576194228418) (lf 130307497435301))) (node (node (node (lf 1613957) (lf 130307900350637) (lf 1613957) (lf 1613957)) (node (lf 125906229469349) (lf 3490121) (lf 125906229469349) (lf 125906229469349)) (node (lf 35738221977645) (lf 139650460008506) (lf 35738221977645) (lf 35738221977645)) (lf 6376054807)) (node (node (lf 10403094675) (lf 991287) (lf 10403094675) (lf 10403094675)) (node (lf 7315234859) (lf 3506557) (lf 7315234859) (lf 7315234859)) (node (lf 1581121) (lf 138555109113976) (lf 1581121) (lf 1581121)) (lf 999920078253801626)) (node (node (lf 84122774184073) (lf 70926621089889) (lf 84122774184073) (lf 84122774184073)) (node (lf 12282405043) (lf 12483354682) (lf 12282405043) (lf 12282405043)) (lf 8412634141899923931268) (lf 70925010313297)) (node (node (lf 6375596055) (lf 3162391) (lf 6375596055) (lf 6375596055)) (node (lf 31339638497305) (lf 109961363914776) (lf 31339638497305) (lf 31339638497305)) (lf 15906513101) (lf 2040049))) (node (node (node (lf 6198790635083801870468) (lf 62129856929871) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 100617059360931) (lf 3424599) (lf 100617059360931) (lf 100617059360931)) (node (lf 106115557138605) (lf 125357748158536) (lf 106115557138605) (lf 106115557138605)) (lf 48934106603545)) (node (node (lf 99516071190675) (lf 1711438235534458972) (lf 99516071190675) (lf 99516071190675)) (node (lf 15906218149) (lf 1187973) (lf 15906218149) (lf 15906218149)) (lf 106115691389105) (lf 123709890977997)) (node (node (lf 1269787) (lf 141304224751809) (lf 1269787) (lf 1269787)) (node (lf 103916265447603) (lf 15704580202) (lf 103916265447603) (lf 103916265447603)) (lf 14430036163) (lf 141302345474265)) (node (node (lf 53330676293663) (lf 3309861) (lf 53330676293663) (lf 53330676293663)) (node (lf 136901614297241) (lf 116559507521576) (lf 136901614297241) (lf 136901614297241)) (lf 14966989007) (lf 1925227))) (node (node (node (lf 1679533) (lf 17114718443) (lf 1679533) (lf 1679533)) (node (lf 11879653543) (lf 3539301) (lf 11879653543) (lf 11879653543)) (node (lf 35738356244511) (lf 123159664394326) (lf 35738356244511) (lf 35738356244511)) (lf 66526426767385)) (node (node (lf 47830433718291) (lf 8658083935) (lf 47830433718291) (lf 47830433718291)) (node (lf 16040468655) (lf 14228168788) (lf 16040468655) (lf 16040468655)) (lf 1597507) (lf 9298167940976811278492)) (node (node (lf 981886983952629915) (lf 3195139) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 3825655831) (lf 12215001142) (lf 3825655831) (lf 3825655831)) (lf 13490495625) (lf 15772442819)) (node (node (lf 7084274890716363292816) (lf 3211569) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 1531963) (lf 14631206964) (lf 1531963) (lf 1531963)) (lf 101553901283135817486237712) (lf 131407411765419)))) (node (node (node (node (lf 1335443) (lf 68727060930605) (lf 1335443) (lf 1335443)) (node (lf 55528894275619) (lf 3473729) (lf 55528894275619) (lf 55528894275619)) (node (lf 846779546229620890) (lf 139650191573046) (lf 846779546229620890) (lf 846779546229620890)) (lf 121510599237781)) (node (node (lf 401425) (lf 13577380161132188794928) (lf 401425) (lf 401425)) (node (lf 102816082649251) (lf 3424633) (lf 102816082649251) (lf 102816082649251)) (node (lf 105015911309471) (lf 128658162139236) (lf 105015911309471) (lf 105015911309471)) (lf 136903761928345)) (node (node (lf 18143619768341) (lf 70927023808625) (lf 18143619768341) (lf 18143619768341)) (node (lf 106114751783085) (lf 1187847) (lf 106114751783085) (lf 106114751783085)) (lf 97926681079912863791333380) (lf 140202699612375)) (node (node (lf 12684861589) (lf 3326221) (lf 12684861589) (lf 12684861589)) (node (lf 31339772813353) (lf 16107315312) (lf 31339772813353) (lf 31339772813353)) (lf 6241755211) (lf 1859751))) (node (node (node (lf 319495) (lf 139104396091597) (lf 319495) (lf 319495)) (node (lf 8412526037914533249156) (lf 3440975) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 68723570810925) (lf 14631305280) (lf 68723570810925) (lf 68723570810925)) (lf 122610110881943)) (node (node (lf 12013756563) (lf 2039929) (lf 12013756563) (lf 12013756563)) (node (lf 4094009381) (lf 3408255) (lf 4094009381) (lf 4094009381)) (lf 35738221944865) (lf 122060489179290)) (node (node (lf 119309428007063) (lf 141304359002361) (lf 119309428007063) (lf 119309428007063)) (node (lf 12550856883) (lf 13422878792) (lf 12550856883) (lf 12550856883)) (lf 1630279) (lf 106389051217826615441096736)) (node (node (lf 12819112095) (lf 3408153) (lf 12819112095) (lf 12819112095)) (node (lf 66524816023593) (lf 123155503644696) (lf 66524816023593) (lf 66524816023593)) (lf 8707854109071898132676) (lf 2039977))) (node (node (node (lf 368657) (lf 69826438324303) (lf 368657) (lf 368657)) (node (lf 6715398561535624495238) (lf 3375457) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 139101174472861) (lf 138551887888456) (lf 139101174472861) (lf 139101174472861)) (lf 66526426882121)) (node (node (lf 117110136283283) (lf 14020102025498287898684) (lf 117110136283283) (lf 117110136283283)) (node (lf 3288719403) (lf 11275378728) (lf 3288719403) (lf 3288719403)) (lf 141300197744801) (lf 139103053766869)) (node (node (lf 1270031589472165906) (lf 141303956250849) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 99517816152213) (lf 16644104312) (lf 99517816152213) (lf 99517816152213)) (lf 44535120437257) (lf 8302034753247350751392)) (node (node (lf 53330676293657) (lf 3260711) (lf 53330676293657) (lf 53330676293657)) (node (lf 101716973658265) (lf 125355600674856) (lf 101716973658265) (lf 101716973658265)) (lf 16040714443) (lf 13355938164705535279146))) (node (node (node (lf 647185) (lf 140203773485231) (lf 647185) (lf 647185)) (node (lf 12416524453) (lf 3457387) (lf 12416524453) (lf 12416524453)) (node (lf 69823350956079) (lf 136353804124246) (lf 69823350956079) (lf 69823350956079)) (lf 119311441764505)) (node (node (lf 84022336846697872777953286) (lf 69826438225983) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12819226791) (lf 1785989) (lf 12819226791) (lf 12819226791)) (lf 13624713411) (lf 53332690001999)) (node (node (lf 1946378261) (lf 3260675) (lf 1946378261) (lf 1946378261)) (node (lf 105015777091763) (lf 12886089792) (lf 105015777091763) (lf 105015777091763)) (lf 1486246156249423938) (lf 195720318328900)) (node (node (lf 2617548835) (lf 3424565) (lf 2617548835) (lf 2617548835)) (node (lf 1414164371881811994) (lf 131953475846196) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 132506252353743) (lf 1071986469458493610)))) (node (node (node (node (lf 1089541) (lf 110016824868412175078228012) (lf 1089541) (lf 1089541)) (node (lf 55528894341157) (lf 3227973) (lf 55528894341157) (lf 55528894341157)) (node (lf 35738222026797) (lf 117660227125306) (lf 35738222026797) (lf 35738222026797)) (lf 990910679573102740)) (node (node (lf 1450129) (lf 17248952557) (lf 1450129) (lf 1450129)) (node (lf 837765199746654370) (lf 3539321) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 140200551833775) (lf 139653278580836) (lf 140200551833775) (lf 140200551833775)) (lf 9150562459341049888920)) (node (node (lf 48930482233365) (lf 70927023743041) (lf 48930482233365) (lf 48930482233365)) (node (lf 106114751766697) (lf 10201653272) (lf 106114751766697) (lf 106114751766697)) (lf 125907571876035) (lf 140202699579599)) (node (node (lf 1302559) (lf 3260687) (lf 1302559) (lf 1302559)) (node (lf 35737953558553) (lf 16912621692) (lf 35737953558553) (lf 35737953558553)) (lf 7315497029) (lf 16040878247))) (node (node (node (lf 1368199) (lf 9298240007368016167116) (lf 1368199) (lf 1368199)) (node (lf 88858040197222780681601030) (lf 3375445) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 106115557187757) (lf 131954281152576) (lf 106115557187757) (lf 106115557187757)) (lf 122060287959190)) (node (node (lf 46730922074131) (lf 1693423836756377656) (lf 46730922074131) (lf 46730922074131)) (node (lf 11879686315) (lf 3539327) (lf 11879686315) (lf 11879686315)) (lf 96716463925156082222497824) (lf 53332555767837)) (node (node (lf 119309428007061) (lf 141304358969585) (lf 119309428007061) (lf 119309428007061)) (node (lf 12550824083) (lf 14362402902) (lf 12550824083) (lf 12550824083)) (lf 12027664485213765386246) (lf 106390194929469984315408416)) (node (node (lf 14966579355) (lf 3522841) (lf 14966579355) (lf 14966579355)) (node (lf 101717107974313) (lf 136349643374616) (lf 101717107974313) (lf 101717107974313)) (lf 6376005711) (lf 16711983305))) (node (node (node (lf 1286289) (lf 140203907735787) (lf 1286289) (lf 1286289)) (node (lf 26940786647049) (lf 3490145) (lf 26940786647049) (lf 26940786647049)) (node (lf 9298023808194401697964) (lf 123159530176596) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 66526963769429)) (node (node (lf 117110136348821) (lf 139104127525053) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228243499) (lf 12214902838) (lf 4228243499) (lf 4228243499)) (lf 141300197728417) (lf 123709890928845)) (node (node (lf 120407060603027) (lf 9482770506747171700960) (lf 120407060603027) (lf 120407060603027)) (node (lf 103915996881045) (lf 17046757502) (lf 103915996881045) (lf 103915996881045)) (lf 12101460473106039095304) (lf 9445746396616225063072)) (node (node (lf 106113677910173) (lf 3457321) (lf 106113677910173) (lf 106113677910173)) (node (lf 136902151184553) (lf 138549740404776) (lf 136902151184553) (lf 136902151184553)) (lf 8781650092566125297862) (lf 131407546245347))) (node (node (node (lf 1433745) (lf 1974385) (lf 1433745) (lf 1433745)) (node (lf 1400875) (lf 3342701) (lf 1400875) (lf 1400875)) (node (lf 69823216705567) (lf 15302606948) (lf 69823216705567) (lf 69823216705567)) (lf 136903762043081)) (node (node (lf 100615985504407) (lf 141304358756543) (lf 100615985504407) (lf 100615985504407)) (node (lf 1450033) (lf 15301910628) (lf 1450033) (lf 1450033)) (lf 15235375299) (lf 69825498701855)) (node (node (lf 4093911069) (lf 3449251) (lf 4093911069) (lf 4093911069)) (node (lf 101717107859607) (lf 14228267092) (lf 101717107859607) (lf 101717107859607)) (lf 120410282221763) (lf 1603340847750348836)) (node (node (lf 11476967587) (lf 3359031) (lf 11476967587) (lf 11476967587)) (node (lf 105016045559979) (lf 102266795671606) (lf 105016045559979) (lf 105016045559979)) (lf 8265082710607389065360) (lf 62129722712165))))))
set_option maxRecDepth 524288 in
private def p2474030 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x2ba26fdc97f152d270655089c09bf32a6450a4df78cce19b46facaed1b4a2be26cecadd073e098c0758023004204ac4db89bb12fa26045208a2d004e008c01088af0c222c2457686750c8214dc2a48d9c9be736ac57c4df18662104a6d5c70d120d35d648382dd8e2e2bd2131c0eb02320b746d580f31aea098a6f7c3370886104a131cae515ba07241318ded891e35ca6f5c0250042099c6b8c7b715a909be6ac856084c72b9456e814f004a008c01088ad16120f246e8838b071e2b6419b8d7115c237ac5868429069227d44fb897d12fe276c5558ded09d60bfc13782629bdb24344ac88d111a62c1435c880115ea2c042c586b49bd72b2c4a784e709d61154175826f0f5e0c9a6f4c453077a139a131c26315a9376e22484129bab0cdc1c54d759aea075c57c8dab01e62b7416e811b023203ac01280231baa2c246ed8b0d1bc6377c56c8de908660d326f4c025004227d44fd897d1306276c5238de115da1a1c46483cd04ce2b526efc027004a008c0108d450786377a6f1cde315f1379e4ef84c11bcb260450b4de3928235ca6f0c027004618426edcddb1ae5377e464868715da1844520897d13b63776133824d15a9376e4a68acb1586127c250808f1bb31c446ebc879120537564568daa9ba714ac0384d759b56075c57c8d751ae5374619783c30715373e21188d29b9b26044ef4d75915a35d45844dcb8e2a162435b4dc98a4218726e3c83d00e1371635e86129b8706a402d8001158211c423a815501f2270c55189b09b830f141c74dbf915e2c226dec865120936ee2a786449b6f1ba44704db1952a36be5548aa69a870fbc0e48acb004a008425781d71a862be41318db11b6e276c56c897d13ea358a6d5cdab16120b7408c8dae9b6f19ec1978d4507860e2c12a8db69b7319d44644db7895236d6387863e9b5f1edc6d78ad49b6727d44be89db04cd36c633d89410e1a1d7432187590b9a15242d687af0c0136be01380250042099c4ed897d14ce1dec3d48afc9b5b122466a4dab8352016c0008ac1115e353a6d4c6f50c7d369e19783bd07153696338870d0c7d368e38c86449b430c8c2764d658ce218fa6a6c90d1262366458244b3915a2c2216ec0eb035204642598d6501e62b743148ad5047a072408a88ad16120f346a2838d071e2b6419b846915c2353416e4d9f8b161ada6cec55d15d13536565801f083610a420e8b0d15ca253c46488e311ca13b43e585b5063e01c437386eb0d350b7602d80250046000c0008ac1069a27cc4c38a0307ea0b746a6823e9b371b3435849fd930a27f26ccc8651205365e436808e9b2b11540384d93865e0efc1c64d919306291a6c7c94f119136363088d8b94d62a345224d898692291c6c3ca6113f536165148d83955229026c0ccff13f135fe3818af49afb2ad45594d7b952e35e654c8a889aef1c5c3224d759282241c3838af49ae32b0c00f8d6b86760ce400e4d3d9592000c560807b048626744eaca9313a912ce69e823d023206a40758025004235940798add1ad62c24259826b13b625f44fa8d709ae722c45884d719a8a358c56c44b3847a2b7425982d91a8a2b6402d80250046000c0008ac10692090c4f989d3130e25c450189c302aa357c1fa4d6f930e280a6b4c3371ad20e426b6cacb15860f241c7848d0916023a6b5c8ad1ac935a65658ac3092e12540474d67927a23826b2c1a900b6000456083731a9d358e0128023069135861e488c8896711a4259838f07922b926afc2ff0392106c25b842915ca2c341e4894f09d935765768ae91ab715246a44d599aa627826a5c07b1a96266a6abc3d51aab0d2456c4d53930628ba6a8c82b11c5353e07c8d4b136135364e98d4b92e2270c0ab4d3d8352016c0008d3d02ad352633986409a0b34144fa4d3f804e008469f4d4788a613b269ec2dd138625c44e98d3c9a8b0cbc1e1838c9a870c346a0c7af160934f61b98d3c9a7f15742de85609a7b000c56082429a7710a41a24d398b6201c269bc5130ef534d60cd86ef0b4e16d43fc4d3392821a544644d31889e01c2689c5a71a2534be33a863e9a3f176c68f4d2d90f6176c0474d2b853a1fea694c7ff0fa9349e40387d29a4b201c68c8d238fa634865528a71956a29c268fc2fb011d347649f89029a371db400e4d19886624544684d178b520b140384d158b521ad2689c5a911c1344620286b09a1f0a3420a4d0d8ece22a2685c86b1a1324e44814d0794ce34165548a94999333240044d03893a1c844854d0182d21ac267fc98114d533f6323863d196d33ee3f6890499f31da44544cf792fa29043074cdf8012087c66f4cf58db601c2679c44d19b533c619e833f003933be3fa87fb05a216a40384ced8422083a675c99b19d301744c7c971131d339e4b5800899cb1dbc2c587f899c71dbc3b8801c99c3002466fc05d12d62a844c649ff956a27fa66ec9371209336e419883100e133662c48cd78e361ab266ac331087a104a669c80f19a310cc4684ccf8a9218f2666c5131899332e2c28500999301ec4b78aa31335331e4cd807a998b053c05d80b8998725fc5554cc189f213dc3f94cbf8206190265ec0dd0c4532ee6008cb9876e2f1a32bc65718de19a462446578ca6195c6264cb7996e32e462d865318bd32e632f864d18dd32de6338c770c92324265ac02b015e062c0b5807d00e1) (ReplayFast.packedGroup 6 0x1f14397856115d1350e38686430f32240a4b8c2dd15da350c490891f15f22c143e2897115d1350e16e8aed0f6a2ba43158af912e337840138021148225f4514855d0a6e35fc321462b804e008c01081d7025626dc4dc897d12fe290450a861309861ae435e841b11ca2c3216ec023004219042ad8981137604ac0eb8af91b4a0b74588455b8c8214dc0138021145a15743da8ae885bb14dc4648027004a008c01087b515d21574514897d13ea22cc1a4862b15b90006578811b01d6009c0118021121a350c000867b0cea19fc4628af915da2ba416e8ae5129e2564586855b16090b762348027004600840eb812b136e25f452086130d7a2c3449b8b1108e211d45708dd515b900066a18469121a2bc408d80eb004e0094011802100022b944ad894f12b22be45868b0505ba2bb435e86131482290c523897d12fe260c4db89db155627ec09588d3119e072420d880f15fa25c427187c105fe09ac56a4971804a008c6ab42dd95962b0c69786410bb22bd438c808f12e22b7412a8d6c80032bc408d80eb004e008c01080011622250449b8af9161a075c09589b712fa290416e8d2f1b8a2bb26a1c90d15e2046c0758027004600846a18ae512b6253c4a1895915f22c345888b051b6a19d433f8aed15d2156e35e85ed0c2629044be8a2914b2156c6b487349b6b009c01180211b6a2ba42f68df715da1af43098a4112fa28a452c855b0e6a14dc37a86429bef17b401380250046008469786410dea14dc2ad8a271452261c4be8ab313ea23e4459884d06922b745808ad91b870cbc67c4db5804e008c6ad8aed0d7a184c521897f1556233c40787bf15f9350e4868af1023603ac01380230042350c33d86750cfe2be45768ae903ae04ac4db89b9137625f44bf89811482296c51686130d7a2c344a58b050bda1cf42ad8d698dea14dc3224d43921a046c0138023004200045888941127e2be458281d7025626e44dd897f1302285451684c7061a2b543e58ae913af17b42b0400195e2046c07580250042000457687b515d2275c57c8957160a3784520897d13b61edc56a8ac1861a09aa4ebc90d004e008c01081d7025626dc4dc897d12fe290452d86130d7a2c344a58b050c7e17b437a873c80071524320400195e2046c0758acb1586008c010800300022b0469786410a6e17642a48ae91b8604ac0d181d715f21c3c04782d511662b7407c87b71b6a26d456a8d6912f22b844eb82431a85370e013802113762604516855c8c570f0c56c411b8c56046a6aec1690831350622988e486df0dbc54f411b82362c240758af11bee278e4558b1086df099c08ec98513c5046e578864701d604745728d411ac22b740758d4102360dba6a0c95b1c0d0476578811d0236191c0758ac900022b047208add1aba380457c8dc31622350423481ad08ee11c407c8ae113660cdc4ba8391133a01ec2dc8db595962b0c12a8db49a8337e448f8d409bf3191c46483cd15aa009401087af160a0c342638df904d5277654c89dc9c8b35f45324e018c8e19ac7128ae89abb390456e8af1023a046c0758001158239140d680f9136625d44ce8e010c8e2b2c5618ac9158211dc238807b15c216e46b48d5d04aa2be46dacdb5011d391648680250046391456c834913ea1edc6ae897d15aa2be45098957098e0c345824e49838a391e17b84a89c8b191c6a28e438f3a1902720caf101d622cc6e18b109c7f38b44694df99bf2277271ec6d715e9098e6c68d3680b7016c13184b29c77009c012877a9c7320dc4cd4e31891e369a716ccc313ed098e02d80f315ba098c31580eb1c5a38c45888e3515ca123c6e88e3795b20ebc6b84e3587560ed456c8ad5049a3512719ccc3148538c6458805a9c5f37845764e2d8042008c09589bb1302277c6ee8ad9136e25f44fa8025069138ae2418dd49bbb00940108d45047a3772714c3370932104a6efcd45047a377a713cae5128635ca712c027004a008446483cd07921f143df8ad515ca2c1457e830d04d6353e3bd81559386276a02dc1a900b60004560815506da353a711c71f1bad38861268d929c3f35f452b4e1d804a008c010812b069a386e70789b69c330bdc0474e179486385639f8e1392fe296a706c3c3119137ce7078a1282ab2bc456e81551c1a2b926cbcdf315962b0c4978b05120e2414390871f1b2d38461ea88c89bfb00940118dfc9c1f2aa44fa4e0d84c625c41b74e0b804e0084704c7af0ac217b45824e038e0618fa6fecd5711910dbe0758027004a008c010836f115e22cc5848b111b8604ac4db897d13ea29041a4861115b22bb46f2c3d51b71370e3238e090c8e36943208af90a9237f26ceca2913872aa4533499b907201c24b8c8af11662c244a18b108a832a741b9ca611379055656e8af104c606a40a780eb15962b0c02d8ac9003e00045608d9d06e637942348dc308e611ac5888ae102aa270c4b8899b00f616e47018905120e1c343908af9011e19ac33082f515d22bb420c8d490a8233c2701cdf71c0537963238add073e2bc44598b111bca382657686610cca2be4574870d1c0937966fb8b09004a00846d28af90cd62ba43e287cb160a2b5449a8267061a277c6f284c69c0338045884e0795f2357633586611ab938162a486429c072c24700c94115f2198457682dd1a5d37fe293861c86e70dcc56e4dfd8cd6)) (q (ReplayFast.packedGroup 6 0x19fc33a8b7b0a262dfa742c8b3174539f65338b931cfa3a12744c7ff0eed3a163d987770ffe2e5a73eca6704222e4c323809f0136140c3ba8e7d0f662e5c4578b6f049a09f43dc8393078a0efc1e58b7b117e2ddc5b58e410a0e2a5c54e821716fe25fc4c18a5b151226f47428e1c9d0f074406181249d0b2d8c3238b171596024402f8acf0ce22e2c2f681d7112e223439f873d060a213c35c86250176038409280a3035e3322741c00913a625be551896e9d030754675cceb00f539fe15b82b1099139f673e87b3172d39f6486877300c6018443f8923125e210c5cf8b8b1cf739bc4704e17813e02741d6839b1c2e2dda73ccb7f1cef1b5c5c34e7581860d1a739c0c70c2139c648c8ba29cdf1b445c34e6d875a10741a24e6b96f639a63ff8e409ccf1c5c5c34e659746398e5cb8865114939864c6805c9cbf39644824e5d9c122e6a72dc21d1a6d39662478e4e9caf19cc70e4e5591a6394e555897f13ee0d1a728c48909d1393e4578b6e9c9b09346ee4e4b818e183a721c7b907762d9a720c5130eed38f621983469c7722b45cd4e37818e38d66c687769c5f1d6c3838b8699cf25b46734e278e063872712c703170d38764568b829c2f381c5b74e0b883613b45bb4e0991562e8a703c48f09d5380606383469bfb201c6fcc5130eee37de6c5860c9beb08746f18ded9b021de26f5c91f08e223e26f1c0c7043a0ebc1a44a33954228ca230c4f70b4a14ca22fc46100d6117a6dbc9531bc2365441b8db69bc3239447186eb1c71377e05a810c9b2b115c6ca4ddd878a0e226e2cdc51bab1b9441d88e09b8b371c47088e30dce36526dfcd130b1936d648189070926347a6d0c5b500e21b9c4234d978b6214b26bfc5b10a6535d604e80a117062e2c33d875c9adb357c41d883d1ad935ce5cb891d174535c66af8839106e35b667a80711ad3115c4724d5f91c2238c22a8cf49aaf0ebc022812a9aab1adc356864501661b740b54cf58dba33d26a6c48f120d34fe22983649a7b19dc3204b0d8e161d524cdc1950b6a266a582c32309c928b65468a2c95f3094c1c64ae58a6e1e92527c64514971e8445449e390be34724ebca6b130227e41a449a39532293a259cab51495016e1ed88c88003016c00084b282371d8c454405b95e20004584811b01d6016c1d989a315ba278c57289d71622123c57c890d1b2d2be6012802306922ba64fa897d145f2a5445f49e3876622ac5888027004a008c010834913ea27ec4be8983136e291c095861103ae37d202dc0011612268c56e805b15ca03ac56c8da7091e278a02dc00116120ee4578811b01d6008c01089d7162228bc09581d715f21c3402d8d4d117d28be4ef893315f21c346a64a0392fa290430849df937a260c54e88be93af00044558b0880b72a544be8a4100b526ee1e88da0934700046df4987804e00844eb497b804e008c6e244b7866210f41b142dd80f625ec4d1405b9b4a38ba000c05b1c6e03ac00080f315ba016c71a8ae51bda374208cc42907ed03c62f6873c80b70084011811b01d600040798add00b603c408c84b705ba2b944dd812b13be2b641e48e2b15c200940118021069227cc4fa898712fa280c4ed8deb0f6e08f456a838f04d611a46af83f693bf00040798add01d6046c0788119096e0b745728ded1b4d26ee0128023136e26ec4be898113ea277c6ee8d5485bb009401182dd03ae2be43438aed1bbe2b646c48de085bb009c0118021025626dc4dd897d130229044ef8ddd15b2387416e841b161a239435c86131c7a2bb225bcadd1a7a34fc0eb8af90392383456c8027004a008c01088c91c4a0f345748ad5096e09ac4ed89e112fa260c4fa8a41145e0d342b084330bc22c343af86b90dc2184c57644b7804a008c25b830d069a2c144fc87bb13022bf45358e3a9a7b2b7469e8d3f9ac22b9269ec021004604ac4dd8981145a277c56e8025119238941e68ae915aa34fc133826b060234f208cc1191bc50b762198e1c823304640eb8e268233389c0108023025626ec4c089df137225fc50a890d15ba046456c8e1d08662c3449b8d72823300940108dd11a8a0cbc1e18469047a130c20d826706c609b456a400195e2046c075800102320b74397867f15d219ec57c8027004235a456c83af1aad35a66b48ae50e5e19fc574867515da19ec57c8027004600846b68613148225f45148e089adb1ae435e8d41161935a6397867f15d219ec57c802700420ed46abcad50f8e1f045828afd0bda38ec4b8cd9d0ac11cbe1c988c885bb0b7433d86750cfe2be45768ae90e5e25c4572472f921a009c011894f12b21cba4b8c3b51ae11cbe5868b050d7a17b4315ce170c25156e5208aa914b10b76486802700460b74572895b129e256457c8b0d160a156c57686bd0c2629044be8a591b521ce22adc027004234bc32086f50a6e1ed457485ed0aba1cf47098a2a85bb2b2c561839f07560ed456e8ad915aa37446a282490c8218fc2ec81c5011d0006578811b000219ec33a867f15f22bb45748de1148225f45148e0a80030004578811b01d60b74572855b130227e46fe42dd80022bc408d80eb05ba11a43158d75162118ae075811b15e2000416e846908e211d45708add066e390c1c842dd85ba2bb40138023004225c45888d4315f2075c315812b126a26dc4dd8b0512fa26045208a2d0c26) (ReplayFast.packedGroup 6 0x191c0318061173e211c4038ec117163afc5bf8ec31d8f2aac762c97f14d21de2761c6170142027c04e806300c225d4486892d1252244c5bb8b9717462e1c45288c709d612244808cb50d613afe35e8ebf0c1d3b0632386910d0e2dec5bf85131b1a1df275fce3311a93ae62f68929112d06b674b8b9b04222e4c0d68b771d722dac10e8e9e9d730f5429c8b830cf61a0c33a8e8b17163a6c5bf841b08a62e7c40386bd0eee2354661ccc314d114e604f809d116a22c45b78ba3091e250c27541ad9d2e2e6c0d6897d150e28a44db8b931d7214e45cb4ebd87860cbc1b145398ffe1ed45bd85391d3f1edc5b346318bda223229cc21b042a0c343238ebb171619ec343869517062dfc5b18513008a15742b085390c6217a474f83b5024d3aee49a85ed112d3ae674b8eb78f5e2e6a75acba31d6722cc5b74e978c8e06b44be8a951d2e2ddc1088eb1915622b45d18b831d5e22fc750c8af16de0e4c1db8ea116cd3abe4988933172e2e2c432870d1d5724344814ea1813e026c126827c9d2f084404f809d115a2e0c74b8b67043a2dac45588af17462dbc2478e31077a13ac081890d16c60eec45f4e97813e026c4578b6f049a0f1413e41ad9d2e2e6c45681ac9cfb096c2604e718a221dda29cc5070a7215724bcc05d132625e452886ca9cd71dcc5c980a1013e02740318061173e211c4ba890d124a249c487892317162ddc5d18b970eb613ac48088a4935f249c4ba41ad9cfa2d9c74b8b9b043a2dac5c18e6b035a25ae1e08e4e835b2e0c7358e97173639f45b3821d154e299c1088b93035a2dfc4b58b9f100e39045bd867917161af449288ce92d708445338e7d16ce087410d82151d2e2e0c73581ad16fe2d8c5cd8b6b14822e4c323808100c6017c56789af06b6038c00c80a3015e163c4b58b8b0cf22dec72085130ffa1ffc3068b970d722544474496b9d522c5c56580911d562a5c4bf8a5b1d421434004896b12da263402e86bf03a62e1c35b86f50e2e39c439c4ea18eee18343fe89bd8d72239a4d7ca671d2e39f45b38211043a2e0c73581ad16fe2dac52089bd135e2e2a4decb930ee6191c050809f013a01fc03e867916f6390428987fd0ffe18345cb86b912a21d6c75888a50c6e1c341a78453089212a41f5879b072126be5c98a671d2e2e6c73e8b670422087410d8b831cd606b45bf8ea916c60e4c5b587730c8e2c5c56580911d562a5c54e897f130628544de8eaf1d62106c2298ea108922ddc1f580bf018a2dcc0eb893306da017426184c9131a11bc12f896d025226bc07c4eb180c601841b4832f11ca239c1f5895310853abe3238e7d16ce08745b58e97173639ac75582111d5d06b65b18b8316ce2e6c5b586470c1219cc3388b7b17163aac54b8a9d12fe260c50a8a5b137a06b472749b38eee26a635c85030c4925d640388d0835b01141c98b6b162e2b2c048836d077a0cbc5bb81d7126604ac09480bb014a0da420d84c3099206b418080f9135e26cc4b6897513522674066807b030a178c39f4eab872622fc49988af1d553abe35c8b6307262e6c54b897f142a296c75383690836114c22488dd16ee2dcc0eb893309861ce423484710dea241c5d14eab96ee0ef45b74e6b9cfa2d9c74b8b9b043a2dac10a821b154e299c1088b930c8e2c5c56580911cd62e7c40387770a063aac5b183bb1d5e19cc3388b7b171601142888507124a382c45f88cf11a2017454e86b9083626344c1862506c625b44de80bb065e25ac0938b6f01da0022757ceab16fe3a6c720841b16f6235433c86bd17153aae340867716f639045bf4e6b9d2e2e6c52086471cd62d8c340867716f62dfc2898eab1d5b02ec3084eab813a026c0a181031c9d39ae73e8b671d2e2e6c10e8b6b14ce2904108864717260eec735867117163aac20d845308923a845bb8b730176075c4998367117e0cbc54b8b6f12fe11ac50a84c29d570d8c753c32f1c9d3a8620d84531d422dda735c115043a2dac10a821b0422191c5bf8e9b0836114c5bb8ea91d563a847538b8b172e19e47354eab96362b3c05d8e9f06ce13bc199833500393aa640485150eed3a9e32380a1013a3a845c589510cf22dec28986130d723a96712875a9d430eec0eb8933117e2a5c54e897f130628544de84c904be04aa74dc05f159e0d8c1b5833501c53a5e73e8b67043a2dac5338a4104222e4c3238e97118e3a845c1867516fe1ddc3fe88070ffe2e7c5cb8e9b0d721832750c6471d422dfc5c987770ffa201c3ff8b9f172e39dc74d4ea19d42184405d83669d4724ac5cb4e979cfa2d9c10e8b6b042a086c52082110c8e2c5c565809100be2b3c7458b831d2e2dec34586910d2e2dfc5c58b630a2a143474f860f0d7e01744c6896d12d6002405180e31d420d9c1e18e989d430cbc74c4e9f962e2b2c04880bf018a338274bce971d3b1ebc5cb4e0b813e027436188cf11aa24344968e0a9d37252c4704e979cfa2d9c2898b7f1d162e0c3ba821d16d62a9c108877300c6018443f88431d2e3a6645a8b6e9d230f5474881d716ed3a5e3438b8b0d1e01f458d83c3065e0d9c1b1861701ae106c0878dd11d2e2e7c49488d09d2f01fc03e844908a612a474ac93711c13a4e4948b9f0dae2382748c39307860f545b78b7701e60c3449a8129112e35e66bc89b89cfb39f4747c7b717353a3645a8b829d17))) (q (q (ReplayFast.packedGroup 6 0x2e7c5c58913172e17b439a8a5912fa2a9c467880f1dbd3c7e04e809b02063c761e7814a9e372604040807d0dae1b843924e07813e027449e8e069e3324bc2f686690e693c5e19b84109e2b106c3fe88e29e2702ec78149839306297a786c4691e1a223a788c0eb0c813c3e2348f0d90962412785c0d706d13c2604e809b07260e841dc8b6f16c6040c33b814a9e0f040c69e4f05813e0274457893316de2ddc24784e89e07140c3114efd843a1de2712c5030ae12606031805f1302389438687170dd938965d18e251dfa2e5a780c68300b53bf64558eb69c4b38945c58ba316fe1bd435c8efd16f61ed47684eff80fe018400d876f0ff622a419b829e9dfb247432e8ef314b225f452088ab173618342898ede9df71ff43bb4ef98cc23bde0eb87389deb031c1a44ef38cba3bc62f687349c4b38944c04a0195322802777c21d068a360469b4eed813a026c775c103078e052a774c7690fe53b860818b629cef027c04e83930742351c5bb498197063b24031805f13021bcc38386f0930301f40408e770e461a945c18ee11dd238ec5c1898106723a624c0c93717061ea45c7898110de229c03f8061120a1fec204829e93073aec4c18a8e9dd33b844548b831c3a2e6c67c87611dcf26045c74ee594b21ce268dcb1b159e1dac68d4e7797061d0473b4ee3813a026c1c983b902962d8a770cb831cef39dc71d4e139c262a5a73bc08100fa018c02f8e770e8a1c9c49b86f29cef23245c18b7f0d7239dc5b183cf1d3139de73b8b6b0c9e031c3078a47130627ec45a8b6f079a2d9c6f18edf8f522e3a76cc045043a2b02761c30d04d13b061b28b6a9cef22b445a8b9b07862dba1ffc07f00c2241448188e311c239dc1ff829f04163a4e10688a89cef020403187f70fea1a9427f858c9c5f028404f885f104a2292535c30d111d260676481ad172639dc5cf88070ef229a44bf8aab0f5e2e5c4c08b7b0d161a445bf8b8b0d7a299e49488ce93032e4c0d68e77173e201c3bc8a6b130229144608647014202745338b7f0a26183435c86bd1c5e2e2a705c7070eb5299e4608b93035a2e7c40387790f5e2e5c534897f1556299c4be8a8714b2231c323868f0d0e2d8c5c58e0b125225d446786c11dbd39de0d68b931cee3b0c3bc4e778f5e39da73cc5130c1939de46080610ee6018c42188e11cf21ae45358981148a191c30685131ccb1ed45bd44b5835a2e4c3b9864700c6018425a868b0d222dfc5c588c10f8a2e5c42187ff0ef229ac4c08a450c1e1ae435e8e4591c22e7a25ac4b516f5286e7228778896b191c0d68a1b16fe1dcc03180610f5e2e5c4218ec917261ffc3478b630d0e399425a89371cee2382732cb8b121a3a4c5c349f5879a0e323bec1ad0c8e02ec3be8b6313ea2dfc76086971cc93b060d6877d16c627d45bf80bb0c8e38ec5c186811ccb2dec50dc51304c527d63478677131b38745cd496d9d9a2dea3bec0bb035a191c4fa8a1b0efa39945cd8ec117163b6425acb93035a3b045c58b9f0c8e1de45338a6912fa25fc4db8a59150e2aac4ba88cf030e1af43608b7f0d162dec76f8e9d162e2b2c04885ed1d72223416d82b3109e213402e8ba3131a250c4b68b771332075c25a807b024a06bc39e4edf973e2e4c58b8acb01221ebc5cb85ed1d72223416d82b31096213c426805d174626344b6890313321bd403d8edb839a1cf276ccb9f013e0274486892d16ee231c2764e65973e018c0308773108e028404f8ed9121a243c4918e649db3382404f809d0ef2299c4be8a95117e22bc1c983b916de2ddc24784e28efb286c4fa81ad0ee6191c3be8ed917363b6c486893d16ee0ee476ec8bf1a0e1de276dc773022a27d43be8ed900c6018447188e51086185c43287b112061d043514ed980c6018449b88e30f5e210a3bec77d170d3b4e12987a48efb06b408a89f514363b4c76c80bb0c8e020403e806300be2b3c47286b90c2e2dfc0718019015e163c35b87271c122e6c745877d1b16184a76ccb871daf1b444724ed583ae03c2769cb8713ea1dcc03180611da61b444a8884311cd3b4e4868b93174627d408a87730c8e020403f806300c2017c5678b8b1c122e6c4a5894f172e210c5bb884d11ce075c35c861701d2038c00b8019066a02bc150858f082e1adc5b986f50e72387e70f8dea9cd7163c3564a1b93ea2e4c3fe88070ffe2e7c5cb8a1b174639ac4a58ed191562e6a758c58f0d6d39ae4fa87fd1726201c4718b9e943724e447149f581762e4c3238a1b173639ac3fe88070ffe2e7c5cb89f506be3ac454a897d148222ac5d18ecf0d72185c3078b7e9d9f24e447049f5972639ac4038b9f0ffa286c5cd841b022a02ec0d6864700be2b3c5b580e90766185c1a689f512fa2a5445f890d11c139ae50d8b9b083602ec0d686471cd62dac1d98ded069939ae20d835f06b61de45338a6912fa25fc54a8aab1d6239ac5cf86b911a93ac62298eb116ed3b3672085131b19286e08a80bb035a191c040806300be2b3c50d8b830cea3a2c5bf80e3003202bc2c78ecd0efa29ac4c08a450c261ae435a8b869d9b3b0c5c94a1b9726286c761c7ff1d39286e05d81ad1d863b045c54985930a286a765c58f0d693b0e20d8ec3022a3b2c395841b1d8618a43b9806300c21ed434d86170f5e210c4704ecb926e3b264588ba29d8702ec0d68b930ee6) (ReplayFast.packedGroup 6 0x82c14f4a2f945e2e5c29c8f51173e36645c589251e1136665178b970a7225146cc4f09945e2e5c4328f089ebb00640598eb09e1314e45178b97173e2e2c02f80630de63c2454a8aa9154e1ae44858903128e2ddc6e78b730932393a784c8af16de2194485848f16ee3c2445f86470cd2333c5bd4a9782062dba517cb870d723d743238a2f0d9a1b5c33b8b8b173e2d8c4928f71172625fc55588af15322dbc5348a971d2e22fc5c783b30ec23d7c5b54f719c122e1c51786d70d9a21fc45b853910de3d844858e5912d128be5178e4e8fe31fc420c4f6f909a3db63b48b928de314e437889069ed701f402f8a4f816e05aa517cb8716fe3d7429c808100c628bc340810316f619142a78d6b149e22a435b87690b1d35ae5678b1b1ad5293e0818cf71152293c68d8761071a05a45c78393078e0f041e58b7316ee2dac5b38f69883a3bba67bc07d00be0cdc19d816a945f2e1c67b86d116fe3d74323887f116e14e403f807d159e2c6c04086b916c61a8c2a486450212346c4548385065e3d9c3d28b6b10fa0ecc5174f678c8a042419b83391aaa162c00e4dfd80fe0204454838507061e94483887c99ef2dfc7ae86470a72017c03186b9173e1bcc3a786790cfa2dec5b18e4f19ee2dac7b28b8f1bfa2e4c7b08e089ecb1d847af4cf792460ecc06388bf19ee2a527b1c0190a9e04343224f6190de240a7afc32f11513d7672785390c7e3d6e084863d159e2c6c2a78d1b003a3d6619c88a89eaf212c4464f558a26184a7a9c0b308253d4649c8d989e9f0d044544f4d8892128a7a5cf41142d3bc63288ef09b6336c445f4f498cde22fa7a3c8ad11622e6c4a08ba29e8b10cc4694f43870622a27a0ca8d15153cfe2f685589c2b33c414f4d87866a22a2517c0c70c1e38545208b77155224c45174a47948e361c1a34f3b90ca21bc5cb8f39972606b47974f37813e02741ea8d469d2f2e4c3ff8e970ef139de1c98e171cee2daa4cec99d00f53a8e432848f121138564578a6116dd384e0eb8e1499c7075c49987391c2622fa530c93d1a99297e5308a5e92fb2e1c378849916de25f44a08cfa92ff2004467497d973e1bc424c8b6f09122ddc234890d0a721ae458d806300be2b3c5c586f319c622a4678833108162dac35b8433072a13dc4698aa7155625f44bf8a1313ee130c1a381d701762d8c311868f19f5338e378849916de122447e84690a72338c68e8cfa99c7229c02f80630de62e2c5cf8b77121a14e435c8b1b00c22b3c5cb89691d46338c3b18169171e1adc40787f1082e106c23388d71e7a2a9c5b1897d073e075c50984c29d4714e404080631a363a3600c81691d611bc6486853900c6017c3788ea3126e24fc4a18941173e2e5c4858b770dde1bcc79c8e8d114e3cdc2094e8d9726200435c807f1636018456788a9066e33c419e833116de0a845b58395082a10cc35488d7155625fc4fb8a69068e0d1405d8e8d171e06b431185030eed3ce65cf85390d722c6c0318061159e3ce4208833719e20cc45b78f2116d60e543fe88490866149448688d7155625fc4fb8347017623043114f3996362b3c3f687e311523c846784f2f8ffe1de2751c6f10a7201fc03e806100be242c797841108263cdc0b680171d4622a279bc1691e63346c4544f2f97363ca619b8e4e9e43162c672840f0d6d3a3629287990a011bc6030805f11ba1bc419b833116de119c4a18cfa8de3237479085390102018c02f890b1e4e3a343784f2191ba14e4040806300be1bbc4858e8d9152346c00c81690d6e10643f7858e9ccf2dbc67dc8af1735260643289688a731ae403e8b1b0dea26047338b831e4214e47978b971e622e6c79c8b771d1a2dbc67d83c3065e3cf45b18f290e8a23fc5c58dd10caa3cec0878a5901ae25f41b28aa71e6d3ca67468b6f19f60cbc7988b9b07863ce479089811e52399c040807f00fa018402f8e0d0d0e185c391836506ce1a9c23188a90932241410184191d471fb41504cfb9d1a2dbc79c8f211e5201f4031806100be2dac2338ea316e638a419b84990d4e05b437780170e8a01fc03088a9082233ec1504ea39e522e7c79c8b7708663a345b78f31173626047978b970a72399c5c186f50d72373c5538aab12fa25fc52c89f71d46027404d8f410e6a1ce42f681d716f62d8c3458f3e9e83027404d86470caa19445b18b7b1e7f0f3c0a687cb01762d9c1d483469e7b027404d83db0d1e3c6a79dc09d01361cd439c85ed03ae2dec5b1868b07b63c6a79cce6717063c847988b9b1e6a3a6279bc41b0a723ca45cf86b911a53cd64a1809f013a123c1e484ea9e6710a44694f319cce3872797ce67170622b475b4e8d9cce3a32796c97d154e233a795cb9310be229229ccf29173e260429c8b9b124a3a8e7938b8a8a7324347948b9f1cce2e0c4c08ea311921a1c5c5892d0a722dda751cf291d462e7a794ce671302020403e86d70dc21c8a751ce67170622d45b783c90f5e3a8c5bb4f278d9a2e1a790ce671302020403e87270d9a1ca255ac7fd11492ace5598ab515093c6e06e814c9ccf399c78d8b9f1746260437a86b9115622cc5cd8b6f0cea1ed45bd8f1f16c63c843a28e0d11922dac1c983c9079a1ebc3d48b7716ce2e5c5c78915061a0114669821d156204741354f21971619ac3d78f209e4b10cc39c88d31e4736bc52c4f219746)) (q (ReplayFast.packedGroup 6 0x8da119c02d04653f1e04e8fc69fb300ac7ec4f318b4a3cc2230c02f08c1402e0eb83ab098540260cd86f3200f01bc23350058b121ab2801c5890ff140062a887a49fff07b43af4ffd8eb61d540f6869e9ff716243b488710fe53fe63b487a49fef16242ef4a77951a29da026c04d02991fa63f486b49feb0d144fbca9913ed3fce19f841294e72aa45394ff18312139a7f7c8b318092a9e5538a949fdb06fc209499b91c6266c4724829904e20a40384feb852a10424ccc99900f53fa616282a09fcf138c7f2c1c90e7d3f8e2af856109e214627f0c6c30872234a4cac05d14a626527efc7fd0f213ef640088d095172a2c5468a5c931f3ef4446496f92de0022187c30f00ba263c4f74a1f9526287a7eec0bb068d3f6e22188e29fb302bc0c580e69faf081c10284109fab22d46024aa795522a9c4684fd3858210427e8c86f12153f3e425890a9f9b0a742084fcb9002318a7a9c33f1ea53f2638b890a9f8f06cc0c481f09f8b203c4684fc3866e3eda7e0c54b0c793efe4478fbd91a23eee6d78a8690831064208818d19dd20fe41f806f1081288e5508a229f73096c3bc4fb7849a0e227dac47b07ed3ece7d988b3116a31ea7d9cc071f6322c460b4faf97fe22d460f4fad915a22bc6034fab84a60e427d4c06d00d6210a7d3c6d711ca3e9635886ad05a206346898070894f07040e28d2e894b129c04484a49f470c3423884c09f43125c68f4f9f8dd61ba40384f9d8dca1b9c0384f9b89b613341c44f9980da01bc22e4f97838a12a27cac6490c193e4e1b38363032e038a7c8c48d01fe0e2a7c7cc27084630f27c6c92d1e893d362298f4c94832aa4520860c9f171ddc6ce855c9c3300fc70c4f8990da126c4824f87805600bc3114f85883a30da7c1cb43011d3e0625089069c37386c1a34f7f8cea18827aec21d1eba3bf27becb57011d3dee0e086449ef3006c7a74f77831a1ad27b5c15504cd266655089989ecf08743bb8f5d9b020d12798c4f70b1d3cb6642868b18953b9e01581971c713ad6015802f0c493a464858903091225a2745c7eb173626d645686f081ef01ec07b899f150626d273bc93d072639dc742ce0716dd38563068d8b0ef5384e24c83909b0b36143064dfd926e240a6fcc807119d366618688969ae7203c2898a69919e290e719860c93732a6452147eb970e1bc435c87a90f5e1ed45c78b9716f626e45cf880f0fd62e2c3668b7f0c9637e23f5c7a9171e1ebc5cb89b9173e203c030806310921ed45bd87eb0ed22e1c03f8acf16361ae449485ed1c2a212c515c88d1e5a2a1a4dcc7b516f61ea45c787af0fd61bc45c385390d721b4436b8b8b16fe1944289860d14822aa452c89b9126e3d824dccb97174635cc37c8ef28fd71bc45c386b917261fac3d487b70f5e1ed45c78b67172e2dec3ff89b90da21b5c5c58b7f0ca237e24dcc7ff0de214e4050809d00be018c35c8b9f13721d745c586f30ca228bc2f6821d11922dac79e8b63008a3a424dcc6f1170e1ae448688cf15562ab45538a99151a2aa453489b914562a2c52c87770ef2140c289821d16fe2dac3668f3d1716188c5b186510bda3bc475c80bb008a0974093862d0abd35d619b88a8945f24a476388ce8fd71fac378497d953229a23f5c7a91dcd1bc65c3853900fa2b3c58d8b83145e2e6c3f58eb50d061bc4322897d1152377c7b388c10f5e37f24becb830a722e1c37886450102018c4be8d1a8de32e0c5178b9b1d6a19fc5bd8647170e1fac3688b8b0a6e1bc46cc87690ec22e5c5c98b8f0bda3a2c3ff855919e336743bb46f1970e14e44548d7516de33c435b8f6b08161bc47424cf18a722e1c5c187eb145e2e6c4548d7516de14dc75a867f16f61a0c5b186470da22e2c04f809d00fe01f40308acf1636020403186b909f6163c6788d99172e17b47988e1511be23644158f61171e35cc2568e8b09d215645bb8e1314553cc604084fb00c6163c4378e849d6b1fac5178b9b1d6a24dc5c1853912061e6431e4eb5970e2e0c29c863d0c7e3ad40848d751e613d6e54c89b89aeb33dc6b584fb0d6d1fae5c18a2f17362e1c29c807d163602040318b9f1eb618fc3f5890d1aea24a4489892d172e2e8c5bb89031e6a232442f83e11eba04327adca2f17362e0c02f80630cea19ec37947eb9eb62e0c5178b9b170e14e403f807d00be0204031863f0fd63ddc05a8f7902d60d0435b801b0b1e3acc5d18f6110de250c251890a9ef314e45c1863d159e2c6c2a78cf09eef2e1c7ad8539170618fc7bb80fd1e613dde31f807d16360204031810d0c7e22a44bec7691eb91fae5c38f77145e2e6c29c8b830c7e3d6c03f807d163602040318f3d021a377c0598eb3174622a47ae86b70fd6242c481894312fa128a7bbc539145e2e6c7ad8b6f0142027402f80630de61d744a08e849eb72e0c5178b9b170e14e435c8f5b0e561b3433d8d7516fe18fc78f895b02122d8c5bb8b9f1eee2dac1978f309eef10cc06383ab1ca63d127adcb83145e2e6c29c805f00c61bcc33a8f5b1a5d3dd654c8a2a945f2e0c5178e089ee719cc6674f7197161b345bf4f098142027c3fe88a510ba1e9c5c98807171d351e04f809d07260e841cd8b7716d6254c6a34e1591521fcc3fa858b041638526cccb870a7201fc0308acf16360204031854f0f2a22a46788f6b0d6e163c412885d0fea) (ReplayFast.packedGroup 6 0x26b215ec21b083e0c1c14182bca1671a3c858c3cf119142be34790a2a15b26ac4c850ab96262e8c65390a5188942a62f6855ea14f026404a873ca14b425437586e919b636544714f83970e3e0a851c3e1119142864588beca13f31ac84ec8b118b5426e4588c6ca133327c84bc8b118e10af640582bca12b2384472845719b5424e11e8268a123344c28085b30b622382847c7fd11c142360ec89771391422e35d85150c1942264378c72a10f421c1db83ad1789421e5e583b117cd421684283a507622f8a842cbc507362f1a841c41d167542066448c7d0df231b283fc28f0fed41f638f8721002913f682b84fd0c8141ee23584230981210614e8840a0f317ac2f28ceaa0ef2a4c4578aa2a0eb037c2288364a0e741cc5e383bb175141ce1d383a5174941c66078807181941be4578c16a0db06fc0b6506b877601141355069837207c2833c52b0f21419617a82f9041d418e12887a4a0c30a7441487f4a0bf02342ea905d8ff62cac14f505b8bb2175428050598106021c3915057808200f4320505583860442302c5cf0c09414e0eb873aa0a311c423d8c00a09f412c6538807193d41360df816aa0971ddc64f50498efa2e3a823c8b317fd41163bb8a34a04f409c6508807193132d60078763169e32d2821c0890e4d4106016802b06cd40fe3b8903d866622a281dc08701061c9a81cc89b113e1fca81bc76f115140d60e1810ea06740cc81a86690cde2eda81acc4d0cda2eba819cc91177e19ac62a50318a3a15c2808d019202140be0e18112a05b0d941b583330469014e04d8052a05740a45e3839f174940a61da839d1751409e400880f192d32d63b185250b1618943f98b2b0d6a20b465a5025801600341a05023901e31fa810cc0d16a62f8a80cd01918de196c5db501ba036308280fc623033218725a7c5390daa2d3a80ec1090715406e468842917dd4066329866d1765405e27b852116b52d2e00b83351695405679988cf101e2fca809c7a50ace1f32808cc9118ee19545df500f8852203c5a98ebf9c5a23426f7c341007a00fc1c74dc580da05aa669c02d00560daa5afc041007e1e925adc7f316562122591c1ff16452d5e5d383cf17c52d4e10e8d3a969f1a9436c8b2b00e12d2e06b8b4786ce0d9416682349687162c2c186a5167f14bc30e4b3b875208741a24b3788d60e742604b3398060ce419d8a52965f162c2804b2b8fe60b143fd4b2783ae0ed42644b23858208ca58fc6491d7d2c6e4aa8dc4963324ac669401d960e0072587caf316312b0e5778ac295532b9c5544aa395be2a8a550cb0f15412a6657d8a9895272c2c5494a8d96262a32541cb031505294e5758a5294732b6c51c4a3795a628da51acaff1469287656b8a1c941f2b8c5074a0995ee2822563c4831bdd023e567808e940b2b3c50249eb959a27aa01dc029007500c6562803093cf007c4f340538052014a027c029009d014601480508093024c02440478126011a025c093009501260198048808f00cc023404b8066012a047cac7011d005600a808e8027004c04740118022023a00ecb5300392c6659f801c95872cec00e4aa996660072551cb2b00392a865ad801c95332d1c00e4a9396ae0072546cb5f00392a0e5a7801c94a72cdc00e4a39964e007251bcb1f003928d65a5801c943b2c8c00e4a0f965e0072504cb430039281658d801c93d72c6400e4085810a0072041c08300390106020801c807f00fc00e403b80760072018c0310039279e561801c810f021c00e403d807a007202eca0f00b901ee529807a93272a0c4c94977950625da004ca83001125ce5498972939b2a4c4e649ab952626aa4c5ca93131527965518a3493a32a8c4f349cb954227924dfcaa113a1265e54c899683f72aa40fd40ab955202aa4d3caa91409269650e8a08934328744df42bd951a0af22e4ca390b91267e51b85c8857b27ac15e41fb939607ea055c9a50155265e4d380aa80f7268403d4993933e01ea02ec99700b926464c8805c92ef264c02e400992ee00224b9c973001134ae3b88d2a945f203c517499b813a266a7b1c0151ec536d60208db49ae3254c6b84f05921a3c12743c3ab1d0d0ffe49b83fe9f4301047d04fab86723eaa7c8c3c71f21376e1988dda9c2f0e4c70b49878cd2261a696c0411a590c4e04b83128623025c18841d9812a07620eec09503b9076e04a81da8197008c06540cd80460332110c0250441088e012822281f300d407c423f806e08fa120c0370481090e01b82428a7f00e429f453d807214f228bc0270a2d146601385188093008402440478042011a2f8c0990be117be04c85ee809700840254fdb929e3f6a806c3d5096d3cde4a78f369e3f1a0c78f4e2f927238ba6cbc02f1b2d35fe0178d7e9bbf00f46ef4605814218122a9c0410aa514c6017853080a700ec02946078142181a2ffc0a10bfd180e05086028c03028430040e180560382072c02b01c9038e01580e281cf00ac0734327813e0c9a192c09f06490cae04f832a865b027c19641ef813a07ba027c03b009d014601d805083e302740f84d1f8082347a086c03d0219043e01e810e822300f40884257807e095a089c03d022514b6017852c81d300ac0744329813e0ca211dc02d047507ce04e81f28a6700bc299452f805e14ba29ac02f0a6908e60168238846b00b411a4237805a)))) (q (q (q (ReplayFast.packedGroup 6 0xd1a925c50719c1374e31086230336374a698d0751a614176453905ca493004c00a803ca48f07b40a65245805600bc3134b0d8bee2c32921c66f0cb231da920c6871ac148fe281861c95ef1b445c38af6a47b0264049856116f12bde57b8f9ca47702b407052398642229291bc95111c934166828346855b07e4156828aa46b256c857523392b63582918c2c9064d48be407888c934b2694558522d83da1d62915c3ab1c0148a64a686e10c4e1d7c3ac85cf0b5615ac300522785a21172912cf7f0c461b7c911c565244313d4297521f8d9a188290ec6d115ed486e37388e4a433380c63f4f2f843a3cba90bc3af1de9115684a86e708a94856387870b2209484e7a0888ca42300cc01b8b49043a099a907c099012e2252906c09d01421bc43ad4dc79076371a905d133043a2e32903c1ed078e139a0eec1a303b948069039200a41300ac0178aef0dc2189a903c09d014214e43af52058dc21882775c1ed0cfa3baa901ca871119115684a90f908aa3e72900c09d01421d728ffcaf3170635b463651fd84d6099c16c8312a3f71b443818758a2b3109c8ac51f98a2a204487d51f79b2a23928fac3b1075231028f9c41d219d47c68418c7ea3df1ff447351ed8d0a1b348ae4ccf8cf2333a8d7c6c3085a234a8c7c339231d179e2f6866b21d2179c39e86c3235d47ae1848896a3d310ac8f3c81711a1479679188cea3c70ed40eb84c6a3c318748efc4f723bb169429751dba31a18928bdc47122f54766791873ea3af204c8eac98b1321474e4c28a62a3a317942f581cf08da33aa8e7c5eb0b3e2232896c211225947360ea81850e71472e05d8624a39319cc30e51c79322287c7f151c58cee18824e4c6d70c41076e4e481da902b205444651c38bda2f328e0c7910f7e14b28dfce2d1e6546f61d78e00a3773ccc7918734a373026483c51458756451278ec1030d063c728dbc33b06722aa28dac8d90d5946ce33f8ccea36311c485ec41d217946be0e68ceaa35b413435a5197a32e1ab28d5c79116461fe28d4c54f1525469e19d88a8a34b11c48d1c41d201546862f488031119467e19c919d8ee222a28cdc0450ab946668c686b4a32f06fc35a519583b227264c989c8a3271cf42cd8738a32309543d2518f849e0e228c6c18b015e03828c5c9a7142542a601c803321522cd2170c34707ee0fd406081ab05c1462641588e68427084c1a4518790561e4273ac4271ce9461613f87f4855f10ac46882af07e942d642a90b4a307178c29d855ea30311c48be517f8b4617fa8bec42322f7075c261517996d6004400a8013147145de35e8c5ca2eb0fdc1a389f7140d45ce364897714a145c600a801122df004c50e516d80262a4a8b1cc1322c62efa8b5c9a707ed45a652f87388bcf1b042f35167998623428b2c5e30e79458e37a86f921b631da000c023004200040935161820605228afc9fb06e6049a8aec5290c39456e292861ca2b303241a551578d0643628aac0c10c1d352e36b88e111ca352c7d2515397ea21345fb5151818a04aa8a7c6b9083623928a6c8e511c620f467a49e58aea2794663514b991e213464640f9a1e6439a054c0a901f11cc64fd83731b2227e451680c70cc201142898e791aae1cc42b045099332331c4ce89731cc243cc2845149840a0a7a6d4c0eb1b51451e88b8cdb1abd451620e910ea28731142358c16a283291c307513f8d0642c289ec33906762a3289dc103000544e689b82530c8a1c5488240038d02000a89bc2530aa2441289ac5130c2144ce049809704d544c60a786b0a25f26646638e6121e6145430945098a121832896c5030f2144ae5b78b631e3e2e0a894c6490c1d449e289877ea24b31d4891c84d18e5448657f882b106a2c0c4268b06a23f32644268c96a23b30f44268c3ea2370f841e48ba8a22b238c470911508aa1ae44fd8cf51b22002c006800f15e62b7c1e488c90c8e1a0c33f8ad314a6031c7aa51198d062b4a88bc6dd1ad1445647188e1083611543f5834719ea031c889caf315a643d61f090f4a223223c446830320f1443e063900b1be60d1a886c77105261fd2885c41d039e130a884c427220f03241a35105802a004401f51038ec620bc3c85101808a158287fc8110bd6223287dc21d0efd352e22b8d951a2616cc35a90fb0c490b861708d4a9f4b23947d288e0a1f3336c4714fa78dae239447082d11d6a3e9c87c882b107601c40c681970d6a189487ec5d51e6143e636b88e511c20b4475a8fa721f2065c0388d130d6a43ee057904ca1f30b4436b8eb50c42189434585b30a5e01c427b8f76a1ef0b3411950f58d062322879c6bf0d7633a2878c3b1084943be0638d8921cd43b635d85e6a1d71ea461d50e98bda19ac39a50e78cc2392a872c1031ab5438e3ff90e18bda213444650df9386383c3bd8f130691437605d8622a1b719dc86cc1030c7d435e2f088a4a1ab19dc30e50d3842239b22f3c5e70e6943464268c82a19f0c3426050cd82060e2a212c425219708641a250c984d609a40fb8242a18f0c345934dbf905636fc7cf88e0a18b32842f68c509b7f20f43b188e3059a0b0c3c887f50ff214942eb8dbea187066c37650c1a182317c3258c4ca18319243288c46a17f178c67550bd861a0ea426050bb916a304285cc30d1d7542de2928500a16b0c0c44a447d88fe11f467540098012) (ReplayFast.packedGroup 6 0x27ec1a3841b1df6239a523c37314be04946d4873c8243048495b47378d72183a090c7b515d6002c006800f119a2a8444c92a515de18a42898a472226031c332911507260e641d788c915462b5c33d87c715f6007409086b911c21ff471a41218bda19943098a451b0628b452c856102421cfc39b891d0dea298458951158f6a2bac44c92a515de18a452391130cca031c289800b001a003c4668aa1159e019403492e51a6e087456b83df119219ec3bb87fd11c2238c37692a706da4452523cae72232291c699511991320e4c1d591191191291e3da8aeb11324a9457785130016003400788cd1542476496a8a37018e199497287770ffa238447186b90836291c30952e594da29bc6c889fd068e453c30952d58d064b1e1f188c8a3b32b9c3da8aeb11324a94577800b001a003c4668aa1143a08741868e5b14de270c4fe8a87068a106c47288e30ffa3aec96d8afa919b003c006800b25d64b949638899254a2bbc032802b0052003c006800b0f522bfc466890d11864bbc57d86bd0cba4b540638ad3029a05240e481b503e6256400e880f0bda476446752ef921a003c006800b12b6255c573801d101e3344973caab257f1edc9398a1c919b22649528aef0f522bfc28992e5258e18a4007800d0016232495f84331552444c1ef80c70cca287496a821d119a275c3bf52bf91324a9457787a915fe144c963800f001a002c95f801d101e1edc7b38a1ca5cb4b1c44c92a515de003c006800b0c8e19fc341867b15d628dc57d80c70d7a4b5495b52df920a1c8438f8491011d4b562898613149227f41a4821d25b94b1e963839311324b7c569916115be0e5c96e5161805600a48b052c79132003c006800b0d064ac696f8a36a507396c57548998f52226457f4d338f5e2c1a44cc00b001a003c96a8a3911324b9c5778d33146e2bcc97292b12505457e8af8348a5632bcc005800f001a4ac455092d5147210a49638a0ea507003c006800b25064bb628992eb8f6a294a974c7bb257e2bfa699caf31a660f3c9574d3391322bcc69992b8a5ab4b545794b37861a2cda973c6871f0d4b9657992e525aa2b6a972c393113200ac01492df15a61a540a681ed25c72b9c1d492dca5bf0ebc96ec7b715ad4ac644c8af3001e0034005894d25ba3ad447088e515de1ff420d92b11192191c34a8691146e2bac45a8aa3065e28e406392df075e2b5c3e08ecd15fd4b7e9418513256d4ac644c894d25ba239496f92b0a5c308741868ec5142a130296fc34f00ce019419b83c908b94b7690e8898a5b71b4450452d9829a05240da81f291332bcc44c92b89c9719240eb8e4b0ab61ce296ac32f255d4b36551832f15b54b062898e15843a385244ccaf3258e2262950c6d71411226644c800b001a003c9608aa1259a24dc032806925aa24142ee887b011e1c740e186ed1f0e4a84463879b071d4a8646392a0a5af1c7450452d595e6002c006800f25822a8496681c525aa023c24f92aea5ab003c006800b25a71c6c50452d187021e92967c7b50aa54b3649b806700d237f448382fb259a21bc43c8865011e128495688e30f52210a966c937120e37f417d849d259721e404752c98912250c48352c195e62bec44c86b900ca01a446586ef0de63e1c34592c0a58f0cdc95752c195d61ea457f800f001a002c46087af003a24a440792c123ca3bc2960c00f00d21bd437c8b131206241c437887910f6163c04781bd0d6d226657d8af3001e00340058eb515de226455092b1256e0034005800f065e28e435e86492582287410e87b515d64b162898e14a587203c00e52c18d7a003c006800b0f8e1f2c00e8aeb125235ca95fc00f001a002c3e387c5143a3bbc57552bd8a2a143467052bb8ffa203c3c88afe91332bcc44c92b991622c4a95bc7a915fd4ad62ea86b4a56700ac01481e101fe050a44cceb500ce019449b88e111ca4ac4197833708ba29841e4848f1ac2241444c85dd25664ad407f8135011e0bbc27552b5805600a41c7814305f2078404752b38792019c032800b206a41a434d838f09d61f2c17c8326a5632bcc957c8b515bd4ab6812834f25414aae0de84a2a5530cc450752a7801a002c229844306814a9633a8f86a5432b7c007800d00164a8445a8b0f001e003400592a38e2e2822950cadf204a334c2298937001e00340058dfd120e0bec25181c1116a2c3c3cc8644a53f06e40f9529d916a2bca94dc1f302854a6649a8ef0a52f19c43105295843e1de2949c82f105a01c2948c3db251f03741b2528d80da01ac423528b88b2116c0384d3991c6238422c845b1a714a26225844d1f3e01c42d988e0a50f3e9c36b88e511c2112c22685b300e14a160b086b4a507193c0638a470c214a063278e4aa4ff08745f0527d88260b0c20c527b8c4631aa93cc1b30ead49de6f8841705e63fa293ac30d112949ce10e8ec4a47f48fc3bb5271909a1ddc937ca6b24db270c543526b8b3645ca5a1d21f0d9a46343588b430d692ace48f8deb156629aa914c6e111c22394168922900e216bc3aa875f09b249a60dc81eea453064c0cb9228a4cf126420852659716004c0088a98a4c7493466fc21719bd498621b881b11a1497e1e18388a4a300e46749250a4bb1c7c92dc879121549664a190f4a4af25246d5525583760432929c76b0eda2a0a928c5c3249f06c4663524d817a)) (q (ReplayFast.packedGroup 6 0x2bba8e8c00d0016003c6698aa3065e28e419b8ae323822b9c20e92cd2216487457d9305262a2a7c4c28a9b1e820d3c00e8acd158a007c2648895098207548e84fdfa3822b9c885921d15f64c1498a8a9b1e822a54707800f001a002c6698aa3065e28e419b8ae3069e0074453802f005a0c34841888f1fbe2bfa8e0c00f001a002c6698aa3262247028f7c2ef064d442e005800f001a334c551930d1096409435c921d15f64c1498a8a9f130a002c007800d19a62a8c19b8ae3065e28e48e08121152622ac9888b1315ce10748f78a372016338c234910aa3df002c007800d02422a4c4568b0f11562c4c6698aa323824c4481286b9243a2bec9829315153a297c1a7801d020644ec94d8aeb06ee3c64885c6f512154096005800f001a334c55191c102422a4c9538ad3115622b4986931116262c3c885810310964092885d21d15f64c1498a8a951c1e002c007800d19a62a8c19b8ae3065e28e475a8aef22122a7c4c28a9b1e8247041a7801d158a019c032801f15ce117447387fd111a223c182830b237243c6237910aa04b487457d9305262a2a54707800b001e00346698aa3066e2b8c1978a391d6a2bbc88492a715a647040338065204a11748f790f0a04b470449e9025120943c690e8afb260a4c5454f898515363d0454a8e0f0016003c0068cd315460cdc571832f14720d3c00e812115262b1400f8ae725360f2c50e830d23e643c444b846d08de46e294dd21d00ca00ac014929b02864a7c485529ba43a002c007800d19a62a8c032802b005212841c1929aa54f3ad4577921d15f64c1498a8a951c1e003c006800b02422a4c6698aa3065e28e419b8ae323820ecc0638347083a4c44554521d801e00340058cd315460cbc19b91c100ce019490e92a711ca4c4422e52a7a38224ec9538b12a62b003c006800b02424c54549521da43a470298ec4c702fe130298dc93b12054c66340863ea62f3f148e044b1801e0034005834f003a2b34562801f061612c48839078a3b3100c14f51c1801e0034005812115262a848ec91c0a627092c984c31b05f94c063838906a3b3003c006800b02422a4c1a7801d12464c5c57d931323b22aac6fd88bf1156191c98088af115a2c4c5698aa3161e1c3486c51d9a612003c006800b02422a4c1a7801d1246234421491d915b54c4e006800f0016334c9895317a612003c006800b02422a4c1a7801d12464c1497e88cf155637ec98ac8bf115e4c4e9868aa2a6230cbc007800d0016048454988ab115a2c4c587893d14c24094390871f120a21ec047530f92aa2392980c00f001a002c0908a93005e00ac323866726014c36006800b001e0cbc51c812115260ec456b83b315a64b345548393115622b45898b0f204a0934081838ea6170924245838ea613003c006800b069e007445392bb805e00b495d5307954611c419b8a0ea59b003c006800b02422a4c1d683a125994c16007800d00160484549802f0056191c32f9300a607162404753018c462b0a97fc29b0fe94bf6007800d00161ae435e8eb515850d3e1a7800f001a002c0908a93115622b45898b0f10ca4bf4951890aa5fb002c007800d02422a4c4568b0f115e2a8c4558b1311fe127c25083830c8a154404752d7a5ae241a97bc6cd14110d3e007800d00160484549834f25cb22ac589434fa3b20d3c97292f70016003c006886b25a6240a1a7c00b001e00341a750258912123c81252fb891e36f28e0ca0f066e470297cc1c5037e105297bc08f1f12127c81252f58e22342a979c86d10d64bc6389808ea5cb12742509024a5b736d448152b7915a2a4a956c8ad15e54a9e007800d0016048492cc8ab15254766007800d00160484549832f238322bc56f4fc5805e00ac007800d00164a843124db590da21ac0474cd3801e00340058121113322bc549434f920a241c436886b25ae023a090c7af02422b6c1a78cd308360cbc44c92a515de2b3c007800d001600747e28aa908a62a848908afb0d7a24a44698aaf14be470458992591286232433f8aeb1de61bd46da89070c8a124c6ef51c182422b6c1978da8a24319ec88cc95b1c213f160908adb065e2b7c1a78cd30662019403384af08c64ab4466434f9a66003c005800d02422b6c1ed8a3711324a94577834f15f619841ea8ae703ae0cbc56f833115c611ac1ec8a1d072624d418684c7142a1ea43da8f7515fe2bac2f6851322010d3e461812115b60cbc56f833115c60f54573800f001a002c1ec8a1d069e0e4c3d7801d1f8a2a8496d88e49f8b108c186892b20f6284c3d48daf1f8a2bfa523c941119b22cc58941219132003c006800b119a2a84090894f129a291c569868311864456032802b005205340a48efb820207ca6d4c8b315bd291e09088c10016003400792eb1b52002c006800f119a2a84090894d15f622649528aef0cc2253c57381d7018e0eac49b8b131296007448688a700d200b428985ed15fe291c8e08a8f0ffa44844464da98016003400788cd154204844a68afb11324a945778661129e2b9c0eb80c7075624dc589894b003a24344538069005a1ed457585ed1b522bfc8e087fd224223044468a47151d36a609088c11b511cc610e8731069136a644c92a515de002c006800f119a2a84090894d15f61984063894f15ce075c486894b003a0eac3da8aeb0bda18ac35c8a4714da) (ReplayFast.packedGroup 6 0x233a8c3c48f12092b7e1718ade83ef07dc1a24adf85b21302466c763230d17c6007800d00162b7c46688988b7b16f42f85169901e390278ac50519c12b16007800d0016235c98b897f2575233695186472662233456d8ac515ce2b7c00f802b001e0034005802d06ce0da41ec83db118a106c50e8a370f5e0074186929d08d211ac23a8f15141e2c4c57d933503ae24d4550890709924bf437a916914314a76007800d00161ebc00e88cd15b6007c015802d06ce0f6c51b83d9143a0da420d92a30c8e4cc45628ae7255e2c3c952867b0cfe2bbc57d8aeb03ae24d402285ed0986285450c8f5b1eea297c095929d0ac14a8e56f88af161634cc4668adb003e00ac0168adf115e2c2c1b4841b001e0034005836707b228741ed8a37158a2b9c45a8b0f11662c4c9788afb061a24d45938f8715de4cc43da92a315d54bc67c38aef001e003400589410e1a1ebc3da87a91ec200745758aff1606011433285130ffe41145368d911aa618349788560a66b007c015802d266711241b452bba5762a0c3b18afea5e3178435c87549e2b2b7c5628ae708ea2c4c4a08f14a5b71c4497841e3801e003400586670c9a2b4c58781e30e1a4b6a998c8cd15b6007c1c99040a54701143328a1914be28547ba8f5b001e00340058afb03ae04ac3d7801d0bda440494ec60b0e7d233656f88cd2539445618685ed11291f8e48289070f86007c0338065001a01a4044871d037e1bb420c88e10fc60a82865c42f219536a6217834505630ac42604a47a43a2a82500c92d0d7a3cca466ca4715a62b7c007800d001644545628a4715a636a4466810100ca00a40158145253e18fa466cadf119a003c006800b25462802997c93708cd4cb614d8418a65724d44999325960e47563d78b0a940328049928ade808f47540235325915e2c2c3e18dfc94032b146d4806503e6291c5698adf0686019c007800d00162a842339325140244563418898936333a44d84a01958a36a45238ad315be00ac014800f001a002c88a814501d622645628ae7086636a457d892d148e2b4c56f800f001a002c95283e315de287435e8f8d072a2aac55889f7140226141a28e7d06e936a66d48b130016003c00692af161e1c345238ad303c62b7c4578b0b12821f0c4815325958a2b9c56f801f00ce003c006800b08d211ac5078411264a242a0f1c67d005600a40f1810102894ca617d84aa9e2b2b145738adf003e0194007800d001611a42358907120a283c38887130e0e3c52993c29b09361062883c2a1082d10c62189106a64b0bd4047887505414c8e37a8902a62b06d40894a4795be003c006800b148e2262567c02f005619c430f4a4795be2b145738395001e00340058a4715f62b3c5509321262a2b0a990c433018e1af43309140a62b4c5456f52fda5fa2bea8b2c6f722c94c56952929c959f291c57d811515be2b145738395159e0194007800d00d2002c9578b0f254a2bbc98a8da9162624dc3d7801d126a443c8a2841b141e239437687171206241c24e8d1f021a191298acac515ce2b7c00f8065001e0034005846908d611d45078b13126e241448387170e3e1c8478ad06d011e0bd420c4a4795be4a7433d8f8715de3c5435c80c7022a2b7c5628ae7072a0d0c9908347262a2bfc52388c90f820f92990c00f001a002c20d84331542253447253158cf63e1c5778f150d7204541a18ac515ce003c006800b13ee2aac9908aa1262a255c4a0801d1626203c68c532193f233fc08a8ac5129a23241f287cb15d64c7e289908fa11e1dda78acac515ce002c006800f1e2a2a84219867b022a2b7c1ca80c7068e27dc5559315121a3d1298bc92b101e235a7aac6651ea94c56562834311921edc1f24f158cf6045456f8ac515ce0e541a1894d2382232406383e50f821f2c57f8aeb0a2619943098a45149233fc4fe87771e2a0d1a988c41b11c54c3610e8ded06911cc60638730a60b087451752dfa43e28227efc6951fbd4b5e72988d0a5a7213469452cd84ae1e92965c85713314a9e365873ea537174c3d251e7886e479a2cdc5110b361562923cac3243b2824017802b24131b5c3124b0592a62c12562cadf158a23328e8c00b001e0034561868924113f7e1f08fdea383003c006800b15861a1c9044fdf805600a49234cd38d2a491a562c00f001a002c6698fdf158941e62798574958b002c006800f15be2b1483c8898a2170a6c047507992862412812c93d25bd3f7e248849325a6023a669cac515be240c006800b001e250c44c4ac595be003c006800b0f862b1444c4acd8e3a1ab2562c493001e0034005894325ad1f0e43d92ca8963007c015802d08a60da2237d04115b50d3e007800d00161ae4090c6ad1411007e007800d00160484549834f003a007c49891c11551007e007800d00160d3c00e88a7005e00b490e8afb260a4c5454d8f4122163f7c56b801f15fe1e443e187fd0c622baa00fc00f001a002c0908a93243a2bec9829315152a383c6698aa3066e2b8c1978a3923822b9c736841d259a442c54f898515363d041a7801d158a007c10f91d1060a409444685ed14a62b34261846f096246e45618e751f0e1a345694acd959a2b1400f81d5039e41e2812c00d0016003c6698aa3065e28e40908a93243a2bec9829315152a383c19b8ae323822b9c73690250d72360c3ba93170c1a))) (q (q (ReplayFast.packedGroup 6 0x1edc50e821d1db229b45378d9113fa183435c86bd1542253c95188e4a5b74cc457f800d0016003c8208a3915d617c47ef895b146e49045778513018e3634007800b001a410451c85f112b64904577933115fe396c96e52458d7a35ca90ed04115b5470633b9160a29f141c3bd508f88d2242a581d3430be12b160eb8124811f201c5814069805a007c015806906ce2b6a034c46f001e00340058069152622fc54a89c3011e2bbc5628b07211e1ecc56b508f801e00340058ed90f62294a76cd3311cb62bfa562c46f001e00340058069152622fc54d8dcd152a383c9988aff15ce17c400f8ac5143a0874186908304ca283c11e838909324b92562c87f0be2007c0338029005a4d32034d33115fe023c5778ae708de003c006800b208228e40348afb158a2a844a688c90d2a1a4451b8aeb018e144c3088a451b9a3b62562c46f15ce023c577800d0016003c8208a3908662b14792d2e9160d2b169988aff001e0034005880f25ce2c623f1c5f1003e12644828389120e0be496d4069801a002c0079041147217c49988aff011e2bbc573846f005600a43958ac516263c9456992b123821a5c9b48af315d6050c28980ff00d22a8421986bd1f2a26e455593171e662c1c507893f1b6a4bda034caef001a002c007904114722b9c998801f00ce019403489370fc62b8c22e841d11c64ba467c88428fc724dc2f884990fc53c965628b130e560034005800f208228e42f8808f15de2b9c237801f022a3c941c59321154224dc84788c9120e18dc34d508f919219fc81a89069e4b17c42348499228a2b8a562c00d0016003c8208a390be2023c5778ae7003e2b145508f2511924d7c51b908f071611a4975933115fe075c063914f1aae4b728a7c0c7136e3d6c6c18a151eaa453c805508f83ae031c9988aff08de003c006800b01d604944db89c31b0622c4587867f15d6144c7aa86b9211d4706032802b00524b62792d361001e00340058ac51542252c00e9041147217c40478aef15ce11bc00f92b1146e031c0eb8f2514b6298c7ad8985024a03ac1c58469098e0c3496e4f2595ce003c005800d256228dc0eb8ac51542252c00e91c11e4a1cf28e0c01f11521bd446087950c793c962f692ea958b0034005800f208228e40478aef15ce11bc4588b0f25624c8451b408f95ce003c006800b208228e404792a525c62bcc51b8ac5162649148e08afb03ae1be490e894b15424bf479251c1801a002c0079041147218249988aff23824bbe9778aa0a43b003c006800b15ce023c5628b13248a1cac90e8964a48b003c005800d25c628dc9528af3208228e423788c90d0e1a2c57d8aeb03ae1be43d7801d0bda1cf49228a5a958b003c005800d011e4b8c51b904114722b9c5678ac5148d49169988aff001e003400589dd1db31edc3d78a1d1db20072562cafb0be24cc457f800f001a002c21992fd1f0e1a2c5759245158a3ccc4ba8b07141e2a0c49f885f25ef1264482524583ae2abc5588a5f130a402c39c873f08d217b49ad893f160d2b3e34389411191023e006800b001e023c92292f7159d4916007800d00163f169568a92811f003c005800d1526491451b8ae715f6023c006800b001e410451c846f0be2007c7e2838a811f2bec007800b001a491451b904114722b9c237808f1f8b11a47e28aa108664dbe805936d942a37ec45f408f8be2002c007800d208249144568b0f021628dc1a7808f148d4dae49c8906811f0034005800f14722b9c03380651196119c0478a08869f11bc45f408f88662bec9988aff003e003c006800b152a2a7c6d7898512ea402c541936b141e104414d808f0b121c541a78f44a6d7019400583ef08e2373c0b58b130d721c5c3585245a48a19dc95653698be2007c032813503e606dc1c55245801a002c0078065005600a40a68149248a06d497b81f2a5c71a3c7c352b3891e4ae2958d2e30be111be1c9800f001a002c2378b0b208228e495892b3162611bc585839326bf17c4007800d001622c458792e38d064582959c00d0016003c1c9846f1616410451c92e3072611bc58585f1091e250c9af92b326b94d7e2f88393091e0034005800f208228e451b83af26be2b5a9b3c5dd011d4d9628993638d7a18329b0c8b115e54d7e00f83931f6e17c29aec7c312094d6e37a8906a083007c820446f872617c40338029005a4d742378ad7049a09f417687b326b60ca29aec5f10726007c007800d00163edc1c58a1d07762b4c4568103161d442e9a7910aa6b717c400f88ab1626123c7db535988361af446953578be24d5624792e4a69b09347db934d04f94d4e35693518bba1fca9a7c8750e36242a9a6c2ed06514d2e485889b120d4d261e39347820638aa9a2c1030cfa380a9a1c49f0942023a9a0c90d0be2007c007800d001624c448b892f15522c4c57d8a61091e4b6c389870d120a0be41c48391078e043a99fc30d08663efa99ec5f1003e00ac016933b87860d9a99cc30d0982234499bcdaf14254cc63b092f1803e22a295dc3c703da138a957c41b15ce17c4033806508d2126424f84a10986118c04781d725ea2bea73ec343153e261454a8e0f15ce003c006800b143a22dc2f8823d255e11a473e52af8be2007c1c4839102060fb273ec49915c6107473e8e6ca30f251c8c352a388360d12237c01f07260ec4237529da5fa) (ReplayFast.packedGroup 6 0x4a94577933115fe232489f8393079a28dc50e80c7043a275c3da928295b700a4007800d0016248c9a08aa08f8717c400f848d02160e2a0f1c00f001600343e18a9325ca0034007800b03c62aa4014890d0be21c3475147c3801e002c00685f103c62aa403487c507924b6a0f1c5f1005224349988aff001e003400581e31542249c58592a50cf61f145778e0d15d628e421987c7143a11be1d48eee83c700a40f18b13123647520f1c029121a36ac97a8b0280d300a448685f1001e0034005864700d22b4c3e18a9308de2c3c8b083c715ce249c498893312362a845838afb1626078c8e8446f801e003400587c31526193423747c380d22b4c3238029121a42c42f84069801e0034005806915de19943338f5514a500b63e28b06805317c4007800d001600b4323802915b61f0c1e183c1152628dc3338f8715851f0e014921c805f256c9204029805a191c2f8802f005600a4007800d00161f0c5718a930cc6199c32f864d14a62b4c57d8b0f020605142a486430e9a15c2571c7c3005a39f45718afa9cfb17c4007800d001619843248ad3161e0f3c9584ae3805a191c571933115fe003c006800b119225349774ae38f8600b42f8800f001a002c1e78a370cca4baa3e1c02d001e0034005846f80d22b0a047d1bf1a7501a63238f86805b17c4007800d001601a40168ad3079e2a4c04792e4869f1da443992fe811f002c007800d26622bfc2f88069005a2b4c1e08a390796287410e83c715ce0f3c549846f117e2a547078e6d141e36bc00f806700ca12641a78b0710ca36f448589391542119c21992671c5241b40df87c3011e23423e1c5f10932442a1a7c00b001e00349988aff0be201a40168ad3078228e41e58a1d043a0f1c57383cf152611bc45f8a9b1b9a0c341328e7d255900b62f8806908de4cc457f800f001a002c1a78adb07860ef41df8a9315ce287445f8a9f130a1f0c99a8ae31d6a4abc0eb8afb1e1e4afc589802d1276007418687ff09822a0c23492f190de241295fc0690be20d3c56d800f001a002c1e192589e1f01a42f8834f15b6003c006800b07862a4c97280690be20d3c56d83bd15ce4abc0eb8afb0f864cd45718eb508de003c006800b07862a4c1df8a1d117e2a7c4c28a9b1e8200b449d801d061a29ac78784c0a55f01a42f8834f15b60ef457387c3266a2b8c75a846f001e003400583c315260efc50e88bf153e261426184c908e20c345898b07005b1f0c1a78adb003e00ac016836908de003c006800b00d217c41e18a93117e2a7c4c283bd10ca4abc4d7c93912091f0e1a78adb003e00ac01687c3135d4ace54a89c31c8116f602291010b7a15724d7c00f001a002c55080690be20d3c56d83bd15ce11bc1e18a9326622bfc45f8a951b5e26bc541876925e1291e40d843511a10d3e005800f001a0d3c561811525664afc52352ed8376043a95fc4af068601a497692bf1556334295fc069068612bc9768dfb08de4cc457f800f001a002c45f92bf16154bb69988aff101e2c1c974c7b30f5e0fb2959c00b001e00349988aff0be201a42378aa907920f145498a1d043a22fc54a8e0f068a003c006800b069e2b0c007800d00162aa4959800b001e003452352b388de003c006800b00d217c41e48a9326622bfc1e28a1d117e2a5470789c3043a2d4c50784830ef2002c007800d26622bfc5a98a0f0836007c3fe880f100e2c1c5418413082221743b4829b0fe628240b39302869f4cc457f806908de17c4007800d00160d3c55483c9078a2a4c50e8d89917e2a547078de2869f031c9988aff08de0d3c10e8d89018e4acc30852e78a26363472d52b3a6622bfc1a784af00d20d0c08a825907da003c005800d25d90d3e56b834f25662a521a7c00f001a002c2f88069079a0d3c54952b395ae031c9988aff001e00340058a030a261ee4529434d885e087c1a6529d8e3218fa8e0c307043609927e2c74f0d613ad620e8adb003e00ac01687c388360da21b0c10b072101a603485f1003e003c006800b06c23ad47e28b13091e0e2c3da8a93069e2a546d791c1120a241c0e187c2a3834cc457f800f001a002c4a38949003a203c94e4fc586c222ac7aa4eb5801e00340058aa106c23ad47aac7b516153ad603492e515e717c400f848f14c22bcc0e1838a95e717c400f848f14c224f41c4890505f24d9a1b0c00f001a002c5798a93255a2bac75a8aef08de003c006800b15e62a4c45f8a9500d217c47e2916125ca003c005800d146e17c400f848f0716042c8e08afb06c22a8449e935c86c336bc6c1933115fe007c015800f001a002c01686bd26b23d541b080c7147147062f8848f24ad3f1675a800f001a002c5798a9300d217c400f8fc50716040c35188ab24ae2c4a7e2c00f001a002c549935700d13ad6237800f001a002c5798a93117e2a546d780690be23f149aa8f870ce2003c005800d238217c400f80650716042c31b81f12566291c46592e30836234c35c8eb4a5c7139c27188a312bd4ace2f8801f25460e228e0d1c10be13f16007800d00162bcc7e252a38f36242a579caeb00d211bc2f8801f001e003400592db1db22b0c95292e31f0e2bcc46087b725464b74959838aa5bb17c4033800b021e0e1c04481b509d61ebc19352a38be2007c0058389071a12340874ed995f64cc457f800d0016003c8208a390a26)) (q (ReplayFast.packedGroup 6 0xac9508e7d140a1ca44728b070ada1894773819719b63b62583d2a10e5223940908647005639f43fe8a0516162c1c54c86891a663ad631281971d6934ce2d9852e961720dc773852f0c492c1e0058a531526229c01f8041003a24bc2f687a5160e212c9098a9a8e53002c54981210c8e39f43fe88a7007e00f4020890d113e2c1c00e8a9b1e1e3d043a48a99256e2c3c6a48a530bda3d5c3d24121801600ac9508e7d0ffa281482b86210c3a2c3c2d9852f024238e466d801d1db2239495b800b20ae2c3c4538083007a00ec4a78937129a1f2c4618aa903e62a3454c8a1d0296226437c8ab325520382090c00b1cfa4a8430e85b3005614bc2819057161e188451a87fd01b6065c51b88e5121a227c00e877714de33fc4c28a9b02422a4c4a78937129a1f2c5548a8d153228741868d3323c5048632d8b068057002c9508e7d010e20ac41d858f00561ca4090402b80164a840158a931cfa28146e38b0b032e2304472402b8016021c73e882b1076163c5028dc7254200f40208f250e5200ac6a485290d0a189482c818b0d691ca600580871cfa20ac41d858f140a371c950808320ae18840c581970d6a239482c893b0e5100ae9508e7d00562c2e3c486248057002c9508e7d107620d400e802b0c8e2c1c54e8a5f1e4a22dc043882b0b1e28146e380830316036c0cb86b511ca1d2454c86a10e4a2c2c49e8aa89e4b002c9508e7d1076021c415858f024100ae486802a9e1f002c9508e7d114e021c50486ad0b52163c3f08b5e9db30b444218fa90a4e1874312868d1d6b0d540704ea380163b6273ed2a11cfa2822194c2c323b10b2616483289cfb238473e8455129a2b6a73ec00b0106239c73e88e11d6a3a8c4538f0f11f62d7a787c00b0106021c4b387271db319d482b4eb58016114c26684db088637ba751d2a111c23b3c4a58ada9cfb1ac46888db5831a05aa699c475260d338615382d299bf1b84589c95111c12c2e005803d0082191469e8d490dea28dc76a8a52960f22fc1c9800b114e00fc01e8041115e22ac4568aa3151a2c3c1c787a515ff24043224aef901e1de23e1c7c3127a2a344a7925895a70b0414f489980162b4a3e1c00b15de114c04288990f860f4419382cb11c51f0e005889915de114c0428a051a82238c3e182cb0b6a0c9c0388843033208bc1b5489988a62394005803f007a2c1c44c832f071922660058453160e13b45028aff21f22bbc0418aa311c6371c2da8843059e0dac585813d1c222262585c1f10dc2038a583c3d5077a41da581c453032a239257fd11714112bee0ca81f095e7063c0b64aef801628146b88a0895d716fc92747c38f862b9e005803f00822b8e3b4886f0f491f0e3e18adb952622ac5464ad390962d7a3e1c00b140a336c22d88330f8624dc5694ad786ca0da41ec823495a7239467a8a088fc722d458747c380162a3401e803f1a8a22cc5514065801601922f8c3bf046912c637c873488ab24ec47041e38866235a034c5150a1a337a032c95508a900b610d821519c100ae0058a05124624c455091f7155100a61e284831f85007e2478dc0801f03cc092400d923a0072005c1e32572007c014890d0be2003c006800b005a2bec0158a93268224cc58392fb155100ae3da802a805b00ac7aa801f0be200a4486800f001a002c9a08065160e2aa4530848f005900ae00f800f001a002c9238aeb03c6003c006800b00564ada032c029003e4d04583890d123624cc5898afb25ea2c0c9b5802da5e62412015c029121a17c40158ad3079e42c434a8afb1a66007c014800f001a002c49a891d15522bcc589402b801a002c007933d14724cc457f8069018e1edc9738a1c803f00a4007800d00162a8400f8ae7124e24b45858afb00561a1c3488aef00ca2baa015c00d0016003c0148aa1003e2b9c4968afb005600b4575806525be2b0a032c00f001a002c2f880291542007c5738927161601941e68a1d078628e41e78a3700d24cc457f8067818e4b9a016c029001600340078aa1003e2b9c4938b0b125600b2032c029001600340078aa1003e2b9c4938b0b12562c1c8208a3900ca0ea43e38ad680cb0034005800f00522a8400f8ae7124e2c2c8208a39125a2bec48a8b1308662b3c577892b1e49007e005800d001e2a840348029121a4cc457f85f1003e2c4c487891112262c2c5838afb24820f243db8fdf15de410450e8a371472031c97387c514a5007e2f8800f001a002c032801d15b62c2c1e49041003d01962588afb0be2123c005800d001e078c3e192b6803f12c457d85f1091e078c3148029121a007c033806500160e2c3f1846509ce481c0da810e8f87078c3148029121a17c400f83c91fbe1f1c1c492dd071512c6005800d001e2a84014892512524c920f1c029121a17c4007800d00162c3c0f18afb15c62c1c2588aa1124a24b44898b0b15522c4c1e4848f0f8636d448244b18016003c0068b0f03c62bec01484b126562b9a258c00b001e00345878ae3160e078c57d80290be212c45498919162629843908db5204912c6006800b001e12c451c8b0f15c62c1c0f18069005224342f892a507922bbc3e291130f8e2bac76c83af14392b8e0f18afb0be200a4007800d001624bc4948935123a2c2c5508aa916260f2457941e3801a002c00785f1005224340f1801d15b62c2c33d8e0d1472) (q (ReplayFast.packedGroup 6 0x1da479c44b58ee61e043f5806321f24d045bf934316f619fc34b8b8316c6031c3b484b4a687018c3f587810ee643e49a08b7f14da364443f864700c2144c9a18b630d061a545c18b8b0c1a1af45cf87691d92210c74a534380c61fac3c0877321f24d045bf851314da36443238e72a6831a2c7318624a1f31dcc3c0876920911e063f580630f022dfc30e84f921f24cf63da852ea1f31fac3c08b7f0c3a13e4310807f00fa020403187630ece163c50280af21f14cae3b08b8ea62f1f142974f6d8e4a18fa3c0ce9d0ec22e3c3c088471eda4c5c5bd85130eee33fc556876917264cac5c58eaf1ede2e8c49b8b9f266b1af44bf532b8f021d845c78f6d262e2dec3b48b930a26211c4ad894116ee2e8c9388e9ea62f018c3048761260f443c050809b0f2a15c2887c4f90a653db63b08b8f0ffe3db2795c6ad1f053ade0b486b48f031d843d787eb0f022e7c470806100c61da44214eaf8bda144c446926d0eed1e063c08ba30f5e2e5c7b78b8f24022e2c3f5884700c6203c3b4876b0f6a2e4c2978b7b0c3a17b45bf888d24da39a23c0c7811d393946050809f0ffa201c79547df99fe2ab446747818ec21f7c3c08b9f24022e2c46483931ca22dac1ea83d907b62ddc5b38b63061a075c3da8b67171e203c453806116f619ac0228eb90eda2a2456b8f5b017604aa728cb8f0fbe1e045cf9201171623241c987eb00c639445b383df07c61f2c5bb8b6326422dfc30e8e6389f214ba728c80f108e403c10e8b730ef233fc5568e5119a22dda728c09f013a39423efc7810fbe1e4c48247df88362e7c9008b8b11921fac423806100be11a42658b7708ce0f641ed835b16ce2d8c310830d16fe478c35e8a131b5e25fc98b8b930ec62e3a3c0c87f11921fac03f807d00c2018c47288e10f02210c3ef89051cc60f0c7a64e638fd6239446488e100c221fc031878110861f7c48284cb16ee11a45c787fd083648045c58393108e01fc03e808122f24b845b383e30f962d8c7ae910f1d5d211e3b4890d108e2e7c7318b9b0fd6238403080631d6e1d844214f5d89f234ca75bce631d6d3abe30e8b7e9cc738244238b9f00fe01f40408e63172e24bc5c58e8b160f2c1c7c14e63908e2e7c48680a1013e01fc03e80810ec221945c78e8b0f6622944728b670ffa106c4568b831d5e2ddc73b8d411eba45e2423c90d0142027c030806311964c1c5d187690ec2211c9958b9b1246398a995ce8b260e2e8c486807f00fa02043d78b9712524caa998c7eb161548365c1870d24194cae5858b8aa64b13ac2448464a60f2434487891317362e2c900867b260722c45c152ff80c21db43b0876900fe0a847458d1b0836018c97f8b9f11ca239c421894b1272397297fc8a7083601fc03e808108522dcc20b81691f054bf67eb8256a5f7027404d807f00fa02040a5814507ae02ec8bc843325ad4bde0a6814b015a044a979c0dd0c414bbe41685230fe6176c2804cd589064bbc0c58cd4a5df0ef41b252eb86620cbc60092e588462ffa96fc457069937b610e8ded21054b76224833108214b6e3ff87d2a3bb33048ee52bf8332365c95cc01901c54ade8c583f4a56b0a743fc52ad86ce0d8c0cb92aca5630cc41b192af888a111c03852ad85a201c2954c33d067e2a8a952c92b1f7d4a8638c81650d614a4e33a861ca5171c5c2c652898b6a066c038528786624a3a941c929201d4966433870b0bbd38e692486e71c723654927c44b11c5492647288e1089a3652923c34d08b62392920c97d0ef539c640c8e70a45324f4711921323ee487639092158926241a909c93d240f21ec2488904a3d346bc36091e9061d47de5b780130022005455151d9a3aa310c48d8cb2a3ab243c4938c44a3a30cd43b4833316be0cbc198905d0b5213ec3d28257237f1eb43d98848a2c3009c012877ea29b017453f881ca28f035c06f816ca27f4ad4358455b8c92032489b855b0c1d44e65b18013002a004451b513783aa1afc39c5117832e0382889cc75183e31bc61a89352179442e2b68d96a20b018402f848f0932117287cc6b51f052c1e49d8b06a14b3a2c498866d0772075c45f8a9f130a4256261906d8836239a69cc30b19d5002e0058d38a0c3002c943505980164a22698c00b1a61415e005928aa083002c90a503b801649226e3c00b1b8d409600592929fbf002c87c4fa5801642926e9c00b1ba53e7e00592289f3b002c7d24f93801645327c3c00b228d357e0058d5e9eaf002c89b4f5580164412792c00b2271352e0058d4a9e1f002c84a4dbf801636fa76cc00b20c121060058840810b002c0424eb5801640ea5a7c00b169d020e0058082807b002c01e4def801637ba043c00b010d00fe005803e9d33002c82b4041801601025afc00b16bd13f600584fc9337002c4cd4e7d80163e7a71cc00b1f3920a600588289bc3002c7c94db7801637826d0c00b1b4136560058e389ae3002c6db4d6d801635b258dc00b1635345e0058d9499eb002c6b84cf3801633d2677c00b1a2d01c6005807099b7002c677434d8016336a07cc00b19e5012e06381d7069a04ac07c89890095382e38b8f8296173e0c583c0a1013a382a29cc6b50a721ada394c4fb0e5614e403e80810a9e1c8c5c186b519ee3a62090c19b031e1052015c12100564a8473e87290d161a3c4608d331d6a2392394c00b0242) (ReplayFast.packedGroup 6 0x1fc03e805f01020cdc19d832f16e645e40708471228a3dfc5bf4e9d85ca2e2c759836d22562e0c3da8b7b0cd61edc5b38045076a075c490877300c23d3407581291eb628547608b731d3a46948bd837f04a62dac20d823506c53d3602282e5171601fc03e80811ba20e448bc823d043a1cc41338b7f13b619d486f4f478476083a793c3ab26413b0625a8d749d3b0b945c58921095e23ac03f807d16e612a48d28b6b1d0b0cbc92f4e3b901e3a72682c80712ea1de420d821106c52c2e0fe823493a3204c730498d881e22a23c0c82511c10b961728b7b0f021df63da8b9a85cb0b943c08b9a897702ec1a380dd16d50b964c6894117463acc7938e8516e63b044c68941174611c404e8e3b014212ec5bf86870eae1bd44ab8b970efa2e7c2118b0b06da1edc8958b671a0a011418684c1142a284c50889dd134e35f4134826b11f20b9442690c907ea274c4e882ac9d0b263474284b511663cae6ba8b6e8f031e0425d8b7f0ce23872793cf4713193c3619888a89d0b2e8c7a384bb16fe2e0c3388e849dc7149480b4ec1931a2ddc4a48ba312b63b424c6c4bb16fe4804343867113192c2e71d84bb16fe1df45cf807f00fa020448692010d0e2e6c4878b0b174538ee25d8f2716fd12ee71d8ba309763b42287c6c50a1e18323c0c07f00fa020445686f10f0112ee71d8ba30976045434a920111663d1c8954e9b813a026c02f814d029602b40734e3b897638ec7a38e9a9d4b1eb45b34d39860a34e274dcb830cfa3a16050809d17061bc438687569c7712ec900920d0d2a38ea6d8c9a1024d12ee25d807f00fa02046d88e85174622b49988b9a9d0b22c425d4e6f9a8a12aa6d8cf47097534161da8e9e958301141da8ac08977028404e807f00fa02045c186f11a0a2e6c33d84ba9a0b2d8c6828b8f1b620ee45bb8e09129248323c0c7811f0536c65c1807f00fa020499586671d3624343788b83014202743ab867916f622fc54a89c31c121df45cf894522d22e5a682cb630c1236c47378e9b121a199c3be8b9f096a01fc03e8081115e22ac5b78ba312922ddc7af9179117e031c2198d049b631bc45c180a1013a01fc03e80811d0a2d8c3338b830c123a947608db09d9308441334ec18efa2e7c030805f115e22ac5b78ba30e1a25144a48b9708c6200424c8fd1172536c6486841b0efa2e7c6d888d09d4b2d8c1c983b307760ee41d38b6b16ce2ddc5b7822f099a0cbc80e8de09d371bc45c180a1013a3a92742d32b0eb539ee21188d09cdf2d8c1c983b307762dac5b3822f1d3510d621a84c0960f16fc2e3888c8efb2c1c4a6877d1735351e2c586ac960f351c5838b9a9c4f3c342604d479cf639bc90086470d0e1a4434a8b631a8e23947138edf0f5e12d403f807d00c2018c3b9884325e23d7c7a64e2796fe2dec3fe807f00fa02048bc80c70f523b345c74d47a40219ec7648b82960f3824737807f00fa02045834d1b82861e9413887cc908f01fc03e80811f051e06050809d1c4e1d5a25dd32b0ead12d625a8b9b1d822e7c79584bb24021df649d8e0889771df45bf8761171e4bfc5bd8513096a2e6c7608b9f1d16211c5c5865f09762e5c3c088bf152a270c3bb87fd1d9e38223c0cb8b09762e5c7958d1b1d822e7c25a8b9b1a8e2dbc3c08b771dc60ee407d8b628f0312d45cd8ec1173e39dc70444bb896a2e6c3be8b7f0cbe1d845c792ff16f61e043b48b931d822e7c42387ff1c8217b45368cff1386297c54d8a870e7a22fc25d88ab115e0e4c5bb8e85174512ee25d8ebaa5ff3cac03187610efa4c1a3c0c06301021da43b5858f1d161e02795cf2b096a2e6c70e8ec1173e12d45cd862911562e8c49d920c9e571d843b490490efa2dfc5c784b51736027404d807f00fa02049aa8b6326ae2e5c9ac8f2b028622bc4568b6f17060f2c1e0913b16ce45e45bd92ff1ddd3cae7958d1aa6b3346c7608b9f096a2e6c04e809b0726351c0a180fb16dd4d5e3b48761171e412432384b51736211c04e809b1d2e33fc54d88af115a22fc5b78b830726040c0a153558c8e1da43b0877d171e12d45cd8847022a1a8c3dc8b670f620eec5cb88bf1a0e3a5a9a6c367015a37829a1c1cd0e710ad615a84c09caf24ec47248858ffa2214473841b09811df63b08e8b1cae1884031877d1cc612d45cd88ad1706346c0568d5a9caf018c3b0877d1cc612d472b8b9a8efb1d847458625171e18743b4877ca68324f470589029d8312d45cd89b51d813dc60b48416970f2e1c37886530c9a3dc27b7c8070ef13b0625a8b9b1c3a12d45cd8f6f1d8218fc4578b6f0212346a795c4b5173603f470e4ec19ede01fc03e808100c63b043b187650b1e3caa760c769171e191c25a8b9b108e229c5c99049035a201c3bc8cff15362ab445f89750726106c97f8ec09edf12d45cd8f6f1c114cae3818f829477034435045ef947617ba7b7c07f00fa02047058f6ea1f3203c3ef87769edf2e0c71d84b5896a4caa79cc6bd14d32004534478180fe01f437a8f2a896b3a747b78b83096a2dac43f87730f021fac42388a700c2018c3b4876d1726210c8248ad708363b2479c8cff155a25d487c4f6f896a2dac43f87730f021fac42388a700c2018c33f86750cf62dec5bf8b8b0ed21db45c9884320923ce43ff8ad719fe3abc20d8aad1ede25d45d190f99d2a2e7a25ac781096a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x297c446873d10964c8a42dc773116e155411f87cd167e2e8c04f809b00c222bc5b7824d091e0f14726827d065e0ce411c423f847e1ca63d98b66847f08fc4868b3f17461ebc5cd894716ee0ee47a48a9d06e62a6c6e68a951b5e360c1728b8b03ae24e45cf866b036201148e081290256099c052821d16d61ca442d8dcf1bf22dcc5c989ed866233e242dc2e51716024456586c10d861cce4bb89ad01991ca61728b8b0cd64d9211fc7af17360b945c5866b03621ecc5b383bb008a1ca4727809f01422cfc5d188650f662d9c45287fd0ef21ddc720821d0a062dfc5b5832f047d1ca659f8ba305ca2e2c5378cff023a2a6c13388bf043a24cc4928f0516d62ddc2298b9e847f3a2c30e8cf9035906c60d88b6f047e1ebc67d423f83622dbc11f8cfa8b87225c5d187cf05ca2e2c0488acb03ae0c2c39e873f0dea2c1c485885b08d22a0475984c28aaf2cfc5d1893d04b73964978423f972e170c54482e5171648045bd85ed047a12d459f8ba3047e1e9429b81b116de3a743358e8b00fe01f404087b716ce01142af8a291386383c2ab83ff04b6243449a892925e22ddc5cf84891e6e2dcc240917887ff2cfc5d187fd1c760ffc5cf425b967e2e8c11e84b50f6e2d9c1728b8b16f617b43d287730102225c6cc825b16ee449c4a18b7f24be240c2a98729206d155e1728b8b172e17b433580450abe28a44e1877300c2018c5c988430ffe155c7dc88968b870b945c5920116f617b411e84b5047e1e9429b81b116de3a743358f751bf6157c76880451d1d08fe59f8ba303622dbc74e920116f61dcc74582e517160184031884b10ca21bc5cb8b93108617b43ff8557111a2a246fd823f1da23a3a2abc2e5171624344948e44847f01141728b8b0bda19ac4be8f5b1eea37ec73491011da22dfc2818b9b25262e0c07991cb024d06c61728b8b24022dec3358e8b167e2e8c0d88b9b1e6a1edc5bb8b6703ae0ed4022823f109621944378b97172617b449a830d112a2a244be8f5b13ba39a4095826b16fe02ec0d68620847f48045bd81b117361edc5b38045167e2e8c79a8b7705ca2e2c335823d096a1e9429b87af172e17b449a8f4d0abe1bd47ba8dfd15122e7c4078d98836348045bd823d1d162cfc5d1811505ca2e2c25a807f00fa017c04092ff036208fc5bb8557065e35ac19b833b22f22dcc070873109022dfc4fc86210c4a33fc79d85bf89ea1e922abcb3f174608fc5bb848f24022dec0d8804525fe0b945c5866b047a12d41c880eb0aae26dc5148a9502523b4445f8733172e157c4328ae48aaf06c4040807f00fa08fc5bb823d167e2e8c2478389077a45e497f8e8b1c1e4c84240c21d167e2e8c5a98345173e106c49e88e4847f48045bd81b1008a2cfc5d192ff05ca2e2c335823d1d16075c4998f49152a2a7454f8e0f06e6261409480eb03ee0e4423484990986131c5b9841b08460c345cf8b97127223920fbc07f00fa0204197833722f2420c5b941b1967e2e8c97f836d047a1dcc1728b8b162e027c04d807f00fa0184565808116ce06c41978d6b066e0ce48bc84ef16e608e413e83c50f662ddc5cb8933083a3b4454a8a9f1c1e261492681f715be3a0c11f41b196ce08f459f8ba303622ddc188c48f1bb906c6040807f00fa2d9c9819179167e2e8c97f920116f60db41728b8b0cd608f458b80911596075c4998f49152a2a6c54e8a9f1386383c7a08a2d06e6297c4c29307072203ac0948e8726560b8c12089d313b226fc4ea89ed141a155c0d8848100f6107473685c70b8616fc2648e7f0ab20c448e78ce88aaf0b945c5809115961cf48c985571322087c3bd532b85ca2e2c8d193219d822dca983c2e5171611a424c91a316e54c0e59f8ba325fe0b945c5920116f619ac11e8d93077e03ac1c487b308d2123c5cb8b77125e3b440eb8a9d153e0dcc4c28125098602ec20d8364a5ff0e4c1dd83b907662d9c5bb8b6b091e0cbc7db5201847a390e3da8b9b1c860b945c587b1172e1ed45cd8ed1152a270c8958e25896a2cfc5d187b1172e028404d87a510de2e4c74b8e251d1144ae2a48e1c9da319b449788be9d3b0e8c1d38e8f9d1e2d9a3bec8af0ef92cfe76887b524022dfc3f58e9d16ee1dcc02f806326062cfc31092ff129e4c1c5cf8e3b1162020403f807d22f2018c3b987eb167e017c5c18f7f252602ec0708503022a44ac3db8b67043a43ec4ebc39713ad4c1e3da8b7b1d3a2ddc4ac8b9705ca2e2c2f6894f173e38ec03187730fd648045bf93031e7a2d8c3db866b16ce01144588b831efe4a4c05d85030a5e44042a78a2914623dd432089c313422a24075877f1d7209740935303a4022dfc33a9302a5ff42bc70880e0967f006459f525f8fd6017c0318f7f0cea4a4c87a8e110a5e483600c80e0a4030b945c59201173e244c71d86bd119e2aac4dc8e6505ca2e2c32e8e78a4033a745bb894f0f6e2d9c040807f00fa3cdc8bc88eb013e027490084eb09da106c22187b5095a2dec1b688b11dde0ebc895520185ca2e2c1c983e116c61cc473250178d7a233a7a6c045076a075c18685ed0e7a296c52e89dd1eea3d0413591010eea3aea78fc2e51716197c336866916fe2d8c8728b7a9d67061c674498999d226240244e9d9d660db425788eb00fe01f445588b117363a2c5c1912b1e3e3a7476084a89e3f3c7c1728b8b1242) (ReplayFast.packedGroup 6 0x2ddc0268b67076e22fc54a88af1b5e23445b792eb0782194a4ffc2e51716191c32f8b8725e62dfa026c0ed16c60f5c02683a10efb2dbc197877c90b736bc329477d81da2d8c4568b83049a040c1c6404d81da2d8c02682e5171624943be88be809b0b945c58669009a2dea3bec0ed16c60f5c1728b8b124a08fc54a8daf1cf62dcc198865381da2d8c1728b8b11a2233c20d86bd251e2dfa16dc2e517162e7c492823f167e2e8c03f807d010245e470b82db16ee10cc55382e5171624942e18b6701da2d8c45f88ad0c8e22bc5c18a9725f5170e21992730b372aac46842db967e2e8c0768b63035a09b61e38e4e835b027c04e806100be4c9427640a1973606b45bd82db0b362d9c1368b7f0142393c0768b63167e2e8c1e38e068143020403f807d22f202845cb82e5171624bc59f8ba31c2e197c45f8a9513863cbc5c98e0f16ee22bc8418b6f16e61264978426d810201fc03e82db22f2166c5b382e5171602845cb8e8b01da2d8c030805f0d1a238447287fd04da22bc3298b6f17063b04776845c8b3703b45b1859b0796393a2cdc2db1c9e2cfc5d18e071d1612d4030805f11ca35d422e4557848a0e2225dc24d0719120605986b085b702845cb8b3f17463a2c0d888e111ca2ddc3fe841b09020b6a026c3d705ca2e2c04e86470cbe013406e8b7e89030b945c5892f01da2d8c59f8ba3076e120445f88ad0cbe22bc5c18b7f21ca2dba240c30d15362a7c7a089851c4d06b61728b8b173602845cb892f167e2e8c74585ed0cd223843fe81ad16ce09b45b581b116ee0edc6cc83ff9af622fa136c2e5171624bc59f8ba31c2e087476e41ad967e2e8c7458b9b11ca106c05088e10ffa0b945c58669172e24bc0768b6300fe01f404081ad16fe09b48bc8e17117e2a544e18e0f0eee140c25d862484db06b45bf80ed16c6027404d83d701ba053433b8e1c835b018405080630ee62cfc5d18e8b11c2210c3fe82e5171619a45cb85ed125e144c0d68b6b03622ddc1ff8a6d19fe270c6a98a9b150e156445f888d0a6e3a84425826d1ff10ffe745931e84b71ff472041ad85ca2e2c334892f167e2e8c70b92b3117d02861728b8b167e2e8c3d88b7b0cd2027c0508865114a1ff43d98b67120a38bc74588e504b62a544e187771c821de42818b7f035a187212dc2e51716096c0d88b7712660edc45f425ba20a393a11fcb3f1746203c7288b9683fb122448241b1927a3502076c11505ca2e2c0768b7b047e096c5b581b117361ee43d88b67172e0eec7688a9513860ffc2ab8b9f0b362e5c25a87a5090207f22cdc1b1173603b48958b7a83fb2e6c25a80a101361e942b881fd1d2d155e1728b8b03622e6c0768b7b0f722d9c1dd87b1172e3b4454a8daf125e08fc5bf86bd101e233a0fecb9b00fe155c6e183eb04ae005c10381fd1bc112065cb877300fe018c281853308c23a2400d8b931dfe095a1ffc79b0f32389212dc48117363a7c59f8ba304b621bc2408b9b07fe08fc6fa8b7e890308fc5bf82e5171603b45bd83b30f721ec45b38b97043a3b4454a8e0f1de9096e0768b7b1726096c16dc7b916cd096e11f8b7f01da2dec2cd8a6f13fa378a11fc0ed16f63a2c59f8ba305ca2e2c03f807d010206c45cd825b172608fc72192ff04a609345b382db22f2166c67f8a9b1da212022cdcf2f09031ec45cb42db8ee612d416d8d8714090b6e28e8480847f03b411f8b7a84b72cfc5d1886f01da2dec745811500fe017c12d8019003614742a190370c4a3fe407087b9065e095a12dc0ed16f633e46b5823f8efa2dba0d8ce6501db06c411f8b9704b62e6c0768b7705b63a7a240c61d209218921bac5130d7a43e216dc2e5171624d40eb85ed0cd6024456583b5008a0c347a6826913c237344ee83731aa6285c544812b2202157c59391e3112e22540c1851105760b9c92840ed84b62e6c11f8b9703622cfc5d18f3516de3a743db8b67008a0b6c24480ed16e638ec2cd8b9e85b71edc5b38b3f1746250c04f809d00fe01f404092f109d62e4c1ea9179043a3dac79740ed84b62e6c3db8b67167e2e8c79a8b6f1d3a250c257823f172e06c474582e51716027c04e846909122dcc2cd8b9f125203b42408b6b07aa3844276841b11a22aac4be89dd1eea3cec5b9859b0ee6018411f806310922cfc5d1825b17363cd45b78e9d12860b945c58b970bda19ac0d88e8b096a01fc022848104ce157c5b585371c221e940d691490fe903b61728b8b125217b458b8091159627e44f989f719fe3d044ff8aab1d7222341ba88cf235e0b6c07686c123d21de43bb85070059166e59f8ba304b62e6c79a8b6f1d3a06c4745807f00fa020479b87b722f22d9c022821d1b66120212dc2e5171608fc5cb85ed167e2e8c497885b0b362ddc73b893d1e922a6c7a0825b111a212c72f425b967e2e8c49e87ff04b62e4a2cdcb3f1746216c1728b8b047e2e5c49785ed0cd63a2c0eb83b91e922a7454f8a5f130a1cf437a859b0ffa1ffc5c9886f121611a484a459b9c9e0b945c5823f172e24bc2f681d70cd60ee47a48a9d14be1cf437a8b3f1746216c54d8f41111a212c4858469112e0c146cc8b670e7e2a7c4c28a2d0ee612d40308063049a1e9429b90a50b36170c421485b85ca2e2c11f8b97125e22dc2f6866b167e2e8c5cf880f10b62ddc4b481d707723d2454d8a9d1e82)) (q (ReplayFast.packedGroup 6 0x3a52378cb9705ca2e2c33485ed00c601345c782e517162ddc49a809d15363d046cc8ea483ef017c0268789171d026e400809a8103082c502833f053d018e0fb8b9b00c62e7c704804d171e017c4da87891acd018e5cd809b1cba018c5cb89471e11018e04d87fd00be20045c984b50102018c45788ad16de2e0c247886f12161fcc660928a8a7301141da826a80bf01345c7846500be38721a9c33709320e2202fc05f172e028602687a7171d027e197810307820e3203ec01701c1017e0268b8f08ca01345c782e5171601fc03e8081125e19a402f8dfb117e027c29c9178813f0b945c5892f0cd202745bb88bf115622bc5d18b6f25fe3b84718409d917e01345c783ad076e25ac5b5405f9c12028404e87fd0c521bc40268b8f096a027c4738791096a018402f88a906a627fc22e409f85ca2e2c2f68669014202745bb8a5b125e22dc43f86290de22e7c4b488011726027c78c873d0d7a075c5bf90d516c5027e37a8f60813b02843fe896d173e20045c9804d171e12d404f809d00fe01843c888ab174621bc3fa81ff053e122408d84030662138c13b8b2293ff22bc795496d8c521bc46b38e0881432a241728b8b125e17b431486f100fe01f4040809b111a225c5cf884b014225b45c9884d26822e8a4b6c04d171e12d403f806110561fd48c4879103fe110c14f40a1809a2e3c5bb830d1d49026e04d80a092d72d9c1178ea08a730ec475244658f522e6a1cdc913119d026e0fb8b9b12d6020403f807d03ee2e6c753917912da2d8c29c8b7f05ca2e2c32f89251196018402f83ef108a11945558dfb117e020403f807d22f2027c04e809b00be0e4c1cd83ad16de2ddc19d84e301ce0e0c0a1496d92da3a9c5b5496d8a722dfc1728b8b124a0ecc063885b12d73ca45b9485b88524b5a423c423166d211621488d08a7314e43e4c04d0f5a2e3a29cc04d171e232c25a806100c61f2442380a11ad60ce467b832f0a4a14e4119858b0f221e9c42247c983ee399a394c20704ad08fe10388a8847302ec1b9812a83ef013476f41ad928642ba076c21d1d8d013602680a1896a22a2026c04d0fd62cfc5d181ad04720d5405087fd11ce2e7c407823f127e2e5a050c0a1035a07dc5b3833116e62dbc59f8ba3009a03b45b1872900b6243449b893f12862e7c5cb8b77084639ec3bed337166d1ca60d68239017603b45b1804d1e7a2dfc323869712d908e60768b63009a06b41ed83350142027404d807d028605343418112835b02845b78b3f174601343f580ed16c601fc03e808122f206b449b88e111ca1ff420d823916ee42bc1f08b7f1d361a5c5bd85131d3e0ff61cb8f66847306b402687eb167e2e8c49b88e511c21dcc030805f00c612bc22e83fd0f5e4bc442141ad809a2cfc5d18b9f035a24fc4a18b9716ee203c11c41ad973e01340768b63167e2e8c11f823916ee0f840d64239810201fc03e917901422dbc1728b8b072a24b421981f716ce087475f834483ef1edc02640a1809a1fac0768b63167e2e8c3b982e51716027c04d807f00fa018402f80811e6a0f3c197833706720cec5bb917916e6117411c80a1070a09f45b381f713ee2aac39490b311ca2dfc5008b9e8e53013459f8ba3126e24fc5cf8b19172d028602680ed16c6027404d805f0296050c34780e6809b03b45b18b3f17461dcc25a809d0136017c5cd804d014224e445788ad16de2e0c08187291ad60cbc19d913b0a9e34f432280e711f6346a394c0ed16c62e6c4578b6f115a2e0c0818f1f167e2e8c02680a1127a2ddc49c8b97121a01fc03e80810e520e4c1e083cb117e45e45b38a95153608741868e0f1b9a39b41328b73047a384a394c0ed16c62e6c4578b6f115a2e0c081804d167e2e8c05089390ee6027404d814b071a1a0412687cc85b707fc11a426d8892239a050c04d173603b45b182e5014221fc4b4826d009a0b94050887f12d22e6c0768b6305b622bc4568b6f268e2e0a16dc2db009a0b94050887f12d22e6c59f8ba3013e0274030805f08ca396427142db809a0b94050887f12d22e6c0768b63167e2e8c45788ad16de2e0c0818e30814301345cd8b3f17462e5c4a38b7705b602841c983b707421df45b340a181da2d8c5cd82db13fe01345cb8b9f121a22fc54a87c91736013448680ed16c627fc45f8a95096a02844038b932072226c44f877305ca2e2c42d896b0d721af43948b7f23ba2836346862092d701344868b3f1746251c5bb80a1100e2e4c25a80ed16c62e6c4ff88bf152a216c6d7889b113e1fd43b9806111a6373c20d8b73053a08d44b5836a90b7360c0768b6305ca2e2c05d80dd16fe1af430747c99b5e360c4e180ed16c62e6c16d89ff096a013459f8ba3173e2e5c0508807172640e444d889f128e2ddc48687730f920f5c5bd91dd0e52234c6e7841b16e64a1c5bf8d370a26084430980bb06d51ca61728b8b0d721af45bf865381ba189216dc04d172e2e7c59f8ba3128e2ddc5cd807f00fa02048bc83ad08660b6c329821d0e51194e5cd804d121a22fc54a8e0f06890b6e5cb8b9b05ca2e2c33487b116f5028659f8ba3009a251c5bb890d173603b45b188af115a2dbc5c18f1f0f662d9c1db85c3117e2dac54a832f0782216a026cb9b01da2d8c59f8ba3013e02740508b9f05b601341e98e5909d501360768b6313fe0b945c58925047e) (ReplayFast.packedGroup 6 0x4cfe4a78fa4a6630c348f1532b844a0d8a992c8e511c24c8e41b9056a643013c2b8531f8532004a985ca0707e94c1e3d293038f56154a97fc87b12094bee6e388e6a5df105c0de816c8883110421f8070a5db239c975c44d089601c2970c8e511c211346e350679b8e419a96fc94518dd492649c92489c73254471c42b789060e2215ac2bb05690ac615b82b0a56b0a442084f3f8a263cfa824c40d2091013602692dea513013494452ad809a4ab2958c04d256138e60268e38a49301349244065809a0192005c04d001541860269060a0b3013482c5057809a415a820c04d208140ee026903a9b8f01346e35025809a40927efc04d1fbd3e960268fa49ba701346e94f9f809a3e7a7cec04d1f393e4e0268f929f4f01347d34f87809a3e1a6afc04d1abd3d5e0268f569e4b01347924d4b809a352a787c04d1e1d36fe0268dbe9db3013476c4841809a2102009c04d002500460268010802b013400a507d809a41f273ec04d1cf93e860268fa0905301344144ee7809a3b9a6dbc04d1b6d36860268da09b2b01346ca4d71809a35c26b6c04d1ad92c6e0268b1a9a2f013468b4cf5809a33d2679c04d19e534b60268d2c99df0134677404f809a013a028c04d00a1347e0268d1e80e301340384cdb809a336a1a6c04d069903e602680f8a567105c2088af3837a2bca957c34506921dec0c1859f13214a5641287f6a517013436c86d500e149d633b8622a4e30374933c1950c4134c61e080dd1a61497e4578242a4ab02b40879255007949662298365015a043c3e192558c7a140430c853500da038a929c04d04fa1ee4028525187964332923c76d0ed62a4a900c04d20ae238c8f4c2cf06d145b6026801522d93df6026871b0e3a3df28e0c9051b660e423aec30d04d2277450a88468b5b1d643ae85ad0c0146be02692ae9a63013494783671a620b348d2c19b08c5465616882cf06d52e3e5c79183a66e39ea816c0d907a640b28c0c6bd1bf145fe3b5876d143945c602689051206388c0e2849f22e145f6026834d0fe945ee31e86450d0204328bbc04d00e233cc2bf86aca02f244c80b516f809a00548b75165900225fc7dd888ca293175c895c6b71aee1ab4882c18f1d1543b68768923124a323a876cc91125232a2872c923124e30fa865c0ad02193fb60e28feca16f013436f86e300e1429619d80171a8a0f0c0568b46a12b1b5435a429f8ff21fcc17a829ea0c701340098011002a283a82fc7f30fee1dc4824c2f3053d408e02686db0dba415c7ef5021809a491c470501da3b232ba7dccc19123630aa7b5c5d309f616327b3c01b0b0e0a827aec10907213d5600c810e9e8b21ec4854e8b83763a2a79ec5510bee496279dc19103dd3cde0e28f35837a1ac2795c161082d3ca62a2863c9e3f034407e81469e13128424f91789e0b17a428885589dff21ac4814eed838202e2771c5cb22fd3b863258d729dbf18043aa4edd857e0c92763c8b317c53b0648890f89d7f19ec31e49e592521af46fc8aad14ee34a46938f41155625f440390f91d522234447850d0bca0b5c4f24eb38b16154a753c5a70b1d3a96612821d17913a868108bc69d3f0e541d48bc69d3b07042514e9b8d6e1ab40c7816a9d2f01ac3794e959852203c6124e8f818e216a745c0b302d5382602689071c12240a740cbe717c62e9c5f2839f08d62e2a73fd023190539de289865d1e7d399e02680112075399610e80629cbf45dc63e4e5d852e104272cce510d6e1ab40c785ad0de539462e585a30c05393e23086b70d5a063c2d886f29c8b09241c44ac5818e0eac5624e43832e119a71dd0831be647ca717c49f1c31389638f8e1d90ea240a70cc8771209385e0268013002a00445504e098382347a703c71b18d936ce17c82e49ad7042c31f42e5809a0b9268dc04d0e4241f4009801123ee00fc01e839094cf45dc533437592520dd2398c3af0e612e6e3ff8b9a972f0edc5cb45798ede15e25bfc66d16fd33ee405929499ef0cec80e4885809a062c038488191022212671c3a925c12e8e40792a4805b00940164b9f92564cfa034c02500d12e6e48f9270972f19b467145798af24bba5c9c92122f52e3e4969180971724b48be4b87812a46525c1c4f91dc52dfe1dc8ce2908f24ac4234b7b8ca245925bbc3a921952dce498927496df24848d24b6b8cba43b25b3c65123052d8e2ee905e95d702645754b3f922a3d1258bc76d20c52b7e3b892b495a70f149854acb8ce248120d4c33724cd02a60d480a8954f1d9485b4a9785e24522540c7851eb90ca61058328940b07fc56949ff816649524dac76924a525b6026801300220054554496b90de1fd23f5c0b325d91f260268011002a004c5af46f1849a2f7225ac3cf07962f444568bdc88cb013470c42e580263d520fbccb3014322c463c405f84661e42026c04d171e017c3d58b7a813b0c347078a13164d026e4d08a488123110c4724081802e08ac6f0407f8866018e1ca834480bf028402f4061867a22a202fc04d171e119470481f700c62e4c02f84b500fe01844378cc10fea020467c406383ee2e5c04d8b9f0fd62e6c03189b511cd018e5cb81f701362e7c3f58b9b0de2200c40282e5171619a403185ed08360b945c58b77126a2c5c0488acb013a2a6c54f8f41130a1f245b3830d24ea0edc2648851109e073c74047eb8fd6))) (q (q (ReplayFast.packedGroup 6 0x4f161298a8ca78704241c393b5278337843d253bd9156072c4568c7b065e4ef49dfd3bb0c894ef619793bd1497292c1c853bd865e4eee0848eaaa77317b464a53b790e621c473353b590ce21a4733525b988a24c465641cb865e072c25093b524b527364e68990a76b042c1c8872112164a8e390810b0f46191292dc1cb09420cbc456925b07220d64951525b865e0414755cde11151381e06291b88d93162c14f43598e3a31b216bc32f077e3eda0e5c78b115a0d64718925b08d2126424f8e07276a2ecc5788b81167a30d460f93b11c420ee42dc88790e222f44755931b18f2108c0e582d70982284c6d789a71b9e39ec15783f70b4205ec4bb8a510e5622fc33386c885af0ee41868c750f623d2462441cb88462a5454f8daf134e26146e78e7b055e0fd426084c30302168416b81cb19d54ed6703925b093e0d6438693a527674ebc32252a5861a4a929d7c54f0aa2004402053a584a61db400988792001381e92d849f093211a41ac8e310f1622b445b93a9274a2ecc61a901118de0ee47108bd1272631d49d788651206381c9d8c0150022004c58753af877222b460f846911fe3d4463c936d17154e9692d849f06b24e9447e88ff275a154432253ad8f921e5432253a5915a0d64718925b093e4ea4234878b065e4e941c68d9307264eb44818d1f10f221949c59265002225b48b7801322724e4c00e53ada4b6127c705c71f1c154ea648693a32752240c38f907d24ca4eae499896ca753347c43c8865271649940088013274f24bc00e53a59c4611929d1cc35126631ba92dc32f06b20e44456925b04aa0b9438f8e06a4b70cbc1ac839104aa496c172539584aa3d5c32253938cda4db499851319b9e0fdc35c9130a713066407152df92620ee47a48a9f130a2a6c6e68045061a150413584c10176084420d836a972f0cbc1df8e4486b30d640849399172e37843d285510c764e4a768c0710a561872764c06d032218043ab4de18eda1dac01e4b9786b204241c3825524ba40ea450cde101c601ac11a45418776011445f8541024d0dbe1dd804506de22fa1acc359115a2e5c24f88a0972f1e2c4568bb325be30d41ac86f5021e02cc056939901d60cbc76483bf17a22e5c63c8ed118de1c1c6364ed18dea2dfc35c86bd18da316c38d86b50c4a33e47984b9797660ee419788b719f224147b28c73127224ec6388c75202231bc5cb8ed103ae1ae454a8a9d13860dcc74481250a06182c3128c5a9d930cbc76452df86b222b419783bd1d934e6c450ce071ccd0b1e163832686b322b49cc8359186a123c48543598f16043c00c83591142174c9ca8552914322b49cc8eab0f162ecc1dc810f015a005c19788a118923d2454a8a9b1386373496f87a5047a0dfc1268bd1008a3b241b352df865e1da43b0890b18e631c41be8b4706ce08443d992de91434e6419788a10ec2242c1be87b9168d22869cc832f27110d66456939906b2312445093950bbe4e4a450c8ad06b2312445093958a8e4e4e9a08e66914322b41ac8c4927323aac3c58bb30772043c0568017065e22dc9a08e670bea404445f8a95138633e463988a127131e943d5837f049a2d1a450c32f0ec2240c4858c7106fa0d9c10888a125bf1de43ff8c74a48717342a943598f164e6408780ad065e0d641b3837d12150d66456878b021e0cbc5d993991d560ee47a48a9d06e62a6c6e68a95138602b4108924306ca0d6462d8d371eca31c2921c8b724860ee407583bf06fa2f44484906b008a0c340948c7503ae4b7a1acc8ad0f16043c1978cf918e62ecc9cc8eab07723d2454a8daf1386155405688b708360d649c48c791206237449d86a10c414e266828fbd18e21e9c63a478b865e0f043c59389272603fc9cd903b272a4e86043939f8eda22a29cec22b06cd4e569c980ff27120cbc1e0878b273640ec2a69394a737095424f8388a72b1e2c9c980ff272a4e6643c887b1ccd4e563c5939301fe040c3b587a5070e09549c4939520754e5e4868904a72b242c4568e06a7274e241e0832f071a094c01f93918ed622a29c7c96912054e36029869902914e2e83e8644a713033c07d832f07820e341268017065e3d945a347538292050c0c481f30ea6240a3c5c78b07820cbc45588ad18f6433404f810304aa09341299385007e033c89d80b900a606f40a18f2509524e1e0f3816ea70b22ac12a88ad18f6040c2a78645038a4e0a3c5c3c1065e22ac45688b70f1631ec866809f0206095424b93839e4a32223c5c3c1065e12641a9838b01fe03ec12a8fb704a60b9401e88790ed64dfc482871b0e2217543c58445087a111c224816d12d2106481c82a08f170f040d48e2902da01ac06c82a106d61fcc3c58234a703302c3388faca6ff1264485537d85d60c9a9bdc5b5129e4dec27484e5032a0f8403882c5082a10447e381b3067e1b440b6537b8b6a0b2c038818f0242104c174833d064e209415052cb90b24b2a9bcc3c71c554dde06c8364a6eb11442278070a6e71ac435681610b0601c29b8c4c11be60d129b4c6750c793fae2258fea9caf1b8472b5367927636aa9b0c3a7175a0e845d443a787720e9c60052698ebe49a43aa535f9b6e4c8c9aec8e311c21ba482b535b9e5e4d666c08b52a6af0b0c15153559d763eec73d5347914e0cec19c87c90f4a15345875341893e3d12998c9352661) (ReplayFast.packedGroup 6 0x95400b88b7037e41047ab8c950c8224bc4928cad196635c43d886a284730954486838b1c5606f4792939502de41040c7818d192a24940e5c8e5196505e645b8c4507da24cc1c5838d192a06f412a9041272901ee45588ad0f16072c5e18c7b00f61bd40bc825b0a6e154431a863b0a92388462c8be1008a0eec11c93cd188a0ac464a870311563222158c66f1266075c5bf8f490d722a6c54e8a2d06e6157409585030176182c30f8c6a847318ec7108be10776152462c80450cde153c31a8e99065e0e446d38255208231147ab8c951266075c0df8f49017208e454e425b9156072c4568c7b02f201ec197825b0e662a347ae825507720ac400847418a0615cc28047338ed63d7a1dcc71519110ac638c8c8884b722ac0e588ad18f601ec0e2825b070e09549c1425b9156072c03d817906ba071423486f5115a31ec3c58bc3065e0d0c3d2876b0ec22a3464f80a302123884320838d17c20e4c1de8c450e8232b43d883b918b23d240228a9515362a7c4e18dcd130a0ac4399870b04b60bb4008473398b22f0c7a48a9d14be0dcc3238ba1162222dc64a86a303ae2dfc304812b23260614399474192624f2a2f1cc450c8e2f8464f86f517422c445e188b718b21f3402283b91e922a5454d8a9d153e270c15e837314be261412d8c950d46075c5c58b7f0c1204ac8c9818512f1096e33887490e8e31ac12d88a48773311448691d9126632543a088e1264648da1aec1c50bba0bec180c011002a2a320bcc07b1156072c4568c7b04a61db40bc8e2105ae18ec0e8c0a90f4905e645581cb0eda094c03d88ad18f61e2c5e1832f116e2f840bc8c590cde01140e885370aa218d431d8391071a071400982f3041e0844115835d193e0c045368d530aba140c289927a86031dec69b850324f507463b68253065e1e942ee80a91f56070c73393b520ca08ac3e641799156072c4568c7b0eda094c03d832f0a921e943d587b11096177464f8cad01523eac1c481c31cce4edc1de9065194e311410887ff126249bc3bc40a98bba071417d801280f7072c45588ad18f633b42a48c590f162f0c9de85510602478c5f080450eda094c0fa93cd188a0ee4337853724b211a45d08b11065e22bc45f8a9515362a7c4e189a71b9a28b44c281d10aba157c15880eb0b3217841c69255033e125c617807b041e09fc1fd83f5015205e44d8407b8cde22fc54d8dcd008a07d44558b5d174222b463d821104560dbc1358c9f05b2497c28989d918d601ec6b285e31929495628188ab0eda22b463d854918b2154445b8d1f00260bb4179820f042208ac113835d193e1f34289877918d61ff46b28625114a39f44b151e384a60efc71082250382399c176925283a30ee433788bf153e261454e8373153628b46e68b5d17422c4463d8343008a15042ae855f025202ec281859903a2075c64a82b11cc225dc4d691e3017e31ac3388622a3c7339c28280cc85630ac4183826a860322ac3c581cb17864ef44568c7b19da15449e68c450772152462c866f0a9e14dc92c8469151a0424710863f17c2011445f8a9b153a2a7c516837314be26142ae855f0a0616641808c6b0a263d9464f515183a24542180c04516ba2e84588867101ae325431281d723c6178c35c812902561ce42618307060206bc0c18cea99db49649de84691156072c4568c7b0f162f0c9df9255188a0ee46768a8d0ed6191431e80eb03820df41c393c30c8e1e9465682fb276e4b7c7338ca7117e327c2eb8a950a02270c9e9c5031d1133b645581cb115a31ec6768644a7972f841dc88b710fe4e4c9e987cc99db22ac0e5876d04a61e94425878b1786495462283b924b24ef423488ad18f60cbc07581c106fa4f0c9db8cad194e4b7c64f8ced0ffe2a1c54a8a6b1e922f843dc8c58a5bf1eb43d58be118b219bc96f5255915a22ac0e58c7b277e49649de878b17860cbc24183bd091a122c9e6925527961d843d58c5927aa2a34129822b071a1e941078363276e113c15153d58cde1d84197864501d60e1c2a087a50176175c1b3878d0a014f2e0e588ab193e0cbc4568c7b277a0ef424693c7195a49543c58bc3077609649e693bf24b222dc3e68f7318d6199c45f8a9519da021c3b586450c7a0e1c809856d0bae14029dfc1090c8933b653989c304a61db41c687a510964edc65387ff1a521de413f8ceca4ab072c455832f115a31ec9de83bd091a4f1c6568483185e4f34245925908d21e2c5f0824d1c4204246f087b90f4a1eb442593b70bae329c92a8087044a494c107831f054549564558c9f0ffe31642578ba11622006c28092550a0634fc7448cb314ca33fc4e18a711ade2ab45438d29055e23448d0888f050a10b41875259a77a22ac0e588ad18f61e2c19793cb277e2f841df824d1c4207040848de10f721eb43d98cad1262311422993cd06c6154411287a50bae49629dfcf65277d4f463d38caca77f22ac0e588ad18f60cbc9e893bea7a719e464a53d1839622ac64f88ad18f64ef49e588b9121a1e2c5e1855127a231ac9e986e1192a24cc62293cd891a4f329e9c8ad039622ac4868c7b277a4f2c7ce8c88a7a322ac4568c7b0a92316402285370a26157451489c31b06390430687fd279f1ae447053cd88ca0cbc1de848b1cce0e329e5ccb323b2248c246848b195a4f1c2a893c980264eba9e3d3c30c89)) (q (ReplayFast.packedGroup 6 0x271c67381d90346068405544bd878e040c12684bb1b8212f419c913d06ba07ee2a787a4839722ac4568c7b00f6072c0728103227619f4775863f0c82014c385870f15a64f220e5cfd9099603a40cc8c890e061ac20a0c8ab115a31ec03d890d028207ec0e58cad125e24c464a8c450f16005c084833b09961d34074806b0322065c45c832709d2123400893af0e164efa45cc33b04aa122c7ae478b81ca039c081913b0cfa07b403681990c7e096e3af870b0c01072e0fd81411172243445588ad18f601ec0e58cb323b2249464a825b01ca039c89d83c703da3bac0cb84ed0646014a12dc0bb02120cec3a687b104b51d361e284ba84b731646358bfd17c24b9c12d47478906104a265c33b021244ec1e38eeb0976014a0e5c8ab03f631ac0a080bb117622e403d8bfd115a31ec0e586b90332183c07380e91492042419d89fd06921e9c64f821d17c20f2c25d41cb915607ec6358141017622ec486807b17fa22b463d81cb17c2132c474841b032e0d1c07489f9227633fc62c8e5b04b71e9c64f41cb915607ec6358141121a22b463d807b049a072c12d8381079603a40cb88e483f7050405d88bb121a01ec4558bfd115a31ec0fd8c4523b224c44998cad192a19c43708e390c3a30bc281841d068e27e467f873311d21ff441a904a8e673b9c47041fb915607ec64a892f124a32b46b88cb289971ff441a930d193d0ac61c683890216122c9e185511ccd07ee45588ad18f607ec081913b1a7a0f1c775854f00a644f425d41fb915a22ac63d86710282243403d81fb056209341e284cb227a0e04726838d002e070424580e1002606440cc870b0eb1132e00c854f01c218f4036819103321c2c3d986010ebd0e0689e8380897b229c3b6876b07030e340848a8c856322ac5e1807b115a31ec486814103f631645f080450ce202ec45d88b917fa0ac43d38c9f043a0d248af90df13f203ac4ed8a2919fe190483587790a6e1e6417f87fd21ae157a0eec1dd024d0ac6455807b115a31ec486814103f619c445b8cad124632cc370861d0f9a1e242958d1711d107ee2a48d5b1ee6042c084870b1cce378488b80e104aa122c3dc87a500d6064427487b123dd050645588ad18f605045f082b1070232cc49181fa8973356c0848de087030e045658c95125e35c46564381988a47644998acb19290ac6455814117c2093445d807b17fa22b463d8c6b039644f412d8a8d021202e47ae84bb029e11a41e583c5178631148ec80c7126224cc6568c951c7230bc20e917484b722ac89e8c6b04b61eb464f425b915622b463d824d0eda1ee462c88bb1172243403d8bfd0a26096c075810302162f0c0638611148a292467f89a113fa1dec09283470422072420d84b9041e31141e280291c9a13b42458323063e399c65682a30aa2060c7fc425b915612ec1e28c45126207ee3d98cac839722ac12688b900f62ff44568c7b00361dac2a787b90f4a31643d687b3193e32b44988c45030619141ae8dc08307144c081810b276e2f0c65380c71b1a39a20a0c8bb117201ec4558bfd115a31ec12c814101d6040c08581091bc22f0c02781cb047a0e1c1bf825504a60b947ab8a8d0306327c0fd8c6b018e0ac412d42bb924632b2158c5030a3e184462c8a49008a36c212dc8ab0a02161464441fb8a4a188c3d38671195a24bc64a418389de2d745d08b11043a096c4e18e0f0ef61de41a283490a06167c15d8183017a1404730858719ce329c0fd8d75050e30ba12dc90d136e276c1338265008a0bfc62c81d118d6031c09281c9097a13ac62241d19ee619cc2e79030839722ac4568c7b0282040c5e181091bc2042c07588bb11722d7403d8bfd1622072c65693b50f4a1ec429b85510a9e18e43d38c591cce2a3464f804505aa07d410e806718d6457c05e90df13b628a4133855d24be141c74141cb915622b463d814102062f0c08588b900f62ff44978931124632546228cb3159631ac06381cb193e4b9c0b78c59194e15249db8ff8839724344558d6d191105be3ff8df48283096403d88ab115a31ec45b816f114e0cec19c913d0a9e191432081d10f4a0d741c7825b07da05040e5425b878e132c3818c8883a344f42a78339114e24341bc838104aa410464a8933125e24946228cad1966424468b899b09cd05be12c88ab115a31ec03d88b702de096c0e88c4507da24cc1c68c9504aa094c8208dbb1519074645588ad18f60ac4129876d1f56123424580130aa2074432242b1915609640b7825b115a31ec546854f0c8a1904158839104aa4104265cc95125e32b43d888ab192a2494659892f195a22dc6b886a2856322b44558c7b0a9e1dac5e188bb00f62ff445b848d09160d7400a87a520b61c2c2ea823d0a0615b43518c59154e011464f821d1a9e099a12dc8ab115a31ec89d805303960f1c1c5838d04734e149e241cb921a31148ec8931126632b464a867d0c7e19040a2870b0e1e153c0f4874d151a36547d58013015205e617688a482df096445588ad18f6005c05c81792276014c0e58c451266325433e93450c7e19040a281bf275e07a412a816f092a3d720e5c3c704720e320bcc01704b2243445588ad18f601ec0bc825b1eba0e340de84830996122c00893af277e1c2c38a8c9502de24940c781ca84b722ac03d88ad18f6096400b817904b64e540b28c8884b7) (q (ReplayFast.packedGroup 6 0x339c64a8e6116fe061c805424181520d7210cc07b11562ff40558c45075a050445f8a951c1e270c4568c7b116e096410e9083048234dc617823d18d60cdc69e83ed0719084e45688ab18f6191437a864700f62ff40558c45075a05045ae8ba116221dcc3d68be1042644ec69e867d18b231ac64a88bf152a2a6c54e8e0f1e82297c5bb843116d639844ca8a7d27a22dac18685ed1e323aec5b9873d0d7a207c4278851039e2662109c8ab0f5a1d844568c7b0c8a191c03d8bfd015631141d68141116e1e9c65688bf1536373410987ab18b1084e5e18c4517c20fb4186804504d208f41c687a5071e0ce41ae40ab915608641268be1047a05040558213115a31ec3d887a718b2327c12086470cde19040818bc2848301ec4558bfd043a0ec44568c7b117e0dbc54a8bc31386040c69e8d3718d508660a080ab042601ec4558bfd115a31ec45b8219114e0ce43d287b10f661e9c44e886710d2217444d8be1193e0c0465383b1021612343208645071e191c38781b9078e22fc35184e9152a35c420d8daf12ea32ca10cc213115622b463d821904820ac4180848b10d222e49e08390856322ac10988ad18f6086412082b1078e2f0c1e28be1072601ec5fe88670f621e9462c87a70ed63d2464f8087152a08747ae93bf1386133c26985cf156a1de2120c76d0f4a219c43480128433042c2468390842722ac5ae8ba100f62ff458888ad18f615442a78549227a31640ec8e4d17c20ec43ce82b107223d741e380eb021640ec5468bc3276a0c740fa866f1e920bf43d38541152a0a6464f80bd1386383c653821d229e33ec3bc8973255d07662a8848d09164f22055c8ab115a31ec05581d9002e042419d88b90e9a084c9d7848d1495084e03d88ab17fa2f841d88cad115a31ec0848d5b18b218240a08ba116224efc69e86410dea2f0c32386711e92011464a8a9515362a742f68e0f145a297c2b0873d0e6a140c0e986b90b3a08648e5834883b302ac30488ab195a05045d0807b17fa2c444568c7b03b22f0c1d98213066e44f4617854f04820b646ad86410c8a0e0462c86470ce21bd41268f49192a2f8454a8a9b153a17b4022836f1c1e28b452f85611cea1cd42ce821885b322b44558c7b227a153c2778337185e229c03d8bfd17860ecc3048cad02822e84588810b070a0dec3d284bd10964edc31e8f73194e191c3388c59117e325454a8a9b0bda383c7a08a2d111a39d48d088050ffe264464f8a1f0f5a14648808be0848322b44558c7b042644f42a78337185e229c03d8bfd015607645e183b30c1232b40a08ba1162222bc11e87a510960e04085837b276e329c25e863d1ee6191c3388c59117e325454a8a9b0bda383c7a08a2d111a225473a91a1100a1ffc16c8e61132226fc50f8241008a3f8a25ec0eb115622b463d854f0f4a2f0c1d986370bba40ec17784bd0f721eb49298c59193e08447a490df152912f65e1804f097a147481891c90a021d0c72844bd97c222dc62c87cd0cde150429290dc870322b44558c7b042644f42a788a70f4a212c19b8c2f067201ec5fe80ab03b22f0c1d98609195a05045d08b11116e356c320864518b2191c338835d1e9232546e08a95153617b45f087cd1c1e3d045169101008a1dcc73a8425239e471a109c07b11562ff44568c7b015607645e183b30c1232b40a08b5d17422c441098eab1ab61904322874d18b2191c33886f517c23d240228c95152a2a6c54e85ed1c1e37345168a5f2202157c39e873509e2074c2ce821906de0d141a4906b047a0acc05e83911cc208e40fa8ce684732a343b5835d0f49086610c821d238d084e03d88ab17fa22b463d80ab03b22f0c1d981410a6e15442a78549151a3164129876d0cde22fc54d8a2d042637741c88be101d618e402285411e261572109c48d0916347c3e441d9820634f41e381d8815722ac656814100f62ff44568c7b18d602ac1c08213227a153c11c8bc3020644ec1e386410c8a3164323867d0dea12f464a8be100a617b41d88143117e072454e8a5f0e7908e645688ab18f644f42a784ef066e30bc6358141174201ec5fe8b11116e04541d980c70cce08e45f088bf152a360c707860f0c2246f46f19109084a1ae42ce841b0852327c4c88cb3143e1eac472851712aa15043518f108473199c03d88ab17fa031c1d987b918b21eb47a48c9f152a144c501421380f622ac5fe88ad18f608e4081810b1bc22f0c333821317c2093472687b90916316481d87ad0aa2327c0c187a4847322ac4568c7b0e9a2f841098bc3078e0e3411c90cc842701ec4558bfd0762199c45f8a951c1e378c1094381828222ac03d8bfd115a31ec051810906761d345f083b107022f0c0638667117e2a546c18e0f03950e06084833b0e9a22e405c8019002e44ec1e393791f22014c1c081431e4a4e1a0e5cb5d1742132a055c8ab18d632b40a08b5d174201ec5fe88ad18f602ec0e58c950cbe02ac051810906761d345f083b1117e2a546c18e0f0997183c3088349068e061c0348213993e03963b088a8815702ec4558c6b028222b463d807b01ca039c081913b078e05cc62c85ed015619140ecc54f227a2be454640ab915622b463d810326f230bc08a865f095e2d745d0807b17fa2c4437a84bd17c20ec445f8a95153a360c7078a5f0c1e1844109842516d61cf487985051cc2) (ReplayFast.packedGroup 6 0x4e643dc84311891145e12687b90a0e2eb4081838d06720dbc2a791b68a0f1ee41268353091e377467b833906de153c6f74505a77e1c8416c44f1802a152c9c5435d8f720d72265c4a1020a0e421aec609015622b445b835d121a12d42658905049a21ec1b083911f560e3c19d83cb120e36ac83e86a31d31132e12688b7093e123c25093a5275e0b6411c87b30f4a21e400a84bd92da24c400e42398942127c9d293af05b2229c11c44b5921a12d424f848f09424e8c6ec93b0896b243425a8dbd18e912d6486824d124624c44978c79186a31bc530801f120a1c4c9cc435d849a02ac456835d1892198c25e8c35099612d42508391037603fc5d980c70a0912d61ae88ad1892132c25e8c350cc6093412c80ab09e20e441c484b51766043c06380b30a0b22fc54a8e0f068e106c20e8e29183d13c645684bd186a198c12680ab08d2126424f8c1f2762107443c84f10ed21d846398c710a2622fc54a89c31b0636bc7348e410c1a25d463a87fd0d723b3c63c44f18cc622b43d987a518ea14dc3d688bf18e22a5454d8a9f0a26270c51689850eee156444584c0899722b425e8c350cc6093405588a706760ce419b8b0f183e10743d98c75099622fc63c8a951536383c5168347018e2ecc1e584cf09e2127c9a38879002913c612687b318ea0e3c9cc87a5120a14dc3d6893b18e23cfc63744cf894203fc1c744cb8cc622b445f8a951b5e3ef46688c6d18e642243fe858b0fe512f6331824d015622b4247801f0052307c218886521124e6463a81c301fe29845d98c79018e200442d4431920a1ecc3d6893d129231d46388c79248a31ba1aec0ab06ba093419c8141274a127c43d876d0f4a0e441dcc63b1e890d7605588af06ba0cec1b783818a9e01021b7c33b114e09343d68ae30f4a1ecc425887910f60d849c586451666020c51a8a83003a1c343ff8eaf24c90d86085939886bb093430480ab116e05040e5849f275e1eb457182d904721e943d988792732240400a864314a628d4541801d0c8e39a468388be85b34efc38f801084731dac12681410396127c9d78de11d320e3432283cb0e1a1a8a10cc1410396127c9d7849920c621e438f87a5277e1dac50741cb82820e447ae93991bc207ec01e41838cce198c5d7414189420d82055c8ab115a31ec0c181cb021602ac12a8f5705ca0ee431e40ab839622ac4568c7b021237840818bc3030602ac03d88b7028231642a487b90c7a1e9411c83ed0f620904333838905b231aa0a0c1cb115622b463d810902062f0c08580eb030601ec5fe80ab188a0eb40a088b70cde086411c85510a9e399c89e8a8d07120fb43d98cad117e2a5454d8a9d1386383c51683731d0e07d429b866f075a2d745d08b110f3209ec3d682fd193e0a5c14c8f05185e329c20e8cfb1d1249349254239915622b463d807b17fa05040558c450306072c10c81091bc2040c5e1810b075a1e949da88bf152a270c7078a7304720cdc16c8c2f18d610747004239915622b463d81cb021604246f087a5276a32b40c1863d0bba399c9db8ca71096040c055807b116e0e241f687ad04ee327c8328e8925b61d0454642198212378408583ad070622fc54a8e0f043218f412087a4843315442a782391519072e0c1807b11562ff40558c45075a05044568c7b0c82152462c81cb1c1e2a5445f8f490cd22f0c64a93451911072e45688ab18f6060c31f86410a9e44f40e58391038a11a41c6854918b2154403d8bfd015631141d6814104724ebc5468495043230bc50389a7083a37ec5098347098602ec0e482b11e922f0a158c3cb00a6051211cc76d002612541798c2f21a6083a10cc46900221254617841d068e33141fb41cb915622b463d81830c82152462c854f227a18fc03d8bfd015631141d68141116e095412682531eae410454681c5037e3254051838b017219a445f83ed01762a540688d831c1e072c635418380f622ac0558141115a31ec0c182190f3a191c5fe8c45075a2f8445f8a9f130a2a54707854f227a18d431c839108d2084c6179083217a4f4464f4219915622b463d81830a9e44f431a86390c8e01ec5fe80ab188a0eb40a0824d09760e441e584691786084c617841d0432468c64a867118d6031c574834684330eb49b642138aa23e8424a84972759060e323807b11562ff40558c45075a05044568c7b042603ac081810b021218dc5e18de104322f8412687b90f5a1e9462c8c9f0f66212c9db88bf195a329c54d81830ffe3d04635888d0ce24ee210cc647075a22b44558c7b0432316402288bf0a822a74063837318d604a433881d71929086632383ad115622b463d8f730cf231ac64a89df1589084e323807b11562ff40558c45075a05044568c7b0426327c10c8c590d02356c5e18c6b0f7236245f042199156084c64f88ad18f61914323807b17fa02ac62283ad02822d745d08b11117e2a5454d8e0f1e8208645f0824d0f6632b415888a706760ce419b913d0f4a08e461784ef10960e3c20e8e6d07960d1c10b821f1786030c06380bd19ce31ac730867121fe3252158c8ab0c8e084c64f821917c222b463d86450f6632b4126807b17fa02ac62283ad028222fc54f8985152a383c4e186f516ba2e84588838d07220f2c2348bc31b5209047fc87a5194e1db43ff8e891cd208e43bc85070a2231ac05182170ce2))))) (q (q (q (ReplayFast.packedGroup 6 0x22b403d8bed003e2f4463a83b1015613c40d28c79135e22fc54a89c31dfa31c42e08a89023e31bc3d58c490bda366461a893d23fd0ee619d8339005506962e08aab115a072c05584f100f62fb40d283b8935f22b403d81cb17da007c5e88647023e22dc65b86570f5631c410e83b10ef229bc4fe83490176272463645c1823e22b400f81cb17a202ac278807b17da0ec44be8dfb117e195c3d58efd18e10ee642288d1183e106c63683371fda1c6c9d841a59196047c4b988ad003e072c5e880ab09e201ec5f683b1116e02340448255093e1c8c4828969034a22fc54a8daf108a234460f841b066e0d4c7148391078e05a408741a5893e095445b9019196e0f1c9cd918f114e0cec1dc8b5e823f25cc456801f03962f4463a80ab09e201ec5f683b1167a2e04395899b135e1c449d882d504aa127c482893b129231e461a8433061a26c46688b9f25ae2aac5568ab11bf63d044c288bf1b32130426485c102fa047c0d281da93631ff4400880f18e631c43b48ae30fe613ec98149af9206242c9bf931b129211a460f8c79186a42f48078429142631c46d789a70ec233447de83f50ffa4614639499b89421c4c4854973915a007c0e58bd118ea01ec5f680ab109621e443d9089276212844b98907133624ec4a48c79186a20045cf499b839622b463a8973015621ec43c93b1033e4224425801f17a213c403d8bed07622cf45c08af118de266c5308c79100226bc45f90191f22195c19b87ab183e4d6c63849af952a2a6c6d78f411fc2479c888499b815622b40e58c752112212c00f8bd109e201ec5f683b1186a22f44bc87ab18e125e679787ff24dd25ce05588ad039621ec43c8359276122f66378c490cae17b445f8d7b16e522ee0df833708323fb416182a0913b09fc19b841889e32434278887910f621949d88c75094224bc483871318dd13c648689051206127c24784a127461c449d844bda66e42f20e5c01f015601ec45788ad097a1c8438f84f111fe23ec0e58d1b114e1f220e5c7210e3e222c12a81cb114e0ce41c087a4839709541c881cb0c762c5a445c33b002209547ae44f1897a1c7c39084f102120cec008849f238113c625e871f0e421c34278890522e2126424f848f1e120c441d89063274a40ec3e4896d27521d8427e8a350c8e1e2e574908289e312f438b872110f641f49d28a08897b1e2c278890310ca12f23c5c017277e1e2c24f84a1275d1e2e9df833b12161e8c7ae44f189e2242c1b08fab07021912278c49f094223f49d293af0f16021c3b584f1070e1e923c5d03b275912f625e8e231a9a241c4818311210e11a424c849f09423c241b08d1f20c64e94008896d0c86287400e91f30c8e4db225ec90d1c46353448389030622127c2508865274a004425e474d885221143a1c9a507ed1d0619c80828a2f359c47284571b8d141e0818505878e0e3a25ac86d135d0dbe2148fbc86bb19cc7944311893e128400a42398c46407c070421984920e3a00fc35d015622b4126836f043212d462d8239114e0cec19c83370f662c3c60f8c7509de1ee462485050a6e153427a8507276234b424f8f450772241437a87ad18e2007c5d983cb071e0c4463787230bda145c35c86d7237631e228bc62502661872188c7490621007e59e8b8115e204541d98f49021e2a5454d801f1c1e28b461a8e751e0a10749318e6c8a0f08e419c80ab06ba0dbc10c88ad06762c3c28284f5049a1ecc63a87b91892316c25a88b7094210c45d983b31e922a7452f879912161bd43898c6f0d4243a435c861c8a0b02ac1b78219115a093411c88a70f6631d419c833b161e1ee462484b50f5a2b8c3d28c7118e6212c43c887b0ffe4ec42188bb307663d2454a89c314e63a243a087d288630f2c26743b98c8e127c43d8f450f4a24142a184f50cae0c463a2861c847322b4055836f043212d4126939f062230d41d688a90ed62c3c11c87b9189222fc3378bb3079603ec25d42d98e224c6a11cc36f01560d7410c88ad049a0c4461a84b518b622a43b48c73273e1dac587876118e208e424c8c1f083a11a41d68a95153e383c4d38985068a0d1c1fb84c1042202ec0a782ff01720df407d9252847302ac26583ad115a22dc1c880fb015a4e645d9890b120a1bd411c8c79127624e48088c6f18ea22fc5bf8a950d72270c9e9862484730eb42198975100e2aac4be8dfb117e1ddc3238f0284330934218814104321db49d2849f10f63eac1dc87a48433093421881410f7222dc0e5821908d2127c24793af05b214143d2876b047237843d98641010e00745548da51a7a191c1d68931083a49949b78a368a0b127c9d7836115fd10c612688a706760ce41c087a510f60ce419d88a7049a1e941b08d77271628221b7c24d015601ec4568bed06de229c19d83391472153c3d2887b06c24e2a1b7c07b015622b45f6824d115205043b6876b039628e424f93af0a090d7645b80ab0c1222b403d835d17da0dbc2838393115e10c45f387b917d2198c3d98bf7126222fc54a89c30f5a2fcc67c8e6917e9141e12681410f7212ec7db939b06c208e49d293af0f490dbe03d835d115e02ac4568bed08622f9c3dc833b06721ecc51c8bf70a9e24c41b74431849a123c1e2801f0a0e0d849cb435d815601ec45788ad06ba0e4c45d88bd075a0ecc1268517186a2ecc247801f099e) (ReplayFast.packedGroup 6 0x2f8c19a83330701167e60083b70ab31eb45e343ad8cd230442f68c0112620eb48fb87210c8a04040dd8ba926c2075c45f8a9d14be1cfc210c6b90d6230221d6c76110f21e943d682570e523432055c01f115e300403d88ab182e3eb40558393075a0edc9b08a0317c62f1c21086b918121c5c35886ad0ab219140808e6701664e642c2878b048e2a8a2acc5510a9e47dc95089af207a2a8a210c01f115e2f1c334811f182224c47d690f9182a108473c83ff1809108633488af003e047c60885ed12622db456e8a451b0633fc5168a590eee158439f88111026011a1ffc67712e6037431085b11cfa415c15ac22d06d502ae33488af003e047c60885ed180224c403d88ab1f5a22b445f8a9b153a3d041b98a5f0156140c2898c05056a3c6439f86f503ae2ea433b82dd8c7a18fc2a881011ccd0ad62f68c170d720ad475d83050d722ca45b6861d0c4a19dc05d8ba903ae049439e81af160e0b7452a8700856b1ff440787ff182a303c3b4886f0fea239c1948cf8815722bc00f811f182230044988669117e2a7c4c28a9d14be2a6c5168a9513861dcc2f6855500f62db456e88ab182e3eb445b87771d1215642b087fd101e20444098c0f0a6e30544378ae3034a1f34485825908d2011c261873f083626f2023c1d503ae011a03dc8af003e22ac60b8fad10f601ec45588af003e305c43d82d5023e30445948b6d15ba3eb445b846905ee124424d82f318022ffc49880ab11fe0ffc5e383b7061a108460189b10a6e277c3b089b3182a4c6c60585ed0cd222fc54d8a9d153e3d045168a5f130a36645b98559098e4c7415a859f1102073c73086b91332171c78c49b3915e007c08f8c111262108c4df8a131b5e39ec7de89b293bf22dc3e649b18f4a1d843e644218a921eac3d28ae3181a26bc6678c0f18161ffc17343ff915e007c1ff801f115e22ac60b887b015623fc23482f70922126c5ff87ad181a277c60a931b1816047c6088c0112620bcc5b68add1f5a17b43348a4b0a2614445018a1f117e108420e841f153a25dc5f18a5f14a226c45d481d7254d292e457801f023e304460089311f5a292c5368cff1aa62a6c2ac88bf0a6e4d843d289af01fa1912525c8af003e047c60887771d121ff460787690fe9287e33488af003e047c6088c0112623eb42818513180a280c45f8a95153e383c4c284c303ae2ea44d892751fba2f8a501cc01075a4d844d88be293bf22bc00f811f1822300449888b71196108c4b4880f1cf62aac552897d0eee1ee46b78c0307ee22bc00f814f0a2630146cd8c0893b31c3448149bf92620edc86749b3981e1ff43fa49b18a06144c602897381ba49d2055c8af003e22ac60b887b1f5a02ac48143ff8f72300a173c931076e0c349c98ba901fa000c601866907fe3aea08fc8af003e22ac60b811f1802251c4328903115e007c7d688ab0156305a08fc8ab115e007c60b8fad0156047c45588af003e305c43287b305ce1db44b942e78f6622bc00f88ab182e047c43282e712e7095c17b890a85cf08fc08f4299803e3eb46fd88bf0c8e18f20d2c7210349072e7b98d5b0e421c7c733411f915e007c4558c17023e30547d680ab1ea1047e00f82990ed222bc1738be30f4e30347d688ab182e047c838843319a22aac4fb8b3b03950a66457801f05ce2f8c14c87a7181a3eb44558c17023e21943d887b30f4a300c5e3854f12e6302c33488bf152a383c8418bff255222a24b9cc0d023e1c344a28f511ec2305483885c285cf007c17388ab115e305c432801f115e25cc60449af8eda1dac5514973915622bc00f8c171f5a1e2c1c088bd8eda40f240fcd831cf11e2e3d28de11aed0b9e457801f1f5a22ac60b87b105cd13c649c935e86b303f405c42e7980602ac00f88af0f4e303414c8fad1156305c08f8f51182a0b9c5d4866f1e922a544e18d831b5e0d6460285131c8218348388f610d7a25146054359866a007c4578c0d01ae33e46079071136637e2173c01f1f5a22bc07e863f0c8e19dc33e88bf180a302c54a85130d7a290214cc8af003e0edc0e5c7b3178d069638f82e4823f249c4998c1518161c347a840ab8e2e302203dcfc91811007e45681cb023e007c3d38c70803f22b403d81cb17da02ac08f8865230e30d400f8bd109e2069414c8905127231e4219894507622cec7078a95117e1ec432b42998762126424f84a1183e4ec438887b10f4e195c3c58c70834b22b40e580ab023e2194485849f09424ec44818947186a3d4463c84f1003e2f4403d8bed034a31c42e188070ffa31cc7fd8c6c834b1e9c08fc8ad0156072c278801f17a201ec5f683b118ea25cc08f81a512164dfc234848f183e444c61a841d142a0c349b88dfb043a22fc63887ab0cad069608f8973039622b463a801f015601ec45b81a50ffa0b9c638880f0ffe31e463987690fea1fcc2ea83590e464ec42c58255093e484c14c808506760e441c485c181f60fb21acc1cb115a0d6405542e7834a1ff445681cb12e631d4055876105ce31e44008c730fe617544d8825506b20b92173c7730f56232c0d287fd0dea22b40e5811f18de007c5e88c75015613c403d8bed07622cf45c08af11892195c2f688bf152a2a7454f8e0f14be261478c873d0d7206042d08d6711ce30d420d830d117a2ddc0e784c11cc201741738a7f1332213c40f41a58396)) (q (ReplayFast.packedGroup 6 0x22c2308017003614cc0368b7f82d61ad25b9c71b0d652c6e5b98b1b195d2dce487891919252cce083901c9637244c6484b0787b24caa57fc3d906c52ad655a8c7095f332b463a86f9191d2bc65788cad1226323a578c91112523252575ccad122a30fa574cca91946319c79c8c9095a731dc37c8c90959b3c9c5dc4ab58df2322a553c6bd19152a8e4588c74953f094c7d94a55996622ac6574a4b98e231d47448c72943f1ed42984a03925624a461c49df930a29ba4dfcc6f18b631d479c8c72937b100447349b38ece01824b5d0ed195632bc4978c929247007c657489999a2233c61986bd1871220600f871f982622d463b4701803e2fe2357c33d273d19a622680708cc7226442689b48bd3021404180870567007c8b64187911e223446888cf0bd2061c15991728c7346bc79545598db23dfa2a0c14d0f82014a26dc22f07a20daa210c95524362c6a1f5c1cd0e7206bc094430180260c021d9c5ab0b621d7a1d6c48b09d50e9e22c883911c50b761989332839744fc79886b4834b007c65841378dae3e4c470882b1b8e06340cb8043a27e1ad47988624803f007c4578042823f229417482bf0f7a0c92083d1d518822454658407b80e24dd49bb4043823e30441d68c151156305c03d8fad034a072c083804309263f446078801124604dc6028f7318060e9c1d9890b12fe2a1c4258c090d7229cc3e985731599041e03d8fad1156305c0d28137180a047c60883ad182a248c0e5808b1ee6300c60593811b4a0b7408381c1036a2ea44d785ad0cde25246009361117e2a546d783eb10023f4460743eb9cf633445ff8f0d17c50eb60e5807b1f5a22ac60b81a5026e301491484db008607046d28c0a874f072c08f8c111f5a01ec4558c17034a04dc6028f7318062aac5568dfb1e820ecc6059381075a369416e8e09175225241d38f488767010c2f6849305333f3c44641cb823e30447d688ab182e01ec0d28137180a47dc2a883ad008648a460a86450c7a19dc4408c0d1bbe27fc4978cf9181e072c5558df90d7244fc60441cb823e30447d688ab182e01ec0d28137180a47dc2a883ad008648a460a86450c7a19dc4408c0d101e432c6ef8ba9125e25f414c877907260ecc108836717c5069638f872123ed04de03d8fad026e15448fb88ab182e069424980431816047c6088c01126212745ff81bd07d6152460186630c7e19f49b088bf152a36bc0e58c150f324c6a173c8a906660cd402041cb8842373a0d2cfad026e1524601811f182222ac60b84db182a248c0d2890b24ae212c4378c0b181e1af42f69164834b0fac7d680431816069433e8e03181106960218c0b023e304426d8c1512463eb409b85491806198c03d855123ee153c4558c17116e2ea49b088bf152a270c0e582e7181a150406381a517c6361c020454194e6360c30786b918123f24566884b10de15cc60788010fa5136e4558c1709b63eb21f5c07b1f5a04dc2a891f71156305c0e083eb182a136e9b392290086302a1f5c07b1f5a04dc2a891f702022ea4083854f0c723a640dd81c101d615246018663023e30444558c17116e248c2108d73181a06942a08558834b2ea405d80c717c60ccc11587ad273a0da43cc83eb09b6242209bcfad0c7a047c6088fad1156305c0d29229182a04dc60687010d5e19a2380c67d0d02302c1ba8c028d5f3eb408f8c111156305c0d29229182a04dc606880f0c8e248c4ff84211ae6233c6018aab1bf622fc3dc90728b3f229c1b341378c8e047c6088fad1156305c0d29229182a248c304807b116e1c0409b89ff1102124c3d69073117e2a546d78a730d5e1eac2cf89088d5f212c4378c0f100225fc3e986b90ae61abc60441f58ec207d2440c761021a4e6400b81f58f4a1eb412b41378ec2191c08f8c11124622ac60b8fad00f62ca45b68add026e0404099867d0d024e646058c030f4a1af43d682570e5207d49ce8be3210a22fc54a8d831b5e183428791551fc2479c78a47019f5a22ac60b86699aee30222cfc9490d4506967d681a50b3e19140218c0b1f5a19f44558c17021a27fc0e08c091f8a241a2cfc63d1f590eb600f8fad115622bc60b8c0b0e1a4e0431e42e7803e3eb445588af182e1c3408f8c111cd23904607880f10de4c6c60a41a5803e3eb445588af182e010c605870d023e3044600893100f6005c0d286450c7a47dc9cc80fd0cf24e0416c8ba926c2300c6028c151e922a544e181cb0f4a095c3d691691819072e457801f023e30443b487610157303c7348c0c808722bc00f80ab18061ee402141a5820e1912021c8af003e3eb44558c1700f602ac60181cb180a152408f8c1118022f1c3d58c0d05ce095c102876d00861ff43ff896b181d010e457801f023e30445e38c0112623eb44558c1700f602ac60181cb180a197c1db88bf1536373418685491e821eac60682e7047a09a402181a5152a270c6cc888f0eee17844258503121615c4234868127262ea2173c8af003e047c60889310cbe0edc45f8a9d14be2a6c7a08a9513860c345948b6d15ba22ac60b8fad15c6303c3ff8e891d521de46cc888f0a1a085442588510f4a26bc05182e7005a25bc57591368157007c45780ab181a19a408f807b1156305c7d683ad0aa247dc390854f0ec23044600893111524aa45ff8799121611a42cf88bf153e26143d68bc7217a) (ReplayFast.packedGroup 6 0x2fe292bcb7f1e6e4a8492b84ad22aa492a973cdef0c414b7e1de8b46a5433ce45bf8f3724ae12b404682fb05da17fc45289591f41495e79c8b7f09a63cdc054848b24ae4a8495787af21a54abe24587150cea46da953c9591ac14a863d790d324f71c549d78e670c81495e92b87c524eb477c35652579e6e434c24592568a9718fc31e8e670212152c0205257a75e4f1a79ccb7f09a63cdc05484690952129417d82f72496495c79c870321a61a1c926d24d0c4149be2b291fe9e73023479c8726a4c704240424f39a10a259437a85031e723dfc33a88c91c1a1edc05d839324c632746528c4319662f7c5cd8caaa4c72e2c813906b24c61ddc612885b17e5498e5328cff1afa2ab447c907d109a3e3a835cc2910b62fda79cd08514aa409c79c856d0c6a18dc4d88e210396053c6d84f39839641ac2b287951e71497e615885b17f1495e3d784d31e6e2dfc25482fb05da492c046925724b31c0c86952578bfe1c9c452896324ab3dfc926cdef0395492e0468f310d5947fe27a85529e73053c3e687a509ea01040598e21124642148138db1803e30ac3a68bf896ff134c05481cb037a37bc5bf86f50e36240447f87070e2e11942ff8db1002a004479c816a9b6306f46f7846905da127c24888a51b6213d48884a03940630fc4968c8e9b63053c2818085016e220431086470ada1a3c46387b7168e47fc6d88c2d193a32946218bfb17be486c6554db1a46e280c6d8523797ee24ac5f351ffa3e636c48ff8c2d193a32946218bdf24371ffc6f651ffa04e47646128bc91832338e2198ce2a3e72fdc5f98be9178a2fc45f38f4d174d4766813874ca3970f5c1b245ff8ad616ac2ff4b7f89a6072c0de8def0d5a169427b8b7ea383444c00a51a1846e0b4a8c3ce991d69134e8c384d308c239b48d091c12396476450f80150e2a3eca8f3c7b72599478e008801ca3b3470419b8a1f23ab13e445451cf8cba31ba8e5c4610d5947068d084611cda470435651c786020044455916ca383444c8dbc011056546862308e6d2096126466b91f71cce35dc8c7c8b52761461e269846101520bec17b86b502d2021427c904b0f4945563818fb289a7134c8aa51759232323a8b8c32f1a7d45966568c95125e32c28aac4611cda45548b2906f1b8a1ab48b4c7b52225459623086b4a2ab118466b914f8d6a371600a80111b8a14ca4dfc8b1137d44f664f8c6b18b232cc65683751929444e38a90d2a213254c45244d388c21ad4044906f0f6a134a4b0cdb511cd134e04484610d6a134c356896120de0bdc17d856d209641ac869c01f227a32c24b0c8ff11c1134e23080a90d6a1ab4869910912c2122c044906f0ada0bdc17d904b20d63eca15dc2bb1962244465444d189a613426f7c0af1bdd41ae32080b32781258623086b50d5a4424044906f05ee0bec04687b5094a118435a906f0ade15b4356906b0a06258452a91130e4e1d7c0c481ef02d63a2c057814907822e2c00f913d916231da889c56d08c21ad48258641016600f4888c4f90f494426044906f093e1c5c87fc7b5110143b66558c43126a324a86ecaad1cf5435e65b896b15d32ba465750d381121ec483750cf8166043c6f7814c89a313443af508595e232cc655891d19253a2664e8ca51d1232aa83ed02711a141ce8278cb2a0e330b45fd8c4321062f7a837c5310a6a00646e2506b8ad616ac29a506580da01bc231504b8aca13d429840a98d5e02a279fccb31956247c6214e01987610cc5f94b8b993e2ff46568c45209e330c58c40a9971602a479b801305e60bec00d8f3f0ece14a43fa8e011e621ab481d8b16a083304445a8c748577243c15d503d98f222d460a503b8c6a154a80ec30d1875380600b8e0103953c568138f15193940667ec877f1fbb22cc6064fd993862a1c4598c03181e302c8708c1092e319ac4b84fb7a0de32c27d0c1a51eb3007c7a4c8b318253cfe79f87711e113cfe04480a90036005c0e5816b1bde3ce60368b7f9bba14ba054cb8b00362dfc05487670f1a3ce40098167038a1acc798858319893ce619e82f71e570a5c1074e878936127400940a996fe2e2c00d84610a62159474381c501522c5c0094f2992222baa78acca50ffe32aa789cca919362f746518eab97363102743c6b302ce3a1a5bfcb7f0f563aaa788d085117d3c2617d82f30fe93c1638b88809d572e2c5bf856508c239b4743c01305f62c5a741c98526612dfe00d852d00da16945bf8e6d838a06f43594b7f802e2dfa676c4a1093e004a5c5c6af171633b42b6808b002e44fc700c6211bdf062c0b54ced8d5e33b47008dee8caf195c62a8c770ca23242700c08b011a12b4683c7671eb12c6e58d8cb11a0e32ca6f7c08b0d5e006c00b852f00da05ac89f4ced97161abc04580170e361ab489f857b0ba6175c0b5818b19da37762b686209bb334344404db1994230a464c8cab17b6304440383fd88520ff2676c01b0a5e1d9c11fc23f0f492e2e00d8b8b19da15ec6624da98eaa135c3ab4da58292052c0c880e69b1b30a461f8bf7191e45145de4d0d891e4e3a676c6af1716022c0468ced1a1a12b26c4d3751af70ef41b14d658ada346e2b2863c9a1b0ce43c68767011a006c7fd87ab04a614b4107806f0545341e4928c9499db2e2c357808b0036005c5b9816b00da33163d5852c954f2a9c6304b8b8d5e))) (q (q (ReplayFast.packedGroup 6 0x477c297801905654f269e48c931242310a9e4c915122630e29e3c0a90b62488c2f1861522224f1631e90d2a77b1ed48695393811a12b2888c0a90b624e4c0e289010e2e1c6c937846522224ef29e1c01d125243e2888d11126794f0678a8a03119e0ddc5558a1312fa1ddc6128c0d187632644238bd6a77b1c5c9d493b9803e3df29d4c49f11014e4e05493932747006427b82b2a727178c9cb80a90dae185436685b10a5e15949c9939d0f6a4e8a9d2c3390676021a9d1c63d2746123c44043779e2a0dda9d1c4a30f6221e4686539da72e3cc400882b385661ada9cbc08b037a3cc435b53938152178c36b86cd05f6124448187b50f6225a29c7cc9b195e43e46545385929e35828e0c94f21e945a60e2914f23813a2619091088bc702a42d88535221e35fc82584610bc63a240e2914f22d200528a7c2f7200b0bec3d24e8981522bae2d88461209635fc88785350ada1ed431e90d30bc7006415986b7038a240438d84650f490dde4e18daf119e3a22159c18f037a05aa054c0a906ee178c15987831e122bac2928f37229e4e1c0439004a29f1ac4205811a95d70acc3d5914f038a178c1bb82b30f063c249b68aeb0bba40128a7c2b30d5a1eac9b648aba35e0da2159d14f05663cdc2f188ab270a4e1c1bb80a9271e15b428e939315cf2b9c5875393a70e3a629c7d1df0d6a10343b487f8a29f3cdc45583770e2e1c6c9378f349157178c1bb80a91a8e3404356803d0082477c2b68643161e22ac573c8b1151922ae05483770bc634046a38ae68567178c1bb80a908c239b475b86ad11562bac2ee80150a62021c3da82b295d71fdc20686b491570bec66080848bc72bac2f1852501523cdc1bb87831e1222ac5b190058f5246da79ac46515c522ae78490051e6a2a3445587a915253cd68028ae68bc70ddc57587831e1202a479a81c516c600542f187bf038a46da79ac37715d61e0c78480a91a8e178c3df8f350bd2401680280108bc74db42f1852c95d74e14054837715d63cdc9c5938f0032004489f85dd1bde37748a7538fa70a02a41bb8aeb1e6e4e3c9c9856d0a3a49ec0438f399e722a329c9d1df0d6a05ac036806b1cc60a7a9c7d38501520ddc79b8cd908ca00548eec01100822b8a8a7d1dd229e14ba9c5c6ad0d62477c6f78ddca70b0ddc3b48f0895d7118473684d315d61ab45b185dd221e453e037905e95d711848a745e380de0a7a269c2fb20fe417a200c40b11510dde26987a90152134c3c6837708021e0c2f18aeb24c7120c7d052579a02498a575c7830bc6495c9c284aa8803023417982ed1e623adc35a8085080205842918aeaa70f00442ea8eb6a70b1e0c6ba45e389323c142f1436f9856328c6578ca906de2fe29c1d3751e170cd4785437789a61ea41bb538191a61af46318fbd18c92dfe322863d0d0627fa1bbcb7f06ee3e829a3cc2f19662ff4986884486ef134c3d4837716fe495c9a3937721a54de643e87c8a6ef122c38a91b6a68f2dfc9a390d2a6df16fc63542bb857632cc65789171955454e8a98bfca68f0ddc054848b268d4db62d284f70a594d7e74586b2a68f495c9d793bf24c71d243564db19b62328c4008ca896ff0ddc26980a90922123c3c18b7ea49b4dd41b44b7fa4ae178c252c71b24990dde92b84d30f062dfc25284a9011a3cc41bb88e70d6a06348d3816aa4970fdc6154377a4ae2dfc25480a9094a134c3c183770a4a469c0424f2981ae035422f8aeb85a601c21bbc4d30f520dda568caeb1e5224ac62245bf98b2192c63d437796fe434c5bf8ad10152495c25482ed05f6023425284d30e0617fc4b188a506ee15b42b2851f24c619021bbc70324ae12a417b82fb094a1e0c28183772496040c1c6833b0b7e02121bbc4a50f060ddc454524b966640cc5744ad1a4ae2dfc92584a8800300045685333984e2004614530d994e20046564b7fa4ae134c3c18b7f26071c6c480871708ca49bc3d2525781163cc47365255883a0fda574c01f15d1475604684a296ff134c3c180a90bc722a435886ad016e1d22269c0a91e6e178c0e581690e921ab42698485090612247d98715060222cc8fb44d389a6178c05481cb02d21d24356840b1e6e2dfc92a84ab23aa021292ac6ad0936335c926c71723b3463c8fb4b7f892a12645bf87050e060c0479cc8b127612dfe5bf88a909f23a8c75a4b7fa1a61c5415947499e6213dc04345e389a63cdc2348b7f11ce072c470841b029e37bc0c684cd139205ac745856d1182006405b91df0a5e1ab47cc88ff0e9212a4252808d05f60bdc17687270cee364c1c683930bc636a600f8c2b188232445df83f723162e4a2f1cc2f194e178c6584b7f89a63cdc0548b7f1e72495c6d484ad2496455479b8da9095a023439392551b523e828e3c3810c8136a679b848b1b5247640178705238d47666d48f370a064764926856d21a64b9e34787b712e14abe1978366a49b3cdc9264ea59d4a2f9293acc4f192e322c8708c9892e349d44588c4918e22f4463c8c7518de2ecc02290270eee17b44b8527598f6325462c8bc3195a2f8483985ed0ca236766ce9100a3b3122c957927a9b5347646d4856d24e936a679b92a11e62172c6d451d9a10a476486987b524e94a8697386b2a3b3122c79b84690a963dcc9d786750f9a477c32283c50d660e0c745814f20ea007c6158caf23b2) (ReplayFast.packedGroup 6 0x94c7d0510f9d021f342b68503285650b435c93f9221d50b69fa81cb0c421c746f7542b8f9a15b42b293df0a0635fca14c4610d5a1c1c4b58cb715d10fce4d383f2a84f306423a8bfea84b10a41fc54238c8202b474c54218ee2507698f87f49d033a043d8941c8b830e441c485c10079507e35694150d6950768ef885d1dd1506e6f78368a83322c4639541783962724a0ac1bf1bdd504e45487970721504635693f508c1501e12a83909d03501c74080a90f62477c297853100da42548268e8b037e02dc7d0839104aa3c94869540f99222efc3308c66a62b05345a59315029141ce64f8ca7196641cc6618df8a81b22cc60a540b9856326c6518bdd195e31045fc88071bd950263388e02a80f1ec4a02d1df0a5e16c43565403985a11c46215401843a2fea9ffc6d71afd4ff618e88a4a7f700440b553f98d9a35fa9fac6ad27164fc60458f309d0302a4740511186720cec2f44e818f6221948ef852f0a6224147e4890b00da01bc84a88a30e3a1c6c0b580170022330615282fd0f7b095444044d3a222234c6fc8f8e88033a045f840a98f7a1ea426993f119824e5c27c84f509ee1ef405493f50c2a35d4200914f27ca3eca9fbc2f70f494fd63de80a90b624fce3da8534a7e31ef43d493f0a7cb4da49f28640a7e302a42d8933d0f794f7619893dca62f1eec98b47bd8f7a134c660939709f213dc20093eba7d63e829f7c2f305da0b4a9f6cc67194631546548c77195e192c53453eb89f235d2200d3e70801441e24a8337220d443e4b5938e998313e427b87f91e12330420686b7038a443a9f4c77719fe270c5568a87111e32ac6fc8ca0a7cf126c38d80148803100435b527b9aea3e82931c2950ff11ef63de84d324c649ea9f2c7151ccd4e5e0e29396a7c722a419f833d1d3149ee05485b109a61ef47fb8fa1066e49ec9f0c783115149ee24a922324f6434a9eec33d046d49ee93d84ab03820714321527b892e18f438a801324f51ef605493dd0dae1b347fb84d30932122424e93e127c61ef44b488810e2e4f7c68f8902924f249c6498caf1266310a9f1c4d3093202a47fb93dd093a4f843c1852900a61b3424486d903e6186c2d8878d11560f9c0a688810e2e22a46ef863ea7c302a42698ff70b62488c24c93df1101249e4938c41125a3242493c925124e30e29efc7170c7922ae19888aaa7bb02a468dd3c31afd178e0e08e6689a702a426987830bc63c2488587a91a35442e00d82b316c6071400a4ff78c2a442a68dcd1b0bc6134c3c180a92786186c7d08f091fed4f664588c1e9fef3fec7fb91b69a37178c269878301524f643d48d1aa7b7250c70853d98d4a24043f9503f98563ccc5fc4d1b8152178c1598d1b09a61e0c4408f09094222a49d2833b276222b48b65003915240fc19a80829a37178c26987831e1202a445482b31a361854945863f038202d4801803c856700642c582b29a37365c8858d1a8bc7134c3d485e29adb253c6b65377a6ee4f64647891f18714f6648e8921187d4dde64a8cad126a3112981cca9123a32428b4c91b122e30fa2f1d30309a64ddc27a85e30f0645a29e3c6d300e140160e2871508ca401400a537789a61ea498190d309a61e9c98180a9278e1b5c94585e3038a1e343c1871508ca4de417d82f305da1e9416982e708be4ddc7d0530389a6178c0e2878326054cce9ec9333119d4e8e19983351d313cfe04291b68bc702a49d185e295a32b4479f53d99e664f2e5fb897f17e93d0e0cc819b06d1178e26980a9278e178c3d48f42a727022c9c9539d877e4aba7a1cfa10c2a1e0c8698f430c7d178e05493c709a61e0c2f193cb272e02a494586d70d9a134c3c687830f5222a49ec8491273a375c26a84cd05a6082c15353d992d2128c9e8c2fb12054f2e3d384d28bc7127c2f153c789a602a49e1c7ab1b2d36261978d888c9b199c3268bb2a77b3244654893518814b7e6328c5f126a30ca6a4cd4921cb4394654892b188135266218caf126232aa575c3c1255d178e9ce93a51151134e05485e315d6071435284d31a923304887c5dd002935262f180a915d61a9426981c5221e4a2c80186cd1a9216c4281852f0f624b7c7fd8726a5bf1b5c36681c50d721c6c9e1510f8b6235fc887801b16c60052575cd4901524f2c57593bc9fef467c7fb50038526004c3b89002a1ff0cbc96f4ff7838206f4041833b01712bae05485e327962bac28e928b0dae1b342b58d490b62488c35c8503278e43fc24984911fee21d400993c39c2e004493293c3146943fe94586d70d9a4f4487f53d7a07e020a9eac42908462f9a9e8c6b90942127c7fb887519da385c0088a0327a13fde7fb910d1206385c008890d27a3007487c8a34a78f02a43d893caa10f421c8158c40a22330946e78c3a9a93178c05485b1244644440e286a50e2a134c00a8e670a6635242975111815216c491191110ada18f2888c5b10a6a185431e45e3815216c491185e30d9a44449e381c527aa4f44393808d0bba12b43da8e6325a222a29e8d3d5278e071405485e30c2a16c4911871508ca190473382fb0f6a488c9e853d5a22202a42f186d70d9a1ae42818b1b271e4f54869538f803e4e3a9ead3c7038a1c5423280a90bc618542d893b5a44619043d893b527a3398c3d2417985f605e29e3d3c70f6a4f429e9c9651c194f4605493cb8b62)) (q (ReplayFast.packedGroup 6 0x4fe4147888520ee346c13683310a06188497980d70f6a1ebc3db939f003a28745298a3515422a6451b880f0bda19ac6ce9044a7f30a3c44290771a360cc405485030d0e487c14c80d70f5e1edc454939f223228744da8a35003a51fc5465077851e221419880a927f215b430c948123be3adca3e803d282641daa40c78d0a5622aa9fcc8850c420a3c06b94809a370cc49f048859a364fe429887b51109520e35e8c62910b0a3c05488851d6e5206a3e85e8a8ff2e6c554547d86624e7aa37c8b3180d519e0b387090d654fe63c18f0d051d4cf64268c109e573cac00948858662169423091af0f1a10446f888ab02d2221414a82910e910a3e147946727f24ffc47088e7129e51bc7cc933ca8df0a3c9fc946727fe238446088e720ae1694a37941f13914fe6a339301051e51bc9fc87b50f5e1edc8ef852f0b6251d43478675118e3ecc8ef806d0b6212f403780a90a060e243cb879b152e1fd44b8547b875e4a0aa3cd0e1192d4446888810ea8ef2f5461c8b9b1919410e0469042a8eb507c31053f9851e51bca3393f90d0e487c3da9473a3be507aa38c255071151bea338a1f051d51b64dc8610a8d7507c0e58f3128d3022c6f754678f520a3a9afd35f0c7d511e34a9118a6030a3c05487a90f6a477c297853100da16c425e941f115218843c9930087fb203c1fe53c3843a023a980c8c1120949364618904a39f330c3bb5163865e0f0c95788a904062d1a876ca0321d943068608c49239e316a6bfcd7f18f1443e65586bd191d40761b4836307b6038a25ec6b5232e293a14cc94126010a3e147901d05321b5c9e14299a03a16c435c828f0f1a1e0c05485030f4e1eac3d68d970c361b344b58299003e30ac6578cb1195231545ee8c910bda12f4926903f17f23d6486988b315563dd48879033078e511a887d1bb2202458a25ecca9196230ac5ee8caf12d61ae46208471214e40fc25e8bf8a14f3d7c7d04299851e1e9c80e87ab1b2e1b344b5861b1fee16c435c878d0f0602a445490a7221e519c32b801f185632bc6548c5519224934651836f0bda2fe44008aad23763d0437a8298a8cf4f7c9c1c7991f91443e7e8886f169d429e4b48907120a1c7438d887b0022004c853910ea49b4e0c92683331525511e2838cf7288d50be9ea942f17c9519607f8e66a8c7234c4678f8f100230a46e78c3ea21f020c88754618e061ab21dcc3b91151517e1c481310721517660d84711861516e1728e67071d5166400888ea8af1c0c6b25455816600f2a29cd53151d450e8a18c2ea8a330b461186bd183944460e1911095a72b4c658530d985e32cc622930d1cf5513e0dd8644a22306ec359501da03a44447d0544d8312293aa25d2e304f613a29a9c58926a5512618b82d2a2230a3c3c19110a6a316249a8544784a600faa22c32f077e0d8aa21c18d149d444688888a8a6c730cc6219363187150de6d9838e9ce71ac435a871b1e61196e5d88bcf218e30ca326cc5f17e239cc5db43f987f231dc633864f177d0fe63268c5b0cb62ec216fc3f907ee0b7c145542f88663062887d16d115e47da80ed10f19b202a47e887172039443e14780a9221e072a7f8c18d1fe1443e3c188a927ea02dc887527991f613a2887c7171102429e19c85e8a03b49bca184f3f924a385a740d0a7171135fe63786bd18b5359e38d8f3e939b293c4544221939a08823abcd671809167e80e8bd68ad71f2458b8b5e851f443c9ff8e81051e022c8cb8f310b06477c4738d170ada15ac470859f12ce1c2493c86b08b3f443c9ff828f232e022c7988583244602a4a18428fa21e4ffc14787570b3e49649c5459f9afe167aa08c0ad0079371645a8c129acf11ac619428f8b3e443c9ff8e8101523fec6bf94370f9a4e2c2b68565051e50c4393459fa21e4ffca08859f19831c1c92c459fa21e4ffc74080a90b3e33044739435039623840c6856d12ce293c3e68e4d1f4133062cf910f27fe50ba2cfd10f27fe504474080a90e361c5c79886b5283e330447389c911c2359c0c6856d0d4223ec52793fb0a5e1f349cf88a9049601bc7cc82a507ae0bf413a859e998349bc29985311b8a01bc3dc921310f60cb458b8cc0a8831fcc17a87f88eaf4fe438394050d5a1ac42b6856b08c21d5c0d9938aa0ff21dc83f531fa8420212887d10f286e4c7aa1fcc291e662fda3a0c33b0e8150f64078844a86f1ee47fd87691afe477c29794050fe642540368873037e4feaa18d4311fa14c7e8878e810f9a15b42b28d7f051e02a498f90d328631da47fd92f10e3a23ec57187f505e21f2298fd10f1d021f342b685651afe0a3c0548fd121a50a3e3b48ffb0c7a356c38c8e67276e1fd43d2828f152d35fe3b48ffb1afe14cc230806f0ff2465c98f829ea85f14cc2988461209601b42b6942ea85321ec12587a48f7b1ef43d253f5921650cc35653098a0650a2887ce810152140c8879309057650dc984943127ea072ca1a81bf0ada14bc0368e8b149e504c7d0543b845a0d8aa1cc7030c794c2698485b10f7214ba984d43127ea50b4383871b0ada40ec9dc852f10f6092c0378905162e25a41529308a8631ee4298510f9d02140c3e6856d221e0aeca189435286f1ae49c75435a7ea072ca0a8620a867175c79854318f9a15942b68d7f0a661184036942f8d6a3a2c32090d29d57326c7558bdca857) (q (ReplayFast.packedGroup 6 0xddc77252e3a1ea3f1c08684e7118e190293cc0150e2a140c7d9833727c207dc3da89bfa27a43044df51ad830e13dc35a8161232e13e413884f500363edc6ba80150bba479a825c187015209c414c8703208b13e47894fb789f213d4292852100e21edc56dc28d115210149ee82d305de2b6a7a4c41105d21392789cd751f65368e6288bd918e62fd46318bbb0c9e019a5c5c78d0a462ba6220904b00e12b7e03691ac94ab4f246598c95125a31124b0c7af04e11ef63278c490cca2eca327c64b0c9e2eba138c18709ee09c435645ff9b6a506a2f4cda321a509c60c384f70032411413886b5232e2582138c2711f9a41140c384f7003202a435a9197209a36d42f48189163652345994325803e2ba462a8c670cba3242138d045030e13e427b80a9232e0944192871b0e0e00542ff827112d24bfa138c4f7232e1c6c00a87070e2e006c00c86b5209a01ac15281891b6a09c43de93090a3a1f323dec5030a3e14949a9427184e20c6c93c45ff864a1c6c0c384f7232e005438b84f90f790c960c384f70d6a411427c8251029e465c054850329120c942ff8a550f72069400f8f1294ab140c52a87cd15be007c7d08c2b18820b5ca454adf97163eda2ffc019209a06240358db509f213d42ff87cd21a6515c9be45ffa4b2257ca2543258a0602a40c3904509ee465c27c82510d6a00646da904d031252247a4806b09ea1ecc92c8963064a023443485ff15bd3d26a4692e307261ecc0d2801f185632bc6518c9b17ba3d2440383bd0eee4d645fc548d92ba1c14274831d0029522600c84f70d6a41348cb8db5029e13e427a87a70f5a52240d28fa11eca007c4918c2b1882522e2388db0a9131ad40c4806b21a651849bec95f09d247bc9be87a484e30c6c271827105f9496e38d9169920a21ec00a491b923632c4654891f1881246e8b4925a923324646588c411242324248cd4891236246461c5489992a24cc62254878ffe52164268eaea8570a8417ac2f105ea1e92822c18709ee1ad482284f911ce101445453eb97d608745e7531797ea318c61e8c8d158a2eea822c18709ee465c82285e924b22c6a2f4cfcd0e361c1c00a89270bfe17a2822c18709ee13e412886b502c2465c27a90450e361c5c3838015262e4fac984851d27fb50a43e653eb830e13dc27c90450e2e465c38d80150f7b13d443687bca62f140c28f85250a4601c498b93538cae2ba298bc28d0f1a0c64169840527c14ad68d7841097170b5c5c55113887e412e1469448a08b4fac0c34fff982611d46204cbb843a2f722e7ccbb07420e945e54325802a0c942e74e5da7f2327256fc8a515b70bac3d24a1f84ae4fd22e7c5cf0bba229230cc8b3181d09468cb9353288200520c3c251030e50aa106c6af24ad061e1478251030e243447080a9041a43f475b8a1f05321abc5508a991252186250fc28f04a2061c48688e1041a43f475b86af15422a3448886198f5e0072106c0a9051e2b7c0c3890d04a2083414c8adb120a2a64550885f08c324a400e420d81520a3c56f818704a21864106904b22263adc5508a8d12220072106c90d0f761f1498b91df0a6216ac75b8aa1151a24544898aa915321a1c7ff8b42830f0a3c9fe8187041a495c688939e841b061c9fe8251051e43f475b86b5080a08344708937118225349cf9186841b0a3c0c393fd21fa1ad4202841b04a24e7c87e8eb70a062a0c55087af003a1ea483e8801198641120c3d3fd04a20a3c30c80a911ce061c92b8461067a4ad20c3c50321fa3adc35a919702c2061c14c871b041a0cf472e8012841b2a0c51c8aa115321ebc00e88010f5228d482290f919fe1af45568ac319a22aa44a181ad01c23f1c31088c709cd061e87e91970f5e061c19e8fd708220a5c10693f50025061e87e8eb70a062a0c4f389eb15420074546884d10021ea482287b5143e33fc4e18a530c122ab454390e1030d51fe8b38776a8571ab43da87a923bd4ff614782512096444c35a8769131b26343fc51138f6a477a825c7a904a13f3615d870712d52b7e56f86ab11091fc645386ab0fe13f0e19e8fcc9acf1ad420387f8910b0cf44424adb8e3a0cfc0b49327270d17a6436894727f9118635686b10b4a05840384251851e02a41288ffb069e118419e829d0026059c20c446184a20a3c3b485e904ef0cfc4544251a8fe0a3c12887b1280a477c8cb86190f663adc13b85e90a5e01bc11d911284ef1ec48ef8eb719ae219438b926f27722c5c0424251a8fe0a3c05484610396059c0b48d6715b6412c3dc9405048e1db419e93f504a209dc7e18fa0a7eb17642ee87a4a0971db419e81cb02c21f34293807105221044166942b2901359e9fa87170e3649bc2f4876d002621ec2b54461a8fe0a3c30c85330a621184825806f0f723adc8cb86ad0476359c56d9113a2263cae19e82518eda3cac12880129acf1c6c6b385e90eda3cac3cd856aa8ff0a3c05487830f4e072c0b4947f28f95206148820ea8ff35d478293f4a8fb22a4a00c33d20ed359e19e8d66943f1ea450f53f9a8022f7a887c01d143a2a0c554884b12f141de042808701064de27fec95d1ff93f4e8878c649a3710cc7de4885853a106230cc28f01520cc444286190b62186c94591af1fa622aa30cc885051e0cc483b8d1b27f215b430c88c70a5e0d9c454806f0406504e3db8234a7f3) (ReplayFast.packedGroup 6 0x17a4483934b030e1ae41478503121a4e3a147c0a9037217a47e8890b28661e4c43c8799120e24349a58f45030e1ae428187ab1fee0a3c8958525003e4fb27fbc7831fee18f48f9cd7511011e0e00a81670d6d17a60c385b10bd2488c0dc87830c2a4f12837c97d14b51e0e2f481870b62488c0dc85350ada4f122f4c1870f0617a430a8525051e4f8c86945e98f561e0c0dc81870b624db4296801909ea1adc0c7927b1d1617a40b55051988210cc5fc5029831e1ada7dbd0512285387e62f85ed188d235e6d5874f27bd0e16455833105824ad21bbc041007a190a138c6b720de49f419f87488373061c2d8827103720c963d493f2862f42141bc9376837306e413881870b6202a436b86cd121a1ea43da87af0a5e45a484241b984e21ed40dc8271030e16c43d48534837306e438b8703030e1a9c054861525160c5c28e828f24fa41bc19f9186862f061c36b928b0c361b6430a827103721c5c38183250d4e1a942d886b90152140c70f92230a5e398c7db86410032006c45494410f6e0bd41c288c312ca1d744b2831700a60bd478a907311ae4dd426f8341029a46444258eb506ee2a1c446901921f2324c2f68c56a033313ca3c8c8a9d6b2f6c6558c9918522fdc5de821d075e023a46bcf1509c60b4c8348211020640623aec44108290e16464837b20e63f744598c111d8230520dcc271030e02a40dc838519e624dc471844b22d24c021c2c271030e16c41c281b90e3649bc38e80a904e20a6419281870d4e1bd42d886b90a06185436c861b1c3e1ed43db94310a5e398c0298f15003200548b4887b12861e948c8929f047a0bc4817814511ae1d7475a87768ebb30945eb8c9d189e326461d8c0d177240a4022875c9d6b29b467f8a5f155a233c8f948d79e2a105420d88d70eee3aae6388d5f916a303246bca6d19fe297c55688d723e506e613881870b6206e436b83859c3e4fca1bcc94f1abd06e613881870b62387c9f98eb52086061c2d88e1f24460c9413885030c2a186c9458eab003613e428e87b71152014c0dc8b8b23ce1e941c28379029225c20dcceb5030e4a2c75582710f6e13e430a8e1f064a1ae4054850319ca4d4414a82c3057e1c9c0dc917512ca23241c991ad1c1a3eca8f9cc9318ae31e47788caaa35b46b46568cb3193e2ff45f0900f185d46b684c88b118ea3b0463c517589d2230c2714eab830e1a9c0548eaa9d6b387c13881870b621b349f94eab851e41bc93e833f1d69387e3d48270998b0b0c17e43258f5e09c60c383250da24b9c38b8271121a45d2138ccc525ce1c5c05481870d4e0c9467982712096343c8f986d10dba46b427c84f50036006437a85b10d72140c70f85350f720bd400f8ca3195232c47558d17062e3e84169913b046e038c87f4e1f89f213d400d80190f1a147c9f082f526c60d048c8884b05de0b4c00f8d171922319c6548c55196230ac6208e1f1de54d8e00590572892259a973c27109f213d497351759abe24628b4c71b0e3a45a248bc91722e94d4e4978c3ea5cf007c86988811efa4b8e43d91909a1f112c6874325a35a331413881870d72140c66091f31f9a4e3c281851f064947ce0c385b1235a1e9c3d88534a35b09c40c386b90a06149436b91ad1f9a4e3a8d6c1870c2a09c429284f909ea16c48d693df0e323e8432088a9070a4ed28d6d1ad04e213e427a801b0032434c9dc886d115247cc93cc32f1101496e6618f6ea3e746441a051ad830e09c4945861509ea1a9c054927d066e22049ef8fa0998b09c40c386a509f251048259351002a1c74869453394be3bc2138c18701520a3c2d88271198a14ca138c6a71fee4a2c366906f24fa0cfc138506f867a0a4420c4271810a4ee48c34187830e006427b84f90a3609c43565045879e444244cc89917f5156634792f28a37239c35a9197115210146da4271830e13dc27c825104e20064054851b0ab21c6c38e80150f521ed4739904d00da14d4a16896191824bfa2acc51b12c2061c27b84f904a2156413849bf9e2a4d4c65545598ab226fc27b87a90f6a022483786b4959b0f541b1455989ee0064292851d0ab214943439434937f2b34822904b0f521ed428181f7210a26fa825c7150e320052822cacd09ee0064292851d0ab13ede38c8ee58cea4f925c5c5dd10f9156628186b5283e50d4826855925cd2b3638287090029146e4b0818709ee02a48cb904b0a36243492d90848c9b322c4948c988a37412c0c384f70d6a05848cb89610dea13e412882710152146c94f8b8b0e361c5c00a8fb70f6e1ea427c84f50a061ed478a90c100a621ec97f87a51182230c454825525ee0cc48f9864d1133315c6348bdf193a324c3988bc08c9b2264555897d13721ddc9b1864d159a31825c5c51b2096061c27b86b502c2258427c825104e22e2c7db87a909f21ed4281913d1e2a35d445483311fba1ddc4598cff17c630545568898971713dc8cb80150e2a4112574c7b500a5146e0c384f7232e09c4054851b0e36250c8b4451ba096061c27b86b502c2465c4b086f509f2094413880a9235a49e404687270f6e2e2c78a84f909ea00642818d7511520cc420293dd01ce2ba428d913d00a64b8c46088c30c8227fc0a681c91dca4d4c7ee88b321f24d6660586bd18094d4e6528c5718d23274a428c92a613520c6464ee598a631947e98c8f0cba))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x323a9a9d3531871342e685916ca20b1ab488286b6aa5f24f44834069819201a2a96ca7115095396248849322d91d0e2118e7b08d61d0a4cdd4ff13365394485552b907a08a43c8552998522f245358c18aa4f175c2c755259b8e239c3c882cd08b9548e64681d717755486117939caa3f006c3b28f4eaa3b323c6328c3f17ee2b145de54d3984630645ff8c1f29a62eaaa8dcfa911cd475604591d4aa33022c00c858502d61adaa8bc18d00e150c6a18861caa2b24f44815513a8f2160c3f953efa7de128aa88ccf311ba543e1169444aa1b30fc20e8bf6aa17176c2eb8501010d54264a48d4caa0f19f40865505929248528a4c5db22914c8634e9320aa070b0467251038db24a2c812910305821fd2a80c589165553fe686890aa9af241c17d94d6a9fb16245ad4cdb99b60b0c23154fb836e07040a552c38022004c9618a34a9f30f44112836aa7174e2ca70461f9bde187aa7bc5b50d593b9e49c8ee6a9eb127c9a554f3893a522c04152758ec649d2a78c1b7094553be2d386b69a630cbc69854ed8d6218940de8deea9c3538435854eb8ec63c243fa8a050f21539e19f8d64a0531624a73902919b152c62c494b0a9d324e4a6654e7905249d28c2c4231b5e269c73d83f50ffa4612a72c49f22d9538e3508622a9c337bc31254df8026005451a4d658d4e3592a6ec625168e0d9c113928aa9b74c246524eb1a7f6005475854d9893e2412a6bc4a11c2d535661d8e7b1849534e0eb800ea9a3126c4208084a99f4f5446854cd90be240a128c76f0b1609420d7c06b035d532e38b89029aff31e46bf8c351b9e307aa64c8ff20921ada034c0c100d1531e36b88e511c2112482b85b30b525316a0f8624a987360c87354c1869a1b74a5fc0f911c952ee31094bb0c3952f68c68620a97746340e5466d883623a2333c66d0cce317aa5cc2951ee152de0b48086a96b1a3430e47e98b16021231cc1610fd218e2a59c9551dad472e47391cb01b20d32811d023204152c6595948486b305a419f8358a95f465494554ad8322064c1b254ab92a623a427681e71b2952a634692f2a9030cf4a4054a7867a105aa52c2e91149018e3bd8d8100c5528e17984129dcf1b5c6db878111c23654773818d0085528629b8640a4cb0054932549f802e038aa4ec3d1045a09f2a4dcb7d0a2648f2a4cccf30d4a1a9c225829524c6229c20b4b0588d211c423d8c41160a304aa4bcc490df2313267dc099012a1cfa582cd17078a2c122abc3390aad330e67d8cc324c10d660688358a92b1b0440c88cea927206c21588d0a923021c2c746c980361dbc36443dd87ba07b4276548f8ede162c59552a995861af454c4eed867e4aa477680108c730cc431c8070a91b059c93e93b490831dc419e8840a9170cfc9545489892e12548b65485a5164dcaa41c04904d5515e04a8097098d45be008916e8bf317e42db4669a8ae3fac3345479a0ae239aa2bc41308220584a2b4b2f8ede2cbaa2bc29500e1512e36785b6a89333cc9b944358b0616da183c307086946b634291ac85b70b0416d45158a2a20643bb4d05938636bc68254318c4a1a348c652b5843a3dba337ca731b5e37e495a8d268307060c5d8866f188d50b69e6838aa8374d145ea53ff97ce211462153f381ae18929f6cf410fa64fa66508c8d218a22329f2c8b318214a9621192a4a7c31a3465e53df81f600f2808c647196e32f48085301a76a4a2c8ed41af81be4c020d3c1af034d4f2621483f4a78f0ec41dd8ba6834f069c09453c588821d1a888c39107120f1c88853c1887e0b142084747866e1d1a7ffcfff19614ed694586b0a6fb4df462b538f8b1e3ada9becc470d7a3132670cce119ad3bfe38d8efea6c7102c2c286b6a6a3112c6794f71867e3dc2980d28b0c49119e198816908ce3402973c6b10d5a05842bf8070a56b1ae42b986aca55305a4680927d08261adc94592790336169c37941b9964606e4119407b87a601ea8b6c01122d949ee19b92a8a4f31b3c9e352758b1221843f94505890614128d6c6cd0c393fde24a80109d2f187431280dd0d41061e9df81869acb49f49454ce18b0a021a56dc585002925c60378e96830f061c32244678d6e169c8d7840f9be2105c17982a0851f0b3423341b9859a10520c3c7650ece00f20a2c3d5168d02a60c385b1051e1ea43da81b9064a1b3436b86d90f6e477c3d786b90152140c35b840f1d1605147e8890712162434461894310961e6c1c78970931b514c88049719e2a4f045ef8cab193a310c18693e8828b0a3c3da87b700a6061c2d883250db21ea48ef81b90d6e103c745861b0c2a14bc00c816b0366051491193690d9a1b5c94587af0d7202a4281908512e2339416182bf22ea259446483931f66458c8d649718f5e1edc3da87a912e1103e14781870b620c943d487b51cc622a48ef81b90d6e14bc00d86cd0dae4a2c91187b70f5e1ae4281898d1aea2b6c9ee8405081e3c548f3878305a6212c43c82ff210a41cc2f488cf27d232722f4caab155a25f47a0877724e90a3e0dc81870b6202a42f48fd11e8a4d2c483890b10f21e4ca19828f19e61b5c46e893d19c24ffc29a801b0f061ee46b282a711520cac1699279046d33862f481b90152241c147893d030e237436b8cf31fa2242ca19887926963d143c687ab0f5a365c195801b0f063382147c0a90372) (ReplayFast.packedGroup 6 0xe32aecc03d007e0e32a4cc33d067e3a642c59499069a2364942549984a25264790527ba4f6498aaebd337164d551eaa38caa963f322c58f8c9cabab503465954f3a64e004c74394f29cdf0b6c11a82cd1ee118e619884490c7252e47f5803f010a020c01e8e6e8c7333cc13688310c713456424955b1a29574e0548790a4f71aa420a4e1385ca005473391f724f6384aa64d4c90ff511ce93e82a0860b11cc18284c6ab9f17b4ae755d1866e0e22ae7cd391129573638e849d120d572e62f893516722df457690c1188e387c75c8d39039e1bec39e55c98d861b0469c55c7839e1cf2025c9b91eb627dc025535191c24d4447154d1893a53ca993d4d1067e05a499354f382ce2214044871d2b8653caae2c49b093a25b2ae1c58b0f05534643b829b29a21dbcae0c58b0ff556fe38d934f0b1221d466b86b712e2556c20687f6ab7b25c4aad4fed867e3fb493e8e43017156b604481670d621adc2d3900912e21bcc20b81991dda56b42c7801b054156b62c5829d01054c8e34a92f6a0ff251c83f8eff1efa5394ad6507f928e241c77f94e49d9f1a9467988d920fd0e9e49c83a719e64c8c76755bb916a303aadcc49f2b5d08661e58218aa631b444a69530ab6f31ec4888c74ab6b30ec9158bb89c33124470c55b3879256c6247945aab53004400a95a8ab5f24fcad6c86d120956ae00880150026294aad4c013158556966f99082aa83312420e9540aa0b10749159083174951ae00c801b068150068dc873ca75b032435f860e804324d40104f4d8cd63d327cfc94d1f3d4c9619f94009a3724ac68d51b18dae4eb245dc1c51175237e46f8fdaa05b11448165005923e46c27aec915148d0ffe2a7900487af0f5c1ff44cb8676132a581c33b1eb9111e2238b029b7f04dc6df42e190de532c3b492f11c46240c39082e09bab25441d38af7264910864aa84211baa345aa1ac86f1282240c38387690e2224140e282e188ca1e943e482f30ff63c242d48f6a80970eac02540478b8e0b82010c021008d179e49485e68ea737bc3a95431a86a187231cc63900e13bb60b48eeca61b2b449864b8f92262e3a7a6c9351e993e7e3438f9e8c931924ad254178dae50c2a00c8a728013d262428f48881f0cc420750cf8376433a9d6d41726a508fe3b6823ea6f7399c9d648bb811222ea764c1991d9115063df854091bf237c9bd50e1923a4382900c06f240140b6035902c8ab71afc2ad5277866249da961c0152585440e3b19102a0531c6c8144db385f636ca1c2c06f0709442e30d946aa00b1dac80245458ede442a033c66500cd07462a281d085630ac40a34ac58cc22b12895c71722553c9612a8f24a9a321dca68549d8e265412a1cc31f29393a2641c8e88a7cf19c4a1c5387a70e3402159c2b31a8d3c7e0e293e6960f0ccc5834ed38eda3b4a66ac6771e3d2c0e1978cd489af135c5814f5784aa3d5a76cc7711db13ede1f78fb6ab1b1c0cac6552b8ece54aaa26c70726354d4e36b861c926324c49a95171877a45c281dc5d920753d9e0468f66a0f3165483c52bf8c364afaa21c405288506ce0d9944c84832404120528985a24a22ad3c095012e1322ad2c0c90d7e4502ad1c6fb039e1ce2ad0c4a11d6120d641a88e0a4eb208c93a559f814e0b7aa2ed45d189a30c45f49145175d5676aba88e7031a1172abac5a9108555ce61c8c3d2b2630c2315c62b195955ae368956b1dae238416895732aea1172acdcbc317fa45146225599a7ca32b2acbcc9917ee2ef4629873117b555c6ab88c9eab2b306cac9c7ff1d5d5606ac08bf6ab23325c6288eef17b14a0611794449c6717b48dd430b9e6638cc94040479b320c2c023558fa3aa242aa8fc6b10d6e169c2c795792a3d3f567ea8c5aab1b19ec31f8ebf12823822ac5d1cf1cf556266308beb18ca403c5e755878df6331aac2c2cd00e1560e057818b01c53fbe7f78c6aab032f9c49a8bf0aaff31c45f68c3517a225e4639557d97e61ffc5fa557b978a29ac5f34d8d9b1a3192abcc0192a4e1adaabbc6db19e6415c16788e2aaeb063435855739dae1b4468b8d130d5955c65fe8c5917c21cc45e1556f987630945f98c9f18c2322c5dc8471228918ae43f937717fa31646358c45192a2f0c28985ed018e075c31550b18d2e42c2ab6c94f1f0d4b065fe8c5925822f82ab5c94d0da23b5c47090570b5253da21ac43528f1558616791952ac20d8aab4d26d0ef1411e8238c2eaacf3254ab2c8b318154c8e99188e4aac73d2c42355618162038aaa4c397075e2ea27e5cfcb2a91557e4ad869503da0f842d6808b25ed023e10e83a9011d55761cb900eaab716d442455598106021c0428eb0aaaf3f7464f5555865e22a4a8c84ff062244146e855538d9a1a1c30e408186660202aa8c1110171553ea088b46aa9b144c62c554b925639ea6d9c4a11b66399c6a25549979e4a94619554798ea319458f8c8ea9bf0044a6f554592863532aa1c21101764aba98ac0dd07b61a3c98a554197a230d42378becaa7f1a548584ead9b063ab2131c51306ca0d8c05d821104c554f64588bd0aa77473c8c0553984223dbaa9bc019021954d62bd86acaa67348473d5531905623829d3d4e9274e32a4648893518825454a97887529c94e9ea74893126a65454a97887710ea124c0098011002a4e9c54c49338dae3e72498c9311266)) (q (ReplayFast.packedGroup 6 0x2b9c6a395bd19c92b9e8428ae6963f1ed43d4800d210a048435b86b10b4e162cade86f31e120664776808315cf5824922440ba9463bb2006c12108161dac3b68ae726ee121c2429265060200440064ae78f6a102c3b08769087e58fc36d8e8c88170484030840a90fb0bec43e4841a67a57a2205c277115235d420586b10d6e1b74420907709f6453cb214841881255b4b1d917d01064ca2090c7af02410a3e58f8c7084e31dac3b68ae6824309c42db948b0bd20a3c090808b0aa218f432286831aea0432090c6af024117466468ca12c7a325a090c2710b6e0a3ca4585e90f521744727812116fe1ac22e8d48b1ea656f43568d470fc22104b04428f84e216dca4585e9051e17443d48f4700c217a483b8e4f0a9b153466545e9a10a1d84b2445d18ba209c42db828f0f523c5435c90850f6a430489e89bf212e233c55785e914be4b9c2898c5b18be319470f84b08ba30a3c13885b729164214b0987a92b7a0d3c3da964e8b6f1edc46f428f84e234040489085087e0a3cb28962520ee4c943d492430d6605842db8547208916de048883f264a421489e853125fa3f5c208829100e216dc2e885cd0f494bf64df90971e2a106ca6d85e925ce144c84e52e791623122921c08d0bae15ec2e98ed30f6e110497e87a4887f1d84b25428f84e234043588167051e4de4a3e961f01224b9c21f87b708221ea49ee883f22250a3e358816704e202448428d011a8e1ed43d492448123253c04842718f520a3c9218271291656f472791af29023feca155481851e09c4a4591af0f52393c92195bd1ea650ae030812192e241dc1c085010b4e1bcca1581209ea7522cb09834f0c0f0054009960884e30a3c92187a90db64bac13885510c7a191433f8f53235e181a138c6db04e21da474691ae84e333cc36d927b1aea22a4746833d264a2dfc1c082712c89490e68086b116fe46be3b5876d2c112dfe4548d75067a0e045bf428fac9a0a3c453876b0eda021c0b4948b1a0249f4679428f8f6a59343d4828f1e8e181ca4591af0a9a0104992939ea35f1ea43038f47011a022cb1c8adb1c9e1402303cf47011a022c36d853511520cf419f93252a16153456d86069e8f3fec93d95bc851f59343d48d012ca2589499280870a623d1c41f828f208a490c2e985b7235e5742147c7a92c9a594441f96250a6234040439325208a490c2e985b70d660584038829108220a3c54f9480acab449c6285625811a022c56d86ac9e8f5934b288d010f524c9404396550ba61acc7a384492ba32c1cb124f478f6e1e747a388e5118657447d94f478896101c7a35655ac9a3404b289325010e41168228fb2aca731ac62c8bfd17c22f0c0338c9ea08b094c7698fab0712175c82256519a0221c46a38841010d59363d493772c9a522cb248f12ac9f0054922d0c10aa615ac43980132b5256ac9328e1729be491400e564d8f524ddc78987692c961b6c7469648ac973404b24c7b52c7d591eacb8c8eac8b33cc93d85010d52343cb21c87d23cd59064268c62a297452c64a527b8db64bac67986dd069a0a5493d4d1191525124688883311cd58fe3b6876b136a2a3400e8a99158628d4a438a529d5f30146058c031d5e3032b1ece7718a158ee1a68f20ac734c94454563792562a245558a6b12fe2f62b14c6b702d2102cb1488a8ac6b127424d918fa31e384a722c3cd1c894dce03786cf26e558ce22488e4ac6315fc2db562fa9463dc419e8084abcb5794a51562d986a58ae45a8c00ac531d943b38086ac4f49e42c796269abb0cfc6ae5627880e1ad26d1cda3192d58961988df1082205840b482db2039588e6348c9d18ae2fec5ef80671781588689c916f29be56acad4806722f134966398c3517da31c46928c78ac3f340414b828d25ce0212991c3e103da4c8a175c95b2466120c1e4874b09d65744175945aac3b1d8c14a90250ff1586e4a694c0ac330f840f68695028d585e93c9372ac2b0e5472a5613a8ce059ca4588850105519e044808b2b8507be4a686d11dae4d44048844d25d616bc689875b0eaa519c34a81eeac231224483543fa02a50fab07c0c706955836ad592652b5245bc89c91790e62537a675c6830c792c065808b4d172233aab05cafd16922e346755609808200f4322560787323bd2b02c08b0112059c04187830542169c3ae48df929e237c04855db82060f3caed90ccac07229c1c854a3a946105ab00c8b3180557fe07e8640abfb042c73354db91a62344a6d8807154d467619e919cabf757ec6238661175d57ee32e866b176157e66118c5f18722edc5f8841d24555176a2e8c1aaa47548c61e50f19916323c6268e6919192dae20e865d142a296c87884c116d644dc69c55f5abea3512afbcc1b222a2f22afac4651ba155c66359571192957ce61c8c8f1926323468d8bf0abe30a8420a4ea78d6e3a9c35850c5994a2fec6218cab12f22f7a4c6cca118a22eec5ec90c50a26263488a5523991a548c862873c8c0f1ab42ef86db0c0d57be6468ca118a22eec7a68bd89c8b0cdc24a8e44abdb1ffc53555eb872a0e745e255e997c6303c6008c1112f22f1aab9cc3f2ae630eaabed57d17ed579e6068c0f0ffe3042af2c19701d1578e2e986b68a37146c473857f25d55786166823aabbf0b3c11d462b8c56327a68ac2d11a2957762d98534a98353049a855db88ca) (ReplayFast.packedGroup 6 0x44607487690eda1dac45381ef0222120c1e494712bb205a42394111822207bc07487610ed200343da8fb30e2a09c400884850b6e421466542718ec21db43b5963f1532007448e8a8c822307bc07487610eda229c00687030e0a0bac3db87b500a64c8c088827102d239bc00880b9201a5792138c76d0ed61f8c4d741ef81d21d8400687b50f2e07bc9bb963f04e22dfc38a8ff716052dfe07487610f6a07bc9bb963f0f6e1e5c13890a50ed2003482190c1270e1ae484f909916fe4b022e8cbb7175e521c5dd42718f6a03a43b081ef26ee58fc0b487b70ed21db445382712946106c2e88449199744f44df88b3180a302c6088c03153f0dd460645d19fd217446228e9f17f922e6679900884e312ac23941ef81d21e5c3db87610ed21dac453800d0e061c140f7827102d20044a5181690022429445c849500c2357493e96269173253436892eb0d57344c75b45d19fd231ac5fe8c5917c214d67778c9e81d31ebc07445058112020c19f847281d3003407487191e2510fe2d8853487ff0afc15040e981d20ffcab6800d0f52345421f823b002510fe00680e907fe55b421f87a91a2a1ed4842850524ca1f24ad48e17002a0044ad5884b0d7a4b0c00e851b8bda28aa282d56d0f5234543db900727e910fe786956d0e061c143db87a90f6a345402982e51cce5884282932287ff03a400683ff0b6e024424184850d4e4de45c5843f0bb2479a1ffc6af0f5220fc0548f150f6a1edc074800d0ba2421489e89bf0a364c9483b8169153e1c549bc86ab090a528c45c85371aba106c13f94db15562ab47ba8a7707fe22cc99e87d48d5739743554a9fa27a4214393904325fa4fd43a382568a3700642a680150a360e0439345d18f6e1ea47868237107e1ed4074800d0e061c149bc84852226174483b85530d570bd46ae45d1a4f203a4006870526f21c0c3d4883f0152006428d879d09f63bb4074800d0e0a4de4242870322223eca28dc48505ea140413bc6ab0afe1d72074c7af0d5e2a7c074800d1aea349413b43ff8ba2318a13bc8a9001a09dcb0d94c10e4e2304a4c4277801a09dc454907726f23344393838107fe0bd428d8d0f082a33cc66592ea8a3709dc35386ab0a361404192c5b3064933464a686d11dae4baca218ccb8afe1ad254fc6af1e1a03a400687b70f522a7c6658d151e72059c66880830b16465cade87f301521e645974f398022005479c4ccb953e1ed43d48ad1001a20fc89e80a919961edc3d480e9001a1c9c9bc8fed0c6a153c9f14fed9e1a03a400682f51cba357404285010d56106419b8fe9916618644208fdc9a2b0d3c439829b0ff61aac2c58d152c5d3ce64b691790f92385c8b7801d10964b0c5cf4e5d90fa4fda692c7191f6533460e181c51fd9332e38c88bb91763eca239c47308312a7e6ba81ee8cc7327c7348c5883df455400640e9801a1c549fa8a9f001a17642ee808d1aea479a006c7af001a332c3b487610eda1dac45386630f6e03a457391af010a020c79c40e983de022c7a9808702d2522c6808e6f09061b4c80687b500a6557c07495508cc7332c3b48761001a07bc78a876d0ed62b446688ae7136a0214041801d15422a3451a8aa90cc619bc3db8a8714d645ba668c00d03de2b4466587690ec23c543b6876b011602347a9808702d2522c68086b708d212ac35c85730f6e1e5c8528cd11fd234944678e5c9fd333448a98e8d1fd249fa692caad1e822b4478a8d2499971ebc6654ce3a2462fda668c1f715a2449474691531e2a33446568c4519c62f82668cad1224a454c78a911d208a3342892cad1224a453c862d0c51939453e78a88b1195a31145fe8b9f17c14496abf8c74a247319488fcc99177a2f6c0338c52a20f59046325045955625f43bc90989ea7154475f4ccb999600347a981ef0f5220fc054854d2c713fa645891249a4b34947f48c449a4b22c469250079aea095a327c64f0c193fa66568a6b17c13f6eada8c609ea71624438950124f21ab2665c7af0d5e332a7a3cf6f2ca9332e0068ccb15ce3c4c1c08ebe9ddb0cdc7d94e8da23e327a665c6af0f6a1ea43db800d03de4dccb0b8f0d00d6332c77680e71cd63a3443993b72c325882776cd0129720044944834e9d1b39ac425887322f2385c4b6801522de4b0c5cf801c9cd72d7c2c58b5a9997519c13b808295cf05a45738d00801b1ebc0064121a0121ac2030c06d200d0036006808d00c21dac3b68769010e05a468086b70b4e0484315c9710de60a840cd8f7082430034030876d0ed6021c0b486b70ba61d8468085a70d721da4453808d011604849758f711fd23f6c18b935109564efc3db87b50f2e230c86090a5071a03ec3158b7f916231d4891957e847716244388d2a80c3018411d4b1f887e1aca2f4c5d70ba63b4a21fc33d0db633cc9758291082d08ee090800d04ee22a49b18086801b0034842823b0ed217a421f816915cf53bc746423b82422b9c11d8487090a004a11dc00d0f521edc5738b7f067a006c7868b1f1e5608ec03789711cd52dfe3d487b715ce003419e8f0d163e004c79595df069d2c7e78695ac95cf048458f8487090a2b9c9bc4b1f95ce048443e8b1f02ce05a49bc8465092a1e941c08fb2963f3c340908ae710fa003435b86b10b4e25c4804858f220e13ec9fb964295cf1ed43d4800d02422c7c0b38169081a))) (q (q (ReplayFast.packedGroup 6 0x212c54189790039277e5078acf0f5e1edc9a9861d0d721b544ef8f0d25622d2c3b5876d04222a6400e8aa1145e28d24efc6230176187435c93531a2a43b478a81ef0472522c23489df201a32aa4efcdb31886324c5ef8ca5193a2f045fd933113be3cba6d9cdb32056394c5f88bed164a2b645b48ba717d22fd40eb866b16f6448c5f94e538866394a507cacf03de34543478cbd0f5e1edc9a9861d0c463c5487680530d7202ec50794fb1216212c8628f29201b449461f4f2983c636ce61c90eb17ce4c145e541e3ac6e25f46d98a871b5e078c9e54a0fa2264bda0f7d2c903de1da44378cf9234e35d45af858b20ba2cac71795b9251624dc5c194c483df1ea45078f2923be40340f7871b0e3a47fc91f806d0daa4254a3a93fb118a4b0291fc52f1cc64b8c8a741efa3be50140f783111186241a806d1df25920db46ba876b1cc6501436a871b0e3a3adc0428e129e530f0c1e683cf25923454aa9900d1e52231477692c1247e1bd438e914f002244e44b6926522de56aca6f87af258548fe9608eed2602241c037806b2b413ca6964823726a6187431182390daa463419d80ad1e521c6c38e8011206b127ca034f29803234547539579011a3474153832b107e3ca2806c3c3079e0db424c8337201a231477695cd2582384a806d3530c3a08e46b2948a941f1ea4806923f159e4b2468a8a0f23be442c81a861525ce1ab281ac7af13923802507d00d247e2b3c9648d15206a283c973c71d0e361bd43db87af11824b048a7913912da49948b795ab29be0044961cf4d00394b0624f92fe941f2b3c9a08a0ea06b188c96192c10e361c7481a95f5047140363d4900ca5930ce49cf51a1854e4682922d2451d3536ce9f4888d111e55ec2cf8f2f23862f52507cd150f6e1ebc4608eed120e3e9c481831119da12848768db329ae004450752c3a03e188c9608239065e55549cf95d8a5830cec8d380ad249b1e5c1c6523f893235d419b876d07164e6c3f58472a01b2b3c68a868f216632f43d787b7121a24dc78a883f0152187480f86230d721b5405d80d1247e493437a871b0e3a23ec8068c4317be32746168ded17f540369998aab155e27dc52f900d187e30a464c8bf721062f6a806d2c1187230d48068be6a583499c93f8bf117da4a645f4527f87522872933cbd517a24a645e6524da682490c48584a11d363ac4922cadb0bd25242921d34110f21e6c2678eb0a47f12646ba83371aca1e4c4854e3b98862f7c64e8c2d1c762fea90ac21d235f10749b8518f866e359250ec85b03c630940768bc8941f007450e8a35146e28e45078aa9076a403a8aac3a91749453e38d871d002944966088bf708665852729ce5303c5448e4e18daf247e1ae46fc511d8e3621d42c494b10d6e1dbca5b511383e606449334b7b8bda29645438b7b0e7a1cfc75c86fb2b9144466058c0317c630345e385ed101e49cc5448d98a08b203c606500d983230c42f6865123761ae430e862128ea13dc06880db2216477c5549025284140260688622997b1a3c97980dd07b652bc34780a91979401e63788b5181538f65558ab113ee261471e84009fef477c3fb8a81a3be2a043fd4f4f8d1e4b1a480c4a3120206f435b8ea70032006c27f8f4e9fdb2a040544fe9a0c24d4a7b1c6d7298e239483091170c493ce673986249a2b250c68a8eed8e36375a68ac943240e33ac0d680150022004c0208d151dca4762737c9c30bda480a700c83f0151345667589432a8a123c1e48717120a40d4a1b4ceb92861c7490a4a6990e253f2450c94d2ad50c9619280a88e6f153c6758f628b6f22845a3428f90e61fea0f7c6b70d5a063ca8c40e9801a03a438e849d2b9a4b247e88299126e1abc090c167093a1c74044847306621ac409089712be103a63d7800d03de03a414784991f56094c9cc924d06a50a3e00681ef01d2126419b836d0b6e1c6c709939b11864bfa0f7c00d1286122496492ff0e2e1c6c8c740e9801a03a453486f50e2e1c6c3db87a90f6a430458b8d1500320cfc0b480111cde528c24d932725fe106c6ae890d126e230c13f81ef1e2a0d9c05d80cf2a8e380478a828f1cba1cdc741d5ef187939766218bdf18ae324c7a68bc0962f006c009855310f62c5a68ac00d14d21c5c08987b50f6e014c3d4871b0dea03a468a849b264e021497f876b121a24dc46088c31e1a369482096231b463494700cc5f18662f3c6238c611e9a2ec2692cf151cba38046928cff155a4604af94e5d9f7a2aac4be89f71a4a3f6c5f94d259cd23d1c5e6821d17d1345600a926505ca56a44b694df2b5645bc00e80410bda24d45718a8319a31ffc7348ccba4da36625bfd5bb18e51cde4ba8aab155a26e453b87db0ae61cdc75b4a8d89364bfa534c6af0b6d1f8e5438d988c5752b40f945b78f6a1ea407485b7001a0bac315876b0f2626d48d7801d15522a645618087146a294c6fe90c1126a144c70b92a914d118ae07485b7001a0bac315801524ca1f24ad4896d29be56ac00e884b10de24d4ac98a828c57003443c80870a9a37f472745b7801a0bac00b81691a02004435b88790b1215ec6fe862a85d7126c7a2427198be196c6324111919e35cc5588c4d18622f347418bae81d3003414c87071282375cac69634801b0034074876b0eda1da40888167038a1412088c7af022107be0309009271d) (ReplayFast.packedGroup 6 0x1c7438d8b170e0e28740008a37277249240008f89010a251c44f833f02d23adc05494a30b1e3a5c03041b991520cc44d980010a4a0054ae6849d02ce25a40dc875d058a1e4250ec001143a283a51cca39162e091c43c929a947333848db49bd947222a43b687932922242c2d489bc94730cf40154a1d943a1d8400091f2943b1c6c00087cd143a49bc0548fed1a6650a48a74a1d80024ee4000871d0e362c5c383849b25fe287451b808502d23ce451d861c946f00043b591f2943b4a2c36a86d70d4e0a343ae8968941f27ac44041ef9946326c6578bdd135e37e40f78aaa93d70bac1b6937f09320cdc43c948d1c25279e78a896b0a3731546488ca90a3632ba4d7cca31936201c6574961803e32a23f4c01f19350e0e00f8c9083df25f43bc801f043a2fe2000c7b51a2a0004ac687170cea34bc9b485510a9e38244868937127e07bc1a8876910de33e47e893a3016a3a8c23484a707065084889810d0f6e1ea4461938b0ffa014c0a686b901761fa46558c43182a57ac71d47e98fd230fc60895eb20d51fa63f48c19180243ac5e5955d17cd1fa688895eb1ca628dc4f38be5178a17b48c287e286a344142c78ea700da3a2a0f7c71726d2153c2a886750d5e00c45738e98800334540f780010ed221bc01886150e361c741a887c923fe0bd43d48a810fe9185643787691fa23974159855315c608fc17b91e686a300040188cf910de1da438d871d169e2c5c3e48625283e02c43f4403199f221bc3b4919d264e0cfc88e8b5f229e570a000c7a90f5e00c4000820b918602a4830883e80631ebc0189553000207bc68a896126a618743118f15107e43b435c928b01760d4465e83e301a2117c30a939f04160804169832b011a022458b4615868222a43b5917f15522a8493f8a3886a3258430e86d50c46407c018800103de345430a8e5d06a208e48c680191d4d0d461a880d711524e7c3b595588c2b258430e86b926a600c4aa981ef1a2a1bd43db904121da3c544d740318f5e554c0008615006232f41f188c31b6500c6aa9861512c2187494582a90c4602ec35c8d1526a643b478a8001072607bc01883d904724634a4586b708d215cc81e900d2c5a279c4f58a1d141e28de7298bf0943b394c5f94a0f8bda28ac42883ef1bf2448c87c8a2f155a284c013851114ee515c3ed827f03f20a247b889e9083626540ea84c293d7394c5fa49e79ca62fa2018d0ed0d5e0f9478680d70ed626d451b8a35003a27ac4f3803115522a645298b0f154237e40eb86551b5e2dea4b0c8c700011856357955300020e4c0f78d15118e4d4c30e86231e2a43b435c80bb0c2a32f41f180d112c2287478f8a0f154128768b48905146a443c51c4a0f8e363c7cae28e531471258646180008c2b1874353928b0c461abcaa98d150f6e0f941a880d7088a528c84a4401866222ac22282c1082d00063d480010f5e258420088c11f4e3802200c0010f5e258430a868f159e1abc92b87b70801258646489371c01100635791df1a2a185475b896080031ea43db800081ab300c45a8c4880031ebc0008a0f01aa07bc68a8b7f11924d4c30e901f0c46243478a90410d721b5405d962d207a34542698aad15623d044c28d1503de3974567902b200e28742008b4b1c7a3ca482ac089121606f475386b700361dac27d91e69c7b2c5c7588e9b2ab221ec7a2876b09f64fda5bfc7af0002283c06a8acf03de34543238e3d0c4a1ab4a7680bb0ae6241c485890d126e212c78a9041207a2dfc61c8c3b186230f42f6866f24052dfe8158eab16fe19bc96d89b714ee4374a694e3d81aa1ebc0008e3d1a2a07bc56786b90dae3c5487690412c5a23044838903037a212c35b8573209a2f7c6528c9d14d654b496d504d89a62ab47a08a7714d64fa46938bd69e53212c4468a6b238538f668a81ef1cba538436c86d51c79397643c958e9c7b3ac443d88c11205000668a8a0f0f6e1bd406a8acf03de000446493530c3a243478a86b9208226be71e84d3135e2abc61c8c350a6630c24d7c4d3200e2ab45578ab11e82297c4c29267061a3aec60188471835000668a8a0f0e361c743db8b170dea035456789af035e2d2c8269095010a000449b94c680031dac43d82d50c8e07bc68a88c125fe0bdc3d284fb0d6a1ae494582a92c5a43b4820902b000238f672e8c9c8003134c8038aab155e3d6c7ba8a5f000242a439c8735039e07548dc49af8e361c7458b86f503de345411b89af002223047d392ff08be3c5441f90ed27de40f49458625017638f460c8c01175a2f9c1cc885a9c7b410478a902b1d563974af78e3d299e346c5f249afa12a0d049c8808481ab1ea43d78a0f135e3ca468a87b70d5e2b3c06a8f0d16961dac042909481ab07bc82a871d0e363454892833f02d2004405c94a310f6126c06a890524fa4cba892c6af1a2a258684a849b12c1425638e871b0dea453ca6f913912da49948b792c32b553ca6464861d11fe359419f8331047126be4d789df90ca34724d7c1ef141e277c3db86470d5e2b3c68a8f291e1a2d2c198876b136a45fc4d794dd153200745298b0f146e2aa451a830d073a02ec49a85ed008a03cc3ff88971af2049a794c8c11b65283e56781ef1a2a1a3c50787b7203e1c74029929f25ed36ce1758d151dda5734499890712063a1c57394df002a25b48b7917921da)) (q (ReplayFast.packedGroup 6 0xb840dc89470ed240a438b94e91fa20384159890d10de0004a0282930d721b649458829221a3c24b04937b1b0e12840db87b307ce3354843801f193632bc5ee8c2b27862fe2149d4ed1fa106e6018806101c21c5c0dc8d0d0d9a2b7a0dcc06100621c5c7e880e1056650145af86cd2812366c33881c10c3d038643787690e2e0baca588d0326f5018607087a700620384266887910f6018438b81b90dae0004149928b0d72212c3b087890f3244ac32286a906c2547c11887910ffa146a269d52d111906e63b088a90d5a1ac4a1988a3016e53841c0944e80c31d8445482930e2e26cc19f83310702582432285250f0615fc00a810126021eb403086d7037113360708761115200c41498717099a134c36c86d50dae1eb435044d39f921c5c65a44cd85261c5c0008e910dae0182070c0310e2e03844328fc9099a02243d98dbc899b00c426680e110ca134c36a94cb128e13544dec717011a154472e93bf2489135636a84d50ed61e542c7912a89ab3f2423286d90e2e1e942a789cd1d4d134e07084cd006221947e487170d5a477ca7644cd81c200c443294cb121a0004773871705d627ac681937b0aa2191431e867713fe432c35893b50d721b5420087b303dd038601880e105271c5ca048d9b27ce02cc0dd85510a9e34b402083511d0e3f22070c00101c21ae436b8f1505261334425851a899b1b5c00080310e2e2c3c41f928b0d723f24a6589690926133426a937b0aa208fc26942938002038436b80310e2e1ae44f38e9081c300c438b86ad0d62477c03080e10f32513c9c540e18e2e28e2030c7170d621ab400082eb1a02059c56d9609137a004c43c8e908063038401886cd0e0e366c66c8d471fa206f42a98f3480630384437806100621e24881403181c200c41498d0d9fa232d63c494ec8527038467c886f0ed200c438d871d169e32d42a9856b0f1202c4312406181c221bc3b4803100c23f4448182b3280a2d7c814855315c6119417b87b3113e06f425087f5276a0a4c12b4b5f9fa253b456fc86f12063f443b4800125161b5ca808b0f12d2124c3e4406181c221bc3b4871b0e3a283c030872990de1da4394858b0aa62b8c23282f125e2227c3fa47298ed20a3c81c82f325e1018638d871d162e03843b4886f169e283c018800127fa154c03080190b162b7c73540618aa613d4030935289a70a9c1698211003e32446548c9b145e32ba0c5c76b0eda020a070c4d3006200040c587610f4e1eb445480e10d721b6436a86d70d9a1a84425851b003e328c6548801195d146e4b5801f0a351a860008b0f121634346de87291d62293caf189b081c3062c3c4876111521eb43d384d30062000435686b1016e53b4a7086250c3a241c485815b121a212c3cd88a3010615fc03886a1146e527434480e11eca08c43c887fd003e32a46578bdd18563104609956314d528766558bdf14d6310a350c6a1143a04fc26748a380360804a9385a90f211e263c480a88317134c018800103162194773934b0f66240c4a289471146227c0548b5f0db24a2c36a8db31b7a3ac425192451a62005c22f91a09a6334c406b94e29b7b022c0de84a11d4e1adc00d876b09f64b326d9d4f511012d7e0008ee716bd062e000818b0d721b5c3668db313cf212c00f89e69b670004269818b0dae1b34a7f8880961f21ec32bcf45120612444b4418b8002134c01886ad0d6215cc8ef818b146e3c545878657121a252451c884b003e328c6548c9b195e30ac620953325b5345678a8daf14e6345483e8f8f1a4e535268accab194a4b6c64e4b0f80022a669d48f44946f24ec499418b89a61ab48ef800100623a5c0c58a37109628e6a76890a946f3c544b5801f18aa32446548caf18562fe42f687938852263a32bc7cd1dda240c4838793037a004451c418b8002134c35691df1d2e1ac4018893326a6482449e938b29da1a84057813f03165674045890b00de1e4c9218f790b1d134e51b87a7146e3b9c00087070dea00c454c86b925160aa49dc865705aa2c3c670801f16122d545cc8c5518ee324464d8caf1882134c5558aaf12fa297c73887390e6a568c0ea90be99c3251c9034b7f9c1e36bc269907119392a6654c8b7f1a6602a25bfc0010e0e28dc77387b300622d7a54cc0010e0e28dc77387b30e3a00c400c8a9916bf3a5c550c01f15412c3e4869207124d2a8683f940a953302a40e5928d02d528ee6188c03166e2f3251bc0010dea1c1c51b86b90dae3f3451d4a5394a631546488ca9195e30ac7198bf894a73c4454a8a9d1b5e297c9998cab19263c6462b4a3b803e315463b8ca3192232a46578ef11002479251bc00127721c6c38e8b170e0e00c40008a370ed61d847f69431010a28ec3124a3790f61c6c38e8b170e0e00c40008a5311522a642a98a370ad52a662928a1d0c4a464427d941e94a700c452980010e361f3441f94290152154c27d94c4950336c46574a5390f61c6c38e8b170e0e00c400091b111520184a1491910f9a28740158a37816202dc79c4a1d8032149474b834080c340ec27a84fb283e4822018c03100c1283e38d871d0f9107be00f81ee80c301840008a0e86331dac2a6801480c32874000871b0e3a2c5c030928b0d4a0c6451b8f7d1c260db47d64a378936539c042431990ca1dac78f914f1b7a0a3418c889f05fa02a43ce850080c3) (ReplayFast.packedGroup 6 0x1dac4738f990b1e1ad40af845d062a331213dc7cd049621ec13d82fd058a0a9213dc7cd04f64e6c44044cd914e1e942a984fb00321ad425e8db52a35008643d849b120a25a40108cf30d4e343a010c49b004225a448240218e3a1c6c38b8b170c0a000438b86f5099a02a497685932c62021419f88a9196e1d8400f8b9918aa328c6548c911882326c63385ed1cd21ffc2898a6d1386354c52f8a870ac21cf401088968a5343c462f44cd8936241446d84cd02d23fca266c71713ce47ca1aece2f11010836266907e8373251c481416b8e3e1ada018c49d1215000601887b1000104de5b4920b16c900060dc87070062366c3428001015e487a000c13703721c1c6cd803123da28dc3668cd91a8e05ac00091b7037a3f420b5c08910ee05ac0428771040d06e60dc820d0062149c294813715be3f443b4886f19b23cdc23292230f49083609b820d06ba06e2203cbdf101e2f6a1aec71b0e3a004443b80310ed233e45a780b11bb90bc664c8c8b17722f5c2cf8b27187508360dc820d0062149c28e8529026e2b7c7e8876910de336479b92230ad5083601881370372147438e871b0ed221bc2b2856a837304dc0dc8adf04190a5e04585891d3508360dc813719b2351c358820d035e4fcc0b5829727ae538214bc00102ce0a5c8b6416b81124c9c0b5420d80620d740dcc001037204dc9dc88770ed22d3a103c06d00d62d6c424858b263d06e609b876910de283c0dc813710de1da401880010c3a189467c87ab283e02c42c580850f72081c80941b983721c7438d8137264e53cc8a782e523b906e638e871b026e00c436b9353241206e4a0f858b19f21da443780b10acd06e620394c0826f00c400081b9121a04dc7e6896b0d9a1a1435687550bea3cc48d64137826e27320dcc03103721c1c8f68a37107e02a40dc91ad006106e60dc820d0c3e0bc430f81af003e08340dc800111f60cbc45492470d421b5c9f942f1806214a42938e0122161b5c35886ad27e20bc2350c00129fe2c3c43c876b0f3e3a9c1a88391037a4fea30fc20d037200c400086a10a52147400f8ca31952326c5fc861f06de2aac4be8f2f161e23eca7f86f110f245b41a893970e820e4230fc001041a007c6158bf919221a8488581b900621b5c358861f0d5a28340a78c4128662efc20e908f11451a8601887ab0002007c64d8bf9194632a435086d7041a0dbc555897d1e5e2f745568a771e2a06e458788fb29fe1bc442588790fa645b42b984a1220a241c6e0896891f7000401881b91ee6220238fc5d309f63a9a350c20d037200c400086ad0d6215cc0a794171e2a007c6518bf9195e30ac6d8842908d23f3c457456380da15fc041816a86bb52d447d420d8ac606e4000801f1946326c1ae8a810dae08321aec001003e328c64d835d03722a04000803127c21b5c8e486a10e3d0d762b181b90002007c6518c9b06ba2a060008caf19520bac748884b10f245b40b386b10d6e1ae42b9897f1a42349a1aec00100621b5c35894170d5a3cc4a19835d149f4dfc44048af8fa6348483e400f83ae0e7c00741b98372158e3d58030852f22bc70941d399562fdc2148c288373074c54081d321fa00c4293851d0372000400f8f7d0e3a1c5c0e58297221651d42b182f110f608fc56d888085e351e47d48843149e16720e9c1b90002007c7be82d5193632446548ca316aa2c2438b86f5006240449f08bbf05e21ae494586d7055232bc6fc8aaf14be1cd439c81d3039a46e2178c1b90062007c00087171efa31dc9f9861d10f61ee4923901304aa37120dcc1b905e22a0636b8e0085e3000400f8ca3037200c428e852721fa072c14b8c2b029e2fe464d8ca91efa21ec1788caf06de2a045558aa508d225f46b792ff1e5e50944b48bdd04fe4c4a178c0310ada46c214bc71d0e363adc0b08a9300e20a5c1668f2a8373000400f8c9b17f2328c654803103721ae436b8caf1bf22aac4be8f2f04ef1ee45ee41b98002007c64d8bf9194632a43ff8c9104ee06e41b78aab12fa3cbc5ee87b9006106e60008ca318561bd401891b1241206e4323868d0176507c6208bbf0ae610741d581d7068e27e44fd8e0f14ee297c50987d30e7a222426442778002007c6518c911efa0bc443d8001193632a43ff8f7d093632bc65a80011efa126c38e871b006224145af827712d132d66ae8eb7067e05a413f857308261f6c20d8a77155a25d25afca930f720a5caf08f2a85e300047be849b17f21c5c63b803126a6273490494170c8e1a3449e80bb0d6a343c5df8c412aea0eac0eb88e70836445c6ae833f015a0bc41c88c131c36003a4e6c6d7298e238447289cd05a2210a56dc49f172e241487f89688b3b51e482b91e88b3316742cc87349473394435a45678ace15aa2a1c5430a0127ae7cc88e693cf1dac3b6808484ef14742a1876b0f4a14041788276939b149c2d494170d6924cea68916c91f7476c35847f1927a3e92334c3c10715101e47d88ff0dae1c749939387233a453c01588a90cd21fc441887f70d6a101c47349318d1248b2451cbf92496462c80546a18dae1ab435881610d424dfc24c92dd2866463490446a1880e33bc473461f927a24ca28dc1cf1a7113567be84cd9e7e499214bc33d00260a5c743841085273ea491341b9927a352a070c9312779018682c88e4806306e43d3803100c2)))) (q (q (q (ReplayFast.packedGroup 6 0x4400980b50f5e00743d494df0076385c9548ee10f6a56aa01dc71d0e360084009914f0022010405a80010f52537c1728ae315061ebc00e95a90e2e4ec401d896d0f861edc8bc916f116a05bc8fb911b2b6100ee05a89370e361c740108013229e004402080010f520b9457187af01d200ec7338717276212bc08b8d450526399c1728d4522f212bc93280112b521bd435c86dd1c964a7c0739139079e050a08bc0210e3a129205ad3b90043008405a811701ee4bc449b95af0ed221dc993871d0e361c5c8c887a90f6a230c2a991a72736162ca4782072882556c25e4117804202d400087b701ee4bc449b89432b5e4c9c38b826b1f5e045c61a8d7f180e31d45e884230ef9045e13586f50e2e008499380b501ee56bc978894303463ebcb1590bb08461edc3b48877022e1af46e78aaf1562297c4c292990f6a28ea08bcc0b17aa11ac08b884684d7008405a80f725e224dc38b903c8347008405a80010f6e03dc9788937128656bc9938c1d18ca30cc6348bcf03460cb45f587a90752403c63041a3800202d401080f725e2250c61995af18ca1edc5e79327183a24dc63484230ed221dc6028757166e045e8c28a1281ef1da443b871b0e2e0bdc1798ae30ff61ed475940b58002008405a826b0e2e32dc43b932705aa1bd46708769003e2d545cc8c9118ee319c6548caf0d7a3c141b691910a6e09dc5558aaf1372268c52f860f0c661cd439c80a50346045c2f280f684ef370c81f426b927a386205ac71700421c7438d80b50f621ca205ac0210e2e02d44b4835c816b000400f8c670e2e31dc6548021264e30ac6208c9117322c243b488770e361bd47828e2f04aa3fe476780b519360ac45ee87cd061a15547af8bf90ab610748fa9083043a27e47078cff1b9a284c8fc826b164e01248eb82768563008412a88771ff214dc24f932718560004633871718ee324465b871b0dea0b5c1a087b917f228a45138a2d0d3231542a9841d1c1e12cc52e85ed0b1648ac319873d283e2efc07581c905610d063d687b9193639dc62a40b590561eac12885528043008405a8943240d02d638b80b5003e31da05ac0010042484c6708717196e1bd405a88ad194632a464890d7195e200435e88cf15562abc4be89b91346297c3078ef10b321cd439c85e502fa0d021c1c50d005a3dba1a0cc5517322d5458487b90f562f7464d8f6f0a1a086c0168e61014a288c29e8632816b0004047402180421ebc01087a700421ec401080b5074e00043f4808f003e0a966488c55195e26bc289953b194502d601087b100021c5c010871d0e362c5c3d980b51e0a127c25a8aa083df007c61540b5893612d405a833704aa35d43b585c0816b023c1f380b52c460e0c35e81ee816b014c34c92f703e606240c88193271a02d4209408f803e319a010c0210f5200040748717011e319463a8c3f193230a41528341193231d45fb87cb17b622d410e9083182227e49608cff126e3c543bc42a598ea314c3db8bdb054a0d0619690ba854b30fca86846f17ed023e010808f187a325c38b8c73000203a461387b717b20a945fa832d2b750a96186841d043a0ea48079371194a11a449b92fe811f0084000871701d20a9404787b5065a1edc1a08c6f186a31c46248bd10a371ffc734830d099b49b475d4341ac56357c3ff88b51806302c5e38e690bda332a047c08f0f6a4302047c6f50f6a1edc047893725820d045f68c3518e2550460f408f899a2fa46278c3118362f349be808f18ad133678a84cd0aca33fc28d8aad27fd1596734852917e632742f68aa72375146e67f89c3155a2a1ca6795f31d760c345ef44cd899a30621a0c341116a300a1a0d62b1abe1ffc734851314da270c71a8d911aa6297c5438023116a39e491e8b2918161aec35f83411ced13366118c25179217b466842a580020084074871718c630741528fd5065b0f0c197939a854b1ea45f58c3318c21ffc6f687b7179d0086010801f054a1c5c63b8f651b890a96000801f18ce1c5c63b8c41192232a46518b9916aa008465b871d0dea326c3ff8881065e095424f92c107120cb45cb8969078203ac3f5810f17ba2efc05180ad03ae3d3462a84cd0a6e0a9431944cd809e1c5c000869d196e1bd42668a6d14be1ce439e86b90bc239cc99044cd8ef21ddc108850306d215c446e8a38854b29344d189c314b63aa43bc8777226e0a921a0c5ed0a763aec28d873c865b0cbc81a40b5816a40ba13bcefd04ed0086010855500021c5c65b86f50f56007c6518ca919222fe463b8c411936319c2ad82770ffe2e645848f2f043a0ea41868a6d14de364408e89fd211609ac6fa8b7713110a96286802c84f732346458bf11e5e2f52010c02100021c5c65b86f504f61ae4152832d12d24b043d68a52865b1d8435c86f5000233cc41e87890f5a007c3c88c55195232445fc8c2b18822f7463382111de610741d48ff514b50a9600f82a4862b387c63242a598aa328c6548c9118ee310464d8c67253241bc734427b8e2e09ec4b492c1110109ee38d87170e3a21ec010827b11fe0bdc14987ad0ec23e4c4d888a92886154c27d86b48527239414988e084f71c6c38b871d162e21ec010827b0f121eb43b09525115201b403582a5065a0bf412a8341003202dc765427b8e361c5c38e8b1710f600843e6824b099a09ec12588a913ce) (ReplayFast.packedGroup 6 0x336435b87f711ba37bc502836886a7162443a808b2a021fec8d38cf3140a17fc5b9423b9fa221bc3b484a10f91045e415878929d500c608b916d28ce127411d803086230db424c934f2c26384a07ac02101ea011a08bc875022e240a11dc167110a08ec04187ed1ab908ee93d8d1081eb02d407a41178b12335ca2488d9052a1fda07acfd110de1da424e89030f92162411d95012991011e00080b50042011c07a801f1922319c63b8caf0d7a045c61581b9110253fc43c916d06222fe41858bbf078e1e6c2674117804203d424480b51216241c43c811711010c460dc94ff091e0ef4197879b0711045e1b681171c250b2662b95931939045e247833702ce045c23982531f3506e643281b881eb008405a8001196e011c00f8c91188232bc63386bd057a03d46158dcf155626e43068881094245b443c94ff0f4e1ec41f342bd9216260448340f5804203d44328a4e825f1db45a340c59bae0314483411782ce127420940f5808e25a40108903016a573425940e7927a5842062c4a12b51012e49c95cd1a15011e0108047127a241c6eb801f29c9011e0108f51008e2582024c4a119da0c448f140479102012c0108001196e02d400f8c9118ce31dc6518c411856011c1a98bf90f5a10745ee91f50c920314024916d10f2423c3d590bd18aa284c50b85ed134e3d041fa8d990fa24452024cbf917ba47d43b091a718821284485884b0091031620e846d050a4adc85e4049833e0c3420e8b551612012450a8a1713ee3d0421291b9112901260cf830d0ec22d5458484c9164e07245df80ff1f56071c549815b22ee371c15491b9112a2a244fb83450422574a023c00118ce30ac6208c9117322d54584836d004202d464d804717f2039c5ee82c922da16e443c8eed211e03140248393076a2efc07a905711ba54d207ac32f06ca033c9238f5e818b1ffc428828514d654b469440498ffe0c3407a812f198e26744c589d5022e285450b897d1372277415e8e69219233a48798049018a183a08bd31d022d0b2618687ff0942242c4258a6b150e2a4453989851a52054c5df933107e22c9a0a9c32f059104be8458d8b1d5103d637d81cf098e285450c897d14be3aa43bb87792b4644dc286860b005a054c07a899681cf0b5c250812e808f30ac620800118ce324405a802124362f74378804707260eac5df843122da21e43dc80e718aa4e9473484bb14da03ec01e8d530a7a3b4a023cc41083a32443248b5516120934023916d033e1284218890b177e212c0eb9145245611b44fc89fb14ee0dcc52f8d29158a0a0c3179400808f310420e8c9117322d5458485b910f21ee48478c552b2639a45328a6f12fa35bc4fe804716d50d4e7b28880825f38840978e66859303fc334412f9dda3d440008e212a2204bcb1282250902021a097c32f1c4209349ce9445077e4d3409782c904f90ac613b8c26811f0ac461e404b80423d4400080b511020db49bf8499066e212c43c89071c26067c0b38ddb1c52106423992eb11b609fc0ff82050eda3eac58f85930b4a0d4c07580ff0f220e4c1f6896104b215cc65b808f0aaa007c5848b991922319c6518c4119362fe45df87ff009629d43ec408f811e156c65b808f2ae622fc54a8a9b153a37ec4e18d8314e63d0451683730a524c5c85487d90a764eb4abe456b8022068a2b2c33d0aca021a2b3d3a10acb0004b12843f0631156e6488ca318aa564c64d453ba41e156c6388afd189e17b4ae786f70a76267a2adc55b18a21ffc3eb455ba41e261c2898e772b9e14ec52544b390f246da252d5e71d5d0f9e62a851319350e9e62f8ccd1915068ead49265002a004cad594df1506564c00e40b5804200040d180e91e8a21ec1798d1d1bfa240c05a83a70ed23c243fd87a9118256f42d488490c7e1ac40358e8a874f068c01080b50002022443d80e91e8a0bdc0738903011a0d441a0c8c10c7d02d601080890002068c43d80e91e8a0bdc073808d016a4b3c57140b5811a00040d1887b00423d1417b808901d2039c1a88ea70f6a02d2173ccab0e863042103c341184502d60448def011a21ec7a282f7016a240c6fe8d1d093e124458b87b7010a014c46180b70ea62d1c8208fd5113234946d141a38042068c2488f448347007c62080010346319c6488caf0d7a0084103849b1856373c5528d6f08460bec32b890308d20fdc0a783a709360bdc17d8089011a039c7534207920e242c4368968834700840d184912a5d068e01093410346007c63b82e710ee3f24103876310563c22103c021040e007c64881a318ee32a41738c9b000221dc7e482f718ce1da45718f090a6e15243fe8c550a2633c473b42e7803e12940108207034631dc648855b011202340008f4510f612cc3b082f70f4a039c3d683511d4e0b9c1f380530c7e1d4c351455b9952326c651800118ce02240468f4510f612cc17b8c5501ce39a41a88a6d1aee354c29ec5371ced12ce044808d1e8a21ec2a482f71aee039c1a844a580420baa20fcdaf134e0e821d3c769113e3c221d0c42322610d066498c0b191a30e464588070e850b563f291b4856330c47348c3a84ef306c7348c2484d70e8465c420790da34220d1c62900422a6208bd4571a7233a420f84c081cf00643b587a509f63a6a05ac761260d00ee18694828043000438b871b0e3a0084ad4914f2762)) (q (ReplayFast.packedGroup 6 0x3c544a1800101d204446348c65062a045c5154111800200c405a80470042393c18c893f1cb2430478a80e901ea250c25188fd08d204840928ed3035225c48d28141274a177c043857b0d521bcc0cc8ad7017203ec6c687b716fe226450993d502220bc20a0c0111d4e050474d41a9907e000407486b10d5a37bc0a080870af6057c03887b722c6117c0d1c32b2341050600885630b1d0496000803101d2011c49f90c1024202d40108e4f063203d44a184a308d2154c0b585d3274a37bc74d86ad220a005c4b891a515ae05041e783cd024a2ee444c8c7106162fca0a0c38d0f42469a092d0c11e2a0f3c1e68ce302222262090cc29184a30b46b98c1a822f430478a8aed16fa2ce462f8c5b18d2318c6198c6518c2311ca31884f155a2abc6d790f91e82297c5bd851103aa572a07ac031000202d40108907121624fc425887901cf1ed42b540478062008449b8dfd120e21bc02387a9086200840188937120e011c0de84a119d600046fe886f1096375c7a880e9016a3e7448086b70d7233ccabb857308b2238c3fe87b501ab43040259573200e039c3db8eab131a1f4c53a89b91cf20352073c3db06d602ec860860f147e291453893ec8097318c6328c61062a134c96d4047800200c40108dfd10de212c49b8dd71ea202d400887a90f6a068a018c0470042012c07380b5003e00c408b916d01ea35dc0e08fd0822f00049a788750b12372c66c829702be25c437994f720bd03f60638e5481eb039c00f8c910002319c0258caf0d7a00c4615804700423f44437876905c215442a4846929ca315462089690cba373c2118aab154a26e46b783f504fe1fd44118e791935039e0738047006203d4895857b004245247e4808b016a26f424780fd047e07d207ec001003e319c0258c91195e328c010804701ce00c407a912b0af6022c4de81b919524cd45578a5f155a29dc55589b912fa20048a48fc9091e16142b9863d0c8e35dc23485b90d7a30ac5cc8b551612326c07e92db22f61a043ed8851014602cc5df828705061ac437981730a12073439f87390bd606ac7b7953b0e9a0e0c11040f5808e1544073c047004202d400f916d08623f24425800118ce012c01880e7225615cc6518c91195e0af40dc8ca9266a200469140e7808e008405a801f01ce45b2025c031008e012c07a85890aa244aa07ac04b0062007c6488047016a00848b694e9195200046338fd110de070479b81171aee18fc35c87730a6e152432383e718aa361473b404b8062011c010804b2292240c49e853c8097007c02380b5004245b42188fc90096042c9518d771f56132c8d4404b803e008402380b522da10c4483893d18823f249b58ca91096328c0188c910002012c64d80f501cf10c49c1404b9826067c0008c6716aa2c24ac98c5508da15245df8d77225619841cf81d701d627fc2b986b125b61ae46798a7514f229ec1548f5b14be2614092873f060a381a018c001003e319c6488047016a0084018849926fe241c425804b195e0c4435e8ca301ce21ac2ed8ca912d235dc99a880102062aac5568bbf137229dc3ea827f035210f48738bf881cf008405a8031008e007c648804b06220b52025c49926fe000463380e71882012c2eb85db0d5a1adc6bb86b919e603ac0818bbf2b060e142fa404b866e4dfc8b692a3028100c600f80b5004200c402581210aca24ca090c04b003e00c402382a520fe0484435855b1f910a9601880211d2221e416a404b8062007c02380b50002012c49988750b12372c9a795bf1a5605840b4840d0a8e2a4a025c021016a011c00f800118ce00c464d8ca3009641fc09085710116393c18c8467002e45ec1524121803e02d40108001024245b2025c001003e319c0188caf192246045568a77008e02d40108ca91d220dd44258c551a4e15cc35b816702d245b42ed917a8063007c6488047016a008402584b31366132402389b3004202d400f8031000245b4573838101eb35dc31e810101e912ce0188ca3193632a43ff85931aee17048b680eb01ce31040008c6709662efc4ff90cb0d6e1ac42bd86b919e610042facbf9158a530c4db45c181d6039c620800118ce127468181672b9a040442586b70d62376c5df857311ba2fe420a8ac504fe26dc53987d88b2700c42b8c5510a9e45b42b3c1671d4d091e0458551137a15ec89540fd8c7a35dc00086a301fa1e2ca4882470f99159643a92751d21156e010962913661614233454790523392233c0b5004200040438d0112e20a8423388b91ee114f60458551137a15ec6aa453ba29247547e444c98aa221e40fa44b38aa218f46bb808b01fa1a042b285668903199c5d8865f176d11b60809318886307040de816b1aed0d861b092a31aee3eac581838087e7308c6138c292b2a30921a9c0110c0d04860b3812100363a9a16ac047004202d457383531f92000415e82d502ce3a9c358801b12e258121a9c49d1d0e0054b0442d59cce34b46bb40f58f561a8a023c0b50042011c07a801f19223f444378769120610c42c48ffb2a020d4c3fd8ca9152e1e9429b854718aa37642c487fb04fe11a4615800118ce545408b82d511b2310473b8bf916e628a420e814f07e510c60238021016a08ec4404117822e326a1a9c5890ed240e2102c20504ad0b5643a95150b12242c8ea890305664e94045835305aa) (ReplayFast.packedGroup 6 0x84018943501d21c1c45089df1282240c425804700961edc3d480e71e2a1ed4ac6962d022f39ec9528aab17b22f5c5e6897d1cd1039e0d18c64809700c401087071282240c425800113be03a4a1a8c1d184e30a44008c290f6e1ea43da952924da09da023c02100621c1c00080e91142563481e40318062007c023804b1856008443a944d195e1c1c0468903121a2524620811715622614485808b09462514654846901ce1eb45ee90bd033e2fe2023c04700421c1c7b08030808f00840188707008e04920bac39f177d05960cb8cda824b0594010893b024a252401887071fa24aac74e88811f8a380a0b2c01f1826007c010893b024a30ac4a48c41195e25146548031121a000423588770356284c4238bdd0e0e242c2118c670ed21eb478487b919360f9c3fe947e824b007c01893271265045e6e786b919b1012e2c4887500421c1c69596170d6e523ca5b40479fa2127c11d403180623bb40188021129204940238117048d011e092804b00422524018808b0e0e14ec0b48046824b007c6518021127632bc4a28ca9100200044a48c41121a00c42dc8c6717322d54383872b10f2242c2348881093230ac2118e7b15562a94558897d1ade26140e38bdd061a130426283b507ee0fd414281a102ea076a018c01f00620084383916d024a05942188daa82cb007c018916d024a035444041258062007c8b68ca300421c1c4868945129224ec6548c41195e2004092804b0862053c0dd816502ce35dc61583810e863eac6094125803e00844a48c41127632bc651894519522004000890d024a30ac73d8c670e0e22044cd884b0399049600f8ca3004224ec657894519522004486803122da1c1c0b3849d024a2ab453b890b1102212c44e87d4839b2ab47a08aab12fa29ac5ee81c78f5a1ee464d8e6918a905060108707002a004c0a041b980421c1ca8480d512d906ae0108707083d045e0108707022d011e2a8925d0932011a0d4c0150022004c541419f80421c1c3b08f5f1cb904960b380210e0e25fc35c86b0822f12649bf85d70bb6235ca30403180421c1c01880f682234f446d540f790f6240a018c0210e0e24344a28949127600c400f8ca3195e32a462088010096053c07b8c2b0e864d0460940f780421c1c175404b80421c1c358816b0e9e18f2023c0210e0e35dca83863c806300843838a9880430084486804700624bc44378769120603dc5074031808e0084486803110ee532c0884031808e0084486803112d6012ca664031808e008448693a70e361c747c3803082230084486835d008f00844868001008e1c5c481890705f610c41a991491dfe03a424480e0808f0084486804702223bb408b81250e3a33ac4ef90ec824b004400a801324ca1ebc2308e16822f243490387af21d904460238021121a25ac493888101aa02d477f820c8097008438d871d09a9011e010890d009603540238eed25821ebc00880150026499400e89352b6625b2023c04b0222011c53041118042243406a80e11dfe02d401840d58e3a3e0205ac86d29b1012e010890d11023bb40258ceb24264762025c8810f5e00848039041126a58b2023c71d0e360084909914f22da00440099265125e33d400e4031a2da4eac932402180621ea401880210002012c437890312863f444ef804701d202d40738e9d068200c405a80210096011c4ef80e70f6a035207ad5891839039e3b4823b0b123feca7b8a6881ab00040188021009621bc481894301d21852025c0310f5200c401080e7009610c407a8361008e0004018802101ce012c07a88651e2a212c8d98ceb01d2067c00080310042039c02580f510ca011c78a91b3109610c44838ceb01d2045c1f98125029e05ac460863c809700c43da8001006203a402380e719d6008408889070942240c4328f152c5a212c06a86b91fa639b42b98d1500961edc0d440d5800200c407480e70042044448381bd0d62011c6758971234a1adc2b9808b1d4e006c48188651e2a128442580b51202504c06a411180621ed408841a9950e287453586bd17a90496ab98125040d068e7e58c688317094c461838882433d0c80e4111822223f4018893f01ce33ac0458047000203a405a80211c9e04840d186b90d62465c0c584fb0aa5068e00080470042393c42590c11e2a00c40738ceb011603a405a81172ae606a40c58ea70d6e1ac43b585730afe345437989b7032a071c07580ff03463d7ca8e41a39a2a2a1c78a87b7209a28720c5c83f037605940ad8dd11f56062c22f80830a02158c03887b7034506a601880e719d6212c000804701d23c5408b957300421e8c0b58e8503760e3c1e783cd1d6a078c44c41218222212c0238031127e3c540738ceb000203a40108121033f1ae4a2886b1232e053c2b9820700960494ab94121800200c449f80471e2a044442581a92182039c675819f01d2008408b81212ae6401c092814f0d6e15cc68a8a5919f622d459e908918ea31c44f28c7883533abc60841259e2a0b9c78a84a50e860b24652411798d2319418a8a2a822300c4073802101eb242c250808b20a9039e000803101d202d401080f501ce250c47e8111048e4dea073c031000202d40108dd712061ebc42580e6822300c43da8001006203a405a80f51286128c49f80470042393c18c81110d721ab40d485e919d904460238031127e))) (q (q (ReplayFast.packedGroup 6 0x4acc1628e7d00e204840cc81ff15ad054e198844907b64a1c1b1836501d2036406782bd058201c40a988e30b6a23920a9c33108920f6c1b280cf06c64a1c07480d9057a07fc27e82c100e224344a6894f126e054c13c837721021b2404482a1069a16043b787f3109614441c188f88a2311241ed9287129a144455c89b9066211241ed836501b24a1c07480cf057a0d8c0ff82c1129e24dc0a986c901120a841a6826d0d7225341bb80bb0a791b26198816d294612ac6f844fd810e0214041801086ef0cc41ed8365019e036494380e90d0613f404380830e4a0dda27ec331115213f43b7810102da103a15ec33108921b2213cc93707b61124943812482a724dc22483db250e03a4644833108920f6c1b280d906c64a1c07480cf0dee0b0403881ff2bb2253449b894f04f2420448682bd0f520b6c72282a10ede0d348e585810fe6212c0a98df108d223e20a9caf302a605b237bc33108924b7420b849702d90af63d4894d07b61124943851108920f6c4a5928701d2320c55c89b907b6112494380e9129a253c198836306ca09e405d82bd0a7b31748948c6c857b14f455d8f41157225f4486833108920f6c1b280d9250e03a435c8c7f04da1ff41a68c5d190239a44268c4b14d61f2c5e942798d0617d40818279057a190229ec94f0a7a30da372c33108920d8c1b28b4b05b6037c364d2ef25b91a9e198844907b22c1ca1d83650282035c06f883124ee05b404481bd05424b7229ec449129e1a9c198853d07b21b241b2453d929e1a9c37288c5169614f2372c94f13921b2606b853c8d4f03a461b422b8662112447188e51aa2371c41e818f1e8608ac2074599928638647128539a43a1b92180c539225a4402175c1d70cd61cfa139c6830bea027c0818273057a190a088c70d02210b9622c88e28417166430641a3927611540d188e2835320ac3b191aa802b005415a4041869a239a00ec011236d005607c82ea80272d0c10540118026004400a801d276228240008300803b004c00880150f5e007402082e51d462b0c353867f0d0619ecad5913924ca1bdc8fb87a90f6e28d48b7860b03522b8c36446fb891e0e3a37bce6705ca3514353867b0d0619fc009801500223a8c3d487b72c191a9e00a86a6860322c418046f38dc21e02372c0011f051b2645983008d4f00440098e988d43395c37082d108a91a7634286e122b91a66035829522f91a0630e86a50a0119a69db95c08ccf188c32fc5b11efd195e33c8e048c9331ac35e8cb28c673164304872b28ba0034625462f9f520832315c80523d5187e19783d51d0a369c30ac2530aa5182e28986610bda181e6ce8e6887e70cbc1998ddf07020fca2ffc67507b6071c06e8571029205344a78efa8beb0f6c1978f1d219a06dc31545df8bda3d348808a311eea2614544933111ee44522edcc5d18fa0dd464345c198ba321c0fa8d728b7f460c83d45b98a4a189494487908b5f2e140008ba08b4f1be460b859b800230222c9c7892aa515c634781c7197a25cc97985b10ddd15ae762859a8ad31a1c90f4565988a000461b456391d63eca2adc8b11911154e5a380ad0b6d11b6000846c8a8f1d248c3808324ae4a8229ec33111524e7c3b58aa88a77000463e451181d231f2259c0bb0965135660092e51829134e28991ce8997450c7db9426899331fc64388071901131662b8513193912ce63f8c5d1d9a312a252c32f1f65128e5d98c6f1dee30d2236cc6d08cf22d460444618e1e19ec31f4431916231ba20fc8b518dd103693e8e4308250186370806087e7070c31e43e9916630021f2c8b318110e7e30c88b3182230045ff884d1bd50d4e320863d03860d4a1ccc6b925250e0e61b847518110d86a1d807086bb272436b919886a7432c086862100321ba4297434997860e641b6834313ee25f45f083e507d208742578ef5069231ac05d87af195a0d4c4a78cb3101e3c0c87d43539e5e08748558aef19650d067918ef086231a3c80441a586220692195c81113a10c4664f897d18d634dc10e830b8f6e2f82182c94d2a7e43d49638c17188a39945f042eb91ca20cc57b42e7846201c216ac21d101e3b12164d5fb189a19945db42bd8ad2014a15ac8e311c2112c57b42a9a5124d72152c0bb168d0a7e94880dd11ba415c14cc5270c4d0a5e28989c31b06449caa1861084ef070c11042478c2231aa11fc8a70a0108ee06787c284431c8c0008726841b16d43764207803e32120face5f190d078e9ba82b500e1076e00087231211075664f8c6b006216fc71a41cd91c216bc3af41c781be0f6c3479271029906e6229894f11c506ae4a688e311c2068e3729056833f18a47d9414186620d9495880df059e01c2092c0e9191103de0008c2081cf19d494991df28e903565ff884517c503163b190250f2208c4115829f0b4e01c2025d5030d9101260008fa0808f245c8b2403198d6553464f402187ce319a000c00100421c1c01880e912820a6445089df01ee3bb4481804b008e535c0dc892b0091011e01087070062277cac69041004200c4073804b008e5634495962c8097039c01880210e0e2504481884b00023bb407b89df01d250d4450829900960354a6b81b9009203140d4906310021ea43db87b5022d039e01880210e0e25040008eed01ee50d40748ceb0281012e01080310e0e277cac690410002) (ReplayFast.packedGroup 6 0x3740a4459d90fe1cac62293772229136e045808d09510c061868d990ffa0c0224ed56105c907566568c9f194e1ffc0ea44879906176c63f44819f52238a1fcce2307e6127424d801c87e7388c48392ff0e4200721e8ca8b0e690dde481890705f612741b0c8790039092e49a824a86af2fdc5d38bf12b022f9c1258be885d732546229377195a092e2f682ea8477104c9e0818f00e1079e221841083c7351c6808082837b52b40f841b1853a529a0cec493092200720c4d0b71da1060e06f86e30c4105c65e1884d1775034e0a083f901a6191c31e8703040d0506240940e8273287c00e412d859e08d2071c76910de167457140d387f21524042c183177e319c3328c5480f7121c00e402b87a2114c04280d301c600ac418834d1066079c06c807b06d653e48b88331066a020c09c893d11b2067413a84e3209206f425681710b160a3a071c45307a20c8c4a98d9513760654a55402b805624f41e8808501a61edc853408787021e940c4846480570f4404284530056038c0438e2122e25114096813984ea13b2071c453000206c42da80e30332136c7d440e380e21bb418f83dc810f021422983d10f5a3ea404383311a8216d40f18071063e13b4272813903c24e4c2329438810f1eb41e8845306c60b3c04340d3914e1dac3b6823b1a7d021e1258842810b114c1e8814101a61edc042808722e22202043c14100564e246a04085805602141268e2105ae45c40ec808702121eb46f080e30f4a21c43d98fa8810b05043db845300560f441b087b30f721eb41ab86a30706092c04243618282114c1e880d3866a34fc1b180d3059e01c4125c5b51a8105063db802b07a225543dc86a30282092c1ab801700320cd469f88a90f2a508a1abc45307a20d5c1b08363044a471a1b0c333238d0d5e22983d1021a07040da84e304ea0fcc1b1424b865e4eec71041df8c8a18fc2a486a2831307147bd4141927a1edc86940859f525584421404d914e0ccc19a9076807f2134654402b805600fc2d985b527e616a41e88085087a013411283670f6e507c1034087a79a0b5a042c02b07a20d941b180d7044a0136026808381060212026c02b272100fe1e8907526ea0d82015c33107a21ecc3db87ad005616cc01f804d1f52078c8858206809b0ddc026403f8f721eb42d9852f0f6620fc8df8b83009a1e6c06e8051287100ae3d687b70f721ecc19a8333114e00fc03785a90b6a189406e835700a200ac41f8141047e400c042c087010a00720a0c7ad0f6620fc1e8879d0f3209f418d91d080570cd419988a700563504280895507023a5a01fc7ad0f6e1ee43d98335065e0cc419983d126ea00fc41f8fa9108600ac0f1831f01ba0144a1c879d0f3608fc0a08189009216420c4c08b2726138c272895503e105064538001127a164482d8902807f4dd43db87b9066a0ccc1e8804d01be03740388051063e50e4125879d007e08fc2c3801d0282124c7e8949d20d2138a0a0c32f1f4101361e8919503be062439187f1069a01344188e7d22e20dac0ce814104ea138c0de84ac83bf1eb43d983d1232a21cc125871f232a1da44188e7d0f4a488c31241898f661eb40ef83d1003a21c4391834d009a135c69f818929f237c419a802b0b0e4172391c7ad0f660f448ca871faab61c7c42441df87a246540ef834d03c6556c38fc5b30c49056e0ad86b48e3b110424384e88e3708741cb8ef50e2f360472d469f90d2219c00e45fd8eb61d642fe869e8e0f3c5480d46f7800231b2373cbb317a2312462d806718e11b960008c828d93000464246a79292481a15fc2bf064d18e61e090cc8b3b2a5c3fd455b8e42382a29ed28b2989144637088e489fb52744a08e19095700743888e1c881f53c42d64385894200721c1c8e50dce3f7a162c343083a0d147ed950527d50b0661b91f117a50a468ea89050bba241a0a9c3d51b1d04862d9861c815f144c5d74081866222a43b082910662020445481ff002e04844a68153089202bc160958301a6105c1628769081d0b1603782c50dda09b2160c1ff0102005c090894d0662112456b806f00d61bb42ce40af815e02040ff8121126e253c4a683310892035c78586750f6e129c8b182db0956105c04680b31ed90a460ff829118d90af61e183648523048449b855b03ff020400c8017024224dc4a7800d04f2340475b93f30c7243f2057c081002e0cc42248ddb015e0e1456b40818242252c0a98331089207fc136829101020af41b280e32b063ea420b87e711510af6461812081030af40ff826d107a20ac22482910242054cac1840f1186020215ec33103fe09b416e878711510a460ff826d024211241488dc71076037c0a082dd118a1e3c3134291852207fc136812112960cc422482bd05820e0c038884301be0a7456b4383824216cc9a986a711861b921bbc0df06990b064608120857b04840ff826d0662112496e8417037a230c1b28141228e16cc150c8c126a50a460ff826d024224dc4a78331089201bc03582c502824b7420b82bd0786059c25589e7115107fe090893702a60cc42248279256607fc73e8291272213f20ffc2a1033207fa150c0e303ff230c1b24121889223940ff8121000209e636b800c83ff112447188e50b6a08ac198801703fe3f7c0389277015e48020ffc06b03322b5a090c44911c623942da822b0662)) (q (ReplayFast.packedGroup 6 0x1ff420d808f28c23eca047d3771fde023c6568c5319323f64720408fa6ee3fbc0478ca70d5732545e18c59193e182c5f0408f8d560e7c7ec8ab7157e023c29489a7130a3ed45c98ba88a8f1ebc0a58001001a35b41bc894f0f6e3ea44728d411a2e344c35a84bd1d1622a42a3860528c21ed425a95708fd3319448e8c5e8d57309c60e8bab184630a46128bc90c16306a25ac8b3096918167d985478792493225ac86118190c5e3da87e91162594a0ffc7a90f5e07fc18b8fa91eee239a22ec4bd11510d5e3b5876d01050c5e0ff814b0002003425e83172722020a18bc1ff0296000400684bd273d0a8630286ac83ff0a84473841b00021ebc3a1831706f2052c00687b50f6e1ea40ff83572ade21dcabe96530fda56443ff911e86af0a843d7800106ad07fe15088e111821ebc3d487b70f6a00043a1831706f207fc1abd4790afe020c026939e85431ebc0a587fd0b521ed43db87a910863ea416888e5121a253446188c12ac2253c0ffc7af02960004006956f06ae594c43087ed11620b24a2e87e90a261ddc9648a6d14de270c1c08a5f13fa2a1c31e95f90dea565c87095228297052c7d381ff05410d7e0cb82cd06be11720ffc14b1f4e442c46089c883971864653414b8dae02442a38001188a12d436b80910002151c6228c3d0f5e30fc0ff8be704f2253448687b70cea4a4c7bf8bcb1216072c05d80db02ce07cc355814b1876210410e89d71e5d151e13c894d0dae02440008547194e2404347861d1392072c06d816703e6245c30c814b8206052a48bc6d712021a3c30e89c901a2151c13c894d0f5e000435789b50106495c6ba84f520862e2c8f349018a8e000465381ff121619d4a0c454783fe1ebc0008547195a24044858675154524062a387af000232b436b868f0c3a272406886af010613e4480490b8dae52ea480cd7527c9151e13c88c10a8d052e1e78d75029615bc7f645478dae18740e581610d5609e44a681ff02d22404426890d07de000435785470ed635d43db890b178a09ec5f9490b921622cc5e3490b909a25e47ee490184f225340ff86d700022ff464a89010c3a072c0b081690d56327c3db8be1099a316428e86af0105240646082788d5714ac6e392ec84f3000413c80e91fd2239434792eb0d563d8a266c30d0ffe133479748ffa5c239f441e924e91fb087432e92c491f722cc6018c11153e305246eccad1966316464f865d1ae504464a687af0221236e49b82e085ab2c6416a8aaa91b330745d58c1b1792019c61240afabf6439c30680af1771235e04581e50e1e16b2462ce3b195522fe0db85ac9173284c802487790ee2eb48aa8ba690ef21dc1d783ab179521de5f383b5178918be8d190bd1749096e149862f10ed064e3d7894d15ee23940c9825b0eb118ce3198c46915b24dc1fc48a3ab3630ba047c7610ed2023a450c4b518890a463b492f110de3d840e2822105222d8c2ec8ed2913f1ebc3438f9f1191227633a835291030c74884487791c63e64207486d8d2a016a1a9c63d0c820d4c0e1886ba196188a434cc6d1bca2fba399cdb70dc21ccc902486197c62f1c6028ba900ce300a3f6cbeb1866317c5e78c1d1762420c6f98b6e8fd31b9c5f644b5916230d205ad2f5096a02d41c247e7975a2f9c0338c328fcb30dc2388c20817302e404144b5896a0df49b547db920a07144814105803a08844368d1c807b041401e47d997962f145e48ba5179e11c4490914486af22ccb2941fd928607f213dc7ff14d62a1c5398d2904fe2a2400f8a91130a25f44bc877317f22f941ab846908ea2fbc13d8503173509ee5f183370f9e0c344758259001a554c208827b083622c45938bed174e2d5c86643578ffe29ac00f897917f22a1c53992db0ae62a3c52f8a851afa12bc475887f11f21bd445888b317da2f8c5f7800d22ae1ab43668f730d720d5a3ebc3b3244514e64a08d4287e716b403681951dbd09065ed890d07e62f5429c8bdf12222f843868dd70482240a29ccbdb07e62f5429c87c98e163d4a29cc90d17b60fcc5ea867b11921ed429c8be1123e2f2c3eb85ad09b252cc5e9453997b60fcc5ea870d0f924c6a1f9c90d126a24745e58be1240e388c29c4241921a2f6c3e487d917aa24745f0824107e51f663e487d78e062f4a3e4c799121a2f6c75f8bd5126a24745e58be1240e1f0e483849300391e8e0f6895d09d91e86197838b1bd206d40de479f80022f4a11dc5b5251208ea3c7c64312090eb618e83ac815f02bc5d8478b9306092a3c4c4530f0f2554474420d91ca0834471448188b612020d5d02107064a240d54781800231fa3becbed17de1be40008bfc8e2700045f7440f91c2430c471422b86660cd404140c581b20f041b2400b845620ac8108d510016066c062437d8e221c4a088c7b526ce19ec386811107f2388c1be840e8c871774110437d928236ac33d870d0942232498d837d1a3e190a173c2e706c51d5e48883b5061a108c2388de7158106460c8875389ce13b417683268e271c4c00e433f867e020a3a7c95712b632b45608c44819b04a409580a501991d364308863003909ce19783cf219a027c72482728e932534a9f4743929a2382285c96f0a1633a23a0c331082d1ca693c8c848e4f1fd42eb87f88e4721c480047218fea1fec2d4858c8e3f125499646ed861a09922edc68f07b6) (q (ReplayFast.packedGroup 6 0x1bd422b902502c220b43fe840b067e007c6548c9117f232c463390170d7a2abc52f8ef318aa01249e28c411e4e2efc89d90d2867f40940b0882f067d102e4158922867f4a2c35a858b067a046a0f1d02502c2078c0d8819b0d61078e81281611b3e0cf4417882b03c60cfc04192890332102a22bc33102350cfe0f185890d6e063c0b480710af2020a19ec33d067d112e2da84e709ca06541658070887f1cac1ecc6e515f1038e3b48b2b01c500ae229802b11c50cd617682c68623036c36c8620822703741ed868f00a6071c78d85db036a0c4418c8113262a0cd4295928f2b0a0d9a18cc3191e010c462ed83db0d1e3c6c0da831112e6044a1cfc0dd15d50e068ef8b831a661fca07cc37b089603e473e88e086f723943758fde80831a3c00686d71392036c02043799b1643ea1acc48f120a1e6c43c84cf28b50a463b4886f25e250d47b082910fb6126c09c82210baa34aa1abc6e504710c661ed868325e617fc3a88f1a811f1a0c1f080fb0f52363c043808f06b21abc9f183810e6e1904772868105ea02a4334883e862f38fc1a24239803e32a465688b1116631d46088239010f0f3c34190d9197e154413b81c5010e229caed427799ee0de2043c683197e154486c81c52bb6347c19c833b010d08e600f8ca904ee08e465688b31822007c65487b7062e1d8405b4317995a22cc7af8c1084ef1ea400f8ca904ee2fdc11c8c650f6e447a11cccad116231d400f8ca904724da44598c11062e4b241c04239995a22c463a82390e2a320a11cccad062e007c65488b118ea19d44598c1106320de4320810b195a22cc60888b118ea0c5c00f8ca90f6e1ea418c83791e0e2ef433a864119322f6c00e82551d0a2fdc10e8239075e140c3bd8a6f13fa0d141ab833706f630a40e988c9129e54321abccad062e0d5c4544379870218ec7d5431986ae071400e82fb2592021a18bc01f19521ea464c87b717b622c463a867511663044084833b1a5e19042ec879d214a2c0c1c68bf703b207141c983cf043a437c61f801d177a284c24a8c2916de323c3818c8284ef007c3da8ca8845b10cc7c68e2d167507fe06e92d8839729cc6d788071a0a37e43e983310d7215cc25e414ba2ce1dfa09ecca7193e32cc92d8974826b19d405641019816169c603408f8d06040494e404d8a26199471b400d82960134679808f0f5204f422c800d045a0f6457f836b066a4e22006c14b009a33cc3d4813d011e1b7405b80ad001a04d431f863d13fe05aa09ac459118e230424e40b787860cbc96485b711521e5c852400d8f6a052c02687a9027a04d404786d10d721ebc000800d0dea1c6438a801d016e0f0c12a90a5065e4b242db40b78b524ddc1cf8ab9157a25f452f85292bf6548c39c80b7187e075c5de413d8f6e04d402686d1011e00043d7937702960034ab787b50b521fb42e89646826b023c02686db0da233cc3d7814b000235b41bc894f1a2e0b2c3db80b307920f543da84b50b5102ce27684e5036e2bea047c04d0db61b44679814b000200343da80b3011e35b41bc894f2382363c68b843f059613b4272813d026a07848ca81cb115206cc0ff84ad272651ac8218ea683ff122c8d383390632020a0e5c8a70c09023e02686d10f6a1ae43d7814b0002023c0ff87a92182072c84f94192182072c9bb909911623124637948718e9072e6358ca7195a316464f8e691b1639e2047c04d0da21ed43d7814b00021edc9bb87a9039622cc0478c0e8397329c05b8cac81670f3c1f183e1009a1b443da87af02961ea405940fb86ae1e54aff40b38002566405b81ca809b1ebc0a58001001a0134059894d0d2a1ea4464805b07c20a4a059c7b501661edc02940b38166013407d88a9065e09da07dc3cf114e0d5c07d924c84ef02cc3d7814b2592469c04188a9009a1ed40ff83cf000200343d483250a9a09dc46088e50526345c22b8d13097909de6d282770d6206cc86741ff879e000400691c10d061edc0818cbf04e6014c6d28795234d02ce3d480010296013405691c10f5e1edc3da80b32b3202de05b81ff1fdd02de9bb89c3150e555c3ff80b704e3311464a8be1217231620ffd3770cc602de459808e816700040e540ad80023eca047cc0d180a30446059487180501363db80ad02961ebc0ff8547011e25343d480b7000200640268317118200040a587af0f6a16a49f285a92c023ecc459863f181a30045e38ba918161bd47a640ad82961ebc0ff8547011e25343d480b7000200640268317121a005c00680b3015a1ad435886f50baa163c0378ad708361edc3da85a9073e2ae455f897d130a22cc13880ab982202ac60145a998d6329c3558cac862f005c000800d07860c5c3db8552862f00046e88d451e6e391a05bc7a9011e2534486854703fe1ebc0a58001001a55bc2d486b5232e1ab405b80b30ba61ed418b87151e4a222c4fa84691b1a55c42e8c7ed28ba0b242e8851328ee1f642ef87e68ba71bd43d7814b0002003426586330f6a174a319cc6b114632522e9c4cb1b1a55bc1cf8ab915762af44be8f4114be14a4afd863321c6548a2d4c5470002052c00687a903fe00642d4858f0baa174c35880b30c8a0c5e3db83168b5316a44f5408f8f521ed43d7814b000207fc00c8547001a0a4c02687b711c223941689575283e361c09783930d6a053c8b18f9d0dea) (ReplayFast.packedGroup 6 0x1bce36f8f7e8cbf2034403960a89bf007c4d744b18916123400e41bb865e50b200cc95d26ea139c27281eb064201c200bc0190376005a00cd45503760062158c67105610d062d8852e846b2544379419d8dea351a088c67d197d03de4818711033900b63da87a918361ebc6148c2502223074289890b17fe222c11a867b0f6e03dc617802d2466306441690f9185a25347068340846b1edc60d87a9184a03dc6178c23046a2f221a0c90b17fe1ebc0888be511b21a54043953f2466197a11ac7af185224744858bff0222307401685130bda19743068a451b0628b452c910109622eac0438c1e82231ea43db8917179230941a082351842044453184df0f5e0034614849d0fda162c1ae4111846a3a940888bc8893b1da424e47ed905e30641a08bab005a1a1c34589331845137e4178c19046a2f9426f87ec822304741a08bab105e30643d78c2915820442417c92b0f521fb43db8c25185a2f2443a8911105d21d611a8be5185a203c01680ed119d0d0611a802d0f6e1a3c48b83cf2166021c3d787b50f52243460f8c291836197c0d6802f1b1e30bc6118c2d10ea0d04451465f97ca30946148c1f1792306426f8937128d137e16a8c2c846b03dc8238961029225a40f9c3c3255e0cbc1b282cd0f6a1edc3d4823500361aac32f852e82930f0c3da832f0f6e1a3c85980dd073e4a440298149059a071c78d80ff00e2137c0f9894d20c925a64b4896d12c21892355c3c3065e094c355496d87860cbc30b8365255e0b349458c2092d3188c4b0c32f259222a43b580828d570e246a2810f8382043a331c94d113d12f634391192526060c934832b8b5617320f7c4bd09ee189430e868f241900b607b8c2f0f6a00b460e8c210d724f647bf92930f5251ca088c7b5183500b65708b71165a1824016872b0d761afc35e945118421ebc000816d185230bc9bb8c190f6a306c32e85ed0f5230940f78a6d1386297c543832b0222214c3db866286571bfcae341118bda34e4355889710aa2664195402d8f6a308c01681112242222e4458c1e805b0444611802d0cf63084381863d1297153c3ca80ee805b1edc01640ef845622a2016cc1b0f52307c60c8c23005a25044a340bf84d2157411e8ae4805b30942898c2302221ebc6148bc9061a307c325886d175601141da802d01d603cc5ff83c3065e351411e825304d22d1c75689da805b04440778c1f0c96144c611886d175601141da80bf0f5e30a41f980bb030a00b46a78ac0805b2dc45968211005a13bc115933b1f5d03be35c86c5185a3084810800c817f03bc05f83f38c22026c0934111984618245f287af0f521edc3da8c29184a2f2408888d90326306416a8c2d0e923eba0c9c69512b6428a088c7b518361ea461285130f5e30a43db8c230d7219ec088895b18421c0c7a9875507e618042d1935e822319ec5e48be518320b54616894d022230bc5cd8c2707063e643a182d103260d324a3c8b1185d25163b280829267092c60d492f9c124da2154c37b05524082495c16d1841249e12880d70235245e5ff890b916620ba21ac64b1bed0ac62a8863c83df07bc00f8435185507be35c8c21056230b4304887f2046242c3fe82510a620a844a681ee9217306c7208c24886b306c61285130ef61edc75242a1a8f210d42c182a0920308ac1b448af9026086c89348a3985e30a474a8911119d222e458882e90eb1bd437c90db183d218637f9342895724ec2558e2f10830df4483482f81ee30ba416c4af1f72247c3f6c7af1851142e3bc8777042e142a3f3c76b0eda50423ecc845134a4f223cbc9f724551dfe0e193b68e9f456c06845cd8c021734385863c8e6f19f486c471f959e19d411046e5992617b465546af926a2daa355c9352b9d045e49581168cd31f3c45742c5895e0b122efc91d0bbd198e49a95f68c5f24d4317418b8672062a32ac7af16091926115954e81c721bc071400f8caa003a282c1630a0918e649a9114818b0cbc0624633ac360032302cf21067917fe19b871e8bb70cbc31c45d390de3ba2023c8b7008d0ceea98800c82db55b400640d7867205b2041c0d7010505760ae808282c7058c04141098212020a068c0d10105033e067808282d305a404140b18162020a0b6c33b0105028e0518082803300640b64017802e05b2086c0170219043e00b810e8ba300043d482068b7f2ef45d68ba5217a2eaa2dbcc83190e244464442c9abf60b2462f45a992863864481890710ea124c00845a79f763ae22bcc63114d630c2255ce2f094212aa2a6c30d0b7d102e3a78bc2866b13b419a84e683c71ea40f18f6500910cfe3248c9483c71ea43b1833f105e078c2058049093b469c8cf8082867f00044158823067e42140f1882f105a1ff400f849d0f5232bc6158bf918ce2efc21480c725ae0ebc8df8bdc8a8f211480b8bea899f30bc6358bc317c22ff41d78e8e893b007c000833f099e127464a8c910a7b22cc4588c0b010e31ba267c7b50002434c256d13b1f41127600f80011056208c19f908503c61ff43d48caf195232c46158bf918ce315435e865d0bda28ac47891ba82bf057c041433f80021ea419f919f1f41115e00090d28817162c292853c867f00043d4882f24f20cfc04192591a8d0cfe4179279204a057c35887a91981078e0f1833f01d1078e0f18cc11056208c00082bb03c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8c46e9862306ca1494115446186ce11841b5449b8df21592248c8cb15a2086c501400581960014acf43b3a202157c2818537203e0ecc31142bd865e0af223dc84b1112424c3d24461914e16e411542379cfa116411b43cd8ece251211bc6eb1cfa371c118823706d2229c11582fd8a4a1e4211bce7d04621bac6e3861b0f2254ac4a2405f80de20ec02f41d39206241424d855a80fb03ec33d832b03a601f43a286df0dc634bc9b4923b2442188a03ec7b7252608dc27a929701f60cac297806d00fa504423093af03a6253410d80b11a66477c4ad82fd05de2ff217ed2930a0625344ad890d05fa2f9c5fb8bf3178a2fec0738b9b005a0d3c5fa42fd92b621dc230929309ea4a5c05d894d121a086c17e879508f60f34aea447b8cf64f8a1e6c02d0482216a17ec95b129a24347ab839108d2125468f82f3118a00b43fb87ed10b508de07d832b252e4a4c0e9894d12b619ec10d8ebf0c820ecc385870f00da065c00e90cb1cc608da177ccb3188a327c2488cac846f24343db918d017621dc8c882f5109621cc43e8415218a3c5425e802c83a703ec33d81d31d7e1904387823709a6432c379423783a63afc387870b003a19ec464832b01f6086c4c183cd05fa1ae436f90b70dc61b8456883b30c46140c2978e630036464417a8237109621cc17790c51e2a20fc83982d3083608e4760859f1f7d0ece906807d28450bf607d867b25264a5c79d875f076617320e9c67b11920e4c19580fb04360bf405d81d313060f344858f3b0aa2153c3ce85ad003a035c31d839108d21254016847b0fae4a4a23dc6b90dc22b4446292191d6a203c25e42fd8cf648920e9c67b11920e4c19580fb043602ec2a3850309ea4afc9118d3300da01bc1d985ab0f6e15443cc87950f3a0df4934870f09a2138426c801d05fa23a413f93e3005a074caea854104820ff45f0424192e222cc82241d3805a09041fe81d3122250320e9cc9918222fdc0e9847b043a490498543fd9966327c60b8bfd07fa32b22a3c67b065603ec80f87950a9e01f405888a88a83575425ec85b01ce2ff2195c0fb0cf60cac25e8e0d0dbe252c269c67b1d7e190438783e9a19654dc2978622865719ec07d894b1d7e1904385870f0e8a007494b90cb07860cbc12a94710fce11b43d24305860a32b209dc54f01dd03ee33d80fb00b60f6c09d92f312e603743a887450dbe1504911936882771ea410d813b01d23224043813b01d20f9209dc02d0cf603ec02d894d0a9a0d5c10d87b7010e04ec182ccb3188a327c60b8be106ee4cdc423413b81f6021c33d805b0a9a0fa4043894d005a0d5c4598c0d180630546028377101e134a07dc54d0cf61ea42a3894d0e92232496a839301f604ec182832b1d8e00b41f4841d11662f1c6068c051dde300a195c94d0cf60ad431995dd002a4f8c2a7863d21221642182c67b129a4b542a6821b188a327c62c8bfd17c20874635832b224e29bc4fe83052106106c61783831dae0ad4aee93e311ca153c2da863d0b23140438585908657086c4a687fd11c21b44644413b929a19ec56586e102761d7c19592928a8f15343db85468a9b256c87a454784362b443d4808706ae57542a388b3181a30045e38be3101e170a2a3c21b0f52021caea8357188a327c5fe849185aa2f8210dc7a904350df603890b70eaa16ac30e421b8f6a086c248894110ca21ec43c854706fa007404588be8a7321ec1be44a1986a2e7c5e8446d85f6178a10dc94113b22504248821b1c1a11b21bbc80f2a950b66482890309360df210dd4350f0212444a084a10f5e0ddc6b082d904362fd4652854d19410b6616c87db29b2007210dc94109220ddc6b088c907261ebc3c084a1043600b4a1a8f150a722f9c61f935b188514e610d802d1bda1c4a1bbc59b06ee12863db879e86ef1e042488941094222d43978377043600b4a1a89410f5e14e4639870118ea0b643ed921b003a1a9c61a4539928227621bbc21b005a50d42488bed0f5e14e4386957d038237f47a98bfb06ee0072250c4911282337446487af07261284389470198f231d49ad8c72894300043c0943504361284016454d85aa30f2250cc8719064d6c64041cd82760732248c5471282124424f84a106fa375c00e44918a9a124237bd549174e0e8c5f1454d8002119a2a3c94125fe2102248c67b0ded0dde5fb8491093e2f9c91b854d17c5086e4a08377151a0df2073cbf317ee203c1f7821b0e02039c45980d484372fcc55589b90436191c00f8bf90cea19fc33d8beb17d24d945f8421b8e023b1c558898507de2fdc5e28087174e086c919942f17ce21dc7d1421b955e297c5568f41155625f45f98bf7178a203c5b48b2515b22fc43da8be90ef218c410d885510a623c42f340e797e6203c01694cf202a1ae44c18bf10a8e2fbc3da80e6930719ec919498192e200b447581f7212e4284407884511622aac9398bd092e323ac11c496f9d0a3af41618a9692db1da46ba49698a06554c60449479162301a499c6f526d124ae4e18daf0eee233c1ccc5030731245e6278bcd1862170c5f4490b8e1e35aa46cc5b11cc5228e1e0928e911702a4aa94875803a125c28243879da604241c3876b0f4920be385870f0039137e81388cb0f5e137a416c8a725a1203612a960323211fb6465902712ae137a388c7190e2a007207ec6bd01f9) (ReplayFast.packedGroup 6 0x1b840308511113e189c0e692ea822b04540068c8102e2045400690d082e3045400687b51896045442581711bfa0b4c2ad9213126e1ed43d487b704b61bd410d800d06663c044a5889d096e30ec61f8bcb187a30e45d6860b186512de6418bd318fa31fc7a68bb48667045442581711bfa0b4c2ad9213126e074c3db87a9001a0d5c5f78115005a212c66e8469043600341998c37126a12dc85e8bd2896f00b40068a1513ee0b02199cbd5191a322c90d8c3885a7045412d82d3001a119a149ce7d25120a4a169c00d18d90a4e16580b284b7212c0b88115126e1f6c66e8dfd04360034a6c848f0932156c00e802d0bb2096c8588357079e42cc86087b70f523b4c4168293054b32046258bd318fe30dc28d8c5c85272f546468c8b1872317c1d387ff243638d41528bf084b71edc08a884b19ba12646fe893729b2156c24784690dea086c12d87b505a600b43d490eb1932322c6388c4f17e60a4c31789350d7214cc50c42d39bfa24dca6c855b0436383434d8f650a99096e08a884b0f6a1dcc6fe893729b2337424c802d0ab6123c23486f50436003412d854d05261ae474182d318a62f34618921b17d10b4e741833305a61ffc641433397b62f2c5ea8ba5178a092c8e9862e85a70b4c61f8ded17ed0b4e61b921b174e0c343c5921b17e1096e49b821b001a1a6c706825a83ff0cbc3d084bd091a06f20b8c115027b003464441158f5204540008171027a0b4a0b8c171109a0d5a0b8c7a9022a00047468f15107e1ed43db8ca702e23234445910703fe2eeca0c8001194e4d1430c41ff98a2144c0008ca717b2011433288b118e61c0c75f85371f1505c608a8001194e1ea47468ca50f6e1ed4628883f01523c5439581710d724c24949941882e332840008ca703fe233c5578a5f066605c447890e8866732840ff837518c6233c555897d17b232f477e8bf4822b045464041ff92522444646821b194d045664387b717a61ed462581ff06661ea408a8357043631f463f8bb506ea06b462e4115909607f4016894304361ea43db81151906150463e8c7f125213342e08bef10d218a423383d5128612da2a0c21b0c8e19ac9ed8c8b099a2fc20a2c0bb028913361d7935a896f123c71886ab1212070c7aa86488667434464442ff8d0e44620ffcc8303fe086c640884d191107fe64090ed0f523c543db87b5190607fc17f8c9317aa322c61c82d517e10bfe5e98c3705fe245c63f84cd17dd0bfe64e8c57099a2fea153c5a712fd07fe3d487b50f6e31f45e990ed1e2a321c1a1805303fe397c36186c10d7a071c5c28af5186e312c63f8bb50bda36641da81d7008a19ac5448a871eb636bc52390ad019907fe61b830d03fe2ed43c58c4a83ff0c3402981c714ce2ab47a08ebb1895071e1ed868f038e07fa09ec13d0f521ed489e82a7191104f665687b518b21ea474687b717c232cc653813d121a1244443953f0a82260c5e18c6b00624dbc303413d8f523a343da87b719660bfc35c84b706660f3ca9f895b05de454c197859111460e7c20d8211027916466538c59195a31ac9b78e6904c633fc20d8aad20f912de62c8ca7195a260c03e8c6b1cd233fc6448aad01d24c32199c3332ca6075419783c30d560a92199cbc318b231ec32c8be1008a3a346568cb3194e212c0178687188a0bbc18683b522a60cbc1e186ab0c3a34145a380830a06148473189db145202fa17fcca7195a1ea474687b717c21ed465988011bf241cc555803112fa1de495a821122a60f0c4b092ae854f0b4c1538001195a1ed462c8e8d194e1edc5f0800d196620fc0548f1511164a4c312861d210a452c63d80bb0c8e1a3c2f68bc3008a0bfc6fc8a2f15562ab45578f5b1eea3d0452f855f1d723bc412e862d024d0bfe0008cad194e21444278e8d0f6e2f840068cb317422c445ae82ff256a15348a942ff8d821b0c2f68a6d1386297c543862b19d2561c2f342d3854e00043da800d107e02a41fe92931f650a9e0008cad0f6a31647468ca70f6e2f840068cb31e2a20fc35c859107fa222c9459085229637e42f68a2f155a2abc108821d1e82297c8a98eb904e232f422782ff07aa12dc5e1836305a619ac19982a705e63f9a1fec0010f6e2f8400680e9006244f40168fb307fa448418245918d72000465687b518b2329c0068cb31d1a3c5441f87b70b2231ac018913d1cd241cc536890d09223644a9f89830c9e56da2c8c6b9000232b43da8ca717c20034659888b0daa42148a58df9145e2ab4108821d1e82454c6c482708a9b25848b1454195e200bc15d4015929a0052270c67b1d7e1904387953685d719ec33f8c4b119619d43d4848682df0bac62c40b7919619d433d86830d720cfc72f80e9005a1edc3d78fd309c24c24400884d0a8202dc62f8bb717aa4a9461c854d17e21ea40b78aa68a9b0f242a6808b021606ea2a6c32f079215342b2c4b128e200722a6c0e90e2a1544322854d070e175c35995831d16114415e454d8f52187a270c8cb0cf619d472f833f09c219d42a3c325093a153c597454191960cfc270c8b326b103d63b488a90456162c2a78325047d02de33d86750d061edc07a87a9016d136620d82bc81eb232c19f87a90d7a2f3c5d88beb075e232c0fa80e912261ebc07a44d390ba1fd2268c84d25b512f6229833506c511862488d48881b4634206423188c2)) (q (ReplayFast.packedGroup 6 0x470409e8c45010e305c1ce8c8901d203d401687a917fa107429a40f182de03c4092c16d191103c607880bf1966069c1a19571024a1eec578412581e2069c05f8193182e31ac5e180c717c20e8c19f8cb3048e03c4092419381e202fc19f8c6b17c207c401887bb027a42143b1819319662f0c1d780c71aea091e01681f3885239520f8c0f1017e32cc6358c9518b22f0c5f081f115e21eec64f87310327064c5fe41f181e202fc19f8cb302de31ac5f08c591786011464a866b148226dc0f881a7834e2ff20f8c3c9075e031c093861301d626e47158aab1e6600b20d3c0f10327322407a87af03e105be07880bf17c21ebc5e18c45076a32540eb8c6b18b201143358ba116222d7465685ed0f52327c0188f4d220228a45188f751386360c4d0811d130a2a244579151039604ac0d38ec315824cc42ce80a505c608542e3850881e32f8462c8bc3008a02fc64a866b0cea05bc0c9864126d203ac37a81f3188a075c0e58f5b14b61ebc64a8cad26ee03c20f9d3690cea190408592a7027a4edc3b48ed3232204248258c888397075c1da8128832705bc2a787af093a04f20b7c7a90cea05bc0c993690c82070c8658666832705bc5f08bc3182e0e8c62c8045017e072c0c992930daa32220c9c5370cea325462c8bc30cd6140c2d8855d1efe28c451680bb13422974093812b01d6075c31f8c450dea1ebc65681930279072e33a86b925263dfc8ef84f50f5e04f43b493e3283e32220b7c1cb02de1ae49109292839719d49b4864103860fa20b7cbe11786305c1d1867518b2011405f8c950cd614dc3d78cad027a17b42af8a31145a268452e816f0a9e14bc31180bb024e03ac31f86f5032743a44868fa5210902fe05f87af195902fe05f81658f52327a05fc87f027a1ed462c8be1017e32cc4a6801500ca06ac0168c4517fa087484189f91b9a2b045e18749029703ec7d940bf8ee61ed443f80bf0922052c890816500fa1dccb29416597c221fc05f8491029644845fe821d0cf6203c3da8c5900a648d41f0923318d6334c60b91270176275a0a5c87f017e124440787730f6a2f84029814b0d2a48d41f0803126de334c05d9119048e0de45fe414b8f6a21fc3b9813d0296594c3438b431911052e43f813d0ed2059205fc87f101e1dcc09e81cb03e602fc3b4814b099e05967af8fb2829721fc3b988cb0f6a2f8440781cb03e604f43b48031005a064c62282ef060a108c9528bfd0296212c1088ebd02ca2baa05fc87f0f6a03ec3da803118d600b443f813d18b22f845e184cf008a19948908c45061a552c95283b51556212c4ee8f750ed202fa0f9c1cb005a1ed443f8be1101e232c3b9813d0692140c8ef830b188a0bbc1828423254a2ff41e1832f0296212c108814903e60d8c06f906508c60b0c95687f68693554c34381cb005a1ed443f8c5917c2203c4658773027a0c2c62282ef060a552c9528bfd07860cbc7068aab155a212c4ee8f410ed205242058d991786187410883b5008a42dc36f8363255a11ec7b582c30fed0c2e34381cb005a2f8488c9233246a2ff4aa4900e8397072c09295531911072e092887f027a1ed4465877303960c2c09e82bf0f6a1da41c08f0d115221c45fe84090806007417781e522e90c2e3da813d0ee6072c8ef8ff70ed221c43fc801d0b6621241658f0d17fa0bbc4ad81e50e39072e3b9829b10e63fda0d7cc87186e2f4c4078b9e828b104424b8495003904f609e81f117fa051455581af099a07c45fe8145155625f46538cad18b21f2c1fe8be0835f072c34381f117fa051455581af12b648d491988c90f521edc60b8349193d06be6568ca7028a32cc4008aad1e8204540d7830a899b1ea40d241cb994e32b46598801028a2ab47a08115099a072c62c44cd861607c45fe8ca7195a0514555897d07fb3cbc3df8c9e83e305145568f41155625f46538cad022a1edc5f087a9193e1ffc09e8cb3035e413c0f881cb0f6a31620f8c2ff22321a4401841cb995a32548428630835f32b46228ad114d505160e581f1107e051463581af111632220f8cca7195a072c64f814518d606bc343894d03e22ff40308663005a48d49638c4524362f820f8c1af129a0514635868700b605146358663035d072e0a28c6b035e164c64441af8f5213345e18ca7195a051409e8cb3210a32546358115193e20fc6fc8c890d721edc5f081af18b21a2c0f841af90020ff43188a89150e25f4797877717fa140c1ea81af039513366538cad028a04f46598801210a325463581150f6e2f842668c590c622a244be87a9193e37e479786b90ab22ff2266c7bf028a31ac3478ca7027a32cc8428c9f107e37e464486b903e302a430e41b7929e0f5422984e509da06dc26b81f087fb31142ce824b151d07563da8112828b32240a28c95194e32b400684cd210a4cd20a2c51b0a8212443d48c890f6a1edc30483fd028a064cb294145a88e448419786ab028a07522a0c8cb0c123224074930d268e44841ea87b50f52327c7d9832f0b2114ce10d8fb28a373224266c001001a32ca25ecc4918f2316c6b98c70854f2004153424b876a01140eb866b0bda0dcc6a98a5f0256440412580bb135112de453876d0ed6020c0974333867a22a2184c6751efe236431142d39ab23b0a12dc14f017107363b5876d010505c618488171d710186343894d1192) (ReplayFast.packedGroup 6 0x1e6274832723de023404481da804b1ea403c8025055a256c100802f0d0e383c1a188c907be22cc7504079804a0ab44ad82010d0e1cba012c2010196383c21482af004a30e44ac8079191602a41a280a3075e0e5c5db90b3181502a610e80a38f8e2f5203cc7bb055d009615787bb1b5e10a448988d30d7221142d087fd1fc20abc43f8201060a383c26f87cf004a31fc57e914d057201e2012cdaf1226211426f87cf0852234c2d08fe1055e08041829261004a2bd44ca897713d226b4054821d014502a630489a71c1e10a41a2834b000a0ebc051c7c717a500966d78913108a137c21488d30d721ff415782011c1e009403cc34b017602a431240259b5e244c42287fd0852234c35c825124c21f3c2d08fe1060a269c012821d042e26544bb89e9138a0b7c4598379233e028c0ab807908fe0a2c9e443798f8e2f1a157cdaf055e07e41ab42af9b5e10a446588eb210a234c35c88450ffa1ea463f907d04a212747ee42019b5e08041bc82af0732102e35e89131e650e663d48c8a855f36bc15743799b5e0de4204420184020e64204c7a918c10e661008daf06f307e41a7c7af18c908066d78201055f07e4120c7af06ad08061008e0f0f5236bc21487af0f6e32645eb8911237a211484b8bb9268a0902156c0cb1b5e43ac0fc87af187d0806475811883f32444a1e41199b5e232c3d487af18fe320c2db943c8197269c6d78d1908e21ff49e4827f019604643b984df02f71da42694119819621fc6d78b3f134e11c408c817b1a32168448a82af060a383c0fc8d63132a29f440e87cf0f4e137a0fcc0cb075207e43e380ca83f31eec5eb40cb9b5e2cfc4d38471023205ec68c85a12792245415784af060a383c214834303f2008c0538995132239844f489ab138208041a283a90756032c50088b10f6e2f4c74f887728362f42100cb3f02f625c468d82ad00f2055a0fcc34706960ea401281f906ae265458c8200860b383c6d78429060a2df400f8b9906f22dd42d78b3f08121ae45ca8b19171a0d3c05d834707520e62204c37916ea007c5cc8e0f08121f1c5b2434f9efe0d3a204d0830f4e2e321bcc01f17321ebc1bc43e9916a2e021bcc01f17320c145be8daf172a0de45b683e9080724a448883fc87d32e5400f8b991c1e36bc21488451f7a1ff44078b91171a1d8c1f48d3b0422574c5c243fd9742086c5c443e9872e0e663e08b6486f310a40178b89125221144698fbd170a1ff440786b91722249c5c6434f91622e021a4c6f917010c166d783051e660d245cc890f0b5d0d266d783051e660cfe2d7891106171ebc5ca43059c1e1af45c4801f17320c1405d80c716c20c2c188c7a917190c2e70787b716ca2d4c841839316ea2ba4669430580ee01d4039805900aa015c214834b0f52582c10e82ef8f6e2d92171c00116810a864aa8fa4852f00041184271803e091e65882318f6e00c2111c2370ca508064e7822283e352fc470403b932a2644505898b007610ea0adc19b032e056c2c580b8834f040c1c88255034e00720f7d47128ca0e2a0d3c67d121504d6068862281631d8cae9804b033e04d44548201016202a4311419f81ae22a20c9c8190fbe145209ec4810419018e258861e80631ed40188bfd00c631ec3d7813d1b86067a018c0310686064c3d496528327064c3d7813c83271ea462c8be100622f0c0318c7b017e327c10e81930f5e32cc1d78045192a194465685ed2506322401681a51aa615842af85030a6e1da45978332834b203c10e8a6d0ef1064e64a87af267e32b462281659582049612589e08063018c0188fb280831da434786d7062201044549353069a359c27b833c806302fc0b2803103261ebc6358c95024a0cfc3d488dc832700c405f87af024a4212018c0bf02de02fc64a8c5902ca31143d78cad0bda04f403183cf18f619445f0819319661ea464f80310d7232240d287fd04a214c40d341a5993e31ac6cc8a89150e069414b8bfc834f31ac62c8be111ce0a8420d846f17f900c60b28c450f5e04f45f080bf192a31640318c7b0ca20f3c0c98cb30ed232b46358c9f00623e546448a45149203a47a08a2d13fa00b413886391cee420c3fe884b0a6e2ff43fa8ed32322544c19782db12de2d1c2a280ce8327325462c8cad0bda311463586bd0f52327c018880f14821f8a0b2c7af017e42cc0c98965027a32b402981c7188a1a3c62c8be117fa059410e8769075202fc64a8d75005a420c4fc8ded19fe3d046e687fd0ef618e43768503109608f430e93530fe61e943748f6a832742cc34780bf192a2f844ac9385195a04f465987690f52327c6448cbd062212746ba8bfd206e07bc10e86b9145d03c606e823080c702fc0788193010e018a0c9c90d21ea05be3d7937680c7014c078816f18d6018c6598be1238231143d78cad061a04f418c8bfd182e0e5c05f8165043a04e4016814d899646ba09cc76923821a0c07c93e3233a153c9b48d3d0386230c8898139029a0d3c06d834c80c7014c078816f18d60c645fe8be1182e0e5c0318c450f5e1ea46568c9f201e00b40478c8880c7014c078816f18d60c645fe8c1717c202fc64a84330f52327c10e822d0732018a0b7c7a9017e05bc65981930f5e2bc20c9c609017e05bc19f803120e632cc62c8c8901d203d40168bfd1e660694555416f8c1203c462c8be10f5e))) (q (q (ReplayFast.packedGroup 6 0x2e6402b807700b201d402a80731602025c04c83db0f6a03743d7836316f22df45ca8115083606145ce845316ea05ec44a8a8912fa39a4188417b921a24d40bd4185813220044c7890d125205ee4368b88826f106c22995a716e904ce43f896511d616ba00bcff1002d032e411817a817f02fc0998b98817f032c05f839302f21da412c83b707760e941d88b7516c22db45b4845322e240b41978363069a3e4416d818504021e648be4133819602fc0bc876902662da409b8f5f16d904de12c83a3073a2d845ba902d069a06e2099c0cb017e0ea45ba816d1709032e05f805700b201cc03a807700aa05e4b05876904b2025c5ce81331712007c5cc87af0f6a2e545bc8053101e24a475c8a87151e36bc52f8b850b5e0e6c35c88a9026e2da41cb80cb16da0cdc5b84137827208ac0ce8e8082672e740a3805700b201cc03a807700aa05e4b0580bf0726025c04c87af0f6a086c5ca8231101e244444b8a89150e3dd46d78137119204cc4ad8b6907522dd209bcb790c8e1a1ca4d41338ed244645ba839d1cf62db46ba8b70817f015c02c807300ea01dc02a81792c16096404b80950132007c5cc87af0f6a2e545bc8053017e191c0998137173a203c09c911904362dd45688231112e2a245438a9113ba36bc4c2913311a2131c108841b08ea054e75e8b6c82732e2432e866b0ca22df45b08571170104de3238153026e2e2432e866b16fa071c5b04137929a06aa099c0bf04b2007c5cc87b500a62de43d78b9500ae0164039807500ee01540bc960b0ed22da409b89db13ba383c5448269173a04cc032830516ea04e410d891f046104e604b8099241e225c42587fd0fea1d0c1618af6826709645c4865d0cd619445be8b6117024cfc0438b750272420c5b840bf803e2e643da8b790f5e2e5402b805900e601d403b805502f2582c12c8097012a02fc5b4813713b627846e689dd1c1e354c52f8a17151248f42898b7d04d22e7499f8b7521062dc407c8015121a24dc0994269812e02645a9880f16e2224444b8eb9109624344888b8905b22e8205fc01f17321ed45bc87af172a015c02c807300ea01dc02a81792c16025c0498099017e08f413489e11b9a27746a98a5f142e2a2491e851316fa0ab45ce880f112e3ae423082ff17110ab604b8095267e0aa45ba890d126e2534099c4c7241e3a0447b8230817f007c5cc87b516f21ebc5ca805700b201cc03a807700aa05e4b058769012e024c04c80bf13c227746a98a89247a157c289853716fa1e944258891241e203c48682a9173902fe00f8b990f6a2de43d78b9500ae0164039807500ee01540bc960b04b2025c0498269226608440998b6d017e0ab419882b916e10ab610882ad06d10ae63da8b790f5e2e5411582b9145228b47ba8daf14ba2a2416f8b9d060a2e24193890d126e2304740823104a20d22193c2a911ca2df435c881e860b25341c142df812e02644078377112e3ae45ba8911171213f45d042b996f2024c04c855f0a6e2b8c157c8b3046102fe3da8b79042204cc5b687af172a1da4049809908360abc198822b06aa2dc405f923d0abe140c2898537165e2df43d285010c4a188c34387e10fde23049ae8d34817f106c04b8a2914623dd46d7898515120ae45ba8453173a203c75c88d11712244427e80be8573025c04a846b097d0abe3da8b79042204cc5b687af172a025c0498095055a0d9c1ea83db11862dd45b082af146226844c2812906e212fa157cb790ed2025c0498099247a157c289853716fa1e94154884b17462e72156cb79042204cc3b480970126025404c80bb055a48f42af85130eea14dc5be87a50226212c5b088911af204aa156c0bb012602545148a311b0626840958b6101ba44d45be4133812e024c04a8099065e3af474283c31a8a106c23481c106ce03ac10085370abe28c44d08985025212fc5b08b7502663e6c6b0429782164eda145c51d0c4509463b4854f0f4a18f43bf8640842f1dd430842018ed21e949db838c830b1da43cd825304aa033c00e85870fe505e63d48147803e2e62083c3d30f45041603890b71bfd03fe07c8fa6800b05e40828005047102a63d38c9a800b007c00280a90f4e1ecc65d8c9a800b061408280a9003e32c47ac80a9020a10a47078345069602ec1008005003e326c4658b1b020e24341c98daf1386085c5ee83af177e07b41d6814701fe00742fb82510d723dbc46a8ca30ffa1d3491c8728828f050c0a3869300a509460f6875b0e0a321210bc7b30401001600281858f4e0802002cdaf108a137c3e78e0f08520d2c46981850b420804011834501520c144d389c3003e326c3d987b124c22f7462a8977132a0ebc4d689e91a6e0012100c179020a08e20bccdaf085202a408288cb10fe0aec46986b9108a1ff41a183ef02f1076e3b195d282f30aec00f8fa1190a0dbc128849c82332d545848cc881ef03dc48241058002081c054c0cb0232086c05487af0145032e08c87a91b5e211426f80a9134e032c3fe842911a61ae473f821b127e1f144f1885f120a11a40e293c904fe1fdc7fb85d52526041208cc0a90231032e0548025191202a43d489a71b5e10a4465821b03ea235479987fd09be243406589e310be241423481c5279209fc3fa87f70ede1754008858d0b4605e2065c64d101e320a054c025052d028e641892918f9) (ReplayFast.packedGroup 6 0x59c209927d0b0622140ad8070857f125c2538fb285731b2456941798dd239f468b883d11c500de4ad83e103da0f7401b411982f204f2004c00902310ade004908c8077002401d42ad801249aa018c0090062142a153c03100124af2145c03100121aba134c009061d01a6004803100d1095e018800925950856004803113c9081601880090bcd080600490f283970024018912e837f0024018847c833b00248b9418580622e1a0bdc031237105e60188ce682bb00c40048cc682b300c4004899282ab00244bb41538012265202ec00900b9051e0048ce8827b002473041399872126c61a41379ede327463484c50ef5043e1c6810f071104ce85b929682573514742953f021d04a60df8642824b302c600893502471ebc60840f381e60bd410240f38ff6175439287210112006c12b40a58002114c49e813c80ff114c3a9803705c900e617482be806708ac3468032806f13b41658752806b08ac019c0dd051500c6018801f16a900c60188b3d11620292018c037006600e43d48b490f6a2cd40188b1d006a2cc43db8b21076a01fc59c86650a261574518811d1d8604ca03fc035166200c458e87b716420ed43da8b350f5200dc01987af16a201f47618125168900d63db8031163a1ed459a87a9169200cc01c8b21006a191c33d8675168a2ce428987310aba2c9451487af13862d447348b4d01ea2d0201ac0350f6a2cd43d48b4900622c747088b25075e48444ed89c300fe2ca41e48db91cb62ce203fc7a90f6a2cd45a48031163a0ebc90889db043a1c6c86f8b38806300d43da8b350f522d2404386831e022ca459292c7164200c41cb9211043a2cc44ed90af138634dc59c4031806a3c04592808716520e543d48b491642484410e89db1c1e22cc03f908300622d64456802c806b048c49b8b5d006a021c079403582461ebc5a887b5166a253c5988129168a00cc01a8b1d0cd642a451889a1039604aa091c12302671ebc5a8412b8f6e2c82091c12b1662250c5ae87b502662c740438b291286048a099cb3516b21ea45a4880f10fe04a45a2890d0cd642a45148f751b5e2a2446790170c621ae459c884b022a4a4c3b48380825721fc09484af05c62592094c7a9169200dc019803912ae25344ad8b5116b22cc43db8b2105aa2c943da832b01f62cd459c8b1d0cca144c1da82d30ab9048e4598b5c81e722cc59440cd887a0cc4b088f490ab502fe3858736814b0b8c5ae4099853a0a540b181590b0201c204bc45311c5025664187af1909002600f8b9900120bba049c2370c4a14ac2929057120101de1e6862480eb05740384073866e0ada02cc32f08a635ea02bc0530d1e071c089894f1c19015606386651aad00260a387af172a00245b4812300ae01dc02c807500aa01cc05f8b010f5204da004c12301e6015c03b805900ea015403980bf16020964198832f16e22db4004801f17321ed408987af16f22df45ca8115012605545ba4093812e02540bd846b241e3d2c2634009817e00245ce8133028d0026004890d01e60cbc5b6805700ee016403a805500e602fc58080970132051c3d78b95022a200444980a516ea22cc4a18ba08013051c1858b6100ae01dc02c807500aa01cc05f8b01012e026443f811500122dd40498891014b03cc1988b71065e2db42358b6104562a444c288b526622e045c4854f09c1024e3ff8310801302fc43f811501e608ac27783430246015c03b805900ea01540398b01162a025c04980951592026470887a90f6a191cb058b790ffe04e44488215151225f47ad8e69025604a406680a50011048e079812316d20cbc5b6815307462d820a9c0f302462da41978b6d073a2dd40a98b990f5e2e5405f805700ee016403a805500e62c0412c87b516f2044c5be8155a88e2e240aa90f507d1055604b890d129e2e7435e82a6824703cc0a98b9900ae01dc02c807500aa01cc05f8b010f521ebcb058b95022a1ffc091415387620e945b4832f16d903ce07981468273015c03b805900ea01540398b01012e026489989dd15121ebc5ca81150ffe2242079c05700ee016403a805500e602fc58081792c1603cc108809701321ebc5ca81150ffe2244544897d1ede04cc5ce40f381e6051a09bc07700ea01cc02c805500ae582c90581551e5d03ce0798b9d017e04ce0068b848247015c03b805900ea015403980bf1602025c04c87a9112204ccb0540f3817e03cc5b4805700ee016403a805500e62c0409187af017e0cfc02b807700b201d402a80731602025c04c8b95022a224c544897d1e5e03945c64133a4da3cba091c07700ea01cc02c80550f52197a079c0bf003e2e6415c80f306ce0da41c983d508362dd4ad38a171e8209a2079c01f17320ae412c80bb030a2d84027819d0c8e04dc079911902721ed45bc40f3817e2e743d78b9504022a444c28a891eb6024c04a8b75076a048cad394570836108c75e8b7116da11d40798ba11702086c09983f8826f007c5cc82b9017e1ebc04082ad172a2dc45ba8201076a2a444c29457026e11ac0a942b98f5e2e542018b9d055a2dd448f893507f90ab62298acc833b007c5cc80bf033a09a6185820190fe0454907419d830a2d8405d801f1732015c03b805900ea015403980bf1602024c04a8a89150e3d6c6d7812b07260ed41b18b750836114c5ce87a912ea582a0c2c0bf003e)) (q (ReplayFast.packedGroup 6 0x31fc64087af022a320c407821b014631f43db8bd3116e2bd48578f2d1b722ed42f68385008a31b44c78a2b15122a1c216842b0d8225f47ba8a73027a1ddc5b3829f0fa5005e1ea8943043636b4b0880cd025207f200ac7af022a320464187a918fe203c003821b0146232c63e87b717a60d0c79781af0582299467f8943189629c45568d290e0e3ef453382bf04fe122420d868b215e1ae4a5e8414800f0abc003802d006631f411888b1116631b4604867b002a2fbc0488c87270a3e1401b4015846222c463688b31812021c5da803318fa19ec00a8007005a1edc5e991211c1a3af43da8c37129a08446258757190d00560198c7d0462005400b91212135005e00b8c8717de0abc048c007005a08c43db8bd30f5231fc030c80f01da07e200bc015083600cc63e87b717a61ea463f88b7012a114c0328bef190208747978a6f13fa0d141c983af1b1e1a545da401584620f9420d80070f6e1ea401b845f002e005474282cd161500de00382310fca30dc016803318fa1edc5e987a918fe22dc04a87af129a1d24186891f176a0ed42608a15142e27dc7a0908317de06ac64081152bd9005e00384db186e106c016803318fa1edc3d4845f20ca0cbc1e1801505b60d7c1668b471616006c6a2858d08da005c4ab8e0d0cf604aa00bc7a918fe321c3db8bd31906212440787f7022a4a9200ac3c3186e08c46438915000e1f943db8bd30f5231fc95780bb0f5e320c02b83b5176a037401b4007802e106c3db8bd30f5231fc0038bef043a005464387af190616dc407856a802f1ebc0038bef002a321c0198c7d0f6e2f4c3d48c7f19060b5461b895b076e0f247158483002e1d1a02bc80f2671001e4f68006806f31743d48c7f190e00cc63e886d12ae320c3da80fb101e312c63688d10a26192ca368aaa800f00540198c7d0f5213240038bef066200dc61b83d5087a0bfc88c83650f6a191c2594037800e2fbc19887a918fe320400a84c9190e08c43db8bd3122a1ebc641811514d62a1c68283c307c9001e64082af0f5231fc00a8c8707de08c43db8bd315ea24444268f2f1986299467f89c314e22ab45438d2909a225fc7de9459245e165c21c83030b7604f44e58a330512001c2ba401587de00cc63e82310f6e2f4c3d48c7f116e02543d7894d0102018415a801517de3174640821d1e5e29bc4fe8057186e024422188df15ee120c1658c09006e581c5da4057923e015a175c913292900ce01982af8f5e320a019c7a918fe00cc643880f046224743db8bd305d62fbc15780ed20350abe3da87b717a61ea463f82eb17de08c40198c87036e31743958c4b0bda0abc3b488a91aea0ccc18c8bb5034a01143358d530abe440429b8503062216041d8909a863308c43b487b7036e3174395868f116231b42a7825126d203ce3cd80f285d71ed462587b700a608c40198c87036e317484d87a918fe203c48e87b717a62bd418c8bb512560baa1cdc85302b90bae33580450bda24745148a59150e157c3188171216a14dc2e2893304090abe3d48c7f101e247443f872b070a22c4543892b18d900ce43f81b718ba08c4019894f267e320408a82af1c2219d484d42af846224743db8bd30f5231fc5f782c1074900ce118891d036e31743958c37055e302401982eb07de02044b6805790fe1edc5e987a918fe320408a827a80671edc5e983b507522ed45f7868f216600cc02b42eb855e302411887e5005a1edc5e98c37061a24743d48c7f05d648545f742eb836e31743db8bd302922ed43da93311896092c50c41b7846206dc1f2407f8f5e253c1ea845300fe40840ca820c836f1cac30481b70f5e1ea424383a484e70bac9e941b787361cac11883a3010206dc8e08272836f22dc04a872b07a206dc61b43d1976a1edc5e987a918fe0e941ddc6610a26177a1d1c39b17de0e943db8bd30f5231fc39883a2876f0f9411843b18cea4a4c80f86ee874b1ed462543a3810e2ed21cdcc6d072b22c41184385990231f464180a3022a200431842c18ffe39bc797409d986e107449a8bd3013a0b02188c23f067901e6247844b078a01e2071c5d50bb2038a023d165008e4c0a13acd170f0d07fe4948310836f1ebc1e18059129e06dc13a81fe8707253c857433980ba2882087c339021d0a7e519907881e31a3c1ed80f0806700cc14f4371929e42bc1b84381925e34ba0edc1e303b503fe07f800c86f3398c374862086e306dc6a082cb1cf90dbe112939c86ab0cbc45143498106188219fc769064d04060808c0a86572b4410d90ec864f21c43fd43118bda0f44318430f976630d476a8c48820330346008c1117522f1c0808f4d18050c2e229930e860b00b42388b6f0b7d0bd63b5854285df1ba441b85270bf10ba631f8ec924750b9606b837f01710b8e24f838485bf1d843c842d386be1e420adc5272391024e2ca8518807f045401f408981be024a024c15b00360b4c0b3808905be0004024816b11750b7e044816705a601240b5800102b61adc27f8f1282d71c440b593688093056c0b3808908ae1c4435b84ff1aea0122169c15b28ce162c3b7919725160a5493182d125f10afe26f88ce82b7059c0ad93b500020cf493e84971f42059c0ad93b500020cf415f927c82b70b4c19e81c5038635940ad919685a70cf40b3808b0ace071420c8e930a0900fe01f8ca282b7) (q (ReplayFast.packedGroup 6 0x23241f0886d0f5e1b4400686331dae1d0c7cc834d03d21d643af87050c010286074800e80f31ed40408007021a020403c8c690f52327465980a517f61edc5ef93f90256329409b8a6f13fa02840439217178104ae3d48c9d010201e43db8bdf014a4fe4074802d17f631a42628cb30ed204ac6219403083a420c92089f9140e285467f83f5200a43ec13f8cab0ffa134a095c12b12b61ea403c810d0f6e0294a9f9622825701e404087a9021a1edc0528cb302562262052c7b702ca01e43d78cab0f5231a42628c9d010232cc5ef80a5224203d46218b9b1949059603c87af01021ea46599085137e03d4050413584ae04f203cc7af0f6e029404080790f6a57546218cab0f522f7c33a8135178232740408c5700fa324c4b281651c1a4fe203cc0a5021a0f2403c854f03b21e7406b838880f302043d48135014a04342a686751ac22f043da8c5700fa324c33586e5193a18f432081c30332062c084876b00f2007439282550d02094470040798ed62f7c02293f520b608f4281826f00f106662458387096221c45c540a38c7a19040e180a2832b22f4041418f80ba28f209cc1c508c904d60868081196604ae04380a0821b0204aea40a5810207da051c10d2a6e192204ad23109cd01e65ef8bfb27f20ebc133404b8f5e020411887a90096028c55a404b812a1bd42d49081046201e40f181db0ec60294025819f1f6501e647587691152129403c812b0f5e232c3db8980825723ac84086f501d2521414a87690666162c193828f0f05028e1ec88eb21020454051880f00f21bd43da94970cde2a1c8708430825308ac1598d9f0366139a08cc0c101920462078c76b02d1038e056800e8163078c05840cd800210c411840a3991a31cc37c80810461025604a808104621ebc21f80a3101e1ea455a40a58c0a046a051c43f04621be409c8079014600b43db87b517a231241869354814708c437c80a30ed235d4a3740a3a10203a421f82310df201e408a80a30f6e0274abf40a3887e08c437c813900f21efc3e08c4900762f442508a8f0efa092c0788bb2813b0cc43d487b50f6e03a44548fed039a12dc4638622812b31bc048c081072901e603c809111de08c2048c07901030004007407991960ae458d89250a7500ee2bc8631179900de2f6863128a61582019c19f1f41005e3f8933f0cee005c0198fa1033e00d67d0854f197d00ce3b1876f0ee203441bc8134802f4cfc3f884ac802b081c007c7a918fe1edc5e98007043631f43d78c83001e321c49b8015186e24d41868017190204543ff8979111e2fbc5488481130a00cc152820d08362c9c5da869700b500ce0078c87002e32043d78c830f5231fc3db8bd3002a30dc003821b18fa24d408a897917de020401687ff061a223c54889850a9a3024235933103aa2ed200bc7af19061edc5e98015186e0c34003821b18fa24d40078c87126e1ea463f8017055203e41bd8bef005a106c10e83a9013a4dc45da846b2166302200bc0070436003c6438937002e2394106819900662fbc15e8c09116a0b846364033801e321c0038937002e239410d820d031e05cc47187fd18ba1ebc64187b717a6005461b830d18fa24d43d48c7f15ea08741d48033083a10bc0168e29181200d44be89dd13ee47e48939607007500d60078c87000e24dc00b88e5043608340c78015186e1ea463f87af190631f449a87b717a60c3447187fd043a0ea4019841d005a38a45448a6b1096074c14840178f5e320c3db8bd3002a30dc1868007043631f449a800f190e24dc3d48c7f0836005c3fe883120ae2fbc10e83a900673b1450a8a891c4d005e003821b001e321c49b8033081d0056003800f190e24dc00a8f0f002e4a2468b80339a26174a00bc007002a1664636800f190e24dc78787f10f5e086c471820d1066065403c8466802b1edc5e987a918fe001c3d7800f190e00545f7821d043624dc6418c811e5e29bc4fe801707062ed41d783450836238c47282930792302445a8c6d240e156c1c04017800e003c64389370f5e086c3d48c5d002e106c4718fa90419005e3d48c7f0f5e320c3db8007001e321c00a8bef17a632047978a6f13fa087449b83452c1e0e4c1cb8bb518124b041ac4015843606e41b8807f0149003e3d78c83000e086c3d48c7f1196028c00780150b3231b400b8c5d03ea3b841d24017801e001c00a89430f5e320c10d8c7d0f6e2f4c3d48c7f215e2ed400b8bef075e4a0c016886f03f9005e2d4894307aa4f6c00b92f10926038c38f4015800e086c63e87af19061ea463f801518ba0dd41d240158f6e2f4c3d48c7f186e1ebc64182d517de001c00788cb043600540e380dd07b61a3c02980350ade4a441b38b470c4e0b6c1018d34802b1edc5e987a918fe1ebc64182d517de0c34003800f101e086c0518c7d176a005421189ed00590056aeb88d0801f1ebc64187a918fe203c003821b014631f43db8bd31902045400a8bef006630dc18692a514d63efc0168a89150e106c198897d1eb636bc6828f6f14ce0f6c1e1821112562ed4604836918da02ec0074033802a2fbc3d781151902320c3d48c7f101e001c10d80a3119631f43db8bd327b6191c0198c5d03ea299cac9821515562ab45578c4b12fa3d6c7a08a5f0d2e3dbca2c8bb504ba097c1f54033800e00545f78017005a4f6c1ea89430f52) (ReplayFast.packedGroup 6 0x21ac320411397c630443db8bc718063054003894f1f4a302c6078115058204063d48c0c81db027400780a387aa1edc02086750f52028c25b813a813b1ebc07687b5000e018c6028c0118221edc5e387a9181a0b545f18c092aa61b342b4809d28e503ce0e688a881db1ed40768c050f5e30443db8bc70f5230346058c0100822ea460181011e9a19d437a81290c7e579c6ef8cf881db1ea460687af01aa30546058c0118221edc5e3804117521ed4601810101c7182c1dd8c0f11b6305a06ac7a91816304460687b50225003e603800f00023ec2047c59b1f65016e0a58c1480831edc02d812317c6010460089591822038c461868f1b1e30544868bc70f52303440780f3011e03b406a40f38f5230340918be30082300407187b518062f1c91a8c0b00b62564608890d181e0454160408f80b6048c5f180411802256407181ad182e1da44a39235035a1a3c9f1808f0a9e0944079863c8247038c65e8c0880831edc3d48bc7181a010460a82d5024501065e3805b121a1ebc606812506863a7c2578c11061a24dc10e813701c6010460441259822303c08a897880b7038c347805b182a3fa4604405b81c61a3c02d8be31e9e2f1c8578c010f5e0d5c3d482d5181903a66008125000e086c48a8c1681c704bc07488c90d06038a0a5c16d181103a66048c0500c61ed46018c15129e300449b87a9181a03a40068bff1f661edc07a8bc717c63a7c7b4412f825e302209bcc0117c605345ff412f87c2300460280630f5e30441f18bc7061a001c09283db17c60e4c00080e917fe132c3d492151819044e601880f1802018c6028113175204a43db8bc6825317b41258a8f1b31044e0318c050f6e044c5e382d517c5045e295822281ff1e3c6a640ab8d922462040c3bd0bf617dc258801880c7020410d823100c6244412040a78eda1dac067812e80c7020410d80ff014e19ec84c8081014e19ec3da80ab001e1824074802d0ed203fc3db821b0f5e045426f8063022d029e04087b50156003c30480e9005a1da407f87b704361ebc08a84df014e44640ab8129022f04dc4be87770a26314c08b8c30826f2aac73d88a082531dac3b487c91c061c0c1a840ff8ec202ae3d48081014e02ac890821b2132003c05587af014e0204304806312b61edc0749119288e0f5409b80ff066a1d2c09488a8826f113c9ba845124f2160c22e40638c12029c040895b0f6e0c94a2383d50f5e1ed410d82311196137c41f813712fa3d1c10880ff26ea052c031857b0be6512a07fc36b06c603fc115414b91664f946078e69180504de30480a701021ed489094470f7a1ebc10d8231155641f420d8fb307aa0cbc458813681571ebc05387b511961824040821b04621ea40a5867b01f6003c0748e030e061edc016863d1ea603d42a781150456055c0558aab20fa22cc20d84d502120af4764949e8157137c3d780a70f6a020410d82310c1225f47a38211269a0f0c45980aa82af137c61d81171931052e0a58f5f014d052e2998080815f1fd476e88a4814f1ebc05780a70f521ed4040821b0462182446587b7001e03a4016898112e219ec4c1870301ce18f443b854f093a137c08a885b022e031c5d640af8f6e1ed404080a72a7e255c07d87a9043608c446580af1301029e05387b50102086c3d7814a814f1ea43da8081043608c430487b70969020604080a680771edc3d48115057e3eec49487a909be00ea086c32d0ab6055c17188790219055e1e1832f0f6e374474285d10c2904361718551019b0e1c32240a78f5e029a057c6090141029e05386090f6a430406682390462244c46586090d7a22c43d484bc814f02bc053800f021a021c30487b50592033411889130d7a03d408a87a9057e137c5568aaf047207fc7a08a5f20322ebc62888610429029e08680870c121ed416480af019a08c448986bd036e03d43d482bf155626e44bd860901ea03a401686ff0dfa244c35e860f01760af420d9381154a35bc47a83f507ee05dc0538157138a27040ac828505023144287813c815f033411889130c121edc0c58aab1372003c074802d015e1ea407340af821a021c30487b5019a1af43d480ae83170434066823112261af43d482bf0ed235d4a1f802c821b1ea43da80cd0462232c3d788fa819b1ed4007818b019a0004086823083171824007818b17e206446e18c0b01ea107a0c8c7af191e1ea4645880f189a182400788cb000242140c58bf1059214a467f8ecd155a02ecab384d911a1062e5db8c4d0f6e2f54033839882cb14f4118410d810e559207fd2b900d60642052d20d1a65001e03c80a5043603fc0868bed000e2534368800d1dae1d0c1a6818d0d6a162c45a849d17c504364a6821b000e1b443818f9c81ff086c4a681ab031502963d4810d02ca086c03c87b5129a090405280ff000d029610d8231005a02940cc87b711621b9a0d7c21b213d06664a6867b11920e4c05281990f6e0b120ccc94d0cf623241c9821b0462247c20e84711c1e284c26181c923f6001a0c5c00d000d059603c821b129a0592086c079129a086c086816584f2001a086c0790f6a086c086816d000d04de624826318b504ae10d82311166427c4c18c04821b02944a68c31175a043419d800d1f4e3b5c61d90231866106c5f380c70f6e21dc5e58717068d043610d8006814b086c003894d0d2a))))) (q (q (q (ReplayFast.packedGroup 6 0x25c40b54095812a13aa048c3391fc501f6ab4863080770034012803b0f52004445b898102d500ee006807d0075021e094812480fb016c3d4802f0aaa1ebc03e8011005a08c457887b70472039c459800f010e02445db8c8b17aa0ebc807409184621ea4008802d005e15543d7807d15e21edc459800f010e039c0028a29047217b40488061177219ac33a802f008a0eca048c02f0bda00440168005150e29644658ad5174a2f5c917840710aa23c447988530fb2225c1558204805f003401787b5188e010e031803b804a01e2017c7b500b608c401788b3001e1ea40c5402f805e31340488c49001a00440168be90076253c4ac807918a622cc00787a9010e1edc6278baf28f62f3201dc091189219d40068d61008500be006802f008500960b68014801b016c0c080b7004a18240318079002a151c0064025816e1ebc01d8165004a0044016824101622fac96f8c33083a021c3db87b5176257ec43b865b179e311c18a8a15142e27744fb8f751e820b143b083008163016c120802502de08c405b87af00760594008802d0f6e021c43b80b100f250bc3d48179000a284c178830525062f2a058c0b7010e1ed433a801500760044006835d26a602c48ef40b78f6e1ea4008802d00b608c43d7803b06ae22c45f68c3517a231c4ad2900480971b5c00a403b8f5200ec090804b01f6012c01d80110cea05243da80b701de370c3ce8352816f048401d404b916e05ac01d85630322005201dc09102ca0094008802d00f2018c3da803b1892316c61a804b02921ebc4968423176631d4335830f14c6261486387b717a100ee3da80250f6e1ea402981990bea00ec2a6810c80771ed43d7802503320f0c195807900c605940b189651c1a36e405b8c6501ea00ea0ccc05b0301029e45380a68323370c006414982921edc0ea40ef8cea1da412880ee82cb1ea40128c8b002200b461c805b046211c40b781650f6e2f541da819117e2107410e9371061a1ebc647419180b608c402180250f5e323c3da8c8b00b608c43db8bd51872062c1d38b9b1b8632320c5c7b70a99059602d802502ca2eda07dc0f50029015e8118014804b001c46580250f5e0caa012c7b7000e018c0c58011005a30cc5e7805717d6086c1188025142640141a740578316001c0318bcf002200b46198423043608c423881910f6a03ec5d883b50f5e319402b840881f703ec4ab886c8323062c0038063035d062e00a8593002a00443da8687243e1b34a3995528303010c1184179978a2f9c5f9847100ad05ae02d824682d31b6400a40ad815a0052090c00d002903c69428014814316d4090404982d20052008c015000208c400880439166003a008c337002240dc24e4011802a028419b800d00220f0c1e483cf00921034078927d2516010a078c015001a0cdc05088a90f6a05dc00883c9079e0f0c024840d06121fac1c8820901e1012600883c3002a003403c81770f6a0f3c1e487b7066e028445480010462012424a801d02d646342b4830914aa012c0bc88c70c4105e635c86d5057e398c557862314be191c45884a282d7003403c84df000208c40b5913f0d721b3452a82bf155654f4458909924e62fb20bbc33701c900463da8337002a028445480111fda4a4c3ca80a1002a01247729369092a463a008c0a1002a0cdc45481770ec200420bbcfed2aa5004600a800d00f21edc19b80a11152000411880490eda1dac2a6816902ee12542418011227e1ae4a9e88b111424264637822d17d905de19b947108e5058e139807882b3073c23c84c282af00b4615414d828e17ba0a5c3371aea33e43b6876b0a0a042409fd395072104ee081833721b219142a78213219a0e447d5813f05ca058c7ab40c587820cbc82b80c505cd04de1298b471b76033a03bc2370a5601da097c76505f904a6909855a824b24f49098dd70f85042e3b4824d0e4612c47268dc101ae042c9db81fa824724f40bc893d0a2d044e2f5881482030ef4197838881ef123c49e86fb038603fa04cc2fb038a177400e407585360a5404c801d0afa3d9c03a407b890a01ea076c819028d03a64a480f70d4e52741b040e392aa019404b830b059e368206ac3bd065e12c427181bd036a06ea051c181033902766e48348811f014c775407f92760b6429c890680834734020405b80020052020c17b0e79003e3db8bc700822ea4047805b18021ed460187af18221ea4606800f180a018c60a800701c6302a007c7a9181a1ed460187b7178e1ebc608805b01d23004047800f00822ea433a84a700fa302c06a824b02523d3460a8a192bce1bd41a993310ed23f442a793e30995016e3da87af0202023c007809d181630440768c030f6e2f1c0208ba900b6028c60280630c163054607816d00fd03b6494891d182a48a460b405b801e023c04e8c0b18061edc5e3804117522f8c3988c050dee3044089928300b5027633d895b0f6a1ebc46b405b805a0124604400f8f5e304400780e900b624444948c170436302a007c09d001e3014031805a801f1ed4304809d0f5e304460180ed17c6044c3d48c0d001e302c03e89690f6e2f1c10e880f0ad610e421b80411752301c32c8add21f629b467f8d53155a440415688ce801f1ebc04e8c0301da044c3db8bc700822f8c60887a9181a2ea4022866b0bda06946a991010abe140c29b800f0cea) (ReplayFast.packedGroup 6 0xfd41fd88ed083610742138121028e254c3d9815d11d204ac0d086b90e7623f40a642c5804e069412387fd03320b6412382c50d720b9c5328a3f13e60bde17b82a9227634dc07342f78ee618240318141018e18446f181c505e31ee409542e79afa35bc47c83f5121a19b2162c12905c2018c8738a3f1afa35bc47c890d05890b663fe82c988e20996090824392a602ce47188e104ce345a013c247004e11c4090895307e20a1c14281a502521ff40cc82a901664f3c17040b388e204841b6880b0ffe04a409287fd00c6583c4fc82d91b9a080416489d313de04ac1218313075e0992013c2870fa20694405880902521ff40cc8027083610740908953055223a435c82d905c2018c6f18ef502560e4c19180b285c3078c09588fd01831ec4073402787de0b840a7818b140e25f44fb82a922b20d2c06080270ef50b860cc824705c20aa41a2960f06960e4c03180bb0046040c27780d7071a094c05c42e58252000409091452106018c0f1812a85c304a44f98d7d11f2243400082d90d7223a468b8015051e17542d182630d3e220400e42d993f63644873806303c644ec09588fd01cd0aa610e82a885970ebc03142c992a6195413388e0858b4c441fa42b18dea077c45488bd04431dac053810903a9025e4a98096832b1dcc0de82a7015235c43b981bd0152076c15387fd05620606123804b11ce1dcc0c08197057a0ae430e8221051e3a2c15a86770c8a46342a781948443091c2ea82c50d3e088400e86770c6e18d40d5880d04aa46443d9882d071a07340a442c584c6066215ec291282a005215cd0fd1e6251a41474181848e04840ab84710096239c20d86250c420ae400a814f033219dc03181810f660ed409542b98ada477a158c04b11ce106c13692eb0562018c15c819885771a346ff42b9809619dc8e2861d0a4203443b693e2856300040908247056211a40db82b3056b22c406542b39aea052c3b680ab0ed608c443a42b180f204a48058a1513ee2cec15442af833206946ba81b90ed61db4055850500390ab603c82ab82ca0aa63d9812a854f045405887ff0085029e3b6876b065e0f049ef84bb014d0a9608a8801016109ae135810d073a04aa053c761014d0a7e04f82f70bb5084e3448212853b20bc39b4219923e086203fc49900fd00d601a819885271c2c158406b80d6587200ac6b500290a463568014851f1ac400a415f82be0052144c6a500290a062c2801484f71b5400a42798dba0052139c6a9002905860b0801482cf059c00a426f8afe0052133c6db0029098e38c801484bf1c2400a425d8e0a005212bc70300290946369801484971b4400a42418d9e005211ec6cd002908de2c4801484631c5400a422d8af60052111c58b0029086e2c18014806345840184219909a09ea07fc48f01fd084e4a8873282b3201ca9d41058d0a041208cc92102b1044e49481128047008c08c4027804e0a9a106c06f080107ee3b581fa828b0cdc0a241bb877a06ea104c761096d081e494933483c70f2c0f14075853a01d20adc6e902b5024e27980928407007c09240b5927202d20ffc01f0255078e08180988273494409c81e283fb1acc00a41f78e22005204cc24d09760e3c45380d70a9e07ec04c864483eb1adc00a41e982061cdc088882f049208640f182f305f6229c06b84fb0ff5078e08183cb071902ae453876d04aa1dac08483908027037c0094001800202aa01ac001006900ce000803283bf000415c41db80021b220eac00103bd0026000800883a7000448d41cf800217f20e4c00119f9034e00080d2810b00040424141800205020e3c00124bd00860008020838b00041f340e1800203820dec001135d06e60009488836f00047ff41b5800241420d9c0011a9106be0008918835b00047fe41ab80023d620d2c0011f41067600082ba83330004869419180022c6a0c5c001249506060008da8808f00040234179800243920bac00112d505be00086f082db00045994165800247d20b1c0012065052600083ec825700045ee412980023242092c001161104860008c40823f00044b341158002328a086c001182503ee000895e81eb00044b140ef800232ba073c00118a9032e0008c76816f000435140a98002319a03cc00117f1018e0008bbe8087000464d403b80021f32017c0011922319c017865d0f623152017c001192232bc633805b095e258c58d802f0002016c12380150dea1af447a87b118aa00ec51f89b91ade2aac1d08f8d02ae27b45fc403b800239e4054402f8002319c35e84af10ba1ec462a802f11a62aac55789b914be39e439a8c9b0bc2208c08f80ca805f00042579051084627b40ab402d8002016c869402581060d241a086228027188431286731a65004602291fc801f00049b08c1302ea3102006c0011245001e222828d0e81000600a801100020cbc00388a8800300040c04007800e003400883d50ec21edc25b4007801a010c3d788b702d60034003807902da3172003c015000e1fa40178555062a319462f800d00220f5484e80f5022a318c4598801001e4384515832f0f522a1c6828aa6800f001c031812b0019004600680250f6e1ebc009807900c631945f5805b046200440168bcf00c21022009c7af001a00540b68079000200ec48690af0f5200bc2aa8af10d0e554c00988c880771edc3d7803a8163)) (q (ReplayFast.packedGroup 6 0x37c8339056821f04840078209021e04ac1da8063073e03741aa868d059a415c73e8298821f0e4c007820900b60bb473e94a9065e08ac06f810500e2056c087808304de0bbc15e811f2c6508ae1b286250a4e415a104c05b0411043e122810e8413003c197839304d6032c45482090096003c197839307ae0144115844920ae0bd4312836f23be14840848291071a09240fb42f5865e0d7c15e81c104de020a115c00f065e22a41c983650456239447380df09f2365430e8671023d0bb622c950e838309142ab838d04fa070417684a884d722c4123400f803e016c123801f001e09ac1eb82b484d709ac2e7812085cf0fc40ab41a7817e06e40d342d18096106c39588eb0dea1be4148828f05a2053c08f84531a2e1694312918d21aa0fdc60f42e38a3a0bd20aac6cb02aa2942168c8e111ca0b44148828f1a26545a170c23705210b7e02e80e7008602a401084351c8108ae115932b01050b660b082c91db20122164c2230ede1fca139c29524c601ec139875c858b510400e825f052109de11b806b04ed0ade42a839a853f1da4438829e85671fcc10d8070854f290c80b429f846e1fca144c161051d09de0ea8189846e097414841338312036c099426d84360a420dec05b008d04be02d819c80bb1ff40008117037a0a9c15280ef00ba02a4370812f04c31eb4095412f91ce09643b083b91eca341c87b812e830f092c473405d80b601740cc408d84960a4202ec1bd054e1eb4000805d0aa21c2c04686790c7902360958001022e06f415382a501de01742a8870b011a18243fe80e704960984281818700f209b4075810300c6011413b80c7010a0fca136c70b0c89061e0c3826d0c8909de1da83af02421e2403c426d82061824197826d0f1a4d341bf88e7065e415c9ab8523041e0422130c0e7025618243fe82df04221914075810300c60114042826104cb3d9403c4261875e031c8af405d837a0a9c08b805d0a9e035c0724111a8e2099202ec1bd0002045c15280ef04c2091c15380b10ffa1eb4095805d024209dc1978337022201e40ab8063200a10743cb8a1484ef06f407282a684cb57f41c5426185c64d9a12dc049051d076e12f81ce837b076c0de4243803a1a7c8c8423f82ca3bbc06041db8ffa076c589800084671dac10bc54f0a01076e000824b03790756120825100e106f63d381bc8393097c12e801c82ff0c7417c88a482fb17dc12e875a82e7092c136411780b6069202fc1ab02d501764aa80b2800300040b540078a5a365c4f54001800e000403c832f0355001e00380e50085000647587fd00ba0724000405d8686075400380430ec2045c05488eb0252045409287fd034a05cc0be86b90d7a168435f80ef00ba239c470887f1a0e00cc08f8d170a46017a0bec115000e010c08b81d511d606640d28173068604ac3b080a9025204943fe87a70f560a94058803f001a039c4018d07006603942a7817d0a060b7c11f8233059a239c144863d0c8a040c05b417d8bda19743068a451b063d045168a590c72225488085611de61cfc13086ff056e05f40bf914082e720140b941d5800e1eb4021415182a24b820e4c90d016606420aec16100e1045e0038043022e03bc3d382a4822f05743fe81c90886045a0e4c15d000e010c3fe804b0ec2239c68b852b0c4a0af413783b9034322cc0864195834a06641e38f0721b6076413b415d82ba03bc0038043009623ac3fe88e103171e9c08f41738f4e02c20aec2a5000e1e9c02141178096239a04dc2790135031608b80c482a3238c13392ea80bb017453f8820826f15cc14840cf890610440398f4909ca3f5c1ff409b84ce01c2004c44925ba376cac1836506d20efc16d400783b606643b981bd0012055c0ca860903b60a9c3fe8007013611a41598243036d001e1368331117a22a413c82670ed601c4024820d000e033c3f381f703a9026e3b982a7032a06f4004815703b604a43fe8079026e285452d82430002048404d86b90276018c836900a82930cdc3d9849504aa05241c4413b834a04ec0fb84950565026e094815100c63be437a90e70136009a0a8c2e1034904de09a87fd137227dc09b806304ca031c1d582171de904de4be87b101ce06940f18e5b025504d6094865d0181009e304812900c607540758ac480131dcc0ca811503b6091c15381bd1016202409487fd004e1bd40ef86ff0dfa04dc03c82c9001225f44dc89f705ee0692004c079022a04945038a7500120fd40d084270269002603c83ef0c1204a408a8125050a0a1c0ae8201028e05cc06484270316053c0a8828f03ea002413384ef00e2163ca9385cb0aa23a240e482ad228106861fd87dd029e15cc0fa41378c1202e60d28097865e0ac2013c7fd022a1dcc0de82a703b606540d2802700f2066404b87b3024218240008247029a0cbc1f781290ffa04ac04f80d300c60ed445488bd0ed604240ea81f704aa0e3409b86b911ce106c1ad8b930172284c0a7916a826f3be452d8a5914ae26e44d38d7d11f21f4430783fb0176096a04fc32f0782176c14f809f02063e5c09b414d865e11a423882d70bb604841de8da70c2a0402013c1a5048e009c1628199101620243ff81290ffa0b640a682e512a61ecc095821d0342299469b80c0834335bc1fa8de30836018c47486b905c1053642c8857024a27cc4fd8d6f14be) (ReplayFast.packedGroup 6 0x34206fc01f04e222cc0868199001e007c05480b1000604a409081250012047c0d7809702ae4514172806313ee44ec14580e681b720ac4708d5103361d8c3fa87f30586344c038409783e209e413392eb1fbd015e41587f50fe62c8c9b688cc80270024001811f00ad00260018271003e00fc0d7800900262aec7a0805d016204845358260802700240018271003e00fc02e80b10242047c0d7800f034a1eb4095830d111e2a444c28013017e055a009cdeb200a004a004c00304e2007c08a803f001e02a40588129024206bc021959301ce002455d8f412bda0bc2004c01f0162003c0548115000606bc0948271007e010cac980e7024222c40d280cb0012055c2388deb2276018c8a28013812e01e2004c01f000604a40588271022a22c406581af007e069400780a90086564c07383ef066e1ee40098009056223e205fd2e102a209e46e34003817e007c0ab801f000625441258835008604846ea8079083a003c05487b3047e04aa05fce390005001e19b81a68007001c3d58002811319e42a4808c8007001c001819901120692046c2570c790226044808d10e620ba046c089052e195a044c7690a9246444178cce806b05941784003800e000c0cc801f048e04840ab803f016201743dc812b15661bd4667402d89b621f2001c271000e000c1f787b90025006e00f805c80270d5c00f8121022a010c10c812a8007003c0038003033100260078469001206da001c449066205cc7d4801b05ba0d8c00981310005006e00d817280130cc4004401b859e55d4016400780360234415800f003e02a405882470242074c0cc808902ae1eb4238812b061a02fc03c841d200a0ea450a937113ee08448de88cd00c6001c33e8034811b007c1238121003606640468469036e11c406d8156811b066400f8043001e02a41238121003602340ab80df01f201e2087c15700f21074237812a81f310741258257051e053c92a8a0713ee420c915812b00c607a40d040df8332006c05fc24b005a095c05f88bd051e088c0af834c811b006c0468198817f092c05f802c811b095c04640db866e3fac57b8257005a0a3c10d815c811b092c3b480db0d32023206dc87310e200740b381fd04361f8497640c5869a0aca046c24b011a086c11192eb00e2096c0b081b0817f086ca3c40898ec620ac13b824b030e0b1410d92ea8037006c03bc01f0229006e138801b00ee08e40e9884d003e06ac090805d02ae1eb40958a6b15222614802826480ef003c11c801f00ba091c0548199038a010c01f877714ca29c403b92da8037066400d801f048e003c05480b1022a01740cc81c500861ddc5328a7109a201de2b9802d84ae023200dc2570496006c473828f080a0392004c5db0011006e1448dc68027527cac19276801f016c009800f03a608d40d7401380b6003c0d781d319be003c0d781d31b2a1b84007890d018a1442007c05b00ee006c007818b1b7d003e0168199003e091c03b8129001e01e4090801b0096004c3d38677023e018c47283ab030100b603b801b11fe047c3d3801b80b609c404481990ce6006c0258013035633e406b822305c5006e03b80bf0112066403b8673001e012c00d91c9005a188200dc68d0576188497580db003503460b08412817f012c07c80bf023d0226138810f0332003c03b86091196012c06886f50112058c00f8063024a048403c804302ae04a41d581d7083a2dbc50a8a1913ee297c73a8345043e037a044c04b238a022486a41339aea1db46ba814b0ed6125424b81092765043e03b8199001e012c068826303ee043c118801f055d043e02580f90536047c104882504364bb206fc73923260552068c0df051e0a4433b918d23be189205fc82511ce4bac05ac21b002a029616c81670e9901fe052834d032e0dea03bc00f0dc2045c03b80b51cae01fc350845509563e640388843032e18942928785033d01de05f821300ed02fe08b86e103322b2c338890b0c3a01dc65f80bf09ea007406b80d1049e517c179810f02661d84114820e821f045c0cc80770dc219c430e8cbf09ea035c05f90d90272041689d803a80ef0664007807681c318948ef801481bf4784148402da31a00b2052cfa9014903160cb818d013b00b431240778dc22b2c12b918d051d003e02d800f018a0382009c0130c41017e2f4833e805b005487e828e8037239408788e680270af415c861c801f007c02f8dc30096017c007801301ba0d5434491c520ae189c2d981a30331004e007805f0242018c009801b08b2116c082812100be003c0318013003600b403b8449159619c430e8089a3be0af203bd057089220ec295807705a6189200dc01b0086395c05881991cae091c08a8acb0ce2037c30e8503173604ac1769445044a0274038401b9cae091c01f80b100ba4a0434e812b01ce29ac54489dd1582084404492fa80273754007c05f001e029c7af400f8026018c0948121001e006c224816b0303055c20d80b1007e11c45c98a131422269c6be82d11bd5006e02d8013023e2392009c4f10026112482b88370f4e060402140138026032c278826a80271e9c02f832f11ce20e46ca80df00260da41b2801b0be107061978225038108263a69294821f365408f400f803e003a070c0e109e206ba062cdd503a5003e0078121021e031403183b5025654841179281079a))) (q (q (ReplayFast.packedGroup 6 0x1af403c87b31c2a04aa013c95d03da0eb414e40238d8a064a00bc4390d8e032472a401382c220a4052400380b6000c0cc81a5001f19f4081800b84ae18fa001c01f00c602a43d880e700f2010c3d9806702550006001805b034a0cbc07280030002016c0d29171065e03cc005801f004e000c02d81a5065e005c000805905b601d40ab8199048e05342298047001e0304013801f0086000c000805b034a0164108824700ba00fc50d88f8801f007c001805b0171002e001805b0002069407180588007007c01380b1002e04ac092800100f2003c3b980030c12048c0d28199048e06543b087ab0026018c0b180e70252011c0058d75075e17b4022805d022a00fc0ab888d006e2a2454389f714e639d421287d30126165419c4003803e02a40078079004e02c4000805b034a0664123804b2692040c0ab804f0252011c005805d022a00fc3d580e70cba43845448a87151e26e45398a5f0fa61f542b982870506039406b84ef0a9e08cc32285030dea18440018022809f005c000804d8f56023a025c01f015201e403180c7002e04ac1d7800f004e02c40cc8247009604a40a0800b00ba04543d580b701ce17b4870804515123d6c7ba81270abe03aca50404b8026003e00f800f00c6009c00b8001009624f40748087242602b41e3848f01fe078404a404b803e003c031804300f2009c0588017025606940cc8247009604a4023800b022a00fc160913b01cd012e0d2801f001e018c0cc801700023bac89d8052801f007c02580a900f2010c00b812b075e016c0cc8247034a087401380b1001e04a4023800b007e017408a82c11dfa286c0738a6514de3dcc25c8a7113fa1bd46ba87d5068a0b9c47c400f804e000407481a5001e0662025c01f00f2005c09580431bea0174032802700b6002c0cc402b93de47f200bc001002e02b40cc80e901b5009e00089530055005e3d987ad003e010c00080b1004e04a40258017034a091c023805902161ee401f821100ba01f4073404b810e0002013c01f0086000404381a502161ee400781e3004e017407380a900c6013403c403383ca1234275402b816620e46ca809b1ad1009e00089550055005e3d6801f048e002c01f8115008e04a40588043002e02a4ac987b901cd005e00f8043001609641238115007e01740238129016200040d5816f078a1ee40f180290132039c028807d0c6208445448a8704fa25f4539831f06361ddc3e98e7d0546140c2b982330c4a035c08487e7041d002e00080df00161d8c0d2804b002e44ec02b88710f3612c4283401780161d8c025882b0066153c11180272882147c0fb80968017037c00f8079034a005c00f812b008618a4082801f015208743e78047048e04a4058812500c605046fa80c7075e1cc477a90ef1022204c00589f913e627ec4fe86bf040204f40ab8cff1e8235f46c88a5f144a28cc3bd850d0a7e15dc02786ff0dfa1cb485a81ca809f013c47c81bf0bca1722027c8831db60ada00bc1a501be000400b804f0ed20ee401d854f0ce6056c0e886032061037e000810b0349036e00083c514c2021c12680f680cb019400040c1877a0cbc02f80c08097012c00087ad2312345c295821b03510356258811080d71d8c139823700d5017e02f80c5896207ba060c3bd065e017c25880d528e20b1a02fc76905b61c9c02f812c80eb000424181e6801700042218483158e0cdc7e18feb03ce0a6c03a816702c2012400e834d00e21dbc3f985dd001501fe0fb807e8157088c0fa407f85c20a3c0b3801c804f088c10b401388420002007c67112162b2c370800105420a4c258801d04aa0404283800f02b6356c13a8fa92475003e0008293096219c4485801d04aa141c08086e10c3a2b2c4aa807f11c1002614986711ee60ba2000c05b0002002400781a502361d8c41280d70592088c43187f90652226c6a8400f80020024007801f024202a402181a5004e01e4155801302ae107406087b31dde04aa013c0011b860692009c825014a004c13380b4802717fc19b92eb0826105c24b8295003a01c411b827901e1000600487a70001000e35d820a8003003c00f80a90012000c09a801f00860024001800f000202a41238121035606640098079015626dc509802703c604ec0958ded02ad009e03c81290242018c0138b6f03ee05240ab40ab808602a44e180be814f04ac3dc80208027010c054801301560cbc45e88a90462098c3b580a708ca04240318d9302561ec407381c5016e39043208a6d0a6e354c8cd40bf8f62390407340ab865e004c45480ab03ed025e05b863c802722f419782211151002e133826c8013031400f80b1000604a40908009023e09c4009800b00f21eac3d680e7025618e45488985017e40140ab401381be2ae44fb801f0026010c00780a90006002408f8199012e01e4090827102ae11c417281a4818b0024001811f1096036c06240df803e002406280b10242000c08f827101be37ac07c40df8026002400f80430006048408f8271035e003c06f8003003e09c40908009023e11c407cc09702ad037e09481df015206ac04b807902ae451403181e32276043c07340c5803e010c00980c500f20346090811702ca0eac095806303c60662062c271003e01e44788009003e02c4138876910a6212c09088b3021a037c234847102ae0cdc34c80c5089a) (ReplayFast.packedGroup 6 0xbc0888019045a3cf2017c1d901990096001885d0ed219c41498183121620a4121854f283a009200bc003077a0cbc009829f018900566e180028027000c1de832f053e12c40dd810128e204443f58253003a00f40e180aa802325740f281da8013000c4ae83bd00da07ac128801902fa12c2003cf5f000500164ae80030ce2060c48580050962122c3858b0d0a960df436f82271b1100160018081077a19c40c18101003201bc050837d02fe20ba001c05b003e01e400480d1003e05ac47581990356007c00187ad0256014c003801f016200240908079002a001445c4003800e007c0588015001206d4090807900d2000c00980430ce2203c58c92d7155602ec4be87770a06011a004c01701d2066400b8009022e007c017804d0f5a0042017c007003e091c0048117002e0e4c03c80030ce20a4c48584b10222007419b825502ae141c030401780b6066400f8247002e04a400381bd0012045c0588079002a12bc3d6812b00820ebc3d59349032a039c0ab80a90bda1974002840b0d7a29645438aab23761cfc85a89b90dfe1bf49d68184802f016c0cc801f048e005400380b10086203c0018129037a002408b8079002e039c2f68195008204ac014810b02ae00fc3c940178012045c00f87b922760046020812a8013016c00f8079002a001c1238067002206640d2802f0f5a013409580630012013c05480c700620a9408a803f25ae106c241833700c60054044825701ce021401a8747008a26dc0b3812701d604fa004c01f002206640d2802f009a018c3d6812b0e56001c03380b100f2049400a84af02ae00144db80090152005c06381f3038e1b1440b8089028e039c04289c7008a077402a4009802206640d2802f009a0022017c1a5033200440038067003e091c0588079002a000c02181950ce20a4c407890b096200740308157005204ac10e8efd0ad6299467f841b14e22ab446786b9005e09fc14d92d30229018612a80430162005403081f902562aac08583c50636494c4be95390229013e11e8671001226cc03a4011800e019c00f80b100f200440d2804f00a705dc0ab404f833206943d68129002a00142148a59009e02a435e80fd03e6018c05d83c702061eac07380530bda19747f28142809f00540028a8714b228a43d6812b0ee604a412381250c1206543d5806302c6039c02785ed008a05c485a806b02260242035c8f110a60812004c257000e08f40049296809b1eb40264031822e120c19b803103aa090411d806a8063095c147816100fe09b40c4803080eb1d3c8e24041a78e0b2c03c4007800e010400f82ac8083016c3d3801f000e1ecc0ff8079075e018c0ca8002806b36bc53988cf0fa61ae409b4031888201c41468144800f1e9c003400b82d209ec038400780b6007c0218079024a0054009872b000618240cc81a5048e002c09081b500b2001c0ab800508e2284c26187b3025608746f68307062e2064051400b8026002c0cc4007866e0a4c00381b925d20442017c415231a4a5a015c4831e2d002e4ae80030ce208f412b8089011a00d4005401380b6004600f812900f2010c00a81250006091c0328011024206d400980b1101e2c6416a8aab155e2ac409589f714be261408c81a503324b5c1a281e30176087c03181d72016030c47a847702f6010482986470d721882009c0110096007c03280790f6604840218015025600dc2e140118332007c00a8043002202c4407805700ca091c09480790026055c015812b043a15ac20d81a109060cdc9a4874708223f1c01c84e88057010c09480650026055c01481a480270054058880f048e00149418a870256069408587b9007e18c4073401180ca007c123812900f2010c00a81250026017408a8cc3005606941548f6f0ad629bc67f8439023a2ab4175815313e21ec4073887f095e007c3d9934902560044031402b80ca007c03c8043002a055c214802e8027000c009801f00861ec40328079002a055c214802b005f0aa42b5402b803e005403c8157000a276c0738003008621fc25780650252206c3d9812b043a0654031803100550006000802e80d300040d9406780020672032c00103210036000800c80b300040b64057800203ea025c00101e9005600080ee80270054009807b0462012a018c00101de01e40ab8429024a013c02b88d1038e15ac55580bd043e25f40184057903603b2027c4290d86030c72a4015809e004c220875d08260a5419e8071044605a400a404f84f6209c05a404b846e07d2023c23d0c4d00ae022802a806f1ff426f876910ba1fd43f987b11dc6529405740358eaa24c43ac854f0bf607ac297923b0c4d000e000801f01de010c03c80030162203c01a8175015204a435e8047119d00d6000801f01de000c01a819d01d205e201ac04b00b6000401b8034808f2aac4be8046806b000400f804301de000c058880f00f2048401a8b190042473a025c001000604bc02d8001003e010c07780030162203c0548079009604840da8b190ad62aac4be89f70eee01a41a3404b800200de00f804300f2000c0588037155625f4077880f008f010c77e80a70eed00de12381a5000203bc40781f911a2055c20d8483066e00dc4b6841114ca045413f8a7125a500de00080ef005225b409592b50229000e001801f01521ec40108043000204a4073865d01de)) (q (ReplayFast.packedGroup 5 0xeca499459050a09641344013800a007c0008003001e0034030803d046200c408180630aa218f43238043048e00fc03380890252085410386bd1e462182008c00d001e000c00f8001000a010c0ab8247007e019c008812106ee2ab40cc8f412bda04ac03587b9005a00ba008c199000a007c0008003001e0034030804300a2091c01f8067004e00f409482311ee6039c2f6922f00de2a1a007c00500ed002e00d800580b60012004c01f037201aa002c0150349000e1ab80018f4e016c0cc805b034a007c006820300060004044802101ce002406980630e56016c00280590242091c02180a910fe005402e87b302560ed40228e41004629b467f83731aa62ab48a885bd1eba063a004c05b0332007c000805b048e003c0d04001801a007c00281210006000402d8059015204a435e82bf155625f402e80bf0085001602d81a5003e000c030800b12ba0024002807f01960044019801d0f620b7c35c80188017007c006805b048e010c00180a90252019435e87b101ce008432e800b02b2045400987fd054d002e006801f00061ec4010805b00ca04a40308051008602a43d98159022a005c414805f00a6015402740038f4e016c0d28003000f0054041807b000e01f43b5827b02d2012403a80708007007c12381ab0332007c0218003006a1ec402c812102ae0094338805d0016140c11e861c8007007c0068157048e000c03181290f6604ac01a812100960ed401b8b8e806b069400f87b3048e0ad4030803d0116219c2a88ed300da37bc03c8231006a0a0430b81fc8007016c0268041000501360d2804d0f6602040cc404d80b60652005d58b0019001e003807b00fa1dac024809c80070134041800300f61dac024807500160382041c04d1151000e07980028103027c001407f8102000a03ec1cd000501ee45e800280f3020c0014075841a000a037cd05000501b687f800280d70b5c0014069888e000a030c3bd00050156228800280a703640014051865e000a027c36b000501361988002808f10f400140418006037434694a90c4605a413d851d00e222ac1138049041900ee044803a804f0a4c01e400580060cbc01380050f6600f443385510e161e9c7698553006100f6001832f01a900763a6882911490046001803d00120cbc4ae831d064207240ea8071039e004426e801d045a07f4ac18364807b000c040895d03da0eb40e4875b048207549ba8321020d00d61188fc0805f000c1df824d1c42078c0fd80510382042200cc019005d00c600183bd065e0e346d38645091a3d5a017c003065e0ef404081ad04be09742b240198006095c4ae832f077a02043ad81e50d3e) (q (ReplayFast.packedGroup 3 0x43b08d75001500060cc801f0016001c0548011024200040958009046204ca000c001000a000c006800f003e010c123803f00ce57b45cd8a87038a36bc044820702510046002800100c2002c0398253090601a4023802900a2001c0158747019e00e416d804900ae4aec95c804e80170144072800500160034000800f0006007c0ab8247007e019c02180110332004c090847106ee108c55286691afa35bc2b983f71bd6053c37a81f48027001400f800b00020034001800f0406018425780a90086091c01f8067007a08c42a880310c7a040c00980e7016e0084734802321f2299467f89c30d8e29c45568a870faa) (ReplayFast.packedGroup 0 0x5b034a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474030 : (runProg 6 (evenMask 217) (s2474030,get4 s2474030 0) p2474030).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z968 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1332 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1342 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1603 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  intro h45 h58 h59 h105 h115 h116 h122 h125
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u51 := (R u115 Z2594 115)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2474030 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2755,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z826 65),Z3575,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1457,Z4064,Z1457,Z1457⟩,Z2060⟩,⟨⟨(R u71 Z303 71),Z2861,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1006,Z3820,Z1006,Z1006⟩,⟨Z1560,(R Z4135 u45 45),Z1560,Z1560⟩,Z2258⟩,⟨⟨Z507,Z3257,Z507,Z507⟩,⟨Z1168,Z3929,Z1168,Z1168⟩,(R Z1687 u105 105),(R Z2408 u45 45)⟩,⟨⟨(R u6 Z648 6),Z3335,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1359,Z3995,Z1359,Z1359⟩,Z1884,(R u116 Z2568 116)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2779,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z866,Z3641,Z866,Z866⟩,⟨Z1484,(R Z4081 u45 45),Z1484,Z1484⟩,(R (R Z2166 u105 105) u122 122)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u116 Z2902 116),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1053 u69 69),Z3866,(R Z1053 u69 69),(R Z1053 u69 69)⟩,⟨Z1579,Z4158,Z1579,Z1579⟩,Z2274⟩,⟨⟨Z544,Z3274,Z544,Z544⟩,⟨Z1204,Z3945,Z1204,Z1204⟩,Z1724,Z2427⟩,⟨⟨(R u7 Z688 7),Z3388,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1382,Z4013,Z1382,Z1382⟩,(R u6 Z1925 6),(R u115 Z2636 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2801,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z923 u51 51),Z3708,(R Z923 u51 51),(R Z923 u51 51)⟩,⟨Z1510,Z4099,Z1510,Z1510⟩,(R (R Z2220 u105 105) u123 123)⟩,⟨⟨Z431,(R u116 Z3095 116),Z431,Z431⟩,⟨(R u70 Z1089 70),Z3895,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1609,Z2343⟩,⟨⟨Z573,Z3296,Z573,Z573⟩,⟨Z1263,(R Z3961 u45 45),Z1263,Z1263⟩,Z1774,Z2462⟩,⟨⟨(R u71 Z729 71),Z3441,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1404,Z4030,Z1404,Z1404⟩,(R u7 Z1968 7),(R u116 Z2688 116)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2835,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z968,Z3763,Z968,Z968⟩,⟨Z1530,Z4116,Z1530,Z1530⟩,Z2236⟩,⟨⟨Z468,(R (R Z3205 u122 122) u125 125),Z468,Z468⟩,⟨(R u7 Z1126 7),Z3911,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1630,Z2367⟩,⟨⟨Z616,Z3312,Z616,Z616⟩,⟨Z1316,Z3979,Z1316,Z1316⟩,(R Z1825 u52 52),(R u121 (R u115 Z2516 115) 121)⟩,⟨⟨Z771,Z3514,Z771,Z771⟩,⟨Z1420,Z4047,Z1420,Z1420⟩,Z2011,Z2729⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2759,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z834 65),Z3596,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1465,(R Z4068 u45 45),Z1465,Z1465⟩,Z2117⟩,⟨⟨(R u71 Z311 71),Z2869,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1025 u5 5),Z3828,(R Z1025 u5 5),(R Z1025 u5 5)⟩,⟨Z1564,(R Z4139 u45 45),Z1564,Z1564⟩,Z2262⟩,⟨⟨Z516,(R Z3262 u123 123),Z516,Z516⟩,⟨Z1176,Z3933,Z1176,Z1176⟩,Z1698,Z2412⟩,⟨⟨(R u70 Z661 70),Z3352,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1370 u123 123),Z3999,(R Z1370 u123 123),(R Z1370 u123 123)⟩,Z1892,(R u116 Z2579 116)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2783,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z878,Z3653,Z878,Z878⟩,⟨Z1488,Z4086,Z1488,Z1488⟩,Z2170⟩,⟨⟨(R u1 Z379 1),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1057,Z3875,Z1057,Z1057⟩,⟨Z1584,Z4162,Z1584,Z1584⟩,Z2311⟩,⟨⟨Z552,Z3278,Z552,Z552⟩,⟨Z1213,Z3949,Z1213,Z1213⟩,Z1733,Z2434⟩,⟨⟨(R u7 Z697 7),Z3412,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1386,Z4017,Z1386,Z1386⟩,(R u70 Z1941 70),(R u116 (R u115 Z2675 115) 116)⟩⟩,⟨⟨⟨Z163,Z2805,Z163,Z163⟩,⟨Z929,Z3715,Z929,Z929⟩,⟨Z1514,Z4103,Z1514,Z1514⟩,Z2224⟩,⟨⟨Z440,(R (R Z3101 u122 122) u123 123),Z440,Z440⟩,⟨(R u70 Z1097 70),Z3899,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1613,(R Z2351 u45 45)⟩,⟨⟨Z577,Z3300,Z577,Z577⟩,⟨(R (R Z1293 u25 25) u58 58),Z3965,(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,(R u115 Z1780 115),Z2467⟩,⟨⟨Z739,Z3472,Z739,Z739⟩,⟨Z1408,Z4034,Z1408,Z1408⟩,Z1979,(R u116 Z2692 116)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u115 Z2839 115),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z976 u52 52),Z3778,(R Z976 u52 52),(R Z976 u52 52)⟩,⟨Z1534,Z4121,Z1534,Z1534⟩,Z2240⟩,⟨⟨Z473,(R Z3210 u122 122),Z473,Z473⟩,⟨(R u71 Z1139 71),Z3915,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1637,Z2372⟩,⟨⟨Z625,Z3316,Z625,Z625⟩,⟨(R Z1320 u122 122),Z3983,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u116 Z1835 116),(R u121 (R u115 Z2525 115) 121)⟩,⟨⟨Z778,Z3524,Z778,Z778⟩,⟨Z1425,Z4051,Z1425,Z1425⟩,Z2023,Z2736⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2765,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z845,Z3614,Z845,Z845⟩,⟨(R Z1476 u125 125),Z4073,(R Z1476 u125 125),(R Z1476 u125 125)⟩,(R (R Z2141 u41 41) u58 58)⟩,⟨⟨Z315,(R Z2882 u52 52),Z315,Z315⟩,⟨Z1035,Z3832,Z1035,Z1035⟩,⟨Z1569,Z4144,Z1569,Z1569⟩,Z2266⟩,⟨⟨Z525,Z3266,Z525,Z525⟩,⟨Z1186,Z3937,Z1186,Z1186⟩,Z1705,Z2416⟩,⟨⟨(R u70 Z670 70),Z3375,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1374 u123 123),Z4005,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R Z1902 u69 69),(R Z2592 u122 122)⟩⟩,⟨⟨⟨Z88,Z2787,Z88,Z88⟩,⟨Z889,Z3660,Z889,Z889⟩,⟨Z1493,Z4090,Z1493,Z1493⟩,(R u59 Z2190 59)⟩,⟨⟨(R u65 Z402 65),(R u59 (R u57 Z3011 57) 59),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1069 6),Z3879,(R u6 Z1069 6),(R u6 Z1069 6)⟩,⟨Z1589,Z4166,Z1589,Z1589⟩,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z556,Z3282,Z556,Z556⟩,⟨(R u121 Z1249 121),Z3953,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1743,Z2450⟩,⟨⟨(R u7 Z706 7),Z3424,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1390,Z4021,Z1390,Z1390⟩,(R u70 Z1949 70),(R u116 (R u115 Z2679 115) 116)⟩⟩,⟨⟨⟨Z189,Z2810,Z189,Z189⟩,⟨(R u115 Z937 115),Z3746,(R u115 Z937 115),(R u115 Z937 115)⟩,⟨Z1519,Z4108,Z1519,Z1519⟩,Z2228⟩,⟨⟨Z451,(R (R Z3180 u58 58) u61 61),Z451,Z451⟩,⟨(R u70 Z1103 70),Z3903,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1619,Z2358⟩,⟨⟨Z586,Z3304,Z586,Z586⟩,⟨Z1298,Z3971,Z1298,Z1298⟩,(R u115 Z1789 115),Z2477⟩,⟨⟨Z751,Z3498,Z751,Z751⟩,⟨Z1412,Z4038,Z1412,Z1412⟩,(R u71 Z1994 71),Z2704⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u115 Z2844 115),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u116 Z986 116),Z3801,(R u116 Z986 116),(R u116 Z986 116)⟩,⟨Z1538,Z4125,Z1538,Z1538⟩,Z2250⟩,⟨⟨Z481,(R u59 Z3228 59),Z481,Z481⟩,⟨(R u71 Z1148 71),Z3919,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u1 Z1644 1),Z2380⟩,⟨⟨(R Z632 u69 69),Z3320,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1339,Z3987,Z1339,Z1339⟩,Z1847,(R u121 Z2532 121)⟩,⟨⟨Z787,Z3550,Z787,Z787⟩,⟨Z1430,Z4055,Z1430,Z1430⟩,Z2035,Z2745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2770,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z856,Z3618,Z856,Z856⟩,⟨(R Z1480 u125 125),Z4077,(R Z1480 u125 125),(R Z1480 u125 125)⟩,Z2158⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u116 Z2886 116),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1043,Z3861,Z1043,Z1043⟩,⟨Z1573,Z4149,Z1573,Z1573⟩,Z2270⟩,⟨⟨Z533,Z3270,Z533,Z533⟩,⟨Z1193,Z3941,Z1193,Z1193⟩,Z1718,Z2421⟩,⟨⟨(R u70 Z677 70),Z3382,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1378,Z4009,Z1378,Z1378⟩,(R u6 Z1918 6),(R u116 (R u115 Z2626 115) 116)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2794,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z896,Z3688,Z896,Z896⟩,⟨Z1500,Z4094,Z1500,Z1500⟩,Z2205⟩,⟨⟨(R Z417 u105 105),(R u59 Z3058 59),(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u6 Z1076 6),Z3883,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1603,Z2329⟩,⟨⟨Z564,Z3292,Z564,Z564⟩,⟨(R u121 Z1257 121),Z3957,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1748,Z2458⟩,⟨⟨(R u71 Z721 71),Z3434,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1394,Z4025,Z1394,Z1394⟩,Z1958,(R u116 (R u115 Z2683 115) 116)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2821,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z951,Z3759,Z951,Z951⟩,⟨Z1525,Z4112,Z1525,Z1525⟩,Z2232⟩,⟨⟨Z459,Z3198,Z459,Z459⟩,⟨(R u7 Z1116 7),Z3907,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1625,Z2362⟩,⟨⟨Z609,Z3308,Z609,Z609⟩,⟨Z1306,Z3975,Z1306,Z1306⟩,(R Z1820 u52 52),Z2484⟩,⟨⟨Z760,Z3505,Z760,Z760⟩,⟨Z1416,Z4043,Z1416,Z1416⟩,(R u71 Z2002 71),(R Z2724 u61 61)⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u115 Z2849 115),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u116 Z993 116),Z3808,(R u116 Z993 116),(R u116 Z993 116)⟩,⟨Z1544,Z4130,Z1544,Z1544⟩,Z2254⟩,⟨⟨Z500,(R Z3235 u61 61),Z500,Z500⟩,⟨(R u71 Z1155 71),Z3923,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u65 Z1676 65),Z2388⟩,⟨⟨(R u6 Z641 6),Z3324,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1350,Z3991,Z1350,Z1350⟩,Z1879,(R (R (R Z2563 u49 49) u52 52) u58 58)⟩,⟨⟨(R u1 Z798 1),Z3568,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨(R (R Z1453 u25 25) u61 61),Z4060,(R (R Z1453 u25 25) u61 61),(R (R Z1453 u25 25) u61 61)⟩,Z2049,(R Z2751 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2756,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z828 65),Z3589,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1459,Z4065,Z1459,Z1459⟩,Z2061⟩,⟨⟨(R u71 Z308 71),Z2862,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1013,Z3823,Z1013,Z1013⟩,⟨Z1561,(R Z4136 u45 45),Z1561,Z1561⟩,Z2259⟩,⟨⟨Z510,(R (R Z3258 u123 123) u125 125),Z510,Z510⟩,⟨Z1170,Z3930,Z1170,Z1170⟩,Z1693,Z2409⟩,⟨⟨(R u6 Z650 6),Z3337,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1360,Z3996,Z1360,Z1360⟩,Z1886,(R u116 Z2570 116)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2780,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z868,Z3642,Z868,Z868⟩,⟨Z1485,Z4082,Z1485,Z1485⟩,(R (R Z2167 u105 105) u122 122)⟩,⟨⟨Z368,(R u116 Z2903 116),Z368,Z368⟩,⟨(R Z1054 u69 69),Z3868,(R Z1054 u69 69),(R Z1054 u69 69)⟩,⟨Z1581,Z4159,Z1581,Z1581⟩,Z2275⟩,⟨⟨Z548,Z3275,Z548,Z548⟩,⟨Z1207,Z3946,Z1207,Z1207⟩,Z1725,Z2430⟩,⟨⟨(R u7 Z691 7),Z3390,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1383,Z4014,Z1383,Z1383⟩,(R u70 Z1935 70),(R u115 Z2639 115)⟩⟩,⟨⟨⟨Z141,Z2802,Z141,Z141⟩,⟨(R Z924 u51 51),Z3710,(R Z924 u51 51),(R Z924 u51 51)⟩,⟨Z1511,Z4100,Z1511,Z1511⟩,(R Z2221 u123 123)⟩,⟨⟨Z433,(R u116 Z3096 116),Z433,Z433⟩,⟨(R u70 Z1091 70),Z3896,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1610,Z2345⟩,⟨⟨Z574,Z3297,Z574,Z574⟩,⟨Z1269,(R Z3962 u45 45),Z1269,Z1269⟩,(R u115 Z1775 115),Z2463⟩,⟨⟨(R u71 Z730 71),Z3443,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1405,Z4031,Z1405,Z1405⟩,(R u7 Z1976 7),(R u116 Z2689 116)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2836,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z972,Z3764,Z972,Z972⟩,⟨Z1531,Z4118,Z1531,Z1531⟩,Z2237⟩,⟨⟨Z469,(R (R Z3206 u122 122) u125 125),Z469,Z469⟩,⟨(R u7 Z1127 7),Z3912,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1634,Z2368⟩,⟨⟨Z618,Z3313,Z618,Z618⟩,⟨(R Z1317 u122 122),Z3980,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z1827,(R u121 Z2519 121)⟩,⟨⟨Z772,Z3515,Z772,Z772⟩,⟨Z1421,Z4048,Z1421,Z1421⟩,Z2016,Z2730⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2760,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z835 65),Z3603,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1466,Z4069,Z1466,Z1466⟩,Z2135⟩,⟨⟨(R u71 Z312 71),Z2875,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1027 u5 5),Z3829,(R Z1027 u5 5),(R Z1027 u5 5)⟩,⟨Z1565,Z4140,Z1565,Z1565⟩,Z2263⟩,⟨⟨Z519,(R (R Z3263 u123 123) u125 125),Z519,Z519⟩,⟨Z1178,Z3934,Z1178,Z1178⟩,Z1699,Z2413⟩,⟨⟨(R u70 Z664 70),Z3353,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1371 u123 123),Z4000,(R Z1371 u123 123),(R Z1371 u123 123)⟩,Z1895,(R u116 Z2580 116)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2784,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z880,Z3654,Z880,Z880⟩,⟨Z1490,Z4087,Z1490,Z1490⟩,(R u59 Z2180 59)⟩,⟨⟨(R (R Z391 u25 25) u41 41),(R u59 (R u57 Z3000 57) 59),(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R u6 Z1060 6),Z3876,(R u6 Z1060 6),(R u6 Z1060 6)⟩,⟨Z1585,Z4163,Z1585,Z1585⟩,Z2317⟩,⟨⟨Z553,Z3279,Z553,Z553⟩,⟨Z1214,Z3950,Z1214,Z1214⟩,Z1736,Z2435⟩,⟨⟨(R u7 Z701 7),Z3415,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1387,Z4018,Z1387,Z1387⟩,(R u70 Z1944 70),(R u116 (R u115 Z2676 115) 116)⟩⟩,⟨⟨⟨Z164,Z2806,Z164,Z164⟩,⟨(R u115 Z931 115),Z3716,(R u115 Z931 115),(R u115 Z931 115)⟩,⟨Z1516,(R Z4104 u45 45),Z1516,Z1516⟩,Z2225⟩,⟨⟨Z443,Z3158,Z443,Z443⟩,⟨(R u70 Z1099 70),Z3900,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1614,(R Z2354 u45 45)⟩,⟨⟨Z578,Z3301,Z578,Z578⟩,⟨(R (R Z1294 u25 25) u58 58),Z3966,(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,Z1783,Z2468⟩,⟨⟨Z745,Z3479,Z745,Z745⟩,⟨Z1409,Z4035,Z1409,Z1409⟩,(R u71 Z1988 71),(R u116 Z2693 116)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2840,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z977 u52 52),Z3780,(R Z977 u52 52),(R Z977 u52 52)⟩,⟨Z1535,Z4122,Z1535,Z1535⟩,Z2241⟩,⟨⟨Z474,Z3211,Z474,Z474⟩,⟨(R u71 Z1142 71),Z3916,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1638,Z2374⟩,⟨⟨(R Z627 u69 69),Z3317,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1321 u122 122),Z3984,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u116 Z1837 116),(R u121 (R u115 Z2528 115) 121)⟩,⟨⟨Z781,Z3531,Z781,Z781⟩,⟨Z1426,Z4052,Z1426,Z1426⟩,Z2025,Z2738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2766,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z847,Z3615,Z847,Z847⟩,⟨(R Z1477 u125 125),Z4074,(R Z1477 u125 125),(R Z1477 u125 125)⟩,(R Z2143 u58 58)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z2883,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1037,Z3854,Z1037,Z1037⟩,⟨Z1570,Z4145,Z1570,Z1570⟩,Z2267⟩,⟨⟨Z526,Z3267,Z526,Z526⟩,⟨Z1187,Z3938,Z1187,Z1187⟩,Z1707,Z2418⟩,⟨⟨(R u70 Z673 70),Z3376,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1375,Z4006,Z1375,Z1375⟩,Z1905,(R u116 (R u115 Z2621 115) 116)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2788,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z892,Z3661,Z892,Z892⟩,⟨Z1494,Z4091,Z1494,Z1494⟩,(R Z2192 u41 41)⟩,⟨⟨(R u65 Z405 65),(R u59 (R u57 Z3012 57) 59),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1071 6),Z3880,(R u6 Z1071 6),(R u6 Z1071 6)⟩,⟨Z1595,Z4167,Z1595,Z1595⟩,(R Z2326 u125 125)⟩,⟨⟨Z557,Z3283,Z557,Z557⟩,⟨(R u121 Z1251 121),Z3954,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1744,Z2455⟩,⟨⟨(R u71 Z714 71),Z3425,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1391,Z4022,Z1391,Z1391⟩,(R u70 Z1950 70),(R u116 (R u115 Z2680 115) 116)⟩⟩,⟨⟨⟨Z190,Z2814,Z190,Z190⟩,⟨(R u115 Z939 115),Z3756,(R u115 Z939 115),(R u115 Z939 115)⟩,⟨Z1520,Z4109,Z1520,Z1520⟩,Z2229⟩,⟨⟨Z453,(R (R Z3181 u58 58) u61 61),Z453,Z453⟩,⟨Z1105,Z3904,Z1105,Z1105⟩,Z1620,Z2359⟩,⟨⟨Z592,Z3305,Z592,Z592⟩,⟨Z1300,Z3972,Z1300,Z1300⟩,Z1794,Z2480⟩,⟨⟨Z752,Z3500,Z752,Z752⟩,⟨Z1413,(R Z4039 u45 45),Z1413,Z1413⟩,(R u71 Z1997 71),(R (R Z2721 u49 49) u61 61)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u115 Z2845 115),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u116 Z987 116),Z3803,(R u116 Z987 116),(R u116 Z987 116)⟩,⟨Z1539,Z4127,Z1539,Z1539⟩,Z2251⟩,⟨⟨Z484,(R u59 Z3229 59),Z484,Z484⟩,⟨(R u71 Z1150 71),Z3920,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u1 Z1647 1),Z2381⟩,⟨⟨Z633,Z3321,Z633,Z633⟩,⟨(R u59 Z1342 59),Z3988,(R u59 Z1342 59),(R u59 Z1342 59)⟩,Z1852,Z2541⟩,⟨⟨Z789,Z3563,Z789,Z789⟩,⟨(R Z1449 u25 25),Z4056,(R Z1449 u25 25),(R Z1449 u25 25)⟩,Z2039,(R Z2747 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2771,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z858,Z3619,Z858,Z858⟩,⟨Z1481,Z4078,Z1481,Z1481⟩,Z2161⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u116 Z2890 116),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1045,Z3862,Z1045,Z1045⟩,⟨Z1575,Z4150,Z1575,Z1575⟩,Z2271⟩,⟨⟨Z534,Z3271,Z534,Z534⟩,⟨Z1194,Z3942,Z1194,Z1194⟩,Z1720,Z2422⟩,⟨⟨(R u70 Z679 70),Z3384,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1379,Z4010,Z1379,Z1379⟩,(R u6 Z1920 6),(R u116 (R u115 Z2627 115) 116)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2796,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z897,Z3690,Z897,Z897⟩,⟨Z1505,Z4095,Z1505,Z1505⟩,Z2214⟩,⟨⟨Z421,(R u59 Z3059 59),Z421,Z421⟩,⟨(R u6 Z1077 6),Z3884,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1604,Z2340⟩,⟨⟨Z565,Z3293,Z565,Z565⟩,⟨(R u121 Z1258 121),Z3958,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1751,Z2459⟩,⟨⟨(R u71 Z723 71),Z3436,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1395,Z4027,Z1395,Z1395⟩,(R u7 Z1962 7),(R u116 Z2684 116)⟩⟩,⟨⟨⟨(R u6 Z258 6),(R Z2832 u51 51),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z952,Z3760,Z952,Z952⟩,⟨Z1526,Z4113,Z1526,Z1526⟩,Z2233⟩,⟨⟨Z460,Z3199,Z460,Z460⟩,⟨(R u7 Z1120 7),Z3908,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1626,Z2363⟩,⟨⟨Z610,Z3309,Z610,Z610⟩,⟨Z1307,Z3976,Z1307,Z1307⟩,Z1821,Z2485⟩,⟨⟨Z761,Z3509,Z761,Z761⟩,⟨Z1417,Z4044,Z1417,Z1417⟩,(R u71 Z2003 71),(R (R Z2725 u49 49) u61 61)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u115 Z2850 115),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u116 Z995 116),Z3809,(R u116 Z995 116),(R u116 Z995 116)⟩,⟨Z1547,Z4131,Z1547,Z1547⟩,Z2255⟩,⟨⟨Z503,Z3245,Z503,Z503⟩,⟨(R u71 Z1156 71),Z3924,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u65 Z1679 65),Z2389⟩,⟨⟨(R u6 Z642 6),Z3328,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1351,Z3992,Z1351,Z1351⟩,Z1880,(R (R (R Z2565 u49 49) u52 52) u58 58)⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3569,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,⟨(R (R Z1454 u25 25) u61 61),Z4061,(R (R Z1454 u25 25) u61 61),(R (R Z1454 u25 25) u61 61)⟩,Z2051,(R Z2752 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2757,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z830 65),Z3591,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1460,Z4066,Z1460,Z1460⟩,Z2062⟩,⟨⟨(R u71 Z309 71),Z2863,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1019,Z3826,Z1019,Z1019⟩,⟨Z1562,(R Z4137 u45 45),Z1562,Z1562⟩,Z2260⟩,⟨⟨Z512,(R (R Z3259 u123 123) u125 125),Z512,Z512⟩,⟨Z1172,Z3931,Z1172,Z1172⟩,Z1695,Z2410⟩,⟨⟨(R u6 Z651 6),Z3339,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1362,(R Z3997 u45 45),Z1362,Z1362⟩,Z1889,Z2573⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2781,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z873,Z3644,Z873,Z873⟩,⟨Z1486,Z4083,Z1486,Z1486⟩,(R (R Z2168 u105 105) u122 122)⟩,⟨⟨(R u1 Z370 1),Z2909,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1055 u69 69),Z3873,(R Z1055 u69 69),(R Z1055 u69 69)⟩,⟨Z1582,Z4160,Z1582,Z1582⟩,Z2304⟩,⟨⟨Z550,Z3276,Z550,Z550⟩,⟨Z1210,Z3947,Z1210,Z1210⟩,Z1727,Z2432⟩,⟨⟨(R u7 Z694 7),Z3403,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1384,Z4015,Z1384,Z1384⟩,(R u70 Z1938 70),(R (R u115 Z2646 115) u123 123)⟩⟩,⟨⟨⟨Z161,Z2803,Z161,Z161⟩,⟨Z926,Z3712,Z926,Z926⟩,⟨Z1512,Z4101,Z1512,Z1512⟩,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨Z434,Z3097,Z434,Z434⟩,⟨(R u70 Z1093 70),Z3897,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1611,Z2346⟩,⟨⟨Z575,Z3298,Z575,Z575⟩,⟨(R (R Z1291 u25 25) u58 58),Z3963,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,Z1777,Z2464⟩,⟨⟨(R u71 Z732 71),Z3446,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1406,Z4032,Z1406,Z1406⟩,(R u7 Z1977 7),(R u116 Z2690 116)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u115 Z2837 115),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z973 u52 52),Z3775,(R Z973 u52 52),(R Z973 u52 52)⟩,⟨Z1532,Z4119,Z1532,Z1532⟩,Z2238⟩,⟨⟨Z471,(R (R Z3207 u122 122) u125 125),Z471,Z471⟩,⟨(R u7 Z1129 7),Z3913,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1635,Z2369⟩,⟨⟨Z619,Z3314,Z619,Z619⟩,⟨(R Z1318 u122 122),Z3981,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u116 Z1828 116),(R u121 Z2522 121)⟩,⟨⟨Z775,Z3517,Z775,Z775⟩,⟨Z1422,Z4049,Z1422,Z1422⟩,Z2019,Z2732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2762,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z837 65),Z3609,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1468,Z4070,Z1468,Z1468⟩,(R (R Z2138 u41 41) u58 58)⟩,⟨⟨(R u71 Z313 71),(R Z2880 u52 52),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1032,Z3830,Z1032,Z1032⟩,⟨Z1566,Z4142,Z1566,Z1566⟩,Z2264⟩,⟨⟨Z521,Z3264,Z521,Z521⟩,⟨Z1181,Z3935,Z1181,Z1181⟩,Z1701,Z2414⟩,⟨⟨(R u70 Z667 70),Z3372,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R Z1372 u123 123),Z4001,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R Z1900 u69 69),(R u116 Z2583 116)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2785,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z882,Z3656,Z882,Z882⟩,⟨Z1491,Z4088,Z1491,Z1491⟩,Z2188⟩,⟨⟨(R u65 Z396 65),(R u59 (R u57 Z3002 57) 59),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1063 6),Z3877,(R u6 Z1063 6),(R u6 Z1063 6)⟩,⟨Z1586,Z4164,Z1586,Z1586⟩,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z554,Z3280,Z554,Z554⟩,⟨Z1215,Z3951,Z1215,Z1215⟩,Z1741,Z2437⟩,⟨⟨(R u7 Z703 7),Z3417,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1388,Z4019,Z1388,Z1388⟩,(R u70 Z1946 70),(R u116 (R u115 Z2677 115) 116)⟩⟩,⟨⟨⟨Z187,Z2808,Z187,Z187⟩,⟨(R u115 Z933 115),Z3718,(R u115 Z933 115),(R u115 Z933 115)⟩,⟨Z1517,Z4105,Z1517,Z1517⟩,Z2226⟩,⟨⟨Z446,Z3178,Z446,Z446⟩,⟨(R u70 Z1100 70),Z3901,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1617,Z2356⟩,⟨⟨Z579,Z3302,Z579,Z579⟩,⟨(R Z1295 u58 58),Z3969,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u115 Z1784 115),Z2470⟩,⟨⟨Z746,Z3491,Z746,Z746⟩,⟨Z1410,Z4036,Z1410,Z1410⟩,(R u71 Z1991 71),(R u116 Z2699 116)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2841,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u116 Z981 116),Z3782,(R u116 Z981 116),(R u116 Z981 116)⟩,⟨Z1536,(R Z4123 u45 45),Z1536,Z1536⟩,Z2242⟩,⟨⟨Z477,(R u59 Z3216 59),Z477,Z477⟩,⟨(R u71 Z1144 71),Z3917,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1639,Z2377⟩,⟨⟨(R Z628 u69 69),Z3318,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1322,Z3985,Z1322,Z1322⟩,(R u116 Z1839 116),(R u121 (R u115 Z2529 115) 121)⟩,⟨⟨Z784,Z3545,Z784,Z784⟩,⟨Z1427,Z4053,Z1427,Z1427⟩,Z2028,Z2739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2767,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z849,Z3616,Z849,Z849⟩,⟨(R Z1478 u125 125),Z4075,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2154⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z2884 u52 52),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1039,Z3859,Z1039,Z1039⟩,⟨Z1571,Z4146,Z1571,Z1571⟩,Z2268⟩,⟨⟨Z527,Z3268,Z527,Z527⟩,⟨Z1190,Z3939,Z1190,Z1190⟩,Z1710,Z2419⟩,⟨⟨(R u70 Z674 70),Z3378,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1376,Z4007,Z1376,Z1376⟩,(R u6 Z1912 6),(R u116 (R u115 Z2623 115) 116)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2790,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z894,Z3663,Z894,Z894⟩,⟨Z1496,Z4092,Z1496,Z1496⟩,Z2201⟩,⟨⟨(R u65 Z408 65),(R u59 (R u57 Z3015 57) 59),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1073 6),Z3881,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1598,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z560,Z3284,Z560,Z560⟩,⟨(R u121 Z1252 121),Z3955,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1745,Z2456⟩,⟨⟨(R u71 Z717 71),Z3427,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1392,(R Z4023 u45 45),Z1392,Z1392⟩,(R u70 Z1951 70),(R u116 (R u115 Z2681 115) 116)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2815,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u115 Z942 115),Z3757,(R u115 Z942 115),(R u115 Z942 115)⟩,⟨Z1522,Z4110,Z1522,Z1522⟩,Z2230⟩,⟨⟨Z454,(R (R Z3183 u58 58) u61 61),Z454,Z454⟩,⟨Z1110,Z3905,Z1110,Z1110⟩,Z1622,Z2360⟩,⟨⟨(R Z601 u5 5),Z3306,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1301,Z3973,Z1301,Z1301⟩,Z1799,Z2482⟩,⟨⟨Z755,Z3501,Z755,Z755⟩,⟨Z1414,Z4040,Z1414,Z1414⟩,(R u71 Z1999 71),(R (R Z2722 u49 49) u61 61)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z2846,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u116 Z990 116),Z3805,(R u116 Z990 116),(R u116 Z990 116)⟩,⟨Z1541,Z4128,Z1541,Z1541⟩,Z2252⟩,⟨⟨Z487,(R u59 Z3230 59),Z487,Z487⟩,⟨(R u71 Z1152 71),(R Z3921 u45 45),(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u65 Z1670 65),Z2382⟩,⟨⟨(R u6 Z635 6),Z3322,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1343 u25 25),Z3989,(R Z1343 u25 25),(R Z1343 u25 25)⟩,(R (R Z1874 u5 5) u45 45),Z2560⟩,⟨⟨Z792,Z3564,Z792,Z792⟩,⟨(R (R Z1450 u25 25) u61 61),Z4058,(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,Z2042,(R Z2748 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2776,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z860,Z3620,Z860,Z860⟩,⟨Z1482,Z4079,Z1482,Z1482⟩,(R (R Z2164 u105 105) u122 122)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u116 Z2892 116),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1048,Z3863,Z1048,Z1048⟩,⟨Z1576,Z4151,Z1576,Z1576⟩,Z2272⟩,⟨⟨Z537,Z3272,Z537,Z537⟩,⟨Z1198,Z3943,Z1198,Z1198⟩,Z1721,Z2424⟩,⟨⟨Z682,Z3385,Z682,Z682⟩,⟨Z1380,Z4011,Z1380,Z1380⟩,(R u6 Z1923 6),(R u116 (R u115 Z2630 115) 116)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2797,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z898,Z3696,Z898,Z898⟩,⟨Z1508,Z4097,Z1508,Z1508⟩,(R (R Z2217 u105 105) u123 123)⟩,⟨⟨Z424,(R u59 Z3062 59),Z424,Z424⟩,⟨Z1079,Z3885,Z1079,Z1079⟩,Z1607,Z2341⟩,⟨⟨Z566,Z3294,Z566,Z566⟩,⟨(R u121 Z1260 121),Z3959,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R Z1769 u51 51),Z2460⟩,⟨⟨(R u71 Z726 71),Z3437,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1402,Z4028,Z1402,Z1402⟩,(R u7 Z1965 7),(R u116 Z2686 116)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u115 Z2833 115),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z962,Z3761,Z962,Z962⟩,⟨Z1528,(R Z4114 u45 45),Z1528,Z1528⟩,Z2234⟩,⟨⟨Z463,Z3200,Z463,Z463⟩,⟨(R u7 Z1122 7),Z3909,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1627,Z2365⟩,⟨⟨Z612,Z3310,Z612,Z612⟩,⟨Z1309,Z3977,Z1309,Z1309⟩,(R Z1823 u52 52),Z2486⟩,⟨⟨Z763,Z3510,Z763,Z763⟩,⟨Z1418,Z4045,Z1418,Z1418⟩,(R u71 Z2004 71),(R (R Z2726 u49 49) u61 61)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z2856,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z998,Z3816,Z998,Z998⟩,⟨Z1549,(R Z4132 u45 45),Z1549,Z1549⟩,Z2256⟩,⟨⟨Z504,Z3246,Z504,Z504⟩,⟨Z1158,Z3925,Z1158,Z1158⟩,(R u65 Z1682 65),Z2390⟩,⟨⟨(R u6 Z644 6),Z3331,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1354,Z3993,Z1354,Z1354⟩,Z1881,(R (R Z2566 u49 49) u58 58)⟩,⟨⟨(R u65 Z821 65),Z3570,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1455,Z4062,Z1455,Z1455⟩,Z2054,Z2753⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2758,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z832 65),Z3593,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1462,Z4067,Z1462,Z1462⟩,Z2063⟩,⟨⟨(R u71 Z310 71),Z2867,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1022,Z3827,Z1022,Z1022⟩,⟨Z1563,(R Z4138 u45 45),Z1563,Z1563⟩,Z2261⟩,⟨⟨Z513,(R (R Z3260 u123 123) u125 125),Z513,Z513⟩,⟨Z1174,Z3932,Z1174,Z1174⟩,Z1696,Z2411⟩,⟨⟨(R u6 Z653 6),Z3341,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1365,(R Z3998 u45 45),Z1365,Z1365⟩,Z1890,Z2574⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2782,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z876,Z3652,Z876,Z876⟩,⟨Z1487,Z4085,Z1487,Z1487⟩,(R Z2169 u122 122)⟩,⟨⟨(R u1 Z373 1),(R u121 Z2943 121),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1056 u69 69),Z3874,(R Z1056 u69 69),(R Z1056 u69 69)⟩,⟨Z1583,Z4161,Z1583,Z1583⟩,Z2306⟩,⟨⟨Z551,Z3277,Z551,Z551⟩,⟨Z1212,Z3948,Z1212,Z1212⟩,Z1730,Z2433⟩,⟨⟨(R u7 Z695 7),Z3405,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1385,Z4016,Z1385,Z1385⟩,(R u70 Z1940 70),(R u116 (R u115 Z2674 115) 116)⟩⟩,⟨⟨⟨Z162,Z2804,Z162,Z162⟩,⟨(R u115 Z928 115),Z3713,(R u115 Z928 115),(R u115 Z928 115)⟩,⟨Z1513,Z4102,Z1513,Z1513⟩,Z2223⟩,⟨⟨Z437,(R u116 Z3098 116),Z437,Z437⟩,⟨(R u70 Z1095 70),Z3898,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1612,Z2348⟩,⟨⟨Z576,Z3299,Z576,Z576⟩,⟨(R (R Z1292 u25 25) u58 58),Z3964,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,(R u115 Z1778 115),Z2466⟩,⟨⟨Z735,Z3470,Z735,Z735⟩,⟨Z1407,Z4033,Z1407,Z1407⟩,(R u7 Z1978 7),(R u116 Z2691 116)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u115 Z2838 115),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z975 u52 52),Z3776,(R Z975 u52 52),(R Z975 u52 52)⟩,⟨Z1533,Z4120,Z1533,Z1533⟩,Z2239⟩,⟨⟨Z472,(R (R Z3209 u122 122) u125 125),Z472,Z472⟩,⟨(R u7 Z1130 7),Z3914,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1636,Z2371⟩,⟨⟨Z622,Z3315,Z622,Z622⟩,⟨(R Z1319 u122 122),Z3982,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u116 Z1833 116),(R u121 Z2523 121)⟩,⟨⟨Z777,Z3519,Z777,Z777⟩,⟨Z1423,Z4050,Z1423,Z1423⟩,Z2022,Z2733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2764,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z840,Z3613,Z840,Z840⟩,⟨Z1471,Z4072,Z1471,Z1471⟩,(R (R Z2140 u41 41) u58 58)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z2881 u52 52),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1034,Z3831,Z1034,Z1034⟩,⟨Z1567,Z4143,Z1567,Z1567⟩,Z2265⟩,⟨⟨Z522,Z3265,Z522,Z522⟩,⟨Z1184,Z3936,Z1184,Z1184⟩,Z1704,Z2415⟩,⟨⟨(R u70 Z668 70),Z3373,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1373 u123 123),Z4002,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R Z1901 u69 69),Z2586⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2786,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z886,Z3658,Z886,Z886⟩,⟨Z1492,Z4089,Z1492,Z1492⟩,(R u59 Z2189 59)⟩,⟨⟨(R u65 Z399 65),(R u59 (R u57 Z3003 57) 59),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1067 6),Z3878,(R u6 Z1067 6),(R u6 Z1067 6)⟩,⟨Z1587,Z4165,Z1587,Z1587⟩,(R Z2324 u105 105)⟩,⟨⟨Z555,Z3281,Z555,Z555⟩,⟨(R u121 Z1246 121),Z3952,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1742,Z2449⟩,⟨⟨(R u7 Z704 7),Z3422,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1389,Z4020,Z1389,Z1389⟩,(R u70 Z1947 70),(R u116 (R u115 Z2678 115) 116)⟩⟩,⟨⟨⟨Z188,Z2809,Z188,Z188⟩,⟨Z935,Z3719,Z935,Z935⟩,⟨Z1518,Z4106,Z1518,Z1518⟩,Z2227⟩,⟨⟨Z450,(R (R Z3179 u58 58) u61 61),Z450,Z450⟩,⟨(R u70 Z1102 70),Z3902,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1618,Z2357⟩,⟨⟨Z580,Z3303,Z580,Z580⟩,⟨Z1296,Z3970,Z1296,Z1296⟩,(R u115 Z1786 115),Z2473⟩,⟨⟨Z749,Z3495,Z749,Z749⟩,⟨Z1411,Z4037,Z1411,Z1411⟩,(R u71 Z1993 71),Z2700⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u115 Z2843 115),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u116 Z984 116),Z3783,(R u116 Z984 116),(R u116 Z984 116)⟩,⟨Z1537,Z4124,Z1537,Z1537⟩,Z2243⟩,⟨⟨Z478,(R u59 Z3217 59),Z478,Z478⟩,⟨(R u71 Z1146 71),Z3918,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1640,Z2379⟩,⟨⟨(R Z630 u69 69),Z3319,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R u59 Z1332 59),Z3986,(R u59 Z1332 59),(R u59 Z1332 59)⟩,(R u116 Z1841 116),(R u121 Z2531 121)⟩,⟨⟨Z786,Z3546,Z786,Z786⟩,⟨Z1428,(R Z4054 u45 45),Z1428,Z1428⟩,Z2034,Z2742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2768,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z854,Z3617,Z854,Z854⟩,⟨(R Z1479 u125 125),Z4076,(R Z1479 u125 125),(R Z1479 u125 125)⟩,Z2156⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z2885 u52 52),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1041,Z3860,Z1041,Z1041⟩,⟨Z1572,Z4148,Z1572,Z1572⟩,Z2269⟩,⟨⟨Z528,Z3269,Z528,Z528⟩,⟨Z1191,Z3940,Z1191,Z1191⟩,Z1716,Z2420⟩,⟨⟨(R u70 Z676 70),Z3380,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1377,Z4008,Z1377,Z1377⟩,(R u6 Z1914 6),(R u116 (R u115 Z2624 115) 116)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2793,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z895,Z3683,Z895,Z895⟩,⟨Z1499,(R Z4093 u45 45),Z1499,Z1499⟩,Z2203⟩,⟨⟨(R u65 Z411 65),Z3052,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1074 6),Z3882,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1601,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z563,Z3291,Z563,Z563⟩,⟨(R u121 Z1255 121),Z3956,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1746,Z2457⟩,⟨⟨(R u71 Z720 71),Z3433,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1393,Z4024,Z1393,Z1393⟩,Z1952,(R u116 (R u115 Z2682 115) 116)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2820,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z945,Z3758,Z945,Z945⟩,⟨Z1523,Z4111,Z1523,Z1523⟩,Z2231⟩,⟨⟨Z457,(R Z3184 u58 58),Z457,Z457⟩,⟨(R u7 Z1113 7),Z3906,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1623,Z2361⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3307,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,⟨Z1303,Z3974,Z1303,Z1303⟩,Z1812,Z2483⟩,⟨⟨Z758,Z3503,Z758,Z758⟩,⟨Z1415,Z4041,Z1415,Z1415⟩,(R u71 Z2000 71),(R Z2723 u49 49)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z2847,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u116 Z992 116),Z3806,(R u116 Z992 116),(R u116 Z992 116)⟩,⟨Z1543,Z4129,Z1543,Z1543⟩,Z2253⟩,⟨⟨Z495,Z3231,Z495,Z495⟩,⟨(R u71 Z1153 71),(R Z3922 u45 45),(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u65 Z1673 65),Z2387⟩,⟨⟨(R u6 Z638 6),Z3323,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1349,Z3990,Z1349,Z1349⟩,(R (R Z1877 u5 5) u45 45),(R (R (R Z2562 u49 49) u52 52) u58 58)⟩,⟨⟨(R u1 Z795 1),Z3566,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨(R (R Z1451 u25 25) u61 61),Z4059,(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,Z2045,(R Z2750 u125 125)⟩⟩⟩,⟨⟨⟨⟨Z35,Z2778,Z35,Z35⟩,⟨Z863,Z3635,Z863,Z863⟩,⟨Z1483,Z4080,Z1483,Z1483⟩,(R Z2165 u105 105)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u116 Z2896 116),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1051 u69 69),Z3864,(R Z1051 u69 69),(R Z1051 u69 69)⟩,⟨Z1578,Z4152,Z1578,Z1578⟩,Z2273⟩,⟨⟨Z540,Z3273,Z540,Z540⟩,⟨Z1200,Z3944,Z1200,Z1200⟩,Z1722,Z2425⟩,⟨⟨Z686,Z3386,Z686,Z686⟩,⟨Z1381,Z4012,Z1381,Z1381⟩,(R u6 Z1924 6),(R u115 Z2633 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2800,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z919,Z3707,Z919,Z919⟩,⟨Z1509,Z4098,Z1509,Z1509⟩,(R (R Z2219 u105 105) u123 123)⟩,⟨⟨Z425,(R (R Z3078 u52 52) u58 58),Z425,Z425⟩,⟨(R u70 Z1086 70),Z3886,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1608,Z2342⟩,⟨⟨Z569,Z3295,Z569,Z569⟩,⟨(R u121 Z1261 121),Z3960,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R Z1770 u51 51),Z2461⟩,⟨⟨(R u71 Z727 71),Z3439,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1403,Z4029,Z1403,Z1403⟩,(R u7 Z1967 7),(R u116 Z2687 116)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2834,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z963,Z3762,Z963,Z963⟩,⟨Z1529,Z4115,Z1529,Z1529⟩,Z2235⟩,⟨⟨Z466,Z3204,Z466,Z466⟩,⟨(R u7 Z1124 7),Z3910,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1629,Z2366⟩,⟨⟨Z613,Z3311,Z613,Z613⟩,⟨Z1312,Z3978,Z1312,Z1312⟩,(R Z1824 u52 52),Z2487⟩,⟨⟨Z768,Z3512,Z768,Z768⟩,⟨Z1419,Z4046,Z1419,Z1419⟩,Z2005,Z2727⟩⟩,⟨⟨⟨(R u71 Z302 71),Z2859,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1004,Z3817,Z1004,Z1004⟩,⟨Z1550,(R Z4133 u45 45),Z1550,Z1550⟩,Z2257⟩,⟨⟨Z506,Z3247,Z506,Z506⟩,⟨Z1163,Z3926,Z1163,Z1163⟩,(R u65 Z1685 65),Z2392⟩,⟨⟨(R u6 Z647 6),Z3333,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1356,Z3994,Z1356,Z1356⟩,Z1883,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u65 Z824 65),Z3572,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1456,Z4063,Z1456,Z1456⟩,Z2059,Z2754⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474030 ok2474030)
