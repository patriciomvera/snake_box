import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s2474032 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3227925) (lf 286725) (lf 286725)) (node (lf 26940786663461) (lf 119858042454056) (lf 26940786663461) (lf 26940786663461)) (lf 9371810785588751548590) (lf 16040911047)) (node (node (lf 270353) (lf 3227975) (lf 270353) (lf 270353)) (node (lf 16040468655) (lf 123159932829786) (lf 16040468655) (lf 16040468655)) (lf 15637979273) (lf 132507057873125)) (node (node (lf 828746454143238280) (lf 3416479) (lf 828746454143238280) (lf 828746454143238280)) (lf 35737953558581) (lf 12396644407632502292496) (lf 141303419347177)) (node (node (lf 35736342732825) (lf 1884167) (lf 35736342732825) (lf 35736342732825)) (lf 68723839311925) (lf 53332690034719) (lf 70927023743041))) (node (node (node (lf 565253) (lf 3227941) (lf 565253) (lf 565253)) (node (lf 8560118009301034107016) (lf 15436513332) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 141300197744801) (lf 16712016103)) (node (node (lf 10403094675) (lf 3178841) (lf 10403094675) (lf 10403094675)) (node (lf 91882494649641645491191824) (lf 128658162139236) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 129206509478091) (lf 9298240007368016167116)) (node (node (lf 120409073901723) (lf 11275378728) (lf 120409073901723) (lf 120409073901723)) (lf 35737953443865) (lf 12470404365078690807826) (lf 2089209)) (node (node (lf 2617548835) (lf 12080021521) (lf 2617548835) (lf 2617548835)) (lf 139100906021021) (lf 140202833862815) (lf 141304358904033))) (node (node (node (lf 237585) (lf 3309873) (lf 237585) (lf 237585)) (node (lf 3288703019) (lf 138550679928886) (lf 3288703019) (lf 3288703019)) (lf 13356277955) (lf 61030076801099)) (node (node (lf 12147990677) (lf 3211625) (lf 12147990677) (lf 12147990677)) (node (lf 3557187619) (lf 139654083887216) (lf 3557187619) (lf 3557187619)) (lf 13758980293) (lf 140203907735787)) (node (node (lf 12684861595) (lf 15301910628) (lf 12684861595) (lf 12684861595)) (lf 136901614280857) (lf 52232909905995) (lf 2072701)) (node (node (lf 55528894308389) (lf 1884177) (lf 55528894308389) (lf 55528894308389)) (lf 35738356244511) (lf 17248821471) (lf 9482770504547611443392))) (node (node (node (lf 647175) (lf 3244349) (lf 647175) (lf 647175)) (node (lf 15906349229) (lf 125357211287616) (lf 15906349229) (lf 15906349229)) (lf 15369609413) (lf 62129722712165)) (node (node (lf 118208171532435) (lf 3359091) (lf 118208171532435) (lf 118208171532435)) (lf 103366442524820) (lf 7449862223) (lf 9372022478413690945710)) (node (node (lf 6375596055) (lf 11274616839) (lf 6375596055) (lf 6375596055)) (lf 11584834533905444192282) (lf 1794253) (lf 17249067231)) (node (node (lf 8412526040113556504708) (lf 105563317338136) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 106115691405487) (lf 13134568226422340206660) (lf 3227913)))) (node (node (node (node (lf 548899) (lf 3227927) (lf 548899) (lf 548899)) (node (lf 89464347826477860678582280) (lf 128654135607336) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 9371806279240076607646) (lf 1908841)) (node (node (lf 1319057) (lf 3293515) (lf 1319057) (lf 1319057)) (node (lf 12819226791) (lf 131956025983066) (lf 12819226791) (lf 12819226791)) (lf 127556637982856) (lf 139104127639781)) (node (node (lf 50029859676187) (lf 3539325) (lf 50029859676187) (lf 50029859676187)) (lf 35737953558569) (lf 16174948559) (lf 132506789224625)) (node (node (lf 87046200935750735069642768) (lf 16107044871) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 68723570810909) (lf 52232909938767) (lf 70926889590849))) (node (node (node (lf 1613957) (lf 3309863) (lf 1613957) (lf 1613957)) (node (lf 10994520702001000833058) (lf 138550545711156) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 9445602264933595545776) (lf 132506789388457)) (node (node (lf 29138736029715) (lf 3440987) (lf 29138736029715) (lf 29138736029715)) (node (lf 132503030849709) (lf 139653278580836) (lf 132503030849709) (lf 132503030849709)) (lf 129207314800843) (lf 9298226494919463764140)) (node (node (lf 981886983952629915) (lf 12214902838) (lf 981886983952629915) (lf 981886983952629915)) (lf 106115288719541) (lf 5839151127) (lf 2089191)) (node (node (lf 3422871587) (lf 12482723857) (lf 3422871587) (lf 3422871587)) (lf 139101174472877) (lf 140202699612319) (lf 141304224751841))) (node (node (node (lf 630813) (lf 3473717) (lf 630813) (lf 630813)) (node (lf 7315267629) (lf 119859250413626) (lf 7315267629) (lf 7315267629)) (lf 1613893) (lf 13355938164705535475754)) (node (node (lf 47832447000599) (lf 3178861) (lf 47832447000599) (lf 47832447000599)) (lf 3691405331) (lf 15906513101) (lf 132507192058063)) (node (node (lf 12684861589) (lf 15704563818) (lf 12684861589) (lf 12684861589)) (lf 136901614182553) (lf 1558297154224275482) (lf 208915598770236)) (node (node (lf 95119098552483) (lf 16107044881) (lf 95119098552483) (lf 95119098552483)) (lf 69823350956087) (lf 1153045214564843680) (lf 3219847))) (node (node (node (lf 9961593105864873607174) (lf 3277119) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 3288719399) (lf 136352327729216) (lf 3288719399) (lf 3288719399)) (lf 14430036163) (lf 59930565189677)) (node (node (lf 7896026205551422750854) (lf 3252619) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1499191) (lf 16040730831) (lf 111225898279995991999184976)) (node (node (lf 12819112095) (lf 12214255623) (lf 12819112095) (lf 12819112095)) (lf 103366643761306) (lf 16980336797) (lf 17114587327)) (node (node (lf 30239724216359) (lf 125354526933016) (lf 30239724216359) (lf 30239724216359)) (lf 106115691372703) (lf 13134568226422339960868) (lf 3244301)))) (node (node (node (node (lf 1597575) (lf 3244315) (lf 1597575) (lf 1597575)) (node (lf 97318121808009) (lf 139649252048936) (lf 97318121808009) (lf 97318121808009)) (lf 96718788228421268019740704) (lf 66528037642281)) (node (node (lf 1543675923) (lf 3211601) (lf 1543675923) (lf 1543675923)) (node (lf 1450033) (lf 125359358771296) (lf 1450033) (lf 1450033)) (lf 50032947060803) (lf 139104127639725)) (node (node (lf 50031738707987) (lf 3441023) (lf 50031738707987) (lf 50031738707987)) (lf 66524279136297) (lf 132506252353741) (lf 8892402629997261095088)) (node (node (lf 106113677893785) (lf 16912449543) (lf 106113677893785) (lf 106113677893785)) (lf 106115557187765) (lf 69825364451359) (lf 70926621089889))) (node (node (node (lf 581639) (lf 3162411) (lf 581639) (lf 581639)) (node (lf 129204227498147) (lf 117659958689846) (lf 129204227498147) (lf 129204227498147)) (lf 9445602263833815416992) (lf 136905372803241)) (node (node (lf 86321931657363) (lf 3490145) (lf 86321931657363) (lf 86321931657363)) (node (lf 106114751766697) (lf 16913318012) (lf 106114751766697) (lf 106114751766697)) (lf 1679437) (lf 62129856929871)) (node (node (lf 1946378261) (lf 12885991488) (lf 1946378261) (lf 1946378261)) (lf 106115288719529) (lf 122060220711062) (lf 1892535)) (node (node (lf 11476983971) (lf 14362001425) (lf 11476983971) (lf 11476983971)) (lf 7084401006900703232156) (lf 9371954918371161129118) (lf 141304224555201))) (node (node (node (lf 1679505) (lf 3424567) (lf 1679505) (lf 1679505)) (node (lf 11611234469) (lf 128655343566906) (lf 11611234469) (lf 11611234469)) (lf 13758931139) (lf 131407546245291)) (node (node (lf 84023517438318590189256710) (lf 3285391) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 29140480991253) (lf 1695823) (lf 140203773485287)) (node (node (lf 2214846491) (lf 16644087928) (lf 2214846491) (lf 2214846491)) (lf 9150418326558640242840) (lf 14967070923) (lf 140754468831420)) (node (node (lf 125906229436579) (lf 16912449553) (lf 125906229436579) (lf 125906229436579)) (lf 69823216705583) (lf 7181459523) (lf 3326211))) (node (node (node (lf 1433735) (lf 3408193) (lf 1433735) (lf 1433735)) (node (lf 4228243499) (lf 123159664394326) (lf 4228243499) (lf 4228243499)) (lf 15503909063) (lf 62129722662989)) (node (node (lf 2214797335) (lf 3449251) (lf 2214797335) (lf 2214797335)) (lf 11437233557518980268054) (lf 14966972615) (lf 111225898279994892218925104)) (node (node (lf 14966579355) (lf 12886007872) (lf 14966579355) (lf 14966579355)) (lf 68723839311931) (lf 16980385997) (lf 70927023841401)) (node (node (lf 100616656707747) (lf 136349643374616) (lf 100616656707747) (lf 100616656707747)) (lf 105015911309487) (lf 130307497435301) (lf 3162383)))) (node (node (node (node (lf 873787397950718084) (lf 3211553) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8560118009301034123428) (lf 117659824472116) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115691389105) (lf 128108608659625)) (node (node (lf 1812127763) (lf 3277139) (lf 1812127763) (lf 1812127763)) (node (lf 35737416605737) (lf 136354475212896) (lf 35737416605737) (lf 35737416605737)) (lf 58829979607107) (lf 139104396091597)) (node (node (lf 102814874558611) (lf 1089553) (lf 102814874558611) (lf 102814874558611)) (lf 66524816023605) (lf 5839151171) (lf 811091)) (node (node (lf 7084274890716363292816) (lf 10200743953) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 103916399665325) (lf 123710025162959) (lf 141304359002361))) (node (node (node (lf 1630343) (lf 3309867) (lf 1630343) (lf 1630343)) (node (lf 129205167022243) (lf 15436529718) (lf 129205167022243) (lf 129205167022243)) (lf 5033746499) (lf 1925227)) (node (node (lf 12147925139) (lf 3391845) (lf 12147925139) (lf 12147925139)) (node (lf 7084346957107568115856) (lf 138554169589866) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 7315529805) (lf 69826438324303)) (node (node (lf 4093878293) (lf 14630821978) (lf 4093878293) (lf 4093878293)) (lf 106115288703129) (lf 8120967193) (lf 1693423836756508728)) (node (node (lf 55528088969251) (lf 15033171985) (lf 55528088969251) (lf 55528088969251)) (lf 9298010295745849426076) (lf 6510338129) (lf 141303419248833))) (node (node (node (lf 918828892453732484) (lf 3440955) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 12685025453) (lf 139650460008506) (lf 12685025453) (lf 12685025453)) (lf 15369543875) (lf 1071986469458493610)) (node (node (lf 100615985504407) (lf 3408241) (lf 100615985504407) (lf 100615985504407)) (lf 11363446580124630417428) (lf 5302214727) (lf 140203773485231)) (node (node (lf 2080595991) (lf 17046741118) (lf 2080595991) (lf 2080595991)) (lf 34638576115739) (lf 1843419) (lf 1720445434923434046)) (node (node (lf 125906229502117) (lf 92369177608216) (lf 125906229502117) (lf 125906229502117)) (lf 96111964126363120197550110) (lf 59930430972003) (lf 3482023))) (node (node (node (lf 1695919) (lf 3178821) (lf 1695919) (lf 1695919)) (node (lf 7449600047) (lf 131955757547606) (lf 7449600047) (lf 7449600047)) (lf 15637995717) (lf 68726792429645)) (node (node (lf 101715631349897) (lf 3187075) (lf 101715631349897) (lf 101715631349897)) (lf 105015642742935) (lf 1712209) (lf 141303419363561)) (node (node (lf 8191210140627843104918) (lf 15033171975) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570860077) (lf 1135030266031079580) (lf 70927023808625)) (node (node (lf 127005875314855) (lf 100066832859176) (lf 127005875314855) (lf 127005875314855)) (lf 140200551866527) (lf 127558718357668) (lf 3293455))))) (node (node (node (node (node (lf 548871) (lf 3277077) (lf 548871) (lf 548871)) (node (lf 57727649128485) (lf 123156577386536) (lf 57727649128485) (lf 57727649128485)) (lf 9371810785588751548574) (lf 131407143297191)) (node (node (lf 401425) (lf 3342663) (lf 401425) (lf 401425)) (node (lf 11745452199) (lf 125358956118106) (lf 11745452199) (lf 11745452199)) (lf 127557309087940) (lf 139104396091627)) (node (node (lf 828750302635278472) (lf 3441021) (lf 828750302635278472) (lf 828750302635278472)) (lf 31339772813353) (lf 12396716465226540220432) (lf 141303419347153)) (node (node (lf 53330676293661) (lf 1884295) (lf 53330676293661) (lf 53330676293661)) (lf 68723839311917) (lf 69825498701911) (lf 70927023611969))) (node (node (node (lf 1122437) (lf 3162407) (lf 1122437) (lf 1122437)) (node (lf 1400875) (lf 128654940913716) (lf 1400875) (lf 1400875)) (lf 141300197728441) (lf 15638257833)) (node (node (lf 10403111059) (lf 3227993) (lf 10403111059) (lf 10403111059)) (node (lf 91882494649641645356941328) (lf 131956697071716) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 129206375243971) (lf 9298240007368016167084)) (node (node (lf 120409073868947) (lf 12080021509) (lf 120409073868947) (lf 120409073868947)) (lf 66524816023593) (lf 1613973) (lf 2040039)) (node (node (lf 2885984291) (lf 12080783412) (lf 2885984291) (lf 2885984291)) (lf 106115557138605) (lf 122610245099727) (lf 141304358904001))) (node (node (node (lf 368657) (lf 3375413) (lf 368657) (lf 368657)) (node (lf 3020251173) (lf 139650191573046) (lf 3020251173) (lf 3020251173)) (lf 13624713411) (lf 61030076801067)) (node (node (lf 6641530511650192507012) (lf 3359083) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3557187603) (lf 138555109113976) (lf 3557187603) (lf 3557187603)) (lf 1679563) (lf 132507192090831)) (node (node (lf 1286299) (lf 1884165) (lf 1286299) (lf 1286299)) (lf 106115288604825) (lf 52232909905947) (lf 208915800236140)) (node (node (lf 55528894341157) (lf 1884305) (lf 55528894341157) (lf 55528894341157)) (lf 69823350956091) (lf 123710025113761) (lf 3162371))) (node (node (node (lf 385055) (lf 3277117) (lf 385055) (lf 385055)) (node (lf 8707709976289488486564) (lf 15436611648) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1630279) (lf 68727060930667)) (node (node (lf 6715326495144419672198) (lf 3391859) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 101167217803412) (lf 14027448523) (lf 1974385)) (node (node (lf 6375858207) (lf 11275395112) (lf 6375858207) (lf 6375858207)) (lf 104466222637226) (lf 2072795) (lf 141304358756543)) (node (node (lf 8412526040113757855876) (lf 117657945423896) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 106115691405471) (lf 13134568226422340206628) (lf 3260681)))) (node (node (node (node (lf 9518817198302440767492) (lf 3277079) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 89464347826477860678565896) (lf 131952670539816) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 1581121) (lf 66528037642341)) (node (node (lf 1450129) (lf 3342667) (lf 1450129) (lf 1450129)) (node (lf 16040452263) (lf 136354072559706) (lf 16040452263) (lf 16040452263)) (lf 127557309087880) (lf 130307900350669)) (node (node (lf 50031738724379) (lf 3359103) (lf 50031738724379) (lf 50031738724379)) (lf 35737953558553) (lf 132506252353743) (lf 141303419117745)) (node (node (lf 106113677910169) (lf 16107233392) (lf 106113677910169) (lf 106113677910169)) (lf 95507501207548606221221916) (lf 69825364451415) (lf 70926889525345))) (node (node (node (lf 73735) (lf 3408169) (lf 73735) (lf 73735)) (node (lf 10994736874783114616866) (lf 139650057355316) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 9445602264933595545760) (lf 16712016101)) (node (node (lf 29139004465171) (lf 3490139) (lf 29139004465171) (lf 29139004465171)) (node (lf 106114751783081) (lf 15705358442) (lf 106114751783081) (lf 106114751783081)) (lf 129207314768067) (lf 9298240007367613317292)) (node (node (lf 981886983818403986) (lf 12482723845) (lf 981886983818403986) (lf 981886983818403986)) (lf 101717107974313) (lf 6376054807) (lf 2089175)) (node (node (lf 6644097059) (lf 12483436602) (lf 6644097059) (lf 6644097059)) (lf 139101174472861) (lf 9371954918371161194702) (lf 141304224751809))) (node (node (node (lf 9887797121271134814212) (lf 3522869) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 7315234853) (lf 123157785346106) (lf 7315234853) (lf 7315234853)) (lf 55530505150531) (lf 13355938164705535279146)) (node (node (lf 47832446984211) (lf 3342701) (lf 47832446984211) (lf 47832446984211)) (lf 3959840803) (lf 1679557) (lf 132507192058031)) (node (node (lf 1286293) (lf 16107044869) (lf 1286293) (lf 1286293)) (lf 7084382990303170461848) (lf 1558297154224209946) (lf 1711438235534458940)) (node (node (lf 99517145063587) (lf 16107315312) (lf 99517145063587) (lf 99517145063587)) (lf 69823350956079) (lf 7181475939) (lf 3227907))) (node (node (node (lf 1302673) (lf 3309887) (lf 1302673) (lf 1302673)) (node (lf 4228259887) (lf 138551351017536) (lf 4228259887) (lf 4228259887)) (lf 15503777987) (lf 68726792478797)) (node (node (lf 1253401) (lf 3375481) (lf 1253401) (lf 1253401)) (lf 34638441930775) (lf 13893198023) (lf 111225898279995991999184944)) (node (node (lf 14966595743) (lf 12214919222) (lf 14966595743) (lf 14966595743)) (lf 104466155389082) (lf 1843405) (lf 140203773386943)) (node (node (lf 10846892702916925472774) (lf 15436283928) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 140200686117047) (lf 130307766132933) (lf 3260685)))) (node (node (node (node (lf 1335443) (lf 3277083) (lf 1335443) (lf 1335443)) (node (lf 128105521160357) (lf 100067638165556) (lf 128105521160357) (lf 128105521160357)) (lf 96718788228420168508112928) (lf 1621357445551783976)) (node (node (lf 1812111379) (lf 3342673) (lf 1812111379) (lf 1812111379)) (node (lf 35737416622121) (lf 15436873824) (lf 35737416622121) (lf 35737416622121)) (lf 58829040083011) (lf 139104396091621)) (node (node (lf 10404224882845128286226) (lf 3473791) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 66524279136281) (lf 16175079633) (lf 9445818464107209818288)) (node (node (lf 123705863938201) (lf 16912539772) (lf 123705863938201) (lf 123705863938201)) (lf 106115557187757) (lf 69825364418639) (lf 70926621089857))) (node (node (node (lf 1122439) (lf 3195179) (lf 1122439) (lf 1122439)) (node (lf 129205167038635) (lf 119858981978166) (lf 129205167038635) (lf 129205167038635)) (lf 1597507) (lf 16175145129)) (node (node (lf 99516071190675) (lf 3514795) (lf 99516071190675) (lf 99516071190675)) (node (lf 132503030833321) (lf 17047535742) (lf 132503030833321) (lf 132503030833321)) (lf 5436448843) (lf 62129856929839)) (node (node (lf 4093878299) (lf 14362001413) (lf 4093878299) (lf 4093878299)) (lf 106115288719513) (lf 8120967255) (lf 1761463)) (node (node (lf 93469629776035) (lf 14362484822) (lf 93469629776035) (lf 93469629776035)) (lf 9298023808194401697964) (lf 9371954918370892693662) (lf 141303956250849))) (node (node (node (lf 1417373) (lf 3522871) (lf 1417373) (lf 1417373)) (node (lf 12684992683) (lf 131953878499386) (lf 12684992683) (lf 12684992683)) (lf 1614019) (lf 131407411765419)) (node (node (lf 87421443301523) (lf 3309935) (lf 87421443301523) (lf 87421443301523)) (lf 33538930286629) (lf 5436465227) (lf 131407411994831)) (node (node (lf 2214846487) (lf 16912449541) (lf 2214846487) (lf 2214846487)) (lf 9150449853405433495704) (lf 14967070875) (lf 2089087)) (node (node (lf 99517413531813) (lf 16912621692) (lf 99517413531813) (lf 99517413531813)) (lf 69823216705567) (lf 7181459491) (lf 3350935))) (node (node (node (lf 1695879) (lf 3440961) (lf 1695879) (lf 1695879)) (node (lf 7449468971) (lf 125358687682646) (lf 7449468971) (lf 7449468971)) (lf 118211393151171) (lf 62129722662957)) (node (node (lf 2214797333) (lf 3473785) (lf 2214797333) (lf 2214797333)) (lf 11437260579666835849238) (lf 16040714439) (lf 141303419363565)) (node (node (lf 12819095703) (lf 14362001415) (lf 12819095703) (lf 12819095703)) (lf 33539064504365) (lf 16980385949) (lf 70927023841393)) (node (node (lf 127004935774371) (lf 138548666662936) (lf 127004935774371) (lf 127004935774371)) (lf 105015911309471) (lf 129757943210180) (lf 3211535)))) (node (node (node (node (lf 73733) (lf 3277089) (lf 73733) (lf 73733)) (node (lf 8560081976655523119240) (lf 119858847760436) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 141300197744825) (lf 136905372803303)) (node (node (lf 5570224147) (lf 3359063) (lf 5570224147) (lf 5570224147)) (node (lf 62126769446953) (lf 138553498501216) (lf 62126769446953) (lf 62126769446953)) (lf 12175256455500821782594) (lf 139104396091565)) (node (node (lf 120409073885339) (lf 10200743941) (lf 120409073885339) (lf 120409073885339)) (lf 31339638497305) (lf 5839151123) (lf 811059)) (node (node (lf 8264866511433774596240) (lf 10201735192) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 103916399665309) (lf 140202833862871) (lf 141304359002353))) (node (node (node (lf 9739988966106397196292) (lf 3178801) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 837765199746654370) (lf 128655075131446) (lf 837765199746654370) (lf 837765199746654370)) (lf 6644359235) (lf 61030211084363)) (node (node (lf 99516339658901) (lf 3424613) (lf 99516339658901) (lf 99516339658901)) (node (lf 8855234388183685070992) (lf 139653681234026) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 7315497029) (lf 69826438324271)) (node (node (lf 10478020867438799962132) (lf 15033171973) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 136902151184565) (lf 189122443132952) (lf 17249018041)) (node (node (lf 55528894275619) (lf 15033573472) (lf 55528894275619) (lf 55528894275619)) (lf 9298023808193998979228) (lf 6510338081) (lf 9482770506747171700960))) (node (node (node (lf 253969) (lf 3506491) (lf 253969) (lf 253969)) (node (lf 15906250925) (lf 117660629778496) (lf 15906250925) (lf 15906250925)) (lf 1679557) (lf 129758144315562)) (node (node (lf 118208171548823) (lf 3441009) (lf 118208171548823) (lf 118208171548823)) (lf 11363464594523139899412) (lf 6375989323) (lf 9372026984762366017742)) (node (node (lf 4228112411) (lf 1187975) (lf 4228112411) (lf 4228112411)) (lf 11584834534455804051498) (lf 15101288653) (lf 1720445434923302974)) (node (node (lf 6641602578041397330052) (lf 98966247473176) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 96114251527134608856825886) (lf 57731139264549) (lf 3547567))) (node (node (node (lf 927837191354318982) (lf 3195205) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11879702699) (lf 136353804124246) (lf 11879702699) (lf 11879702699)) (lf 13356277897) (lf 68726792429613)) (node (node (lf 6789122479188201341064) (lf 3219847) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12819292327) (lf 53331750412365) (lf 132507192074449)) (node (node (lf 1318945) (lf 15033491552) (lf 1318945) (lf 1318945)) (lf 68723570860061) (lf 1826911) (lf 70927023808609)) (node (node (lf 8486322024707362447494) (lf 102265856147496) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 140200551833775) (lf 129757741613220) (lf 3326223))))) (node (node (node (node (node (lf 286739) (lf 3162391) (lf 286739) (lf 286739)) (node (lf 89464347826477860678582308) (lf 125355600674856) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 9371810785588751483038) (lf 15503777959)) (node (node (lf 663569) (lf 3162443) (lf 663569) (lf 663569)) (node (lf 12819226795) (lf 15436824666) (lf 12819226795) (lf 12819226795)) (lf 114362498449544) (lf 132507057873101)) (node (node (lf 828750302635262088) (lf 3473789) (lf 828750302635262088) (lf 828750302635262088)) (lf 31339772813337) (lf 14027448525) (lf 141303419347121)) (node (node (lf 53330676293657) (lf 15704342535) (lf 53330676293657) (lf 53330676293657)) (lf 68723839311901) (lf 69825498701903) (lf 70926889590897))) (node (node (node (lf 1220741) (lf 3211559) (lf 1220741) (lf 1220741)) (node (lf 58827026554915) (lf 131953475846196) (lf 58827026554915) (lf 58827026554915)) (lf 141300197728433) (lf 136905372803301)) (node (node (lf 84672462880915) (lf 3359067) (lf 84672462880915) (lf 84672462880915)) (node (lf 97318524526761) (lf 136354743648356) (lf 97318524526761) (lf 97318524526761)) (lf 129207314784459) (lf 8855504637150434525356)) (node (node (lf 837756402579759250) (lf 12080685108) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524816023577) (lf 1605780) (lf 2040023)) (node (node (lf 6644080675) (lf 12214255633) (lf 6644080675) (lf 6644080675)) (lf 106115557138589) (lf 122610245099679) (lf 141304358772929))) (node (node (node (lf 630801) (lf 3391797) (lf 630801) (lf 630801)) (node (lf 4094009387) (lf 105565599039546) (lf 4094009387) (lf 4094009387)) (lf 13624729795) (lf 58830516477995)) (node (node (lf 1237015) (lf 3391851) (lf 1237015) (lf 1237015)) (node (lf 3959873587) (lf 139654620758136) (lf 3959873587) (lf 3959873587)) (lf 15906480331) (lf 132507192090799)) (node (node (lf 12684894365) (lf 1884293) (lf 12684894365) (lf 12684894365)) (lf 136902151184553) (lf 50033349713947) (lf 1711438235534458940)) (node (node (lf 88253503491431971867082756) (lf 15704342545) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 35738356211759) (lf 15101206689) (lf 3187075))) (node (node (node (lf 647199) (lf 3309885) (lf 647199) (lf 647199)) (node (lf 1433647) (lf 128655746220096) (lf 1433647) (lf 1433647)) (lf 1468216364241534982) (lf 68726792478821)) (node (node (lf 7895918115861830975622) (lf 3424627) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 103366241058964) (lf 14027448519) (lf 70926084202605)) (node (node (lf 10805829787) (lf 12080021511) (lf 10805829787) (lf 10805829787)) (lf 104466222637210) (lf 1794205) (lf 17114718431)) (node (node (lf 1368103) (lf 119856968712216) (lf 1368103) (lf 1368103)) (lf 140200686117051) (lf 13134550210374361710628) (lf 3178765)))) (node (node (node (node (lf 1204359) (lf 3162395) (lf 1204359) (lf 1204359)) (node (lf 101716168335525) (lf 136350717116456) (lf 101716168335525) (lf 101716168335525)) (lf 96718788228421268288241712) (lf 62129454227497)) (node (node (lf 1712273) (lf 3457357) (lf 1712273) (lf 1712273)) (node (lf 16040583343) (lf 138553095848026) (lf 16040583343) (lf 16040583343)) (lf 127557309071496) (lf 130307900350637)) (node (node (lf 50029859659795) (lf 3383707) (lf 50029859659795) (lf 50029859659795)) (lf 66524816023607) (lf 15101206733) (lf 9445818464107210014928)) (node (node (lf 123705863954585) (lf 16643981319) (lf 123705863954585) (lf 123705863954585)) (lf 95509714830349899919622172) (lf 52232909938719) (lf 70926889525313))) (node (node (node (lf 188423) (lf 3457321) (lf 188423) (lf 188423)) (node (lf 129204361732267) (lf 102266795671606) (lf 129204361732267) (lf 129204361732267)) (lf 9445602264933595480224) (lf 15638241449)) (node (node (lf 29139004497941) (lf 3318163) (lf 29139004497941) (lf 29139004497941)) (node (lf 132503030849705) (lf 16108011632) (lf 132503030849705) (lf 132503030849705)) (lf 981897982156300482) (lf 1957999)) (node (node (lf 1286173) (lf 12483338298) (lf 1286173) (lf 1286173)) (lf 101717107974297) (lf 52232641470487) (lf 2089143)) (node (node (lf 11208532131) (lf 12885426193) (lf 11208532131) (lf 11208532131)) (lf 139100905971885) (lf 8265145767599913156766) (lf 141304224686305))) (node (node (node (lf 1286289) (lf 3359031) (lf 1286289) (lf 1286289)) (node (lf 7315365933) (lf 125356808634426) (lf 7315365933) (lf 7315365933)) (lf 1459208065340948484) (lf 13355929156955920744490)) (node (node (lf 47832447049751) (lf 3162479) (lf 47832447049751) (lf 47832447049751)) (lf 1482805) (lf 15906480325) (lf 140203907735759)) (node (node (lf 1548445) (lf 16107217008) (lf 1548445) (lf 1548445)) (lf 9150449853405433594024) (lf 1558295504352788506) (lf 17249050861)) (node (node (lf 99517413499043) (lf 16643981329) (lf 99517413499043) (lf 99517413499043)) (lf 69823350956063) (lf 6778806339) (lf 3260675))) (node (node (node (lf 1695889) (lf 3350935) (lf 1695889) (lf 1695889)) (node (lf 7449485359) (lf 139650862661696) (lf 7449485359) (lf 7449485359)) (lf 14430101703) (lf 68726792478765)) (node (node (lf 1677910037) (lf 3408249) (lf 1677910037) (lf 1677910037)) (lf 11437260579666835947558) (lf 14966972619) (lf 111225344864161882050265136)) (node (node (lf 10671579287) (lf 12483354682) (lf 10671579287) (lf 10671579287)) (lf 1548349) (lf 2072801) (lf 1153061708313116862)) (node (node (lf 10846928735012479320070) (lf 128653061865496) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 140200686117039) (lf 130307766132901) (lf 3293453)))) (node (node (node (node (lf 1597587) (lf 3490077) (lf 1597587) (lf 1597587)) (node (lf 128105521225897) (lf 102266661453876) (lf 128105521225897) (lf 128105521225897)) (lf 106115691421873) (lf 132506789404901)) (node (node (lf 3422724115) (lf 3162451) (lf 3422724115) (lf 3422724115)) (node (lf 62125695688745) (lf 128657893703776) (lf 62125695688745) (lf 62125695688745)) (lf 58829979623499) (lf 132507057823949)) (node (node (lf 10404368998033204142098) (lf 3506559) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 35737953542185) (lf 8855446076609906966672) (lf 9445818464106941382832)) (node (node (lf 123708011454621) (lf 17046683655) (lf 123708011454621) (lf 123708011454621)) (lf 106115557187741) (lf 69825364418591) (lf 70926620958785))) (node (node (node (lf 1237127) (lf 3244331) (lf 1237127) (lf 1237127)) (node (lf 102816082649251) (lf 123157516910646) (lf 102816082649251) (lf 102816082649251)) (lf 5033730115) (lf 16712016041)) (node (node (lf 10268876947) (lf 3195235) (lf 10268876947) (lf 10268876947)) (node (lf 132504104607917) (lf 131957099724906) (lf 132504104607917) (lf 132504104607917)) (lf 5167996997) (lf 69826572574799)) (node (node (lf 2214830101) (lf 14362386518) (lf 2214830101) (lf 2214830101)) (lf 101717107875993) (lf 6510272537) (lf 1144050660230742198)) (node (node (lf 1351717) (lf 14630469649) (lf 1351717) (lf 1351717)) (lf 9298023808194401697948) (lf 9371950412022486253726) (lf 141303956250817))) (node (node (node (lf 1679517) (lf 3359035) (lf 1679517) (lf 1679517)) (node (lf 15906218155) (lf 136351925076026) (lf 15906218155) (lf 15906218155)) (lf 15369543875) (lf 130857723322570)) (node (node (lf 100615582834835) (lf 3342703) (lf 100615582834835) (lf 100615582834835)) (lf 11363464596172608782372) (lf 6376005711) (lf 131407411994799)) (node (node (lf 4228128799) (lf 16912523388) (lf 4228128799) (lf 4228128799)) (lf 1531963) (lf 14698504347) (lf 69826438225983)) (node (node (lf 125905692598437) (lf 17046683665) (lf 125905692598437) (lf 125905692598437)) (lf 69823216672815) (lf 13060772240729089523746) (lf 3416479))) (node (node (node (lf 1433759) (lf 3522881) (lf 1433759) (lf 1433759)) (node (lf 4228243495) (lf 15436791894) (lf 4228243495) (lf 4228243495)) (lf 8486466157489704943750) (lf 68727060930637)) (node (node (lf 84122774184073) (lf 3506553) (lf 84122774184073) (lf 84122774184073)) (lf 105015777091735) (lf 16040845519) (lf 132507192107217)) (node (node (lf 14966579351) (lf 14362402902) (lf 14966579351) (lf 14966579351)) (lf 33539064504349) (lf 2072781) (lf 70927023841377)) (node (node (lf 100617059377319) (lf 139648178307096) (lf 100617059377319) (lf 100617059377319)) (lf 140200551866551) (lf 129757943210148) (lf 3244303)))) (node (node (node (node (lf 172037) (lf 3178789) (lf 172037) (lf 172037)) (node (lf 8560118005452542083208) (lf 123157382692916) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 106115691323553) (lf 16175145191)) (node (node (lf 5570256915) (lf 3408215) (lf 5570256915) (lf 5570256915)) (node (lf 91880723694654925561987088) (lf 139653010145376) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 12175328513094859710530) (lf 139104127590605)) (node (node (lf 102815008776339) (lf 10201636888) (lf 102815008776339) (lf 102815008776339)) (lf 66524279119913) (lf 6107586627) (lf 679987)) (node (node (lf 8265006124671624773776) (lf 11274616849) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 139100906021045) (lf 123710025162911) (lf 141304359002305))) (node (node (node (lf 11342651529) (lf 3211569) (lf 11342651529) (lf 11342651529)) (node (lf 1053937981860438178) (lf 131953610063926) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 5570650179) (lf 59930565173291)) (node (node (lf 10537345173) (lf 3457381) (lf 10537345173) (lf 10537345173)) (node (lf 3691421747) (lf 136355548954736) (lf 3691421747) (lf 3691421747)) (lf 12249124497688531386436) (lf 13503521126143666798638)) (node (node (lf 10805813403) (lf 15033475168) (lf 10805813403) (lf 10805813403)) (lf 101716973658265) (lf 189124053827608) (lf 16712016057)) (node (node (lf 29140078370853) (lf 15301640209) (lf 29140078370853) (lf 29140078370853)) (lf 1564735) (lf 53332689952801) (lf 9482770506747171569856))) (node (node (node (lf 385041) (lf 3522875) (lf 385041) (lf 385041)) (node (lf 12684992677) (lf 119859653066816) (lf 12684992677) (lf 12684992677)) (lf 15369609413) (lf 130857655943338)) (node (node (lf 118209782161559) (lf 3457393) (lf 118209782161559) (lf 118209782161559)) (lf 11363464596172608667668) (lf 7449731147) (lf 9372026984762366017710)) (node (node (lf 6375596059) (lf 10200743943) (lf 6375596059) (lf 6375596059)) (lf 11584834534455804051482) (lf 16980386011) (lf 14093889002892771967038)) (node (node (lf 8412490009117514285188) (lf 100065759117336) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 96114251522628260181950494) (lf 59930162520101) (lf 3383707))) (node (node (node (lf 1187857) (lf 3227973) (lf 1187857) (lf 1187857)) (node (lf 11879702695) (lf 138552827412566) (lf 11879702695) (lf 11879702695)) (lf 15638077637) (lf 110016382146554406048989228)) (node (node (lf 720660063086346376) (lf 3375485) (lf 720660063086346376) (lf 720660063086346376)) (lf 855785096552431766) (lf 62128917192783) (lf 132507192074417)) (node (node (lf 35736342749209) (lf 15301640199) (lf 35736342749209) (lf 35736342749209)) (lf 35738221977645) (lf 53332690034775) (lf 70927023808577)) (node (node (lf 8486322024707295297670) (lf 105564391079976) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 140200551833759) (lf 16040927463) (lf 3178773))))) (node (node (node (node (node (lf 548883) (lf 3211543) (lf 548883) (lf 548883)) (node (lf 89464347826474012186542088) (lf 15436415016) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 9371810785588483047582) (lf 1071984270166769830)) (node (node (lf 1187977) (lf 3195211) (lf 1187977) (lf 1187977)) (node (lf 16040452267) (lf 128657491050586) (lf 16040452267) (lf 16040452267)) (lf 1044949476048404616) (lf 132507057873069)) (node (node (lf 1269787) (lf 3506557) (lf 1269787) (lf 1269787)) (lf 66524279136309) (lf 15101206735) (lf 132507057660081)) (node (node (lf 87045020344130017658339344) (lf 15704580202) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 68723570810925) (lf 69825498701855) (lf 70926889590881))) (node (node (node (lf 1351813) (lf 3227943) (lf 1351813) (lf 1351813)) (node (lf 58827831861283) (lf 136351522422836) (lf 58827831861283) (lf 58827831861283)) (lf 7121298999747529801888) (lf 16175145189)) (node (node (lf 1220629) (lf 3391835) (lf 1220629) (lf 1220629)) (node (lf 106114751783085) (lf 138553766936676) (lf 106114751783085) (lf 106114751783085)) (lf 129206509461699) (lf 9298240007368015970476)) (node (node (lf 981871590655615122) (lf 12214255621) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524279021593) (lf 1761367) (lf 2039991)) (node (node (lf 2886000675) (lf 12215001142) (lf 2886000675) (lf 2886000675)) (lf 139101174472885) (lf 140202699612367) (lf 141304224751857))) (node (node (node (lf 368669) (lf 3424565) (lf 368669) (lf 368669)) (node (lf 3288703013) (lf 117660227125306) (lf 3288703013) (lf 3288703013)) (lf 111063963566275) (lf 13355938164705535475786)) (node (node (lf 30238247673875) (lf 3457387) (lf 30238247673875) (lf 30238247673875)) (node (lf 3691405347) (lf 139654889193596) (lf 3691405347) (lf 3691405347)) (lf 1712333) (lf 140203907735783)) (node (node (lf 1319069) (lf 15704342533) (lf 1319069) (lf 1319069)) (lf 136902151184537) (lf 1558297154224275530) (lf 208915800236092)) (node (node (lf 88255274378863047984037892) (lf 15704662122) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 35738356211743) (lf 17248821409) (lf 3195139))) (node (node (node (lf 647215) (lf 3211583) (lf 647215) (lf 647215)) (node (lf 3288719403) (lf 131954281152576) (lf 3288719403) (lf 3288719403)) (lf 13893165251) (lf 59930565189709)) (node (node (lf 7896026202252887867526) (lf 3473779) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 846777897163456660) (lf 14966989007) (lf 62129856946225)) (node (node (lf 10805829783) (lf 12080701492) (lf 10805829783) (lf 10805829783)) (lf 855787295844155546) (lf 16980336845) (lf 17114718399)) (node (node (lf 30239321546787) (lf 123155503644696) (lf 30239321546787) (lf 30239321546787)) (lf 106115691372719) (lf 13134568224772871192612) (lf 3195149)))) (node (node (node (node (lf 1335431) (lf 3195163) (lf 1335431) (lf 1335431)) (node (lf 97318121824393) (lf 138549740404776) (lf 97318121824393) (lf 97318121824393)) (lf 96718788228421268288241696) (lf 66527500738601)) (node (node (lf 1204243) (lf 3178833) (lf 1204243) (lf 1204243)) (node (lf 8781505959783715651750) (lf 139652607492186) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1663051) (lf 139104127639757)) (node (node (lf 50031738740763) (lf 3408255) (lf 50031738740763) (lf 50031738740763)) (lf 31339772715033) (lf 16174948557) (lf 9445818464107210014896)) (node (node (lf 123708011454623) (lf 16644104312) (lf 123708011454623) (lf 123708011454623)) (lf 95509714816837451367415836) (lf 69825364451407) (lf 70926889394241))) (node (node (node (lf 319495) (lf 3522857) (lf 319495) (lf 319495)) (node (lf 102815948431523) (lf 105565330604086) (lf 102815948431523) (lf 102815948431523)) (lf 9445602264933327044768) (lf 16712081641)) (node (node (lf 10182728842672787832836) (lf 3342687) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 132504104607919) (lf 16644882552) (lf 132504104607919) (lf 132504104607919)) (lf 1053955576194228418) (lf 69826572574827)) (node (node (lf 2214830107) (lf 12885426181) (lf 2214830107) (lf 2214830107)) (lf 136901614297269) (lf 12617996332616565440534) (lf 1892567)) (node (node (lf 11476967587) (lf 12886089792) (lf 11476967587) (lf 11476967587)) (lf 139100905971869) (lf 9371954918371161194654) (lf 141304224686273))) (node (node (node (lf 1417361) (lf 3408183) (lf 1417361) (lf 1417361)) (node (lf 11879686315) (lf 15436562490) (lf 11879686315) (lf 11879686315)) (lf 1459221259480481796) (lf 13355938164155175485482)) (node (node (lf 84022336846697872777953286) (lf 3211631) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 33538661834789) (lf 1941709) (lf 140203907735727)) (node (node (lf 1302559) (lf 16643981317) (lf 1302559) (lf 1302559)) (lf 9150449853405433594008) (lf 12765570287405265141786) (lf 17249050813)) (node (node (lf 125905692565667) (lf 16644186232) (lf 125905692565667) (lf 125905692565667)) (lf 69823216705591) (lf 6778806307) (lf 3293443))) (node (node (node (lf 1302663) (lf 3375425) (lf 1302663) (lf 1302663)) (node (lf 3154468903) (lf 119861129461846) (lf 3154468903) (lf 3154468903)) (lf 15503843527) (lf 68727060930661)) (node (node (lf 18143619768329) (lf 3424633) (lf 18143619768329) (lf 18143619768329)) (lf 11437260579666835947542) (lf 16040714443) (lf 111225898279995991730552880)) (node (node (lf 12819095707) (lf 12885426183) (lf 12819095707) (lf 12819095707)) (lf 35738222026805) (lf 1843357) (lf 2105473)) (node (node (lf 96218610196643) (lf 131951596797976) (lf 96218610196643) (lf 96218610196643)) (lf 140200686117023) (lf 128108474179749) (lf 3326221)))) (node (node (node (node (lf 1597603) (lf 3178785) (lf 1597603) (lf 1597603)) (node (lf 6789194545579406164104) (lf 105565196386356) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 141300197744829) (lf 15638257893)) (node (node (lf 5570207763) (lf 3227987) (lf 5570207763) (lf 5570207763)) (node (lf 62126769446959) (lf 131956428636256) (lf 62126769446959) (lf 62126769446959)) (lf 58829979639883) (lf 132507057823917)) (node (node (lf 102815008792731) (lf 3539327) (lf 102815008792731) (lf 102815008792731)) (lf 35737953542169) (lf 6107619411) (lf 9445818463007429755056)) (node (node (lf 123708011454617) (lf 17046757502) (lf 123708011454617) (lf 123708011454617)) (lf 139101174472891) (lf 105784551419033653416149022) (lf 70926084087873))) (node (node (node (lf 1368199) (lf 3260715) (lf 1368199) (lf 1368199)) (node (lf 129205167055019) (lf 125356540198966) (lf 129205167055019) (lf 129205167055019)) (lf 5570601027) (lf 9150666052579048063144)) (node (node (lf 99516339626131) (lf 3375461) (lf 99516339626131) (lf 99516339626131)) (node (lf 132504104607913) (lf 136355146301546) (lf 132504104607913) (lf 132504104607913)) (lf 7315497035) (lf 69826572574767)) (node (node (lf 4093911069) (lf 14630469637) (lf 4093911069) (lf 4093911069)) (lf 106115288703145) (lf 8120885273) (lf 2039929)) (node (node (lf 29139809902627) (lf 14630920282) (lf 29139809902627) (lf 29139809902627)) (lf 9298023808194401632412) (lf 1843297) (lf 141303956119745))) (node (node (node (lf 1679533) (lf 3391803) (lf 1679533) (lf 1679533)) (node (lf 11879686309) (lf 138550948364346) (lf 11879686309) (lf 11879686309)) (lf 13758931139) (lf 130857723322538)) (node (node (lf 118207768879251) (lf 3375473) (lf 118207768879251) (lf 118207768879251)) (lf 11363464596172608782356) (lf 7449747535) (lf 140203773485263)) (node (node (lf 6375612447) (lf 17046683653) (lf 6375612447) (lf 6375612447)) (lf 34638710399003) (lf 122060489179290) (lf 1720445434923434078)) (node (node (lf 125906229469349) (lf 17046839422) (lf 125906229469349) (lf 125906229469349)) (lf 69823216672799) (lf 1876069) (lf 3449251))) (node (node (node (lf 1695903) (lf 3547567) (lf 1695903) (lf 1695903)) (node (lf 7449468967) (lf 128657222615126) (lf 7449468967) (lf 7449468967)) (lf 14027382981) (lf 68727060930605)) (node (node (lf 101715094446217) (lf 3539321) (lf 101715094446217) (lf 101715094446217)) (lf 12416639143) (lf 8781650092566125297862) (lf 132507192107185)) (node (node (lf 14966841503) (lf 14630469639) (lf 14966841503) (lf 14966841503)) (lf 68723570860085) (lf 2072733) (lf 70927023841345)) (node (node (lf 127005338443943) (lf 98967321215016) (lf 127005338443943) (lf 127005338443943)) (lf 140200551866543) (lf 1062977070777794724) (lf 3260687)))) (node (node (node (node (lf 303109) (lf 3195173) (lf 303109) (lf 303109)) (node (lf 8560118009301034123400) (lf 125356405981236) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 141300197744817) (lf 132506789404841)) (node (node (lf 10134659219) (lf 3424599) (lf 10134659219) (lf 10134659219)) (node (lf 91882494582086001678942224) (lf 15436906596) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 113813212455107) (lf 139104127590573)) (node (node (lf 120407194820755) (lf 11274616837) (lf 120407194820755) (lf 120407194820755)) (lf 66524279119897) (lf 6107586579) (lf 203416228479026)) (node (node (lf 8265006124671490523280) (lf 11275477032) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 139100906021037) (lf 140202833862863) (lf 141304358969569))) (node (node (node (lf 6198790635083801870468) (lf 3260721) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1417261) (lf 136351656640566) (lf 1417261) (lf 1417261)) (lf 6644392003) (lf 59930564976683)) (node (node (lf 12147957909) (lf 3539301) (lf 12147957909) (lf 12147957909)) (node (lf 3959857203) (lf 138554572243056) (lf 3959857203) (lf 3959857203)) (lf 14027432139) (lf 132507192090855)) (node (node (lf 10537361557) (lf 15301640197) (lf 10537361557) (lf 10537361557)) (lf 136901614280873) (lf 1794139) (lf 140754200363192)) (node (node (lf 55528357437477) (lf 15302008932) (lf 55528357437477) (lf 55528357437477)) (lf 35738356244535) (lf 12987084341976450596896) (lf 9482770506746634698944))) (node (node (node (lf 647185) (lf 3178813) (lf 647185) (lf 647185)) (node (lf 15906218149) (lf 123158187999296) (lf 15906218149) (lf 15906218149)) (lf 1876165) (lf 1941613)) (node (node (lf 100615985488019) (lf 3482023) (lf 100615985488019) (lf 100615985488019)) (lf 103366442524836) (lf 7449731143) (lf 9372026984762097385646)) (node (node (lf 4228112407) (lf 10201653272) (lf 4228112407) (lf 4228112407)) (lf 11584825526706189451290) (lf 15101288605) (lf 1720444884026638398)) (node (node (lf 8412526037914533249156) (lf 102264782405656) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 106115691405495) (lf 59930430971941) (lf 3211529))) (node (node (node (lf 139273) (lf 3342661) (lf 139273) (lf 139273)) (node (lf 12819243183) (lf 139652339056726) (lf 12819243183) (lf 12819243183)) (lf 14027366537) (lf 110016824881924623630434348)) (node (node (lf 828750302635278484) (lf 3391869) (lf 828750302635278484) (lf 828750302635278484)) (lf 1515577) (lf 62128917192781) (lf 141303419363537)) (node (node (lf 53330676293663) (lf 15301927012) (lf 53330676293663) (lf 53330676293663)) (lf 35738221977629) (lf 69825498701915) (lf 70927023743073)) (node (node (lf 1384489) (lf 117659019165736) (lf 1384489) (lf 1384489)) (lf 7084410014100092207262) (lf 15638257831) (lf 3195157))))))
set_option maxRecDepth 524288 in
private def p2474032 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2240438537133602fc19c81048b5b2fd44d989a3184201ac4d78c1d0b5a274c60f876111da1f5447f876513560f9404580890b8210b41b687468ecb0ddc3a3476197ea26cc3b089cb183e30743b282ff17661704610406b8ec2272c60f806b11fe1f54476895b13460c643b2cadb0ec9256e03588ff0faa23b42d689d317ea1d844e58c1f00da306c3b2c739137e1824593406d861a0c945f189a71336035405f895a80d716b44e987611396307c60e806d00d60144026882d13561d0c3a3865f0cc60db44e38afd0eca19542568015024e2bfa57ec5510eca19523b0cc1d0ec2307457e8be0964f02340438b2695fb30742d68c1f13a602340458721139e2bf438a8713184a197c3e24afd93a61b044e38afd184a23b43ea88ff18461d0a57ec08d0116021c5938afc984b182439c83110c66267a610c5331375307e2d689d3183a1dbc60f89cf0f0a30844e54c238cca189c4df4c2198421b1c4e14c21811a022c38a861d1385307e3908c1c8b5b2fd4036806b0ac615b42d64c1d97ea01b403585b30ab216d260dcadb183319bc3e24c178dd2235e485890d11ad3056044808705fe0c1c18989a3133602fc0824c13973a1d1a608c6ad181f1d0c606cb9d0ead302e0468087181318242464c078f8a1ce2602c5230909300e15e82d49803041c2a44bff8cbe1d425fcc0a717f12ff605c82e497cf022404382ff061a0c945f389a697f70d3405f835297f311242924bf78cbe17825fac72f13852fce3c083c917262fc61768bef92222146478885097db0374199810297d72294470890b0a8e1c7c3ab848f0c822fa63568655138d2f9e4cd80dd02052f961b289aa97c7022404382ff064a040c4cd4be18e5a269a5efc1c105b92f7639089ce92b70224043806b12b60394074832d02092f6e44d88ea97b30a6c3754bd78d5e1d5a5cac78317292e0e2e586610d5e1dfc5c185e297ab2e042f14bd3960e178a59ec3c316792f463cd875090eb1c944d947db8fb621d25e7c5830ead2b8657088ba979b02fc1724bcb8a321f0a5e4c0c9178f0efc1774bc58cca1d125e1c5cb0cc2182c2f047c791f61f1a57dcafb00d12f0639789b2977f0af41774bbd82fe0f1c2084bb38116022418c8307176626ba5ddc0ad05ad2ee61b7840e976f1ccc4d34bb586320afc1b782d48fcb1f9402547c595c623ba3e1c7c50f852ece4d383eb085d2ec61c087890e8d221603486bd0ff222b446943b591f222121d9c3b500a60eca5d7c7af166a15d41d54b358ea215dc5b441f983f2087a1d5c3ab16692eb62b88b4d0ea215cc59a4bab899e01642b986a895fb013c028808d0d521c5a3eec75107521f72461c16702e610b23eec56915f915063ee88c311c2191c2a0871e97531b342848714974f0d0c0cb8102970f0e9c170484b90962e1c39c4ba5879e2dca5d1c9470cca24fa5d0c25d00b12e7e3a18b9d965e23f25cdc74d0be52e664a7872312852e5e3ee890b16e52e562c18b9387921d6a5c8c8f1113d226e486889a971f09741714b8d80d20f643fb88d110d12e2e31485f497131a6c1d6875096db13545b64b39866e2ce25c3c7db11ed2e161c882de915f0cdc15b84268ff722bc3e9c0690fa61fea5c1cb810ead2d9e28b857d0a912c8e5918b668d2b1a5402c4b6796ce24ca417c7db105d2e0659788b696ff2dd43a34b7d916e17925bdc69316f3117c2f94b7787be0d925b4c69916d12dd6570884696e7160c3ad4b238192249c29b8b2296e322e44154b41803e00745a04289851201ea5b7c84510e12db626b8756908b24044224b6b8ada254a45cc90111712da634d805896cf1cbc4a14b6586da0d92426c84d121a21ba3ebc7d711dd203647c880c96c723bc478887296c31d6c270875896bf01a408a87f3101f23ec4074b5d96621d6a5adc6b50ead2d663ee890b0eb52d5e15b842e96ab0e741b24b538a161c4a5a8c46100b120b61b887468fb31f644164b4f8d8e1c3a5a6c69f00b12d2e40788fb100d2d263a38b4791da2d1648088fe96872cbc4214b41857e0b62577c3e515dd2cfe3bd8b3d8afe1d6a59dc5130b912cae595882c96730adc2184b378fb6212a59ac3a900b12cce4768901108a0b62598c8eb165f243448548db91de23c446d4b2d88be17e2595c8df11e5209e474882690ab1f7442a4b298c4e2c9e22f848c964b1a243a8488191d22202591c727129d2c165828844906f234441b4b21857e0ddc16a4b1f8ee21ce258ec4cb00b12c6e1d180589633099c1144b17910a23e443c4b158bf217d4266869700b12c2e2798b0a962708e432e4b118b9619843244b0f8ee21d62586c5cb0cca191a585c28d00f52c261c087770e892c1e45c8b05920223b2573cae700152c0e0da85fa917b1f6445e4b0181920bba57fc76906c92bf62b38058898b195c32e8261098a016257dc7f30f93012c3e487e68f871f0c0054af98956196a57bc00b00961f0c47c87e495eb24344264af38c16178a578c7f111f2223a348c25506c51a3e348868f00b12bbe1c8836495db0f3c3ac4aeb8cde2ba61c0874495cf01a43e388fb0fe52b963f9806895c71d0c570c7d712052b7e221865495bb0cd40814adb8c161ce256cc45f15af02fc2924ad5863228ba569ca2f15a30c8c4fc4acf959a28bc18c8a12959b0c1c1868a1695972abc54f860b15592b2653985331521) (q (ReplayFast.packedGroup 6 0x1ea007c00f00f50036006807a8033262c00c48e792ea0062472c9710031238e4b5801891c3264c00c48df92f60062468c98f003122d64cb80189167261c00c48ad92ce0062455c95f0031229e4c18018914b25fc00c48a392c60062436c96d003101c6038801880df01bc00c40398072006201bc037003100ce019801880e701cc00c4035806a0062025c86d0095002e436800a80d322b403447cf915a1f3a444c8ad11111fae46887ea8fa323443e847cd91a21f3241fc8d1107d1f8e46887e28fdf23a43f747cb91d21f2a44cc8e9114520864748820901323a4404480191d220023f0c8e90fc1175647d85d4910f23ec443483391f620ca40fc8fb103d1ffe47d87fe8fef23e43fb483191f220c2411c8f91045201647c88048e3f23c438f48979202238a44ac901114d215e4808856902b243440a4877921a229242ec87710b904ee459813a911b22cc45544bd91be12f238fc8e50e3d2056470871e8ff3239c38f45d5916a1752290c8990a411fde44a85208fdf225c29044bd911a12f209dc815027501a63fc80688fd71fdc034404b8fde012a3f4c7e900951f463f5804a80171f4400547cf8f9e002a3e6c7cd00151f2e3e5800a98371e1460d4b0b8692313a280c0391615034601680d08543020c150429f81060a7a151c0830545061e0408186831302040c440af803a02ba14ec0830539071600f81c4838f007c0e340cf805a033a0f5c02f03d507b601781ec88cb00c4232444d80421132227c021089d00ee04285008037006c01d4503810a140a61ac2511899145619d8b8488eb0cdc61a42bb807211d2061c08d0a29009601280c28117022c15d42b981160ae20ccc089033100fe019803e833f02240cf4b1984822c620cdc0890335038e01a80e281cb00d407240e7806a039a0fdc03703f503a601a80e883c7009c0f1419d811206720fec03703f9078601381e083bb009c0ee41df804e077a0edc02703b530fe0448c3e895f13042574c81830a0c5c2074c7f80ae0eea63ec4a90cb531ee3da86310e7d235e46b875898f31a0c3a84c778952195263ac70f09d21c5a639c4a90da61952638c03d091531be25484f698db0c1458048c791be231a635c03d0209231616a884791e2211a3f9c90111891f9e63086b900d21fcc47d87e70e8619b4335804a98d31a14343805898cf1a3c3a84c6584660d8a3f8c7f100d1318e12a823c98c30e243a34c5f84f209dc1764c5d87ae316e2c3875a815b02b41c482d68fdb012c45687ec98b31c3c264871498af2f5c5ce87d498ab065421647c78f8e002a43ec8e910f9314e135826905d931461b6836290f723ec43d4c4f8c6a1cfa626c1af03c1312e01e80fa989300f40814c47973a1d12622c25106c5310e0da822095e3140c5788068988308e41b14c3f82ca04f40cd4c3d807a2e9a61dc4a7088d30e63dc8c378a261c5261ac1d7170905061b5836302821312351c65f0de11a5634b86948d431a8402b86a29867178c2f485cd089930c63068bd8985f0b141e7835c985b2bb43ac86a5878628ba201c05500a61a92200c40300ea1002615c3d7185316543ad4c17982e2bb2613c7790e7130965018a97153a292c14d83c308192c2e1f98b0a98472c1416a4c218aee15d402c4c158ae215cc02c43b180aa015c1d84c0b94a20dc45324029805217e25fac78f17d52fa616283bf05d9238e471871e851300dc1444be7855a1b3c38a4bc1804a00a42924bb7857e0af45164b27931e01ea571c7210e5629ea4e5c5cb15551fc647c87f0895f110c257406d809a01b42ac89ba919b23e4466480b80d2033c3fb88d11015271e15f82d4921719943a148ff8cbe1d0a477c29b0de122ee2f08ae31175227e47888ba90eb0f2415e8beb0602214e481885105dd1e7e43b88528ec30ef421640878d5a195a036cc1d139e270c3978760809b270c5e08c1d139e01342b68c2080a32cc43ab404f97ca1d6a026cb27136e01ac0468089009a01442bc85c900da013c4e7406d8f3e01b44d98c15176d01b659389bf009a01442bc806b011a02242e4879f00da272c4e9876f136e19bc3a1890311e2227c17f80870a2e14dc4cd8103020a031429180bf090a268c23183190a5e26bc2c587a513ad01b63dc87b3135e273c18c8be700d91e7e035808d0112013402885790b922c9c4db804f0f3e273a027c04f10e91e7e3cf860900d60234044804d00a215e42e4876f136e274c59389bf010e302c60d85231396270c24587a108c611c44eb89b30b16145c4778743120623c444f852f0a6e031407e899a91df0234045865f0cca1c4435f89c68f3f01ac0468089009a01442bc85c90ede26dc4e98b27137e2fd44d9804f139e1ce460d88ed139624043d088ff13ae1d0c3a3865f06da23ba027c5170ede274c4df804f00a21ecc3cf89cb0d56275c337858b0e8623f448688a51216151c3ab8bd7091e2fa260fc82d168e1ce25f5c3810e8d2f96598873891df162c28b88ed11de23ac48088f1121a229c4888be4964f2c9c30b89c297cb2fac2a4875b020e0ef41ac8be491bb237c46e4c1d8e46270a5f1c61716f101b603689a297c312b432d4bdd8d262ece3138b7895ff0f0c3ac49ab8cc2256e2e585e28feb1fd403448b1916622c23eac6630e851d8629989b280d730740358bdc8b5b197c2fa406b97ea26cc03589af0b5a) (ReplayFast.packedGroup 6 0x24443eb872f1a1f2abc503831d0e71343630b8627133d33066608a689a170dcc684c1bd05a933e639280ec99ef007400f82d8933f1d6c1e18cf717ae2ab24acc727148103b6076899f12b2335a663cb731902275e3ed891692b3331c4ac89d719f1341622f8d03814e1492663cce5198e330c29a8d0299f3117c3158cf89a07340c66a83c316e6244448b884710a21f6c6824d0785360c542064d0586de0afc315873f05fe1c8c393840d138e281c51c820105d9340e315873f068e340639189ea99ff0d1c39f415185ae0d74640840f025e024c0a88cfd822a02bc400881099f70f3c1774cf7928a270c5318cd315552dee31285f4933f03b44cf897116f633ce5628cf1953a14cc53f4b7b996a2dec53d89ff063a33cc48887d70e721824308845f19e229e2679cc83146233ae3988a7496f733ac65a8cf719e624443eb8cfb15320c7439c896316f533ee29989cf12a22abc22f861719f317e42f9825f184133ce6798895108a0d546418c9919f233d667a8a3299f30c745a0875b07860f441e987570e3214cc4bc89b9127a26ec52f8cd3152a17442e986410d72153c3fa81110f9533de67b8ceb99d6280a67bc2bf19e6225c28b8a810a662a2a67ac731150933ce1aa88ed121e326418e873912c614cc5bdc60916f62a5a678c6930be5326664c8ca98e622aba076c0ed159230765528723153d248614a86ee81db03b4490899f95362b0c499c53314f9248665a892114f624d453f89ff126626cc4d8897314320c74307899f03822d0c15f88ed11d6296c45c8845165e334c16a875b0eae29dc1ba837307a60f442e586b90bc62b9433387c8924325c465a82bf183a24846548a8f126e25dc4da8939140226dc54581c116860c74307899f14ba23b44758cd3117221145978a870bc60b54677c75b0eae1ae4333866906ea33b61e983d115f532a615f8517102a23ac6548ac5133e2842654cca919d714cc5064ce98e62281a654c2bf0a2e225c487875b07862054475899f14d2273c4a88cc117ae2e5e5d78abc933f0c746544921983a32d44908533158924862e58ce9133e24845068a0919a632e44fe8ca907862e5c4754ce9968633a42998a6899d3172c2998cc192a2273c6698ab6983b0afc65a8a9d127a26ec5018a8115322d0c28b831d14be32a466988ed152a172c44b40ed996a307449a8a7f14fa27fc49989b312e629bc50c8b4303820afc52d8cd314ee172c6608911108e214438f851f0a3a1c9c51883cf06060bb417789c705b2079c1ba87c30ffa03b40574cc199061c9c5184c1d983a2a3c49b8977127228044db8a1b151a2d0c0e082bf14ba334c54385cb1982244442388510e3e146428d872714660f3c18182ed05de271c16c81e701920dd4673c0af0f9a200a60eccd7183a33963918a20983b145c60e8cd099c31c9c6704c1d983a338e3918ab2983b0afc5a1872719c2244438f8c1d19ab1c8c5314c1d983a1c8c5e08cd499c3320c66fc72314713376393840099b7044457b4cd990021fa266bc723156133564e58cd38aee15d434783ab0ea1202e1e8880a901320243fa4cd18e46281a667c72713f133366418ccb912e243a664c7271469331e3918a92998b061c3e8881a89b300c426c84650016220a661c72314e933066418cbf8e4e28ca65ec819030d32ee2e68cba96870f0c48e8b430eb532ee2e78ae6997332e4191831913ed32e64fe831d142d32de65b8311063a284a65bc9f7060e27e248ec36f123932d665a8cb71502162c5384cb78afe160c5374cb5953a29fc2be8a8e99670b141764cb1845a1962657c4e709e2122a656c3bf06e21032655c239028132a639c8ac90c1e280c29989fe994f13fc27e8afa994b03041d282e09947328c4fc832713b9328e189831113b1328651d8665146d327e554860f1421327634a805908c217ea64dc287051606ca64cca3f14aa320c5624c97847231a432b4c9598d21952649c07909da197447d823a990b06142df46a58d4a3212648c3c3079e28ba352c75b19061a92645cc8b191f2aec3328aa8991b320c51e8bd71475322e55d8bcf155132264e58c878cca1782642ca45172628b25e7c5cb0bc100a65e78ab50cca2a8a013c0270051320e1e7875a8b5f13d436f80750b6516ae2d780770b553136039806f0b651c0637c87010ca903960ba80e49307116c2424975930625d261ac60d0c222a925e7c6630cde2a825d6c951139e0162575ca910a7227a24cbca3712be284a4c9c9e5019228ca4c1c98314e214dc4f3498f829614924a6c06b0ac225324c5c08b04b6261e1278656930714cc29c89e292ff237c29988e69293004c4a4497b8eca1d0c3378a1e92eb2a6453d853513e125c650e8a190a66289a4b6c3770cde257c5ba874492d7195447d86aa92cf17ec0edc1af03b5258e308873892bf0704590494d8aa2159447d8058929302e4496c2e305c209740ee491d857e0c54486c1c105a924061df8309081923ee32a82550cb9076e12881da91f31ec45d648f18f1a2baa474c775179d00664a6801891cf24d447348e592622392471c92911c523864aa88e091bf24f446f48d192a2234245ac959116922ce4a488b2915b249445648ab923a22aa453c945114d22964a088a491472484451486d925a21b2019c023006501ee0138c34807f008c01f401b80fe00ac00d40118022))) (q (q (ReplayFast.packedGroup 6 0x4544088813100220dc057822b0c861c7c3f780031b1e14e44e64d3198c2240c47e884710aa34c26c8cc6116ea02b26c7c5850b0e0afc1bb8765120623f44238855165e0b5c1ae835b0eb202a449e4cd999b202ba6c6c8ed1b172d143b24ca9879e32a44fc8d831b131c9c5064d83879e27e46b2c5331ac932a61e78cdf01da32a46c14d17954a13ec22f80a705b606d468b8ab70d5e2af46c3c6270bf132a618e83cf195228fa25ec7eb097a200c00280ae9b0b06f416d4d83815632f41bb82bf108e0b5c05383cf0a4a1c9c22f89969b030f3c6c0449387a20f4c15f83770b0a1d543fa8ae50f961f2469384930cd617443234d818b0635da66fc72719bd32f6481876481570f3c05585b9934a061e39889c081570ddc15f87651206211c16b80a7138e06dc0da895f09a633dc48388b111fa2cbc42a8905118e1f5c1e883cf07a614fc27d8b1f030e1844024812d015604d4098835f0b7225a4578c731130116e62dc85bf16da2bc22dcc7d7163e182429985850eaa01a43fa88390f9608ac2e8871f087a191c32f85b90e6629cc322c45f0bed16e64d38929146e2c5451e44fb954a113e22f852481bb037408041878a66061c4b9872f1301061e1bb8903108e271c0db895f057e0b5c2698cf7120e22c447e8b2f10aa241429c83c307a20f4c22787c910322b940c3858516da16fa227c53907860f441e982bf06ee113c3ab84bd09f61ae42df8d27197912f63f58ae51006349c057809701261c7c321835e889f14e41e883d3057e0ddc2c285b90fd61f4c572880310fe349c057866b000e025c049844f0e3e0d7c32284bc9aff14cc4c64af7836e2bda290c0050012148230dc2bf06ee1adc1398a9715260d6c30d885910ba211c48489c712be1d140da85ad152135f61818cc89af7190c1154d679ace32da6bcc3cf199d35de3938725146135d62e58a229ae7288c3578a24936f173c2e687c681db03b44db8d718ac62a6a6b7ca970d5e2a52405c3d3101525661e789589adb29b41df8a429ad71c9c5214d69902a22dc2f14d678b06359639989fe9ac701fc041820a9ac3356451f4d5f947e160c6ac4d5d8e5e2aba6adc26d04ee08122ddc5bb081d20261778c5f101203426acc73314f5355e3928a769aab1c9453c4d538e4e1a926a8caa30d5e2a826a7c5cb14ed353639289349a971c945394d498e4e32426a3c72514b535163918aac9a871c9c4b44d418ba21c7a69fc5831a7b1c944ff4d3b8462195a69cc36f02fe103a69bc301199d26de07689b71a17158c6854d3582d610b2699c011001a00da698c2d702620d72697c73314f9349e407883304560d7c04981149a3b1a046864d178d1a17ea686c6150be9342e6778ac299fb23ac5978c8314821cc45584cef8a662e5a5ffc72f14f92e5e68b8a7c968719c427f86e89387061c2df484b8382183c42589c6937f07042f449b781da267e2b18cd682a3245c3ed890f10ae244442382bf07860dbc0a8493d84e62d7a492c09319f9222e3578aec8fef0c74269c2bf1a1512ce21f8b430b96173c3e3800b1032222c0c385bf0966134c24e40ed81da267c3fb8a9b127a26ec5018a91143a070415f872515320c74307873911da211448e8a5f19a62a542e58d228fef267c0768d1d0fee27dc50f8925134628a450d857f136e288c6698a170e4a289c307804e936f15fc4fb8725144e183c686860f009e285c4d1892511d62cbc5eb8baf1449250628f87ca809f0f0c191804e8fef34744cf80ed057e1fdc6978b97063a26dc55389bf12822a0c550857f19a629841e1836f0eb6244448b88470fae1f6c16a89c30e7126de18e860f0e7223b4422891d17fe15fc49c89b7151a2a1c6698a5c97ff070418e82bf0c1e1ce4476884505aa23ac597875b06ae2ffc5468cc1912a348c38c854897ff070418e884505aa0db4307884505b2029c45c852508922ffc2f4467f8cfe012c4654b979a4e2e5c6778b430e4a3302697cb8301d91fde07687f7170534b63928a0c97071cbc50347f79a3a267c07687f7151a2a9c2bf8b830c1e33ba5c1c95313a226445c18cef8e4a2b0a5c1c1c10b960c7439c88ed11d622e44228b2f0bc633bc4e347f78fee2e0c5cbc57f0e4a2a2a5c1c7f717061c945528c3516862e5a695c9c113022bea5c1c7f71a4e07045c18b430e4a2e5e4a889cf172e29a2694ccbf1515349e3928aa48fef0afc293831d1a4e15fc5418937136a172c0e0860f0e7223b445c8845112e178c2f282d505b2025c3338669086e0dd43fb87e49a4f349c307872f153d349e18e82bf0e7223b44758b2f0eb62f5c1e18d270b9607046914d27978226fc5518baf14c1349639c88ed1a4722e442285e517f20b624cfc0ed133e348267cc5f519f2297a690c72f1525267e4cf80ed1a3a15fc68fc72f1509347668c80ec9a37174428e8896933f03b44cf8d198e5e2aca67cc1b5176901460288738933f33e4076899f1a2f1cbc558499f933e344e3978a209a1b1ce43998cb6933f34344cf83c30eb6244448b88470fb6344c5da81b51659344e1b78a0d1a260c5434989c7036a17d2687c36f155e281c68783191a2b2ed44e1c2030819267e686872f17820afc5578a071386267c18e8911108e117c2928c21014e1a7c16c81b50bed267e4a289c314c62ebc4cf4d13941a341c55e4d1185361032686c6091a1a) (ReplayFast.packedGroup 6 0x9bc0d3824319f1054629f8d3702a110ee21d8464896702ac2598cd70156000c3d587a7097a33bc488890f122e211c3ed8d0b1a1e0f0c1b78d069a1f1eac66a4d0b90ae0afc54489891296299c1e1836f062a103c20682d7138e0d741ad84d303060a4c04981b719f302bc3fe88310f86346c1154cef815633bc1e18dba99df000c05587ab06aa29742bf8d5297770f0c3ad44bd800602ac3d584bd122e1f6c6408a63122e1f6c640872f0a6a296a27dc4e5018512f618d87a70f56352415f875b0eb22d842bf858712ee26d452e8a8906de32046db86b710e61fac423881317760b5c05481148967267c0554359857e0dcc6c240ab8156283425980030e8213ec1818a3f139a26344a78a990f760afc6af84bd1516367c3b283d307a223f43998877165e29ec3ab8517102a151c1ac8641154a2adc5d6c45f0c4e2e0e34085f2897b12cc6cc84bc8fef200405744bd8a7e02ac50684b300061d043de84fb06062a6418d8d5f05fe27344c687bb0dc60ddc15f875b0eae0f4c1e88765120623f4483884710aa22c42b08565175a08fc68b81c105b61fdc3f884bd111e012409a85030b7d1fde15a87570d5a1d6c1de89cf12a22db435c85bf156e05ec634842704a6195a27dca0d06ee0afc3b28903108e0b5c4af80a709f502ae25980ab14060c7469640ab81560c746ce40ab896636640558d8316e62e0c4ff40ab89661fdc2bf8db1015634c40558d928fef0ddc42582bf19061d9448188471b520b5a259c0030fee244442387d709662a6c5018a99063a1ce4304860f0c222a4454b86930f5e33e2653c5fb03b6196a259c4b319de36b2259c7f71a1633bc56184b3155d326630a86930be912ce64c8a0d0006329c545851709652e6e55b85cb154912ce48782bf112e26344a78915116222542a485470216044408784b3154a185c22f8b9a99030f0c1b78c8099df33bc6878a070a66345639789fe9a1f1fdc48887d7122e1f6c4238003063a1ce429986111a2a1ccc3978a39155a0f3c3d78d0f14c53456308831d1b8636241b78d14994f1cbc53d4c999aba03ac4ba4b97879e2c023fbc7f71aca35c46da4933821615223fbc355172e32645cb8c830fee290439989328fef2e5c64187f7126b33a44fc47f7972e1d6c00185630a7236f4641831d1b7e184439c88ed11ea211444a88b10fee24d44e1c9a50e66370249acb410eae1ad45eb86ad0eb60f0c1e883d319061fac40d8533126a1cbc4d9c733147124d64d98a7714de24d44e1812d02161a3c2a5848f0ca9270e65389c29b7f25a43998dbe9b8b04fc05080249b87296c3d78a789b8314cc4d84dbf9afe25ca6dec5331b1136b66d68ac29b6f0afc1b78c8106ba215c4384dad8afe158c5454b978b062e5c2bf8dac9b130f0c6c44dad8ac6347c65a4d89879e36243d78a5b0e6632426d3ca2f0e66296a6c4ca3d0e6629e26b2cc83146a1cc45494d298e6227e2682c833045533ee39989b097770afc1ba8bba81db088c32b40038006339407649218d6e248265dc3d307a22b925afc2c519f5268e1e188ac81db000c0768a2b1346244448787d7168a289c4fb87430cbe2d7c58f8cbb196d268e0018a2b143a268c6418a1319771ccc4b84b5f8c12183c5bc8a1e9347160c6898a1886b3240c47e88770a92151c088835909ba32ec38f48ad86e20614207480b93460034008800f1159000e076800310151246248854690172844321cda714221d9448188471a09000e00180ed1aca362400180ed06060c743218b5f1b3e34a2321cd89063a0c0c5af8d890606337c6c48303063a0c6c07680030c860f441e982bf151626344e68a3f0eca240c47e8b9110ee2cbc3ab873314f6145c38f85470a92137421f81110fea202c4408da188ca14ba6c4c00301da36846b2ca031402367c1e789f91b1235945014da1800603b46d68da11b6d36ee3ad8db98e4a32d26dbc76511fa2cbc3ad8db59a4232d26d9c60916f136b600180ed1b5a367c6d88a8b1b3e1d9447e8b2f16e61c945374db18a66347c5374daf966e24243b24dad879e0afc1bb87651206211c16b895f1b53029c6d44dab828e04126d4c44f146e1cc454f4d9f8afe366a001c0031422367c6d3c303063a290c3938ac482b3056404c81149a0b0afc1bb8d049b4b212c5548da3857e24f26cfc00314220afc07683770eca240c4238d0585ae257c6828aa8800714fc07680031406368c30d8303063a2d7e6cf8a348c3726e44bc82bf06ee34b454c8765120623f44238855165e0b5c1ae87590eb62d8409880930c3605745af4da3879e28d46d0831d1b3d36861e78a351a5a367e3938a989a5b0afc1bb884b152232a63b28903108e24f668282d6800714fc0768ca9000624f46968d9a9b3b359465b4d67801e228a696c58313fe359c696493d9b3634c44b0899d057e0ddc2c385850eca240c47e884710aa2cbc16b835d06b61d64049893c8007000c181831d0c86366e3ad8d999b16243a3f7c00f11a1190e2c18d771abd000e29f82bf06ee34c46c98765120623f44238855165e271c26982d706ba0d6c5b987590eb606dc04982730b0e04544088813100220dc057822b0c861c7c3f780031b1e365e39289b09b2b1ccc4b94d31857e0ddc6984d938a7e0afc1bb8765120623f44238855165e271c26982d706ba0d6c5b987590eb606dc04982730b0e)) (q (ReplayFast.packedGroup 6 0x32fc2c58d7682a312cc5f984651392252c4c48377057e1d9448188fd108e21545978b2105ae134c1ad835d0eb22d840db809302ba09cc3fa80690f96156441c8a890456150c6a04031804e000c01881a709260544181885d147d05462ea81a7092627344c68377057e14f42c785910eca240c47e884710aa2cbc59084d306b6343c3ac81b702a121763998a7b0b1614f60d384930a79216e33786e88bab069c24983cf147e14f42c58d588a7b15645454493863a124a018c027034e00c46cd83cf0a7a0c746b0453d8926357453d40318006009c0d38d9b00620c7418d89cd131a16dc6cc83d107a61d5c35a87f5113214f2018cdaf0061150647e88770a8d124642e8908806315646cd8d9907a20f3c59081b709a60afc1bb82d712da1d5c5eb86b50922150428b85d5104a07b442d8cbb006200b44c6852f17b6258a42dc07f010627343088963165608222eac7ff106608ac3fd835f10b2216c38f888d0baa10fc2a747fb8222042c05745419516124e6c6896289231d5c35a8bd707a20f4c59081b709a60afc1bb82d719ee02b405484930a2e1d9448188fd0fae21dc4b1898d139a1fd467684910f95124e1e883d3151625dc4da8963197623b442b8d26834f2af418e837710962a8c15f8ca8804f000c013856d141d009e66082bf0006069c013856d1322274455f8a6b07860dbc18a8492804f335c6a287b7057e1c9c013854106061edc39380270e6e24e44948911113e1fec6a589458c1a26aa494c2bf0f6e1c9c39b80270a8224e457686af0ff71edc0358d571a9a02322cbc7fb0b2d15060358929146e2514046860d14761abc2e586611356150445b493980d60afc2ca85930b1625141e78b991a16244442882ef196600b429680cb03d2079c38f89390b9617444de8ae69a17162c57686af127324e42ae8a86927302342ae8938928b157451941a7998225140d38cd5062a342a0d3ca6707860dbc18a875b1222245c42388510fb6271c20682011966069a4a2ccc1000635144a28cd6935707044d549458f6e1c8c0358027153e07043068945011a34644e58911113e178c3308aaa9a332f5c55540278f6e01ac31580270ae623e2660ccc11a32283a046c573011934165e18b8117ad124e2498d049a5f22f43fc4d2d810a020c3774d0f87a22d3635b87588d3b1a745a64ccf9ac607044de4089832e0ccc215406b80d602225f6c19717d9330666080031a32333a046cd0f18cd0226044808d0b9133f600d82078416081c13482a09983346467e8cc09a3315b40014d178cc21782687c3a91829342e1e18d0513ae1d6a683c31d062a29a2249c87310e221bc4238857165e134c4e3835d09260d6a682c36f1a2133e6531872f14b5333e5588ccf17fd33be29b8bfe99c30f3c5208d2f199f162c664c559151933065618abf063a258a612cb45105924961bd87e50cea1d0a1bdc37b0e8d000e0018ce512490de61bc8b4b8cee1d12492c00312492c0e136827704112496510872f12e124063988cb68c870de43a241158642061420840038156284432180ab00062b1c08a8a110f5629b43d38ac105360dbc4928aa912022472492ca110f5629b43d38ac105360dbc4808a110f5629b418a836f1b4524064228871120235aa30dc4ff09761ba225ec5d10f9504560558a11158a0c745638003022a1ebc536836f10962aa4349861b11da211425e461b9b661ce225eca11158a0c74536836f1b4904560558ac7022a02ac30d411581562b14508831d1582184439c88ed108a2b1c4ca8957057e04544928aa90382212c16c83750ac62a3c25e8d23022217342e78ce6924b02ac508831d1582184439c88ed00061d3422f8845057e1494053883796060b6230dc5631a3232d208ac0ab022a2b1225ec1c10ac6330454741158a722a72055c115000602ac25e8a9b140620dc6be8d9b0c3614fc6dc48ad908e0b5a41bc0ab022a0f3c66444bd940626e44bc82bf06aa1eac3d38a5f152e0f0c1b78315184a21cc438886f108e215c59784d3138e0d741ad875b09272d843ac81b702ba09cc0a8cae50d5e341208ac11502a202ac2498d9916e634f2249c0ab022a35e21accb7505ad05663978972822b05441bb80ab057e04540ac857f0b0e160c6a48359092634c43b2890311fa211c42a82d7124a0d72249c3150606369a1acc765057e0c6c6c8857f12121f6c45689ad12de363a0accd491b3504560558151000612f42c185870afe1ed41bb82bf09263604667811506061d94698890311fa211c428885505ae0bbc1ae809301a22d2c0ac41158b0616142c3857f06ee0afc41b8ce10eca240c47e884710aa2cbc1ae835b0eb21adc35780690fd620e44098359022a011c098822b036e0b6a1acc00501260d641154ce19b2a25a241bccfb1349124e2c3857f0f6a0ddc15f831b1b22333c2498765120623f4423885505ae2c84269835d06b602a40db8115102620dc59787590d6e1abc115449386360afc6c88377079e1d94481890511fa211c463885519ee0b5c59084d3015206dc6a185830afe365c2494ccf8b0635525f9c3cf034d12f605581510967366467044658606069e3938a3c82a302ac2598d3f0966000c0558a0f0f5627f41e187a71416258448f875b1222243c48b88470fb632040a88a01199e0afc1b783c310ae0d74088810b06b60c045f989c705ae) (ReplayFast.packedGroup 6 0x94c02c4dbd899e053402c49418a3a25026ddc573182a2da46dcc39f0ea1269e4d3800f001a00444714db78f5e0adc38b45bb8e8e24243ed85ba9b6b36cc535877d158d36ce3b8878914d936c6010801f0bd1232e02588cb0cf925562ee895493372b6c5838bc29157266c0078011001a22aa5e0c2bd06020bb258ecbc116390d5e5e0835697432f045d0404d9782013234ecbc10d391a365e0868c98cf2f046334cd39782334a5b5cbc116d50dd65e083748fbb2f043ee4d33978234ca64ecbc11939325e5e08c9699572f046554071978201c2626cbc1189932565e08c94929b2f044a6406f978201ba01acbc1006901ce5e08072806f2f0401b4039978200e2610cbc118411a565e08694982b2f0460a414197820502634cbc118d12cd65e08b3497572f045d54b6997822da25d7cbc1175d23e65e088f887572f041d54b1597822c5202ccbc100b113165e084c48d1f2f043474daf829a050c1b34dad8b161d5a260c4c1095936a629887349b4f094411d4da584a20b926d1c1470335367e0a1812698470c1c15e8c230e7136760a58d9985c20b9419f81dc811b2f040464d978d7e181a046c7b1011936560dd82c105b1364e6d78b209b231b546704d8f8b16013a6c6c58b17ad36261c287469b0b16443ad4d838e6218da6c0c58b0eb535e627a865482af05540ab875a9aef10346b8c7451ad72d14438426984ea09a20d4c1a903420b52134c269081934261ce82e486fb0df46844d6586fa0b54123840c9ac321c46afcb4517d5357614684069ab3211c42887db05aa0bb41008d5787021ddc2064af7837a2bda5dcc301077e2ee26aac6af0eb1354e0b380e89a9b1d6c5b085969a971ed4317873e9a930d643a243d78d721fc20b0c3d705de05843ad4d438cf21d0a6a0c09302252d2e1c38b4a9a7f15fc3ad8549077a041c1b24d3d871a218e3e888629a7314e4455449b886a126a1c5c7d110c60e2a69bc39106c50f061e08d3898b70f4c62d4d31882204dc2064d2f83ee0aac1474d2783860df416a4d0b87aa317c3ac4ce1846e195a668c3c905d9332628b85469983144c2464cbf8c1e07045e9cbd30e7132f60bb817106cd32ee2e685cf0f8532a6082810102ce067227dc48909f612323a5c81511f90e0e33d83830e95256e0e1895a8d1b1a34345805898c70d045f9c0bf05c12f6e317848c97430eb41d78058963b1d441d683af16392dae3a885f5029a2e825a8c51309152ca622082ba9637225c4274b0586ca094c1b54ae78dd2236c39c49d386ca0da41428c62939f075c2fa485387920af44298b08935f243c5a289ae93770bbc1d983c70fe126be3c689ab8cde1d0a4b6c89f108e25662f189558e360b524a8c32f065a25d249cc4b5089924d669785e0926326ec007800d11bd24a61c3867b0e8924662e782c1112d24063378b9e8a7b2d143a140e382da038a1d9c2ef04ea0bc21bac525029a2d421abcca51635022601e848880d7183c39c404d801e004401a4023804e000c1aa804d0e8202241d987b906ee0f3c1de802306ae212c0358a3e86af008c013800306aa01343a0808907661ee41bb83cf077a28dc035c06b0a7a2462035c02306aa01343a08089126a0eca011c02700060d54026874101120ecc3dc83cf077a0dd40118a3f0a7a27c2011c31d009a0224013800306aa1d041d987b900d61d944818847164206d4313835708be008c48085f686eb0d54026874101120dd41d9491993e227a4425c31d1095022602683770786009c00180891a0e24c44d78a6910962984313845f0ade1d9434a89030bee211c2eac1b51641022601380030f7201341bb83c3079e0ef448c89350baa24a44258088926b000c01387b900d60134075803f0a2632f418d88470fae257c5528b1f0c1214dc2458a9f08e229ca48cc0271232000a044ca3f011227c2494c2ff063a10ac0cb89f09233189c28987b900d60d5c01189190e2e0ad42b7856b00b10dd600180270f7201ac1ba49198f7201ac480c56f0d290136001804d0ada256244cc58f0ead21762c58a728bab298451b808913d101361e18027009a25444e78ac3175e29a2026c003009a15b467044658b162ffa026c3c3004e013403ec91900fa27445d789ac87a323b439c404d804e000c02683c3079e0ef4013800306aa0f442b68a4114d61ee423289f30a7b065c199842f04b215bc1dc4465863a212c55389d306eb03ac1ba43d187860f3c1de83d10ada290453589f30f7202221e8c0eb063a212c2b689d3154e0dd601f835686e70ad438943578a262ca2026c31d06e62dac1ab87d70e72183c0a8853f0ada15bc026895515622a9c34a8be286e715b44c8435792221d5c454835706e60dd41e883d30dc605442328ced0fa6235435e84950a951196488875711520d5c26e854a82a315b46644027804e00c4505815108c912ce58282d688cb1194249ccd11419090e0d18243045511964b0899d06ee0afc6cc875b1a1e2d846c588ed140e1d9448188fd108e21541ad835d02ba1fd4410890115b60b540d18243038d069e3058a04834b06940e34151879e24d2018c027000600c42598151034e11941818cde88cb119439189c088cb0ddc15f84650eca240c47e884710a221545978b2109a60d6c1ae8d0f0eb206dc0ae86af045620e4034802d05de350a232cd9916c1069e25983cf0ab2)))) (q (q (q (ReplayFast.packedGroup 6 0x29a43bb8ac488a3114424384bf088d0e9602c82010749394e0e58e529db3132c1004ed795ae02fc2658c2117423b560e982e699b7042c66d4d118f260c8c6884ed38f361a62768c6171cdd3b3e5018611152d1246248835c9d9b2d1c6f84ecb8702103a764c78515813b1e13f87129d8b003400888b49d8729b43c98ac09d831c54386825b0571208641087e891cf0044006800f11cd3afe52d879514e13af63c48ab09d7718445034eb983b237242fd446d88da14c26b2c343103b065c07f43d78d760f5a1d2c0bb05c108061d283a300b1071e1c08269081a0b546b2820103d620740e34eb78eee240c5f54b6f881a2dbc16a439f873e319275aceb513c20c344ee4eb5864a0c4c5174699966a1a64759c7511d6315d45d04d5f9abe243a08ac79702293abe3d58cd29ba315bc634411585360452492c1cb05bd1a6634c8ba086f323b44758b45165e343c75783790d6a163c6e8437987a60de44924eaf91d62cbc68788ed168a0de43ad8b610b2224963f889249d5b0da40b78126872b0e541c9805887430e841cf80589d57125457d4ea9873e30825fdc2df17f60b926ddc7ad1b7522163ac8b611109092612682489d4f0c2416381e719a13a96093805902de0e7c11783629d470bfc1718cb69d431b0c362800c9d3f2a7c3078a069b7b2a9c3078a0e80db01b46de4dbf80da36fa6e4c06d1b9137360368dcc9b7701b46dd408d80da023258ec06d16392e860368ba08d3b01b434e468d80da1a32633c06d18cd334e0368cd296d701b45b5437580da0dd23eec06d0fb932760368c9c992f01b464b4cab80da32aa64ac06d1929003e036800e801b01b4006401180da0042610c06d18411a5603686948a0301b42804c1580da30520a0c06d028131a60368c68966b01b459a4bab80da2eaa5b4c06d16d12ebe0368bae91f301b447c43ab80da0eaa58ac06d162900fe036803e80b301b402c44c580da1312347c06d0d1d0e2e126838a9b3f0da41b1816f1b3d3a7630e86c908de181a74dca8d1b022b1a74cc6830cb13a5e03685650ac2016274ac32d1d2702fc1ab4deb8b9637aa748c25d03c13a3e0368ba10ea23a3612f82e48fdf01b400887ee964f01b42d385a9164d3a2e2be8ae29d1301b40eb89cf0bf213346e44e8795820f245334dcb80da372a1abc06d17e60b8c1ab8e8584ba05341db47ff8ffe2062741c06d0d1e195a6b3c06d0022359a740ce810f0a1e1c54b4e8195321e2c55e4e7f8f0a1e245334e7d80da15ac2b7805897a7182c5e9423b8cb61954143823a9cf701b4007800d002221b273cc7670ca939de3ff88069ceb1ca45314e7394ca1df455b4e719b6a2b0a737c06d08be17cc2fc898f099e097c02c4c7b868a31ea275c4eb088a12b2736c017094e08f2735c06d094a157c02c4e3f82da38fa734c2330cad38963198e249ccf0c4c5094e658f72375a40ec8231039398e0cb85c89a833094476415d8a9a151c0ae8d409cc318cc38b4e5f8446098a72ec06d0e1e0ad460a4e5b81a601ba5cec743173a2e4a72cc6d51441395e12782b89cab01b42e1819518d21c4a57fcaff173a37c2729c1f30439394644b890f0ebd393e2ca875b02be14ba726cdf11c972e745dd4e49965e21dc3ad87570a8e09e426e8884990f172c6434e47942a0b145094bc786022f1a3a5c74b0e85391652681c113f5265e4cb89f89c8705cc1ff4e4194a619bc5264e3f81460492026c06d001a013271ec4e3097e030a71dc06d001e004400688e09c73197c32a80289c6f00f41104e25807a087a699c06d1a65008e1668022806307fc01840278ea6009a055c2cd015537be1858dee991318e4644495b8efe389236ec66912b51b6e36d80790db9008e0ff802280631d4c0184d8f8efa363a013c2cd004d02ae3a980aa90a70c044294cbf863a32fa4d1c78f134534ae4a18d2a9a0b1de46824dd38b96374a1bec31506f932063c18c8089b310e426c4c9389ea324a71ac77717d524e621a89389c671c846714da7835e369a071c0a301c5139624484e5091938c6036800f001a00444534e2f80da003c006801111c90a2603682889a67003c6994e2d879e32ca715c38118070c046014e2981520b62713c5fd0cad38962c18bd69c47161435a8dd09c431dd43a14d4986ee35225b2c3bd16c9387e05f833d05c538761bb87449c371ed467f4863835e07721c7c863071d386611c86569c2f240c3a24e15917a23cc39c4959917221144ac4e138e56384639089749c1f103c209826b053d383615e82f09c1722542a34e098b9e06842f14e0786722fca636c2bd18d9009600a80249c0b304c3ac4e038cca172c5e285e306da06d416f4e01864601aa618c6730fc9235e35788d7186137fe110821f035a07826fec7830afe2e4a6fdc3811bf30af416b4df7861a0bca6fac61d0d8e30e26f9c6b707aa2c3a6f8c3710e89135626a84e10dd137be1e48b00849309242064ded960e17926f5c6650bc537a64488502917719bc45d4de79ad6103a6f2c517199636026f1c3d50d6e1d726f0c1050206027c0744ddf838237762f2871b05b1376e2458b290919376619482e09baf0adc3874dd5873a0d8a6e9c6610c8d37463bc87569b9f08e432d4dc985c60b7c0a48dc89b9b0b7c6e5c399073601626e4c26100b1371e11b8363051a195a6e1c26b169936fe1b2836b029a) (ReplayFast.packedGroup 6 0x313477a8c7309ea19640528da7049e0bd417c8f53042e3c521ffc76b12990fee0bb84190c5e0fec64985b287f705dc3b1876b0b4e0dcc1fd83fe85f738440518479090211f42ac85650a46158c74b84531a720bec20b8e9718fa337220bcc7d0e4e105a63ec07700ea3c5c7ae8d3a882f1eec20b828d080a106473c800d18e612a431b855705620cc471f8101187e10c44efc2530cb510661188c7d001d105e78f8f7285f73a5c2b185590c5e187431987351e1a105c36286c305f60fa473d800f1e86000a17dcf0d1d8e05a478b8b4104620bec0e680031496277c29c8a54882f3c346378d3b1e2e3b1c1f38373083239ec20b82e100053c5e0b98f169a73028c2298e970a46156423e8e1108f234e41f783ed0e423dd67b986d7001e3daa7b9cc6f1a763dae0068e7992fe234269cc72d1d2e1d9c69c4e4386ee0dc450b4d399a7639e478f855507fe390c69c4f638f460dca78bc16f1a73029403743fd949a20b453043fb87fa0fec78b819d001a24c43f78b411a71384639580a31c2205dc2a881c70e661022708c0a308f21ccc298817319bb3c7c20440a38ab2028c66e81771c223d8c3928e1199ba05dc2bd80a30ac63a5c2918559077a11243048f0d1ece38442d9807909ce13d44ba8405081212041b9842116813d9e7958ee90e86240c47e889f165e1d6c6454e1199ba05dc2ac847d0ac6028c786857b0a46132c1de84490c123b1c3978f0505fe18cc7a38e109d8f10143de8d05851a3b1a66ec0a30ac6148c2ac84cb08921824682862f0c6a188477a8e1119ba0cec7a3c20105c13d067a08a9b0f0629aa7a0c7770eea297a708c00314a2293452b86651ec134167b584cb08f215940518f670ac6148c2ac83bd089218247868cf31ee63d1c6828623000638441008f771e820b82708ce1108093dce24080a308f215947b385630ab233cc7868f6b0a4618743198ef7155e02ac7b989711eea3dde70884089eeb132c1008dd89ee710140b981691ee303f44ba4f6b8ab201e423e84af00ea132c23c856501463d9c74b8563089212047b5862f0c6a188439e8557024a25247b6cef51e293dae14680750c123c346798f6b08023db477b861d0c46341400182011edf381c4ba4f6d8c122b241b98419084237844ba4f6b84fe0a341de83e70f7a1c4c3988f469ecf1da43998531095e05cc7afc07908111da62988e3f0aad028e3b480a2964f2c9c7abc011001e3d5a051ce111d2e158c2ac844908fa028c7af87210e5618247b38f6915921ca477b4ac99dc63cac7b28ac90bc222f448287431e01345e7958d169ed31e8c36683729ecf1cb41ff4f5f9c2212bc0068f5e9c2301dc0b784af0aad028e39584810a4615942ac807900ea0fb4257819d0aae049405180fd1c213d965528ac311762af27b1c5b300f21c9c2044f3b856a3cea7afcf5f0aad3d8677b87431206227c2f08a9e9a2f22e45a287431a2d3d7e0a1816f02493d762fe86de9eb7372c1724f59861a1ce27abc00d12fd071e1468654835306a40e34f55958a3d1439c4f5384022ff278eca55158a3c745064ec99d922b1c5618779157d35ce6b98a2a8063295c5638a0f006228a27a8c20105c932e665c87389e5b295451382bf06b93bce7798f2d0f1a29b27a7ca471e9b14dc4ef4f4b857e0dbc1ae4b4181fa0bd4082492b968224aa7a4c07907fd3cc679889109c8b391450a4f479dee3bd45578cf31e42244444f8d17005217845644d0594a229345238a551496294c2c18d049e833bd417f832900063d027a2ca43060e28aa7a1c32912593d065288a4d14aa266c5294f19867a0b8256ac1df04c52b365668a3f060229a2566cacd15a93c1678c8c8b0eb624443eb87391e093cfe3bd8a969e7b2b0454e879115893cee3d787129e732aa455d8ac117862b12764cec9158a1dcc55e4ef59dea2b1c55f877f1535345e5538ab91a2e2afa645cc8b158d3cde5638abf0f0229aa79aca610702287a799c9110fae3c1a764c7711d913cc644f85e49e5f2a7429c89f49e5700a47958aa6846b08d40d94f2d8ee63bca795cab90cc22afa794ceb50e713c9e4ff8e0114b53c965088e0114d93c8e0018f0714a93c8677d875a9e3f0a3414286569e3b00c45134f1b8f721c4a78cc8b7117a2cbc479875b0e722b1278bc3fd07f6003a055c0ab14ae27ec5268f0314a13c560018a4e9e1b3bfc5628f0d158d3c4e0e581b29e230804787c32905bd3c363c38a9c9e173bdc784c5e51912288c0e08a089e0f32dc39c4f05956e2a946438ac28833106c20c87129dff3c1477f8ac29e0b1dc43bd8a9a9e07199465f4e719b6639c2780ca7d0a662a6a77fc77515310bee0d982fb0e693bf65598efb9526160c53a4ef9958229e42c18a969def272c54f4ef59dea2b043ba8a969deb1dcc3c58a9c9de72b043bb8a6697033b8c5608a79152e160c5c04ef194f6160c54c4eef956a282c5518abd144a172c65f4eed8562098a775cac9154917fe0e685fe97032b0455a8aa30b961d6c5c085e08bff17fc0d94ee9957e2b1c5618ab91a0a2a9a773ca91152a266c54c4ee594f629cc53c8bc314ed3b8e7408abf15861e4454d4ee1944e284c5128a23143e2b344cd416d82e605b41b540e982da028c0744edf80aa015c1dc4e638f72398a47cc57311f13b160078ec49dbb0f9c2174edb856e187c10f4db39b66)) (q (ReplayFast.packedGroup 6 0x18dc2918e970e5218dc30480310bfa195c1298da480633b8c01880031e3a29344fd8e45142a294c72085e9063a2c1c4b140e5809e3cac224860901ca047c7648623083105ae0e982de823f112430485590e56188c70840e5809e1124304811f1d92148c74b855901ca037c0188a4d14a2294c2e588ba81cb182431b816b0e5e3b246a78c8b1cf2252417f873101c905ae2ff81cd0f2d0396072873919263be208fcd39009f158c02740ab948a0f24516404f8156028c37e804f09963a5c2ac84790c660ad430e811f040205d417b86f9085a230c214816b065236a217bc11f1a7601bc7a982510cad05d626582011d2e0ad42ac80ab014605d437c842d08520ce46d1417589963a5c291865704a23d4208fca4f01bf3c34001404f8dfa02ac30485231d2e1564319847d0c3a013c03a8701023e155432982f702ea01bc052892d01be034c1a942f79ce23c520bac1cd03660b8c17b81fa823f21b4037811f0aae05d4052486d8462196a380c7bd0e01013e3de8e710e021b1475086c3001e22d447088e5114621b446888df009e0dc419183c30b751c064c38712809f39c43628ea11d8a359c73d87ef009e38ba37ec0ab0d823a5c23e8f6301561ca43608559069a2ac44a680ab08f211f463780a30e561b0474b8d3b0c661564291876d0e02195c2aa822d04a2094c17286fd00de029406989748dfb00346b38e7b0fde202c4528e431095169e69d806e86af2edc72340ab8ac602aa092c53713e902ae2ac80aa81cb3c1439c8c0b11da22e45e740ab8dfa15ec09280a308921824786861d0c6602ac6c1845b01ca2abc6438f230e7202fc17f835681cb3c3464540ab9dee15ec224845b1c4e02ac39980e51d2a2d02055caaf1dee3c3405585a681cb389c3998b411292313407282fd035a148c17145a785fe3c1439c88ed11722a7c51083291aa6169a713c73319e5360e7868d831e5e2b126c1caaf190e328c39c4d5399122ac2643c8ed11d622e45978ab1179e1d6a605ca57079e29025e7cbcf079e302a37ec1250dfa187431985591dee120422486091e1a321c2918c8b155e360c5a08975067204144a48d530201360e30484491916148c22d84790a6203146c182ff19460d5c65b4d838e7223b447588b915ea293c5588b5f179d322e5548abb158e322c570890a990f116c3998cf316820804194852305c12d067868b409817302c5264bcf979e28da605cc8714a12f3e51d8ca1179d2d064b880030156295237ec5590df92c9e52683c314c11bf6092861d0c661bf47388ab11dee112430485231682240c44f87d718162a7a37ec61d1dee116c31981251ce21ccc6798aaf015625c474a89748b53295c1e18a6a8b4f29441e18a6486a3070451441258ac611f42ac872d0e5618cc0518d830f4604941a886cf095f0abc38943518b4e16a459341258f461cac31984810eda116c36786cd0dfa12bc2b285230aae03a4713812502ca10bc07e8350824b00340924e278402381c61f842c9b071ca455884490c12148c1a68ef71682240c44f87d71dd6302e64485e5156e28240da8ea300d52d061fe87471216302a310caad0d5e2aaa109c33b05c1028e5a082130c5e028c23c8e9708fa188463e83f707f231bc7184b41842618ac109862f089218242ac85630c421c8477a8b409a9f2a9455b85cb1ec9084e2298212970328dc1838a1e87eb08cc32d421388be084c1fa86330146112430486231d2e158c2ac8f0d18fa2d0679584199ec22ac21fac45f0426028c5a083df1d2e0e4c1f183e107ea158c2ac83bd0892182431b872f170231cc20c8f6a97033c347958f6719e62b245c08f6f1736341665b8f0719273b9c476858311723b925a0c45f0996028c2918e97042615642b183f51682324c1de84490c1218dc3978d050466389a682cf0d19e63cac7708f6715922e045668ee70b0633766a78a729927372c7ad8251039a0da4090812300e2101a5a0c45f1b050fd622f85630ab2084c7868e970a46028c26584490c1211e430e83f507c20f8c1ef8393056a324c5a0873499272ac4649823308322b52649caaf1e0e2a7c47688b91e152d0674b83931eb6381c12883690aa6038c29843f58c3a11f424084790426158c29185650ab2028c3de8d0507ea1cd41f9819d168225d21fac733080e05cc0bb85308427117c109434d99262a6c561879514d5084e2ac80a307ca15941fc819d07ea3a5c2b1852309961124240872b1cfe0974128834d1a72084c66e434d8c660d34170836906a603a407e4e7f8e563d6c73f4c6f8b4e1b5c6374e7f87f20f941fa83f70c120d3469c86231c2208cc20c86570dae3daa708cef7159134e63948636869b18cc1a68cdd820a25d2649cc9314d21e3c54c4c938f0e1e2452f4c7d9e3e08cc32b865b09521b7a56fc5510caa13d436f479784a60b923bfc7970efe2a5c3c08a5e8eff1dfc3c18a668f2f2a74560879714d91dae0018a588ec72af43bf8a98882f1df43bc8a668813157c02c44059de63cda018cec900610fee0a583fa87ff01dc7af40a388be028a1fdc14d05c90bee54c8abd0f2e29a217ac2f505f339fc55e878d14d10bd65358ac30f262afa0e3c32d05c5028e05182fb02ee15440e382f515be13d400842f581460bec2a881c702ee3a5c20c85630a4615942ac85531c22132c240847d07f60ffc2d98409080a) (ReplayFast.packedGroup 6 0x17bc47281cf0bd618245578c8b1d92015c75c839904aa0bfc1b183bd15661ce459886210eb117be47281cf0c1231f43168ab30bde322c348c3930d2131f647281cf0c5a182463e8c8b899e1a9a63ecc7d0bde0954130836298fb3b245628ac70df2345c39c48e5839e1a5c74b48a799262b1237ec6cd0e25073e2b181ce8dbf15541b441cf9922189c0e786fd0aa203820e7c0310c4e32442fd8d4f18fa239445384a5095208e40e7865700b21b7c78f8dae98fb048c4a4855718fa3c7c25284a900b2322c00648a78062229c6a7c4ab088e195427980e0992332445594d1795762b04682c8ed168a1f52670cb9f0eb1324664880310bf6076474b4cb988d2111a648cc91006217ec0ea8e969293048c4a445ef8c423b242f78aae9923324430486271d2e076c3108ec904ba2abc2f78362992300c42fd45ef877a17bc3ac83df1e65322e0b98c8a8fdf00343f74c8b82960292626c6c519c110262ad8408981b0f846b64adf83b23d6a564c1d90bf525265828e968bdf32e43eb85ee8db70d941b48285047917be5318a211d6e2ac21ddc25d077500c611a8723046a1ca401840a3802204842ab40318ac600c40518e971b5208d426585ef0e5e15640518e970a46294c22486db1e1a182439883f519163cac6a786231dde32dc7838d051dce23b477487dd968a388236dc61d046917be30b82348aa729a41c08a2689ef324443644818df6172223ec381169111e62e2842c846b08d439084790063114c0184479846a11f4392855908f21f742b180a30892182470e8ef71916345c4878efd18dd11f6315823488f318bc11ac5590ac6132c05184490c1208d422f872b08fa114c01884791c2111f6229823501461cb4265872b0ab23a5c2918565006236fc240847d0246048407484f7033a3dc227bc4af1ed23d5c3f744799d2e31341fa42358ab2158c74b855301461124304823508be11e431b847d08a600c470e86db1dee2c1456481230aaa048429888a709ee013411781ef0b4d08d6229823488b319945304235981a154c26582350e66158c2ac8f0d1d2e028c224860900622b7c3198dbf0246155471383f5045e0d8c1b68948846b30342ac85631d2e154c26580a30bde18a422c80310e6631342ab81230242389c11781b31b4a07ec3de80790469389e01c80350a6131362aa8dbe981b114c713856308be15647868e9701461124304803115be18cc70e8b050246229c117836306da30346264e1d9d2e08cc70e4e2788a6156474b84cb014600c41ca836506c6048c1178e7883bf0e541198c4103be369270ece970cb636a62aa8b049b4b0ad41ca82628fbb3bd43ee877e9b470e541b347dd8f561f726c1c7791e7d35e63c88a668aa7114c2a984cb014636fc0184d6d855e10b23c7cf41158e2a743c78a6c9aa7105c5628abd0f0229a220bc4171d8534e664d8ac514d21e0c54c4c9b99361df43bd8a5e99372a743ca8a6c992728fc1e48a68991b29845c98a3695a72b4c644c30d062227f2273c4e709ea1c4a643ca65172628ea606ccb911da22e477b8a9f1e120d442f24949953e2ac44a48c0c98ef116c02c4c6f8c421d5a257c6cf0f4612ba626cab715862524552423588fa08d2622ca3b07922992230c46100b1303655b8aa11446282451d81c11845302e11781b2979f18846064bb7955a1dcc559435186a2283a25ec4bd0fe92d067438a3c960f298c1e48a3895fb08e41b54adf8062028c26585231d2e294e6e58c451eb529161c88e06929b29843328a64929332245708bc4846b003c11a8c9b04fa1c4a48ecab714ca38045044235846a003a472cdcf00e6038632a80e10dbd00c62b180310e4600c431780310c6a23942ac8f6d0062148c74b873d123a0974170491d8e7a0b8a472c7210061237e54f8a0714c6247451048c394c60efc51c48bb9c9620b245ac6630dd51c06646870114a121b66b68a589043293c1e18a628f2f0f2452247699de22b12380cbd714a5170e2e1842c8dfb12a46bc46f994560c64536465386560b7a2ffc35f06ba09c411545b38d821db2018c45f0061071641081c48b5f0b1451f40318ac600c2259c4b30e710a960928a7e813f027c01a416786a624b2072cbc3152900c62ac803081c31954143865a809f0c1c18f89dc8063039402780310c4603840b382a500ea2b7a152c04f01ca00c431180e102ce0a942d78c770b6510664878c82854b039401882a501c10bde5278c8314710a9631185a31c623a5c2a8822d0cb505d60e4821682cf039457e80e1809e0394018862302ea2abc3dd845b08f2120477180a30c1215942918e9701c20bdc7718aaf1e021eec4ba8971083223b439c82ff060e0c640808c6b14c638fc0b382b10aae10a4254825d009a085c0fa8a350a6628c2070c7690a621ccc25485ff01c2013411686570516169c03880d7054a2a6c29c89f28b4f07240d940e180ea038436f85a6854b01340cd82a5045a195c72c841911da1ce479482ff085d17fe0e982e505c63d441b68253067a3ca432b88ed11d61ab45a28b2f0e8e295c6168ac68bfb03f40808343033905d602780e50062188c23e84790c121cac2918e97155e1cb40ba8f7505ee3c047718aaf12ea25c420c88ed0e720bfc566818b18d510665a28765149d0bde0e982e3067a25d20bac6d9045a195a08fc66f1c3900c6072804f0892))) (q (q (ReplayFast.packedGroup 6 0x1f9e35d87e69a831e346a045fd807a17f246bc66111ad3a960098ea487071ddc1c14ed7867a3b5a5c4c7ad171230522b8c57107551f9e3ba87e686f31e141bc45bb8f0e16ea619cdb1186530660198c189d4b3a9409540238ea6008a45dc777117539363bb8e4c9d1f015c7474b9d8eee2e72529c05714a539763dc8e5c9a930afc6a44bc7857a2f1a658c05319613c5634d8f3a89ef0d5427b4ee988163c52743c7a31d0d35e67748d789adb12d46b64acd859a2b3279bc329170d39b603c8e6c893712d424d44c188861302036c26100d938de1a18e369e67020404184129e5f1a242fa4d6b83b217d24d1c82d1ad6268a791c7b70e7d2f2e28d8bca9e2f0d2439f4f159e0a0c2c4ed4cff8f6e33fa5e4c2c506162f22789c7170e2a1a1c3704f0b8f661cfa784c72115653c16180830513c13c0e38f8eb6915b22b475b49d793ae320277ec3030636277277cc4cf0d55306601c807318313bce12b825905c93bc63c68df09cf7003473d4eef835a00da57fc77715fd3ba63c98795152d35e66bc8a5e9dcf29f43c38a709dcb29043c38a349dc32a4c3c38ab09db32ab43c28ab09d8f0c0c513403180622aba248c2c506e237c41df84909d8b01dc7a44e5f857e2ed41b78ced036a0d6c1488e5e9d8707bc789465383a6194a75cc4a911f50ede2628253076d39060b4817302050ff61fe87430e8e3904337837114cd3a8e19b8f469d430ac4213403180621cac2ac80dc9d2b133c4b54e878d9e0fb43b64e7f863a257a73dc00f0022229273cc343085d035e4168a46806b035c01a4e698a6e29fa71ec15303110a0e71e80c309d219520d8c283036207f210bc25d04b2085a72cc55d0f8100c62b180309c870cf405d819318d530660618484810f306456340319566021c54f8559155e00c406eca930a6629d2018c031155e3b2406e85591cb22ab43048ab10cde390a0b5c16b00b1396672a8c9199222a4a72acad71db2381a725c53713d1391e4f58e458a6e29d2721ca211c8a390c39c4e458f8a2ac2721c307136538fe03d82169c4f0c1c5df4637847206ca06ec0311d92021c55786370ab22a7c3048aad1562298c5498e270e723d6429c853305fe0c6451c89eb14ea03745104e278cde1f7447640dd817e00f406e4097812e02ba70ec53915ae27d2018c031156538463198a0c9a6b05dc69a4e03850a0d926e4c253098936a612f8dc88063158c01885591e1924c60088930996331a43628cb09b4b0e541f0842c99db0dbc18c840c98a3292c15f8a1c95d71ccc3524ae1856e0cdc3dc8201085100c631980308dbf1b745708928846b1a1c11a4643873205aa281c67b0c8509de1a18197086108d61cc82b30466074c131417f912205fa018c031155d077e1f983f10fdd05fe572850302fe16fa018c2351c06158c043860904ee28140188a1f063a1ce44758b2f046a15640018a4d154e158457586df0d5a2c3c1de81df1d2d2bae043860904ee28140188a1f063a1ce44768b45154e38d4530403184ee021c2ac803115ae2baa13bc563046a380c13b82350c1215645038ab119da000c5108a4f063a1ce447688eb168a2cbc3ad83bd18a133b6549803115ae324629c89ea98a33a5c3a3823318a109de11a8e030c1208d42b08a071b4a23ac57a8b2f11e61f644768b450ab22a4c2c385851562250c4c089c1006232446d48a4f01be0dec56b898f13d60164193823f0e8619e46958ced04ea1d640da82771e2232cc51c4da98ac21b7c35686c30d8a2c3c71883bd024236fa648cab10ab22a4c5038a6306463244527882106e216ea648cab10c12281c6d288ed168a298c1c188eb165e15645498943130227046d483cb1a863242701c6871d2d1b7e1ca86de9b5f020404184109b5308d43ac86ad1cd23a5a36fce9704661b7c32c4d67801a359a6c4c88f0a05324e36282af07c239542164bf786ca0d8c08d8bf684eb356c587826b04ea0812648c5850b0e2b946c487c897ef08cc02c468b91da2d146c44235810e3bdc3458c93154208d45048609123a1ce417f832713da2b5c6488bf2846b23b445c823515ae27b42ac8539152908d6304844917ee08d2431c25110c5324e3458087140e2a7c6d4860911da380439c8a63064e324c4f54da98476369e2b18ab09b4b1ce41888a390e66156477d4d6d89b6126a68bc8b9168a380a649ce0715ae324610084cd046932260b2813d03311a2e2b18ab1010e1a2c5554c7d90fe1132345cef7140e28847818a9e8bdb144c73145eb87be0d8a1d2c1c11bd508ee5a2890a839f0c8c19289d8810f158c04340b7918e244a043cab3155e324404385eb0e66156405b40d581aa00d205bcad712e9021e64881cf0c4e3b242f586090c5a31f452780870e720bfc651823b13f20c8c05b8a2e847717ac304873905fe322405bc0b70bda1a2c6e440b78bf602dc0ec81d1095208ea05bc5fb01c2076425283a4810f31f44758b2f19260bdc3aa8a390d5a2cc416288eb15ea23b442b87d71a9e17ec32b8655010e07640e882231b4e12941b6836100e2016408380b7014a0b8406282ff16bd31f65278d1718fa1ce268bc621192723ac5978aed147132460e7862d149e156406f408790b224441ad87590446021a645c377057e0d6a63ecad7194517ae2f582348bdf0e545bb41cf839e17bc598c5650d192396583875a8bdf) (ReplayFast.packedGroup 6 0x187c6cb404d8c5e1c8c1a44039857a3f1a019c301057a0782006c00d0e4638c200cc62f16a1004605e819301f9003e2868982801b003c00680111eee00643f780330f0a1e44470856d126100ce7dc87ef1146003c00680111eee0064468803900660134473897f0a6e22ac452880b18321ce47f0819711da359c08180fd1172211419980a7134e238c15e848905b2070473d86171c612296008800f001a02fc2b685251c76117c60d88a4983338bc3f7800f002200344bf88a31eee0064468873911da2d1460c88a50ada23c471d4c198022003c0068c1917d638ea471c44908be377c45248a3801e00440068033009a0bfc4518e2f06320c947ea48a385fe003c008800d0066013447188a31fc21ccc4d38313060e3f564558fd510153f86008800f001a00cc02688e712fe14dc5d388aa91c70bfc0078011001a00cc0268327062222ac47181030e66065c4bf4f778fde38c43978f769f731cbc71848d19c62003c008800d1f721c8c4684fb9801a003c00880390c121cbc0198f7709120064305845f1cf53dde0078011001a00e4019897f0a2618742454c198ada2f7422f8575183132be02982331d0531e63d78c78869300f458583491eee01dc03a8ddb0e1638947dc8220989f29f429a89f288e311c429849bb9bb601dc65781998b92051c0cc43c589e6122a0e2c7e513760f1415e82c705e607a40e24b498f6e313a4efcb490e71110e036814d0996110c4ef80589fbf0cdc3214fdd936a3e7c4ea4fdb899615e270bc96d1c2d3f6602985789f9f2cbc6fe486d922221445af44f786d20d8c0b78d5c815721b427b80aa994332845204c8f991e2b1a7b4ca83151a19945434eef94660f2452e4edb89ee32ca759cdcb08b62b5a640cb9307923dc44884a2d945a28d2616cc2d01561d62516ca1313ba28bc6408a2c9a671e4c56d4c318d7e22b67b58e7c8ed719c4618470383b20162236cf3d0ed511560e0860d0cde25b2106c59908d907861c088ac82932fcc07dc06d1d65034e3a78c62816300f41a182ab056e3b6c71b8d33031602c412f825104ba390410640b1807a3a8c15b83431db638dc0f98f69031601640f080b11dde11ac22a848701a639e42188173029203ea069c7031f9d02c61a180b101a53da602a80570a1e078422e86951ed2121a7ebc4a30ca93eee1a1803d1f76087a7eac0bf02013f4e0c88c6a88cf119c2424ea3817e14942658ea2855707dc155821e9fa3080476a80589897072c0f8821c81a7034c0c58c4a9c530c7c1618e289f9f185c2f944f589d213d42e44db59b6a2e2420b4fcd88be263a315c62b1cdd3f2e15c827b04fe0d8a7e4c2e11b9a030412f80589ab30e041e48e351d6e35644844fc79bde360e4288eb681eb03d429841559b063cf20a9c15502a60bba7e2c6091cdd3f0e19e8f3e9d1318647444fc1965e2e4a185c30b13e1261e34389870e1d273e30c89ce9f7f20e411448b38022003400788b29f7b27f419389e09cf3062c73c4ee79dce29ea2d9c7a30b653eee71b8fb9835a07f27dbca3d060e28927dac2510479399e0d38abd1cce2a8a0d3cc35034e28327d9ca4b146a0efc52f4ad1861a2b421dcc429085e0e541008261028b05141dc484b86de212a7d8c72d14690a3e148828e9f5f2a545488a1d128a280a7c6c7051f193eb674f87389f5700f407e4fa983ee3e9e01e821a9f4b1a545d94fa38c4e39ba7afc335007a3d7a7d0c9a1199e26727cfc5590e561c8439480dd155d3a3601e8dda9ccf183c5054acf80da3a321a7c34f04312b365668acf144d013e0278e6713b53e760ea821898930d0c6244f9b83a217ea7ccc5fb0c1206d459987389f0f3e1c5274f978e522aba58bc939162e126a55ccab90b962a9a7cac46b088d3e4e512860b143d3e4602b8e969f1f1e74669435d8e3a0d727c6c27b0cad3e2e5318ab1149e124451c4ebd9d7a298a7c4c2011c0d0b9e05f82e69f0f28841bb8ab085f735e417d4f85872a0d927c1caa7145232fc5074f81957e182c553420d8562109c106826297b32afc5078bd914d53dfe55b8aa50cca2b0a7bec38109653dee0c1840e9ef33d6c1cc825106d13dde6f08f75828e06727b9c2ef109a3b2a46fc8df149d030e26380c29ee321445df4c1398261d5a7b7ca6b079229027b6c7470cde3cd27a3cf4706d533fe67f87b70916313c01f4f6b84661a1c32b4d519aa22aa27b4c6030e2131fe02a8c7e8c8f08bc1b440b78d5e19842e58647016e1d627b3ca1f057a28da6b7cd6f15393c5e3d98f169ecb0af4665428f84460a3a7b1cc550d29311e623875a988b08dc0a04459994231141e484589b4b097c0f048758eee21d2153c2a71b492f3e119868d0cb520761a3881c95fb1dcc670494982ae103a2fcc5f904be17ca051c0a30242252457e806e814701d403b80a295f72b043378aa8930b2f3c7104947928e26144e28afa9ec324fc4be89bd15f53d7e15681f5043d380e70183689ebb1994511479785de2d7c3cb4bbf86022efa7abc25d03c52fc65f8875886b30d643a34f53857a337a7a4ca91152e2a5446b8a028e771cec16f4f47960a08f27a1c2970dd5028e25580a29e831d6c3ab83bd0d5a32aa781c2bd1e0533361628ccc9e7f18b47444c4f868a313a78bc6311e2d339e1a38d4a98070c0460182d70376339a79dc2b103aa38da638c51318e1)) (q (ReplayFast.packedGroup 6 0x7aa379c9b70bc617840dd86f288c31a3423044bd8c96193435986b1097926163ba89848693339c1a44d4f857a3dca4d1c7751345326e7cf8d4e80471cdc0114b978f123df259ec2c5172d0a063c18b3c82ab0a047c6412b9b6a326a05cc73702a901be05c806e82330464037411d823a01ba05ac0b500dd02ce059806e8247048c03740a1814201ba047c08f00dd005600a812a824f005409340e7802a039a009c013024d2b7601e8adc9ad73dbc5634cb39966284a15dc017057523860a58c210ac602e412888e09acf133c2158429028e096c02c40bb81763cda6acc0bf038d2f066c18bc099b33acc5f9414986120af466c40d381a60d040a44d479d5234f62bb8c669a1314ac3ad4ce980c6019435e4cd9838223125bfc2bd038235a258ccb7f05a9231675b83811189160643c887f10621fc43e1804b1632160428f8932989f02fc6544a2f8a6a27aa4f7cb0713de311a4eec9e7060a28d2486cc4f15350c5e48689dd14260c5c5174cb3942e0f245154be198421a7c6dc4bb7862a356222ac31511e20e0422a89028db32edc55846d78dae1b640064b1d822e0daa516ca91152a198454b490d9dd23c1450b48df892e3aaa026c62f00991e9e518851714651e5e77b8896814b0294037404d809a11fe34d8c2087f735d450f434b87de10b2145ca59057e28aa13ec7231ea62882026c28b0f4e1d441b6814d0e421c8c3938725009a2c74265805907560e84129825d04b20d5c05587170e1e31d435685630ada148c65a84c104fa1cfc32d82ff1c6611fc370875f043601d4488834b033a211c42880fd07f603143cb404d8aea1e9c3a8814d06da01645d083ab074209642b6804c911329d42c58a8490bb2174541427d84fa07f4370801717c101363d3870f0d5a1c9c1ab872101561c94391828b0ac632d439f852505fe38cc053875f1222245c42388510fb6237c0268a2d05ae276c50b8def14310fee5098a37121a27e2145c6930c4a1e9c1fd427d851609f4387413f873a34241b480a1027e238226dc4db045220e444480690b2235b2218c1970f7210c2653c25b18293226504866514092c96267806d164931ce6748cb6986f0e4c73e4c17855e3b725f2c6af182d100e1fa8caf09de13021d7c3af08052ce605d8daa8b431a7c6b5459f8b3e1682340c68116f516862d0800c8d8b130427786568d871b0c362800c80e701dc03946f38f8e112c3e4434f8c660d3a328c6830d7e2ac436086bf15661b0435f86830d021b14361800d00da30dc32886f296370b1458d8cb28de705a40b786f70de61ab41de8a9f18e60f8c2188a4f05fe32246538b390676281c557860f0ee22f945874ca78cbe3e1c3a44c8985fe240c47e8847165e2c3c557833b068a28844af8a0698e70da42004c3795622acc1f486ad0cbe0ef43938e7119c1306632b84ef0cb52ff67b28b9296d7132c2924b5785361834102440786d20d8c0b784068187030c6ed440388061d421fbc3f907ee00325aac7750afe303a592c3650d22050c02c49ef8702298a4e9c23906d126ae2a0874290170fbc1f6800c8b4f072440585a6934f11ac498c453090521364f7853714f111862fa85f303b21182243c48715051c2e0f981b28e0b0f8c1b146d58da61b5400646cb87c60032243c60b1511105e3578abc855b133c0b5c337194a08040b5420f91da23ac5a28b2f0e863a6c53e4037806e1cbc67941038d7e1a1438884bf0ca900de2898ac5082e24c401b861f0d7e374438840378f721eb4385870505661afc01b80590986195201bc2b30c3e1afc02a803700ee1954081820f0c0a39ac260848682071b2c0814037855a0a443988a4314da0c34563800d006e296442681e51d3900de156800d18e61cc420380550d7e32ac32a84eb094e040c01b81191b7d260e6448364926324c41598e7c92ff1cbc53f484d995a213476d49318c3e1afc61b4417882e3c347648e710d7e064a473c39507c610b2365ce6b09d5105e3b78ac5082e1afc30f8683130e375c60a8c9a882f2b1420b808d1e791b2636586c90019238e5278a6314722f244f5434f9f4e0d3a045c24f0115166e3d0859b0ed9078601e81e091af06ec0028d9505aa04e466c48d1805a00bc706896884f31d5c13c875a8f530d0c5ab47998c5a2de239dca431b5a28c2373c33b1e451b9634483fb8be6132c5b5432f8dca1b9c20941158ae6319a039c079080d01c63928cc300e20fec1ce8bfd03b23082038c0730f521e642b183fb0f4e1eac038839d11a20cbc1de8115153a14d44fa432f87f6004c1ce8b550142294c6cc4115996a0054009876f01722ff41708d99067e0cbc02b825f04a23de427b8107023a101c03c84ad0cb23d2439d81150a6a27ba08ac95b121e245c44a87db022a280428b8548822b235c08a89e88e7714d44f643fb80e60e742b18d9f1842094439d407387f6158c03943fb873a1d4426783fb0026238c633805913a6028474748e380a63672039c39d0ea2367c12a8c2080e30e74631406f80e601c4037800c91c30e7447048d1873a318c46848e19d5a3752468c7ab0f52297c4f085351a8d1b6e59788771a7d0fee1ce8751164a1a7434f814307f6074436d478b8f1626aa455c60f0749229616c82d50272093469e48a38d12329a405c24f04351fbe3c3890a83c3144c319848a83270adc3198c388207) (ReplayFast.packedGroup 6 0xda21d7cce314220c74562436b99c62b12168c4ab1f2a326a043c71d0a9100c65608f3d027600c40438ac50c162a7429c8cf313ea39543998f54852f2b5c292898f007e01bc02c84690f1d00c6554845f0062263c2bc84cf17c62aca018caa90062158414b403180622de214bc45f16621a9c01885f88517236c378413b958204ec5638ac5153a14e44fa828b15520b4422d829718360bfc66c8e92852f0a5c53642d194da2b5c14bca2b0df22d1a145ced1156500c630b8030827704ec1458ba315510a2e09d87c11e7a2b1454e80fb051622f44798f250a723b5c4fa428b8bae2b1454e8f390892387209dc13b14b229b43e08f3d158a2b0451586f905160b444768845176a06d414b8d3d0762158c5628a6d05a223b4422836f05ae029c2928443184201b412986e085a31ce469986091cde2aa214bcabb02763cf4515846d158a1be41458a5914da0dbc56082971552182c4cd8bf909650a5e5598619165904ee09d8abb0f82351a09dca9d1e7a1f04562813b17c22aa209dc63914da2b042eb813b14560e741d78751099e016412f82550ac604fa09dc5cb0cc2182c4ea8957132a0c6439c899b17a623b447988f511ee1fcc46e87db0276182c18c873911d6172c1aa8957132a205414b851f0ac62a3a14bc3191336172c305873911d6205421b88f311ba23b43f9866117a606ec0e187cf001620e443f844d0c3612d46ef413b8376070c2e5866106aa0af416182d1059e04ec6e9861b089612d435987cf1f7e193209dc5cb0cc20d540c1840f082604ec1de8297020e056c1b583dd044621ac25e864909ba01a26e9c5cb0fda1fa441c87cb086a374c6efc64d0d6608a26edc0b50a492f6e00b86e0971f0f246c047d58faa29da22ec50d08ba123223dc47b01f91b16797868903b617cc362865a86830d0474b80bf171e2fca3c7c4c709091dfe3bf878e965302fc1ba477f809a1dfa4ddc65f0e911ece0b780128dc3195c32d84ef09590fc61b183f307e2003207cc7230e4a376a07bc9bb0c5e1ecc39f851301f2149407b8bda81f31ecc31787250e4626ec39f85130e42114c22d8b29003203e42ac8e7d0b921b8403c80750b691b8676084f5095a3c4c37086f7049e196a594cb2900f213cc76049bb8a261ecc317803f0e461c944dd49d793ae0a026e4ca890d5e2a1a6e2ca8114062a545488a35143a145c33085cb16fd328639186211e11323e35f865699131abc6e9421787ce003475081f5042d07e631181f8913336d43f883d711310dd617181d906ea0b8237fc6ff0c0d313e35a858f00a1312e29a89e0974730841d68c2103b20b9461081d90aee1a7429185fa8b4f07cc2d3445588aa281a528c66f1de127be77e89db061e284a4a6cdc50a49252619e8c4e88fb1e2423e4441807a312c2898c71091a110405980d5020124c62348930907b1ccc4724823879a252240cc32d17e51bf66f387468cdb02d4080445988d2114c044440d8f720adc2898e60805300a475443858526167a1b9c51305530dcc73e42938a2612ba0bec59f0b91054e00680618a161bf2014c74100521c8c7bf40298e82323c76e8e2f1c7625343c487410e62328418680290cbe1164030868b1eb21824289872f1bbe054c3568711052234c44378b2f1d59054e1c287891c09018671d873108b225343c4874119423b6c48889170fae1f6c7ac860900c2054c29b8eb282a7018c76e8e2f0052144c5d18e3b129a1e243a0873119420c346d78eab04921f2440c865f13de06242088ecb05220a4c6e4871119120cf463886031c4901860148061029e1b245d18e3b129a1e2439884590e8232841868edb122e1f6c6d78eab04921f2440c87e5104624443eb8f590c12214476e8e2f0cbe144c388829102fa1044656840d1c7a054c528836d1bee0b1c0f281eb1d3a07fc00682a91f9501865d18e3b129a1e2439884590e8232841868edb122e1f6c6d78eab04921f2441e88190fca24443eb890f112a214476e8e2f00521b8c33680610e5e377c29b85930312104414f806b1d4e15645508bcb1ed2237c2a34edb9c761cc422c894d0e821e2476e8e2f0e5e377c756cd810ab23da271dcedb1d5a38ea774c3e302420d9276ec5331d653b6e75985331c5d323e3948c8e9d671cbc6ef4a5194a219945264ead8c3a00a2755c6790cd62a8237ec7a30df93aa654f866515553a6e5f78ba49d1f0cec6a5485d8e4a217271dc65f00521ee471d8e7b8e2e39ae15a8e7c9c77144c0144e318d921c42717ce2f152119b63368aa10cf6251a336c66d0cca3d82717c6651529377e53b866514e50f9e1f383e9001937267ae8a1e93df27b433289e888571ee4100842b0852065415a8058903b167c3b6469195621c943938a210cbe18ac2ac888913de3be4392888914ea337c393805304c2095434883690e0a0ef4074812700261d6c0508911103a214463689ea8697063c1a54dbf860e0af40b04db98712277a6dac591079a1d6a1e3c1970f721ea20bec3c702fa10426d5c723149d2d6e2c98b5a81f703ec69e46e78c5e1b9a6cfc5131b390cce0cb8333085d36763198be68ae71b042b98c151b9204526ccc4e104da1fc26cbc72f149d2eae1f5833108511a4e15b85130c661c5c34186930d362eaa146cd35085a0a340064c29879a30a26c1c6b71aeb0f2c3ac4b479a662d1c4784d6d9052))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc6a1f5c06104de2d141bb87411e1a1d1a1eec06101da0ee45608377168a26ec206438580da103218dcdb31b1503b65a2826f00c203b46d987648553167400640ed80c209bc3a080ed1d92362a076cb4504de1d040768eff0ec903b618d82a9070a09bc1bb8b4501da06d40e08aa50b5a1d221c2cb4506ee09bc1548749141a197c206431b968a0ddc236826f1c2209bc07681c10c4e2a92181c57b0b910aa65a2837708d903b6030826f108a0ddc3a082cd06aa271c17f83851b161dbc6d98f0d07ba0aa418189f1060a0c6c51f8a0d056e18a40768c750d2e39f2181c2a900c209bc15f8377108a271c16d80a7070a362c1ee87411e1a36cc3b782ff032e0fac50680ff060628fc60b80d9001a142c73184f108be189c24143eb8e8201841378d8b1e1a36cc0cb82a9057e0ddc42289c705b6029c1c2876f05fe0adc31487a907d6110c1448f9d1cf9110e0cb844b0f510aa6030826f057e0ddc42289c705b6029c1c28d8b07ba1d047868db30ede0bfc1aa82a9147e0c0c1828a0d13e20adc0cb842f07fe110c225c1731ac9110e4f88197056e10bc1448e2513e10aa615f826f00c20ddc42289c705b6029c1c28d8b07ba2a943a08f0d1b661dbc17f8b451172110c506831b13e2065c60b80ff01b20034285844b0c1237ac3a48ab70cbe1b0c154444b84de018442283770e82362c7868db3138e0e141ee8443141a0c6c4f8876f05fe39ac1f5c3eb0861110e030826f06ee21144e383851b160f743a08f0d1b661dbc17f8b45059a0d5415b84430c4a03b615b83e701da1032221c61f155d0f763a08f0d1b661dbc17f82cd063a0c7c3b88c731e8a27d415b83dd08620f9c1f5861f15650fae0368c7487bb0adc3dc8332870b0ddc1378b4500c21d041c243b980c209bc5a283770e821b8c1c2cec90e8d0186030826f1f2d018603087291b161d0476c435f8e5226020dbc72b14b501860308d8a828b06dc4c640ed88523b7c1dc40618c7a09bc03086c7155e018436686cf001a1b1c3c480ed07de298a076c0ed0e560e12076c0610d9a1b3c00686c701da18e40a287a1108a0ddc3a082bf059a1e5c75e818f06be06d44e382ff063a10bc15b8c7286bf1b3c2cf86cd06be00321c2c78900c203b47cf826f070a051436686cf001a063c3d0859f1f3e21145a283770e5a1e9c18385d50c72172437d85f507b90e16149851714b50a4e545878914b906de3c4896e80c3051413781b7070a1e843b68061101506de7cb87891ce903b60a2826f06ee0afc0db82930d820fac534872d04de215c51f83bf01d90fae3d086c10e56215c32a848f1f3e22543c48a5d14b6145c32b822306b60ef43b6857b0a8d0a4e55b878914c906de5a28377036e0a4c1eec0290e910a4e0a287a110ae1b042fc8293103906de0a287a104de21141bb82cd036e06d44e386190f422adc1ee831f032e27b21eec2cd156e0c74183831f18e628ec4f683eb0f5106de0a287a1036e0fbc1f6800d0b3e0186030850b083a17220dbc1450f4206dc74385b30eda1b34459835f8bea1e840c78480836f0e140a2cf9f04de215c42283770e820afc2218d8b1d020d342fd8a991522051431e81b7152a1b0432a865704460d6c1de84ed0b6506de4228377057e09bc2fd8a990c36280c18e8b21036e134c6c58741127625e47cf844b07ba2d143a4866b06be225c28b872b1dcd18f65a28377137518964dd8c748c371d041378d8b069a3a0422185fb1522211454c8145168a0ddc4dd8b8a828b1dbc1bb8741059a0d540da89c7063a0c1c18f8c731dca279c15b81d507d62eac0a287a88c331b0432b81db0c52375a2fdc26f1b161e1c7cb44ed89da13042fd444b95161e1c540435f90ae346c31e835e88873e7c1378b4506ee110c545844b150117e61de80ed81da322a221c4430bae22545a283771b1617e43c387490cbe00a43608655091e3a2c6648ae28bf32d141bb87490e8209bc6c5834d0886211454c8e7f14061dbc2eb865f00521b043198dd686bf336c1af444384de2d141bb87411dc61d1a137ce3304de2d14166862b1a8a1dcc4bd426f8e46177453184430e460f7442b884506ee0afc166872718f6339c2fc8b21036a1564503895f0c362a0c30c897d132e30bc1e7826f1915186e312856f1629186668d8a9f0d022aaa137c8450e4e31ec67385f905ae024c09881b7036a33dc5a28af70f9620d43a4865f0cd6090c137827305da2144488875f16f6156442e45f9859a27bc4fc830513b1110e2ee884506ee110c2fc8a5f0c562a4430c89c71afa280c31887271c36277230cc1c118f6280a2fccb4506ee1dd43a345b9860a21b464144438ea62d141bb87411dea1d1a08fc773023d0f7622189cd07ba16e44d685dd968a38d22dcc443139a21142ee85b9164231ec4ce81c10c5626f22eec443139a27246c5877307b916e639389a519ce0c144cc4443968a0ddc4dd8443060e16e2221c377168a112c4dc8845008a010402e805f0086016c2218f611cfe26745d88c1b135a10344e444bd8c3e375a236c7710e8d112e3c3874688872d141bb87490cbe017c02e805b008a01040218845168a1d945d8876f0ee21e1c3c289ad13aa26e44e48443164206d46868d2a88870c74183831f133a26944cc82b707d60cca1eec72113a906962ee81a4818718d401e8fbb00f2030a1d8c2510246) (ReplayFast.packedGroup 6 0x13b67ac8b631b5d134e021804500b6017402f804109a626e429984ec89a7010c022805b00ba017c0208187134a130c1e489ad0ad60e541b284d309db26c43978d2a89a7061c03f899d0a4e14dc0748c3d1331130e02f805d00b60114020804313aa1ca469544bf8c5a39ba241c77b0ee21de44dc89d11b76272208cc11900b111760cb83310c5a00f46358f3b08ba052c02c444b86563cfa0bac1751372112c4d6830d1385112e0ba89b90896268418389c2889705d425f89b882eb01fc4ce8175135a0c9418c89991342110e70f843183a639f20bac07f133a05d44d2830706262684751899882eb05d44d8807f133a10c44cc803d17d910c603f899d063e268410bc56b02d505d617f807f133a14dc4cc8ea3007a065c61e89a1020a0c1c05e89a501b210c40ba8e7d042e141c2334175813e07c40ba856b00b105d615881748863116c2298059013e0ac40f88174865f2ebc4e8428b975e27220edc72b136104ae2bf8c6e8177016c02e804300be01040228d2a80ff016c02e804300be01040228d2b0086017c022805d0082016c03f89470106021405d81b51da23d842e58723139a183c09589c90cc22bcc45f88b9105e23646b186ed06221abc4d2872d13a904ae09589d10086011402d805d00be01047688f610e46273430780bb036a07fc0ed89a11eae0c74197876f1669076e09589d11da21c8c4e680bb036a0a2c0ed89ad097e0fae2b689b88517010c022805b00ba017c0208f610c1e0cbc1888323134a26b42188f368257010c022805b00ba017c0208ed11ec21c8c4e6860f017606d403f89471bd622fc41783eb1ac502ee021805f008a0174020805b00fe251c09589a10e46273405d89d108860a2c4de4443863a070430788ab16e2358a145c04300be011402e804100b601fc4a38723139a04ac4d0831d0176274414589c90c2a2cb2145c083010a18443318785051502ee39189cd0256268418e80bb0c12112c4e4804300be011402e804100b601fc4a38617088502ee05d89c908970c74021805f008a0174020805b00fe251c64c8f610382183c2e5832f1ac61dbc41588b90bc6197c2258dbb0ea226e41cb87951359112e021805f008a0174020805b128e172c45c85e5089221144d482bf1a060b6205dc31d0086017c022805d0082016c03f89470c2202ec221c05f00ba016c022804100863d846678b71128902ee05d87930f2226b447c89b885c735c4799412b825602ca0edc78903b62742095c12b05fe0c444d282e3086310c467d412b825610c422241db8f2a1e4c4dc8b89139104ae021805f008a0174020805b00fe1ca439782e3136214cc29b89b9133215b4768833913a23d8409580290c1e301a03fc07f03b6112c22184830e462734398872f134a26c4188832f036a14cc21889b90ad63d4225fc5391caa2662241c0b30c1e3b444de4443888601fc22589ad0e4627341918483137a02ec5d689c8865f0cbc39c40bb8106021430880bb12c606d447985f511ba1a8a241c9ad0e462734307807f089612fc236444b93a21c8c4e6877108d9076e03f89d11342120c4e48043008a016c02e805f0082076c7b081c10895076e24189c903b601fc4d084430106021439187290bea2734764865f063a1844145c28b12c5120e0ed84831a3a26f2241c9a100fe27440ff85d70e461ca44e689d50c1e0c740f18b2b1f41078e18e877100d5076e4d081ff036a076c26181e304be120a261c1ff03b6268422184c309a62e0c4e444d3934206d403f844b13a1130e0da85f1090701fc4e88c8f1392112e059831d0f0a02ee308832f12c501fe221807f137a3cbc37281b5017626b43d587af0f3a27344e489d50c222e8c4d0831d184e0cbe5958d62817701fc4de844308160cbc05d44458e5e26c2197c5a1184102ee0ff844300fe26f439186e50d123cbc36281db1f3e195c35f8e5880ff01fc26989c90e4627343bc846c80ff01fc059c723139901fe26989c90c1a175c0ff8083010a02cc4d6807f01761ce447988f711ba1f643ed86f11a5a3e8432f832f0ea102ee1938311063a26644d289a101760e9c633407f80fe0fae188848280ff02cc4d6879d13aa134c4e4860d0886020c03f8085184e23cc46e87d90de234b4104865f0d5a079432a86070986158c27540b38e6e134c4e4860d0bae110c0ff808300fe021420583231a66112c479836d11ba1f643788d2d1f42358c104865f0d5a1d440da81e50caa181c26187290e620b7c22284eb05ca1f041a983eb0165134e22181ff009a273430784810ede1e6c3d789d5135a12fe191808301021ce447b87db08220f24241c7311349120635f86830cae1954387870d130e09ec25f82b9075631e2236c72913a9112e3c98d3316c63cca221c043008a016c02e805f0082185c7b0860903fe020c04287230e521cc439789cd13aa26944d883110c3a27243bc8c2711e623dc46e87d90fb634b43788fa11ac619bc0da89d1065e0b94218c537017e2662197c08106da0e9c19789ac88131d643ab8163081210c457289b51b5a26c2218c9771b5a25ca204c5930b1e29ba14ecdc305390fae69d840887a3018418e83d0875f063c2e286c31e350c6e19c843084df0cdc5c240ed8a4a05347ed4061908a0ddc15f806101da0c6c1378ac5142239fc55483af12790f7627184c08637018413783eb07ba)) (q (ReplayFast.packedGroup 6 0x337c3908ce30e4608244888851167a0c3c50342138676352c31583910a2a084c4318e970a460da412f81cd05a2048a104c72119c6160c39287270e463c8417b88e9077a145435688630281066e104819b1d1e09320cdc7250e4618ac4cf82090e42338c393819b19ce00a4122419b841218bc74b805300ae1c8412682b50f6a31ec01f80031b560e54774819b054e003428483c50e29093639287230c56267c014872119c61c9c122c74311fa2cbc77d88e484131c8c6d3872119c61c8c39285630c562a4c53a85831e56328460741d58cb619746348651163a1b0a0c3cf1719ce03da0baca1f146e3d9c5308a05176e2a9a0acc3910e0905162d78a54822f0bdc5594099808200ac42b82c515da320c1e78b5f1a160584270880900d2026c04c8839112e30bc1b082451af5022e13d808a81071cdc0358eea805f0e9c703402d8b320aa2015c117131a00b44b7802b005e2bc44b4831106262584751895c805f00ac08b898d01062602015c98102b200ac0ba897880572604768818712c2093447987d9022e2634017802b12fa183c104829105e607540a28991005a25bc08b898d13021dc43c289951bea2622179c97d028a2644016896f130200a433789890c3a1afc61c41d5849a23b45a281450e8626420c3c145132200b44b78117131a0e144c4878503aa25f4305818712ca3a8c18d424d822e26344c0832f06be25841798979070a2624305824c870b00b44b78981056e1ee428981930d92063c1c283b79a6a17221afc32f022e263430781d512f90cbe08b898d028a26444c08b1f06bd061e08b898d13021ce44758af5030d07567688980828b0bcc2b689788107259418381d4805b045c4c68af112d200b408b898d028a25e43ca8083076e26020a2c0830816045c4c689810ada26440a2832f076f1e7c47b8e010499020e0418960865f045c4c68af112d200b64c0802f005a0eda041c083065d0ede6fb83c906bf1ca44ca432f822e263418dc95d130214dc0ac408381062594179844312f10bce4c0815902eb045c6bf408393020d7c4ca872f15e225a41e48117131a1df418688d110a2244457a89730a6636044bc8175010625da126ced112f9076e1ce881883ab1cc44b441878e6223420bac8fd1c69045e39189808177131411c83b6816719140ea8c20810b01043ba87430e8e151c2a4824d096e04cc46540838aba2642040c6090be62b2a03fc2390466047408b84a300b101f603a807707e2101a03dc7af19a5017e40a8b7c80bb062c72d8c4880b7109410f822103e63a42022cf6d0e85010e03d8da50cad010602d805d0086017c02080451a5602cc03e89b9138214cc222407d8086011402d805d00be01042d08f6100fa182c4e489c10c1202ec03f899d0a2602044d687b903261b24301818f18e2134c4cc4081938211b404189d10f12270405d81e5030e26940ba8081079221cc4378851165e0bcc5c980c50af614ac23889b08107010c022805b00ba017c02085a11ec201f430589c91b76010c022805b00ba017c02085a11ec201f430589c90f5a01fc4ce8693135a270405d81e5030e26940ba89a90e522fa44ea88510efa21cc040407d810601f44e4878513a21e441f5407d810601f44d6877d098501f6041807d13aa1dc4197407d810a01f44dc40858ede01fc241899c810702ec03f899d03ca05d439c80850986270404189c911ee1f6c04089ad056e23b44758af503b6061c4d285ad077a0bb417982bd13420e4439789b10a6603244dc831b133116b60ba87390986270447b87db010226b404189c900fe267439789b10a6e14cc4cc83c71371164e3dc842d0e2a063c2c941db8086011402d805d00be01042d08f61128e172c05d81e5030e26940ba89a9058a38b444b89d51fba145c0ed40858086011402d805d00be01046958083139205d439c88f70fb61afc03f899d0e521cbc4ea89b1010214cc4d681931371020e0ba8043008a016c02e805f008216847b0873911ee1f6c47988dd0106021437886610cde27144e889c10e52275404089ad0e5e02346e089b88b433b444e0407d8f2a1e1c03e45938a160032040c187134a05d4041808107921042276c60b0cc22b9a269c5370b9216744d844838c66144c5f38193081a0adc366800d00da0d2a171c2b70b2502ee02f805d00b601140208043017634aa145c03d0686065c61e8de102e639f41588e7881771ca44ea80bb0efa1dc43bc89ad0516274205dc187134a02ec4d4872913aa0f3c39789b102ea0b8c4d68daf10e621bc4288b2f16be14ac5dd42e380fe26743118187134a02ec4d4872913aa0f3c39789b10a6e16844cc89c91d3a02c205dc4d3077a061c4d2817500fe2674041805f00ba016c0228041008602ec394872f13aa26c424185330a6e26e44cc84bf0c4616842218f611392268474e8dbb057a02c44e889ad070213b417185df16dd13b60c389a502ea13b22c9c3431c49134e02f805d00b6011402080431a56134c394872f13aa26c42c989c90b431de40ba807f133a020c02f805d00b601140208085008614cc4dc84bf1ec22b6c30588f311d6237459786f11b0219bc0a845938e5e26c439489d509a6061c4d2817500fe267404085930a6614dc4dc89991b760f1c22189d1135a26847658d4f10de14ac7e045938ef61dc44dc8dbb13a113c61cb8b250ea1) (ReplayFast.packedGroup 6 0x17ee3f082a88bf30f545a640b99e7a02e43b145f5831a396c07e45b387563bb224ec5b3093916c665e85b0816718b47e6869d016517c605f8c210e9e17122eac0571fb1171619e8ed48b7302fc78c45b3910e0b422d7cdfd17de33422d6c01915850dd605f832d06e915f63818f108a530304564805889e7015c73e44f18f3a1d442ba83aa882f117c3cc88a282db32840b64345868a0032202c1bd070e308a1f9c1cb04dd0f764f483478a6e29ca1a2c3f31e8d0cfe5a28186865f2adc5118307147509f674f8c06830f00a43a1416d882e2ada076cac3178a2a92051ca9914f61da42be8f9f1515013665b8a0d1d8e28fa00cc04d19ae00643918a93030e335413e872119be338c5ca890f168a028c5fa8ce4814705b40268019014603b20b6cd0104fa0064391816c81db318c05f80ec830f061c13ec7251985061e026818719ad06ae1188058830f00643918a930a6a1c8467180190e462a4c3ba81870a2e028c0268725196a27ac3158ce7153e35143378c0f13562614356848f1d2a19520c3c0a30e462a1207bca45017e2dac74940d390c6195a038c3170551013666f804d058a36ac038827c809b1c9c02687210e4a028c00c8cb519c61c8c3bf88e51222214407b807101a6238c53a40f7809a1c943918a750e4e1c846718723160e1c9c39087250146006465a8ce30e461dfc472891119be03dc48b87db121e2a4c39b8ce517321c7c42888470e4200643bf8725014632d466f8723030e298c5df80cb07ae18ac54f4187830e0c04531418798da225417682ef035603340658a630ffa03e405782d706de2a142a48547022610fc197881281ef2394488885101ee29d428b8a5d1dde14a45df40f986fe3dea026c72501461c8c0268a750a2e2a1207bca190a2e286a026c0f9009a03dc7578ca081f31eac66f872119c60ef41e784f11b5503de39087250146006465a8ce31ca21c8c07b8eaf1ded03de3d5857518420eac34f875081530bcc0ba4039854e05d200cc0a9003203dc373803881ef18c419f8f0a807303dc05440198152061c73e80a9009a1c8466f8ce30e4a1c8c5588a75144227ac01c8a6318f60ad401f862f0a26006461c84f301f10cee53e8033143102a6051872119c61c943938723015215b4202888914c623944878b45068a0d1c19d80a90e4215b4202872319c61c9c39280a30c562224472890f168a298c73e85231562028c66f872119c61c9c1fe8b9d14a600a403984c107e90d1e19d80a90e4215b4202872319c61c9c39280a30c562224472890f168a24444288a6314ea337c2928e7d068a02fc4f58bc91b560e645588b9d005208cc6e38406868b288471a8ab0867702a4390856d0e46338c39280a31112337c32f8ce314c62e7455840a98c5616b41a28723140e16b41a2856d06761c84671872314420bfc66f872514ea0d1c4f580c90b5e009c6d582bd0146222401f873d12862ab45588a9f150a19bc30681c10a2e2dfc70b8ef70b9e17341c483870d2202a444e890f0a5e36b423186ad091233fc1ee8654815307045a288451a860b640ea80a9062d16be39085ae8b5b16cc39187250e42338c051856d0c5622242d687b70e7e18246378911121e227c5a48ab1140e2a7c5558d17074a28822d6c5ad0b671c842b685af8e461b622d6c62b0ad61c8c392872119c6028c2b6888914ea2ab45588a9f150a19bc28b85a1182225aa2d0c48f1355028e2ac872301461c84671899f0eea2a4a020c041119516660208cc4805700ac0208d4c8b2f00ac02088988b0300ac02085808b07010401588de8abb010401586f28aa301040158d988a2b00ac0208b8c89b700ac02084da89c301043b544d38082235a0e2c02b00820712261c041114911c60158bca88db00ac6014455808219fa0bfc02b008205fa222c0410056165a212c041005622121f5c02b0082336a1ebc02b19750f16015804107ad0de6020802b06f10e2e020838a877700ac0208e48871f01041c74385805625021afc02b136d0d26015804110110d0601587ce801700ac005432f80561f3218dc02b0f8d0c5e01587ca85e700ac3e142d18056010457242a9805601043fa42a7808200ac3f8424d805601043e94245805601043f5406980560104034420980821f420fdc0410fd9012e020804a83ab01043f4419b80821f220bac0410fc9030e020802b0fcd028e2ac87230e4a028c1a080c282db14d454940c3952628bc53a40a38ac6028c06187250e461c840b68a930f7e29d45858a2e82db1c8c39387250186028c51086350692243418b816d14be312c52d416d99be1c84671872502da29c401c89e682db0e0466f872119c60f243928723145e278c0c286fc8147030c391862b0e42338c393856302ea028c5588a63144211546a240a38e4a1c8c74b819b0e42158c0018dab046615940618ce30e4e31a47b581d5189a2be435686c309ee15442aa81fb02da0db41dd80a318160ef405280b51c0a2432061c19b0e463e4410485630e42030c0018dab072a3ba45fb83e1001a12a41de8ce31d2e3ae41fa86ad0cbe338455840c384121c943918f910336337c3908ce30e4e31ec6728a751526160c74b82b1018627ac06485b91b560e547748bf7077a0f84636800d10a23ae448882138d5a1d72104cf9102d6158c39187250c5629d4549834113d6066c1098dab1562))) (q (q (ReplayFast.packedGroup 6 0xc745d98a910382071c16a895f06da292c4e98c411b9e050c2aa87b2838f07fc39b884511da071c03543358e6e03a44b88089063a07fc06b853312ea029c05e8fa5152207040fc82d91092210c45e814d152a071e0e38a92843b15d4610856304622f6a0a6c0890c1e1cdc074897101ae14cc1d285cb1e02158c0a641f9863a0704599806a838f18743b784810e523c320cec72d1e19053640a8517150103963b78b35069903761a18fd28113035c2998a030e6e03a406b853312ea037417f8343066a28d40728057029a02cc2b18a911502145c044876f1a720bec59a863305661a6c12e83a10e1e0d3c5258fb30d8e1b040f289cb1635022606b85330e6e25d406e8343066a28d4072814d0ac62a0428b80b3152203a44b882bd14be0bfc0ce885910e6022440a88eb1eb234cc3048a9715260acc34d864519e632d45fe408980a6015c52f803d0b962a4c54a86230d1e022454b84fb15b6114c20188ed0dc2292c7d9884504a6397a044c623007a18c435f8c95098213ac044419d857a211c3eb871f1eb234cc2e585db152e2a4c54a8bb50d7e3dac525414d81ae14cc52f873701d225c478085d5069a3e7c5d88cf311fa0f2443a8b2f1a11039639b80e912e2035c299897501ba0cd451a82bd0686297c17f8e9718422a04780834d0a2e0e045d889df1632240c304871f0bb639bc54840dd8e6e25d401e80d70a66051c06e805908b6131c0e3848c81bb053439b897501d225c406b853301ba2a4c54b82b100ae00f43118ed103f20aac71b821f09f62a4451a82510392097c0f2844908a6148c15e830700ba040400680c508de0bc4245884f09c613a445c865901c903760a6873712ea00f431980dd0c6202c20a6c73712ea051c01e80d70a6632a4291814d043a18cc0ce80890392376c2358a92843b015c27d81c78c462a4a0cec633056608820a6c73701d225c406b853314be0c6461080591e020d3426383811812277a0a3c0bd028e31aa074c0d70a661cdc4ba80e9140603f601e833d1d460872074c73712ea07fc0a6873712ea02fc29280d70a661cdc4ba8e5514be07fc56980bf0892117c22d84531522183c0748f011742158c61082e5159e09440da80fd0bca22f447987390ede1a6417d40fd8b961b8454a40e99522183c0ff87891836277c6038a9706da197c71782e510c6323c54940d78e6e25d467580fd01d225c472a80bf0a4a296c224845f08b6114c539819d14fa0cec4ff8f27038e23b40da8b451eb6035a19dc03d067a087659c8948838f29cc5188a5b061a07fc307808311da22e45a285e50bd220b453a8cdd0cbe291c3948dcb1b8e3d6c4318406833b29cc05f852508922e842b18c2105ca3c6456781b504a227fc793860f11da22e42f286e119b903a607e8a3114e20b3415e83070c5629cc07489ff0c1e0704611819d14fa158c2d38d25184215dc66e868f0806291c001836f1f1e296a0ceca3101fa29c415e83070c5603a44ff8a7314ea020c4758b2f11da225445c860f0382308c1b683d11156306c5238a7714f21afc3948d251ed629fc74b8719038d03a62d380fd033a03a453a419d814e087207eca710f2218d453c40e988b628c407480591842051c53e8c6b1f560d0c0628a5b10ea1ca453f40e98c4600f42298a7114620af4183862b14e60b34029833b043e0d0c52d80e914f20acc10d81b504be09440e48e91033a1ab436386c914fe396c1e480fd0eb205a40b2891106ce211c5da8a46833b1c4423b860681d3296c518830715b623ac47b8af50fb606747d580c501d22efc5e383bd0761067652d805302f606740b4816517720ec65828a468677114c53882bd060e18ac53981e503e60cec53c8adb11d62bd41d8433b83ee07cc311803d0c62003472d80fd02ca029210ec45308b611245388a31057a0c1c3158a730a0a29d419d8a790f22182c4cd8adb0c5e12cc53b88ed11d6016445c884515ea37740da8523043a07940f983b19c1a03142fe805d14b61ca46688a7e843b00f410e8fa70686096c52d8b9706de29f4523856308050cee22d8a31057a0c1c31a862f00b20acc53a8a710a0a00f4229833b0d36158c53783b114b618f423b85af05ae210c5978dfd14fe19163cd8b4e8b5f0af41b68bd114fe16bc3a881e50dfd18f63888601091518c6237850909150ec605885091b6d0cee15982bd059a29f42ea8f9f14fe0cec1ac8a5b06da0ddc1718e37148e07cc1d8462f817a15dc0a38a7d18d60d641c0834314b5169e51882bd060e29c43158a730a4a029c318803d131e18bc044848d098e016453a846b0b4e376a31ac7371dce2ebc75f463194e21cdc4ff860f03820b6442288ed0e723b9c3c88ebf175e29e2317c62f0c3a29d2317c6090a4a029c5388a31057a0c1c3158a7314f21e4439c88ed108a0b640e0850513fd18ae22f8525131e029c737862d0c4e27fc53c879112c623b45a288450c5620da0e3cd3f14dd05364a88b29017e2fcc0e3892d0a4a05340e68c768c571a7434687d514f918961cf8c208a0b188c53a41f5807a0cd406a800d03ea087c02c845b098e1232272c0d915b9035601e83350a0a01642728453043e07c406a866c843f087412b821e8a0b116c282848c8c370cd463544418c66110230ccc451039185e02b82b504662f6c56a46158cde0a6c6bb460d8eea350a301c6b505a1) (ReplayFast.packedGroup 6 0x5dc01685b5151e15ec15b8a01077a0c4450d801915160ffc2758a830b8636ec54645c38ee22d740f14511883a107c2e443ed8f72142c288800d04023a1c1f682af0b85141600c8505151518f63648a848c6b197c60343119a3e00645458e5506222792282c60f0a0918c61198e7c8a8715b454643118a6e29ba07bc74100322a2c17f81f50622150c52e863114020c9c07b89e48c6307d41888543042e29722d3c56b1f11150e00c8a8b06460c944f2844314010c4600c8a8b0b4e280418885431465169e0fa801915022a2c07e85a683eb00645458a1b06320c74183831f140227945198a5d03ea188c54241f581ba13940fa44218c661082272c18b09c918be01e862301ba15ac10f80588c57006454586299cfa017a303c729151d175600c8a8b061a306a2d8ce0903d516be395805e8b4f14e44f2454380322a2c299c73300bd141654184eb9da22a12274c83b053d138e3948a84898f1d4c39484af95663e7c54244919b022862240c6bf0e21086e01e821b1f5207cc00680b50be9040e15b810302d50ce65f58b7507022c646c982dd0e3a0b042a48547182604c426e833888ff3e5c69c44778ede1a620e7c1cf1f790ee647683b906f2286a239c019155d11a63d082af0dee20721d9c2bd0765054e28984af0b3e39f42e482b5031e054a219c69d017a1492210c0d51ebe003220dc3290a22142c1f3842a88073c5460a43d1856e09da1acc8eb15ea2cbc4768e2d03ce02621a7c7b90c520adc7b18dd6867338d447e88770eb60f3413c838106720aa440783850a920d3c1ac83b18586044a1bbc3c917810bbe04882ee869f024c0988112866b0cd42df4341823a0d9219ccdb504f20b42122c245031107a635b81e917e10cd65b682e7854e3622122c2451035081e74d8b5e838f00ec0258892833b2cbc6d6414d90660b4209fcdf10922240c2a1871e81ff0d046b640f586720b9a074ccd30ac63084119839f027e106c4708b868007334c3a68f8f011a000c1cb8c210aea158c10e823301d202d401a83630842106c07f40e988a611a40748525050616c407a84848007000c6cb40e988e630ea001c08d00060d0c01e80dd0d1e03a2080c0b5006a0402074c575043a0a0c07485250202114c01a40e9816a11a460240039f1e334c3b7808d0005037605e80dc81cb094461040d78aea13ea044caa91576266c56040838ada017e06b853300be2a447688a9280bf035c299805f152e022439b80e912e20c740418c1b1e01020e06b853300be2a5c04481ff01d2175c39b8971063a03947d780830ede334c6bc4083829a035c299805f152e02240ff80e90bae1cdc4b8831d01ca3ebc0e0808311da211416a819d14960dbc0018f8f14bd067606b85330e6e03a44b88089063a175c0418a9311d62cbc02f8a9703fe03947d781c70da206720e3c0d70a661cdc2b18a8119e636b4356819d995e30820a6c0d70a66017c54b808903fe03a42eb873712e20c740728faf03823b3c49d871b0e3a31442f185e50cde19c4780800b0ac6351c21a8a810ede020c4768895029a32d42a3414d8e6e035c29980e912e20af47d840e58bae2a5c0ff8ecf0e6e22f447989630ede3b8c6bc80b919a63e7c3968dc480bf1cdc074897101120c7406b85331276017c2198453033a2ecc54881c101ca149405381c70ede053445f8b3705ba0db459a414d81121cdc074897101ae14cc0ce8bb315220704307805f086624ec0a6871b0016178c25d85e4829b035c299893b0e6e03a44b8808900be10cc0ce8bb31522114c0728525014e071c3b781c1063a07fc16c8843029a2a54549861d0901002e38d82c1058617940058c7c838f0704307831d010607e4476871b05820b0c45c8cbf0bca0bcc25d8879089903960e380890e6e03a44b880d70a6625d40ce8bb315220704307805f0dc60c7449d80eb1e02039419a8f0d1f3e1b0432a84a30af1039654886e3127603ac39b8a95005203920e3c05f08a6263a0cec05f08a6263c32f86e301121cdc074897101ae14cc49d897501d61a546348b6915222a5478080e58b9632fc10382bd033a28d202fc6e301121cdc074897101ae14cc49d897501d6017c23f8f0101ca071c34a8c691522081c54a41c788fe133c036865f063a014c05e8143038e292c1bb87491206211c16a895f036a2a4422f8d86838f113c54886a913a6071a072c73700be11fc074897101ae14cc15e8a351f460d3a02fc73701d225c4044831d01ae14cc4ba805f0e360af46288a3517662a4430781c1069e15d42bb8baf0742094c0728ddb010611246f6434f81121cdc074897101ae14cc54881c10c1e1b8c18e893b12ea03ac780819d066b277c603808307120e1c1c0867911e607ec0cd87d910821f7c67e42538aea30842b183a11d4a191a02fc6e301121cdc074897101ae14cc49d897501d60cd41298a9500be3c041038bb31521081e2e588ab116e22fc40a8b370a36081a02fc5631502145c292844908be2a4430781c10b96017a129c0890e6e035c2998975069e15d46108563175e087452f8ddb08be2a443078a8108061b8452582531b1e2f4454e434f81121cdc074897101ae14cc4ba8f01069e071c7d18a90838f023c371831d127603ac0e382078382183c18e82d905aa04e41c38381015e1ff440183d7107e1f8c104801b0cf2081c5b885e2869f)) (q (ReplayFast.packedGroup 6 0xbbe7a08c6e8527372c7e4428f803a007c16e428d9b562952054c499092a02a213fc459016a00d47d580a502ca3dd2129cdc70cb6195c20384ef07e1093e18c8d26841f20c41da82290936192a0fac6b31e8507960e08cbf03f20b5409c84e083c7066c6f44099812a0bba002cb61058a02640028348838b0dc42dd88ba83530d8c1198c2082a305442c282d0832b161c674875682fb070413a415191da23ac5a28b2f01861d5a015c02b150904b61c882e505c20cdc0ee41158aee094a015c02b00322a2c077c72f00bd00ae54287311da22a0c0158a5d146603bc30e8151151103be0778a3315123b44541802b02a22972077c0ef0a2615b4546812d022a2a3c3d086c70e1a39f412d8714825b0064015856d151a0a4c1de8a8b14ba28cc1868ed115061cbc500872900d62a3c20088eb165e05f458780290d5a22b2077c019151600ac52e8a33061a3b44541872f14de16dc49b812d140214142b68a8d052617540358a8911da23cc47588f70a262d143ec8b2f15ea1f6c3948a8f1dde30ac3ac83830d162d84356817d0cbe19e4332871104121094148881b1ab62c0c208818901de07120bec019151628040158a5d14660c34546829300d62a3c777820e825b00ac52e812d0a262a247688a83146605462ea8150825b05445198ed1150600ac52e85d51512045454787a10d8e2f9c40e4115805628cc7778115003200ac5458a5d0e5e29bc29b852b13ca110c50d8f711d6d04560158a5d1da22a0c00c82930e822a2c186872f14de2e4c08a890f168a14dc4f2844314360af446285df1611046647b87db11d62bd44768857077e0b141b88be9195a0d6c0f2828e822b00645458a8d16ba2c7a07bc38117820af40d4402b950a181c08a8a8900561ab400c8a8b0622286c49b877902fa065454680f7023219bc33186770cea2a0c54381e303ea065c2798a850da61cc451982bd025a066c1278b0f122221443eb8e2712c603146248a00825b04b41c4805913be2c641fa8609036a13042fb424f822a06545468a89023219bc5418019151605f412786110f322802127c02b022a06545468a8900322a2c07b8a850ef21ce44758b2f0d5a1cc451983d50e5e10220fac311005604545448663150e1ab40f181f500560c4461b8e7d04660fd41b384ef098225320fac1770da62a120f1ca8900322a2c3bc8a1b149201844878aed19e906563d8817d182a0ea43a8417d8cbe150c08cc11515120064545817d01ee00645458779180d045601581150dea1bdc3dc811909ea1724036828c823300ac0c7863c822b10345008505175e2a3420685130f7200645458311143604544768b4500c229240a98e7d151e0ad41c987710e861c5c3138617005104565d78a8d00322a2c1888a1b081a280418e87b9163e054c547402d857a342a015c02d1512078c3dc802b0a26189c386402b805600b4544811903c60d3c500850500322a2c08a8a8d005600b454487b90232078c34a8195085a11a454787710cbe03dc60341e39506093c08c802d1512045454687b90056006454583111436144c0c98a0103c623b445c8b4500c20e945248a8703ea2a3c3b888ff0e1a1874542407f80fe19520fac7b90eda324c40e41e382320454546802d15121ee401583111436006454581e3151e166c40e8a6f055e14dc0fa842c849f00b454480191516183c1274119805a2a24289806d0231093e0c98a0083eb065c4f2411986da00b45448115151a03dc3dc802b00322a2c38687130c120abc40e8a8f0ee2277a08ac02b005a2a242b887b9080604545b4870718a904563dc8e5d0e1211e2016c54309c62a3c08a801915161e140158311126e00b447683b9168a292465581f50cbe195432b874706da0d9403fc237046601fc00684a11cda04620facb4500322a2c3c2874282fb093c5424115822a138c5474115950e006454587851a0a00b607b86e3060500ae18881f5005600b42898a88805b00ac00c8a8b09c62a3c08a8a8d062224dc3718a8504fe0ee4524850702ed00ae01584e3022a2a34547802d151205f4181c27f150900ae00c8a8b09c62a3c08a8a8d0ee20ef41888a1b0b6e24dc3dc8a89150a09fc47583b9165e2bd45248b0f0eb60f7c35b8a33057a0584713852b005509fe00c8a8b049e2c7a0bec01915162a343b883bd0622286c2db893711d60ee45978af514922c3c1ef86b714660af40b08e270056264c0cb8302805b006454584e3151e04545468771005a3c6c38a865f0c12301a08ac11502fa100c544417d89c62a3c1de857100322a2c3718a8502fa23ac613824f9da2121a0bec01915161ec43bc817c822b138c54781150a1a0eaa08ac115175e2a220bbc3e10d95045600c8a8b0ef213e408a86af09da23e454141158f620452016c27f005a05dc1f78507001905de54784eb005a13e42898a83052200645458a89090e1de461388f311ba1bc4377865f0cde37245468657049e3052016c415083e0064545802d151205dc541841d18362a3220ecca70ea105f65978d55022b0454543417782ee23e45464177883a09fc20f817d005a09fc1de8a8f02ee0ac4542872f0c550c0e00c8a8b0f0a0c0c3ad417780322a2c54487851402258c4758b2f161e262c6e4402d84fe0ef41888a1b00322a2c288857b0b3e2a3c01683df1492100c54687711b3500b6288827f0b3e) (ReplayFast.packedGroup 6 0x243c44a89170fb61fcc4888847051a121c2e5841500c6060c1ce8bcd1842094403e4063882a0994006828d0936121c5cc81df03b6036420e806305fe13ac39982fd0926107c0f8851718020d12072c4b306d615fc00c849b07961d744878895122e1f6c48a88b10fe624444288847051a172c5cc80770266105407281db083a018c17f84eb0926051c2104063908e172c00080f904120754409838502fe018a072c41506d601cc0c1839d179a03946ea418388f215fc24d8b99083a181c5fe800101f20e140ea413380ce006424d84b31732021e0758185190a13040f1873308f20c2c20784110266021c629417f87de1c7a031c0630c9e08941c2854b07621c7a084c2cb0bae16d408584b30be60dac00c84870b9604241468487092e15fc3ab890f112a1fcc2a5864f020e088c2ba83a106d104261658473096617cc1b58019090e19a4333866102fe0ea424d84b303060dac2bf80190eba243c48a8895116216fc17384b306d615fc08482810a9105fe2bf849b1732066c16883cd0eba2454458817e8597121c31d85f308e60b2c1d4c7310b410b2e259836b0afe00643ad890f112a151c140c517021f1cbc20f410b896617cc1b5849b050217cc1b5849b07860d54259857f090e19a433385cb1732215c44a810b021e18fc1d4854905963942087c5f306d612cc2bf8b99090e199c334810b0fe622542e5810e821722542bf810a87531c742a28360821f193c2a382270a3a0ea2085c6b90d7618ec2a5810f021600e21aec89510ae24cc085835c8503243c14042cb851a0b2c1df469d890e11b43308c1c8cc7121c331846c89c31cbc270469b8052301a2fac56f1f4916ae25f896689731ca451043098a6e276a151cad108f20c24249421b8dd612e437741e194b6126c02f853713c239f40e4c1e108de00f428989a70566086c12f81c90e2202d42fa86c88483099c120429d853a0a8a000c2c1000101fe70c807e8b4b110c07e457980a62f3a29fc53f0af1005629f8014802714fc00941278a7e049a256c53f095904a629f8128824714fc2d5402b824600aa2b0c561005515962b2802a8ad315a401545558aaa00aa08dc11b00550486090802a8ac7158c01545678ace00aa2d1c5a50055157e2af802a8ab7156c01545598ab200aa254c4a9005516062d1802a895712ac01544a5894a00aa269c6e307d50906120858080030004269402d860e00b20f4c3d503d118563c6861488471e0c663405b8846016a2aecdb10ab91a6617a8bd887fb0be41fe41038c66040a34bcf830b5913b62768c868b67015c2d9407d8e0a01f2220c32d08811a4e3c08d828163188c058469180ae3de2340cf27083d0c061808dfa89071e8c241434b8f4a0d2a33fc06d1acd18b63168f3a8cef0cdc7e8466d87ba3072125ce4708e5069612581a4806f046401b466b9e0216b232dcf930839196675e84728ca33e042d6464b9dc211ca323ced908e519165c08c1c8c7b3d141b5462b9b7a16b2313cc9f06d5186663984928aaf155c531461780be1ccc30345578e62181a23fc5570055006600c847e865f0064197460780322b32026c019009917de00c8e668147006405145f380323e5a076c01901d9059e00c81668277006409d4031803200c20a2c0190289175600c8d528103006404045c380322e6a01bc019006d0bee00c82fa834f00640d345b580323dfa0efc01903bd168600c88a68aa700642a942f580320bd22cdc0191a71161e00c8ec88ae70064786457180323cb206fc01901bd02e600c80b88a87006448e451180322fea17cc01905f10d3600c834c8a1b006478e4505803233ca27cc0191dc513be00c8e7089db006473944eb8032341a271c0191869138600c8970898300644ba435380320d4a259c0191531126e00c8a68893300643e0448780322ada23cc019147d11b600c8abc88d300643dd443f80321ef220fc01914f5107600c8a26882b00644f843f180321cd21f5c01915950a1600c8ac314ae2a9c4258a0e82d3145c3a5413f8226152a08cc0191f2e16bc5d686c10e5a0fc40b4813f07d61ca400c87a1103a2abc5588a3914c6293c75e830d0232367c7d641698f4215ca09fc6c1115a0fc43948a630f420fc43968ec5027e167c0068169167504fe00c83f10e5a1ca45278a39058a2abc75e8bad153e1cac53a8ab112863e7c2718265050a16242c682d11e3e197c7c5813f02220d7a142c72900320a147cf84e30d821cac53a851707e22abc75e8ab11e3e197432f85a088131e2460f44038c663a32185c0191d6a28fc1858a6887e31e846e8815287df0b0c054407f80fe195a126c24d11a90fae3d08618877f00644a78a55156e044408580a887732b5c26585b91c3e3b5c6e58e84876b14dc4f04089958e02245608dbb017b0dac0778ab2811327d4563836b0dc61ccc52183b514560af47a2808915522f843b7844f014e02f434e85231f3217ca1dac019148a15b409d4089803228ac1b5860b0bae1b8c4fa8ac706aa255c15e856d0ac6308409d80b9005608fc20580030e722aec04488ed0cc2172c68d844917a614940dd80a70966225c28f838505e6218443c838d009211321d4c3eb0a9508a643989111a6210445b08db5048906be0d78fb4829b05341144367857a11b21a7c43f062d0d2673b80d08623351c3a78c2104660d9a181c6d71ab9)))) (q (q (q (ReplayFast.packedGroup 6 0x41c34842a38d863a6212ec57504ba0a8c17f8ba110320b8416f80c100b2074c0e7425d89360a8c1888493064210546ac881904ba3082188c2a318420eb432942a386163b5c15142fb88ee0bea173c3ad0b890a8e1518ad309350b4e7358332851715fc0284219857a0b620fec099015d01562298f94802f005c64b8b1300aa12b20d8c6330431062e492806e80f30e4403c8d9102ee0b9a0b9c6ad02da0bac239405d80c21062027c4ab0ca9010e026860700ba0a2c021804f00ee11ca06dc18b01b50176145805d020b17cc1b5405d851604142d6846d00ba107415e8b99009e013430382ff0ee605cc112816d0762191423985c30e5e107c02d84b311d20b4c487405b81ba1cbc311803d032e016c61e417382e60a2c239872f083e028c2c5855882e70a2c0bf828b083e04142d6846d0ee6013402e841d057a010c30384bf0c8a11cc3378743011a303c47e86ad165e0bac641828c82971cbc1f541058296013c026803d0c0e0bfc61082b1020a09440d886231c6d0416303804d009e010c2b684f1017218f461080dd029619142ba828b00ba0bfc2d981b5020a062c0b985c31d061b5423941738516181c02780430ada12cc278863d0ac615fc05c814b0c8a11b402e841d057a05cc20f85171bca1c7c1978ccd077a22a41468c01062105ce236872f0006134c1128bd51a31041625985630afe308415883ab007a3a840fe8c49020a05cc3ad85231bc2244427d8003113e182411285c30bc5064660c83fa8297181c2ba804d009e0bfc31680590322052a197c05d0516107415e832f0b86332c5eb41b1836238fa1fdc23307ea05dc2aa8da2879b07cc31b4307895215e415742eb9b22386432a84a9095612940bb800d072a0d020fbc6b70c0502c62fc8c5d0c061d5a03cc6d303ed01de058807700f10aee001805e852f19547b584a500b10a2e02e8307144203bc15d8297009a0174183804f0c0e0bfc0cb8a21007a037461e872f00b737840b9856b00b20a2c02d8ea085770174183804d0c46288214bc05d060e3b44510424782421b0c03f4241806a02d42fe40438c0e0134027804305fe0ec415b80b684430aec02c420f82d2107a05bc03d0c6637fc12f8220809f01740278297083902362c585170c7216b42368743181e1d2c4d588fd0d5a1adc35a85cd091e2cbc4b58c2b09621272021c0b70be6013405b83b10c0e0bfc021820f011a0904239420f841e1a82021c63d016e11b420e83b10c8a197c02e804d0c0e02e4021824705d60cbc0b685c3079a158c28b83ef82fe107a1e6c2bd112e20543fc893511b2243c45b88c70dd62f5c57685e30dba19246448dc30376136a175c607009a01741d88645016e18f41e68042848f181c026805d0762191405b863d008602e423684d30e5e0bac02683b109a61cbc051863d00ba107415e8607048e225c1e685c285d7107c28b8562848f243c5eb83cd090d010e25980b9007a107415e846d1732197c17f85ad0d4211cc311872f083e028c17582d3121e1d5c5d28b730d5a0a341de8cab0086088415886ab0992091a169c8b9168a225c49487450c1a318428c804b05a621fc22685e685d7028c20f84b30a7a1c6444e890f16b631745b98de305520bac4408277887614ba123c4cd091902de1d8805d0c0e013417f8307016e2884397805f04831cbc01e81971bc239040368ea11df102de1d8805d060e196c02684b91f6e181c1f7832f1ae60fec05b8a1d041f1ec413b8c14816f017418384b914561de449183b10c8a197c05b8355041e2f5c113c57f0ac5083e3bc8911121e244c44f88950fe623745e18af319122c4437586e9168610d4123893904ce068c27e88790482083a05bc77912460d5c50a83cf11162f9405b8911121e244c27e84ff113e1c7c44a87f311ba2f0c21e8b110dd62c5c49c822704810fbe0268607079b037434743bf82ee10a206dc0db189109de158826104ed0ec625f804c8297052c63542bb80a639f20fec3bd079e109c1ca828c80bb11e4027805d01de28e20fbc4a90ca901e631982b700f214247188fba80bb0174026860705fe0efa02ec04d0c0e0bfc23c83b10a0e00f45d381f7001a036c02e83cd057607f202ec04d007a181c23c83b10a0e07dc0068a390c4607cc244845300b90ec6027804d0c0e0bfc1d883be83ef07dc51c43b1807a065c08283b114720f360cb803d0e5e07cc235805d1bc10efe3178a38876300f460243a1859a0c7430c439d890e11b42d680a318ad0d160838368860b162c3bb8c12855f156c2af8058850f0abc143871285fb049c05042e7801a04841b242cb87aa0a9a14bc30508290a0605f8e7d0ad62b7a138c25d1cf9018e1388062844b018c11282718ada16d2112c0630bea198c2b685ac83af0b8417281d706a507c6395836a829b09c40a6406380c630740f1ced108e5077e22f8f9b131e2e8c14b80570a7d076e20a84b3030b05fc0c1c535083d05fe397847282e31ccc260414786d2380c0d741338e5e028a085c5a30b020032031c5d70d3a16d45d78062821305c409440638bae16d4031856281f31cc423c40e5883a11e43038df8810f1cc423940638032126c2eb85b5090e17cc1b5869d0cd2199c33084b3173215fc08582cb0212019c1e5875d1222243c48a891710a2225445887db01ca021c132800d06d615fc24d83cb0eba) (ReplayFast.packedGroup 6 0x27e2001c56d000612cc00a8005074e381c0c24005800617cc002800303c50016001836b01060054040807b19a602e4002850d083e028c0c885170e9a064400a839703523084487827f07e90206001841d0106124c60e81c106d612cc11284870b86020423685f717aa256c1f74003802a2ebc0014083810212fc0018473000604140018c1d0ada02cc11284870b86188c2598083083e11b400a895b1222227c0488343007a15d406e84fb00b211241588c430bcd02ce311856d002a02441a1803d0aea037434780590506087c302848a81231304041c00501032ebc00a4025831e0fa4217400582fe000e2b685af012200145d18002800b158c2b685330086009410e8005000615b405c8ed101fe117c31080810515009615d8005800a000c5d1856d00be158c3978025010600fc001856d01720bdc48887d708be035c3048f06804b000c344845f089e15d420b85630aee16ac01280e6810702cc001402f836a0862002c56d0a65000e2b68533002a07c472a8005000604aa002c0050ada03bc54f400583e200140178014800b020c0f880eb0ada02e4021835715b623b44758b2f15ea001400182270e01001651a8a4b00be05841e78aed0a4e0012041c1f1002a291404180e9025728f40f88043144a2ad42b680b90ac62a8c54b812b0afe0af42e5894b01d61ce402888ed11d61ae468d8897165e2bd428b851f18ba0b7c0dd8d22810700540f88a4501d2020c021856d1aa202e42b18a91051604ae0a5805e810707c400a8a4501d2010c2b683550ac602e456d88ed11721fcc47988dd11d62cbc04180ef0255020e30580b9152a35bc5168a1d0dba2c440ed81a301050aee00a856d057503a600a80e9000715b40f8805f000600520dcc1b90105064600a85690ace1a3c02c823303210bde0958a9283e315b40f8805e85cf0b9c17b42fb8a360c6a173c57f15250b7e18d880705a203441d942d78226153a151c01305f909fe2478e0a84a7218c12941bf8b9619a40df85e2804336b4087401f8042007400f8ddd124509a6685842484cf1a04539421b8e62010a0b1c21b02c509361d48d80845b0c540e088ed11e624643ec81ed16ad084e399804283b7172c57941c78466094a0b1c1c70ddd04ee11c8340814b093435e408397ae355435784d502c6029200cc5d514c22a845548aa303b628da00ac015010615b42d78018810700542b6859a802b020c00a81e282230f0c1b782bf05aa2dbc4218291165e084c3884015845a005207fc45f086500560418bdd002902f64728ab2802b02f400a856d010604ec24c8be1097e28840138a4e817b3b44041408984d203fa041c0890e56020c239872901130224048c56d01790226044856d002a099c25981110a4e158c39980430121044600a8267083a126c044828d06de0f0c15f856d096630745cc80a3083e2eec2118911121e211c42b85710ac637941ae81110b9a11cc1b380f884cf020c13f80150ada022404185631a26185c69082a31222243c48b884710ae1f6c49585391b2e0afc1e1836f176a3d2c67682d706b6068c08882670ff61ff441882f31a36090a151c56d0112020c2b18aeb0afe348213fc72f14c504562558054811304541b5856d153a1d0413f8539011109fe2b681150a0906a63ad83bd0351045613f811502fd09fe2b68115083e028c13f85630a2e0a8c48788951a8e30843a7854904660d12151c75b077a189213fc1150b86005420e841f0ac6145c2b680a309362ff4043c08708f1045604182a312221f5c39780150ada185c39c86091f5a324408a827e8547158c10e857f0546020a10ec56d1a42020a0fec4390a8d07d60fa8a5a812315fc24d828d078610741b786a508f208744eb8911121e245c640885106ba1f6c04881fd07820d22151c72f1079087624d80e508f23f3c42141f5972628c20cfc84d15b619b20c1cd8114e905c618c8556825332cc24841099e5219b407dc60b1099039e60c84ac814b05345884015802a15b417d40159d62005201ac9e31b0227d200ac183045a00540cf80bf05ca206407d81830ada158c61085770aea12640e6852501ce114c02f8035014a0424094853102ca11ea00ac56d02e22e8c61081f50ada384c0cf80fb0e9a0874037856d030607c400a425d9c2a17a20cfc183033e08b62b685ae833f060c0cf80bf103215b42dc8bcd1746218c0da85630a4a1124116805f0e5e2a4c5598e9f1dee2cfc7988a9e845b0ef46ea80aa833f15b40cf818303e31cbc648419f8106060a091c71d0a99039e1cf82330d2201f40398127095a0a8a00ac56d0ac6048c610857701f61264116819f174607c40738401002a05e2116c6c3192a3a0c253822d001909461fc812683eb0b940e682e503a6059a0edc3c91aa9060e2b6818318420eb440c84c10e66060e2b681db030603ec2f9849883b7060c07d81db184215dc3a785f108e61afc74182510a21076e2b681da830b061420a41f18d06087407d874f184208d428888e102cd060e2b682df06d63b4c2368225090e2e8c60e8479093609742598c21075a060c07580bf05ce124c2fb829b179a14940da84490bd222fc45c882f0fb623641058bbd11de07d400d84fd0bf5060e2598415030607c416fc56d08f2126c1e48ba30b8612cc2b18c211bfa15fc487889502fe107c29a85171bca10542a48145017e)) (q (ReplayFast.packedGroup 6 0x10400281e10702269c32f80290cca19ec33c85df0e621afc240829100e223f4437884318c2104c14782d505ba075416180f30fed01c65978af51b6a01c46c08425005a28c2038c003077a02ac1e483cb00fe1cec05283650caa134463f84ac80830074008800501de1ce4304804100b61cbc0cf405b8686037461e803d00b60aac06c80d500190106020874311fa2cbc3dc82b70326103435686c900da2c3c0c78760803b004400280e711da23ac3eb8071010a007407740859d6e299a00ec72f00c222544228b450c3e02bc3328731010a00744978301124d021630f892918c22cbc28989a7010a02be57481e0810b00a433c873103f608244698813010a162c75b8cf8810b1d5c13c86a503ea3d0467486bd0a2e023c26e82d680e3004400280ef11da2d1403887310e5e21341a1805a80e31d0c020c61f0cbe00a435f8e648023000c00280e7157e010453580170006187c3978a7d0b1614dc4f98731007a072452080e91902116c062801100b1011e06f8d808083000c55f800500ee007e67789f2802f1cbc33540058006039c0028aa71552281400f80411e6a03bc0018aa714c22c2448187d70e72182447e8b2f1b6a24243ed88771722211c55185b70a26269c04185170b1614dc0238017135612541dd4047808e06f414c837d05ba104c16181890ffe02ba00bc0030e722984553893f0a2e162c6c08537164e005c19c8549040604bc2094017800636b4356858b04f22e4c28b8db5154e24fc0cd81751ec2201c04984d109be2a8400b80ce80832a8c020860901de000c5538e7d0e860ad447e8c39165e1ab46d680828083000c6038aa6803f000c5518aa7127e197c0148639003e18243978a730a2e162c02f80ff0a26298479a8071008212dc2a08bb080e312045308a05047e06f415c81111b222932020c58b0a2e010433e8c61119223f418288cd19d20eea00fc003154e1ce43eb801f1d6e298200fc003154e00a439c88ed168a225431c893f003e2a442bf80850a2e020a00fc65f01fe2a8a002c00301ce00145638627180e000c5638a1100d623b45a2801f176229b200fcac10cbe1cbc07f8cf0800b039c002801f180e18242fb860f123e03bc2db851300e2269c4fe83811612240c47e890917221f5c59788770fb636d408288171076046c70780950092062429b872f04cd046e11f8e7c820b27f46da8805119a024c2a186bf0e5e27fc28b858b1b5a360429b8e4d172609e435e83bd13f6137c65580cf8a5e023c0674095907622840ba8e0f030204bc29d85170b161522049cdb50b2e0f141e58b0e80e339f43a182b511fa30e459786ad1b5a345200fc003000a039c4a9862b141e0d4434b873904ba1c6438d85cb0b9e173447681f91172211444a8959027201c400f8a6b049e075443e8c32803f000c315873911d62cbc4768857141e102c00f800880e3000c25a802388ca151a00fc0030c561ce44758af5165e08fc73e8a9b0afe1cc45208dbf07750026001813912a607ec0ba883910ca0bcc1c6809300460d843ac827304550016073800500e2002430785d913fa1cbc4ff85171e0634a2004c73911da1f5c45c8845003e3adc33d86790e7223b45a28c6103aa21f40fd8841105223ac57a8b2f11e61f6445c89fd001200b408d40718006001407389530c56283c1a88a6b0e720a1447688f706aa22e442288950fb60254038800314d6092406fc7311ad5025602484bb096e17946ee87190b9e17340ae854d1022024c18b407180061ce44758b2f1b6a23dc3ed88ed112a211445c895301be0dfc4aa8bdf05aa179404a8131026a1c741608123081e152421a83cb0b1e01c206fc0031b6a254c22a8175078a35d42cb40058cbe039c20581050e721cc447688f311d623d445c8b45108a1f645978af51162007c06f867b0cf23184002819b023627e46df82d116da163c0948a030b7e14e42cc412981fe282a08dc67b0e7223b45a28c610cf207ec42082a103aa21f4414819b0cca23ac57a8b2f11e61f6445c81c1001208146df81e705a20e142c783ba81bf000c39c88ed1172211400f88eb15ea2cbc205835114820af46df811b01be2a6c261857f0cce12ec1dd87190bc9046e0018abf0cbe03fa082c65f0bee1cbc07f805e8013070413a82a1040a07b400485cf089a179207fc7b90c3a144c73d40e98c3a3302073c0031452287c60d80e7144a13843978a190612144c30f803d0392123422d822081cf000c50f8a291836000c50f89f700d623ac59788ed168a183c3988a131456248c5148a2501ce03a450b8cb307061d645b0868b180e1ab457a8b2f0cbe00a4332867902ea233435e8d0b06ae159414b40e98006039c50f89f700d623ac3078731145628a46038003144a2bd45978a13143e28a432f80290cca1afc1758a1506ae0f3c0b0826881cf287c4fb806b11d62cbc3988a2b01ce1cbc09440e78006287c4fb860f1452301c001840b143e27dc03588f5116223ac597860f0e62284c5158923145200a433c89df01ce037c50e838b0afe317409b82790669039e51286bf0cbe1ee406bc5130c3a1c3205bc693104602da05cc387038625b205bc2d103ee2db442d40838e5e29ca03bc731010601da059c6bf05d502462068083856e0d0c05b4081870e070c70b407b823631a41234015800611e41b585ad0292126a002c02d02fa) (ReplayFast.packedGroup 6 0x14fa05dc003017503b600180ec8063000c018415580063a120a8c0031ad5053e0018f86829b000c55c414b800619620a4c0030d3104fe00186508273000c77c41378006192a098c0030c8d04be00182f48257000c2c34129800615ca091c0031e55046e001834c8223000c2d4410b800613e2082c0031d25040600184ee81ff000c4a940f3800611a2073c003087d037e0018a4081b7000c2d640d9800629aa06bc00313e503560018abe81a3000c55840cf80062a6a05ec003158d02ce0018a7c815b000c354409b80061aaa03dc003154d01160018a0e806f000c52b4023800a008c54f40278ee2301a011c0230b5e000c002802701662ac2013c003004615cc002802715622a4c5108ab314c6017c1c08037121e1ccc51c8b070b762e4a01bc00315622d145fa402f8cf2301a016c07b0ac23e12013c003004e008c2b980051566017c01688ed19222c7c7d683430c120adc712845901b6037471b81ad048100b602280050046288402f894315262d14422860d18c224a40ea8801005a182474f82b7192214e43998e37012e00bc51c402d8a4e102c3718b1f11d62cbc57a8037005a26ca01bcb451252250c3068c610336233c58f88eb165e00dc11d8194806f2d1449489430c1a3184104889500c2066c4678175101a02b4290882503aa200401b81eb163e23ac57a8b2f10ce201c38e8151084a0f64178809b0a720342056cb1f11d62cbc2bf828b0fde147c13c86bd09ba33a409f40378e3a00dc0fc4045800a008c510805f152601143048e9f010b0adc648873306860b8c22c803d1f7607bc080404592861b8c58f88ed11d62d140308b2f15ea18346308929149e066c0ba88cf008a021444b8ef70b960f5c03d8195015a15ec2c2847f1a56129401685ef147102b60288f410d5a023c255865d08fe08dc0854085857a26ca022cb2f0afe1fbc0ca83ba806f14e404b4023800a008c25c8003156202cc0018ab102321e84014803714c61964574804512061f5c39c86090a2636742cf8e7d0b920acc5d4800d031a016e395824a806f120c0018119156200a477b84c71d3e281c395872d14ea28e428b8b7e8047001401380b30ab2000c002803709de009c559805b11da1ce43048a6310e228841c0890f1046213c371802303fe02b404286390e6628e458382bd04d102162db8029010a2aaa056c0030a262acc2778a750496162c20180bd0ade035202dc00514421774531403780b600dc011405b800a009c023805a81231ee461b83d080b715640028aab156628844a18023056e1ee4013823b109e23b448787390c1230e420680910d5a27ac3ab87590b220ef473e867f047e242c1988903120a28e442388c7057a342c58680ad0b0500de6e8840c804700140138047000a2acc002802700b600dc01180b398362ab2011c0051f5a23b45a280231c6a298a011c7b91f5a23b40308023149d016e0138005006e0114023c771156501160148ef71f5a32fc476823b141100de0028a20804f000c0028ab0804739f42b58687056a0dcc1d788e70d85007e2f682d31cfa0f9c34382b509cd00163948003000a1dbc2b9858709de002630e851301fe39f4130825b0e2a1b240c783b6800b1ca4001800500122b1c60d8aa88013002407740178006005a00dc00317fd00262ac800901dd002e33a8c06801300140058c1b00121cbc53080e714e6162c3988a37191a3adc1e48917108e1f6c07b4009800a002c60d80090c46016c4f4872f068d002e0018005154e2b6c4758b2f00162ffc00180468017000c004862300b6007a004c0050dc6039c0d380270e7223b45a28009183628140228a4d0e7223b45a28b4b18c223ac57a8b2f11e6237462785b70016301c49f86e30cbe19d46c881750336224401d8921054e053c6df86d5001a28dc71c807f094217ba005c0030dc63cac01b4009800600140d3873911d62cbc47987d911da211462780e712a62a9c507835100121a4c14d8db50552082c15382d10fc2209c00d8e2906be079438e82bd045900260018aa7000a069c39c88ed1172039c507894506a223ac597889510ae2114371802700161a5c4df89590e321c6c2e785cd03f204e473e823f071a002442f84b5101a0572005c00312a619c4261871b0e3a002c2f28435004502be32f8029012b1afc30e8657130e1c3c13d82b881271afc32b861d0a26035c38881551cad020e2ac805e80ef12ac32e40718ab203ba020c65f016600a2002c72f000a017a00ec1bb0bb600461678471112d00162ac80e7000a0044554801d0e5e000c5538f3514c229cc28b858b00821ce40018aa703fe184c4608731103e28dc7b383c91e06311c0d288c4808323ac597873119190076002801115460074041403780061f14553401d80ee392a008c00500222b04073873114860af401b8abb0b9625fc0018ac7006e00a40b4401181de010400e87390022039c038872f14ce0e0453c85170b161cc45a08a3d188e17645fe40718e5e01c2042c11b012501c62db8041003a1ce43048011000a07fc073851303c2269c0428ae911fa2cbc08d8093012a1cc435f8dd100e1025653b858b0e6213b2049cae911fa2cbc6da83811206211c14789090fb621dc48288c70b96024c40b883b012a383c024849503122c3432680f30d761ae46a48d95053e05346ab40858022039c00e87390c12))) (q (q (ReplayFast.packedGroup 6 0xa9c03482a905a230f430d883b111e20e444080c5014e0b6c0e181bb053a1bc4375803b0d5e01242ff82430aba027464580070eaa0172005ca2101220d5404480310b6e102c043894314ea02a428b805115661e941f2872d14720af4036808f140e23b447988eb0c22101444a889711ba2bd444d800b1b72012c0cd88830162019403385890131019e4a1804b1106019410488691026075450382bd0a2e02dc03383db1c4e0bb406581e702260d3c2a740b79286066c50386110131019628b80650b1a033413b40b1928605d43568c5f103a1db4622857b15561ac42e985d10c8234ac179810d0a9d0146054808714ea02242c580b100da3aec02840b18152021c53a858b0a2e250c04486b70d6a01b40478a0711da23ac3088b45112a2cbc44d800b169631840c1804b1a56057c4418e4f03fa0172054c087098e0fc42578091098e021c53a835500460224018840b00060ba41ef80a90162023c50388f311d6184446e8b2f00a22d6c58785950a2a09ac13286eb116a197c555830701c2003425281210bdd02c60188023010e025a054c6ad0c42050411982ae813f30dc318836281330b4414a8162810f022439980870e5628e4559809900da3aea04ccb1f0016313c6dc88ed11d62d145978af5169637cc6df8d2a81230244510409788ba092a048c08900da023c4768061149d023e4b18a06801f145c2c580c5113a243c29782ef08c6027c00781270bdd021e2ac8030809b16541e9875a8063034402f80870a661cac001810b00622a4c510804d011228e450382bd12c618440f48db911d610145978c5d1c46002c695408980062ab2043c533008601b625f80228007000c021873108e601b4510401f8f72007a036c08700060c7c1d0817113d61ee415b800300860f1c1e8819707ce142c27a806d1e35021e239805f0426000a040c72901a101fe26c85468083063c3dc85130b3a1722001cfa3000500b62b2856100b1000e01185f300050046591891a80070044001802d00660402016c0030046004420e80db0082154c39880db183a0dac24d86e3005a0a3423c85a1057a30c475b82250b861c7c4298c470a5a043a020c01100671ee4004401d82ee08340718368802b008c1b5841d183a036c00e849b0aa6040400a846d08e619bc47880811206241447e8909113e211c42888dd165e1f6c05b873108f2168407280991d9604d42ae4015803a040401180db0aa6126c1b58011083a30745cc86e3005a0a34001804108f2168400a82bd06ee00cc75b88c5113e21440dd80991862089424385c30bc208ec7818871086e0222020c731000500b615f8061078621c4487875b1aae1d6446288230aa209b40e081c309d10076008801d0ede00b4095401d80460dac0088c1d01b6058420f8041090e08ec487801d08da36342ac401d804610745cc8c1d01b6121c11d890f109e089404085c3003a162c28b8dad0d5a11cc0c0828d00fe124c0e083a51c2e35a445b838905820b0c43b80a90a8d01fe00887b90046107404882b70c3e1cc425e841518b211e40568c6d072a09541de8d2f0b2501060118161083e0dac008841d008211cc2ac80db183a11b4337873108f20af4046405d965e226c5ad8da0808300443dc802d8012000a00ec5590023008c2f980018002008c06d849b025210740b08d5f08e6107c094836b09660ea45b94003804611ca000c12900460dac20e816101460004239817f051a1cc423c82bd000611cc398847901b63074236866f083e028c094836b0966007400887dd121d00463ad8757077a004200ec0db183a11b4337808c80232c940b940018002008c0b0841f014604a41b584b3083a307406d8b9908e606141468041005a121c2e180111222243c4238b4501da24a43068c61041205d4401801d0e6211e415e889700ba0b62008c02301b612cc1b5812902c2028c20f841d08e606141468041005a170c2438c1d173209e43ab86b90022240c423873108f20af4615871f02fa0aa428c851b0ffa0c5c0dd8d9505aa0e2402ec535012d00461b5812901461d5c06d84b3083e0614146841d008200b42438b99018630ac04340018046058420f812906d612cc20e8c1d01b60044236847300ba0004243890112b5000606d846d0cde107c051840b02520dac2598b9900fe240c48288fd113e211c42880b911ba2cbc13c8f410e6211e4058887b000207044df85e30e320d7c0478115127226aa000cb5b18560aa441382a710760af4337829d0b621bc417884ff0192032c000835f062e14643a5407f81b611b43378e2080bb028c094836b083a036c02e828c8023008c0b0841f014604a41b584b3083a307406d8b9908e606141468041005a121c2e18011120623f444f8b2f1bd609e43ab81bb0d721cc423c82bd18562054168851905f5004660e841d01b6107c020802d090e1b7c2e18b9901da1834630817500fe2444487889f1bd606ec008407f81b63074306841d083e010401684870dbe2e64630817502d203e2016c6e30c72388447e8b2f0eb60ef4016851702b5010606d865f044a010435f851700fe19542478547112a223448789070eb62d943a3418582520dac0c0c41d02ff036c02ec05d01f105f61e282a707aa1d620b4cc5d01861d5c3ac85850595056e43b83bb02b615220b0c02302fd000e001839c811b000c046415d8006) (ReplayFast.packedGroup 6 0x36418680de810f27ac1928a6280e30364191804480db000400381cf103205546ac406987720002028c001083639f42b583a308563c446ec83e7039a148c233806e806f27ac1898a388037284419389f480233a8c0004007800e1ca40088129020204ac3b78009000d00460038729000e3b4400840178a6e006a008c011002e035403d8adb11d62bd459780bd006e001c02880df19062d7c397852b0165005e0348071002202f40368111006e001c00b873101be0b1439780b31bca0534042808680d33b44003404f82d60002020ce07000100d6394812a804b00042b08657009e218c7a880c1035601ba008c0071da200d400882f9004a17dc03440258002001c3978051006a004417c85a5004a0422018c84d0cde19b2008c0070e520042011c5f7180d00460388051008200d409580071da2008c2fb873911d62bd439782a5109a3d3c018837900222d7a011c023042e0002038c071000d00d60038729000201440368023000e3b4401a80870112023c01f835301d2116c6d480ac811f000473e825f04c22f32044c007004601b40288035010e3b4401485130c3a02ac041803f16a202243008710811300040448e7c8107144c30e8ed10202023438886ad0105023600080bf1de639f2044c25904ae1442043c56f18d2024a01ac001000e008c289861d134e3b44036805101560404221872f010a00a42ac8087006a02243568e7d03a60acc3888255159e1c2c0374089820230b4734408780da001c30e890f168a3d3c6f881e0810b0004289861d134e02140378e7d1de62b3c2404085800207cc0e581b3046239f2041cc0719c2189a036c0230066001a028c731000d008e077800781a201b4011800705f20142036c023000e0be41f580698e7200964768b4507f9001e00080071caa27ac3958e44803f042c25f8025003d019e56c80008047008c068406581fa0002021c5a70001010672a8000804701042fa8001000e0464014802300861e8403286091d3e144c5f3859f0296293c5318df106e224243ed85c902f6103c46184410e66092a032c023000e0464014814b149e298c766873880c300046ac8271103101764f08537036d016e3c483b514b501362218000808700040218e9f152614e419d89ea8087046c34d4023800e010c0118e9e8087000400381190052010c2d3805a808704dc60340418b5e001a011c4830b5d001e0688ab30082010c0118101000e250c5278aad06f20132020cab30046001c2fa804080a3298c5278aad1a82013625f808e8097112c00040438ab22acc0118041949e298c41081c51525008e0688ab30046017c00383f100020ca4652856b0af9008e01186091cde001a018c92706f228f2011cb1f0ee2001c0118031007339f402b801f8002117c00f844e806323ac59787710e660b9a012c001099e077a011c0070ee20086000845f089e158400fc6350a51001e068801f000e293c53184091d3e0094000401f8002001c00f80b30a6e395406b401f8002007c0948771000e008a00fc01f000e0fc200fca9f000e00845598001010600c4000894306521ce447683791a2e2ab4555824b003e017a018ce9f004b1694125402394fe169c0924021800e291c02f80010b4e3d3200ac00108361ee419480250cbe00a43618712800f03440238ab30e66008474f873911da250c4758af5165e00542938559149e0de40038a071472045c1ac82c515da38b45af858f1a1602940f380c705a2346c18d402181a2000400a802f0e660084080812b066e0adc01183ff03620104144402f88620002011c0010ad62b82010c0010e6600545278e7d00ae05ac22180ab1566298c1b88a3913d63094427887116be03c420740158e66034400a8a4f15663a7c0948fad11da250c4758af5165e2a7c5a281290a062a4c51c8117005e0dec62d82c51a16161401c4015802a293c00080fd15662a4c4d189ea802b1ccc531800f002a182404283ea802b04a439c88eb165e2acc0948a930afe045a007c0010ac205aa002c001017e15942b0867680070b34000c001001e010a000c005000200841b54001801e00542eb80050ea6000c000849b083a036c09784790b423adc4238d6101ed0056002804b083e1d4c001846d0002126c20e80db025e307400a84e311e2240c47e8847165e30a45ad86930552209c007847906ee00c47154005800a086c0118ed10009012e397800480431ca4002400f8e62001623980d11442000c000812f02e20014007808908fa023a007c00114c50016000817100d9000600080430e62003a000c00f0e52003c768800f000604ac002836b01b60004025816d067e243c010404b8002001406d8003025611b41b5800f083a1cc423c8c1d057a19bc3978049811a107a000c559000100ee1c98c6480030004768800f88e600160078004800f0f4c6c24005800e3b440024031834207aa007c0430e62001e00380d080171cac4264007800604c40058043000e1cb455940078062002c0218a2107421ccc04b80310016010c51083a1063e27ac0448a9f0cde001c2ac83df0e6629d40cb8003187a00f430d80dd09ca003c5a2823b0e8a2aac1b68c4116ee049c05a400781122a7c33780310016288418f89eb00060fac02183a10e6629d40cb831d0b6e102c527814f057e018408f88d9121e240c47e8b5b1a1e013444f884710aa)) (q (ReplayFast.packedGroup 6 0x1cbc00a87310036000c42683dd0006328c60d4015800e002c397800300be00a401b80148053006c0018030804f046c000401d8cbe00042b08565019e071c02c401b803a00a400d800b000600563988014803b001c00586bf1ed6006c001801d0e620d4c032800306a6001c32a8e190286077403784a301990076005872f010a017a00dc00b0066017c397800b8006006c00e878900ba002c00d801d000e131c055812107ca052c43180b90182009c085808b06960a8a013c76f000e1cac1f2814b00be054c12a8e7c803b002c00d872d003a000c651872b004e19b201dc72d01c5009e001872b1836213200ec01b023200a400580030e5a328c13e401b80160074014801b025609f4001809680370074014800b0006006c0e78101180d006e023801d0052002c00d805f180e000c01f82ff00a2328a00dc01d0052002c00180270036301a013c01d0052002c00187331946009a00ec00313d63914005801d000627ac0038539152639f43998057016208cc1a9840706c6044478f401d800627ac722800b000e011400380ab000627ac29c8a931cfa00ec119801c80cb1a14088405b815604c41f1813a808b02ac2f588630269008e1f082370295002e0018023008a016c032804500161cb40334065808a002c032810100cf000c00a40658046001c04980f70c5101160118007022618a2011c72b000e008c0808129006f00bc09b40238016000c3998037180d00561858c068017000c014800b0f0a008c00a81191099005601187710202005457d40238ee200a43958101008a2bea005c00b0cde2a7a005c0290006008c08c800a80a7044c0964023955a00a400380f9004618a400180450e660c2a011c023009b000c12540158052001c07c865f000602ac04c82b702b6013c096816708ae128c7eb844707e214045bb8015187e030a011c73911d62cbc014800701f2008c022873314c628e45598dfd1cfa2a4a022c00701f202ac04c815b009e04b40b38457094632e2011c029155a001c07c802c8007014c01180d5000604fc026861100e60112001c067004601ac032808900a6035406c812f01d61ce447988eb11ee1f5c46e8b2f0fb60044022829b0006052447784d700da02cc04080df01b202f40a8869318522e546988245082101b6032802301b2014c06a829b011204bc075852700da1cac06f80d9017a05443498dfd045101b606f80d9098e02f40a88693172610440ab85bd0889000e0118011008a0194029812f00d6022439c88f70fb601ec06a86710ce6000c04081508007019401180d900a6035414d80ff025e001c1aa8d111a62000a035c14100ca014c011807b00f20354097811d00d601b40da814d00e22f4a03cc14100a6048c035c007011a008c0328053025e02fc09280ad00d61cb405e806d00e2031c39c80bb0e6623ac356819d016501ae00381250ac2033a030ca730b163232026c05307d6056475d8aac8047001c035806100d6014c0328007017e013473e856b01620434072812510c6008c091810501e205bc181865680e7020c0af402380ca014c0978ad3004501ae077805f00ce0194029812f000e02fc03487330a4a01ac265865f0246033c072872b04a5014e029800700fa01cc02f400180f200020b3c18b0001058e0eb800082c33b0c000410382060002096c12d0001057e744800082bb0fb4000415b87e600020accfc3000105562be8000829f1714000414b9a6e00020a1c167000103d607a800082830dd4000413784de000209acf0f000104c60ac8000824b2064000412195de000208fc461000101be0378000823b3564000411b855a000208bc9cf0001044e7ef800082230a4c000410d959e0002082c691000103f6721800081f308d400040f78c860002078ca53000103b6522800081cb3d6c00040e38a220002070ce530001037610080008007000c1c740cf9b960002066cdcd0001032e6528000818f24b400040c588ea0002061c8af000103060608000817f02fc00040b985ca000205bc2e1000102c61cc8000815b0e6c00040ab87220002054c1d90001029e0e68000814b0744000409d8396000204cc3370001024e1958000811b0cb40004083867a000203ec0010f4202fc73e8acf14a63bcc1fb876716a501ce395805280d701940348ad304f90186140800080a7019c032810100a601ec0368071008a01ac4758b2f017a001c043807300c205446c080b30e5e0342039c007010e0194080805300f601b4038804500d623ac59780bd019e2cfc0a8873101a1014e0368065013a02640298073000202fc0368065013a2b4c0298513000e187404689a71cfa15ac5678f5b01261c4438b81cd00521b242e385c10106047472d83bd02f101ce0008ad30202001c7d688ed168a39f42b7856b030e0e641198363080e01f41b480731962049c256409d80c2014e032806d0202026429980ef00ca2b4c0038fad11da2d1400080bf15ae116c0c38dcb02ba3d6c029814313a6077204cc007010f000405f85250aca158422980591eb60734015869080db01a4032c001148a001a008c04d00c9001e0038011010e01b45694087800e004404c830b0e62021a04cc01100d1024636984a911f5004600880070122328c398809793d60c9c50340918002001c17f8ad709960412008c001042e017c39780111921023e1b680408113) (ReplayFast.packedGroup 6 0xb80131da2001400080030012007c003801d06d605b40088001000600140038009003e002c006828d183a0dac0b6800f16aa12cc0958037092617dc00a8903120a23f444f88dd118e2cbc0df81b91bd5005600280070006002c60e812b1215003e0018001000a001c004801f003a0dac0b6800f0023168457e400f8026000c006828d01da1cbc2ac84c0801b00040038009003e000c002801d08f20dac0b683cf15f9002e0008003090d00260008007000a000c331400180263b440098729000a007c0038003002600041b58c1d006a1cbc20f8009093626bc1264009800a001c00f800300260dac000800b0e5e107c2c5800d09663074337800f0bee124c01a80ed008a105401f8479061e027c1de81771b022d642378507122222dc242885108920024580400d80260014001801f000e002c60e866f006a1e2c29e88fd121e0014009800306d600d4397841f0a2e360436d80ab07510006009801f000e000c0058c1d001e124c3978731022a021c20f8479082a0c3c000849b005216841a985350c2a08e4259836d09ee195c2b581108003004c002800b0046000402d800d012204e2005c013003e0014001800700160dac60e866f006a007423c814500420122005c0130006001c146836b0e5e004420a800b0ab2005424d4011800a004c001872f083e1cc423c800f092600d4064830f040e0062007c0130e52004c768800306d6003c00d80130006001c397841f0b16007423c80250022105429a84b3006e2e7424d401b80060a341b5801d08f20f3c00280030026003c1b58035021e001c0128b9f1b01003e009800306d61cc400785a1004e006c014c013022a01bc01581050059009e00f80070006004c002800f09361cc4397841f08f2188c60e8025051a0514528837115fe393448188fd0d5a028c42888551bde0d6c20a8223007a020c07e865d00ee131432b80e1094a02d40a7809a804b007c00380130006197c33781171839007e002800308d9002638d85e0800b004c76880170006002400f801d08f20094080849b06d6001420a8021083e162c28b80c9171e24444878851172222546f7852f05920b1c03f40258ab2009200fc01f004b001401084c0803f00cc00940178e52004a002c0130e52000c003800509360dac080801f0ab2007423c8021083e2e3c4878b45030e005c00f8c310025005e0018007003e1564002836b0936004c146872f002d007e0038003003e0dac002849b002612cc07380250afe007423c8b9d0cbe02540314025810e001c001801f000a0dac24d828d07860dc40738101002602bc0998c46803f01a4002c0130e52000c003801d08f203b414680430966004c1b58129000a007c2bf8c83121e2d1429e8747030e197c1b686bf01a603d200fc003000e001400e847901da0a341b583cf008604a400f80210146023c62340218e5e004a00fc0030026197c03186bf004900160018007008604a400980ed003a051408182250b860014397820e803b1cc400940198ab212ca00bc41f0b1622ea00ac0a31175004e0018472801701042b080dc8013000c5cc400781b6000e003800301ae005c005400780163b4400980090bee000c01f800b0c12001c00c801506a61cbc02f851301d2269c22d80cf019a02dc03780a71cf9006600980090bee002c01980ee8027004c394800a8027002c7688013003e00240958003003a0054010810911d62cbc07d8018803b00240058609000e02ac089815b013204dc02780531cfa01bc079846b00aa114424f8211077d004e005801f00121cc409580030e5e0074013810911d62cbc426860b0025009e003800b0036013c029845b00de128c7ca401d800e002c397801f0e6204ac001801d004e1f1408440218e5e002a00fc00b0012182400380210a26269c00f8e7d005e02e403781f31815007e00f8006804303bc00540158e62002e0058fc50011002e00580091d3e0fac3048003000e008400a87a10a2615ac5f380cf0b3e06642e483f913050086026800b00123a7c1f58609000e1ccc00a8513126239f4017805701ca01bc003822f01620584203401580063242009c0611551002e0048e9f07d61824003811302b6013c096850f00de39f4498805e8013002c39480290026001c0048015003e12fc003800900161cb400183530042131c0b180e301820294018814704a20282018c4c706c60d9411e80a100ea049a014c013001600240018007002a007c3968163018213cc08f868d00b202a4119802104c6085401d401f89e6033a00ac5af0015004e0048007018a002c1f2814b002a022c09080ab098e007c3d2834b085a04f4009812700de03c473e401f803e000c0048007018a002c00a872d1946048408384c702161ce4476889514ea2d9c549401f8e56002a00ac00b0f46046400383e50296048426380090006005409e8165187e1a54009812702ba0a1c11e806f01e10056055842d181a0ad40d780b901823272005c0091da20344004800b025617d4094400b801600240018015039e012c185401580160bfc0048003000e03140658ca302aa1ccc279805e80170024768802907e2002400a800b0072007a014c7330099008602b80a901990056010800880173e8c004c0030012035c00b80d100130024394800a8013002c00a876f020204ac0048128803702741e640158016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474032 : (runProg 6 (evenMask 217) (s2474032,get4 s2474032 0) p2474032).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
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
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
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
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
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
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  intro h44 h51 h58 h61 h100 h106 h110 h123
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2474032 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3415,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z952,Z4039,Z952,Z952⟩,Z1582,(R u123 Z2637 123)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3645,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u71 Z1146 71),Z4132,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u100 Z1841 100),Z2780⟩,⟨⟨(R Z577 u108 108),Z3875,(R Z577 u108 108),(R Z577 u108 108)⟩,Z1376,(R Z2033 u36 36),Z2896⟩,⟨⟨Z751,(R Z3967 u51 51),Z751,Z751⟩,Z1494,Z2386,Z3273⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3491,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1003,(R Z4057 u51 51),Z1003,Z1003⟩,Z1623,(R u100 Z2681 100)⟩,⟨⟨(R u65 Z399 65),Z3725,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1187,Z4148,Z1187,Z1187⟩,Z1881,Z2800⟩,⟨⟨Z622,Z3906,Z622,Z622⟩,Z1392,(R Z2086 u42 42),(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨(R u1 Z795 1),Z3983,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1517,Z2418,Z3298⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3550,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u6 Z1060 6),Z4075,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u65 Z1670 65),Z2712⟩,⟨⟨(R u106 Z466 106),Z3794,(R u106 Z466 106),(R u106 Z466 106)⟩,⟨(R u57 Z1225 57),Z4164,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u70 Z1938 70),Z2834⟩,⟨⟨(R u70 Z667 70),Z3926,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1417,Z2287,Z3158⟩,⟨⟨Z860,(R Z4003 u51 51),Z860,Z860⟩,Z1537,(R u110 Z2464 110),Z3315⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3601,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u70 Z1103 70),Z4095,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u106 Z1736 106),Z2754⟩,⟨⟨Z513,Z3833,Z513,Z513⟩,(R (R Z1318 u89 89) u122 122),(R u7 Z1978 7),Z2858⟩,⟨⟨(R u7 Z704 7),Z3945,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1454 u61 61),(R u110 (R u106 Z2360 106) 110),(R u123 Z3243 123)⟩,⟨⟨Z896,Z4019,Z896,Z896⟩,Z1562,(R Z2562 u58 58),Z3353⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3425,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z976,Z4043,Z976,Z976⟩,Z1586,Z2647⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3668,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1153 71),Z4136,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R (R u100 Z1849 100) u108 108),Z2784⟩,⟨⟨Z584,Z3879,Z584,Z584⟩,Z1380,(R u100 Z2043 100),Z2904⟩,⟨⟨Z761,Z3971,Z761,Z761⟩,Z1500,Z2393,Z3277⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3505,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z1025 u5 5),Z4061,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1635,Z2686⟩,⟨⟨Z424,Z3737,Z424,Z424⟩,⟨Z1193,Z4152,Z1193,Z1193⟩,Z1892,Z2804⟩,⟨⟨(R Z630 u69 69),Z3910,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1402,(R u44 Z2174 44),(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨(R u1 Z806 1),Z3987,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1522,Z2424,Z3302⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3568,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u6 Z1073 6),Z4081,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1693,(R Z2722 u61 61)⟩,⟨⟨Z484,Z3810,Z484,Z484⟩,(R u57 Z1232 57),(R u70 Z1947 70),Z2838⟩,⟨⟨(R u70 Z676 70),Z3930,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1421,(R (R Z2299 u46 46) u61 61),(R (R (R Z3183 u46 46) u58 58) u61 61)⟩,⟨⟨Z872,Z4007,Z872,Z872⟩,Z1541,(R Z2486 u108 108),Z3320⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3610,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u7 Z1116 7),Z4099,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u100 Z1774 100),Z2760⟩,⟨⟨Z526,Z3854,Z526,Z526⟩,Z1322,(R u71 Z1994 71),Z2880⟩,⟨⟨(R u71 Z720 71),Z3949,(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R Z1479 u89 89) u125 125),(R u110 Z2365 110),(R u123 Z3256 123)⟩,⟨⟨Z903,Z4025,Z903,Z903⟩,Z1566,(R Z2567 u58 58),Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3445,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z989,Z4047,Z989,Z989⟩,Z1612,Z2665⟩,⟨⟨(R u1 Z370 1),Z3690,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1163,Z4140,Z1163,Z1163⟩,Z1857,Z2788⟩,⟨⟨Z599,Z3883,Z599,Z599⟩,Z1384,Z2051,Z2908⟩,⟨⟨Z777,Z3975,Z777,Z777⟩,Z1508,Z2398,Z3281⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3517,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1037,Z4067,Z1037,Z1037⟩,Z1639,Z2691⟩,⟨⟨Z448,Z3762,Z448,Z448⟩,⟨Z1200,(R Z4156 u51 51),Z1200,Z1200⟩,Z1905,Z2809⟩,⟨⟨(R u6 Z638 6),Z3914,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1406,(R (R Z2218 u105 105) u108 108),(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨(R u65 Z830 65),Z3995,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1528,Z2432,Z3306⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3575,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u70 Z1089 70),Z4085,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u100 Z1720 100),Z2730⟩,⟨⟨Z496,Z3823,Z496,Z496⟩,Z1277,Z1958,Z2843⟩,⟨⟨(R u7 Z688 7),Z3934,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1425,(R u110 Z2304 110),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z880,Z4011,Z880,Z880⟩,Z1549,(R u57 Z2505 57),Z3327⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3615,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u7 Z1124 7),Z4124,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u100 Z1780 100),Z2765⟩,⟨⟨(R u44 Z534 44),Z3861,(R u44 Z534 44),(R u44 Z534 44)⟩,(R Z1346 u59 59),(R u71 Z2002 71),Z2885⟩,⟨⟨(R u71 Z727 71),Z3954,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1485,(R u110 Z2369 110),Z3265⟩,⟨⟨Z926,Z4029,Z926,Z926⟩,Z1571,Z2586,Z3382⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3470,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z999,Z4053,Z999,Z999⟩,Z1618,Z2677⟩,⟨⟨(R u1 Z379 1),Z3703,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1174,Z4144,Z1174,Z1174⟩,Z1869,Z2793⟩,⟨⟨Z612,Z3901,Z612,Z612⟩,Z1388,(R u57 Z2078 57),(R u57 Z2926 57)⟩,⟨⟨Z786,Z3979,Z786,Z786⟩,Z1512,Z2413,Z3291⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3524,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1048,(R Z4071 u51 51),Z1048,Z1048⟩,(R u1 Z1653 1),Z2700⟩,⟨⟨(R u106 Z457 106),Z3776,(R u106 Z457 106),(R u106 Z457 106)⟩,⟨Z1210,Z4160,Z1210,Z1210⟩,(R u6 Z1921 6),Z2820⟩,⟨⟨(R u6 Z650 6),Z3922,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1413,(R u44 Z2242 44),(R (R Z3074 u58 58) u59 59)⟩,⟨⟨Z849,Z3999,Z849,Z849⟩,Z1532,(R u44 Z2440 44),Z3310⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3593,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u70 Z1097 70),Z4089,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u106 Z1727 106),(R Z2750 u125 125)⟩,⟨⟨Z506,Z3827,Z506,Z506⟩,(R Z1293 u58 58),(R u7 Z1971 7),Z2847⟩,⟨⟨(R u7 Z697 7),Z3938,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1440,(R u110 (R u106 Z2356 106) 110),(R (R Z3233 u59 59) u61 61)⟩,⟨⟨Z889,Z4015,Z889,Z889⟩,Z1555,Z2542,Z3335⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3632,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1130 7),Z4128,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u100 Z1828 100),Z2770⟩,⟨⟨Z570,Z3866,Z570,Z570⟩,Z1365,Z2011,Z2890⟩,⟨⟨Z735,Z3963,Z735,Z735⟩,Z1490,(R u110 Z2379 110),Z3269⟩,⟨⟨Z933,Z4033,Z933,Z933⟩,Z1576,(R (R Z2591 u113 113) u122 122),Z3388⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3417,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z964,Z4040,Z964,Z964⟩,Z1583,Z2639⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3651,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u71 Z1148 71),Z4133,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R (R u100 Z1846 100) u108 108),Z2781⟩,⟨⟨(R Z578 u108 108),Z3876,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1377,(R Z2034 u36 36),Z2899⟩,⟨⟨Z755,(R Z3968 u51 51),Z755,Z755⟩,Z1496,Z2388,Z3274⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3498,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1004,Z4058,Z1004,Z1004⟩,Z1626,(R u100 Z2683 100)⟩,⟨⟨(R u65 Z405 65),Z3727,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1189,Z4149,Z1189,Z1189⟩,Z1884,Z2801⟩,⟨⟨Z625,Z3907,Z625,Z625⟩,Z1393,(R u110 (R u106 Z2161 106) 110),(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨(R u1 Z798 1),Z3984,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1518,Z2419,Z3299⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3563,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u6 Z1063 6),Z4076,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u65 Z1673 65),Z2713⟩,⟨⟨Z468,Z3801,Z468,Z468⟩,⟨(R u57 Z1226 57),Z4165,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u110 (R u70 Z1940 70) 110),Z2835⟩,⟨⟨(R u110 (R u70 Z668 70) 110),(R Z3927 u51 51),(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,Z1418,Z2289,(R (R (R Z3179 u46 46) u58 58) u61 61)⟩,⟨⟨Z863,(R Z4004 u51 51),Z863,Z863⟩,Z1538,Z2470,Z3317⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3602,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1105,(R Z4096 u51 51),Z1105,Z1105⟩,Z1746,Z2755⟩,⟨⟨Z521,Z3835,Z521,Z521⟩,(R (R Z1319 u89 89) u122 122),(R u71 Z1988 71),Z2859⟩,⟨⟨(R u7 Z706 7),Z3946,(R u7 Z706 7),(R u7 Z706 7)⟩,(R (R Z1476 u89 89) u125 125),(R u110 (R u106 Z2361 106) 110),Z3247⟩,⟨⟨Z897,Z4022,Z897,Z897⟩,Z1563,(R Z2563 u58 58),Z3355⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3427,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z977,Z4044,Z977,Z977⟩,Z1587,Z2658⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3670,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1155 71),Z4137,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R (R u100 Z1850 100) u108 108),Z2785⟩,⟨⟨Z590,Z3880,Z590,Z590⟩,Z1381,Z2045,Z2905⟩,⟨⟨Z771,Z3972,Z771,Z771⟩,Z1502,Z2394,Z3278⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3509,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1027 u5 5),Z4062,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1636,(R u100 Z2687 100)⟩,⟨⟨Z427,Z3739,Z427,Z427⟩,⟨Z1194,(R Z4153 u51 51),Z1194,Z1194⟩,Z1895,Z2805⟩,⟨⟨(R Z631 u69 69),Z3911,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1403,(R u44 Z2177 44),(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨(R u1 Z808 1),Z3988,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1523,Z2429,Z3303⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3570,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u6 Z1076 6),Z4082,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1699,(R Z2724 u61 61)⟩,⟨⟨Z490,Z3817,Z490,Z490⟩,(R u57 Z1234 57),(R u110 (R u70 Z1949 70) 110),Z2839⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z3931,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,Z1422,(R (R Z2300 u46 46) u61 61),(R (R Z3184 u46 46) u58 58)⟩,⟨⟨Z873,Z4008,Z873,Z873⟩,Z1543,(R u57 Z2493 57),Z3321⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3611,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u7 Z1118 7),Z4100,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u100 Z1775 100),Z2761⟩,⟨⟨Z527,Z3858,Z527,Z527⟩,Z1328,(R u71 Z1997 71),Z2881⟩,⟨⟨(R u71 Z721 71),Z3950,(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R Z1480 u89 89) u125 125),(R u110 (R u106 Z2366 106) 110),Z3257⟩,⟨⟨(R Z921 u51 51),(R Z4026 u51 51),(R Z921 u51 51),(R Z921 u51 51)⟩,Z1567,Z2579,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3446,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z992,Z4048,Z992,Z992⟩,Z1613,(R (R Z2670 u36 36) u51 51)⟩,⟨⟨(R u1 Z373 1),Z3696,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1168,(R Z4141 u51 51),Z1168,Z1168⟩,Z1858,Z2790⟩,⟨⟨(R Z601 u5 5),Z3884,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1385,(R u100 Z2054 100),Z2909⟩,⟨⟨Z778,Z3976,Z778,Z778⟩,Z1509,Z2399,Z3282⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3519,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1039,Z4068,Z1039,Z1039⟩,Z1640,(R u100 Z2692 100)⟩,⟨⟨Z450,Z3763,Z450,Z450⟩,⟨Z1202,(R Z4157 u51 51),Z1202,Z1202⟩,(R u6 Z1909 6),Z2810⟩,⟨⟨(R u6 Z641 6),Z3919,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1407,(R u44 Z2229 44),(R u123 (R u121 Z3041 121) 123)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3996,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1529,Z2433,Z3307⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3579,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1091 70),Z4086,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u106 (R u100 Z1721 100) 106),Z2742⟩,⟨⟨Z501,Z3824,Z501,Z501⟩,Z1280,(R u7 Z1962 7),Z2844⟩,⟨⟨(R u7 Z691 7),Z3935,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1426,(R u110 Z2306 110),Z3211⟩,⟨⟨Z882,Z4012,Z882,Z882⟩,Z1550,(R u57 Z2506 57),Z3328⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3616,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u7 Z1126 7),Z4125,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1783,Z2766⟩,⟨⟨(R u44 Z540 44),Z3862,(R u44 Z540 44),(R u44 Z540 44)⟩,(R Z1347 u59 59),(R u71 Z2003 71),Z2887⟩,⟨⟨(R u71 Z729 71),Z3959,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1486,(R u110 Z2371 110),Z3266⟩,⟨⟨Z928,Z4030,Z928,Z928⟩,Z1572,(R (R Z2588 u113 113) u122 122),Z3384⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3472,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1000,Z4054,Z1000,Z1000⟩,Z1620,Z2678⟩,⟨⟨(R u1 Z383 1),Z3716,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1181,Z4145,Z1181,Z1181⟩,(R Z1874 u5 5),Z2794⟩,⟨⟨Z616,Z3903,Z616,Z616⟩,Z1389,(R u57 Z2080 57),(R u57 Z2927 57)⟩,⟨⟨Z787,Z3980,Z787,Z787⟩,Z1513,Z2414,Z3292⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3545,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1051 u69 69),Z4072,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1656 1),Z2703⟩,⟨⟨Z459,Z3778,Z459,Z459⟩,⟨Z1212,Z4161,Z1212,Z1212⟩,(R u6 Z1924 6),Z2821⟩,⟨⟨(R Z656 u46 46),Z3923,(R Z656 u46 46),(R Z656 u46 46)⟩,Z1414,(R u44 (R (R Z2245 u36 36) u42 42) 44),(R u123 Z3085 123)⟩,⟨⟨Z854,Z4000,Z854,Z854⟩,Z1533,(R u44 Z2442 44),Z3311⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3595,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u70 Z1099 70),Z4092,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u106 (R u100 Z1730 100) 106),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z507,Z3828,Z507,Z507⟩,(R Z1294 u58 58),(R u7 Z1973 7),Z2853⟩,⟨⟨(R u7 Z700 7),Z3942,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1450 u61 61),(R u110 Z2357 110),(R (R Z3234 u59 59) u61 61)⟩,⟨⟨Z892,Z4016,Z892,Z892⟩,Z1558,Z2545,Z3339⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3633,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u71 Z1139 71),Z4129,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u100 Z1829 100),Z2771⟩,⟨⟨Z574,Z3868,Z574,Z574⟩,(R u123 Z1366 123),Z2013,Z2891⟩,⟨⟨Z739,Z3964,Z739,Z739⟩,Z1491,Z2382,Z3270⟩,⟨⟨Z949,Z4034,Z949,Z949⟩,Z1578,(R (R Z2592 u113 113) u122 122),Z3390⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3422,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z973,Z4041,Z973,Z973⟩,Z1584,(R u123 Z2640 123)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3661,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z1150 71),(R Z4134 u51 51),(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R (R u100 Z1847 100) u108 108),Z2782⟩,⟨⟨(R Z579 u108 108),Z3877,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1378,(R u100 Z2038 100),Z2900⟩,⟨⟨Z758,Z3969,Z758,Z758⟩,Z1497,Z2390,Z3275⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3500,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1017,Z4059,Z1017,Z1017⟩,Z1628,Z2684⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3733,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1190,Z4150,Z1190,Z1190⟩,Z1886,Z2802⟩,⟨⟨(R Z627 u69 69),Z3908,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1394,(R (R (R u106 (R Z2167 u105 105) 106) u108 108) u122 122),(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨(R u1 Z802 1),Z3985,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1519,Z2421,Z3300⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3564,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u6 Z1065 6),Z4077,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u65 Z1679 65),Z2719⟩,⟨⟨Z474,Z3803,Z474,Z474⟩,⟨(R u57 Z1229 57),Z4166,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u70 Z1941 70),Z2836⟩,⟨⟨(R u70 Z673 70),(R Z3928 u51 51),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1419,Z2294,(R (R Z3180 u58 58) u61 61)⟩,⟨⟨Z866,Z4005,Z866,Z866⟩,Z1539,(R u110 Z2476 110),Z3318⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3603,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1110,Z4097,Z1110,Z1110⟩,(R (R Z1769 u36 36) u51 51),Z2758⟩,⟨⟨Z522,Z3837,Z522,Z522⟩,(R (R Z1320 u89 89) u122 122),(R u71 Z1991 71),Z2861⟩,⟨⟨(R u71 Z714 71),Z3947,(R u71 Z714 71),(R u71 Z714 71)⟩,(R (R Z1477 u89 89) u125 125),(R u110 (R u106 Z2362 106) 110),(R u123 Z3254 123)⟩,⟨⟨Z898,Z4023,Z898,Z898⟩,Z1564,(R Z2565 u58 58),Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3441,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z979,Z4045,Z979,Z979⟩,Z1609,Z2660⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3675,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1156 71),Z4138,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R (R u100 Z1851 100) u108 108),Z2786⟩,⟨⟨Z593,Z3881,Z593,Z593⟩,Z1382,(R u100 Z2048 100),Z2906⟩,⟨⟨Z772,Z3973,Z772,Z772⟩,Z1505,Z2395,Z3279⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3512,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1034,Z4063,Z1034,Z1034⟩,Z1637,(R u100 Z2689 100)⟩,⟨⟨Z433,Z3756,Z433,Z433⟩,⟨Z1196,(R Z4154 u51 51),Z1196,Z1196⟩,(R Z1900 u69 69),Z2806⟩,⟨⟨Z633,Z3912,Z633,Z633⟩,Z1404,Z2183,(R u123 (R u121 Z3038 121) 123)⟩,⟨⟨(R u65 Z821 65),Z3989,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1525,Z2430,Z3304⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3572,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u6 Z1077 6),Z4083,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R (R Z1715 u36 36) u42 42),(R Z2725 u61 61)⟩,⟨⟨Z493,Z3818,Z493,Z493⟩,Z1269,(R u70 Z1950 70),Z2840⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z3932,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,Z1423,(R (R Z2301 u46 46) u61 61),(R u110 Z3198 110)⟩,⟨⟨Z876,Z4009,Z876,Z876⟩,Z1544,(R u57 Z2496 57),Z3323⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3613,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u7 Z1120 7),Z4101,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u100 Z1777 100),Z2762⟩,⟨⟨(R u44 Z531 44),Z3859,(R u44 Z531 44),(R u44 Z531 44)⟩,(R Z1344 u59 59),(R u71 Z1999 71),Z2882⟩,⟨⟨(R u71 Z723 71),Z3952,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1481,(R u110 (R u106 Z2367 106) 110),(R Z3261 u125 125)⟩,⟨⟨(R Z924 u51 51),Z4027,(R Z924 u51 51),(R Z924 u51 51)⟩,Z1569,Z2580,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3456,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z995,Z4049,Z995,Z995⟩,Z1615,Z2674⟩,⟨⟨(R u1 Z376 1),Z3697,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1170,Z4142,Z1170,Z1170⟩,Z1860,Z2791⟩,⟨⟨(R Z602 u5 5),Z3885,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1386,Z2061,Z2910⟩,⟨⟨Z781,Z3977,Z781,Z781⟩,Z1510,Z2401,Z3283⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3521,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1041,Z4069,Z1041,Z1041⟩,(R u1 Z1647 1),(R u100 Z2693 100)⟩,⟨⟨(R u106 Z451 106),Z3767,(R u106 Z451 106),(R u106 Z451 106)⟩,⟨Z1204,Z4158,Z1204,Z1204⟩,(R u6 Z1912 6),Z2814⟩,⟨⟨(R u6 Z644 6),Z3920,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1409,(R u44 Z2230 44),(R u123 Z3050 123)⟩,⟨⟨Z845,Z3997,Z845,Z845⟩,Z1530,Z2434,Z3308⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3589,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1093 70),Z4087,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u100 Z1722 100),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z503,Z3825,Z503,Z503⟩,(R Z1291 u58 58),(R u7 Z1967 7),Z2845⟩,⟨⟨(R u7 Z694 7),Z3936,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1428,(R u110 Z2311 110),Z3231⟩,⟨⟨Z884,Z4013,Z884,Z884⟩,Z1552,(R Z2511 u51 51),Z3331⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3619,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1127 7),(R Z4126 u51 51),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1798,Z2767⟩,⟨⟨Z555,Z3863,Z555,Z555⟩,Z1354,(R u71 Z2004 71),Z2888⟩,⟨⟨(R u71 Z730 71),Z3960,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1487,(R u110 (R u106 Z2372 106) 110),Z3267⟩,⟨⟨Z929,Z4031,Z929,Z929⟩,Z1573,(R (R Z2589 u113 113) u122 122),Z3385⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3488,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1001,Z4055,Z1001,Z1001⟩,Z1621,(R u100 Z2679 100)⟩,⟨⟨(R u1 Z386 1),Z3718,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1184,Z4146,Z1184,Z1184⟩,(R Z1875 u5 5),Z2796⟩,⟨⟨Z618,Z3904,Z618,Z618⟩,Z1390,(R u57 Z2081 57),(R u57 Z2928 57)⟩,⟨⟨Z789,Z3981,Z789,Z789⟩,Z1514,Z2415,Z3294⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3546,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R Z1053 u69 69),Z4073,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u1 Z1658 1),Z2707⟩,⟨⟨(R u106 Z460 106),Z3780,(R u106 Z460 106),(R u106 Z460 106)⟩,⟨(R u57 Z1220 57),Z4162,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R Z1926 u46 46),(R Z2829 u51 51)⟩,⟨⟨(R u70 Z661 70),Z3924,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1415,(R u44 (R (R Z2249 u36 36) u42 42) 44),(R u123 Z3087 123)⟩,⟨⟨Z856,Z4001,Z856,Z856⟩,Z1534,Z2444,Z3313⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3596,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u70 Z1100 70),Z4093,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u100 Z1731 100),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z510,Z3829,Z510,Z510⟩,(R Z1295 u58 58),(R u7 Z1974 7),Z2854⟩,⟨⟨(R u7 Z701 7),Z3943,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1451 u61 61),(R u110 Z2358 110),(R Z3236 u59 59)⟩,⟨⟨Z894,Z4017,Z894,Z894⟩,Z1560,Z2548,Z3341⟩⟩,⟨⟨⟨Z315,Z3635,Z315,Z315⟩,⟨(R u71 Z1142 71),Z4130,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u100 Z1837 100),Z2776⟩,⟨⟨(R Z575 u108 108),Z3873,(R Z575 u108 108),(R Z575 u108 108)⟩,(R Z1369 u89 89),Z2019,Z2892⟩,⟨⟨Z745,Z3965,Z745,Z745⟩,Z1492,Z2383,Z3271⟩,⟨⟨Z950,Z4035,Z950,Z950⟩,Z1579,(R u123 Z2625 123),Z3412⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3424,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z975,(R Z4042 u51 51),Z975,Z975⟩,Z1585,(R Z2643 u113 113)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3663,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1152 71),Z4135,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u100 Z1848 100),Z2783⟩,⟨⟨Z580,Z3878,Z580,Z580⟩,Z1379,(R u100 Z2042 100),Z2901⟩,⟨⟨Z760,Z3970,Z760,Z760⟩,Z1499,Z2392,Z3276⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3501,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1022,Z4060,Z1022,Z1022⟩,Z1634,(R u100 Z2685 100)⟩,⟨⟨Z421,Z3735,Z421,Z421⟩,⟨Z1191,Z4151,Z1191,Z1191⟩,Z1890,Z2803⟩,⟨⟨(R Z628 u69 69),Z3909,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1395,Z2170,(R u123 (R u121 Z3029 121) 123)⟩,⟨⟨(R u1 Z804 1),Z3986,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1520,Z2422,Z3301⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3566,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u6 Z1069 6),Z4080,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R (R Z1687 u105 105) u113 113),(R Z2721 u61 61)⟩,⟨⟨Z477,Z3806,Z477,Z477⟩,⟨(R u57 Z1231 57),Z4167,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u110 (R u70 Z1946 70) 110),Z2837⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z3929,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,Z1420,(R (R Z2297 u46 46) u61 61),(R (R (R Z3181 u46 46) u58 58) u61 61)⟩,⟨⟨Z868,Z4006,Z868,Z868⟩,Z1540,(R u110 Z2477 110),Z3319⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3608,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u7 Z1113 7),Z4098,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u100 Z1773 100),Z2759⟩,⟨⟨Z524,Z3839,Z524,Z524⟩,(R Z1321 u122 122),(R u71 Z1993 71),Z2863⟩,⟨⟨(R u71 Z717 71),Z3948,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1478 u125 125),(R u110 Z2363 110),(R u123 Z3255 123)⟩,⟨⟨Z900,Z4024,Z900,Z900⟩,Z1565,(R Z2566 u58 58),Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3443,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z983,Z4046,Z983,Z983⟩,Z1610,Z2662⟩,⟨⟨Z368,Z3689,Z368,Z368⟩,⟨Z1158,Z4139,Z1158,Z1158⟩,Z1852,Z2787⟩,⟨⟨Z596,Z3882,Z596,Z596⟩,Z1383,(R u100 Z2049 100),Z2907⟩,⟨⟨Z775,Z3974,Z775,Z775⟩,Z1506,Z2396,Z3280⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3515,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1035,Z4064,Z1035,Z1035⟩,Z1638,(R u100 Z2690 100)⟩,⟨⟨(R Z443 u42 42),Z3757,(R Z443 u42 42),(R Z443 u42 42)⟩,⟨Z1198,(R Z4155 u51 51),Z1198,Z1198⟩,(R Z1901 u69 69),Z2808⟩,⟨⟨(R u6 Z635 6),Z3913,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1405,(R Z2196 u59 59),(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨(R u65 Z824 65),Z3990,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1526,Z2431,Z3305⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3574,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u70 Z1086 70),(R Z4084 u51 51),(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R (R Z1717 u36 36) u42 42),(R Z2726 u61 61)⟩,⟨⟨Z495,Z3820,Z495,Z495⟩,Z1274,(R u110 (R u70 Z1951 70) 110),Z2841⟩,⟨⟨Z686,Z3933,Z686,Z686⟩,Z1424,(R Z2302 u61 61),(R u110 Z3200 110)⟩,⟨⟨Z878,Z4010,Z878,Z878⟩,Z1547,(R u57 Z2497 57),Z3325⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3614,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u7 Z1122 7),Z4123,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u100 Z1778 100),Z2764⟩,⟨⟨Z532,Z3860,Z532,Z532⟩,(R Z1345 u59 59),(R u71 Z2000 71),Z2884⟩,⟨⟨(R u71 Z726 71),Z3953,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1482,(R u110 (R u106 Z2368 106) 110),Z3264⟩,⟨⟨Z925,Z4028,Z925,Z925⟩,Z1570,Z2583,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3469,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z998,Z4050,Z998,Z998⟩,Z1617,(R u100 Z2676 100)⟩,⟨⟨(R u1 Z377 1),Z3701,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1172,Z4143,Z1172,Z1172⟩,Z1866,Z2792⟩,⟨⟨Z609,Z3886,Z609,Z609⟩,Z1387,(R u57 Z2076 57),Z2911⟩,⟨⟨Z784,Z3978,Z784,Z784⟩,Z1511,Z2404,Z3284⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3522,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1045,Z4070,Z1045,Z1045⟩,(R u1 Z1649 1),Z2695⟩,⟨⟨Z453,Z3775,Z453,Z453⟩,⟨Z1207,Z4159,Z1207,Z1207⟩,(R u6 Z1915 6),Z2815⟩,⟨⟨(R u6 Z647 6),Z3921,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1412,(R u44 Z2233 44),Z3052⟩,⟨⟨Z847,Z3998,Z847,Z847⟩,Z1531,Z2435,Z3309⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3591,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1095 70),Z4088,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u106 Z1724 106),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z504,Z3826,Z504,Z504⟩,(R Z1292 u58 58),(R u7 Z1968 7),Z2846⟩,⟨⟨(R u7 Z695 7),Z3937,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1431,(R (R Z2328 u105 105) u125 125),(R (R Z3232 u59 59) u61 61)⟩,⟨⟨Z886,Z4014,Z886,Z886⟩,Z1553,Z2541,Z3333⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3620,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1129 7),Z4127,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u100 Z1826 100),Z2768⟩,⟨⟨Z567,Z3864,Z567,Z567⟩,(R u123 Z1357 123),Z2005,Z2889⟩,⟨⟨(R u71 Z732 71),Z3961,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1488,(R u110 (R u106 Z2374 106) 110),Z3268⟩,⟨⟨Z931,Z4032,Z931,Z931⟩,Z1575,(R Z2590 u113 113),Z3386⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3489,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1002,Z4056,Z1002,Z1002⟩,Z1622,Z2680⟩,⟨⟨(R u65 Z396 65),Z3719,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1186,(R Z4147 u51 51),Z1186,Z1186⟩,Z1879,Z2797⟩,⟨⟨Z619,Z3905,Z619,Z619⟩,Z1391,(R u57 Z2083 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z791,Z3982,Z791,Z791⟩,Z1516,Z2416,Z3296⟩⟩,⟨⟨⟨Z188,Z3548,Z188,Z188⟩,⟨Z1057,Z4074,Z1057,Z1057⟩,(R u1 Z1659 1),Z2710⟩,⟨⟨(R u106 Z463 106),Z3783,(R u106 Z463 106),(R u106 Z463 106)⟩,⟨(R u57 Z1223 57),Z4163,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u70 Z1935 70),Z2833⟩,⟨⟨(R u70 Z664 70),Z3925,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1416,Z2276,(R (R Z3104 u108 108) u122 122)⟩,⟨⟨Z858,Z4002,Z858,Z858⟩,Z1535,(R Z2459 u46 46),Z3314⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3598,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u70 Z1102 70),Z4094,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u106 (R u100 Z1733 100) 106),Z2753⟩,⟨⟨Z512,Z3830,Z512,Z512⟩,(R (R Z1317 u89 89) u122 122),(R u7 Z1977 7),Z2857⟩,⟨⟨(R u7 Z703 7),Z3944,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1453 u61 61),(R u110 Z2359 110),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z895,Z4018,Z895,Z895⟩,Z1561,Z2554,Z3352⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3641,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u71 Z1144 71),Z4131,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u100 Z1838 100),Z2777⟩,⟨⟨(R Z576 u108 108),Z3874,(R Z576 u108 108),(R Z576 u108 108)⟩,Z1375,Z2025,Z2893⟩,⟨⟨Z749,Z3966,Z749,Z749⟩,Z1493,Z2385,Z3272⟩,⟨⟨Z951,Z4038,Z951,Z951⟩,Z1581,(R u123 Z2629 123),Z3413⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474032 ok2474032)
