import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2437993 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 131953475846196) (lf 548869) (lf 548869)) (lf 62126769446957) (lf 68725987057755) (lf 1153061708313116862)) (node (node (lf 1220629) (lf 138554169589866) (lf 1220629) (lf 1220629)) (lf 104466222637210) (lf 13134568226422339960868) (lf 3391803)) (node (lf 12819095703) (lf 4362592289) (lf 68726792429613) (lf 3441021)) (node (lf 26940786663461) (lf 14027432133) (lf 13577312605488242360368) (lf 10200743953))) (node (node (node (lf 581639) (lf 12482986042) (lf 581639) (lf 581639)) (lf 3959873587) (lf 69825498701915) (lf 1157563658807279808)) (node (lf 2214797333) (lf 139101174472891) (lf 130857387475110) (lf 3342667)) (node (lf 8265006124671624773776) (lf 5033730115) (lf 139104127590605) (lf 12080685108)) (node (lf 129204227498147) (lf 16040730831) (lf 1007735) (lf 15033573472))) (node (node (node (lf 1417361) (lf 139650862661696) (lf 1417361) (lf 1417361)) (lf 3691405351) (lf 53332690018385) (lf 3260685)) (node (lf 1286173) (lf 69823350956091) (lf 15638257833) (lf 3440993)) (node (lf 55528894341157) (lf 15503843527) (lf 69826438324327) (lf 16107044869)) (node (lf 11611234469) (lf 16174948559) (lf 8389615723) (lf 105563317338136))) (node (node (node (lf 1433735) (lf 125359358771296) (lf 1433735) (lf 1433735)) (lf 4362510361) (lf 6913040483) (lf 3227941)) (node (lf 12684861589) (lf 140200686117047) (lf 1071986469458493610) (lf 3342703)) (node (lf 56628003266595) (lf 12175328513094859710530) (lf 131407411994799) (lf 688135)) (node (lf 4228243495) (lf 6510288981) (lf 140754468831452) (lf 123156577386536)))) (node (node (node (node (lf 1335429) (lf 105565330604086) (lf 1335429) (lf 1335429)) (lf 132503030849705) (lf 51133398294557) (lf 141304359002305)) (node (node (lf 46732801155093) (lf 139654889193596) (lf 46732801155093) (lf 46732801155093)) (lf 1548349) (lf 1062977070777794724) (lf 3309887)) (node (lf 53328528793625) (lf 141300197744829) (lf 132507057873101) (lf 3383707)) (node (lf 792726454291169416) (lf 15906611405) (lf 141303419363505) (lf 12080021521))) (node (node (node (lf 1630343) (lf 128655343566906) (lf 1630343) (lf 1630343)) (lf 92484965266054652776169490) (lf 69825364451407) (lf 3219847)) (node (lf 972865490711134356) (lf 106115557138605) (lf 7584161895) (lf 3375445)) (node (lf 6644080675) (lf 1613893) (lf 8855504637150434525356) (lf 12885426181)) (node (lf 837765199746654370) (lf 14966972615) (lf 1007667) (lf 15436226662))) (node (node (node (lf 1679517) (lf 15435874388) (lf 1679517) (lf 1679517)) (lf 12752183462) (lf 12986944728738600452128) (lf 3211535)) (node (lf 2214830101) (lf 69823216705583) (lf 16175145129) (lf 3391845)) (node (lf 125905424130211) (lf 15638077637) (lf 110620845065368920025317422) (lf 10200743943)) (node (lf 12685025453) (lf 132506252353741) (lf 8523833435) (lf 125354526933016))) (node (node (node (lf 1695919) (lf 138553498501216) (lf 1695919) (lf 1695919)) (lf 434201) (lf 7181492323) (lf 3162411)) (node (lf 4228128799) (lf 105015911309471) (lf 62129722712165) (lf 3457393)) (node (lf 127004935774371) (lf 1679437) (lf 140203773452463) (lf 15033491552)) (node (lf 11879702695) (lf 1549291054346960920) (lf 139104060407996) (lf 131952670539816)))) (node (node (node (node (lf 303109) (lf 125356540198966) (lf 303109) (lf 303109)) (lf 132504104607917) (lf 68725987057749) (lf 141304224686305)) (node (lf 85772108734596) (lf 68723570860061) (lf 108203214782563847118798886) (lf 3195205)) (node (lf 123705863954585) (lf 141300197728417) (lf 130307900350637) (lf 3506559)) (node (lf 1044931881915941000) (lf 6376005711) (lf 141303419347121) (lf 12483436602))) (node (node (node (lf 368657) (lf 12885590080) (lf 368657) (lf 368657)) (lf 4094074917) (lf 17114603743) (lf 3350935)) (node (lf 1269787) (lf 139101174472861) (lf 62129454227497) (lf 3342681)) (node (lf 11208532131) (lf 11953940561512599404548) (lf 1957999) (lf 1089626)) (node (lf 3020251173) (lf 1712209) (lf 974951) (lf 16912449553))) (node (node (node (lf 385041) (lf 17046683732) (lf 385041) (lf 385041)) (lf 104465886920854) (lf 141302345490653) (lf 3326223)) (node (lf 6241624093) (lf 96111964126363120197550110) (lf 109412288176133265261609034) (lf 3408231)) (node (lf 125905692598437) (lf 1044953874094915720) (lf 132507192090799) (lf 12080021511)) (node (lf 15906349229) (lf 1531274456747122708) (lf 8255135803) (lf 138548666662936))) (node (node (node (lf 663569) (lf 131956697071716) (lf 663569) (lf 663569)) (lf 335897) (lf 7181459491) (lf 3211569)) (node (lf 6375858207) (lf 140200551833775) (lf 59930565189709) (lf 3424627)) (node (lf 100617059360931) (lf 6241787981) (lf 9372026984762365821102) (lf 15436144742)) (node (lf 12819226795) (lf 15101272217) (lf 14093884496544902398014) (lf 102266661453876)))) (node (node (node (node (lf 1351813) (lf 138550679928886) (lf 1351813) (lf 1351813)) (lf 8855301943827497320592) (lf 139103322218653) (lf 1157564759124345056)) (node (lf 12282175639) (lf 95507501207548606221221916) (lf 130857454854342) (lf 3342663)) (node (lf 123708011454621) (lf 9445602264933595480224) (lf 132507057823949) (lf 10201636888)) (node (lf 58827831894059) (lf 6375989319) (lf 8892402629997261095088) (lf 1187924))) (node (node (node (lf 630813) (lf 126456722931776) (lf 630813) (lf 630813)) (lf 12148048020) (lf 17114587343) (lf 3383707)) (node (lf 10404224882845128286226) (lf 9298023808194401632412) (lf 15638257893) (lf 3277151)) (node (lf 1351717) (lf 1468216364241534982) (lf 62129856897103) (lf 15435874309)) (node (lf 4094009381) (lf 12396716465226540220432) (lf 7986798647) (lf 92369177608216))) (node (node (node (lf 1302673) (lf 15704342618) (lf 1302673) (lf 1302673)) (lf 532535) (lf 9445746397716005191840) (lf 3277083)) (node (lf 14832345243) (lf 106115691405471) (lf 131407546245323) (lf 3391851)) (node (lf 8412490009117514285188) (lf 58829979623499) (lf 140203907735759) (lf 12482723847)) (node (lf 3288719399) (lf 1826967) (lf 1711436586065559612) (lf 102265856147496))) (node (node (node (lf 1712273) (lf 131956831289446) (lf 1712273) (lf 1712273)) (lf 94905178124558541550665770) (lf 59930162520101) (lf 3391797)) (node (lf 14966595743) (lf 9371810785588483047582) (lf 62129722662989) (lf 3219847)) (node (lf 6715398561535624495238) (lf 7315628109) (lf 62129856946281) (lf 16107233392)) (node (lf 16040583343) (lf 12765696389844770185242) (lf 140203773386943) (lf 123157382692916))))) (node (node (node (node (node (lf 286739) (lf 138550545711156) (lf 286739) (lf 286739)) (lf 62126769446953) (lf 53332555816989) (lf 140203706269886)) (node (node (lf 46730922074131) (lf 139653681234026) (lf 46730922074131) (lf 46730922074131)) (lf 855787295844155546) (lf 130307497435301) (lf 3522875)) (node (lf 14966841503) (lf 4362575921) (lf 110016382146554406048989228) (lf 3473789)) (node (lf 3288670247) (lf 15906513101) (lf 13577312604388730732592) (lf 10201735192))) (node (node (node (lf 1122439) (lf 123157785346106) (lf 1122439) (lf 1122439)) (lf 3691405331) (lf 53332690034719) (lf 3162371)) (node (lf 88520954929301) (lf 103916399665325) (lf 1908841) (lf 3178833)) (node (lf 1335331) (lf 6644342851) (lf 139104127590573) (lf 12214255621)) (node (lf 129204361715875) (lf 13893198023) (lf 974947) (lf 15301640209))) (node (node (node (lf 1679505) (lf 737364) (lf 1679505) (lf 1679505)) (lf 4228309031) (lf 53332555800657) (lf 3293453)) (node (lf 2214830107) (lf 69823350956087) (lf 16175145189) (lf 3490145)) (node (lf 88253503491431971867082756) (lf 15637995717) (lf 69826438324303) (lf 16107217008)) (node (lf 12684992683) (lf 132506252353743) (lf 8389615707) (lf 10201235480))) (node (node (node (lf 1695879) (lf 126458870415456) (lf 1695879) (lf 1695879)) (lf 532533) (lf 7181475939) (lf 3309861)) (node (lf 14832345237) (lf 140200686117039) (lf 129758144315562) (lf 3375473)) (node (lf 88858040197222780681601030) (lf 129206509478091) (lf 140203773485263) (lf 1106004)) (node (lf 7449468967) (lf 53332287332377) (lf 140754468831420) (lf 125355600674856)))) (node (node (node (node (lf 1335431) (lf 12214501430) (lf 1335431) (lf 1335431)) (lf 132504104607919) (lf 68725718605901) (lf 141304358904033)) (node (lf 83417800140907063963435012) (lf 68723839311931) (lf 127558718357668) (lf 3350935)) (node (lf 53330676293663) (lf 141300197744817) (lf 132507057873069) (lf 3408255)) (node (lf 1044931881915957412) (lf 1695823) (lf 141303419347177) (lf 12080783412))) (node (node (node (lf 11342651529) (lf 131953878499386) (lf 11342651529) (lf 11342651529)) (lf 1482805) (lf 69825364451359) (lf 3260675)) (node (lf 972861642219094152) (lf 106115557138589) (lf 62129454243881) (lf 3391829)) (node (lf 2886000675) (lf 55531042021443) (lf 9298240007368015970476) (lf 12885991488)) (node (lf 1053937981860438178) (lf 16040714439) (lf 811059) (lf 15704662122))) (node (node (node (lf 1679533) (lf 15704342612) (lf 1679533) (lf 1679533)) (lf 12752183446) (lf 12986944728738332016672) (lf 3244303)) (node (lf 4093911069) (lf 69823216705567) (lf 1080992019110461608) (lf 3424613)) (node (lf 99517413499043) (lf 1044953874766020804) (lf 132507192090855) (lf 10201653272)) (node (lf 15906250925) (lf 16175079633) (lf 8523833403) (lf 126454038577176))) (node (node (node (lf 927837191354318982) (lf 139653010145376) (lf 927837191354318982) (lf 927837191354318982)) (lf 4362412057) (lf 6913024067) (lf 3195179)) (node (lf 6375612447) (lf 140200551866551) (lf 68727060930667) (lf 3482023)) (node (lf 100617059377319) (lf 5167996997) (lf 9372026984762366017742) (lf 15301640199)) (node (lf 12819243183) (lf 1843417) (lf 2089087) (lf 138549740404776)))) (node (node (node (node (lf 565253) (lf 126456051843126) (lf 565253) (lf 565253)) (lf 132504104607913) (lf 68725987057693) (lf 141304224686273)) (node (lf 98966516703364) (lf 68723839311925) (lf 108203214755541699262988326) (lf 3342661)) (node (lf 123708011454623) (lf 869299194305052832) (lf 139104127639757) (lf 3539327)) (node (lf 1400875) (lf 7449747535) (lf 132507057660081) (lf 12885426193))) (node (node (node (lf 630801) (lf 12885639232) (lf 630801) (lf 630801)) (lf 11363464594523139899412) (lf 15101321375) (lf 3449251)) (node (lf 50031738724379) (lf 139100905971885) (lf 7047258153) (lf 3359067)) (node (lf 11476967587) (lf 15369609413) (lf 62129856929895) (lf 15033475168)) (node (lf 4094009387) (lf 62128917192783) (lf 974903) (lf 16912621692))) (node (node (node (lf 647185) (lf 15033172058) (lf 647185) (lf 647185)) (lf 4362526773) (lf 123709890896033) (lf 3277077)) (node (lf 10805813403) (lf 96114251527134608588390430) (lf 109412288176133265261609002) (lf 3424615)) (node (lf 125906229469349) (lf 1044953874766020744) (lf 140203907735783) (lf 12080701492)) (node (lf 8707709976289488486564) (lf 1531274456545656852) (lf 2072701) (lf 139648178307096))) (node (node (node (lf 1187977) (lf 138553766936676) (lf 1187977) (lf 1187977)) (lf 1531963) (lf 1876069) (lf 3309873)) (node (lf 10805829787) (lf 140200551833759) (lf 68726792478797) (lf 3252619)) (node (lf 127005338427555) (lf 7315529805) (lf 9372026984762097385646) (lf 15704342535)) (node (lf 16040452267) (lf 52233044189259) (lf 141304358887647) (lf 105565196386356)))) (node (node (node (node (lf 1613957) (lf 139650191573046) (lf 1613957) (lf 1613957)) (lf 3691421747) (lf 123160135041180) (lf 1157564759124345024)) (node (lf 12282224791) (lf 106115557187765) (lf 130857454854310) (lf 3162443)) (node (lf 123708011454617) (lf 1153027620231053472) (lf 132507057823917) (lf 11274616837)) (node (lf 10994520702001000833058) (lf 7449862223) (lf 9445818464107209818288) (lf 737297))) (node (node (node (lf 630829) (lf 128655746220096) (lf 630829) (lf 630829)) (lf 103366241058964) (lf 17114587295) (lf 3178765)) (node (lf 10404368998033204142098) (lf 9298010295745849426076) (lf 128108608659625) (lf 3318163)) (node (lf 55528088969251) (lf 1695943) (lf 62129856897071) (lf 15436128358)) (node (lf 7315234853) (lf 14027448525) (lf 860249) (lf 98966247473176))) (node (node (node (lf 1433745) (lf 16107044954) (lf 1433745) (lf 1433745)) (lf 450601) (lf 9445746397716005126304) (lf 3178785)) (node (lf 10805813397) (lf 140200686117051) (lf 131407546245291) (lf 3457387)) (node (lf 8412526040113556504708) (lf 58829979639883) (lf 140203907735727) (lf 12483354682)) (node (lf 4228259887) (lf 14966907031) (lf 14020088513050138345532) (lf 105564391079976))) (node (node (node (lf 1812111379) (lf 138553901154406) (lf 1812111379) (lf 1812111379)) (lf 94905178124558541550665754) (lf 13134568226422340206660) (lf 3424565)) (node (lf 10671579287) (lf 9371806279240076607646) (lf 62129722662957) (lf 3375485)) (node (lf 8486285992611741450374) (lf 13758980293) (lf 13577312605488510992464) (lf 16912449543)) (node (lf 1450033) (lf 12765696388745191309338) (lf 140754603065566) (lf 125356405981236))))) (node (node (node (node (node (lf 548883) (lf 139650057355316) (lf 548883) (lf 548883)) (lf 91880723694654925561987088) (lf 51133398294605) (lf 141304359002353)) (node (node (lf 46732801122323) (lf 138554572243056) (lf 46732801122323) (lf 46732801122323)) (lf 103366643761306) (lf 129757943210180) (lf 3277117)) (node (lf 8191210140627843104918) (lf 106115691421873) (lf 132507057873125) (lf 3506557)) (node (lf 3288670245) (lf 14832738501) (lf 132507192107217) (lf 11274616849))) (node (node (node (lf 1237127) (lf 125356808634426) (lf 1237127) (lf 1237127)) (lf 3959840803) (lf 69825498701903) (lf 3187075)) (node (lf 84122774184073) (lf 103916399665309) (lf 62129454243941) (lf 3211601)) (node (lf 2617548835) (lf 5033746499) (lf 9298240007368016167116) (lf 12214902838)) (node (lf 129205167055019) (lf 14966972619) (lf 974899) (lf 15302008932))) (node (node (node (lf 1417349) (lf 15033172052) (lf 1417349) (lf 1417349)) (lf 93696104730988573316399126) (lf 12986944728738600517712) (lf 3326221)) (node (lf 1946378261) (lf 69823350956063) (lf 132506789388457) (lf 3514795)) (node (lf 88255274378863047984037892) (lf 15638077639) (lf 69826438291535) (lf 17046741118)) (node (lf 15906218155) (lf 15101206733) (lf 8389615675) (lf 10201284632))) (node (node (node (lf 1433759) (lf 128657893703776) (lf 1433759) (lf 1433759)) (lf 3557105689) (lf 6778806339) (lf 3326245)) (node (lf 14832607389) (lf 140200686117023) (lf 130857655943338) (lf 3408241)) (node (lf 96218610196643) (lf 13826097355) (lf 140203773485231) (lf 1106010)) (node (lf 7449600047) (lf 5973385241) (lf 140754468700348) (lf 126455112319016)))) (node (node (node (node (lf 10872733828) (lf 12214550582) (lf 10872733828) (lf 10872733828)) (lf 106114751766697) (lf 68725718605853) (lf 141304358904001)) (node (lf 83418980732527781374738436) (lf 68723570860085) (lf 129757741613220) (lf 3547567)) (node (lf 87045020344130017658339344) (lf 141300197744801) (lf 139104127639781) (lf 3441023)) (node (lf 1044928033423917192) (lf 5436465227) (lf 132507057856689) (lf 12214255633))) (node (node (node (lf 6198790635083801870468) (lf 138550948364346) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3557187621) (lf 12913288357932668928030) (lf 3293443)) (node (lf 972865490711134344) (lf 139101174472885) (lf 7047274537) (lf 3424597)) (node (lf 3422871587) (lf 55531042086981) (lf 9298226494919463764140) (lf 688133)) (node (lf 1053944579064430763) (lf 16040845519) (lf 1666398940256026674) (lf 16107044881))) (node (node (node (lf 918828892453732484) (lf 16107044948) (lf 918828892453732484) (lf 918828892453732484)) (lf 12282282134) (lf 12986944727638820388896) (lf 3260687)) (node (lf 4093878293) (lf 69823216672815) (lf 1925227) (lf 3457381)) (node (lf 125906229436579) (lf 972891882010476680) (lf 140203907735787) (lf 11274616839)) (node (lf 12684992677) (lf 51133264076869) (lf 8255266907) (lf 128653061865496))) (node (node (node (lf 270353) (lf 126459138850916) (lf 270353) (lf 270353)) (lf 532521) (lf 6913024035) (lf 3244331)) (node (lf 4228112411) (lf 140200551866543) (lf 62129722712109) (lf 3359091)) (node (lf 127005338443943) (lf 6241755211) (lf 9372026984762366017710) (lf 15301927012)) (node (lf 16040468655) (lf 15101272217) (lf 14093884496544902529118) (lf 139649252048936)))) (node (node (node (node (lf 1122437) (lf 128655075131446) (lf 1122437) (lf 1122437)) (lf 7084346957107568115856) (lf 68725718556701) (lf 141304224555201)) (node (lf 100615985504407) (lf 68723570810925) (lf 108203214782563847118569510) (lf 3162439)) (node (lf 106113677893785) (lf 1153027620231151792) (lf 139104127639725) (lf 1187973)) (node (lf 58827026571307) (lf 5302214727) (lf 9445818464107210014928) (lf 12886089792))) (node (node (node (lf 368645) (lf 123158187999296) (lf 368645) (lf 368645)) (lf 12617949348) (lf 140202833862863) (lf 3482023)) (node (lf 50031738740763) (lf 139100905971869) (lf 7584161833) (lf 3391835)) (node (lf 11476983971) (lf 125358017388676) (lf 69826572574827) (lf 15301640197)) (node (lf 7315234859) (lf 62128917192781) (lf 8523800679) (lf 17046683665))) (node (node (node (lf 385055) (lf 15301640282) (lf 385055) (lf 385055)) (lf 450613) (lf 9445746397716005191888) (lf 3326229)) (node (lf 10537361557) (lf 106115691405495) (lf 109411845445267746617638954) (lf 3457383)) (node (lf 125906229502117) (lf 1044953874766004360) (lf 132507192058063) (lf 12214255623)) (node (lf 1433647) (lf 12544200349672429617172) (lf 1711436586065690716) (lf 98967321215016))) (node (node (node (lf 1319057) (lf 139653278580836) (lf 1319057) (lf 1319057)) (lf 33539064487963) (lf 57731139264581) (lf 3326257)) (node (lf 10805829783) (lf 7084410014100092207262) (lf 68726792478765) (lf 3449251)) (node (lf 127005875298467) (lf 6241755205) (lf 9372022478413690945710) (lf 15704580202)) (node (lf 12819226791) (lf 52233044189211) (lf 141304358887615) (lf 12080283700)))) (node (node (node (node (lf 188423) (lf 105565599039546) (lf 188423) (lf 188423)) (lf 3959857203) (lf 138553297830044) (lf 1157564759124213952)) (node (lf 819742003801809030) (lf 106115557187757) (lf 1071984270166769830) (lf 3195211)) (node (lf 7084274890716363292816) (lf 1153027620096835744) (lf 139104396091597) (lf 11275378728)) (node (lf 10994736874783114616866) (lf 14027448523) (lf 9445818464106941382832) (lf 1187930))) (node (node (node (lf 9887797121271134814212) (lf 131954281152576) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 103366241058964) (lf 1843297) (lf 3195149)) (node (lf 102815008792731) (lf 1564735) (lf 16175145191) (lf 3375457)) (node (lf 55528357437477) (lf 15503843527) (lf 69826572574799) (lf 15704342533)) (node (lf 7315365933) (lf 123709085573325) (lf 7919698008) (lf 100065759117336))) (node (node (node (lf 1695889) (lf 16912449626) (lf 1695889) (lf 1695889)) (lf 450585) (lf 9445746397715736690848) (lf 3277089)) (node (lf 12684894365) (lf 106115691372719) (lf 130857723322570) (lf 3342701)) (node (lf 1368103) (lf 58829979607107) (lf 140203773485287) (lf 12885426183)) (node (lf 4228243499) (lf 122060287819926) (lf 1711436585126035516) (lf 11274977320))) (node (node (node (lf 3422724115) (lf 139653412798566) (lf 3422724115) (lf 3422724115)) (lf 94905178115550791936065562) (lf 13134568226422340206628) (lf 3522871)) (node (lf 12819095707) (lf 1581121) (lf 68727060930605) (lf 3391869)) (node (lf 8486322024707295297670) (lf 14832738507) (lf 13577312605488510992432) (lf 17046683655)) (node (lf 62126769446959) (lf 1810525) (lf 140754603065534) (lf 126455917625396))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 102266795671606) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 106114751783081) (lf 68725718605909) (lf 141304359002337)) (node (node (lf 46731190542357) (lf 139654083887216) (lf 46731190542357) (lf 46731190542357)) (lf 104466155389082) (lf 129757943210148) (lf 3277119)) (node (lf 1318945) (lf 106115691421857) (lf 139104396091627) (lf 3359103)) (node (lf 128104984289445) (lf 15906480325) (lf 132507192107185) (lf 11275477032))) (node (node (node (lf 1368199) (lf 126456320278586) (lf 1368199) (lf 1368199)) (lf 3959840787) (lf 69825498701855) (lf 3195139)) (node (lf 119307280490633) (lf 139100906021045) (lf 7047274597) (lf 3342673)) (node (lf 2885984291) (lf 6644392003) (lf 9298240007368016167084) (lf 12483338298)) (node (lf 129205167022243) (lf 16040714443) (lf 1007715) (lf 15435874321))) (node (node (node (lf 1417373) (lf 15301640276) (lf 1417373) (lf 1417373)) (lf 105015642742935) (lf 12986944728738600517664) (lf 3162383)) (node (lf 6241361947) (lf 69823216705591) (lf 15638241449) (lf 3375461)) (node (lf 99517145063587) (lf 14027382921) (lf 69826438291503) (lf 1187975)) (node (lf 11879686309) (lf 16174948557) (lf 8523833451) (lf 123155503644696))) (node (node (node (lf 1695903) (lf 131956428636256) (lf 1695903) (lf 1695903)) (lf 434217) (lf 6778806307) (lf 3227943)) (node (lf 1302559) (lf 105015911309487) (lf 1941613) (lf 3441009)) (node (lf 100616656707747) (lf 15705145547) (lf 140203773452495) (lf 15033171975)) (node (lf 11879702699) (lf 6510288921) (lf 1153060608667254972) (lf 128654135607336)))) (node (node (node (node (lf 172037) (lf 123157516910646) (lf 172037) (lf 172037)) (lf 132503030833321) (lf 53332555767885) (lf 141304358772929)) (node (lf 99516339658901) (lf 68723570860077) (lf 108203214782563847118798918) (lf 3178821)) (node (lf 106113677910169) (lf 141300197728433) (lf 130307900350669) (lf 3473791)) (node (lf 1044931881915957384) (lf 5436465223) (lf 141303419347153) (lf 12215001142))) (node (node (node (lf 237585) (lf 139650460008506) (lf 237585) (lf 237585)) (lf 33538661834773) (lf 15101321423) (lf 3326211)) (node (lf 972865490711117960) (lf 139101174472877) (lf 7584161893) (lf 3490133)) (node (lf 6644129827) (lf 11953868503918561476612) (lf 9298240007367613317292) (lf 1089620)) (node (lf 3288703019) (lf 8781650092566125297862) (lf 1040503) (lf 16107315312))) (node (node (node (lf 253969) (lf 16912449620) (lf 253969) (lf 253969)) (lf 104465886920854) (lf 123710025212121) (lf 3293455)) (node (lf 6241361941) (lf 69823216672799) (lf 59930565173291) (lf 3359079)) (node (lf 99517413531813) (lf 1044949476048404616) (lf 132507192090831) (lf 11275395112)) (node (lf 15906218149) (lf 1531274456747122756) (lf 8255266875) (lf 131951596797976))) (node (node (node (lf 401425) (lf 128658162139236) (lf 401425) (lf 401425)) (lf 532505) (lf 7181459523) (lf 3309867)) (node (lf 6375596059) (lf 140200551866527) (lf 68726792478821) (lf 3391859)) (node (lf 127005875314855) (lf 5436448837) (lf 8855513644349823500462) (lf 15435874311)) (node (lf 11745452199) (lf 1777817) (lf 14093884496544902529086) (lf 100067638165556)))) (node (node (node (node (lf 1220741) (lf 131953610063926) (lf 1220741) (lf 1220741)) (lf 8855234388183685070992) (lf 139103322218701) (lf 141303419248833)) (node (lf 10671562903) (lf 68723570810909) (lf 131407277777063) (lf 3211591)) (node (lf 123705863938201) (lf 1153027620231151776) (lf 139104396091621) (lf 10200743941)) (node (lf 58827831877675) (lf 7449731147) (lf 9445818464107210014896) (lf 688145))) (node (node (node (lf 368669) (lf 125357211287616) (lf 368669) (lf 368669)) (lf 12617949332) (lf 140202833862815) (lf 3514795)) (node (lf 50031738707987) (lf 7084401006900703232156) (lf 132506789404901) (lf 3440987)) (node (lf 93469629776035) (lf 1630279) (lf 69826572574823) (lf 15301910628)) (node (lf 3288703013) (lf 12396644407632502292496) (lf 8523800631) (lf 17046839422))) (node (node (node (lf 9961593105864873607174) (lf 15435874394) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4362526761) (lf 8302034753247350751392) (lf 3195163)) (node (lf 12684861595) (lf 106115691405487) (lf 109412288176133265261412394) (lf 3539303)) (node (lf 6641602578041397330052) (lf 1663051) (lf 132507192058031) (lf 12214919222)) (node (lf 3288719403) (lf 1777863) (lf 1711436586065690684) (lf 100066832859176))) (node (node (node (lf 1450129) (lf 128658296356966) (lf 1450129) (lf 1450129)) (lf 34638576115739) (lf 59930162520133) (lf 3277107)) (node (lf 12819112095) (lf 9371810785588751483038) (lf 68727060930661) (lf 3187075)) (node (lf 127005875364007) (lf 7315497029) (lf 1974385) (lf 16107044871)) (node (lf 16040452263) (lf 12765696389844770185290) (lf 141304358756543) (lf 12080332852)))) (node (node (node (node (lf 319495) (lf 12482936890) (lf 319495) (lf 319495)) (lf 3557187619) (lf 1826911) (lf 1157564758318907584)) (node (lf 1253401) (lf 106115557187741) (lf 127558852591782) (lf 3260747)) (node (lf 8264866511433774596240) (lf 4765294659) (lf 139104396091565) (lf 12080021509)) (node (lf 102815948431523) (lf 14966989007) (lf 9445818463007429755056) (lf 15033171985))) (node (node (node (lf 1286289) (lf 138551351017536) (lf 1286289) (lf 1286289)) (lf 1499191) (lf 53332690051153) (lf 3244301)) (node (lf 10604478619) (lf 35738356244535) (lf 132506789404841) (lf 3408225)) (node (lf 55528894308389) (lf 1892551) (lf 69826572574767) (lf 15704563818)) (node (lf 11879686315) (lf 15101206735) (lf 8523849851) (lf 102264782405656))) (node (node (node (lf 1302663) (lf 17046683738) (lf 1302663) (lf 1302663)) (lf 4362510377) (lf 9445746396616225063072) (lf 3178789)) (node (lf 14832378013) (lf 106115691372703) (lf 130857723322538) (lf 3285391)) (node (lf 56627600613411) (lf 12175256455500821782594) (lf 131407411994831) (lf 12886007872)) (node (lf 7449468971) (lf 1777753) (lf 141304224653501) (lf 11275026472))) (node (node (node (lf 3422773267) (lf 131957099724906) (lf 3422773267) (lf 3422773267)) (lf 104466222637226) (lf 13134550210374361710628) (lf 3359035)) (node (lf 14966579355) (lf 35738356260913) (lf 68726792429645) (lf 3416479)) (node (lf 1384489) (lf 15906480331) (lf 13577312605488510795824) (lf 17046757502)) (node (lf 62125695672361) (lf 53332555817045) (lf 140754602934462) (lf 128654940913716))))))
set_option maxRecDepth 524288 in
private def p2437993 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf2c2ce4a018492059c4ffc7630e5e00324fec29b11cd27ee37e86e493f3013448ec33309091926143827f01ae1922293c2550fea0a6c189451b8a362472292c5250096149a4fbc0e30bd217942c589ea93eb1bdc34a49f388c216d429b8490840712c410149f184420b1c13d49ef915217bc160880893db05d412849eb8092011c29449e9867a127a065c7010d82104c2ec80cb088d279e17483aa93cb105c20c804c93c708e411a80e10121278616f89df812a092a377c6ef0b5927760a4848691ff009c47f49db8ab60bb42fe49d98412156c2ce49d5843a086c40348bb80d622ec4ea49d785e6275621d85fe93a7118423188768c8f1bdc3234929891e24a423d45838402160a4e8c5c109de17524e7c5bf0ba92736252847a93971754452c8a5079d1ab637a86ac93931bd436548d18b7e13dc48888d10ba919f6346867c938f0fac22e49c58f0602643c7493985c224e24d6c5c70bdd263e2d8898e927324e43c74043889e01e403a8073007e010c4d6841b083a117430a879504de1e0c12c898d015e264c3c749c38c0a154c2fd49c192da17b24dfc4c112bd26f603c807709ce13bc2cc854b0f5526ee04080ae93731bac37449b7897212124d6c3eb135926d60a989b38976122a4d8c2c10bdd192e3258056932326bc13782690f2a26443c549af87e21e0a4d6c03f0086106a4c5c07900ee128c4c549ab9202111a4b5c27112d61e1a362c609129d1b0e36286c29353170427585d4934f09643c749a584b21e524d1c5c5051a1762477c5c511dd234646886fa934316ac24847078e0e1b8e38486e2933f24b42ec499d84da1e1a4cdc3290699113e021803f089e106a4ccc3e10b79261e2e38986932f06042be498f87c222724b6c70d11ab1bd436946378e2218dc1e7444f91aa1e2c227896d00ea01cc134899691ab1144227898f13321e3c03b807504b223543ca499980ea01cc4c8879504de265e3c18995813202b24c9c03f0e2a0264048499180ee01d446a498f808600fc20e498d80ea01cc13780ad0f05262e2ce859f0aa6145c3d484a70f49080e101857c931314c42cc49878a6a17b24c0c9810f6d25ae03b807304ba25aa4c2c1750941260e0ba849e930301dc03985af12f616f43d4825d04e2128c3c7895f0f0d25fe30285e292fb1504247497b8b62129c2de497980ee01cc25184b303221e1a4bac07700e625d24bbc541092125d60b7818892e7170427785d689e3118c278832d08f525c623184e9095e11ea313c6f90c4d18f631e805692df0574248463b8c7600f24b6c2550f1d25ae0c7816f0f1d25a60b7824892cf02241e84965898209c43c34625857a09fa311c6250c45258e25787ae8c6711ec36586330e02175234dc6f70d3525861bd83348c7316fc2ec86fb0c721c1c45449178792245a4afc16f031d1abe15886ae92b325644aec4170a4217824acc8ed12b1256e08c841908b125662f085e308321aba499c3411265255e1c4804d083214b24aac3850669254e020804300f214b42cf495189161cda4a7c2e10bfd253608d80ac92970fc422e4949855a08da4a3c33d093125162178454918b155c4624943897a126a47cc0df071223e24a0c213062924fe0b2818c927b04c411a493b82ce093249cc5b30b7924de217893586760f72499c55509311cf639e84ef0e6924c60e6804c925f1754496c8e10df524ae2db82c30be124a646886c68d0f1ce446e873485a3015c168864d0dbe1a1a493c5af0b7924960a984c50a0a121a47ec39111f9248e14d82348ca3084c189463180ae18c43284921851a09ea48fc5b50a8a17b248ec5190099246e15685e491bb004c00888dc923314742cf49178a32167a48ac51d11f1244e170824a914b229435649118a6e1184247490f88c2124a486c2d50495242e0b7849a921310e4483c5670bf5241619f8498920717b4480c8e10d7923fe0fa806a91fb0e4c2f646798dfe19e247dc6ff0d9123e628f804c91ef17c41cd85ee8caf1be432b48f585420a02479c213063523c6153828091df0a2c2ec48ed8a46013237ec6ff0df923ae16d88aa91d310842f848e782a608d2472c2130639238e109818e8d5f0abc02646378c6e1aba355c6ff0d552386384870691bf13dc39a48dd88c211fa333c6f30ccd19fe31c867e91b714342f148d9867e127a46bc60f07d610c422e48d5855a0c72469c2ad0bc5234638486ce919f0e1402648cd88c211f245ec37d1179232e0eb819a917f122c24383870a3601321d5c3ab117d23260d384e4918f118c27484d2918b155403548c38a961392460c5af0bdd22fe0fc806a917b0dfc2f048bb85de0bb403547698ab218142fd46d58dd61b52399c2ef0876180a366c7690e66003231ac6350d9922e612c880e8c93137c27281d106fe013231ec6490c5300f4314863c8c47188c00348b7800e00f431186f70c7522d6257847c916722cc40748ad80ae0edc45686469167096441a48b1895e16f2457c69b115b1bdc351451587be16f2289c5150a260132455c29b050122a62db82c70bdd0a4e14985d6914f192402b48a58c661c02451c169093d228619f889f82de127a44ec4a90b79226e3fe84a9100122661318808912f202444ac26d0fad224e42484a91099224611a888f911a202413187ee911b095412c87f29117222c43684a910e1222e25384af10f1) (ReplayFast.packedGroup 6 0x170442c475b88d216d44bb475785820b1c4044753910613bc43a474f8a6613423a5c46308f51cc6398887f09de21c23a3c5b7058e17c23a1c019002e08e239fc5c50b7e20ba398c4eb09ee21ba395c5c30b8a2082393c029004e1282384c1330e111c5626e81c509c91c260e081568dff18544ac46f9894a2442006c74300191bde39586f68deb1c9437a46f38e8a1bca378c73f0de11bbe39086ee8ddb1c6437646df8e761b7a35dc7370d751ad638e86b48d671c9c359469f8e621a7a345c2d511e901ae38a868a80470054011402d802a00b2005c00b00d500363bc800c8def1d7c00646f58eae0032379c77f00191bc63ba800c8ddf1d4c00646ed8e96003236fc77100191aee3b6800c8d6b1d3c00646b38eb6003234fc76500191a2e3a3800c80c30184006405f80be0032014c0290019009e013800c8047008c006406380c60032012c025001900f6345803c800f1a2c00346758d1619d2332c68b0cc91956345865480af1aec02b462d8d7618b2320c6df0c8118be36f862e8c571b7c315469d8dbe1a7a330c6f30cc11a3637c869c8cd71be433546698dee19a22d6c6f50b591a0e37f86ee8d031bfc35a46778dfe1a02322c7090c89193e38486b28c9b1a3434145ad8de216b2322c6ed0b5908a633b822880af193c02b46418c9a015a01ec645007918fe31f803c8c5f190401e40078c5e001a316c62d000d18ae315800691a31294468492988c224a247cc07511f10b3e2db82ce922316d4488495380ee254a465c4a513e5231601489e6915318144c548938c2a256a086c06d02190236007808c8ec7172c454420580de08120a1c01102850516008814482c7007c0b1433980420ce2198c01306610cbe009832e876f01c41db43b980e20ee2045c00f01150a4e2df82928e5f16fc460470780362552048c0170121024e00b8092842f01dc10b421580ee085208ec075023900b6011802c8dd706bc465411f80ea047a1d5c02907550276012809c82f3009c0bc421980ee0862090c075024105f6013817c82f7009c0bd433580360cd20adc01902b5056600c815882af00640ab46db803625822dcc6130b711b4e01580ac8b730a8447c831c8a4f1c1c2f744db8a0e178a1f4c11506390b362cb83a10b3d02f605e82d510161b4c3b1872f1246051c00642838dd61b6a05eca270f320b342518a2905061d8c3978315062e084c103820d109a12bc42380bd0232044c026806b06660f1419e83eb069502f64498a2905060c5c18a8207059a128c109884d095e211c10680bd0bc6179429080df083502f63b187990e5e02f2141ca0110160a0c188830f0a4d0a0e1f486170f321d8c5148893118a084c189810f0b7102f65178a311446144426d850f0abe02f414143e9859a2134257884714020fa44054a239462288c2454a21805602ba449c2cd094628841098892944328ac14e87990e5e0a7c0268a21059a128c5068893920a224a05ec06b017a0132511c3330a55288651082cd14661cbc3b184a3061e288a519ca210426224e44982cc9463121c517c14900192886500880b144228aa33dc6f50cf528b63e182690fe928ae51482cd0e5e1d8c2518a229453280440582cd1092129c1f488468db31bfc36c40d381a60c5a513c29b0fea2804512c2551015288e24d86e9001928861888526943f0ccc24440ff81fe0a0247cc5e311f2179250ec5090a160132323c64700ad286e0e281aa943310d43004a17886217fa167c2cf142b109c2f84643807a1aec3214a1381c6115a508c5c109d6175a507c401108528362cb83830b39282e4c3892d135128262df85d68c4f189c00349f78d4a1a4637c86909177041c18946e9826a09fa371c7070af91ac62e184010ba90b363978763059a212419f84c111460032166c2cd0d611b262a085ec8d63280434ac6e9101516e61408a0906250b3616683ef005602b408780ab01b6280440582550fea02fc45542cd9402202c16683e993fa1b4a166ca0110161ba416688470d9221443978097005616e442783e9109a084c26483150322063c14d829d0262056a2dcc02b07de1d8c3cc872f05420c5418b8207041a0454035804d06760eec1a68955070e179a1f4ca0110161cb43b085bf09ee0fa4422825502361fd414d8316859b280440586e90ec61cbc01582cd109a084c2648191031e04c400643e98a6e16e434a85ef0bda16f412184410dc50b3642386c91402202c166884f054200ac1f780970ec61cbc13f8281001a069c09a8133017e06344fb8115015d0b3642885370aee027c2dc87970e5a1d842e985bf09ee186434a843d118217b42de83e910860b3c16686b1085218c2364ca0110161d8c3cc86c90bfa17fc21c88bb03da0c5414d86d28d93280440586c90dd309743e146c98c1a2134500880b0b72025c37485bd0c1a2134304884f09ee183c42284610d9211f409c89230da51b2e0fd815d03111b2627b86c90d961bfc37a86e50e0215ec22185d50b86210a374c7630f321cbc29885330c06212c21c806b034a1922369c2550fe91a5629b84610e1a1c3c50586f50dd61a3c36586d30dd21bdc23d89110af61a5418f838f0671282e29b84610e1a1c3c37a86eb0d961b4c374847b122215ec1b7831f065d282607980d3023d281e015811b07e202b2502c3b106991b8e4f9857b0d9f1b8c3674a038c2e)) (q (ReplayFast.packedGroup 6 0x1c6e21c85670c051c4e3078a168d8f002c012467b8852247a335c54b0935102e1e18944851f0f2422f40ef816e1b1c13387e90e26259c3a68785051a172c10e840b051e1c0437d867b0cfe238413c827b14c217bc47b80ef0a6a229c33581b112b6256413482330f720204482428f8e9a1c6c3c2828f0fbd102e3ee85cb0be21c2c37e840a8363049c0d8819c948f12bc3f1496784d20fc43dc4713858e1f5c15e82690c9b29043dc440b9346101c3ef4129825205121fac31703d2072410b428f885610a414685cb043a268c14783f50816103413d86290c9a229c3898a60920b046c4b348ad8df6193c1fb489388321792363c95b04ce1fac05b86150fd21d3438e87870f0a172c10e843d120a107c1f588930fbe10a42158a6f0fc612bc3ee8a470fce14d423184e90d061914372870b0d8e15ec53084f1115929be1f588930e3a1e1c37f49058fd2172c10e80b7120a1f8c53787e7130e118c5004a6f8c2a1c743c38a27944e1064523490587d6185438e8787120a1f9c51d87e506460cfc25c849f03ee15c421788930dfd01be038806f0b0129b603a80790086116a530c5cb059214fe29f85ee91db148447649e7920a143400c801b0919113e4f3807500f2113c22f499582360fb44ca4a47944e22f415789e493cf01d403c845c932f11a4341490591b60ac437f461d89d211ea2c4c405079d0a3e14784fd89fa175a148c8cb09ee265c46640b794c2174c52388050ff202dc30e861914de16242e585f10e161c4437e86c314da0bf43c4871f0ff21f5425687fd120a155c2aa83e30fea039c20883e10bb21754138828f0522279a2c4c7f90b1229be21087f68b131624536c5bd0ff222ee1f087f48b130af42e587f9120a14c42c485ed0e161c443fa86fd0d8610441f085d9088e0a2445d49058faa12b43fe84a31209298652387f910061fd43ea80b712b6184c40084b51331057e236815f0921291e0648a46825f04bc53041ff83fe13f42be4a6b8d2e0ce2525c64f0d7928a616085f08727141424240c9945202dc06485d30c3215dc30e82fd04ce09a43c2874d0fba10441f089a30df61c1447086c3072610843ef43938b9617c416482cb149e111422386470cb61a8c08680390771032651480c904ce1f741c987df07fe292a534c4b70a2e121a201c40301660fe232ec10d0c821972533c35709b927ce0b8824881930324514432389722412064c5cb043a02dc1c985f10bda0b2c16482c104ce1fac3c2874d0fbe1f743ed83ff07c2184c3f489870a7a27cc346826901921b0435f86ad0b5a1a041e783f706460dac1b043938842099c3ef41578a1a17a205bc27302ae1cfc1c98805016e1fd24fcc28f0bae06d413c49f385960b2445349e7888e1114086837313e50c9e13887ba84eb17c416482cb0bb217542228a4f051e0dcc31e40b78ff21f543fb842108221d4438f83e104e2279c386870b0e221ab437e86810d86176447783f907ee0a4405b80b504ea0c9c2d649e7884217c416087f305920b2c1f087890ea2032435f86fd057a1eec20885d90baa0a242738317062a04541f0878b0e4216f425184b3096a1fec400821113f10f8e3c5800b0ddd0e4e1c98a46864f0c9c2238445021a0e3432d89e708e2188a1c9c27302ae1cfc2e982670fc21e143a687df0802299c4d182bd05960b2416087010df61c143ed86ad11c21b0c3ee842107c60f841c949e7879e111c222836f13cd283e2088a0e94cf100421089a3125a17c2532c00b0d69298e261848694c3133c0ce40ab813202aa52fc08507a10e4e22385ed088a041c1c983170636191c0e4865b057603040864a4f884a293a52ec4630ffd296e40085370ff929663ff85351001295e25e890494ab0cfc2504a5388ce11943134a51826a06a215fc841057e206a527c8fd0889293629b883892c320ec29a883c81f303e418c44f9896e121a1dac4f9076a15ea45ec5130bc5055e45e87f50faa1fe440189610ff6266425184ad096a25643fe8801067e145c4c184870bc607340ab48bd917a28a613387e092ef14d43b148bd948e28a4133821d0fd61f743ef83ff0842292c2f6853112ee1f8c45e87e71476261c3f287e9096e24124bbc4210be20b043ed82bd07c225da525c3e10e1a1c4435686c307a209a4223808112b21ee408383ef12cf026405443e387c6259a524c7a70ede18f2523c2670fd92916237868294871fb41338804948302641254a3f8d86111245ec50d09ba17842f188bd01ca106a51ec3ff07a128ee23485410d0628e638585ec946f12d44934a3584422802519c0b7116d28c6038806d08951e763ce800b0d3d28be13387e494570cc400386929453172c2e8885e944f17842f282b10a25288e3a38a018d061c2a4f9c62f0cb9279e08683610d3a1972064c3ff088a111c47e86410cba043406180c907f2262e1e886ad0d6d25de1ff871d0f0e16bc2f685310b7a128c25787e912ee1b0435685ad08ea0f3a4bbc445088e0ec40838595062e0ac448a4961896626624adc95b04da098c3ea495b8fb6099c3f9495992b2096c13387ee92b31f5412a87d692ab172c2e4882092230e7c1d4835291eb069c324477f8efe1f5c13887bc8eff097412d87b88ef3205427788108eeb16f42d785b310351dc60f981f7026d05ce0b984a08edb12f424c47658b8a1704414475f8b86) (q (ReplayFast.packedGroup 6 0x16402e897502ae0a9c13183e292eb016c02082630f160a9c54181ab029a08d23d5c7b70a2a1e9430a879500ee01cc02d804100ba271438688d504b209b4131878f0f0e1e2c0a9819112ea08d40c484a30f5215cc2ef82a702ba29443ad84df0f5527162d7805b00b201742f885c90f3914562d787af095e145430a8795131b09644c6826f13892a56309891a95271ab41e84a9189de11f2547c153098e0642546c6a507712a2e05084468c6713dc31949cb89d6272a544c4070ba929b62188a6c92bf01dc039895e845318ac1144a8785aa08dc06a88aa950b084c2cb4a83854e09fa540c4e909a129fe1268465049529f62da89ac8eeb08e411a80e10ee929ee11a82a385460a940264a79847208d4243848b01c20e1c3bac1d1009914fe257877483b7076c29f4a77871203940264a758a260ad42f24a7382da126a538c609121228744f2843b144f0b942ff4a1d8c12286e2b48a0585c617f24f2c78f00161bd24f1c6131367084c2cf49638796185c22f44818026004424048a9807a1b74281469d86c21a7432c46ed8f06002c37646359152258a004c0090c69198e00486628d8f002436348ed801223b2287c0090a1d22f600488bc8a03002428048f5801223d2030c00900c1017e004805e804b002401240638012018a013c009004d00a600480288e4f002439348f9801223e22dcc0090b71146e004851a92af00244f246498012192248ac0091439237600489e291a300244ab48bf8012245237fc0090dfd1abe00486ae8de3002445f404d80120132289c0090a250dee1bd83648d6713dc46643cd896a12bc35a81530d7501ae0048027004a093400488d10c121854359800d055a017c0308063079a0bec03585250c4a1bc42b886cd0012009c01484a10dbe263c4ff46f1801217a403184e306fa0d92312c1c103511496156823480d70ab411a800911a2182437986b3055a01840358737039e08dc29286bb02a623b410b80db06250f3600488d10c121bcc30a86cd0d660034156806b046e189438686ad0de217a439b83cd01aa23b446e46f181020ff44ff869f87c20f42312c0090b5e017c31285e901c626cc15e869f0de217c234fc5c90d3d26ce05f88f08de3108434f46258e6e189429a86f091a3002446886b3055a0184035891b0bc61cdc0e58389042e013429480e3128b054c11e48dd8a4a1aea468c2ad0bca0024156806b11a222f435985e311da0e2429481cf04692346156831d055a037c2f2474581be047a359c06b0c260ab42f18009122a08dc07185e48a4b003437885350b5e139c23984630a4a1d1400486f10b8e14d446082bd0b5e009c012824f0dea0b1c16186b30dee0a843124745801212bc01480230e1a1c3c4e489b908f616f42bd832907be281239bc0090a1a01ac28982b50a0e003439b800900d6144c39dc2b501c608da39bc5e50e6e1bdc1378237011e1bb239bc6090de601ac37786bb095e16bc366899913fd1bbe00486ee8c4b002403086f1143618944d6471d8c0e1782377c615144d086616a896881d7026c125401785c21c4a004c017001101162b088dc803715742fe401982260c6a00ac6050bfd002600d87370dde011400a801912f61cec07580090e3a05bc0c4818d03d6128c25f82190e8a16f2004c0eb00361cdc3778009096609b42de86f70b5e2342075c6ef00361cdc4bd873b001225a412586b504e203aa3a2c6ef0b6216bc39d87450e330b844b440eb81321c62074c0e901d617c23a1c1eb04311c8604c890c88cb07d40bd401b8012006c35a82670e41006e004801b0dbe16c43a186f7002e119400689450b791196262846491a30b843a240178dde00241ef801713651d0e004874311a126ce37683e513fd006e00d80191365265e2e0899694df101c2e185d894d7101c1e84a158a9a18824d8c1a5050d0516330814489fb14d44d64295852a13f24b3c4210b9217c41fc82bd01620a02392c61312811bbe39280090e861bba4a8c32106bd1a162578998853318bc3428298928b128c00d8019095e2542377c2550ddd24c6150827e8e431d0c39049298b960b2c50a49058c2a179247bc099049d23760d284de91a3098c37748cf8aa6295a45bc5cb136111de37e85d50d561a0c23b83ce8d9f046c18d4465802a00641098190815711942338622802f005c00a80aa8d230cb419588b68a23191437d450f8a22143c02646718092011c296466385660ad402646358bc6178415982b5119d14062f185e1090e0394498443f8502070c14343cd85020a140f88a1a865f054c243431f85d609fa17fc36b065d0a463d0800b0d99078614a85010bad06e6233821f0d0501be2df84f708c212942da8537052217bc0f0831f091e24a446886d111aa004c1ba88fb0dfa1b9c46685d700de15f406881b90c860bfc339818504090c7e29b85b50b7e0a442f684a508c213dc1cc843f0dce1b944e486fd08f6175418f8a6b06ea1a4419783cd0b7910fe2df85370b6a0a442f68399004217bc0f080f1094a118427b806f0af6191c31886a30d32198c23d86350e0617541b8843f076d198e1cc8293863e0ce2148c537094a11842df84f70e1a1c2c38789c911aa1bf44dc88cd08f6237446582910baa175c037857d037204941ba81d901a218a432186710cc60814149814283c314dc25284f703c2076c46586cf0af9) (ReplayFast.packedGroup 6 0x189255dc607142d2ae62d885b310252ade55b87c104b21ef255bc26f04ba202255ac7cd04de20ea410c5cf0b9a2082082c11105e6025408249c18a8227043ad4ab3828e08d22fcc5e50bc2147433141a38346002a183c3070bf2116a14ec29f053a0132558c2d504912abe55787e3095a21b2557c4a709661f9253bc87309661faa01fc03f14ed1dd601f877494f700fc53d4a79807e29e2377c03f0ddd002601f80088cc700fc33148ed807e23b2287c03f0a1d22f601f88bc93cf00fc4f34501807e140247ac03f11e9002e01f800a8b7300fc2dc451b807e146a462c03f1189255e01f89568c9300fc3244915807e2452468c03f11a122fe01f88be8dff00fc37f46af807e1aba378c03f0de100b601f802c875700fc1d5404d807e0132289c03f0a250a660de8298955b12f42aa8aab867a1272554c461094e11ea548c46315212a9e3058a16954b00fc0a9832f09160e1c3ba42a3807e0a8a551c0e505712a86047823694cb00fc2fe85fb1212040c1788a64953f00fc28984de953b00fc532498d807e093424f898d093527ee4fd857a953720e413787ca913b16c444e40ff820603fa54cca991112170c42f4a998b7e172442e41a989c613740f981a8952f263c4134a75807e29d42f043a387460d9246cc4c111b11dc60a48770952b129c1f08926951f11642c784569513101c4e74a8182ea018a53ec3e50fe929b62a087fe92f313244bc4a5185e60bc41f14a4982361172522c4c90b3d28ee17282e307c528a6108831c941f09743f74245858e088412249f980de20024f8c16903190ea61d4805893df24b43d249cd8fe208843f749cb8a2217524e2c10105e926f641584f710491b1e01f86c6937711844e649af941e21142038852934f05ac12449a585e2264a4cec4391337158c2fd49938aca17f24c8c1f90add0d461a8835307020cd24c6c101075525f6015819092f300ac0c7497583ee010601f804092df00fc21d800b13ca257e013891f804a0942077c5eb01dd032611580c88f0f16d448f46b3894a1aca2b6c5b50f0d15ae2b580690ad9251e2e089ca81df08ac07749398b8a27e2064c5eb0191247e2e38a3a8cbb01b432e47398e72292247fc5cb13dd1ede2318a808f4b172c51444038ba2100a3c7c5cd14891e1e234897c8a2b171428a47838a8229f233dc5c90cf51d1e2e587468def172c4f846df8aba128217fc32105fd04be0da812e8c4b07bc52840778266189203ac03f00161b7a039c03f00161bda02ec94700b700fc005872680b300fc47f40418016009a01fc05d00b60164020803f07c5010602080750f0d010602087a500ee01cc547407584b609c43c780750f051ebe0a688dc8f53131419747a185d609223ccc131091500fe134878307de00fa212c425123d145614685d6808314543c180410b661e3c03ac09900ea01cc3cac3ef0159113e099815880870a9c2f440418082113c02187a08c6b02644894079834e137a020c07900821edc25184a7095e12cc3d487af0f0e257c30689a50f1d01e602087b70f2a128c257863500f11e5602087b700ee01d43cc879512720c6a3cac795133a1e6412c878f0a2a1e0c4bd87a902de254e04c824c9287059c1244799889e1e841f0879880f301e43d745158a2a1ea422787a112570f9c4bd407980821edc239807900ee16742a689528f67182448d479182622372092c467024a11f23c5c2e10491056e2a98942808316bc22787a10082010e4cc87988083010c2398041094612cc3c3815b12f1010e3cc80430f6616bc22787a107c2104445887af0f161c2c37e85bd12f6273c25189bd0f511e2e22787a107c2010c3d9892b0f2a01dc03a879105360c4c2d788b10f5e0af43c5872e8f23113c3d083e10b5e1e443c7896f0b791e4622787a10b5e1e441f088b10f5e1d8c3c5c53112f61e2a021c44f0f421e641f0892b0f2a010c2d78a9511621eba4b2c99f0bdd24ae4d3896f12c9056e495815a92df128c25984a70f0e22843d449658b5e25924b5c461092125962de83df1319149e0988158840714d42938202925701dc03981910262063a3cec191031e04c40ad478b94ae1ea209bc96f026d15e628385e08a2b25944b5444f8f321e2c1f8897512561e544c887b70f1614543d9807900ea01cc02d805900ba113c30b87af0086115c20f879d080e15e44dd83d08af316bc2df86a90d5a238438085ed0b7a15e44e7497592561e5428a87b313221edc2df878b00f201d402d805900ba0f7c22786170f5e16bc0218457083e1e7420389930d521ab447087010bda25d429885370f4a0c8c3d4499380f201d403980af015a02041ed899b07a5105620a85d892571e2c1f889910f6e14543d985bf0f1601e403a805b00b2017402184570f3a101c20f807900ea01cc05780ad0102264c1ed878f12561c341a686ad06520f4a01fc07500e600fc04980ae93231e2c1f6807900ea010c21884569303053411d478b8f060f943c587a504de1e544c0860f14d925d628a87b30b7e010c03a805b00b201741f589630f5e1e7427b8a888f171e0c13482710f161e1c0a988dc913f171414585d68737024411d439187220e6c2bd4515913e181c3088514913f264422747ab8976227a28ac075008601e428a841f08ae18543ca826f135d145630a87950f6e14543d287ab057a0b043c8804300b6)))) (q (q (ReplayFast.packedGroup 6 0x1b1a592c11b12c51d2e40888150ef21d2a591c829058220ea590c20b0b352c7e58f85370a6a21da58fc8790a8221fa0e9c1f103d6074a58ec3e10fc12c6e08086c6963314c42504b1781c6039411d4945957a2512524c60f14912bce0fc8af2962b00941ee4b13902209743e4496d92da1e0a186c30d08a9296652c8804962320fc13687ea961f22242da887a94db01a417a489994da1ff2446c88d11312c36418887384b2202a3b2c765105a173c44040c9948602dc06487f08c3b21cc440861d11092c2e053884f133221a215cc04900960ae2584c4a30be52c1640882550ff52b663988ad910e52c0640d825510092b6644084e911092b4642082591035186e30d8454950317045404ab98e7e172c4164a9d83f207c426f4a81928e2222538c6170b3529963f6826d1081294617982f10015032606482670fb1248610e8920946711a424849d3957a08d24a5c8891102270443d47ef8fde211a4a3c5bf0b8e2202467c86f0a8221b2441c9d310de11a443645c18b7e170444148938bd21784150861e8fdf1044430479987be17ca122c5b704891bfe30b8a488d13185444986fe851f185c147438187020e1422f45f3814e16f22d9c2070b630b7418d45af842612fc0c7413b8566147c2f140a7814e16cc09d45a3809a2af455045a1828e27c21aec3cb129506562628aa4827b089c322413b827a16bc40d81950276202a1acc55d0c05065621c843b13c904ee55c833f0b5e206c55c85b10d120f74012880d032a025c3ca85fb0942180c3078169057a04ea0cac5af10362ae42d88a7110321a24406840707ba009409185f3102e168c2d087550f1a1c8c3de809d07ca039c17286030a62157440a84eb13521c0438186ad05060f4426984d10106021c1ad835906ba189c31188a7032a18ea344c5f3102e16bc40d8ab90b6229c440c85a30b420f7c3448811095e13dc1f787bd101a101c2ea870113922a4c23e8089027223743f74689957217cc40b85af103616c409e8a711032203420386f50d120b944f2856706451a261ef8a711032180c2ae88150972251c24f83290f3116c60538ab90b6616c446c81690de916c62d980a7112d0b4e0a7823c83ab025c363413d8b66029c2d7881b157215a409e816d0de504f62d785b3014e206c55c85690be6205c528880914e2206409e84f7119d04f605385b30b5e206c55c8569101a16c44078a51101229c440c84010be6205c09e87d7096a07543aa878d0b421ac438186fb1372193c16983f70d120d5c40a833f0dbe07bc27242d381e20e441694689814e16cc2d7881b157220342d8880f14a220245388819080204f40ea87550f1a16841fb83f906b603b4169c0570d120b4a467c323102116c62d980a7119e16bc40d8ab90ad228ca09ec8cf0b5e16cc053881b157215a45288809027a10c43078600827b16cc05385af10362ae452888090ad2203409dc80f064616cc05385af10362ae453888190be6205c3eb84b50b46204427b86b10e02272423e85b1027a04ec3f7880b014e16cc40885a30be6205c2d7881b157229c440c84f70d621c044e4847d02721bec33f85a1080218cc3aa878d0e4616941f0832d06562a4c040823d05120a6c403891f04f529462d980a7112928ce218860292df12ec24d491f816628ca467c5b3014e16bc40d82e3101207d455c856904da1f5c379c33f15a117de21d8ad88be7029c2d98ab90b5e233c40d45b18b4604fc23e40a78b622c0437980a70b662a0421c8a510bee17cc4b7817782ee094448f83db02e529465408439153a17f4532826714a12a765408439087615a41f1826715392a065828a81160f180c57e89ed004e0942540c2f105e62a02582c94f12b528be04c83ed07ba285c2fd82f3075516c605385b10ffa2c045174b0384d21f2a127c16b049d2c0605385b116022bac3fe4b0195d609a413186f30b6220e431a87ca95ff081c0c44aab8ace2aaa57ec09b0f291bce2d78afd0b6221f4379817504992bf62d785b110fa1bcc0ba80a7100a02643e988d904ca1fb257dc26310812be64028af784d21f4a57ac2d505012bce0f5859a95e3036c08f4aef82ee0922576c26f0fa52b9e57387d28cc30eb408181f90015029e33085af15da029c13887d295db19842d785b110fa1fb4575c16f11b12ba616f805905ba1b1c1264ae784e21fb238dc5610abe1b1a330c71b05e603aa31fc6610c7d2b9604d82f313da017a571c0dd02391c6e38d8913014e16c454d8ae305e22b94540c5f500b60d0454084a095cb1c6c571824d1212016250cc1770082159c50c4ae38e36092a56cc43900811c6e2d8871b15b2029c3e5827104921f940b3802495c30aac08f4adf887217fa56cc5b10e36029c3e582e115b12b76071809095b7156c2ac86c695b309bc41c4ad78ac6180a38dc79514aa091c0bb871b0d8d2b5624d817700b92b4e0e3821695a3130424e40a78132029a3cac5670ad21b1a053c0a7159a0932053cad10b6229044a9809905e20b8417980750872009c0988239011e1e5405389348f2b10e43ca83ed12691e56090879495a316c42d7887d159f254c566c175004d2b2e43e87ed100a26d443a4ac985d6180a481c2090b3111264818448958f07a410b4ac582de0932561c3f11583254c04c8a4113c224dc02c4abf880e0fea55ec2ab0552013238ac4e50e2a) (ReplayFast.packedGroup 6 0x6aa100c20109da15f24b7c16f12dd2f9e2f98a47948e2f9c4384a47896a291a5fbcb0d07c222ca5fac81f07c2208a54bc81f152e208a5f9c25b0fb9270601589c097e3096441b4bef8be62fb65ed84a7174d27464e8887a912b096444a4a97952e20aa44fc89f103d27be25a85f293a327bc4e84beb909225ec423416d898205b23a2c74506312fa61e08598955705bc5554b7f92f62dfa0b8c2f102e209425f3c4b30fd12f963f584f70fd1283e5978a0f0f75135e0a6848c89ab135426b437586ea0dbc2224be3900212bc3fd4be1899600b41a74bdf85c615943004bdd90f62274442420f841e053c0c84bdb90722f6612c881293130ec44c449d190ee274443645a7911617ca26ac5a709a9127613387e882db05b424e425f84be1ee2319c4b10c6529ce2b08a7297af1584272499f8b7e267c2f6443f887e0a1a5e9cbd3109926b60cf82848dcf07e42b844d18b8e134437389ac97ab009c014849e97a714d44254bd1893e25d424c4bcf97921f42269c46909a52f362df85f1125a28224b2c5bf12c92f2e27586e281b7036c18e492f8b7e24ba5e4c7cb0f9e01bc3e44a31946220e25e3c81b153a204a5d8c88709ee21d24fcc7fd100a200c4fc87fa961f0224119494b9762212231ec7350ed61e8c31e452b871214aa104cb0f129505ae104816b031d095e41a880f04ae1f825bbcb7705092d1627787fe92db026c36349018bb228245a284ef0fdd15b64b6856c8897112c48086c89277026449d40dd81ba047a543ca8710912f1628c891c96f70124023852a9657011c0aa86f085470a8c53d823702aa023c026443f887e06aa594c2ef0bfd2a765958818950f2dec4284a31965220da511c5cb0442288a4e0c153177e06440c681e902f9264e11a81550b4525ae171899292bb24b43a349198a0a2a72484c20d02a225f2474c3c71231050627d81411199080e274820282ef0bc40bb46898b8e2702308c0a711d10a961528a8680b7157400d89090bf610ec02d81f109ca2a741bf80590746128209dc6110276255c2fc45f58c2a1a244ae86ae84eb28c413a42038b8e080a2b4c4a512d50c1e2fa830682ef15a40bb49c18b6a27020b0c46d02c123a62e488e8957f170c55f48b1814e22c2364c5b50d912ea621b8ba893ab08744ea49218b8a2482082c437020928be2188a2e8eaf09cc3ab4b5f8c1a2d7a446c22b111925461b5895093cf18544f34ab98bd62ae201fc1d1007d14ee28684868217042c22341618a7605842484bc380f606722efc5df143e198a5e0cbbf02a606440c6820702f92efe0a68a78977b0e1424241f383e601dc2714b8190d221844318b8110d52dee5bd884681ab03540484bbb844214422edc6fb0bb52ce659c8886977307d40be49bd80ce26f2297c3890a5d2ede005800c93f727ec2ea4bb5844220225d9c131004d233e46788749763212c2a08850975f054c11c4a6d80ce29b25d6c06700ca15ba5d5c60f129d2ea63078a268e9f11a43a74ba7906e2e9612c8810974703dc08080ac974308341894b5f8ab60b8c300495f8b8a2d7a2e7c5cf12bd2e7e15e8600968b2d144404b9d85e217f24ccc11908b516f605389990b7925ae36a89b90a7625ac0ec857c973709a43fd4b99906e09bc3e4499993322e5e1f383e5108926663e189990f8d2e565ca826904c61f025cac7f304de1eea5c9c7c307c21f1a5c8c7f907ce1eea5c1cb8310012e3e0708b8d87de28825c5c3f1011e045c5104b89907a09bc3e74b879076096440a4b85907a096440b4b8384d21f3a5c0c06f10cd2dfe13487c895ff059457f4b7d81b6037411b4b7b909a01bc4274b798c26179c18e8115117d04f609e862281f3040c07c4b7783e20a024afc21d0c891b262e386c880e3250c4af406d80e201b42264b758c2e23925b9c11b06392dc633185e496df1c843f8438f871e123a5b6c64708962dae35183b8964f0cec20acae9164d0a5e14b8414889f0704227447b865a13fc23d4b6984da20e25b3c61706bb046c1ae4b6587960fac22a4b6395d2092a3bac775057208d25b0c26d04de1ee2373c2830e1d0e66136883a87230e441cc86e711aa15b2512ca250fe92d7e146821d04f10c9e133832696bb15642cd4b5b85d20b9c005492f925e17ba188c4550622115a5acc3ed0dfd2d5e3f582710fa12d56140828503e206aa3abc757057d114e2298318962b00a458a4b45968a21925a9c2510efd2c8e59185ec912f225c5a8c25904b61f6a540c39f075a166a4a5ca8112952c862ad860d16412d3e3ff8b4d84aa2052371c9870a6a1b8a598cb3110992d2e36c84d29693069c1434b47906e13bc41d4b458822212a342c0a70d092d0e13688369683029c4cc4b3f907609b43f344958a6e1252598c8850822219a4f7cb3110f523be4f788ee8e7f1cfc2ec4b3d812a1b1a59bc7d904b6201a591c5f11646150459b4b3b89d615f259cc82b01de200215fc2bf105d2cde41382c110712bee57d8804949b293441e4b3583920aea0cec27d04f607740ce49d58b8a2752599c07304b22792069c0d701a51c9e31f814282e7016c0b987269663104443141f389ba07cc2714b2f84aa09a43de4b2d902e095440049bd80ca15ca2eec5dd0bb217144de4b2b902201bc40b4b2980de20f2161c81d0586201a4eac28d04f927364ea89cc964f092c124802502e2)) (q (ReplayFast.packedGroup 6 0x1c72291c6070a451c764ab871c8e4f136c2868a7511b600240728c128a47178c2f2852312ad1a462918c0a886f10d421b444b8842112a2a8c181046914e618b831d03d6085a27dc19309c110de21b8022894b155c379449782de12fc4c68968890f2ecc24b848688ff153c2a88022880b22b42ea438f894a14e41c7857a831713240c5437f89be0e9c27142f989be13941bf8364845b0b9c4d8414180ce01a417b412d825a1294230840508120494348822d08fd0496252814109f60492116c12d045a1c9a07ec28504fe03f417c469d871a1a72373c9eb0bc5186e17782ed0045151e5be811e882b151c16488c086a3185c4cc430d85ca0b8c011417380c21ebc1ef833f172601841a884c1061a0f7449b8433004605cc4ba81f916a50c361ef833f00c20d44260830d02ea1dfa186c3d907be0cfc5c9806106a212f448e84c1005a128449a809d0c3610541df8249069a0cd4383830d1849186e38d802d0c360e8437380228c370d34383890b0c3524d604d877e923b0f7c19f806106a213045c9843106ee24742508afd0efd24760ba8497013a0404301435186a2127c0b4802c92170cd43838387184a17a407a8ae28bc3255c22a8a750bc20e0c29446e78dce2bba1b1c71b09ba01141b1802282b3073c0ac473589762a9224cc37f07461262240c4810e6923fe16c827e91c70b640114571804e1cda0c3c1870639126e24d89e90ae11cde39b82ad12362b7411b473789821cda46cc8170f5709743e747378c261cdc3d548cd8fa6097440d47ab954a25244f580908e6f0ab411a81470e6d1de629f8b1289b312fc109818a80c72ba44b4406180be018c03080228933136424c47718a96295a3b2c93300451d4e0b784bf0cd5155e2ab855500451d2e30a86af062d05e625f817881a70c5c18d80d316691bd63078a1a82db10e421d833f02da008a376c847095e2132039c3f1005601ca36ec2f105e62aac01146d1898e2a921d5c96f037a05bc3d583ab02020932363c43b0872008a0f2c5ed03ca17c235ac023086a266a280c50d0bc212141c285008c470bcc01145af94da2b7a26dc2a70bc6179446d88ed0a46036458b814d16a90f8e21087a4879b10c450b437586ea0f3a148c6070e3a30542f14073879613241a9404184261324501400d80160032011c07300170f7c00580230d8e01044ff83e107ca0a4437680ad049a046c599407587960d32039c00d09b601ca006c5f30946002c0118041001a01d444e84ad176e238c35a400d8946002c01186c70082188c35a85af031a00341e683e304aa2b1437a46238016096c20a86f489b7002c12c8c090de911de30984da86ef0fac19f83dc845f0fbc0158097183a00a210fc851082222220dec16f097627a44b78bd513da1dc44b6411d87ce0ffc54583d0819b0ab428b86130bc502ae22a845d01be0472002c6fd0d56170c53785d5079e06f406683770c7618bc01e86530d261b74002808b045e087c0558682800b001403e84770661087e35583cf06ee297c10f86228d9b28fc38842c3955a1b1a15fc2bf0eae0b0a35dc779103117763a988888a07215442e84ef10b111be41f840710610eee47f82c30bdd06060aa804c824b23342be8125036e06043934349935e217443483ff109d02ae055846f0a05087e0dc821f0a0611c4341434392161eac16f83aa835b0134476891c82fb00ac10985af176625f2013c3ef004d043e4bd8848814700ac0be818e804f028c01586d3021e009c1a181ad16290d0e01380a31269009e03580a30056253401389110946131c26484c108723082013c0a30da6043c01581ad005200ac05186d3021e009c0d6c14715fe002a013c02b014625344ff86cd004e23644a981ad098e132435d8685001906b65e0835080d7308c03540a38146308c01241378712106a051c0a3026e025c01581ad012e0264012814715fe248c17d41ad85c61b1c4ce83091566009209bc0a307de307c60d8099014e131c04b84c9094600ac44180250776051c194834906861b6c19a8aff00961b1c3a582db087206b452483af046a14c414485dd0da204dc4e888488e972a1c2b583af085e2e0230ec1151441028e04b83ef0056028c1dd45dd91f61bf42ee861c877700940a38aff0d8e0cec1a683bb13a5028e3a580a3004a051c11c474b983e131c1a183490652306c04c80970992128c1f7802b1442023c5d08025028e2bfc363874b150e2e042178c248e97029c46b843915ae248c11a88830eca2b641448a97161626bc2ee89cb0e0208844e4874a984b0f141a6870708ad308e0a3852498432a1c5c0cb411701307e04b83ef0056009460ec147177e24fc005833b06a1306e01584c10b4200925d0cabd174201324a2c945066626d22eec9af0bb930660348065040e063c02c831285a72af4169804c982f051c0b3818c982b105c3314c138a1e12340aa814d03520df40264c11896a2d02607c25d0f9530365a088508ccb049c1c683b7028619943534c0b82aa121a604c6c700820932603c4bb065d30163ed82710f81300e1f285f2942f285c0fc85fa98030edc5ffc2050cea1a9a5ddc259107d2e762ad8b9c972f2134458884697272e5c5c94a158c0628542ff417d92fa04c40be49d191061d944098827177627425fec0bb04f92fee431897b10c12fe655287dc89db054c24441c18382) (q (ReplayFast.packedGroup 6 0x13fe2e9873109fe26cc35d81c904ba05f44fb44ff8e62174c25f81c889e713fc279886e930b261403049e18e0e11524d9c5d315d60722252c16f0949228e3068b5c8aeb0b8452080f4859b165c166857489df21b427788768b2b174c0e444d9894626cc5574399828e1362184c8a300c10c162ab85988493294443041c9942e072412d86bb06120c141258249061705d4012430995b20c144ff8a170392096c35d839913c2155c2738ae90b2a0e6450b81c904b61aec1828ae915b227fc4f0855709ce0c2c25e8be8860b28a450b81c904b61aec1cc89ff15b2139c520895308ca04c4182830904690c164a98a4108ca04c450d809914ae0c1411a4a5795020482528c4ef10c928fe55785f29453285c0e482671405288e42584ef108d285e3f58a1704b61aea50bc39915b229dc50b86171615285e4ff8399142e286e5748a40942f285c56c89ff14ee139c50d89530242057420f83ad0b2a082250dc09913fd285e4ff863507332c440e48b43039213bc1cc4a03968a1fea4ffcb57039209c44fbc7cd09de1f22108c617157a0c5c18a811904220132300c4370c01165625e83c10b2927b6306855305b617f24f4c0fb017d20a60898828931b2634124498b88560b142f848f38236185c479495584b2207249bc259126e20724a3c30d0d8e17fa49bc23f04aa097459b87f1004e1efa489c3f1077e2922438c4c913b1147e416851f104120b6395882c8a3f147c4388955105d147e28f88068b3f09bc3df451f84b21bbc40e44f9866227dc1dc4351896617ca07ac2130c1a0b8448980f911e603d457040f985c20c52006c21307961324020859f0a0e145c28f88bf11a20d4408c83ad01f20c640fc800c82a3245c28b86af09f2179c0a88956925310cc04b8376923725ec412490189760d0e1a18968910b12cc5a040058d56001453548718c0e1ad635a89a5086e17fa13ac811095e205a092c5bf04e900ee01d81248f73251c480438f88c20e3a2dbc5b7144510562e584148f2b157426e45f78f861f1453787d087b31f7c20387dc84bf11bc4194171948202644a982f305e201642fb8120815301841ec824d049605c45d98a510bee02a446e812186760fbc1ee40a980c20f64126824b14a21e5417982e102ce024c10d812104be0fbc054479587b2092c126806102e217dc52882e11766059c3ca823506760f741f7825e8f2b0f64126806104960b845d9816701c208e44ad43d980c202643d7809b01320f6403088710c06250c3ca8adb0f7222143fe8a7d11572274400488584d21ee619387b890e30b845ca47ff82820bdc0fc81a288770f7421d84390345042e1ff810a8d6b269417986b483d70c740f58316843f087c435405d94e601722bfc2690fa112ae2bd857f0956081239bcbbf00c11aa625a87ec8b63263c43e455f823616c202ec0230abe017210dc3eb126d02c610d8801055a02c44828867109a02c410d8801055a08d45a084a30d5205540a987e904e21f3c55081ac8d530ab4438888b09661fa401387370bd102c610d8801080602c22d2c7cf086b09c43f4440392920ab411a8615086902c6426821b1002252407183fd01020ab443383e10d3e1aa435588e10c9e1afc5a080b1110e1824440841a8163086c4008949055a08d4058882b0442205c07183fd05fa16942d48929149e2214455815502a601343f4885b06d209c4210840303ca1ffa455c871111612cc4b487e8910b0af4308885a8163020421a86150c12219c44380b105aa205c12d825d0fd2009c3e740b187fa16a445580b110b6213421083f907c2262a10dc21d1056086c40b82d50436205c1348a410f9d10d6156891b0bc6038c47681cf0a260e24468841a83d309240f4843481bf0e2418b831501be072c0264571855a15c42f148818f660e242f147ff8f5a1ddc32e8b6c83d707ac56946eb910a170c42d42b5856a08da349c68f0d2619a4323803d0dd6108c201475f8ffe171c40245cd8ebe1734440426b886217ea132ca31107d09865e787d284bf09843e0825f0f750986135826504c21f6a135c7f304d61f524ebc4390ab217ea2e6c5cd10b9068e03081a305f127462b1856500450d065288341130926c60408bae8d931084364499b80ce01942ba485994ba1fea414c2e50631208641088290ba221624ccc335069525f62ff82e5004524d608d8617063924762618bc492172e7421a48db84160b8c18d40ef81de1f5413487b912b6256405388db0fb218d405b48db8faa09a43dc895b0e422562326c97b0fc90c3e2cc830f0b2907263f384ef0fc503be3ea82690f72256c4ac80a70392185c0778a408b630fc422b41bf862616c40df827e8b63085c0f3827e83931ee408d87d5014e16c4077831b062e072456380a7049203be17082d50fda03bc3ec45b18f72046c45685b1055f0abc4ab45b18f72046c2d888db00460f0c45683fd0faa029c3f5864d062e0af417082d50fda1f6455c89a30df623842f8841f16b119363f587b9023616c446d8023078622b41fe80a7051200fc32682bd05c20c143f68a710a62259246dc9e10f7122b61f88b24855f0abc51445b1841616c221ac94f175210d238ec6150bcd1b9e2f281370bc51b3615a86e6886b10d4011458d8d9a1e92291c99d134a275c01140db855a22fc2c680db046d085610a85988567148c15982b511da) (ReplayFast.packedGroup 6 0xd2200cc6170d9d000e05382690b8a087434186fd0a2a021c2668679051a08cc2ec80cf06f2051400780850032119433b822b00061dac43a88a904ce2c140da893901de1d4c13e886d00f611b4235862b0c5a1964329866f025e0156537808c80071bf42e2828d0bb2033c28a8379001e119433b821d03c206e431786430cb2194c3378003033a101c02a4145810a0a3433c82690f9e098c41e821d04661bf42e280190ba6176413980a704562ce40408b3102362e32042c5970dfa145427b85c5052a0a3450885d90cee029c1648267010a031c4ea81b1024e0514336408580221bf428a85c5051a13d42ec40558dfa171414b85150cee08740428683017603b402a42c9814e1bf42e2828d0032176428a8379052a284423286770cf208741198269001e033c31786430cb2194c3378003010a1a0c02a885f025f0b24165812f17f901564af892100aa04ba2cbc6fd0b8a0a342ec851506f20a5450884650cee19e410e8a6f081a1cb43178643014e194c337826709fe08cc134800289ff1bf42e2828d0bb2103428a84f586f211c6232821d0251006637e801908e106c62e2828d043a09ec4ea81dd036111c62e2828d0bb2174c131825e825304a434140d38862183c5ef860f133a2ea40114019851a1bf427f801901a5041644e885a81a7183c115826704d203bc069843705c6081c18d811b0f9a269459740d384aa183c115894f101a29bc512401989fe183c00c86fd051a174c11582731422099c12a82690fd2205c3e782e102361b3c06983170b66083408282bb086e008c30082e581ca0e8422d41938dfa1714146851508e2176200cc4ff0dfa145427381930bba1334043860b0456099c0778213098a228c2cb855b00460b9400c447186f211942e2828d043a11c434144b191b610da0c9c2630dfa171414685d90a2a0de427384ff0c16119433b821d0e521d7441980a70d0617fc238883b09be064c2588b9f04f112c610e828d0b8a13fc30586fd0a2a029c23285d906f21ca43ae88330d0611c441d8437134a2232238c5c508e213d425845ff8a9a154c41d8997107117ee2fd85fc8bbb13fc2ff84ff0c1615342fd85dd0c0117ee17184370bf517fe30585fe8c67153426f45ff92162d322eec3cb164117062628a84896319dc3c784cf096113fe2e986fd0b8a0a341a485d88963247c13e4129837618fc094405580aa02ea23cc4bf150911963cb86fd1346101c3cd412988f204a2105c20b0c2e046c49a831b007e2bca211c04b008e10721eac95308ca29021a1c98100c1087e443821f095e3034435421f90ea2224443823b10d6214410f83430e022d044c784a3096a21f43f68aa509fe0864580434390d60f545a0898f094612d443e87ed136a0d0c58043d586521ab4435885107c20f545a0898f010212d443e87ed128a2bac580423b910e21ac11d84230b6212c42e08851043e229444486b110bd17062d888410652227413185c0896316c425888408b6316c443544238476221c43584230b630f844284423911213dc27388751082098c40285f3094612d419787ec84772bec11588410c3e221c435842310ea21441f085b10cc62dc420d80e3131e21f42e0823b0be6301c35445c184da2b2a11dc483047516c643a8521066626dc2d8442390a2221c2578b4110d5042e211810a88cf119c2cac2250c8914f65778b3d049513fe27f882e839b0734070804c87a713dc4e786fb11c21c0435685ed0be2079429e80ed114e1a341e9836b06560d821e9c63307a601ec529453b8d9a1b9a281c92d151113ce1e2833306a907ce29d850d03e612141bd833300d201dc27944ff93462012279c4df09c60e9c1b244ef84fe0ba4173802289b31b744b441a78132290453f81a716b6048433083a509c912c617e85f312f6096453284af10fa206c24b88868897171c29a87b688930ab4213c1eb0469000e046800317850bb62fd85fd05da1b1a1c5c1f9163508be089831706360aa410b41e38ff620043ea84b10f321f542f580a712b2256c05b8ac1064d00162038004810f1cc42e981c90992021c5a3826f03c627da005c33b00560f7c11780ad00c204440a3893f0015078e0438b470ba6096413186bb0056078c50142498056078e60b80608213124c0f1848e810f13fc27785ff094e2abc2ca84ff0bfe2abc2778a1714522dfc04380c195d22d8c4d3896c810f27dc27785ff094e21bc27a87a30e6213fc55784d90ba617744ff82490e7a13cc2bb80670716288c3f780c10212021c54984ef0e62174c380870d0f721e0c14482bd0ca104264ff84ef0bfe129c3f78a2310de13d43d1876b09b2174c2ee824905fa1cf4279863b084e0284084864708921c04386844a88931ab434f442789e61cc42bb873d09de17fc253886f09ea1e8c31486a5077218ec4ff87ef09b213fc467876b0b82174c2ee8249014e0bf4224844d084e1afc35e86470dfa2384225c7b9082a0a62060c107023e03042818629151a112a514c93b00c1285e4ff824907c2288a2ffc9ff0bfe09222cacb13004e2c1226cc7310c1a27fc12484ff09ce165426c85ff9682288a2cac7310b2a18341e0830d0bfd1656398860d09ce1b1c105855b0b2e13242ca49b38c2e26ca4ffc5d303921cc430b84e71367084c1e58a4489df13fc27748a38786228a27fc4ff168e174c4d982590d75))))) (q (q (q (ReplayFast.packedGroup 6 0x1f741f087e1011a046c13e81e70fda235c307821788460f1455e853883cf009c0f083df0fae1f741f087e1011a1fac2df827d0fd20ff405387df0592079c37d85d517ca097c3f141e7814e009c3eb87dd03c20f7c1f087e1011a1fac13e87e90fbe0b24211811b052e16fc1fe85bb11c20b2c59b83090692230437282bd0dfa0c4c4d4821703da079c1874349804e02343f585bf04fa1fa408d830911820af418981fb042e07b40f38b3b061f19243f34309804e09f43f4808d0a6214dc29a87e50fce0c8c49483770a5e0d8c2d142cb91c21f5c3b185310a6e1f9419f84a1176608d2164c5bf07fa0a2455e829b007e29bc1be87d90df60884163863911c219fc27e82790a6213ec3f342978fd61f7420f84510fbe108c29c829585120a6c537895d0fb109f61e586ff041609ee21784330045023608d80270c2a023422441e180c209ec0f0827d0be6128c19f893d093d09f6013864d0fc509ee0f0825f846a09160a6806083c3009c3eb829b0fb208840f082338be60876251873683c3009c15687eb05361f642e28abd051207843f385f30fc6128c2578aaf0fd2152c1e38509061d07863f180a712e6118c288415196be008a09fc213097e054200ec01d0ede04fc010874c836b121c24f41938aae2b520a2c91d1656168a09fc01d0ede096c1388755159e1d22097c33f064612e42b38ae517a10086260801f867e0c2200ec01f0efa007401087488253253c07acb9d0d8d0076094801f0efa007404f825d04d209bc13887550ea21d743a6890b01e904a600f877d0eee04a43a4826f0eba227412e83e70eaa005c3b34129803e1df4010c0210e9a09b412d875d0c6a1d52010c1b504b209543ae80270ea1007e00f8755004209743a44021803e1d5412a825904b61d443ae80270e99007e010809900c224ec3a684ad025209340908061003e107c34483a5075a1dcc4648714825300841368a4115d21d72010c749004209c43a640218e92008413487508043008444e897b0eee1dac13781bb0eb900861f28760803b007c00e813f0ea204bc0f081930ed6051430a860f0ef61df42df853700421b5c36a867d0e1e230415e81290e9a054c4fe8759048a1d5452088dc825309c412d8128828b1d9c0a281e0832707840c981e1025e1854307877b00de1df20f0c777025e185c3b381e116821d820ddc8e7098a054c0dd41e1825e04fc3a884a3095212b425387770e9a1dac0a988e703772af40dcc519143d04be3ae826f04da096409741b594521d520c9c767028b263c3b0413f84d20954133812f8e921d54514874c8043029c00f802109521252094c74914821d52004c1530012122207ec4b9067e127c5d9848a818f0fb452440bb8a8215b419284d0810b1cac2e8885c80db019403384ef01f9018e2648a8480ab13241e589d9086e01044d982130ab2008c0898829007e116a029c21312f100364d9800d0a3a1aba028c11b07e2131c503802b1442242404a84f3009a03840718c1900460efc488855e809f2374018c14700c10046008879304b21e34137812f0f0100be0a98524802300c43d6802f0f3e00443c482550f1a04fc042401180221e1401887ad005e1e7c02a88b10f4600ce0a980ba806300c43c482690f020954097878c806300443c280310f1a09740944031806200bc00885750f0900c6008878500621e0412e878d00661e9c0b78aad00c500ce3da80110f0a00bc018878104ba1e3401987b10b7e1e7c02a804f08021e6a027c02f0f3e00443c2806d0d7e1bf44bd85d90f460a2447340338426252415686130e4a0c7416f8af0805f00bc3c6825504ba09643c487810f2600c600880270f0900be063812f0f0209a413787890f260514008878500a601440278033005e00c41098617032617cc25181b10e72129c3d18153122e274a0d8c55500c5064e00880410f0905163d685f3027f00443c284af09521e8c48087a6825f00445148784818f00443c280c70f2609bc12c878114521e32063c0110f0a031c3c6825504ba1e24094c0270f01031e0088785018e1e04067c02b1329031e1f28796811b0abc4b14011809e01440188053005e00cc0088739095a02342f94011802200c4019804f00a2014c01780ce8023004419f84b91766127a008c011006200cc027805100a600bc06380cf8c7a02341a840c7811a02ee5848a78811b096c13682710f1a1e4c3c0805515861e7a042c5f300ab0f843cb401981361c6a008c2670f11003e106804c80071bf42e2800f02fe004414b8002801f003c115895a8023003c13188308007029c37e85150b8a0a342ec837900060044238400f801e19dc37e85c5051a087411585d900aa0214209840d018e099c13d80ef057a084c00c8852810b000c00886fd0a2a171414685d906f21194053821d04ce04a202ac0a7010a099c42d8003002213fa007c0030022021423286fd0b8a0a3405385150bb20de40dd82690e921f140c9840d115204fc27f40038cf208741468233001e021423286770dfa171428a85d906f2033c0018473011a18bc45486590ca6029c1348683099e09e413e80ed00f6015405d408d8cf2087414686fd0b8a176433b8939011a2c3c0a285d30456099c13180ef0bee0af42e989af11e6097a046c21d051a171433b86fd12720af42ec81450ba608ac133826304d203bc3e1883111e6) (ReplayFast.packedGroup 6 0x5dc2f984a3094e16740d8885686db0db41a887de86db1f141a5802706f10d2e419826f06961f12019c85300661f7c1b6885509660e221b6c0330fbe09b441982710f8a214c1bc838906da1f7a019c37907222154429884307c200ca1c8c3790722128c2538857073e2284406439f84b2097441980270f890e4642983899682210a1bcc3790fed08c623e82310bad0de613487c504aa20341338a290fbd0dc6109893486db128c25a814510b50da621b862086c7131c4e0435f9586015a1aec0d704fd005600a876901190d2e13682590fbe28a4406434980ae1f1219ec4e309be26f41d38974861f052425d89f0842f084c18a88e5150a03dc2ab410988c2243c0848162824b204c44e82950376205a065c5bf0d821c0438680cb088a17542ec812506e6085a184c81904ba1f42181c9d713b6008c3638b2885e32a94168cb6118090b2e19f84bd0593260c03042c594521f2a12fc5650d8d084604786f082ef0f241e18ae9042104761898591062d044635b86810d5a1afc08e40ed804610bc05540ad8222025405640c582ee1b1a05cc42111c2193c2f881e5084a0fe4076825e80f701ec06280b8855323843278966853310844d5874685071c2c340870d0d5a10241e880c507f107c64c581e503e1092647e81e116d500f61db803d0d4d05ee098817a84870bac47a422d8a322ef206bc0d713d1085649b8806840b0cf41e0835283cf03cc07d80ac838f06340e3818e83bb132412441db84b62b0c40641d981ae08b20d9ca75182a22f20b1c1e70cce058a0cec6af0e39060e08183a8830313a441b412b80d2156410a40f1826208e2068c2ad120902ee0c089d2811b0bc4311401184e21f8a000c4a9000211a42e385370b6a0e442f6870d0e16235436c848f072a1d3a000c5c7095214dc2da80bb03b6261c00082830db21c0c37285f30baa15ec220808c800312a400881d901e2079c33381d30d4207c42e385370e9e134c00087010e0623544dc875b0afa090c095818302c5000650485d501a206cc1b683f3033a00041af41db89521c2c38786fd0db226e42f985d50e9e15ec1b68443076d02ee0ec84a90022171c29b85b50d461a9c05d81e10cea17b434486e3058a1c2c0c186fd0db2081450481b309a50766254801108d2171c29b85b50bde24bc2b684d10e1a1c2c387836d072a235437e86d913721d6c2f98a0909a615f42bd844303660c0c0c18c00817711a42da89f503c203c42b680bb0671004623485c70a6e16d40ec870f09fa076c0ee80111675076629b89b90daa15f40ec875a852f0f9451487cc8373054c0dc8a7a852b25ec589401d810e1752008cb4b0dc9001600e8011000909f600e80110d25097e00e801105a100ee008803a825b0074008812c84530074515413d803a04f210bc011053107fe00e865c824b00740924007803a001a0fdc01d0c4d07c600e8011114d079e00e80110c950786008801d0c8d074e00e80110c61072e00e80110c8100f6008803c833b0044314406f8fca1f8c03787e882bf0074114415189920d2a0a5c4e5074a0be207ec2ad0c1214ea02ec4c100b90216042882c814b18344eb8150811b0dc41db405783c2096c02b880f10160f845a08351094612d44088145102d015e0f0825b101a074c0f0825b1016079c0e58617102e12d41f8808d103207c440d85bf004e101c214842b00ae20445e384f7067e0ddc49485d500c21c0438186fb139226e447080a5046a04e40a585271522128438d8814814b004400e81e70396185c0f883f1011a078412d8bc706ee0cfc40b8819102213dc25a881b023610f401380a7157a0a6c1548369078a2cdc22b8a61070a18c41a686a7014a0edc11c857b0a4e2c6202bc01d0022078412d81cb0c2e205c25a83f1011a20640f8881b0b7e10f4391802705fa029c12f8289157a0a6c2ec836906662cdc38087030df603f446a89b911c219fc40984150a6e18c402b88a702be07fc353866f0ce618a41db84ab016616042758183134206720e9c1e104b6202c0e5861707e2023440c81f11036029c40688170e46074a0f3c1e104b6072c30b881707e2023440c81f110361c8c053841f101620340e9c40703a6204412f8289157a267c199853701fa204a0e9c011003a101c2df84f7080a175437d88e10c9e261c1e983f88397078412d83f10236072c0f38816839707842bb81fb083e096c0f8881b07e2023440c811b004e029c0e58289157a0a6c15483c508be0ff41c4837d133e14c429b853510262054270862514a9072e0e581eb0a720c5c0e9810313ca0e7c211845e83f70fc408d802708ba0d741e28abd084d07c61f8808d0236009c30781f10862292410b845883e3183c08d84b106b9072e18e81cb0a7107b61f8811b03cf09f44b141e1804e07841ef87dd07c21f8408d81e7052e1fb44b1808d0fd616ec3ef83d90b8607b422b83b1078a0efc55e81f113261f8a0f8c7e90fd62f9403789fb0fca14d43f3892906ee1c6c0d141ed804e1f7c0f083df0fae1f741f087e10236079c14b87ed011a1fac20f8295014e009c0f083df0fba0f843f0808d0fd6046c0f389630fd20a5c3f687df07b2107c219842f004607c42dd831303f607b40d18bcb0fcd07c62e182bd03f207c42f8870b0dfa1a044d485d507ee1f9c273835709c10a5e307843108b1079e0f083df004e)) (q (ReplayFast.packedGroup 6 0x73454e8615030d0d961f8802b0abe0d4c1a684c70e0d0d164ac802b07e2223c08d894d02020084409833b07b600940118059061a081c57f8b01031e05241a28a9d0c2a1172171ca0f12b2223c1718b6700e6060c029435d8456099c0774359898e2774030408d811a2aea1a5c43307ae115a09ec5950279041638086fb020a16b21a0c4b703250ce6089855686472af41e48b5886330fdc525844683a72efc1ea40c583a60312116c2a7008604cc11680d908350c0e0b7849a836b12e4191833f03690b264478363112904ce1428b7702650196032813300d906fe15388f101aa08da025c613055a14944a481bf0bce038c20d804b0a4e254c04841fb8c2611e20c0c83d030220ea0e9c08d0ace0d0403040c5818a2c1a00dca730035058619f82c881eb0ce434b869903f605840e940158c0a03d400a42f9898e122216ec0fb025f0b743fc88bb014a2004097889d12b20bae01087fc825f0b7409780a510010b762188bab05b90b8e50788f312b10b763898a0f05c610dc4898a3a8587256430782e3040e0aba097c5770ff204bc5f182c2825f1fe42bb812f11360b0e5a087f4855f1b3c50742958a2229ba0bac175131909f62be83730b0107d64a981f5148100ee4bd8838806f075c01d4035806e00d210bc13b0bc106fe25f8216835f0b540df400189d600020b5c60902d500ee0d7827c806b00d401d40db8b16036a0f8c5c903e108be032822e84a32084591424f8b860ea2126c5c9074d08a605383ba840b0dbc27c41b9898606e2036c8ff00d907be2e4898a83b31854157417d898205f2009c0130451071e16e89a683572ba429e41a3897a08120d0c4c109b104a6306812882f3183c2fd416b855a220206fc03f01bd003630a800c82b71834485414b898e2422056c02b07e202b40b7802b02b5049601584c1029503ee092826304d203ec3e0415b89822b140a5816b0585052e0b789bf038e1d0c4b4412b8992131c4fc41258fe609bc3dd80fb92b628a444740f389521242078c099049d039655b8295181e0492022c80308021fe2014c0f3035607bc014804501ca2e945ec82eb12f50396072826f00b5039603b897b04de0b1203bca291725016e51487c8808b0114034854d00ca068a022c1ef0a9a1b1c30180450676023444a40458a9a016c07d80770a9a1b1c301805b03de0bf407280f301e229b417c844f008a1372078c54d0c06023402d81ef05fa1534030837f09ba06841ce812a80ef153402d80e5035607bc17e84a300c201e426f84dd00ee04d4022824d013216f2022c6c70c062714536843b06ca0fbc02482b907362e52014c05b0a9a03c403c80450e661b1c01481d9159205e436f40f180b61e542a684df02b6189402583a30ed9016e285814b01e2016c2c584990cd6189446141a592f61f2a078c14b122a142c28481ab03de03cc2a681a501e20f7c175809908760e8c27286250676023412842eb85fa2c341f088b881e30adc17e80f10387018449d895a81e3023c4a980f100c1069607981ab03de09bc3e587c9172625ea0a5c509122a07bc079854d0e660c0c0e1858b0b1e076415b814b07be0cec4cc414b8a9a1ccc30d80230c0606940a542b784b22044143c97b102507661e1876483872b2418c81d90d8d03962a686050a0e15e44bf80e5050e1aba072c6050af20bac1c4854d01ca0adc0e18a9e85d7141c302854d0bc629d4331828786fa1372140c7fb12f61ff2125c97b10c507be05281ee8487246c41341ef81e606ac0f78771107107be41b84a7106a17cc1f088308357182c2a6826a80ab182c02a40f38a0a153407980fb80f20182079c54d01f6180c48c850501e601dc53140fb8a0a153426e843906f6130c1c940f38a0a18ca06bc2eb01f606ac07980d70f4106ae07d82eb00d20a1c0f787a081f70bac12540f3887e0d7421f81ab008e27a2042c5cd0066170c54c8243010a274417780f3069603ec1ac40f39532021412189d105de00cc2e1855d10f6153437584a9050203ec079824b1032096441f83170c1e2c2a1acc24b1032096412a883f0536200a1a5c0330b862a64121808513a20bbc1a580eb10310d2e12c8255107e23ac40142438486018200dc01b06d20d6216dc1d30dc1090e01985c3010a2a64121881911ea0b6c5dd42b590822024132888f0da22d420f5c36d0695070604782b4826704cc0e04187830e07aa1d4c421075228e21e1c1a5008a12645eb40d7826a035c37443a98dfa1ac21d3c5b50cf607c20cdc6690d36066c4a884d4873f09343c88a7e8723198c550855087131814181437985b60d621b6ca1d0d8d0d2e3048a1d120e25f21a4c99d12d6251a0e5c1cb0d71029630680a50d8e156c50240a58c1a289c052431f855a11da18cc31f1592069436341398272053c45a895709ce010a055c3cb07d602aa143c4ef01af035c14342d78b0a161c30b851d117e1abc20c81190632116c0fc8103075a008a007c6150d5e1d2c18a8119001d076e16b88e28363035457a41778c1e1bd45d485fb0ace008a082c2250279034630a86ef11a603440e788d08067210c1bc8033101a096412e8349106500ce0198379069606c40bb885503b609c43ef890110ae06ec08241db8f8a0de4019834b036205dc42a805103b61f7a0d8c3e506be1f120bbc34b00660de41b682710fbe22c442d86170426) (q (ReplayFast.packedGroup 6 0x6f40fc830282db20c413682590fba28a4405406d8bd2255c20c806c829729040df41499386154c0b64135839610b2095c83510d60b044114127948e0684445410d826a0cf2036c19f135a01b405f40a38146010a080c5a907f503ce2108250818721d44bd887c8147179445f861e807700ec41b409f84ee0fe204bc37d06cd01a626284ec809b101c4e5400192b200840004037911e256450780370002040412a804d1002063c0fd404d8aee040412a888f12b2283c01b8069051201343fc8a2501862d02026c61516e6179c1068956800301a414489590202095416e8037141e223c3fe80a3165a000458289f9144a14fc4c783df0ff2046c30a8a21039a179a000c10104aa000404b8958800300045a7810104aa028c44d809f111d000614380f3009a2564080825505ba20140518b2d11361ff401b8a0f111e000440185f3144a0f7c30e898f01c606743fc40f392b2040412a80a3165a226c3fe8a0f0be628941ef802b098e263c27987f8813f279c04f409781462cb43fe8a25131e1fe426380968147040412a87fd00d20a2401b8a0f12b2223c10980f30946129c582802b031e052c0518c190b3204541e3804c81e72564080825500d20a24507888f042624d404fc18d0ff1024e0c7806280d325640808255006e283c4478a2500d2027c40180c3168217cc3fc83df0236288404980e300920672061c959020209540fb409f813e040412a85d312b20b74010812a813f040412a809f0ff2174c0348097941e223c4ac810104aa046c1f88a2105ba00840498097053a27e204fc959020209540348a2507c20aba034ca2512b2040412a82dd100a029c01b8a0f013e223c17e821300d224d43fc83e101e6021440184110bb21bec38288e10d8617cc52784a301861fc40868313020e11341d8818f0b3104364ac888f006e283c0ed82d9030d030e2ec86fb11c20b3c38286c30cfe0b1c11086390dee09e429881df0b3207841d8865b089a030c08640f3842624d43fc82dd100a184c5bc831d07fa041c2dc803305321fc2034ca250202095444782e30ff20f8403488030d5e2c24447861312b2084c4744069944a040412a82e30ff20f844ac82dd100a223c10980a7006e16fc20885d90df61c1447086c30be6128c09385ed1312111201bca0f12b2223c0348037042603ca098c213117e184c0ea40f3805613243ce81cf032102be47d86fd046100de034810112b2095416e8037004227e201bc069020209545f1895905ba2cb444780af169e29643af8859006e1fe408d83f10c2a0ac42948383031100de080825505ba201438f80a700d22c1427380f304e600dc4c38127884200ca01bc70d0e161c3c4e486810db226e44b888b51682112c463857d0af60ed40db82ff03ae049c1d9868f006e066a079c0a7139a1fc45008976815f040412a806917c6223c51286ef16821fe2034c9590202095416e880500d202bc2828a5b141e00ac1878060815f01a44ac810104aa0b744028a0f111e29640be889880d328944ac8a0f00d2223c057850f022a131c04b40af820209544ac82dd100a283c053888f169e1d7c0988149015e2cb42d5824109fa1c3446a80f305d504c64ac84c7020209544ac82dd100a0b1c3f88a0f00d2223c14f8b2d012e008408d87fd02621fe214fc02b0426146c0be80a3022a0a7c60c40af92b2040412a82dd0ebe2d3c4028a0f014e223c0a48b2d09fa1c34057846905d502be05385ac812f0fbc0158097015e008c04980e11831052616e8805014e139c109851710061cbc497870b08221bf43fc85d7051224d204bc09707de1b4a034c101029201a2158c20d03a22dca157c5f303ef008444d406983ee256451283e100d22cb40808255113a0baa0fbc88f12b2040412a87f9141e046c0fb8b4f0a1e0a7601584c7077e0fc45108911142507de512810104aa223c3fc85f51006283c5808069165a029c2668b7b03ee0a1c026852b077a157a143ca0f12b2052c44741f7883e00cc2038a0a83ab0ac41f4406992b21314447821300d2283c49980a28293095416e4101820205220c6cb41144904c64c78a248203283c4ac802b111e084c2648053032204c4080818d0a3604540ea811d02fa2ee20eaca0f12b20404447818d0a3604545c7418d8296063c26480530056084c0c881310b320f1c0be804d177204545c783128203223c4ac8a0f020205940c68b04831f014c264821303ee05f4051418d82fa0a1a0b2c165101d061e264821300d20f0418280a282cb0f844054149941e04044078b2d12b228944c7818e82032564015888f02360fc41718149015e04041e2800f02ca206c30782af062e0834070829d057505960a483bf05c604044ac802b111e0fc44a6811b02ca008404b88130046081c0c3416592b2223c0a483bf00560fc44a6816503a9052650782e302022564015888f07e225340c68b0102920b0c0b2c16500490b0e13d83f10056046c057855f039b038c04941498292063e0108812831b283c44782c3086e29220a4c3f10056046c0c3820d03122a74263818d029201820c4c61512ae117a0c3c18f0636131c30a8a9c82030fc44ac802b111e046c057894d0202008440983450312235c1a9834d06ca2c04263842f04f62a7402c82070c2a0e040c3418992b2223c1e283bf00460c341038b0100b2061e0c78189098e) (ReplayFast.packedGroup 6 0xf64aa8806806b103c1ba401f801200f428b801900fa007c5c98077036a01b407d401f807a007c2f984a301f62a94532401f803e208403e8033014e002401e857700d2022c1ff85f301f603d401a80f310721c3425686ad0d3e26c43ed40f58946029c239826d01ea2a943f340f587fe108407a408b803200f441a85f3094603ec1368aa50fc101a641885f3094603ec1368bf8803f00f403480fb003e2992034c2730066002401e851708e615dc0a58139029e0ffc045883b10ee049438686ad079e09b419480fb00d21f9a092c3ff084217240538611049a07bc32b81250d7e0c0422341258d560492045c3ff084217240458421014e1b240958838829f00f407d8019106a007c13687e0829700f400481391092249c25687dd037203ea09cc009007a145c00c8a69096e08b407d410d8c220ffc31b410190960f84432407d81f600f4004851700fa202412d87a90fb501f603e803d05922ada03ec03d01f6002428b8c07112d00f60048019007a2104428886b10ea0f84532825912f6206c24b887c807b006401e8831106a20dc54a83e106a2040441c403d8066172401e80a7001215dc00c807d10c2211c43783ff07c203d6095808b8e1a1c2c38886ad0d021b0c1e783f7088a0c841ad820480fb002400c810d00fa219459f8a9510ee125c5c3407d8032002401e80330b92043413780a70aee118c07a83ff07c2098c095870d0e161c4414186ad0b5a1a0436183d1031a0fdc222807d06b60ee404586550d4d04ae1ff85c90bda17c40f787a50a860c040f884470cae1b0435f86ad024b1a041e8807b07f103d600c826d01ea00843f0410d824a211c424825904da202c086897a820300843ed40f590c2218c41a897b04da03d201ec0330842006441a8259101e09bc13687c714521f82004c0190c3e0024080812b0012006430f803d02031c9c07d403d807a04e40808830827300f40928b41016a04de5758a46824b09b412c87dd15d6202a05acb4104b209d201ec019106a09bc13682590f8e1f84092880e8013006401e80b5001220c441e898f1071002601e81370272052c25484b50fca002407d414b803200f405a81370be62d045c980fb10e60024036413984da03ec00487e8816b20d4433886304b2227413680b5101d04de01e812b8032222c2f9812b025b20c41f088348257222c2f9826d01ea2d04439810d80ee1f7207ac8b3016b01dc3f0403d816a00f2070c21d01f502d601084b902c2225a01ec03d014e006411d80b5021a038413780f51682096452384af00b609d207ac12b10ca03d4430410d906a040641e8685106d03d601082030fc1038611d80b510ce0f842f984a302c22e1205ac0a7109621344188873108e1bb440f82c104061f7403b85f2807b006430f803d09b603ea01ec0190c3e00f405180fa807b00644f580fb026e00f2051c2a70bc500f600c82a70145006601e8019015902560d287c880cb2e544ad8ac5012a129200cc13b003100f600c813b00010066032895b00ca00f400c803705a201b61c883d50a420ccc26b4065807a00640048a29172900f644b80010da2006201bc4b902c100262638baf02a6239c07085df11da002201ac4b91142256c1688691072201240d6401f854e239a00cc065003e00d44188841106e03ec01b80190be60f943e08a290382254c1ea8513021900de07d80a710122adc44b8b8b0042144c41c8a4d006604e423085c9103a28d41144035829e01940c8826d04de096401b80ad006600d45328a290fa500d60c48019007a1184053801f087a14dc036818f016622dc386870b0e1e272446a85ad0d0226e4343803481671f6451487be80db006401985c900d902b60e18b9480db0fac0a58181057a231417388c104f61c341ee89c9048e02b201ec1850f9500de12c826d00ca06440a780a7003e10f440d8037112a202c391806d0042144c40980330a6e11842e481390452201c386870b0e1e272446a85ad0d0226e401ac6f91196089c0968035016600f421580b507f102ce2e48429072a0fda01ec227044a058c07a81fd064a00f4059810082730a9c0218139046900660b680190ac209ea00cc16d00320dda0c2ca290fc902b61f5814b015a06044a982e7099600b42b983bf06a506060a5818105ce09ea0c0c14b05d20b9c011821b077e0cec04c83af009e1b6c5f0416d867e26120a7c83d036e2e1200fc4a31116007c5234139829e255a056c2a7027208d2036cab71716225201ec27d00790196032819f01f601b40c8883680db01b44458a47095e02b2036c821087a05b44188961107620f40c0881d03361c34385870f13921b644dc84f100da112c463857b0afa0e340cc8197076e06145ff419b814e08a427e82bd1482013c168416d904210f40b681bd033608ac29a84e9037e1c34385870f13921b644dc84f100da09b422588c70af6080433241bf8a6a029c45b822909fa0af4520859e837b096440b81b784de09b43e78a290fd105b60b6826f0f8502b641e8b8504de02b43e7419f9082299413782590fa628a440d406580ca03ea0cdc84b0be62cfc14b8b8680db118c45a406580ca0a9c036806080cb066c4f582a70266019405f419b854e08d201ec03d0b010646136826f04b21f8c3e48a291021063e2e5851e831b0cb42c441898fba28a43e1418785b615220bec4bb12de)))) (q (q (ReplayFast.packedGroup 6 0x185c4d9821300820b14273853108c202bc385872f0bda0af420f831501be0c42018c0090afd007e00a8001003e07b4056401f8f760f941404019851a173c2ed401585960002007c6170426007c252400d810a00260538015006a003c00a8009001a046c0ec88ac801b00340364015801e00f4004800f0032033400480150032003c018831f0066003402487e30fc21fb43f387d70fb2108423185b68093096c024404b80ae2e4a018c009063e184c0184049901e2044442880a8033000400ac00f002a00240668009001e0054309852512920ab40068019016a00b41cf809b0a8e024418e80490e760cd42f380db0b262c9c1a7401980121494006804b01b6006200ac009001a0054390806c802b003c00a800d019100be05b87f0801b00240078613007a022c0068517098a140401780690042018a017c0090c26131428085170b8204fc017408b8012184c15688f911c9003600780090c26003409880699452024a006c00f007a2be4006803280c7002410984c90c2623a43578063059a179c4cd81f90e89003600780090426132430988e90d5e00345c9802117d6003400780090426184c18e8725020e0af403e842107fe26ac308403d814a0022017c0090426184c16b82cd13c607e41e486af08a6067200fc11305be0c6a006c00f001a0022007c009005e007c156800f0f6617d406884190c1200f40bb8713086209ac4c883a1018e0e6a017c01f0012003c30487b302d6106c07182ad06920d0c07e401f801e0b741ae8009001e000400b80090d8a182417085fd075a007c0178bad0ade03c410385b301ba03e2017c0090c12148a00fc1eb0011003e0078069110e16c400f89ef0fd9007e00f8009005e022c0348a42811701a44438009001e21ac00f8001120221f44c7885080d3002400f8069048a1492034c069006500e65278445088e092401c81fe80d3007c007800900d2219c4008421011621fc00080b10f0e21e40be849c811701a4400801f0a1a099c1ac87e880d301a400f800f014e025c05b800101462fd404540a380120a840d780a3022a1c244768893091a0ccc20d409780d201ae514800080d301a43e7801f001201ac017843480d72e0c034c03300d20024035894901aa1a2c00f852502aa0534040802f001e2e4c05385c9012e02fc21080c3124e17b425a870d0fba1ab451e40c38a6a2f4c60887e6817f1f1c13887e0812f0024156850d02ae06a439d837d083501ae035806c811728dc3ec406b803e01a40078b9300122404493889d1606226a034c77f003e00240178000803f003c004806b10ce007c034884d07c2009c5f3406980d6200424e80691452007e035800f003e2f9c034800f00d6007c04b406b8012022c034806b0a4a009c4a98acd0169004600887c880d7003c5c98be7011601ac00440b583ea05ec4a940a380120b54498408b80d2003c05380a310c2022c41280b7108e0f8404bcaeb0b4d022e045809700d1028e0458069001e029c0518069011612bc05a80971682207a05ac08b00d2003c05380971046028e51480b6812f1c84004408b8116003c046cb931161022e5cd87c880fb1f1c13487f880d301a40048057000101ee1ff82a8808717cc3bc804280d323640078b930ef1010e3d58274803f1f3c1f38866801f0024377804300121854007801f0236026410d8ae90d9e0fd447b401f8086003c03680090c2a252422481190121003e00f83df00f6002430a8aeb0ad601a422a8417001e2ba419d8097075d01ee00481c704f501a600483bf078a01a2036c32701dd01a6574800e8087000401ac4030011007e00485f50b4e007c09b85f2803f169c000801f00120d7c3bc401f902e0004004861504b615c43f4401982ea0562004c0fb0012007c00c803502e22e4a01ac3df0012181c55d8a2f011a0f3417983bf01d900660048019006a2fdc00f40358c0e00f200cc01f0012006415981650da22fcc1f082568033007c1ef8bf70012181c09d829108622aec13583cd0d9a085c00c81d1039e16bc17a839b1252264200fc2330012007c00a8034803f2e9c00f80090086202412d87db0be605242538838808700244bd889704b2052440940318bf20a9c05188bf162e0364099401f8062007c41b8861016a211a01ec1b3083229d2018c009027600c401ac1270be500c65d3813b003f22c45c240198522181c15385e512ae0714541828505de02fa004c0fb0062007c0048019006a16c453289250ea6030a01ac0310012007c2838019006a20c441a812d1682128c01e883703e612141788043070a0a8a01eca9506a220e43a987da806b00c400c826d006a01dc58e87dc806b09b40188033003e13340048577003200f401a87e1124a01a201ac5c9014e10841ff803505820f8c2c6810d0e160dbc34083f706420e341b088af077100d61ff84210b9201b4386870b0e221ab434086c3006a0f441e783f707f2042c22283210d3a01ea036c3ff0842172405381ef0c2207942f681250602061c1cb831880d30064004801f006209b43f088610ea6092a01ec7dd124a1d4c5f540318002002400f8031124a225a018c0330012007c2838019000200c43ab80a715a22fdc586803d106a20dc4048421021a17cc23a85b6807b174412c880f10222a5421083ff07c6204c385854b0d02299c1fb4031807a0a9c44b80311121) (ReplayFast.packedGroup 6 0xfb408d88f306e202b408182fb157a0f24105828e815b000419183708157005c561804f809e000203bc7bf04ba201a025c0270001005e00080170126000400b804b037601dc04fc0e500010256407825d0f8d01de0008057002f00040258017147e00d401740178096005c00081c7015e06ec10984c9145200cc033809517f6029c0558883010e007437d88e10c9e01dc308824f0842027c026894a815702b427380ab125a1ac2057c96d16c502b61e0854f0b3102ae00084e7122a1ac415587050d8601dc3088421057a111c083811c81431f2c3e987c9152a1f0a03bc87d125621d2025c0770095024e02b877e8097012c000407780ee024c01a8b9281272e4c041c001014e254c5208099143602d409085b1057a0e941d68235083e1c54144810f1799005e5fa8083002e17ca041cbf5048501b638c806c80fb1cd4000405b80b601a2036c0010c1e0b843c5822f143101ae46f848080cf101c09c4065883e2a3a02fc00107960fc4368802b041e0d541c3807c80b703e4203889e804700041e584bd07e200ac2d081a300be155c481802280b3010419c8b7480a7182c1e584c907e200ac4388355086e2782028c1950001011e218860b0155011610d8058807b00040a982f8806b00042618144806300040f6802f8f5e018200fc001008e0aac5be88e70a71005e0008827095a12a43ec81bb10550056000888b155e07b4027400f89ce021c23f859a800b20e441b883512561f02001c22b000303ec0008053001d00060028003000200541ae806d100a1c8401b801e802b000c4808014801f000400780c50005003e053800f016e00041ae8b6f00d9003e0018aeb0001000e00180930062000c049835d00020054028800e8007000c00780010ffa0d7413480cf0f95000e001802f001e12a400085f3002e2b0c0364017945229f43dd400380060d7400082d500e1000e000800f00060d740678269002e1f4a001c26904ce0d7401780010a6e02cc001870b0e5e0af4038402f800a20041ae80051002003c00082690f9e014400a401385c201c2007c00f000a004c3fe8b911155004e002800f04d21f3c3e58b931139003e035895900d600bc1ae812e801b101c03486fb0c9e02ba002c00d00020194002400d801a0014000800f01de0c9c000800500ce0052006c0fb000a0004575835d05ba00140008aeb06ba029c05b87f115620c2c486400581f600140948000800b001400080fb03da01b400a83cb07d626cc060803509060542002c0a7000208fc07d82fd002a11cc02d8033000a1c7c40280930ff21ff43dd8b91008a108406586ad145a044453580ad079e0284041836b0642004c223833108da1af434781310079001601980fb00b60bf4053857704d21f4c3e3808b0e2e10842008b93145a001435f870b088e03f400640c18676030202dc0fb000200be053872100b628a4017405b80b60002006c0c9001902ae1e580ab026e03dc553413988022112033c34100ce06aa075c2e901d502c628180b0800b1aac0028a6a8227044c30b83cb026f10cc4e340f585aa09fa01cc99d05da186c12f80f4801b003401c4105801a041204fc00d013d0136006804c8263003409e412b801a0a52004c00917b901160048044824f002415a412580120c2200ec00d003904660068466822b002410f410f80120722086c00904c1042e004826481fb00340f240f9801211ba07ac009142903ce004820881e300245e340ed80122a8a074c009150d038e0048b1081bb00243ba40db80122c2a06cc00915b1034600482b8819b00344e540c9801a03a2063c0090ce1030e00685ac817f003432240b980121072058c00d0bd902be00683f8815b00341fb40a580121862051c0091031025e004883e81270024401409180121882045c0090fa10226004884e810b0024434407d801214b2034c00d0ba9012600487ea807b003420080b880370024260805d05de006a00cc5530c1a11e200ac015003200f43fa82670fba2e5c0358b92807b0054024888b003200f45a08860807b0054024888b003200f4000835d168228a403e40638012222c5c0404980921fd40008a2d00b728a41ae404980921fec000835d04d2016a024c0150032012401e40058112001201ec7f90d0a200200cc009002a00643fa8263106200f45438053802e000201ec01900921fd200cc0fb001200f4019860f05ba029c00a805300020d7413486b501ae0b844418ad900c6101c00c811b0d9e16cc18b820d086e180415d82e50add018e0048001007a0b741ae82e1128609a43e88025140d014e0bb803d80120054029803d00020d741348a2904c1014e01e804980022bac1ae403d900a005440087fb000222c41f287bb0e4228a400fc1e30fe1005600f8001002a1fd4423835d15d601dc0874015803e000400a835d00ee007c000801506ba2bac1348a2916fe1f2a00ac7f907c2005414040358426062c0b38060803f007c3fa803d1459007e01a801e803300343e680190f7d00d616e826904c600f43e0805500d9007e01a8015003e0f2c02484a3155e0fac02983e50f9200ac1aa8707115a20dc51482531021014e00a801f006a21b401e8b7e809317cc1f2803d0f9100d600f8035007b03ec1ae8b6700e6014c0c188f2806b007c00a800115ee0fac0188035094e2c0a01ac00d0796029c5ca806d04d2)) (q (ReplayFast.packedGroup 6 0x96441b883908c22aa41c780cd0656088c120800709261a6414940038026048c005888b001201a438089c900221bec3278703137223545c285eb003e10f40028273014e204440984610ad22aa41c780cd0656000c03f8abf001a0d5c09a80e7009a2e1c2998a330d962cea026c9d1119100f60048407161900b6005802c8073009c004889700160364273801f07da001401c802b00c201e42b189d10c36079c5a4403980162ec4005802701e2002412c8a30804f009c00f402d81e2002412c8126803f00b400f8021003100b6567801f803e00640198067003e00240058005014e05c452080b504760af401e81a705122c7c4b2401f807600240058091000a007c01c80d700a1007e00f800b800a00b400540038006057a000c8eb0001012e0b9800080931ebc0004047854a0002022c9fd000100fe4918000807b08d40004037847a0002018c237000100be14d80008027051c000400b8026001401480d70012002c44b401380260014016c001123a0a8a009c0090016038c00580190026009e002802392a6290404c80eb0089004e005800914ca002400580330026225a00cc009112d004e0028019097a004a00cc067155e17cc0048005014e29040d382bd010e04044978541011d004e0c982e913bd002e0098019001617ca00cc001004607740048bec802728a4004801300422fb2009c00900250046035874080130004002872100ad0016002800900222adc05480010006009c004801105a205fc01980a7173200645c484af09ee17cc02d8b93015605cc38087030df610f41378a9b139223544dc87170f7e1f0c230847b0d6626ec1c7832b0232041401640278022002404b826f0115006600280090022009c00c8b98804f011c5c94019956e0b440d0897b1535004600480050032000436880090022001400cc171112d00460048019014205fc01980a7002201245c28ba709ee009c21e805b0e021c0c37d89c911aa26e42408021161a0184091821517b6000c27b86b308c226ec1c780bf08f60cac1108131101200b632f86a302860edc2c140278012004e5fb85f280230064002802900a6008400480330142021c5fb80a7161a220c15b804d176a2072004c0050012004c3bf80a90002001400480130efe0b8401680110c1e056c036822f03d2291c2658315157a17cc1e283df164e0d4a008c00900260044002877f025202342d2401982e20012009c00100ae18d4002400980020014004804b002601f40dd803111b212a42de800111ce2af41e28333007a05e401f83070e25004e00080050066002402581250d2a101c03b80a71626004c00c88d9116213dc034817307ca1c0406988830f7a08840614019800a0154009c0010096002458980050066049434a8407172622c446c80290c1a084c00e85f30e02128c25386ad006229ac00c85530102031c50682d28013004c002c027001200bc44b80370009009e004802f01c6225c1688071004d0016004802f112e29941688005159e038c085826d00dd00be0008009005e054c06e8358805f00240178ab7000a017c4b48ac502820e2c0b786f280bf01d4085826f021901265c28275095e2fc2017c021000200245148005024e096436880f0803f018c07440098012017c00bc02f00010026000805700be00dc00280171586022404283e10011005e00b803700bd005e561800100be01240028115014a007c05d80011482026450d80b5057a08d419981210512123420f84e7002d017e0008049000a291c02f8ae7001e05cc2f9405f8002015c56180050092291c2de8001000a0124523805712a6026450d815d0242107c1d283ad0be61c540b6808301e5003e0078bc904e201ba024c001000a012402f804b02e601f4021405f95d6012602f80490002054c02b88dc80bf0004024815314522372024c0051116012c0868c0301d100ee36880008047000425f8b8b0046245402f4005807601240028021112d0126000803b01260014030800102d20e6201dc2cb0009003e0248271011500160078005057e2b4400080a1156e225c04d83ed007613140a9832f1656084411e86f109ce0a24076811700ca005a01dc09b00e60adc04d803b00e72adc44b800b800201cc264800a8137026c02840a1812e0964051409b80022adc1b1889680a32fdc5f74005801e0014028807105a1023e5b487e480e3000405a81f5148202641f68239046a09ec17b80f717460f7404780d1068e02e41a540518002003c028809704de0774045405180a2003c5148a9b0142003c5148a9b006617cc03a817f047e029c1ef80ab04de1efc3e487c305820a2c230840712ca1cfc09588ef0a8a15043808225083e10ac55a88d502120cdc1ee809b0ffe01c2055c83107ca1f02050c4a7173101d65768840800b003c00280e3001e0014013c00114ca0b44019802700ea2c240e9407594ca28fc013c067014e2fd409688ef04da10843f04005801e0144514800504de02843e3400f801e009c01ac08b04e2013c0244027801e000401a835f0002009c55780da80631f2c12e8812802f029c5e6400f8002003c049800f002e00c4020cac3005a0fac0898b2700ea1c1c1f5861716ca102c13d8ae913e60182007c001002e029c0dd80ab006602b44668695080e084c30b83cb0082044c4d9800f0a6202c4497841f057a037c5b240ad8002) (q (ReplayFast.packedGroup 4 0xbc07f83788017003c0018005002201140054011800e0044000c00100062e642578b888023001c001800f0096001410c8042800f0014008800680170eac55b4007801e000c002800b13da001a005c0150006002c0074015800a003c10c80bd005e000c05380590066101c00a801d0df6233403d8094802b1dc40074013800a00bc001803f006203540994011808a0042003c029000d00460708000801f003c0088001155e0014017888b0006004c00a8617022625040ed809d043500560008aaf00062e4c04f401380022abc002802f1116000c02382d501d6005408f8650802300040018b99094e2a6a004c01105a10006000800300120b4401d80008013000c002804500121dfa008c00500060124012890c801f000c00b4009800a00bc00181b100610006001800900010036001800515ea03d406a844f006d002e24b8ab68013012c2f9400180160024001800105a1002e004800b0006003c573400b8be600240018b930016002400182d08017000c020877e80030014001802f0002035401840098006013a003c0d7156d000e001800700120282003c003001228a40714003800a007c0118009112e00ec01380190042009c00c80330012002c0138039007a01a43808b0d111627240088703137223545c2802d014e00ac03081230006) (ReplayFast.packedGroup 1 0x18035000600043bf80050006000400440058002000c168800100061dfc002802f0019000601d800b000e003c0098000801f003c002801b00ba))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2437993 : (runProg 6 (evenMask 217) (s2437993,get4 s2437993 0) p2437993).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H4 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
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
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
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
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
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
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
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
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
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
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h58 h60 h64 h100 h105 h107 h125 h188
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u92 := (R u28 Z1375 28)
  have u36 := (R u100 Z1799 100)
  have u41 := (R u105 Z2064 105)
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have u106 := (R u121 (R u107 (R u105 Z2093 105) 107) 121)
  have u109 := (R u121 (R u107 (R u105 Z2102 105) 107) 121)
  have u97 := (R u121 (R u107 (R u105 Z2104 105) 107) 121)
  have u73 := (R u121 (R u107 (R u105 Z2106 105) 107) 121)
  have good : Claims4 f s2437993 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z4059,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1178,Z2332,(R Z3261 u125 125)⟩,⟨⟨Z421,Z4160,Z421,Z421⟩,(R (R Z1477 u89 89) u125 125),(R Z2567 u58 58),Z3591⟩,⟨(R u71 Z729 71),(R u28 Z1593 28),Z2771,Z3876⟩,⟨Z952,(R u70 Z1944 70),(R Z2884 u64 64),Z3979⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4081 u109 109),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u57 Z1229 57),Z2385,(R Z3316 u124 124)⟩,⟨(R u28 Z539 28),Z1511,(R (R Z2646 u113 113) u123 123),Z3670⟩,⟨Z789,(R u1 Z1647 1),Z2796,Z3908⟩,⟨Z1037,(R u71 Z1994 71),(R u57 Z2919 57),Z4000⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4101,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u28 Z1324 28),Z2440,Z3376⟩,⟨Z633,Z1538,(R u100 Z2683 100),Z3760⟩,⟨Z863,(R u107 Z1789 107),Z2817,Z3931⟩,⟨(R u70 Z1089 70),(R u100 Z2043 100),(R u57 Z3110 57),Z4019⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4140,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u28 Z1387 28),(R u57 Z2490 57),Z3491⟩,⟨(R u70 Z676 70),Z1567,(R Z2750 u125 125),Z3825⟩,⟨Z911,(R Z1875 u5 5),Z2845,(R Z3957 u106 106)⟩,⟨(R u7 Z1127 7),(R u60 Z2235 60),(R (R Z3205 u122 122) u125 125),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4064,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1196,Z2336,Z3294⟩,⟨⟨Z437,Z4167,Z437,Z437⟩,Z1481,(R Z2590 u113 113),Z3611⟩,⟨Z746,Z1617,Z2782,Z3881⟩,⟨(R Z998 u92 92),(R u70 Z1951 70),Z2894,Z3983⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4085,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1237,Z2396,Z3320⟩,⟨(R Z576 u92 92),Z1518,(R u60 Z2652 60),Z3707⟩,⟨(R u1 Z802 1),Z1693,Z2802,Z3913⟩,⟨(R Z1051 u69 69),(R u71 Z2002 71),(R u57 Z2925 57),Z4004⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z4117 u106 106),(R u70 Z278 70),(R u70 Z278 70)⟩,(R (R (R Z1370 u89 89) u92 92) u123 123),(R Z2459 u64 64),Z3384⟩,⟨(R u6 Z644 6),Z1549,(R u100 Z2692 100),Z3776⟩,⟨Z875,(R u100 Z1837 100),Z2829,Z3943⟩,⟨(R u70 Z1097 70),Z2051,(R u57 Z3117 57),Z4025⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4145,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u60 (R u28 Z1391 28) 60),(R u57 Z2499 57),Z3517⟩,⟨(R u7 Z694 7),Z1572,Z2754,Z3829⟩,⟨Z928,Z1905,Z2850,Z3964⟩,⟨(R u71 Z1142 71),(R (R Z2245 u36 36) u43 43),(R (R Z3209 u122 122) u125 125),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4070,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1204,Z2341,Z3304⟩,⟨(R (R Z469 u73 73) u106 106),Z1491,Z2616,Z3633⟩,⟨Z772,Z1629,Z2786,Z3885⟩,⟨(R Z1003 u92 92),(R u7 Z1967 7),Z2900,Z3988⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z4091 u106 106),(R u6 Z256 6),(R u6 Z256 6)⟩,(R u28 Z1280 28),(R u107 Z2414 107),Z3328⟩,⟨Z580,Z1523,Z2660,Z3732⟩,⟨(R u65 Z821 65),(R Z1716 u36 36),Z2806,(R Z3922 u109 109)⟩,⟨(R u6 Z1063 6),Z2011,(R u60 (R u57 Z3001 57) 60),Z4011⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z4122 u106 106),(R u7 Z286 7),(R u7 Z286 7)⟩,(R (R Z1374 u89 89) u123 123),Z2464,Z3390⟩,⟨(R u6 Z653 6),Z1555,Z2721,Z3786⟩,⟨Z884,(R u100 Z1849 100),Z2836,Z3947⟩,⟨(R u70 Z1103 70),(R (R Z2140 u41 41) u58 58),(R u57 Z3124 57),Z4030⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4149,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u60 (R u28 Z1395 28) 60),(R u57 Z2506 57),Z3546⟩,⟨(R u7 Z706 7),Z1578,Z2759,Z3837⟩,⟨Z935,(R u6 Z1920 6),Z2856,Z3968⟩,⟨(R u71 Z1150 71),(R u100 Z2267 100),(R Z3234 u64 64),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4075,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1213,Z2371,(R Z3311 u124 124)⟩,⟨(R u107 Z510 107),Z1502,(R (R Z2641 u113 113) u123 123),Z3651⟩,⟨Z781,Z1637,Z2791,Z3904⟩,⟨Z1019,(R u7 Z1976 7),Z2908,(R Z3994 u106 106)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4096,(R u6 Z262 6),(R u6 Z262 6)⟩,(R (R (R Z1319 u89 89) u92 92) u122 122),(R u107 Z2425 107),Z3341⟩,⟨(R Z601 u5 5),Z1531,(R u100 Z2676 100),Z3754⟩,⟨Z845,(R (R Z1768 u36 36) u43 43),Z2812,Z3927⟩,⟨(R u6 Z1074 6),(R Z2034 u36 36),(R u57 Z3014 57),Z4015⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z4135 u109 109),(R u71 Z301 71),(R u71 Z301 71)⟩,(R u60 (R u28 Z1382 28) 60),Z2484,Z3446⟩,⟨(R u70 Z668 70),Z1563,Z2729,Z3803⟩,⟨Z894,Z1860,Z2840,Z3951⟩,⟨(R u7 Z1116 7),(R u107 (R u105 Z2209 105) 107),(R (R Z3181 u58 58) u64 64),Z4034⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z4154,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1450,Z2548,Z3564⟩,⟨(R u71 Z721 71),Z1585,Z2765,Z3868⟩,⟨Z945,(R u6 Z1925 6),Z2860,Z3972⟩,⟨(R u71 Z1156 71),(R Z2299 u41 41),Z3257,Z4055⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4061,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1181,Z2333,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z425,Z4161,Z425,Z425⟩,(R Z1478 u125 125),Z2586,Z3596⟩,⟨(R u71 Z732 71),(R u28 Z1598 28),Z2776,Z3877⟩,⟨(R u28 Z956 28),(R u70 Z1947 70),(R Z2885 u64 64),Z3980⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4082,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u57 Z1232 57),Z2386,Z3317⟩,⟨Z554,Z1512,Z2647,Z3689⟩,⟨Z792,(R u1 Z1650 1),Z2797,Z3909⟩,⟨Z1043,(R u71 Z1997 71),(R u57 Z2920 57),Z4001⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R Z4114 u106 106) u109 109),(R u70 Z273 70),(R u70 Z273 70)⟩,(R u28 Z1327 28),Z2446,Z3378⟩,⟨(R u6 Z635 6),Z1541,(R u100 Z2685 100),Z3762⟩,⟨Z866,(R u100 Z1828 100),Z2820,Z3932⟩,⟨(R u70 Z1091 70),Z2045,(R u57 Z3111 57),(R Z4021 u106 106)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4141,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u60 (R u28 Z1388 28) 60),(R u57 Z2493 57),Z3495⟩,⟨(R u70 Z677 70),Z1569,(R (R Z2751 u113 113) u125 125),Z3826⟩,⟨Z919,Z1881,Z2846,(R Z3958 u106 106)⟩,⟨(R u7 Z1129 7),Z2236,(R (R Z3206 u122 122) u125 125),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4066 u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1198,Z2337,Z3298⟩,⟨Z442,Z1485,(R (R Z2591 u113 113) u122 122),Z3613⟩,⟨Z749,Z1622,Z2783,Z3882⟩,⟨(R Z999 u92 92),Z1958,Z2896,Z3984⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4086,(R u100 Z187 100),(R u100 Z187 100)⟩,Z1269,Z2398,Z3323⟩,⟨(R Z577 u92 92),Z1519,Z2654,Z3708⟩,⟨(R u1 Z804 1),Z1701,Z2803,Z3914⟩,⟨(R Z1053 u69 69),(R u71 Z2003 71),(R u57 Z2927 57),Z4006⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z4118 u106 106),(R u70 Z279 70),(R u70 Z279 70)⟩,(R (R (R Z1371 u89 89) u92 92) u123 123),(R Z2460 u64 64),Z3385⟩,⟨(R u6 Z647 6),Z1550,(R Z2695 u124 124),Z3778⟩,⟨Z876,(R u100 Z1846 100),Z2833,Z3944⟩,⟨(R u70 Z1099 70),(R u100 Z2054 100),(R u57 Z3118 57),Z4026⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4146,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u28 Z1392 28),(R u57 Z2502 57),Z3519⟩,⟨(R u7 Z695 7),Z1573,Z2755,Z3830⟩,⟨Z929,(R u6 Z1912 6),Z2853,Z3965⟩,⟨(R u71 Z1144 71),(R u107 (R u100 Z2254 100) 107),Z3211,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4071,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1207,Z2345,Z3305⟩,⟨(R (R Z472 u73 73) u106 106),Z1494,Z2618,Z3641⟩,⟨Z775,(R Z1634 u92 92),Z2787,Z3886⟩,⟨Z1004,(R u7 Z1968 7),Z2901,Z3989⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z4093 u109 109),(R u6 Z257 6),(R u6 Z257 6)⟩,(R Z1294 u58 58),(R u107 Z2415 107),Z3333⟩,⟨Z590,Z1525,(R u60 Z2662 60),Z3733⟩,⟨(R u65 Z824 65),(R u100 Z1731 100),Z2807,Z3924⟩,⟨(R u6 Z1065 6),Z2019,(R u60 (R u57 Z3003 57) 60),Z4012⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z4132 u109 109),(R u7 Z287 7),(R u7 Z287 7)⟩,(R u28 Z1376 28),Z2476,Z3417⟩,⟨(R u70 Z661 70),Z1559,Z2722,Z3787⟩,⟨Z886,(R u100 Z1850 100),Z2837,Z3948⟩,⟨Z1105,(R (R Z2142 u41 41) u58 58),Z3158,Z4031⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z4151,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1428,Z2541,Z3550⟩,⟨(R u71 Z714 71),Z1579,Z2761,Z3854⟩,⟨Z937,(R u6 Z1921 6),Z2857,Z3969⟩,⟨(R u71 Z1152 71),Z2278,Z3245,Z4050⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4076,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u57 Z1220 57),(R (R Z2377 u106 106) u109 109),(R Z3312 u124 124)⟩,⟨(R u107 Z519 107),Z1508,(R (R Z2642 u113 113) u123 123),Z3661⟩,⟨Z784,(R Z1638 u92 92),Z2792,Z3905⟩,⟨(R Z1025 u5 5),(R u7 Z1978 7),Z2909,(R Z3997 u109 109)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4097,(R u6 Z263 6),(R u6 Z263 6)⟩,(R (R Z1320 u89 89) u122 122),(R u107 Z2427 107),Z3372⟩,⟨(R Z602 u5 5),Z1532,Z2677,Z3756⟩,⟨Z849,(R u107 (R u100 Z1777 100) 107),Z2813,Z3928⟩,⟨(R u6 Z1076 6),(R u100 Z2038 100),(R u60 (R u28 Z3072 28) 60),Z4016⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z4136 u109 109),(R u71 Z302 71),(R u71 Z302 71)⟩,(R u60 (R u28 Z1384 28) 60),Z2485,Z3469⟩,⟨(R u70 Z670 70),Z1564,Z2730,Z3806⟩,⟨Z896,Z1866,Z2841,Z3952⟩,⟨(R u7 Z1118 7),(R u107 Z2214 107),(R Z3183 u58 58),Z4035⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4156,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1451,(R Z2562 u58 58),Z3566⟩,⟨(R u71 Z723 71),Z1586,Z2766,Z3873⟩,⟨Z947,(R u70 Z1938 70),(R Z2880 u64 64),Z3975⟩,⟨Z1163,(R Z2301 u41 41),(R (R Z3258 u123 123) u125 125),Z4056⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4062,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1184,Z2334,Z3292⟩,⟨⟨Z431,Z4163,Z431,Z431⟩,(R (R Z1479 u89 89) u125 125),(R (R Z2588 u113 113) u122 122),Z3602⟩,⟨Z735,Z1615,Z2780,Z3878⟩,⟨(R u28 Z962 28),(R u70 Z1949 70),Z2888,Z3981⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4083,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u57 Z1234 57),Z2390,Z3318⟩,⟨Z555,Z1513,Z2648,Z3690⟩,⟨(R u1 Z795 1),(R u1 Z1653 1),Z2800,Z3910⟩,⟨Z1045,(R u71 Z1999 71),(R u57 Z2922 57),Z4002⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z4115 u106 106),(R u70 Z275 70),(R u70 Z275 70)⟩,Z1348,(R Z2456 u64 64),Z3380⟩,⟨(R u6 Z638 6),Z1544,Z2686,Z3763⟩,⟨Z868,(R u100 Z1831 100),Z2823,Z3938⟩,⟨(R u70 Z1093 70),(R u100 Z2048 100),(R u57 Z3112 57),(R Z4023 u109 109)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4142,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u28 Z1389 28),(R u57 Z2496 57),Z3496⟩,⟨(R u70 Z679 70),Z1570,(R (R Z2752 u113 113) u125 125),Z3827⟩,⟨Z925,(R (R (R Z1900 u69 69) u97 97) u109 109),Z2847,(R Z3962 u109 109)⟩,⟨(R u7 Z1130 7),(R u60 Z2239 60),(R (R Z3207 u122 122) u125 125),Z4042⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R Z4068 u109 109),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97)⟩,Z1200,Z2339,Z3299⟩,⟨Z443,Z1488,(R (R Z2592 u113 113) u122 122),Z3620⟩,⟨Z760,Z1623,Z2784,Z3883⟩,⟨(R Z1001 u92 92),(R u7 Z1962 7),Z2898,Z3985⟩⟩,⟨⟨⟨Z188,Z4088,Z188,Z188⟩,(R u28 Z1271 28),(R Z2407 u43 43),Z3325⟩,⟨(R Z578 u92 92),Z1520,(R u60 Z2656 60),Z3710⟩,⟨(R u1 Z806 1),Z1710,Z2804,(R Z3917 u106 106)⟩,⟨(R Z1054 u69 69),(R u71 Z2004 71),(R (R u57 (R Z2929 u41 41) 57) u58 58),Z4007⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z4119 u106 106),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R (R (R Z1372 u89 89) u92 92) u123 123),(R Z2461 u64 64),Z3386⟩,⟨(R u6 Z650 6),Z1552,Z2700,Z3780⟩,⟨Z880,(R u100 Z1847 100),Z2834,Z3945⟩,⟨(R u70 Z1100 70),Z2128,(R u57 Z3122 57),Z4027⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4147,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u60 (R u28 Z1393 28) 60),(R u57 Z2503 57),Z3521⟩,⟨(R u7 Z700 7),Z1575,Z2757,Z3833⟩,⟨Z931,(R u6 Z1914 6),Z2854,Z3966⟩,⟨(R u71 Z1146 71),(R u107 Z2256 107),(R Z3232 u64 64),Z4047⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4072,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1210,Z2348,Z3306⟩,⟨Z506,Z1499,Z2619,Z3642⟩,⟨Z777,(R Z1635 u92 92),Z2788,Z3902⟩,⟨Z1008,(R u7 Z1971 7),Z2906,Z3990⟩⟩,⟨⟨⟨(R u6 Z259 6),Z4094,(R u6 Z259 6),(R u6 Z259 6)⟩,(R (R (R Z1317 u89 89) u92 92) u122 122),Z2416,Z3335⟩,⟨Z596,Z1526,(R u60 Z2665 60),Z3735⟩,⟨(R u65 Z830 65),(R (R Z1744 u97 97) u106 106),Z2808,Z3925⟩,⟨(R u6 Z1067 6),Z2025,(R u57 Z3010 57),Z4013⟩⟩,⟨⟨⟨(R u7 Z295 7),(R Z4133 u109 109),(R u7 Z295 7),(R u7 Z295 7)⟩,(R u60 (R u28 Z1379 28) 60),Z2482,Z3420⟩,⟨(R u70 Z664 70),Z1561,Z2723,Z3789⟩,⟨Z889,(R u100 Z1851 100),Z2838,Z3949⟩,⟨Z1110,(R Z2143 u58 58),(R (R Z3179 u58 58) u64 64),Z4032⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z4152,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1434,Z2544,Z3551⟩,⟨(R u71 Z717 71),Z1581,Z2762,Z3861⟩,⟨Z939,(R u6 Z1923 6),Z2858,Z3970⟩,⟨(R u71 Z1153 71),Z2280,Z3246,(R Z4052 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4077,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u57 Z1223 57),(R (R Z2380 u106 106) u109 109),(R Z3313 u124 124)⟩,⟨(R Z521 u73 73),Z1509,(R Z2643 u113 113),Z3663⟩,⟨Z786,(R Z1639 u92 92),Z2793,Z3906⟩,⟨(R Z1027 u5 5),(R u71 Z1988 71),Z2910,(R Z3998 u109 109)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4098,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R (R Z1321 u92 92) u122 122),Z2435,Z3373⟩,⟨Z609,Z1534,(R u100 Z2679 100),Z3758⟩,⟨Z858,(R u100 Z1778 100),Z2814,Z3929⟩,⟨(R u6 Z1077 6),Z2039,(R (R (R u60 (R Z3073 u58 58) 60) u64 64) u188 188),Z4017⟩⟩,⟨⟨⟨(R u71 Z303 71),(R Z4138 u109 109),(R u71 Z303 71),(R u71 Z303 71)⟩,(R u60 (R u28 Z1385 28) 60),Z2486,Z3472⟩,⟨(R u70 Z673 70),Z1565,(R (R Z2747 u113 113) u125 125),Z3817⟩,⟨Z898,Z1869,Z2843,Z3953⟩,⟨(R u7 Z1124 7),(R (R u107 Z2221 107) u123 123),(R (R Z3184 u58 58) u64 64),(R Z4037 u106 106)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4157,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1453,(R Z2563 u58 58),Z3579⟩,⟨(R u71 Z726 71),Z1587,Z2768,Z3874⟩,⟨Z950,(R u70 Z1940 70),(R Z2881 u64 64),Z3977⟩,⟨Z1172,Z2329,(R (R Z3259 u123 123) u125 125),Z4057⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4063,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1194,Z2335,Z3293⟩,⟨⟨Z434,Z4164,Z434,Z434⟩,(R (R Z1480 u89 89) u125 125),(R (R Z2589 u113 113) u122 122),Z3610⟩,⟨Z739,Z1616,Z2781,Z3880⟩,⟨Z990,(R u70 Z1950 70),Z2889,Z3982⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4084,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u57 Z1235 57),Z2392,Z3319⟩,⟨Z568,Z1514,(R u60 Z2649 60),Z3696⟩,⟨(R u1 Z798 1),(R u1 Z1659 1),Z2801,Z3912⟩,⟨Z1048,(R u71 Z2000 71),(R u57 Z2923 57),Z4003⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z4116 u106 106),(R u70 Z277 70),(R u70 Z277 70)⟩,Z1365,(R Z2458 u64 64),Z3382⟩,⟨(R u6 Z642 6),Z1547,(R u100 Z2689 100),Z3775⟩,⟨Z873,(R u100 Z1832 100),Z2824,Z3942⟩,⟨(R u70 Z1095 70),(R u100 Z2049 100),(R u57 Z3116 57),Z4024⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4143,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u60 (R u28 Z1390 28) 60),(R u57 Z2497 57),Z3501⟩,⟨Z686,Z1571,Z2753,Z3828⟩,⟨Z926,(R (R (R Z1903 u69 69) u97 97) u109 109),Z2849,Z3963⟩,⟨(R u71 Z1139 71),(R u60 Z2242 60),(R Z3208 u125 125),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4069,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1202,Z2340,Z3300⟩,⟨Z459,Z1490,Z2615,Z3632⟩,⟨Z771,Z1628,Z2785,Z3884⟩,⟨(R Z1002 u92 92),(R u7 Z1965 7),Z2899,Z3986⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4089,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1275,(R u107 Z2413 107),Z3327⟩,⟨(R Z579 u92 92),Z1522,(R u60 Z2658 60),Z3713⟩,⟨(R u1 Z811 1),(R Z1715 u36 36),Z2805,(R Z3918 u106 106)⟩,⟨(R u6 Z1060 6),Z2005,(R u60 (R u57 Z3000 57) 60),Z4008⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z4121 u106 106),(R u7 Z285 7),(R u7 Z285 7)⟩,(R (R Z1373 u92 92) u123 123),Z2462,Z3388⟩,⟨(R u6 Z651 6),Z1553,Z2707,Z3784⟩,⟨Z882,(R u100 Z1848 100),Z2835,Z3946⟩,⟨(R u70 Z1102 70),(R (R Z2138 u41 41) u58 58),(R u57 Z3123 57),Z4028⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4148,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u60 (R u28 Z1394 28) 60),(R u57 Z2505 57),Z3524⟩,⟨(R u7 Z701 7),Z1576,Z2758,Z3835⟩,⟨Z933,(R u6 Z1918 6),Z2855,Z3967⟩,⟨(R u71 Z1148 71),(R u107 (R u100 Z2258 100) 107),(R Z3233 u64 64),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4073,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1212,Z2369,Z3310⟩,⟨(R u107 Z507 107),Z1500,Z2627,Z3644⟩,⟨Z778,(R Z1636 u92 92),Z2790,Z3903⟩,⟨Z1013,(R u7 Z1974 7),Z2907,(R Z3993 u106 106)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4095,(R u6 Z261 6),(R u6 Z261 6)⟩,(R (R (R Z1318 u89 89) u92 92) u122 122),Z2418,Z3337⟩,⟨Z599,Z1528,Z2674,Z3737⟩,⟨(R (R Z840 u89 89) u113 113),Z1746,Z2811,Z3926⟩,⟨(R u6 Z1069 6),(R Z2033 u36 36),(R u57 Z3012 57),Z4014⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z4134 u109 109),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u28 Z1380 28),Z2483,Z3443⟩,⟨(R u70 Z667 70),Z1562,Z2724,Z3792⟩,⟨Z892,Z1852,Z2839,Z3950⟩,⟨(R u7 Z1113 7),(R u107 (R u105 Z2198 105) 107),(R (R Z3180 u58 58) u64 64),Z4033⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z4153,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1440,Z2547,Z3559⟩,⟨(R u71 Z720 71),Z1584,Z2764,Z3866⟩,⟨Z942,(R u6 Z1924 6),Z2859,Z3971⟩,⟨(R u71 Z1155 71),(R Z2297 u41 41),Z3247,(R Z4054 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4079 u106 106),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u57 Z1225 57),Z2382,(R Z3315 u124 124)⟩,⟨Z527,Z1510,(R (R Z2644 u113 113) u123 123),Z3666⟩,⟨Z787,(R u1 Z1644 1),Z2794,Z3907⟩,⟨Z1035,(R u71 Z1993 71),Z2911,Z3999⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4100,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1322,Z2437,Z3375⟩,⟨(R (R (R Z628 u69 69) u73 73) u109 109),Z1535,Z2680,Z3759⟩,⟨Z860,(R u107 (R u100 Z1780 100) 107),Z2815,Z3930⟩,⟨(R u70 Z1086 70),(R u100 Z2042 100),(R u57 Z3106 57),Z4018⟩⟩,⟨⟨⟨(R u71 Z308 71),(R Z4139 u109 109),(R u71 Z308 71),(R u71 Z308 71)⟩,(R u28 Z1386 28),Z2487,Z3488⟩,⟨(R u70 Z674 70),Z1566,(R (R Z2748 u113 113) u125 125),Z3823⟩,⟨Z902,(R Z1874 u5 5),Z2844,Z3954⟩,⟨(R u7 Z1126 7),Z2223,Z3199,(R Z4039 u109 109)⟩⟩,⟨⟨⟨(R u1 Z385 1),Z4158,(R u1 Z385 1),(R u1 Z385 1)⟩,(R (R Z1476 u89 89) u125 125),(R Z2565 u58 58),Z3589⟩,⟨(R u71 Z727 71),Z1589,Z2770,Z3875⟩,⟨Z951,(R u70 Z1941 70),(R Z2883 u64 64),Z3978⟩,⟨Z1176,Z2330,(R (R Z3260 u123 123) u125 125),Z4058⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2437993 ok2437993)
