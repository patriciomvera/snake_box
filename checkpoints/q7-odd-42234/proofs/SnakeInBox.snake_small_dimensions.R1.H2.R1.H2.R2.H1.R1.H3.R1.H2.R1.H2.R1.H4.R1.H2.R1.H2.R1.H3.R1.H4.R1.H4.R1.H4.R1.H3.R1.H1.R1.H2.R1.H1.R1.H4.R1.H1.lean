import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s1095567 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 1720445434923434046) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1384489) (lf 12886007872) (lf 1384489) (lf 1384489)) (lf 96718788228421268288241712) (lf 68725718605909)) (node (node (lf 1319057) (lf 3326211) (lf 1319057) (lf 1319057)) (node (lf 12819243183) (lf 100066832859176) (lf 12819243183) (lf 12819243183)) (lf 127007486189767) (lf 123710025212065)) (node (node (lf 119309428007063) (lf 3350935) (lf 119309428007063) (lf 119309428007063)) (node (lf 101717107859607) (lf 15704342612) (lf 101717107859607) (lf 101717107859607)) (lf 14027432133) (lf 66527500509225)) (node (node (lf 14966579351) (lf 3375481) (lf 14966579351) (lf 14966579351)) (lf 35738222026797) (lf 972895731106496662) (lf 131407411994799))) (node (node (node (lf 1122437) (lf 70927023841393) (lf 1122437) (lf 1122437)) (node (lf 6789194545579406164104) (lf 16644104312) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 141300197728433) (lf 1135028616763637916)) (node (node (lf 46731190542357) (lf 3326221) (lf 46731190542357) (lf 46731190542357)) (node (lf 62126769446953) (lf 109963377180726) (lf 62126769446953) (lf 62126769446953)) (lf 99135164195684672269221896) (lf 9445746396616225063072)) (node (node (lf 50031738740763) (lf 3424585) (lf 50031738740763) (lf 50031738740763)) (node (lf 66524816023593) (lf 131956025983066) (lf 66524816023593) (lf 66524816023593)) (lf 16040714443) (lf 136905372803241)) (node (node (lf 8264866511433774596240) (lf 3539327) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 16980123837) (lf 53332287332377) (lf 62129856716849))) (node (node (node (lf 110512261243017) (lf 70926621089857) (lf 110512261243017) (lf 110512261243017)) (node (lf 102816082649251) (lf 1187924) (lf 102816082649251) (lf 102816082649251)) (lf 15235326147) (lf 123710025195727)) (node (node (lf 84022336846697872777953286) (lf 3522841) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 8855301943827363070096) (lf 123157785346106) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 119311039013001) (lf 127558517031076)) (node (node (lf 1286173) (lf 3391835) (lf 1286173) (lf 1286173)) (node (lf 12416524441) (lf 136355146301546) (lf 12416524441) (lf 12416524441)) (lf 132506252353741) (lf 1071985919098699946)) (node (node (lf 11342749859) (lf 12885991488) (lf 11342749859) (lf 11342749859)) (lf 34638576148511) (lf 136904298930329) (lf 9445818464106941382832))) (node (node (node (lf 1302673) (lf 141304224686273) (lf 1302673) (lf 1302673)) (node (lf 11879686315) (lf 17046839422) (lf 11879686315) (lf 11879686315)) (lf 43435608825923) (lf 9371950412022486253726)) (node (node (lf 1253401) (lf 3211569) (lf 1253401) (lf 1253401)) (node (lf 12685090965) (lf 138551351017536) (lf 12685090965) (lf 12685090965)) (lf 120410416439491) (lf 131407143297191)) (node (node (lf 8117414157133615939732) (lf 3506535) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105016045559987) (lf 5704818709) (lf 69826572574799)) (node (node (lf 56628540203047) (lf 16643981317) (lf 56628540203047) (lf 56628540203047)) (lf 105015911309471) (lf 121510733439131) (lf 136904835801273)))) (node (node (node (node (lf 1204359) (lf 1720444884026638398) (lf 1204359) (lf 1204359)) (node (lf 89462576903014139050622984) (lf 1106004) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 96718788228420168508112928) (lf 53332555767837)) (node (node (lf 1812127763) (lf 3482023) (lf 1812127763) (lf 1812127763)) (node (lf 16040452267) (lf 11274977320) (lf 16040452267) (lf 16040452267)) (lf 127008023044291) (lf 141302345490641)) (node (node (lf 6789122479188201341064) (lf 3473729) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 855785096552530070) (lf 17046683732) (lf 855785096552530070) (lf 855785096552530070)) (lf 1695823) (lf 15638257833)) (node (node (lf 35736342749209) (lf 3473785) (lf 35736342749209) (lf 35736342749209)) (lf 11658900736126696652828) (lf 53332287348821) (lf 140203773452463))) (node (node (node (lf 73735) (lf 70927023808609) (lf 73735) (lf 73735)) (node (lf 8560118009301034123400) (lf 17046757502) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 9445602264933595545776) (lf 69825498701915)) (node (node (lf 10537312403) (lf 3260687) (lf 10537312403) (lf 10537312403)) (node (lf 106114751783085) (lf 123157516910646) (lf 106114751783085) (lf 106114751783085)) (lf 114912455614661) (lf 1859747)) (node (node (lf 87421711769747) (lf 3342667) (lf 87421711769747) (lf 87421711769747)) (node (lf 12416639145) (lf 126458870415456) (lf 12416639145) (lf 12416639145)) (lf 8781650092566125297862) (lf 7449960523)) (node (node (lf 2886000675) (lf 1187845) (lf 2886000675) (lf 2886000675)) (lf 16980091037) (lf 66526963769417) (lf 111225898279995991730552880))) (node (node (node (lf 9887797121271134814212) (lf 141304359002353) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 837765199746654370) (lf 15033171985) (lf 837765199746654370) (lf 837765199746654370)) (lf 14161633475) (lf 140202833862863)) (node (node (lf 118207768879251) (lf 3522847) (lf 118207768879251) (lf 118207768879251)) (node (lf 1466515) (lf 136351925076026) (lf 1466515) (lf 1466515)) (lf 8560262142083443769480) (lf 57731273252903)) (node (node (lf 6241394717) (lf 3318163) (lf 6241394717) (lf 6241394717)) (node (lf 136902151184553) (lf 138554572243056) (lf 136902151184553) (lf 136902151184553)) (lf 8855446076609906966672) (lf 8389533773)) (node (node (lf 11611218085) (lf 1089620) (lf 11611218085) (lf 11611218085)) (lf 69823216672799) (lf 1117015867454570648) (lf 1728691))) (node (node (node (lf 1433735) (lf 141303956119745) (lf 1433735) (lf 1433735)) (node (lf 12685025453) (lf 105563317338136) (lf 12685025453) (lf 12685025453)) (lf 56630151028807) (lf 70925010313297)) (node (node (lf 48930482233367) (lf 3473719) (lf 48930482233367) (lf 48930482233367)) (node (lf 103366442500244) (lf 119860189937736) (lf 103366442500244) (lf 103366442500244)) (lf 981897982156300482) (lf 1071984270166769830)) (node (node (lf 6375612447) (lf 3309933) (lf 6375612447) (lf 6375612447)) (lf 103916399648923) (lf 1540282755513507910) (lf 69826438291535)) (node (node (lf 100617059377319) (lf 17046683653) (lf 100617059377319) (lf 100617059377319)) (lf 140200551833775) (lf 120410684874907) (lf 136904768684216)))) (node (node (node (node (lf 1597587) (lf 140203773386943) (lf 1597587) (lf 1597587)) (node (lf 89464347826477860678582280) (lf 15033171975) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 141300197744829) (lf 123709890977949)) (node (node (lf 10403111059) (lf 3178761) (lf 10403111059) (lf 10403111059)) (node (lf 8781505959783715651750) (lf 126455112319016) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 8486466154191170060422) (lf 123709890961569)) (node (node (lf 7969822190145161576584) (lf 3391811) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1515577) (lf 128657222615126) (lf 1515577) (lf 1515577)) (lf 7449731143) (lf 136904835915945)) (node (node (lf 53330676293657) (lf 3219847) (lf 53330676293657) (lf 53330676293657)) (lf 139101174472891) (lf 53332287348809) (lf 9372026984762365821102))) (node (node (node (lf 1122439) (lf 70927023611969) (lf 1122439) (lf 1122439)) (node (lf 58827831894059) (lf 12215001142) (lf 58827831894059) (lf 58827831894059)) (lf 9445602263833815416992) (lf 53332690001951)) (node (node (lf 30238247673875) (lf 3211543) (lf 30238247673875) (lf 30238247673875)) (node (lf 132504104607919) (lf 136351656640566) (lf 132504104607919) (lf 132504104607919)) (lf 128107668906183) (lf 15772442819)) (node (node (lf 120409073885339) (lf 3473749) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115288719513) (lf 138553498501216) (lf 106115288719513) (lf 106115288719513)) (lf 53331750395977) (lf 131407411962059)) (node (node (lf 15235063971) (lf 10201636888) (lf 15235063971) (lf 15235063971)) (lf 35738356244527) (lf 123709622509769) (lf 141303419314385))) (node (node (node (lf 1286277) (lf 141304358969569) (lf 1286277) (lf 1286277)) (node (lf 1053944579064422562) (lf 15704662122) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 46734143692867) (lf 122610245099679)) (node (node (lf 100615985488019) (lf 3375401) (lf 100615985488019) (lf 100615985488019)) (node (lf 12550824099) (lf 12885590080) (lf 12550824099) (lf 12550824099)) (lf 58829979639883) (lf 1612345848116068390)) (node (node (lf 12684861595) (lf 3473761) (lf 12684861595) (lf 12684861595)) (node (lf 1531963) (lf 139654889193596) (lf 1531963) (lf 1531963)) (lf 14430134467) (lf 1957999)) (node (node (lf 1368103) (lf 14630821978) (lf 1368103) (lf 1368103)) (lf 106115691405471) (lf 1558297154291458122) (lf 1024085))) (node (node (node (lf 1695919) (lf 9482770506746634698944) (lf 1695919) (lf 1695919)) (node (lf 3288719399) (lf 119856968712216) (lf 3288719399) (lf 3288719399)) (lf 56630687883331) (lf 106389051217826615441096736)) (node (node (lf 84628054252196339615170568) (lf 3391803) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1499191) (lf 131954818023496) (lf 1499191) (lf 1499191)) (lf 1679437) (lf 62129454243913)) (node (node (lf 86441664369572614550798358) (lf 3408241) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 105015911211163) (lf 119311441748119) (lf 132507192090799)) (node (node (lf 127005338427555) (lf 1187975) (lf 127005338427555) (lf 127005338427555)) (lf 9371810785588751548574) (lf 999920078253801626) (lf 141304224522429)))) (node (node (node (node (lf 73733) (lf 1153061708313116862) (lf 73733) (lf 73733)) (node (lf 128105521160359) (lf 15704580202) (lf 128105521160359) (lf 128105521160359)) (lf 141300197744817) (lf 139103322218653)) (node (node (lf 14161240211) (lf 3195149) (lf 14161240211) (lf 14161240211)) (node (lf 62126769446959) (lf 138549740404776) (lf 62126769446959) (lf 62126769446959)) (lf 44535120453701) (lf 8302034753247350751392)) (node (node (lf 50029859676187) (lf 3227975) (lf 50029859676187) (lf 50029859676187)) (node (lf 31339772715033) (lf 139652339056726) (lf 31339772715033) (lf 31339772715033)) (lf 14966989007) (lf 16712016073)) (node (node (lf 123705863954585) (lf 3408255) (lf 123705863954585) (lf 123705863954585)) (lf 139100906021037) (lf 48934106505241) (lf 8657969263))) (node (node (node (lf 1122313) (lf 70926889525345) (lf 1122313) (lf 1122313)) (node (lf 129204361732267) (lf 12886089792) (lf 129204361732267) (lf 129204361732267)) (lf 1450199766641705027) (lf 69825364451359)) (node (node (lf 47832447000599) (lf 3408153) (lf 47832447000599) (lf 47832447000599)) (node (lf 7084346957107568115856) (lf 109963645616186) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 128107132035269) (lf 15235326117)) (node (node (lf 837756402579759250) (lf 3473751) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 136901614297241) (lf 136354877866086) (lf 136901614297241) (lf 136901614297241)) (lf 132505178595529) (lf 130857656139978)) (node (node (lf 15235113123) (lf 12214902838) (lf 15235113123) (lf 15235113123)) (lf 35738356211743) (lf 119311441666201) (lf 1153054011731804368))) (node (node (node (lf 1679533) (lf 141304224751857) (lf 1679533) (lf 1679533)) (node (lf 401453) (lf 16644186232) (lf 401453) (lf 401453)) (lf 13758931139) (lf 140202699579551)) (node (node (lf 7895918115861830975622) (lf 3506473) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12685041829) (lf 126456722931776) (lf 12685041829) (lf 12685041829)) (lf 120410416455883) (lf 131407277777095)) (node (node (lf 14832378013) (lf 3359079) (lf 14832378013) (lf 14832378013)) (lf 1414164371881812010) (lf 981902380672499858) (lf 62129856929839)) (node (node (lf 56628003282983) (lf 15436128358) (lf 56628003282983) (lf 56628003282983)) (lf 140200686117047) (lf 122610379350227) (lf 13872528070709319761976))) (node (node (node (lf 270353) (lf 3187075) (lf 270353) (lf 270353)) (node (lf 7449468967) (lf 131951596797976) (lf 7449468967) (lf 7449468967)) (lf 113812943986883) (lf 106390194929469984315408416)) (node (node (lf 84122774184073) (lf 3522875) (lf 84122774184073) (lf 84122774184073)) (node (lf 1396146674501730326) (lf 14362001492) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 761933) (lf 57731273269289)) (node (node (lf 10671579287) (lf 3506545) (lf 10671579287) (lf 10671579287)) (lf 855787295844155546) (lf 122609976631447) (lf 140203907735759)) (node (node (lf 8486285992611741450374) (lf 12214919222) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1581121) (lf 53332555817045) (lf 16980345020))))) (node (node (node (node (node (lf 1204357) (lf 1720445434923302974) (lf 1204357) (lf 1204357)) (node (lf 26940786663433) (lf 13422362631) (lf 26940786663433) (lf 26940786663433)) (lf 96718788228421268288241696) (lf 51133398294557)) (node (node (lf 1450129) (lf 3350935) (lf 1450129) (lf 1450129)) (node (lf 16040468655) (lf 102265856147496) (lf 16040468655) (lf 16040468655)) (lf 127008023060679) (lf 123710025179345)) (node (node (lf 88520954912905) (lf 3375425) (lf 88520954912905) (lf 88520954912905)) (node (lf 105015642841239) (lf 16107044948) (lf 105015642841239) (lf 105015642841239)) (lf 14832771277) (lf 16175145191)) (node (node (lf 14966841503) (lf 3408249) (lf 14966841503) (lf 14966841503)) (lf 35738222026781) (lf 999917878962077846) (lf 140203773485263))) (node (node (node (lf 1220741) (lf 70927023841377) (lf 1220741) (lf 1220741)) (node (lf 8560118009301034123428) (lf 16912449543) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 141300197728417) (lf 1135030266232406172)) (node (node (lf 10182728842672787832836) (lf 3162383) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 91880723694654925561987088) (lf 12214501430) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 99135754527523827993837576) (lf 1892579)) (node (node (lf 50031738707987) (lf 3457353) (lf 50031738707987) (lf 50031738707987)) (node (lf 66524816023577) (lf 136354072559706) (lf 66524816023577) (lf 66524816023577)) (lf 14966972615) (lf 136904835670185)) (node (node (lf 8265006124671624773776) (lf 1105925) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 139101174472877) (lf 66526426865737) (lf 7584161873))) (node (node (node (lf 6198790635083801870468) (lf 70926620958785) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 129204361715875) (lf 14362001425) (lf 129204361715875) (lf 129204361715875)) (lf 13624729795) (lf 140202833862875)) (node (node (lf 84023517438318590189256710) (lf 3195163) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1499315) (lf 126456320278586) (lf 1499315) (lf 1499315)) (lf 7969930299079227113608) (lf 15168209060)) (node (node (lf 2214830107) (lf 3440987) (lf 2214830107) (lf 2214830107)) (node (lf 16711622825) (lf 138554169589866) (lf 16711622825) (lf 16711622825)) (lf 132506252353737) (lf 8389533803)) (node (node (lf 11611185315) (lf 13422362629) (lf 11611185315) (lf 11611185315)) (lf 69823216705591) (lf 136903761928345) (lf 1153054011328954544))) (node (node (node (lf 1433745) (lf 141304224555201) (lf 1433745) (lf 1433745)) (node (lf 11611234469) (lf 92369177608216) (lf 11611234469) (lf 11611234469)) (lf 47833655337027) (lf 1843297)) (node (node (lf 18143619768341) (lf 3359031) (lf 18143619768341) (lf 18143619768341)) (node (lf 12416491669) (lf 139650862661696) (lf 12416491669) (lf 12416491669)) (lf 129206509461699) (lf 1071984270166999238)) (node (node (lf 1302559) (lf 3539303) (lf 1302559) (lf 1302559)) (lf 105016045559979) (lf 12544200349672429617172) (lf 69826438324327)) (node (node (lf 88858040197222780681601030) (lf 16644087928) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 140200551866551) (lf 121510733373595) (lf 140754200363224)))) (node (node (node (node (lf 1335431) (lf 141304358887647) (lf 1335431) (lf 1335431)) (node (lf 89464347826477860678582308) (lf 14362001415) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 106115691421881) (lf 105181121517887267174711324)) (node (node (lf 10134659219) (lf 3514795) (lf 10134659219) (lf 10134659219)) (node (lf 12819226791) (lf 117659019165736) (lf 12819226791) (lf 12819226791)) (lf 127008023109831) (lf 141302345490593)) (node (node (lf 7969714099905612644488) (lf 3506497) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 828762948696850582) (lf 119861129461846) (lf 828762948696850582) (lf 828762948696850582)) (lf 5436465223) (lf 136905372803303)) (node (node (lf 53330676293663) (lf 3506553) (lf 53330676293663) (lf 53330676293663)) (lf 12953559227) (lf 48934106603593) (lf 9372026984762366017742))) (node (node (node (lf 188423) (lf 70927023808577) (lf 188423) (lf 188423)) (node (lf 8560118009301034107016) (lf 10201735192) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 9445602264933595545760) (lf 53332690034719)) (node (node (lf 10537345173) (lf 3293455) (lf 10537345173) (lf 10537345173)) (node (lf 132503030849709) (lf 126456051843126) (lf 132503030849709) (lf 132503030849709)) (lf 119310502125765) (lf 15772475619)) (node (node (lf 120407194837147) (lf 3375445) (lf 120407194837147) (lf 120407194837147)) (node (lf 12416639129) (lf 128657893703776) (lf 12416639129) (lf 12416639129)) (lf 1712209) (lf 7449960491)) (node (node (lf 11208532131) (lf 1089553) (lf 11208532131) (lf 11208532131)) (lf 9298023808194401632412) (lf 53332287234073) (lf 141303419363561))) (node (node (node (lf 1286289) (lf 141304359002337) (lf 1286289) (lf 1286289)) (node (lf 1053937981860438178) (lf 15033573472) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 15235375299) (lf 140202833862815)) (node (node (lf 100615985504407) (lf 3211553) (lf 100615985504407) (lf 100615985504407)) (node (lf 12550856883) (lf 138550948364346) (lf 12550856883) (lf 12550856883)) (lf 8560262142083443753096) (lf 61029808136231)) (node (node (lf 4093878293) (lf 3375457) (lf 4093878293) (lf 4093878293)) (node (lf 136902151184537) (lf 139654083887216) (lf 136902151184537) (lf 136902151184537)) (lf 8855446076609906933904) (lf 8389533741)) (node (node (lf 11611218085) (lf 14362001413) (lf 11611218085) (lf 11611218085)) (lf 96114251527134608856825886) (lf 1117015867454455960) (lf 15168323762))) (node (node (node (lf 1695879) (lf 141303419248833) (lf 1695879) (lf 1695879)) (node (lf 12684992677) (lf 109961363914776) (lf 12684992677) (lf 12684992677)) (lf 56630687899719) (lf 53332287299617)) (node (node (lf 48932092846103) (lf 3506487) (lf 48932092846103) (lf 48932092846103)) (node (lf 101167016476820) (lf 123158724870216) (lf 101167016476820) (lf 101167016476820)) (lf 1053955576194228418) (lf 1071983720075411622)) (node (node (lf 2080595991) (lf 3342701) (lf 2080595991) (lf 2080595991)) (lf 103916399583387) (lf 1540282755513507862) (lf 132507192090855)) (node (node (lf 127005338443943) (lf 17046741118) (lf 127005338443943) (lf 127005338443943)) (lf 140200551833759) (lf 999920078253867210) (lf 1153058409375531192)))) (node (node (node (node (lf 1597603) (lf 140754603065566) (lf 1597603) (lf 1597603)) (node (lf 89464347826477860678565896) (lf 15033491552) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 106115691389105) (lf 139103053766861)) (node (node (lf 12013723795) (lf 3211529) (lf 12013723795) (lf 12013723795)) (node (lf 1450033) (lf 128654135607336) (lf 1450033) (lf 1450033)) (lf 8486466157489772093574) (lf 141302345474257)) (node (node (lf 7969822190145161560200) (lf 3260741) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 35737953558569) (lf 131955757547606) (lf 35737953558569) (lf 35737953558569)) (lf 7449862223) (lf 16712081641)) (node (node (lf 87045020344130017658339344) (lf 3416479) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 12685107373) (lf 66526963769431) (lf 9372026984762097385646))) (node (node (node (lf 1237127) (lf 70926889590897) (lf 1237127) (lf 1237127)) (node (lf 58827831861283) (lf 12482723857) (lf 58827831861283) (lf 58827831861283)) (lf 1597507) (lf 69825364451415)) (node (node (lf 47830433718291) (lf 3227927) (lf 47830433718291) (lf 47830433718291)) (node (lf 106114751766697) (lf 138550679928886) (lf 106114751766697) (lf 106114751766697)) (lf 119310502125705) (lf 15772442787)) (node (node (lf 120407194820755) (lf 3359063) (lf 120407194820755) (lf 120407194820755)) (node (lf 136902151184567) (lf 139653010145376) (lf 136902151184567) (lf 136902151184567)) (lf 62128917192781) (lf 131407411962027)) (node (node (lf 11476983971) (lf 11274616837) (lf 11476983971) (lf 11476983971)) (lf 35738356244511) (lf 136904298930391) (lf 141303419314353))) (node (node (node (lf 1417349) (lf 141304358969537) (lf 1417349) (lf 1417349)) (node (lf 1417261) (lf 16107044881) (lf 1417261) (lf 1417261)) (lf 46734412161093) (lf 140202699612367)) (node (node (lf 118209782145171) (lf 3408169) (lf 118209782145171) (lf 118209782145171)) (node (lf 12550824083) (lf 117660629778496) (lf 12550824083) (lf 12550824083)) (lf 58829979607107) (lf 13208364209916567142438)) (node (node (lf 14832345243) (lf 3490145) (lf 14832345243) (lf 14832345243)) (lf 34638710399003) (lf 14430134419) (lf 62129856929895)) (node (node (lf 30239321546787) (lf 15033171973) (lf 30239321546787) (lf 30239321546787)) (lf 140200686117051) (lf 1558297154291458074) (lf 204517485248596))) (node (node (node (lf 927837191354318982) (lf 9482770504547611443392) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 4228259887) (lf 123155503644696) (lf 4228259887) (lf 4228259887)) (lf 56630687948871) (lf 106390194929471084095537184)) (node (node (lf 84628054252200188107210760) (lf 3440955) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 31339772698647) (lf 136352864600136) (lf 31339772698647) (lf 31339772698647)) (lf 630859) (lf 62129454243881)) (node (node (lf 10805829787) (lf 3441009) (lf 10805829787) (lf 10805829787)) (lf 102816351084699) (lf 122610110881991) (lf 140203907735783)) (node (node (lf 127005875298467) (lf 10201653272) (lf 127005875298467) (lf 127005875298467)) (lf 9371810785588751483038) (lf 990912328639266970) (lf 17181941980)))) (node (node (node (node (lf 172037) (lf 140203706269886) (lf 172037) (lf 172037)) (node (lf 128104447402121) (lf 16107044871) (lf 128104447402121) (lf 128104447402121)) (lf 141300197744801) (lf 1135030266232520908)) (node (node (lf 7748434236364146507923) (lf 3244301) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737416605737) (lf 139649252048936) (lf 35737416605737) (lf 35737416605737)) (lf 48933166964805) (lf 9445746397716005191840)) (node (node (lf 50029725442067) (lf 3342663) (lf 50029725442067) (lf 50029725442067)) (node (lf 66524279136297) (lf 123159932829786) (lf 66524279136297) (lf 66524279136297)) (lf 16040730831) (lf 16712016041)) (node (node (lf 106113677893785) (lf 3441023) (lf 106113677893785) (lf 106113677893785)) (lf 139100906021021) (lf 66526426882073) (lf 7584211025))) (node (node (node (lf 40134926082057) (lf 70926889525313) (lf 40134926082057) (lf 40134926082057)) (node (lf 102815948431523) (lf 13422362641) (lf 102815948431523) (lf 102815948431523)) (lf 13356277955) (lf 69825364418639)) (node (node (lf 30238650327059) (lf 3424537) (lf 30238650327059) (lf 30238650327059)) (node (lf 8855234388183685070992) (lf 12482936890) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 128107668906181) (lf 15637979301)) (node (node (lf 981871590655615122) (lf 3490135) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12953526441) (lf 138553901154406) (lf 12953526441) (lf 12953526441)) (lf 132506252353743) (lf 130857656139946)) (node (node (lf 8338730055520019054755) (lf 12482723845) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 69823350956087) (lf 136903762043033) (lf 1153054011731804336))) (node (node (node (lf 918828892453732484) (lf 141304224751841) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 4094009381) (lf 16912449553) (lf 4094009381) (lf 4094009381)) (lf 13758963909) (lf 8265145767599913156766)) (node (node (lf 7896026202252887867526) (lf 3522857) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12685041813) (lf 128655746220096) (lf 12685041813) (lf 12685041813)) (lf 120410282221763) (lf 131407277777063)) (node (node (lf 12684861589) (lf 3408231) (lf 12684861589) (lf 12684861589)) (lf 1414164371881811994) (lf 5973385285) (lf 69826572574823)) (node (node (lf 56628540153895) (lf 15704563818) (lf 56628540153895) (lf 56628540153895)) (lf 140200686117039) (lf 122610379350219) (lf 141303956185305))) (node (node (node (lf 401425) (lf 3195139) (lf 401425) (lf 401425)) (node (lf 7449600047) (lf 136349643374616) (lf 7449600047) (lf 7449600047)) (lf 118210990497987) (lf 123710025212121)) (node (node (lf 119307280507029) (lf 3277117) (lf 119307280507029) (lf 119307280507029)) (node (lf 11437260579666835849238) (lf 14630469716) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 14027432139) (lf 66528037642313)) (node (node (lf 12819095707) (lf 3539313) (lf 12819095707) (lf 12819095707)) (lf 846779546229620890) (lf 122609976533143) (lf 140203907735727)) (node (node (lf 8486322021408760414342) (lf 12482723847) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 35738356162593) (lf 53332555817037) (lf 140754468700348))))) (node (node (node (node (node (lf 1335429) (lf 14093889002892771967038) (lf 1335429) (lf 1335429)) (node (lf 31338833174537) (lf 13422878792) (lf 31338833174537) (lf 31338833174537)) (lf 96718788228421268288176160) (lf 53332555767885)) (node (node (lf 1712273) (lf 3416479) (lf 1712273) (lf 1712273)) (node (lf 11745452199) (lf 105564391079976) (lf 11745452199) (lf 11745452199)) (lf 118211393151171) (lf 141302345490649)) (node (node (lf 119307817394325) (lf 3408193) (lf 119307817394325) (lf 119307817394325)) (node (lf 105015642742935) (lf 16643981396) (lf 105015642742935) (lf 105015642742935)) (lf 14832738501) (lf 16712016103)) (node (node (lf 8191210140627843104918) (lf 3424633) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723839311931) (lf 999917328870719638) (lf 140203773485231))) (node (node (node (lf 1351813) (lf 70927023841345) (lf 1351813) (lf 1351813)) (node (lf 8560081976655523119240) (lf 16912539772) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 141300197695665) (lf 1826911)) (node (node (lf 86321931657363) (lf 3211535) (lf 86321931657363) (lf 86321931657363)) (node (lf 91882494649641645491191824) (lf 117659958689846) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 99135754527527676485877768) (lf 1925347)) (node (node (lf 10404224882845128286226) (lf 3490121) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 66524279021593) (lf 138553095848026) (lf 66524279021593) (lf 66524279021593)) (lf 16040714439) (lf 9150666052579047833768)) (node (node (lf 8265006124671624741008) (lf 1089543) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 139101174472861) (lf 48933972287513) (lf 7583965233))) (node (node (node (lf 7379382255801213173892) (lf 70926084087873) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 129205167055019) (lf 14362484822) (lf 129205167055019) (lf 129205167055019)) (lf 14161600707) (lf 123710025195679)) (node (node (lf 84023517546408279781031942) (lf 3244315) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1532083) (lf 128655343566906) (lf 1532083) (lf 1532083)) (lf 8560226109437932765320) (lf 15570862244)) (node (node (lf 4093878299) (lf 3490139) (lf 4093878299) (lf 4093878299)) (node (lf 16711622809) (lf 139653681234026) (lf 16711622809) (lf 16711622809)) (lf 8265082710607389065360) (lf 7584178253)) (node (node (lf 11611185315) (lf 13422862408) (lf 11611185315) (lf 11611185315)) (lf 69823216705583) (lf 1117015867454570696) (lf 1859795))) (node (node (node (lf 1695889) (lf 141303956250849) (lf 1695889) (lf 1695889)) (node (lf 12684992683) (lf 100065759117336) (lf 12684992683) (lf 12684992683)) (lf 56629748359235) (lf 53332689952801)) (node (node (lf 13745439023113) (lf 3408183) (lf 13745439023113) (lf 13745439023113)) (node (lf 12684927125) (lf 13422461000) (lf 12684927125) (lf 12684927125)) (lf 129207314800843) (lf 1071984270166999206)) (node (node (lf 2214846491) (lf 3391851) (lf 2214846491) (lf 2214846491)) (lf 105016045559963) (lf 1761367) (lf 61030076833871)) (node (node (lf 100616656707747) (lf 16912449541) (lf 100616656707747) (lf 100616656707747)) (lf 140200551866543) (lf 122610245066955) (lf 140754200363192)))) (node (node (node (node (lf 1597575) (lf 141304358887615) (lf 1597575) (lf 1597575)) (node (lf 89464347790445215167578120) (lf 14362402902) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 106115691421873) (lf 123709890977997)) (node (node (lf 10403094675) (lf 3547567) (lf 10403094675) (lf 10403094675)) (node (lf 16040452263) (lf 119858042454056) (lf 16040452263) (lf 16040452263)) (lf 7896134315035445444742) (lf 123709890961617)) (node (node (lf 7969822190145161576596) (lf 3522881) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 855785096552431766) (lf 123159664394326) (lf 855785096552431766) (lf 855785096552431766)) (lf 5302214727) (lf 132506789404873)) (node (node (lf 53328528777241) (lf 3539321) (lf 53328528777241) (lf 53328528777241)) (lf 106115557187757) (lf 66526426882133) (lf 9372026984762366017710))) (node (node (node (lf 319495) (lf 70927023743073) (lf 319495) (lf 319495)) (node (lf 1400875) (lf 11274616849) (lf 1400875) (lf 1400875)) (lf 9445602264933595480224) (lf 53332690001999)) (node (node (lf 702645114753925252) (lf 3326223) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 106114751783081) (lf 128655075131446) (lf 106114751783081) (lf 106114751783081)) (lf 128106595147973) (lf 15504007363)) (node (node (lf 102814874558611) (lf 3391829) (lf 102814874558611) (lf 102814874558611)) (node (lf 16711622839) (lf 131956428636256) (lf 16711622839) (lf 16711622839)) (lf 53331750412361) (lf 7181262891)) (node (node (lf 11476967587) (lf 1187973) (lf 11476967587) (lf 11476967587)) (lf 1564735) (lf 66526963769369) (lf 132507192074417))) (node (node (node (lf 1417361) (lf 141304359002305) (lf 1417361) (lf 1417361)) (node (lf 1053944579064430763) (lf 15435874321) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 8338874188302428700867) (lf 122610245099727)) (node (node (lf 118208171548823) (lf 3277089) (lf 118208171548823) (lf 118208171548823)) (node (lf 12282388643) (lf 139650460008506) (lf 12282388643) (lf 12282388643)) (lf 1663051) (lf 1612349146718330950)) (node (node (lf 10805813403) (lf 3408225) (lf 10805813403) (lf 10805813403)) (node (lf 136901614182553) (lf 138555109113976) (lf 136901614182553) (lf 136901614182553)) (lf 8855446076609772716176) (lf 1639378441197944876)) (node (node (lf 1384613) (lf 14362386518) (lf 1384613) (lf 1384613)) (lf 106115691405495) (lf 1794139) (lf 1024121))) (node (node (node (lf 1433759) (lf 9482770506747171700960) (lf 1433759) (lf 1433759)) (node (lf 846773498580123812) (lf 10201235480) (lf 846773498580123812) (lf 846773498580123812)) (lf 47834057990211) (lf 70925010214945)) (node (node (lf 84628054144109948558278664) (lf 3522871) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 103366039732372) (lf 126457259802696) (lf 103366039732372) (lf 103366039732372)) (lf 1053962173398221003) (lf 1908841)) (node (node (lf 4228112407) (lf 3285391) (lf 4228112407) (lf 4228112407)) (lf 105015911276715) (lf 1540279456911376406) (lf 140203907735787)) (node (node (lf 127005875314855) (lf 1187847) (lf 127005875314855) (lf 127005875314855)) (lf 7084410014100092207262) (lf 8191345281055680184474) (lf 2072701)))) (node (node (node (node (lf 873787397950718084) (lf 140754603065534) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 128104447402149) (lf 15435874311) (lf 128104447402149) (lf 128104447402149)) (lf 106115691389089) (lf 139103053766813)) (node (node (lf 14161207443) (lf 3227913) (lf 14161207443) (lf 14161207443)) (node (lf 35737416622121) (lf 131952670539816) (lf 35737416622121) (lf 35737416622121)) (lf 8486466157489704943750) (lf 141302345441441)) (node (node (lf 1269787) (lf 3342661) (lf 1269787) (lf 1269787)) (node (lf 35737953558553) (lf 136353804124246) (lf 35737953558553) (lf 35737953558553)) (lf 14027448523) (lf 16175145161)) (node (node (lf 87046200935750735069642768) (lf 3359103) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 12685107357) (lf 53332287348761) (lf 9372022478413690945710))) (node (node (node (lf 1368199) (lf 70926889590881) (lf 1368199) (lf 1368199)) (node (lf 10994520702001000833058) (lf 12483436602) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 4765294659) (lf 52232909938719)) (node (node (lf 30238650343447) (lf 3326231) (lf 30238650343447) (lf 30238650343447)) (node (lf 132503030833321) (lf 139650191573046) (lf 132503030833321) (lf 132503030833321)) (lf 128106595147913) (lf 15638225093)) (node (node (lf 120409073901723) (lf 3408215) (lf 120409073901723) (lf 120409073901723)) (node (lf 101717107875993) (lf 128658296356966) (lf 101717107875993) (lf 101717107875993)) (lf 62128917192777) (lf 131407411765419)) (node (node (lf 12013854883) (lf 11275378728) (lf 12013854883) (lf 12013854883)) (lf 69823350956091) (lf 123709622509721) (lf 132506789224625))) (node (node (node (lf 1417373) (lf 141304358904001) (lf 1417373) (lf 1417373)) (node (lf 368683) (lf 16107315312) (lf 368683) (lf 368683)) (lf 11953868503918561476612) (lf 140202699612319)) (node (node (lf 118209782210711) (lf 3424553) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416606373) (lf 119859653066816) (lf 12416606373) (lf 12416606373)) (lf 12175256455500821782594) (lf 1612349146650951718)) (node (node (lf 10805813397) (lf 3514795) (lf 10805813397) (lf 10805813397)) (lf 33539064422427) (lf 14698569923) (lf 69826572574827)) (node (node (lf 56627600613411) (lf 15033475168) (lf 56627600613411) (lf 56627600613411)) (lf 106115691372719) (lf 1558296054712582170) (lf 2039929))) (node (node (node (lf 1187857) (lf 9482761497348356702400) (lf 1187857) (lf 1187857)) (node (lf 7449485359) (lf 126454038577176) (lf 7449485359) (lf 7449485359)) (lf 98531217785703672605851654) (lf 106390194929471084095471648)) (node (node (lf 84628054252200188107194376) (lf 3473723) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1396149973103861798) (lf 138551887888456) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 6241787981) (lf 66527500755017)) (node (node (lf 12819112095) (lf 3457393) (lf 12819112095) (lf 12819112095)) (lf 855787295844221098) (lf 122610110881943) (lf 132507192058063)) (node (node (lf 127005875364007) (lf 11274616839) (lf 127005875364007) (lf 127005875364007)) (lf 9371810785588483047582) (lf 999919527894007962) (lf 17181941948)))) (node (node (node (node (lf 303109) (lf 2105473) (lf 303109) (lf 303109)) (node (lf 128104447385737) (lf 16107233392) (lf 128104447385737) (lf 128104447385737)) (lf 106115557171361) (lf 1008927827197264028)) (node (node (lf 1220629) (lf 3260685) (lf 1220629) (lf 1220629)) (node (lf 62125695672361) (lf 102266795671606) (lf 62125695672361) (lf 62125695672361)) (lf 40136939708425) (lf 9445746397716005126304)) (node (node (lf 50031738724379) (lf 3375433) (lf 50031738724379) (lf 50031738724379)) (node (lf 66524279136281) (lf 126458467762266) (lf 66524279136281) (lf 66524279136281)) (lf 13893198023) (lf 15638012073)) (node (node (lf 123708011454617) (lf 3473791) (lf 123708011454617) (lf 123708011454617)) (lf 12953559213) (lf 53332287332425) (lf 7584210993))) (node (node (node (lf 79790579942186610048679940) (lf 70926889394241) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 129204227498147) (lf 13422960712) (lf 129204227498147) (lf 129204227498147)) (lf 13624713411) (lf 69825364418591)) (node (node (lf 47832446984211) (lf 3473689) (lf 47832446984211) (lf 47832446984211)) (node (lf 8855301943827497320592) (lf 117660227125306) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 119310502109321) (lf 15571108036)) (node (node (lf 981886983952629915) (lf 3539287) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12953526425) (lf 139653412798566) (lf 12953526425) (lf 12953526425)) (lf 123709085556937) (lf 130857655943338)) (node (node (lf 1351717) (lf 12483338298) (lf 1351717) (lf 1351717)) (lf 69823350956063) (lf 136904298930377) (lf 1085498367650955440))) (node (node (node (lf 647215) (lf 141304224751809) (lf 647215) (lf 647215)) (node (lf 368677) (lf 16912621692) (lf 368677) (lf 368677)) (lf 918844288368394372) (lf 9371954918371161129118)) (node (node (lf 7896026205551489900678) (lf 3309867) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12013838485) (lf 131954281152576) (lf 12013838485) (lf 12013838485)) (lf 129206375243971) (lf 128108608413863)) (node (node (lf 14832345237) (lf 3424615) (lf 14832345237) (lf 14832345237)) (lf 1414163272302936090) (lf 51132995510293) (lf 62129856897103)) (node (node (lf 56628003266595) (lf 16107044869) (lf 56628003266595) (lf 56628003266595)) (lf 140200686117023) (lf 122610379350171) (lf 141303956185273))) (node (node (node (lf 663569) (lf 3219847) (lf 663569) (lf 663569)) (node (lf 11879702699) (lf 138548666662936) (lf 11879702699) (lf 11879702699)) (lf 127007083520195) (lf 123710025212113)) (node (node (lf 101715631349911) (lf 3309885) (lf 101715631349911) (lf 101715631349911)) (node (lf 105015777091751) (lf 15033172052) (lf 105015777091751) (lf 105015777091751)) (lf 13758980293) (lf 66528037642281)) (node (node (lf 14966579355) (lf 3277173) (lf 14966579355) (lf 14966579355)) (lf 855786745484361882) (lf 999917878962176198) (lf 140203773485287)) (node (node (lf 8486322024707362447494) (lf 12483354682) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 70922862567473) (lf 68725987057755) (lf 2089087))))) (node (node (node (node (node (lf 1597573) (lf 14093889002892771967038) (lf 1597573) (lf 1597573)) (node (lf 57727649128457) (lf 688135) (lf 57727649128457) (lf 57727649128457)) (lf 96718788228421268019740704) (lf 68725987057749)) (node (node (lf 1204243) (lf 3449251) (lf 1204243) (lf 1204243)) (node (lf 12819226795) (lf 109962437656616) (lf 12819226795) (lf 12819226795)) (lf 127007486173379) (lf 123710025179297)) (node (node (lf 119307280490633) (lf 3440961) (lf 119307280490633) (lf 119307280490633)) (node (lf 855785096552530086) (lf 16912449620) (lf 855785096552530086) (lf 855785096552530086)) (lf 990906280989769924) (lf 15638257865)) (node (node (lf 1318945) (lf 3449251) (lf 1318945) (lf 1318945)) (lf 11658900734477227884572) (lf 1777753) (lf 140203773452495))) (node (node (node (lf 1613957) (lf 70927023808625) (lf 1613957) (lf 1613957)) (node (lf 8560118005452542083208) (lf 17046683655) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 7121298999747529801888) (lf 53332690034775)) (node (node (lf 10268876947) (lf 3244303) (lf 10268876947) (lf 10268876947)) (node (lf 97318524526761) (lf 119858981978166) (lf 97318524526761) (lf 97318524526761)) (lf 99135754527527676485861384) (lf 1859779)) (node (node (lf 10404368998033204142098) (lf 3195211) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12953526455) (lf 139652607492186) (lf 12953526455) (lf 12953526455)) (lf 16040845519) (lf 1925227)) (node (node (lf 8265006124671490523280) (lf 1106053) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 16980091053) (lf 66526426865689) (lf 62129454063665))) (node (node (node (lf 7379454313395251101828) (lf 141304359002361) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 129205167022243) (lf 14630920282) (lf 129205167022243) (lf 129205167022243)) (lf 15235342531) (lf 140202833862871)) (node (node (lf 100615582834835) (lf 3440927) (lf 100615582834835) (lf 100615582834835)) (node (lf 1466531) (lf 131953878499386) (lf 1466531) (lf 1466531)) (lf 8560262138234951729288) (lf 1892455)) (node (node (lf 4093911069) (lf 3342685) (lf 4093911069) (lf 4093911069)) (node (lf 106115288604825) (lf 136355548954736) (lf 106115288604825) (lf 106115288604825)) (lf 8855378520966094717072) (lf 7584178221)) (node (node (lf 1351843) (lf 688133) (lf 1351843) (lf 1351843)) (lf 69823216705567) (lf 1008925627905540248) (lf 1859763))) (node (node (node (lf 1302663) (lf 141303956250817) (lf 1302663) (lf 1302663)) (node (lf 11879686309) (lf 102264782405656) (lf 11879686309) (lf 11879686309)) (lf 47834058006599) (lf 70925010329633)) (node (node (lf 31338296188951) (lf 3424567) (lf 31338296188951) (lf 31338296188951)) (node (lf 103366442500260) (lf 117661166649416) (lf 103366442500260) (lf 103366442500260)) (lf 129207314768067) (lf 1044962122311188646)) (node (node (lf 2214846487) (lf 3178861) (lf 2214846487) (lf 2214846487)) (lf 103916399648939) (lf 52232775720983) (lf 61030076833839)) (node (node (lf 127004935774371) (lf 16912523388) (lf 127004935774371) (lf 127004935774371)) (lf 140200551866527) (lf 122610245066907) (lf 140754200232120)))) (node (node (node (node (lf 1335443) (lf 141304358756543) (lf 1335443) (lf 1335443)) (node (lf 89464347826474012186542088) (lf 14630838362) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 106115691421857) (lf 139103322218715)) (node (node (lf 14161191059) (lf 3383707) (lf 14161191059) (lf 14161191059)) (node (lf 16040583343) (lf 123156577386536) (lf 16040583343) (lf 16040583343)) (lf 8486430125394151096454) (lf 141302345474265)) (node (node (lf 7969822186296669536392) (lf 3547567) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 855784546461073558) (lf 126458199326806) (lf 855784546461073558) (lf 855784546461073558)) (lf 6375989319) (lf 136904835915977)) (node (node (lf 53330676293661) (lf 3187075) (lf 53330676293661) (lf 53330676293661)) (lf 106115557187741) (lf 48934106603545) (lf 8855513644349823500462))) (node (node (node (lf 581639) (lf 70927023743041) (lf 581639) (lf 581639)) (node (lf 58827831877675) (lf 11275477032) (lf 58827831877675) (lf 58827831877675)) (lf 9445602264933327044768) (lf 69825498701911)) (node (node (lf 1237015) (lf 3195157) (lf 1237015) (lf 1237015)) (node (lf 132503030849705) (lf 131953610063926) (lf 132503030849705) (lf 132503030849705)) (lf 128107132035271) (lf 15504007331)) (node (node (lf 120407060603027) (lf 3424597) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115288719529) (lf 136354475212896) (lf 106115288719529) (lf 106115288719529)) (lf 62128917192783) (lf 1630363545428901930)) (node (node (lf 12013838499) (lf 10200743941) (lf 12013838499) (lf 12013838499)) (lf 35738356244535) (lf 66526426767385) (lf 141303419363537))) (node (node (node (lf 1679505) (lf 141304358969585) (lf 1679505) (lf 1679505)) (node (lf 1053944578930204834) (lf 15436226662) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 1613893) (lf 140202699612375)) (node (node (lf 118209782161559) (lf 3162407) (lf 118209782161559) (lf 118209782161559)) (node (lf 12282388627) (lf 109964048269376) (lf 12282388627) (lf 12282388627)) (lf 58829979623499) (lf 1612349146718330918)) (node (node (lf 10537361557) (lf 3440993) (lf 10537361557) (lf 10537361557)) (node (lf 9150449853405433495704) (lf 139654620758136) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 14698602707) (lf 1639378441600598060)) (node (node (lf 1417381) (lf 14630469637) (lf 1417381) (lf 1417381)) (lf 106115691405487) (lf 51133398212635) (lf 991317))) (node (node (node (lf 1695903) (lf 9482770506747171569856) (lf 1695903) (lf 1695903)) (node (lf 1433647) (lf 117657945423896) (lf 1433647) (lf 1433647)) (lf 56630151012419) (lf 106390194929471084095537232)) (node (node (lf 84628054252200188107210772) (lf 3359035) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 103366442385556) (lf 128656283091016) (lf 103366442385556) (lf 103366442385556)) (lf 1053962173263995074) (lf 66528037642343)) (node (node (lf 6375596055) (lf 3375473) (lf 6375596055) (lf 6375596055)) (lf 105015911276699) (lf 12617996333166656798742) (lf 132507192090831)) (node (node (lf 100617059360931) (lf 1105937) (lf 100617059360931) (lf 100617059360931)) (lf 9371810785588751548590) (lf 999920078253867162) (lf 1024061)))) (node (node (node (node (lf 1089541) (lf 140754602934462) (lf 1089541) (lf 1089541)) (node (lf 128104984289447) (lf 15436144742) (lf 128104984289447) (lf 128104984289447)) (lf 141300197744825) (lf 139103322218701)) (node (node (lf 12013756563) (lf 3178765) (lf 12013756563) (lf 12013756563)) (node (lf 62125695688745) (lf 136350717116456) (lf 62125695688745) (lf 62125695688745)) (lf 1646665) (lf 9445746397716005191888)) (node (node (lf 32437673631771) (lf 3211591) (lf 32437673631771) (lf 32437673631771)) (node (lf 66524816023607) (lf 138552827412566) (lf 66524816023607) (lf 66524816023607)) (lf 14027448519) (lf 16175145129)) (node (node (lf 123705863954589) (lf 3383707) (lf 123705863954589) (lf 123705863954589)) (lf 16980091067) (lf 66526426882121) (lf 1974385))) (node (node (node (lf 1630343) (lf 70926889590849) (lf 1630343) (lf 1630343)) (node (lf 102816082665643) (lf 12885426193) (lf 102816082665643) (lf 102816082665643)) (lf 5033746499) (lf 69825364451407)) (node (node (lf 47830836387863) (lf 3375385) (lf 47830836387863) (lf 47830836387863)) (node (lf 132504104607917) (lf 105565599039546) (lf 132504104607917) (lf 132504104607917)) (lf 119311039013061) (lf 15638225061)) (node (node (lf 120409073868947) (lf 3424599) (lf 120409073868947) (lf 120409073868947)) (node (lf 136901614297257) (lf 131956831289446) (lf 136901614297257) (lf 136901614297257)) (lf 123709085573325) (lf 129207851638955)) (node (node (lf 12013887651) (lf 12214255621) (lf 12013887651) (lf 12013887651)) (lf 35738356211759) (lf 136903762043081) (lf 141303419117745))) (node (node (node (lf 1679517) (lf 141304358772929) (lf 1679517) (lf 1679517)) (node (lf 3288703013) (lf 16643981329) (lf 3288703013) (lf 3288703013)) (lf 13490495683) (lf 140202699579599)) (node (node (lf 6715326495144419672198) (lf 3457321) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12416606357) (lf 123158187999296) (lf 12416606357) (lf 12416606357)) (lf 113813212455107) (lf 128108608643271)) (node (node (lf 12684894365) (lf 3539297) (lf 12684894365) (lf 12684894365)) (lf 11584834534455803985946) (lf 14698569875) (lf 62129856929871)) (node (node (lf 30239724216359) (lf 15435874309) (lf 30239724216359) (lf 30239724216359)) (lf 106115691372703) (lf 1558297154224209946) (lf 8121032793))) (node (node (node (lf 139273) (lf 3162371) (lf 139273) (lf 139273)) (node (lf 3154468903) (lf 128653061865496) (lf 3154468903) (lf 3154468903)) (lf 98531217821735768159698950) (lf 106390194929471083827036192)) (node (node (lf 88520954929301) (lf 3506491) (lf 88520954929301) (lf 88520954929301)) (node (lf 1396149973103861782) (lf 139651399532616) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 663629) (lf 66527500754985)) (node (node (lf 14966595743) (lf 3482023) (lf 14966595743) (lf 14966595743)) (lf 855787295844221082) (lf 119311441649815) (lf 132507192058031)) (node (node (lf 6715398561535624495238) (lf 11275395112) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 9371806279240076607646) (lf 1810525) (lf 140754468700348)))) (node (node (node (node (lf 565253) (lf 70927023841401) (lf 565253) (lf 565253)) (node (lf 128105521225897) (lf 16643981319) (lf 128105521225897) (lf 128105521225897)) (lf 141300197728441) (lf 1135030266232520860)) (node (node (lf 46730922074131) (lf 3293453) (lf 46730922074131) (lf 46730922074131)) (node (lf 62126769446957) (lf 105565330604086) (lf 62126769446957) (lf 62126769446957)) (lf 99135754527527676485877828) (lf 9445746397715736690848)) (node (node (lf 32437673615379) (lf 3408201) (lf 32437673615379) (lf 32437673615379)) (node (lf 35737953443865) (lf 128657491050586) (lf 35737953443865) (lf 35737953443865)) (lf 14966972619) (lf 136905372803273)) (node (node (lf 7084274890716363292816) (lf 3506559) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 12953559197) (lf 66526963769429) (lf 70926084202577))) (node (node (node (lf 79791760533807327459983364) (lf 70926621089889) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 129205167038635) (lf 688145) (lf 129205167038635) (lf 129205167038635)) (lf 14161584323) (lf 123710025195735)) (node (node (lf 47832447049751) (lf 3490073) (lf 47832447049751) (lf 47832447049751)) (node (lf 8855301943827497287824) (lf 119859250413626) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 128106595131529) (lf 15571108004)) (node (node (lf 981886983952621714) (lf 3359067) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 16711688377) (lf 131957099724906) (lf 16711688377) (lf 16711688377)) (lf 132505178579145) (lf 129207784521898)) (node (node (lf 11342749859) (lf 12885426181) (lf 11342749859) (lf 11342749859)) (lf 34638576148527) (lf 123709622395033) (lf 1153054011731607728))) (node (node (node (lf 9961593105864873607174) (lf 141304224686305) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 499757) (lf 17046683665) (lf 499757) (lf 499757)) (lf 1630279) (lf 9371954918370892693662)) (node (node (lf 7896026205551422750854) (lf 3178801) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12685090981) (lf 136352327729216) (lf 12685090981) (lf 12685090981)) (lf 129207314784459) (lf 131407143526599)) (node (node (lf 14832607389) (lf 3457383) (lf 14832607389) (lf 14832607389)) (lf 1414164371814563866) (lf 6241820693) (lf 62129856897071)) (node (node (lf 56628540137507) (lf 16107217008) (lf 56628540137507) (lf 56628540137507)) (lf 105015911309487) (lf 121510733439179) (lf 141303956054201))) (node (node (node (lf 1187977) (lf 3227907) (lf 1187977) (lf 1187977)) (node (lf 11879702695) (lf 139648178307096) (lf 11879702695) (lf 11879702695)) (lf 118211393167559) (lf 141302345490653)) (node (node (lf 119307280507017) (lf 3277119) (lf 119307280507017) (lf 119307280507017)) (node (lf 105015777091735) (lf 15435874388) (lf 105015777091735) (lf 105015777091735)) (lf 14832738507) (lf 62129453998121)) (node (node (lf 12819095703) (lf 3252619) (lf 12819095703) (lf 12819095703)) (lf 1548349) (lf 999917878962176150) (lf 131407411994831)) (node (node (lf 8486322024707295297670) (lf 12885426183) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 96716463925156082222497824) (lf 53332555816989) (lf 1720445434923434078))))))
set_option maxRecDepth 524288 in
private def p1095567 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x223c4818c9b080d333e3c38812999b120c3714ccb875a3182664c7ff198f30344a54c25902a309440b4cc5851601ca661c92f0cf23306443894e997f1c2c3f14c6d803a0064376872318d9324600f80190dda3244253853513b932f631f857e99770cfc3f34cb18b0e32c265cc71b0fc932de1d087fa996b2e0c46848bf92aa22fa61bc01b003203d461b88b69967271c2d385a113a621a44f04cb1938e16842d289d31386191c6544caf8fc61c7c3878ca513ba275c656c75b100132064f489c70b423202634c20f0542235c63484069917322c4f04cab8e3e1f8a624c81d1892200c4eb86251953120c2c14ca78ec61b52652c99b110e239c17a4ca391c632864cb89029927161c3f18c93193f270c2d289c6992707445e88c92993b221c4c24c9b8542323a64ccc8b13c221444e98c978b42271a64ac985130e241a648c70b0e4232444eb4c9393ae1c8c648c1db1365323e4d98c8d8e46305a645c5a7138d322617a89b68a27200c2898800990f17dc2f74c8586fe1fd2641c3bb05e932064e988c38c8e205a452c2c506ed049e314805f024e22944c888c298ff0b2c1c8837698fb1c844ee4215866621743f289a907420b0c5ed82e7086208541338713057531ee124873a98f3223c4ca880298ef0b7c35f4c75872e0dda639c2cb061131c619687e698df268c00b82c317b60cb414587e50e0a1c6c0fc800f03560b9c17583a901592fbe42d8bee98db083c4d94c6b91ae1004634c8891211319e25189b308d607b44eb4c65839a1c7435f4c6393122e8c3674c6185860cb41844c5f9112235a62ec84b0fe5316e32684e50be9316642e8c5787221fd262ac84d0fe9314e3888c5186921f92627c6a30e0a1b8a620c5b3185321a43f14c1990ba2fbe4f2879b8fa2271a333c01d00320bd4471888f11a2199c4d98bef041d199e17a88e91112257c471888f123a007c00c8c290d9e30644df83490cce1c8c39089c313ba1e6c2534c198e3630625b7c33716dd300e6208c02985b0ccc42983d906120c343e481f51859313619989a3002e0b0c5ed8c390516312e0fc800f03560b9c175839f01592ece5d989949807061c4d184af13a606444df833310a60f64184830d085e0b3413f81f8895f16cc42886470d3e15fc2c185510a2e1f8c257848e96df07b4388830b180612245b74c49903a2194400875b13b9310619b8187134631044e98191137e214c1ec830d085e085c3f24c478e0a1fa2622c85317f52fbe37686f30df227744e185b70fc621944338bee98871bb437986f913ba270c42785b70fc531062d988510c8e1a7c2bf85830a2e15443f18723091d30fe16187ca987b20a461dc629100530e61618327061130de44788e305e930d6328858498670e5c3fa4c318d4630be0e686be985b26a44d18c2d0cae19640394c2d9352268c2c2848b0dc201cc1ee881898571c5c35f4bd78b662f5a614c6ed183226fc1a487e50fd2219c2db89dd0de2270a613c64f102d309632c877b00e5308e1d1805a98430b0c194830a983f216c3f34c1d932624b2333c01f00321fa43f285b30b6e214c43389d3138627a44ee85350eb6129c3338c1b981a247260cc19113a616cc60bc3430fd1305619d8c13839a088a608c8270eb61f644008c0f930230364cb89949817268c00b81cd05ce1f1c16482c70d82115c00a4c098f8e0b9a603c64f0b0930164c487d89807268c00b8c01859e0b3400a4bff97b626da5fec3330fc92fee19f87e491df223c4774bf9909a1fca5fbc3330fcd2fd644588d897e71c143f149258946222e445892497e311cc2b485130d992fbe4df819113a52fb64048beb926e261c4cd4be9867e219c3f246679002202440e86670fc616cc4e9491992fe24625f3c9c308d6128a5f2c76310012f8e42f87f297c3117c3664bdf93c21f3c4e34bdd874210c25edc2c3065a0c2a5ecc70b17af21943f14bd5909a2f4e1d087f497a3120c38785b70dce1f142c04bcf932e25625e6c50500b52f2e42885c10fcd2f2627f87f2978714945e14bc78f1214940394bc5848e1d025e1c28f00e52f064278812977f1abc00a4bbd84820df25ddc75316512ee63678bb784162ed64ac8bb3932e23425d8c7c906d217ba5d7c23706f12eb635487ca97571de44248812975302fc05e8b78974f0bd43678ba591d22e8e4bb895e97430f9c32c881a973f04dc2f74b9d88be14a25cdc0b905ed2e660ed82f4972f155c2aa8014972b184c02d4b9385a20b4c00a48cb908e205a44cc049032a22644c888ca972322945c7c04910fb21f444c4b8d8ea61b3a43bc87700012e2e35884e70e7d2e2635886b300292e1e000804910ee263c44b4b8593022e0e4cb88e297030b141c5837696df1f1c5b74b7f878620025bec4830af911e623c8b7b89c211325bcc1df03c22dde000805f10f626444524b75914a017a5b9c441087a1ce25b8c5510aa600525b7c1ed0dcd2db60de86c296d71f3c57e4b6596ca2da63e78ad096cb2d9455783170fb22d9e3e78b5e96cb2d9418b87cf15452d963ec8b638dde2d763e78afe96b32d645ae81cd153e2d861908a8096bf2bfc3778b0296bb2d6418d8317039a2a125adcb5b161a16a45734b5b8b26165c5754b5986220b9a5aacb5516af2d5c57c859315f92d5e2cf858d16192d565828b150b122cba5a9c023011a053c09c806100b5) (ReplayFast.packedGroup 6 0x1f6c40e879b13ca216442389dd13d21d6c3178c9b0cda26544cd89c3111e221c481894b12ba19dc36787a7080a0dfc605492586221fa4376881d1346007c00c8c6117b60b0c1d6828b124a26cc18f89bf10d2214c433841113a627a44ee82e7193606ac4ca81f9111e1c3c48e8c8e924b1bb400f8019191a1c444e1892513ad273e4ac89971239199e07580b9136e02bc074866701c2271c6378c6891af235c4918c668ccf199c45ecbef13a5199e4db866703223062333c81d0036006407a88b7111e265433389bf10a627a46658c9a8ccf006400d80f51176221c48388b7111e2654630881d075a100c64d89e9108e0f8c4f28385137519962a78cbc81d7272c07480af01d6039c33283110fca1bb45b789bf139e16dc4e189c70b66274c070801f0036006445e8563125a221448f84a70a6a2774390870b0ccd2dbe188831f197226ca4e7c3110fcd199633285b30b6e274c4e389c316de26fc18a89cf199626da5b7c81d003e006c42e88671805273e33285b313a6271c2db89c3183627a418a831f136e26cc5b789cf13ad306e40e801f0036211c4278c0393ca2774303853516e3330c2b149cf903a19b44ee885918d119b600f80190a6a1bc43ad8c1b094d199640e801f003619944df886910ba214c4e989e513d2271c3038563125a22144a686730c4a18a4621466793660c6462689b68ccb26a44d18017062a0c7c4db89b318c22f6c0f481e516e216042bf8523030601ca075c9cb01d202bc00f801b003203ac33385b30b6e274c4e389c30cca0eb433689bf032219a407a8c2713d119b6469892d110a19b464c48d3803e006c2b185f70c0e1fcc4f24669875a327a332c5b71386271c2d989d30cca27a433489bf003e006c61b88bd0ac624b4442866d136e30b4601466d97f6007648f88d3003e007400c86ed1922083c25389b30a6a31f2332c5b313a6271c2db89c30cd226fc00f801b0032199461b88bd0cda158c4968885123e129c3768bfa8ccb16cc4e989c70b6e270c33489bf003e006c00c8c37117a158c495892d111e22144ca891f1006189433286290942273c22f854f0b0930de00f801b003203d445c8885125a158c45ec5f70c0e32dc4f24669803e006c00c8191195e03d441888b9117a27a44428889125a248c2b185f90cd2273c250854f0c9e324a333c0eb0cce32ec4df466781d6272c07480af003e006c00c89c70cce0eb465889e9186e274c0c880f5184f22e4442892d0ac617e461389ce996303a44e580eb0cce0eec63889b6986f26a44d186470b061f8c40b881317861b640ba84ae8ccf1f9c3f1832d06861c144db89b313ae076c3338c36995f007c00d8019032203d445c88bb110a221c49689070ac6100c2fb860706fe1fdc4f240eb983203a400f801b003203ac4f48851108e274c4f2819101ea22e4442892d138e181c2b140eb81d60eb40578c9f8776326663089b6992f1da43ff40eb81d6306660c89be81d720744e580e9015e007c00d801901d616cc2db89d3138e270c0c880f5117222ec45e8885110e2224496894f1246158c30385f913ca273c42c854f13ba14d433b84a10c4a324e22f858481d72074074801f0036006407589e910a2213c4e989dd032203d445d88bd110e22244838923080e0a844d98c17191a1bb4647c9c3191714d425340eb939603a405789c7103a03ac640c9d310b631a63e889e48acf0cb43f440eb803e006c00c819101ea22dc45c888f110a265449685630bf2273c2a7857f0c4a200a074c0e90ace03aa5dac13706f9236e46d898c81d703ac64548db841e083644688da81d7161c07589bf196632ea075c20d136e03ac5da48d5930e23525dac58718e103ae10689b7139603ac07480af19962ed2621ccdf0afd2ed66218bb49893060c14583f298870b0c5ed832d0b0e1fa437681d1103a268c00e8019002e338c4d9820f11a223544478887132a241c40184030c4a0dfc2bf82e703562dc2106c9cb188608341d683bb190108362c380af189227a46498cb113ae271c2d085a513a6270c3f186470e3e1c8c2c189dd1366117c1064c498b0e1f8c624882f13ba1c7c64f4c4981d602bc6498587195e327a621c9cb01d603a40578c4907762ed664c89e8841b007400c8c43054208345da86d0989320742c38c4913d232c4428884f13ae274c4ee85ab1386323c00e80191886076c6344c49903a161c00e801919c626cc64b89d310ca277415084071206241c4478887132a235462482130dfe270a671c58719c31c6c60b4cdf8a9e273a66ec3a105cd336e1ec8c3898970c4400f8019063e26cc5ed81ed0fca275c376872313862496625846b124a258266cc4bd0d89335e3ad86cc98a7279410a83a10d221fea625c6ed03a207b439189d713862f9e23586d08f4b0c44070891d11a2007c00e801905862f6c63081d107aa1f943768be71366083462589d70e1e1c2c4e189dd0f4a129a625c9a3002e1b1c6254be78dda007c00c8c530e462f9c4eb4c1b98362002669c62f10062654447894b19a5335638c87e899a719cc30389c698e711ac2b44c6d879a31ca633c01f003a00645ed832d03a21f943768c6d041e319c4e14cd185960f8c1bb4c6f98de318264dc62f1005159e05c89b7015e161c2cd85950b32159c07589e113a6270c6388ccb103a21a44328851137e27744f48803132a)) (q (ReplayFast.packedGroup 6 0xb0c162833f146228d451c8d1f1a5233d268ac06100ca330432d85dd1482291452585891a36221431289f1135a1f2c3e78a59108e1a9c35480151a4e0c4419f834506860cb451c8a2b145e28c405c8d1f1a2a34a649d895511d5349e3f287190d6e171c05382ea977f27c44d686ad177d3306520867b1981346e5208cc19a36345a4c2ccc11309346e0328061009e012c68d867f0cbe211c3114d1b9a361f9a330c65f0cc2183c692c7d114b9346e5228a410c4a346c33f831118e20d141a1833f146228ac5178a390172163c2b58933111e23443f18719147a00ec691c6ed0e0a1c4c5278a5503b6348615082109a370c445208a450c4a17dc0328061009e012c525865f0c46162442387e318e20d141a1833f146228ac5178a39017206442b58933111e22dc4a580f30ce600ec51e88450e3e295268cc33314713456031804d05f20bdc0ed83ad07760ebc5278a61146a20541be877d049522160328061009e012c2ec86210cc2187442588850fe9344e46b8980910b1764027804b0c3a19ec310806100ca19844258d13148e1f243e28a41148a18942fb8d151a3228ac68d88850fce345a442c065191e348c49a8885128223c41bf89ed135201d4031804d07420e5c51c8a3504921cfc5288cb30f9e0d6452c83af1a41348e2c7881500c627c416f856b017228c4187832903f21b6c35f4d21865a28c268fc0b90ad534762648a3c9a3701844f8809501b1346652088d31a2d345668a8a409a2f1f3c52c4d158f9e344452c4d138026003c2ec804f00961874323855888970194031804d102a204c3fa87f308960d8c12481b70372323c39c444b80ca013c39e873b0bb6112c2744d118fce102c0318061072e31c41f64d0f8eaa1ffa3cdc8310f3534361b481389a170dfc3fc4d0986861f92683c1f30dd52dbe0c88b6e9a0b13ac2fa4c3b876a30ea681c8490fe9340642487f2921b2684201888d911a243267fc7630d9933f631787fe99f710b41c88a3499f31d8c3674cf7864a1f6267ac2c3146233ce05c8cf1875e0bda677c2c719db0b2400a4ceb8e1621643f248e391c6265c45b4ce993da26a403a809f01422e1a673c8470fe521ee4c8887a99cb063c5c8cb9100bd338e05c82f889e7273c24f44d58e5e13cc26a4cdf8ec60bca1dcc18b0772101a669c3430455225e44b80489997021404187c290f31894314887899870f4c21648798bd6291a43bc87910ed32f62628a3c98b7153c62d4c8f8f96112464785df0fe532ce11782330ba6174408e812309a6133c5c34cb1905e0ed44024caf83560c041754c9f8a821f0a611c09301ad0e961d28c229933140435e4c938eee07c43724c919922185c3f94c918fe61fd430c8c22991f2f242744c899026205c1ee8bc29837122c60d4c818a0a117263ec551091231f437185850eee1dd406a807298fb004c24486e30dce1ddc0fb4c6f8eee1f02634c081010a291452585b30d3d319e52a882d14c1314e3768025004e271437c89d9189b1a8c36043a38fe61fd41d18b949897153c2fa85eb0b0a024430a8138972b18545ca4c4387420ba2240c4810dc530de14187b8985b1aa435f4c2b8f8a1afa613c1e50615248e4bb892298371dd43714c198c4e19ca605c45f0dd52ffe0e386be935f0ebc0e882f48cd30f0c64d42f387762002073c3450fc900764f0801d0cd20c4407389af015e007c00c87e50fce1bb42c385c30b8216ec4e189d313961c4c38289dd13ae14d423584a7123a223c4ac86d103a20bcc5ff466d83a20c2a334c01d13c2302c40e80af138e1f444f28859108e216c42e87190e0a27744f489d3137e270c4eb86690b3a19b2605c81d0622039c4d780af003e00643f485870b8617042dd89c71386274c4e587d113ca2164423885d13ba27a44df85350cd219b464d89d7132a1a8c447891d094e1bfc61789b2803b00744f048bd8eda2f023cdc62f09430eec401401d81ce26bc3cd84a1117a00744694c038c5e326c5efcbeb0ad126de4c3893691a70d143f348bd868a161c3f344a18f36039c4d780af003e006440e88d3117a170c2e087db138e270c4e987d113ca2164423885d13ba27a44df85350c5e19a4401866d132a266c4eb888f110e1a8c48e88e7094e128437f845f13661b9c0e881ed191122f645e879b11a6207407389af015e24b44e387d113ca2164423885d0e321c144ee89e9180626fa496c3450fd1234e4e385891901007607389af068a1f9405785c30b82271c4e189d3003a234a46bc997126500764968931110a222400e88d7136d1e6e07389af068a02bc4e585bb0fce1fa440e8bdf0f36279442c884710b621744ee89e913a626fc38c87051807270c4eb86690cd92fbe150821297bf272c07389af068a16ec3f487e70f36279442d89d3138e167438c89c291ff22a44b688fe924b073461548ad874e1fd2441c6ef0f4b11ac36647a18d4a1f2a333c6a50d7d0856162838b05cd039e0738bde81d7017c44188ac81d3201c20387a10ced039e05780eb017226dc333831101d2039c4928c4b137e1e9444787e7132a038463083d5042a274c3cd8c52842b31841ec89e907ae0f541d682c31352198c64d882313ca0e8410a82e902aa06825b7c5350ced2496492881d18c22f6c1d68b6f137e21a442e885313a6279466989e896df0744188831f136607b44eb88bd075a) (q (ReplayFast.packedGroup 6 0x36f46dd8a4f1a6735bc4ce4b538126308c08982c5058e2d4c00a8cad888617d2476ca5514c228c405783110fba0bdc476890f134234cc6568a4e9a6726b40278d3d09121174476890f134236f435e4cd7946219843108a450a9e345452c8dcf0afe15f46ea8a3907761f9c3f187050dda0c44518845f015e01844f88a4f19ae035c1a68a2f03b60bdc474897712be1b4c6ab8d3299af293c376845f015e27c40328011091e1c7c52a82f7174a335a6eac85d17b922162a7857d0afe01844f88065103a1f9c3f1888514c2319c4188cbf0e3e28e424783330696004406b4885903a1f8c37687e70622153c2be857f102e204c1d682ff0db228c45278d451472211452a8721145e076c4424dd390a61f9a5c4cb890f951cde39b85f49ba31f445204dcf9a4a29025c4cb89088e34126e6c987124106e6031804d135a27c40dc4dcb8f561ce26e4c7631a61371e48788ec9b271a9435e41b78f961ce439d84e7036e364a6e2c0af0b09370e4d689f1002a30045d64dc1802202446824dbf839a1b0a6dec8011b771d6c3aa8a4f0d5629420dcc1b91712092a6dcc1cd044136de030804b1b6b025c09c4c01935a27c46004db380c2012c16582cf027136c63518c3e9b5f00ec5174dad935a27c467787ca9b5702441bb4da990921dcc4094da7974624e26d2c39707d9355e04280831aad368e5ee8a389b3b0c44201840103220a84515834d145d34b62c88d2c99eb1d4467a4c69993a1f62310cc690096013c3104d97858a1e826cac7050dc935d62d787d89a671d6c52a4d198d6e1f2a689cd130fb131a66c58d7518d2291c33080850102323c52a8d9714a2365437687190e0a1c6c51e8a4f145e1d4c6ce8a4b0a6a368c3f3881314aa1c6451e85350e3628bc3828a4f0dda298463386290ffe266c4ce898712ee25744ba8d330f5228c41508d189b472074423885d14c228e431487ff054236864ce87a91b3f25dc4ba4d9d90b61a7a6cacc690096013c6ca4d9b8de21e92699c6ed0e3634ca6ccc46b0a6a127a6cbc063009a019402786a50e761ce427480130892359c1244d7598d21984031804b00ca013c6ba8d1514b234443c987051b2b1f8c42d861c9b272e4c1244d11908e1fd468888169b23018c03286a50d461e3a6c7cd590ad1363616487ca9aeb31a433080850102012c027861d10be1a7a647c085010621644474c698cc235d4331868f191e31a46c5cd1514b135f63518d7c9b130ed44004c8f9a2a2964027804b1aea18842de8a3d0b8228ac3478587148e1984031806117ba28e46c48a611026205c6478c3307d9323e1d6875100c6019419682c307c61f9451a86ed0e261c14527878f08d61a9436687f5191e256c1bf873f132608b447883589b1318cc6c18a31065a1f94389870514aa293c4178d878eb611ac6c2cbdf0ffd360e05c83151a3e0eec6c0cd2905ed2f760418081067e2f726bfc00f002615626bec7090d7935ee17b8ba905e9229e453805e9af31c0c35e4d77815e04226bac04b009e18726b9c46b1ae315a449c8d6f92ee257c3664d6d8e021f626b5ccc70ce526160c888430ce626143ec4d6992aa254a6b3c2c50f95359600881371a09358e4f889ad0e661f2c6af8b929ac313a439c4bbf8bc204dc5df87ca9abf1f2427385f506e62e2a5dfc06500c627c44d68bbf17121e3a6aec1911a3e35643394d5b8d461afa6acc8d71295355e3a887be9aab26546a9c99712dd35463c987389a9f1adc1734d4d810201fc0678d4b867204426a4c7530d99351e41f85350b5219ba6a2c40b0fe9350e1d6881499f702bc2c0444b908e1ea43a8875308962942444c7130fc52216527845f0da220264af888911d20bd2330c04f0096198440486470c9e1872404c8851482202452a8cfb0f9e1c4c52c4d418b76234a67dc08501061f0c42c8d16911f1c4c3e14809809e012c404861d0bb619842a78a4b14c2221452086250bee33ec518888f147a345c53086250b6e34f46a08a4e910f2574443899b0ffd35063ad882d0ffe266c443895d0e32021403f84c90fd2117c19b86cd0de628ba447c82d1a5e252c44789950ffe1d545288063009a1a9439f87cb05960b341244cfb94c229043128cfa9a7f1c143c94d35979e24aa67dcd171a6a293c4168083010234f451e8d2f1296223c4ca84a1100628e41d683c310ba33ea69ec08500fe34e6241870f0b6e132269ac82d0eb61ffc4ca899b111e221c4a5895d1a5e28f469c87cf14b234d469dc5b70fd134e6416875b0ffe2654447894b1a2e0d1419f8a2b1472168469bc1910ce534d637687231a6728bc698c1db0d9d34be2ce8d2d8a6a19ba404ca610c4a19ec33f8d1514b21f9c3f18bf31012293a695c82f077632942504d239336239e4c388e690130c4463888d319760d0c5188a2b147228bc1dd87190e2628f452a803b0eb6348c5d988089a4f266c68dc98712b934563e78a4099eb1d6c3aa8a4f14a233b635587389983012c4d680cf01a602b2442c661009e012c311863f0c411986520806500c21984027804b110a188c3218620910b01840328cc10cb6176c5208d1b110a189468a8d171482292c4238cf5058e211c3f28a450b121bb43e38a4500ca27c44d687050e321c4c5278493147a295423585350ad224cc447891d093e113c2268cec99eb1f8407383111482291452585891456) (ReplayFast.packedGroup 6 0x1af2700c0410b8604426ffc0b914d937f65f58d1e9bf7170c3f44df983be1b3a6fbc45b0d8923fe6878b0087971d743af805f11fe0f2a6fac7630ffd37ce12383749be311ec2c04dab85a636aa6f7c47b0af937b6327881a930f153c3e54937930e24dc2b54d538e862c024accd5312b137ae3918d3a92bf25dc3a8895f0da537a629584c89bcf073410a4de588b61af26f1c05f114622426f0c2850e75377e0ae87f89bbb07b4183495d930e25743674ddb87860d6a6eccb7f100236061da8a9e994307cc18743f1817236046eb43ef87e201b41f74933862a064468f8403194224ca6ebc0b90b3215b26e1cd33100136f6369895d130e266c4004dbb891a145c29287bc9b6f185c30c805a9b6718b433b850b0ad1369620f8411060d36760c183f282b70bac173815b0159363e1eb80cb06113096562838515b512be2578033006a019c0348bdb184a340c6b1c3a11b4930966c784af142e00cc01a8bdb13f2213c6d189f703b6355c50286f9102a1d44367895f12ee23a468183a1072e28044fe8bdd86262efe1d782f4895f358c5df884f184a12bc140877b109e2efc40986471ac6355c5ee87be895f2efc6b18d8f109e355c03983dd02ea05fc2578bdd0e26213c6d18bbf1b3936b60e086be9b471c846844d9d9a061f0c1d382b89013076c40486cc9b1f358c5df884f0ee636a465f870b102a19642b986e9198b00d46624d6f8ef60f9440a4d638cae2eaa6abc5b71955347638986c49a230fac40b4ccb85021eea656c2810f7d2f762a285030fe52efe2b281b91a012e265108072932b05fc2c249538bde17c422484ea9147263c451492f887a13aa490c6271ae1112e1f1830e836f112c68e81b90c42373c520860f149616240db8a4f0aca021403f89f100ca17dc6568a3d08d624845308b890c5e363a490c44b1b9e1984688444b9b9e24bc4238da31b9e24bc42386210cc2205c1d681b7149e347452a860f149624844ae89870895248668e8a550c42373c3078a4b108a24bc4238661102e0eb40db8a4f0bee06e452085890896261c49b89210ad211ac51e85c314560644339895312aa242c6428994889725cc4838845108e1fd41bf8d9d0fca1bb438c871b147a28bc29a82a1089524863108dcf0c1e292c0dc862d0cc206dc5278d1d14aa24bc4238ccb0bee29046ab8921147a1a9438c87f50d7e0b7c3f24921926e24842c489ed00ea26a429a846b0de2127c2b686d308a202bc0e88ba917b628c24cac1911b3a100c3f2831f0e4628ba497c5f70cc206e40db8dcf0c42183c5258a411a3a355c52a858900c626b4032804f14c2319c3c9862f17ba1f6c6b1899b132a2efc4c38997089e2dcc22e892f126e252c2b185c30ad619cc0718a2a9ac706dc5278d1d14aa1d6c3108dcf0c1e292c67e81b897bb06dc5278d1d14aa29843ad86211b9e183c52581b90c5e0194031879318ce17dc3308a411aae1ffc4cc86a517ba264c3fa873b147223c41bf8397045a28d41da83589aaf29542c48a4f00c60194528878f0ea635145308c670c5e1ffc4ca899712962e243398a3d0b8628ac0c88dd51471351642388129a3b323c6e74cef8e262fea66bc84f0fc5332e3a8875b1026298265ec0850106223a656c7190996132422b8494977f021403f899b132a261c4cb8937129615a4696845f19792e5e123873e8daf26b44f88cee836f1c1436b8b970d5618843308063009a26b44f8804f0d7a1afc22e81b7002615545c58d6304912e5e38286d70d5618844d689f10d7a1afc0e38457172e36b20dbc6ab0dca2efc0db4b93930e24ba5c4ca5514c2319c3178d2e8daf1c1436b8a510096013c5c987e3171221943114c0185961f2a5c4ca510dae2e4c5c44bbf83562e5a5c9c1b90c42021403f85f70c1e292c52087e30b122074423885914c229543aa862f0ffe266c4ca8987132e24dc4a585691a5a117c68e46d78d461c1436b804b009e2e4c347862297271b5c5288ccb171329545a9c74314b91b5e38286d710b2332a36bc1b90c421c143078a4b0b0e2944031806514aa1b5c40e884714c21e4431787550dc61ffc476c45f17bd22164db85688daf188438289ad13e21f9435f82d5038e2e5c3e541b98c42291468a8a59037216ec2a788850f9627c433086d70b0a01841618c22910b29143308d1514b2188436b81b90d4a1a9c2a785850b7601844f88065009e37046e180d68daf291468a8a59037216dc4f880650dae111c351848e8daf1884522854f0cc21f2c36b85f50e630b146db46d78c4229142a78d1514b206e42db8063009a26b44f88065009e110c275845d036e16dc4f880650886123c36c86bc8373345452c8dcf0c4229142a7866100c601844d689f10afe15f40dc8847102e1f9c6a282ff07da1b5c3e5836f195a2e4a36bc0631b9e345452c81b9108e18845228661102e153c2bf87e705fe018403289f1102635141f6857d0fc61b643e38447091e1c7c5df878f0e6217d20dccd1514b21b5c6388a450cc218842a7857f0dae034c6e7857d110a1f2c66087f103720bfc17448bb930e22ea442cdb3195a30020dcc061009626b44f88065009e1f1c0dc8b8906ea04e236bca610cc218845228d1514b2373c3078a4b110a153c2be845f0afe020403f8061009a26b44f8804f1462375451c83bb19ae216452a88ed0fd21bb45a987cb0dae)))) (q (q (ReplayFast.packedGroup 6 0x1c143898e9d0a6a2cda759cd690cdd3ac647989431d5f32cc1ac4ead8eb633246974eab82be1872754c1ab0d7d3a9e7538afd0b162baa753c5890b222b92752cbeb0ffd3a8e44689a09d431c4c35f4e9f87862e6274ec7050e322bb274dc34b0fd53a661e182f69d2f14942464e959a3e2aba749c7190d793a4638386bc9d1f2dd43a38b8e852f0a5c3d44e8d878e0f145c84e8b86721f9a5c3c123170d3a260c3842e9d0f1c3c3f14e8580fa01e433b4a47948e0034004800b12753a0e15089ee9c63235c0c88e309d030ce43f248b39166229a73fc88111990006017850d0146000448d4e7d8c4e2be273dce7b1cfa2c6c3198b0c9cfb18a43178b0a9cf72ccc58c8627164d39e611c873c9cef195c32c800c9ceb146429184c89ce7397422385809ce30ebc737c385080139b6299852f172139ae0be813a9cd305dc0d04e6785120a340dd4e6583e21baa731c2470e75398628f87388e1b1c343714e5f8a46147c2264e5d806e00cc2c04e5b8e8629e272cc18101b9152e28c854a9caf148c24a4e4d9b02393272ac3b507862a7a6c0c80319de3602729ccef155e343c5564e5182fa04e2727c06500c2197a726cab709422a72677c3c31005324629a803b094931fe293879318fb01b432f4c11804a008c1754bbb8d6628a616387ca944b01ac033865e9443060406c4a1d9a520be250cca19143a16a42d78a72943b2bac2d68a6a94332cbc53d85ab15e5285e35686e294272eec595404580fe0112507ca0f15020c545314a0f863e0c4c5324a0d94e202e45534a0981a60c22502c2bb04c21cea500c93b0bfa263a4fec037006a1baa4fcc70f0fd127de1d78313080127ce273844c93e3064418f840893df0ebc18981db05ea328c20049e78626076c10880290b2a347a4edc6ad18f927464318c90936b1bbc60849b190ce33ba4d6c82319f900564ef8014934f27344f749a39392268a4cbc9c1132d264e4dc89929323279c4c8498f93aa263a4bfc9e312fd25f64f5897c92db276c4b64955938a25524a4c9b1129125164ec8944928326d44a0493f937a24fa49dc9d11275249e1e68c7e80e726b40394913935a249a480c9ab122500c60108030808f005c48040458042011a021c021008500fe0108044805301dc014403d80ee00f2014c029007d00f6014803c80e7269c039400d801a01ca005c00b00e500260048072802b287400a49ef941a00524d1ca090029265e5008014932727e400a4991944a00524c7ca13002925fe510801492fb28a400a496d943200524aaca05002925264f98014928b285c00a494193ee005249fc9fd002924ee5078014924f27c400a491393de0052034c0690029019e0338014806f00dc00a4035806a0052018c031002924064d1801480d701ac00a403380660052024c901009100064808000916b240445a405f9292017a44ec96d113922064b68880922325b4489487f92fe21fa459c97f116522564bf8894921f264449348af932222ba467c98f119d10e64c9843891f3264c4a048f1932623c2464c997127d05c64878170918f243c47c48c1921e2302455c955128922a64aa893a8fa725f43e94439922210e20b8c8c902e12286463817080bf22ac02f489d9152017a024c8a10091226e44d80489103227402440019102000243fc87f00012f163598bc487971d6c1e54c7d801a31f25d4c02b17512de60168b789c572dac5974dbb806e36ea6e0c5571b8135962ab8d64991300dc6444e0b90c20e8a700c6a51c5532be1668cae99bf20ac66f48838ea6220a6c7c34d1c15314638d8c5099430b346504c93869a3802198c3311b1d31d61628c74978f1abc6494477806e2f1a061c02b01850a9603d82a4832701e40c9419580f20652062c02b0189030601580c083c700b40f14475805e11da051c02f08e900fe00c803e807b006401e401b8036028a69dc7191a75392e19f82149bcf0cec6f34d4d8b763532640c0271901308e0198c228a9702142a54495806e1252246c0370919124601b8490892700dc249448f806e123a023c031008d1536042854c8a8b02142a24549810a15222a3c0850a8d02b601180ac8577020c15d42b981060ae215fc083057d0b0604182c0833f02040cf41a581020692021c0310085069e04081a6808b00c402241a1810206825e1c0371785035e01980d681b300cc06c40dd8066037206dc03301b507f601a81fc83ef00d40fb40df8066037a22ec02708b90af604182bc834702040d141fb806a07ea0ffc03503fd07e601a81f8925f13f44974e498e361fa2723c59b1a3d391627285ea9c87139439c4e418ea21eea71fc4e50d561dfc39c4e3d9a3e29b271dc58515f138e621d86e69c6f354c5814e3583a2117c3734e3383961afa718c94b0ce525964c989649c5f05342154e2d8b5a29b2715c7391c5313f435e4e2782fa0dda712c23f06e9228e451805e9c4714143614e2189fa1b0a70fc7cd160d115625284a7086a115213dc27b04f20bd270ec1ad06e9227e0248949113d386e31985689c331f241bb4e178bfa2bea70ac6bd1c27113c24f4e11807225de149822a92eb25d44bb89509c1f02bc17c4de9960223863a18b0690f721ec000487d9bd219da151c2a3009221f44704e0d848a0dd2705c7230b861faa704c5f70ff1381e0da81b306e938163e386a50d52092c1ba4e038956) (q (ReplayFast.packedGroup 6 0x2f644dc82f503a20bdc0578fd913823d240118007000a000c01282eb06860d144a0894903b602e44ec89a717a2271462989c9201a3e5442d8bf2a01b00ec2d2890b1ad2241c6e688bb000e001400189d5032203d43e88991201a005429a8ee10abb157433c500d90b232fa5ecc9b905ea3f644e08f490046001c0028003004a3f1c4f18bd905d60bb44ea834506fe3c344a4500b9f8e25fa5eccfd9138226e47a48023000e0014001802505d60bb41a1837f128210040ed82a113b22f644ef4f839f06100a804c99b0f35401e23581db0eb636f2802c2a1200714d43d4500187ca0dd27ffc2570801225644a803c9ffb0a3c1fa40739fb227044dc8f4900a2001c0028003075a0ebc40b8815127e1924325864300e53fee12283e506f93d2e42d8f4a9ff3092c1bd4ff78eaa20027fac62510253f0e7e189d480e739ac039828906f93fce07888e305f13fc65c1894a9fdf07dc37543c987920bdc0b788029fdb0a141254fc1879202d417b48fb8c52200c2e983ad022a0dda440c88111f5008601380210dda3f04629493b8c663d2c49d4feb937a0f0c3178fe29fd3001c00280031345102e175840b05d93f9e3e6897e9fcb371c17c4fe38b2a3e3a7f0c74300293f7e1a58bca9fb702fc2b54fd9800e00140018fd91fb625fa7eec46b1bad3f667a48023004a3f627edc007000a000c3e68fdb13212e9e0ed8c11174d3f6e7a48023004a0e841764c119e920c446084fd9867e0baa7ebc28305753f563138d2c828f101c0a384009fa7342c2004fd18ea2201a31dc3670491119e31d84669f9f190c40b4fcd8c4e3e127e5c8630fed3f260f483d506193f1e3e789c89f8b091439d4fc3800e0014001860713453f062a184ca9f7f192c0394fbd8ef61de40394fbb8b663ee64348cba9f6f16cc60f4fb59116242a7d9c6e30dce1ddc0fb4fb1844e08ac13f82bc9f5f076c1054fad8fa227227d5c69d0fb61a627d4c2a113ed3e9e2358d489f4b163c6c14fa398e635646974fa190ba2f4a7cfc9b71d613e7637286eb0e1e12327cdc7050d813e661e98853102d3e5e0bd85f49e931f1c7a44f958fa226427c9c85d0fe53e460bd83ec9f1f02e417b8f8d91d622a468f4f8b9e6a100a7abc1911a8a1d4418a86ed000e001400180b905ee23a44738ba3120e100c42289df1b521c7c7ab89449f13069c0cf868702ea205a7c3c8310c5e39327c2c8451a593e0e1bf82ec9f0315b46d386d09eff11ac37c803b0da23df64e784a487f7076c05c846b0df200ec6eb8939127a317c4608dc7042203cc1fd82fa9ef7111428b84949ef311c42398b769eef0e9c1d4805a979b1fd43f983a707522f327bac54309913dce21d84949c830a4c7204f7186ee09941be4f6f870a3a0a11ac277035208d27b6c2a10dfa1ea27b5c177033d3da61f183749ecf292c0058009131d3b6e3558eda9ecb0cb41834f63867a08527b0c8531da53d7e0bc80d69ebb1ab4357896c88c7118c2b64f0390ce3c0a6c2c6bb0a0d1d86005800d0065119e3b084671b093d6e4348bf69eb31d0c5a04f578f4a27127aac7ff1a1e1d6c59a4f5390d23d462de8eec9e9f14ac34f4f4d80fa01ec3d44f4b8c1e1fca7a4c025004e1b0a7a3c9cd148a0e8c5854e918d463a4278ec6a31e393d1638587e89e230c7c7884f21859a3c827a1c31f0322101a7a0c3c313693cfe0ea86ce9e7b0ed47864f3b88d6127a44ac89511353cd644689569c473cd424f489d8d4a388c35286c30d7e1eac38a8b7308b9065644e81949e73170c66a4f378d7e1b0c699c71908b9325e3b484691a66325a736c07d1cd93cd646b891c9e67043c0888155034511d601d8474999b1c3c66649f98b8627e26a5c0cf0b76352a23acee1094a114423a4b7d8b6e2df2798c8c912953cbe1da88029e4b3c942f54f298aae0b3c3e54e7f8bfe3ca20c9c6730cde059c0c985331cfd3cb62c885351a5a052433b4f2b8d661f2a794c11d0ba5302e0e88c0a9e4f05f404d4f2582fa17ca466c193113b227446644f58cee13d43394f2383ea1baa790c1ef060d3c7e47889049e3b1c1c6664ecd9d9a2dd278dcf1706b1080e10186d29e332e8c3694f17845a1cea78ac54f1d850f1e12a8358878b0f1c1e28b749e2705dc32f4f11876a3c3e1c28f0d8322100a70bc6071c2d22164cd846b11093c2e0ac81129e13002c4a04f07801625fa782cd690ce53c0e3898bfc9e03153c2dd8ec29dff1f9c38c85c69dfb18ec5ef8c969df718bc2b54ef9965a1d545954ca5994a200277bc1b3049122ce2e18eec84f72b8c1d78ab484f316ec745427584ea09e410540c385ee09ec45980c29deb113c3614ef3946228ac6a68a449de316dc7434eef8eb62b62776c7190fc53b4e1a58ed29dd706dc3f94ee98b863a1a773c5b709953b96006800900693b8e35286c29dc300ec25349478d461c0c35f460b8092251c3054edf8a3e24ba76ec1db1a553b6e3b586e29db31c1435e4ed78e0a1afa76ac8c713413b4e2dd87e69da31c143898b290eb62cb2767c44f16d93b363048605171d3b2e0d686c28a6318142984ec98e0a2b62763c5f919653b1629a85ab0cdd126e5268a151721126624d84990cdd3b0e067857e9d8307640ea8b768bf717ec298c5310cdd3afe0c0865c9c2b248c70a4ebd8542100275dc0cf06113ae615089f09d6f2cfc29a8aee9d6b) (ReplayFast.packedGroup 6 0x330a775c81d1ba2297468a8eeb14b140be378902ea0a318cc523504f9c0e07da826c1130222022c06f504b875a200a824c4c91ee6132a823c4590e7214942265045872e410e1628374a083209c3ff503f953a2b346e48ac480470c2c01183089e3f05746408011015927de1d789f71e3e0d6281ec2c505ce40ee1c9839500b540e616882d3132540de5e786cca06b0d0c1a28042a067171c02184c4a06322ac4cf502f8b3235ca816c6a90d8540ae2ab8555132540a63f98db7204f0e643fa502583d61b92811caad0e862aba810c659203f0f7440b501d909a406e3c483db10294066518800b001200344c950178d4e1aa44c95015906e2b844158b50906f207c41b8ae2a0271b94371847d03e600da808c0951441403e515800b001a00244a446058a6618144f5500b831e18243394feb8f920c1c185817f01b13dee2658f7b098d3fa640b8a21061d3f8e5cc8b0e979b12ec6404b9185d6023c0ad429f853e2e42001c00317993dde0018f768ec3000c3b04ee580063b92034c00300d128960018a2480cf000c0334033800600ca035c00300d500d600180349cbb000c72e4037800600da4fec00313f939ce0018e729b6f000c6db415b8006056a1d1c00307450e9600183a49c17000c7054b9580062e5202dc00300b519863e485f30cc217d27ecc15f02a60de27e3c7531ae53f0e31987fe9f7f13f4274463b84ca18ea7dec26905793eb60a881389d5f23c447c8eae9f1f09441364f5784c60922608c00318212f4e5e9885d1e932f644bf4de182ba02b26dcc153027521864308bd2997f0cec6dc4c538d561df43754c118ea21d6c4fe8944974f105c63a49d1800627424f5c62f0cdd278e0cf869c84eb076413a86ce81df02e407749df8b7a1f8a4eac6ab0f023f124e6c77d102927260bc80d8938b18cc68749c188d626f631385689373123c2c2460396ea180c5c74635816e18d20b8c121076605c231ac6350ad526ae06a830e927724ec0fc49a584fe10ba49dc28d1bc12156057866c8abb18cc2b5451383162e42287c0af075a0c22231c63310050ffe42488168793189c2b5420790a61f92093c85d0fc9027e2f580738a4e1ce2029c7830ca6206a028c2810579009e40d87ab102d000e7e3800313c500966d3856c80470a2c0fc402188d63e02001c0031e92008c012832d05d5005e42a83d91029001e1948306800b34a42b64003800e0014001900b0042161c6088fd9138226e47a48023000e0014001802505d60bb41a183450fbe0dfc4a08949004e00541508017075a0ebc1dd8051127e27ac4ea89df032221144c8881708123f0c3128f051215005e00380050006009c00a8f4900460094175834512920d0c4a082ed06fe00842c38c111fb2270400b89a70b6616dc4e489d5138a314c0c88845007614d42018907121622ec6e68d6901ea157425340179fb22704003800500063d24011802505d60d0c4a08027002a0a841a2894905da0dfc0108587182226e44d589a5002e02e417b88e911d6239c62f88bf1152241c1ff8191031227542de8fe91f1e2714629803b08c6375c10880f10a1e074c0eb809f16ed009e0038003000a3d24011802505d60d144a480210fbe0bb42c38c111fb227044dc802713d60eec7d68991072e014c4e68feb1f1e24ec4ea40539e92008c01282ed000600140038fad13220e5c4de89b91fb227041dd82eb068a25241a1894106fe00842c38c11135626942d985b7139227544e28831032200ec79e8907120a240c45d88e711e2303407980f505ea0f241ad8513100602c405081d7024d009e0108f490046009417587df1fb227044dc8053000e00140018027075a0ebc49f88151ade205c7de876d049605f41be4027800e000c002802700e6269a013c0070006001401389451e92008c01282eb068a25241a189410042161c6088fd9138226e410389d50b7a0fec4e24207800e000c0028027128a26e47a48023004a0bac1a1894103b630441a2894901720bec473890711d622fc176837f0042161c7ec89c103220ffc20180f3107a081c4c88fe30c4a35143a88ba6804f3d24011802505d600843f08027189901ce2578072996b266c05c88e705f5277e7a48023004a27661cb82ec80433f644e089b91e92008c00380050006009401083af127e0bb41cb80739f5a2642028c9b91fb227041dd89eb10a201ca010cc111fb227044dc8f4900a601440118007000a000c01289d9103a0bac1768fc713c60d0c4a08cb513220eac41e883b104a27544ef89eb197e00846b78945174e1d445e086491f7d32d60038003000a3d240118025182227641758fc713c60d144a482ed06fe3f644e089b9196a2754418884513d6277c2578cd7139a3d5c3128fe2996b3d240118025182227640038003000a0bac7e389e3068a25247ec89c113723fa48078015105e27ac65a8d450c4a191c4e6858f1f1d32d660889d91f8e278c40e8fd91382001c0028003002a1f8c3768f4900460094175834312820a841a28949137240444e2803b17e625140ed82f5196a0842808c7510fc61bb4003800500063a1c5d38944a01f3f1c4f18c1113b22074444500d8b1e347a4eccfd913823d240118007000a000c01289d911ce241c7e389e305d60bb41a1837f1282100415089df004a009c68e49d9800e001400189d920152f663e789a293b3))) (q (ReplayFast.packedGroup 6 0x20c51c8a55108a14d443c806300c2019467a89ed148e0134528874314ba293c3e58061009634343304a4f8c421fe43fa81b710e50136030806300ca1884525807514aa14d40418a39108a220c5308a410b3a013c24b845d087a33d44f68a47087e004c43c804d0e7e09243e583730cc127b631485f9199219ba441cd1514b2220c6e7488f8e1230ba31dc6fb0c75220e0db8ce68c77220c23584f2810701d40278497010611720dcccc713d5020e5208d8b0106217469240838106362c03a806300ca32f40dc8b730f261c145fd41b98c42292c6c58cbd14aa14d403a8a410b3a10ec041844f00c601943c88c4f149e06e4378849f094e11ac5228ed318a236bc51541b98106298452886211496319c52a891d181a06e45a940839b1601d443c89ed002610fc21e87cb10a618ec42981b710f202140418bf90e7e29745288743111e295231dc063009a092431d8cc293db01d424b804f08b906e63108a4b14a206e42298a44935300ec18f82128407039c2e3407580ea21e435e40758c42292c43c86ed00ea29142c88d1514b206dc389871b0e0a29545178a4f08d61b0c0e387310ad206dc39890530c42292c0318061009a019449c89b711ae2e8c4a78fa7040634b45288249058a1e84840908c8e631884525806300c201943128627148e420439842038c42292c2c8846b0a6a2474252896f10f23e9c528873b0ea2080c3d444538c5e343a14ec2cb07c60c1a0eac59118e505a65f58c9a80eb01d452a87131b15020616180cf06560c2a03ac6ed1a2a296438d870503aa241c4a789731482293c51786211496018c03a8a3119d20b0c1968d4d2146071c0fc8023060e33041d682e906fe0a7451c88451d7901d63108a4b1482167429a887913da01d44d481db010228ac18c803b08a628e46ea8a5d10721d243a586071a5e19e43618169031a06f45c7820f11b2222c252846916ea1d7c14b44538632188452589ed00ea26a442282a103221ea41dc867904be1d743af8ecc810321e4040807f068a16ec08986c3038e0b7485041d59a2a2964520871b145e0754674831308a533a65208a2f0aca3bcc18f845394720a766ea8d2483ab1bb468a8a590e361c142b28dcd11ce235445d8621149629042ce8a4f145e14d47078a311de60b0c1968d4d00763b842298451214606f40e38213041e008c14e81d5015e33a407850a38586056c82f800f0045383e3828a4f0e3628bc376887903b6383c515803b16da083a707c71b145e1c1452781db010201fc1a285bb1c1e04420dcc56503722fe453086211496018c030804b00ca013c5288d0f0c521894523854f0bde17ac3fc84eb0722004409c50a192261f2a84fc1bd0d8142761c28fa8a137110c2f550998e36020c03f8cd2a12f0d041754cd3839a334a84ac33b05cd22060da81f6870f22041c350938c42292c2cf8a40a12302bc603c54f180d423e0f28306a0b30c843ec444588be1884525806300c2019452284950ad2111422190589227154c2a88912a11b417452050538c42292c40e883920a5422e38f856684bf096412f840889f313e427b8678a113224c014508785863d92842c54f18013bee2c48efa926f24dc4cd5083a1021f2a4aec1db12b942062ab8555122541fe4188629094141f6221848ea0f7154c3e540e9877620c449e89b7111a253c4cd80e8a01326dc80446218c42290283cc3371c9141de3198c72a0eb1e4c39d507386721fa214fc299053d41c60578c60a0df0fd40d9837ca0db15543e5463d816e18f42b54b9f8aae2e7a5f7c03b063e2fba310c6211a491cc643c85ef0e621f2a835c7c90aa641a605682ec8c43188442d8d8aa0cf139c2f55065887e1f2a310c6210fe5418e1dd8b9a8c43183c3105061872e1fe282fc2eb0116056a82ec5f9148d4146223848e9dd70e843fc479d8f3a3f4a763c30f04320c2243cc8791b15393e09b837a9b23165c6b94879836e3b1c35186a514a221e451e85b70b7a1c648308a551b2241447274d91a0ba1a8c52786a514a221e451e8719010a01fc35380651d8e16dc24a84c520c229543a98d910d7206dc2de8a4b0b8628ac77580830e8629746a287f30ff229843ef885d06fe1ffc1158a39134228bc4468eb8a0bb3b1c43c8a3d0b7a292c2db8a45009e019435286a709d606dc3e2806300c24166312862720b121e643c8a6120c629543528a51036e41463a1905c90f3418c52a9051149614d43518a4f0d4a29443a986f1009e019435384eb1d8e161c0db8eeb13da01d44d488790ffe325c4cd899d133e346c6cf8d691f4e33e43a187450f5219bc33b8a4514ba1d1c13881490b761fcc42e8b8f145628e40c48b74a0a31a8c52786a514a2418c52a87530de2013c03286a709d63b1c2c381b70f8a018c03085b3148a417c2358d710d0a21442f5905114c1418e35286a30e264186042808300c601943de87c3109e1e5282fc587036e021404085b30d3a29143128d72a0bb339c52e4ec79d8e290282dc4a120ab06446b54ec7a0aa06dc77587c513da01d403180611352019402786a50d4e294427587d114ba323c42e885b108e295451c8a4b14c221e4687899911e223e43fc837f072e28d41da835b06b204542f98ec7148d21e63e28878a0b317ac5235057826e17ca82ac1b70fc61a943898a5114aa1fcc5a950538fe62972661c0830102) (q (ReplayFast.packedGroup 6 0x436e02184c28487090c0054fe9875a0ebc552830706520cac5458a6f1fd20a8442589f1161943663fc84110fe5435e3e481c321ab0e9c17650d3836609340388e6721a31bac37287070919433e3c48814a19b07cc0f28724a1970dec0bd813a871f0e3c1c6805aa1931c1c24050c78ff243161cd839900b53ffe42f902884b7096c7ff50c38626074c64150c1933223c46ed50bf902a205c1448527001142f61b88f6ca1770c441755035965e17e4591404b809640d281ec04b207940ce0259032a053012c81440038096000a7bbc04b1eed1d8602587608017012c005400980960022006c04b001939de0258e769b6f012c6db49db8096276a1d1c04b0745274602589d09913012c64443a580960e92705c04b1c152e560258b9488ef012c23b40438096010a01fc04b007d2f0e0258bc280b7012c02d50b986f60dd485bc17b1b7142d6592846316a142ce02580850012003400580370dd1229e191859b0fb1045e44d8117114d42c635386a912fd3d7e0258f5e9e0f012c0068f069713012c3298655171142be3128816a15b2d2c1dd8adca1572f3c6d350a99552076c59450a78542084446a8907149542961dd82f69b871d6c3788dc28d371a6c34f85030a8d42862a980d6a13b21946ab503b809640ea84cc15f0755424e2be85850b72035a846c04b07360e641b2805b172a137c2f84f09809600347845083809637947bb4bf980960c2c3738bf90dc942063a18b34a0fb1484831c54f0bea301c2f5905382a634b2823d047106620d45965047965e20e45a3503787ca0dd4144881a9c4f060c713502f87760f0c5708e4b159514b6234852d0949285e3e386e7142e405614681f69c47388c2b64fc99a4e1b3a7c3c82f1eff0eec4034f798e7e1ce41448248927f036c0c248b18096002c004800d127d22be39c8f790e7903061d783171af5006e060801b115e22c27bcc6b31edb0a1c1244f698096184c7afcf770fe93d760ae82e89eaf40545a64f3d809621741d14f2792c222a42c8862f18e5369e0ed86f90da115be23585991472369c2b74f118f8e1f140c08f269e1f147422184e89e0b034c1874ef78f12206a696c1791a593b960c18ee49de71c1c3724ee582f617ba760c13106f539ce11f873a9ccb067434f4e618ef2204a155c2ab0f7d385e0bf809a9c1f06447824dd5831639b26e8c5b713d9373e2d9857c9b5f139c2464d9189fe13aa6c5c5890c4e19ba6b1c17f07d935362fa85eb02a604e269ec0550c4534b604881389a4b012c40b8bf91025345e02580090ec1180670b8afd0c022c6a68acd0d0bea17ac0a985030c45343628a84fb0a9133d60f4830699d30cdc1be81b303f13316143873a9987195c660c783102532f63c28814991f0a3c3c74c678096002c006800913212fe60bf8bc2972f01041144b53851a0216025808487f716641fd4a0987f23e1a26bc6b109ad261618a90628f3b16b44c24453905a114a3c6c2cf14111e2e025814f00b5187e3c580710f19186e30d80570c3d064e74281928f331e643ce44758b4a11d2499c59512650fee18983fa94c300bc7bc402d805a3b0231dc5970c751bd637a8d9094bb1d4c81744d789ae411a52cc5991efd29564188f1094a320c479e4a4f907a3c3a466c0791199126e4eb849a930b0c8c4c24a4b9076427231ac58f0c6929164208f6c8a6316742984001886e0002520c5271cc128f63e28e7294731bc47d34a358d5e3992518c6b3172d0cbe1978fc8945f0b2c7b44a2b850a3bda4f6c51d20f927260d68f56922702447af48838d563d7243ccb350e631d0c59b46d78096002c004800d12891886025800b001200344cb448189021112287c091139111160258009001a002c4fe41b7952e07b459c40e980963312042c00b1dc901fe5838b511df62c5a032c3391e71018e1c887f680c3113c362404b9b16018484c8a2f0096220c28783131461012e6c5804b00c328e46ea8dce8097220c031899b193a01944db804b147a21e468a8a5901d2188422b86d700c21f2c5ff891280c3345452c80e91106143c0258a3d036e018c4cd8c9d00ca26dc042807f148a11146e884c914ba170c0304621809628f40db808500fe132c26285b7088903a6441850f009628f469e8a4501d2374479c8a5d00c301845154065809628f43108a4b0dda1c6452c88430fb1018e5208d170e62012c51e8a4100ca29140748f3900c628aa074ca45068a28ac52080639a4a018652081b71462220c3108a4b00c601846478a55108a03a453088470fee0dfc1cb8d63146a205c1d78625126503a605c81910c5e03a477d4065809628f438c8731146218845258879010a01fc031806100ca16dc3f184cb08ae1b5c6e78987108e291c83f8a609107012c51e86211496424c52c8a410b1216845228a2b068a34ea398c04b147a1cc42c3909314b20cb466a47319b16143e161804b147a188452581b70e3242641968a410fca28bc69d8f39103a2914515819110aa1cc44a78957136e22343e88a5d191e211c52a8a6105423bec2878f4290ab003c0e3815a8e631884525887900c6018403287310ce617e48418a468cc322ec46a80f310aa083a025c04b1b9d020e0fb86e68097012c6478d8a80eb10fc22e404f88d6127c81b891c809b0b443e5404b80ea013c24b845d087a10fc0088621149629042ce888314c2) (ReplayFast.packedGroup 6 0x466c18891a3169a26d45a451a396aa45ec4da91a28bdb004c007854f0bda04e402b845d097612b42be51ab859a1aec3548071002638fc38381f308ba46a60dd80590499456e037821900e246741fb82cd07e61aec3548013001e0eb437687150e06382c22e805700b204e42f886250c9a19042938b5522b646841268837100606ec4cd81d1136e466c4438aef18e62c4241ac8351665469e3e78b00881f103c0888854a33b1aec10c806f001e194c7ab85eb02721f240a7917582a20bb27abc6530be10fc6235831907e1104e20b84130f7d20de41b919d169920de40f882916611b7641b8f5684330864389821900261c54381845d09fa28c436e91750c4a193483091a1233646945a68af5162e1bd45a151a58f9a468e3e88b04a3432d3c8cfc7cf161145d610c86dd00261c5422e84fd00ae1aec168800f0be20d948cc46dd8e2a194c3bc91750db946764118b2ea3372d7459c519980e201bc17382ed015a3d8c19583f4a32f076c443517f95ea45fc5a4519586860b9a8bbcb51162e18bc59850c7965218bc58742fd96962c4c3178b2c8433431c10c80130e321aec22e917700ae13f432686411462418417e518988d62c428c1d18916313e1675190dc85fb189438c871b0e0a1aa403886ed05fa460c2c387e123263e1457a917f96a22c5c5a18b3116763c9c51c4f858dda1c64382919322fe3e128c9d19116253e1635482d100e2440c7c281bb06c60b9a8c8cb4b166e2cfc8c587631ae13e1638d87050e320eb437681d103fa0f348c6918f1006266c4cf89b71ad215a47c2846b110e2bba7c2c70515b22ca457f8e9d0c0e3e128c7cb3315ee2c2459e86071f4546365a58b37110e2cfa17ec2d1001e02b417e82ec9cb7396c53b518b966e11ac578518995ee2d2c5a28b3d14ba29fa17ec2d106c606ec0fe82fd2145461e8bf8b4b10462cb28bfc82122fd460e038806f2306461672583f4a3070f344388e8aa3032ccc5848589163145fe41c8b32a2f32d2c4128adca18f0864863851f0c8228c48b7917c9eb33d645a350c78432431c8bb84ad09721c1c8bc84e522fb45a48bd87cd1eb145ee58187cf168d45e6518861f0a5145de8ba86bb0d520864168801308ba1b7427e8a310be2187c1b886db037545d635482d1130d45ce58a862f165d45c635787caa2df1fe43f9839110e50866168807100260f8c32990c704321aa438c86bb0e0a1c6c0fe81bb08ba0dc427e85f0a2db20ec41c8ad6a2d745ac8b68a6d0b2a2bf28b6c5890b1e29ca8b5cb0d15f2168453750c7a2ca136486351658be20d943fc42198d761aa432983e305a201c48b58ccf04321c740fe81bb06e245942f842198d761aa4168801308ba1c9427e85f106e20d940dd821905cd45ae35d86a90ca60f4c1f182d100e2203443a87cb0a9e1b7425d84b90e0e1c7422d869903fa06ec1b1823b00b605541765169969a459e3e78b068dbb1aec35482d10026117427e85010be214a41b884910dba06ea8b2c5211025411e8238b49169a20fc59851638736016a8b0c64502ea1a6225bc4b71823140422e488398221d6c3aa88831289457e3e68f06a2bb2de417a515b80b6456626f87389d8340ec760515782fe05e41be51558226392402251538b3e1634599863f1631419e2aa906687830efc1e08b74a2a3073419d82eea29f25944ad514d8f8a1a8c2c0857f0a4641428a5c1d90ece1b3a12dc00b04b5276616289d8a2931efc3dc827d04c21c5c15c4837906e2b7c4128b4ea28f016c1cf90f2a28b08f439f45938c4e164c2b451438efa206a8a0c7cb058e0b2401b513f8f8e0baa89ec6a30dc61bac38481f6a2771a8c3848dac912b063c0c88894a2731d0c55951378d461c243724b87823a2e1a75ec84106423af2864c6a3219144d65628743158d44ce01a830ea2630a14187512f8d4e1af2896c1e9061d44ae1f483eb001944968908659224944a61f580d1061d449e2448036a20303548805125a242195c00451238b4e168c53549ab87d626aa884cb530dcd13b672f84ec9067034c884429b90662d2a12dc009001a25f2109c25b0536084a890c0d30aa6161288fc3d701d20b0c19383d51a2e0c2a88ec5530aa225f288dcae310822d2a88cc5411eee1fea73bc65901aa0fac0368ca10dc239dc2c2855300cd445e2738f78a22b0b0c1948ddc9fc33f844b65113801a002400589a6a1e30b0c19490f0a1c7438c58b51118b5a1bf487c90dc84cf08a411382670579443e161832919e9442e6f080ad00ae0554885510d8756015c0ab815f2217151c34c51098d5e1ab401948db864a00ec46d87d8a20f099c15d51058a2e1232881d0e3162144063c387891a2d43fe02285c5021d43f60228110a1f7073c3614e779cee15442c250f9992a1f6234ac045021e042434a85c499930f8c40d4675999219d287bc2c9058e25f287ac27f05751bd63b186f4a1e702ac17450f183da0c2a877c2bf04d91ece3d9826c873f0e7c1ce805aa1db17bc2f5813109be016a875c7c50e7143a62aa85571289439e19c8337008538961cc8e24a1cb4394534831714c94396191831d153d24ce58a8a7b16462d1c56f8ac915622cbc1d78627108a24ca7b5c6a11ed61a5a0f2cfeb03ca00d2871c743162543863878126a1bb211486e48878ec6221c67c50df838e0baa86ec2a11e853a5e3728e970dcd))))) (q (q (q (ReplayFast.packedGroup 6 0x207e10c8e47243a0f5481f920107ee01c449791c70d7648a440f9233097612e422d91c3073e197c8e2922aa467471c140828b0d761c9419d8cbf245600fc1cf845900d20b24053840aa3871aec25d84ad08ae39742c082c90116102a40fc625243a48041ea83f700e224bc10c91c7051e391c35d83ad0dda1c5438b91c324560cf4209852b23c618fc4379233103e2d0c5a88b1716761bd457a523395e62ce454b8ab1162a296453d481f903e467a915c2ef233a17ca914c70322f940fe90083f7238e48a2206cac3207e2a0a1eace4707aa1aec10c840d0e0a1c6c0fc833317b60b0c17390a323e2104407d8e8a881b391c35d840d245548c63c88444881b0b0c88f832705ce149c28c840d08221efc8be515fa2be319a915ce4724021aec91587c9244548be2cb858d15c9485690a8b0885370a6c5a88b4d104e2d22916c4fd087a11728f7c57f23de0c12915c21924531ad48fa5223a3360c9c27e91f1233a17c290ece4704320f6c35a922324393f8e5528fe31515489e5968b2916562aa48eb8a8ea44b0e7c17652238aaa48862ab921fa436264290ed20123ea194c006800918ce486e3e889a2a4330d6c56451ab84da016a8bcd179235620ec57152178fa238da90acaf70b162c62909cb4515ee2d2c58c8fc71679459e3a18b469c8f391c10c91669c3f1f3c70f51678d6a48041f991c7187e0fba437d1f710de459a908c0a9013521be3e691f685ff1b741f783ad0c7e02048f1886f0f7e3ed4188832905fe2b845988b4d153229f48888b489f6b0b0c82f830a85ff0fbc1d6844f0dda0bfc1948fb5097612b42c04fb58b9628642c0845f0f9a3ed28fbcb4f16822bcc58a8b3917ca11ac6938cfe9f6b2b7c5798b2f152e2d1c53d803b21ba3ed42514e47a4021aec35a821923ee189440786531022193c3f9892f01d247b43758e470e261c6490187cb0be6025c8ce8e5100ae054479b912b05de483e1a2920da37a482e3e89206a4132adc55e8a9d15722b0c54183fb14cd481e5808af915462b9457f8a6d0ade2c0a901c5550aae411e7f089909c8f47dc35a88112402194c074864f23da1bac32191e3125e203c3f986250432480c3e585f3012e04548ce8e5102a21ad45aa86bb075a1bb461f83ed050201a43df845705de411c7ac872506220d043ec91bd130626244c088f11746235c8119207157a391c533520786b630941c2920595a62b3c56c8a3915b9480e2aa85571e914806037892f235947fe08582ff022547f63e88b08a3f72d143a18b4aa3ef08648fb91fb0aaa155c8e3806707d947ee2f785eb02f624bc8fcc07107d947de35d86b504320fac8fa87c90aae47cc2f89175a33a45d409c51f58f9617bc2f5809723e529660ed8a58a3e724bc21e806aa3e30b0c17551ef81a6121401b51ed895a47aa737ce6f1e5d47ae21d848ca3d3024406c51e796861d8c59d516da2da2b7441e8b2ca3cb0d0417451e3897214042a251e19cba28928efc7111fdd47760048014a3b7167458651d98066008a8ebc1db1719475656883171545474e1618c42a3a3194c2f591cf8aaa155c03551cd9f5a1fe28e5cd2d02a21fe214dc29b169e20845a351c5882e47128cec08d233947265a48ae1108a2cc27accf591699471e2aa855700d1471620a86a0a30f461c5a88b49105a2cc28e1c281051e0e7c20885010f7d470602b8059075546fe5a88b49105e2b828decaf516862cec58b8b4914fa15bc559429b903e0a6a2b7c0b90add39be7518a54843308640098e6f0d521aec8d791bd001604d40c185f1125e137c123845d0e761c1c38a8792a37b0b4414591b9848206ea8d7c3e507ce002a8d5c82122f145866938dc89cdf1ad410c91af097212b425d86ed0d761c1c38e845b0e321c548d5892f236a002c8b08183236a002c0bd817f075a160c2f78b550f9246e43c9873b036639bc1f791a3208e46848dd899b193a0e7c17383110fb22c143e88b4c9cdf2d540bf83ad07ae0c2c43983110fe6411c8d091bb1336268464e888d0fb22d1c54b8ac915be2d341508e6ea377200c40082fd0eb6431a8dcc7c9236a002c8d483dd03fa06ec39a88130bda21d28dac28f198946ae8d591b50306002c074828703761f242f981510ff246de8d29168a36b17c4095800b01d20a1c0dd87c90bd521ae43587bea2a7454c58451b3911a43728d8ca8121ba29928d7c01308ba1aa435d805709fa46ae8d591ad830605ec2f851ab801e002c0748139050e17cc3e481baa3530fac1f4800aa33b053c09c4be796b62bcc58a8591165d20de3548be6906b20dc5a7883516a12f9e16687ca90db2c6459e8be715ed18ee29a863a8433004c35486bb043213642728f3708ba1c54436518f9602238458150a98e862d32436d17d0bdb3ddc3fc440fa1522a3a182c54f0af9086635d86a9043201c40378013001e46741fb83f3059a46ac2f68f370666015c02c81390be2189432686410a4e1ce412681bb03a20c147c987190e36011438986ed05ce45fc8c3840f0b0e463443687d122b72c044438afe90db463c58c45ed843201bc038919d07ee0fcc35d86a9075a456c2f685270e7221b422d917d23470e943fc519b873e0c9c173486d859a004c22e90cd235117b68d5807100de004c00785ed0be204e402b805502a2053422e84bb09721c7434c82bb0ff22d5443691a10862) (q (ReplayFast.packedGroup 6 0x8f402d86111021493e2ed87390a4e1e4a925c41505fe1ad48da8c3f249526b64d68abca4971b741fb481f903a20d41d1886a90230b0c69a921d10e6207a20ac2ff0d6a1aec10c850510220d8c79b84149ccb214c65d48118bb6204439c441585fe1aec35a82190a0a0d8c925861100b632045e684b9082a155c2ef873f047a3d2220ad1b5187e1b741f68e65073e105417382ef059202b2925c21905fe492c1b1c55506c5492e17f86b50d7608642828bbaa493002c5ec8f0697772eec3e485df243a1ce439f862300b62034907c2650fe92eee3e58bbb05923d2240fcf690c451b763e58bbb0592019a1b1c01109ce0d8a1cdcc81179a12b418242ff8d761ad410c8505073617640c1881f241e0bfc36e92490c82184433f867b001a016c143828104da31c41cf83eea493060c32f8c3f1a7d1b760c185d90c7e1b745ca8c3f249121ae435886f165a20bc56b486f905a20c456e486b96662d2c4228ae28dbb188c0ae815f187e0bbc19f83ee85ff483c40f845700260e6c0c182190d76141492582ff0dba2e54307865f00e20fcc12883a3074a106413646dd875a1bb436e829b10dd1b761d686ed0dba21aa33ec6410cfe19f4656800c90d7060c1f78d3f07ee197c14782810cfa21aa17fc81f0736060c10c86bb0a0a1934006828705020bfc8ff8b94882720ac4138adc85ff086440f8505073618fc311815f02ba060c326800d05020a3c8f180e92496483c22b85d90d760bbc17f833b08261c92925d20f103e10ec10c839b0d761ad4282924b249d49461d1923aa49f060c2ec8db107de34fc1fb839f0cbe0a1c140826d249b184402d524b83061934074800d051e1baa907c81f08ae10ec1cd81830432189435d86b50a0a193c321880f1022194c89580e9001a478c3758cad0006188c0ae815f05de483c8be481f8736060c10c86bb0d6a14146408f370e2a207c8db8b950c1e492a924c3ef07ee0e8c1d284192491492e7bb800310e634d420c83f724930a1c13651bf858e0b2472e481f901e000c8be439b84320e6c0088555103d45e68bc91bea48f2b945818af916122bfc2358dc2a4872c049218b08a48b0bb4173832b01591b7669a86dd10dd490e5f28afea43b05740af82ec9a7f01bc69f5201865247c225fcb4315ea2c5c59d8a3916910e6e35d86b5043214143768c81179a3cdc25f84ad0e0e1c7438a839b236e2e5430790d707460e9420c841704da0b9c14382c704a1466e3e78abaa1af21cc0014415882a105c34f4d358586466a2c6c5a70b1a29ba1cdc5051e6e17dc227830524022e543078b55073648f491d90d7013a49045828b41152e2ce45588b470ac634d48eb50d7a4762d5490e855721ae49065b2923f8f9e26245808b0315fe2a245518ba323ad48f642683a2a43b0e441f68287050247fe7bb826c8737183c30a8b950a0a0fac1ec83e903460e6c3e48557247647fc0568f7706560b9a8ffc3ad23fe487291dd21f0f9e2cbc5a3884515bd487e5818afd108a2b4290ed21d21af435c4bf521d8f9e2c0c57e8a8914da2b44888c323222148062828f3722f9399642b8e64a3570cac8f851658e8625b21cdc39b0bca1f2a8afc527001932b61478cac9c8b3914598883115c13916412882315ad34fe03883f6903f10f41b145e5859a0b3c035439b872224bc004836386c617d21c8c06f02f624bc2fa436382a605ec09c42198722391435a82190ff20e641cd836300b613f439f421987221ad48da8e450432457c0c191c50bca1c6422b8f488bcb457c0c18e4507221ad48da85e5043248b48b28527001a34fc40f515f87221ad48da86bb1c8a08648338b9f22be3f9c4d1806b09be3cdc3e78f068bcb1ad47228391235620448b2873b0bca0db43d051ab9c8a0e4410c9067173e487a8ccd03b05d9459639c873d0f8a0dc42f9515f8bd617c43e283710e7d207e004881e9a7f1c4c69f4e4587221ad48da82191c8a060c520800d08161c640c1921c9c8b0e4435a91b50432419c205845b1fce39142f6921e992b325475e4e458aae39140044fe782f6019c2ab85ee881748b4205845c915f3034677440b80b23de21eac28f1cf222ba1c8c2190d7648041ea91ab08161fcc3fc839907360d841c8805b09fa116c22c905722ca00d40198625101e0fd418587dd22bd207e7f389908817086435d83d52356480435a840b0e261c649169057103e46648c25239932626444be896d002a25044a28821246f475c91acd2717c9466616587cb0aaa411a40fd05723a200347f08c668817086435d83d523564804205881f238a47cc7a48555001a17cc1b2813106de466290ec00d00123d22906cb9f23e617aa8d5c071050e0a048e3892f20ae17cc0348365026211648d551c58012147c82b515f8d6a4214916905712fe01ac723870324614366165906ca0af155c82b4e4792fa269c4b689550dea251240fcb9f23e617ac2aa8f48881748041f2840b0ca62e24006800917b1102e1f29201173e47cc8e8915e87ab391c86c921d1c8e1aec35a82190dda0f5440f87130e0a1c6c38c91c50c4a48041fb8071125e471c1d6833f24560e7c22c80690592102c05392290c7e4832919c7d1237948a68c3903f1006266c68d91f520461f445808aff1b922a228facb4315662cec6e48a98a38b48041fb91c723e9470e2c2857d0b76244a81fd1fb16a1) (ReplayFast.packedGroup 6 0xcd2205c3b51d790cd671f922d08ba102c099928d0e72015c280800f0c8a1d4419a8587233e4ac43e791d50fb14ac64c0898d181a22346ec8a83158e2adc54e83bb1d792d9611091b70ff23ae435a8b650e2e090a957cba30f493bbe7978eef0ffd2d963f987f91d721ad43928b651b954ab68fa8d2722f92eee5948ac117762b5a955c2c324bf3aec8515149a54a2d3a37ac62f0de91ed640191490f690c360428d17061945263b192a29ca7394c8a48ac498d331a44cd4d3f9592497c69f52a98aae3c3213dc27b15994a9656492a523ed30d62a78c34a54f2b2c560860715754a961da8adea5472b0c1da8ad8a53f060494f52a187762ada8b9d173169d4a7e0bc85f0a293343c5634cfda2921cea4d6ccfd1b122b2c4d68ac0813f139404f529d855209b27a0c31b1e8104ce71f922d08164a3439f82cd194204cc0c085f080e7139403952958c5e2af2777ceef15b947b6161832905cd090e916845d08161ce439f91e900ae003c121806f0f253f1e0a88db48db7139432085ea84431ad410c91b70ff234041108fc70db6434c0a88db50f95462659a8aef1d6e462424f50d38bde17cc329892e9f8f46dc3fc87f30d6a3f1c4058b650e713f1e11091b70ff217ac5b2c4fd1eed0d5e59487a515d508868db87f3103a317468087f9247a1ad410c86ed0f92153c2ab8b5504420d5c7d68c8b0c4a194c40591ed250a3ae4392928716ca2d045798b39162a3f1c5a34b6596ca260446b87cf25253fa65878d1f14e93f765888d1f14ed3c363e4830f010a4a5401a4c8b903649ec2f843578d6a08640298eb9251908868db8c5d0a9e2d542ab87c90ff20dfc3f9881d1a0248f435d86b50432113c376806d0caa1b6c0338fbd2286434c392922d0e7e17c411681b3022a04cc1108ac915e62cbc59c8b15168e2b7c558853508d60ebc24f835711de2472110cb65130626244c0898d11e2248c46b888d253a3c341a082210f9e00e45728c8b16053c368728fdd157a2c4c5698a6f1fd23c327eecfdd15e229e4557918b1bad3f7679d87cf15ca2bfc7ee8a6ca53b2b0456b8aa9075e0d5a869c7f91d73116c7bb425984b21ea22cdca6d15123ae4568458d8b1a2c54582858f14f516362c68af90b3629b2279cbe715e62cbc59c8b15168e14d423584f30da51b6e32a806d00de1aec35a892f0bd61f242a785571036019c3c787070db611740dd805921a504be004812f0472016a79dcaa115522a9429a8f3a9c5f0544717529b9746369a463c8c712c54a6655e8aa515a60ebc7f15297954231cc5554f3b95423cec55552958f9207bc187529395fe2be457e81d515c94a465958b8d16514a3e3e48e67238d3a167428a48a51b48b420591e900154a2e56e83af155d49fe93f8aa2a5130e844395287865249a2942c445146a27f2941c4df0bd94a060458032a4ff0ebc568527d8c0e2ca2121c1390486149c2f851e98e720a2439f4e799cf21d6c5578cef158d39e65618cef15551d863c28e7884731e1411c873a866b17c434c8173027107a63b081e9060e0c3c19a91e8a4f714844975279956e0eec54e4ed59daa0d6293bc5810116397293ac6b304861cea8a2c6b3228904ce0bc8133061e06cc0334cfd95c62b4c67e8ad6a4e716043e580d30d6600ca932c5eb24ca17ca938d19d05d949be58b8b3b18e62bd2936c7c9061e0c1c1959010a4d72c4459587b5193549a61848307006607bc68b526787862a8a932c17d2339498e23885688ec300243b08085061d49865978a7b0b422c1292fc3c31561496656583c3156545f65658b3b16862acc3b18b7ea1b307ec12782909a672b2c1da8ae097771d8c6c447b5958a0ed456d47ad801204e233ec23d1002349c33e423d847a1d6c3aa8b348cfb20044ce8d9f0f522cdc57887a5162508f659b8763167d086611e821908820d962aa8d6686c31904294421984321414699823d043214141b08555087a10ec8af83910d76115c1b28b950c1e0e643fa8371001a19f42a68bbb24b22034294467d86c208f42aa915f07221aec10c8365172a0e641b884411c16340c86c83f486cb0d8411e915f06ca45f21b8c287050209b21b2c6bb047a0d842aa915f072210ec21e82190a0a497c308805b0cfa15542fa837106ca09b43da87aca4bf0864282823d0d764976311815d23313fe61ef82cb1ff1496e2fa81530c45457e220843d0aaa1cfc8da8b7306e217d40c1915ea4b30f94329800c995b08fc39f47ad8f6609b465687ad24af14a40065255962218bc595525387ea0e460c18390a46f193c1825199858a46621b0c219047a320435d871506c248dc5dd524ba36a08fc920c73b0e7e13943c952378c1e46da813c3710be93d260bf8d169a7f2d3c5a08a9716722d1c91b8ab097771414162921d207a188c001841710e50e6e8138b9486c3086464087150e3a1c1c35d86b5047a141437683e507a60afc17f839b1776184402d823f06c21cfc2ef87a087370f941e982bf0a0a0e6c308805b1ace155c81d826d102308ec7a4436186da0d84136439b87c60f4c6b385570bc20e6a20ac23b12fd0e6e3e48b550a0a40ec90e837b00b608ec91d924112fd0bfe327839a847b086428286b50d760bfc8da84151e6e08f220ac3631482060c006423d882a0bfc35a91b50d760864282924b0bbe320439c873f0e0e1c543c991cf1a7e))) (q (ReplayFast.packedGroup 6 0x2f646458e67037541a601086bb009e08647c99057058a4ac43f085c102b53d5e2f3837c8e6304d432285f08043013c10c8f9320ae418416286ed0d6a1aec95887130e0a1c6c38c8f371c96015c02c8501179a1cc401091c910e231c43e58bd9a07e3f3c2a7917f23fa47543e883bb15a1008672590611f9e0b145ec87cb1d4e40bc9018c8b037607447338c61015e3d5c59d8b1700422bd27abcea70fa2440c57f802115c9322e1b5824119163d5c8344e6783fa06cc733837d0bce206a817cea720ae28c439f89a312aa251400a8991131e269c1b586070be218947d147319c96415c83082c504420cd48e4902f180217cc1b586ed207e1cc40e881bb132e4a1c91c51fda37208f492388010fa2266c68d84bea3ab2a8c3e88ab2a37347f45a8502f866a1244110861f06c2392c82b82c5205e19142f391d506fa1cc40e891b92273471c125502f8dda392c110903f066a124430f836120ae0b142f88697026a0dac3ee92690e6207440dd899724720eec81547318dda40fc11e917924fa44e43988801215a1d0c81747319336346c25f8cf90e6144e689c8aaea4fb2b6c5778b3516222ab4235927ca563013c94dd061236d4a1e1dd8992a37346e400550698caa002a723ce4712fd3d8e162838b1ec641a28e4ca3100d6462639c91e90f253e4e16284fd20761aec1ba88a5233204dc3c5823f047647ca7a0ca8f15ae3a0c5544c7d9336346c20642ff80e231f215dd1c916a1090e9408022809f0aec02787190e361c1438986bb0d6a3d0410c844f0dda3cdc640922d00ae3e4c12187f30ff20bfc40e885b06fe261c7539287251a462455c8ac1158610347938abca31308f46ec899b1342223479d8b3715222b647d48aaa9e77373468d9227231233fc67c8f3b23162c4a79dcd1b1b9a3cec87781db08d62a2a946cacd167a2d2c54d8ae31d062ad2943cc611eca02bc69681d10be21894909823d0ffe266c4db8d1b0ad61b3c587527d877636f2911d2ad16a1476e56d8aad166a3a0c5494d51a3d2027c6a851c9959a2cf45a58a9b15c63dbc55a44238d6a1f2a15dc04f0e321c1438986bb0d6a3d0410c8f371902090c02c80570e3248b464086bb23b61c6491682ff0e36011438287130d761ad4376833f23920bac932854f0aae02b491184230fb6041421782bb04fa09fc0dd91c688470cfc4698423209a4a7c088523f8b823ee2911c33f05d6318419880af01f6488c7dc8625230e40fc8bf8ea72326440c49b8f54a3b7015c8e091c8a3ab49a478683392021472617f8bcd05da155c9324f419e82013c42387f30fea14145ca826b0d6a3cda877caef23ae2a1a39ac5db103649ec3c2873521dd454e56c83af15553d0610c804f0e261c6435a8c81245a1aec79b805705fe1f2c38d85571e813f3e8b691c89d4f3a9c57391db15f13f2693e8b3a9e83016402b8bcd2382214c19f8cbb102a0bac0ad81051fae10ba5e6c2ed05ce0d1405642ff8f9217cc7928db4844321447e7404f8dda1ad435d804f179a46dc3078c81095a1c1c38e87150442207c17f8b47169e2ce43ad8a971592183c282800310e634d455881db1f922dfa17fc60f0c2a2e542828003074e21cc69a82ff0a9e46fc8ea82e706220cf4056808b0b06193432885db001247a47a08e2d8c4a454c729899b1a361f3c71692269e8348fc3ec42ff9a6a2d548cd87cf16122bfc5818a891e822a8a110c04f236e320438a871d0e0e125c3078615172a1aec35a844f0dda48f417f8b552476088450f8a5715922ce45a38a97165e2b7c58a928715624a261d381e4a50f0a840ed8313075e2f7447488eb11ce317c5d188a9120e08441dc8f4300522fc4367889191221d7c4514221a47a18545ca85f716d2466c09983a703ca088404e92868267416409952879306260460e8b830ac62bfc5448bdd1545088611082ec910b2cbc5798b4f17ce2c548b98885193547568df9224a1831f248df4eb98eb636226cccbdd253623a25eec1db17b92f6691b8ded0a4a123a5b2cb3b162e2d245988d9915e9088616382c917b107961618c3f0aae4912099c7cf1511013e11091b70fe61fe402787032512013c1108133236e1fcc3fc8eb9103a086443187090e060dfc35d81e515922d045a78b47152e2b7c3aa82a1076a36244d0888d1f521004558831105860c248f88307219a4a020f2d19b233e1f3c5808ad116062a241da87551d7a3a8c6c4404f844204cc8db87f30ff23ae440e82190dda07945b28b2f169e2d0457986b5089e1bb4916845d160a015c2ce804f1c164a942a785f31e4a3f1c4c3404f96721d8c5798ac906fe1bb43928b470a6a013c58a854f0be617ac79281151a5a18943268fc70f5a44b468790c115612d965a7881d10c64a94916833483cb088409991b70fe61fe40f28eb9103a1bb494487171c16467c3e78abb15ca2a2457e8ad1076a0c842d48c6924851bd65698ad90dea2b3a0f2c221026646dc3f987f91d72207410c885f10c61c9430f86bb245a1174280833509220d840f287cf157649fc92341e58586480419492650aae4a1c76380cb03c90cd62a7863f0bd504ce8db87f91d721ad410c8b650e061c2419a8a97168e0e843fc837f0fe6207456f82a1159248b4099873f156208b44fb433596ca1c243818221236e1fcc3fc8eb90d6a086437692890ff20dfc3f9881d10c6) (q (ReplayFast.packedGroup 6 0x348c48441172a3cf428c8c3f0a262da45d7cb3d15362d145718ab5159a475c5d28bdc96d3144c965899b133e239c68d8d6900e6489c69786a195122bfc55181db22b5144e54a8b37155e076c8c644418e361c14376862302ba057c6b38c3f05de0cfc72842a7871e0de2132c02104ca0a9c4238002856f2bbc5958b351f462c02155cab915822aec7d18ac2854f027c282821900420994110862302be057432a86530206176c2ec8625089e1bb435a86bb0e0a1c6479b800d23d230fc15342a990fe045a153cea7139e38bc1774265813e09943078b95054e110400982ff0206008428286bb0e0a1c6c92782a904a23cf415f91fe8553027c13285dd043231d2153c09f0bba086415342658206008404f85db0c4a141410c86b50e0a1c641328c7f05fe1ce474e845c854f013c25d8f7105a62892132c0210e321c6c38286b50206027c2ed85d90c4a141410c86ed0cf6184432086450cfe1a0422e805b2312003400992130c3e4ad44cd8d1b097e0a9c0fd8c7123fa1f4493f840c83f70aa45fb842d03f6099414842a78e364b6a081c713004101ce55c8a8715da2a845ee8ace804301cc3278219013e46dc5ca802125be0aac30786150a0a110421d80110d76115c08182a700063ddc94e8872854f0a2414286ea82071aec39290d7054e0e94136828522a20cec65f80ad0206109a039c2ab236e01cc40e809f0c1e4942039c2ab013e46dc3078b9500e60084220843b0c4a17dc10c844f0d76115c15b86530caa00342898789219e1bac3f8863b850a4b3a289cb550a262cbc5828b1516722d1c7d18af28a271f3c5818b0115ca2bf457c863b15fd0ade04f91b70c1e0aac86b80730556027c8db860f05fe4b7410c85050042004c21d8457056e094435d8b950bb20e9413682b30e4a36c489e42b7972a177435042ab813e46dc30782ab056e382c96942b780e60aac10c809f0bba46dc5ca8021056e4b7c28c826f04a6183c31285f70dda115c3818e0b16d2278450f8a57165e2c145a78b3915e62b7c3da859d192e267c6b485312016144c3394b698e0646dc70587170042115c0398219013e17745ca82b725be146430786250dda2da43da899b0f9e32745448ae515fa2b442d4905896d30aac8cf451987322eba15bc2ab013e46dc3078b9500e600842ee850504322da440e92d3074a0adc21685191e250aae04f91b70c1e2e5401086530caa21248f1800d0ef60aaa869c2c324892da65aa86250dda115c38b87031c161a8490a8981229204cc5b446a187322292039c0210882004c04f85db0c4a14142fb821916e62e2c03991e90ea2481496f800d0caa05dc3508f7900aa0994130862321a638ae5aa86ed08ae1fd440f8873084e0c448d087ff1336267c64e8d690fb238ac3378b470a6a2bca869cdcb0fe91a8611f8b95236d12ee168823b06f9027e01080110aaa10f422084bb013e17aa25dc7f90be63c943e583691f59027e96b8021087a110404f91cd043212ec86986a09faf214c2168fd71029434e32a855521a600447d68221087a193c3128441089e1bb435d84570e0a3a9c4e78c3f245638be1a2920a8d4312ec96b8625004210f4220809f239a0864970807100da1a8432f843d0aaa1bb435d87050e3611647178e51065a4aaa728d03f230e394c4cd8d1b081a39549144e2f867e0e7c91546a1a5c201c421e85550022115c22c85471c5e45e435085f29c5f18fc31286ed0e0a484c95a899b1a36485c25f46a190d23944717814d0fc21a82970c625240a4b7474e92df8c9a19440064e9d80261c6c38281f9230e421c74e52dd8a4e1e42902c6410c8a003279dd20515b512ee010855509753a76220843b0026477c81f92b51336267c6b486ed1a36489c22784571d4e3cec59b8e9d15fe3f2469752d9858a0e2c19f92d8a5b71104009870508b2300430f81fb00b608dc148826920854b661ba827d08514b261c792c900b54b5e38991cc9c5f38bc7284e459c8a2d44599883d15c54afe2c5858f14d54a6e3ff8763257d4736010843d0aaa004494d91b70be63c948e64e6982aa39a296acae50b522bf290acc0d11ae1ed457b8b19167a48546394ce39546338c53647b58f6a1ffa88dcb47105e2b7a209c41322354b4e9698b4f15be20c459752d3a5a620ac4148ad6a5a72ccc4218ae2a5a311ac2c58d70a59f09fc13652cda0760dd2965c803257e343c73352c9846e4a72963cab107762b7a962c5a315d54b0e4a78672a5830c5c18d8a848a33146429387bea57f2b6c2508aac813f1554792809f23d20032909d21524254af641c80149b4336843ff52bb966a2d145778b11165608f4793cf270f494ae64278d6ea56f1cfc1b987ca9be70b446f9436785a60d9c83ac06920e90dae1b5873e90230b4440852b5847a1ffa959caad07762b6a958c13506f94a1e16987caa4fb148c29386eaa15b1abc02650698f9640be1688f9296cb2cf454d8af716322ad457183fb14fd273e5b289cf097d3e4e034806b00ce48c2733d0ad155d322e56c83bb15552f6694b8aa49023091c1be44bb858a108a010c04f058a08640108505190240ec35d871906ea2294176813710221e2a010c04f20c2008438291b68043013c16282191f26008425d86b5130e415c22e80570d763d8c83090690b8a171c389871b0fc22f347e7902f05d61f2c07d920318c2) (ReplayFast.packedGroup 6 0xb0c36182eb0d4e1aa41214be18a9e48ac5f088dea49302ac17752419276483c0f79240a48b1614258c4b10afd3c5631f83049433070436143058b0e153c1828f150afe27b450c85eb0bea1844696522b8a9e30fa914d0e91b1a251290ad02b1b1a264a907c1b31275482e58a858b160947fe161854f187e1a9c35486b7048644fa8f1c981181a26245d18ab915862b143b18cff0f4a1ffc22f8abd0c4a153c46f8c3e9ccf200c3ff8e670eb6322a8e6c23d100147169638b4ea31b2bd4572860715d545be8e28b9e9c8f391c8e84e618ca63982825c36f09c217d210ac021236e0854352918c91970e6c3f94215a39a1adc35486a70f8e232c8db904b22de2e541cc87f510e62f4c10a8137082e3dc2825c60f20c131e61f083df0015232e8d091cd0d6e1aa435391b71ffe382c96987150dda232c858813713b231d494080a7075a172c8a691f69197473435b87c7236e3ffc70592d30e2a1c5c3769061072e27641738e2b06221f644c08c0d119618942ee904b18e9232e35486a70f8a4b4c465806b026e029c63a85f5069e0eb44f6912118f1232e82887c50c26359440f88caa39b46dc010918da2b61b0a63ccc0d18f2431c5f292549c9f0b4c727515ba0c2073c5ca51518aaa45228a3c6a505a228c4123914709be139439d81c500b61e4c09891b510214526273844d0e7214948c451479462091c0dd84e50e760a343c947b3858a04dc3d98b9ea1af15542f785eb0262136c02d5039826e2e7c7b883770bea3c4c0af8fd989fe188a23cc47900d53f1619e91469e0f00247834f8f9fb2188a7b1c2cb20711dc63b88fc49c1b46d47064f138c1a493274ec9ed0b0926e60068d1713713946272876f0e71237e890881e854b228c46f82a49c8f13840354e2f89c2003269ec0591a7938ae96a859f258931fe5478b2b1b922aa2465c6a70d52391c4d3862f131d231e90e9244903f027c2c247b38bea13fc81d8735914a0dec143824a843342c43e586c30aaa071c4bf409f8d4e1aa4019404f967233fc5a0402182061c1402780210432040c40b91b7109a027c3f88b952286206c93d8787004e3bdc35d87070e12320415f80131f1e13ce2aa800d026a17d2027c09f236e183c08184f3009e10ec30a8555004210f42fa8d2d002204e461a8b5502e601b40378013172a14142fb82190dda1c0c40f8db100063ddc439913d0ea21e445c58261084e38ac18891730fb246848cd8981181a1f3c5bf8aa289e7027c8db8b950732183c30a81030a0a1aec38187070fea117443980111ec50ace57b8b3320062d2a081c02104320acc27988cb013e13cc081804f004215541598615087a17d428287131e7a1c6c008813900da0afc009806f172a1aec35a918904a247fa279c2b30206013c21e85550042027c282821909e6088492d463b8c7607e2279c09f0a0a008435d8103009e155421e843b08ae0acc38984f30e36004c00886b504321bb42fa81531a5a04e402d862300de01b40b9918903f2094439a88690d361f842158269085d1cd68bc82bf04da0dfc5ed928d255a47f43e88e55157513ce6e7925a8567040c0278457087610f42aa843300221ad4010809f0bee086422786ed236e185430785f5022a04e4037806d0566418c91e8b550e6a205c40d881d0ea21e3c8bd8b8b045a30fc3d989e114ae2ce45828af3162a2ac459784f308d614d47d18e230c5a2ea23d9d19b0f9e2bfc57c8ae524fe1e94463835e8e6b212400142b38206013c008809f236e185421e8555004217d409c806d00de183c5ca845700261aec35a85050566435c04f91b70206013c35d8013087a2e5400886150aaa00842fa813900da1cd444e920f17151cd635d82510a0a3ddc3d98002874b3ddc92242b39c160e94392918905663e3a340ce5504f50d9e5628acd15862adc66f8a9c84cb2a2c5878d311549040e35d86b50042027c282821906ce040c38c8f370442205c9168555108e496a081c36704ca1aec35a809f043246dc5ca923d07321a0438e81030e6a32b2081c219013e46dc5ca8cbf0042040c2f18c7e997f1f242f08f7098ff0d9c340845704ca008410c85f5026e108c168881b00d62da6034878e8d03027c35a850506ca11722a6c7cf160512ee57e853515c90d9e35d86b50042027c28283670e323cdc91680110aaa17d40a984b9a0760b145e6436784ca1aec35a8021013e141410c91b7172a185430783990fea21cc964854d095a12e422b83670c3e1a0422b8d6509751536916845d0a9a32b42aa843b0c3e17d4294813500191eae03392488d0314a42ef85e3020512ee92481350976019a132c7130d76008404f85050e2a48b422e8555087617d40a9813500b646dc1cc87f50f621eac13287b28cf72a240ed8aa28bb34664162826325990d9e656823f0bc6139425d8f7106ce0de228ccaef0b522caa132c23724ad07ee01b80330b05040e2fa84bb1ee20b4c8f9402180421c140fd8219013e040c40e802104421414389871b00060992220cb2b108a2b6a132c6231f9e01540ac815f1fad07ee0108103013e1414389826504321ad435d871b03f63cda132d1871e7a21aa0fdc013103a176c307867b0c221904340920522f2016c8c4861f03f5040e010871904ca1944326864f0c7e0084081809f0bba176c2ec86250a0a17dc10c86ed08ba1ad435d87050e36)))) (q (q (ReplayFast.packedGroup 6 0x1c5402780270ca6190c5c4877b236e21246808d03172a184c134929c804f005c564871515e61c5c54b8b39009e46dc424923d1e922eac56f8b15004e11ac96b52dba5b62ce2975c46b1b31009e975802707d63c1a975c3e9004d4b5e6cc8ab0802f013c00b8f97873646da728d2d700d533e61f3806717c7155c67c4b5b8d4a394200bc04f002e15166808d03074e2e5200bc04f0a8a1c5438b86ed0c86193c5ad86550ca618943e68b3b15322bd46338b1708d61dec5f180171566369c18d8ba318092f8e5ad8a9915c20c843ec898111ae49ba2a2c7150206013c8db8be310924a946808d0317562e54309861504d209ac2a286c30f7e1f14353877b004e1eb42758f96a5d313fc2fa52e78cf60bd455152e595fe19ec67152718f8a1adc93885ee84a31aa412852e38d4a46d4970c73b13921b0a1cdc84907363402952c8492549059e0b388cca5b72f7455852cf87d60fa47308f069e370e144788f1a80ef293403b8a3a9e93193c7a492cea5af2e7c932cd3d0f653d262a79265248a3984013877b1e914b565618abd18e62ae23d6c7ad001a3412967c54f0c9e499473080270ef64b1c4dc52cd87d22052964c3eb18cd4b1e327817f02f617d4962d2451d394b063598068a55708fc94a52a58eda204a94ec5450f7d1cde3e281370e6e393a94ac73b0f8e0df2941cb8305f549963278812a4b70f7432a8818919f155446752578caa3f9a92ac3e7235e003400489a2921b266c47389848b5b24345f245a78b5a169c57e4fad8a9e17bc92280911f592eee94a8bba892b136426d8494a4a33da43f951ff8a561ea2213c39f084d478e12381ba9d732d245708eb9159546fe0aa815705d137be6f791be9fb317d40ae8fd8a3430b441bd5163850e0dda891cdc705f5446e11b8374a22f00347b346f58dea17b2847d057134501f6166908e80ef01f403b8a4308d6129284ac38f0fd940e603584eaa04f004c35891169d8f137c5184e1785a640e470b80089cc7398c26f873e9d831ac42738e510ee213ca731c2c51d82016a716c7c50bbe32b2712c31f14a1376e813873c9b0b153c09b82d32072316c1be8651048a0022359c6b31cc534fe5188df309be0e3a67cc2d320711da63b484730d9933761f083df1e0d2f86162903b0fd92e1603c807b080d27ce0048f0892cf1fb471291628fdb0ddc1ba81310fd9233e35889f28fdb08fc02d44b181a612c489047b1972a43b237ac4df0a0d05ce0b9814d829a067a27ad12314da16bc57242158f8e1b0a027c04f2341078e37a840a809f46dc027881d07464b4c5f184132235013e08191b7009e1a9436181e3042a13d41d0840a89eb13d437ac26b0d4a071c7bb811789be3de2027d1b7009e1bd408b8b41042a2b240f18b39009e08f43768adf076a36244cd899d1342346c6cf888d19f2074416187b10e3a07348fb92010a9e48ac5d68c210d4e4a023d8cadf168e46dc08186ed0e4a2a5c15087a90a5613d41bf8f7708021014309850706220c7c0c387f309b6090c53d8873038e0b942df810d018e25fa08bc04f042a46dc08182c30dea045c19481cd05d647b47bb86130d861f1435386a924ca4a0426c8ec718423b9407446f585860c9c1d0851985ce102e0e78305972a1fe208bc117134222340f18215236e13d41bf87cf15122c0c55d840b15a1045e10a81e3047a1f3c55d8d8915a1013e0f1823d042a46dc08186ed060a2ce45a38ac91a7e2d0455883c30e3a2dfc579899b1332346c478804f0d9e37e43a2846508d2078408b4425866a2cba08bc1cd168e295c50f89e10d861f1c858808710fe1d1c08b835b06fe425427a430583c608548db81030dda109438e81cd0d861f1c182833b19b90c160e686c30d521a9c11e8305133626644738d1b11e213d41bf87cf15fe1b3436787cf15762b945518ad1147e271c4d18ddb08ca11a418b90a5010e05ac5bc44f58ff21fd43078872884b078c10a91b702061bb411e84250ff20dfc1d09251060a39544cd89a111ce223427a92c105ea1f3c33d8afe89eb2abc5408ebd153d10963098b950c1e3ddc0e787f50d8621cc3e287c70d4e1aa491282e717a60c4419e8425011a09b4128807109d617d43128e2d18d2394a1b3cac716fe2aba182cdd906cd0956037864512a5078e8db8103042a078c35282138d86073c0e38b9525063de20f1d1b717c6085470587150e2e1bb410987cf15fe13d418281e30ec62c020f1c6ed0e2e1c54705851905e22f8c3cb87ed020649543ec831123fe090c0e78b950fe61fe43d88f7709e2361426681e315260c8456d41e3970a266c4cc8d1b12ca1b3c3978255046208cc3a78967119e078c19086f515ad2e163da8d89177618bc569451995062adc8f1905889eb494427a876315262ab456d851925822f745c287d889eb37644cd8d1b0cf61b3a109d1b717c6085470587150e2e040c37689e1143e295c59c8ac9152e2bcc56f8b41165e4a941da876317ca266c4cf89a111aa239c68d8d69111a2f740278cf91e7e2ac423281d105860c148ff8be101020864188862514f6021c01d8a51032221fc109838309ea226a182c30517cd49564c48981174630346c487b515ae18943178be115a549462068d2706cd2f8e3078be2a2931a948a44f159a622a5a182c5870a9e48ac1828f15229a1a9c35480d323c149360e68ee28487) (q (ReplayFast.packedGroup 6 0x49ac37691fb23724c6441092e0a3f74abc8fd531b815e008a957d319255e1d0c57752afa6320cb411e82c30e86090c5808b11038e11ac2c58023015e15b49578938a6331f445815317a3221d0c95d531597b631840e883ad246a2e328c8cea716260bf48c85313820649ac8a851498d4a153c82991490dba1f2c2dd91411846161290aca9f242a4c4619f930b858e2152970c7d12152491a8a8c6a50d8645440e781c71ef2139497091c71b1a01a2970c79325c14c2668d87a515f14906352871b020630fc2ab85550d8649040e3930780662f6a8a2c32d22894b1e82987db102e054440992c719860a3c4dc52fd90a6205c4098783004d4bae57e883916053dbe5818a8915463dbc568526b8e2604e27f2c963063202e47f2526799462f7292dc62f1cdd448e6eb80b90632448c49e52198b823a2a2ccc58b0b3229b2900c1ab0069300e2358c02a3f30b0c88f9268a0a7153c829857e935b49ac3b189aca28b3c0485150fb95a22aec5728aa31b322a22854d267157519962d9854f0cca414e2be89ed042d3f1e580876316113b364738d1b1d993eb65658af515322b849758ab29d9b1e940394d0595a22b9455192eb15112f9e3c18e42827346dc09c8a19903a49420a8c81302a2205a128c6130fe508665d58f0684274bd492d4151a0fa323a09cc01702a22d1c1098b41027242a210bc5eb20a617d209cc15104262d040818017168e013c3769305247a2cbc56f813904021c745798217160a086410f907d0f1e323c1448283102e34145ca87f1039609b210fc59d0a6a2ce43a98a57143e278458a87a508d6258468d8d71111635a44b986310c5a12943d4874504b2225414c8ecd0cf108663e28a1916d1085e0a8804f002e084c9828b2f168e04e438e8af30a6a080491e8adf16722d043a98a5713c21bb47e38219042e2c545f387a508d6256c4b08d1b11e2222c6b48973094a1d1412c88950cf217dc2f787f9022a0dfc90c42198272040c10f413982a2013c00b821302061bb4392821904a24bd409c907d248a4bcc85882151f5904e697a8a97247a2b7c9828ac916822d1c86a8139191e2d4c61f82c321624bcc18741398a4a148428d85eb0bea436c30a8d2d027236d400790e58656008a128c151152e086400b8725009e48f456f8213260a2b245a08103168e1bb410b90d52612094477285ef0bd613842f2919d0a2a14743e590db0d6e46aa10cc15102061f242ab8218a1ab2ce455892db174a475a85dcb950bbe45127e3c3ad10353b96984930d1e0d34661ed83dd1e0d054600b91b70426040c0a887c51a324bd45b48dbf172a45d40e3928f0f1d36fe0e286c29a3305443e291b7009e48f4081881b042a087c2ab85550f921f143fc86c3038e0b7c7f391c70066008c1f6421f8f8a36fa10ad0fb172905468db804f002e084c982923d043e4bd410a87251a321fcc2f785eb101a14845a98fad16aa1fe48ce81151f8e0544696830f23364bf485d4d19802e46dc1098103043e4bd45ca8613039e346210ac04f236e005c10993050206087c97a923d0dda1c7477287f30bde17ac4068115233a148468290d5039a08547159201212e43943ec8989174647e497ec7cf24fd435698881e89dcb005c8db82130206087c97a8b950c26072c68cc6c30f8e1a9c5ab85f5233a43525abc52109d5087e8db804f002e084c10b821f1a3217bc08a930516ae48f440d83ad1dca467498890baa5e32cdc962cadd155e2f7454a5271966a2b6c5568bdd152542ee37687cb0d6e49c485d837f0fb2260c4c688f1111a0d6c96250d98026436471752c5958e2a0c75e8ab69a33013c10f91b70bde005c1099305042e346440d871d02061bb400b804f247a2d5c08a81cd075a3b948ce82152403425c17690e506fe1f644c1898911e22e8c1ad91f894ef2cac0c88a76a3f32b0c5638ab9158a3e9c55e4d19a61246743d6c1cd2401087e00b91b70426013c91e8103172a087c12883a7039e1b0c3e386a70d52353c40d82ed069e4bf4053806684a32e5430a8613247a4c2498688130f5a0afc3f8930704a2179468c421f972a040c0e586c31026206c3f8837104a2087c6a74217842e34162f785eb23964b1210bc04f261637b491e86130c2a085c39292451a5a17d48fc8dc11a0947e66f6930d01a60c0c7178bad0065085e40987f10c262e546f6923d02061c740e586c323f20dc43e386a925e2237c12891ef043e085c2bb830a96d3155c2aa91cf16d14c467e387f8a61f2c3c3a98b12a3f32e546f6930b25f93eb67d687f89b8301bc8fc4d05a48a34142dc8dc101ad4c361f4881aa6174b1c6f6530987d6206a983c06f0022138409c85f4842746dc3528103042509ae135815100b54c163078c5ca60745642f653018f8a177c39c52ff8c420ebc80c52fd86e20fb297dcb950fe207248f652f9865603628bac5570f9214848e785f1038e45d2612cc2523b54bde2928521089a01aa97ac06f00da1e3a42bc857203d41f6292907ca5e702446e085f509fe17ba978c6a720a213ac83150db8b92436a977d0671a7a409a6a7c7c71a9d4b8635292e0825f49d40978068a5db4b8c40d4e438d4a390a96bc1c700cd094677186c304a209b2964c817051e4b2294ec7831c853e5e0ba817f0221341692292371a5a11ec682402787b60f746334017802e3e5c0274017802e) (ReplayFast.packedGroup 6 0x3ce2030c8bd16762c5c09c89ad10aa01847d6832d0586442c3e286a50d4e1aa484c89910122008a030cb3b16922bd43788b31160e2c5c2c48139039a36d403089ce99a7076c643c8e918be082a42acfcf16922cc45838b170b122b8456588551566321c079c3af032202e418a8cf311d6239c45f890701e64374203803915320a4c6694c87a68a29f24d6cbc10ef61de49988c66917b124c45e8c871d4e04e49a4934f15822af4566862f135a2fac96a534f990e22f43e8934d9c8a3a9c57e8af915a22c2457283b518054d2e91686bca2170b0c61f8c2f0aae155488586bea6931a949a448bd8fa222f2101ccd7109e080a6dac6a5185d22f66438139117a4cac4278b031aa61a9461f85570aaa2ffc4d148bd95fa2b4441e81391b6a22f43528c2f24354d2635f86bd245a4d1e8f490fb93921cfa6dacabb265e2be4572846b1aa62c0c87d884f069a1f92643c1391b6a1f446434f5d9eba17ba643cc870b8624b2643ce4516122be457e8abb15a20ed464d899f1ad218bc8b5932f14da0cb41618feb032209ac64386729b6b36d43e88abaa68b0d1479c4db5827236d442ac32d05863ce442a826b1fd642649a1c6a5187d4d067368678a67f1d0c9384d159a2a1f1464c85490a364cd66e0881a9b6b4cd43e8933a872328a409c8391213209ac3e382c91b6a054c8f985eaa13317bc2fa8d3d09fe188c84c815d05d21f1c16491f3a3e61af21c8c06f25ea206c0bd83910bde17d427f912f09d54cf60ba81a4a6772c0c7b7932f26730d3479c532fa4fe2a8c5688a6d062a4cba99bc6a525de1b7299ac84f02724cac427881717821dec999c3ed2663213c40b81390fca2f043bc88bd26621f142ab855517fe019a998c17b072217bc2fa84ff09d61a9c3e582d50d814cbe57e8af915a22a8c5368a4f194633ca996c54f0b6615fc6e788511a493a6e43485c11d354cae19687e499e70c5467953298172076c7c05323a4362bfa7aec5f51a7a13fc84c8f5d0c454706568927f26462a8a74ec54f0b6e26e40bd817f1d3a17d252aca55157509ae99382e905d6470413549ad9c8a26b27f5c2c30aae15547f5920102b54c9e046814f01594c9654d8e99150129565838b0924fe2a245368ad125ce328c52a5323862a293a92dcb0716122a2457c8a6d24b62b42990d17724dd4bb67538ae515122be425d8a6d08d64bb298fc46b0a6a4bb601d8f7c96af2ca44228ad8842700442ab8b570be904e6109813925da4c764238f6919cd4bb609c82131e96084c09c871925da19f295dc0d300453b366c3846b0c5e370c1da8ad68cfb1c6479e871310d61c6c08186ed221a45448c88baf1776322c5488b2915b23ad4150867c977708f443592bb1d9a266c9658dd917754c6692882150fe2353a886c71b02060cb4161910d24514c4e2e18e8aa5fb2c2457e883115a14bb682987db24a14b1e5808b111df62caa957c3131a5549ae42c9250a4531c6c1968b6d187d420659d84938fa22bfa109c213167649ac59b90810272084c93592ed0e324b1c08186a5255e1e0c24988cf0d86071c91452eda4d6084c59d8b372626420296bc3ad20e13f8e1328ba51fc53dbe568883b1edd1a6e43485c1033a0d2c34d806f20994b1e2a792c7027148665c98562a3f7153c2f785eb13da470a8cecb490eb62d428b6c28d0e753b3668d8ecd04c928a63548a289f0b040c8a84f65902e204c6e08c8e9e1308f43a98b4496db1adc12143d7858601b41eb81f91ec9084e09c926b02061c6438d8f851e122b2c5a48b0715ea2db48b68b17097e162c2358961115215b405791fb1f5a214c19f8213102e204c013852124321f1435b85f5233a44fa90cc5210d86071c5b491d10bea1f2c90ac1531b6947ee19682c3004645860e3902c96db1c6c54c81030dda4bf43528ae105423d9c55981db17ba0c4c4748c5f16da082a7b3c71b065a4582784cf091ecd45b609c90530fb605427b3d26b242d3c268fd8f8502721c6c38c81030d4a3d9c332822110a2204c3c287830926233c78483ed0dba1b0c2ab92d69e1308841d683f91fbe215c90a800b0012444c784900f07e225527b3c6a523f63e1409c87191ece153c82992ef0f9616ec8a086dd1846301a7b3cf8502721c64081926b26324abc3c287830926233c90c881d22da20e440b83dd1ecd48667c2926b23f604e4081871b24321f4490d52af82064bb290dcf6f157548664298c89102e204c46783dd07b61e0c0058009243547ee09c871b24d60cb490b91618586040c3528c3f221b090c2ab85552217071c8ec4f8582721c6c93586ed262647ec98e8b511f0a4ab48c38fbb22f13e1698e8b5124d62d243ad81390e362a6438c8af5160e47ec08186ed065a0b0c780914514fa215435b81cf0076169401180d31322442c8c38b310a6a3df422f921915c234cc7c28eb8984b40fc11e910d1f7645e41b38743184a2b12886d187047a4abc1b3cb3f152a2abc8b08366a2173c04161832d0a9e3eec2d991ef221a442c174531da4d64c4c90b52af8fa2354a90cc2c3065a153c2be844d0fb6138426d911f00b60e7c8df842a9efb3df436651fba62604e438d871924d61bb48fd8b49160e2c5c57a8b51168612fc8bf858b08d62584454856d015e48645598fad1bae48fc53e5219865a0b0c98a8023103a486442a51fba62604e438d87190206))) (q (ReplayFast.packedGroup 6 0x472c2bf8dd10b09125660480610cca216c249813918fa0cb41618feb0fd217bc2f58c3f264e34348f882e9039a1ae47bb8495206531f6030866510b6124c0a78c7d1b7a2b3263ec14f18120184332885b10ba207424986811d3a46ec4cd89a1136e223474a8ecd15a62c345378c7d21ba0dfc54581cd06863d72766c14f09260184332885b103a21743408e9d2376266c4db8e9511ce30944d0888d22d6302409c8ecd10b6217454f8aa914ca43743178a811fd24a5a766c9b711ce216c42e881d229229d47669144a29333cc05c8efb15ad451642e8a6914d62f745318fe9839a0d0c7ae8f699bee3dda7aec2e705de1f2499385ee9d2b45ac5898a7905fa3a5274ed16b16322c244f48a2714fe2b8c5998b4b156a37fe0c88cf3062a23ac47388bf115235a448380ef1a3e100c203855f014218c41c08299268136f68b58ac1157a2b1c5338a9d158a18bc6fe84529a2b3fa45554c7d95a62c345528a6f062a2942612caf915a229b46798aa2981301843328139172a1fc46128345039e302435f4c4181f6008a612c66500c21fc45ca861310b6124c09c81cf0d7e1b143e287c70d4e465417382ed08ba010c3ef93270bea34344978a558a3a1322527c5b7182d26b62dd87e88ccb01843f98f6900c10d9e5a58b37047a0d9a249d26b00c10e463178fa4829f4c7403040939bfe2be2030c13900c2153c0498dcf0b664cb4620845f0fc61fa42bf881d10ca0c44057832d0686053c35286651bde1f2a0a7c2bb047a053c6ec899b11ce3a648118ab2829f2b0c55b8ac7153a2a0c1dd81db0de636f2049c14f067e053c030854f02720cb402583910fbe15fc2be809310e2345482982171dce37bc23f87a1125d024e0a783910fbe2074025832d00c204e4427809309262b2c5708b5122fa348c9a74493829e0e444278343068a0cb418888790925024e977809290f31f4452a8afc8723053c1a1832d00c204e43f185b707223f3c43c89ad149e2cec9a89222949f0e447e7814f06860cb43e89322935b053c196914900c121e64098151102e330c3c28e9c8723018409c87e30b6e053c1a1832d269206bc72283911676108657a92230df22a621c8c139029e0cb402580610fc616dc9a481af1c8a10841a1834506220e442494421956e25dc55c43918722108456b8c7d11ce3d72210c7d114a90e465718b3314fe09ec55a8a9b24ce293a0d7c813102e39843bd8e9c8127153c2bf86a50f961afc04981af03f5053e03081390fd234ec3f285bb007e20749708391135a219c9a9903f10f22cec5a48af516861bc461282c308424c540a79144984b4ccc911487982721f944d6886726a621e4612935380c204e43f289ad10ce0e4469d854f2686452697791fb19024522612c39100c204e43f289ad25c21fa42dd8d3b007e30941618421228a008c0a7d2bb039e00cc04f86bd245a11641cf805b05d2053c0ae85f0884307348f68421045530963f288670fd216ec69d803f266630949a8d3510df21bc454a535195e21bcc5435333a5c207341158227055a07fa4d6c39100c204e43f2881d0fd216ec69d803f0a9e21c49a4933315962b845a891e71b12266c473934f058626b29a7cb3b1eca4cde5598bdd15314cce09c80611a760e443f29349103a1fa42dd803f21331f442d64c7d96523d94611caa917ba2a3a4bbcac5159a2b0c7b28a9d15060eec37c8c7d17c916b655d8aff15fa2b445368b0916023f1c1c283b51b1206442d689a1063e22345448405039a25da1c8c06102721fa42dd87e50a9e214c42783910d4a4d0c99b92ef0f96308c8a08c06891f123c60340618272018484c933190d22fea891caff15f22c245368aa321522b94544867b08d6448a84cc13900c20cfc97082072132461c9998b3b160e2cc458b8b4916a245dc8ce85890ffe361c4cd8af5136e01fc057934f15662ff4161933118c14d3e5838b310b12347c79c8a7ca66704e403090990fa238f619f8207230e4b8457f8afd15f22c24581862f0eb61ffc4cd89b7226a2b9471e91d517fa0b0c032916b0ad602bc61c933180464c2620881cd23d938f679c8af922d638f2970c1c7185944d63ad86f12611426609c8be900c13f8e28286bc8833106411449cf961e2c4c54586f31fc5215649786bc80c304e4030909915962cec58b8ae1139e2d4442a919d22f236244cd88e7241244d4559520999e62f7453e8a990b82305a42acae1162e2cec4328855265635ec57a803f156629f47b283fb153122f62e088bca133018409c9099226b0cb4161932b13be3fac3f4826b0d1e17ba87dcd1b226a36d454186f31a61426603089cf213245e43e891b925c22bfc90d85bd1919426609c886510aa4cac6bd803f1eca4824839d32b007e3d943e88aff1a0a2be27b2c1cd068630b41158227055e07fa7aec3b5104a0e14483899b080239044004d7b8b820d143f549cf82720884428881326560a3c99989ce93bf1704839414d8d3a05342f849cf827221443f185bd0442204c1478f650d4a1af435f922d21f522f61a687ea90ab21944ef4061917a2b2c59d8b0716622c5c570858900c239145a891771a663cbc601899b15ea239c4db856908e211cc4e788551565273e45e8b3100c22cec58b8b511c8a2c1c2c48d3318062bd419682c300ca3fac4d6c26b1eb9215652d8a2313ca3e946bd8a7d0622) (q (ReplayFast.packedGroup 6 0x1f6030803d05fe367403e832d210e31840fc800f195e288407d886da21a1fa203ec169007a018417f8d9d1c2621ac312833700fa421c63081d1015e060468b91cf10da2ccc56b8f2f133626dc72485870ad521b6057886b0c4a16242b58939136e2e8c4cd8eef0fa22d4471b8af70de221b271bc18105fe345c28f891f19264bec28785f29c2721ac56e8b2d169631841da8c9b015e266c4db8efa8cfb02940b4803d10d601843128e130cfa2c645698aa51cce266c4738bdd04462a2a33ec0a5007a05a403086251c6e19f45998ad715522cb4547840f255d19f671b8061014a05a401e8e130d0221ac31285890cfa124c7c68dbd1cce164477e899b133e268447389b71a3635a4446807324e23bec2b48e85003a11c488593451f59442e5429129153d3eb650789e723613e365a592c51a46399a71bc0a502d200f470982238686018417f867d039a4b840ff82231f7a0b9c3e38c2e9c2705a401e80610c4a21c470988b31c6d3dbe2e18de38e321faa01ed31d00792fc6059802c923f0d0c39187e481e7347c6948cf2807b018432a865302d2189401e87d1162e2cc46338b490b120cb41f48f21221e421c63091c71532074405786f30ad624e45d18b8d26862d0a01ecfcf0fa22c5c5988a5b14462b846338b491566162413781d5153203cc9378af5127224f44db846b0a6a1bc44918dc7129e35c4252867719e61d7401e818b1bc503ce5988b170b122d243918c8d0b8603cc53e41d58de60a845ee831311d223ac4738c5f174622a44838bf103aa0ee46f1416980c2247c93582ff1b3a39147b78c61015e1f4458b8b3116a234cc0b4807e9edf39143128e131c6e324c3e88b5115c22acc54c8d811a462f7271bc6811c8a1f4458b8b3116a2164457a4e13a2d61f4458b8b5115c22acc6c18a7c923f49ac48f87130405247e03086530caa247c4278da30c4a45d48b587d1162e2b8454c8ab314fa3e345ee491f923e31f668b808517b5247e1f491ee8b5b3eb458b40a580c21894568891f05fe4bf45848f2f133602949358b03226a2b946ce867d0b5a0cb41618065210e318497081f9039a417a2d6c8e718fa30920bbc1d1210d02965688b0900c2189497e8f2f13362c1c0528871160644d45728719265631f499740a5a5fa2bf403087130b5a1a949a48b5b0d7a1afc617865f08b6115c0e381cf24b606040bb806700b60d142e180a5021916b63898b0725fa2bf4709832d0fd24d3479c925b0b5a073425e8d1c9c272c1c5688b090c4a4bf4797899b11ce4cbc5518bdd1512324c9a6491f923e4c745834d05851a205248fc0610caa194c8e58d051c6e1a943c2891f065a3d9c885491f8d4a2c0c57c8ad124fe3dbc99d871b039a3a9c57284bb1e361b0423586f1123e384a682caf9109e47bc6d183e9265e45d46825289a6964622933c68b2099366e3ad8d9aa2bb0abc8ae52298cce272439d5223962232f488951f98fa22b2a65ec3db1979472e004800d239547be427877b1029324e2e180410e4639d432f818102ee324a8ebc009001a002c4aa51d3869a32e28e5c00b134546ee3a98b00a2fb1a948da51758e3e170c66b515d8e421eea8aacad1107a2bf28a4c86307453c5e3a88f16a0231ff48dd43a585860e927f5c54f1fd52db6007901091b71ad45b6407985a6236a00cc0790031444641f91108b5f1c042d750838e2a420a302c82d0c0944a637991d69d3b1e5c74e42cf859e44a2782c2cf1e09451642f90df915a36dc3f950c78efa214440986ab0c9220540c191b50889279e17b80bf017a45720eac1d513cd429e02a9288a0c701bc8ba4e6f8ffa4b2a70bc1371c2d300e6d892288b2316446014823904639ba67ec6a519f940be18990a69f4716747d14efd88e63bf2808c2cf25752db63518b6c854b0c9c8fc407b80f60a92463c2c3118d236e3e3902e8e6b0b1439a4895a39e47ba00cc019112916be2d788da9fd33ce48aa46058b1218127f3c3cf25b111e68e784788bb301642ec4fbf83063f9a7aec5552551285e0098a169b1717e46c54f098c9e418a504c351141137be3e48dee9de7162c6394ecd8f0a4b0242bc64b10ad3a763638f0891bf1f1446f481f8f8a207a1b1c36320cd341e3578d069b7f1a8c77949c18b222702340c3510d01302631f932c97771aa46df489b8f8a4a3a43fc32723a51d9e16390de8af315e4808475f887a3efa0eecb8f112e2dd40ee88768ccb18c40c5867283bb1d7c0ee86ce89371d9c0f086ce892b212496783fe829f0eb41ff4061827201840a784938d4a078c35f414f827212540a782b3868a26b20a7c495181204e40a783390fd2170c16192e11c22073401180c70066027c2aa8c3e829f053c24a8c0900c2199442d885d103a124c09c82b3047a2eec56189d7142a293457f8b2915b22c3c59b92a3218e2cd45558dd90b12266c4cc899f136e23c46b48efb0ad2181480580bf017a4b8487485ef022a0d6c1af8381046208cc236c89b093611b443f4bbb892a4d1409c8061029e124c332881d10ba216c24a82b3181238440e693511775384661585eb245a1b126e8cde50bd931f61a291351e722b92159c34516322cf45a28b3323022d2c3a98c7d12e636f40e6934515ee1bc42358535056638447be4dbd967a2ebc3798a9a98fb0d1468d8a391e722bda24acc0900c212542a785ef0bd6) (ReplayFast.packedGroup 6 0x4312674d2b9109e398448791cb0caa205a304c609195f06343394c93908e232a52ac3e7146525de4bb82d3026e3fea519c13510222886036865519f2269627384f292ef1e141228ecd0d62139c3a0495f978a473c6ed490f87ca4952471c2cb061233a418747eb8d6241b23e0c71f1bf51a0e273824700cd16b62de8de285570184320833f10d2190c38985ad0fd64d24343868305560ac4217828f0f810aae3ca82aa906b162c57845db867e21a47ad82c3223e0c1c34389a50619146603086430c4a146455e8ac315762adc5668f4b159620942ed8ac70eb61ffc4cd89b71de62ae441a88a1865a11b241ac625157a2adc4128ac70eb61ffc4cd89b71de62ae438c90fb15391d861898c828bb701843218acd1e962b2c412864110ca1c4c2d6932b1af62ae49a4803f12ed16b638f85da8a333d2c840851900c2190c32086250b5a45e4777899b136e346c3b0832d08da20d44508ef3162e2c4c3a1887d162122865788af50e862bbc43ed1510d4a48b48c4483595f22c0c6cd8ae48ec316b403086250a32190c8bc8eef1336239c3b0883515a62c5c5898aa50e862f74588840b151520d68bc8eef133626dc4738ef30fa247545708af50e3248223b0cb07184a486c2e08ce08b5b018432088650e2635ec99585db20e600fc7b285ac8bb721942de85430fd6012c824451980c2190c8dc446d8b7a3352205c6a5007b1c6c6174027804e102c5a78b1516722c145648b55007a11b477e9173009e2cbc8db8e0b0742124c5a38b41256a361c4cd8af311ce26dc68d8efb0bb60b0c19385188bb72ce42b4847114ae278455883c31a3e44a45d482f514f62a5c1888041266511b65a78b2f106a20b47058b46881700f401381d5a47a46da01ec027159200f458a8adf169e013c8b98b39160a2d549698efd076a2214797899b11ce26dc2b48471023e0b0c22f8b2f1df602bc4cf8d690fa22d34928887303aa079435490e516aa2cbc53d85c90086064443e41e58d7e420c20541d5a4a24bec0e688a0823f0ed45828b3914ae278455892db1f4a279c54b8a7b0622010405bc1cd25c211b2059c1e30926040c361403d804e2b7c5aa8b2f15922ce450f8a5713c22c5458285cd007a2d342a28b4724a207542ed8a9703ca18945c4880f101609bc3b0832b14f602cc5a086a5014b029498140b38de61d4c08f8d71016e02cc239847116ea298448782331e7e453c26a47618586287c52b89e11e420c248e380af2686047c5a041e5804e2c145aa803d169a15145a38b3915be07542ed8a970de62cbc58a813909262d043a98761065629ec02181e5263e2bca0f2c32b0b92079445082df0ff122867b487f883cb0b0c92885450c2618545ca87f1039e079486982ed0f8a023410985f51dca343452a476185864b840118761018e027c836897e8ec3428c7f5850f039e1bd65ca85ee823f1d4c15086f3108a35c42b58471127226dc6cf8ba3129e1ea48a58f3f201613dc3a388971cda21dc0c583b3023e22822edd251039a4bec8f68f770bb62e24334c80f221d176e09c86c508b638420eacb2f168e211458a8ac91672287c52b8ab10bb61bb409c81030c4a2e24079826f14f6075454b871d06822bcc2a59319043e1bd45a045db95922ac41d78845162a287c4f08493168219a454b85db1bfe29ea334cb390de643522edc845167208040e6834125c211b40208af30de2087a236c22b044e09fc0ff416983220c5467988e301dd02962ed8761172900f68d28027804e00f203fd2d71005009e0138aff1e7a01f2013cf3d08da3cf401389b1230e01843128669014a2cc45a88b49233a1ffc4cd89b71a3601fc0578c6117b6074436786f302d24c2454c40a58fa23cf40528e3c8cd33cf401389b1230e01843128669162e2c1c59889e514b62d445a4919d156649642c487ff0b223bf44cd8af5136e346c03f8d1f0ad202fc05e8a7d08e22de464986cf0de62a62334c6690cfb1f4457c4669804e26c43e88f3d230e2bf45848b03154638f43348719133644d4572446da3f22aea155c7130447219c3dc40279e7a018431286530caa26c4155833f040e214c7328223004e438c91140278dda161c4298cb90e321f440138ab3153249bc57a881503b624e4235895e8557214c19f83d9210e3414186422390a6472c5838b0307b620543c28d5282d34cac052c6ed0e32490498b917e807b0184312803d142a2ca457f89d7149a2c3c5618ad90b12029459b8b5702d20bfc59e8d9d0fa20ed47978b3b1336267c4d088e7136e35a44468efb0ad2181480580af18c22aac05f80bd04462a4418990c31f520bd41c081d708d905a657f87d1263a2cea052caff24d601f63e88b3a807b0184312803d157a2aec5608ab7014a01f4563884502d20bfc5668d9d0eb631840578ea51df505a655d80610ca6195445883e9210e0a3440a884723f1029655e8abb1582162455b8a33137601843128a9d00fa2b1c42280a5159a1d6c1dd8807133626dc68d8efb1a3e4b542b48a6708e611c46498ba915061bcc36740a580fa2b1c54e8ab7157a018431280a5263a4a9a052cac1108a2aec2c482ab1aba4d14533407d957649ac8fc403d80c218940528169007a0bfc4358d9d0cfa01f458c8ad31626421c6308f2f0eb607440c08d171336346c36786ed0de21bcc99592e115ce2a2c43891cf1c6d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x37de21d86bc9bc7153c2be857f0886365e48985f49a7f01f42a78d9699f3153c2be89ed0bd5309e16980d307be0f84042830a926f033c61347ed85963c0406783391d76193463c80228f171fc486284df20ad19f6019803506150f4e2dd854f1e02033c842864d20a21602082cfad195901f6082807d1e7a19f458b410580fa26c403e833f0faa009c162838b05d2392c0e78de70f16214c73283d31fae0414713478b80fa0cfc3ea8027058a0e2c1748e4b039e071c79e878b231e01f479e87d5004e379c72581c7039e0cfc162838b05d21e2c39a8137264e1f448c38b3b160e2cc44f28b5122ee296c5a48b43153226442c48d871dfa24dc37984331c6e2ea4443478b87160b1426b87ed00b61e2c1e883cf02ba33e4682cc6719fb1f448e54cf989ca473c2f94937926e37d226bcec70d4a137c26b91cf231132d61a58f388f671a941e682cb06661fac7948c6d1a7e00ca03ec07d15f232d43d94ce9839a465265ac7d52006009a3d9c7d1162d12de4278da286e308f440342b787c20344630424386861c8c133420389be40ea06ecf290fd600d4983407d8faa009c162900300fa03743898ce92572213c1018e6104860adc35386a9096e00241b844b78caa33e21b8c6a90d4e3e5215bc2c50f96395c2aa8de51bb6016c27581c70016487409886550be1090e427871319ae1fac6ce876d096e33f206ec07d0faa009c80182b704860dc43e286a70d52037465a8719231e2d6c6f18b5b0d521f14162913f05ce029c1c987b30c4a48ca06ec7d5004e01f480180dd1a0a2c0a65ac6a90d4e1f143ea802720062d6c65a8de3868a396402c8d3d20ae2e7c28f84ea996b1f54013913f207a1fa40538df70b8d03761b886a90f8a090c3ea802700fa0adc8018b5b01ba378c5964b5b8d5212fe353904681bb16240e787d5004e0b1409b87b30e6a189432a82e5013602bc06e856b268a24e45d187d1097d0dc63ea802700fa0adc80182c50f96480c0e386bf053b040c81642438faa009c03e82b7058a0cb41f1829d18c2090c35386a9013e4a0409b85d91fda0df2121c7d5004e01f4196829d007a300479488b30aaa4804970810304850ade80186a512ee00f415b81fd06e214fe35282c5038e478a1b8c2c521010ade3528f6725c222ca03ec7d5004e400c1628ee516b60adc3898cb500fa45ac29f8e6f0f8a1a9c3548eff026e39647b881cf1a7a0e4c7df837122dd3bfe35486a7202e25f44a48991131e265c31789a30c0e357272cc2c50f6604dc72c873505c2026a737cbff1cae39bc6ed4e57839e1afa6edd03b00b604c439a453f80fa2d6c15b87130faa009c80192e10f36016473787c50d4e1fa42e38ddb08b614fc0e690331cae1ecc01b4e6f8d7a39bc77f479b858a40ec81e82e9039e4c9c39a407d96b60adc65a87130faa009c6a892e100fa2bfc57e8ad116122c04551879b1336346c77f86c5039a4d1433d8ae508d6329a77fc4fd08b21414847407d8faa009c801807d0fa22d4203ec2b70faa009c389834516b632d48018ee5058a1fa49a285871dfe01f43e88b3080fb18bc839807d0c5e435456d8a851f922b3a86ac3bb0b221f4457a5073955a2aac5408aa11f931d8c37c8d729dff1c4c0e68f65020e425a737c6bd09fa116428290571f2932d638987d5004e0b1419692e10fd222cc3e286a7196a171c6ed81cd039e1ae402180230a1e027c39a87b32076395c29f84c49bb740f46a9c45b1a3932d6389832d25c222cc35387c5058a32d40e68ddb004532d66a8871325c246ac68e80a70a0a289490648b3865a0b1401e8c011e52008c2aa8032856f2d6c77287d5004e400c43882b7207e463c4388d531cde22cc56b8aa90776283c65a4e6f8686389a459c62f1cde266c4db8d531165389e77f87e4916718bc8b591d51166347c7e48a689aa721c41a28f6f242e45fa15bc32d1f1a31c49958cb90dda236c38c810318063ca48bf9191207e171c2aa8e27056e354a713c32d16522cac4c7931501f61d9a15bc62f0c0e1d0c15b4b5b9dca1f540139003058a1a9483990d50e262d6c6ce87710d7e071c0e790e317c240ec02d915f07ea389c03385570152385a871c45b09be11642829057132e263c4c9897d12aa25141dd8590a1ab1f5401382c52006451c8404cb59666103c5398cb5202135461a28e0a89af1a9426f91e92312354492784d70bea04dc8e44fc98b1218bc6ae87d114f9382e162903b207a0ba40e780ab00b522ce2c488711f92181c570919d22ee382c4cd89b7201a4c844598a7ca1031e843f59220a0e71a9419693431e521fac7f590730e264b8461791d8a0e721c492080e6a0070b14928839719263fec80190610c2618545ca915b179a40f42ab81371c9e1f7463a823720db494c3625003872e0b14196915b05cd3fee352915b1fa71b0c01086be9f5b178c1bc4fa58de2400a7c6cea700ca45aa7b1c5f71fa5378e6f18b30889702140068d1720323d8c2254f7f9e6a19e2777cf7104953b96722926b10d50a661db8299080d384e29a8e129c7b0b2c1834e379566019457a4e13853e1ea2705cb5122ee3dfa6ffcaf700ca2ad26fdc4710d9932462358c909bc71d0c59586a512ee4a7452a91169bb7031c04f41d983b22dd26cec7131b25366e32a83e7102d3416583874316021a944bb929d121e28cc8e5425184a2) (q (ReplayFast.packedGroup 6 0x329c31289b10d43461c80b903f256a266c4cf8d1b1ad2489c8fa90231fda1a82653c87900fa06c48fd8d3d1a7e040c2a7804d191a1a9c63f813717c617d41e784ff04960e3c7274c8d8a9e359a63fc03700661612613c4e723d121f62db854f0afa15fc23f847b10fa153c0fd92811b0a0f3c70b4c238c9a1a94944487998b2040a303cde70205108622e86bc84bf01bc036813500ce13cc12584ff054d06c608183cd066601f43c68c6d0a9e027c600410383620184312810300fa49ac303825f0e261c84159842116522b6459e8a9114ea2b0c4118b3a88433914210831110f22d444368d231c99108602187131c8a34ec84c8420982f2b046118ad690db2b2c99b8ae08e43153c38986a526921f2c35f85b705aa335212fc607020601f43908c1704be0d0c2db803f016d181e081807d03620184328864d0c0e0b0c196871325c21fa42ba80228c0f1c847e48c1684bf1c844d641b1820606c438f807d0b6e153c3f4825f058a181c3e547ed858a2f3409882ba8c0f0d1416285b70a9e1a9451486a70f4e47843268651026e002415d903b05be354a026c6a900990aee8b1837a84bf01f40d885b72116040a0d8c103165646e40818b2b05761fb403e825f0362153c16287cb1c8a181a3e1c7c30f720a0c15c460799ea1a9c354881f0c4a21b44cd899f1a3635a43038ad9153e2b3c54286f91c6d181e6468c7f0c0e2bfc5808a89184e2a8a63fcb29151e1be463f46078ee2181c6538673032229dc53a8c2714c9207e35486a700fa3f5c01b881e991b255464686251fad33d659d8ae115322bd48f38b4315661be469883bb24690aee03e82bb0205329e540905b14c53236575918d154229ac3b8905a8fdb01f408185bb068a1c4c3f441b18a9e0b143e587ed065a2db485181b10d4e19f2645c6a70d52268a613c6f91b912cae42c88ca93f7397406b8df0931f153c8e185f490fb0b44795425f80fa323412f486da536322c40147a78a9e15f42bf8de308fe3e523b8c54915ca168453545498b3a16ac53643678a9e15f42bf89ed1b2d0aee2a786a51b3a48b43b892b70bea17cc96f8c8084bf040c935807d04be1c844d6803f1ec9097e2a782cb066e421467a86a70d5219f409b80d30f1a026c1f08c2722de19347ec410393f621b44c7886b057627ec1b3804310da01f44c780610ca21934312886b1b02266c4ce899f1342239c68d8d9f1ad222342a59081020616dc69d871906221f8c438849304be395493892e72216103422f8f01194e1bcc531840f098f16840c886770f4e101a206c4c9098e14042a4425f8eb62aec4588ac1156e09bc12f410390da263c43580610c4a36044cd88e713f6405c03e8367133a367c4d0888d1a364204595831110fa040c206487d931e27ec1b3886b00c218944368d81134222348408b2b1336239c80b807d1a3619343ef925110fa423a206c75b00e6405c435854f0fc621c42499227081a49c47d28cff22160a8422f8cfaa1032ca456c92a31522437453a4b2b86ce01f44c7886d13f621ac03086251b02266c473899d1b3e01cc80b899f1ad2346c3ad8b2b0207040c8409151211f4ab499f840ca103040c3ad8073202e21ac2a7925122a21f6c913840d24e23e9467f910b0542117c5078cfb99f64c92595d01710d61fa43f2858710e2124c5959227221614d433b90050322298a2a5d2f1158d0d9e9a289fb10da263c435836705770aec5a58dbd07df1a94059436790da263c4fd886b00c218946c0899b11ce01cc4ce8d9f1a36405c022854b00fa16ec1f786510a9e234c1a288710fd2040c514915126320d9c30f823d244e14d43d482930ff217b41d483a70a0e068c86c8113250204424fdc07d13f632362db8c8c9cf30bdc74c92a09b0339e46c09279100d26b61a689ac93f721b44fd9073807e40ca823cad114da0c5455150338e360d0c05b4b2b96562b6a4fdc07d0b7626ee1a68e4884bf26ec4fd8a8314ce1bcc15090dd0322168430487a904be0ef61de8e6c90db01f44c780610ca2193443685751f073e0c5ed486d865a21b2801cab9200a2a0a7e4c57518423e0e0748c609ccf02141334e5b867226b24c7c86b00fa153c69f90031f06161c2dd85b7207e263c7e482c514521f2c5ad8fd70c4a399c4cd899f1a3635a480b91f5204638dc913903f202e47d481185131cb63fb40c88aff160212ec7635017a6a22cdc54886ff15d93fb628991f50c0e39ba7ebc07d0a9e49948fd4fc9a00621c47dfc3431971263e165807d1f0616dc2dd8587200621c469f854f210a1a9c354898f01a63eb419680229f5b0cdc65c4f95922636462fa8d910bdd3e0e7ca8d3f200621c4435807d0a9e1f8c3f386ed0e321c6c188903f1f5a18941b8899b1342346c44691f5244e408c71b83bb058a28a446987cb1cb61a9c35b914d03224a047c14fad80fa1f8c38c854f0afa15fc4f685f511a6244a7cad00310e201f42a787e3210a1c6435386a9229a034c72e4f67875a2f9275bd32706ed2cae5958a771d6e19da79cc3bb1e0133d616583df19e93c0691a8cfe9dff1fe428390c49dcb2e5464081cb0d89263e435896d131e00544be8997128a01ac0348067129225544dc81910a6a1894763c677198e37d21b8c37119160dc46fa92b29cdf34bc8778aec9c6f2b64542919715b538ce35e87f908b24312713ce331729) (ReplayFast.packedGroup 6 0x444c8eb86d72032403c1fd89f283971c4c4328d7a836301f40cb871310ca22f401f8d05055e327c0d886110262254a0d8c2af0e26016c8ae81cb16a608920cbc8651b3a48b47608c8108ba150434b85c102990556389807d1ffe2194037806d0fc605541a487950d1a1ee20aacd9d065e107c9168c812359045e06e871300fa219499540dd80fa037403085190c8219142ed807d0a320cfc43480610c8a19043128f3d05e600fc9859033202e448c08b91bd220606c495f919310423d544cd8743136e094208bc6a5022e05548da86a508520a0c13e873a82ab0fdc3c98a050851045e352839f073a045a06ec07d01ba21a40cb86410c8a0a9c0aa82f31fce19143208625240a0024005911323ae1b5c80c900f002a15bc4b642f39d360d2c0ce85c1209a1c6c022415580fa037443484d7071e0b14725833f1bce3f9c0e7910705d2016c0aa8430854f21a47ad83cd06661a1c2178e3d04fe0c3206ec07d01ba065c30685dd0c8a190424882c520760aec004425196022cd47798aee83632cf457b8b4b0de2484a06ec07d04a245e40cb86450c4a06c401f80dd054e481c8c1823d256a266c4db8d1b2066405c2898265257e4a5c68a8d8721dd0a9e26b82c5228e2f843d091c707e903760d8807d04a245e40cb86450c820374153836105e6415c995922d18050d862aa85570af23d741d68c790d210bce16587cb0d4e013417942a780fa065c15381b10d0a0cb498590a30fd21adc45942f38d42136a153c3371f5a1a1472440dd8d4a03720d8c07d032e19142e089bb008a06c4469834524cd094642d82510fed06c62e086450c823a2c19c868b0222031c04f8d1718020f7c79091c681bb01f40cb86450c820b2c6008f290fd6179c06e4197836201f40cb886918a20114153860d05e60f3434d833f26161e6a179c07d054e3c4c308860d035e2f8c1b942a780fa065c4348c51202e01140d881af173e0a9c1d683d1079a0f3c34d836126220bca1b0cb9f009a17ac7179238854f2e7c03e819710d231440d8861f035e0a9c1b0804d097e359a1b0c07d173e011434d90170f920bcc1b09327067e1d9a179c55521d240ac4d18955134e25044a4846b0b164ca2153cb9f05960ccc26d82f31c7a31b42aa80670366455a0d8c07d032e0a9c25c84e509ae1ecc4348c51008a1a6c0d887c9212a0eb41e883cf222640648eb86d713e60fc480744b9a0ce2e7c35291c8854f135c3528f13047e492c65685e3054d124603e84198c1a18447898373839e12e214ecf1321d9065e03e81af22f20dcc20c807d032e3c4c1b981af22f22f8c65f804d09b615d20cbc07d035e0dcc8bc84190c0e15545cf83730c3e065c03e81af22f20bcc27d81c7053a30aa1b0c5f106fa48b42a342f38aaa12445cf807d0a2a04c42f482f30a1e0d8429b805b08ba2eea287c7c924d23c3419c850e85e715548e782f28a2b1f245cf807d0be23dc41be9139048206b40d9800b11c630ac71e851501b203f47d54607973e0dcc03e81af22f201343038c0109b61a9c350c3ad0d2325b44aa8015128a269c4be846b0de23c02303c373009a2e7c03e81af22f215d627d86a71acd13ee4b68955002a25144d3899712fa264c23586f11e71136e02682cb18021a9c04f913286e701f40d786a506e63c4c7168cad047e492c02684e50bc6139c94a8be300d21e4a1b9c6a500fa2e7c83381b106e617a48e4437380fa06c426b9067173e1a940cb85f109ca03745f091b507e903763e4837318f203721b9c81105e700cc78641b1a0ce2e7c35286db0bde01343d0837320e9066611e82f2832f01f40d781b122f206640cb84fb083204d45f180db030a1a4439885ef04aa48b426d87c900ce0df42a3c1ad205913ee037806d0f260cbc35980670aae0b4c3d0441f865e04d45f1881100cd0cbe036806f1349065e03e81af033245e4197819708330eb48fe4197835e06c409a8be316b6036c0c281971ace1f242aa837d1ee2019c789805b035a38843984349826a1cc42f7922d0f8a1af2197c06f00da1e4c09a84d7065e065c0ba92ab00b5066603e85c103320cbc4dd804506920d147cb434980fa17040cc8135035e2f8c0c28b5b1ace1f247b88f13253e1a6427d8254865f01bc0368793026a1a9426b85470d323c4c11f924b252906c609a82cb07c20df47b88be31e26435c03381b3210d06be42d88ca80fb01f42a781b10c9e01840d785b7246e15fc23f847b1a4a211c42783491a2e0f945f1804d18fd06be03e81b10c9e0cbc4278f49035e1f8a1a4c06f17420f9c51992f4865f01f40d8864f00c2153c649804d065e0d2420f8419144226e220fc07d0362193c0308c93103e323220cc54f0f42014c1b78c5a8693324c32783e512ee2f8c5ad8c8c865f153c0268c930c9e0f8c6008be311be1a9c01b42a58082117c20641b1820601f43038103136206c420f807d00c218940818f3d054a1a841a48e490b7641ca152c10300fa06c403086510c9a153c199832f16da0a943538c3e865f0ccc7248c510e3616ec2ba803f065e0c340428418883f01f4081841f0c0f0cfc69d441f836201f439081b11f0a01f40d88c2300c106c603e88790ca2193430381b1020616dc2a78d3b009a32d438c89fb0fc60b4c09b8009083e0aea43cc07d0c0e16dc69f81b1020632d43d34607820606c430388791a7e))) (q (ReplayFast.packedGroup 6 0x45c403c81e70dca03a409a81a683cf0a3c3c841a780c2018c01982d1032f06cc1cb837a80f3423485d87f8806701f403c81970f9215548e38033006a019c79e88cb07ea1f74185419780fa01e43e58c0106de17d40cb8f9308860f34147828b0dd5065e1b68f3d1abe1cec0338ffc80fb155c9434079869a15543e5836f0bea357c22183de80c70184031870b16562f8c03e854f07f6306c856807880fb018c5958be300c21c2c351807d00de01c43ba834909021b8c243851700d60b440f382230e16065c6dd415ba2ee2cc458b8ae1156640242b4407d96562f8c030870b02b6219c03e82d1178e002c09a837717fa1f941a5841d127d01f64338b2b17c6018438583f1069a155403e8d3d04be003415887770f75056e5958be300c21c2c03c801305a22f1c1b5800b0ed604d41bb837d035a06cc373848d02b6015c0af895282b7421c0ad834501b7036c0d3818482b71f040ad407996562f8c030870b069a155403e8079088613cc2fa877702621b94311827f0a061ef21a6c035006e1b9a03ec5eb0bde04d40ff8443006d01e6030870b0dce0d9401a406380c201f462c8be3071a018c2a7807900de122c2be85850b76421406b407980c201f41c680630a9e31645f18705009a449c1a683de80c7018403e8c5917c60e34031842f00f110c62438b7a885f01c469e8705069210bc35f86bd035614141258f8e885f1dfc3598c4f090e27f203cc42f00c201f462c8be300c61c1435f86bd07be10ec2828079006e0e3c70e442f80c201f41a6cc590e0a0fc2031c38d00c60184382834906e60d321c6c6a300c1018e030838d0aaa2e7c0318f930f921c14128814d06d604c43c8889b038a0f3e6f2805a80c70e3403e8063173e018420f83d30aaa018401b8705079d0e3603e8b9f00c217bc09a842f246241a411b90d7071a410a217c07d173e018483390ed071a37cc01a803708531c14373406390ba018a20cc00d001631fa1fdc6ad0d5e31fa1fbd12723850fc65f1841f13aa00340058037079d0f7e37386e3051a1e421e9c6b30f02002a1e7d10925090f363c891de873b1d5458043759df22cca1b5c6e503e206cc95890b2820b184c8628b95047e04121b0c7e9096608a2179c2f30f92259c26f87f906d617c2179c7cb17621fe20ffc6e716a61b8a03ec0610d461c1403e854f210a01343e582d318fe449c37386e3131e285c0f5852109ce1e4203ec0610e0a1a8c03e887117c60bcc1a483611d5207fa1b0c0610e0a1f945f983450b8d0bce030870500fa21c45f186a305e60b143e58555061a37945f0430d8e0a1a8c35f81c71f250bce030870517e61a8c2e391d31d0209442aa86bd05e61f2a128c6a3091a094435f407d80c21c14351807d06920dcc03886a3061a0d841a643738a42147437143618c262e548628cbf1802413a1a6cb9f0bd615549008c2a86931b9429286e6861b1a8c89d8e27239e2e7c2f584e523e501f6030807d1ff61c1435182af172a1af465f845700f21f2a157c7f90d7a116c862407d80c21c1403e82af00c21c143518613172a32fc60087cb0d7a1174179d1eb142d0abe3518b9f0d7e1af471991eb04a34804373414d8be238a44a9407d80c21c14351913b1c4e2e7c719848d006a1b9a030c0dd00fa21447a880dd00fa190c030822107ce0f8c1f28f9910a2204c60481c3007e40cc12885210a3605340b9860d0c223c4c2ab837283870d145e541738bea04dc1b782610f9503f6391834d172d037603e80dd0c7e16cc03081af01fa21a47698f5b06ce21f43d340fd80fa037431f80610a9e16cc2bf8dcf035e03f416287cb088e05cc23f87cb0f424bcc5ad417380fa18fc03082c50a9e373c2d98cf913da18343088f130bea40ec09b8bcd038600da07ec63f0a9e16cc2bf8dcf10ca42743f3817306ce03f434f853b20a2359a0b9c63f0a9e373c84e89ed0bea21942d9908507a641440b9853b0d3d037603e80dd055e3d4c28c42af80fa0abc4348f5101b90abe03e80dd0b7a0abc4328caa855f0bcc18682af01ba01f40d78719058a0d843e286a916b64d1423681371cb20e4c0e782bb20d90abe03e86a5236a492c1578e6307ea3c4c2ab86830e610c3617980dd061a0d221b0c6bf0d7a071c0e7845b1bb50d2638c82c500fa4d142368349001e155c09b8f711cb10d2603e81af058a2d6c3e58bff240506668bc8b3b16a22d245708a9915662d0c0cc8d2722510c3626b8be085e701f445080dc855f46d492583f51e26191487642ab80123f82153c6a70d5201a2133cad3153e4034534425584aa098635386a900d509566d681ff88f2115c03541cb85a62ed20e0c1db03631d6c652411784ce07fc0e08e071f7a08aa06ec07d01ba045c1558518822f03744d88116832f0ae4130826906e9055e78990d682ab15043468254822f01f406e88650e26045c0aa86410c8a055c0d88251032e072c09893270bb2016c2a08c37193d072e16288a506fa40ec13e8c9e836301f40e580dc832f3ff4665415781ba01f408b88650e2622f48394155822e037403e8fff10ca05540cb80710a760fd45f181cb08321a740b9819f0bde055c70c419780fa03740aa8197022e3ffc0d881cb04a20a9c30686111e2635941b942a790ca2e7c15387ed038e073c1574237973e090411b82afa1ae01a2153d03b072a15044f142518c42) (q (ReplayFast.packedGroup 6 0x2bfc3a98d7108e611c408581330fb246dc18b92510cd22a8a085ca3f138e2d544c489811746235c5c681d10ad602bc5d48aa30586137a06fc4990a462b245a38adf0c9e2c54597878916aa195432986250d4607c42e281af15e6471c29a8db10f962ac41d780f314f6042c54b804505420c4c06f81870cee3cd4203410b8e120fea06fc2c901be042c16b904c8a47148c3e787890caa194c58186fb03e22b92291c4990c9e2d543c486550ca6193c31287cf15f22b4455d86a303e206bc8e38db1154649fc18b87d913022e0c46b82f5181615a226dc4870ced07c63518dbf0e0e07c40ff91c708fa450224cc78907ca0b1440a851510ea31d409b84da84472bc424c82228a3312ec5814517a3d61af228ac7c90bce2ef48e3451395f22c0c5728fa715fd13ee5948afd15d63bcc58642cd89f617d20f7c3e903de0b34187450f87d244b227dc51d08863642279d2f502f6206a275c3e5223508de11b900081df064418a80ee89cf1a8c3e544df87d20c3a26dc7cb0d5a1abc034427d84fa272226bca551e0d12fe06384b986560c22259c1cf0d8912460228108890f062c14f41c5838a30b211dc64f00e2122c20e9121047511e61638986888f1a8c1b98854885f01bc0bd83eb1b2217d400986ad08863fba1fdc78903d61b941fd86e884bf1ab412f442d96622acc58b8a99159629f41508cf319463d0a214c21709d6364402b8d2c87270b148cc839304c60dea20ec78726690fee356848c87e31a8c76c43d38ee62f0211dcd4d1c5e08ec81c43d19ee610321e6c6530caa00321ced2ff11610e3e4ac9004871b194c667436f902e39a4215436d8b2a1bcc648436b88d60daa141c70b05050dae6d381db1fc90da64298655203d0d963c0902486c312340ff433783da0cdc5fc8ddc85a3216c3f14267957a2aec54e900d14cd036e1338ad0806b00dc01a8069069a1ba4355879080fb0184019807d00de19541f381351b363e648a18221108e2f8c14e80130d5e0b448b8837706fa153c0d98395210e036c1a5848d08510a7609a83e700da0b1414e407d8066018403e870b109e4ae473082838ee642ca03ec0610e0a01f20d7c013001612343c48a3480fb00cc03e865300c20a0c0d7800907ca072c351828886970d144fc430d86860d82141c6af05a2002c8d7878906d506be019807d0ca60184351834d1bee07fa03ec1af00660184170807d0e0a0a0a0d1d1bf034501f6030803305c2003c2ab8137173e00242fa878709ca13646a2807c85c30f9477b428380c20a0c357803300161e1c1a48373103606ac615817285572bf42cd8b02850700cc03086a3069a097c03c8ef70019097e3c384870dc506be0198061218e21443218221199e06bc1f291af18ce0034155424585721ef20f3c57b0ae6026c17087e8806701843518032834f01b403382d3053900ce0d3806100661c2c5f440338066079c0d38183026a2e020f3c03300c2079c6b385550aae153c1228a2504be197a122c0610e0a190403c81ff07a61904122828283cf0184382803300c2090491880790512079c3e48f5683cf018485680610066090403c92310512072c13f81ff034e00dc158844310d2079c21686870fc5079e0d3838f0c1a17cc1b487ca834f00cc03081e70e1609040d382d1178e002c09a818306fa06b44a3415b86ca056a0d3c061034e079a120c5230a4e1b8a111c5691625079e0f3803300c2359c3e485550a9e179c111824100da060c1be881103661e447ce4241801609041be8079051e1c3c2468a348563197c89381fe853b3bbc1be42458f0209143a081cb09ce00da141c645240a00241a6427f850609fc3724289850a0a2437241e780660184038927d0a46149c371871103ce1f2c600888083cf01c403787c9239e179c0f9906e8067018435180610e0a088c03080331d520d220abc39d160505566718af8806700cc03081e70e1621940ab829d00260b445e3800b026a36442a787e30b7a055424686e703660dec1be81750d3a183481d429d80c2069c0f3415790ca1c2c3b58edb1ce60a740ab854f0fc616f424641e78562079c009800f061a0182158c0610e0a079c030819707be018c6fb803683cf018438280330446079c03081af056201e40ba854f0026003c12885bd14621afc35e85df03561a6425486e68563107c1e941e78562088a019c0610d4600ca031c13703ce2e7a019c06100661c2c031834b178e0db4037834903e606ac8c2436d86da0184019870b0696004c595806300f204d46b3854f06de12346f2814d038e49721b7c70b1d521b9a1b2c365160d0db61a5803300c21dac35943659662162458b434b80c200cc0d3c70b034d01f669e86230496057c7274033871a00cc030807d06961c140308349035630aa12fc4e504bd0d2e03e82b185a245c4030425f8efe2f12101c2030be108ee290851d1a0d080e1688613172a431411d837a80fb018c01991cf00fa1f2c825806a80670e3401941e7a5d23592019c0610e0a018c11180130066018403c83d110e2359c2a787e30406079c1ef86e5091a12ac0d58c4c8407018403c813505a2091c1bd82030e7d088e030870500c2069e6b381978aaa155c1a6407983fe03a45e186e480670184351806300c201f4019801305a245c44c3807903ce069c387848d250a1bac09a8196834f018c030803305a2) (ReplayFast.packedGroup 6 0x744057837f030e07bc4068185022a0d7c11687f9172a073c13641b5952e0a8456486a3036a0a2429a8af30e0e1b9c23e914105172ffc0cb42898f521bb437f86bd15e61afc22d81cf0add06d654b82a115620ebc0e881f7036a06ac17a88e511ce307448384011ec60dfc176809d1dea158a11bc2a1075e005c08581630ea21d643ab81ef16ea074417a88e7120e051c3a28530838b1f3c0e241ef851215540f741d58d46223a0e2c6a3025e029420e8b55002e472c55d8ad124fe2a8c18b81c50fb21bb437e84de838b2b4418b8abb0d46005c4c48981131a367c5c1888d05ea07440ea87c90aaa155c4d181c7037609340e28021177507560e88ad1062e058c57e8a07138e1a8c3e58a290592268c0f78751046e2a241508ebd03ae29140a381d4846f1a8c3848e391af907be00b80a5103644dc217412f802e04bc1f388cb0d4620342228d67239e071c7e941a7853e101a0a8c9d905ce02741a080ef14d904be09787c502a21c1c1578cbf1729054609785570aaa1f243e280a510361e1c00b82510042042c09a81a71d960df2097c0a510361e1c40b8017009a1a8c0858135034e17bc2fa8541087a1fc4361826306f1042e06f8f06802f029400b80611dee07bc00b80a50216153c030806d0f1201f477b828b079a204c03884290afe1f6c3518078821701c400b80610f12029477b828b00da01f429b4017a36e029400b83db109a205a00bc12f046e029400b810b162a153c036807107ca4c341f487850f122d4c09c8f051a9a0544686892f0886301c2be80cf0b961314887804287cb042c0978b1507ca1e148be8dec87cb04bc11b8ac915be2ac41d780a5002e2d1c0858b150a9e01b40388b4107ca04e459c8753091e0a9c2148c070afe117c25585b914f60c5436281cd152e1bcc404448f8272153c03885470852123a2a3c06d00e2004435388551a990f962a7806d1dee1e24351828b0dd60f348a042a780220f92097c12f236d07be35591b482a301c421481ef00d104be2a380a5002e05441538139025d15be5ca85ec854f029400b81510f0a3bdc3558cc4802f36a400b415180e201b4052856f02a20fa49868b531e0a0a9c91541518a9a469c05280710a8e15bc2e2857902a221343e7857a8bb32b0455483af15ad15ee57f8abb15a249fc5af8aa3062e15ec3ec45c58a9e161c71592370afe11ec214457b931226045d18b831a920bdc22f90908af315bc2a7854700da01c40528ef70f120a2c1e68429180e15d635191408adf042c24c4547846e46da2a0cb9521ad0f9623d909285c318c47ed410b821646da11cc31716c1005e3bd801707c9042e085856505c208dc3e78026825f01b403887850d4a380493a8239204e04bc8e386f489d70b0c18392f9061d136e3a38e6c83d31d14709410b83d20b8405282370272042c3bd83e59092332c2a0410b846e2aec17080a502722bf4085862d15fe281c51f89c7160a15945aa8b5f1606124c58083e50ea60fa40608aa287cb2c0c5828b5f1576029409c8aff140e28fc4e3856516aa01b40388b010ea60304551930d0586443c5a9830f060e0cac2e480d900864bb41e88f7b25e5030618b87d9131226045d18b831bf6030211bc0a5058a0e5c11b84eb1729042e08581e9a47a2b42085c1e905c22bfc582856516aa09bc05283f90a8a2d7c5818523261a0fa43a88785160235c4887847308e2042c09941e9814a25dc1f2854103d2136c56841e985c22bfc2b28b55160a02941f2854116be2c0c4bb8b010ea635c4238847300da01c41fc810b058a0e5c45287d9026607a45ac45418ef6212440c42e18aca01b403880a51dee0b843c4828b0a6f0f341444531970a0a7c5c7838108010f3600886ad0dd615542218d4c85131a8c86840a58caa194c052800b079a002401b828900c210b638286a303fd0a26052828886cb00240059164851319543298b8901bf1f3c8e540a58c9e037c3c280a500c21aac21683651d4e1c3c144442d80c21aac3c286530c9e07d479186e50e1e309c24643658a6e1f4406f80a500c20d9429889cd108e214c8f786ab0f0a25dc327862516922c5c5708acb15662a641d78313054210b42a0845f0ad224f46e3888d05ea0bdc20381d1015e061c372834b068a1f6c87e454180c21aac3c286550ca628d40ff91c70042363446792848a6f037c05280610d561e1429b81f51b2914de052806101be14c44e6885315a247bc5818365151225dc55d8847160e0e143558785154649fc7d48f1b12090d96355871106c914c603086ab0f0a1954329864f05160a1c03c8c530e821c3c6d7428985121cea052c0a5236d148e57c8b5f0a2a2aea28bc66700421b0a052c0df0d4a029228acad1147e271c551927f062e1f644c08b8311ae0bd417b81df017a02fc5308568814b1e1405241d5870239b206fc0df03aa0184429901a89bf30bc54444db96022c0c91e88e083ab075406fc0df0ef6136c03091ef109e1c2c66544db81be15148db41af95764cbc58340df835e037a16bca6301e62a020f8ca89108e34220d7c0610f121954329864f0e0a1a8c0f88517189d037e06f864f035e009c1f285150caa0b143e582d7216106be32781af09331f3c57c43fba01614d42988fa508d2136a0d7c0df16ce469c2a687cf035d0b5e09b81cb18ea21d485f41af8c9e037c5aa862515a2)))) (q (q (ReplayFast.packedGroup 6 0x29400b80c901d604147838063018204d489385f5180e15f40b1c92f02c503ae42480ea819303248db41cb8a9e02940b9804d09c2072a11fc6a30e061b8a0e5c0a51ca103260e5805d014a0324153907d1c86029402e81cb01920a9c2a7883700de005c11f8c4b224a13642709038847f029402e81cb01920a9c91e823b0272153c41b889508fe14742428577047e17ac2f28ee521c908ee037854f091608ec26c8c4a854f153c66482cb0a4203ba064d23d0396017405280c904c341f46e08dec8193072c02e80a500de153c02682f3180e15f406482a70b72424c9408913173e2e54309839281930174052854f03960bcc6038017009a0b8415f80c904c2359a197cad915da401454842f38a9e149428e81731bd90b86245878722790afe2e58366855f113c2b142978b4e29b42cf8a72847f172c82941cb839646da0f7c1ef16e9072e052801700ba0a5c0e5823f07dd0a7660b8b28847f029400b805d052e072c2a7823f22861aac1b186dc852f017405280170a9e08fc0bd8297236d05ee2a7817f02f60b346034297814a005c02e854f047e37b41ff878f052e440473b8c0719423c1489342978f9e005c02e8ded014a0ffc3c78817109a09542e2854f047e2a8c5688b03062e0a5c2148c0708be1b6424186df0a322b9437d87d91c2a262214bc54f09123c2461a857d24f6058e0668162847f002420c41cb8a9e1ec411f83991c9e2e2c0e58df318fd095602e854f002e02940318419026a0a740098d9083970f9c8d7800d18fd058e74885ca80bb01740e580a502c6009c00b82358d56450c3be825482c746dc02e8be70932017405281cb002e058c1f781dfa2861df435583eb0889058e02e81cb02c61df41f741638f9e029402e8235247a005c0e583ed1f220abc2668163075a4a945aa89c7147e2bf45688abb15460c5c14b8aff16be1f644c1898117062efc17b81e103be02f42918a610c5a2ea421c844f25c50abe8d693010be90a5e3558255a5c600849144235814a206a0e5c05d002e029411a81050263135c3c184e5178a473c8e885f51a7a04c409b805b04aa25fa082c1cb1e0e0cbc1f38105052d0956358915880a70bc41f18053083e112a11ad1b700ba1f3c11a41cb8f060952082c1351022041403387330395041608282f284ab13945e291cf0f6208fc39e4235802e029411a8783121e472c19781351022232c0338b9f0f161cdc0824235814a005c14b881b239613944af4219801a0d9202ec05d236d080e1f5912b001219f2097c0a71915017691e805c80bf213462b405d825e005c052805d00be2ce4013849519920b2c0608b470a42080c37686f30de22a5c57980ef04aa1f14713420380be005c02e812f004e0294664849507c6030428d8521168e0b2c58a8b39165e2d5407787c516d2080c2f08eff0ff2113c01090c50d7e116c0d58af3061e11ac29a80af1c45017e02e805f014a005c3e78150842733241f183ff0f1d054658183ff17560fac8e5405f89321f3c02f40df814e44fa02fcb55025e017402f8b5d014a005c09c80df16d62c04568925102a2206c1d6821306422a2497d81cd037e3842109c753140e271c37787970fb226244c0898d1b3e2e8c46b888d0e8e2e3428981d1042606fc54482a1148a452c0a38e6c842718c40c5856b080e02bc1508c211511054692882c302a22e5430a86130fe2073c1d282ed011a084a06fc7970f1e206c1f580de837f07347b491ec82a3148483185ea80bf005c02e83e3025e1e5c0528cc925ea017a077c7cb01de17d202fc397208a31d4098813709d6434c0d9826304950176097805d004e017c1cd8b4681d7366c10c405f825e01740138ab115be005c05287970182017c1888315062629ec54b82c5072e479405382e7039206fc5ca8e4680bf029400b812f00ba009c3cb80c1162a2ce45588adf16822cbc5aa805f1172256c8948a97058a0e5c07540ef826e098202fc509004e2ce456f8b15165e2d544b282c5072e017c49c893d174623048948a9701d707344ec82e7013a0d040778a7a80bf0e5c1628b3915be2cbc170805f0de62a5c0e689d905ce02741a08a7b264e02e40778c750ada22dc1d686c92505017e3a9835114ae287c2e6815111d22e8c3a38b8d093637ec075805f1252237411a84d482a30e5c162875315be05445cd82f514f6076c54b81cd06820b9a0a8ca57143e17341d683b7208a31d4075822d026e418449484d5172a10cc20a40c18f1e0a5c783405d80ba1f3c2a28b0280bb469c0978b5502a212643e78797138e28fc5038afd15fe2aec5688aa316be1d4c060805d0c5a14520a8c4990f2e04bc5b38397058a04bc5aa8b590fb226244c58ba3117e1f3c1cb82c515fa2bfc5688aa3171a19ec0e6815084ab2e7c12a429787ce206a097c017014a04bc4268817199e0f7406f8d1884db0fac8d4912b23b908de73687a883df051c298402f858600ba0c2c759052d04be0c286a31e5204bc00b8db10aaa07bc8e787aa83df0b0c35181f3038e06ec853824c805f032c25c402b805e00ac2b68a0a838b101c0a387591ba906160528da922f6071456f8ab1030a06d618981d5152d06160e28b41025e2b2456f8ab1075e2c145978a57143e278405280171b5210740858b5524a2075415f8a97054208dc0da897312e225ec47388f1111a2efc17b8401080e) (q (ReplayFast.packedGroup 6 0x18c46b489070532100c5ba814b09f214c209cc03304f504de3318565164e39ec2fe8d5c826b1a949a4812b0a4a1b643c989ed23d104ae35287390e76110c4f6922d0d8606b489385532281045e35286c3039e071c7bc84ff00b50326064899b233e08f45bf919a81932d7468d87cf22522a2205fd1270b09010600b8041053602fc5a78b47105a20bc597914915bd02fe00b8041053620741d184128083189400b80bf01922d045a78ab1169a2d1c3aa8d0f2292266c5978d1b160a04ac376813516aa16842ce86510c9a29ec5798f07022e2ce48948a97055a010209ac12b002e2d3c5a386251682343c4cd8d1b136e45245588135026d01062dc8041068e1034114845f03a21b5209bc6ed168e2bcc37886ff167230c454b412b960a005c5a78b470c4a2d04687899b1a3645245978ab10256161c5aa85a10b3a193453d8af3022e013c59c912919fe0a9454b412b802e2d3c5a386251682343c4cf8d691336346c4db9149156204ac5798135874204d459c9129152e073419d82e70f8e319209ac625002e1a8c383811705fe2c5496e856908be1ba46328131a5c207da095cb2f168e34bc2fb8eea823f005c326857307bd03262a680bf019245248db40c98f9e032437686fd16be30c454440c9802e02fc3e78b090c4a2c04687899f1ad2266c64e8a3f138e2bf42e680c915ca047c3ec8b550ca2193408b91cb009e2bfc44381d10cf60ab460a411f95460c4418e831b14da2a24020871d186202da08bc6a30e0e03ae00b80ea819316a429a8d470cee05243a287470c1502fe3128017017e013c0648b41169e2ac45a68b4716720dc44cd89b71a3644a454b81170de22bcc077863f0c822c54582900d14f616fc02090490d12494208bc0170c4a2d3c1b8899b1a36239c5a08b3915be47140278f0101de18fc30791f7162a1da42389061023e2b22064c54d017e46dc5b1862501de18fc3e780c9047a0dc44cd899d11ce346c6cf8f4d138e2b445518aff15f20eec18b8dfb0ed2279a064c017161102fe8bd91690d46189400b80c9017e045c5a08b4f15be1d54729899d1b3e075454b82a10f460a2208bc0bf0dda005c31286fd0df603bc31f86410c8a1f3c3eb8b0915a22a8c57c8d8314da472c5448ae503d601040e68341044d03be00b887324a103ae326848307bd02fe00b86a30c4a03ac5a08b4f1562471456f8ac90eaa394c4cd899d1342239c4db8d9f111a4944439867f0cc618fc58a8985022e320c17b80bf01de15a49058af318ca2a5c6858fa881df295c50f81d5152e0a840a387a90a1603ba08bcadf036a2ac2075c6a30c4a005c92888730cfe18fc0758e53133632743e78ad115462be418b87d90b2e2b943838dd081d7005c8cf40c9802e232c439867f20c1017e568883b1605005e095805f002e190c428881300c20e3407583d3218e3d2c110811701924b2410c826c8257017c00b864310a201841c68369191210b208bc01700be0884321885100c203ac03e8f91071a431c3828bf30d46111c0a685bd0bea18342aa8420820b1e14986410182ca050c0ca40ffa396215c56840ef8542075c0ca840680bf017c8db40eb8f12204a02fd305002f005c40e805f01d601841c680ef01fe19541b483d31f9d03fe004800d0016445c14192bd18cd03be40e901b219e1e241408fcf0e161eea075c05f236d032632a8d10814b1dec966405f9432005a026c5871d0e3a9a00bc04d014a0184064877d1026214c355914300be01f400b80ff1f22358c075854f0bde15fc08087db0dc903ae026807d002e029403080c922861df4409885300be03fc1f683630d5603ac38786e5020203bc92b41019a7a28ac39d40ff9c7e077a075c04d014a0184064877d00fa450c1b186ab002e03ac2468c530dc6477c077c1b30e750326052804d00c201f438286a3088e03242a787cb0bd617d407792148193013403087050d46005c06481011e52404c3c380ff01de0fac0cb81f3210d04060268061014a1c14064801701d603fc07786a3051503fe3518705090211dc21640c9814a013406480610d461c1412f834901d61afc79492008193013403086a30e0a005c06480ef0aaa155c12840ef809a018402f8705088e1a8c05285eb0bea34f40958fe300b503ae03e8061071a214c20e40c9801a0d82060c7111a11018e90e8bcc80bf4c74026400595f22aec5518093000a309202ec8a90ad901368db805d009a005c05282350272124a02ec0c9009a01742a78017014a017c037907d1bda204c426826100c6301c6259125060613845d6897e80c741f4409884d047604e42a7847f0a3a12142f58b95190212ca02fc0c9014a017400b8f0702f637b41ff878f009a153c02f8c070afa058c784405f8d46153c029c48922810136064805d002e02940268cc900be2d340298b4100c61de48b34063814a005c026805d0192017c029825480bf041415382cb19923c1c1098e77135501360648017014a0134098804d00ba017c12a8779039637b202fc04d01923d62026c0c9165e01742a78017014a041402f8b4101d62d1c026806305e60b846038b390ea6030426c84e1218a40e49408e4f026e0e4c12540c18a9e01341708b3905e615f4603806f168e2b7c55885f502e603bc09b89131bda1f1c84980ff02024bdc57980210de2045c54b838f1a61018e02e854f009a) (ReplayFast.packedGroup 6 0xb7c3fa418d8b7a07ea088c10b0b0e002c0068009006e00c468b80851346063488985890b16163c88b91d7201e07ec00a82f30222061c0ce8f8304860d2c310901900c2070c4f982a1148e096c1898633105e0eec2508ea3080d0bce0058009001a042c4d1818d2226163c179438d8c6634aa0fdc71f1ee90636085818d03f6445c2d082f283f7042c0c681fb23ae1694179c345201d07ee00685870012002c08581fb006e00c477687dd0d1213220c6c00d0b0e0024005810b03f600c468b87e7031a1a2c088900f0b4a34ec8eb418d801a161c004800b021639742a781fb0062345c88b865d0b42374c799900e8237391459882510561046672282f281db16c465440c5881a146c26440a1807614d42fc8ec50ba2174c4a784cf09a222ec6e68475122e246c45a8747171e063408d80a1023203d40768319018905de1d6817686fb0d141618d4b1d7605d40d143798e220b0c8788833066d0db63518c4f202a1b9a1b4c505243a187216bc36d05ae0da42c78a8915fe3b74581436994ea0da4531436d95162c3c76e8b1285af360c16b8a7506d33b7453c4367956a2c645848a7f15c62b342c780f2833f41240378e750d2e1a7c0ac819e86cb34ec0258ee6831f2bdc2d58b4b167a2a6c18f83610bf22c220a2c18f028a102211cc2390b521f621b1caa114ca2aa42d58a81141e0d842fc8aa285130a241b6436185421bc429a803b032219e44a7895111aa37346cf8d21094a1b2c7d2434d8c66361a1a4cb510c522c921a3ca7715b50c7639485d085e70bcc53e4303875a229217fcad7155229cc6798ac085e72b841798ab283e71f142aa819703e63a5a179cb5122ee243425042e18dc61ebc26442bf8d5a10ec7d942b194fa2b845598b0716a22c940c885a10c5235ac83f42ad81e62a8c0c880f3156a2a9c4188a090bf235aa13fc385160d09ee13d868124f10696056815d0ff5020e04181c7128d020e351870b010606946fb8c4e834b069443282b10105069604186a30e164cac6848df70261056e5378b0d1a6e2b4a09bc68105e9020e351870b007a0afc041932b0fc604c409b85bd02b504de882848d026e07dc1a4415b8e161a8c01e8083265604c43f180e7057e380c2e3413784fe31ba098c6a31f65020e15f86a30e160d34164803d1cae2fa442c88650f96023c04a813100b61af422d8501026e0a9c3ba8777091a020a09bc2c90ace0cb42e382e9035e0adc1d5413190ca216438586a3069a0b243e5855704a20afc4278e7b012a023c40e803d17d2015c09b823f0dce04c416587510eee07dc35e832d056e31847c6845d05d20eb49a2837f237220144cf89a11ad22234339815b0fa22b440c88a6c82b729f454c8ae11c4a2b2a09bc86510b21c2c351834d05921f2c2ab861b057e213c04c8095011e207401e8be908be0ab417086e1035e06948b58161072a056c175832d026d06be1a2834b034612420adc61b0d4606948b5816105be311c2e3848103ea04de0d7815b16a22b8c5998ab5163204dc53f415b8fa2056a156c70b0d460d3416487cb0aae0afc04c8095011e00f4037806d091a0ab40fb856709563a42156c865268a45ac42c82510c36213c73d881d0d461c2c5f486e517b6251c35e84ab055a3d1416f8161030e4754339894f129626dc60680db094246e2170c6e506921ddc00442cb847e1dd421642bf8e161a8c15f834c82530b240949210857f1a8c2a98d8c85631a8c38586bd0eee1dd46178e570876115c22c800d0dce011402d81f70ace0cb416191bf057e0ac44ed80d50306318215fc0cb059504c60988aa9065a33ac15f42cb8156042215fcb310fa22bf2158c4570b8d04c611f870b0d4630bc373877705e204c2156c7e310ca159c55487e9068a29cc5868cd716660cfc56b83bb062220743a888011336239c5cd42a78dca1ef413f81f6854b2aa43148aa681af035c0c0857c8537376493c880085330d0c3f34295817216541e4428b9a96106c75d4289923a235c4e04281839e016a136c46508d22dda130c5ff195d097e81a8b0484ab1f242a8920105cd09463008b25166217e4583423b8ee22bac2d28a72846b12d4022422990b640a2113c935133215ac6778c9b1e5e02bc55883ad18722b7a110c5050c3908663e387c90899084e5838b17164a17e460c41eb95f2164c57d41df8cb6005c32f41cb968e2ce45c68b40836b005c0274195960a2c8c58a83c91ab2362a0b9c29507623d0a0b1c8590005052618981db176e34c2095c1c7037a0fe43318103167a1bb438c871315ee2d2c435853505422c240a4816302f64474095866f0cf218940c88a7f02e616ec76188d1156a0c4c7d7412b8e262d2c15083f90cc621ac38c8af70dda253c4a888d51b3e26a48028a7f0ea23a742dd812b0e7215f42c0851f1d7d05ee3318b191cf63e8a0b9c3f90cc621ac5a5911d0b762c240b18d2f0c4a15f4761845f21562ad20b4c1030d461c146268215038e065c3e58d8d1b6243dc50b8443086217ac79282b082c72c2433185f70bf22c9c92887f910e6040c35187050d7e071c16c81970f9500664988c1d1246253425380190cf1053642d90de8297185c7bb414995ee2c242c385a30b4a16745a78a7f16660d1460f4139956a2b8c53f83150322198c52f8a2713d249ac5a5886b027200cc5668cf302d203cc47588e70c5a))) (q (ReplayFast.packedGroup 6 0x33a40e381cf0cfa4184353845909fe1af43828023019604ec4528ff9075a3f4439c41c1868a0e5c03e885b10ba0b1417382e9014e06344238e7b10b2207404e899b133e2e4c4db8d691c164d1467481c71f1a19f483086a708b217dc35e870509f64a4c0118563015e088c2b58d2f15cd063615985bb068a0df404080cf043a08d412a8580829f432c822414b84964112088ce750819042e0738bfb14ea437456c40fd808a2a44576897b111a25e46b48fa115b20a8407e8b3d002e211c58e87f50fe60dfc2fb89f11f9a29d46a08b0e81fb25bc6068aed166a114c58780fd00c22c7207ec9791ad214d47d08ad912de3034331907f0c522aac658837d158629d483085f7010900d64298cbd1986408401a40c193523b3c7704085832216ac33c4047856616ec1be8081019e086c11a8582806f0c6c74f4031909631740a587f4802b321475e400d8012042a005cdb70ff500260058009001a03f400a8031008e00dc12d4047808e0a0c36b8031103a002c004800d01fa005468480350de627ca023c6ed006b00c40058009001a03f400a80470c42211441d8035222d011e68b8f832032053c88982830dae00c440e800b0012003407e8015022239945e98c671072445c7ef85bd201e475c05c80c108d627cc2b681db14b224e43cf8f18806f20b44178821222e07ec3104035829a2642018c03504b6011c3108d171f0640641dd800b0012003407e8015006e00c44f98313031a0db4042418d9a2e3e0c80c80470c4200c44f9803504b60eec0a791130016002400680fd002a1bb438287190dae401c8eb4031808e03f4006800b001200c41a1871b1ccd02160e086d6806b00d488b80850b7a475c2e0900f00160034004814f2226214401b8d171f06406406089f306d610b436b40c19a2e3e0c0058009001a00c40609032810b00d488b8851001a002c004808505322502042c00b0012003468b8085031a053c8898035222e214412180b911a6403a121c2830dae076c02386210626002c004800d01fa0054379814f22260a8401a911710a2044412188a90ad6189417c88e911ce367c483881710260eb43a884070f52061c7a7424383b60c4c47582f883f727444c841b98aba18cc7524047801600340048035222e268c4e88242806b00d40dc91d70cc603f4005800d001200dc01881fb081a011c622862083f706e438c91d6808f00d400b8a470016003400481b923ae268c2fc85c3201e053c88986270222345c0428d5d031900d60dc91d70016002400680fd002a096c01a86d70eb6053c331825b0012002c00680fd0372475c01a86d7222618bc08880370062011c3ff86ed133610344db85c318fa403c68f9018806b1c3c01a4047829e444c12d862f0ffe266c68d814f222637ec317800b001200340888901008e345c04287ff1dfa266c4db856b0d9e2ea40c641b9829e444c0058009001a03f400a82830dae1bc40dc825b0eb63c9a0dcc00b0012003407e801505061b5c29a814f0cc6444c0888017148e189c4e089b7129e19bc2fb8a0119ce26420a7c00b0012003401b842d03f6002c004800d029e1c6c4a0414f829e16cc88b800b001a00244d18061148e17e463e90190dae06e42dd900f0b6e475c07e801502220c641b0862119fa2f4c4c841fb83f606e463e9019029e16cc88b85bb201e16dc8eb800b001a00244d180fd002a044414186d700c2291c2fc82cb13e60c641b08621024e090a165c00b001a00241418c7d006240ca0fdc14f0016002400687e10fbe0a0c0fd8d0912810a0e004800b001a00dc21641fb867e188418881b9029e16cc88b85bb201e16dc8eb800b001a00244d180fd002a044436b806120ba0d820dcc00b001a002407e8015029e16cc88b8839132221145e98620829f002c00680091a2e02140a781b90319053e005800d0012053c4d187e7108e090a0dcc00b001a002401b8d170b06053c07e8e5d0a9e28f40dc88470fba202c6338fe11c0235820dcc34306220bc4005800d001227cc67e8991037218840058009001a03f400a82a1006e345c2c1814f0c8e445c4228e5d0a9e291c4d185f90c4a04446a0900f032219cc4ab888d21ba10241d6839d06fe31d46dc87f6837339940a7c00d0012002c72e854f006e345c2c1865d029e3eec310414f801a00240058d17010a053c0c6cbdb1325053e0a7800d0012002c72e854f006e345c2c1865d13460b44121414f84b60024005800d01fa005444180371a2e160c3128f871336346c37687050e361b5c69889f281fb0e4c63e90192226002c0068009006e00c40fd91d7031a077c4d8862101fa27cc18991170222268c0dc85c3201e02e41c8825b002e0a0c52386d70bf2189c14a81db1aba24f441e8dc71322053c17d41b98016003400489a3006e00c40fd91d7031a445c38f89b10c4231f480c811109920b2c295806119ae291c12d85f9106206e483f40fd83f6475c38f800b001a002401b8031010a0e4c889838f201e170c6c780fd0f6e13221c9c1fb23ae1c7c005800d001200dc018818d1a2e02145e885b700c2160c66b865c871f002c0068009134600dc01881fb23ae063488b89b10c4231f480c8391096e096a179c6271ab907ee005800d0012268c24b8037059626c4389803118fa3d940fd82438fa2319a0fdc71310b2067422e850100b21f0a0cec6c50fca) (q (ReplayFast.packedGroup 6 0x4e2062c7970cc6072457b81030e1e0d2c2db848300861a8c06286e28393072438282b28393167429a8ae314fe0e444a788d51b9a2b8c35180c1111e2a6a060c2a10dfe030209cc367027239ea0bfc6ff15c60a8458c87970cc621ac29a86270bf2362c4a6895111f2367c3d487510ba213343948ced168905ee0bd85f9164d040e39183430fca2c2442d8b3310ba0d0c6f58b19001216240bf8e7b020627e4028813882ff0d0c6f5885d00121c8c99c81bf06cd0146041834b0e460b0c878911503da417c0bf81c907e60144147830d0dd10e8e42d884715fa18a458442cb85962bf21c9c62707250b4e169907a87331c9c73d8b0d16322b9c95a8cc707310e764cd907e87372bc44228ace87332c4c56988451a5d0e56472893524c6279a1c9cae515f62bf457c8ea71f9a35646394391908a14d4042438f82a6016a1bdc2c3065a008c036817f03f2421a185d2e1058647c46ad802301f6417a17dc6ff0402235438282fb0fc216ec539803b06162b5c18f8bef1a4206f4851840e861716ec53987050402346c47388d506062aa420783192522083c0de8e4b15820bd41e1803516650c0e2dd87e126161c1416190a300461aec2b88c02834346fc0d042fb8e0a125c10080450dfe346c17d8b331da20c0c19f8cbb06f62aa416188db05160e3c0e8830b060e369488f82e705d2071c35d92810aa2121472f857c871f1c1419f8b6d11b62ca45998ed125221b4c22f90a3038e1aec1eb80670aa21134467857d09c619721bdcb290dfe2572181c2fb16663b443828b290dfe346c46a8ad705420c0c6988aa886072b5c38284970402011418142fb8e0a125c10080450dfe23543cb8e6515ae0a8417d8aa906070df41968a73135206f485142fb95ae2ca41008d1b11ce235417881db06260a74913820b058a1a943d081bd0aa2154c766806703fa478a14bc2472341035e06b85808303163417d81810f8a15442a980670e0e2ffa0ffc7f50d261fe20c0c2fb0b1a0c0c2c385810afa06040ff4241852e49820ffc6a30e0e09040ff43718f922e42181c58d09060bee27a8a7b160a169457942d195e6162c2ce842516290b2e28c866e8533449c37192f707bd01ae89386eb01d2060c4ca406990ba2fea033c06700d601a40064283969e29ec5918ab115922c543198dfd19dd04de7388ca3026d098e3bb87750019096e354809f1479090e5618ad9155633cc53a423590a62ff20c9c9c5133e35a4319899911f239fc4b288f10eaa0f0c1af81930b9e1cba111c747170d064e3a38192843b0cac75d41ab835607da10dc65903f7195c00641c190ae214465e800d0c9233020d6c63325a1063637f8c5f1246348471a84a2829f21443f141258b660b42065d1bb1605028e6e088150a4e205a007cdbd1695002605186c7024a00240078c3310b2211c42e885b01960b141cb8ce90086053c0c682bb114a02b43fc86a50f42003c67481f90022023c04a82e917b61f743ef83f50d7a01bc1e88c80831b04940a78c3310b6032c8b5884701461b1c73d8397058a33a4021800910b2217440e812d011a02641749061065a1f743ef85f70c3a140c28284cb0f422d94903901706e2464c4cd899f136e346c6b484fb1cde2f620a7c0cb072e0b146748043024a00240078c3310b6154c3e587a1015a04b4048808d05d2276483087dd0fbe1ae430e850309964532056c3970e6a015405640a3824a00246198859108e217442d881d01960b141cb80a30aa61f2c35187a115b229d459e8aff16522c7411e81910b4217e43148673129a252c47c8c0d0ba6201c08a8302815b016430e90608147028c58780cb14de30cc42e8ad3024a2c2c42c8b1310b62c344238e7b00122074162839719d21a8c545916b15f236342fc809902b622944ab83ad2365028e619885b108e049473d800910ba207406582c5072e053c0518ad515b21a8c6c68099011e229417483ad065a118c5f580da81470e5c16280cb0012003c05182e705d2073c993808f0f421cd2051c397058a032c619885b10ba211c00481251cf6053c67480870022003c42c881d06a20cb43ee80ad01460db41d68575013231d20a7c81d16662c9c5718a7f167a16543518d8d1612023c2fc82e91aba0cb455a41259866211c01940a3a2d6028c58d8a73155237f423140a3814629c457d8391154d028e231899b1332267c4d089b711f235a444685690ad602bc0518a6d1606024c57f90dd154643c454440a3a01617e46c586650ba61744339850b024a10dc0c888c514f224647e680a28013002483040ad94ea2cf45878aff15560e44594406394ea2cdc5948b6f15d90026619884701960b141cb80332172018c0d68263001202b40ae82e90d4e1f74095d0650d7902b600480ad00b60ba428287dd225d032e1cb87f5058a0e5c1a282e9015601f4053812b05ce06b4131885d108e032c0a7806d04960024358805b20c21414037885909ba1ce43c98c470fb61af20a7c2c502760aec1fa88a4801301ac0348067001104ae1628397029d032e423885d10b60b141cb834505d2029c055807d05ce07ec0d682630cfa016c0658b3315c633a454d86a708b21af41f8812a81970b141cb834505d20b9c03e80a710b6211c42e818d1cf620740e080ca83f70b141cb904506f60f8409d40cb858a0e5c1a282e9014e02ac03e82e71c16) (ReplayFast.packedGroup 6 0x4b605d81710126073c02d81c70d4a2c1c3f7813f0d7a0a24165807d0c3604b40338161887e1e82096c3d3015204b417488a502c20cfc99e42cb839e016c35281c70d7a0a241e992eb160607345448abb0596117403380a905d20cb419f8aa315a24cbc7418aff09060db2165c6a5087a4d1a144c2c505923de421e8066827f28fc0b88b0716061d244e380bb0126073c02d81410e96012448a87ef25d6073454481c7037a2bf435286ed0e321c1428c804500c22bfc30d8289058a0b0c16a82c905ba2aec551867b1d060b2c568819b02c204240bc813e85132bec5728b0315fa0f4c536828915f20f561b387ca87a70d1487942cb95ca271c5368771063200ec1078bf508a9024e57e81710d4a2c1c05d829f16064bac04987ef15761afc3618f370dda1c643828021087e2b9457f8afb08461a9401e8a8905862dcc551867b0ea23a0c3678ad112c22e8c454899d13822dfc57c803516110a7e3528ea083ef1c6c05b8e490d8212f401f409395fa05c405d807d1c96354481e82c5233209445688a6d264e0c44196834306ee0aec14b8aa315120eb40fb90dd120e242c4738d6905ee2e641c880af01262bfc5e88ae482e302ec0b88f5e809b2bf43878ef1009a3ba49958bfb15f229b45518ad10c4e03ca0b8c81d108e216442e885b16122c0c5688171053e1d443ad8aff0d561c3c66686e308be2bf457c862f00120d2c55d916b17be3cba14fc85d15a2211c584881d00122aec6c4899911f20a7a028cb0915a22aec1da834b14da4374544834300a237ac612429f817617b42fb800902e21a9438c866709264d1c57d84cd074617420b8c29f02e10ade8028d551b110a7e3828009269109c638889ac82e3216442d8ae515fa21745688b03108e2c2440e806115fe2bec3ad86f1074603fc3ff8c97151226744cf8d9f1ad23e940b8858713761dc20b8c51915ca2bf458189c7147e281c16586770bf617fc24340ff95ca1be440e885910ba216c1d18b030a322b44150875b1b4102ee1388ae501fe0adc0308afb15fe13c44e38a3f140e00247d0814d15762b4457e83d3154649fc1ea8a8907b62c2497e86291c9a266c4cc899d133e268468d88f91b3e35a473f83dd10b22c0c28c86f10eb6370c3d48259192e37e4232829f112e062c0b880bb10ed0f761a1814d0fe6368c3f385f70b0e0b2a1edc343108e32e21ebcf8b07210f561e98aa301fe053457e8fa115a2002455d827115ca0adc0308afb15fe2f7437c8d9911d2239c2358ba313362be4698907f0ea22c246a2884704362f241ea881487a703fc0a68fa1001209c415b806115f62bfc02b82c30d4a1f2c2058a8907a6211c00181170fe50f4e57286f905860cb457e8ad115762c2497e83b5187616444cd8af9008e29b43b883710076064418f81bd0cc109c635282708027004c2248f7887572b4454482a1138e28fc551867b24fe2f741898e8311d2239c1c0838318be241c5c7821121ba4222175c719079d03fe35280ff04e3116c74940ff8d4a00f45448b07056e018457d8aff00b2015c5038ae50df203fc33386c30e2613f422c8b0307a62bf4128851925d60bac584875b0c521ffc64b8675133626644ce899f1a3623e46cf8d690d9e174c8028fa51d8a09c40a1816511990bae57f86a5007a2a2457286f900c21cfc8f48739241e1e0c00686dd0f920f5c1a282e705d6023c03385590a7e00d41d543d795ca29b43b8837106220cfc1b08ad087a70adc352803d01fe199c3898b030d861404282845909fa2b9402b83d31612070c42881c123d21ce47b58f890f063eac325800c87a72bfc54486f9160e018457d875b1042043c57c8fbb0b662b4486082d31002266c68d86cf03a219ec196808121450b4e1d683bb23aa0cb492f40ff838e2b94352803d15120adc0308afb15fe0b4c3898b0301fe1d443ad8b0912761ce426e806705921f2c1b3809515f22f6c2358aa306d6369c536896103860f4645489c115f90f3631485d120621ffa087c7a51a4e3f0a07fc2d30e262c0c0e382b715fe1a9401e8a8915ca1be40228b0700c22bec49d80ff09ba019c16487cb06ce02540478af917b61e94551896106d622a453689c1068a043c2e08afc81ff071c0de8aff0d4a00f454486f900c22bec9a391e90e72359c1b38af90f4a25844b18ba3115208344ce89c115fa03fc58488211f8503fe3c180ff03862fbc53642d3838e06f415b8aff0d4a00f45448ae50df2018457d86bd09fa116403382c91c024d1c16987cb12760f343a8838b15f202545ed8ad107a22a8c0a48b0905421db458143d188d618cc6b88587125a16621e6c1c70d4a1af422c8067059213f415b8aff007a2a2437c8e01268e0b4c3e5893b0ea22be404c8095011e2f6c235837705d22a8c1d6831110110ade3558705007a1af435f845b09fa11640e380671c024d1c8f482d30efe003474b82b703550ce645588f684fb1ee43dd853b0ebe09f439e404785860ce475d80811892011a1dbc1c70742073c3fc85f7172a19bc73d836709cd0ec65d28d30874b1f1439d85210e7d0d9e2a9855100cd0c360e88d2083fb1aa40dd8ed703f90726081832d0391031654d8009159a29fc2d080c502060cb409c81c99fd636c209ccae3054206442d087970cc621ac5938e7b0ce625344ab88f9111a174c4f8835321b9040e58c80090cc6))))) (q (q (q (ReplayFast.packedGroup 6 0x2bf43148d0f133a267c4d087471b3e35a4446816d200a29b49898ae482db18a441781911d8e09841de90dc81ff16f42d9851281772bf41148aba80eb024c544807b16062b441508b09105e2bfc379805f1602346c03a8d4908be02ec07f407580f601d207fc07b15fe024c5448b030de6017c065806115f62c0407f83a319aa1c6468790e7133a13246cf91fe81772bfc0498a8900f62c0c379805f1602346c8a589b715a22c2441782a10196018457d89c7140e161c05d8afd10e218a407f8d0f0b8616dc4ce899f0e8e29b457c8d9f1ad2098431e823680f7024c0308afb15fe017c580807b103a2164427886710ca2c247e38ad115fa094438986291bea266c4cf88e71ad204fc2b3832d0586161c9708673004606440578a6d03720acc57c413f95122a8c33d876080f722240b081710b662bf42dd8a6d01262a2457f813f15ca1be42c3806100be2c04551831900f637246988b090ea212bc583825113622b448aa819102da23ac6a18b9882db35a47fa867280f7024c54481710b7629b4551831915fe19ec09f8ae5007616cc57e86f90b0e1e5c503896112c6222c1068dc70a5a08441078b9905f209cc12b83ad02da01ec1d78c8315762c2495c81b18436205a0b8c13f15ca024c544806115f62bfc57c846b02c22a8c1b58da714da25842e083d082c31c4c995413f8126018457d8aff0b7a170c2db871f15fa4cac09bca6d07b62a22096c85d11c102ee2c3881d0b7a21442d98ae516120d3457c409380be2bfc05d8b0301262c040968fad108e2c2440e871b0f5a30bc0df8c8b15ca022c3789314825b02ec03a40df80be37a205dc09320f2161c7d6881d0e36018457d8aff00be2c0442c884f10ce21941288b0915a22bf43d68c2f0c52322c6fa80a7133e383c53640938e360d0c05b8093068639240e6871b19b202da049c1cd068600fc01e80df191501d68c7805f8d4a00f40968ae5017605c4049903b15760e7c3528a8900ea1c14041805f23aa4cac6ad81bd026e005c61f877d0dc63c3c875413796062b445838b0910e20f944ef8a6c80bf05c405d8093073e2c1c03a808300be2c0c5448ad120762aec35283131496241c48188e7181a2efc0e88d950ea21df46c48b0880eb2a240b880bb01260e7c568903b15760dfc5838aff00ea0b0c16c8aa3053e2c0c02f8e8280eb1a9409b87cb025a02ec03a916106cd04de0968ae515122bfc37c806115f605c405d8093073e2b4481d8abb0d4a2be42358d9923aa0cb409b8c3f1afe008c1bd809500ce036421f81c31b3a2bf41288393160504de57c806115f62bfc0968ae502e202ec049839f15a240ec55d8b07161220941da810f0b22491c3a88afd1b3a1c4c432827d053d04b605d81710d4a024c1cf903b157600f4544871915a20dfc583934514da04b457e81371a761f9457c916b027e020c4278061161239ec411413f94da2b4457e8191160e455415588711216005c6b48afb04a2306209bc0930d4a31da096c1710176024c1cf8ad10d4a40ec55d803d15124d14536831f0e322c1c2de814f0ace1f8c584827b154620744328b030542292c0d881368127024c09f812d0b7a3384544809302e204fc09687190b7a053c0b08abb00fa2bec6148ad10ace2a8c58483bb160e20948238a6d0d4a1f8c6b38865160606c457f81c103a214fc6ca83670ea22be4486880083830eec652838d0ea2333457c41b1954619ec0d84161812604fc09685bd02e21c646148ad1160e0e142b383511546411c3528b09104a1f8c4328b031d060a84525813795fe04dc48181d1181a36543a8829a827f024c0b88b070176070c1a28d51157604fc1e9828105cd04fe2e08345188e2bfc16187e7247e3924551867b103a21945688a8916060a841898136825b2b9404981710d4a29b401f812d1606058416282c31576070401e90c7161205c438282c70592019c1628abb05861a945448a17027e10ec84f41c195462c0c5728b0715fe40cc9a8867b151200ec1b5902f15f23eec568416182e233a45448093025a2c0c5368ae50d4a2c1c1f0807d1ace2bec0e08b09104205840de81c706ce2be42cc834d15fe1c141f786330b321bfc5f78d8311a24754606832d08c60ba41d68eb682c3024c0968b0302e22c1c57283e103822c2441086a51ace0b9c1768e4b065a4c9c0478ad115460a5c03383bb06ce05847cd924683831a946b38ce9151229b404990c703822bfc56883f105ce0bb4196932715460a5c1b5836715f10fc65368a89063e2bfc37f81bd038e2fbc1b388d115f22e0c46b846b0b324b942b6832d26350f860b88ce91512024c0968b030d4a2c1c55d83e11612005c863885103821f2c57f8ad100be0e1474191d5065a31c485182e90b66073c04780130ab10f86049812d16062b940b88ce9151229b405d813f037a0f84771413f960e208409f870507ca0fbe9988ad087cb208437f831f05420e141da8c6b17dd04fe37f806115fe2bec3ad810f15f23eec5688bef17663622096c0bb1b3a1c4c432829f08ba1f9421f82d50f41024e35280bb0126073c0e3812d1b3a0a2409f83e182c2117209fc0bb0126073c02d86a5038e04b46ce828907a6020c0308afb15fe073457e845700ce02a41748311065a19ec09f83dd86ce1e821edc67b15460c6409f42cb86ce359a09fcaa314da2be40aa8d290529) (q (ReplayFast.packedGroup 6 0x32746cf888d012e04b4098c83f0dfa0c841508a450fb219ac203412998661fcc3fa800302be045a04bd2510ea2055c39c87f30fea13fc755405f809a2c0c00286a31c3e017c3848a89012e0dfc1cb83a1074e2aec5688db71082317458483b51d7a241448188f1181a0d646c4822d0ea21cec0ab4097800a017c3848a890e0e1bb40268b030d46387c4e88ad1064221043fa884b16121fe43078db70c3219fc3478afb039e1b0c6408011087e10ec869857d15462be41dd922f18d2118a02fc6a300be223c544407b8152019a02fc0051c3e1a8c72b8db700be2b4403ac3a11f95017e02680050d46387c35e8c5d20c22c24028cabb0ff20ed458180051082387c1bf8f771d7a13f4482890311e230341ac8d89045a1d4439e8156809b00143518e1f0e06249472b804d10be36dc3fd83a11eee32643e1404d800a2bf40268ad110861a8c4928a8906421c0c35f81c7037a1af4028805f15ca38ac6b68981181a01d411f86e70ea21dcc13181d1161216bc4008a6d075a00ba03ac0051c3e1f544928a8915fa210c57283211c5635b44c08c0d1312248c38082c3089e117c21d84a300ce320401d8d0120c229b45848abb0656029c0638c3b21fe261c57d405f800a01441618afd009a2b4442187d50d461c0c70f86bf038e1af472b892503ca115c1e7908315f6019c0548d0305d22c241958629030229b4021819100ea017c4db894f133619cc61d85f720c22aea03ac2c301520ba4195870d0dce098c180812906ce172417087f480bf117c241807480a3001457e804d15a2210c35187031c3e1afc0e3892515121af472b8aa302620afc22f80510f860a9c424875116120eec400899b136e327402f8ae503ca120c0f540758b262be202fc8430e0208e2028c4a91821013600288611c3d00165828075000a020c5814005960a01ec568800510762c1c3cb814d243d00165828075012e0144584804d10a2342454481c314da053c2de8ae500761bfc3f28311265616cc2c3807b15a21a8c02f8abb000a309422f88e90dce317c186405f960a017c0aa8b00809b2c1402f8b01009a2aec0aac00911c1037e351809397fe0d9a026c09700a22c2400b8afb00f601d4582805f160205540498ae501be0132049cad115fa29b40c8801715f614d42a4809302ee24244858d9f1ad219dc1c8862504a2351442387511a1204dc544417794da2b440bb83792656166c423827e82ef2b448e0927f160e43740f8409395fa152424b8a6d15f2171c31385670125055604b805116122c1402f8b0101ce037e42388e0812f01d43828b04812703cc551407d865a3ed2028c075160a1c1458280df00ea01440928afd00fa267c6b4807b15a2017c049827114da025c5278ae4812f0644351882f0ffa1e5c24b85ab0a6a0e4489d86770bee0d9c312862915f6261c2f785eb012e48b414c4093960a037c03a8051024a2bf403e89a1111a26746cf899b11ce01ec568882f00be2c043aa8a8901262a8c1dd8313214a329405781d117a22b9409bc6ff2009024e72d8a89024a2bf45688a6d21ba0ed40048aba80a32be406f807d134222344cf8d69133a367c4cd88e700f62b444178b0500be2c043aa87fd00ea271c51f8a070012024c42d8afd0c5e01445728ea70976119c7968677031607a437f812d83aa2a2206fc0df160903fe1a285c1188d024e073932b14da2614551407d80f62b444178b0500be2c043aa80751b12343c4008abb077601f45518afb0c6618a457c8afd0b661c142b3407b960a01d4382805f16020cfc09388e080eb2c140308aff15f6024c03a80ff15fa04b403d8b091cca16dc2e181370e3208d203dc0ff15fa2bfc0498a8900f62c0c379806115f6017c580882d0c52221c33d83331a76017c57f807b01962c040498a89160603fc57e882d0de6018457d8629110e19ec0e88af91f1a2f6c05781b8825b2c1403a807b00be0554581812d160105565828aff012601ec581805f00ea0cfc54486f316021f943f38155171a144c181867a82ab2c1403d809315fe018457d8b0300be01d407f8afd09760cfc3f3858715ca2a243798b01138e258444588a90e8a27043a18af91da629b401d845512221f4a07fc869067e16b407f8b0900c22bec7dd8af90c6601ec5818aff00be2c045728a5d247e29b207fc86915fe024c544807b16061bcc02f8b011fbe29b44e8833f1f723eec2d6858701fe2be4572896106d611ac45491d50ada0f648384075960a01ec581809315122bfc02f8b0115a201d4551867b22520c4c4b18d1b1b8e25cc09f82f516120eb40bb88511186070c0aa417796062b4457f8b01243e1d0c5838847041e05b203acb0500f62c0c02f8b0100ea238205dc1d1171901d6582807b15a201d405d921f15fa2bfc0498a8916061bcc02f8b01108e070413c8a6d041e25cc4bd8d1b111a2e340bb90dc841f2c0c15086f301961ea428c85b71dd9070642380bb15fa024c544807b16062bfc379805f0196018457d8af90c4e31c499585871ae211ac38c8ae482e30224530416d908e205c40a92f50a4e077a05dc07b1606017c5808743029a2c1a03ac07b16062b4457f805f0196018457d8b01161220bc03a899b0e86343c6c48b070c5202ea03ac07b16062b44584882f01262a2457f86f300be032c0308afb1602271c5038d1b229601d4638858701fe) (ReplayFast.packedGroup 6 0x6e45af80051c3e017c0968145161206e400a83ad0d4a013457f80cb16062b440c5927f02be2aea0dccd031a0221247bb85050a061b140e687c28317001470f812d00be051458481810d4a2c046458007075a0fac1f48015001a340c68088490ef23ddc28187b8800f2bf456880051c3e12fc53680071a020ffc2fb86250f39001e00284bf15a2013457f8b03000e0dfc05d41819b6e3172003cad1160621043ea8a6d04820c8c3ec8989131a2e8c4468b8d0556074400340bb800a210400b8afb009a2bfc70f87d50fea1fe442585f715fa04c4536824106461e743ec862713122be45d180bb1e09057e6458397208a22946d58e05011a0a144ec830f037a07345518a890542052200ac05f025a0514584801715f600143528b0115a2387c00a818106fe3ddc278815f072e2aea0afc35b06b208bc0af4181800a1a940268aff01962d7c581805f025a0514584801719162b4470f87f50ff2212c57e818106d21b120c0c04d15fe00140de81cd15120a84888814914da2a8c098c0a700730cac174401580be2b440028b030d4a013457f80cb16be04b40a28b091602387c47988f511e2373468d8c9d1b3e24145c681d1007207345448131002a212c57e40399606210400b86c5089e000c4258afd02622a240bb8f6915ca38ac28c8fa5094e0a4c01c822482ef0da43fc415f846208cc002804d16be2c0c57f89c7147e281c090811d06aa2e1c44b84d3114611bc6a4895b12c610e4446844f1d7a1b140e68a88828b00143528b010f8a2b440268aff1c3e271c51f8a0710561d8c0a291451b6e2c0c5af90610bda1fe455d84f106fe0ed46c48f0113322684478888d06b20d6c3a38ebd0466045454481cd0d8a3da427e8ae50be611945c38afa828b013457f80050faa1a94580876315a220ac3fe86a919161f1470f87cd138e28fc09d90610bda1fe43f98abb09e20dfc43983b51b121e5c4cd899911ce23c41ac835b045e04540248afb0bde17cc28f8edf0d8a073417282df027e3c445b681de80930474024896b0e9d04ee57e804d15fe2c043b18ad1000a20ac3fe8e1f0f9a1f544e38a3f140e17dc5ca8afb0c521ffc4cc88f111f217442e984cf022a02b455d83b51cfe32cc1ac837f07021fd4024887312d61e5c3a7412d800a1a945808c8b0f8a017c568804d15fe387c02c8055039e0e9c45685ed05ce0bb440e8311013a029c046808b14da04b45848fc701921f5c37b8b5f1512217c8f682b515fa2a8c0c883bb19be32944cd81d11176089401c80f4825b005c425861c8193207458080c915fa4514307867f0d1e2c0c57d857f15f2229c60789c4819317dc331879d0c3a189431782cd1c75017e02680051c3e0e844e88afd10c21fd43fc8b0316be20744268b0900be1a9464586a91602021c0968059039e34d491282e71546023419d84171ee20322096cb01009a2bfc3ad85f7000a387c4e38a3f140e2e5457d86292082266c4cc8d1b11f233fc2e885d30e8a10dc28681150e6a2aec73f8121012f1d1c0ee405f800a1f5470f804d15fe218458183a10fea2134584875b103a2d7c3fc89d115fa395c61786bd172a2a242828afb1f8a18a4536824120820c94634404d827600140968e9115ca387c04b8ad107420134581805f15fa1a8c4c58d690fea1fe442685f7042a2c246a3862915f504ee002804d1606017c57e883f0d46223c54486fd028a387c04b8ad1025a3a4471587d906362a8c43f80a701560b0c19886c3038e12ec1d087f50ff236c4426821506ce2c241db813b1cf6252c4938c0d022e23fa096c04d1606001470f809715a2017c096415788b2019a0a2c7d5030233dc536412d8d46223c54486fd07422bf441f87d50fea1fe44268505161204b438384571cae1afc02d8b95038e05740a98afb00ce21fc31482c915463f14621831b0302105c3ec8c75130222bc55d412d8a0a17dc22786fd15fa20fc57284bb1c5648b4640843f087636c4551831b0fb226244c589231ad23b846a389eb14da18943148af9067a2bec2c28e0b042d025e0268b03000a017c57e883f0d46271c51f8a07012e2c2400b8afb03aa2a2437e8321054204b43838ae5097638ac3ec89891302262c6cf8c5f1246235c6b48a450ea2055c37581d1041606f412e86c3089e48b424f8ced0a222c043a28185028a17dc6a386790c5633920a2c04d1606017c002812d0e0e12ec0ea8a8906421bf457e883f1c561f644c48d9f148a2b943a8809716121a8c62f82a11c3e005c57d89231302235c0ab86eb03a2082c0de86c3245a33b4580872b030a1d14227849f0a2209744c6888d130623c44e38a3f140e41843fc879915760dfc1d9835d1146051444b41578d46117c24f8593089e2be43618489038e0d9c8a0412d800a07545448321009a2c0c37e80971612005c57d805f15fa20fc3ea86a3025a1b9c22f8d5b038e1af421d914106ce2be45aa8d130b2504b60268b0303aa2a24150800506421bf402f8afd107e1a8c0e8812d1576055c35f40a9859202a41764157809a2c0c0ea8a890542001419086fd00be2bf441f87d50d4606f40e3820b11a2317c5c18989177e1f645518b5502ab0d9c61f412d8faa0b142738d5b037a071c105836718be2d54602409787f20134581800500be2bf441f87d50d46387c3fe88731866494455d8afb076a30ec4cd899d1342))) (q (ReplayFast.packedGroup 6 0x2b94923805115a2274457e8e2b0a3218a47d285fb04b239fc15140518eb6209c400899b11ce0fe418b8e79136a02bc2c385808073001400382c315460b1455d87c7009a2bfc3ea8e1f228a2494430812d15fa2a2456881b5006e2bec473839c800f013400287d51c3e001c37681b515f600e457e8051161218a4414805f072e0e8455d8ad11e5e266c64e80c916061c5c38a8a891c564162064c04d000a1f5400381b515f6387c02f83971576014458483a115a20ed41bf803915fa18a44148f2f133223c41ad812302420d644d0888d1336346c3768aff138e28fc503875b1d7a1b343678a8904ee06a438e826d15c9017e01c8afd000a01445848829009a1f5400381b515f618a43768aff1c3e017c581875b0ffe266c4cc8d1b11f21b3c3fa887301922aec6f3867b124e04543fc85f70ba5032600287d500be014401c8e1f000e013457f86ed16122c0c3ad8afd105206d457d86290ffe266c68d86cf0d9a267c6b4899911f2271c51f87f90bee174c2e88d470242048c286843715ca00b438e8a8881772e3c1e2889f11fa0e241ad8121012f225c44f8e8d114623f4118838906b1023e3a286cd0ba6174409081230a1a134c04b405f800a00e400387d50e2a38ac572871715122bf40288b09105201340da8afb1c3e21843fc8ad10bee0c846b68983130223e46068c3b11f62aea028c0051c3e01443fa884900a200e457e8005000e1bb470f8b03107e3154568805f039a47b438e82e716b22b9471583410fb229b44c58d691c120e4202fc0051c3e1f5402680070072014462a8ad1160606d457f8a890e4a017c551867b05421fe4047861d08b613fc05d82e705da1b0c097834e81772c0c15086ed037a1adc0a487510e72032a047c0050636001c376804d15fe387c90e8153037a082c4688b8317ba2e6455d83ad18e9017e003804d000a1f543928b0300a2387c01c81b515fe017c0478ad1064e21fc1ec884d19b60dbc07b842a811f2a2402880051c3e00e457e804d0faa001c0da8afb0dda1fe42fb808f0c3a116c06482e721a63b8c1958b0114da02ec1d6911081932a24002832100722bf441f804d0faa001c0da8afb0dda2bfc4e38a3f037a1adc0e38c3f06ce2be45aa81330c4e260c4c48981131635c447c8c5f1746235c6b485d31e7e09d41e4866502e1023e2fb86ed243a005435b81c714da30fc1b38e7d0f39017e3a880cb0d4a1fe439d8739187e13fc22484e90a3e18740388cc913924872028c0051c3e00e457e8007009a2bfc1bf839707420e9c7bb8abb15a2210c028875100be2c0c06586a50e761ce451584fd1dc64b8c0e682df15123a0c1838aa280bf2b4438b8d0110922a2428187bf05260ae44f780a515450146002803915fa387c1d08ad11086001c376804d15fe01445728e2b00be1e5c38b884915120c846b6898917461b3c3d281d10cf62be405289ab03f6054202fc005007201447158ae515fa387c1d08ad110863ddc278839715760dfc02687d5000e06d457d86ed15fe271c51f8a0716061c9428c805f154649fc18b87d9130626244788d9f17460d6c12c86cd1bf211945c3405f800a1f540e6805115ca00e457e8e1f07422b44421804d000e06d43768aff0652017c5368fb5064607446318d7480bf0ca43d681cd014e322c61f86c3087e156449b806680a3001401c8afd1c3e0e8456888431eee13c41cb8abb06fe001c376804d15fe125c38e871508b62a24581832105420eac028832b11b61b0c0de805f03a22ee202fc32b06421f54040830716aa0eb464a87d880a32b44544832115fa210c3ea824121f20aaa01cc0051c3e00c402680050faa001c0da8afb0dda2bfc70f89c7147e281c584805100720dfc1cb83a115762b441da882b1002266c4cc89a11a3623c444686cf0d9a0d6c1ac8123024209dc0d4826d15ca1c7438a8a891d7a2c0a01cc0051c3e1fd400280071c3e00e40058ad100be0bb4173832b264e29b458486ed0276185c30c8de1011e022c3e586a5019104ee00287f91c3d017e0028e1f039e36dc3fc400b90c60c9c17381cf001500e60028e1f009a2bfc0288b0913a200e2028cb090eb64514581403995462b441dd800510562d6400386ed009a2bfc65288010cf6266c0e6871d193a0b9c3ec834109e900560558038800f017c568804d15fe001470f80151cae30bc35e8a890dee001c0dc8b0900a22bf40968abb072e41842fb8b950a0a2bec02d862902ba054c3ce82e918ea29b41d6832b187a348c09f412d800a387c0268aff15a230bc5448e570372014458483210dee1afc0e386bd06a20ed4096849326924d1c6f2845709d214840388c7a825b2b440028b091056013470f813b248617b44cd845b193a38ac3ec405190be36dc88c87c2800f00546178a890d7a395c02f800716122b440028e1f0faa000c4398db720c20142003c05f15a2001400a8c2f15122c0c1508321009a2bfc37b86bf038e06f435e8e1f1cae060457e8007222229b40968aa30cf6321c5cc412d802e30fc1958367087e008c0638558800f001470f80151cae060400b804d15fe30bc54486f70d7e071c0de86bd00be0eb40968c3f06ce10fc2ac8007012a2c0449d830e825b0eb45688b03054200140268aff0dee387c551927f02922aec3a880cb072e41844528e01071d005602f804d000a387c09681451612) (q (ReplayFast.packedGroup 6 0x1845928b3b15c201444279175096e355c53e8a0f15322c5c0ed80b9143a0a52028c0050fa2013402487cf169a020c03093450235013600287d1166201243e78b4d0106018459287131e06159c995806515c2161c2db881d109e29f458b917723720644109894f129626dc606807f0ab9012600287d10f9e2d340418b3b00c21c4c57a8049103a2194433884f166209448dc859d06920134028803d039a1eb4352809d168637d468e899b089e4862028c32d25c20b0c2b38ae116762a6437c830b037a008c0578051162e16ec53e819100760c7c33092c280a311ac2c88f81075a34cc0e88e3c809b46e400287d115c21f3c5a691d505620eec1598591162d012600287d115ea1f3c5a6808316760184389816123aa039c53e803f20662a6401d86f906d60c6458b8bd71362046c02488e910da2e646b783ad036101260ed8c5f174608447208d3080731fcc75587f4806f2e945cc401b8312048407a855f0ba5001e00388590e26058c0ce4007800a1f3c00d800716721a8c6bc4007800a1f3c01b81c7039a2a5c00d80391682218456f81cf228a1b1c00386b7216206e45a792d300921d8c5ca87f920c20b7c56480271b122db44cd88e725b5001e36380050f9e00dc0e381cd152e006c01c8b4110c22b7c8a28b2f143e278452b81cf0d7a1bb40da87151646097c57980491a0221246818c3306fe3ddc5648503009a4b6c55888e5075e001c478812306b501362ce8c3f014a0d9c15c8b150f7e189c3a88d72809300143e78adf169e4b4c024403990c200143e78adf228a2cbc35281291b2620744248703036a1c546e58b4f16722c8c12f8af3099a00e4314859d0ba2250c47c89b7133241dc7978b1515920d9c600401b806e073c0e680050f9e1aec35c80511672006c3b5804c803700143e78861039e1aec0dc8b4f0006207435c81cd152e2b7c0e391451682006c55891c500be2e543fc85ed05b21164033855709cd017e18980050f9e2cbc50f89e114ae2c8c12f862920fe266c4cc88e711f2430c64182f70ba2174c0eb816b0112134c2688b76803700143e78b4f089e2cbc1788db1032e10fc1b38b2304be019c58a917316aa021c04c80ad159230ec113899b133e307447c89b71ad2158c73f855d0cca19cc071801a80a300143e78861006e073c35d81b9169e000c40e86b9039a2a5c56f9145165e071c3638039058601440248b95130e41840134049800a1f3c5a08b2f143e278452b87d11646097c3148df5133223c447c85d10ba6133c08a80ad15920ed4659835907020122028c6b90d76073c0e6804d0ede0144249875f268d0146161839720c233741bb8505071d01364308e0116e61ce42f68c81172a1d7c0388539048900e63638b4f15be2ac48e281db0626320c65288e70ec6266c5a0907f16463fec059403790c2451400287cf128e00dc227816300062ce440e8849169e013455891c500721fe42fb889d16821d8c5f2899b1726346c02886bf0f8e42c4176809d014e09042b140518dda1c5c78a403990c200143e78037000621240b1804d238a2d3c40e894716720dfc1cb8f770fe22b24278845909fa014401c82c70592019a028c7cf13c2295c3e886bf0cce1f145a08be5133223c41ad8359022a08bc2f980491645013600287cf006e058c0018849169e20744a38b3910c22b7c8a282c300a22bcc916804d00721be435f8a970d521a9c85891ed0f5a0e5c94080a71592172c1da914d110901461618163000621245a7881d128e2ce422791450e2a3da422b86bf0cce06fc17382ed0ff205dc3548b410656027494085f7172a09042b1863b12560c3c6068f66809b0b0c00287cf006e058c0018849169e20744a38b3910c22b7c8a28b2f245a00e435f86670d4e42c45a08c810ec61fe4830837f15920ed46c491f7133626840698d1b111a1b3c33683110656294453d4039800a1f3c01b8163000621245a7881d128e2ce44308adf228a2cbc50f89e114ae06d435a8dcb1646097c0bb8b410c520dfc1cb8df5159226641da8eae806f251c4309145000a1f3c68e86c51dc61b0c5978b390dda06d438b871516821aa48588b2304be2a5c5798037169e4b4c3148763021e221c58a81d103b62ac404080d30b96453201bc087152e2ce44308adf228a2cbc50f89e114ae34044248d03186622b41bf8f771592140c0038ab1014a07e415c82cf0f7e1de40064007875e2f746cc88e511d2239c4788ba31d620d6424d862b046609b2002c0051c3e001c3e38037161200e458188491a06000c16c86c28073001470f8037161200c457e8017000e0b1c164806705862a8c3e3804d15fe1e5c377883f00722b4418b8051039a2bf461786c30e3a11645728e2b0a323ddc2f6861d0fb217dc0ae898b05de35a41a0808514d90146002800705862a8c01c8ad1062e0b1455d927f1c3e00dc584803115fa20fc0268aff0dde28fc5038a890cf64b9c150911111d2239c6e38c5f1746241c4c68d211a620ee411c80290eba224201cc0051c3e00dc5ea8b08806f001400382c315460b1455d87c7009a2bfc85480391606209c3ad88011336239c01b8a89039a1afc0268aff000a001c1618aa300722d7c581875b058a42a441388011336346c36781e10d9a117c55d88e7006e2a244cf8d69133a367c4cc88f90ffa1f243ea8e1f138e28fc0da871d15f6) (ReplayFast.packedGroup 6 0x943fe814d0012001c00287d11416290c4e58b0d157a2a94416803907f2217479e81291e8e39ec58885f91a1e02964cc88f111f239fc2e887470e8a134405d403980122af401283c3000e0534586882d14de45ac3fe8797000a2b4c01c8061202239ec585899f0bf235a40ad403980122af41e186a30e0a00e4588866709261af49a383730ebd00e618a8191105a1d547fb8ca51342074444690dd080e2a2c1498343182500960a68009000e1e5c00280251416272c58c8b0d157a005c4238b0b02523efc2fc8b11151600e455280a501ce2fec3f287e314de45ac2e38ad30622064442283af0542101c483890b11ce35a494c8cf1177e056c33c86a302de075c72b82eb0282136a052caa5108e3efc5458b110e0a3e840b6930f15a60eb418989ce8073009458c88471f7e2a2c0948b11002e02245858009157a053458689cb1486282c0038797065a0b0c9958c710dda1c1438c8fa10fea2c3c0b68023261e171c5738ad306fe3ddc1d680c70a6a211415084f100ce1ea4219897312e2346c4788f3f04460d6a012c14d000e001401286a30e0a00e419682c3066e3e349958127108e2ccc05280c50bf2072459340a585861c1435183372656211c54d832d024e0bc40328dff02fe2c9c0f98c3e8073009438286a3029a001c002803910ba211c599918102064d149708af703aa2a6c1b6817f164e05a40cb843b0ae900e601286a30e0a395c5f9814d01ce171c175805724a200e202eca7305fe2aa447580b900b902266bf8a28804b053400480070f2e00140128089025202940b68fa10146323c6a2818303bd02960048b3323023e8400791d302050226030881d10ba211c5999181167a05ec081934515ed0096030814d000e1e5c012871b039a3eb40df8667108e022457b86f1167900967d082f100c205340048007000a009440e8847159a2ccc54d8b27167a05ec2fc8dff027229fa012c14d1f1a0b0c19680610012001c3cb812926561bb438c88db011205b461f87f5075a35fc1bf8023015e1fcc2fb80b3004a02fc58f8a8d01920292012ca1316520d5c2358024819314d405f8b1d08d61d4c7be82051f0102fe3cb83c9127226dc5d1894f1f9a3cea059c9c31476280c55c8aeb15d22bbc3138f9f079102960528adb15aa2b6456b875308d62482052c2a1014a11ac2b68939127a2e8c4468a3908821002052cb57163a2ca42008f351fa9022673d921281071584078407f97662fba026ca0f05ad011e4178d88800f00143e887cf000e2d1c5a48009158e011c5968f4b10b600c4590812916960134589863300fe35ec9958a79155e163c079806915b901fe58986ed0e0a1c6441a9192809b00c45a5885b025200240928fbb0b661bb4382871b18e22cdc2a5823d152a0ec45574047800a1f440038b490f9e2d1c331804700fe2c843148627009a2d2c58988471a8101fe3128009002e037417e86a30e0a261c2a784791cae124c1648b7d172a0a6491685ea809b3e8431280090c52189c5a58b13108e35140948fbf0093205c1478049065a028c6b1878f0d461c1406f8a291b1a02fa024c28f26161f941b3870525ea02241f64047800e00143e88b490f9e2d1c7d08047000a001c3e78b470fa22d2453c85a1009a1c140308b210bf2020c985871915e21c6c54a803b166e1bb43318009158e2b740248191063e2d2c42387e70252171c59f836700fe022646d8c3e80ff2b7454a8a1b14a62774557928b00fe4b12041c71915e21c6c54a803b0e0a2cdc3768009158e286c52989dd06221f7419f832d02522b74557928b258a2cfc0c8807f83b60222026c005000e011c53c85a10fa22d243e78b4700122b1c50d8a5313ba01345789349167e01fc59b8061164217e40418311067e0cb41a18add155e4a2c54a9017258a06440ed803b011323a447588e718be35a4758821107fa19ca041c1270fca01244238b4a80ff001400387d116921f3c5a38009009a4d240238a790b42198c56386a300fe4c2c09387e90fca171c4238367169601242fb85f91642047c91585ef1b1a0fda03fc005000e1a8c3e78b47008e29e42d087d116920024563833f065a0d0c56e8aaf01e62c4c06f8a2900a33634893836c809b0014003804714f2168433187d116921f3c5a38009158e01345a5805100fe21bc56e80491e5e06442fc899b133e2c844db8d690cee14ac041804b065a34e474a40838d464c2c69d8197187e3a5203fc33f21c1014600380050f9e2d1c3e88b49008e29e42d0804d169600245638061164217e47d08048809b002456388470fc64cac5fd85b7155e2b740798b12809321bc56e90551e5d011e3318007000a1f445a487cf168e00245638049103a21744238add16963cbc4cd88e7136e011c1598b130b1215ac2b480af268a117c1598b1325c2211c42e800923161a8c62786e7051a4d241ef806f07e63184447836c808f1c1438c871b166e2bc42a58ef3008e2c4a024c005000e1f3c5a383450cc61f445a48009158e294c4ee9251025235047b78b21167e3a9c5898af10bf232e40738a950dda1c1459b918b1de635cc49a89390eca23e45d185d30ba21b44090812309a600b2003c0050fa21f3c0038b4d01061c4c024804d10ca42742d685430b7a35ec19f804b033d013600287d10f9e2d343898be9009a475400287d1166201243e78b4d0106)))) (q (q (ReplayFast.packedGroup 6 0x134032807a807b001c00289f5145a26cc5418a851522298c5498a8d0ea606442fc80378ce6253c4a68d1b11f239fc0474025803a006c9708367004a0b543e5402b800e1e5c4358005202e01cc5d7823d007a17e4015402580361afa00fc129001201246a2401b80361aa40e3930b0fba000c361401b8e0a018438d87190dda00240038797000a006c18887dd067e0cb4094814d047600dc435844116ae01cc422839b14d22a7c55b8a852216009429a83bf12c20eb444590af0e8a3b842b0801e80e70a745d29226806f001438c823b0e0a018438d86ed000e00dc026807313ea28b44d98a8515022a3c5318a93151a2a1c3a985f90a6a02144a788e71a360bdc6a48df900bb126c05a80b104d901361d6827b0bb2205c312807b009a0ebc55f85f900b901ee5678adb15aa442c29a85f91d662582039c6ed000e01940128a9e80cb0a8402681db173223a44738ba3120e2e341a38406809b0d8c55340378e361c145948ac314ea3ad456c8b1d1522454c0c890dd0bf23dfa012c00715b63b2454280372215006e00e8fb7003a0d9c38280610e361c6437685650012001c002823b004a1a9435386b711b6353c89f806725023e841bf8f77013a021c8a684f10fb61fcc2fb803d1b7a028c82885850c4a1964006826f003611045ab801f13a6292450885d915822bac5478b1b05f63ac200fc7530f2e21141cd8a69153e26fc4ff8a37156e2a1456a910b0a6a00ec18c81db12b63df47f988f908d202d473f8e8e8037001411d80610012001c026801b13ae28545268b2915862c7400f8d1b22a63ac200dc00700120134002823b0ea601747a08009000e001400d896112c635a46e38d2f00e501765608ab714ce2a0c55c8a0f06c101368ed8ac4803f275c5268aab14ea2bb459a8b1d152239bc79880a0803701840048007003603f4197401b800e006c8778aa080371b343678007000a34bc2328469129e25344a88b93117623e46cf85631e9a007c24e804d15062a145408a63151a283c00d8b78809b04dc6988a9e807b001c3cb87fd10d609ec0264025803a0d9c38280610e361c643768009000e1e5c01e87cb0592019c7d08065103a211c3ed802504f601743fc85f7009a04d406b404d800e1e5c002823d239a266c4ce899f11ce346c6cf8d69053a01cc1978d2f009a34c4152405d9eee0b6402e4065859201dc03282db034901de16c87f480cb0bbc7bb805d88b21b0a026c007000a2a445468a870c523ab201ec155003900ae55f8ad515d20adc546402590d61c6c38c870514fe2c9c599818f15c5007600e832d058600ac98580250e0a1c6c46d803986f6008c06c80950f95009600e832d00564c2c0a68039058600942b385c7037e0c2c0e7804d05d60ea401e82e8809b1ff4003879710d63e3400286a30d4a018411e80231cf61ffc057899b133e26dc6b4856b02b62c342fc8b0a807b1af4175845700f500ae0a6801d007200ac970803d0156029c03386a71cae1af422c805a807b0cb4970806505861eb4022803d004631840848175035d00f6063809f0256019a015c01d00ca00943fe814d000e1e5c01c886b1f1a0b0c1968009000a1bb4382871b00c239ec01e876700460dec05781a31fd21f6c09487b5047a266c4ce899f1b9a26dc68d8d9f1ad201dc27d802b0ad63cec19789cb15ce0fec366403d80120534012801d065a3e3401c80650e0a1c6c030803d1eee236c17280a70d8611640448066807b1ff473d88db000e1e5c43582c3000a0b9c09881cf038e019c01180af0f961fe400985f70f6a266c4db856b07324b1a01cc2c3065a0e8442e8bfd10fe2fdc62882e70e0a1c640e38c410b8d00767d08039003a4d1401287fd029a001c3cb886b15a62b5c56780050b1218bc3fe800904f6326c4cd89b70ad2117c0038d8715b23b2497081d506d900e601287fd001209ec0a680070f2e21ac002803900c2404473d899b133e239c4db8d69007a1c6438d8ea717b213ec96a80731a5e17e45468bdd163900f60a680250ffa001c3cb886b001209ec808899d1b3e266c68d89b711ce018473d801d068a01349a2934909f608f402e81cd137602dc083913f007901760038797202e01cc1978d7304c901361a285870fd100e600e80250ffa053400480070d461c141a58e5725c23a9c9a481d506da117c01c86251cf62e540cb909b0ae900e63fe879710d639344cd899d136e367c2b48b0d15ce2c445458755026d007601287fd029a00240038797000a1f3c8b58039016621ac13d805d0c5e326c4cd899f134226dc6b4888d00563bec06d85690c0a402c742801d08be01343518705189e1b9c72b81d1051a0af405f8d2b14ca18f40c88db3034d02fe3828311141e311c0e68d7d045612f42e3404d804a00e40038009029a45ac059805d0c5e1ff43cb886b04f6326c4cd89b70ad2099c06d88e700c2090c156846b14ca29ac0268719068607347b481f70f8e33a202ec7fd04f61e5c4358ad705fe2b0402e88e708be266c808804701771d4462740b3807205348b580250ffa0024003879710ba3cf40948e7b01660dd45398aa915820f0c5f68d1e81671ff473d83f922d6001c3cb80050fa21f3c4168e53133626644cf89b711e223e46b4802b1df6099c3028e85003a28342fc8e7f1b1614bc0598aad0e8e02ea059c82d1a3e3f7465981928073) (q (ReplayFast.packedGroup 6 0x2454c801f0d462bd400e8b170b16003c970800726561f940738bfb23aa0db41888a7d15c2117c05c8dd7007624e449e818d1182020a00fc0050fa2002400e8b17001e2bd459d801f265647540738a7d007e0dac8198a98803f00143e88061164a2cec2c58007103a0d348dc8851166209443138fa2803b003c00480050fa22bd40038797056600fc00e8ae1004a007c54c8343039a02dc115804904d247b200fc007000a1f4459d86f100c20acc53e82010072007c46c803d1ad22cc41288390804b007400280090fa2003c97080070f2e075454c8035002e00ac1968024806b1a8c00287d1001200745708af5001e0acc53e85a5000e00d401e8b3104a214d41c8894f11aa3734060403d8b66053a01ac0050fa2002400e8ae1001e0acc53e8af5000e1bfc10086a325c20d9c3cb91b922f200ac19691d506da046c1dd84890b66430435f81bd17de23446068ff70f422d0a015c7e90fca16cc438401d801200143e88af51f76003c19f8207003a2cec00381d515321bfc007833f040e002400287d115ea3eec00e8b3b0d46001c598853523721e5c8c387e9056629f42d292e106ce080401282c306164d0c0e78b430eaa00ac40083ad18c21e3418380d50532019c87a81a108b2109a015c99b1b9a3b8422786bc804b08041b38024803b1b1c030802a801f002400287d115ea001c37687050e362cec54c800f14fa007400f803d067e3eec4298dd316620c0c29a91d503b6012c89480351685012e18c803b0b4a25844b188bf111608346e38ee104220bd42b08293075a3a2407a403d800a1f44004871b15321c1459d86ed15c200e44688bcf00121bb400287d10e0a2cec38d8a9915c200e44688b83007a0cb416188db26160f5201ec0050fa2002454c800723aa21b48948d31058a2d0c3a887a10d660d9a01cc0050fa229f418f803b000e2fbc69081bd03a2076c03e91d4803f00143e88a7d1532018459d80070f2e46e48ce802b1f762b848bc801f0d9e34c40e891d5210e0cb485183ad037a01fc400401f800e1e5c00287d1167601840158fbb22f246e45d1899d003e0b1475c402ba372001c3cb80050fa22cc412891870079007e5d1899d12c6083400287d11676001c3cb919d23722a64570917917de20040de82d2803b001400487d115ea003c53e871b15321c1459d8b1706d6475419682c311b64c2c01c400f800a1f44004870500c22c9438d8a9916761bb457a80070f2e003c58b858b08d6007449c89b71746253c3d286d11b4e46740e891d50386421c598825107b23f34570401d800a1f440308b251c3626f48dc81c31661003e38d80450e0a018400480050fa22cec3768af5000e350440e800f003a007c8ea802b1f763d845988251237200f61a48eac80571a941bf8d41103a1c6c54c870516762b847418acb058a1e841b381c7048e14fc8b681fc803f16ec6a083450e361c141618d4b019e0204145821d004606cc1be8f9701d21a2c1d2857e803b35041a280050fa22cec0038b43003a0b0c145801f06fa21448dc401d800a1f4459d800716861d4c6a0881d15321e5c8ea801d22520e2c68d8ae1033225cc0e181371661003e1a28d4f001e0b1417381c70595007e6a0881d019e4c52007c3451a9e350440e871b00121c14376800f003a2db40408255187d007600287d116862a6459d800723aa4ab489491b912c63d846e3886c801f0d146a785bb001200143e88007001e350440e85bb068a1c6c022870500c22cec57a86c3039e071c9a3836713da1f2c61f857d21820b7431284dd0226016c345819b16620944436801b9fe234ba007cd4f0d7648b417387c9218247a421d85810afa0334520800c8013001c004801d001e007c37687050e36006c0308045068a35042dd881d10ba216c423837d005600f43fc804b0442045a025c0ab1e1500f6352827b0f2e0dfc7bb928d007a13f426e8ee32182071c1ee403d8e721cfc3a8822d0536266c4cc899d11ce23c46cf829d06b2400c55b401f801e00740038797056600fc034801f065a00f40e691ed074e012201ec03d003e0b0c196801d25c20d9c5b68023013e30fa01ec01f003a4b841b38db0803f0074034800f25c20d9c159803f000e1e5c01e801f0d46395c0288049839a3ec200fc01d0566003c034803d0fca211c01f80092692049403090330055003e00e8009000e1e5c38c93451a7616dc0928311067e012c1968343003e20744238049009a018c22f847f08f6430403287a1001e02bc2bf865d02fa450412d8f1103ce0b8c0bb86c4801f09ec0038797000a003c11e91cd1336267c4d088e71a3635a4446829d1cf229941528aab153e131c36640658f8a024a031c111081a15f42c1806f214101362db87191a72120c78e851b0819012669d832d0b6e4d1438c800901ba124c35180eb0f4d00f600f88470686006c00e92e106ce00f401280dc807b007400d92e106ce04940049349003e211c1a1802b004b1a8c028401f86860c4400e801b024a0024003879724a204a43f185870b6e0094351901700e600ac00f8625007a11045ab884507361d4c5348a9f137e27fc51b8ab7150a2b5488585350076076c4ad89631efa23e46e384691cfe1d1c3a282f5171e0f0201ec0070f2e00241a187e30b6e405c09280730b0e0c4401e804915862b648a980631e6a042a024c007000a) (ReplayFast.packedGroup 6 0x248db8031169e003c5a0875522922b7c02389a1111a2664478899b11aa0ed4928881d004200446db8663143e295c2f687f9185e1afc22d84fd06fe2a5c0de8af305a20cd41ad835905421bfc5f78b150462101423381008023113c00287cf0012007472b801100422c8a00ec0050f9e00248db83a7039e01640038031169e003c5a087550f8a1f1c35486a7216227442f688ad05da4a040538adf0bee1a3c33f809d008e15fc4cd858d2431004600491b7074e00443fc40138e3a0d0478f40118bee00143e78009236e395c1d381cf00b2113c0038031169e003c5a0875513a222b456f881d0d1e19fc1da8047133626645c988e711f21d140098a9700221c1c25692db0586231c1768131224202742c68562802300143e78009152e17dc8db83a7039e01641298a1f13c2295c22e8011086610fc21d88c70afa2ac458a90c30c662e1c2e940138dda223c38e91f708ba154421d857c801f00143e78009236e00c45a780070e4e1a9409489d1103a2b7c00787f90c1e1a3c33f8db70c2e2c8c12981cf1cae3b8c3768013004a2b2400e8a97111e1c7459c8af308ba06b421f843b0afa2c52012ccad1ce614843af401d800e0a8400287cf0012278452b87d1076a011c4cc899d11e2367c3d484f70e9a25a444f8383023a0d6a009c6a50ea21d6c39c8b390e0e48b2007c009000a1f3c8db89d115be04a440e86a500622d3c003837f072e2b241da800f14f6004c54b82a1063e1004482890311e230341ac8f171b11004e00287cf001246dc1cb8ac9076a0dfc3528007039a223c6178ee316721c74012400f801200143e791b713a22b7c0188b4f072e2b241da81290fe20dfc40e86a5000e003c0098ab1003a2a5c0e681d51dc62ce4012d22d0eb61cfc023822d1da900761bf82a11f5227dc481822d181a1cec3a88d88802700248db80050f9e0e5c0038031169e04a440e89d115be1fc40079349074e1a943cb832b003a2ce44478db10026007c1b38067014e031c34a401f8d4a071c86685170102022200ec0050f9e002419582c3236e0e5c0038031169e04a440e89d115be1fc4007934915e62b241da8f770f2e1b1c6e1872508be11ac9268b1508b224dc2da836724e5003e1cb8ac9076a3ddc1d483a706fe1a942df83cf08b614f463287071dc6141c54b8b39038e0b7c17284dd05423a0c3ad80671562011c06389a1021a22340c384048013003c9a280050fa2002400e8a99001e1c64003801f1a7616dc188833f065a1f8c57091d5103a009401e91b9077600ac05790a511ce266c40087510eb63c7459d402b8776001c00287d10056239c4cd8803100218943ad80ed167500ae1dd8c83173207445e88b3a804b003c38c801f0b6e1f8c40e80091a760cb48ea80050fa20cfc5708311003a010c53e8a99000e1e5c598804d00c616840c88b3b00c2117c37981db04a21b444ad896112c630746b4820d1b8e19e469082f90a5603941578364803f002400287d114fa007454c800f0e32001c3cb8b170b1e007c570802516623f3c0c8802b265621c400b8b250426189c4a78957136e22342b592d721b900ae00387971f9e00143e88b3115c229f458b858f23aa046400b8b2504a20bca012c0050fa20024570858f001e1c6400387970b7a159c0a791d5237245e405c83bb130a360c47588e70c6622a44cd8b250ada200406e845f0175007e00480050fa229f4007833f2616007c43485ac803f00240078719067e081c00287d1162e001c3cb8b31230e45dc004800f0e320cfc10391b907f200142c787d1003a2a645118a5b13ca001c00f91d5058600944cd8999133e26dc4788d690ad215ac31e86090c0a117c057802318c231b4627911f159614243bf8b430e8e025a012c00f0e32002400380050fa2326c22987ff075a2d0c3a8875b210e31843528b3b03ea404c0688480803f00142c787d11446296c00380b91a3e0c6449e89b71b8e266c74c8fc117360be43ff83cb03a21d446df8b3a803b003c38c8009000e00143e88343039a247c99c8e4908da34ec9858a7d0b0e2cc458b801d040e46e48bb801f0ad626dc4cd84531b6a2d0a00fc0af017247548f6841118c1007600287d1162e2cc42c3933914fa247c40e8343000e1e5c57088710322005c1098b2504a2253c4a68627136e23e46ae8569079217448ea845f015e133416191ed18c2143c7de880d101e080c11584c10a51003e00f86a3111e007c35180050fa2002400e8b17001e4b8457a8025006a005c0198197007229f4015832d0586159c9a185c70d1e1a14223886904d617c201cc009000a1f4457a8007004a207400e8b170b1600d400b91b908ce00cc565800f003e1a8c97081971532288c3cb80e101fe2cc4438917707f200e45a1934323aa0db44768cee807314d437f858b08a6266c4ce899f136e367c6b4856b030a19dc7968166806b009440e801f000a00243e88af5003a2c5c2c5800f25c2001c592803501fe2cc412886271faa253c4a589b7181a15a41e4845f015e0db46278c61075a203485a4035800a1f440048b25004a207457a800715321bfc00f801d162e162c00792e114fa00ac19685670616171c0de885110d246e45708bef11a2303446b90b525ae1572015c0050fa22a6401d80070dfe162c8ea836d01720c6422f856d127224f449188c10106128a012c0050fa2))) (q (ReplayFast.packedGroup 6 0x7417a81d3004a24244a883b91e863f340618b15010e449a012c00500121f3c0018b2f0b3a001c29a875100262d04007801704be2c8c0058ac9143e278452b89230e8e127c3a287290e5611445c3835f0672175200ec3af11ce241c1dc874503dd006e00287cf0012073454b91b7000e1d440098b410ea62ce4007901d15be0c4c3cb81cf0582000c91d806d00e2071c005824f002e097c5648b2f10360a4431281df03a23c745df801b15e5004e00491b7001e005c00287cf00162b240e68a97038e073c0de80070d4a04a49a3873b103a21341168a2b1eda092456f807105421d7c35e86ed00262ac418989f706fe1fe427f8f0f18a62ce466992da802730fc082801186ce49b2007c00b001200143e781c7039e000c59791b7000e2d3c416800f0ea21d6c3aa8b3916821a8c0f193470e762c8c12f84cd049218a42e8807111f21d7c4a68e911a5e2bca007c007001200143e78003165e2d3c416800b236e003c5a086a503c64d1c591825f099a0f32007c009000a1f3c5a7800b1592003c00287cf00122d3c0018b2f143e278452b91b7000e1e5c56f8873076a011c92889991646097c47888f90c5232cc6428358801f002400287cf0016073c8db83f9074200341828b22801b001c00480050f9e000c597882d1592287c4f08a570fa217e431480a50ffd002e00287cf00120b148db83971866073454b81c7039e06f400180070f2e41845ca800b001e2b7c43982a10022054c02d850509fe1af4376800d0026007404c90b71cd6206a00ec009000a1f3c0de81cd039e071c8db8c33072e0b1400380030016003c56f879710e62a5c150801120c2054c02d84ff0a0a1af4376800d1682139c61f8b3915621d4c0a44013858a0e5c405880d206e052a006ca971c1a1cfc39c90bd0ea21df43c18b39241e00340a48179061e2ac2008c009000e1e5c8db80050f9e30cc001800f10e62b7c00581cf20c22e5459185f7058a0e5c0e68a97038e2cbc4f08a5718ea334439a82bb075a20341f38ab1035600343e58739062614241b384cd09fe3c3c58a8b5518a6189c59c85d111f20e52007c0050f9e001c00491b7000630cc00581cf20c22e5459185f7103a0b141cb81cd152e071c597884d169e18a40078c750e6a0eb420b880305d2266c4cf815d1a3635a402d8d2f0a0a13fc57986bd0e721c1c3768751167234c44938ab0801f002400287cf00062cbc8db9061172a2c8c31485f718662074003811502a6174c02d88f909fe26643ff8d0f0ea21ce45a0400b839e41845ca8b23103a0b141cb81cd152e071c0de8b2f0d461a9485886b916722d0439a801101220234005884d10fe2d3c5588629232d002e5a087530f2e2b7c43982a102922ac451783e32262092a001c0050f9e00248db80031592002c0e78db720c1002e0038797000a1f3c00491b70062003c00586a30c3e42c435386a90f8a000c5648c3310c62b7c40e82c5072e2d045a782ed2502029c046906103fe29ec63a860f0c2e1a3c33f801d164613bc2bf8ff7162a16344cd86331b0626dc5588e1b173a3372005c009000a1f3c8db8003159230cc4318adf103a0b141cb80070062003c5a089e114ae1f448308db704a6073c72b86c305da0b9c1888013152e0a8400589a1111a1d1400e8401028e0e1a00ec2c5072e0bb41d691c518ea0234463400b800a1f3c00491b700062b241cb82c520c236dc0e782e70c1e2c8c30c8c3310c620740078b4100622d3c0038ff7138a471458a832b20d63002001c007000a1f3c00491b700622d3c0078b410eaa000c4cd804713a22b7a001c003000e00143e78009236e00c45a7800f1682198c00e86c3001607340e78a971b6e00cc4cc89a111e222343a3807515be20bc3a28d0b000e0a8400287cf0012278452b835b0802101418f814302ca226200ec0050f9e00248db8031169e274456f83b5000e20bc85880870d462ce435386a90f8e1f1468d89b711ce000c1a8800f1682278452b879700223c040e5845f004a183c6db8b23039e0e9c00e88ad05da0b9c2ad84350d1e029c93b8a7b162a0a0c31a8473065200b454b4025800a1f3c00491b700622d3c4e88adf076a003c5a08007105e1a8c59c800300223c043aa804713321d1c4d0888d11e242c43e387c5143e278452b85ed0ff213c41bf835b06b204541198231004a1b140278b23024204745c3889708de228a012c37f039a0b9454b809b05424b6c0638401063e29ea008c6ed0de61b140e68a968007001c00287cf001246dc0188b4f001e2d0450f89e114ae1e5c0088db70016009435190b1000617b43fc8b39010e00cc40e84f108b60dfc4cd899915e6346c47886f11b86072c1ad83590e8e119423481a904ee0aa2012c02b001200143e78025164646dc0088db7089e00d403a8ade806b001c00287cf001246dc0188b4f001e2d043aa8a1f13c2295c02389990e8e1d1447c89650e5e08c401a85d70baa18e431b8602806b002400287cf001e2d0400391b700622d3c3aa89650e5e08c41198a1f13c2295c3cb8121023a2e1c44b84391146117c284846f08c22ce4579870707bd00ae00480050f9e003c5a091b7002236dc0038031169e002c019899911e21cb401540338eaa011c7fb8adf103a32da005c031169e0ed41e18adf15620e84161800a805700248db8d0b06b1009600380050f9e) (q (ReplayFast.packedGroup 6 0x2b7c91d80010402425c04e85631256006447783c6802f064418a83d6802b002400287cf15be46dc1cb8ac9075e0dfc00180070f2e03bc12f923b00022cbc35186a521622ce45a087531d062a5c00a8a7b03220c5400884031ed2242c5798d690721005605390968027002400287cf15622b7c8db839715920ebc7bb83a706fe001c3cb800301de48ec00085651266004c35190b11672029c7419097152d004e00480050f9e001c3cb91b7000603bc000825f0aca02245978b230c4e2b2491d8a1f13c2295c361845b09fa2bcc7bc8d2f16823abc4a6400b801200143e791b700020ea405490b1001e002c162921d20c1003e1d480550ff23b8c90e82c70511002e00287cf001246dc00083a9015242c4005888f000a1f3c0048001236e0ea405480072162002c5a0800f1592004c53d8ab1167230bc008c009000a1f3c376871d00222bca009c3412491004600287cf000600240038797236e03bc12f8adf165e287c4f08a57062a0e444a788e71a3633c46fc805d0d99003e3a98b390e12356a005c009000a1f3c55880070f2e46dc00180ef15be000454b800b0156003c4ec8b4f10e609ec02f81291681002e0058751001200143e78adf000e2a5c1508001236e0ea405490b100ae2ac4001879724762cbc53d834f261640f40338ac900220ebc4818f42801f00248db800b0ea200143e78ab115be2a5c1898007054200041d480a92162000c3cb80ef04be2c8c91d8b2f143e278405589d905da2b243e482c7075e019c008894b12063ea41c0801315e6003c22b8b151dc6362c0e28b40802742c43cb84971faa34bc58a862510361afc6e0806b0e49004600480050f9e2ac456f8313000e1e5c8db800301de2c8c5978b8311ae4b6c5df81d11b7e1bac579845f091216744de8b148017002400287cf15622b7c54b8313000246dc1d480a90006001c3cb80ef04be2c8c91d8b2f00162bcc37f8535026e00744b98979162a239c68d8d691a6234bc0428b390c4a29ec05589d905da2b243e482c719e2449c6e2400b801200143e78001236e0ea405490b1156217340058b15001e0d3c6ef82ee801f0ea402b85b901560bb43e48def218211ec22b844d1dc613b2005c009000a1f3c00091b7075202a48588adf0006001c3cb923b165e16243138d5d14f602ac17682c700ce115c3614001801200143e78003165e287c4f08a57236e001c3cb81bd039a073c54b800b1592003c00b8b2304be00440098b1516aa189c00d86c70d4600545588bd524762b7c6ae83af062600745798707079e05040118b8311ae23245df82f70ad217440e980bd0001008e18983af0542252c46889031b16199429785330a62224c5ba802903ae082200ac009236e003c5ea80050f9e0024161801b0d46000c597800f002e2c8c0098b150c4e2d54008825f00162b240e68a97039e46dc003879724762b7c150801d15e61c1c1e783a9002a29ec0c88673129a255c47c888d0ba627c41a98f42803b3f344ba81368037007400287cf0012004c58a8b3900062cbc00780171646189c00881cd152e001c3798b551ae211c4239801b0586097c0058ac9038e287c4f08a57236e1e5c1d082df24762b7c01180af079224d449c89b711f22e8c4a785d31e7e1b3c332812310f6076200ec009000a1f3c001801316aa004458a81cd152e001c59c86f3165e003c00b8b230c4e35cc5798d7108e211cc22f801b0586097c8db81c7037a278452b87f50ff220744268adf0542007430e801514f6064418f8673129e23544db820b0ad618d45f8401d8586141428190db06560ba401180f901f6130a009c009236e003c00b800b000a1f3c0e381cd000e1e5c1b3801300360b0c61f87a121622db406982df05c61fe404d8153027a1964279401b800a1f3c00481cd152e001c59c86f30022003c8db800b15922ac469889631b8e4b6c5ea8ade8027002400287cf038e0d9c00891b7001e005c0058ac9039a2a5c0de8003165e001c2738db105920b5416c82dd1562019c8938a170dda1aec383807704321fe45798045103a213427f8adf0c3a0ebc189813702b225cc46a88e717de0bdc6bb8a7a8023002400287cf038e001c3a8801316821d4c59c86a30022006c89e801d162a0d9c029401d800a00243e78003165e1d44007800700262d043a98b390022073400d81ab1b7e2bcc2ce85350d461b9437681c7227a117c3ac8757002e097c591800b15922a5c50f86270ad224d449c89b711f2248c4a78e7f0ba612947e68671024200ec466401b8022003c00480050f9e001c3a8801316821d4c59c86a30006005c12f8b23038e2cbc61f8367162a189c00d83d907d62b7c8648af31f9a253447c831c8037002400287cf00062cbc00780171646071c8db80070ea2004c5a0875316721a8c61f8367162a189c5aa82c30022097c0e68a97037a205440d881d109a49b456f81d100362bcc38384810dc600bc22f8a7b1c6215a200dc2a1162a2c8c37f85351f9a06544a780af11aa0c24188820a8023002400287cf000e1d440098b410ea62ce4351800f038e006c5588c3f261a0fa40fa8010803700143e78009039a2a5c00391b70ea2004c5a087531672003c80e8adf0542000c3cb923b00da01c435187590eae005c12f8b2300162b240e38b2f143e278452b83af0626006c03c80e90dda1c1c3758af308be) (ReplayFast.packedGroup 5 0x11001246dc00287cf00160e841fc80010006001c0078ee30d862d043e386a30d5242c43fa82ed167206d4046884d0ea62c8c056800d169d003e00491b7001e015c008800b074200040018021002a05da007c009236e002c1d080010006004c3e380170ff2145c007861c802f00143e7800900260b1400b4013801246dc00583a10002000c91282e7067a4c9c00d80130031006e3528ee30a2e05da00cc0050f9e002400bcb41001246dc00583a118aa004400583f9000a1f3c00491b7000e2d3c3aa800d1646468c010804f0d460852008c009236e00143e7800b0742000400180070f2e1f4433380110d7e1b143e287c70d4642c422d87f502ee4894173808d011634d420b804118ea0b342c2802680272e9c619401187421afc36286a719021fe2005c001001200143e78003165e46dc003879724762b7c0778b2304be002c009837f072e0e9c7bb801914f6005c54b832900221b14024845b007d004600480050f9e46dc00582c3000e000c000879701de097c0098397074e3ddc00c8b2f24762b7c591837f14f6005c54b832906e21e845a08fb503da06dc82f8ac90dda1c740088af30b9618942bf821e80330b0c19591ab014e42c436186bf08b6116403390cd003e06ec18382870499005e15085a1032227c44858d69072219cc57986250c4e116c58a86c30d8a1f1425890b0802700143e7800900160b0c00180070f2e46dc077825f15be48ec0008b2f143e27848f682ed05ce2a5c04e831106560a8453d8241264e064400b8ac900324374204817307660e041c18e6d00262dc200cc0050f9e00240038797236e000c005800105860bb4173832b04820274077825f120e2e4c2b18013889e004a00bcc3319a221ca009c009000a1f3c8db80011dc62d0400582c305da0b9c195932723da000c003879701de2c8c59786c30d8a1f1435186a90d4e1bb459c8725250202b456480110c4a189c9228b148023001c3a98009000a1f3c56f8003165e29ec0c882410f2e46dc077825f164648ec50f89e114ae00da005c0070f2e00248db80050f9e000c07780011562002c009801505da0b9c0bb8ee30d861b145a086a30d5242c459c808d014e1d4c0568a7b069e004456440158f8e1b0c11087f8802700248db80011eee004c3e382c70592055c3614013800a1f3c0048ab1002a00143e7800900262c545588adf236e0e5c56483af1eee13c41bf8007000600043cb80ef04be48ec59786c30d7e1f2c227845b0dda0d9c579801714f6006454b82a1062627dc7d4822d120e06ec47389ae8033001400487cf00062cbc2ce80070a6a1e5c8db80ef04be)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1095567 : (runProg 6 (evenMask 217) (s1095567,get4 s1095567 0) p1095567).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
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
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1602 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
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
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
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
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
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
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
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
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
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
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h54 h58 h59 h90 h106 h114 h123 h125
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u50 := (R u114 Z2541 114)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1095567 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z3233 u59 59) u61 61),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z951,Z3954,Z951,Z951⟩,Z1609,Z2335⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3327,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1144 71),Z4033,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1778,Z2465⟩,⟨⟨Z563,Z3613,Z563,Z563⟩,⟨Z1356,(R Z4118 u106 106),Z1356,Z1356⟩,(R u70 Z1944 70),Z2667⟩,⟨⟨(R u71 Z730 71),Z3858,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1483,(R Z2220 u123 123),Z2845⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3266,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z998,Z3974,Z998,Z998⟩,Z1628,(R Z2380 u106 106)⟩,⟨⟨Z434,Z3380,Z434,Z434⟩,⟨Z1181,Z4065,Z1181,Z1181⟩,Z1821,Z2487⟩,⟨⟨Z596,Z3654,Z596,Z596⟩,⟨Z1393,Z4136,Z1393,Z1393⟩,(R u71 Z2000 71),Z2691⟩,⟨⟨Z787,Z3886,Z787,Z787⟩,(R u90 Z1520 90),Z2236,Z2869⟩⟩,⟨⟨⟨Z187,Z3282,Z187,Z187⟩,⟨Z1041,(R Z3994 u106 106),Z1041,Z1041⟩,(R u65 Z1676 65),Z2410⟩,⟨⟨Z495,Z3439,Z495,Z495⟩,⟨Z1215,Z4082,Z1215,Z1215⟩,Z1843,(R (R u114 Z2591 114) u122 122)⟩,⟨⟨Z633,Z3735,Z633,Z633⟩,⟨(R u90 Z1415 90),Z4159,(R u90 Z1415 90),(R u90 Z1415 90)⟩,Z2051,(R Z2752 u125 125)⟩,⟨⟨(R u114 Z875 114),Z3914,(R u114 Z875 114),(R u114 Z875 114)⟩,Z1546,Z2268,Z2910⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3305,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1086 70),Z4014,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1747,Z2434⟩,⟨⟨Z527,Z3546,Z527,Z527⟩,⟨(R u90 Z1307 90),Z4100,(R u90 Z1307 90),(R u90 Z1307 90)⟩,Z1889,Z2639⟩,⟨⟨Z682,Z3791,Z682,Z682⟩,Z1455,(R u58 Z2137 58),Z2814⟩,⟨⟨Z916,Z3933,Z916,Z916⟩,Z1572,Z2309,Z3098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3237 u59 59) u61 61),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z972,(R Z3958 u106 106),Z972,Z972⟩,Z1613,Z2342⟩,⟨⟨(R u1 Z379 1),Z3335,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1152 71),(R Z4037 u106 106),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1786,Z2469⟩,⟨⟨Z574,Z3617,Z574,Z574⟩,⟨(R Z1371 u123 123),(R Z4122 u106 106),(R Z1371 u123 123),(R Z1371 u123 123)⟩,Z1958,(R u114 Z2677 114)⟩,⟨⟨Z745,Z3862,Z745,Z745⟩,(R Z1507 u26 26),Z2224,Z2850⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3270,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1002,Z3978,Z1002,Z1002⟩,Z1635,Z2385⟩,⟨⟨(R u90 Z453 90),Z3386,(R u90 Z453 90),(R u90 Z453 90)⟩,⟨Z1191,Z4069,Z1191,Z1191⟩,Z1826,(R u121 (R u114 Z2523 114) 121)⟩,⟨⟨Z607,Z3670,Z607,Z607⟩,⟨(R u90 Z1403 90),Z4141,(R u90 Z1403 90),(R u90 Z1403 90)⟩,Z2005,(R u54 Z2703 54)⟩,⟨⟨(R u1 Z804 1),Z3900,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u90 Z1526 90),Z2240,Z2884⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3292,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1051 u69 69),Z3999,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u65 Z1684 65),Z2416⟩,⟨⟨Z504,Z3467,Z504,Z504⟩,⟨(R u121 (R u90 Z1252 90) 121),Z4087,(R u121 (R u90 Z1252 90) 121),(R u121 (R u90 Z1252 90) 121)⟩,Z1850,Z2604⟩,⟨⟨(R u6 Z648 6),Z3756,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1419,Z4163,Z1419,Z1419⟩,Z2061,(R u54 Z2767 54)⟩,⟨⟨(R u90 Z882 90),(R Z3918 u106 106),(R u90 Z882 90),(R u90 Z882 90)⟩,Z1553,(R Z2272 u106 106),(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3309,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1097 70),Z4019,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1752,Z2449⟩,⟨⟨Z534,Z3577,Z534,Z534⟩,⟨(R (R u90 Z1318 90) u122 122),Z4104,(R (R u90 Z1318 90) u122 122),(R (R u90 Z1318 90) u122 122)⟩,(R Z1900 u69 69),(R Z2645 u123 123)⟩,⟨⟨(R u7 Z695 7),Z3816,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1460,(R (R Z2191 u41 41) u59 59),Z2823⟩,⟨⟨Z929,Z3937,Z929,Z929⟩,Z1578,Z2320,(R (R Z3102 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3257,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z976,Z3963,Z976,Z976⟩,Z1617,Z2359⟩,⟨⟨(R u65 Z405 65),Z3351,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1158,Z4042,Z1158,Z1158⟩,Z1796,Z2474⟩,⟨⟨Z578,Z3623,Z578,Z578⟩,⟨Z1375,Z4127,Z1375,Z1375⟩,(R u7 Z1977 7),Z2682⟩,⟨⟨Z758,Z3868,Z758,Z758⟩,Z1511,Z2228,Z2856⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3274,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1019,Z3986,Z1019,Z1019⟩,Z1639,Z2389⟩,⟨⟨Z477,Z3424,Z477,Z477⟩,⟨Z1198,Z4074,Z1198,Z1198⟩,Z1833,(R u121 Z2531 121)⟩,⟨⟨Z616,Z3712,Z616,Z616⟩,⟨Z1407,Z4145,Z1407,Z1407⟩,Z2022,Z2738⟩,⟨⟨(R u65 Z828 65),Z3904,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1536,Z2254,Z2902⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3296,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z1056 u69 69),Z4006,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1695,Z2421⟩,⟨⟨Z512,Z3508,Z512,Z512⟩,⟨(R u121 Z1260 121),(R Z4091 u106 106),(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1866,(R (R Z2618 u49 49) u59 59)⟩,⟨⟨(R u70 Z667 70),Z3761,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1428,Z4167,Z1428,Z1428⟩,(R u121 Z2104 121),Z2806⟩,⟨⟨Z898,Z3922,Z898,Z898⟩,Z1563,(R (R Z2297 u41 41) u61 61),(R u58 (R u57 Z2952 57) 58)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3314,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1116 7),Z4023,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1760,Z2457⟩,⟨⟨Z551,Z3591,Z551,Z551⟩,⟨Z1322,Z4109,Z1322,Z1322⟩,Z1905,Z2653⟩,⟨⟨Z709,Z3827,Z709,Z709⟩,Z1468,Z2200,Z2836⟩,⟨⟨Z937,Z3942,Z937,Z937⟩,Z1583,(R Z2326 u125 125),Z3200⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z3262 u123 123),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z986,Z3970,Z986,Z986⟩,Z1622,Z2371⟩,⟨⟨(R u65 Z412 65),Z3373,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1172,Z4046,Z1172,Z1172⟩,Z1800,Z2483⟩,⟨⟨Z584,Z3645,Z584,Z584⟩,⟨Z1383,Z4131,Z1383,Z1383⟩,(R u71 Z1993 71),(R u114 Z2687 114)⟩,⟨⟨Z772,Z3882,Z772,Z772⟩,Z1516,Z2232,(R u54 Z2861 54)⟩⟩,⟨⟨⟨Z141,Z3278,Z141,Z141⟩,⟨Z1034,Z3990,Z1034,Z1034⟩,(R (R Z1661 u41 41) u49 49),Z2398⟩,⟨⟨Z484,Z3433,Z484,Z484⟩,⟨Z1210,Z4078,Z1210,Z1210⟩,Z1837,(R u114 Z2577 114)⟩,⟨⟨(R Z627 u69 69),Z3721,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1411,Z4155,Z1411,Z1411⟩,Z2043,(R (R Z2747 u118 118) u125 125)⟩,⟨⟨(R u65 Z837 65),Z3910,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1540,Z2258,(R Z2906 u118 118)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3301,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u54 (R u6 Z1073 6) 54),Z4010,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,(R u114 Z1725 114),Z2427⟩,⟨⟨Z522,Z3514,Z522,Z522⟩,⟨(R u90 Z1300 90),Z4096,(R u90 Z1300 90),(R u90 Z1300 90)⟩,Z1880,Z2626⟩,⟨⟨(R u70 Z674 70),Z3784,(R u70 Z674 70),(R u70 Z674 70)⟩,(R (R Z1450 u25 25) u61 61),(R Z2112 u106 106),Z2810⟩,⟨⟨Z905,Z3928,Z905,Z905⟩,Z1567,Z2303,(R Z3077 u59 59)⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3318,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1129 7),Z4028,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1773,Z2461⟩,⟨⟨Z555,Z3596,Z555,Z555⟩,⟨(R (R Z1346 u25 25) u59 59),(R Z4113 u106 106),(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,(R u54 (R u6 Z1925 6) 54),Z2657⟩,⟨⟨(R u71 Z723 71),Z3831,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1478 u125 125),Z2209,Z2840⟩,⟨⟨Z947,Z3950,Z947,Z947⟩,Z1587,Z2330,(R (R (R Z3209 u118 118) u122 122) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3234 u59 59) u61 61),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z957,Z3955,Z957,Z957⟩,Z1610,Z2336⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3328,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1146 71),Z4034,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1780,Z2466⟩,⟨⟨Z564,Z3614,Z564,Z564⟩,⟨Z1360,(R Z4119 u106 106),Z1360,Z1360⟩,(R u70 Z1946 70),(R u114 Z2674 114)⟩,⟨⟨(R u71 Z732 71),Z3859,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1484,(R Z2221 u123 123),Z2846⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3267,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z999,Z3975,Z999,Z999⟩,Z1629,(R Z2381 u106 106)⟩,⟨⟨(R Z442 u26 26),Z3382,(R Z442 u26 26),(R Z442 u26 26)⟩,⟨Z1184,(R Z4066 u106 106),Z1184,Z1184⟩,Z1823,(R u121 (R u114 Z2516 114) 121)⟩,⟨⟨Z599,Z3656,Z599,Z599⟩,⟨Z1394,Z4137,Z1394,Z1394⟩,(R u71 Z2002 71),Z2693⟩,⟨⟨Z789,Z3896,Z789,Z789⟩,Z1522,Z2237,(R u54 Z2871 54)⟩⟩,⟨⟨⟨Z188,Z3283,Z188,Z188⟩,⟨Z1043,Z3995,Z1043,Z1043⟩,(R u65 Z1679 65),Z2411⟩,⟨⟨Z496,Z3443,Z496,Z496⟩,⟨(R u121 (R u90 Z1246 90) 121),Z4084,(R u121 (R u90 Z1246 90) 121),(R u121 (R u90 Z1246 90) 121)⟩,Z1847,(R (R (R u114 Z2592 114) u118 118) u122 122)⟩,⟨⟨(R u6 Z635 6),Z3737,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u90 Z1416 90),Z4160,(R u90 Z1416 90),(R u90 Z1416 90)⟩,Z2054,(R u54 Z2755 54)⟩,⟨⟨(R u90 Z876 90),Z3915,(R u90 Z876 90),(R u90 Z876 90)⟩,Z1547,Z2269,(R Z2911 u118 118)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3306,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1089 70),Z4015,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1748,Z2435⟩,⟨⟨Z528,Z3572,Z528,Z528⟩,⟨(R u90 Z1309 90),Z4101,(R u90 Z1309 90),(R u90 Z1309 90)⟩,Z1890,(R Z2641 u123 123)⟩,⟨⟨Z686,Z3792,Z686,Z686⟩,Z1456,(R Z2139 u41 41),Z2817⟩,⟨⟨Z919,Z3934,Z919,Z919⟩,Z1573,Z2311,(R (R Z3099 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3245,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z973,Z3959,Z973,Z973⟩,Z1614,Z2354⟩,⟨⟨(R u65 Z396 65),Z3337,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1153 71),Z4038,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1789,Z2471⟩,⟨⟨Z575,Z3618,Z575,Z575⟩,⟨(R Z1372 u123 123),Z4123,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u7 Z1965 7),Z2678⟩,⟨⟨Z749,Z3863,Z749,Z749⟩,(R u90 Z1508 90),Z2225,Z2853⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3271,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1003,Z3980,Z1003,Z1003⟩,Z1636,Z2386⟩,⟨⟨(R u90 Z459 90),Z3388,(R u90 Z459 90),(R u90 Z459 90)⟩,⟨Z1193,Z4071,Z1193,Z1193⟩,Z1827,(R u121 Z2525 121)⟩,⟨⟨Z610,Z3707,Z610,Z610⟩,⟨(R u90 Z1404 90),Z4142,(R u90 Z1404 90),(R u90 Z1404 90)⟩,Z2011,(R u54 Z2704 54)⟩,⟨⟨(R u65 Z821 65),Z3901,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1531,Z2241,Z2890⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3293,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z1053 u69 69),Z4000,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u65 Z1685 65),Z2418⟩,⟨⟨Z506,Z3470,Z506,Z506⟩,⟨(R u121 Z1255 121),Z4088,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1851,Z2613⟩,⟨⟨(R u6 Z650 6),Z3758,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1420,Z4164,Z1420,Z1420⟩,Z2062,(R u54 Z2768 54)⟩,⟨⟨(R u114 Z884 114),Z3919,(R u114 Z884 114),(R u114 Z884 114)⟩,Z1558,(R Z2275 u106 106),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3310,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1100 70),Z4020,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1754,Z2453⟩,⟨⟨Z537,Z3578,Z537,Z537⟩,⟨(R (R u90 Z1319 90) u122 122),Z4105,(R (R u90 Z1319 90) u122 122),(R (R u90 Z1319 90) u122 122)⟩,(R Z1901 u69 69),(R Z2646 u123 123)⟩,⟨⟨(R u7 Z697 7),Z3817,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1462,(R (R Z2193 u41 41) u59 59),Z2833⟩,⟨⟨Z931,Z3938,Z931,Z931⟩,Z1579,(R Z2323 u125 125),(R Z3104 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z3258 u123 123) u125 125),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z977,Z3964,Z977,Z977⟩,Z1618,Z2363⟩,⟨⟨(R u65 Z408 65),Z3352,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1163,Z4043,Z1163,Z1163⟩,Z1797,Z2475⟩,⟨⟨Z579,Z3637,Z579,Z579⟩,⟨Z1380,Z4128,Z1380,Z1380⟩,(R u7 Z1978 7),(R u114 Z2684 114)⟩,⟨⟨Z760,Z3875,Z760,Z760⟩,(R u90 Z1512 90),Z2229,Z2857⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3275,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1022,Z3987,Z1022,Z1022⟩,Z1640,Z2394⟩,⟨⟨Z478,Z3425,Z478,Z478⟩,⟨Z1200,Z4075,Z1200,Z1200⟩,Z1834,(R u121 Z2532 121)⟩,⟨⟨Z619,Z3716,Z619,Z619⟩,⟨Z1408,Z4146,Z1408,Z1408⟩,Z2025,Z2739⟩,⟨⟨(R u65 Z830 65),Z3905,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1537,Z2255,Z2903⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3297,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1057,Z4007,Z1057,Z1057⟩,Z1704,Z2422⟩,⟨⟨Z516,Z3509,Z516,Z516⟩,⟨(R u121 Z1261 121),Z4092,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1869,(R Z2619 u59 59)⟩,⟨⟨(R u70 Z668 70),Z3762,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1431,(R u121 Z2106 121),Z2807⟩,⟨⟨Z900,Z3923,Z900,Z900⟩,Z1564,(R (R Z2299 u41 41) u61 61),(R u58 (R (R Z2972 u26 26) u50 50) 58)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3315,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1118 7),Z4024,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1763,Z2458⟩,⟨⟨Z552,Z3593,Z552,Z552⟩,⟨Z1330,Z4110,Z1330,Z1330⟩,(R u54 (R u6 Z1915 6) 54),Z2654⟩,⟨⟨(R u71 Z714 71),Z3828,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1471,Z2201,Z2837⟩,⟨⟨Z939,Z3944,Z939,Z939⟩,Z1584,(R Z2327 u125 125),(R (R (R Z3205 u118 118) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z3263 u123 123) u125 125),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z987,Z3971,Z987,Z987⟩,Z1623,(R Z2376 u106 106)⟩,⟨⟨Z417,Z3375,Z417,Z417⟩,⟨Z1174,Z4047,Z1174,Z1174⟩,Z1801,Z2484⟩,⟨⟨Z587,Z3651,Z587,Z587⟩,⟨Z1384,Z4132,Z1384,Z1384⟩,(R u71 Z1994 71),(R u114 Z2688 114)⟩,⟨⟨Z777,Z3883,Z777,Z777⟩,Z1517,Z2233,(R u54 Z2862 54)⟩⟩,⟨⟨⟨Z161,Z3279,Z161,Z161⟩,⟨Z1035,Z3991,Z1035,Z1035⟩,(R u65 Z1670 65),Z2399⟩,⟨⟨Z486,Z3434,Z486,Z486⟩,⟨Z1212,(R Z4079 u106 106),Z1212,Z1212⟩,Z1839,(R u114 Z2583 114)⟩,⟨⟨(R Z628 u69 69),Z3722,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u90 Z1412 90),Z4156,(R u90 Z1412 90),(R u90 Z1412 90)⟩,Z2045,(R (R Z2748 u118 118) u125 125)⟩,⟨⟨Z840,Z3911,Z840,Z840⟩,Z1541,Z2259,(R Z2907 u118 118)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3302,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z1074 6),Z4011,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u114 Z1731 114),Z2430⟩,⟨⟨Z524,Z3515,Z524,Z524⟩,⟨(R u90 Z1301 90),Z4097,(R u90 Z1301 90),(R u90 Z1301 90)⟩,Z1883,Z2627⟩,⟨⟨(R u70 Z676 70),Z3786,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R Z1451 u25 25) u61 61),(R u58 Z2131 58),Z2811⟩,⟨⟨Z907,Z3930,Z907,Z907⟩,Z1569,Z2304,Z3095⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3319,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1130 7),Z4029,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1774,Z2462⟩,⟨⟨Z557,Z3602,Z557,Z557⟩,⟨(R Z1347 u59 59),(R Z4114 u106 106),(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u70 Z1935 70),Z2664⟩,⟨⟨(R u71 Z726 71),Z3832,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1479 u125 125),Z2214,Z2841⟩,⟨⟨Z948,Z3951,Z948,Z948⟩,Z1595,Z2331,(R (R Z3210 u118 118) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z3235 u61 61),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z959,Z3956,Z959,Z959⟩,Z1611,Z2340⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3331,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1148 71),Z4035,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1783,Z2467⟩,⟨⟨Z566,Z3615,Z566,Z566⟩,⟨Z1365,(R Z4120 u106 106),Z1365,Z1365⟩,(R u70 Z1949 70),(R u114 Z2675 114)⟩,⟨⟨Z735,Z3860,Z735,Z735⟩,Z1485,(R Z2222 u123 123),Z2847⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3268,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1000,Z3976,Z1000,Z1000⟩,Z1631,Z2382⟩,⟨⟨Z448,Z3384,Z448,Z448⟩,⟨Z1187,Z4067,Z1187,Z1187⟩,Z1824,(R u121 (R u114 Z2519 114) 121)⟩,⟨⟨(R Z601 u5 5),Z3658,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1395,Z4138,Z1395,Z1395⟩,(R u71 Z2003 71),Z2698⟩,⟨⟨Z790,Z3897,Z790,Z790⟩,Z1523,Z2238,(R u54 Z2875 54)⟩⟩,⟨⟨⟨Z189,Z3284,Z189,Z189⟩,⟨Z1045,Z3996,Z1045,Z1045⟩,(R u65 Z1681 65),Z2412⟩,⟨⟨Z500,Z3445,Z500,Z500⟩,⟨(R u121 (R u90 Z1249 90) 121),Z4085,(R u121 (R u90 Z1249 90) 121),(R u121 (R u90 Z1249 90) 121)⟩,Z1848,(R (R (R u114 Z2593 114) u118 118) u122 122)⟩,⟨⟨(R u6 Z641 6),Z3739,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R u90 Z1417 90),Z4161,(R u90 Z1417 90),(R u90 Z1417 90)⟩,Z2059,(R u54 Z2756 54)⟩,⟨⟨(R u114 Z878 114),Z3916,(R u114 Z878 114),(R u114 Z878 114)⟩,Z1549,(R Z2270 u106 106),(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3307,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1091 70),Z4017,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1749,Z2444⟩,⟨⟨Z529,Z3574,Z529,Z529⟩,⟨(R u90 Z1312 90),(R Z4102 u106 106),(R u90 Z1312 90),(R u90 Z1312 90)⟩,Z1892,(R Z2642 u123 123)⟩,⟨⟨(R u7 Z688 7),Z3803,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1457,Z2170,Z2818⟩,⟨⟨Z926,Z3935,Z926,Z926⟩,Z1575,Z2313,(R (R Z3100 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3246,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z974,Z3960,Z974,Z974⟩,Z1615,Z2357⟩,⟨⟨(R u65 Z399 65),Z3339,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1155 71),Z4039,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1794,Z2472⟩,⟨⟨Z576,Z3619,Z576,Z576⟩,⟨(R Z1373 u123 123),Z4124,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u7 Z1971 7),Z2679⟩,⟨⟨Z752,Z3864,Z752,Z752⟩,Z1509,Z2226,Z2854⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3272,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1004,Z3981,Z1004,Z1004⟩,Z1637,Z2387⟩,⟨⟨(R Z469 u106 106),Z3390,(R Z469 u106 106),(R Z469 u106 106)⟩,⟨Z1194,Z4072,Z1194,Z1194⟩,Z1828,(R u121 Z2528 121)⟩,⟨⟨Z612,Z3708,Z612,Z612⟩,⟨(R u90 Z1405 90),Z4143,(R u90 Z1405 90),(R u90 Z1405 90)⟩,Z2016,(R u54 Z2710 54)⟩,⟨⟨(R u65 Z824 65),Z3902,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1534,Z2242,Z2892⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3294,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z1054 u69 69),Z4003,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1687,Z2419⟩,⟨⟨Z507,Z3472,Z507,Z507⟩,⟨(R u121 Z1257 121),Z4089,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1852,(R (R Z2615 u49 49) u59 59)⟩,⟨⟨(R u70 Z661 70),Z3759,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1421,Z4165,Z1421,Z1421⟩,Z2063,(R u54 (R Z2778 u50 50) 54)⟩,⟨⟨(R u114 (R u90 Z886 90) 114),Z3920,(R u114 (R u90 Z886 90) 114),(R u114 (R u90 Z886 90) 114)⟩,Z1561,Z2276,(R u58 (R u57 Z2947 57) 58)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3311,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1105 u118 118),(R Z4021 u106 106),(R Z1105 u118 118),(R Z1105 u118 118)⟩,Z1757,Z2455⟩,⟨⟨Z549,Z3579,Z549,Z549⟩,⟨(R (R u90 Z1320 90) u122 122),Z4107,(R (R u90 Z1320 90) u122 122),(R (R u90 Z1320 90) u122 122)⟩,(R Z1902 u69 69),Z2647⟩,⟨⟨(R u7 Z703 7),Z3823,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1465,(R (R Z2194 u41 41) u59 59),Z2834⟩,⟨⟨Z933,Z3940,Z933,Z933⟩,Z1581,Z2324,Z3158⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z3259 u123 123) u125 125),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z981,Z3967,Z981,Z981⟩,Z1619,Z2365⟩,⟨⟨(R u65 Z409 65),Z3353,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z1168,Z4044,Z1168,Z1168⟩,Z1798,Z2480⟩,⟨⟨Z580,Z3641,Z580,Z580⟩,⟨Z1381,Z4129,Z1381,Z1381⟩,(R u71 Z1988 71),(R u114 Z2685 114)⟩,⟨⟨Z761,Z3880,Z761,Z761⟩,(R u90 Z1513 90),Z2230,Z2858⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3276,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1025 u5 5),Z3988,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u1 Z1644 1),Z2395⟩,⟨⟨Z480,Z3430,Z480,Z480⟩,⟨Z1202,Z4076,Z1202,Z1202⟩,Z1835,(R u114 Z2570 114)⟩,⟨⟨Z622,Z3718,Z622,Z622⟩,⟨Z1409,Z4153,Z1409,Z1409⟩,Z2028,Z2742⟩,⟨⟨(R u65 Z832 65),Z3906,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1538,Z2256,Z2904⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3299,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u54 (R u6 Z1067 6) 54),Z4008,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,(R Z1718 u50 50),Z2424⟩,⟨⟨Z519,Z3510,Z519,Z519⟩,⟨(R u90 Z1297 90),Z4093,(R u90 Z1297 90),(R u90 Z1297 90)⟩,(R Z1874 u5 5),(R (R Z2620 u49 49) u59 59)⟩,⟨⟨(R u70 Z670 70),Z3763,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1436,(R u121 Z2107 121),Z2808⟩,⟨⟨Z902,Z3924,Z902,Z902⟩,Z1565,(R (R Z2301 u41 41) u61 61),Z3052⟩⟩,⟨⟨⟨Z315,Z3316,Z315,Z315⟩,⟨(R u7 Z1120 7),Z4026,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1769,Z2459⟩,⟨⟨Z553,Z3594,Z553,Z553⟩,⟨(R (R Z1344 u25 25) u59 59),Z4111,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,(R u6 Z1920 6),Z2655⟩,⟨⟨(R u71 Z720 71),Z3829,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1476 u125 125),Z2203,Z2838⟩,⟨⟨Z942,Z3945,Z942,Z942⟩,Z1585,(R Z2328 u125 125),(R (R (R Z3206 u118 118) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3264,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z993,Z3972,Z993,Z993⟩,Z1625,(R Z2377 u106 106)⟩,⟨⟨Z421,Z3376,Z421,Z421⟩,⟨Z1176,Z4063,Z1176,Z1176⟩,Z1803,Z2485⟩,⟨⟨Z590,Z3652,Z590,Z590⟩,⟨Z1385,Z4134,Z1385,Z1385⟩,(R u71 Z1997 71),(R u114 Z2689 114)⟩,⟨⟨Z784,Z3884,Z784,Z784⟩,(R u90 Z1518 90),Z2234,(R u54 Z2863 54)⟩⟩,⟨⟨⟨Z162,Z3280,Z162,Z162⟩,⟨Z1037,Z3992,Z1037,Z1037⟩,(R u65 Z1673 65),Z2401⟩,⟨⟨Z490,Z3436,Z490,Z490⟩,⟨Z1213,Z4080,Z1213,Z1213⟩,Z1840,(R (R (R u114 Z2588 114) u118 118) u122 122)⟩,⟨⟨(R Z630 u69 69),Z3724,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R u90 Z1413 90),Z4157,(R u90 Z1413 90),(R u90 Z1413 90)⟩,Z2048,(R (R Z2750 u118 118) u125 125)⟩,⟨⟨Z845,Z3912,Z845,Z845⟩,Z1544,Z2266,(R Z2908 u118 118)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3303,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u54 (R u6 Z1076 6) 54),Z4012,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,(R Z1741 u106 106),Z2432⟩,⟨⟨Z525,Z3524,Z525,Z525⟩,⟨(R u90 Z1303 90),Z4098,(R u90 Z1303 90),(R u90 Z1303 90)⟩,Z1884,Z2630⟩,⟨⟨(R u70 Z677 70),Z3787,(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R Z1453 u25 25) u61 61),Z2135,Z2812⟩,⟨⟨Z911,Z3931,Z911,Z911⟩,Z1570,Z2306,Z3096⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3320,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z1139 71),Z4030,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1775,Z2463⟩,⟨⟨Z559,Z3603,Z559,Z559⟩,⟨Z1353,(R Z4115 u106 106),Z1353,Z1353⟩,(R u70 Z1938 70),Z2665⟩,⟨⟨(R u71 Z727 71),Z3847,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1480 u125 125),(R Z2217 u123 123),Z2843⟩,⟨⟨Z949,Z3952,Z949,Z949⟩,Z1602,Z2332,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R Z3236 u59 59),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z970,(R Z3957 u106 106),Z970,Z970⟩,Z1612,Z2341⟩,⟨⟨Z368,Z3333,Z368,Z368⟩,⟨(R u71 Z1150 71),Z4036,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1784,Z2468⟩,⟨⟨Z568,Z3616,Z568,Z568⟩,⟨(R Z1370 u123 123),(R Z4121 u106 106),(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R Z1952 u118 118),(R u114 Z2676 114)⟩,⟨⟨Z739,Z3861,Z739,Z739⟩,(R Z1506 u26 26),Z2223,Z2849⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3269,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1001,Z3977,Z1001,Z1001⟩,Z1634,Z2383⟩,⟨⟨(R u90 Z450 90),Z3385,(R u90 Z450 90),(R u90 Z450 90)⟩,⟨Z1190,Z4068,Z1190,Z1190⟩,Z1825,(R u121 (R u114 Z2522 114) 121)⟩,⟨⟨(R Z602 u5 5),Z3663,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u90 Z1402 90),Z4139,(R u90 Z1402 90),(R u90 Z1402 90)⟩,(R u71 Z2004 71),Z2700⟩,⟨⟨Z791,Z3898,Z791,Z791⟩,(R u90 Z1525 90),Z2239,Z2878⟩⟩,⟨⟨⟨Z190,Z3291,Z190,Z190⟩,⟨Z1048,Z3998,Z1048,Z1048⟩,(R u65 Z1682 65),Z2414⟩,⟨⟨Z503,Z3463,Z503,Z503⟩,⟨(R u121 (R u90 Z1251 90) 121),Z4086,(R u121 (R u90 Z1251 90) 121),(R u121 (R u90 Z1251 90) 121)⟩,Z1849,Z2594⟩,⟨⟨(R u6 Z647 6),Z3749,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1418,Z4162,Z1418,Z1418⟩,Z2060,(R u54 Z2757 54)⟩,⟨⟨(R u114 (R u90 Z880 90) 114),(R Z3917 u106 106),(R u114 (R u90 Z880 90) 114),(R u114 (R u90 Z880 90) 114)⟩,Z1550,(R Z2271 u106 106),(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3308,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1095 70),Z4018,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1751,Z2445⟩,⟨⟨Z533,Z3575,Z533,Z533⟩,⟨(R (R u90 Z1317 90) u122 122),Z4103,(R (R u90 Z1317 90) u122 122),(R (R u90 Z1317 90) u122 122)⟩,Z1895,(R Z2644 u123 123)⟩,⟨⟨(R u7 Z691 7),Z3810,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1459,Z2177,Z2819⟩,⟨⟨Z928,Z3936,Z928,Z928⟩,Z1576,Z2315,(R (R Z3101 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3247,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z975,Z3962,Z975,Z975⟩,Z1616,Z2358⟩,⟨⟨(R u65 Z403 65),Z3341,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u71 Z1156 71),Z4040,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1795,Z2473⟩,⟨⟨Z577,Z3620,Z577,Z577⟩,⟨(R Z1374 u123 123),Z4126,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u7 Z1976 7),Z2681⟩,⟨⟨Z755,Z3866,Z755,Z755⟩,Z1510,Z2227,Z2855⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3273,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1013,Z3982,Z1013,Z1013⟩,Z1638,Z2388⟩,⟨⟨Z474,Z3413,Z474,Z474⟩,⟨Z1196,Z4073,Z1196,Z1196⟩,Z1831,(R u121 Z2529 121)⟩,⟨⟨Z613,Z3710,Z613,Z613⟩,⟨Z1406,Z4144,Z1406,Z1406⟩,Z2019,(R (R Z2726 u49 49) u61 61)⟩,⟨⟨(R u65 Z826 65),Z3903,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1535,Z2243,Z2893⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3295,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1055 u69 69),Z4004,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1693,Z2420⟩,⟨⟨Z510,Z3498,Z510,Z510⟩,⟨(R u121 Z1258 121),Z4090,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1860,(R (R Z2616 u49 49) u59 59)⟩,⟨⟨(R u70 Z664 70),Z3760,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1426,Z4166,Z1426,Z1426⟩,(R u121 Z2102 121),(R u54 (R Z2779 u50 50) 54)⟩,⟨⟨(R u114 (R u90 Z889 90) 114),Z3921,(R u114 (R u90 Z889 90) 114),(R u114 (R u90 Z889 90) 114)⟩,Z1562,Z2285,(R u58 (R u57 Z2949 57) 58)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3313,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1110,Z4022,Z1110,Z1110⟩,Z1758,Z2456⟩,⟨⟨Z550,Z3589,Z550,Z550⟩,⟨(R (R u90 Z1321 90) u122 122),Z4108,(R (R u90 Z1321 90) u122 122),(R (R u90 Z1321 90) u122 122)⟩,(R Z1903 u69 69),Z2652⟩,⟨⟨(R u7 Z704 7),Z3826,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1466,(R Z2195 u59 59),Z2835⟩,⟨⟨Z935,Z3941,Z935,Z935⟩,Z1582,(R Z2325 u125 125),(R u58 (R u54 Z3176 54) 58)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z3260 u123 123) u125 125),Z35,Z35⟩,⟨Z984,Z3968,Z984,Z984⟩,Z1620,Z2369⟩,⟨⟨(R u65 Z411 65),Z3372,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1170,Z4045,Z1170,Z1170⟩,Z1799,Z2482⟩,⟨⟨Z583,Z3644,Z583,Z583⟩,⟨Z1382,Z4130,Z1382,Z1382⟩,(R u71 Z1991 71),(R u114 Z2686 114)⟩,⟨⟨Z769,Z3881,Z769,Z769⟩,(R u90 Z1514 90),Z2231,Z2859⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3277,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1032,Z3989,Z1032,Z1032⟩,(R u1 Z1653 1),Z2396⟩,⟨⟨Z481,Z3432,Z481,Z481⟩,⟨Z1204,Z4077,Z1204,Z1204⟩,Z1836,(R u114 Z2571 114)⟩,⟨⟨Z625,Z3719,Z625,Z625⟩,⟨Z1410,Z4154,Z1410,Z1410⟩,Z2039,Z2745⟩,⟨⟨(R u65 Z835 65),Z3909,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1539,Z2257,Z2905⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3300,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1069 6),Z4009,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u114 Z1722 114),Z2425⟩,⟨⟨Z521,Z3512,Z521,Z521⟩,⟨(R u90 Z1298 90),Z4094,(R u90 Z1298 90),(R u90 Z1298 90)⟩,Z1879,Z2623⟩,⟨⟨(R u70 Z673 70),Z3764,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1449 u25 25),(R u121 Z2109 121),Z2809⟩,⟨⟨Z903,Z3927,Z903,Z903⟩,Z1566,(R (R Z2302 u41 41) u61 61),(R u58 Z3066 58)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3317,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1122 7),Z4027,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1772,Z2460⟩,⟨⟨Z554,Z3595,Z554,Z554⟩,⟨(R (R Z1345 u25 25) u59 59),Z4112,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,(R u54 (R u6 Z1921 6) 54),Z2656⟩,⟨⟨(R u71 Z721 71),Z3830,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1477 u125 125),Z2205,Z2839⟩,⟨⟨Z945,Z3946,Z945,Z945⟩,Z1586,Z2329,(R (R Z3207 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3265,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z995,Z3973,Z995,Z995⟩,Z1626,(R Z2378 u106 106)⟩,⟨⟨Z425,Z3378,Z425,Z425⟩,⟨Z1178,Z4064,Z1178,Z1178⟩,Z1820,Z2486⟩,⟨⟨Z592,Z3653,Z592,Z592⟩,⟨Z1392,Z4135,Z1392,Z1392⟩,(R u71 Z1999 71),Z2690⟩,⟨⟨Z786,Z3885,Z786,Z786⟩,(R u90 Z1519 90),Z2235,Z2867⟩⟩,⟨⟨⟨Z163,Z3281,Z163,Z163⟩,⟨Z1039,(R Z3993 u106 106),Z1039,Z1039⟩,(R u65 Z1675 65),Z2409⟩,⟨⟨Z493,Z3437,Z493,Z493⟩,⟨Z1214,Z4081,Z1214,Z1214⟩,Z1841,(R (R (R u114 Z2589 114) u118 118) u122 122)⟩,⟨⟨(R Z632 u69 69),Z3733,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨(R u90 Z1414 90),Z4158,(R u90 Z1414 90),(R u90 Z1414 90)⟩,Z2049,(R (R Z2751 u118 118) u125 125)⟩,⟨⟨(R u90 Z873 90),Z3913,(R u90 Z873 90),(R u90 Z873 90)⟩,Z1545,Z2267,(R Z2909 u118 118)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3304,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u54 (R u6 Z1077 6) 54),Z4013,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,Z1746,Z2433⟩,⟨⟨Z526,Z3545,Z526,Z526⟩,⟨(R u90 Z1306 90),Z4099,(R u90 Z1306 90),(R u90 Z1306 90)⟩,Z1886,Z2632⟩,⟨⟨(R u70 Z679 70),Z3789,(R u70 Z679 70),(R u70 Z679 70)⟩,(R (R Z1454 u25 25) u61 61),(R u58 Z2136 58),Z2813⟩,⟨⟨Z913,Z3932,Z913,Z913⟩,Z1571,Z2307,Z3097⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3321,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1142 71),Z4031,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1777,Z2464⟩,⟨⟨Z562,Z3610,Z562,Z562⟩,⟨Z1354,(R Z4117 u106 106),Z1354,Z1354⟩,(R u70 Z1940 70),Z2666⟩,⟨⟨(R u71 Z729 71),Z3854,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1481,(R Z2219 u123 123),Z2844⟩,⟨⟨Z950,Z3953,Z950,Z950⟩,Z1608,Z2333,(R (R Z3232 u59 59) u61 61)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1095567 ok1095567)
