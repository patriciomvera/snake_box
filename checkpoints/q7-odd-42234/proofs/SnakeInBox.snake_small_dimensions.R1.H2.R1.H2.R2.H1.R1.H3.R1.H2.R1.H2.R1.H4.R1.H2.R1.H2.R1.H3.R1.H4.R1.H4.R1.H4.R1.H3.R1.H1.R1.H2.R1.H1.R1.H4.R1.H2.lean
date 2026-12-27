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
private def s2471399 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8389484621) (lf 155653) (lf 155653)) (node (lf 8338730055520019054755) (lf 3277117) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 106115557187757) (lf 128656283091016) (lf 106115557187757) (lf 106115557187757)) (lf 120960776175764)) (node (node (lf 1695889) (lf 1153054011731804368) (lf 1695889) (lf 1695889)) (node (lf 8560118005452542083208) (lf 3285391) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 96718788228421268288176160) (lf 122060556427418)) (node (node (lf 7896026205551489900678) (lf 70926889590897) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 35737416622121) (lf 17046741118) (lf 35737416622121) (lf 35737416622121)) (lf 118211393151171) (lf 140202699579551)) (node (node (lf 10805813397) (lf 3391763) (lf 10805813397) (lf 10805813397)) (node (lf 855785096552530070) (lf 92369177608216) (lf 855785096552530070) (lf 855785096552530070)) (lf 630853) (lf 1612345848116068390))) (node (node (node (lf 172037) (lf 69826572574767) (lf 172037) (lf 172037)) (node (lf 56627600613411) (lf 3375433) (lf 56627600613411) (lf 56627600613411)) (node (lf 1564735) (lf 131956025983066) (lf 1564735) (lf 1564735)) (lf 122060287959190)) (node (node (lf 1712273) (lf 141303956054201) (lf 1712273) (lf 1712273)) (node (lf 102816082649251) (lf 3506553) (lf 102816082649251) (lf 102816082649251)) (lf 141300197695649) (lf 123709890977949)) (node (node (lf 101715094462601) (lf 141304358969537) (lf 101715094462601) (lf 101715094462601)) (node (lf 132504104607917) (lf 14362001415) (lf 132504104607917) (lf 132504104607917)) (lf 99135754527523827993837576) (lf 106390194929471084095471648)) (node (node (lf 86441664369572614550798358) (lf 3162395) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12416639145) (lf 105564391079976) (lf 12416639145) (lf 12416639145)) (lf 7449731147) (lf 62129454243913))) (node (node (node (lf 1122313) (lf 132507192058031) (lf 1122313) (lf 1122313)) (node (lf 127005875298467) (lf 3342673) (lf 127005875298467) (lf 127005875298467)) (node (lf 69823216672799) (lf 136355146301546) (lf 69823216672799) (lf 69823216672799)) (lf 14564384969)) (node (node (lf 10268876947) (lf 140754468700348) (lf 10268876947) (lf 10268876947)) (node (lf 4094009381) (lf 139269) (lf 4094009381) (lf 4094009381)) (lf 15235375299) (lf 53332690034767)) (node (node (lf 50031738740763) (lf 9482770506747171569856) (lf 50031738740763) (lf 50031738740763)) (node (lf 12416606357) (lf 17046683655) (lf 12416606357) (lf 12416606357)) (lf 8560226109437932765320) (lf 141302345441489)) (node (node (lf 35736342732825) (lf 3162407) (lf 35736342732825) (lf 35736342732825)) (node (lf 136902151184553) (lf 123157516910646) (lf 136902151184553) (lf 136902151184553)) (lf 1712209) (lf 136904835915977))) (node (node (node (lf 1286289) (lf 7584211025) (lf 1286289) (lf 1286289)) (node (lf 89464347826477860678565896) (lf 3440993) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 140200551833759) (lf 123709622395033)) (node (node (lf 47832447049751) (lf 140754603065566) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228243495) (lf 14362386518) (lf 4228243495) (lf 4228243495)) (lf 56629748359235) (lf 105785658223678075989245982)) (node (node (lf 981886983952629915) (lf 3547567) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 34638307581975) (lf 14630469649) (lf 34638307581975) (lf 34638307581975)) (lf 120410416439491) (lf 15772442787)) (node (node (lf 8265006124671624741008) (lf 3522863) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 105015911276699) (lf 138550948364346) (lf 105015911276699) (lf 105015911276699)) (lf 132505178579145) (lf 7449960491)))) (node (node (node (node (lf 1204357) (lf 1639371844128178220) (lf 1204357) (lf 1204357)) (node (lf 11342749859) (lf 3440961) (lf 11342749859) (lf 11342749859)) (node (lf 12685107357) (lf 139651399532616) (lf 12685107357) (lf 12685107357)) (lf 52232641372183)) (node (node (lf 1433759) (lf 9445818464106941382832) (lf 1433759) (lf 1433759)) (node (lf 58826892337187) (lf 3408241) (lf 58826892337187) (lf 58826892337187)) (lf 106115691421857) (lf 1810525)) (node (node (lf 31338296188951) (lf 70926889525313) (lf 31338296188951) (lf 31338296188951)) (node (lf 62125695672361) (lf 10200743943) (lf 62125695672361) (lf 62125695672361)) (lf 7896134315035445444742) (lf 9371954918371161129118)) (node (node (lf 14832345237) (lf 3277077) (lf 14832345237) (lf 14832345237)) (node (lf 1515577) (lf 109961363914776) (lf 1515577) (lf 1515577)) (lf 14832738507) (lf 128108608643271))) (node (node (node (lf 1220741) (lf 69826438324303) (lf 1220741) (lf 1220741)) (node (lf 56628540137507) (lf 3490121) (lf 56628540137507) (lf 56628540137507)) (node (lf 69823350956091) (lf 126458870415456) (lf 69823350956091) (lf 69823350956091)) (lf 1777753)) (node (node (lf 1234000593027235859) (lf 140754200232120) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 837765199746654370) (lf 3416479) (lf 837765199746654370) (lf 837765199746654370)) (lf 9445602264933595480224) (lf 139103053766861)) (node (node (lf 119307817394325) (lf 141304224751857) (lf 119307817394325) (lf 119307817394325)) (node (lf 8855301943827497320592) (lf 15033171975) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 119310502125765) (lf 123710025212113)) (node (node (lf 14966595743) (lf 3440927) (lf 14966595743) (lf 14966595743)) (node (lf 106115288719513) (lf 123156577386536) (lf 106115288719513) (lf 106115288719513)) (lf 100949364644900102929465414) (lf 57731273269289))) (node (node (node (lf 6198790635083801870468) (lf 131407411994831) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8486322021408760414342) (lf 3473751) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 140200686117051) (lf 138554572243056) (lf 140200686117051) (lf 140200686117051)) (lf 136904298930391)) (node (node (lf 10537345173) (lf 2089087) (lf 10537345173) (lf 10537345173)) (node (lf 11611234469) (lf 10201636888) (lf 11611234469) (lf 11611234469)) (lf 112713432342723) (lf 69825498701911)) (node (node (lf 87421711769747) (lf 3162371) (lf 87421711769747) (lf 87421711769747)) (node (lf 12685090981) (lf 11274616849) (lf 12685090981) (lf 12685090981)) (lf 1663051) (lf 9445746397716005191840)) (node (node (lf 87045020344130017658339344) (lf 3309863) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1531963) (lf 136351656640566) (lf 1531963) (lf 1531963)) (lf 62128917192783) (lf 16175145161))) (node (node (node (lf 1417349) (lf 70926084202577) (lf 1417349) (lf 1417349)) (node (lf 101716705222823) (lf 3539297) (lf 101716705222823) (lf 101716705222823)) (lf 9371810785588751483038) (lf 1794139)) (node (node (lf 100615582834835) (lf 140203706269886) (lf 100615582834835) (lf 100615582834835)) (node (lf 11879702699) (lf 15033475168) (lf 11879702699) (lf 11879702699)) (lf 56630151012419) (lf 123710025195679)) (node (node (lf 1946378261) (lf 3195149) (lf 1946378261) (lf 1946378261)) (node (lf 1396146674501730326) (lf 15435874321) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 981897982156300482) (lf 15637979301)) (node (node (lf 2885984291) (lf 3309873) (lf 2885984291) (lf 2885984291)) (node (lf 855787295844221082) (lf 119859653066816) (lf 855787295844221082) (lf 855787295844221082)) (lf 8855378520966094717072) (lf 131407411962059)))) (node (node (node (node (lf 1335431) (lf 62129856929895) (lf 1335431) (lf 1335431)) (node (lf 1351843) (lf 3547567) (lf 1351843) (lf 1351843)) (node (lf 12953559213) (lf 128657222615126) (lf 12953559213) (lf 12953559213)) (lf 1540279456911376406)) (node (node (lf 1187857) (lf 1024121) (lf 1187857) (lf 1187857)) (node (lf 10994520702001000833058) (lf 3506545) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 141300197744825) (lf 68725718605901)) (node (node (lf 84626873552489231146975240) (lf 70926620958785) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 91882494582086001678942224) (lf 12214255623) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 8486466157489704943750) (lf 53332690051105)) (node (node (lf 2214846491) (lf 3277079) (lf 2214846491) (lf 2214846491)) (node (lf 31339772715033) (lf 126454038577176) (lf 31339772715033) (lf 31339772715033)) (lf 990906280989769924) (lf 131407143297191))) (node (node (node (lf 73735) (lf 110621361578709332567638062) (lf 73735) (lf 73735)) (node (lf 96218610196643) (lf 3260747) (lf 96218610196643) (lf 96218610196643)) (node (lf 69823350956079) (lf 138553498501216) (lf 69823350956079) (lf 69823350956079)) (lf 66526426882121)) (node (node (lf 10403111059) (lf 1056893) (lf 10403111059) (lf 10403111059)) (node (lf 1053944579064422562) (lf 3441023) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 4765294659) (lf 15101304989)) (node (node (lf 7969714099905612644488) (lf 141304224686273) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1466531) (lf 15704342535) (lf 1466531) (lf 1466531)) (lf 128106595147913) (lf 141302345490649)) (node (node (lf 12819095703) (lf 3277089) (lf 12819095703) (lf 12819095703)) (node (lf 136901614297241) (lf 136350717116456) (lf 136901614297241) (lf 136901614297241)) (lf 16040730831) (lf 66527500509225))) (node (node (node (lf 368657) (lf 140203773452495) (lf 368657) (lf 368657)) (node (lf 57727649128487) (lf 3391835) (lf 57727649128487) (lf 57727649128487)) (node (lf 140200686117039) (lf 139654889193596) (lf 140200686117039) (lf 140200686117039)) (lf 136903762043033)) (node (node (lf 1237015) (lf 1720445434923302974) (lf 1237015) (lf 1237015)) (node (lf 12684992677) (lf 12214902838) (lf 12684992677) (lf 12684992677)) (lf 13758931139) (lf 52232909938767)) (node (node (lf 120407060603027) (lf 3227907) (lf 120407060603027) (lf 120407060603027)) (node (lf 103366442500260) (lf 12482723857) (lf 103366442500260) (lf 103366442500260)) (lf 12175328513094859710530) (lf 1892579)) (node (node (lf 123705863954585) (lf 3457321) (lf 123705863954585) (lf 123705863954585)) (node (lf 1414164371881811994) (lf 109963645616186) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 101553310987325458780586000) (lf 15638012073))) (node (node (node (lf 918828892453732484) (lf 62129454063665) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128104984289445) (lf 3457383) (lf 128104984289445) (lf 128104984289445)) (lf 35738356228129) (lf 1558297154291458122)) (node (node (lf 118209782161559) (lf 70927023841377) (lf 118209782161559) (lf 118209782161559)) (node (lf 11745452199) (lf 15704563818) (lf 11745452199) (lf 11745452199)) (lf 98531217821732469624815622) (lf 140202833862863)) (node (node (lf 4093911069) (lf 3326221) (lf 4093911069) (lf 4093911069)) (node (lf 105015777091751) (lf 16107044881) (lf 105015777091751) (lf 105015777091751)) (lf 1053962173398212802) (lf 15168209060)) (node (node (lf 11476967587) (lf 3473719) (lf 11476967587) (lf 11476967587)) (node (lf 1548349) (lf 131954281152576) (lf 1548349) (lf 1548349)) (lf 14832836805) (lf 130857656139978)))) (node (node (node (node (lf 1597603) (lf 69826572574823) (lf 1597603) (lf 1597603)) (node (lf 1417381) (lf 3162439) (lf 1417381) (lf 1417381)) (node (lf 139101174472861) (lf 139652339056726) (lf 139101174472861) (lf 139101174472861)) (lf 122610110881943)) (node (node (lf 663569) (lf 8120901689) (lf 663569) (lf 663569)) (node (lf 129204361732267) (lf 3408249) (lf 129204361732267) (lf 129204361732267)) (lf 106115557171377) (lf 12839492374438441746460)) (node (node (lf 84628054252200188107194376) (lf 141304359002337) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 132503030849705) (lf 12885426183) (lf 132503030849705) (lf 132503030849705)) (lf 44535120453641) (lf 53332287299617)) (node (node (lf 2080595991) (lf 3424537) (lf 2080595991) (lf 2080595991)) (node (lf 66524816023593) (lf 138548666662936) (lf 66524816023593) (lf 66524816023593)) (lf 6376005711) (lf 1071984270166769830))) (node (node (node (lf 1122439) (lf 132507192090831) (lf 1122439) (lf 1122439)) (node (lf 127005338443943) (lf 3490127) (lf 127005338443943) (lf 127005338443943)) (node (lf 69823216705591) (lf 136354877866086) (lf 69823216705591) (lf 69823216705591)) (lf 53332287234073)) (node (node (lf 1220629) (lf 8389369917) (lf 1220629) (lf 1220629)) (node (lf 4094009387) (lf 57349) (lf 4094009387) (lf 4094009387)) (lf 13624713411) (lf 16980353181)) (node (node (lf 7969822190145161560200) (lf 141303956119745) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12282388627) (lf 16643981319) (lf 12282388627) (lf 12282388627)) (lf 119310502109321) (lf 141302345474265)) (node (node (lf 1318945) (lf 3178789) (lf 1318945) (lf 1318945)) (node (lf 12416524441) (lf 105565330604086) (lf 12416524441) (lf 12416524441)) (lf 14966972615) (lf 15638257833))) (node (node (node (lf 630789) (lf 9372026984762097385646) (lf 630789) (lf 630789)) (node (lf 89464347826477860678582308) (lf 3318163) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 140200551866551) (lf 16711885001)) (node (node (lf 47830836387863) (lf 141304358887647) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228259887) (lf 12885991488) (lf 4228259887) (lf 4228259887)) (lf 1646789) (lf 69825364451359)) (node (node (lf 120409073901723) (lf 3416479) (lf 120409073901723) (lf 120409073901723)) (node (lf 103366442385556) (lf 13422362641) (lf 103366442385556) (lf 103366442385556)) (lf 129206509478091) (lf 15772475619)) (node (node (lf 123708011454617) (lf 3195179) (lf 123708011454617) (lf 123708011454617)) (node (lf 105016045559979) (lf 126456320278586) (lf 105016045559979) (lf 105016045559979)) (lf 123709085573321) (lf 136904835670185))) (node (node (node (lf 647215) (lf 132507191877809) (lf 647215) (lf 647215)) (node (lf 128105521225897) (lf 3178861) (lf 128105521225897) (lf 128105521225897)) (lf 70922862469153) (lf 122610379350219)) (node (node (lf 118209782210711) (lf 70927023808577) (lf 118209782210711) (lf 118209782210711)) (node (lf 16040452263) (lf 16644087928) (lf 16040452263) (lf 16040452263)) (lf 127007083520195) (lf 122610245099679)) (node (node (lf 10805813403) (lf 3260687) (lf 10805813403) (lf 10805813403)) (node (lf 105015642841239) (lf 16912449553) (lf 105015642841239) (lf 105015642841239)) (lf 630859) (lf 61029942616103)) (node (node (lf 12013854883) (lf 3391803) (lf 12013854883) (lf 12013854883)) (node (lf 68723839311917) (lf 117661166649416) (lf 68723839311917) (lf 68723839311917)) (lf 14765719748) (lf 1071985919098699946))))) (node (node (node (node (node (lf 286725) (lf 8389484589) (lf 286725) (lf 286725)) (node (lf 1351717) (lf 3350935) (lf 1351717) (lf 1351717)) (node (lf 106115557187741) (lf 131954818023496) (lf 106115557187741) (lf 106115557187741)) (lf 1761367)) (node (node (lf 1302663) (lf 1153054011731804336) (lf 1302663) (lf 1302663)) (node (lf 8560118009301034123400) (lf 3309935) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 96718788228421268019740704) (lf 999920078253801626)) (node (node (lf 7896026205551422750854) (lf 70926889590881) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 62125695688745) (lf 1187847) (lf 62125695688745) (lf 62125695688745)) (lf 127007486173379) (lf 9371954918371161194702)) (node (node (lf 12684894365) (lf 3178773) (lf 12684894365) (lf 12684894365)) (node (lf 828762948696850582) (lf 100065759117336) (lf 828762948696850582) (lf 828762948696850582)) (lf 761933) (lf 13208364209916567142438))) (node (node (node (lf 303109) (lf 69826438324327) (lf 303109) (lf 303109)) (node (lf 30239724216359) (lf 3408201) (lf 30239724216359) (lf 30239724216359)) (node (lf 35738356244535) (lf 136354072559706) (lf 35738356244535) (lf 35738356244535)) (lf 118761685827734)) (node (node (lf 1204243) (lf 136904835801273) (lf 1204243) (lf 1204243)) (node (lf 129204361715875) (lf 3539321) (lf 129204361715875) (lf 129204361715875)) (lf 7121298999747529801888) (lf 14832853197)) (node (node (lf 119309428007063) (lf 141304358904033) (lf 119309428007063) (lf 119309428007063)) (node (lf 132504104607913) (lf 14362402902) (lf 132504104607913) (lf 132504104607913)) (lf 99135754527527676485877768) (lf 106390194929471083827036192)) (node (node (lf 10805829787) (lf 3195163) (lf 10805829787) (lf 10805829787)) (node (lf 12416639129) (lf 109962437656616) (lf 12416639129) (lf 12416639129)) (lf 6375989319) (lf 62129454243881))) (node (node (node (lf 40134926082057) (lf 140203907735759) (lf 40134926082057) (lf 40134926082057)) (node (lf 127005875364007) (lf 3359063) (lf 127005875364007) (lf 127005875364007)) (node (lf 106115691405495) (lf 138554169589866) (lf 106115691405495) (lf 106115691405495)) (lf 16711885015)) (node (node (lf 10537312403) (lf 140754468700348) (lf 10537312403) (lf 10537312403)) (node (lf 368677) (lf 1187845) (lf 368677) (lf 368677)) (lf 1017924579749298371) (lf 69825498701915)) (node (node (lf 50031738707987) (lf 9482770506746634698944) (lf 50031738707987) (lf 50031738707987)) (node (lf 12685041829) (lf 17046757502) (lf 12685041829) (lf 12685041829)) (lf 8560262138234951729288) (lf 123709622460577)) (node (node (lf 53328528777241) (lf 3211559) (lf 53328528777241) (lf 53328528777241)) (node (lf 136902151184537) (lf 126456051843126) (lf 136902151184537) (lf 136902151184537)) (lf 53331750412365) (lf 136904835915945))) (node (node (node (lf 1417361) (lf 7584210993) (lf 1417361) (lf 1417361)) (node (lf 97318121824421) (lf 3473761) (lf 97318121824421) (lf 97318121824421)) (lf 7084410014100092207262) (lf 136904298930329)) (node (node (lf 84022336846697872777953286) (lf 140754603065534) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 7449468967) (lf 14630469637) (lf 7449468967) (lf 7449468967)) (lf 47834058006599) (lf 123710025195735)) (node (node (lf 981886983818403986) (lf 3383707) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 11437260579666835849238) (lf 14630920282) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 129206509461699) (lf 15638225093)) (node (node (lf 8265006124671490523280) (lf 3178801) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 105015911211163) (lf 139650460008506) (lf 105015911211163) (lf 105015911211163)) (lf 132506252353741) (lf 7181262891)))) (node (node (node (node (lf 1335429) (lf 1639378441197944876) (lf 1335429) (lf 1335429)) (node (lf 11342749859) (lf 3473729) (lf 11342749859) (lf 11342749859)) (node (lf 16980091067) (lf 119861129461846) (lf 16980091067) (lf 16980091067)) (lf 1540282755513507910)) (node (node (lf 1695903) (lf 1153054011328954544) (lf 1695903) (lf 1695903)) (node (lf 58827831877675) (lf 3441009) (lf 58827831877675) (lf 58827831877675)) (lf 141300197744829) (lf 53332555817037)) (node (node (lf 48930482233367) (lf 70926889394241) (lf 48930482233367) (lf 48930482233367)) (node (lf 62126769446957) (lf 10201653272) (lf 62126769446957) (lf 62126769446957)) (lf 8486430125394151096454) (lf 9371954918370892693662)) (node (node (lf 14832607389) (lf 3162391) (lf 14832607389) (lf 14832607389)) (node (lf 35737953558569) (lf 117657945423896) (lf 35737953558569) (lf 35737953558569)) (lf 14027432133) (lf 131407277777095))) (node (node (node (lf 1351813) (lf 69826438324271) (lf 1351813) (lf 1351813)) (node (lf 56628540203047) (lf 3539273) (lf 56628540203047) (lf 56628540203047)) (node (lf 35738356211759) (lf 128657893703776) (lf 35738356211759) (lf 35738356211759)) (lf 53332287348809)) (node (node (lf 10134659219) (lf 136904768684216) (lf 10134659219) (lf 10134659219)) (node (lf 1053937981860438178) (lf 3359103) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 9445602264933327044768) (lf 139103053766813)) (node (node (lf 101715094446217) (lf 141304224751841) (lf 101715094446217) (lf 101715094446217)) (node (lf 8855301943827497287824) (lf 15033491552) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 128106595147973) (lf 141302345490653)) (node (node (lf 10671579287) (lf 3522847) (lf 10671579287) (lf 10671579287)) (node (lf 136902151184567) (lf 126455112319016) (lf 136902151184567) (lf 136902151184567)) (lf 14027448523) (lf 66528037642313))) (node (node (node (lf 7379382255801213173892) (lf 131407411994799) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8486322024707362447494) (lf 3490135) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 106115691372719) (lf 139654083887216) (lf 106115691372719) (lf 106115691372719)) (lf 123709622509721)) (node (node (lf 10537345173) (lf 69826438225983) (lf 10537345173) (lf 10537345173)) (node (lf 12684992683) (lf 11274616837) (lf 12684992683) (lf 12684992683)) (lf 13490495683) (lf 53332690001951)) (node (node (lf 102815008792731) (lf 3187075) (lf 102815008792731) (lf 102815008792731)) (node (lf 12685090965) (lf 11275477032) (lf 12685090965) (lf 12685090965)) (lf 58829979623499) (lf 9445746397716005126304)) (node (node (lf 87046200935750735069642768) (lf 3375401) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 34638710399003) (lf 138550679928886) (lf 34638710399003) (lf 34638710399003)) (lf 53331750395977) (lf 16175145129))) (node (node (node (lf 1417373) (lf 62129856716849) (lf 1417373) (lf 1417373)) (node (lf 128104984289447) (lf 3359079) (lf 128104984289447) (lf 128104984289447)) (lf 9371810785588483047582) (lf 52233044189259)) (node (node (lf 118207768879251) (lf 2105473) (lf 118207768879251) (lf 118207768879251)) (node (lf 11879702695) (lf 15435874309) (lf 11879702695) (lf 11879702695)) (lf 56630687883331) (lf 123710025162959)) (node (node (lf 4093878299) (lf 3244301) (lf 4093878299) (lf 4093878299)) (node (lf 11437260579666835849238) (lf 15436226662) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 1053955576194228418) (lf 15571108036)) (node (node (lf 2886000675) (lf 3359031) (lf 2886000675) (lf 2886000675)) (node (lf 855787295844155546) (lf 123158187999296) (lf 855787295844155546) (lf 855787295844155546)) (lf 8855446076609906966672) (lf 131407411962027)))) (node (node (node (node (lf 1597575) (lf 69826572574827) (lf 1597575) (lf 1597575)) (node (lf 11611218085) (lf 3178821) (lf 11611218085) (lf 11611218085)) (node (lf 12953559197) (lf 131955757547606) (lf 12953559197) (lf 12953559197)) (lf 12617996333166656798742)) (node (node (lf 139273) (lf 2039929) (lf 139273) (lf 139273)) (node (lf 10994736874783114616866) (lf 3539313) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 106115691323553) (lf 68725718605853)) (node (node (lf 84628054252200188107210772) (lf 70926084087873) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 91882494649641645491191824) (lf 12214919222) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 1646665) (lf 53332689952801)) (node (node (lf 2214846487) (lf 3326231) (lf 2214846487) (lf 2214846487)) (node (lf 66524279136297) (lf 128653061865496) (lf 66524279136297) (lf 66524279136297)) (lf 1695823) (lf 1071984270166999238))) (node (node (node (lf 188423) (lf 110621361574202983892762670) (lf 188423) (lf 188423)) (node (lf 100616656707747) (lf 3342667) (lf 100616656707747) (lf 100616656707747)) (node (lf 69823350956063) (lf 139653010145376) (lf 69823350956063) (lf 69823350956063)) (lf 48934106505241)) (node (node (lf 12013723795) (lf 1024093) (lf 12013723795) (lf 12013723795)) (node (lf 1417261) (lf 3473791) (lf 1417261) (lf 1417261)) (lf 5033730115) (lf 139103322218701)) (node (node (lf 7969822190145161576596) (lf 141304224555201) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1466515) (lf 15704580202) (lf 1466515) (lf 1466515)) (lf 119311039013061) (lf 123710025179297)) (node (node (lf 14966579351) (lf 3359011) (lf 14966579351) (lf 14966579351)) (node (lf 12953526441) (lf 138549740404776) (lf 12953526441) (lf 12953526441)) (lf 13893198023) (lf 16175145191))) (node (node (node (lf 630801) (lf 140203773452463) (lf 630801) (lf 630801)) (node (lf 31338833174537) (lf 3440987) (lf 31338833174537) (lf 31338833174537)) (lf 140200686117023) (lf 15101272265)) (node (node (lf 30238247673875) (lf 14093889002892771967038) (lf 30238247673875) (lf 30238247673875)) (node (lf 846773498580123812) (lf 12482723845) (lf 846773498580123812) (lf 846773498580123812)) (lf 1614019) (lf 69825364451415)) (node (node (lf 120409073885339) (lf 3252619) (lf 120409073885339) (lf 120409073885339)) (node (lf 103366442500244) (lf 12483436602) (lf 103366442500244) (lf 103366442500244)) (lf 12175328519691929477186) (lf 1925347)) (node (node (lf 123708011454623) (lf 3506473) (lf 123708011454623) (lf 123708011454623)) (node (lf 11584834534455803985946) (lf 117660227125306) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 101553901283135817486237712) (lf 136905372803273))) (node (node (node (lf 253969) (lf 111225898279995991730552880) (lf 253969) (lf 253969)) (node (lf 101716168319113) (lf 3506535) (lf 101716168319113) (lf 101716168319113)) (lf 35738356162593) (lf 1558297154291458074)) (node (node (lf 100615985488019) (lf 70927023841345) (lf 100615985488019) (lf 100615985488019)) (node (lf 12819226795) (lf 16107044869) (lf 12819226795) (lf 12819226795)) (lf 98531217821735768159698950) (lf 140202833862815)) (node (node (lf 6241394717) (lf 3162383) (lf 6241394717) (lf 6241394717)) (node (lf 105015777091735) (lf 16107315312) (lf 105015777091735) (lf 105015777091735)) (lf 1679437) (lf 15570862244)) (node (node (lf 12013838499) (lf 3506487) (lf 12013838499) (lf 12013838499)) (node (lf 35738222026797) (lf 136352327729216) (lf 35738222026797) (lf 35738222026797)) (lf 14832836757) (lf 130857656139946)))) (node (node (node (node (lf 873787397950718084) (lf 62129856897103) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1368103) (lf 3227975) (lf 1368103) (lf 1368103)) (node (lf 16980091053) (lf 123159932829786) (lf 16980091053) (lf 16980091053)) (lf 119311441649815)) (node (node (lf 1187977) (lf 13872528070709319761976) (lf 1187977) (lf 1187977)) (node (lf 102815948431523) (lf 3424633) (lf 102815948431523) (lf 102815948431523)) (lf 141300197728441) (lf 15101305051)) (node (node (lf 88520954929301) (lf 141304359002305) (lf 88520954929301) (lf 88520954929301)) (node (lf 132504104607919) (lf 12886007872) (lf 132504104607919) (lf 132504104607919)) (lf 99135754527527676485877828) (lf 70925010214945)) (node (node (lf 4228112407) (lf 3473689) (lf 4228112407) (lf 4228112407)) (node (lf 66524816023577) (lf 139648178307096) (lf 66524816023577) (lf 66524816023577)) (lf 7449747535) (lf 1071983720075411622))) (node (node (node (lf 1237127) (lf 132507192090799) (lf 1237127) (lf 1237127)) (node (lf 127005875314855) (lf 3178833) (lf 127005875314855) (lf 127005875314855)) (node (lf 69823216705583) (lf 138553901154406) (lf 69823216705583) (lf 69823216705583)) (lf 66526963769369)) (node (node (lf 1243008891726479364) (lf 141304224522429) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 368683) (lf 1105925) (lf 368683) (lf 368683)) (lf 15235326147) (lf 9298167940976811278492)) (node (node (lf 1269787) (lf 141303419248833) (lf 1269787) (lf 1269787)) (node (lf 12550824099) (lf 16644104312) (lf 12550824099) (lf 12550824099)) (lf 128107668971721) (lf 123709890961569)) (node (node (lf 35736342749209) (lf 3195173) (lf 35736342749209) (lf 35736342749209)) (node (lf 16711622825) (lf 109963377180726) (lf 16711622825) (lf 16711622825)) (lf 16040714439) (lf 136905372803303))) (node (node (node (lf 368669) (lf 9372022478413690945710) (lf 368669) (lf 368669)) (node (lf 89464347790445215167578120) (lf 3342687) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 140200551866543) (lf 14564270233)) (node (node (lf 47832447000599) (lf 141304358887615) (lf 47832447000599) (lf 47832447000599)) (node (lf 7449485359) (lf 13422362629) (lf 7449485359) (lf 7449485359)) (lf 1679557) (lf 69825364418639)) (node (node (lf 120409073868947) (lf 3449251) (lf 120409073868947) (lf 120409073868947)) (node (lf 1499191) (lf 13422960712) (lf 1499191) (lf 1499191)) (lf 120410282221763) (lf 15504007363)) (node (node (lf 7084274890716363292816) (lf 3260715) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 105016045559963) (lf 128655343566906) (lf 105016045559963) (lf 105016045559963)) (lf 132505178595529) (lf 9150666052579047833768))) (node (node (node (lf 9961593105864873607174) (lf 141303419314385) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 6789194545579406164104) (lf 3244397) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 96716463925156082222497824) (lf 122610379350171)) (node (node (lf 6715326495144419672198) (lf 70927023743073) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16040583343) (lf 16912449541) (lf 16040583343) (lf 16040583343)) (lf 118211393167559) (lf 140202699612367)) (node (node (lf 10537361557) (lf 3293455) (lf 10537361557) (lf 10537361557)) (node (lf 105015642742935) (lf 16912621692) (lf 105015642742935) (lf 105015642742935)) (lf 5436448837) (lf 61029808136231)) (node (node (lf 15235080355) (lf 3440955) (lf 15235080355) (lf 15235080355)) (node (lf 68723839311901) (lf 119860189937736) (lf 68723839311901) (lf 68723839311901)) (lf 14765719700) (lf 8389533803))))) (node (node (node (node (node (lf 548869) (lf 8389533773) (lf 548869) (lf 548869)) (node (lf 24741763391523) (lf 3375425) (lf 24741763391523) (lf 24741763391523)) (node (lf 139101174472891) (lf 136352864600136) (lf 139101174472891) (lf 139101174472891)) (lf 52232775721031)) (node (node (lf 1433735) (lf 1085498367650955440) (lf 1433735) (lf 1433735)) (node (lf 8560118009301034107016) (lf 3342703) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 96718788228420168508112928) (lf 120960977551514)) (node (node (lf 1253401) (lf 70926889590849) (lf 1253401) (lf 1253401)) (node (lf 62126769446959) (lf 1105937) (lf 62126769446959) (lf 62126769446959)) (lf 127008023044291) (lf 8265145767599913156766)) (node (node (lf 14832378013) (lf 3195157) (lf 14832378013) (lf 14832378013)) (node (lf 855785096552431766) (lf 102264782405656) (lf 855785096552431766) (lf 855785096552431766)) (lf 14027432139) (lf 1612349146650951718))) (node (node (node (lf 565253) (lf 61030076833871) (lf 565253) (lf 565253)) (node (lf 56628003282983) (lf 3424585) (lf 56628003282983) (lf 56628003282983)) (node (lf 35738356244527) (lf 138553095848026) (lf 35738356244527) (lf 35738356244527)) (lf 999917878962077846)) (node (node (lf 1543675923) (lf 140754200363224) (lf 1543675923) (lf 1543675923)) (node (lf 129205167055019) (lf 3187075) (lf 129205167055019) (lf 129205167055019)) (lf 9445602264933595545776) (lf 16980353243)) (node (node (lf 88520954912905) (lf 141304358904001) (lf 88520954912905) (lf 88520954912905)) (node (lf 7084346957107568115856) (lf 14630469639) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 99135754527527676485861384) (lf 106390194929469984315408416)) (node (node (lf 10805829783) (lf 3277083) (lf 10805829783) (lf 10805829783)) (node (lf 16711622839) (lf 117659019165736) (lf 16711622839) (lf 16711622839)) (lf 7449731143) (lf 66527500755017))) (node (node (node (lf 79790579942186610048679940) (lf 140203907735727) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 6715398561535624495238) (lf 3408215) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 106115691405487) (lf 139653681234026) (lf 106115691405487) (lf 106115691405487)) (lf 14564384921)) (node (node (lf 10537312403) (lf 16980345020) (lf 10537312403) (lf 10537312403)) (node (lf 499757) (lf 1089553) (lf 499757) (lf 499757)) (lf 1613893) (lf 53332690034719)) (node (node (lf 10404224882845128286226) (lf 9482770504547611443392) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12685041813) (lf 10200743953) (lf 12685041813) (lf 12685041813)) (lf 8560262142083443769480) (lf 9445746397716005191888)) (node (node (lf 53330676293661) (lf 3227943) (lf 53330676293661) (lf 53330676293661)) (node (lf 136901614182553) (lf 128655075131446) (lf 136901614182553) (lf 136901614182553)) (lf 53331750412361) (lf 128108608430249))) (node (node (node (lf 1679505) (lf 62129856913489) (lf 1679505) (lf 1679505)) (node (lf 101716168335525) (lf 3490145) (lf 101716168335525) (lf 101716168335525)) (lf 9371810785588751548590) (lf 136903761928345)) (node (node (lf 84023517546408279781031942) (lf 140754602934462) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 7449600047) (lf 14630821978) (lf 7449600047) (lf 7449600047)) (lf 56630151028807) (lf 123710025195727)) (node (node (lf 1286173) (lf 3227913) (lf 1286173) (lf 1286173)) (node (lf 1396149973103861798) (lf 15033171985) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 129207314800843) (lf 15638225061)) (node (node (lf 1335331) (lf 3211569) (lf 1335331) (lf 1335331)) (node (lf 102816351084699) (lf 109964048269376) (lf 102816351084699) (lf 102816351084699)) (lf 132506252353737) (lf 61030076604459)))) (node (node (node (node (lf 1597573) (lf 1639378441600598060) (lf 1597573) (lf 1597573)) (node (lf 11611185315) (lf 3506497) (lf 11611185315) (lf 11611185315)) (node (lf 139100906021037) (lf 123159664394326) (lf 139100906021037) (lf 139100906021037)) (lf 12617996333166656798742)) (node (node (lf 1695919) (lf 1859763) (lf 1695919) (lf 1695919)) (node (lf 58827831894059) (lf 3457393) (lf 58827831894059) (lf 58827831894059)) (lf 106115691389105) (lf 68725987057755)) (node (node (lf 48929945346057) (lf 70926621089889) (lf 48929945346057) (lf 48929945346057)) (node (lf 62126769446953) (lf 11274616839) (lf 62126769446953) (lf 62126769446953)) (lf 8486466154191170060422) (lf 9371950412022486253726)) (node (node (lf 8117414157133615939732) (lf 3211543) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 35737953558553) (lf 119856968712216) (lf 35737953558553) (lf 35737953558553)) (lf 14832771277) (lf 131407277777063))) (node (node (node (lf 1613957) (lf 69826438291535) (lf 1613957) (lf 1613957)) (node (lf 88859811084653856798556166) (lf 3162443) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 35738356211743) (lf 131956428636256) (lf 35738356211743) (lf 35738356211743)) (lf 66526963769431)) (node (node (lf 10403094675) (lf 1153058409375531192) (lf 10403094675) (lf 10403094675)) (node (lf 1053944579064430763) (lf 3383707) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 9445602263833815416992) (lf 15101305037)) (node (node (lf 119309428007061) (lf 141304224751809) (lf 119309428007061) (lf 119309428007061)) (node (lf 1499315) (lf 15435874311) (lf 1499315) (lf 1499315)) (lf 128107132035271) (lf 123710025212065)) (node (node (lf 12819095707) (lf 3178785) (lf 12819095707) (lf 12819095707)) (node (lf 101717107875993) (lf 128654135607336) (lf 101717107875993) (lf 101717107875993)) (lf 14027448519) (lf 66528037642281))) (node (node (node (lf 7379454313395251101828) (lf 140203773485263) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8486322024707295297670) (lf 3539287) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 106115691372703) (lf 138555109113976) (lf 106115691372703) (lf 106115691372703)) (lf 136903762043081)) (node (node (lf 1253525) (lf 1720445434923434078) (lf 1253525) (lf 1253525)) (node (lf 11879686309) (lf 11275378728) (lf 11879686309) (lf 11879686309)) (lf 13490495683) (lf 69825498701903)) (node (node (lf 120407194837147) (lf 3195139) (lf 120407194837147) (lf 120407194837147)) (node (lf 12416491669) (lf 12214255633) (lf 12416491669) (lf 12416491669)) (lf 58829979639883) (lf 9445746397715736690848)) (node (node (lf 87046201075363972919820304) (lf 3408169) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 34638576050203) (lf 139650191573046) (lf 34638576050203) (lf 34638576050203)) (lf 62128917192781) (lf 16712016073))) (node (node (node (lf 1679517) (lf 8657969201) (lf 1679517) (lf 1679517)) (node (lf 128105521160359) (lf 3408231) (lf 128105521160359) (lf 128105521160359)) (lf 9371806279240076607646) (lf 51133398212635)) (node (node (lf 100615985504407) (lf 70927023841401) (lf 100615985504407) (lf 100615985504407)) (node (lf 12819243183) (lf 15436128358) (lf 12819243183) (lf 12819243183)) (lf 56630687948871) (lf 140202833862871)) (node (node (lf 6241361947) (lf 3260685) (lf 6241361947) (lf 6241361947)) (node (lf 1396149973036613654) (lf 15704342545) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 1053962173398221003) (lf 15571108004)) (node (node (lf 1306066984232058915) (lf 3408183) (lf 1306066984232058915) (lf 1306066984232058915)) (node (lf 846779546229620890) (lf 126456722931776) (lf 846779546229620890) (lf 846779546229620890)) (lf 8855446076609906933904) (lf 131407411765419)))) (node (node (node (node (lf 1335443) (lf 62129856929871) (lf 1335443) (lf 1335443)) (node (lf 11611218085) (lf 3227973) (lf 11611218085) (lf 11611218085)) (node (lf 16980123837) (lf 136353804124246) (lf 16980123837) (lf 16980123837)) (lf 1540282755446259734)) (node (node (lf 270353) (lf 8658034777) (lf 270353) (lf 270353)) (node (lf 96218878664867) (lf 3252619) (lf 96218878664867) (lf 96218878664867)) (lf 141300197744817) (lf 68725987057741)) (node (node (lf 84628054252196339615170568) (lf 141304359002361) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 132503030849709) (lf 12482723847) (lf 132503030849709) (lf 132503030849709)) (lf 48933703852103) (lf 70925010329633)) (node (node (lf 4228128799) (lf 3375385) (lf 4228128799) (lf 4228128799)) (node (lf 66524279136281) (lf 131951596797976) (lf 66524279136281) (lf 66524279136281)) (lf 5436465227) (lf 1071984270166999206))) (node (node (node (lf 319495) (lf 132507192090855) (lf 319495) (lf 319495)) (node (lf 127004935774371) (lf 3359055) (lf 127004935774371) (lf 127004935774371)) (node (lf 34638576148527) (lf 128658296356966) (lf 34638576148527) (lf 34638576148527)) (lf 66526426882073)) (node (node (lf 12013756563) (lf 1024061) (lf 12013756563) (lf 12013756563)) (node (lf 3288703019) (lf 3506559) (lf 3288703019) (lf 3288703019)) (lf 5033746499) (lf 139103322218653)) (node (node (lf 7969822186296669536392) (lf 141303956250849) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12550856883) (lf 16107044871) (lf 12550856883) (lf 12550856883)) (lf 128107132035269) (lf 123710025113761)) (node (node (lf 14966841503) (lf 3391779) (lf 14966841503) (lf 14966841503)) (node (lf 12953526425) (lf 139649252048936) (lf 12953526425) (lf 12953526425)) (lf 14966972619) (lf 16712016103))) (node (node (node (lf 237573) (lf 8855513644349823500462) (lf 237573) (lf 237573)) (node (lf 57727649128457) (lf 3539291) (lf 57727649128457) (lf 57727649128457)) (lf 105015911309487) (lf 16711950553)) (node (node (lf 47830433718291) (lf 14093889002892771967038) (lf 47830433718291) (lf 47830433718291)) (node (lf 1433647) (lf 12483338298) (lf 1433647) (lf 1433647)) (lf 13758963909) (lf 52232909938719)) (node (node (lf 102815008776339) (lf 3285391) (lf 102815008776339) (lf 102815008776339)) (node (lf 101167016476820) (lf 12885426193) (lf 101167016476820) (lf 101167016476820)) (lf 113813212455107) (lf 1859779)) (node (node (lf 106113677893785) (lf 3522857) (lf 106113677893785) (lf 106113677893785)) (node (lf 1414163272302936090) (lf 119859250413626) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 101553901350691461298487312) (lf 136905372803241))) (node (node (node (lf 385041) (lf 141303419363561) (lf 385041) (lf 385041)) (node (lf 128105521160357) (lf 3539303) (lf 128105521160357) (lf 128105521160357)) (lf 70922862583841) (lf 1558296054712582170)) (node (node (lf 118208171532435) (lf 70927023808625) (lf 118208171532435) (lf 118208171532435)) (node (lf 16040452267) (lf 16107217008) (lf 16040452267) (lf 16040452267)) (lf 113812943986883) (lf 122610245099727)) (node (node (lf 4093878293) (lf 3211535) (lf 4093878293) (lf 4093878293)) (node (lf 101717107859607) (lf 16643981329) (lf 101717107859607) (lf 101717107859607)) (lf 5436448843) (lf 1892455)) (node (node (lf 15235063971) (lf 3522871) (lf 15235063971) (lf 15235063971)) (node (lf 35738222026781) (lf 138551351017536) (lf 35738222026781) (lf 35738222026781)) (lf 14564237461) (lf 130857655943338)))) (node (node (node (node (lf 1089541) (lf 62129856897071) (lf 1089541) (lf 1089541)) (node (lf 25841275035683) (lf 3260743) (lf 25841275035683) (lf 25841275035683)) (node (lf 16980091037) (lf 126458467762266) (lf 16980091037) (lf 16980091037)) (lf 122609976533143)) (node (node (lf 1319057) (lf 141303956185305) (lf 1319057) (lf 1319057)) (node (lf 129204227498147) (lf 3449251) (lf 129204227498147) (lf 129204227498147)) (lf 141300197728433) (lf 123709890977997)) (node (node (lf 101715094462613) (lf 141304358969585) (lf 101715094462613) (lf 101715094462613)) (node (lf 106114751766697) (lf 13422362631) (lf 106114751766697) (lf 106114751766697)) (lf 99135164195684672269221896) (lf 106390194929471084095537232)) (node (node (lf 6375596055) (lf 3490073) (lf 6375596055) (lf 6375596055)) (node (lf 66524279021593) (lf 100066832859176) (lf 66524279021593) (lf 66524279021593)) (lf 5302214727) (lf 1908841))) (node (node (node (lf 1368199) (lf 140203907735783) (lf 1368199) (lf 1368199)) (node (lf 100617059360931) (lf 3211601) (lf 100617059360931) (lf 100617059360931)) (node (lf 69823216705567) (lf 139653412798566) (lf 69823216705567) (lf 69823216705567)) (lf 66526426767385)) (node (node (lf 86321931657363) (lf 17181941980) (lf 86321931657363) (lf 86321931657363)) (node (lf 3288703013) (lf 1089543) (lf 3288703013) (lf 3288703013)) (lf 13624729795) (lf 1826911)) (node (node (lf 32437673631771) (lf 9482770506747171700960) (lf 32437673631771) (lf 32437673631771)) (node (lf 12550824083) (lf 16912449543) (lf 12550824083) (lf 12550824083)) (lf 8560262142083443769540) (lf 141302345474257)) (node (node (lf 53328528793625) (lf 3227941) (lf 53328528793625) (lf 53328528793625)) (node (lf 16711622809) (lf 117659958689846) (lf 16711622809) (lf 16711622809)) (lf 16040845519) (lf 132506789404873))) (node (node (node (lf 630813) (lf 1974385) (lf 630813) (lf 630813)) (node (lf 89464347826474012186542088) (lf 3375457) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 140200551866527) (lf 16711884953)) (node (node (lf 47830836371475) (lf 141304358756543) (lf 47830836371475) (lf 47830836371475)) (node (lf 3154468903) (lf 13422862408) (lf 3154468903) (lf 3154468903)) (lf 1630279) (lf 69825364418591)) (node (node (lf 837756402579759250) (lf 3482023) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 34638441930775) (lf 14362001425) (lf 34638441930775) (lf 34638441930775)) (lf 129206375243971) (lf 15504007331)) (node (node (lf 8264866511433774596240) (lf 3309867) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 103916399583387) (lf 131953878499386) (lf 103916399583387) (lf 103916399583387)) (lf 132506252353743) (lf 1925227))) (node (node (node (lf 1302673) (lf 141303419314353) (lf 1302673) (lf 1302673)) (node (lf 8560118009301034123428) (lf 3309933) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 96718788228421268288241712) (lf 122610245001371)) (node (node (lf 7895918115861830975622) (lf 70927023743041) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8781505959783715651750) (lf 16912523388) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 127007486189767) (lf 140202699612319)) (node (node (lf 12684861595) (lf 3326223) (lf 12684861595) (lf 12684861595)) (node (lf 7010591510958326464662) (lf 17046683665) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 6241787981) (lf 1612349146718330950)) (node (node (lf 12013887651) (lf 3473723) (lf 12013887651) (lf 12013887651)) (node (lf 11658900734477227884572) (lf 123158724870216) (lf 11658900734477227884572) (lf 11658900734477227884572)) (lf 14497120404) (lf 7584178253))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 8389533741) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1315075282931302404) (lf 3408193) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 12685107373) (lf 138551887888456) (lf 12685107373) (lf 12685107373)) (lf 52232775720983)) (node (node (lf 1695879) (lf 1153054011731607728) (lf 1695879) (lf 1695879)) (node (lf 1400875) (lf 3375473) (lf 1400875) (lf 1400875)) (lf 106115691421881) (lf 122060489179290)) (node (node (lf 18143619768329) (lf 70926889525345) (lf 18143619768329) (lf 18143619768329)) (node (lf 35737416605737) (lf 1187975) (lf 35737416605737) (lf 35737416605737)) (lf 127008023109831) (lf 9371954918371161194654)) (node (node (lf 12684861589) (lf 3227925) (lf 12684861589) (lf 12684861589)) (node (lf 855784546461073558) (lf 105563317338136) (lf 855784546461073558) (lf 855784546461073558)) (lf 13758980293) (lf 131407277777123))) (node (node (node (lf 1122437) (lf 61030076833839) (lf 1122437) (lf 1122437)) (node (lf 56628540153895) (lf 3457353) (lf 56628540153895) (lf 56628540153895)) (node (lf 35738356244511) (lf 139652607492186) (lf 35738356244511) (lf 35738356244511)) (lf 122060220711062)) (node (node (lf 1812127763) (lf 140754200363192) (lf 1812127763) (lf 1812127763)) (node (lf 129205167022243) (lf 3219847) (lf 129205167022243) (lf 129205167022243)) (lf 9445602264933595545760) (lf 14832853149)) (node (node (lf 101715631349909) (lf 141304358772929) (lf 101715631349909) (lf 101715631349909)) (node (lf 8855234388183685070992) (lf 14630838362) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 114912455614661) (lf 123710025212121)) (node (node (lf 12819112095) (lf 3359007) (lf 12819112095) (lf 12819112095)) (node (lf 106115288719529) (lf 119858042454056) (lf 106115288719529) (lf 106115288719529)) (lf 7449862223) (lf 66527500754985))) (node (node (node (lf 110512261243017) (lf 140203773485287) (lf 110512261243017) (lf 110512261243017)) (node (lf 8486285992611741450374) (lf 3424599) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 106115691405471) (lf 136355548954736) (lf 106115691405471) (lf 106115691405471)) (lf 123709622509769)) (node (node (lf 1220755) (lf 140754468700348) (lf 1220755) (lf 1220755)) (node (lf 11879686315) (lf 1187973) (lf 11879686315) (lf 11879686315)) (lf 1459208065340948484) (lf 53332690001999)) (node (node (lf 10404368998033204142098) (lf 9482761497348356702400) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12013838485) (lf 10201735192) (lf 12013838485) (lf 12013838485)) (lf 8560262142083443753096) (lf 8302034753247350751392)) (node (node (lf 53330676293657) (lf 3260711) (lf 53330676293657) (lf 53330676293657)) (node (lf 9150449853405433495704) (lf 131953610063926) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 62127843434569) (lf 16712081641))) (node (node (node (lf 1286277) (lf 62129856913457) (lf 1286277) (lf 1286277)) (node (lf 128104447402149) (lf 3514795) (lf 128104447402149) (lf 128104447402149)) (lf 9371810785588751548574) (lf 9150593986187843141784)) (node (node (lf 87421443301523) (lf 1153061708313116862) (lf 87421443301523) (lf 87421443301523)) (node (lf 91277957943850287122169894) (lf 15033171973) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 56630687899719) (lf 140202833862875)) (node (node (lf 2214830107) (lf 3178765) (lf 2214830107) (lf 2214830107)) (node (lf 1396149973103861782) (lf 15033573472) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 129207314768067) (lf 15235326117)) (node (node (lf 2617548835) (lf 3260721) (lf 2617548835) (lf 2617548835)) (node (lf 855787295844221098) (lf 117660629778496) (lf 855787295844221098) (lf 855787295844221098)) (lf 8265082710607389065360) (lf 1630363545428901930)))) (node (node (node (node (lf 1204359) (lf 1957999) (lf 1204359) (lf 1204359)) (node (lf 11611185315) (lf 3522881) (lf 11611185315) (lf 11611185315)) (node (lf 139100906021021) (lf 126458199326806) (lf 139100906021021) (lf 139100906021021)) (lf 1540282755513507862)) (node (node (lf 927837191354318982) (lf 1851570) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 58827831861283) (lf 3482023) (lf 58827831861283) (lf 58827831861283)) (lf 106115691389089) (lf 53332555816989)) (node (node (lf 48932092846103) (lf 70926621089857) (lf 48932092846103) (lf 48932092846103)) (node (lf 91880723694654925561987088) (lf 11275395112) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 8486466157489772093574) (lf 1843297)) (node (node (lf 1302559) (lf 3227927) (lf 1302559) (lf 1302559)) (node (lf 66524816023607) (lf 123155503644696) (lf 66524816023607) (lf 66524816023607)) (lf 14832738501) (lf 128108608413863))) (node (node (node (lf 1105927) (lf 69826438291503) (lf 1105927) (lf 1105927)) (node (lf 88859811120685952352403462) (lf 3195211) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 69823350956087) (lf 136354475212896) (lf 69823350956087) (lf 69823350956087)) (lf 53332287348761)) (node (node (lf 12013707411) (lf 2072701) (lf 12013707411) (lf 12013707411)) (node (lf 1053944578930204834) (lf 3408255) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 1597507) (lf 16980386013)) (node (node (lf 6789122479188201341064) (lf 141304224686305) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1532083) (lf 15436144742) (lf 1532083) (lf 1532083)) (lf 128107668906183) (lf 123710025179345)) (node (node (lf 14966579355) (lf 3211553) (lf 14966579355) (lf 14966579355)) (node (lf 136901614297257) (lf 131952670539816) (lf 136901614297257) (lf 136901614297257)) (lf 14966989007) (lf 62129453998121))) (node (node (node (lf 237585) (lf 140203773485231) (lf 237585) (lf 237585)) (node (lf 1384489) (lf 3359067) (lf 1384489) (lf 1384489)) (node (lf 140200686117047) (lf 139654620758136) (lf 140200686117047) (lf 140200686117047)) (lf 119311441666201)) (node (node (lf 1286293) (lf 1720445434923434046) (lf 1286293) (lf 1286293)) (node (lf 12685025453) (lf 12214255621) (lf 12685025453) (lf 12685025453)) (lf 13758931139) (lf 69825498701855)) (node (node (lf 102814874558611) (lf 3219847) (lf 102814874558611) (lf 102814874558611)) (node (lf 12684927125) (lf 12215001142) (lf 12684927125) (lf 12684927125)) (lf 58829979607107) (lf 9445746396616225063072)) (node (node (lf 106113677910169) (lf 3424553) (lf 106113677910169) (lf 106113677910169)) (node (lf 1414164371881812010) (lf 105565599039546) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 62128917192777) (lf 16712016041))) (node (node (node (lf 1679533) (lf 7583965233) (lf 1679533) (lf 1679533)) (node (lf 128104447402121) (lf 3424615) (lf 128104447402121) (lf 128104447402121)) (lf 1581121) (lf 52232909840411)) (node (node (lf 118208171548823) (lf 70927023841393) (lf 118208171548823) (lf 118208171548823)) (node (lf 16040468655) (lf 15704342533) (lf 16040468655) (lf 16040468655)) (lf 98530627489893313900199942) (lf 123710025162911)) (node (node (lf 2214830101) (lf 3293453) (lf 2214830101) (lf 2214830101)) (node (lf 105015777091763) (lf 15704662122) (lf 105015777091763) (lf 105015777091763)) (lf 1053962173263995074) (lf 127558517031076)) (node (node (lf 11208532131) (lf 3424567) (lf 11208532131) (lf 11208532131)) (node (lf 855786745484361882) (lf 128655746220096) (lf 855786745484361882) (lf 855786745484361882)) (lf 8855446076609772716176) (lf 129207851638955)))) (node (node (node (node (lf 1597587) (lf 62129856929839) (lf 1597587) (lf 1597587)) (node (lf 1384613) (lf 3342661) (lf 1384613) (lf 1384613)) (node (lf 139101174472877) (lf 138552827412566) (lf 139101174472877) (lf 139101174472877)) (lf 122610110881991)) (node (node (lf 401425) (lf 8658034745) (lf 401425) (lf 401425)) (node (lf 102816082665643) (lf 3375481) (lf 102816082665643) (lf 102816082665643)) (lf 141300197744801) (lf 68725987057693)) (node (node (lf 84628054252200188107210760) (lf 141304359002353) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 106114751783081) (lf 12483354682) (lf 106114751783081) (lf 106114751783081)) (lf 57729796874311) (lf 70925010313249)) (node (node (lf 6375612447) (lf 3408153) (lf 6375612447) (lf 6375612447)) (node (lf 35737953443865) (lf 136349643374616) (lf 35737953443865) (lf 35737953443865)) (lf 5436465223) (lf 1044962122311188646))) (node (node (node (lf 581639) (lf 140203907735787) (lf 581639) (lf 581639)) (node (lf 100617059377319) (lf 3457359) (lf 100617059377319) (lf 100617059377319)) (node (lf 34638576148511) (lf 131956831289446) (lf 34638576148511) (lf 34638576148511)) (lf 66526963769417)) (node (node (lf 801725406134829203) (lf 8389369917) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 3020251173) (lf 3539327) (lf 3020251173) (lf 3020251173)) (lf 13356277955) (lf 16980353229)) (node (node (lf 7969822190145161576584) (lf 141303956250817) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12282388643) (lf 16107233392) (lf 12282388643) (lf 12282388643)) (lf 128107668906181) (lf 123709890961617)) (node (node (lf 8191210140627843104918) (lf 3522851) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 16711688377) (lf 102266795671606) (lf 16711688377) (lf 16711688377)) (lf 16040714443) (lf 15638257865))) (node (node (node (lf 368645) (lf 9372026984762365821102) (lf 368645) (lf 368645)) (node (lf 89462576903014139050622984) (lf 3178845) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 105015911309471) (lf 15101272217)) (node (node (lf 30238650343447) (lf 1720444884026638398) (lf 30238650343447) (lf 30238650343447)) (node (lf 3288719399) (lf 12885426181) (lf 3288719399) (lf 3288719399)) (lf 13758963909) (lf 69825364451407)) (node (node (lf 120407194820755) (lf 3350935) (lf 120407194820755) (lf 120407194820755)) (node (lf 103366039732372) (lf 12886089792) (lf 103366039732372) (lf 103366039732372)) (lf 120410416455883) (lf 1859747)) (node (node (lf 123708011454621) (lf 3162411) (lf 123708011454621) (lf 123708011454621)) (node (lf 1414164371814563866) (lf 123157785346106) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 123709085573325) (lf 132506789159081))) (node (node (node (lf 647185) (lf 132507192074449) (lf 647185) (lf 647185)) (node (lf 128104447385737) (lf 3391851) (lf 128104447385737) (lf 128104447385737)) (lf 35738221944865) (lf 1558297154224209946)) (node (node (lf 118209782145171) (lf 70927023808609) (lf 118209782145171) (lf 118209782145171)) (node (lf 12819226791) (lf 16643981317) (lf 12819226791) (lf 12819226791)) (lf 118210990497987) (lf 140202699612375)) (node (node (lf 6241624093) (lf 3244303) (lf 6241624093) (lf 6241624093)) (node (lf 105015642841255) (lf 16644186232) (lf 105015642841255) (lf 105015642841255)) (lf 5167996997) (lf 61029942616135)) (node (node (lf 11476983971) (lf 3359035) (lf 11476983971) (lf 11476983971)) (node (lf 68723839311931) (lf 139650862661696) (lf 68723839311931) (lf 68723839311931)) (lf 14832672917) (lf 129207784521898)))) (node (node (node (node (lf 73733) (lf 69826572574799) (lf 73733) (lf 73733)) (node (lf 30239321546787) (lf 3342663) (lf 30239321546787) (lf 30239321546787)) (node (lf 9298023808194401632412) (lf 128657491050586) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 122060287959238)) (node (node (lf 1450129) (lf 141303956185273) (lf 1450129) (lf 1450129)) (node (lf 129205167038635) (lf 3473785) (lf 129205167038635) (lf 129205167038635)) (lf 141300197728417) (lf 139103322218715)) (node (node (lf 119307280507029) (lf 141304358969569) (lf 119307280507029) (lf 119307280507029)) (node (lf 132503030833321) (lf 13422878792) (lf 132503030833321) (lf 132503030833321)) (lf 99135754491495030974873608) (lf 106390194929471084095537184)) (node (node (lf 6375858207) (lf 3522841) (lf 6375858207) (lf 6375858207)) (node (lf 12953526455) (lf 102265856147496) (lf 12953526455) (lf 12953526455)) (lf 6375989323) (lf 66528037642343))) (node (node (node (lf 1630343) (lf 132507192058063) (lf 1630343) (lf 1630343)) (node (lf 127005338427555) (lf 3244369) (lf 127005338427555) (lf 127005338427555)) (node (lf 69823216672815) (lf 131957099724906) (lf 69823216672815) (lf 69823216672815)) (lf 15101272279)) (node (node (lf 10268876947) (lf 17181941948) (lf 10268876947) (lf 10268876947)) (node (lf 401453) (lf 1106053) (lf 401453) (lf 401453)) (lf 15235342531) (lf 53332690034775)) (node (node (lf 50031738724379) (lf 9482770506747171700928) (lf 50031738724379) (lf 50031738724379)) (node (lf 12416606373) (lf 16912539772) (lf 12416606373) (lf 12416606373)) (lf 7969930299079227113608) (lf 141302345474209)) (node (node (lf 53330676293663) (lf 3309861) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115288604825) (lf 119858981978166) (lf 106115288604825) (lf 106115288604825)) (lf 8781650092566125297862) (lf 132506789404841))) (node (node (node (lf 9887797121271134814212) (lf 7584211049) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 89464347826477860678582280) (lf 3408225) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 140200551833775) (lf 136904298930377)) (node (node (lf 47832446984211) (lf 140203773386943) (lf 47832446984211) (lf 47832446984211)) (node (lf 4228243499) (lf 14362001413) (lf 4228243499) (lf 4228243499)) (lf 47833655337027) (lf 105784551419033653416149022)) (node (node (lf 981871590655615122) (lf 3514795) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 31339772698647) (lf 14362484822) (lf 31339772698647) (lf 31339772698647)) (lf 129207314784459) (lf 15772442819)) (node (node (lf 8265006124671624773776) (lf 3440943) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 105015911276715) (lf 136351925076026) (lf 105015911276715) (lf 105015911276715)) (lf 123709085556937) (lf 7449960523))) (node (node (node (lf 1433745) (lf 132506789224625) (lf 1433745) (lf 1433745)) (node (lf 8560081976655523119240) (lf 3342701) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 96718788228421268288241696) (lf 122060556427466)) (node (node (lf 7896026202252887867526) (lf 70927023611969) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1450033) (lf 17046683653) (lf 1450033) (lf 1450033)) (lf 127008023060679) (lf 140202699579599)) (node (node (lf 14832345243) (lf 3358995) (lf 14832345243) (lf 14832345243)) (node (lf 855785096552530086) (lf 17046839422) (lf 855785096552530086) (lf 855785096552530086)) (lf 663629) (lf 1612349146718330918)) (node (node (lf 15235113123) (lf 3522875) (lf 15235113123) (lf 15235113123)) (node (lf 12953559227) (lf 126457259802696) (lf 12953559227) (lf 12953559227)) (lf 14765555860) (lf 7584178221))))))
set_option maxRecDepth 524288 in
private def p2471399 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x2ae456f80e5131626344c783831296253c4a9839f14ae268c4ec897715ae051c149807b038e153467486990ce11c5e278819905ba33941e6821b02160424068805700aa2b04001800115722bac68e8acf045e27044e189c5138e252c4a7895312aa295c4d189d912ee26440a3829300f603942a686d10e2e34846764d2395ae071c5734d218f3a1eb457987510f2a1e5c407883d09ba2bfc30588d71a3f291c54e8ab08e2f016402a8023003e09844e589d112c625745278a9f0ce233e457b889b0e2e224434c4d1d95d6086c0858109037203445618abb00b22b04012801f1572036c56f8d130f3a345c57b8d1999d62b6c3d78af30ea21e543cb880f107a210426e8aff0e2a20fc0478aab12c6288428e8d1900f625cc4a58a3b0baa071c56b8d1b876e24dc4534715919e235c4758715114a19245734d198b8217145738649126a1bbc3a64d178f3a1ec456d87511a2b13fc3cb4d1395be2bac56080250046007c0028ab904c2274c4af8a2913ae2b6c4f3852100f613cc4bb8d0d952a286a278c21b01a213c45678d0d19d9344656d84e70a413436196889115f634341c14d0f9046233a686c39f15ae071c1868ae715e6342e3578d09925e22f2682c6d109da182a67bc75118c933b667c8af693b713743be486d8d1219c2278c0550332000416e8ce513b6051c12883cd021604240688ac1004a007c0028ab901b6089c56f8aeb10da2bdc278807b12e625dc4a5895319de286c44d84f3153e2574513852114332b6c4ebc4ff102b190431144f181b62b7c1138aeb04a20b7410d810b0212034402b800309e22bbc149875913ae252c677889b152e2a7c4b1895d1556289c4f38adb09fe33b43cd88d1108e2bfa278c0db15be089c128821b02160424068854d19ee252c50c84f111d611e456b881515b6279c5108963149e224457d841519d219c434488c699d31af436086210c7e2b9a40acadf15d613fc3a887b70f2d13c62a68adf15d60bfc0dc80051572226c54b8a9f12c6257451a8aab144e279c56d84f109fe33b44688aff102a16a46828ce915ad34162e08d0515ce172457989250f7a341e41e88889a0b249c32386ed0e99205640788150f321ef45794ced8d7a1b04312864715cd21b656f8aeb05fe33941e681b900ae01545608025003e001455c8ceb15b621b403d897312ee252c4a989ad13c6286c2798521144228944b1895b155629846808ad7039a0c4c1db85cf19da33ee35e8cd690db0bfc0dc805700aa2b0400189e7144228944b1895b155629844368d0105262b5c4eb83b7129626b44f181cd062617143608ced99f6340a4f3c025003e33b2436c54d05fe06e402a8ac1004a007c6808ad710da279c4aa89b1039a17143608525144228944b1895b149e2aac5308d030e2e19c2681c3b70e3a23443468aff15f6248420a84ac90db015c5608025003e0c4c2e385251442258c555886d0b260bfc5618abb00ae2b0456b8313076e20546428aff124212ac2298451011d276e12882dd0436042c08480d100ae2b040018ab91342268c4d2894b129e25544ba898d1386276c03d829319ee2b3c6738a6b12c62a5c67c8af719de226a67cc32d074a0e0a67bc9e3135a094410d810b02120344012801f01b6089c56f8aeb19f22b6c67b8af719de226c54f895d144e33b267bccf71a03071c1868ae715e6192467fc7bb19fb24d44524cf785fe06e402b80551582009400f8ad7039a0c4c1db85c90a4a28844b18aab19ee33ee4758907095a105457d4cf993c613fc6758af719de226c54b8963155633dc1868ce915e6203c3de879899ef015c5608ad70626205464287fb15fe33d657d8cf3923633c620a88be99df278c4d6805700aa2b0423c81cd121a0c4a676c5210b2e1492675c4ff0c9a188a674c1c708f22b9c642864715fe1bb43124ce78006000455c80e5045e13b4412877c99cb015c02a80030002051414889a51502276a671caad14d533862c7807099bf247c33188a899bb136c2fa83570826336e208807099b3162445e4cd78c861882516ca2d154a284a666c5bb1999335642985bb011d334e15387f899a308d43e18796999f0bec41f808e999b0bec0474ccb923a2382664c75d0035331e4088c28998b0964661ca6b19832ab44e54cbf88ba116c0474cbd8eae223a65dc843122e238265cc3650efe32de4f88cb5951e29c2659c45d0e0223a2658c15b0d0132be06d8366995b089c1b24cab8eb2223a654c6a900e1329e19d833d00353296427884d011d328e4ba8ca180be25a64a78968993f20443bf4c9d8ebe159c3fb4c9b8ebe1d8400d4949800e017c4a48aa512cd326654b8c97955a27aa64ac07b0ba225cc5528a3a9927258c2738c9194d61df2647c40d118932362b28c8b8df619fa644c32f07fe0fa2643c88d18e5321621c88ce990713fc30f4c8189ea15842614c7f845208ac63ec00700f62534553897498f725d403d4c79897631de25c87f098eb08d43cb4c7384761e5a638c2030ee131be269877098db22343aa87570036031c1ab88bb0bf531ae06385fc98d3084419983470036319e26985fc98cb13643b54c63819a17f2630c4ed0d8e17242d44c5f977231761cc8b9c98b7033c0668071168e2d3c1c68b5698b318a42fc8c5789b2315662a8c0d0c6e2fe262ac62d0c622ff2629c029015a05ec0ae807d00e1) (ReplayFast.packedGroup 6 0x2b04012801f0006000455c87970f2a137427f8507101e2b6c3d58af3108220f40478aff0dde23e40db88cf08ca2aac1e48963028a28844d089a30a3a252c4a78a3b1386175403c822c9a9b1e7410d81050f4a2b6c6a68d6794f22b5a6b2c41700e1015e1288acb0436034402b8d63959e357619683a10705015e56f82511596086c0858109033204ec068836100ae2bdc3e78d5c9ac324b44544d5f89ba188a6aec1b9020a2b0c55d801d1a9e2b5c1e08d5915d633ac0258d5b85060c5c5618abb0ea222ac4538797092a141c30b81b7011d3566012801f1156229c324864d124224dc5738adb15fe2bcc2e788190a4a1c546abcd2f1441353e0e38ae71a7f192469ec3bb1155015e5658adf020a015c0e38ae71a7a086c69f8d4f1aab2aec4488afb0c7e1abc31086230dd6354e2858d5189a617e26a7cadf1a9b071c6a5cd4515cd352643988111015351e17a808e9a8b191c6a1c89115f6350626c86af0bf134fe4eb8adb0ea2009400f87970f2a13742908a2712ba2a7c44d88f9121e2bfc41e8af29a7b009400f87b915d61f443e58adb15e6243c69d889b15fe2a7c376895d144e148426e86269a7723d440c889b119e34de54b8d2f955a2aaa02bcad71596086c02b8a7899232aec00e821706a2223419983310ede133400d4a7995862aec00e889113ce2bec0258217076634ba4f3c21707660a0202bcacb00ae01545608ab913ce1ee4575822b00f625cc4a589ad13c629e40e6830f00b2015c4488d371015279e3dc8aeb0fa22b6c27289e70f96288457989631036324269cc77d19c62a5a69bc7d10f962b6c579890d0b9e204444d88731a6b2a6c54e8a8a9a5f136420a876f111a0d42676c6f70c4d31b655d801d11222bec10b864109b231b43b74c61953e226a4e0c4e50ef911e651382dd951e2a7a128c21b021604240cc80d105ba318406d8acf19da2b3c128879d043606e45618abb0f5a1e9c3d88af315d62b6c3a887970f2a13e427e880f107a210423c808f15fe2b4c4e08d1705c234841c3844d15ae071c47c8ae7119e17945558963140a11f41fb8afb125e1abc329874e9a432aec00e8d1986720cdc00d4d179582000c55c807b045e25dc4e2ca95138927063d38aeb0f5a2bcc567879d04361d443ca883d15fe1ec456d879709fa11e45698ac3157621040478603037204ec02a8ac10006000455c80790db608bc4e089c31296253c4d689a3028e19a46908421085206dc0e6870f0e05318616e821b0332034456f869915ee318467c8ace99df24b4673c3ab114d318610d869915ee1e7408581b901a22b0c55d80591582009400f8ab906c2089c1118d1915d528d61db88a68d331e9c68b8aea85bb086c068869901b62b3c16e8cec9463258c4fb4479866a11e41c3455395862aec1d58385089a112c04742dd8d32036c567821b021604240688023003e34bc34c80db159e042c08481b9033204ec0688ac315760154560800300022ae416b82dd15a6051419a89a11346252c4a78cef12ea26344e1889b00f608bc54b859312c6290c53585531a0a339c0e38ae315de2b9c23c83ef054a023c37481b688f32b0c55d845708aa023a16ec69901b60b74085810908f228c2461c6af118511e6239847708f2226c54b896313ee0f3a518cacf0436034456b832d073e0e0a2a9c2d70332016402b8055158200140008a35148629ac68281471342268c4d2894b129e25544d689e3131a270c51881cd0626339c40d855318c134963de883d0f31271e48d88bc8d330b7410d810b02120664068805500022ae434c8acf01ca262c4c6898f1322252c4a7895312aa268c4bb89c7143a05140a38d2519d934ce3218d31925a34b61d588a89a4b2b7c567821b1582008c00f8ab91a4a089403d8d2d1a5f09844e8895d153e226c448832d15f60e0c674839f15ad34b64f189ad19de226c54b8a9b153e258c4ad895d13ee28d45308a2713ce2b6c69784731a5934be02b80551582073418986c11036172438e866d0b52137440a4d2d88ee0f3a695c4d90a8d349656f80250046007c002800315722bac11789d700f20b5c56d84f304c2344e2908d038e2e274a34ccadf05ba042c084819901a20d84113822315d6344c34c8af719d62b6c17f8adf15d606e402b80551582009400f800500022ae4692807b12e625d44bb894b129e254c4d689e31346286c0a2814709e614845108a2512c6256c4fb8aab14c20f3c1f8847715ae07341898cfb0b9e0edc68188eb0959349617f81b913ce28844b189f7155634b41e78ad31a022b5c69283ff1a5534b617f81b907e211dc56b8d251a570edc2564d298c86349e3da88a49a4b23ac490893715fe2bcc40f88ce8d3303440cc81090216088c1138d1315d62b7c4eb8adb0d322b04012801f000a2ae403d897312ee252c4a98cef1436226c2798aa11a3b148438bc95f14511a66085810913ce289c4ae8a9f113623ac23c84f191222b5c6788afa85bb086c06882dd09e21c5c1138acf0d321e9c6764a578cb2229234ccacf0332042c08480d100aa2b04011801f157209844e589d112c625745218a4f14d62a7c1968cf915ee226c4488afb0d32295c03d8973129626b46748ad7039a0e7c47b837d089e2bfa674c8eb038e2b9c672c6af1179295e276860b0b4e1df234ccacf065a0664068805900ae015456080030002)) (q (ReplayFast.packedGroup 6 0xcb467c835306a2084410b8219018e033c123807100361d6c6f64267875624b44538ac3082a0cb467c8351095a099c16687c7064d37c63648ac31576007447b88d11562256c52388910c162bec26e8415065a0e7c1a98351018e033c10c8211003601c43aa8ded89a6370e2aa84c286fb2b3c6e18ad7159e37ac5618415065a0e7c6f184a306a20df449882eb059a098c1934de595ae2b3c0dc8de51bda2bdc6dfc3ab127236fa6f6cded1bd537be69b88d09bdb06e44998ac31576112c226808f082a0cb41cf84ad06a20e0c16681ef04c60c9c12385dd0f66333c4404de5959e370c6f28deb91222bea6f4c81f1199379e4b18aab11a1379656b8acf1266378e20a8de1873e129a6efc32309553706569845915fd33a61a4876c88eb071c573822d01b62b3c001810b02120344674842108ea37046e14ddd88160fa26edc335070133a60e38ae7045a036c5678003021604240688ce915ee36a46eb4dd9874a22a26ebc3a51b7f19544544da9923e2bfc32a8cf9074a22ac6e687b5159636a45754ce9838e2b9c4488afb19d236fa6eac34f0ee1374e6c08aca9ba309745654dcf92ba282a6e6c79d123e2bfc11d87d915d62b6c6d284e71566372e65a87809b93148456584e704762baa6e3c2170fa21db26e2ccb50efd370e6dd8af699cb24ac6724dc191222bec6dfc6af1b022b2c16e8d0915e536f626d807085bb008c00f830d0f5a095c16e889a9b770cb41d283809b7325744e84db791222bec6dac6af1b3f246445e4d978dea1c6e2b28686845b2b7c09d80d1045a10846cb8af70e362b5c6d18d9e9b6724b46d8c405117d368e4908d9c9b43133c2fc4d9d876e36aa6cbc22d084204ec068889115f6365c56b84151b3a367e57f8c8915a610e46c18ace9b3b246c45f4d9795be03440e38ca515ce35e457f4d958f8635661e088a69a7f23ac49b88cd103e2bca38dcadf01a2071c5738ca50e362bfa652c19900aa000455c8429085e051407289a3154e26324aac83d11c51c5635b88bc84a32b0c55d86f70d021a1c31381b711d212f42c485b3194a15aa116cadf000604240cc80d100aa000455c825115ee08b4575871506ca2b3c072898d129e268c0a2895515ae2b0c55d8cf91b06090c226808f0a0e189c2de8d018ea21ed43c94955879206e4561846f038e2b9c6ce8da08e2b25545658023003e27ac4f7896312b6272c558825704ba0bfc680879d15ae34fc57f8715101e219c5798937110534fe4aa8d951595348e3248a1d927222924aac7c31a7e2b9c0e38ad70782369a116c25115ee2b7c001810b02120664068805500022ae43ba822d159e03946cf898b131a263c4c88aff1296253c4a98955135a268c4bb8a1d028a051c6918acb1ab22b9c0e38dad15ad35663248da89a470f2456f87751b3e2bfc5618abb00aa2b041d78d2315ae07343618d590b26154c11b808f089a360a6accac1000a2ae403d882f11ae2ac44ad8a6f0efe1e143ce84ef114e1e846cb4d2388de071c6d18ae6845b008c00f836513d6258c4e5822d1596348c12e422d86ca27c44ae8a7113d6258c5108025003e08b43bf8db115ae0f046ac87d90faa2b6c57988610a4936c63e78d4e9b4f190c4554d9f9b3e369a6d7c2db04ad3686324832d19f20e941c082431b4136b61d58abb065a33e46c182f7048e07bc1a8848b1b57190c4544da98046007c1d288ab11521e746d2825d198333045554da783722aec38d8ae7038e2b5c1d58921089e0e041c284ab066e0bac1234da591d624d4467881915e5368e32483af065a33e41c082371b4311a437786209b3f0ebc0dc871b15ce071c56b8921089e0e14255826b114d3676324891f0dda1d3431287490b5a13fc2c688a50f7617a26cdc6431b331ed44554d97926e2bca6cac023003e095c12e8d010f3a2b5c6c9c9211469348e3ce87a30f522bcc56d864d114a24d449b8d229b231e743d187a915e62b6c48e864d114935562248c888e3719246aa425195be000c0858109033203440008ab904a22b3c072899112aa287438d8aeb1b1f1d446c6c32d111d362e47b8d898d8623426c3c1c711f22b9c468863f1b0b1af43104d83865a0e7c1c04d798c7e355637686208e372b7c0128023003e001455c87751b022b2c6bc87a712c6097453589d113a61dfc3c0895d12be13742d28a9f14522054277889b1aaa149438d8ae69b032b0c55d801d11222bec19683a11aba085c119835106aa106c20e80c700e2006c26d8d7f8eaa1dc26bec25d1af6272a128c251159635e46bdc96313d60d9216ec2dd13a135e6011801f139609746bbc7a70f6235d650c8aea9ae723e457f4d69881622fa128c36513d6258c54b82510f3a35a45758d718ea235be10b876c9adb0c8c2564d6b8dfe1c040474d6984a21e743d28adb1acf13646b1c2170ee5356e407879484a3226c475889115f633a46788ad68007094400180db159e2b2c10d80d11ab9270e34d868080af1f2c3b6400384a22b2c10d80d11ac6015c56f82511596042c0cc813b01a20d6c1b0800315ee1e7410d822d13862baa6a6c64919f9270e0828abb15860074675804b0372353c56b83c11ab508b63ce8d4f15ae0f0445388ab126e193457987a115b501e6422808e80071e74565821b020a35346b38aeb0372071c3a88ae708de2bac3ce821b02762b0c55d805900aa) (ReplayFast.packedGroup 6 0x234446786cd0d860b8c6fd4e41926624e47254e2b99f62b6c3148e2b19d7205427f8aeb044e2b2c67583c1115538ee00180d11c763904726caff12362484725cafb1c93224457b4e47823239165508e4394ce2672720c8eb1af60e441ca8acb15ee38fe012801f0c86335c69e86230d7a1e743ec84dd1c7b234456d8d1d156935ee010801f023235ec4ca4e3b81a2043c71d8aff124237e457b4e3b8c5223ac7074e2b95ee18ec57389331bd5383e715862099f718e431e8ae712722bda128cacf15be000c0cc813b01a22b0c55d8055158200740008ab904a233ec7078421194a10ac2118aff15a605144d1894f12ea01ec2c98cbf11c62394376870115ce023c31c82f515b60fbc40a84f7194d32fe6fc8af711d632fc48e891f15f62bcc57386390b922b6c40a8cd709ba13fc35e86f715d62b8c40d868d0e421e1470dcce314b9383e5678adf1c1e386a71cc8a50fa61f047148af315d638de40c88ce9c370e3470d8aff1c6b37e457b86290046007c6bc88a515ce1e7431c8adb0fa61f645798acb1226373e12e830d13a2373c2414e1b88de38d470d8af69c6b18a41c68e209c671f4c4524e219576335c45286bd0c4616e471488d11aa723cc47e88ff15f62bcc57387d30f761abc6a94e0f959e2b7c09d8e211c1e2bec4488acf071a2b7c70c8adf15ee2bfc4758e2d159d286631c8a189c4304ec7104e3191d636944688aeb0d7a13fc3124e2f90461e12710c38d1a862bdc7178afb11d638047104e2f91d632fc57f8e2d99ae38ae35e88d11c532ac44ad89ef06c9389e26a85f89c430d9423f8e1593d6380e5568a0499f72b7c1288629159e0e3400180d106c2380c70a8e2115ee33ec57d8de515fe23cc6fbccd71152229435e8de71bed37963148de49c4b33ac4524e178c722b6a67dc62919f62bfc6f2c8a519d62b6c31c8de499d733ac70b4e2188de386e70d8dea9c3f256c54d4e1595be23ac70c8aff1c3e2bdc70a8adf1c3e386409d8e0f15f623ac567838d08de11fc1f883f715a60cbc7104e23861a3832710cadf15ee335c0da846b05e60fb270fc13b1c1e37aa4d0caa51341386631488dd0c41383e4758acf071a11bc55d801d197e2bfc7078af712562b9c31c8adb102a335c27b86bd036a2344233846b1556329c179896307da28141f8847e9c1f18a431d863d15ce350456d4e038c520e347078e1915fe33ec7018afa9c3b2a6c54e8a089c0723cc7018621140a1af46f34cfb8c520e342378e1b15ee22944548df712c62aac7088af311fa33ea708c7bb0faa38445754df7939637da70dc629020a2b0c31d863d15ce2b6c35785f90bf6205431085270dde1d3c0c081da9c3337e457b862915862aec47188e5114a16f4376870115ce023c31c885315b6385e57587d91c23089c5654e0f871a23ac7088aff1a862bdc7078afb1c0638565028963155633ee67d88d092b3256453b87e69c1f18a44958e0e9a8718a431d863d15ce350c56d4e1389b217e2708c6291bf22bdc48f8e0f95ce18e456d8ceb15d6089c706cacb1c131f6469e4df98c7637966bc8ae6997f246448a8ae70c762bda128cacf071a000c0828021003e04644ca896313d609442108365084226644ad8a09132a258c55581991bca2bec65f88eb120a242c57b8ae70c9237e265fc42115862aec02a8ac100022ae423f848307ee0b5c56981451346253c4ba807b0b2632fc57f85a791a2169c4674de5933a257c550899912b628244ca8963155637947068aff10ce3822706c99912b628247028e0995ee190c6fc4e059ad637f64888df59b6e2b9a6b5c47f07e222fa128c99d12be2a844cc895b14c228244ca8963155627ac0cc813b1bfa37d457d82511c1a26644ad8a0915862aec7008e0508fe108c569832f11c623941f782f51ad538164858e0884a33834475846f033204ec0688ac300aa2b040008ab91c0211fc215842315a6051419789a307d2253c204897500f6224457b891d123e2bcc57381e30b92094439186c115c537d67028df51c1b2bfc705c42f06c937d609d8ac3157637d447188e508461c0437f8ad3011e0bd420583ea9c0b23ac1168aff085e233c241847585b611d2116c8eb122a245c57b8af311360b741164dfd83320d846fe8afb1c0a23ac479890b15fe38265738e078dda2392702c99912b62824701c13b08fe38061f883f715a637fe19783e89bfb26744af8aa11332256c5308a09132a258c55580551582000455c8de51bea2bfc4338af71bf2192457388ff0906234446782d70b4e1b0c6fdc07b028e25d455389a29bf3266c4ae89d1115222946fbcdf707762b2a6fbc79d0046007c113826115d60c343dd8af290cf23e424188cf11360bfc407879d10ce220c5794df595862aec47188e50d7a1bb438086ff15ce023c4228af31226120c43787229bcb23ac24182d708ea31b61be8afe88eb23ac02a8ac100022ae446888cf0b4e01ec4ba894f1346051c3618ae7125624bc57b8af310ce226a1bec8eb122a245c57b8af311360c34116c79d0f562b2c6368ada80070344084810b000608b406d847515ae2b3c0dc8ac31576008c00f8de515ce0df4210844f0896113457f808f0d9237c457b83ab04ce2bec47888d115562ac44b1895b1396291c6f988a70f3a1f3c6e84df38756113c57f86c915862aec225844d011e0074245860b09ba))) (q (q (ReplayFast.packedGroup 6 0x9460cc80250046007c46882510c12344c12d4e579596086c55d8023003e1dd46888247145207bc4af835113a6105412d8afb04a223c4711c65515cd38163ce821b04761f645758e0195b6139c3c04dfb871237d651089cb004a008c00f8cf91bb2086c453879d1bea2b2c12d8d1115d61f043dd8adb15e621bc2924d11804a007c32c8d109beb1e74012801f1b2a1f646888aea9aaf0e24012801f072e2b2c67c823b114e2bac3ce87d90faa2b6c57984e711fa20642908d57119d350e16e838911d6350c56b8939126e2b9c57986c911a22aac4b18a5d0e46173c56d8ddb8cb236963e688aa9a8723ac16e8397159633e411d8aeb1a8623446d28dcd8d922b9a6a1c23b15d6086c196846f11d60e245558ab112c6256c5028a5d14de350c2408dcd15f624ac4948ae715e61b2440c872310e21dfa6e6c23b15d6086c6ed8dcd0caa34f26edc8af1562256c52388c915ce250c36487d51a7a196456d8dc989ce182a6a1c3f1194b085c1a842dd8042007c08c89951332266c4b1895b12ba2aac50489d1144e0b744694c6d8886376a4a5c23b0f29234e0128023003e33e41d2821b114e1e7453c825d1b922b6a34cc33508b20fa2303c25109050b7647582dd15ae24e44908ae715fe11d636488d085bb23ac09d847f0906094457f891515f638041fb845915a5094602a8ac100022ae446888cf0db61b4c16d8dfa80f3036c56780d10c5218d431786330c0e043c57b8ae715b6376472688eb127224d448f8ad715e62bfc4688aab12c62814711848280b3000c0cc80d100aa000455c8adf04a20d6c072898b131a263c4a5894f12a628ec4d18977028a051c4698d4308ea01642108df508422b7c06882dd1b062b5c03c8ca515fd016663681050042007c08c89951332266c4ce896312b625744af8aab141227445138aa11c0a2b5c6c1844f15fe1a6447b88f500b138164338aff1c0a2bec48283f708fd394e37f8e5190a2238202ccae715862aec02c8ac1004a007c6c1844b089a023c2c986eb0baa189c26e84fb1b5f147456d46999582008c00f8ab9119e234434c8d810dae086c5658daf00f511d66a188d300aa06640008ab904a20d6c072898d129e268c0a3814515be000c06888eb08ea108416e8df587120cb41c042dd88422b7c00180d10042007c08c899d12be0cb46c18aa107020e1c56b889b0742086c652879d15962bfc3d387b105ba2bac56d8af3107a1d4427f879288eb11d4636c39d1ba511d6010801f023226544cc899d12c6256c4af8aab14122a8423a8ad71bea23ac46888910d862bec4998ae688eb23ac23f848307ee2bec63688eb08ea233a6a1cd4311a709440688af711a639362108dba946f23344f3cd2f14b9234e57b80550332000455c825106b603944c6894f1346051c0a2898f12a625dc56f800301a228dc4f3838911a636aa725c44f1b75390617b808e9c7f1c94715c95b14c1234e4f38ac1157223ac7158939125a248449b8ae715f62bfc57986c30d1a1c7c52e89631556234c40f882100f538ae4758ad7072e2b2c6dd8e3f15fe237466b49e78042007c08c899912b628245308cf91b760bdc4f38e198c8637624f3c8eb13ce113c49c892d15fe2b9c57d86c31a431a3438f49e791d60f2456b847f07ee2bec48a89e6946f2bdc02a819900022ae4128835b01ca26344a789a3028e19a40a28adf01a218a451b83ab11520eac49c892119f62b6c40a84f719ae16e46908709089a0e0251bc62915ee2b7c51b8dd89ba31eec4524a379a7e28dc57f4d3f9c3236ea51bc8c9079233e46dd82f713cf11a41aec1b519ad094656f8003033204ec0688acf04a22b5c4f3835d06c228dc69f8af71ba237d667a8afe80f301e46fa4dd1884210e46448ad299eb224467a407995862aec4868af311ca238c38086ff00f135f647b86cd0e46166e2cd88cc9a97006c06380b69a7f2b5c01280230042007c69f8119133625744e88a27146a1e7453c825d15b62b2c29283c10faa22a457986490b9e2b9a69fce4d15ad29e6011801f0f3a1f646e84a37884204ec51b8af711222bec48d8c8915fe10e45694a3791d604ec02a8ac10042007c0008ab9127224b4490893715ce2bec57f8af3087e10e40a289a3129e25d403d86cd103e172469f8aab1566258c4ae899514ba28dc08c872119f61a243468adb15c6205426e86850a9216a24f3c003033204140688021003e38ac6be821b06be394408c8995133626744b1895d12be2aac5138aa113ce2bfc6a58af71b6e1a64573890319e91a665618abb003a226c34c879d14f201226a5c025003e389456d8a350f3a352c2908ae709ba1bb432486249a97009400f879d1c2214942e78af293cf367457b8e4b15ce086c5618abb003a352c025869911da2bec3578e408d33226c3ce869913ce2b2a725c8f71c95352e72988f71a95395637186209ca7392c6a54e258c9a3892728ce4d1c9f350c57b47d78bca1f5c4454e4d8c52385e1db88a89c1f18a46bc862315ce13fc70b4d7d9c56000c6be8d7b07120e441ca8acb15ee37e63e788a69afb38ac0688629021e35f457b8e0f1bf22bfa707c6291afa2bdc44a8e0e9c8310544634d7d8046007c45488a507821e746be8aca9c77325c4e54e2b800606640688021003e23ac71d835f1c5604644ca8963155639045738e4d1c97015456080011572) (ReplayFast.packedGroup 6 0x393423a4cfb803e008408c899912b628244ca8963155636ec475842108fe11d457f891508b22bec1fb8ad289df056c343405995be00140688059021213bc3218a79871222a2277c64311d613bc56b8939126e2b9c57984ef15ae0e24012801f19ae188c35e88ab09ba1e7453c8adb0b9e14843918ceb9c56289253cc7c10fb22b2c1c88dad159d13be5618abb071a0e5c5678acb1b7633e411b86230c4216e40da808e80b32b7c321805909de385c56b44ef80b22b7c00280d109dd154e6ec8ace89df008400f8cd70c461af445485b914f225744cd8119038e2b9c6bc8aff09de10bc2a94a79914a1e7431184dd004a007c4e88a270a422b6c6ec8a791c4a2b3a277c4dd114a2aec6a984ee939f12dc28544ef914a1e74012801f09de38f22a9c3a5159d13be45287c10fb237645758acb159e089c71c405995be190c02c8adf000a03442778ad7126e2bcc4908aff125a2bec49c8ae711d62b0c55d8025003e335c31186bd09ba16e44e78adb0b9e14745108a2512c6256c5558a610e3a1a2434685f915c612dc37c850b011e33ac56782430aa533ae4758abb003a10e44668ad31026329c6558aee939f335c31185b909ba1af427f89cf15d513be4758adf000a0344010801f09de2bfc48f891515ce2bec0e381191332256c5308cd70d7a1bdc38f868d15c513be02c842101a210bc6dd8ace80f320b4466405991d62b7c00280d100f22b5c49c8921126e2b9c57f8af30c86016456d85cf004a007c66b86230d7a137428e8de71441016666b88150d7a16e44688aab1562258c4ad89cb13de13bc02c8ace80f32b7c32188eb000a0094010801f00f22bfc48f891d15ce2bcc0e381191332266c4ad895d1412289c241830d159634f4704879d197f2b6c2e7852499230e94455407991d62b7c00280d10042007c66b86230d7a137403c8adb192204640e38ae7126a2bcc012801f11a22aac4b18a210a421e743d78d4f159532466f3899480f31af44758021003e23445558963132a04640e38ae70e56384a002c10b00f20012560c15b07dd2ae64ea8aa294331e744454005800a393a4eac25d021f25844ea400595be043c31480d1000a2b5c50c8e16943720643c24a198c5223ac49c8921126e33ec5738aff15e62b6c50c881509f6335c57584dd0d7a273e40c88cd15562ac44b1895b139629bc2778acf19d61e0c53c87a311560f0456544ef8756154c455821b14f101666758364800b0014567805909dd254e54e89ce89df18a46ec4059800a2b3c56f810f01a2393402c8d3f15fd016667c83a50c5222ac3ce821b11d6008c00f8059159609744e5896315563614468400595be18a40688ac315760014277842106c210bc57f8e0f11ca238c57586ed0e021bfc573808f0c72211456d8af3102a13744528d430fb22b2a277c10f021603442778aff1bca38d2277c10f0c52034445284ef11fa2bcc7088e2089df043c31480d11bee18a4710400581ae2b7c087810b0c5203445608005157232441b0842f08562bfc65f8e0f123e247403d8aeb15ce2bcc4bb863912a62b6c50d84ef1c1a350e011801f1b220c3412d8d2199861e02648c8eb0c52324457f8e0f123e24745758ae715e618e456d8e0d0046007c6c882271b9d324647586290046007c02c8acb19222bac50c8ae7126a2bcc1868483140a28244b1895b1556273c71882610f5e2b6a648c059159623ac1138e2c84a317f41a6877280b318a4001c7cf1a790006001819901a2016406d8acf00f2000457b82511922268e1ce839b15962b5c19683891345347620a835099eb01c4667c4db0ee1324600f80210232266c4ae89d108420cb46c08acb10ce086c1c348678046007c12e879d0f4e1ec45758cf715b509461288ad719ea094456b88670042007c08c899b12ba27446488acb073e0cb45618abb0046007c6c183830896113c226821b15fe023c12e82571be21e743d387ad05fe2b9c5758af30bba333c4444c91874e3242433c86719eb0e241ce8c91159532962278d8299230cb44d1cca5082a37aa433c8eb0042007c08c899512c62aac67a889115fe2bec46889331b990946010801f073604644ca8999133626744b1895b12ba257c5558a0914c22744550825110ce2bfc16e8dd30c0f1e745618abb0046007c3d387b10f5a2bac56d8af3107a1d443ca87930436090c27e8257011e0bfc230888911ce17042f286bd15ce244439142dd9bfa226a128c8eb113622443038afb15fe245c5798d810f5a2b2a000c05901b62b3c0688e4d00b2036c567800300f2066406882dd04a22bfc000894f1c962b5a4a7c389004a007c1cb8acb19f208ec4538aeb0f3a1f6456d85399c0a139c02acd1d14e5000616e838915862aec4758921122a247448f8ad715f62bcc573839715960cb467c8dbb043608ec11b846108b22bac0478ad30b260fdc000896314d6381469e80550cb2380202ac7a115b6085c6488355030e107c16782850a721dca000c0551582000455c8a0514ba1204182807b12ea253c4d181470d7e3482128c0d10332000c02c80db159e01e416e83891a86355c56b8dfb12c629ac55582509a27229c6ca879d0fb21f545758adb15e61cee27388190ef909460cc80d1065a33e46dd8dd90436112c453879d1c0a2b2c72b8aeb0f821eec56d8af304a223ec4778ae715f6099c20a873b118d)) (q (ReplayFast.packedGroup 6 0x39ce23f871f084210a435e88e516fd39c664c83669cdf0cc4199801a9cdb0d641aa841508160cb45ab8b53169e0e5c0e3842301b60d9c735c1171cd327ac55689949ccf02e41aa4e65922a22f2731c6a51179398640788849cbf203c3c9494d954e253272ec1c51947328c03d4e5b8c12146a72cc8231a89395e1dd82849a0f028404f89171a0d259e4b3805e9c9f028404f888a9c9b1af446b4e4b96fe204c5b94e498efa2daa718c6bd0d8638c271ec7fb16e538e6141823b169d38d61ce8b4a9c6319fc5b14e2d910e2dca712ce11169d388e2568b569c43222c5b94e11889e12aa145c28b051e19cc338813f0286153c2a589488e2b22fc38a84189c1f178c4454e0d816603ea6b2c23b0505106620c8d649c0b162c3b54e01908208fc3ca4dfd874e0dfa6fdcdfb0d6622f26fdc8bd117e1ad46b24cd999b215a26fbc8e111ca114c6664d6d8a0e35b26fac0190a0a1e4c3cb8841048937ce04e80a116be2d9c324874c9be32dcc47d8b7e9bdb2bb46f5c7510edd379645e88bf082e32a26e9c643183132a63558ca89b9f16dc2d588889b9b210c2ed88889b83113c4724db7882a0d4a6d7c4fd0f2536b632286229b531bac3a24d91819a195c0994d87884611fa6c0c323094935f6266876e9af7082c6bbc7570ed935d611983829ae72a3c5134d6d907e1e4a6b5c7510ed5355e10d879a9aa7134c3b54d4f887211d26a3c2d100e1351621788ce9a870ef4453405580aa1df269fc21b0705345e4b18a430c15344e4b18a6b0f012b5e41b8cca95971b244e8c42f11a1268e364847512bf347c3054867953a291a3bbc3bd1151181e661825c89e32ab452140599c561c72002c30d04c1000602c8af70002036c56789a3000913462e0874a80af085c02b40058002036c567805915ee001406884f115ae13446528afe89a32b5c5618abb003a224457d832d1b060e7c20a8421089611341c1835306a2023c06780c703de08646f8801b00e22b9c26886b70aaa175c2c844f18002036c56780d900b22bdc00280d10042007c4488d8115f62b2c2788aff1b6e2b9c48881c7023226644cd899d12b625744af8a6113a22a8444d87ad0c0e245c57944f18eee2b9c35788bd125e13c43d68af28eef23e4010801f038e1b2408c89951332266c4ce896312b625744af8a43155629844e88aa10c1611d44668d7d113610c443387771a2d344620d88be99f71e7c4fbc4e70ef9166e3a9888e845b031c0ad80b680032b7c02c8af701a22b0c55d801d045a2b3c196800115ae360c1cf844b089a0e0c04788911b022bec20a835306a2033c06382190422006c03882470eb614046f64477842e1f2c16ec7530ed900061168acf065a2b7c02c8af7000a000406880230042007c1cd8d81159635dc16e8a97153e2a844b1895d12be27dc55589d1133a098412e811908e611dc10d8d8707a237041c342dd91360b746b944f18736008c010801f11d6226c54f8aa112ba257c4e8899d04c2046418681c715e624bc573437d8b32166a116c05915ee0014068822d06fa13c2514c3b31bbd154e1d98d6c86fb0e5456f8ac31576008400f889115f60df457f8db715ce24440e381191332256c5048d6b0842108c47188e515a616f4380832f0816351c1f3437d804a007c21785530372071c6c38ae71556351431f86af12c62b6c311874f14420df22a9c8f9072a008400f81190aa6267c44d896115450df626e85c10a3908b602c8af715be001406888eb045a2b5c5148afb123624cc4988aff15ce2bcc1ca837d11361e7c3d58d7486fb008400f8a97153e2a844b1895d12be2aac513899d02320df446888cd087220644098ad315d62bbc65fc32f195528a602c8e4892af0cbc1ff8350929f0ecc19184a286fb009400f86bd0e261884313864109ba36ba116c8eb00b22bdc1ca8adf000a03447248afb045a071c5738db7125e351457f8af315b610bc3d5889b152e258c5558d86845b23ac02c8af7072a0014010801f023226644ce895b12be2824550889b0aa62bfc116837d0ef30d8424145538f3a007c0108119132a258c555842f1af6233c10d8779101e2bac3a887948a73296c133c07b12ae25f202cc0d100b2036c5678553071200140848539129e2b5c6fd8963115204145558e231b76113c57f844d089610841968ac30e1e11d44788afb082a099c1a9818103b9234e2e787228a7314e44758dbb0842234c56b8939124224dc5738aff15e61b2423a8aab12c6297439185cf0cb22b6a469c32d113a0e241cb8acb042e0d542fa87728a730e24455879d11d62aec012801f1b7633e4196842105ee14e4565839715ae24e4490893709162b9c57f8af306a211d40f78aab048e258c3e08a21197d14e63ce8025003e38243e18adb0a722baa304ca6b155a28822a9c05901b62b3c068800519f6154c69f8ad70756229c3ce801f0042234c08c81b90046360c67c8df50842113c225821b12c62bfc1338a6b1a262bec565825d13a6257c5148d1115d61eec3e08af315b623bc3044d3f9a7e071c7114d3f8042007c08c88d3933625744e88a2711a51826012801f1396274c4b1895f155628a446886090a4133ee5678cfb15ce36ec67c8421043636a267dc8eb159e33ec0e38ad712422bfc6c1842108ea2ac44ad8a471be533ee4758021003e04644ca8963155633ec56b892115fe) (q (ReplayFast.packedGroup 6 0x10c526810f1d853ce632e8655168e2d9c79bc1c71d6e3cd678e871e9e67352c75e8b771c362dcc710895b16be1af434489211e122d3c70b86290cba196432a8b4716b62d9c02cceb70b9e01645234f3187120f0c744ce8906cd3cbe3da8f2d8ea21db2784c921013e02742278ec7875612aa75ecf131e3539de1c7839b1d8e2d3c5a380e9019a3af270dcf1316f6352c70d891d1e29386e7108f131a96256c5af86bd0d1239dc5ab8f09169e3c6c5bb87c70142027c45288a7111218a432e86590caa0ebc407883d168e2d6c5b38b4b16d6071c27387a90e3e386c3be4f098d12256c5af8d4b1e26388473b8b570d7a3c24795cf1b16ed3c2677c883d16d63c245a587d5114a18a432e86590caa2d1c5ad8b6701b6071c273871f0c263c762788a5c9e13089c3e388a50c52197432c8655168e2d6c5b381c709ce1ea438f8e1b0f0139de5bd80a1013e027473b83b71e2938867898b7b1e2a23ac7898b7b1a96028404f809d1c4222a432a8b671216241c5ab8e7716e538864758f1316f6028404f8f090caa228c5b389071c413c4e4ad808100fa1a9435787049e1323ac45288eb1c2e2d5c48487c716e5352e4ad808100fa1c2c34d870c92b7352c5bf8f0916f6256c4ebc8eb11e223b44798b6716ee2d5c32a8e1692b7275c4ad8f1d1b562dda4adc9d71e26352c7848b7b16fe1af44ad8f149e532a5c4b18aab119a3c9e407888692b72d3c32188a50f3a256c31184dd0f8e1ed43e78b7316d62d2c40c82271e4323344f7ced70f05256e32188a507122d3c06887c70f6a1f3c5b98b6b1696206411388cd1562256c4f7836893af3c4c5a78d4b16fe3c245bd86bd0d12020403e872b16ce1c2433c8f1d16ee190c79088ab0712275a790c7c71e413c965558f23955a2a1a4ebc3b707760ef45ab8b4b168e10bc4e881c715562ac44b1895b14ba27bc38f836506ce18e411380d116b6275c5b54f2196e6020403f87fb16de1ed43a98f1f90b21fc278ecd4b1e123c6e4488b7a9e33027404d8389072a2d1c3228f17819a04e2789cd4b1e122dec7898f1591222dda789cd4b1e122dec5838ac70c860e9445588a90e561f1c5b98943065a223c787848b1b7603dc64d8f118ff62dba787c76506a13c3604e809b01e23c2e1d881369e13020403e86a50d5e1c22708c09f013a246c7084f0790221df2781c90d0b9e18dc38e4e7389ba3a9a6a5ce7316e6018403286ed0dee1aec5b386bd0d12352c5bb89150c8622a445289151e053c1640788e29e071f3c5a587cd16b60e243bb83a51c2e2d1c5a78b57038e18e402189130e3e3b0c4a98a609a97018403286ed0dee1aec4498cf31a953ace06383569a971bdc03080650dda1aec77e809f013601fc5838ac71a961864759888f197a1d443aa824d0036031c07585fd0ec61d9c13f83c706a93ace5838ac7111a0ccc1988f0318d2006c25c87709a9739cc03080650dda1bdc35d807f160e018c5638d4b0ea6223c197833306623c0c00d82a9097212f4759876b0ee220544238f01842e1f6a6a5c6f7010201f403280610ada3c0c6a5816108163c0446e88be9e072c1c563888d06660cc400d84d30ee2130c30b8c689a972c1c563888f197a1d546a54f0180fe018c19783e7197a0aaa77ec07f00fa2c1c0318061158e0cb44478cbd0ea61d54155801b018e03dc05b816108b2102c1f34ef7813a026c1c4838f07362d3c5a380f10c8a04da739c06100ca1bb437b86bb16ce1a24050809f122e3bf4749888b110e0fc43ce880f107a3bdc5b58b570f8e2ddc3e487cb08162d6c5a58b530c6e0e6444d8a971536258c4ad8a6b141229843bf877d1ce6089c26e81c7169e2d1c6d6c0f11b593bfe06683c69dfb018403286ed0dee1aec48b8b671dee2d5c4888b771df7190c3e388a49df3028404f888692bb29c44ae89f106c93bde03286f700c21bb435d89170142027c44386f700c2019437686bb122e027c04e88df1d9d3bd632887769de71eec4454ef18142027c4424eef8f8e222a776ca6f12b62ac44664eeb80fe018c00c875f0ff2223c19a82a89dd30cdc1544ee78f6a2162772c64d11553b8e0e3871e9dc32d2c76fc2270efd3b762e7871c9db72ac476cca9d13dd3b5e5588ed5953a29ba769c0f1075204da768c7590fe13b3e20a84a89d9b03c409b4ecb94963b2653389f299932c1c563875b19913b1e04e809b07120e6c762c137168d389604f809d07120e547124e2b9c562a6a761c79d0f6a1f1c5b58b73044e3b06186825e9d7f0eac5ab4ebd813a026c03e8b0701fa040c1d181389d7713c454b4eb9874a2d3a75bc0db0c1d3ad64b18a430c1d3ace04080650fea1fcc33c84c10ad13ac6454848700fe01f42058dd908c53abe050809f106e221a756c4211b762d3a755c0a1013e23ac754ce6111993a9e407877c9d4b204c4664acb91fe2b2a751c3af07053a861f888c49d3f0eec4534e9d93ee2daa71cc09f01360e241ca8e389d3709043cd4e99838e234a74bc56b0d0d3a562148d889d27245c45f4e91922e22f2507cab708fe25864b08a0e9d1f139c746c8230ef93a2e36488cc9d13036c5a34e87874a0cb41a84e85813e026c11d827a9d07208c3bf4e818d1217fa73fc6bd0cfd39f606d8e7b88460d9a73cc09d013601f458380cd06aa04bc199832d020539de25588df110d39d634484c50bfd) (ReplayFast.packedGroup 6 0x2a6c54e8a610d7e3adc38f8b4f038e3aba517c91703ea028404f899d0f92222a4cec8930c522d6c3338e231e66226a432cb470be22d9c31486890d8623dc432864116b6267454e8a9b1c2229945338ab5145d384604f809d1e061c7c5b981c716ae24c420a84ad0aa60e245a58cc98f62226a517c8f70d86267454e8a9b0d122334468880f084228bc52f8aa914a219c42a48cc916e63a945b78db18ea61fc2664cef10f3a226c1ce87cb169528be04f809d1e061c7c5b981c716ae24c4767499d91ee028404f868914c22ac4781871f119a2dcc0e3880f16ae24c4443486596ce23dc3618893168e18a45af86670a2625d454e8a61156221924bac0a10136291c54d860b09ba15043ce889b073a1f445a5486591ee11d436188cd05ca2c0c048871f0e3a06f41be807b12ea25cc5538aa5145e28ec4328a99152e2aa45568a51148619c43058575096a174c752855090cb23dc38f81c716ae1c7423a8421119a027c04e8cc9169e10541ca84a9113624c44328b728fd703443f58b7f133a11c636186291606024434481050c8a196c32e8b5f16b62ddc47b860f148a290c5258aa9155a299c5288a5d152e2ad43398f030e3e1c7423a88cd16e6059c0c8837d101e0b94778807b0f3a25e444d8a8108e226c40e4499d8fd62dfc36180d10c52028404f809d00fa2c1c3448b47133a2d7c080860f1486292c5568a6714ba2ad46648b771b6223ac47f8df116ae0eac25584211e4e235a6d8c09f013a11d438f8421038e2d5c4968ec69993027c04e88f708ea1c7c21081c716ae10541cf84a2933b2d1c5bf85f10c521a24320864316b62ddc4ce88bb1a0e33245ab4d0791ee027c04e893116e61eac7818a6114ca2a745338a9b156a226c46883890842128a664cef71e7a1e743d88773042e2d2a4cecb7700fa2c1c344899d1b1a38344474c9b93ce1c7a4cecb7f11ee028404f807f158e2c1c040899d01ee332464d8b6b16de216c41188cd15562ab452e8f031c5926765bf88f701a201f45838b4f01f63c64058899d1a0e2d4c21c88d11db60d9a683c88d1bb9267603f807d08d636c423647eb8c5207d434487eb16a6384432086450c862d6c5a38b771e66341c36086c51c7e23947a1888f133a1d445b54f4380fa2c1c1bc8e0c9c7f388c47589171236226c5b98b571536173c0e38e3e933b388c5a380d111ca2384210880f1e863cac5ab81c71222226c54f8a9b15422a3c54e8a6714e229844ce877d0e4a146408b4f4381a22c0c048807d160e2b0c5a780fb01460d9c4f88a8f14e21dfc3be84e118fd341e7118b4701a2027403e8b071e7a2d5c795891b169e383447288e1111e10844078d0706ce2dac4f889eb151e2ab45388a5d0efe3c0c1138b73169610542a94d078f0e341a79ec1c712221c7c715ce2b11353cce78c8ef7169e3abe7958b569a0f388c6838b73121a3c0c5308a9d1536226c71cc39d1c722d2a711c79d0f4a1eac5b58d0716e538465af86bf1c463cac5ab8b5f01a218a43078a43155a297454b8e111e6623941bc888f1e7a3abc5a34f3d8c52196c32e80e916b62ddc664891111361e945b54f338c5223ac48b871d0e3e2dcc0e385cf168e196c5ad4f2b92363702757c1c70e3e23ac488891311ca2ddc5b983730f8e229a708ca5d0c520e247088b571d5e2d1c0e3839b072e1c7c5bb8b4b11d6244c45387d516e53abe1c4865d16ee0e645a582171cf1388e5af86bf01a218a4581809f013a024403e8b0715862d3c080865b0cba048c3078b5b16ee29145218a4b15522ab453389f914a229744f98f0316e6245c7578b6f05163c4c1e7836707e20e3c7114f13813e027421084231e2312ac5ab47eb83ea3c443f588e49e230344314807d160e1084224845916ae2d3c7888b5f02021afc32e860f16ee292c1c78a6713e60d9a788c45900fa2c1c32280fb1c1a0054058888f00fe018c20583ed0ea60aaa761ca6714c93af603e8b07019a031c07d4e219c423ad6197888e9c432dec3f588db03ea38846658f149c432dec5b987531e21258e00b815b1d2d1fb629f8b5a8fd707d403280610fda258c48a891d123e2dec5b988e90d763c440fa8b07158e1fac71083e68fd72c1c56387eb111e38861f28ca692c72ddc4b189171e35386e2b487f092c71fb40fa807f00fa018c03088e9065e0f9c1f4896302be0054761888e92c7056c4b1888e87cb159c34383e51939352e269876b0f16130a3f6c32f11762dec3f6895b923e3c523f6c8bb03ea020403280610d76256c48e88e9111e258c00b815b0d0e0fbc3f6856a92c7020403f8b07158e332464d885492b722ec79541f58d121af44ad8b5f1a96388470d8b731d7a2ddc7998b5712c62d3c79f8b4703ea1cac46e8b671b7618bc79e80d11d6a29720fac963169e0cb475e8b77074a3ccc6a58f1312b6020403f807d00c601846ec86550be61c141a983550cf6107c447845911c607d41f78ec38fd60aaa4b1cf331d7a2ddc70d8b731c42256c5af86bd0d123b0c3958b6712c618bc7a0cf3f168d258e5ab8f3d14ba258c5218f3f1d6e2d1a79fc09d01360ef432e8f169e7b027404d871d0e3e173c0e38b5b168e19641de8f169e7722343f84ec392b62d7c7998b571d7a2ddc71086bd0d123b0c31488a50eee1f345a3863316b53b0e79c88a511521ddc3e687cf07122d1c5ad8b4b1d6e))))) (q (q (q (ReplayFast.packedGroup 6 0x2743a68b670c6e243404f88e116fe1b0c7818a6114ca2a745338a9b156a226c4688389073210847884df1814202743a68b6711c22dfc519c819146531a626e860a94672434050809b0d8623345588aab153a2ab45378a5d1e062d6c26c89db0a7d28be4be847116c607d4050809d14662dcc7118b6f145e1e743e687b50f9e2d6c5b58b4b102231a45b385cf1e9a22a44708b730f9a2d6c2e787cf16961ed45b5879d16fe37c436188cd15622acc54e8a8f14de2a347708873169e0c3475f4f4d91d624544968b7f16ae1b0c466830d1e972acc7a4c8731e8b2a3c5464c6992561d32517c97d1c462dbc5198b7308e22d8c0fa8ac7160e1a2445288eb122a24ac5bf8b670d8628bc7a2875118d21db27a2c4d9160e02045b589cf0c3e3a947a28b5e945f22944958b67122a28cc050809b158e2c1c040876b0a8e1d443aa875716b617f4285801b0c3e03045af8b470c5628ba7a3c7a113ed3b863ce87cf1dc13d1655884c509b22a745ad8a250f423cc63158f2989ce3ac62e7851a9c4701fc031808100ca1d4c3f987f10ad2006475a82a892fb11c40fa807f00c62b1c583808100ca25f474e8e2316ee3ca475888590f6a1dac3b68f3109a615a444787f7194f329c1544eb1922a22fc75888e49e5301fc040885710aa24546934e2392fa388c74ec07f01021d4c3a888549c4725f45b9880f16c63a745b58e2316fe23d434486af16ce1b0c4668aab155a29747818b5b0f6e3192711ce2319e62d5a711c471013a02840fa8f3916ce3ca44be8b73121a3a745b58b630d12388c3b587b70f162d6c30f85169c4711c404e80a103ea3ce45b38f2912fa2dcc4868e9d16d62d8c5638b070d1213642698b5b111e145c30f86210f1602cc3b681f30035145e711809d01423ce45b38b5f0d7e145c73b889a9e7324643a64e9d810225f43ba8b7308e22d8c0fa8b070d121abc5b38f291d3a2d6c79c89cf0c3e2d7c35f84e71e873c0c78e860a9e73224c3b58f010ee13a765638b071d3931a6634888e9e670ccc4474f318102019400c81f10ad21fda794cac7160e18dc5ad8e9d89b2223c634877092fb203c2388b6303ea028404e86891d3a1f7441b88350ea62dfc5b58a3316ee3bbc5b3897d0c6e2d6c78cc7c918c93bbe497874c9467028404f89291ddd25f63618b03013e026c04888f7119a2ac45578aab153a2aa45568a6f1536294452e871d0e3e3c6444d83890efe1df433886730436165c25a8575032215445198a0312fa01ec1128b4b0f960a0a78cc79d0f4a1dac77ec4d916b53a76407847116c6028404f809d01361a2474e87510f6620f43b5888b16fe23ac4948931125e2ddc5ab8b670d8613642fb88cd16b62ac45558637153a2ab454d8a5d0e3e071c5a381390712226c3d883b916953a7623881f50142027403f808116d6216c48b874d1d3a2d9a779c4dd0c3d3a76050809f122e222c3e38b770f922d6c31b87cb16961e74749880f082a2d5c488839911362a7c5478a711d3a1dfc5af82271dfa2d3a757c7511d5d3ae621488ce88e33ae45bb865508e13bae40c84e71dd3257c4664ecf81b60e3475b842f1d933b2c1b34eb98fd611c2757c7b90ed525de4bb807a9d3b203c41e8e9c9433139c30848658f661daa3f5c8910d5e2dea238c62916c607d404e809b00c201943448b670d7617cc3f58865025e191432d865d07122d7c5ad8b770d7e11c45bf8e230a2e226c4888975876a2d5a28bca9b153a29847818b73122e25d447044718cba2ddc3228b5f0d7e196c5ad81050c521a2423888f70a2e2dcc3d58e2b1e05145e47b86890c521afc28b847503362334172880f16060244778879d11362a6454b8aa9155a294452186710ce6182c2ce80a700f625e450c8a81126226445ab89d101c5145e5588aab153a2ab45238a9b14ba182c44d85170e39286647b86290142027c727879d1e52226a432cb670fd618a40fa80a1013e1a245a3886516ee19643218b5b16be1afc50c8a2f12523bcc49486290142027c5b584e70c16292c5338ab5110e24a45bf80a1013e027440788cd11ae23fc210888b16ae384645184aa945f2dfc35f807f00c62b1c5838b731be2173c38e8a6114be299454e8aa914ce291c5288ab51d6e182c33888cd1d4a2d3c2738549101e2dbc5b587591dd6223c3fc8ca71dd128663218b5f0cb22d6c314891511c22394407897516e628645178e1116d639b62738e498c162924712ca8f14e21df2708c915114e18a43e187871696223c45f8043068639b2517c4210c862d7c3148a2f16ae3c245a78eb714963b247984a2f8c862d7c31489131e723ae250cc64316be19645ad86290f3a1e843d788a716d62d2c6ca83af16ae2d3c4898f3892eb203c050809f107a2dac273860b14922a3c5388a190ef921965b3886516fe25d4488890d16ae2dcc513c4151d252676050809f143125d64328b7f168e17c45b3862903ea027c04e8689145e2dcc513899d0c822d7c35f8975153a298438f81c716ae246c7128415113612b43d683b31695289e3148a9f15362a5c7088a8f153a2ab45af8a2714c227ac3208b5b0c4e3ccc71185cf09ba38fc392852311ca071c083842116ae3cac716c367169d28be4328b7f168e2d9c31481f50d12245c5178a9f151e29c47088b5f0c822d6c31388e11c461374407883d1c91384654b8aad1486) (ReplayFast.packedGroup 6 0x11c45bd869b16ce01845b98a2f11d6242c5ab8a658f8e28d2517c06116e611c434d8b670fd238945b58689145e18a432e8659168e2d6c3e384e715362dfc3648e4f126e2d5c0e3871f14c2299454e8a67148e2ad4309847513a203447564a9b8142027c48e888a945f01845b987c7145e2dfc538c91d114928be0308b730d1211c43f48e250d362d9c3e38b6b0c0628bc5ad84e70c56028404f809d013601fc04088c90d92222c4428937101e216c5ab8e8b0ea62ac4555876b153a2ab42fb8a4714ba184c38f80d1038e2a6a517c7d31df101860fa8e2516d629c47be881916fe388403f892100fa203c474846300c2018c20f8f7f065a28ba538ce2516d61fa43448b7b08e21a6c5b38f7f14e11fb6050809b09ba139c3f64a71920e37c479f8b5b168e18ac2e784e70f4229c43be4f7f9c4a2dac32c8b5b0f421fa427384710d362d9c2e7865d168e17cc3148b7b120e07d403f807d00c601843448a711efe22843be880f10322dfc710892111d2118c20f832d06a53dfe3d084e71efa1df2538ca6b14e22ab45478a5d144229242918611020e1c927bec80f103223845bf4f57854e1fda712ce250eb211c40fa888f1cde0cbc2b38f570d0d3dee32c8df09ef31a6c2384eab8ace1fc271ec84711c138963da8e250fd21a2445288eb1c7a24d448e893716ce2dfc5ab86c91d562aac5568a5d1e7e2d1c3178ee29d5724d45b3891d16fe1b247554f77866a223a71ecb6f1ea23dda712c7510f6a18a43f486891ef223ac39c8b670cba2d1c712891d126e2dfc5ab86c9038e1c7c5328a67156a3aaa712ce2516f638f45b74f799c4a2dbc7278f7796e63dce3fd8b7a9c4b1ed471289291c9d38963f484710f6a1a7c5b3862916de01fc0408b731c4a23ac48a8b7f10ae1b244098793119a13744af4f6f90ce182a712c7b5114e1db419f888e9be70cbc7ab4999953a26623f4c4710d4a1fa268cce2515651fa65af8f5316ee11c40fa807d160e02040328b7b1a3218843f488eb1be6241c478890b16e62dfc5ab88e11e1222a441b83c31ec203ea68ccf5316ee190c5af4ca7924222a23f4c4710d362d9c7a98b7703ea2d7c3108d1900fe01f4583808100ca3cfc75e8b4701f638342fe80b1194e2dfc4478f610d0e1fa447488e1124238842314ca78c4202c45a7808100ca329c21084391ede2d4a653c621016203445bd8ca71ee63dd649b8e169ee72d3c464807f00fa02040328b5708d6071c1c68f6f16a60fdc23f8e1506cd3dbe4b183ef111e1fbc3434ca796e6329c4678aab155a28147b78389076e0eec5ab8b4b038e3dc618684829edf22ac3b48354994f2dcc03f8063158e2c1c40788131eb6329a68ccb5f1ea62ddc0fa864319ae187c07b8d19097e3632512ca9d1449320e3208c829edb1a6c5b34f6b90ea1fc27b4c8231dbd329e6538b6e9ecf031c1a949f5942227d27b2c7530ed5329e44787f10fe6159c0fe8ca69ec7137406886269a332b1c583801b1a3232f27b0c01701623a5a7afc2170ee13d763f783ee9eb720644098b6b0eb22dba7acc21704f53c4e21c8f1308462dfc48d8b569eaf01f40308f55816a057268ccac7160e34627a9cf511e3539be5638b071cde223a7a8c6a508e13d3e21084829e9b17dc0984f39922e20f44704f11996a292277cc0a101362c1c04085450a8e132c2884ee19e8a282a76ec62b1db939e673c8b46953704c45a345179c3e226a238c47103ea028404e806100ca145c5bd86bb0e9a256c238851700c2019435d8b7b153607d47708f149de3203c3f84ee1814202743a688eb00fe01f458389351272335c5b98b570c3e034479f8df11dc21d443da88ab1a7a0e241d28b4f01f610bc1b3801513ea09145088795156e3bbe40788ce9dc32d6c26e807f00fa2c1c0408b6b0a1620643d0801700321df407d8a6f074a0cb454e88ab15621f3c467824708420dfa767c32f0b3538fe3da87949c4718f444d4a9b83ea0284238809d00c2019428b86bb0e9a2dec54d895b92b62dfa54dcb6316be07d40508471013a018403285170d761d345bd86d311d622445bb893512723cfc5b98b57168e2a6c5ad8df18f9a34aa54dc6331d9e2d3c1d288ab0f6a3bac5b54a338f3a1eac6958b5a945f0e94455835112fb1d94447451788e22d8c0fa80a1013a25f45178b771be223ac45d851716e63bc477787b30f921f2c48b89310f3a2d9c5b58b5b16962dfc5ab86370d860e6444d8a9b152e2a745568ab1148623447118dc916bd145e5178b770fd6145c5ad8e3f16fe28bc5bb847116c61a245b38d2b0f3a1edc5198b6a9c7f37c44758a2f16ee11c45b181f50142027404d8ac7160e3ce448d8b6716ae1364695853f0f3a1f4426e8b4b073238fc5af86bf0c5a182c75fcebb113538fe26c84f70c4217f4055801b1c5b1d5c683ccbd13d707cc3b84517945e2ddc3d58df111d625f42388b6303ea028404e86891a0e3ce448d8b6716ae18dc28b8ef711d2188444d8e3f0842034454b8b47155a03c44f58e2c9a0f28bc5bb885d1be222ec5b186891a0e1fac5b34e23884201f4030842f08522d3c5a9833507d2057c05886209a0f2dfc5bb870f0c6e1b0c68389449be328bc5bb897d08e22d8c0fa86891df22dcc75f8d2b16b61eac7118df1169635c45b54d2b8142026c6954ebf8f3a37c45b587b70f722d6c5a58e238142)) (q (ReplayFast.packedGroup 6 0x2cbe6178c150c5e2e5a595c03f007a1e6a593c389077a0e945ca8bc7038e361a591c6790fe12c7e32c8b1b8f8222aa58bc423071611f2589c75309a62c3e2b384c29617071c1cb8484960f108c1c5822706ca385423e4b0598f21d4c26d8e1a95fb18bc75b4ae5926637ea563c75b1be92afe3cf8d3a94cb24dc5324abb91e23a2a00dcaf500352aa65708aa8954f2b645534aa595a22a9254acafd15292a065748a8094cf2be45334a5996022962528caf114a1293e56e8a4e94972b245254a3995da28e2508cacd1421280e56a8a0293ff2b944ff408f958e023a4fccac713f1278656289e08073009c01c402f957a00ba4efc01d13bd2ab61749008809b009c0264049804e0122025c0270095011604980310089023e55f808e8027004c04740118022023a007c00f011d006e59b801a95532c8c00d4aa79636006a552cb1300352a5659f801a95032cac00d4a679676006a52ccb4300352946599801a949f2c7c00d4a4b9616006a51ccb2f00352846587801a94072c5c00d49ff964e006a4fccb0700352786582801a810b021400d40838106006a01fc03f003500f601e801a807300e400d402f805e006a4efcabb0035021e043801a807700ec00d405f9406017a4c9ca03132501ee52c807a92db2a044b6495195022542003ca95000d26f654a89bc931f2a544c74987952a261a4b2ca9512c9276655389d893772a9c4dd4985954e26124c5caa5131507b655481ec81532aa405449b7955229424dacaa913f125fe556897e92f72ab44bd4971955a25c24d9caad149d0b9e50882e6930328444c041a1942206824d5ca1113fd267e508899e8b53299c2d449a994ce292a2d4ca390b510b9e4f082e6934f277c17341ed936a07b24c0c9b703d925fe4d981ec834326ac0d0497b934e06824bcc9a9034102a64c080a892e325fc054407b92f601ea4b6c97900f5017e4b8805e92d725ac02f495192da017a003c951000d3fae3cf879d0f4e2ebc10b87a518063e8626c877299a71d846694cdd805a33726a5c75b1a9537d60098df498ff00d463f4f9b807e3e826fbc03f1bed3bde4988de498b700a462d4e778ea63faa701cef71ced380647c8e5899f7204467d4d598f9e35626eec3371c0533561d48f9a933b0cbc6ee44f3922e2672189c75d1c010c4601f8cd4840f025c18941cd812e0c420e4c0950391072e04a81cc817702540e54021804202ea011c023040d039601980e481c700cc071422f806a08ba263c03709e5009601284c68ba302642e84cd18eba3342022c01f0089175604c85d48ba702642e950118f9a3b92807c3b712ad402604f90089f6f0ecc7db4f0d8ca23c324e7c03f139d383601d8e0c8bdb02842f64511807e1442284c03f0a11143601f850c8a1f00fc287450b807e142a026c039009917be05085ee8bcf02842f345eb814217aa2f4c0a10bd10c9e04f8326864b027c192432b813e0caa0edc09d03b5078604e81e0809300e402441e3813a078a025c0390095077604e81dc999b00fc66640fb807603ea07ec03b01f9040601d810081ff00ec07f424b807a092a122c03d0489040e01d81028653027c19441df813a077a124c03d0491093601e824c848f00f41234fc1813a3f02727c5871c9d40363e788aaa01718d475b5009858e0ca2803c5650cfd40160ec874ea00715943f850018b7a16bc4444fff910616c44454ffd8646203c4414ffb8aca1d6442487f09ff31d643cd4ff78aca16fa7fac9e70e453fce02381389fe3086c26e87969fdf08543b64a77955229da7f6c4cd09853fae3f885870ed53fa60d783e892e725cc03d4fe78ab21fc27f2c6f111cd3f8e29185250962131a7f0c2e505c60d927efc6cf11a13f760f883e692df017c52c896e951f1dac262851a951b1c8c5468a8f14c525a60eb84a8929b2534003430f861e017c4b489e4942b2a5450a4fdb85b20b5c1b24fd983f207dc1f34fd7911a1d4c3ab82ab07cd3f5668f8eb69fa719944554fd1901e23a27e7c2290efd3f3626b87729f97208c4664fc9854e0f9a7e3c4cd0ed53f1627b861e9f871bdc4744fbf89ba3efa7e0c1a302f207727dfc5c10a7d2a763ea88a6948f2a74523860e9e470c8c4414a6b9e4629aa7dec7d91dc93eee3ec88aa9f7324ec2f288889f6f085c4ab4fb589ae1daa7d9c2f10fe53ec611d837e9f5f10e41e84fad990a233c764c4291771380e120838688cf036c7648fa886bb06c41ae446588ce02242324a43871a071c75b847f1c06290a7d5c6dd11a13ea606d86330c213e9e68c88ce94df1e0c5378a9d1562233a7d2c30d085211f27d1c1150226071c5d4804317f93e8628485ad0b76221235ac2f505551ace35c86b700e109d635986b500e109ce13a82730a8d1b1e36387230b2e182a7cfc49b09160dfa7cec1b508d13e6e22680ed07013e665ed83f717dd3e5e1c58f9588460d927c9c7d51d3d3e461138cb880ab010c02a4f8f844e25743be4e41807a39027c6c84508b6238a18cc319108a22227c5c029005a17f27c4c64d1c653e1e3e387729f0b0bb44414f8385da221a7c0c6430bf53dfe2c688bc9efb118438088e49d5b2cec0474973954a25ca727c4b90ad53896611865917f53886014802d0bfd37c647488e10892251a4c8c07b01c625e45408990955711641c34a9b9e22182a030cf5100c128be48a88e080c3) (ReplayFast.packedGroup 6 0x24e483751bd822e267c52651bb8ff6310253eca7d101146e6681851ea36f07643a451b58b5617a236fc69b0bf514e629c86dea36712f42d98508a3633b544fb51af947617428d6c6ef0dd6439a8d5c5c10e9946a604c809710e5469e04e80a10fd21d2a8d2c43b1042233a8d1c69f1179466e0c0874e83eb07d48cd51a1805200b4357860083eb027405081f50e9d467e35785fa9da707643258ed2a33b00ac0168770a3370274050874ca33317043a750918ea242428cbd0a111a146563238d40a327194c8c8c69b1c25463e1cb9134a28718e48a1515f8b9e18e486686950e461a5c8af518d93761ec4011905085c70b6c171825ea317097c12e82bd040d46263a98c64a30f0e5c0e38482a30b08843bf512f885244ba67bc7b719ed460e32c916aa30325944b5517f92c229a28bed1650a3545ee26f860aa2f313648bbc6410bf145d63a887daa2e719142fd42d985b2097a8b8c6a50bf545be3528e12a297452c05d516d8cca369268cc82d09ca346403c516b89b217f28b4c0990b91459e309916589e2288258dc66516353c2e07886511e153cbe1018f2e936726cc52e5163885223428b0c7232176457e0de8ca2a2bb16b42f5515b8cb2384a8a6d14d0cfd456619c888e901729f440551518d1e45428abc62b0b9e3b740b98722a2ab0cdc8a9c761111d454609f8672a29f010c290514d835e1a120e4c1c9229725b44d8457d8e4615f438f514984861e6a8a3c3d1228b26d450351438086131e29184c70a4941ee01b803120f62c728a0c227186d44ee89d83cea27f2664530513d996a1e0a89dc2870fe542264109088a27310f421d8c7aa26f17142718522a26b10a489851338b0a179a898c3f7225f071c23f512d95623dbe2738f6ea25706640538146a253066c0ca8116a24f004450851259ae6146a891c01114cd44665e49119172d44864da83d0a1733b0c38f46958d2a42e288fc7c719cd4476190888aa237208c61c51198d7a1b248618c14a22f190c32e8b8aa22b384c5ac5113832a1c7a888c4dd0a35443e3a88753185244364118c2aa21730b44098c2aa213089c883ce29119d44160fb82a89b0b03446c251038cca43c2880cbf708462f3283fc65120fd43f607890fca1ff43ec12086270dea439a87ec64f09fe188a87dc2410a0e439a87cc093012e0982786cb4f168e3c345af50f78c9a41e287ac81917d943ce5f7881317e143c63e688a4a1af0f0c86b50ef8c9a151a876c761053a1fca875c0db170143a60d484a8a1cf004c007803ca1cb010c12f50e38ea61dc2870c0430a49437e3a887b30ed943762da8e4e935726ac1e850db8f6a1daa86cc7b50ed926ae4d58ab6a1af194445450d58f6a1f1c869cc29103230b2638c4c518e1434640c8c84a19f1ed45f650cd8b9e18e438e50cb8d7a034466b44c78962131a864c6431149431e5b48b2d1945431631c8043038e045a861c645218303c431050bf844a088463e50bd8c8a17e285dc68b2173172c38e50b79c0a179a85ac30d08f942ce0788380845f098412f81e7045d42c61868b0a99b3336435988bca15f30fc2e78c0099b31d4c45f82d105961dc43f987f709a616dc66c50ad8f6a1f1c84d85cf186d42ae761871c851727ec529828b079d42a626282031bd5429e12281ef0ed9429678e8edca147347c46650a192c22ada84fc7c70ed9427621c8caca1371ed43e68bfea1330f0c456509788720d9a84ac5bb0a11424e56e8b5b0e2942463db876aa11f134c261508d8bce222a845cc7b0ffe3282844c30310e5421e21e843b194542164468380a1071eec45350818cba41fe1d888a8a0fb03441c0494982862522837c65d20dd41ee2e78522a0f31f044525077813202543915075883222fa5b1cb630026003c00889fea0e70c34583507193ea0d92837c3c3115105160c980a702ce0512836c337048d41ae34488bca0d307244a889b09b8b2a7c1138dc4a0cf30444238c0ea0cb41948338c1b0da63032833c6c30d92302a832cc3318321afc613506385321fd2830cc2f0d1a308a82fc6ff0e02004a82ec5af0b7215122e6c42307ee11f22e4c5cd0b92328a82dc5330a6e221282cc0cf08260d4a82bc0db0c25415682a8b9d073a2e0a82ac39507262e02829c1af02bd41461ce804304c1413e619868d184d41360d481dca0970bd417c8200a09308fc3cd5047854e1fca822c5b50fe1410e3de8792a083020c0438704a07f00fc01d8622a07b1fec5ca503b8366040281cc5af0bd940de3198eb6a06b16e4288503398561a3460f502b9d9240aa818c42908722ee2764c8d120523b22817d029178e3a945e2502d810201f4385502b979e27445db502988722342813c5cf0086148a3c5c7030b7a1c2404481b310b21e2c31150258b7a2164811c0890e154086015802906a9407e3b087078662223a381c70701161c0a80ec08701061c2a80dc75f111d40660d980fca02f3b2c1b45015a02a405c31b863d171d405e5fe863b171140566178b970c72301259dc4d50a7d2cbe59d8b2ea0271d6c3c94cc7998e30aa026c09b009940267558b9d071a2e02755c39707162e0a70dc7531d5537ee5c680db177d2cee59d8c0d0c6a2e3a6fac01903fa15a43fc4d879a761aec2fc4d3b8bfa06242fc4b4381ee0e0259fc2c70fe52cee316863b17152cde540862d15512cce4ff868d1501))) (q (q (ReplayFast.packedGroup 6 0x91c1c34ad58fc20f3a568c92515a1009e12a83a70f96009a568c44f11c52b3612a919d005200ac1d0835495930b8416b847c84ab2b2457a8255250e2b3212ac00d0012002c7108a3915aa2b4412a8a671f1618a48108ded15ba226c54b9053992e32b2710cac915ea00b40158ae18f6637aa56ec00d0016002412a8a671bda2b2457a8ad51f16497c56c8ad1005623ac482891111f22a545748b0121be3a4451c872724c62382564cf8b0c524084006800b00120954533925f15b2243c936889b15922ba45688ad5152e325c1b3919d005200ac1aa835707e22a8c4b0847d061a2b341dc8a4b01b618fc5544ac9801a002c004825514ce497c56c890f15aa3e2c3149021233a00a4015926d06aa0d5c44d83f11546258423e847f061a071c56683b915912b56006800b00120954533925f15b22b44211847b94064ad493842559f1618a4810925f15b22b448ce8029001a002c004802b06aa0d5c1dd83bd11420fc45088a4b04aa006c186847b084210bc8298b0115d2071c48988e5090a388435e90b9141911ee006800b00122b7492f8ad9001a002c004919d005200ac1aa83bb1422095400d830d077a292c1ab83f120422b4406d83671db2282423d847d038e242457491a115290956006800900164674014802b06aa0ef45258f8b11420d5c314902124be2b645688255160210bc93b8a95081649fc5708ad524364a045745277801a00240058add24ee3e2c364865515d149de92f8ad911e62b44217800d0012002c8ce802900560d541de8a4b06ae0fc47c58629204227445588ab710ce258423f81c715d2192475b8ae084ab3e2c8ce802900560d54450925f15b22b44034800d0016002412a84210846280c4718f8d11ca48dc41b82ab035e0fba12ac00d0012002c12a8adda4fe2aa212ac00d0012002c95b8a39233a00a40158355077a292c1dd8a111f1618a4810925f15b22b4412a8ae90cbe11cc56e4255801a002400592b714722b448ce802900560d541dd8a11044e40841de8a4b01b60dac76c8a0913e6390c1ab83f11f1618a492f8ad9038e11ec23f81171216095454a92770d7a28bc931c80f24c54ade8ce802900560d547c588a3005a37aa95ad19d005200ac2058356a0a72b4492f8ad9085e2c0448f9052a4771bc491d4a6f89ce089c40c8a6ea5670c34958c5cf10e54a76068929ca55f0af423e52ad922a22fa955c6450bf94aa63df8794a54f0a941f75181a3020112952c5a30ef9414e92f8ad915a24674033800d00160024210842311ca238c50186f10de61b9c82952a3854a116c1f752a19c3a11fa94fc6db09c6182a94ec1b902614a6e40988cea5331f0c455529791a2169c29c5053a0a6023c94ac2f507dd4a4e08a8e6906d14a4664b8a5ca51f09143cd528d905225ca576caed0ea21dc26f6c02d00561e743d38dec888311041b3819d11a14a2e220928981ae0d9a943c02d00564a163e58772a5071a942ff4a0192a228026c0c9311b014a0636991a313fd49fe3218f8a95ab2b5421c86c924ed468632a91a0a4fb0d542438356a4f72244533527993ea0da293bc62f243549d63fd801a891f123c3a44cdf8786337a889c6cb222549ce070860ea4bf0034005800924be4994533527191222a52937cc9706d149b63ce802d00561e7c6f6526b89ce3ea2934c02d0052499e31485fca4bf4674014802b24bd4996006800b0012498644892611529498e1139021197149868ce8029005610541ab5021a33a0e24810525f876e0d5292ec3ff07cd496e32280faa4b30e2413d401d958a2af400e81c5037e172292bc6bd11d13f7e21e8fdea4ab3f6c43952538d7e3b72928c48302e211f2774c6db1dd1493e2248927249b1b9c472524b8d7e4852924c9331181491e5528429066a280a922c43f1fc2233a921c2a50fe538863448e20a473070c3924027804e00ac91c5241836a06bc1f5523f8de232ea91ec1b1025d48ee379808ea4730c8c1425237908a210c04752358c9248ce49c8e16a46303bc0ef522f878a22a28f4c6ed23d148b63a5889d0e8d48ae1868b16a453139c7835227827204d40d281dea44b24b4678515d8a8645742a35223889224844725221835a1a1a8cec88d2339487e4248f3aa43b16d4342521b81b60d9c4f989a91d6d48668bf847ea42f06a40ef521592263b72909c63f0bf548461de920f819a0d4a906c3f106ad482e30892099e221e02903c4e70f52010c3c092058c12148a239c22701b6139c3d480431f5229245268db9133e27d412f811708e60daa901c4eb09da31f2900c41b083a01c2670c8bf117a106c20e8ce09a8f22fc45e876d0316351a8ffc1530d0947f62f28544a3f712dc28851f987d20b2c1f751f787ee41ca8fac30d0f5a21ca8f9c3fb038212128f8c1a903b547be22c83e6a3db2d9c008800f150147ae1d2837ea3d337dc30f51e78dfe214447451e5835603ea8f1c19f18f547861b382e106d1137e26f8610a3bf08ec1d78280a23f24dc88f4dbd8bf617f40c58dbc99b7416466d51dd8ed216428edc4d522ed476600880130075475e3e48fa0a3ab20d43ca4da98bba36a28e9c6230b72273a8e8c63d0c6630528e7c7c70ed54736166876ca397136c43251c98132024c2928b58a38f178c3a751c5864212a28e1c321110d230e49788c2a3831abc34d8c249dd3207c2718ee8a37f) (ReplayFast.packedGroup 6 0xcc41998714a4ff49845fa88f918a14986476890517ed491e5fa8be11f2a2f2a90ec5e512761d3a404c05f14fe20226abc439190a0d944078d56a403487434051d9968e0044009800f149546b687f836506ce089c06d8b90a1ff32b46074ce18616328a004c00919c1336e0048cdaa1f7002490050e7801246b283ac00923b1351e0048d469b7b00246de5041801243ea81fc00921cd407600490fe99eb002467a4cd980123362042c00901093dae004901c81070024041403b801200ea043c009010d00f6004803c9e57002481f403f801200fa595c00916551ace00486b284eb002413a4de58012379220cc00908313bde0048ef6995300246544071801201c235cc6d311991726004803b007e3dac00d92810d121abc54086b914ce243495c926124fe2a8476185c91552189c40a86bd1e06293a2e4c0090d72299c7b5801b25724a043578a81121a498493f8aa11d862a5c2788d2f010e1adc2f586a513fe27e435982b30d1200ec01f8039005e27844ef86030d7e410412a8f030e3e1c7452781b903264af483a8a4b038e070c75b8aa70b922a9419a8f2b1406469452c50758cb604c235cd2810d5e2a0435b8f6b003627e483a8aa70e2a244c35c8aa88e2b002495d46b980124a0435c80830d5e27e435b907503be2a9c54080871ed617ac35289ff0d12006c01d803f00721afc38a8a4f257a19642a287d914220c340988a4b038e18bc1cb871f14d22584242918707e2491c45f891514b141d6004892d20e91c5600492810d4a27fc3578a810d7e1a247b5801b111a00f401f89f90c56173c76e8a6114c6219c7a28dc914721e5c3cd879d0f86203c4398a11061a2a9c4968714a50327e494052c38b0e15a2960c2cf06514ae6004888d007a00fc3ce879f25714afe17f827ea577190c81f52b582fa0572923c42f248d3dae00489f9010a021c004832f111a4a0435986a50d6e106c10c85690eda22fc43e8f6b250f0ac4169528180122314900834509b617fa93fc89b11222a5493b832d154e0e3c55252618012498293bc009007a00ec93f9277001249fc678891b14b224b45338933150223ac932801b082a020c01d803f010a021c5529281140610e446292b5256e4aec52888571026321455888671daa1a944ff87090d864a1c446862706a62aa480580cd14954a1e5528a5914ce0024540803d007600fc313879b15522cdc51c8255157e1e7c94352bd8bee17cc29f52bb8012231404387530fee16243528568a56f0b2415452b5a4ca33c4475891b125a299c552928114061054462927f06a20d6444692b725694ae63cb8a38a56f17dc87152b58012296400d803d007e021401c808713f2294442b88130f36321451c8ab10f3e3b543bf822714221acc18e827aa50f0d7c7415281a4fe1054197895706a62314004832f010627e40c486a502be0fb416486b2a4ff33c44998a81123629644968a6711d6499400d841507120ecc1da839f092228445258aa50f5a18ec44d8a971a5e4a0450188c500120cbc4ce88eb010627e493f817f02be0f9c65482c906ad4a06004803d007e10e46428abf101e204c51c8ff914a149fe004808303121a944ff815f0d8626748148a02a4ef0cb41c148c1882a0614460526d830212a2934c18503b9499e0bf815ea4cb24c46784f5987663d628f1c59923c5498e3ac88470f354986314903f166d2b960048ae4a4bf1b2438e45a38c22168c307523f81b6044a91dc7d3246f197c452521b8cbe41e2906c7d519f9477e3ac884b2485468642388e2a33b245c4715111835603f285cc6d31d4940863df894a9f67139c7c5c6bf0c15388628586269bdb03646f641a18282109c0d04ded8daa183a69fc0f9070d325636d807895f32be41234b01a222187a57cc2f91f652bd625384a310fa24f2578c0d11a7d2bb6369860e95d31774440437d86fa1752570c45911c52b6632a891f11512b3636988d084ab1afc307408f9242229a016c92d114d00ae3e191de805319fc2de87f0804f213437d88e8803b06540cb88d0801b0bb4194400b91d221d44724009805a00340058009005600740148a67011e2a544808af515c2003400580090052299c00e808f152a240457a8905154e009c12a88ed1602113c4758e20811f003400580090052299c00e802b159a2bd494390df011e4984553408f959a2bd44758255122223e45748b01247e388422f8461011d2b364758255233a00340058009121e23d44868aa716022ba4795844f24761bcc37688e305f20dfc1c383a901f92b160ed874c89a3046429181b909a1007600e802915f12af6788861088f70bdc123406994d621ca033c4e7241500a612a919d005200ac1d28354803b00b40158aed001a002c0048acd142240846f68893233a00b4014802b0eea499456c806700360c340348a9f15463d1465a89610ee21dcc3a987db15e2144c40887fd0ffe21cc3be877f0b2e08949068ac5157a121423e801d032a3252034c02d0052499c44d4067805a00ac3b892690ea62bc49328ad90eea00340058009159a28448108ded04aa4674014802b11362a5c5518d2f12c20d541ab83a31496019c58088231d7211ea033c00d0016002481080671c42245c938406787e22b6412a806900ce108422c845f08c211fc20f808f038e48fc5744e2184aa467400588e311ca48dc42281b315bb)) (q (ReplayFast.packedGroup 6 0x24644998b7f16ae3a9470086bd1c062d3c32380f71c4108768d3821d13192c0e050809f00fe0204442888b122e216a4c6c6bd1a562dfa279c75116d61d4c5618b7b01222ddc050809f00fe02043cf8b7309e62632561c0911e29275e0ad83ec8fdb11c43f4862d1ed90b8604f809d013601fc1c4812f01d22d3c1268393071e2d2c7ac8b5682e718c4736409180c21fb43a8875316de02445ad864d0cbe1f3477e8b7305c205cc81642e185c21d445b5875316de02445ad87cd0142026c3aa80810fda193428885411dfa2dcc4088e9d0ece018432f8b670cca2d1c071809f0ff62dec51788bd118a2dfc450892d07e223341428b57156e2d2c4b090b085c31fb40488b5b0cbe2d9c3268b5f00ca02043a987550ad6018403f807d0d7a1afc4eb409181222dfc7848b730ea62dbc03081738ff638e2048cf0916e60b845b385cf0ea22dac3a98b6f10221e8403280810eaa15ac3f6862900c2038c5818091158638c44668d1915622acc55a8ed51e8a3b0c9148e830ff61ff4439871d0e462d7c5bd87ff05ae05cc32888bd125a32845a38b57037631ea170c75116d61d4c5b78f0916e620443d0806501021d542b587ed0c52018403f807d0c922d7c76284e71c921cc448f867f05c22dfa784c7530ea21f1c77ec0a1013e01fc04088851116247442d4ec58c520184050809d0c921d2c5af86bd1cd93aa645082829c7339945bd47ed8fda2dcc03085f9097617ec050809d00fe01f404080650ea21d4c3ab915b16d6142c5b7856b13f22d6c3d08811015a03040558685168e188c5b18b5f25ca1af435f8efc8fdb01842fc87ed0142027c03f8081123a1d443a987631319326e0e38c9a9a573d6c6954e038142027403f807d0102019435e91910e8e2d7c5b3861f0c421b0c71884bf16c615ac3408761016227e2695c0e31199275e33f8b62931b216c442497582b61a123f6c061114a1d4c3e38b6f16e622f47b947eb8f424b92170c6d316c5038e0718b7b11d63d4445e40e38ea2275c5bf88eb16d6038c5b989091202241c5ab8b7716ce3c240fa8cdf0cbe08745a78629168e2d6c06d84e70f42482c1138d591695038e0718f14843b2d7c37691a681c723ac5328b5712162d9c32a81f481bf02cc44740dd8fda2dac06e86311a562d6a06ec7ed16d64c347018b5b1c720344754879d0f722d2c170889b154226a406e87eb22f50376754879d261a38e406887ed16d61ee45a582e111362a5c3f58ea90f3a4c3471c80d10fda2dac3dc8b4b05c2226c54f8db901be1ecc5b98e0316b634bc06e89c5169e03445818ac312ea2d1c06a8043000e0874117830d16ae4c4c6c140dda61a380c5ad87ed16d63aa43d98b73253e34bc3ce8e3901a21ee45a582e111362a7c6dc80df169e2c0c04880dd01c625d45a380d9008625dc10ec303043a097a4bac09d01360e8c09b40dd81a22c0c04e809b0122035406e8b4712ee04dc41083a911aa10c45ab40e39c7203443f68b6b1d521ee45a582e116062b0c4a6898d01c50b8604e809b1d89038e9868e0316b61fb45b58ea90f662dcc94f8d2f01be1ee45a5879d1c722c0c048889b153e2a8c6dc896101c60364021897710420c0c46a82e104bd038e5a780d1013a026c5a380e3026e066c0c983a91ee22d5a06fc7ed16d63aa43d98b730f722d2c3ce8e3901a2380c5ad930d1606027404d80911586036c07080df07262d1c44d8137152e34bc64b84f112ea1fac8bd929f262a31f24bac393043e382c4ba5315887e208446a529f89e24a7a73cc4d31cf13aa63f68b6b11222dec3a8876b0eda134c1088e7993f2031c2fd917108e138e67a98e792322183c7018b5b261a028404f886713522ac45508e390f563aa45b94e398fda2dac986809d0136226c1c48e391e2e2d1a73cce791ea617e273cc7690fda2dac3dc8b4b0f3a4c343018f532322183c4d48aa111360e241ce8e789d8b0e241ce8ec4a627108446851918142027435e86c91dfb1d1c5b34e038fda2dac695c7b71a551fb630193130fd6380c54b8efd1df21fb45ad4ef989e237223f6c7750c063be43e484d916e61fb440c92e89dfb232430180a1013a01f40408efc9c07232430180a1013a01f40408e031dfb18b43188b6716b6464438684710e8d380e3f5860326264c3404f809d113622441c48b7b1c062d5c20a84ad12622dcc40c8e4909ce3bf43f653138eea028404d80810f3a1e948fd8b5a8fd71b245b3809d0d7a02843f58746a623174c3914c5380c6019446286810816314a987c0cd0bf547ee2a291fb0a8d4c3647588f703ea2d9a985c443261205ec6445309873e0d4a983c32f065a2ee4982c3f7176d4c0e3ea83af114d4c06205832f07cd4bfe47a88cca5fb2edc5f18f6917b54bee1868b07178a2f344088429119e4be655b896108f94bde1c1847b07014bd648485cca5e7108c58b9145a28a0f3a978c32f06a24bbe203840900e12a161338a84a5db0cec19e8aa4a5d71f0c69e52e999c61df2973c3bb077a0122972c6331cd94b8e32185f8a5c30bac44252df917a09d496ec40d117d4b6e2f286530e894b6611c8794a5af2f143fd8bc6a5ab246c72992cf258e4b4e38092d188a62392967c91b259b214c965c45111c54b264908d94a58f2d3c008800f00262a92962c7550eae2a9295ec1b301f54aee498832311154ae634d9212a503) (q (ReplayFast.packedGroup 6 0x982030c06101221daa030c06516ce1e741a18b5f0c56018c5bb80610f8e1f3c3da8b7316962dac273807d0c16139c0328b670b9e18ac5248d730a46010c7a0407d80ca2d9c03f807d01021af435f8a3316c5018e032834316be1e7428988931b961ee43d98b731e0202745b7806316fe03743338f531ee5018e048807f00c6211c3f981f11d9e0aa204ecb4b00ca2d9c4868b5f0c56024404e809b00fa1fec5bd9323152e325c9908b4f111e0e4c1978333068e0cfc5a98103025e3c4c74453258d923a92991c89b07120e641ce839316ae2d1c5a78415065a483a780c0910ee1372e04887711b96224c2898f009df30cd422c837e9b970d0c5af8b6b09ce01945b3862b0f3a1f2c5a59321169e0e4c77c8b7f1b96226c481891116f6289c5ab4dcb844e372c54f53218122363298fc62b1b913be60328b670c5623dc364889b1df22a5a98ec6c90c26347c23a531b865a03c41d183828687180c3f4834325c62dda1a1c6030fd2024478d88c50ee202441a1888e8d9b1b3440f92fe880b024403f80630fe623143b881f1080a0aa298cc3f724554c5e26985fea6270334986c3b906a931d62848c749caf085c72b51a787660d428cbc7972323354c28450d983f209126adc21b1ab5426605c8e43023141b693c8a74a05b24dc84c4f79924241ba500c62d04a90ff650083fc9ee703342ff47ed8c521fb49874f7184660dfa78ac3b90cb603347f94a858892238a419ca8510653c362278dfc9d7b0da471d825c9c730afc16284849c13160c2bf872498b703dc05b4a47865a47aa4fcca47156121c676c8e0a88e323fc36189d087a712f428541f58cb23822085c6c90c5e32bc765905680cb01945ad8f7301433dec5bb406587a62dec78a83d316f640b42388b5307ee07d47b88f790142027432a891f126a1d1c5bf8b730d7a10a44fc8b5f25c63e042628e39169e40a45588ab71db228944b080650b9a3d041b3847f01a2042c083862309ba1484438851c80cb11bc031806518b538e64fc847116a640b40fa891f16fe10a404e8f79014219543a386bd126a2dcc1e98b7b07ee3dc41ad906d1e1a2d2c71c830d232e11f24fcc47116a640b40fa891f16fe10a404e8f79014219543a386bd126a2dcc1e98b7b07ee3dc44688ab712c23af48368b4b061a27e423e506d8caa3cfe1d7900c9d7b11c45a9902d03ea247c5bf8429013a3de405086550e8e1af47b888d115623b64040807d0c061c3436f8b4f08de018c0328f3f18b637bc5a34e4ba3622ac24adcc97195d11c60fa83d316f611c44ad4c778cae3c5a238d02d1ee62ddc23889f99c723d02238c09d1ef202847b98b770caa1d1c35e8471205a3dc40488f4113f22d7c4668ab11db231dc44749f99ee62ddc2898e4b1ef23e049718655012202040638ebd0c46273c25b89f904224362725c0911eed11c60fa847116de3dcc5bb891f126a392a238c1f508e224d45bb8f7387a63c6a701c6d31b9131de19a8e0288e340b423781f507a62dec4ad880f03ea3de41e980910142027403e8081119224fc32a87471ee61c3436f85f9111e02bc63b84709ee702747bc80a10e8e02443718f72a05b0f4c5bd81f516ae24e478a4f73911e3de4048808100ca37d419e85f918ee27e20fac3d303ea2dea7b8c3d316f623ac0fac1f50caa3c527b6c3b111553d6e1c7836a99c30c146704f09870241b41c24efd8f6a229a762c4e71d3b345c5104e8581a236ea73cc1f707dd38e604f809b07120e5c5a582170f9e0a1271ac0d90dba183a718c3a71f6137ce10883569a571ebc002c043072e0012519c0910d0237cc44748cb84060972238c33b13f10f4e465892f12562ddc48c88eb013a11c40508a330d7a1d1c1e9863f16bd0f4e46588eb12562ddc48c892f146601f403f808116fe1b4c1e98b6298e7159c33f4c538f7231ca465c47111790f4e04e8471014228cc35e87470c5224cc5ab8b7f16e6024432b86810c7e2d1c09d867f1a562a6454b89b51a5e325c62988c50ace0fc4718880f11961fcc14383dd07a62d4a718cb4707362d7c5bf809100fe01f40408eb916a60f6c0ad83dd01fa27e43f988591bba380e5a78def885e32ba629c67f0102393c62985fe946724cc5ab8b7f146610a45a98b0308e31a7c2384a3396fe24cc5ab8b730122027c04d807f00c602045198b4711a22ac476a8e1f1bde0e241c78399169e2d2c10b82851d0a0cb41a8827b0f3a2dac42c840b0436441474187f316dd37be6f78b5f01ba18a4330889b0f562d6a6f7c64b019a467a519c93316ae0e6c6f78b5f0c7e23445588e1f146646547118b5a9bdf24cc5ab80dd0c6a37bc695c39b11361eac3298b5a9607102c4624ac3837a1c7a4c6c4bf0a1513ce25f851085c31054462421d857e11f2071c38704da0e02048cac316f61d543ab89f9018e02443b18f510bfd024669582e101222ddc3ab875513f2031c3a88b6b0ea62dbc5618b7b01c6027c04d84f316062dcc408889b153e2a5c6b98cb51a5e1df43bf84dd043626345ad8cfb16be1fa410e85ff0bf62d9c26287670c8a173c13f8b4721c22d2a695c09116ee1d5c5618b7b0c521fb473c85f885c302445bb87570eaa27e40638751111a0e241708355168e085c71a498d8142026c26c8540843b1fa45af809116ee1d445b587570eaa27e43a98b6f15862dec0718081043a) (ReplayFast.packedGroup 6 0x8ec1c153d58826104403853d38d0219fc0a9855f00e14f461d883af00914f3e321861ea79b1f6432c83af11554f2e9e58b87071e2e0a9e5c39b072a2ee28f8c74f23e21d129e4c6590fa629c29e3c8bf117a1adc87d42ad85960ab29e2c45f26954f0648993c0a6d74dac4664eed90463bb474153c384220d529e0c30d230d4efe1048350a12b1e5484a879685470a8c00853bd90a6238a9ddc24104661f6a9dcc87b0e914ede3fd8c108807100c2008070a76b103c2068070a767152c65153b19d2222fc20686b2a75f0d4477f8356a55f24bc96f421d858a0872160c2c1255d4eb61c5821f1c154eae14d83e6a5cf0e241aa406180c24b9a978c06125e14b7e03092de8013018400450fb80c243ea873c06121cd41d60309074a3d301848f44d4780c2351a6dec0611b7941060309040a03b018480e4cf580c233d266cc06119b100460308010801f0184007401380c2004a82fc06120bd1ace03086b284eb018413a4de580c23792572c06115c937de0308df68833018420c4ef780c23bda654c061195133760308cdc86230184188404980c20122025c061009533360308ccc80e30184038526787da0f9c0d69266a75313f43cc53a780c202040078013002200fc3cc4ecd875a3b329d2c0610d4e1a8c03853a3819a06142fd53a1873618d444d4a198c62286266dc3a3019a336a09ec96b027a25da9cfc3351af21bb431f80f701f223a430f85bb23de4dd417a83ef02fa057a9cec7550eae299a891c0610026448a756c0610df61bf4756539b80c24e6c38086ff001d4e6e03087010dfe004482f8a66a733238c8478386a72f312c2178bf0a72b338c9ad53939782089c6145391861a097c4a98a091c814e3e21783669f4f20643d08fa6a71b1d243a6858d0bd14e2e03086ed1c0e238422e8ccd0c3d4bbe03092ee99b70184907835519b64e26168818b083d449e0308013224d42fe03083830f2e42fc3ca5387842e0d529c2c7fb18694e0e2db93818d0e33b433f937f82fe481a9bed37d1202240c616537d985e241c623537b920224145f853798c424dde05580faa6eb116c1f382f511d13fa60da8fe8a6e713942e28522a6e322343cb901326df0be4122517da2fa18429b6c0610d5a1ac4038536b9dae1dfa9b4c7f70fe20bd4154536780c20044007801314054d9641b87f10fea238c3b0936385e60aa293fd27f18994d865e788f917bd4d7e030892d1bc94d7653989a90c561b246e4535b844e1ea43c0535989ce18cc5b993579e22184a9aac5b3097a15a29a9c0190ac60aaa9a8c0610abe01c4350814d0d0134563e28d14a69f03dc1c3504b8416412a9a6c01701f94d2e42988e8a40f06ac90353498302076a9a1c1b526854d1e3d98794a68b1edc3ca5343835a1a029a0c29f0fe54cfe27d861ea67b279c23a533b8de24ce642188e0a66f0c54443533581ea020a999c1b1016d4cc62d59132a65f10e41b6532d81ce020a995c5e90e8937f611b8dfca65306fc8b45327846a0a02992c6490c3d4c8e1218794847f08fc100532181b6482a98cc5890ad54ade343867f02fe0572903c0b102b9480e03088e5217e23828fac38d08463a228f7c061001e41d28f2c5ab0b0a17aa8f1c23706fd07860ef81e10302011c09a518f875e0fbc0fb8246a26f0bcc3f9513588be4442898c6ff225f21344705111909e238a882c2fb10a9431e03080110026003c54a50bf83623332847c2f90101414607c862081030184040504980c21c0482f8011001e4b1c01e803b070d11ce31984729bdf0e346f74e5d8c76397281fc8fb26492d0e19c8b429ef701840bd8070948718bc5214473871611ca7abc03724053d4e01a90be946718c451941738f4a05ca7a8c8110fd53d0632d8e129e7b18cc9034f1b91fe463a789c8ff225d3c0648591349d13242c89841c9812a07226fac88d1be92bae57590c69cbb0e6c79e4e4192124c626d7c90f23e92dfe315913696f716f48224b778f6241425b9c7a124512dbe04c91e296d71d748244b678ec23d5a5afc63f233d2d6e19a91ee96af1d548474b4f85e244121e9c5b307a52d2e0f892b6938f02c48f247ed986a1fec61b47e980c200440078013147103760308011001e004c55340a19b5e026a04fc0b12221026e030800f00260044595409180c23902040c011207d01fe1d8916c80cb13143b9406180ca39745bb8061169601fc1cc8b5680ff397406e406180ca0e240308b5b013e026c10b87d1050901960308b5b1ef61fb45ab809116ee1e74050806516ce01845ad87c916e6243444d8a971a5e01fc0408f1a880b0e7c227837e81033d444e3407f96ee01845ad87b716d601945b387c916e6243403f808116fe216440c8b4f0fd22d7c9928abb16de2dec7a884048fd3180c3f4806122f22d6a737c43906c91fb672e80a11cdd02460308b5b01223192050c06116b61fb40504b47874a36923f6c06516ce18ec3f68b469cdf2ddc78d806116b613640328b6716ee24440488f510ed61e743e887c91ee6226c5a58b73168e2a8c18681c712c23a842424e5d80c23dec5ad4e5b89ce372e28d92e9144134d619d888e99f71ee46b74b53837e39725a7c09109a639ba519c7ab19f6139c72d406180c20244737406189a601821a1c7b5146903765bb889116f63d44170409d8d861a3438e407d9a6a226a031c043072e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x139c76b8e8caaa354043b1853709a6521444780b5010a3634231554f97de1fec5f8554da4ea2a52aa5d0c711223ab2aa4cbe717ca2fb45b98bf0aa03022c7279500aa8f04c41b98138aa8b31143fd8c4aaa8702342315541911e1a0433f80b52a7d3cf61138f3caa7f393c25c8086aa7b0cb41aa553b8c7e54d2a9cc68329f617eaa9bc9371a5954d6310861f23de54ce07b8501007d54c606380848a5714aca96550daa1a458aa97ce4f0cfd54b625b8508aa5702c407e55299886208c61d54a7a94e2fc44858c2c8a6b14d42c585e69ed73cac7b555278f864a3aa92c00f0035548e1138c9e9b6f0cb46db5521a40e05f4462542fa85e313c4778c46a9f702b4a7d551f98922fd44898c30aa3b52bc62654b5a96a314462488fb1861546e036806f083d54666288c4911fa2fd2a8bc20d05a514de29b934300220bcc04887570ed20cc41005515980e310c61d8c1718922e64a898bcaa85f23b4a17551381b64d62a88c9431151543e0eb8070aa1b428478d550b85420802a84c45b08ba0042a83c8ef2961541646888cf298a2064a63513785f644daa81c93b110d54060da81ad0d0553fe19b94e5019e083403854fb82f6057229bd4dd0a6e53eaa7ecc55180a30543158c2ea9f7022c046846d29f31d5ca7754e1a99e313ca708c50a9df0cdc44754ad98a2310c7768c3a8a6f5374046808b002a1bec646867f240216cc2db815d02f605f446294ad0a6e17eaa56c4c50eae17eca7c94fb03f252b444e88e0a95b223c19b88e108c6249ca7794ad189a301c60b8c43186230ec519c5cf146507e63cd81f9111d53ee3ab888f066e23844928462a9f333b44478645066e3832a7bc7fb17dd53d69db8c16a9e73104a78c7fb189953be6238891189153b687d88c4a9d71fec61554e9a7262ea29f6c44f27d9539e20c88c4a9cb4f54a71c39f06a153864818c32a9bf224462754dd867632f2a6dc491091a221aa67d4d9299e3132a6cc8ed11ee30c293fc3b5241d4986930927ea237446c62054d792461d12a6acc07182e4f7462154d3989e53464488c50a99f23c461754cd864a250444354c1980e530462454cb87760d42a64cc51182e1b2461854c798521b2460754c59896304c3648c2ca98730f45f68c29181e2eac61a8b91207e42849e054c198a2305c6218c3118764d745b954bf9826312c61b8c3f296e52f64118e48a977312c61b8eed187d52e681e8b92a96f30dc2738c02a96b52cc62588f1185952ce4778907186552c662588f317e152be8dd8c46a95b22448dd54ab982a1b2461754a98eba223aa53c909120e2faaa52c3db1189528e9be8c49189a243461854a19122448aa4fc7fb218d527644890c6a937157c3f85499836206ac1f75497835602c408154958ad619faa49c139201a0132a48c435086e31eaa47c21707660d62a46c7510c4618842dc898ca91706f438f819d022d522611288270efd521e37786eb0583004416051c79276471aa42d2011c9e1a12a41d3e506ad5206475890f12022fdc6f28c50a8ff221c44082e9058e1f2c1925261a4c22fcc4798c4ea8fb01c49ea93d8a64f0824993547b8b1e4f52a3cc6bf0c5a182aa3bc84711d151d637f8701258d51ce4478331066600faa38c88d06a94fc63a880fb27e200543c9879b0f720912a37c4c51d5d51b61998331287551ae322930ea8d31914a3280cd0bf6163c35990fb28cf084c1ac5181838a071c8c05465819a4aaa994d3290905518e3a8879aa8c31d443dc8794929304fc4a4545f921e0e6485a545d85ee0912a2bc70128ad516e08d9376a8b3245c9e354578dfe0202a2ac1af066a0fbc7f482cb0555514e5cc8c49204e30c2a28c7fb17b9513e01e8386a89b0cdc041544b81e2192c3128e0711c21184666544989a61d543b554478ff630ea99fc641267d51160ee84aaa88708dc1c3544188be1184009543f846e0e1208fc5ff023e17e2a1ec7312879321e3e284f9190d50f639585f8a0bf004c280905ea75321449d452a9907a4aa2a1dc505007d34fe2308d3ea873423c3cb4c538ea2314aa12c507089a112ca1254378ff63142a1ac5050f3550ce22183e8a8631064463542f9202312aa16c6b3118d50ae0c081dc8583003c0098a5884c30b041838260a85303dc3135427889a0244196839f089647bc1c1542580225052a11c84b109247baa10c83f108247baa0fcbf7121e312aa0ec7fb17591e4638080f90f22189aa0dc83d124a239aa0cc56726d1505e19683a11f6149d693a8a50a82b1414283800f007d504e0c181daa823004c007801115514f5e19683a127ad503e9d3809b0f12189aa06c91101b93f96121808110a23f92820c2432082189aa05c0a501c950261fa9168a80f1c7c4d98672a80b104c0ee54038f5a2eaa70ec63b0f5a38749e05075908a210c83a432985060a041668328a803213447453ff865a0e848f153fd80e2136c2fc53fb873a010c44d8e4502292ae61ce80431572226a050c795048602829fcc2cd064d4fde2d68508a7eb199c2fd53f38cae4db42fd53f190a2214c8f753ef831617fa9f6c94711c14fae10c8770a0bf417c3134e1d9c3a226a9f4c885128d4f9e22c88e8a6a31ba49a853e586660cc452c53e38d0a19fc0d7870aa7c30bac193528d90564a329efc45311c54f764118172a7b73e34471884323dd4f660648352a7af) (ReplayFast.packedGroup 6 0x571e9038684ab8b10e45e455c397c210e45e555c197c2301c61d8c4d1796305c5cc843913ee0e5465b8caeab7f2f8461d8c431796208c64255bd8d061d1c0d195389cab18fc72a55bb97c210a45fa55b997b610a45f755b78636221aadac00f02b956cead98819102630d2ad9cc37104630faad8c3b706a556a69e795a90c4556be17982ed05a556b6624890f17e956ae42185beab531bd48f74dcb836a372aad3c88f067a0cec79543d9938e18921b7c3d90bee0dbc2c78769200d563637b9573199a2382ac3d57f186231344888bf49fef1bec4268ff6aaff55fc5f9890b185d55fe481890517d555ce37b861ea00f0cbc80355658fe61fdc2b28858a5bb06c48f74b7ba93a299a29acc4f18822ec461c8c472ae62f22236d2dd19510dbe1ec876306de44dc236928716f606d4009446d8a6a0dbc3b191371b1a11b2a73cabb17a511b69b1846c8a6b0dbc3b1913707b2539c94385350be236349b184632a8f248470b54e78cf2237c3f8453587b21a6c1ec836f250e4e942fb84d90ec644dc2c78d8d29ce14d43ed95a12a8d14d63b1836f1b1a44dc3b488370fe21fcc2b282cb0a6a0d64a6d9547a6c6118aa73cd8d0f72211c80f9473251d4d8e447901f0666020a943c0170ace4d8a1b7c4d306dd435e86b927d185a23f45f5527d91f623fc5f850d79866312c4898bf6890f23e447a8bf088cb1a84038436fa9ce06d41ec87690ec61a6c26c85f70be20dbc24387b508ca1c2cac083a52a7911960da86f5111e142c31183791c1a11941e190d7092e524a243c36f07b21a6ca7381b50ed2163c243870b011a5604a728468890f0dbc24383d90d361a942fb84d929ce1da42c786f50a6a56340da95872aca55bc93e8331010a11b2243c36f07b21a6ca7381b5090e1c2c6c79580890f1ecc1b794e7036a1d8c37a80912ace0beca39879a86df0f649d285f10bee1a9c26c869b29ce06d43b487630b1e1a2437b88dd11be1bec447852b012214d43cd954711520dbc2288487091a0044943436f911e0dbc0da957f08c5551e46f88dd036a551c3ed95012b423ccc198957d810a118aaa3c1b50d7a1e743e591c31f06013490b84630022003c8f6912301ba551c72e8a4aaa330cc41998f2aa9cf0f64a7380172af952c6a589518ab37139c7d355918312062c1ab545197b651445f0558d8fb65404ad08464ab03022cac05501874254f2a73d4e707b217dc3b487630b1e3634232956f24fa1034198958ca9cf0f6435387631b965644a8094e7111e3d543438e4f0b6e0234470892108c5539ea7383d90d4a17dc26c869b0b1e1f6cad0959aab4b2f4c06d8b84ab47310c6038c1718762dcc62455a1a7aa523aacdcdcb2b41539e6e583d9274a1a9434d87690ec61ed444795a108a2539c72884950916566c16955a1928e118cacfc2fb11c154061ec87632b221a6ca8085350b6221ec4705501a74a1a9cacf84512a02539aacfcdcb08c6023472786872b3b3ccc0ae559188be5642acdc3310561566648d8de49c3b0e6c70e5595ab2a565e9bd8c4712122fcaacacbf5189a243c6245593874654f2ac8d4e72b1f55ec447558daa7e1a1aac5c1b1035a020c19c80b6ab134f541ac558788d225047c1c2fb1f0556164a18dd8ab07560c61888ff17e9560e47988f117d55606046846caaff223c7998331010955f625c9362aaf70cdc19c8086aaf330c43168c16aa03249442191c2a9cf372c727800f26c710343434dcb811606b472786868a6f24b486b440d82fe06b40ae43d98a6e54046e58763226e0f6426993432aee1034aa8808726c61f1c3da885929cd55de20688df29cf1fcc207c3df111d103634083e10b350f66462840d081e0f6403885870fed401e97783569b97540429b84c50ec61da489b84d32686136426d8dcb29ce134c29b84d9268654043b19137098a1da426d8dcb16f6003c54a90072aed4d8e0079574a00f4d0ca808763226e14dc262876909a6136426d8dcb16f64d9c0078a4f007e00bc4f089df01221af4210879d11ba237c37b86e724c61fcc554853523da1fa414382a909ce18ac15982c7110e006c48385cf0a36288c5108d73136a13c49748a6307ae184c40d881d0d2a455c0cc8ca29b9744dc3ce8681200e53ec0ae85fb00d605e431493630fe6372cabbc46929ca11b26e5c80f200e293c01d803d007e19fc2b28ced11b6498c41b8aa90fd217a400d84e70e9647b42e78dcaa9cf22f4a739576a00f401c007557791ba11a2a80d5010ec652141f0888eaaeb49ec54a5573aa4655c676b8d0eaadb004c93ad275218d5576658953f0cfd554600785b512e9540626d84d32aba5544a8087690a6e55b423680852adf4f54759c3331d6555b626d95512ad71da4a72c32d29c901566208c0518722ec460a8b971046139c02a555598022eb461a8c112aaa2e4aab4cc43179630ec7b48bb2aa8b551462852fd97b24bf45cf556790ae026aab2c44b0dea558e00794a1a942431aab0d42f18a2313447a8c48891f124424755338c4254cc30f555f97b220645ee555d89b2136ca42950129f6554422887690ec614dcaa086fb11be1b9c04d853527aa0d64a4794db076e1f6a87fcbbd21fe2e92aadcc2d185230ac5e09523175155669ea8356aa0f0f445ef54b1a962541c4848bf6aaaf1fec623555589ce453aaa9cc4f1882301460a8c391a1e)) (q (ReplayFast.packedGroup 6 0x16ec28555b9ab4253f44488d8d17ea2f2c794838f2b5b35cc6304f299876305c6248c311e52301aaa0c69b00a94dee07691eea5734decad6527b845e010c05d405580aa466626d94ec824f458c87a88cc80ab49ec262879d2c52594409387c90f661f2caa0805525725384a69958f098a015495c94e129a622447c7d5691dae56fa02ad4d300aa533c8cc964680ab534cadc8bdf188230145d88c3917923054b2384e7104610e447592611f1e01541c88629261e2e5aadcd4d3112253bc61d8c4310465702acdc0db212d563e5ef8c41176230e45e488232aeb3da476b8c84aa831d8c6c653dd97b6310c6158bef175a3c6c5c95199912230c461d8c17180e310c36493dc80ab310461c8c15180a139c7468a730e2e015428d865703b24662a95d5c923a218d45fc54ef8cae4c3a250c8d1094256e280ec08123de0e12250c8232ca5049eb28962924f60dbc09384d9203a1282a4ac5b90a15407695c893d203a136c9ea94952c6e58e4a425495a03a55843b487630f3a534ca8e84db2ade4ae4a35901520aa03ec44d8a971a5e40bc35e91b519ba188295cc6e30c7e54e472785b30c3d4076ab087690ec61e7449f901d0f72534c95c94952a3a5346a3593cb202a226aa4ad5b329294ae695c80cd29dd407649f95610f3a4074a68946b078e4f2ca77901511362a5c697902b0d7a46d41aa85f526f112661aa849906ad525654b8d2f2b7e3eb4467964d25ad128626c95610f3a54ac2504535a7aa469a250c4d90f3a1284a8e954529fa55846f344a189b214d43b487630f3a5474ab095451122128460b8c070d7a18c48178d372c95128626d956f094233748dac3312a8112869ea9539236a52542d5953f0e8e0cc42508350a05f40bcb208bdaaacf0fc405c83568a6b1364ab0879d0a6a54ae3dc94d32c8e4f8e4488c491876305c60395c32b3546d63a291b52a7114d629a901daac22f7c6208bb1189a313c6238bf31792204c75c90a11c8114d6ab094d111222f846248bf5182e2ecc6038c4310263ae41cc86310a2f145c558437597be571429a4127aca258a493d876306de049c26c83750fb640749f154efa5721b8c31f93f5a6921d229f1c0e3066e0ce4aba43758ec60dbc1ba901d81ee53bc01d4375acaa4074ab3957b070d049e3b496292ca2049ca4294fb2a01049e3b484db29ca0dbc3b1927b2c52594426c87db024e0dd49f194ef010e580c07493f4a7c7393c9f1452b816200ea1bad6552b1e559a093d27b06de1d8c3b496292ca2136426d87db2cae049c37294ef010e580c05886832bca16cc3cd83752a79049e49f87db2ac21e74727852b2ace17a4121812728c618a42fa8657101e54ac07e868306721af41bf835707120fc4aa288cd15622adc70f896111362f7c5d88c471f4a2fcab2bc36f0ec649ecb14965109b21f6c6ee96552ace1b94aa056559bba090c0428339070d44068808be2aaa72f7caa9842917e5594e5ec842917d95946b14808b1c9e4532b22c1b32c89379e448964b1862305cae18a970d92379ab27cd7321c159362178bcea95752ac627564b9122226c5d98393179559260d58626ac8f2f7cae29552ac8b06ac3415643abfe2332b20cea517b92dee0088b7aac7f1cd4254563da8fe1fcaa73c89118753a2e7458eb917c2539c5eb563b82f23d52b1cd4fb22e63f02b1bcaf504f212a2014c565005143d687a8bf0a77703749b391630581049e2fd874f2692049c060811b070a4eec01e5635865a0e841a8563389b64f52b18c17d1ea958be198833326c657eab16d3f3078d58a63b1888f06620ccc9b180872bf70214a50559da11e0e1293dc76324f62314b1495fb2c5605f4ace562b8d021a1437d8e4eac5349ec46288bd0ec658ac46c96290fe158ae93d88c50cfe58a62c390faac4f30a44fb8bfcac4b303c75b8b90ac3f300c5ca8bc7296e3ea215fc2bf10e549ee93d95fb0ec64d8aafdc6fd011654ba93dc76306de136c93d86e70d02587c64695fb2c47003c0a89621abee01c2b0fc6e72bdd587641b88e6abf757eca50527bac3a49ec64684d909b61d8c1b7888f2c3e251cb1086f711b214acaed87f32be21f6c199803d010a00e4154831d1eb15886340947729f656843ed561f91ca238c427954a9a73139c69c561da4f61d8c41b8c8d2bb6223c1999574ac374c34333527ba90a1d8c93d561989ce2a7cb0bccb526b549ee44780b524f60cc454a527b866249eab0ac4e726b5584e5e98bbd17ce108c87f5611977637245e1560f9206431a936c18724d941de83b8b64ac1b2f7c5d88c39188e2fcc8fb8bc8ac17393caf286fb11cd58265f88423178d581e04d8b6b165558162af94ecac0702ac01d56018fe20bd43fb55ffabfa20645e3902917b957f65ec9029178508c61188200abf7213caed8084abf3022442c55f7909e57d614c87f2abe7055c041544d86725132af8d4770eb23fec8d086fd11b2498c3f982f1013557be47495e50cfd57b61098350abd71b8c30f55e9862e1292af3c331295157962db8e4eabc70b2c1ab55e1979e10bc5db55df83a64872aeec62301563caaaedc76105461fcaaeac14d02ae575403855d99dae3ae2745cbf717ce3a2c5f555d78cfe572c34255d5a1da020aae9d4fb06ad574660b8c3b1b92301aae7c423179557366088c2b2b7211d2ae5c1af29f557265c586311711) (ReplayFast.packedGroup 6 0x161404294ccad531a1c2c492ef2d4f37fc1f682f305555a964769568ad474e7444744ef87a613bc01f56a18eaa1d5c01d569f98723a34620569d80260564343569b908a239a818d03122015a665ed8be317b22f3c7008bb6a38b47140385697974a303c76f8bbcaccf401c19782c92ccd573eae78be0ad2b20dc63c5693980218dc6155691807e00ec312568f8642100c169568d9856244c5f7568b8f8e52d2b44cc3d176a31145fb8bcd17c6548cb43ccb71f2d52ee5d78c37178e089ca5d535793ee139c9ab56858952227c2515683865e47e2b40cbd117462ffc5dd8f9717c959fe17a82f10f3559f64868bf0a66f211499b567b82620f1ab3cc33b05360fbab3bc65d261d56a632195a8aa9355245f7567587ce0ba42525673863612a2b38d58318a230cc4858bf6acdf2334411965ca7734ee43a344a189422332b36d41f189e59ae62388fd17e5507e243941eacd359a46278bf311fe30bab34d66911f223dc5f55669986624445fb5667a5de0f9ab32c8d12cba3a949cb5663979210bc5f9405589a6015262fcc5f2cc30e3c1c98ba0acbf16bc2de8886acbb2fbc4e88bc4acb745340149601002559669ae89f6acaf24747c64d139a262882b2ad5610dce528a7aec88d0cfa3d727e4c33b1f9157c619d95f0aca31bf419e815b25465542b25d5b3119956de42289252b6d591e33f86810b0e054c0385645978a10bc5f756418eba34d2b1cc29b040158de61b88ef187958be79486092b454936475924d294558a6624881318a14e5e9cb8bc6ac2f2fb42178bc2a75701c420093aaabe30a9c1f7405580aa0cbc99e55c9865e0ffc93f55c589b6401aadfd3ab00e1542e008823d2a15533642d94ccaa17542c0085589996a3da2a6bc6e729ad55063f8960110b154e6b2280fca047023481154c1abae17eaa41d48318a1379e121837e954f580c97b405580aa0dbe352919880ab01543e687cf0f6a1f1c3b4876306de136c6f385f10bee2a9a714c4391c5232128dac8190f052a9e3ce8aa7076e5622553c69b296a250c6ec877711520e24553903d2502223a81ed4b5207a530278fd5d7290a393c04594fa9bcf136c02a87cd0f9e1ed43b4836f1bce0edcab794e527aa0d641a885f5019a4f9494083312466280c5278a3914222aa45528a4b1502139c21c83910215379e02a87b50f8e1d8c1b78de71e3e46d2a8fc5e9011616bca9c551397de2f1461a9073175946d63b49485229a575c99e96310bf6228c1ac4f1fac0200a478f4de780aa0dbc3b187690f8e1ed43e68d8d0f9e1e741e98de71c9e022c2da85ab236a4f3ca8985f511460d52a89d4b10bf64c3c06781db0e8e250ca6088a9071240f6a4195b31d162ac455b8ed91daa2584b0992fd25ae4f748188caf2079520e5f18c3d18962ed45fb91f717994cf63b1888e9bcf52c4553cf33203e2a9a1b7c0551bce1ed41b74de780aa2454731436f80aa1da426d836f1242379a896cbd117b244b45ee4de79c2e0edc9ea85f506b10dbe02a8763111e1f3c3e3836f04a62dec6f3512d97a62e145db951317b5396e5f684231785379e6c68f3306622a9e5088a0300362a945538a3923ee2a525bdd4a72a3d094e48f924c80ab015435280550be2163c3b4876304a61ecc3db85f70d362dec6f395b9180a311c61785cf189e2f7ca51868917e610a48968c2f29fa305499e925e9bcf2dec12987b300aa1edc34d85f70f7217c42c787690ec61e7472d94a32a824f54a7294fd1bce520a72dc69b0f6e1ecc3448e5b225b54644474e5ba946534c4488c17189230c46038bf52b761b2499e921496f70dbc02a82530ec61ecc34d8b7b0b1e1da43d9956f28e6579caf8954c96f7251c47288e30dfa1bec42985ef801e2dea129c0550bde094c34d94e084a717bc02a85f10b1e1da43b184c50f3a396c3e487cb0bee4e9434d825317be30e46278bb12b722fcc214912d2a320d5c1658d8d1792089c7cb89f1196a1dfc40787f31d063102896cc2f180a313ca7e8c15295644b423a55b9aade55641988a6684a71a6c9d2825329a62244a8c954117c230ec5d98c31180e2fd4add83570c6e0e64165889b152e34bc75c8d0f101e1fcc6215541aa325562129d4fd29a6224461d8c17176630c460384e70d92574452489a91ae632d455085210f02094c44d4e5b8bde01542f8858f0ed213143ce954117be313461c8c4f188e206426c87db180a17dc34d8c2f0b9e396cad095012a322fcc7d68355261a0fdc55b8389172e25847894e5b980a53f472d8c14aa8317bc02a858f0ed213643ed85f70d365684a6988912a0230ec6248bf51862301cadd8bcb0c6e0e3c55f4ff790323ae22f7c0550b1e0dbcaa086a7274a17bca5195c52b0d17be1b780550be2550426c95bf29fa14349d285f70d4e163c34487690ec61314adc8bdf180a30e460a84e70bde1f2c5d88ff7179257045f995c5a7aa5712ae0cf972c2e27c27fbc00b111e3ab419b833901093e5e1138f968bdf30e460284e7185e1e743ed85ef188e173c28d8a211ae6338c5318b730e4a56846208bf31fee071cb17930d172d56e61b780550be2550426c95bf29fa1d8c3ce95b90f965702ae2c321124a12a425283b5209a002aae0c8911b1a30ec60b8bb31796301cb0c964aab730dbc02a85f12a821364adf85f70b1e1d8c262879d2b721f6aadfd5731f86))) (q (q (ReplayFast.packedGroup 6 0xd4c05b83f1082603a45f98b97061a10a41cb847c95f34f8ca7987531a720db4ab0837d17be0cb461c8c471032233c75c842117e60e7c57c837ea9e734e41b6951ca7c734e41b68c4700aa4f8c10b90e329e54f8e69c8bc918720db462388190f3a0df45ef9561190a2ac476a8edf176134e61be836d2ac201543ce93e311225bb43e882172a02301c06380cd2dce2e6469c8e2307362fd4a7286a32bae156c3b88757152934e661d8c4910322a7c69c96d1196a1b8c4ed56ed91220db49f1956100aa1e743ed919318625ba4b7096d12dd71d4c6c656e98cb6318ab70cb990c7613bab68cc3b1892206454f8a97196a34bc3be964b09ba1af4b6894c89ed718a46c696df2dc252343aa875701ee3daab73c21721c55b96074803aab1f18a46318b2e954f0cb43b883550eaa1d5c55349db9b1a276c4f153e386da55841be80550f3a224461d8be118922f2c40c8c8515623b5470f877f044e2ecc3e893e3180e51945cc83951c455596a0e8bae95f32be4ac7823d2ac95b8e313852f0c415b8637196de9a7330ec6038c49182e206469c56df8c52187c860862107a6405433f86870d42481a1b6c05506da1d4c3b8821906fa08449b4855f2d4a01c2b6ecf3315495a9606796be8af7099c520857a9b2306746c8558f83ee2be216cc22505b10db61be958f29c249841b694d29b23065c08b457b8a42148c2bd85d486db1f2c3ce836d189a36445d98c3b2d4a2f2cae18a750726089c838436d8f961e74476836d1b230e7cb69436d97be2ec46208c3917923da4113843914ea27d41b2836d07120e440688b9703b23642ac7d58f29a55b6e31880d927f55b5e0e08ca2ab1f0df43e487cb0f3a563c61d8c4d1886301c7c796d72da55b6634d94eeadaf0e241cf83a32b762e6468796d59a6e388aac7c37d0f921f2c3ce958f112230145ef8c391882208c5d88b7515ee1e74b698d8d07120e7c1d1939d17e62e5c0518eb907ee10a45588ab71daa2584b4f8e8308fe139427081bb1ea55b4e1968d8d0eaa1d5c3b28aa728e15b464f18d8cab1f2244ac7539791a223349cb88192c2d5b3ead988cea8670cd4a1956cda74a4802b31d663189d5b2e9d28680abf7002c3e487570eaa223437386f72bf6056c8fc96b1a74a50a2afdc6fd0df657eaaa8d5511961322eb588c8aad931bec99c56c7980e139c60b56c58ac21a1ab61c843110d5b0642188e6ad7b11b445e437d86fa5aee3528b029c97392c46649d7867a275a1bececf06f95aa62b384c30fe216ecaa0437dad520df4aa256a986fa0154b54951d0eca1d5c3aa8891152a031c80386a30bfd5aa61be95612d521af4b258ab11c3e54741be80550ee2085c3ed82192ac21e748c993a50bfe45dc0668c5909dd5aa602a877106fa547410b87db04220864ad995610f3a5aec21088cf1562387cb5496bd09de0334b5fd3a50bfd5aa6197815b2d5232c2b5ec629274a1a0433f815300e2156c2c2803f007214fab5dc21104320cbcb5a8891274a17fc54a86810cfe156c7bd56b98d0219fc0a9855b00e15ade6218f0718915ad60ad84d1196132066408086ad671d1424f8746ad570ed4a3e5123801e448a1bececf06f959ce0088013001e50443188a4ea5db0cd497652439076490a232c69d08c953561e986269c43004c8f78e2098b7159441c87f086fb534c1be86bd0f9201543ce8c5b29aa30e46028c41182a208c4fb8cb51566233446b88eb29c24984210869b0dca1ba41ff8c890bf2056c3999673224556262229672a9ab1af4a73889129a94b1634d85f898b70df435e87c90f9601543ce86e329c20cbca329015258a30e45d88c411dda089c5e496a302b6031c62d52c5a8ca1af42778a971a5e2334962882329cd4b164488c4289df226c4488bb3073a2e621bed4d306fa1f2402a84ef2aaa50a49d282190ee24b149ce54298bf217fc0668666a58b4e9410c87710eaa1d5c9384af59c962aea277c7c900aa555457a94290d0219fc2ff84ef25895556197801502b632c406396a90d46533610c9006a8532bd4340867f0bfe0f4cb558771043208447bd855b14712bd619786a3274a4bbc10c83570ee217cca1444ef86fa53843e4805528ca40543ce84ef0f96415444d8af518022eb45e28b93044e2ae410187710eaa1d5c5288cb1018e1a8c8034af5952e34bc54f8cb5065e0df4a70879d1d1a343c26e842115ea00540ad8cb123f25aa257ac05528ca0df43e596ab0ee208649d286810cfe17fc0a98fc1299a0d341a78af4a8535a8431044ef9eee1d543ab84ef13c750a4b5544d1a3f24e92103c97313c6081a1bec0550d36270c658867f0bf217fc0ac85490c52195c31f80fd258a534c05c87c90f961e741be88eb11da30ec6218bb3180e305c5cc882309ce0e7402189f714e6390c38b84d0a58b4e743b8821904223dec2ad8a6686fb0cbc38787c90f9621743ce92c5112230ec5d98c0717320df41ce8e2286fb2a847218a971a5e2a7c65a8d73017256245b68b31180230445d695551726325427380431a2e148c2bd837d14760e7408a819d12e620bc3be5589952e34bc54f8cb5153229dc19788231d06343c3f3821b08420a1c1c2834b07cd4b1682a888f11361d543ab92c5153e28e4528958914215ac62b08086ad5f158400956ad975230ac7b48bc0ad575a8431354cd8432084403885570ab6) (ReplayFast.packedGroup 6 0x1af44488c3b1766301c8638c1709ce21149108ad117964d6c1c98cb518c15cee37386f70ea620dc5919428a44331545d98bf50732226c54b84f12ba125763e480550186257407489172e623a447498cbb19521aa435582cf05a2179c3b888870eaa211400597290ad648824aec0c312ba002ab9cc6810e9656d60d181792b695c8634d89c30bfe1d2c0d194faad630864b5855678b121a1a4aec0c32ace4b7421087c90f96224461d8bb3180e305c27397211796089c1c9895d26b55cde41b9732aba71d94ae98680aacf030c492892308421f243e580550f3a5cd49d286a3112230ec5fa8be11766301c61883990c6e226c54b8aa11546325c72189611f2e2f2cab38b9919b70cb466d5567838e010c23f811904320cb4ab357358d0217fc0d694fa85631d5c15857338ea644dcb35c7f308db2d2c3b8412d922e11b47484129825204b425556519d5a211422d966b2ca20cf42685731922e5c42b97c6bd0e395cb67cb8bc8ae4b118422f96c9224544ee1fb89b522754f6e19a93daada32da4b688b58a7b711649ed9398a5bb1bdc96e972489a319ec268571b97ea30c45e58c172e362e6296ed70f2dc65b24005884525b95cae045808d1086118c4735729ab6a004c74b5727ad5e15aab92c6f72e1e5b2400588452e3a3882b90d6c92e415c8e22f88e2ae43238400588452e3f1184863571d8dee06c40d694d50d0d5c6e0e3923e839b364402181cca9ab5b8ca6a571983ae1d2ab8bd04701095c5634094fb0bfd5c4eb8886fb0bcd4d96036806f26c95c4641b88e0acb71d7c2b3965aad4b01acb52570f8dee23829b2d36500e15c3622986fd11cd5c2e075803aa6cb157c9b24def95623b646f74a0f941e343ab84c2f103ee0932b83c15b010d5c162b38084ae070b44167827aae03155c2ad8510adff17ac29f5519986218ec5cc547b8c9e5194a3d84cb2a3151eea328f4128f649fab7ec2a704013fde6248bf51fee2f82b7dc18103060d4a7e2cfc52a3144ce44391330fe95be649888c6ac730cecb1c56f786760fb2874c1b521d15bd617983e8ade70a5c1f356f18a920a1c3f351ed802647b2b77c83b20c55bb65fc86c917f95b7e04c80950e493dc619b8f70ada7179c7c156d18132024c5ae84e70a455ad61dc8b96ad47101c109832f06a15a7e043856aad331d8462d96990021506600c875f28315a6641d95da8aa724ec2a94045808a1492b49c3bf03b212b25b3c55f16cd4cce19e96b52666003ab35d0471c36299a823c761208d59a619e96b489db20b4276877cacc31a94a7653d3a74a4f4aa8bc29d2a2d520619792ef2901554e2af85e109aa1a8c2c854f3812a025c2415127801e449aa40c3e907ce054ca4054d181a2044a587c75f161d520614f8070a83f00dc01a8780a7c7157c2c852c58ca64b128d3c1a302f2076a7d2c69b25b53dae0688d829bcb034408b4af98fda30ea1bed42707010dd61cc839b17010db631485168187030c1b68c4f06ea23aca408de5189603a4b344375818601541be80c306ea015420a8af90766085c1a88ef7911a1dc257cc36d01860dd47b58bcd187a311477b8c4b1022313c3ce87db176a3b7c1c98cb5153e4f8c8b7437d8ea60df44ed437586da0dd4061805515f2085c7d2877121f61d543ab86a914b234e606385fe95f32be41bac36d189e030c1be83749a3b347469c4375987a1f2c5da8bf717c60e643ce87c9181203a4619863711362a5c64b8f97179a015435288c506ea2a9c7e7c34f0bfd0dd61a585fe86db030c1b688eb1bca59a4074941f2cd50db602a80c306ea1d4c3b8836d06fa3f3c20a8d389f9f3e9468ec2d10ea6084487d855f26d10dd61ba837d018601541968f6b1a3a0e8410b83552c6a43ec35487710eaa1d5caeb96030aae038c6ae934301213dae196839f082a0d4469cc2191952231268ec36d15f31f6c0618fa521f61aa469c88bc928b5b7ca7e437586da56cc1be80c300aa1e744a28c39188e2f7c1ba8c41179210e43e88c85180a2ac45578ed5136a5a7c3bf8fcf0ffa1384272822b042e311c5ba8b3915ee1dc4446939d0146001c3ff813d07a20fc48d38fa4928b0db41be80c300aa1e747b582170ee222344a283b31a392516ad98af91562387c7d290fb0d5222f44a296d90bf24f2c9f1c62911353e9646288bf0d3e25127b5c36d01861f6c35288bd118a105469cd19312892be67d6969886db030c02a837d06da1d4c4edc77104320844654960526d10db606180e906fa3bdc3e487cb00aa1e744ed8d3906da1a9446285ff06965b4a1b6caf906d934e635288c50bfe43ec1a780c72bae156c3b8875714712be657c8823175a2f145f796932cc23e5c64c889a95f33eb45588ed91daa387cb4089f72d2e1a94a6849db818603a41be8ef70f921f2c3ce8af716722dd461c8bdf176230145f98c41185e554c21488231a1e2ac455a8ab712a63b6476a8ec312c23e5cb4f8e83230a2f24270821b065a2be4b6989db26365a8c1c486bd172e028c0218f13038e001c13083f50afa25aa57ccf6b29f90db697e8ed72d3103a634f8d088187534c02a94f32dce4f8c1be8d3917be31341b68c472ac22ec457c8ab712c2030c1c4839f17e60fdc7d240c395f22adc4b093e31a720db4ab0837d17be0cb45d894f30ea6311c02a96a9154e0864108936914ce157c03880c302a2)) (q (ReplayFast.packedGroup 6 0x4d0ca7d963112f9550e61b952197e22f1c7cb8baea9ab30d45f78bc51f2e2eb24bec79d111e1d94ae992e707e2226c54c8aa3136a25841e88bdd173e517c5e746ab818609e41578681025a276c34f895d0d5623a43e880550f3a04b4061959918b204ec10b8421268653ec77b930d06ae4f2c1f8889b15322a7c4da8cb507a225f2914cc2b038e2e4a4becbd917ba2f445ed922917a51aaeba194fb0d53085ca804279825a0abc4ed80c32b32015465482790656106c10c8771111a1d543ab8f0f11d20d5c1e39573017e020a195cca90d561aa4acc97432e8a2384b94832b11765d04158957b12f909e66548055042a1dc447088e9117656bc15882791e1d25764ae86810cfe5484a6a495d81865c747e195990d521aacaa187db2dc6481c343973f1ec22572b9fcfc32e8a03dc1bc96af197a00eaaa1c8e111761aa46548fc32b3201543e882150ee2550cad7888d0eae5cfc4f182b12a6609e4135861b07055d2e3529714ae9344144725631ac622312738c4231ce15d1e60788111825550e6548fc32e3a55ca7b0c08b2a852576b71895d0c9e3d8407d574588be23a2b8ed71d1f855d0e23088e8ae83022c00b856102ba1a1a4edc2af0ea601544ed573d918a1a04168817d00e11a7e34f8d9eae77407c041561b81ba108c9635573ab5e118a9c0c7fb24b33e64a8942afa4b20abc02a812d27024d449c1c08b011221529c0c2af00aa030c92d88e8a6a31a6cb8a525b8d365cd292cc2af025a3a5a889c92725a13dee23293510cfd3a5e02a91931ef61f6a6e2c5bb27050abe157812d2e76496c42a808924b21f6c407805501861e74b8a86a31d2e444c2b58755112230ec6188bb3182e18b4b748d8d09de37145e5525b825a49643ed973b055e203c061808b0b7616dc9c0911380aa1e74b8a86870d121a9c09d94fb02ba17f405186290cb613bc54f8aa11c3e32d4761889118922bec5bc8c3b18622ecc6218c1717323c1ca4491851eae1b2c88980d9037a25e292cc2af025a5cecb0d885505de0be404491050fa201543ce9715274a085492d8c551122312461d8c31180e305cad185cf09ce29cc65a8717153e148c44d804124b1496e06180552e2a1a8c9d286a70fa223944a3973d2e7e223c7aa868707a615aca6a9573002e496ab9fc755131a15ac9c0573da1860e9c02581dd2e06128ab0dc2af0b76030c2db938101161f4402a97150d0e1a9c9d294fb1eaa0854b0d85fcae770abc061884f109a1d4c02a973b11224d8c863573ba832438cb89c2c919393dee9f193a52d9617fc33f855f1ef54f8e10a90e2855f015409680c30f3a5c7c4488bcb189230ec61882af18864f8c3e88bb32a4632d454f96e92dc14f8e09688911862301c31b87db055e30ec061971f179601543ce93e3182e568c2738a73196a26a454f94291f52226c3518b99071e0334ad08bf4a7c7015409680c311c23f0c4a3849509165cd4228971327490abe02a812d055e1f6c3a9972d2e765c52157c12d00aa1f44b9e85ed055e143c3a9972d0d024f8cb8a4f0f911a3c3ab35c7532cd5588eaed962301090abe06188e1055e251ab9ec75320055ceeb968e130d0214ec29793e2ae5b4e9487182c90fe54f8e58993e32ba90abe7e182af2e3a1144b718e20ae3f4fb44745713842a0ac6871877105620b4a9b2d36511c957ee47282fb2e3d578e4269002a6cb0becb8e96e3199a4e0c8f74e978d461a9c320895dadc655cc90384f71d2d21f62288453218d1b8618e84a285fb157caea42af88a25c748f7412d818601544ae82af025a0bf4756845b2bf50bf69b282af8f9225746028c3901861b8437b8c1509ce3ab442286e729fa1af43e58bb100aa0abc43e8bc905fa4d6a43ed72511c50abe4928bf311ba21f43e48c050dee30542738ead108a1b9ca7e86bd17be1f2c5d8879d2e7657045e482af0436264e3c082fd94e626a46e442af85fa363444687570eca4e7415780c72bc52516b968c388dc3030c630895d1872030c5ef87c9180a1f2c5d886e113262f244a292dd182a139cae08bf32d8a448c229800aad8b211422888e6928b257406186e113262f2461c8bdf0f9230143e58bb1124a25145f98c1514b7139cae049939326002c23091229327117c005494592ba2f7c62680c3124a2fcc1fb88750dc230e402a971318821f2c5d8879d1f861084b8e912308be2f247cb89ed13e226d465a83cf0fc23b7a370c0c32d92030c4218593011a022c4ae8c4d187201545ef87c9180a1f2c5d88923124a2fcc3708c1509ce2514ae08bc8928b248c045800b2e6a1a9c4a2888f2af63d54b6249458f921d949ce80c70bfa564c33346e197e630bc5ef8c05119219a43018fc308425cd4231868906b625148618b97038e0e5c7448043141228344cc8ec30232045c38f948b014a1b84072899314b55c4e3e48753106e5cdc3b888e71f86248cb58495d92ba5c4c06186fd0df65cf4061812d1f1a558ab9ec0c3025a015446e95fbabf63ad2b89d36512b958f622d9562a9431174b348082a6cb030c09680c326ca015475a95fb2c7a555422d845d294158f606193650eaa1d5caaa8086a6cb1d4c41b87f3053e4f4a748c75318b52576061895d18c33a44749841b19512576061895d0f921f2c3ce8c60a4431d4c41b93652e261fccaed963d238656dc1544c618dce1bdc62a86fd0df6) (q (ReplayFast.packedGroup 6 0x48867489220accb2324b32533382b64cca745c8c91d1555de3a99576ae5b0e7cbcb55bd9b1e56f24d1c62b134554e601c9538aa1b23c4a86539187164e42553c751154d081e04b8206adb71ec4b6d4ee78b6e3b9ab3ac4452ce95c5e19796a6a49b4934ab05181803e46020fcc75d03f14fee3d893fa957318f455c540fa3de503aa2ac08928a9524e8b69492a0931bfc82456e38ea65cb295cd6e325715a3e037968eaccf01bcb334f1f8bee3c7aa85c3372a154dc600c9370813b23c404e539f88b24e7aaf5c84f2e2d444e3799112a3d71dd48f5544b8c7e57aa943d28718e53a6e3ae8e9aa68b1d449a2530b8dda512a825c75720953ece3158fb291830cb49854497892e23028f4c92723d140c61e49030ad8b2494b6249db8eae276abd7c6a50bf136de1cf8db6aa57224ca9554878dda521a9e1c33127854d4e0469352a3971d448e5563b834658ea961c4b925855eb604a80970909206e40d8c7aaf57209cbd4c22b0efd5e9e3648fca9a3b1d4c68e876caf4b0ef4bcf5689987a5a243d18bb4af473f3487d5625ac4a2f0abd0c21305015e7e32888aaaf3b222c7ff85e693432f9c47f8c0c828f26840a3579ba5ae2f2abcccbf718662e6c8808bcd176a5d0c74456918c421d4c447876d016607ccb485797842e58d424e8284af2b5e543d487a1175d5e5660187a317455e4ebc38217050a0a0418b824caf232f2c7cb8bb2af1f2f047cb8ba8af1b53ac616578b927228d2bc4c2172c695e1e1088d76abf3303c6098ba50f4657e2bc2ce4f0ed55e0e3d18ede9edb198c7b65781859a222a72bc423038e036c1c68e7d13e63b647218a09022e4f04241804117660bfc72b577fac025df65a587f6aef7054405b5779877a45b2a6ad5210ff65352bbbcf6111d15dd644781f30ed95dce1e2916caee324744728279114e332c4218ad7035a372c34086870b1215ac3aa888f067e1dbabb7ce151cf95db61d288a69cfb0e3473e5483a962520abb5c74d0e8a0614bb4c1a503b55d9e113920aaecb5d0c9e0550785a201c242ccbb5212e2e7213cc27910b2398c352889d2a0d5d7e614891317d91aae00b86ab0d0d5d769748a8710e55d3602a95bd8f9e0e945538d8caa3f547cade4e8588423a12afcd697196e43fa81ec2f7049935fe624881918a1341e04595f890b309e402a88592ebe216402a8d0704f25d349d2821921c635fc44f83b72dfd35fe9d280550432438c35197632d4a5d840638d7f2eb93c3e5ee8c13175e300ca5b8bc72b822fc242cc27900aa5d6c3e787cd1a0e5d343ce973f10b23c3c1c483b7077a40f2787c0552ec63c3c69c85ff2e2a020c3aa888f068e1dc2787c2792e9a0154bad86a3274a0864bb085f31152250c9ea8f0f0ee15d8e3ab8706aec30864a38877090b3015442c575f8bf25cd444e88e4aebb020c04380852e515bfe47288e11ec24412a9cc03f010e5bfa8f5d5b310223112683c279074a0cb402a87cf2d4a2a9c9f593a500e24b8c69c85f90cba341c20f835104224bdc01d855b2a71341e9f593a50bf2197469c92e31a0e0cb41d292f723d603f2553c765154d47ae1968089089a091c8f5575b8d3619542fc57599e1e4faaa92c0112a495d5e3fd9259a4b22f6a902d2050ef95d563fd8c00acd733e46dd821b084255c464f48598ea61dc4b54821904224da42b288591e66021242cc8592cd55d4e16682cf06ad5a1eb438edeaea324846e0574f840602e4a9e574d8f8e09e293cca750722036c93c57439c2a3e5aba0cedb06d55cfe32191a29347139c4d151a3a3461882b98c1c702315c86273862b1c9159f634d86552a0f01542fc5351802e03ea8d1c61f07a625f274bcc191046304252dcc0110463022158cbe1180e2ecc5fa8a5b179509e6061827911d60ac474b91a32e624d446238c2f122656645f95351ae62541cacc93509d2f0ac413c967d1d2e528ab71c45108a621f4008800f0026240400d567d856209e447597110185574e47588e72b0e5b14b86887d0022003c0098a811206448aa83c90f122230b29a8d67d17d50ac6158827911d6398a6e2c8e11b8a2392158d3510f92030c13c935111d64b7402a95072b0e5b14a1486a3274a0c841585507a4b621dcb9042b1a7aa0864158525ba4b6239a9a8c27926a2528a9bfd3832e194d4613c88eb0186015492d93512706239a6e2cdc522090cae34d867e84f304b413c8c472ba6310419594f092fb19fc9bf868692bb036c1c883688657574c02a812d12fa09e4061812d2ba61a7c6178c4706561f4460285cf049e56645f98c39188220445ba8af70f3a58c44ae8c1529fa27dc2738a6d14e63b544da87171d862a2c29187fd057e460439286890d02231409d83f12a0d0cae09695d300aa25f413c8bb1025a030cacc8bf32ba62f7c6208055188e1e74b71974306565c52b71cc391792251465b9522aba709e402a80c32e7e31cc64686810cfe157cae9884f2246055c0a696e2aba7030cb9f867f0abe1a046468c7304f21d4cae9573f80aa4e94b8ec21921c55b8e5338071041e438aaf9cc732be61a02b18c42111d1574eaea9623224532a622884532245276e1078770855f4fac6544279855e04b44ed805504f225f69c1974a8d5716dc2b54279855e030c09689db12ba09e4355897cab5f17fcab9cdd5118925f6340813b0d3e3164acc88e90842) (ReplayFast.packedGroup 6 0x3de48ec80130e2a2aa46c987cd24f25eda813c62f0f46409a653c80f13ed228e96c89212ea2113c1d586f711c64064ace4183b1464b647bc892111460f046538ad90c8619640c1801323b21fa442a92c728225edc00d8a5111c2036c35e935883070f0449084512bd20c5c47284ab03064132451d8a325b23de4490907108a2021412988e511c61bdc17798b50a1e28d45ab80550cf217fc2fc926d11465112c5ac6592a8d41c6893801323b21fa442a92c700362944a9188e3044e0e4453a842120e1628e96c8f7912425b249e497bd153a004489391ef0026003cbdb91d9007e56a455498a30fd262cc93c8aa4b167113c1d58f08a4f3139c93c58a38f76628a93cd35b044e49e296cc9210dfa4b42425c84b25b162c62849872b15f24ac45258ad97a22f743d78b9eb15761dc25e9872b153212c3fc58a7807e00f404298810f321d6442b58a581120cbcbfa58a3907a4e9a93ac00f24e92dae00c80110a12214c5b54b1b877a2c6ac50c853010a13e4809589fadf6077ac4ec45b2695626e42885030f25626649b8ce6b12f0c94442446b88d65fd2c4ac08901060cf4bfa589386260042c48cbf5085e2f2ac47c5b90b7a1e4abfad7f507dd623617782eb0f29622e17882f50f296226393872b1149621e60188131801258e0ad89631961559e14d83ec92c7559c4b150b597ee42d45da5885b0e602446668794b10721044415881807a00fc3cb587f9f6a01c2c3ec0130022613ac3dc08d01165abc33f5439a872581ac3cc4f926e1442e8858c32b0c7618c98058738f2e423c3c94cd18f8614246689872b0ef16dc2d98792b0eb1e542dd8796b0e7142401e879687c31a1c0ad83e130d6223ac2fd87130bd296e52d8bfeb0bf47bcc2f5871875e478a6a2d4b1187631446248bf517662f2c6218d451dae548ac37c75530db1d5c042586b8eaa1d5c0434ac1867a2b02c34c2271032441a232c5dd0dca2224190849308ca1d2ac33c09f07dd61961758882b0c732c415082972d720212c30c2ef05d21fcaaf4c3c12bd1617e19a83af1d4602441c0585d8f42608ac2dc7551d69513ea6e83351eee1d54b50944e9a8b56cc6a24473982e30ec6038b99176611cc5e5585984320d5ac2bc44911c957c60458cb308ba57c49c158558636220ac29c7551b19603e18d844b301d61465778b3116da328ac27c03f0076189a54ec3c1126e2a7280ec4692039613611b8282b097089c5d058499db640aabccd79917c55e3e5eb978f17d55e465f0979117e95bd6b7a83ecb08f188430f80eb09ee5a8469a8f2ab08b222c44082ef06495ab66148ba90f525ab2ab8cc3b17ea2ecc603952918862f2c3d48edf085e55c2c21c7c71155610607c91eea2a70cec8a95827acde585c46858178c3e1884c0b84fb304d593630f862107a66052affc5450a86162c2f55543aa862f72764c367212e593246ad5ff1d92578446a579f878a5e7ac1fc04b307b1f3cc1dc3bb2fa560e6c128beeb06f0f148065835a3021c8ac18d83119f15d361d2974cb0672f449598b9eb06302446dd582f81020ca2bcad795186e2eac3d78bfeb05b10bc883582b877637e2c14c3af1bf1609e4e393198d0e4c643404de59bca189ac12cc2b245242bc39151e3866a11548f15823aae23a32c10c8c50b224ed2c0fc72313ce3f2ac0ec5b30d0d606e2ad93b4b03312dc3b558178c3e188425e9815938e1a1ac09c61f07a619fa6bac0f11ae9604601d803d0705603e25584a503060772c06d4eb1861602eb2b891d2d925f94a0854cb842e532ac04c91d1f25490e22c8f7096cf0cbc3b082a724861fcc41c801102b20fb45b392eeb00f59c446654a18dfa5282c02c7570eaa5532b7ec753065e0844b7e580384321db2c00d2ef00e2054cb8b57ff8f5239b2bfec5e10a815fee1de97f9865e4bbc97883530432032403857f78ee201543b652b18f424ac2555c081002647bc96392ed15555fd68fc82aaafe710ac1828482afdf173cbf757f1866a0dfabf7cce110e55fb6275877ca04f139c81357eb98021ea45d657e9972a595c48e96c92fca4762bf3c7c71ec95f9637e97e388ba2392bf0c1c30e3d5f7e0df87229d470cd475157dd806e00cc01a920aafb7431caf5c45d2be14a8eaf5833d02b64a8aaf8c1592be2022437e94a12d3b159cb4e55eb909e0a94af5875f0ace1fe28c7c3350702463c1c357d9919a203c8234fd38fa63f4abebc7d3126a197c2f288ad00c247ea6d2c65f1b495f563e78d6eaf732494bea96c91d5a32a4bdc57d5924a2394b648ca8afa7085cbc3828505020bac126523f838e0e3473e8e69247d5f462da8b4b0fe95f3e8958faea27744ec4f6574dae9a22aabe6cba12a462ee2be5ceb71d9639f2be4d7c52f8f47bc0408cf8af8b117cbdd57c38562305a899c2ed05e644caa1fc21b148d449652484c522490eb61d6943eaf833044a08911188a24442bdfcb9b1d6e2f32bdec4512f772474bdcc84511c55ede00780130022293abdac3c51bf126864d08c18af671d4c89b57b1859e221abcbc7d30cca29c2b92cb8f12162e1aad7d72511c9541646495049d17560c7454aa78ec62a9a157c2af2b5d460604a91809c3b243470e53fb8c7a4fea55cc7b1157151560da9454aa471e8ca915469877251a28f5c85d23d54d3e19c934e918310244604cd99cc633628afc90722bd))))) (q (q (q (ReplayFast.packedGroup 6 0x1c6cb4e4cd1a5ba08b40c187510f6a223ca54876b09a65454a2293192a5a62c405a87970112334486c55158df61bf4c5854a9845a4a463a8888f0f6a590419e9290a6cf4b1ca0880dd23da476491f9366a9430cbc803840705920fb2a4fc8e9035a4c6434384bd2025513e211976f278151164289776a10724748415381989251145f850db8ea2436a9acc83d19954b7611692d987c21d443da91592523354cc4043e1866e52a2194c23b065108b611696eb045a0f8448a8183252253e419683a51b1a1d54c0880c72a7a0d4c10c87672d4a107a948c22d08b20cd4948815b2cd21344a428d38a5231164a27471b8df61bf4009422d8e360f8448e822d0dee190c66b95f125224b64c239816a5b308b437b864314965932948d2a322a61d7c8f7422d8e363b3c116513b8cba60da116c71b29ba0f8448e8915065e292c447875529426014080822c8ebf1bec426856520061a1c3af97069caf003c009803895573c7482b471b94961c6c13c8aab0c865cfc8c4981695571c6c13c83e1123a245448f88eb03062aac5f08c4917ea30c45e58b99182e18bc72b4aab9556196438d827907c2247448f818322b61364a4f8c650d4617f40458f610ea661aca7d86ab11d13aa6b0d93669557060c0258aab307a488a555c3e1123e2474a22804b11d6060cc1e976326b22aac3a98f331d52009c2878b132dba28448fb8a029d531d4c79997631ec2143c58992d8955751149ac938115551c6e525871a955b03042fe4a4b8cba0ef46318a3180aa22aa38dc3e111b21bdc35e891d123e060c38d87531646456c0258a3117da2fc45c38beb17ce2ee45f2862f09ce415c5248d73204e60f45d04a3187c223ac48f8915123a1af437b88d90e361d4c591915b14622f846248c3117962e6460b8c07038e18bc73e85cf25221c8a518c3e1123e1bdc46c871b0ea628c46068bc117ae2e3c73e8423227528c61f0891f123a1bdca2288eb0d7a236438d87531646456c96e83e1123e247437b9445030623ac37d86fd11b21c6c3a98b2322b6012c4478e1b07ee576c3f98287155a5b7421183cf146228148fa922b23b2292c5c082f1015e17ec3e78ea8a5bb2f4c5ec8bb717a24b745c2549f8cb2456c26c8c650d4613cc2f5853c8e370f8448f891d0dee060c48a86bd0df61c6c8fdc1f5307d1c6e024871b0cb21f348ad91fb0d4617aaa22cb95178e30b46098bdd26cb5dbc8fa535997222eac6078bd917865dbc7204e15aa8638548fa52dd8c5e071c27385cf20ae488678e872287c360ac1f096eb24414ade27385cf2eb948861f08ecf24421954373827911494886731818324422dec9ac83e1203e4adc96e5359a1921bdc470864326ca468a96ec8e511c6009c37e884f218e03743f4800f224e004c9b392c723ee006a95bc3e1203e060c96e8659114a09e437e88df08c60bcc95b85f90bf631e4a9852dd83063d841f0901f0a1e1d4c5898f3325b34d8cabe4b0f961e34e404252b78cf21fd2910c3e11d9e0f8456b86e70dfa4f249104aab97a62edc5cf8bd1114749e45c243e191461bec47288e10b6e0f845554f0f87765a8a555c8a30df6060cb6496ff04f25db2535ca6b2565228e4518aab10aa238437e8013001e0044528801b1583398ca4f4aab9e1e2b045554f0fa5ba4322555d3c911462aac9818f0f11ca238c35e86fd101e1fa48ec97b72822449c31997fe9e1f1184be44aaba79221744518f0f2fca2aacc0597e90fd25edc93c9809224d3c3ec04818311463c3c9e492d911ca1bf495b52d988c6237cbb852b78fd24764bdb9411258e41c693c91269e1f332c47186fd08c5228e78788a327923e3442297bb05da41c4936c883110e01542f385ff0b0a575a911cbed170e2f9c5f28ba124f22ee2896cc2912162fb2838c6a32da54136be18c3a9e1f1a6cbad86e72a5d228e45188e111c65c3c56086bd08b6117c73181830ac260fc38d48a391462b0632e877691472b0444788a30cb222944548055068217f2451cac10112203c17d82f51146239437b90191b76223c73188e50dee060cc1f86bd065e1c6a560c089101e0bec17a88a31cc66012451cac111463cca3ecc6590fb22292708d62b0bfd228e2b0804b114660a4c1e48a38ac222340c18e6316f6239437b86bd2f2a1c6c9cc80d10156384431488a31876301c9ab8c1691475e544518c3718064d5c6094e11914a01542fe48a3af2a4edc9c287fb17de3004c1291b114c11c6e5bd912d2a2a4e04247cf0f186d060e49092d903064b343838013001e0204008848f007e498a383c6fb1ca1123e4908183259a3844c5192d9001e0044ab641839242060c37d922304f228d2129d2791731060e0c1825325b23de4490800f08a2238c177848e8ac31f3452b448f946a031c38d4183a5b224840c186fb244615820c1c48f0306628c96c8f7911461c1cc36875503051c1e00887069c232484731470792423564838448f8ea6060a129c69b0caa1b9c129848f15b1158647085b7256d060e383888f25b224840c180b50ac2384437d920111c21a8c3554e1192424b640c1888f016a158405780171ef2003c98c84510dce238c177871b114a1dac2f894848e3701542ff85fd24d238422b0d111001e1bec38d4183a5b2060c37d80870ac2488c95b4183a5b23de449088a30306444400987e9209a3564508504da58e) (ReplayFast.packedGroup 6 0x30405a867f0d0232c40ac96af2a9a00442db8df09553060c05a867f2852161ca764a3387ba2312060c22d016a19fc1e98681011a022472780c108a228ccc0986270c8a3f0c47289c7211e0bd4b8a83351f3e2d6a519c0b50cfe02347278129830650a2060c0c1016a19fc0468e4f01125c54422845b11d1030604680b5045a060c06089472e922382060c08d016a19fc72780892e2a116cc3140b583061bec37e86e7016a318406086a30bce04a4ac395b7150104a637386fb01821a8c2f393a5016a060c11686fd025a04a45199122825302d41168183025a1b9c37d80c10d46179c9d28c61025228ce4228a3292eb03341ac41298dfa1beca4e40c1816a318437386fd0df6060c0608a81016a318437381830182561c47581290df6211418d926c818302d437386fd0df61bdc1168183025a25d489180c1290a134c26d8aa89583293ca4e4975816a08b40c1812d18c21bdc37386fd0df650a4a4284d309b6179c4488975218d2aa62f38975908a221418a807102a261bcbba8084825302d463086e70dfa1bec0c1897502522a0651c8eac825302d463086e7030625d4ac388eb0dee293c02a81289473583c8f641298892060c18d85ff0bf204a433349758dfa060c37d8a39224602d4116812d0dce1bdca6e80c121ba134c4ba8084818317fc2fc866701824e743b54a4f908a2494c2a4a39816a060c63086e70dfa1bec37b8891065e50a4863888f21ba25d4c374a33862a22124f5cc3518223004b0a8bac891f0cec00882a12a120f9a05ac1830dee1b9ca7e822d0d7a02d434486a52a3a0c4644882359876305c60384e71c2102d618882351e3e521426d84d300aa19f44f580b5111e1d9caac822d0dee1b9c188867d0306595411a805509a652144f58f1f0bf6199c37e86fb128e123a4f5d7872a99123e05a80b1001e223c3b389eb08be123a4f5d399091f4c348269757091d0eb622f83ac8cfb060c37b86e7233250a2188c311046a015486e84d309b652144ba815300e25534107c20f1aed0c4637390390dee08b40c18e6311ba537418884c521ba134c4ba8a5100362a045548a67149e28cc51c43118bfe17e433380c12a5e6084aa180850cfa5fd211ac1830dce1bdca14422d95821bdc1169477046a4a1c4f583110f665cdc2f8969093d72b0411682350dee0c4434d809a862351dc3ac8c8d0d025cd40d68055310908d642387590dee62748018cb3281d08b656086f70ea208b441e87b31f8635b4a319884845b1d4456086f7045a54c411a83112ada1dac4be87878be21882188cac1045a54c437b8235274a1d4402a93ea846b1d44447867f0d0257944f580b52e2a50ecb24422d8ea2223c56083110dee060c7e1970f0f0e08b435386a30d4a4a3c9a589470f72518411a8453282a1e4a116cfc30ea2223c37b867f0d025294b9a81ad016a503c02a822c8f0f0c4437b818318b637c4352878698eb055c98c4c5b8dee62740c18cb31be24e9c35294a886231bdc72a89c3289602c40d585070a0a0c4401f8cd12a123f0a3c3c6f70d0219fc0c1989d19620564b57984f0f0e00444288df095832b0462d869b0dce270c6468c7328ee06b4284809124c5316e56088470eb231d486c96e30136316ca968f42a1b32b04a988c7528ee4a1c4238759191a5cd42848f4380aa1e4a63acac11956211c3ac86fb0dfa2c8c7a18e1b0a12581c02a80af0bfd026e42388e128ee1d640c186a520064d2c4a3845301352b06a988ac127da1d4444790d918ea1a6cab6867ea1b320f447088e928c61e544928377288931d6a4f8751111e4fb4560953103064d2cab6867f0d0e1a9c05a8f550ed6022c269952d289a31d486c8796aadb1d44c3b9784a93f1d449f68ac103061a9433f942930ee393aa22c8e9288a527c3ad9884a93f23a4231944505ee14243cc54638116527a63ad46318ea020aa31c75b0eba020a9f6c1830ea20154ab6869b2d621dc2947c183269623a49f6928f21b25ca47aa981d28c555b602a8751111e2b04a98867f0d0202d4b8a814d13d6020c2ad9515a7d601c2a52c67f011a02247279714a51f022c0d6846126321a1c00c875b097a4a3a9a5c853269623842288946a4eb5cd44744ac195821ecc7a1c7511ad6134ca8a4b6b97823e545f54ac183061b9c37d86fd16d61af456086890d4a19e47a1927503061af43738ac10d121a943a886790df61bf45b5888f1e860ccc0424f4396ae1374a8e94fd112238466248c31182e3d0c6034ac18df61bf45b58e110e36003c00d8a5115821d44a524ac18df61bf446c8ac09c231d4442986fb0dfa1b9c0c1888f2ada1424b0380af016a3842ab6c4d32851529637d86fd01351e1eaa1888f0f0e5294474554386761722a98c7511d6954be462981b3041549ec1a8522a95319fc658822ca5bb0c7c442435d8eb6626a116d8770eba322a0fcc5e71109060e0c18cf70459060e11681830dee335c9e785070a0a07e46688847195651dc059871506ba576a668c97d0ad64c64036920683f308b437b93cf0a0a141c32196412952258c7954183845a060c96e8cd10eb2211ca5481f90df61bf4a97809b2a5a59fc3f941f9908e1d64a3b9445250e1424931879303f20bdca93552f99a252a41168cab108e1d6437d86fd16462dac04d85ff2bae02bcb8254a9845a32ac423875922a64a8c19e875f1656)) (q (ReplayFast.packedGroup 6 0x60c0948c05045a30e437b8c1509ce0194756884f0dce30bca7e86bd0f42173c6e4875314922c8c0604129839a33cc0c1822d0dfa1bec094812d158107363738183039a23ac7319586839b060c37b86e729fa1af4032822d039a04b41588c052ca230e460a8bf317be37243a98d6f149a36345d889f512890ac603281cd045a060c0968c610dee119444887531ade30ec60b8d8d0561119637e86fb08c50c463fa82c7110907360c186f70dce53f411686bd00ca04a46028ead185e30e460a8c47109e139c3d085cf1d8a146c2629429274a19e4831412983061bdc37394fd0d7a08b409481cd0d120c420e6c22d03061bdc37394fd0252539c0e687a50d7a50a426288912ba245947944463a5465272060cd73018107364488c0682531a9433e40b587460e02058c8d911ba1a9437e92a32aa2454c38d85c9111e3d743fa8a330d0901961168183016a01944758e6301625c3c47282fb0252528c4eb958682531a6c31f9812816302d403288eb045a04a405881cd0d3619fc4e196c5249e09e423241cd816a04a434d806511d62aa4058c0b502521a6c33f806511d6398c11681832b2a02c40e685e30bba09e42b58e4f09821daa094c0b500ca1004231822d016a09e403288eb1cc6060cac38dc1294619fc094868088c7060c05a806511d6398cac38401045a09e423194a2880323ac731818330ae561a032c0b5045a019434d867f07a6512c0328401124e02d434d867f138608b40c18c5b025a5b14645846588ca210caf295b52e725c542f18879029a114c038841109511196493869b0cfe496c47384651c9d324e32b91b69917249cc2b4c5b80ca02d420089270d362aa633f822d26fe493cb8a95e511c114d63cf87a51805100605a80650d3619fc4e1813b0d3e060c2008c41189a30545f987fb188e248c05881cd2b5e17745ef8bc91c9e0fdc211925b07a221144fd95b51db21d2473e8657172d100605a80650d3619fc34f822d0a6a09e4b6c84010162178c2ee8e4f0ad65a94260980300e127963d289f68a6b08b405a80650d3e0734b6c8401912230ec6038bf5182e568c5cc87a5196a2a7c9d041cd9386056434d867f124602c42f185dd0ad65abc22d969a8163248c4e1869b29ae1d2c32b91a680cb060c0328c41039a313405897b92aad02c62008183039a02d41168535234609e455480b1274a17c42ccc2190ee502c611691a30c8a19fc34083d30c4e271c0d580b129f641d495a8fc306e60de41a945358a6a1002231d3a50d46118a200c18300ca0734a8e840103065ee2200c22d030601940e6951d025a301461c8c1509ce53f46268c2f016a2fcc2008bdf18b64e94351980304321dcc44684c51e3e0d541c489e5141216645e48cdb2a022e5c5d88e890f52010c210852111d228844078c928b3357048fa859893cb2f7c61c84e71db228943558cdb2a022e5c5d887a9229d1aae5e489451cfa1666b5a8bb0839b019405a822d03061a9473189170d0219fc1e981cd3026189c32289c7035602c42cc974b29f254fa2ccc6a50d0228cc22c9300839b301461c8c470f42310461785cf0d4a53f460a84e716e629cc38b80c18a361314a144065816a08b406093a50d46019435591a304f217c40e682192ec61dac3aa956f309d0736032822d016a1aac8d1864501824e9415986a50d12060c554885d1122468c3148c3b15f62de459e8c31180e310c5f08b9917ea1e941cd8e23038e397454f8aa1154632d47218ec312c21c942cc85cb0a321df440788271f86108423f848307ea32844f281cd18f5146626e85191bc92aa64a38dc48d57019406086a3274a02d41168183065e4bbc9ba86ab0892258cae48fc32cce0f9caf888550be60a6ca9993788d57019429ac0c10d461a949d280b5045a060c29a812d0d55275eb6484531c411aaea6e86ab2892613a29ac183128e37c4af888e508b24414666958d0b6e189c322981480cb22440c1822d01824e943528401016a09e403294fd1876305c60384e70f4a600c10c87570eaa22343b98a95098a3c7c7598355059e0e2444d8a9f1ae632d428d89f70b823982032d4fd112230ec624879f2c5e0864032446386425e72200c18301821a8c9d280b5045a118c224840112c60cbcb3383e70bee0b2429a87db0ee5258e224812d124a0c8447388432119118e06086a3274a1a9c0c184630be217dc19792ef2cce5284803835308ba1164a4b821303be0134b3d46ab82b6258c35586870b56221416382cf13ad118e0c1822d08c604b4b58877288c7060c06086a5016a08b44a38463065e55546f8888f30d64412231c0b511c9030605a822d0cfe1a041e980c108c6604c3138645016206ac8f789c729f2322a231c22d0306118c09680b50d0219fc5548cd1124a3704094d49702523c7c727960b1b9e17ec24683230926199c026812e99a32aa462dc183016a19fc0948f1f1c9e17ec33395ef1ec236343b39592955308b40c18463025a02d4094955d041e591a231c0c1045a02d433f83d30d02118cc0986270c8a02c40d591ef138e322cb57957b1979118e06080b50d0219fc0c184632b322aa40948f1f2bca161cb8f85fb292e199c9ea95a124fe0ed4026963b025d2aa62248cb102a60564b57954d067600442ab93aa88c7030405a867f03062aa44a38c5b02525794b058dcb2e3e118a62dcaa90306) (ReplayFast.packedGroup 6 0x132c26a869f27aa19fc34386a7274a0c84383840c855f026c63080b1092210040c1958711d63704b6280272d4a5ba433e82af107a210c2cc86a30d55166613c96e92d4a5c5433f86812e6a068c2cc449181621c6c24849638dfa1bec04d8c6103062a02383c09b004e1c1c6e6469f804e026c72787070d3d1c6e37e86fb013631840c1871b2b0d19f60588401013631840c195872d8a23acae9867d0e0f1c1c13c471b908a28e4bdc44918dfa1bec04d8c610306561c47597b911c6114451c440d892256d420684a88d574b44b9445998b324f548e245998bc25c04445854106460122058c02709b202c2260cbdf0d562fca058c0b1274a060c013809b025a1662058c02709b2009c05886810cfe060c04d812d1a721c6c422884312c61dac3ab875509825a7a4b1c09b18c2060c0ac95628e3702c493a80b1004e5a9469c8f410cfe060c04d812d0e36176cc3d85570b66021c2a0807125de083414d8049063e0b4a38dc68102b2026c63081832c7a23a234fc9252bca393c2ed88808cfb026c49280272e1a5c5435393a50d460c846e69728892331d4b94448f84764ea2232c69f0d0d118e1558b5a855f009c320981682bb01c418a905a8163009c26c80b0825b1ef409640b18162026c01387c912c634e2058c02709b21bf437d809b004e060cb5280b10e360204008803f1cae349409685410bc2166403840b1813602c401340c188be08f419b838681631f24c378c6481370abc01384d9018202c40ae809b08ca031c23192a30cfa4cca232c0c10162057404d848f08c709e47b2415d816203046468c730cfe1a042af96a51a7201c40ae84632e765c52231c18302b21194ab1415d81124a8c0ae40b1818202c423186790ea65b8c871884f2ef9118e05880c12d4a17fcaeb855f2e3a01c2158c45f288502c605886fd0df603040c192a31d5a118c06040b181821a9494180b12c0a575a058c0b12d7903060138183018223ac731965529461a6c329867f0e8a176472792c481830304157d193004d030601384d909220abc01380c104f20ac44b1c59927490ac634085ef2e29030615887b70ea25d8c060875f9e66620234fc5b3097a4c622f7d383035a23a2260c06d0ab6020c0ae4491855e060caaa96bb091e1a7ca8e448f804e136419793a50d46086420384910bde1304803848f002617cca9c469f855e009c26c96bb2aaa0cbc33f868102b21a7c03784070bde1304b93469f9c5a5ae493845ef88b65bca260c02709b261ac69a8c80892311740ac91f8855f060c2488c41188e0abc35294f0855f009c26c86f70306563c6208c47055e53c2248c02709b21bf437d86f70d7a060c24893a50d4a19ecac796e904324fac4469805018e003c05b80d120761dcc22f93ff0f3a13bc54b84f11122183c60b4491804e136437e86fb0dee1af470985ff18b2196c05c8d3920320abc26095d723ca0ac40e68491194a17bc2a0876b0eae61bc72b45ef8f3a1f442778a9709e213464488c171732402c5e54491b00a0ac426c876b1b1a1f449c097570921130637b8c59055e1bf401384d91a721bec197949d30de223a248d3cb182e30ec5cc8bf52e363fac72293a086bf1d4444742af8dee009c709865b09b234e480c85ff01721bf437d95991cc60abc46e888d0eae1d54c378b03007a0e1c9b342b18f6e55b2116c32f09a1073625e9034818313e4261406597822e0cb988bb8804f07340328027106e030449188e0839b01940138837045a03041af82790ea63a4485b87f302af1db444282e9169504a6228884f11cd009e0e6869b045a03041af8279004e01940c18157025207360c1802706be08b4060827900ca07343a9815730064e920abcc730cfe1a042af814d02ae01c41078a66839b01943a995e300ca1d4c0c18027045a448c158850f1626073411680c106be09e40328183004e448c4278e770ea6588c340435f804e01940c192a30cfa57ac89140278182019401388eb2e22009c4758e6300ca060ca51869b191a4ae4926402780ca0304013869b18e6270c116849104f20d7c094c69b00ca030433f855f18e632344e184c1109e04a2260c0650d3632340608c730d3e060c2f7449180ca030433f855f2aee52021afcf7b02ae083c04141298ea6588a013c0c100ca08b40c18027106e04b4094835f0ea63a447b298031cee1db43f996952d96588c5a5435f81160bf49d286a321da179c44282c7059e0b3464e8eb301050bf663982fc825308b40c1812d00ca030441b93d30cfa4f9c037934112c6179c442888d059e0b3418f93ae804f0304032822d112204a41af91a30562009c04584c1274a17c4b8e435f845a0304448812904f201940c194fd1a3a1d4c6c68bcb0ebe301c6248c310b9e30ec60b84e70a6a3ca48be8a211ae6338c54f878106be226a094c0c100ca4f4c951867d08ca5f6a013c065018208b413c901f0252468c0c18e21226232346cb8027128e1a9c2f98f55091612441a941298d4a57cc094475f898a5ac43b7467d909a1594669875e898331cc340850b035633b217ec67f05fa1a02232c6a5191d0ac611680c100ca4a8c13c884f0112060cb878fc308a204a44a341cdabee4e92094c6a52e96136cb9e82dc8183060c37d86fd0dce073467980c11502019406081cd11d64442060c1cd045a060c0948ead0182311c0968a4e8183))) (q (q (ReplayFast.packedGroup 6 0x3b8c5f351a3a0620d923afc7510f761d7a8bec08d064945964eb883f0305352e41a87510f761dacaf28d4aa29717d4ac550ed8faa34f286cc6ed0e89423678f89cf01164dda83acc511afe2332831ca13142e25cc02f85a58b4a0afa786c2371e19402e5e086c3177d400e0d9861e9fe7190c0014fc3940a34bc5048ed92056432c7644fad9d8a4dda7bdcfad2bc2233a7aac33b2acd3d0eaf680709e3f190c78f4f29877622a278fd1d319ad3b1604581b3139e4f3a756ccd7292a188a748c0db0c5e0952556c65d15593a26433926a9d0b28842788fb29cc31954c574e57843201c272ad7cb179939160f790949c6713746804e1189c2139463e4df58b1a456a6f8c9371c65373e34797e08a6314c40264dcd92564b7a385c7c3114d180626a86008e0b61dc2b546e188fa11fc18096d689eb06cc26440e78cb6039a264c705004e1c2a073c047077e039c18ec0cd026908e66238c39193e310208dc0270185039e3e8811b077e011c07380ed2f25046e07383bf008e37c4073865b077e011c05f80c902365e1cb0182390a8613d427b91ef02060c5cc264239ac0613249ea8071063a373a073c65b077e011c3e293270472039c8f784fd1b9a150c266960281cf1f141df8047264e196c07381b1039e020c7f984f9019215142a1858b27aa1b84038423984720c5c1414df18d521f44bc94dcf9b9e0a0c251837b0499373e0468089062e0a0c04884a29b9b0efc0238ff30a8a150c0ea858b27aa519c0384d3f802e040a52cc301084a461a07ac5b10b7a1d3202cc0cf2306033c0358c091aee2e6c02c8bf71b9a34fc6cb8bcd071a37c41ab94cb04222ed402185fb0d121acc9b693a502fe30cc6e78639038e34ec26987670ed2296445280b71286034408b89951332298438f87250d7a41942e0861f01ea13749ca8c3d28425054c4688849be334fc0678de580d636f26cbc0cf074a3244a9e83530ed2062c3004d3f9b9a01645fb8d7717363024067806d0c5219543218c33038e373c6cb8bcd0d520e945da83531a7e0e5c02190fb25de309c8328c5117c61a3438f8a6114d226644b081171d0a3a226cbc0590caa373c6cb8de49b9f01ac03688eb2ce243eca164d979aee2e6c6e980db00b22fdc1c686551866071c3148dcd181201ac0368d3f07762ed40218117132a325c73e8be30b365374c004d3f9b9a373cb5280550caa30cc6e9805917ee229c4a18d971a7d373e067806d1cc643ec6e74de58caa30cc6e986430c52373402c8bf71aee2e6c067806d20ca334c79b8c510d1243ec4638dcf91420d4a6e6c05917ee35dc5cd80cf00d60cb49f28bcd09a65a942ff8d3b0d664db43148dd318a259c46698c3280b335dc5cd8c09019e01ac1db8a6520b2312c19693e5179a134cb5285ff1a761a24359936d0c52190c6e994b51866419402c4dc5876e416269fcdcd187a01ac69f8dcf1aee0e946e28b9a9b9f2234067947106a61d9c9f74dcd8cb2136469d4dc5979a041461e8c09009660f493c8bb49b2f1f1c3a8876b0eda134c1088f3314b135de89d804d1a7134fe60484e70c561dac6b7876d098a136c2698bb5009a084403893e514b21ea40678d391736071c1cb80430a42288451584f1133e3ecc08b8c2701a25dea69cc0cf077a19749d181388a671dac7ff888b0a6642da69ac929001133161c58227198a3b7a383c62101de1c1a692cc191ba633b651892e299a71c3c3018c2720ca1a3479b4cd1804e2f52647c8d911b606da646c61f0c461bfc38080b3007647bc4278df499171d4c3b8821904224da42c4807099035c4ca0c4c759ae25f4a0c9c19503260d9a630c38d172d2cfe59f888298bb004ca92415da3de02040ae4191909e5d120b3c19102ce452a62dc801100625aa62cc45911c92946009800f00222942591cba1073a2e1a589c30d0446452c241485390a62382587c8452e452b063e485e69553448ca0691ec95031f0c74f4a6b897a1422533c50528e51e463c88d3e949f29ac76f4a3982b24c624ebc7510f661e4a4e1c21b257e120a4c8c21b2551258e0e382ff0905212ebc78c288e3726344e7876a8e0f003cc3e46fd924a587237dc1f704891bde62486e78f3e1dfa365c0bf0d511aae92893288d3f0b24155467d842e0ee41a840b5865a02d233cc23b28c102d607680b48b331d4467d4535838e2e22248c751268d10365eb8bc108462faa200c75128e50c463b6821500e10bf63659272855f0e3c62e41cd87e632820c1c7b50ea261ca0aecd5d224d04b6019899081631d643e1884a813714d45ff87ab186d009e013809b01621b9c4918fa48163026c0588837025a23ac0ae896311c1057604d80b1025a23ac63081832222561a096c2af274a026c058883721da386c0e680272aa604b404195d50666031c05b81b111d104b6013809b016220dc0c1812d055e4e9417e815d18c2558a17ec5db0aca0c42157c15d039a060c04d80b1106e318464682fd2ac50576013809b0162554c0ae86a70ea658820aec0270802026c0e68681016231cc41b92a3011253ecaa985fb02ba0544157440181624a8c0449715039b1bf437d818301363184aa580b10136100401381830162026c09684d9203e4a8c37b80270bfe34e458795d731420732200d3a50cf25bba157d699010902c604d8c61004e060c05888eb2b0e1244b628401055e) (ReplayFast.packedGroup 6 0x29bc9bf8b3294df47bcc1892c7281a0374795912714220b042178b3b282200440078013166e006c3ce87b50f9a1fa453797b69e57503459b80130022003c01c83bb0f9e60ba599d8690fd1284659991ed1422197cbdb866323b20044009800f1676504448f803f23de60c49638f29224e49e40c187e89e5347bcc188011001e004c01c8a813079284659991ed123e004c008800f1e563ca45084f2b8022003c00991ef010246ac7954d219a423b028d5cb3b28222ccc8f6891f2356036c3bb91d895372a6c3c151ab9e9a1fa4113940d01ba0e2c008800f00262cdc00d87a3167650441868b3323da247c27594211352183c35e836913e23b647a28a0911ca2384210880f090621cc0dc91aaa843089c1c589f306d150665728a94a81b5034599923323d9503e57686d321455036599865523d92cce59997b70e1e2cdc0088013001e00fc01c940f281a57faa07cb330f9a5edaa06cb330cb25eda599cb3b282200440078013166e006c7a687e90f422ccc16088192cb12cce008800f00262cdc00d8f4d0fd2173c59d870f282213ac0138b630d7e3ecc4338a610e3a1a245998e6515294d9e93b8a94a58336e446550718d8628dc04e4f4d801e0044009803f03053d2e22783849e5733e45524b3b8026003c0088714966f004c008800f16765edc3e98039007e196459b4b3b802600440078b3b23b23cac89d8a109e572cec8ec865d001e00440098715282200fc8b287e909ce5f1c9638a6501ba57045018c6309b65fea59dc0110026003c01f91650fd21c54a0897c7258e41c43ea8b3b0582299406e97c7258e37bc8f68d05926a19541dd88ac9677004c008800f123a2cec9e38a949677009c5b1800f0022004c38a941114ca0374be392c709d61f1c53886550cba47b459991d912161afc79b49df80de6112396c773114e0d2445f44eb801e004400986291e56504439697b709d618cc8ec862900260044007803923de0c72275c72d2f6e18a40098011001e3caca08863323b20ef4275472d89d618a40088013001e00fc01c872d13be227c59bc4d90a85277e2b084ea8e5b376c27546b78bbe2cea275c011001e004c3148f2b224618a4a0896730c6a4764243c0cd22d509ee3968f4c807b136401f8083010e021401c803d2326194c357919516c6150c29f94110f3a1edc3e487d10f9a17046cf8ae50fd2006c893912305820374243830d0da620647a592fe807b136401f8083010e021401c91ed007a1f2478c85430a821dcc3a886590c82196c2f092650fd2448ca0891d901ba53b434486a50d662d8c10a86bf224e1e9c72e403d810e021404191ed09b200fc01c801b281a504427587510ea600f434486a50d661adc5b185eb2a721afc2a086290cb2196c3ce87d122464764893890d1cba0e7406e889b082e2a5c45f8d2f1236592c160403d89d61d4426c940d0b92384c2ff86290cb602e401d8083010e021401c803d118a49dc58192c1069e0d2c9b3827b25ed13ae0438083010a1364a06801b23da172401d940f09d601b4037987f19ee1dc43ce87d10f9a1fa4893912324ee2c0c4868b3701ba280c1cc889b152e325c7cb88c5154a0d2497b44eba81e021c041808509b25034a08801b23da00fc4f0803913be17aca9c85410c52196432d879d0f6e1f4489191d90fd2046c893890d073a2d8c2b4889b153e2a5c65a84f128f2095468284eb01aa03647a98c9f14a21dc4c10977ea81f13649f586b2a81b45dc32086b72a7135063298d40a7df224489153ed8026004400788d108ea1af49f2d84f282131ae9f28c6b0ebe250c69353e5877643b4a8852a38f8e5f9c8c48f1ea503187c31186f90dea271c8f78e0d2de931ae61892a30c8659c463587530b364a0498684d31a7531ae3218c511a8a1f1c6359570a75717f42c78f8098d731943aa875709b231ac54a52a38e1e474e60b967123a503be44192a3110103ae07780eb312600ea9d4d88d31054e8e30e81b330e54e76210943ea0070cb41988e0d2876400a918c643077a34e406692bf026a04e44969230a72b0ef41968f0b2166069cc4f537f8ea234049b7d36f0f2d4d3e0248546a097314c282823b0f721d44c3a8679269e620419b8ddd209661029bac5f706ad4d2e47f8bd306ca3b6455884748e9b1d143a69347830a076a999cb61004e2df2994c6c90d7e2f340138bbea64f3e0495c85fca61b3cccbb18eb51e56134c6458d50a60b18dc44d50aba1562ad2742ce85204d4c0618687a10b9e010c0e3872514c2298c4a98a251e8a3b04291877b25614b7e40c87a115e94b163698eeaa57f197469c8a4b28ca4c3c95cc58f0d754ad632a86dea547179c0378324a51f01ac35d4b2b919a40acb2e880f065e1d64823901b1e662caa943c28d079d07361fa81cca4eb31443618c24a45348a45f75273a6aa1fc2938c7df0ce1474e8e98b98a4db5d3c08c525b97d62f045c78e7d17ad474e5fa91d31795493e8278c50a49b303460b868d1815474e62894c923a547965e98def9bde2b2a8e9cdef13a147165cc8bb318622fd45e58c25180e305c0e38e910086036c8de410b89ba042a880cbb9260a2f2a6a5c50927ee352a818d101206257828dbcbcf11e62f826fdcdfb1815469e5df842f17d11d7e3af821121bd352e41f88808ebf1d443dd875f1a9660646804d4b9a961d7a771cb8b181a)) (q (ReplayFast.packedGroup 6 0x151c39e915a89ff247c45244eb917a1dac2c78d4685932eb41d78bc485831924c57426f88c2003a0aecf6111c616f447240dd876e3582061c3a506a500e601c8d69065e102c0638eb306a6086445086b30bf5018e5c98bc5007f18bc79b403980722c0a01ecb91186e30a474c8bfe807335a4197840b0d4a499c35982c906a24dd444f8772805f190c27f87c119064174aff401b80c631c48704013838e18e43924011af4a19449ca931b01e209bc2988624801f003c0088013007e21a4891815d224e00bc3f4803905822674061801b14221d44b039439101e1edcbdb8b37152a29bc06e890f007a2a7c7a292b31b6a47b2061c03905820044009800f007e00bc3f48081907a275a01cc869224600e447c8aa8807321a4891949d155200bc3f480110026003c01f80c30eb200e44079606807321a4891815d224e0e6401e8a971a5e47bc00980110102003c01c40c3801e0204008801323de00bc3f48869224605748938399007a2a5c697803f14a200e440788130f321ecc62e403d82ba449c434912309d6004c008800f199200f4bdb40399d72233c5018421085e38dc552402f8026004400791ef010217241608a6f01ba38845528eef0026003c0088869224605748938a6f01ba0e643d384eb0b920b0447c889b152e34bc3ba803f00722afc46893ed18ba47b475f9411159a27fc061802f09ce2782017c7750b9221a400780110026448c0ae912714de03741cc87a709d60b0447c889b152e34bc55f88d127da3afca088acd13fe030c8f68c5d007e00e401789e196c65eda017c5c9058221a4891815d224e29bc06e83990f4e13ac47c889b152e34bc467882f0b4e004c008800f005e27844688abf27da3afca0886dd159a27fc8f68a9f1ae63aa4b6c91d89d7f47b435e8013001e0044710953b15493aa6021857a9c4321a4891815d224e29bc06e83990f4e13ac2e482c111f2226c54b8c97044e382a66fc39321392d8e32991fc933b05748938869224647bc00980110102003c1cc899d01b9172643491230b92527242bc227153e32d43d3877e8b93215c0ae912710d2448c3d384eb002600440078a6f01ba0e6444d8a9f152e32d464b8b631f2e280c2e48cd914a2548c9d88c5c8b93004c007801110ae0574893886922461e9c2758a6f01ba0e6444d8b63153e32d42e489170036548c2cd8a5096c7215c0ae912710d2448c3d384eb14de03741cc889b152e13c40098011001e00f4bdb85c9004e2d8c3ba91ef01022a941c393c7123223748f68fb31c425042554ca6f01b926761c483931e962a920aec85702b9256e3d28ebf1431215e5378aa882bb02040088013001e00fc79487e902ba4b1c10b8ea910ae0b0453780dd10d2448c2758b37152a172401e93132f6e47643d2889b152e2a844ad84f11d861f2c00d93c724d62464a0891ed1c42071c66f495b9546258454b815d258e085c75480110026003c4ce8857058229bc06e803923de0204140827f07720bfc8ec8483038e47b46bc895b28213ca63dc879682bb093c0ae4ea994de037412788692246004c008800f071e05745524cdf8d7a2cca554c0dd10d2448c0098011001e2414554890f1e562a524cec42110ae0b040138a6f049e004c008800f166e2a544ce815d1d512676007899d02be05fc581485790d2448ca4e8a6f01ba47bc00980110102003c66f8aa510ae3bbe2108429140638de976838690af004400780131e52006c42b8a971a5e21a48918a6f01ba23e401f80811dde4a6c5288ff91c6e1fa2777c857152e34bc434912314de3bbc06e4f2992c6342c8f64cdf92c647b45378cdf0fd23ca4795cd0b18b93ca606e842f10d2448c1c784eb157d337e53780dd085e337c3dc8f289ddf23e47774f2991920044009800f314d337e42b8a971a5e21a48918a6f01ba23e40088013001e00fc04087bf1dde1e6242bc869224629bc06e88f9119213ac794838f1136337c3ce821705ba216c86f88569e530044009800f14de23248f78081154a0e8480e92ed0705337e0088013001e21a489184eb11222a5401f80811e51258e434912314de037447c84eb0022004c007803f0102258c4078cdf11222a54795838f1e53226c3ce8799007a1fa43d297b699bf2a5c69788692246232453780dd11f2337c9dd80130022003c8f7808113a2234455292ed08420e1a4b1c869224652745378cdf10d2448c06e88f909d6004c008800f007202047948ab1156e387c4b08f2b071e10bc44d879d0b92085c989827f12c64762795ca6f1192004c008800f154a0e8480e840b2f113ca6434912301ba23e44664cdf8026004400786bd0d924f9259bc86927dd2cce48688d294df21a489180130022003c4489366942321a489180110026003c01f80810f3a1e7c3f487978ea21e5a3ebc32312761f5a434c011001e004c59b801b142221a459982c090d329bc7a687e9142223ac008800f00262cdc00d8e9f10d21e8c8934a6f8f3a21a65088011001e004c59b801b10d20374489890914de47b2434d1ef30624b1c59d94111e9a1fa450888eb0022003c0098b37003613acaa39277218e241c8f68cdf0cbe4764bdb80db1e52139c8938611044e3cf4524886922792cce47d88fd11de47b4a0c80dc94df339454a4a1194220b04a0680dd23de60c4963842f0022003c0098b37003600fc79591270716) (q (ReplayFast.packedGroup 6 0x57be3918f1d1d6d57ae8818b8c949f244c52755e98ff6307aaf2c7c714e1578e40c982c9b6736cc5ee538d8116074c377938c999b58dc61d45b1a65603d42d88cccabc34cac0d3938ca6574e3499581daa977142c2d6808b0e994ce637f9338a8ef31245fa8b9918624eec60352bd909a213c007504598421b0ca5d4ee78c3e188c0d9878b208a1c22645c33325791c56a3b872d0c8633642cd89150e2a4b8c69d803919151c563da875309a63c7c0598715066e07f407d87f70fe60224773547785ba190ca3b88aa9f7b1f3cbcf983d07763ef2aedc6c31f9550ee196833328764dba9d9c54d276512f628484bd1e773cec80d55d5970a18e45eb499389ce264a80cc38106fe406400a82469e13003c076844d1e11574e5d18ba51b922eaa72acbe3173639545fb55b58116022442d55af97d210a45ea4e8f975a2e8c7478ba4816f02dc041559d91c606d44705599801e13244228ccaab1f114c25449a193423b8a079c1b511c500ee079803aab1b2f145f78c2b08e2307aabec2f930c92a164908a84aaf7073463d532ba71a01b40c2932aaaef2394229800eaae30224c074fb58f923ed26f1c32d0702378c0d292ec8e6b1cd4adb556f961e5552ab6c885093a2202aaacdc12226555213ac2752491559e5d78b9f175a204ca995409884a109c1f99408aac70cb4a714a7f94fe438a9b7d36f0f2542862148e952142461a90cc1c7071a4862a31c33128c5556e35f8f36a4e3297c4db9270aaab1bc400750aba156458a7bed131226a3df40074ecb81b60e4475b8ecb212d554ec1e8bb2aaa32ac451290e1098a1daaaa6c505080151363d7944caa972f5c5e78b85173e2f448049300aa27544c5ed45358a6a2f92aa1d77f30ee4b0a79bc9131e6d54fe0da84c8957b139c55e553989ce1f02a99c8fd1d7149f65538d8c993749f45f88c9b22c554be06d8e910722089c80b552b81b6405c7484d35859a0c9265bccb7195924a626e95c085cf089418082e68e5b24a43e38d350e5921963a88864aa4b3b644a2551d86620ccc041428b88463e5cae089ed13e23b644da8cb505160f3cbd586c5051e3842a88c6890ce54dd606493749b3f09d46cf5509861a33129bac3a306a529fe9ba88c4901b29fc40654f18a2e2b32924c415249138167029844a8971bc4a2552b38f5e4acaa73c3bd0cc63662a6bc7b5192143c632690f0a9972454a5ec8e511c64e0ca54c5bd099152963e3976ca93f4eec0e3866b0e4552763448e64a92f395c1a85477867e166aa3acecb1d21518e197833326d212e4041509f8ea6427a193c4a7095a0bb4193545b8d7e5f2aa26d2b31e4a3ae290cd2192775512e379800ea88b27dc76b86b8867b0cf40415443915622a43e9894299a7242c3178cd2a32f045c08c80a5004120eec3a9196907320e441d800ea8730cbc1f6542d996e3b7a636c3a718d94a9e977834b0bf6163c2fe504f88aa4a9a6f2c0cb1bc90c7632e83bd063934963448d25209d50861e18d60a83321743878bf721ae4acaa08c08b011a11a200dc30d0f5e006a852d0a51f653ef67de804aa81b347c70153fd90321ae29f7c45d08b6003a729ce5311ca4ef49f6c701001d4eee48993baa7cb30cc5fb90d718964eee2e780128fdf19548f785fb1aa20316062808288cb292c203832f138e223c34383ed0fde1192658cc731962020a83ad07518754ec661e8bf7179a2ed47cb8be2a6cf0cb41d292f7011206c41238a4681575e1c196953d1e5a4bdc05596032d424d1e269876ea1ab190c86a52edadf6077286ad2ed186643543da8c290f5e3b549a38edf17814d1e1279346a5db1ed412787af10ba551c9768bc1268f0cb499dc3a5154e223a976c24f1daa3b641ad884b1d9e556a963c2a72ded49de49d971894df114c2288a6ea4cf248c99d521f8912504a29ec4cb0a7947f6a958c15172e18cc60251eda3da2e5c3148cf7180a400c8e851ed8c5247b43db90032a5547be9b693fca3db1d443148cf7202a47668cd91d58eda1dac10c91ab89b601c28cdc0cf0d6217ea801c75106be3ccc80150c79736204c5c95003a006431a897cb9b171a503c5c55127888e0f9a891c447001d431e198943b0c4542e63ac800f3156487a7a1c92d146902164098c468107020c0424087876641649ea8f42810b021c042800ea13b313c5cb8c2317922f7c60a86d31faa40a282ec7bf1e45412e201844709512106420883f001d410e8738626a03b1b4c6124ff98c7e187a7f8c4fd20853d363ac91d49e972f645f68bc31cfa2e4279ec92119cd3cae49392cc9e530b1c1934eefa29a00a42644ecd874642ca562d0d91af21bb435880f915893afe3298e129d6718fc4918d790dda1d240d2945a9c6f248c37688e69c4334dc6644d859b0a425a6efd19b23e1351e06d8caf1d962bb2666d3470e89320e0f7824498bb03446bc4c53819a2d8e32b919e96572b3468f8aec92bf1b4c4af8acc955326a45764aa591222fd254acf69196e337a528cbf7004e2fa2247c45f08c2123c00741e1808e43040788ecd03520782508c679209608ec6298ccd03620e0c282944c940751d44ffc7010dfe38824f0c033006a0da4588499d919a0b9446843bf877e377a450c7cf011d1fa600786f1225d1f0636994bc8c4b1ebc6dc8d731d823fc429045c98da642e459545318f9a376c26c856100c2) (ReplayFast.packedGroup 6 0x24e489d8be3170a20647bd8e8915615af63878bdd1bf223ac6ed8bd126062edc301862b2e62009c450891517aa44ecb5e57318c062f745ec8be32e222f3c89d8def17094c0e3e78f3f075e4f34c14913b0caa190c5e888eb17a64c0cb94888d1aa6031ab94c65517ae190c5e98be30d922f645e884e70c522bc42cd8bda95e33f2c55888671daa184c5788e2eae4f35bc35497872e3f1d54041571b8d1a3cd2981cbd7305223ac79f8629075e2f6401388a1260624545ea8bdd2d76524678e8fb2a60724749815203a4064f3a811cf1f0bf93cd635f8f351f654066485891329213e768118f9d2031399e1018e66ae3329d465a89f515660dac865902aae2b47945c254218cca5082a48d49117c14fd69fa87c70cba40b29facbdd07862f647bc93f51bb601343289710ae275dfcbfb571197c623ec5e8870f17a659743158be1258a4d7c5ea53f58cba0f0c806534f8cba22aa8dbc7a1288917a62f4808b0b5e4fd2093cbd517b22f745cf87a3061a20648db846f024e2acc7a288732da617043e6807f0cb213649a741278d86049ab87c7c911015c366688be2a80b54741ab50e7a636430411b90e694530c8c492844f194a5c3451481a528095c3622783a709493eae2198faaae0f208421888cea6c31af436490c317a50076367801d0e3d2b0e3678ac29e73512c47243199e721efc41e895502ba5674376944b2c56024418c875b0f3217949fb51b788de46dc9b088fd29231cb45ee5287800e25344bb9491250d5c168cf86af019635448f7820f017d052601d8149016d5c0632b85fb1aa202fab7fc5e90b5a1bac30f50c18c964302b7bc91511c55bce61885cf189142b63da90ad18515bbe69593bb17510a2e3d4828a96270e2c58946e1872e1b82aa5c9132fdd47169ae954a9f870d6c7e146ab92261aaa7a3d009238924262378908991b3d1c6284c55804e323211acc5504695b4e4899832ad532324c03561191924e5a002d795000957be3019610abc718bcaf750a191fa578a47fc8ff214142ae47f90aaa433244c90c54cb8e5a532a980c9132601583601396a8ab2f565cb064cd39bde334a4adc63112b5468e1ad91a28bdf06bc2f75457ada6528a54ac7a715293a5647f8e94966718dc5994d75866e35d29cfc15531294ace48992b2a47f18bc91f53758ebe5f5a100c3310401413e19693749da3009c9cf43e587ca0cea766c335209d321e1968ecc8673211c7684163990e031e19b81628107031c041414f829e020a0a4c149010505560aa808281ef03dc04140bd817a020a05fc0bf0105056e0ad8082815f02bc04140b38166020a056c0ad0105058e19c80828147028c0414017802e058a0afc01702bd005600a815e81f7005407d40fd802a03f2081c015020500165d58b9117fe30dc0028bec95732ecc55c8c06a6030e5c980504197322ecc9fd8c068d970cb476680f12636118422f905f28ae4104bb182470d96020ab6ec6ed128d5b66046808909920642b6bcc2518621afc60b5075a4ea41d2b69c8eb1ab22deab64c33b0b355af635f961110ce2984b5d9695180d5aee35f85cf24a61c8c3469698ad7330846138c1d17f64b7c605555b97aa4d745c2868d2ab55ad631992c4aabf1f3c8c44127919a049caaf56b1ac8e2e52b57cba730d23072b52c7cd23115a8635c84e713dd5a7ec488c509407303c3d18ba490d3280cbf18868ad3b2484888969b22621c04434569b9242444447088e5109a114c434569998622fd40e38b9881ff248469640df81be03fa239c47317e95a565fe8bfb17122eec5f2868d2c4b18bcaad5611ac4a58443078dc901b62e223f4d13508c21fa2b48c6b10fdd2426609890923ed59fe8048ed910ce584c6e48f4aa01340245c38ba107222ee28fbd1f7177959ee5eb8bc117d62e3cbe58c0ca3ef305c6078bd3174a47dc5f34f3798062ff45fc8b8917ca3cdc5dd5673923e59a422e845b0fd108061088200acd3247c47288e3109e512aa00cf6128013cce799901b010557565d486c3174d4fe625693f9094d45668ac915501054d76aea8bd096872d0c7b880829e8f20646188c17180e4d747a3565d97c62f445eb92df17a505460a88082acb35e1c06283528463082c118433d8bee61649d2433b86760cf2b24c37f05d65552988c6030e1e1afcb2494c48afb15f49885655911a0e0c0fd92f6a7f30bb49fc56518d7e264ab26c9151ad159260138c20ac8f5de46318aada2760cce06683bd0cba013469c8f17063a0694556865102060ccc26d920f2a0e0d52328c6511de92ab618e83bd0cba3c5c0d28aad28ca040a631c65d18c619741d888ab0ed2564e0669592ac7b03c478f563b804e247c610868d185958de77c8459123e239447186f30de2423ab17c7b51a8519461de8651261e48c439f8f16ac5706d4c425623915601542fc93a506de009c454967d0f8e250c2089758ac430334913561d8cb2510ab0dcc29221b4434619560f8faa583ab0ac1c50e45583e49b8f22ac173f2c74696078d7a57ce26e93ce9ecf22347b395f2ac0b359424a9416abff21043cc532997824ca45de52998cba0f1494c48898f2a09a4444543b866250ea934c4ad094a069c93455cda5365732afbc3af253157ce3ad875d01054a0e282901286df1a94462836f2f5e4a0c731889d069e1dca429c8e51ca2214caf8c45d001d))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f741f08bd70b9e4d745c281df176e0ff4475849f173e1f0c975864317a62aac5f18bd924be1b245e78a6114ba24b44338d2f17c2415c8178abb09ba1d6472f4aab87fa002401392c917aa58945e7449f80122c7c1f0935d17ae1d7c5ee8b8503be2edc24f8027122a24845f08bcf2ab6366c5e9449f83be2edc12788eb00122c7c5e8875f17ba2f5c2e783fd17c61ed43a88da72f0e4dbc5e984dd24be1b2455543e1801219546cc41df80120f840ef42d199d643320efc009074a2c7c09a804b170a36fc3af832d07fa0d4ca9e82d129ae18a432a81df0f862a04a0b8d652c0a00320efcbd117ba2f5c2e78203098a2e7cc5690e109b628ac6b993d5021e298cb778bce826b0e9458f832d2532197484080cd2b264844026813505a234e478b80ed00e2127c0ef892b2a3536fe0048dbf1bd20f842ff4df5874a0cb41bf8cf903624d326cbc3a5065a09046cb4de980120e9419685f306a6062c6394dbf801217f41f0c32d07c2223c3ad80829b2f0dfc67c8d61836203f2676c0c706bd0ff61fe800919a319548cd8c738f6a2f6e3a891d495a719542984697a03e020a1fec3fd17ba1d7c00443fd97ae2b4c5f186970b060ff25eccbe317ae002494c8ff32e291a5e34b868f17c20dbc5ea4ad397ae1a240138bd50d1a39945f044bd8cb241e21fec3fd179e12f45f0892d20d512f61fe8bcf17ae1a243468bd50a1212f432e83c3146217e2284c68922b512f65c28bd70d1a2f5425e8b9f07fa2f3c42e868900122b4c5a88b1517a262b49ae804318e62edc1c88cd117a656943fd8bd917b6203c3ac8ced0bfe02e4aeb92930ace159410d85090f3533b60048759111e203c63c951c99a30e4402185cf11f61a247c092e3017213148708a21145635cc697899f021e298c08c81150e224c5446688d1103e0d848af830904bd31ce5eb868d17aa1a241d58c730c8633b2639cbd70d1a2f5434480090ff62f6c3ac915918e6159c77744bd87fa2f3c5eb800907821f0c6ca9299163e00b40258be10d1a2f54b0280090f860f0458f9299005a2f847f98bd326ba2f5c5db95a517b2203c4098bdb0eb23fec25e879297b31b244fc8aba87fb2f5c1fe8bd117b22e146688b9f279a3fcc8f28bb699a32f5c5c2885d00122c7c1278049005e2f4c6f783a5176d2f6658d800887fb144c00483fd0cba33446cb43fd9ac22f5c2e7851308de23ec42e8009170a012c9ae81c707fa1f0c7f98bd30d9237bc3918bb714ba0ebc6978329207e02c45ed43fd8b9e144c47d885d15a62d4458a8b9f315a5b4c021882107fa29a45158bd90a46418c7f143fd872e0c340e38961161638e445c83fc9ac32f5c2e7851311f62174344800915162a445128ec31ac236fc5c281c70e461af43648bd30c864b8c9e784c525d61374c56851a9b7f144c5eb8009253219740268d9707624d8439181b91e2d365e0049299066535862898bd700124d74315929917a601343284cd1876236625ecc6cf2fbd279ea8e888e8c4b0e5c02187511b7218948548d2a9147198c3bb46db9272486a04ec6db1bd100265ec8df9173e02740048dbf0756447c5eb8ddb17ba4fd45e88b8526ba173c451864301fe34b46b08be311d62f8440c962320e22f52451c9e717a10c763e68c64801333443a980091146247c5f188eb013a19540938bdd1bf22f6419685311922365c5e8804d2cfa2f5418e930d17a50c7627386d327fa5ad45588b8510ce0c74068861499a3002432a8127114624aca2847e98fd259a2451c0091bae0272093c7c719f900265e7809d17ae406445183a5065a00243e38c912eda2474b94400997ae228c0048be1013a0e945ec8bdd024e009cb2e86432c45049e5ee8bd7114600245f08df9009a2f4480c809d173e2f645ea81270d1a2f8c6688bd3257e2e149ae9300801302746fc872d06de049c5f189152eda0024ade4cd18c56139c0138bd51d0a3e2c5c288672102298448a92530d1a2f8256cc0f72919228e04e8659168d02766fc8bd911462f7404e8ad919a219646ed84d90f9a01842f5c5470a8616b46fa85ea99a32f3c5eb9019173e2edc1c587a3044e2f4419991c526ba2e14344804324f2071c7608bd313a642647c04ad991462f746fc8b9f013a2f3c5db838b17b21e8c11386550a622f441998b85008649e47608bd31396338c8cd952317b61d4c986409d97b237e45cf88a317ba1e8c5db8227076e39ac6ed8b8517a2027432a8ad9143a48d45f1967d17a620645ea84e70c661b4c54d409d876e376c5e88e6b170a228c5ee8df9173e2f645eb809d0c86279e5e997111d0a334204ec3b71bb62f444518bdd17ae173c735935d2a8e2f8c47d8d612c462f845ea86c3013a279cb214e6ba7ea46fc5eb48a3976e37e45cf8bd90f8e39ac48e93c914e243245e8865d11462f4a735d30311d637e45cf8bb7260624dc5e7838b126a2f5c8188be30f8e2f641138e6b0cb2376c26c80612fce150c9a58bdb09ba5c647174e6b9bf22e7c5db9303126e2f3c1c5893517ae40c45f18bd9044e2f44199935d0f522e149a58043038e5c6497e92a301a239ac1b553038f8e2f646fc8b9f176e43242b08bd317a20ccc4514df987764c0c3e78bd91bb62f446fc88eb1b4e2f4cb5e891d126e24d45f1903113462f5ab5ec7cf1b4e2f4c6fc88eb1bb62f445ec9303176e2f74b5e8bd7123e) (ReplayFast.packedGroup 6 0x93c70a845b113a524c75a4e1597e22f1cb588e150011524e9b094478ec617f29f2c7cd27ca4fb63e78baea7cb56cc6258c3718065ac493c8da318254e2e61d8c491022310a9a1c6552cfa22aa7aed3a502b60a7c20383ec99630cd480d8cb09aff35fc61d4cb19eee4554658815b1d9a1a14900800f26863d72516d3e5181115465168550a6eb0ebc385960512854b3620a93f906a14a0649392cd1e713e267c49594a4d7468c10c8dbd0bfa0d4c269951ca3474b4c1aa518991223e969928bf494a31afc3648a509f1322bca5884ff294d2bf636886d512ed235632c88d5168e2ee246ac65917da009c5fb835b11aa2ac476c8ed515fa2f9c52581f520122e8411391a300123e243e988ab254e4a0426e8e2f23122fba7c4cbed17e243d4bc148d5804e2fdc7c48e630e5a00e447588d49f13009c5fb938b27da23acac18f891f4a1b949ba4afd804e2fdc433926b2eb62fac36494472dd22bf45c3526b90ce009c5fb926b0d362fac36484d9288f2fb45f293f514962e1a935c86717da59dc5c3915b24d62f929fac4e70c66415a9cbd48116ce4e5a9f6d82720562344bec842129024e5e2af86a30d0a596c0ad538b97ee584487a94b111ae00e4818538397ea2fac0138be917e2173c3da87510c722e8402181051a0213742918d7314c65aec5f3943b195653da061c32d01852a960c593830ee22a948d5538397ea4e0c4488bf2a7071d445f6875317de4b4c1aa838923060eec1de83a517422ee411392230c8652342fe80d10ec60da445289f111d632d49c197cd17ee29c45f8538397da0e945dc8be507762e843d483bd10463da465a8ab31ef64a9c3219222954b086496983550712101c037818b23aa5fdc35d8aa517e61f1c27f87cf219e0e945f894b117ee2e8440c8bb920624422637c75518dd4c969c1841b8d66106c9925383a6564664ab993618eae5c7a995d1990bfd4c96359821913b60d5c969c88d18de54724edc6b3043217dc3b889db2e3d170e360868b0b861c72937cb9d17764acc5dc445b91c2238c22d921aa45b512c96950e78b9e578a703d74108e13736760926f1395299e55988ce923f57a461047898f12299a3bbc649233648cc66b976924591cfe3248777077a4c3c066873f292520766ba90e682f705ec72f47e9a9624e5c5588ed906d20d9c217984b2c2d13fe48f88a309fd16c660897472bf113fe32a92330caa13fc3e6891f024e16c4b3996690fd21d4c7b09137289657822d8c65509fe1f3448f8d27024e20743768dcd1c0e4fb49c185b09c0f1bb432a84ff0f9a247c0939051264a4cac2d6874c9b9b195448f938a903b247c32a8d27103a30d432a891f1a4e049c61b8ce5288d207632a84ff0f9e1f343ce891f1a4e049c40e8bf117ca2f9caa48bef170e2e8440884e714e6010c3198e491352481435e8fa90b822ee43a6808927061184777481d8caa13fc3e78127103a2ebc5d687fb27e9207632a8127103a304460987fb19ca305a40ec65509fe1f34093881d1b9a300c3fd8ce5180d373640e865509fe1f3c3e6879d123e349c093953f0012381c9b08dcd101e11cc4fb87fb14e626a49a5553f89ce207432a84ff0f9e1f3448f8d27024e5704a9f8dd91b6a11caa9fc7fb1bb22f1a40ec65509fe1f3448f88a918022e4c93c83a51789206e40e881aa9af01c49b687450b1617e2a28cbf5179630ecb438bb2a7eb33945d953ed91ce3d84af0536191c6238422d944aa6bb2384b91944aa323074c0074e07923e1164b1b8c5911c6381c1d886f328961bc417a9190a5531d443da883d25523404132952d1bd54d2eb0f8c12a3230cd4c33939883074644046808903054646853883a830746440c1533f8f86252a98acf250d714c0e10d80d124154bf642192d3abe22392456c9350caa22b2952c659192114f627b853ca5471bac99f50518dde414292fc3a3241d21a648e9657267221a291ec6431921489e02a88a4a43b190c7ba521b8dfe4fb283cc5dd20f12ceebde933925a62cea908c15b016d47961de934ea38b248c7c6944b11c145660e9893b10f2178c82550638de6418a7b5c4211ed62bb288ece9b01ee0dec3ad879aa1530bb40075099808608ba048c84101221e6283cc9252d8541c637c86f5001d216e4418fff10b541ae76d8d4e95d30ed49ea80c9247a129a283c93b10822ba4283506388a6506a59bc93b0dd61bbc283c84130aa2cda075c5050a0e03aa80cc66124390df6196837c9ff7033432e90811a7224d49134f4d92764f5425384a503ae0c840384eefa896239a735c83d0f66437c4928e65892255f46414e5f9cbe06ac00a4e5f8a5606ac0af4df98c7e141c30f4de983a6563a5a9c71d0e3e15fc5a9407980f220b49524dbf8f72046a67fcf4d167e2d3a675c6d9086623421dfc1d912760efa5f1d11d26d92f66495921a97af0f84640876c97a716d4a9f4bd18cc662ba5e7c65519fd2e7e9dd8b858c4a298a1f0c75922b1077e78e8e90801300240ef83e115574a643bccb1b06650f860048cd107c1127e3a883fd8eda475410c82112d210f861f083b7179e0eec030838903be2edc00483fd0ebe2f721fecb8517ae071c80c8b9f07fa002442e830d093e2f4c0178bd1315a4d7402193bb14c229a44cc895312c2045c3bc8ec0893f37bcb12970c87c30f8477e800887c3002458f8bd10ebe)) (q (ReplayFast.packedGroup 6 0xa0413291eb10524e2c6bb8915114a1964140826523d613fc43088112d1a218c9148027183e2e4c4078829271628bc35e8d77122a229c66393e5215e3a14af182c890c7099414091eb105235dc9c589151a852186132828123d620a49c58d77122a229432e8265050247ac4148d77271624544528629101e5bdc2108a2f0d7a229cace84ff198e2e4443092cd2ebe00e41d283bb02ba2eac26493c10c9a2834761803c90c32e440138c1d07125bdc2108a2f19de11441e08bc324362eac6079475235920a656a828104ca47ac27f8cc7120e35dc4088829170a4d3c7bc83c507624962414c281102235dc41491e5172520a64078265050247ac54292cd004e204460f84ff198e241c4148d77020a218c9dd8c010cb232445e2803f10c230425c2c28110222e4c13291eb004e13fc4148863198e2e1496693bb1802241c6bb8f990cb207d46489512970b099414091eb1aee364a431c28104ca47ac6bb8d93050209948f584ff198e204453489611726241c6bb92cd10c62e140048f9923ea2c2c5e2972717592e161408d7704ca47ac27f8cc7004e20a44088a6110ce4b344838b85130230425c2c32f1726009c60f862f0d7e018c12a83a508b241f256ad385050121866bb89809053331c819868d10223072140c2651896009c61084ff185a203c6bb8c3f0502312434696b11b263e245f881c710523244314886118261afc938871e90c335dc91e88299aee09946258d9317e2203c61f828118923e240138c2109fe30b434696b1178e20a45ee803f1826218421088e90d7a49c456a4981865e369c321898095ab0cbcb5884ff185a364c5f881c70e3e18a44558981911e4a9c4a64861ad622f1c6bb82651896364c5f8838d101e30fc1408c491f1213fc61681c710c211fc1f8802718421a3401f8c13105226045ee403f8d7e00fa4c0c32f1d6a253632193610bfa1d9c1ab4861ad6230fc1328c4b09fe30b44078d77050231240138c211b2620a45ee8bc717e20e345048a071db226dc197868d111e1f7c1b394dd0eaa4d8433a882b81a204ec05b4829978e2fc4b0483f723ea281c144c9b515a90a0627f8915145e56747a180392eda057486484c884cb35dc46482652d620a04624836f2a7e0a245e388611052304c06d86d30c1e29344fa8e61221637bc879802d0712425c6d9482984ca0a04624836f2a7e23246bb95b30582442c361886105122f1c61f882910565ac4b238b7115e62cd48648da71fe623ac4968389009243ccb32802f00722ac455a8ab7310e002476c8ec312c242ec593928b2af52186132828118925ac4b2395b3119235dc31498af221618e43178c0318263fcc024802e851309941408c4906de54fc46495b31aee398488586c319de43cc5c28c3f105220acb588b7115e62cd401c8c91001218a4321865908523a5464d8c13310e2ac455b868f0d162cac433886101a203548bd897318f64f5c67c894d12ce2ebc10d8289040a26025c2cd7711d65db2140c2652b6635dc14090f32f162e1471a88671c762f1c1968dc517b538ee13296b11192442c609862f298a56cc4078e3320ad38d66bb95b3050243cc1db88ab04ca2324bc58b85298a22bca5a8ab11c6a40bc1ff832f1ece0d4c2fa876a9c6b0a04879832d1b8a56cc6bb8bda970b35dc14090f315df0edc6d34281915e56cc4648d7708de0a04452849f12850a06464846f115e0994b588d770c861954609910b128637bcbb68bc684cb23246bb828104ca4d3c32e88a50786250c13294e72b6521867d58d1f1c69207e71d8ec08ebb1d6c3ae808284cb35dc409881f18561954455978b21e6232486388132b6635dc407886110be34043a88cf721b6137471f876d310e13141328203175a34ac02191b8903f232486388132b6635dc577881f1ae22eb2577cd77170a43cc1db86591155207e6bb88c9218e2e1487983b710260a046218b6d15de2cc440f8821310e1ebc02192a51ae6201c531915f0d92369c60852a5902642bcc438d772b6623248638b8521e60edc4558629101e38cc2914b858e1e204c14088c91aee11bc4a188a52eda2f146f7864318210a0640995b3119235dc407836f2ae643cc730910b2b1e431cac68b85075e4f3499f823b00962234140828306fe084c0064b859aee204c1b7957321e63984464910b2b1e431cac6953f0d864a944098bad1192431c88590f311fa56ccc438639170a60e2ac6d58d178a591455b8def12c230449e08ff31759563e6bb91e4aae735dc7a1555b8da618cc76551bd9b9e465a576d1bd15d935de6bb87b52b6554fe6108813183d3bd677a953ea59b2fc45f7881117d935de9668d772a9324549e3553f998e20445d68b932eca2f129f2d3e51805068606c81a0a59b312c3da91ea9bc70cb46f192cd089a4bb26bbc7b51aed4fb648388ef185613fc62251618c721afc8ab9160a46719549194e1597d21a345fa4d39877a197469c96209aef1f34ad9938b1c2a4f943e791eb004e13fc9f68cc7270a01344088bad17de40cca538b930cba0ef46bb9620a94f18e498051eba3d630f29f6c7cd1c2a4e2c9c287cf1022307c8f584ff198e20445d693e51ef22e4c7428da318214f965ff88111801385670a83a50f9e49f270ad6b10f9a300cad98c4b09fe30b431c938b004e30843468c37101e2f1c9f28b7b17e2071c79a8c1327da) (ReplayFast.packedGroup 6 0xb462fb8689098a190c6048b9b008630cc31c8c4b0f5e14846b98a63145a0edc93540fb8c86217c6198c09173618e45da93cf0c461af40d993771f0217f434484c501f6312c01787af0b9e1c5487094b505a103ee3218623279e06cc9bb85fd09b63e0407d935101662ed45cd8bcd0722217c39687c722ca31444528c3d126e5e6402c92ef067a4c9a5c2ccf12969217e11e8c4b0eef1954093423d8caa2f6400c8b8512722fdc475885d005e28bc3a9885f18122ed43d7821106621db43b887b5113e4f0c1a880b907e2061c26d80cd0bee5b248f78b9b29060a7402183970402086c11e8ec113a636e47218a0b216a10846dd80d1022a18cc60c96ff290e1dda5eccb8510ba00bc3a9805907fa47bc44f821924d61dc4269808297a302fc2fd4b858caa376442f8c090caa349c61e8b85176a1ebc547833317352a3e60c8633151d2e1632a885d005e28bc6eb92351a4e21740178ecf29052a3e60c8bcd01b6139cbb34a2f92563362431c1d32095217e3e69237126a20eeb52802e8fd71fcc3fb85b70ad11de698a887288ab0f9c22b8455001d14de49a923a897b24e46ac402f805e3394aa2402f988a312c0179436892f15846ed848f876e250a017cc33189609941b7802f187a123c24b8bb503ea3fcc6048c1920ca1e84b904497987a0dbc6198c4b04ca1e8c24b8c1920ca12f4b908c08897b508469c8ddb0256460a24bcc4b0a6e125c69c87cd09b2369c09592aa892f2fdc61e87a3049e19746198c09009a293c5e6963d21863c2c69d9216891f00bc61e836f1866312c1328b9b092e2ed425e8dd30ef2302406e848e8ef300bc61e826518960dbc5cd8497097a374c625803901ba2d1cb4444bd84ca312c1b78b9b092e2ed46138c331d0a1afc6048659007203746198b470059125e0fa8ff31812306483287ea805f1ed401742ef81b2035463e4281925a0edc20a84a5095a069c24b81dc805f0dbc132828121ae2fdc6198c4b005e07d47f992991812012c60c90651736173c0e395e3179a0ebc0068d6505de0ca2017cc3318962ed40178c9b1736123c67b8c08891f2fdc3d7941906ef33bc548402f976a2fdc6198c4b06ee369c01c97a500c240c45cd802f278230246778a0c86ef30cc60c906500721de4016428186de24b46738bdb1b2a12f486488a517362ed460c90650c525efc526875113ea20ec10d8b8484cb0994140802b09fe31143fd82c886e30234a9642c984ca00ac27f8d7718a224ac91282c92eda2f32164c02b09fe099462882c917b230246bb892b114e62bc3148bd11736218c60c828117ee00e41dd8009176a39f431289f083bf11749cf4163891e0ebc0b18fb0805b2e6c3178e5480570b2467b802d101e0a04431802b06e20ddca7a802d101e35dc14082c910c600ac1b88377004e077c6188c072dae5bcc31587511a0213743058a491ae6217c54741df850253ac1409755101e0a04164802d0056009c1b88d7710c60ddc5bd8a2f03be57a431586bf0d1a492c5308a5f10ce26dc307860b0ce6034426e813b0f321e4c80981fb111a02fc05b4a2f97d22fac5f28e1514a218ac5ee41df805a203c140886300560dc41bb8b7b004e31a4b4a8a2f17d22fac5dc8b8703be20a2517c281005a00ac013837110c6203c1bb8b7b145e31a66188c0717965b5c5cc969921cd28be140802b004e57a4407828110c600b4015837106ee2dec51786bf0d1a1fec0314a2f86e20a040158027005a203c6bb82c92d2a2f045c78633145e29242cc8625175128be7198fa8905318acb5d4377945e5bdc48a81b5099200e40ae437180560b241408d77101e0dc41bb8c010ff6301a1bbc80f1aee0b24015837105026034016880f1aee0b2401583711936012c006828118d20ddc4148b9298d300b45bd8b87050200b45d087af00560b24407938286e328bcb7b891508be06d4453800f06e216e43cc43778502203c6bb82c91936012c0068c69175a1d443ca87fb17665bdc1bb888e98d30a0431c85cf059235dc4078043072e31a2677c39700861ebc0e386390b9e390c38b8ec3023243849dd8cc7817239d222dc7af08b61e4a634c7af0ea2340422dc45b0f2900ae01682651aee2fdc604910b18d22ed40158c9b1736010c1cb828104ca30245da87af10c6306431585cf059235dc40787511a0220ec22dc4dd0436116a64dc3b1269d00ae1408265181231a45da87af2216218c60c862b0b9e00b486b8bf7059235dc4078bcd00562e6c32e88a512860dbc83287511a0213743b591250c1500ae140910b10c609942e781c700560dbcaa24c6984ca302488588630502173c01690d717ee0b246bb880f2532012c5cd81c7001a2f34015836f193500ae60c90652bc50036015933f04760ebc6b2888d06fe0b340064bdda4a629844338c691a0100b616482651aee2f7496483c1005a551264dc2652a892f766bb82c910c62f743a883ab101e1e54680876b2a5a02348534bdd9aee0994016808f2a892f6e1e1934e970b30644ae8bcc95ab2fbc6008c2b27762e4a431c2c91aee203c94184011a012186211921886c70c3421183631db2282497a93c1186120a63fd8b9888b7148c6818ec085930a041328d77101e47ac27f88292716245451796f7114e108443082c908b6486c00484512e464b341dd8ef485930a04430881110524e2c6bb8c111e86))) (q (q (ReplayFast.packedGroup 6 0x2d8c62544798f6a2dd41ce8479168914165b88b750eb2024c04c8d25153e36e46b990f918e2149223cc4790f6a2dd41c4839907262d545a6832d19aa389c3c6824104861414007835506a608641ff93d5055215643fa4e278eb21e6ca1183828a0b1d643c68241048602fc00785630fe111e63db8b590f662dc43da8b750f3a1d6444784dd01260264a8e832d0a0a2d345ae83930c62148c23c8d249a7b03345a24d25999223ac4808cd916f1312e4488b7898671d4cc014c09865a4c221f6d51d010d082e14f83ec83f31d4c5648c64818b01c49b68e2680b31dac3b684db04160854b488070805b00b432a80591a7a1f3c02c40b1805a19549068058805f0164016869b016219547308127005d02c610582150fdd00b602c802d25d602c40178c4b005a30cc02c8c3d1a4a30643e787532abe1db43b58c090416085426284d309b622943d080711e6223ac0628d730bf6298c0fc86b31f0d34967f9805884c70f14066920f261e292c2fe8de5257102c602c90ed005b098c02c8fb10f86196432e804b0c860eec3af802f01621d64194888f005a54740fc8f9884c740347d88d25005e1d6402c87c30cb2190c86d876d09a6098c84a500d9f6201641e087c30cb219740258285042e01627d8c6590cba012c02c983d00b23eae3e7972698eb5cb463a4f998ace453485c4f879866309c92792529ee720043b6875318813d9e2ee85bd11013c2e01d800e9cc31d4cbfb41298dda249c0948e609deb249c9408e3b10a232a273ac927108e38ea730c9272262444c0074e559246211479c4c7d96722bdc63e4e3b91c62384228944a9c6b418c2834dd78ea620dc3f94dd58f963c8a6e9c5cf1fc536ce8d0969b1b2b623cb154d919826241c6064d7791c662cc42684f49acb30a44838c3699ff0f048064cc199fe1fca631c90711de31165be84ff16c92f660138b2488f70cb498d847b216507e60fc8c4517b2009cb938058988b009c3528c450f6a534a516c15b07d907e60138a2d188a07e43528c50988b009c08d8c6300b107e65168027188a1d5c3a98d6500b200bc9d286a30d3644ec10a831f1f0e1364025827f049a023417c81f8988b311466093a49acb009ca6f4c45804e22bc6224bd98d4a2f62696c7512fed28b601386a5145a2f62692ca9d00b1330610a97f698c71f3c08d4c4580b2534a5fbd4712fed2f762fb85f124d52f6601394d2976b557486e868497371ecc08d485f8c8251948bb85fd1a760124041807109ee217a564c7b7023526ee20d8f72902f136420d843b8bfe4d846ea88c683cf2a8c4b08e1f060a2b242128817051a269a0bacde726f60e020b8c7b111362a8c4b08a971a5e2a7c6dc80431c8605c402e805b03ce233c4688d910dc20b8c54f8db900861ec402d820702ea31ea0f3c7b111362a7c6dc8043087a10a421d9139040e05d64dd8b7704be079c011417182e205d408c4a1daa66330469547eb817e17f20f9c0190ec21faa057c7532fee320450e8027111e07cc05791710bfa250c9134b85818e223a50ec6430ea65fdcbbf8c810abe287410c821100e20544b654a1d8ea65fdcbbf856519024d8c264465f885e2b32266c65f14390b463a987cd2f0e1db43b5821909ae1334a3193d505a201c257fcba117722fb487a910890772d2c04692c281f71e8c5588ed52912422a02cc0fb107603ec3e6865909b2376c02c80610a8e3e1c2f08e56951f03142fd49db8676223a469c32d30f25472016cb9b18322f345fb8c3320ca334c016803918a1217e2c6853e81f72ed407d88d310be2e6c6048a2d187a1ea4547911f2dd600ba42fc8d31736217c6198c0901f630643158bb517ee071c4ed8c512ce228b461e87a92e362a3c61383a500b25bac01787c70156475410c876726c25afa516c7510f6a01648ea49db8e5a00bc42f8c4b00722fdc4698b9b181230cc5da875300b2475467787b513e636349d849d5906a1fca469cc63066522a65c290d688cb1194b38478b898a438a384c0cd24d5119639690d681f7013432880fa823b047478f42d1818a56c20e1c3a5065a5e1c97b40fb976a30245cd804310be30cc31c864301f6070c31193cf01a21af41688bf7038e0cf44cc8a6108ca1f1c64844659866312c86b88d285a34f3c321862301f234b41d59537125a23ac6d38c511b32217c6198c091896173c3ce802f0d7a18e43018bb50ea634947bb871d14c22894870974d098a1c243c58771011a5f420e1c0fb176a30245cd804310be30cc31c84dd038613141688c3d1e3e1ea406885211456267c19e8bf70756369c26d956a867b071c1cb811685a303ec0e184b705a1070e07d81c30a0a0b46063875f195600ba0e1c0fb1736190c1d288a911d60cb46048bb5187a1ea491e92e30d1234ec2fe84dd0086217c619863916fa2bfc5a087c72926276c9f58c4b2e9a314403885cf184e15cc29187711ae60844531936725ee433439288070c3a1b1436081c3194254d416a8c7a81f7190c5cd8c09176a2f341c880fb09ba0cf461e822705a217f49b091cf176a30f43d4804310be30cc31c8c4b0b9e148c3b88a2b04062752168c33d01f60b448468f80867b190c42f8d271b321d7c0178715091d0b4626d84d301f613745da8b9b179a0e44321885f0bee0b4439687c718a2229449b875f00b230f42858f1f264e01c4bcc85b908c9) (ReplayFast.packedGroup 6 0x2d94196801116ea0e64486807300ea014403b804f00a611e457587a7013229fc1a89851074620445a28daf0c7601f2008c01109d62d92008c01116f2147c58dc36f16c1147e387851f16b201cc03a805100ee013c029847915d600445bc872d16e2093c6928b451d0a2c6c5ae864301ba2d5480694a719de1a245068f3111893496026865d1a7234c41994b1b8a3e2d640088b790e5a2dc4039807500a201dc027805308f22bac7428391072e2d745a68d3316a921a66798b548a3f00445bc851f2a922df2390c6591bb1147e2758b6500e601d40288077009e014c23c8aeb00222de43968b710f46206447d91a9150e34bc32c916f2d4a2d84361964a89d700446728b78802313ac0088b710ff65a945b6401180222d742758b7118c601cc03a805100ee013c029847915d61e8c457824f012a2d6428f8b650e424b7cb8d93328a3f01cc03a805100ee013c0298aeb09ce025c049809909fe2df440c91a90ef22a2c5b08a252eb6131428f401189d62dc4631807300ea014403b804f00a611e457587a3012e024c008895310d213fc91a8b7d16aa20648d48a871a5e1cfc4678b45084210bc1cb8b4d287e097a434c01112a62c6c51284eb16e2318c039807500a201dc027805308f22bac3d188af049e024c04c886916fa20648d48a87202234bc5ac8721119a581c291486996ca13ac5b88c6300e601d40288077009e014c23c8aeb0f4622bc127809701322324999868d1a4a1c84b6f8a631e8a21a44394d258022254c8088b1b80e601d40288077009e014c23c8aeb09d62dc43d1809701260e241d2825f1147089c5a64869802228944a984eb16e201cc03a805100ee013c029847915d61e8c457824f012e024c04c82651636298c7a2875311462d6439091c90a4613143bd88690ee1228e008895309d62dc4631807300ea014403b804f00a611e457587a320221f341c488a3040643e258dcb6511924ccc3468c63115e025404c87252d4a1c865ac804d1a4900462758b7118c601cc03a805100ee013c029847915d61e8c04b8095013228245308a8b10e6203c132881916fa4ccc27f969d16ca2d5434687210d7a23a421093c109062d141c58011169923fe40c877891472dc404b809910e60b7413244eb89d629945aa48698406096a275c24f08de13ac1c4839707162d145a68fd3009a3fea275cc4500e601d40288077009e014c23c8aeb049e13acbd694f307e20fdc2108b51065e228c5a6842f16fa21a427f891d11ca238c7f494a891470cbc7438a4703de091c04682f108a913ae622807300ea014403b804f00a611e457580970126282450289531a5e13ac3ce87a916b219645388b7d114632441018b4d044e095a451c07300ea014403b804f00a611e4575824f213e61443318e591699198e1d280aa89d7254c4cc807300ea014403b804f00a611e457580970126025487c825f0406086c1138b4d065a0e9467c835501a202e40888d3c88f3412c1af888d00a201dc0298075009e01cc23c9851065e0cb45a88b4d0cc623fc5ba8b1b0ebe2d645b882650f5e228c5aa903309d5228e04b80951146108c8d48ee1090523fe331835f2a3a22445bc88d389a626ea331c35f065a2d341978b5100a201dc0298075009e01cc23c9851168a3e64475866316f223fc5ba88d320ae2d5448d893116fa2dc4409843925363c948d4505786be0cbc5a8832d169a2d147cc866316f223fc5ba88d311d6412c04b80950846120c5048e1f23da226a47fc09706de24b448a892b16c22d545be88ff16c9198e028807700a601d4027807308f261445cf875f0cc5132e26585f89f333e645cf93c716f1234e1af824f0f3a1ec44694f999f320d7c446805100ee014c03a804f00e611e4275985091a7234c5ac44eb8ff62de43da84eaa0970d7c1968b4d07162d548178b7507121d7c5b8847900a201dc0298075009e01ccc288efd206724b43fd8b78a05f0e4c1968b4ca02723ac47c88f711da2d545b28b790d5e50c2480c901121e24345bc8b5515ca2d92622c90b11e63112806c8fd122631127ccc75f16e1228e475891311462d92798c3f1082a5eb45aa4cd587120e641a8841516a9198e3fd8b708b0f18f469e447988f2161c5bc8cd50cc63cc47cc8b9e8c034f5435686009c4f18dc31d862d16b2389c5a24f99876e364cbc588ab0c523e645308a2505a2436c7d8c4c523913e663148b6516fa41dc364864316b93cc67988f9916e93cc62c38c4a8cc7161c5bc8663173f22445ba46638cc63e642c38b7908f233543af8b7116ca2d543ac824f19ee2d640268d2523aa34e40368b45072e2e7c79897ad29e61a341fb842116c252045a84f998ebe2dc43d78cf716b1198e5aa84790ebe2dc43318f990f5e2b4c5ac466387120e5c455866316893e663af8b7109fe2df45aa84790b0e33545bc87591e625eb4a7983f107ee10842178b511f924c1c7994cd596f233545aa8f89120a1d7c5ba4cd591d628d45ba890311da33524eac75913a9161e3ac84790b0e3e1e20d8b028b0f0b74c01876b2efe161c35994ec9a3b1d643b582dd00723474aa14f3188f21d6404b80931412282c4a98f4504be356c8d44e27a8f62d72692cb650c7218ac5a292bf16b933565be8e7516c931c626585fc8a0b18d469e44798f6a2dd43db8b590f661e7423c850523da18dc5b28b63819a)) (q (ReplayFast.packedGroup 6 0x23dc5b287c516b204a431e88a2889b177400742838d5a471a094c07300ea014403b804f00a62bac47b8b6502222d340948b71089a252c5be881316a2299c210842305062d52533c8f716ca04a45b8894b16fa1f145ac87a501ce226c551896129e62d541418a27a4ce29ba4a5c12916e21f145ac87a501ce226c5518961152e34bc47b8b6500222d241df8b5512760a0c2108ffd119d0efe0888b4d01ce025c04a842f09050a0e3e288f716ca00445a483bf0646012c1d98282889b01cc03a805100ee013c0298aeb02522dc400887cb169104a63e28b590f4a039c44d8aa312c22a7c7a2894b16ba23dc5b28097012a46a4226880f10222df45b686ed025223a47a78b5492971f145ac88f712962d924b1c6572e09252e0888b4d01ce00445a4889116f2314c10b8b4511ea036c9b0895b19f62da247bc111169a00445a48095013223dc10988912bc62de45a28217019a23d247bc7c516b218dc07380111692024c04a8b5d11222de410b841b28d62d1447a80b926c2046402b899b16e21dc46b987ab1f6123d620d85ff09b6134c87d9404903b24045b84813924647147c6884324591f160088b4911222de43e8821709b2106c3b78605a6c217fa300c7d1042e0d444468d7d2a3914160088b4911222de420a87d1291e085c26c93610edd1136073809701321e9444d8a9f10323d221aac14f00e108de5b286bf20ed044608880111692073e10b9592822300445a481e101ce2d1404a8093022200445a486a9017204644cd8d73074201dc03a807300a6013c04c805116b2073c5088aeb0f4a149426293611ebd084e35f86c9266507863e89726839f2d140088b49039e505c9eb81b1269a03f4b0186a8839f2d6408880e700222d24049807700ea01cc0298095009e014457587a52da228ac4cf811901721aa2088c32d00222d241d080e70126025431481cf168a18ec31e863516ca2d645ae90512546003c8f193ff046e117c21094271aba2df45aa80d111f253cc5048999022202e42fd919f06aa4e241a941cf865a00445a481cf16ba18b403e8b64839f18a40088b49074220745b28e270c6e0782073c01116920e241098b6501ce2d541cd838f168a2d340e786290c5a18dc5ae81e183c22d620e7c1cf16e2039c5aa838f169a00445a482758f965c9a0e7c0e716aa0e3c5a6839b168a084c5b2891100222d2403b807500e6014c027805104ea11345ae8c872636108411d8aeb0f3e20640e78a66889b09d40738b55071e2d341098b65122200445a4809501321b243918a6314ba073c69787ab207e2d645b687531b8d09d60738b55071e2d34196839b168a084c5b28911071200445a4807700ea01cc0298095009e02640288b7d266609d45ae86bf0e462984512886704aa03449eb838115d611843cf96d1313e3c5213ac0e716aa0e3c5a6839b0d962d12073c0111692039c5b8889116f233c448d8b7d089a2d341ca8b4504ea20642cc8b68889b00445a482170a3d073e7a28d730c0246a2073c0e7144e312a073c01116920e2410980e7168a0e545a68c4b064636dc20a89311b0212b4226942a81cf039c5a6889116f203346db40e796fa084c5b2850500222d24073838906b61f149ea8c4b064624c46c084ad2b02073c2f386048f8b2df41098b650a0a0d6c0088b4906460e244488b79082a24c425284ad2df256040e7858d0c0b3e0c4b1450580223edc5a4421384262d341c78b5515ca312a13ac8f500222d240738b590f56025c04c8873150e34bc64295c916a1084e0088b490a0a2d141cd8b551896147c10982748c03203c0088b4901260264409881916da2da411d87590f36252c26e87c50a462d62282c011169211ee196807c88f31f446b1407d819a4c4c10993f2802300445ba8605205e0e4c1cc839d169a2d545a2847b16ba01f431486310c5a14145ac8b650c02497a03ec47b16ba00445ba860507322d5403e8095013229ec5b288f70d921c8c5318f4508f222445b88b63a4ca2de253dc01116ea18141ce88a396c62d1223cc07d00e601d40288077009e014c23c8aeb00222dd43d3809701322064439447b80222dd4302839d168a0e4c5a6902f071211e4127931b08f607bc66a8c4a8c0b00445ba86051146312a302c07d00e601d40288077009e014c23c8aeb00222dd43d38b7111ea20648d48a8b150e3b5470f8d2f113618a497f877d0d7a181426e861f16b9228e4518d0b16c9228e03e807300ea014403b804f00a611e4575801116ea1e9c47b88a31b722a7c44d86290c6e106c88a48a380fa00445ba88f700e601d40288077009e014c23c8aeb0f4e025c049825f21f2089c1018b4d0a3e2d544518f31081628145a88d2f08523a546878b611cc22db2451c07300ea014403b804f00a611e45758097012600445ba87a704be089c5a6832d21f2080c03e88f7012a0d441ab83a301722d1431d8e471135147e196841529c501f65be807d16e2147c434d45916f1147e0088b9e880b0cb4202407d80222dd46258b7d1b6a2df4434801116ea2d94486807300ea014403b804f00a611e457587a7012e024c1cc851f04be01f4451451f80222dd41cc8db914163cc4275c41b118901f60088b7507322d9448688af00e601d40288077009e014c23c8aeb0f4e025c049809904be43e41108203004626f453d807d1e62282c7a28d4880fb) (q (ReplayFast.packedGroup 6 0x24c59080e7164a292c3218b09077e227cb1143bf81262c843218035006600dc6d38c9107120edc5888b19085e0dac4f88ed9196a28247178f01166208f6767800881cf23ac0498b21006a00cc361864301ce369c6488389076e2c4458c842f1c0d039e01a80370f3a1f1c59a88191e4102560498b210eea3eac7de4093806600dc0738b25012608f45a083bf03f213fc30a8b2910ce298404a88eb122a247459e8b350d1a3b743d18b1d03ea2c3204ac0e7164a00cc01b83bf03f2185452689f5133e08f45a084ff1652024c04a8031114a18a42438b0d0f461ea459a8b1d2f2e2c2419e8d931631121e4538389305227821dfcb390426024c3d38b0d0f4a2c743cf8b35047a2d0404a8917117a0c667d082150d6508f604980e7164a00d401980370da618545248cb51c5e2cc411e8b390f3e1e9459a8b1d0ea63c6211ec0e7164a00cc01b86d30c2a292465a80351c5e2cc40498753063a2c74bea87a91619024e0738b25006a00cc01b8093167207e4904861483f31b4c35f802d09fe2ca2074c08f18c9039e0738b3901d22ca431697dd01ce2ce40748b290c5a009c5a0803700661b243098035149232d47178b310f4a07e458e421391222cf2074c0e71672084c59e80e923262c7431897dc846f26a430540e98f3e03a459a421381ce04a64488b3881cf009c5a08095006a00c401b80e70caa5d6c34d84c502522cd440c94ef1612084c3c18a730e2e384c58e86330a41084e3d08e13163904a632a8cfc81cf009c5a08095006a00dc59486c901ce29245268867196a27d45308ab11c5e2cc40948b350e5a2cf410988f1161211d43178421046e2c44c4c8b1922c6071c004871f0d1232c211bc027168200d4019932f272e0022109c65d19362c448168acb163104a601a80371435039e0138b4116521b2404cc033006e185204bc8fb1199025604a8b390f3a00d401b87c70f9a2cd404c8b291a26025a04cc09516721f1c59a87cf0f3a00d4019803709fe08f440c878314e626a4b3e8b250da6185204bcb1d0c5641ea04ac79d012700d40198037241618d45848631163a18a4243408f8eae1d543f5407782a202da03acbeb185a2ea4a748ec080e71e743b54069854e0a7c0aa814b0aba01c2029cc210e5a308a028d01d182d013e6188c2517ea2f2c5cc9625182d007e008801f0062328a008c09716c20044027919316b1013e04b8b6100d22dd41df80112eb6131495a80b90caa0c640948b5d00e601d40288077009e014c5758093012a026427386330a3a28ac4cf8119071228c2008c06916ea0efc04b823716f24ccc18c812916ba023c039807500a201dc027805315d600445a4809501322d94109862f20ee607c0738a5d16da34bc55d880f10322dc4b078b551bde10a45a68b510a0b0cd42cd4097863208dc5bc812916ba023c039807500a201dc0278053077e2bac0348b7500222d2404a8099012e2d9410995e30d1a18bc5a68f35279a2d6204bc06916ea13fc5be850500222d2404b8d0516e1025e0348b7509fe2df40088b490776025a282c06916ea00445a4879d0faa161a18ccb45046e2de40948b5d011e01cc03a805100ee013c02983bf15d601a45ba80111692025418c850516fa13fcbb98b6516b218acb8d4505863201a45ba801116920f1404b8b710faa4d3a04bc07300ea014403b804f00a60efc575806916ea025c3d085048b0f025c5b845059bb62d6218cc06916ea292c5b0423780d22dd458d812916ba023c039807500a201dc0278053077e2bac0348b7500222d2418c8b450a0a2df427f891516ca1f643178b59292208da282c319168a01a45ba872d16e204a45ae808f00e601d40288077009e014c1df8aeb00222d24b5a81f516b10c660348b750e5a2dc40088b49078a197418c8b7d012e1e74455431980d22dd432e801116922454917409782522d74047807300ea014403b804f00a60efc5758097013223fa094c011169201a45ba83bb00d22dd40088b4902231f3c6d3408f80d22dd40478b790e5a2dc4806922516a9023e0348b7500222d246228c6316aa2dc41e087d502222d94478808f16f904460348b7500222d246228b5518c62dc43ea83c11159039e04a809904263fd423a406980222d240348b6d0ea6371c073406982222dc4039807500a201dc0278053077e2bac3cf89010252086c04b8099102201a464f40e780222d245ac821702222dc4039807500a201dc0278053077e2bac3cf89010252039c6b7877104da131418c95ad23910efe008859916910c660088b49042e161c8d1411182220c641df41118a0a00445a487cb02520c8c49d811116fa41e4791908f08a63952088c50500222d243e5893b0646383c809893b00222d241918129043604445a680e71e463ffc445880f211e45647148b5088331064461431991d614140088b490f9604a40888b5511f224145be8b79255e55f46cf8319041e0932282cb65103a14141dfcb55077e2df44488868877f04a410d8111169a039c1df887114111416282893118951416625801116921f2c95d8f7f00222d2419185052f3904a63e2812911d600445a4890116e220745b288f716fa23e48098b550646383a47bc12912022dc440e8b651b6a312a451ceb30bf52076488890316c62d523e2c01116921f2c40e812980222d2409487b9025200446b88b488253) (ReplayFast.packedGroup 6 0x44018813c942300c45b749ef80223d5a4f0c0310022457a4e9c0110062421a0e4c031039125de0189168800f00c400349738062004463d496f806200444bb496d802200c44b9426780620044133496b806200444b6407b8062004403d4951802225424b3c01112dd017e008805e929f00444b5494b80223282499c01112cd24c60088f52925f004463f491981b64d5a46ac8d5120b2fac5288be692072f946f78b8892031f1c8ea48ff8f5227da47bc3ff224d230e4228e36915b221c7c1832490e3597c3a24869844e2eca40ec3831ac20dfa40bd36d24251faeb588baf2ab630823ecc6d31d951f16b588c1328b630b2309c1af2951118667c8a4708c203f2306cbc11772244c4858bc70e5a2f2a28ec8eb278e561a275c7a7186d10ee1138c3a806f249499c8036874f4f64038425b882a3444193425785d23ca2109c213082204a2109c65b019a084cb5584d50bf905ae1e783d702d644aa094c1f924fd03d60ec951d076a095c71d813301ea0d1409441f9aa3a196c0fc4257a3d2444c69f4213aa3a07e60668c708253249c88984ad2152129a04ac6eb0dde003a02cc1d9203100c602c8b390062084a049c21917ba1dc201bd6c5001d00d6a8e9658806300c458c8033882a13aa018c059167207e4588838f13c200dc02c8b3903f22c441c78093165a00d4018803313e236e43a88095166a437c78c8203163a1ec475e4095806e016459c81f916220e3c01a80310f5a3b0201bc129167a2c3401b8b0900b22ce40fc8b11071e024c5968035006200cc1b489f323da085c7218115017223d201bc0591672084c04a8b41004e2c9402c8b3903f22c441c78035006600dc629946916522c8480b9478812b03340fc8b1100b22ce401a8033085e3d6c4f98ed913522ac412b8b2908e22c940948b3d28d245c45908629012904a602c812884af03341dc865724d507e60498d8f165902661d38a1080b3024c596805919ee2c7204ac033006e184c12a86c90875016612b8b2101262cb401a80310a3a0254315863316522c248df805925322c64586830d0132272c760825b0716080cac98b108133095c59080950c662c240fc8b4101321b4c5258b24813313c412b80991641025612b8b2103f22d0428e851301262cb40198037012a2c2494c8b0d0f5e183459486c922ce41ea306c51d01262cb404a8b0925322c343d7865d006a00c401991bf16321ed46cc8f6d07123734588409583f22d0412b8b21006200cc01b80950da61b245928b292eb64ad426280b900b21484515899f022a0e249a140598a3a024c596879d0f5e2c343a88058812b095c590851d0a2600cc01b8613149236e46b9860d012a2ca2306c51d01262cb401a80312466195458c92eb161a0e5c3d78ec083f314742898257164200cc01b802709fe2c9459481f90c5618345248d73012b025483d451d966a024c3af8b2c88772f645a043638f6a35c2160ccef13a5095e21d83a508760e240498b2d0f6a1d4401a803106c62cf43968ff305822cd45868b2904ae43dc6938b1d0c521db43d7820320f6340c12e425786c62cf4588891504ae2d021b1cb11115e10ec1c48093165a00d4019875f077a0edc1dd8b3516122c645868257168213fca9883631629095e21d83bb161a024c596875f166a0edc58c830d071200d40188033085e0dac4f88db91e5e095a21dc0931b362cb204ac093165a00c401b875f166a1ebc2e78b0d28de1472049c43b012a024c5908035006643246d5879d0712507c53a89f506d20e94588443b812a024c5908031006e2ce44488b3d0836205ca358b1d16121e9431e941f14e61c5c29084c5087518b66e08b0f2435121e37f96c088172384471913724350efe1ff832f30ae59d490d42858bca5c3a13ed3610ee1025604a8b39077e09f4499821284fb2ca413e80951672024c59086411c26106c109427d84fa102c04a8b39163a18dc83d8487144109f604a8b39077e2cd44988212824b085c1d983230f965e1c142827d0b0e523cb1a8601207a012c092894e8b0f0ecc3e5821706460a14bc393d50eda1dcc3aa947109ae02fc025440b877e025459c879d0f4a1e9c58e8b0d042e0ecc3008fcd27a90efe04a8b39077e1e743d287a7163a359c58643bf9632025459c83bf16220e3c01a8033006e41b43c043bf8c5a2cf458c80951672024c590803500621f141df8b0d0f4e102c48b85871669102e3168b3d08163e1c58a440b812a2d0459c83bf161a1e9c1968b1911d600dc21498230b362cc21dfc62d167a2c6404a8b3911d6085cb1a840b162a1f645948919125e2d0459a88192bb20efa3ecc093164218b459e82172c6a1f64584840b162a0fc435480b9012a1f1458c8b3911d600c4019863b022a26647218a0915423c4c44d8b41122e3faa3ecc6a9074235d4c2980be8f8b2c6459c839b07322c24a348b0c8c5b02540944615a6c217f21dfc035006e1e7c8da40e799863b0204ac095161a00d401b80e7167a1cb448a892d00722cd45a08b19162a20643d189ef2a65039e04a8b0d006a00c40738b41123a248459a8b190f460efc58483970b0f3b044e5848799c6507a1dfc09509fe024c5909779009a48c2073c095161a23ac0498b21006a00c401b80e7165224d449c8b35163220643d1878314ea32d40878ab31d82233c1cb838b08422c246438b1081cf))))) (q (q (q (ReplayFast.packedGroup 6 0xda40a081430796087c586452f9356136444980290cd214bc38c8b9f176b033c9b09514973f1c6447584d90bfe17f432086530cb6528ca7095870d763c649ea817f111a1d543ab8353016e0e7c81d92d102011c6647589fd19ee136403787190eaa1d5c9b0885f0bfe17f4356858d0cb6528ca70958700921f242a090351bed1c6626c8f192946194c9b685f88a5f22444d58cf7187627f45d987a709b200a433485490e3201b40378bb50422217c60b8b9f019a4d840418b9918ca2d5c31a84dd0a5e13bc8f78a97186213c4a3c4b9f912201bc4fe84d90cd22ed4108885f182e33dc61d8bb30f4e17fc2fe86890d5a18a432d8c312dae13bc54c8a97136e13c4339947904aa134409d8b9e976b224467b8c3b13fa2ecc3d384d90ee23e843a9875726c251c4a2387c92716217c2ff83890c52194c32d8689113630c4b6b8b9910ae39745e5839f23111c664d584d90052152438c8bb50ee222349b08356976b224467b8c3b13fa2ecc3d384d90cd20864108807110be033c69d8c170bfe18a4329865b02fe30c4b6b84ef152e13c4a3c825509a22e7e26e80d1065a2de65ab80b68e3322444d589fd1766136497793d50e321f2478c8fa126c24e242ff49fd842e1f447d047199356224467b8c3b1fd631249ea8bf525de2f841f884d90a262bec014854920e62f2c5be8c432716153c2a58b9b16f21c3c38c89fd14123b548c287ff12921f8c1ea49fda7aa2fd4186839925de0fc4242969919b63d0238cc30d073227ec4fe89b51c3e3d14503889b1b5e1c642424b9b884e05048a3945e96f300a44d588911886152c2a6854f271630ec7f58c4915f615245bc8a8b15123b544da96b7193e46143ff84dd043624c44a48b5701460f543ab828704012de69c58c4318920c3461d8b790fc61094a4482251daa269a5bec7532efe1dc25bccc4918864e2c2a6854b1b5e25b48d74b75885244825b8c62908362dbe8cc85f8959335b44209323001d26ae2a4852d883614b24bec5a10b3a3922486c4db0b21231e4868f030c6e38aa406c05f10191e1e0df8a2a8e67071c1cd92a11c4517b621489aa8a5b53b426d852c805300a42a487330a5b106c2fc85ff019e4d848ea8771043208441a780710106231c2c88b5710f614b43a085ad0bd91cce014822d88364662014c8910a9200a46124077aa3a3372014c029004e22444498077045a1a6c9d2897d2992086469697f702361d543ab87730d0e14ac3c3422d8cfe01de014889111261af44be8ac916de085c5d980770e66033c9b0822c8e67224c01394d3112217ec2ff862909b2136c2698c0700e2547482c926117ea23441cc8e2080ef084419f834d069217ec2ff84d909b6134c038815100ee063430c81230e66199a5b7ce611a5a5fdc5b0811b111a1d543ab936129821dcc342835719ba054420f4ac980521af44be8893004e534c448806b043208b47308d2d111a4d845b095290d0a0d5c5f088d702760fc44d5497d9126009ca6988910d364e9461894d90432234469697f7156230ec08d93611c3e3e845fb8c07071218dc3d2889a8053224c01394d3112210845b7897d005256ecae1839f20b22b2435193a504325392564c22d2b8e4212116d7f723aa086402a8b9b159201c42fc85910e5e40e2014cb61036a08b43a996010052003a4bec42112fa19fc9d282192cce4d84bfb497d884256ecae1839f0cfe25f49d2908501252dbe197832d2b852db660b863f186100962bb802496d31a6ca8f4b6782b62ed2042c26501092d963aa8757017d1dbe19a876f001d2d86c2d8b610cf652145b1d4dd02b52d86c2d867b0bfe4d8475a467ba74a1a8c33d840729423d540414b5da5de5bd251cc755111d1dbe22b97f4810b021462041b5836a1dbc5ac8a39193a596c14f93a4947300640da876f02b262920dac1590112537451c93a52d9645340da8b550bfe2d642ad856700e20aac0c3924096b35374b64939e96ab134cb6494849473056451c84d306765b246e591f894730564b41802702b2022c0da868116aa1ed43e38d072dc6616c51c476f82b2115c22381b50d021dbcb654b5581161dac7b2875514711dbe35194a104324bc477f85f726c236fc3b74b538eaa1d5c51643ad81e20eb49cd4b5196ce4bbc14f815b28712d36401880112652d266178c1529561afc0138c22828f07140df814712652d1660d8cd317d12d0640c8a3721992cf67a58c0e96734eec5c54b3592062fe2598c2bd040d093612682f911052cb64b689329653089c1c590a0964b2ecc129cc1704a6301a58dcba516362e9c5d58baf17025ad45d14b2197fe303c60e8b9101b618cca074b1d844e4daa58dcbaf11de2eca58cc0db07220daa008c01118f92026008880882e300448344031806200440b840fb8062004407d4afd8062004457e42ef806200441774b158062004494b4b13806200445a94b11806200448b0481b8062004440d4b0d806200449434b09802200c49d941cd80220732565c031281129ee01880111c210a2e0188011051520ce008803110651b8601880110dc129be01880111d51059e018801102cd299e008803116251aae01886aa94a3004462d412d802204b2518c0310022552a187c011061d28ae018801119c1081e01882068a73004401885388af70044018857a929300c40088948943700c4008928c827b) (ReplayFast.packedGroup 6 0x87c054cc9709e202a2033c031112a23ac38789ab112214bc6038893065a059cab09595073e3294202844f01a2086cb2484a5095610449ea81d326da136c7f283d500ce30ea0b3c89313560cb44488031053a2ecc44a852f0a920f5c25a839f20b201c426d8166896b224c44889ab006223ac930935d108a210c25a445f85ae17fa1ebc32d11d6301c037806b0432564ca7290df1732498461d804307ae131426898030c12117c44397530bee17d48f8445f980e17042ee8525144213c41378e3711ce1af4ae8426f88be09ba304cb99101e21dc304877b8c7e2b12304cc07182e5b1c47f8609229d134619693610ec64d7458797531ffe12d6a2595fa87af0b5c2ff85fd0e4e4d7442195fa853b23ac4d58893053a0cb4b9387cb2ac256547869554853b224c4d58891042e2254387852f180e00a45e5824d26da09b4a8e807d17320a740f384db00e20fb40678bf506ae484c80383f1182e2f843bd97cb084627b43379120853b22444498c492b2a021c26d96e71d5e0f546218c3b01b62dcc7888a1884db085c637424d842e31bc037821711d654741f6807d2b2a012c3e5831f21be083c126827e80631c3c4d588910a5e301c44980290062085c25a84db09a60fb4a8e8bf500fa2e64025863d0736226c54c8a97136a34bc64b84f111322db460b919b23de09b43548357200e5d4c5e583f117c2491c2118e7b04360f44068827f0cde35e43dc87cb2c86534a136c2b3135622441f68bf52a3a085c57d802926c2020c0f284d1179624c413682012c720a1c14e8be11886108c2a7854b12920f5a136c26d23a924c697895ed248e086cb814899935622441f68bf517320e6c297804b042e1dec05c80cf010601c40f280a909a358d41d0823384665c0a054c603135622442978c07173218f457d80291796134406d866f23c2137c054800715f91dee10b86a9200e2f2c73e8be0896b26ac4488031042e1c3c2978c071d5e30ec3b8888d26c251c403e86a910de0e245cc8bcb01b6256a1eac89116da17e20f3c217250900c64d588910a5e301c2a481e700620b5c387886f11222fdc5d985ff0bfa4db439c87370cae0864277877121be2a7c4468c3b196a5d4c79388fe82cf1ab40b342d7819e4d843b8821926da01c40b3c5e30b2100c60f3889113562ecc2978c07098a134c0b38031017203342fa808320822e64277821101a22a7c86f8d731876453c6af96c68063079c0b3889313562244269951d09b6131442e852f009a2ecc3878c0715f600a41ea8b9909de010c1ce8a9f152e2a845518db91ae613c4721896121c2453c2ba85950baa28ec51e8a41130a0b5c803955917c22fd425a82b31296437c01881c11876534c08b8c5d2d8d12d657d881700e2305c0b28ded00be25b4212826085af224426984db1766301c101821904222ae45bb881700e2028c16b8c1702ca0084b6d896c87ab195c1ea821927e50f564488bb32b26401c1ab955917964b9c5f083f117ea33242118a971546325c4b08e7b253a11fa0b3c9ab1122134ca8e84db17661c3c2978c070c52226431e8b99261e1c2406683a3076a4db45e58bf50432437c803835718762f841f897912b82108c58389ed1db2167418089b514120f440b3847e83cf22444d58bb30a5e301c2a48c4903ce203c1ea893109b6134ca8e84b50c5218f45cc930f0e120334ac983b526da401c1ab8bcb17ea2f841f882cb061a1fd497987e5188512d64d588911262134ca8e84db098a15242978c07176631240f383d50b422bec014877b017203342fa808320822e6427781e501a2010c1ce8a9f1b7235cc171914f09ba12d431182ef182d1dee44891a3200e55641ab838917c22fd41f88cc917360c3454f8aa31b7235cc4b0922b28be2f2c212959312de2e644e28043229e08bc3bd8ec09263224c44889ab0a5e15246038bb31892079c1ea8c4490df22445b685fc896326ac448852f180e010c1c485a110d60c342928523231212c4012839f14262f2c4b6912925110f564488203043208449b694ef173218f4021839d1c462a7c6dc8d7316ee21ac1ea41e7935622446248bb30e1e14bc603854903ce080c10c821126da53bc5cc863d00860e747118a9f1b7235cc5bb886f07ab149429184c509ba17fc5ab808283cf14bc4498c4509b6224c4d588910a5e3114269951d098a2ecc60381e727aa539466e955924fe2f2c82a80b91732410431e8e2301a2036c54f8c171ae6188c26e914e83cf26ac4488c4917662fd41868399112614bc62284d3180e1524498876d0fb6079c66491ed019a564c803835717962f841f892f3162e1f8c5028c431a5e0ce47bd94d283cf26ac01488911126152454b8d2f03ce310c19c94d30d723ae45b68c172b4e2f820f3caa11c862a7c6dc83990af226ac448852f180e2bec44987ff0fc6079c05c80cd01062e648f681e5008634ac08c8023038226f44a741e7953226d41cc889113562bec014900706ae2f841f88b9b03ce0f5409f8b08926326ac4488c49061a0e642978c0715f600a43a987570ea24d8462180a31876401c1ab854f0a9a1f8c5f083f125e62e6c5e589312b261bdc5cc8c4b996a2a7c7114c458ee245d43b94bf78c6218f460b946517312f6626c85fd161b4d846324719842e2eca1e5c8911732305c57d8bcb09a2036c5228a4d136a26dc4fa867306ce)) (q (ReplayFast.packedGroup 6 0x86c407827f05fe58c42414195980e1d4475a819517660ecca3b8991248d065660b8b991796093c1e3818506d20d9406884210c4e506c26e9452830b1dd4618821b04460612054c9ab112200a40188c3101ca2e640528bcb0a5e301c31b8067072a226c54b84f11d22305c5508ec31c862a7c6b98db90cd2468c101821715722ecc10d822704462ddc61d80a90b3e1b1493a818584ce287c8a196f3028720f424840a9a346085c5d98b9918622bec3348dcf217602a45fa8143060e04c64c3894e8153468c10b81310bfe136c26980a90ed24f5401a41318ea230c4344871d2de6472c3d986bb28764162072c891135602945e580cd01ca0e241c987192345039601880290cd226ac448852f025a5b5c60b80cd00ce301c61886370a92226c54c8a97136e13c412a947901ca034426e918916ae0ed4a8e9059278602a405b85ff02765442072c9ab112214bc6038031186218dc033889b152e13c469780290cd204b40528bcb112611c4a6981c901c904b606692ab0c8a51ac26d84d324d61aeca8e83b92b22061402682112e1604c2072c9ab112200c461880290a5e301c31b806711362a7c6b980cd0cd23124b7980e50d7a5b5c9558645098a2c02072c9ab112200c46188029014a2f2c2978c070c6e019c44d8a971a5e11c45508ec309e2325c54f8f4515f6231c59990bb0d121a3c0df946b182e3ecca3c859d14623f843ef8832814b019c4d588910a5e301c0188c310c6e00a43348549025a2fd40528c4901ca0334ac982350d52080cb6b8bb307320c3444d88c7153e2a5c3448f451b7213c42ff92b304b257443b387691ab503965fa8c310c6e2e64b4c839b11362a8476193bb0cd62cca052c9ab11221524014852f0062019c0968bf506b6301c618863715f609d45d9839911362a7c54b8aa1154636e46b984f11c863b0c4b081950392180c11a8b992d32010c19e811901720294072914f0a4a167428c85750d7a486c0a18dcf05aa260c4c3894f12da44a413040e5898a12cc01285ff14261a244c5948b01c908d606683a30c8a49aa0e4cc07186218dc3348c172dae5744a3c883d09ba275a0cac9ab112214bc6038031186218dc0338549005204b45fa889304ea2ecc1cc889b15423b0c7218a9709e234bc33494d324ea33ac4ce8e951b1623345f084210b4225b44c1814307460cb485997f9239657420a1cc3117325a6402191bc825b224c1968891180e30c431b866908de0e7c82c829d09b606dc3548c0923460ffc1018be10bfe1a2409691cb0102534c93a814317325b8455c8a97043634bc1bf84211b15050e6038c3b1a320414a328c172ba2511479a89a3148a20bc0ca89b722a20722096c89311220cb41cf9059053a06dc26d93c30bfe1a2460483ff17c2468c10186a917660d6c6038c310c6e19a462496f3046a534c93a88c71e060e745308a5f14c629745cc8867136e3d1469794650ce642243668fdf182e050c0968254846b0cb41cf9059194a101410d8ab917325194b7296d70eaa2d5c11a878f23a90a7672b94e4836f4d846c64067806226ac44988eb29465384ac38067065a0e7c2029059010203349b09571145247543d98247042206dca7f4081865a0e7c82c84050d5230249e180a927aa17fc8e5858d2b6e091a033c031112626acac38897112214bc6038c310c6e00a4334854900ce02043ab82110662333caac41b780de33d2040cbcb2b0e5384a5188eb180e020460b96d7036e02a42ff86bb239630ec0928869132506de60b8bcb2b0e5384a5188eb180e01b403595a1176601340db84d32a3a5aac5cc8e6b24f230ea0dbc06b00da17fc2fe81850cce5aac1da8ae92a3a34fc09740819796301c040806d2b422ecc14e85ff0bfa4aac0bf81851732010c1e58b570a02186c30b887d2d8a06dc82f43cbab422ecc5e5951d016e55640688619266a186c1018ebd2d8a4fc421d429d80da134ca8e955902cf1d9c4474081810202a626d84d327aa01c4a8e9858810317fc35d91cb0b1a30ecadb89ff1bee2d5c31393352b56003a033c89113562f2c01888932b0e5384a5188970a5e301c2a480cd26c22e6402b8e6b176630ec02182272ec6020c5ab84d309ba1dc49ad82030c0d00c64d588910a5e301c449803111d6225444b829d1766019c5e5816709b6134c1e580810172033406785f501062e6403881e5008602a460b83d724c24f541ea40a9912226ac5cc8bcb01b602a408a43d791465bfc86c43d59126224410894d32ac20c84a8b82d321be310c14d8c3b152a2f82040c3cb09a6547426d8bcb1766301c9098c17010255649ea82030ed21d9c93f8b99008649e406d8c3b1d7a086c84a40818796484c930959524ce204ca96808120990f2e269951d09b62f2c5d98c070bee17c49b68219200e55645f0926117ea565486f8c3b209a57043768ef282cf0a7444b889511d61c3c29788911356224c2a483d502ce2db460b886f28ca0b5cab09595271a4ddc6bc4167805226ac448936d0432438c621854d0a9e2f2c5d9852f180e15241e580b9019a059c5cc40a9932e02a44ca43cb8c06224c448936d0432438c62186ad0d122ecc2fe9761200e195c3938be1078e0f2caac86d32a3a534c6fb8b5687ab22444d5829d1766225c44a89ab0e1e0f544488bcb0a5e301ca7785ff173202e40b3c04301b604549498997132a) (ReplayFast.packedGroup 6 0x281c5068ed9136a3b0c7ca8e7b079e1c7c11580d71ee60aec3f1859f00f629f2255d3610ed9122e26d8772832b2fcc83088b7004e3984a699663141e3102015c02b024f44ec1b181f51f5660fa058d13b0782376c0258d5906c65cb4c1e402b80ce1e742a480b10c52196432a8643024e346c1ea97950056122c0ca8ba48917364c0169787146a1b2455d8ab110ce182c30784dd01a22d5c9bf80831b06122c604402b8ea2203c015879523aa3ad40358b4f0ff106565fc87af1825049e05886550cb2019c0938f89062e242c5d4875f0795049e058865d0caa19640338029024e00b428c83d52f2a12ac297819489575e543a883d517462ebc6c684aa8a5f1d44013865d0c86195432c8d8d09621ebcb4a8bf889632e546098c2109622f1a28cc0270cb2247418b865d0c86195432c879d0ebe5db428c8ba917022e945d384b11739146623883cb09a21ea45c48e2509622eea268cb91183a2f0c258c68d007d0c5e5f284d11741049e058865d0c86195432c86290a92049c18b84b117ca13463d4875f17d912c631486590caa190c32e83170f3a1d7c23883cb0d9212c4af7886715625aa4c1384b5901e36c2258c75f074a0cb4bc392f7013e0dc21e5c3cb17f911c65fc87a9181d0dc61d2832d0ebe4bdc06886c90c1e219c558847522c610840048a47048e0bc41f7431797422ea45d18b81174a1d7c3648def17562e7427383a5065a2bc4b7597ea824f1e7432c86432f2a195446489432eda049a0cacbe50f5e2fc2093c7510ed61db42698211212a4dbc1b88c8281631e745ec80b1024e1e7424f979481631e7445588a511d6019c0ca831709a602c4bca8c91077a0edca8e894307aa11c42558cab2ea912ae01387af0b9e2e845c08ba7173a071c31c868d0e4a29a44b0953123ea0022238c02711d62e546108bf1178e58ec01f900318250f565fe8ba90f5e30b2058c1950ebe02c45fe8ba907971ea461440b1832a0c5c269951d0f3a22ac1de8c910ebe29c405888a5126e136c1c488eb07961d4c9b08767200e0d5c004903107e20f5c76c83d52d02034478f961313462cf21ebc9fb14120f3c3f193dc87971e7445288eb126e29c464888ab077a54743af80b10712240406785fb2b221a9c0bf8211016e03441ea8ab10796585c6c48c1c87971e74455838919220ef41ea8ab1114a23ac1e589f31c8610ec1eb95d513a22e821ebc7a9044e2fec1b08be487971e7464888ab07123ad41e543d593323b641ea83d708772e0c5dd8bb9218a2e721ebc369271e612a1ead61706ce2f0a1e5c0092d023b2442c87a917850d862388edb1c150c5e3ce82738bfa34ec0cdd36123a906563ce8bd880cf1e740148c4d00ce30ec0ca819b17661ea45ec8c0683371e744558c3b22763cfc67f80e518921e8460384d90bf234ec0cd8071042a3e820cdc4d90b1a09cc7d040e5914a24d40724195805231340338c3b0cb21974603804b0f521e845d98c49030b09d4c1e40678052019c62640e594e231aa054c7512106247441e92a913ae16b444440a5a39a2212033c79d0ebe31241b18bb30f5e301c018c65917b100a644889ab0a5e301c01487b10f561e945d98c491876085c86f4029935622440549361030a2ecc67d8891135606145d980a9017200a40188c3101ca2e640528bcb0a5e301c31b8067072a226c54b84f11d22305c5508e43192e34bc54f8f45009619a461d819b01ae06520cdcc3b173230c41b383690226108410d9699024a3d64624907505fe0c5c4ff8fd12561065644889ab014a2f2c0728b99072a14bc6038031186218dc033889b153e32d454b8c9705aa02a457d854901a6066c0ca85a10ef90b567f097a8833722444d580a5179603945cc80d3015214bc6038031186218dc033839511362a5c6978a9f196a35cc57d80290a9201ec54181950f021df41b0892f1b16153c2598eb11061065626e8194830b02a405c89ab112214bc6038031186218dc03380a5179603945cc839511362a847218a97192e2a7c65a8d731b722bec014854900864fec183811901ae034c0e3818518764d6c65684dd05b206565ab8a7b03ca020a0c2c0d7112230c46038637072a226c54b84f11d2234bc54f8d7311261dd40ca818506c2362ca6941959122301c021824f0c6e0e5444d8a97192e2a7c6b98db91572097c7ed82bd04ce081c50f85cf228502a601489ab112200c461880e5173202945e5852f180e18dc033839511362a5c2788e9115423b0c7218c971a5e2a7c6b98db915f6224c05481951b9e42ec16a8bb30086066c61d830707aa0f2c55c825f1fb60af459643d5992e522c894819301ae19b44bd43cb8446086c0218afb030a25b4a698a13119a3f8c40784912de50c1e2ce85950a450b56448821707662fd472e86890bfe136c26990072a3a2f841ab842307e21cca0cdc9ab112214bc6038031186218dc03380a5179603945cc839511362a847218a97192e2a7c65a8d731b72224c1278043044e32b476f83c726e62ae41b4825f03360b64258846f1661065605489ab112200a40188c3101ca2e640528bcb0a5e301c31b8067072a226c54b84f11d22305c551896115423b0c7218c97153e32d46b988930cd21af42cf866b0d8a49d40ca8c3b05aa2ecc113935b1ec60da216ac04b173230c4603821707662fd4b4c947700261f2c28c87810efa))) (q (q (ReplayFast.packedGroup 6 0x27344e58ce3192e4d6c76f82d50fca07b453d428b842e0ecc13e91a2849b00a40b38c1528ca2e5c2898bc90a9214b46268bf3071a0a2c03686ad185e0b3c620824d00522f245cb8bf3071a052461c802b17620f1c11380430b9a4d84a38820304ba272c67187df1dbd17360148149187215244478eb52a3a2f7c4948b56859f00a408d8c23029230e42a4875323aa1fc43b8821717621f6c113883706c2313a145c16700520a2c62087530a923ad45be428b80522fcc0b39465172e144c5e481490a920b3c5d883c705160b5e31f85fd26c20b5c297c7db0ed50a2e0218029029230e411387dd071a1a242a4852d189a046c6118af7005630bc35d806b019e05fc0c591a327865c5c1018bdf1d7a0fdc069828a859f00a40b385490a5a3134126c1e72aad059e01485490a5a313408d8149187200ac26284d909b6134c2f885f717ba3014a8e838902ce564480395b906ae01c435d8bdf17e60b3c4f387530eae1d8c62085cd17920c1c60a948d01a25c2c73d8b9700960f1c4f8827f049a32d410d8c9f0a5d1736014875318821d5c60285490a5a0e8c3548b971762137c56c8c1489bf00a4626811b1846052461c802b09ce18cc3fd914f0f82311c51094d31246338c753935c860f139c21184672b822e5c3048bb082cf134ca8e8166823700a40a48c390a92009c08d8c4f060e313426f869b0d4e4e9461782190bda17343438219005600a47d0877323aa083c60284d30be214ac57a948d182917b60138c4f1046398462045cd8d7a0c1c26f93a5043200a40138c4f0d36533c3518149023630e40158549119a2ac476a877d09ba2d5c33d859f18823e842a4802b0d7a00a40138c4f299e23345588ed50efa13745ab8219185e31346028af50ff63054623907109560c54adc89412f39137e1838029004e313c0a4811b187200ac2a486850cfe04ec35e84df17be5304aeb86290bfe13642698c052a3a167c62088231cda305431f888f299e1d9c7e5835719ba2abc1f88b7517e5167e3a9971289bf19fc8ff8b61082b1d4c8ea43078d4a2c0c0148e6311d61524352867f0d7a1a1409d8027189e2f7c46283f1082a2fcc2f6916284c33b8495941498b9a1ed42e6854902921e241af820996ae5472098c2610262465a0a4c5490a5a05220cfc2092a0105260148c150b3e2e5c0cf85cd189a1edc3dc87b3180a199c5d88d8f17920524437942f1dea3e220a4c39101b6010c314802b0052152405c85f3022a4a4c4cd8995043e35cc27883071d6e137c35e866f029121be6c7859f033e17343db86670f7200a4314886f23460d7c1e3832f2a3a3bd484e84d30d3617fa437c2190ed24db42ff459f833e197432286570cb626ac01485cd0f722ec43d98c471b1e2f24626875110de2fcc44480cd0b3e17fa444c751005231346028c2f16923054344921514d23ad44b08e4117bd21be01480cd0a9257241da91a32efe46ea434c32d24bd21661dc9466906703f49a68831810617ea415c083016d19be014839101b604549498995044613c475b8ded0cde25c4008419f8052207c2e687b7180a1ee45d8882b172e010c8f687b30ea200ac2a48d8f20062f2460a839101b620c405c80cf022a4a4c4cd89950436088c10f8d73192e13c41838caf1d6e137c7d4819f0d7a2d2426e801123de2d5c051897100de0864b1c866f16d2308a418d26b0bf617f41e3858f09a61da4adc482b8ea21f8c384481f8f6a1732404d4b109fe2dea3f1c88f2a3a0d0463346518ca2190c8014733811a0224c584719a65a02da366d311182519b65c58be71d322fe2335d009185a2ff45b58b8f17d62ea4021881e8c33181c38f449d929219ca0a4c67f184500ae4d5802a8103134c4ed40678992003cacf88e480571e7403397270056019c3ce80291762020460287af0f52311c61c91cb0ea2600c03880cf065a35ac26990df0422052456498b1108202344eb93f71f362204192849d18110206014802b17621e745ec865b00922c34014802b0f3a2f6432d8b970ca630bc3208b49182a18a426c8067065a17fc3448fa1043208449d28c2319ee1dac5cf8c390ea61d543d18c41188e181c38f871d038e17045f98541073e020426e8af129a5181e5308a5f10ce26dc307882b0ce5019e3ce80670c12181c32d8bd88c1303341dc82172345181e014802b180a1e745d887a9187217363a885a18ed6167e26989e689176114bce917d0bcd019e014802b17921e745cb80671762122c60287af0f52311c61c91cb0ea2600c03880cf0b3e37ac8d184d32b720f1a2cfc2110b3e134ca8e835e8b3f472c3a8980300e2033c13985ff0d6205fc333943b158e4dbc2cec61b016d122e1c880290f3a13645ec86410ca618a460a8b4901b63adc52689f506d2089c8488c3880cf27f4015821700522e5c3ce804b1e5a00a40158c0500ce085c5e4879d18725f4c3d0838907662fcc24584ab200e2f7c2118467182a1674abf824d102d16760148c0518725f4c1c483b3042e06542978c2e88cf139c233452f80525f4c1d98bf3042e311c24584ab200e2f7c1fb8bc908460e2457b852f0b9a11fc17f81c104fe086c1b289ed136a0f3c7b9821d0fc62022297cbdf07662fcc1c48bc914123b642608e7b182a034431f948d00ad06560148bf3091612ac8038bdf07ee2f24211870f038e18e40ca91f51412) (ReplayFast.packedGroup 6 0x3aac3bb87c70062077c3218da714e209cc3f1802d09b61d9c78f888d26c22534217900701a20fc400483671db20f5a0efc0d5029226ac255835b049e11bc3e380310eee039c755802b08e60b5c3aa875703be00b4232842f096a382c8838ed92c362ac423a8e97181d12d61ad822727262e446f78c0e83bf11bc12784b52cae03bc42181df2b3103be48e8ccb01de16bc44044b5923a009c1ad8eab08de093c004815d084656648d6808913e203bc65a880f1dbe0a2cb4b912d09a10b5e16b80d481cf0354073875305af1f1c2d040e781aa11bc4d5880909560d6c7558149005615243a987f1063a1fdc40782d7173230ec6248c07044e3b7c02180e685af0a1c237824f06b63ad400482d7061a0fdc97944abac8e035224cc26f11b623742df44698c5e57ba22fcd0708d10d864b3880a863332dca91430797f61afc5fe42d7986e2f1c5d7942d2a410b3eb588c030c7252fa145d6271819093627f94cb122a1cb403391052b3908e69018cd683cf1f4418c9178836f033435988bb10b106561fa813f228e11fa08dc5cf293d0426113836081ab046c06a8029029230e40848bc929de2e5c75f8c05032a2ec493c8c15242618fc6a8936113cd0656014814901aa04245e4811b1d7e301461c8217032a17fc8d1921309b60e241d98c15200e2fcc1838bde832b052406a80290212046c9b08195182a18fc6a889e6832b4d840678217005253bc5cb8bc91d7e301461c802b09ce036c3198fa92416293410d89f504fa136c03884d301060fb4a8e820105360b2c2608350823700a40848bc901aa052461c811b042e08445d88227032a301426c9177051617fa0cac02902122f2408d82171762052461c80d5044e06545cb839104062bdc0158549059e010c620825d0ea6272c6718ef11dbd065601580291e824c3c60286290c8a30545a48992823700a40848bc901aa052461c81b709b2136c2698c052a3a046c06691a32ab2401c1c48bf317be0c1c8b98c14823700a45cb81b709a6547401484d9180a136c08d85490a5a31348308c2f02122f240a48c3903ce065462382390337033c0cd423986ae556480383f117e621845ef4195805230bc626885d0956468caac83892b0e06520f3c1b709a6547499e41b781aa08e2084c0290292046c2a4852d01aa04240db81e7047309f42ff41e7ab262e5c6269061185e0cb46118c3909b2136c2698c05202a53945f99587038e3cd460a8d8d2ec64cf49b080f72e4e17ec1ab9007016e05f40b0808922962b720dbc1e701aa059e0db85fe821303540a485490212085c0b381e78ece36320b3cebf0bfe117c9b0852e8213035475f8029180a36340149593172e03542a4852d0ea64d8462085ff0d52484c2628bb109be305206ac5490a5a00a408d8c23029230e4015816703ce0cb406a9593172e041c387936d21c631042a7854d0a960424602877126c217f43549753188a18a431f87390e6e2ec442e8c15110e010c26f84e7101e00949028a15147e1752084c02903ce03540a4811b0a9214b40b381070ca62f64a498770820f564c5cb832d2b221a246118c2f05aa1aec3b887730eaa1d5c9b0947129261aa41ab839f0c522fccac3951b038e041c42f8c1516921862083c6290eae1d5433380f7016e04ec1ed8387048e02344c689e30d7a501a06ac1e702ce152429680290292086410b821126da03540db85fd020e0e8c6c687552dca5952083c629180a30bc10b8bb104220864196835b0d1230e45cb86671b1a1d543b280f7016e4bdc0bf839f00e22fcc2c69301188e277c4a080d9131a09bc4f19049070e236497040d9811a210cc4b40d583ce06dc10c936d0052085c108816710be2d2460a8513185e2ec40f3832d0d1215242968c4d0236308c0a48c3915ee00ac2fe86290cb625f45cb8049173e041c110822501aa09544338a611b9e1c7438f8575037a25b451d8933100e174a06ac029029230e4015897d0236308c57b854901b2035417789ef0a9e392425a8c40820f00a42fe865b172e18a4101811b1846052461c802b0a9208e4068824d1f1613745ab8607016e1c7c09d8109020e19cc12e810f14a909360158549148a29244db8cb50ce61e0409d84dd16f108e6014811b1846052461c802b0a9209549058a4910ce137465a8a610efe1c7440785c10a821d943e487f10471079e0b385490a5a00a408d8c23029230e45e481e7180a27f45d88227049a0864108936d10be30bc60a828b0bfa196c5cb83912a550a2e0148c15005615240668083172e2cbc5ab80db09ba482a126c0290ee231343a98fa118821f24aab41e780522f240b3811b1846052461c8513049a180c273828b1762182410b8b971f52292465a81e70cce18543b842d580de4a3a0f3c02903ce4db462393e316e63102145c4e724f24d6c5cb8a73019a26a47d98c2f0cae17f2126c0291792059c2a4814918722bdc0158c1528ca2e5c126828b17620e44113804305ae1d4c87182031d7a097406b80d31396338c64b935b1dbe0b544078a7b0ff20a1c4bf42d78a9205240b3851305ae00a4a328b971762010c296811b184630e457b802b1882153416782031dee080c113839108de564435d858d0ee231149b0947110ba0d5c24c849b110e203c76f8a75021e27d412f83691fb60af406b8206859f010c113839100563af412e80d701a6)) (q (ReplayFast.packedGroup 6 0x1f245ec454b87822282296c91d2949147e5c686bf171d12d655e89f689672eec5c48bf917fa4d945f244aba69a020a24cd05923a90a0661d8c2917222eaca868bec804b12cc2bb8551004909c639683a50a3e24b414082711bc511a623495ef0c562e22247c6431b36123c69343d7919203443f486bd2ed50dc67d68f1e8657450c686896e84e716e49bc4149970e2e3c5c18b9102122e32073c3a504324bbc1a840d5a922494a015c8f10d92268c9ce8992805312ac1eb804b01ce26ac06a8149005600a45c18bcb17862eecc1e832b0eee29945e090091772183431c81c704e6009caf28bbf0c865c6c5de42738eee29943068bb917821f1c0168371177a190c6d382730fc6136c3b3888d0ea64d844a68bc5200e0fc48188a0e86e3268c57a971b084240c44118bbf272e2f12195c0e70052052425583d7009603544d58bcb307a2e745dd8bc3170615245e38371005a23bc24c8bbd0c664b7c77592c517821af41958bbe8933039c0a4802917862f1c06a84ab170626ac5e583d71776012cc1e8b9d06e2152432184b525ad117e5458a871daa34bcb054371804e13fc5df8bc11d0a1a345de94a70c86551c5dc433788be213413742cf866e2072014d4f9005102aec338dba805303541d280d51f56614c0a480c7170a4bdcb0180290ece54f2014c4ab029203541eb84f3018e4bdc04f960301a22e143a9850d0a5a195431489ab005600a42a485ff154e02ac06197612eda062c9d2807111d6163424c802d20ca0dc4167910f181a39b461442cf805205241eb80d5095613cc2968b850ea6031c97b80d12c0617fc3449761274a2a9cbb688eb0a9226ac286809f0156030c0c580710b1a126401683710c5200ac1678c35181e30743ef940e86e318a45fc8a5b281e3892167d76d11d64bdc04f80d10caa18a41b882ce8933248424c938906fe14be1f782f12fe90b3e13286550c5200b4832912f16820b3a1b8d76d11d6626448e802d20ca0dc474b8a371dc50dc6273837115e22fba296c8ab30a6524c5c244f38c860e9479f84dfb0a6130606380f725ed0f5e16b80d48587020c9b3934c847b13642a185470b5a13cc63241df9d8a3c7a073c0e706b612ac4d580d502920b5c025955301aa077c4d582c31012039c1ad84ab0292012cc1e8b81175640245d08ba3175e08f45d28e8908ce2984217802d004e13fc5d38829175108f607381df02920d6c06a84ab009660f45d78ba305862e848048bab170226ac404802b0a92190c11e8ba909fe00b425a842f175a5b3cc118ab109ba3b6431180d1271d08f62a485cf038e18e411e93bb02361c8c3448e7f174d08f653489610ff647d411e8bac85a33e0497180b929a23c7a161c0d5076e48cc0ef80e706b612ac4d581490a92376c025983d17662ebc5d482c30c86551c25a941c85872ebc5d18bab17022e9427392df1f5200b45248921196a0f5c3fd89ea83bf035453280e7095626ac06a814903be00c63e387770062012c0c28b8117662eac5d08ba517522e8c4858def038e18bc016971b004e2e9a0efc0d50c86039c25581490eee1f1caf28da7005a11941c4864306b63ef43f18b8117562e845d4888d0ea6253421781c7175a0fc450740e786b612ac4d580d50292093c07381df14ca1f1c01892230c86369c13987e30ece22349b0894d154a3e020efc0e7095626ac06a8149005615240ef82c317322fd461d8391044e0b4460b80db24f20da460389f10cb232d476f95471afd0b461ad86432d3a12d2161c1df01ce093c1ad84ab01aa05242a482c30ea60c749118eb50c864c34bbf87e3019e468a161c1df01aa152416882c2896b1d4c3f8888f2a82341c70685bb0c450b4632187532ec64c3475a806b26d10b0e16181df095603540a48549096a30dc5c88c0f0ea60b449198bff18523ad42cf8c1d1d221a3478e9252896b0b0c0ef80d5029200ac2a483d71272248401687530fe2203c8128eb50b422c7413c906487af385c1db87531d6a5dfc8d185f50ee10b0e0ef84ab135603540a488eb10120f5c161890711de00b427f969d18522e3c606856124f22ff21ebc0d51356202447584ab029200ac5cc8c3b044e385c31486430cb25b1c9908c1683bf12ac4d580d5029200ac13281df11d620241eb8b9918760e441138edf14ea27d41b480db1b3a305a1ebc80911d60b0c48388ef27da00b427f8c29171e0e4470b83190c861084a5e42c3901223acb588c370ac2385c9198c030c8649e46c841df81aa099407384ab049e0d6c0a4802b03be3b7c53989a905862fc491983b705ae30b49a586431b46588c822802c858700ac06a826503be3b7c53a89f5044e039c25589ab02920b0c5cc8bf507220da406880db182e190c66b86bd2a8e52b2161c0d503be039c25594b929ee089c01582651dbe29d44fa839106d2036c0688a731d8622cc3fd8c112466335c16b8c2b0d7a433460041e983d2008a0efc9ab02922be2073c9ab0292039c0ef8af9005605244d580e703be0354237880904ca12ac1ad8eab044e3b7c5398a75135227d47cb8cad06d2382c004842d0856034401684ff05ae0b0c9a5832f0c86523444742c39dbe3b545458a75021e089c1ad8eab061a3b0466288730af20b0c2ca801f07ae5bcc60343d794ea25843fd91f317250b5e3e6803083bf052406a89ab09560d6c127846f01ce) (q (ReplayFast.packedGroup 6 0x8c016891d18420cfc60e84ff1836591c5c68ba7071a227c160927d177d0b061cb8043061a1e8411382c104bd0e36b238b8d174e010c11c8023005a2474610833f183a1e8427f8c1b122a30941b58bbf24f2089c6059391130200221b5c66304060b04695433f804600b427f8c1b2c8e2e3431c8513009608e448e8c210b9e1d443da8599174e010c1cb862508b6266c46d833d0ca203446dd8dfa81031d4c3e780810ed5014e40792568047591c0938ba700a6309411c88eb15c62e341cb833f126a3084186836b183a1e8c40c80232e0e233c466838d1b72254c5058a8b23e621cc4038805129628421c6cb8d024e2e9c11c846f00920cfc1b5847517f6010c49a8c21183a206402988eb0046233c2108eb900120e5c1c687a3184a34ac760820304365fc444f87fb05ba307a23ac7cd0cb2136411e85470e7a4b8a011c23911d611bc0298127174e2e341cb833f126a30841b5838d183a20643d1830d184a2b8c5588ab712a63b544b09185100e47cc4028967137e08e449a8c2100460e946958da517f50e365df91a72d5d0dae3da875107fa0cfe02988c908de08e44a1875f067d0d0e2698cec867f2e3460e846f0472014c46489430f8e306c0e38127174e0e5c6128343177e469c5a28c0b0c86369c1b5888d2a3a0cfc9a3436b824e2e9c1138397071a3b6476a836b01a2166c3118c1f09ba38ba1c6c23911d62ac46878738868730745d388c911260e94648832d1b4e5e1c97b86291c4a302c83280d10086139c08b8d171329014e237823911d624ac60d80392b5e0d0c605847515623b541c687cf0776085c02997a30c01014e3e7821705ba307c605889300a62fec5b9859918390e3611c88eb08de00e4ad7892b18360d0c6058475156e25844498053174e4f045c697791a490d0e01c8009047224ac396889300a623ac7f98ba7066e2fec1a182652c8e1c521a1d44d18350cde20d915a84730d0c11c802d0cde0cdc60e838d30561c821c6c337183a1d045c6866f04720d0c612838d18421f1c45383bb174e1f946058b4524f214dc5fd47e5871a3bec61047398b36307a1c6c239005a0d0c5f48c2511e60cdc60e866f0e822e341c6842f1032233c5588ed9195a1ce219bc741171a19bc11c802d06862fa46938d29181637bc19b4741a2065ed4337835b06651c863ba8be9174e0e2c449805311fa181c01c80088cdf2efc3378721183919be11c802d0fca302c5df9829174e224c3378c2500a615845fd87af06862fa447e84e710321d0400495af289a608c60d8a2f183d1f9670c8bbe8e8319bc6b48c248cdf2efc70c8bbf294a08e42b083a51bb23bf4b5c83378caa306a11cc2390f8e0cdc8648c0a866f0d0c5f482390e5a309419b874109fe306c3378b8d26ca14b45df47418012595c97e88e08cdf08e43e382618cba29c211cc23904ca308419b84ff18360d0c5f488e508421d0460e9647171a1f94878866f17f62efcc148ba704c24f023f2c4ff18360d0c5f487412c8e2e3419b88e5183a10846108c0b0fca2efc39c838d2782414c50247e58e823074b238b8d066e23942108c2109fe306c1a18be930522e9c9e08a09144a409c16b8bfa8e8358bc19b88e51ca209bc5df885300123bf43da875109fe306c6108b8d0e82302c1dd87e3a876223a3a0c34317d2513c39cd82b174d0cde19b87510f6a36544aa8c210e720cdc77e87510f6a365427f8c1b0686238c72994a9181658bc0d7982b171a2efc3da875117d22e9ca27800919d237fa39cc3370e431ed4bb6467b923e309219bcc1d0d7a0cdc33d87c70e42486c4228f852f751c863e38a71177e15845fd872130122e9a390cc0b0c52089c3d489928cf72efc11c8c1d09fe306c1a18be91842099433794bd084260ac5d3838b0f46414c5278a0517f64f04af5466f8472099461084ff18360d0c5f490f117f61e845278ff3174d0cde35e83368c2b116447185bd2f8a4f6c0d981af231d0cde2969829174e08e427f8c1b06862fa4610826512260cdc878907f17f62e342e792b3038e18e45464337b0522e9c1a18be918420c3460e87a309fe306c489823904ca302c95b872117f508e627f83430ea6186411c8f7d06161854a5488df036636ea185cc5915ae0cda11cc6190ea62efc185840b109e486c11c46198ea61ed430c8e3c8617302c27f8c1b06862fa466c8c25121630741858ad711c22394610884d00ce117400483f726ca41cc5c697b5174d0c2e60e8c0b09fe306c1a18be919b2309448587530d7a18544078837184215845fd862b0f42139c2e792b725d20c341858a5d14421a54a93461591c62f4c3f843439ab22e9c1a184ff183615845fd8615183a1ea433d866f0ea65a74605862b09ce1cdc5df82270e724f7c3f885b509911ce635e880f15351cdeb4e911109fe113c6bb467b86865a6c337cc1f14ca489461087fb184918561a18d590ea21ed479e8615184a36cc735891e8c3336548d0461599e60d0e1a18a6518410d0e1a18c1d1ab22e9c2b08bfb20de2e341db8e17246636ac3148c1b181641942738e9d204d181e21c96ae8bdb173c2f64337a26a238419b88e48bdb488498f45d5865e49722e9c08d011213222e6c7511c8a1db22cac819236d15e63a0874327f115deb7384db010d15d61c88cac8aa326dc522419983322c222a7c1c7072e0cf4a0581188a9b) (ReplayFast.packedGroup 6 0x20744d2896d05ca202c21281450969017601882cf20ca24741f281270e82008c48286bd1db2146436686bf0daa2b9c40e880b0b42206c40788e9084201741fb83f907f605ec004894b26524e4c2b98b192ff6147a02ec031059e419448e83e5120a049c3a080230a321af42d0880f11d210844278753103a1fc42a486cd0da21b54405881b0d7e2b9c39c880710a601744308a070dc21b3a430c9b70cea04fc4264853900e20144a5484f859e419428c881d0b42008c36686d5006224741f2880b10361afc57386910d26201c4a5484d9d6a002240ec7530f6a211c6808e7724e5168616780230d9a1afc8328031123a0f9409387410b421e8c1ea8cf710151b3eb23851e8b430b3c01186cd0d7e14643a98ed505ae16843da96268d9b146416790650d9e213c426800f006224741f28127108e280c3ee906711b6203c457924d181a3b543a089050e723b7c99480b502f62e2c36690b08d9f00c41679065123a0f9448281270e8222bc92686bd11d2108460686cd2782591c5c546cd941a3b0c30cc2d72c8e2ce45fc451980620b3c832891d06530ca41f2c6cd18590f8e0be8e5e86531fec39e417b87e20fdc061800908b21a640bd8dba86171f0c48e83af278a57dc0b183290cba012a167c031115e009c4a1875f059e00c4457802712861f541e2830b23f50b3e167800906164ca40138905005a10a41fb8031115e250c39c86bd0e820e2c3af8279298e292c1138f97220e27b476c89b514123ebc09d83e310464f721f1c6bd18665b2a185c30b2dd61cf2185c30b0e822414013802d059e002421487390d7a0f8c13c94c71936208c6878ab11daa0e941968ddb2f0e5bb497b93670f5223fc9a69823230a522456f8c0d01461b3c53d43e3804e00c4457875f12850c2e01888af004e250c3ea9726859f009c01888af12861af40da830b07ca3ddc167887519360f8c28c8ea330be07ec2db86870be71d540ad45198d7a00c4457802712860c2c16783e510ea326c1f181b510823ddc1d2965487c706d404f934d0d0e16dc98c42cf806222bc01389430f8e0f941d283e5193600c4457802712860f8c7bb88ab0a3207ec16745198d7a146434086872d9616242f994a08a330cd404f815b0eb64bda1f1cf77066a06d435e87d5075e0f14c2f8519013e0e041ed83e316a5146634396cb0b564b721f2c1b529ba591c1978eb502021d549b09210861706d435e93d3107201bc70d8b5080631af418586190a321cf456b906500620024452865907c900c628c873d0c321af456b802d0616241445783c92eda4ca440e880f106a3a2ca638ab11db222947cb865d0061207630c881d1f261d0240ec6190d7a146439e8ad7265224141fb802d06161ce4429881d298d214e1e487591981207658382ff1105146618586bd0e72186443090650fd2002445288532652241440e874111264d64470880b101e089c7cb89f1196a14643bf486190a64ca440e87410c320c2c4828739004e00b421788a50ebe531c6878ab11daa3da432c87a92dd9214e185976c903b3e4c30c480b98521b24607474197521b245d2473d98561b24608461986161af439e8c2d0ff630ac3a9876d0ed618643a980af0d7a1d0239ec30b0d7a1b343fd86c918221cf43a9876d0ed602bc3a0d06511c25dfc42692c28d931b2435f802d004e008a39ec6bd182218663f2906511ca238422e884d00cd0c2e35e873d0616419401686c90f8e1b343fd8c110f6a1f9413c430b8f8e0c2a300c04314b218042a7430b920a1cf43a0802700461afc35e86cd0ff6304430c87cf115e242418593b68e83009c01186bf0d7a2394470845d00ce210c42693b70d991cf639e87c70e811fa647288e108ba210c03343e5836a4f4c8a98839053e386c1f287f5145a4cc4bd847418d7a30b43a090650ff630ac3f2c3e50b351d0661686bd11ca238422e8067109a53aa39ec6bd0e7a41943da82788e7b1ed46148c0d004e1af43ba87c7185a0b5cb2387cf17fa147c5d487fb24f230ac18593288e7322bc39c873d120a3e244858c0d0f8e1af43a0912d121622bcb38802711d63a7c6a1976d17525c94306927905ae0c1a3a0c8af2ce24d647c4473d8e7223ac51a87390e7a22bcb45473d8e72364c39e87390f8e364239ec8eb0d7a239439c802700461afc35e969b11d6113c9948f790a9615845328a350a3e2ea45fe87b524f21fb239cc89116911c861da89748cf74d5428585bb0fe119be47588be8c2713640478f188c0f224c59780cd0c52315c2fe4601931e25ba2edc4fd0bb615121dfc3b7124213fc6aa9857077e184c54245ebae8647d229bd5030bba178c431800e88eb190cac24371a5c60dc47c043c5878a4d3a19fc64325c634ec35d42c1876e40443e7979f009631d211cd0891e4a4692011c0231d9e0b02011c23900462fa449b892d0cf50b0611c802317d224dc49082c10f6a2274b238b8d292600b43e78c2111d6002419f838d9b1a2efa19fcba70722181a160c23900462fa44968937124224e424b8bfb1836309401688eb17b62e3431c82c10c86302cb5c875101625e1c8ea8eb50826033c00480c3177e37ec9bf843909ba4c72160c02317d20edc45540238472224c011802d09fe24741608bfb0f9a5de419f80491c4a13642f5433f858207d45fd42c18a26591c025833f05823eacc1e42c18472)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17a208ac3671cd204520c1c4bd0f6a060a181cce5009d094e5f78bf117722fb418c8ba081cb05541f440bb81ca02ea0e1c8210446441a085c267148103964b589b0812341ac84b407f8c5e008c35c87791dd22ad418483031d862c4202ac5d100be2902028c6591f75013e0278cd101c9013e027809100a25a7c03f805518765b1c0728c0702163142028c07f00aa30ecb6380e50122013c6288c0700a256ec085c777189220247d3405180aa305c03f8c0700a218ccb238b9880a3015402780e5038631440288091021623aca5294b083875d6c34d84d3196253e45b3410b866a30ec0278c5102162ac47e5859b1885042e61d8055182e01fc7b78c0681cb024402a8c1700fe301c0278c5118625324b38862b0216474c1298c3b2d8e039419a859b188654a457897a7075e2ac45d987a92361039603f805504a630ecb63804f0122042c8e98c17180e30c4315967101ca3144add931d01a25c9c0e142538122042cb4c804f00aa474c60b807f180e30c4315967129922fd462887511eee00248b18ab51d861c8c3af96f2821703940858c9b1795042e027809117ea3144217804f012259c40728c3100aa305c03f8c0718a2350c4a1875f134630ea048c05500fe013c0488c3b24660394074911f153a24dc5e58bb3114e0f0c12940918f6a5e2c3da8d1b00aa305c03f8c07186218ac0858bb325b22f2c3da804f0122008c6288c49296a1ebc5ed8b991d22036c524940f1ae6203c719945282171ed4058409180aa305c03f8c07009e31440488c3101ca2f6c0258b99067a30ec3a883c52de6042c1fd8bb308be3ddc5eb445f98921ebc3158c432aa240fa1fdc09126e9042e04880e501622f2c19e8c3b012203945ed8b991862015460b804f18a22ecc1c881452f0e570c085937e878b02440728d1a867b02440728bdb00aa01fc02780e9223e2a7419e40e9991a3122072c05500fe013c3e387b51892323461d4091acfa5e2a02ac0550f8e5e9402a87c71a3601543e3809100aa1f1c91e40918c86039202ac091246a0244577864300fe01543aa8757291a580ca2340558f6a013ca5a80910c86312403f8eb501d20f1426984db00aa19ec77343c58f6a3124048804f296a3ad4074864305db34ec98640e980fe301c3218cff17661ebc0278c511b1a3e3a048c643189201fc603804f18a22fd440480911862250c4528d270f3a1f3c61d8d7f176651349598be1150e117c6978c4320ea1d4cb6480552c190246321807f009e1cfc04887b50f9e03a41b88d450d62524c98640e981221ed4a7c84f281233124404873f07fa369c03f8c07009e31443a98751074a310c61d83712d3e1e84c4495f3304501fe02787cd00fe43c4326809101d2250c26c8c650bfa50f43aa87572c06335a074c07f0f9a3b941d2807f0f9a013c326809101ca1364074412b8ea20c7203fc659168e5de4027807f0cb202463e684cd1be2125a03fc04f15a6474a027c02709fe02441fd84b50a1201fc17683c5123a2484624804f22da199426c823d025617f225ac2ed012219345ec407f85da024403f83a51dc901fe048807f07f60bb432c93cd009208f2246c6a925ed11ce17886fa87f733dc04843c585da295c04842ed8f9a0242130c7372d3502a60f78246812302a4c0482ed01522474130809126b22554841887d091a4002048c0910152247461d88a731320f0c19ecb25179509865d982ed09fe30c46038091182e18ac01396d701520cf461d95d10f52292465a826108e65f1465380ee84c30984054433d89fe20f49ac85d301dd0bb63e380a885a3010c19e409181522474168809105da203c4218845001e486c47295fb08ba00241e2879d0faa51421e2c0a9123a4322176c0a9123a332c471921b05da1f1c4414091923a1eec41e8dd106d6332c99c87010c2e02421b5c91d12a90b46054891d167502a6b2380a9176613fc5cc83c517ea5a641b5839709fe30c4603863918921ebcb798027004630ec9808e850d12305c16892e313361314b2743c5973231240548bb3180e13fc6188027004624841b583b718763a146d58c1686d71ed4054804d1766301c27f8c31004e364c3af8bf51892591c5cc863906d619447a340a98152436c0138ff3182e13fcb6b8c31180e1f3c1e28b990c72152c1fd40a9804e3fcc60b84ff2dae30c460387cf078a2e6431c854b09a602a41fdd5d110ce29841fd982a81533fcc3e783c50ea202a21fdc4ff1862009c01188eb123a20a462440a9804e305c2a587cf09fe02a484a8c4928ae08ec63443f98ba623a2198c08908ba5fd2194c75509721daa183c3311be50b960188a6500b90b3e0bd81271b8a47520bdc3b7111a4d84ad8947108221d9cb5f4145865e0ffc75a93612b61049e3da8279201e1d9475a405d865200c435e969b20ca39843a987e51902279a018c1270e82241416788af028a4934b23851f072e008c3468ae70da21b54349869100ba28240189065123a0f9418687390ff6201c45c873d126611f43a9896d084a21320a2c05d14c2241401882cf20ca24741f281450d9218620a2c9050e720174167802314a6282409387410062419448e83e5061a2b9c606880505ae0c1c1ea80292c8e19d428f839723e618cc16780230da21b5402e8a09120a049c3a0803120ca24741f2830d0e721fec40388b50e7a2544499847d090a) (ReplayFast.packedGroup 6 0x249c71d8f2b22262144007447b95ca309218ecc971a5e008c61192450639116e6c188c11cbe3222229c39f065a509c25192ed034a0df21fec0cd27e6104442c42839b4220c2094c1d90cae0a0c78b93d50aa604a402643df8046308c1cc838f07362e9c5df847b17190dde0268ed28683085c1648dc6866f512c4a3427d91223092126cc2503fb008c4488c2283bf30f40138c1c83530facc4582aa83070dec85f415d91ea17d413e4111a77a512a059c88f11d21fcc1ef87f30fe25ccc0fe83d309a602cc313407faa3a3cca033c15d049901960d48bcd03062f2c03285a111e248cc5e04065ac8e0444033825b17762e0c03f8bbd0c662f0c2738b9d0f52010c0ef8bc70f8e1ddc68d8bc126522ee480481c71a2e29744ca8a210e3e0194663914e83bf591c0888067030606a412d8bbb170601fc5de8633179a2f2c5e192c525be008c5e08093a56a59f49b083fc80ff019c0d48bcd03062f2c5e18111173a591c32181df0f8e2f1c309881929263ad403f8bb920123dec8809031061a4be203fc0670c86077ca49818317961f1c5e386132c8e04440d4825b06e21a245dd8bcd17862e0c1db923301262f049d2807e83bf019cb2381110352096c12881df1e3e383406883710bee136c6d383890c8622944758bcd17862e745c183b717720cdc10c8357200e30cc1f88bb720622f1497d8a0f178e071c6a68bc0866f2ee434496470222019c0d4825b17762f345c1936d274a2f0480581c70c7210ec89f871e84a3369c321825084b701243e6865909b208f42a184f728e64d848b541a980ce591c088804909fe06a45dd87cd0cb213649e4823d21de45742c692e28353060c5e584ff1782009c5df868d00ce2f0c0888b9d2c8e2e0c02187a90c7206a43e3891d21922ef499484e71f66291452489b71ae619c45bf914f004a1ea427386390fbe39220d4c111173a019c5e18bcb09fe2f040138bbf0d1a591c5c18bc71d0a529c5de8bb92d3a4b5a0c1c0671786591c0888b9d170622bc3968303178e2f0419b8bbb0306009c5df8e85177a106c1b84183915e0c0c5e0964717062eec31c872d178e2f3447d80671786060c1b88bbd26523baa0c1c8af06062f043968bc7179a23ec0338bc32c8e2e0c34486a500ff402c5a040678f6a019c24f8bc080cf1d7c1bb85cb00ce0c0c5e78bc70c260d0436d818280cf170442e845b0b8201fc42e892100ce114c8d0979b115e174203fc5c110ba01fc2e8845a80ff170442e81a908b622bc5e68bc1177a019c0448111173a591c5c18acf0f6a1d4424b8bbb0f5e173c3fd8bc523aa5e1c6e2937f048a0cbc1e28e3f0b3e203c03f41a98b8216844758bc100ce044442e861311f62f2c5e6845311ca06a41db825a80cf1d7c5e385c911d6184c181860d178223ec5e6806710a239442dc8d008c2723bc4838bcd09fe2f02306c5c90b421d7c5e38bcb06064b545e088fb179917262e4860d076e2c7a306cbbb0b9217443af8bc70b92172c5de923326522f042e79647170618e40888b9d0f5e010c56787b50ea25e1c6c9936f179a13742918a211ae634bc94f8a63133a17b640389e08b970edc6cd45c999a2172a1a0cad317762f1c3da964717062ef431984ff179a04445ce8bb906822efc2e485e98c4a2aca1a0c65511564ad43ae8341111d172e3af845b97820dde088964720122ee45e38b9d17061ed43a88c651776010c31c85cf08b6203c1bb926e82230d8c08845c18ebe2f1a088c111178211a632a800282232f0c23485c107822a740888051178e2ef45dd85cb0ba348945e545cb8d1a4b7c2e580228b8307d4b238b830b822ef4317870f26522ee40e385a117862eec2e8872d0bda2f1a2e8c5c1177a2f0c5dd9647009611a45e5868d0046009c5e692df178e1f54c1d45c188d21a24b2381f506e111a67de9647170611a45dc81c70b421c3c9948bbd0c5e1c7c530886703ea57ba234c5c117961c3cb238b8307822a740888051178e4ca45de8bbb08d2241c78e90cc8b97009c5e64111878204422e0d64717063fcc5de862f0e1e4ca43968bc7178648945dc85a1038e07d42f68bba8b432ee4306830309fe23cc5e64561865a32aa29ec65b0c25147e26d89ba8a334ce47c6800f24365f8a284c7b321be20f4732437586ea2c8a115c22b08560d92279c4530df913361ce90e4863b2e345ea83952b3610e49458b1485932d94a3841cd8b961c4c0e6847e80372fb461b84ff1852591c5c8801b115e24546b48cd90ac20b245ff949d277629845318ed91e8a4acc5d58ff330522cf200dc4ff1852009c60e8c3b0d1a13fc6148c3b003618a431c8bff21362f6200dc4ff1852071c61b801b0e3e1c949dd86bd05ca17048568bff0c86335c29e916b18ca1d5cb01401b986e29844a98a25270a13fc6148753063a5f545ff8bab0b9e006a10ac7c909b2194c2f284bd0a8e085402444bd8ca64db4709401d95423b0c54b8d2f003912e61cf85e30bba509c7a644b586465a4a1d8c65d0762588a22fc4db09a613640138753111e19ec62a43fb8caa1a6cbad8b551aa22d8a1e2d87714d5092e00786eb0e9907460e880ed026d060e3a887b51a46060c49c8ce68493092412582f9208d0f0e0248061270d03ce48e815d01e6566219ed131243644cc4714319923a185462c41e397d659c48b141818302078a184cddf0b16)) (q (ReplayFast.packedGroup 6 0x490c1c08081023f5fd472f806b02fa118a040c081018300c4b26811f018200c422c84ff066a0b54117818b148e36ec72f83ef05e2091c65597f4845f116419a8b5b0d3205fc72f838705e2091c65582aa823f00c422c8335148e09f46dd40c1866a166c018845909fe0cd4060888f045e047c07b84bb25c5047e15a852b013e12ec08f42b587de47e4bfa86b507f108be01884591b750306018822f08b20cd4b2082b5070e03047ec918f02fa17bc00a42b58062116419a8a4704fb07dc1f18fd8806300c40eec039009d073e2c48d86834b06940ee403188b600c2073c0290ce100c619a859b115e039c96c8031092e250cc1487ed015700b400e978d0d861a3445789432102560cb258ab51d8602ac56a8c3e815722bc23a88af005a560c00e97952f1a1b0cb258ab11daa3a3438187fb039d00c645780e7005a560c96c801d0f8e09f40558c2b17fa30a464886290c8600c4606940d1f9509f63e384d91bb619649e8823d21de178419f40ab84ea1f1c91e80aa84db18e416840ab805a0074361868d0f8e326c45780e72b064b6419a83a519225e1c31492f701a20b0c04f835325de136c2ff858d04da2334468880f0842221405582e92fe909b65588ab510ce3b0c12a8ee2849b1d441a1876a81cf195479f8335074a324455380e726da1fbc10883df06a1039e19a806f01cd08be22c836b063107f67f38070839f1374a5b93cf182507360048bde832f00b46274033a08e1fcc1ef87f100d237fa011c7530fe63c643f8933128fd007600e8bd51f0e093200ec023184600cc5f4801d071e0e641cd8bbf174e073c5c6401d83fa30940118c23032e306c00e86370c762fec5c6841b1e8101061d1832d21f6413ca4b401d84da07f4612803317d2008c611819718362444020842911922b8c117889b08362a5c5508aa3003a34bc76189611d72458c2d3906522f251ac5fd8b8d038e004c24181cd05b625ca136c1fd184a00cc5f480231846065c60d8911008210a43448613045e226c54b8aa31a5e25848b187111d4211fa117c79d0b3e2e9c10b8d6f26c223d2020c0231846010413e41e7a6c21d9cae241138c8245aa020cf8717aa010487d81130836136c30241478eae1d445b296e507461232089cf8717aa010487d8573083a0fc40118c23032e306c0198be912222b8c0a38b8d0c760e6c0f381130719079e0118c23032e306c0198be91222226c3ce91d4828f3e1c5ea80410a3e43ea089c42315322a5c55189b5192e258473d83cf07a211fc23e82b5014e051a020cc271d263084020951d11a62e34332826d174d01066138e931842008c6118197183600cc5f4891100822e3433e8ba707321eb4089889b0836184a089cc2700822e3433e8ba700662fa454b8c9724be2efc7cb835f183901067498c210046308c0cb8c1b00662fa44888ae30c760e6c0e38665174e085c1ab963514fe02e45df8c1f247e108c60581e7153e2a5c5508aa3196a325c72189611f2a39ec08c81132fe6120c10d80d300820bfc1aa827f0f721f4460e8bfb045229ec78341e78046308c0cb8c1b00662fa448881e7045d19960198be90046308c1cd8197183618ec48887ad11362a8c4b08aa11d862a7c7a2803317d2065c60d81c70046308c31d891115c6014e70e90b108422b2c39180531b5d189619783a308b2413c34c8e5f0701186641b919c82e325dc0b887228c2f246c9678e512aed18563fe89328c27065c60d8023184618dc303917917f500ce0118c23006609f22e5c0690fe100de4928037243621149654037924a4b4401b42ad842208041a889570559171e1cf832d06fd17061c7863b01ae39c444d450382fa0052198c1af066111ee3ad94410a061e6a089c1bb01ae044a18ed46d0c3d065e18e8197184e07f46da8c2487bf4bbc26d8fcf0ee10c7623d83df17d1065e23d8be90046308c47c85c10b9608bc0cb8a9e845f2fec0118c230f56185a0cbcdb9063a2efc30a877508f62fa42e58613061a17045fd802318461eac42e88f90e1e2a5c5518d2f12c25c1c0cb95af066a08bc2cd953e845f11ec0118c230e1e2fa42e08bfb11f20c742e587ab0c260c3430a87751b722a5c6978aa312c25c1c0cb84331e8a2efc6d785c712de271411780430ba22e320cbd25111a2169c241819712da25bc4d689c524f518562e5847b17d2008c61188f90b82307440c8619153e2a5c69788cd196a1854467461997f6008c61187ab11f2185e448889b16e2309230ac5cb183a20643098023184617045fd847b17d210cc218870f1e8a36bc2e388ff0a71184e2e08bfb0046308c2e587ab063a2efc23d8be911f22e9cb9385d10d520e843dc8b8d019e307431e8e23157e2a7cad78cb50e765a8c605860d8c7e47ba2e8c65707461c2218ec023184622442e08bfb0046308c2e587ab08f62fa41c788f90e1e30948e08c53171a388c54b8b030639172e61081fd1a1630922e4c35706a6085cb1645c18046308c44885c08997132c41845c1a3823afa22ac33508aa0f8e1f183ee8ab300a44ac43559842008c61187ad0f561e7c5d38bfb183a1d4468a4069854a0a7c034800f0ab24d4c1aa45a1888a448a228c93b0bba178c00793d52d8a114418d963e8b3f008c61187b10f4e2fec67b8c1c8aa70c8c1d984a48a87053c0d4445b8886116a23dc1fd08f5128e0c981ca893f) (ReplayFast.packedGroup 6 0x41cc7e18c73181d024e5698655006213fc0168be517e22e84049801d2c8e2e1c12f8be7040e40c4804900315fd097e01880090da6165431990cf1d96324403242078caa0cb499d8c9082935ac41cb8bae828b1ddc18188af09fe00b4324873f0ea6466c8f7806f2dfe5bac8ea971d00ca1ed478f837107ae227c5ee411d86b604741999008823b1194016835b066600c47e1835b06e21a2408e8b8102921a9c3a98900823b21740188009087204745f58be5174218e43d482270aea010c88389f113e620bc4168db91d86097412f8ac316610476396804f06b600c400491f517520f2c5fe93931096010c4f892c1213d019e06b806703162e942a580d706b6019c0c58ba5004e00c43a987cf05ba1dacbbf92c30b6a5002033c0d700ce0d6c0a289151b56106c32185fb25c604741b84145828a013cab2835b1f79051632195e480cf035c5d2980918220d6c609814505b600c448a8066828b152c5d240d789fe0d6c12780d70d7a051410389211ef20a2c1728b8b009e0e4439694cb084216c2145c2270c86335c9e790c914f2034426e879d06d257944f882652279081e0a280d70d7a089c12784ff06b600c400482070c864c949e7804f09ba579413297950f0629d44fa94d4840f093c1ad803100122f9c17284230716013c39685b0828b035c35e84ff00620024b4d8ad703160f946068be705ca244c8398207009d035e12784ff06b600c400480d7028a03cc0c58c0d17ce304c489907323ee081e1f892ac8317190c3a9845f05d903ce27f803115ae247441b833d01e5051606b87dd044e093c0188009004e007427f835b08de48944908f792d3a013c5c58bf9249a303423883910086018c0a2885d106e4f7c47197c10842164c87f89f11b7232d412f825d057a081c171877e828b010c60686391b22304c86685cf14c2254c512825d21c2080c3c540d781ae4c9402740d7849e13fc1ad80d7181a05141998b8e828b190c27f83cb044e093c018800906b604140a2846f2bca19aa0a2c4ff17fa010c1c883cb17d6051490e826481af00c400480d7066217ac0c587a905150cc632195e52d621fec24b418b806200241c885eb0516010c0c5428b8c86551c5f2418b8c860514af28264828b089c3bf8a75021e27d412e83690406034463783b081af093c018800906b630441998b8b0bd62f9c3fd8a651825018e0de80d7086e05041b48ed912f10186021918a80732f9c4828bef17da2fc45c38f5117c900c601c9647006100e623480388063018c0a28b87007219549488bed03162f9c0188065174249e42988be48073018c94880310316019401c806111d60a2c5f38bed08ca3e4c9e4833317422f9493c8b86851701840c580390e5a013c17292911d9e00c403283bf1eea346c01686290f3a1f4c47895c9181a30a4b0d8b8f12322ff2030c03914ca062c01c872d009e0b9403192911d9e00c40328be717da018401388d5005e292c5f2966f170e2ac443393f480c3018c5f5929117da062c5f380390e5a013c172801d1c2a01845f281dd9f6604061aa8a4480c31cb4948818b27921f4c32c961d00c208f201cc0631d9e05145f88bef00720b6a077c1f10d3d018e237806307f2018c23780ef08ca4a44018818b00ca1cb4027890b225a30349e4980906662ff45d49279171d03be27f830311e600b2031c06308de224c080819727924a44af2865d0096061448e87c72cae062c27f87e927923b3c07794a911be0cbc24683311fd2599c3ab8211081233d2031c8930202065c013801d08de13fcb26804f03163b3cbc6964700c506d632c87cd047904060ee92912c8e04040fa825a820311bc0188065085e12c45588ecf2c8e3b54948818b009660f408082652f2a0f0c145969705ca12ec3158462820300c4948846f00ca591c025983d065e062c3bb848d09760404237803100ca10bc2588ab11daa4a4476787772d5a591c0c5801d036a0fee2688c0e836b3b54948877700623b3cb56964710ce23240c5806507f63ecc74b81b489772cd45fe43fb9daa219c3d483432d590f0e1fd86551daa00c4032818b25223b3cb2380030a622c8476f8e8e836b11bc9488031031601941979647091a0f0cc1e825b2d2e0a2c6f7890313ee2e42080c1b5111e53740808755242112c6948803103163b3cb6798270eee0b9224bd647172512360679361120111d62388ba488c7219caf743f9807220220c5d85b29ba062a1d8c6431d59062e1d8833b0c863b3c1fc96030bf6118c035818b2d4d118e1fc960301021076a66807087f30ec419d882a8763190c94894dd015a14ac0899022871b1ccc122437b955e0d564db80e680c71a34767803105ca553c25887fb00c630421a1cb811d222e9219fc2e5206e303218cc71d0e3e173c29a42db8ff6013a168c5fb0bfa133c35d42b58fe231e42ae8d3b00e108be63c85f91b0e16243f840c18b121fd2040c643275500c619a80310102406c65891551eb902061d28031066a223c04087570ea21d54b2a96232c0603042f88b66818300c419a888f0eae1d540ad85ff0d4652849d240818062020478793a4810302049e683af00621f3c6d38335036a617c64d804b0182223c75181fb0be64802060c37b013e5e84b664081b0e20ebc0188335111e06d47b883812fea056c25f95a90762027a018c3350062116406083af30e2))) (q (q (ReplayFast.packedGroup 6 0x34013802d006204d4301809306c61d7c05787b504ca0dbc745804f12862adcbb6896127021fec9ee400d806204d430180750126002400e800d029201943af83630f6a33dc68e804f10124e04259882914c229a443389611d220d0c7208b86829300343ac8031026a180c1968d971e650036018800d026b04d4555400d80ea0034317862b19ee2e22006cd8f001a007430180930062002403280db170e2e4c3af87c50ff6013c07dc7b50ea2106c447932b2a3a0d1c2698dea801b00c400e80750d92180c049889304aa219c5308ab101f62a043af81f511d60994c1c86b9032e003448a82db270103ee6c7801d00ea09544338a61149a27d404980310012224c0329009212e39ec1b3819708420dac5f8932519ee013c40488292d2901d60f1809300ea0e940a4806501f630b4018800917d6058c5d48251020a303492d8ed91412390412f41e380ea0e94032809301f630b4018800917d6058c5d48251020a0524606925b1db22824720804f15621034016846520523214ae6950520ca203c3ac949b2cc1052607d814911d64f1c40441498062002403a83a500ca024c0b18ba917d603ec616889303c6065c0a48c2920e60fdc12f425b8f6a1d443f141e380ea0e94032809302c62ea45f580fb185a09441cb8149185253a4850414984a204140b180490ca103ee1288163020a03ec3af825b023903ee049872d009e01d41288105006230341728149156203ec9e48bfd074a18ccb3d40fb812600c407d80088293024c606803100ea09440828ed9074a496a07dc1e3005901d60a4802d012601d4606803100122fac214846504a2058c5d4839715ce0a2c61482bd185a434ca82830d0f462ac45598ab71daa3d144b0887308fa120c928821d0afe0fdc0dd836109da03ea15ec093051630a40a4802d00ea30342328beb0062002439687c7009e22ac172862922c658745588f6f17f90a2e049828b0ebe30b2145cd990c523bf43da8149005a024c03a803100122fac214846502c62ea4128885d1286196468e8bfd0bd2573203acd9b0126058c5d4825120222ff40218149005a2fac1cb803100120a2c1e58c2d21a654cc50e8ab10406254c86a866300e90a2e049872d023a1934a2141498516024c6d3860302c62ea43da90111852035c0a48064851709440498beb02c62ea41cb8105006230341459083163e30b41ea8bfd00860af410d8ec11396325c6c7925a857b09440498c0d05160bb48418c2d057a13743da879685db034406d8065070a0e0c13780c710a211ea15ec093181a094458f8bfd0c662fac0b18ba9072e04140188611149229346dc899f13ea34ac7d1974f24b50a2e0498c0d02c62ea4128810517d630a46ed8bfd0796010c319927909ce01942968c2d0516086c67c846101a20b0c30891a31492080c6dc8d2a85170e5c69041639fe60944082859902c60eec028804b0309058e7d585990126303412881050062103492d8ed91562058c01684652a09058e12881050062024c606925b13e626a4032816304bf55240274163867e07d45fe400d8f860ebc0b1870b00960c2c46c800c8177282455892510906169c67580ba84a3024c103d647171d006e42e89130035077e992894282ef0e940a4d27d1b4d051640c944c807b0c34018800911264f04585842108520fc41fb8a47032e3a1c02780a905f25bda002c11d009a024c018800917da30a45d58c372ebe2ffc2e7830d028a05249ca8005172229841cb93c1038e18e40098b0b14b2109c2148e391c1200f40bb81df0d822baa0a4ca09000b254c4cc814517fe2eac0498c2917da04740269395074a2e440028397038e18e4021926c828b024c08e8c372ebe224c0a2801b032d05165d58bed00ca0e2c01880091cb6047461b830d01265d7c6148145230e591c5c8414580623f0a08ec04d012600c4004872d009e1f1c08e8bed225a30a43218da72bca0e24016923d00ca3f0c8fa92bf172104763e386431922024c0a28149175200c400486432bca00b421487c7219223ac6d3838900ca4e4c08e910d220d051632195e5005a1f1c86488eb1b4e0e24018809317420e940329031023a089c0a28bee82931f1c6d383bd00620024396804f0c865794016842907ee1f1c86488eb1b4e0e2404982511e3e03440a48b81038e3c045078a09175a266408e8c910875052639687c70062002432195e5005a10a486488eb1b4e0e2404983a500ca04741138fc327ba0516411910681270c0c45780930eee2022049c777012502e6018800900ca46b484b90eb2c25024e23481450062002427f802d012610a4569865504be081cb588c030292010c31980b900ca32443da967d296e257c00e40b9ad6218cc27f802d0caa00c400487eb01b61b7c05c811484bf591c27f802d0c0600c400486551702097c4558c9107120194acd8ed91562559c3a991d884bf0c0c45784ff005a1ed4b3e8b1a840f591c27f802d0062002418183f708521954186820719221ed4b3e801d159a2adc4b0847d072e2e242ca8b90840f591c301803100120c0c1fb84ff005a10a403290092456282476c8cd12359051610396470062002427f802d012610a4569804d00ca402412f8baf1826051413291070ca2450212fd64720120c0c569825f174a0514a0e425f8caa00c400484ff005a01948cd964720120c0c04983f72456) (ReplayFast.packedGroup 6 0x48cc006804f296a4b7cb258577175d02ae0068633000a48cc30180ff009e0b946e48a45004e00744db80ab000a48cc2a58ba881ff489400240f3801a18cc30180df000a48cc07f8c2d01e65ad4775801d05ca04769af804e81e7232406f8005246603ca07fc8c901be0014919800d134603ce47588a881bf299400240c38d1a007205cc617009d014647d8b40807b00141d58381034a3b1a006c2d7001a00145fc8643007a03fc490806500a237440338bfe80a300140068bf9007a5a746008c0319e60b6a01ec00d17f2190c002802d007a2ff490e83b701ba300c6d3804f296a01445ff881900ea233455789b701260074055c68d01cd024e3218005076e588a03ac0050d7a1b0c093801c80a300345fc8005243a00f432180dd091d00f60068bf9246a0012006c005001a0b5c9198bfc801b001400683ab1bb6001401e892d212500f601e92d9001900f6b23803d009e0014006911f1806014449082612ea901460278005001a447c6018907007a5e545d1860317fe2b6c1d5870f005a206455d8ab1155e0cb476a89b720b25fb48c28805100e0a7403784db00a200740bd93a52dd617fc1678c010efe174cb35821b055a0b0a028c6c900620024346849c807b3eac006c00d2ef22ab2006c065007a00340248603025606d2006c065007a00c400486c9000a224c5d1800d17122b6c06d839100a2007412a8ecb148a29340cb89b713ea24848a88caf06d247842108437044e2ffc8d08c012a92013c346867110062c22028c00500620024013935f005e013c4788090807b00c400486c90e1e001454e83c100a200345c480db007a0074013935f005e52d421c89f911a100f60028a9d078201446018031001209544338ab1007a00b447d8d4e807b152c002403986aa281a00dc9490ced00363158162800b00141de916d000a0ef40498d39269e19740668a4b009a09dc09a826306b254746f282d0800b00347d58004801b00348fd8004802f009c00e400585ae003403a9325009e001408e8017004e006c01c803d07f62fb201ec09300ea003416b9325009e001408e801b00ca005c013801d0d1a0b9407980668073242c911401b800a14b400bd325009e024c00682d7000a0474172801700ea00c4004802d08ca02e425080df05020cb455b896127ba1f1c648862900360c5c23a8af109ce2e2478d8ba28037003400b82d7264a013c002811d005a024c23280b900620b942508ab11daa2adc4b093dd0f8e0024140882303021dfc10d8cf9148e37d42468663013e504406184f52712546c2b58682800b4c940278017001a01d4049803100120994404801b005a250c00280390c8636ac6ec838900ca40c488382531f86089c8fa8b808073001404993250036250c0068031009e005c16b80b9074a0cb4055976d1f3a09e2002c01b005a0b5c00b800d012600c40028c372ca6530a00dc00d00364c940278075004e0074346800d05ae20240a2803917e25ac460181c70c723cd40bb8c1280734c9402780750d1a0b5c0068017012600f40bb803917f22e94a538b8a807b4c9402780750d1a202416b86030d9200f485281638c5e2e220a2c04f00ea009c00e868d1012024c018800900ca019c30186c9096642949c040f381e6294c07340f380ca01d401880091db2219c59e83431d223e5c5c340b981260b9423280b8802f5a9400b40afaa3a3f1427b8c8b1029005eb2380170e2a591c0578fab00960034c1e40af8062002400b93c7122a00b4475872d2c8e003403a80932dd60194804903101722cd457f874107ca051440540178126005c23280f31011005e05780172c8e058c0c280f38a5a03ca0c2d82b009e01d4013801d0d1a024c172800d0062002400d81851bb201942599381214a019a00dc07517da006c61b41858c5201d4346803d17ce2fe488b8c13294e2e9201ec0750d1a024c172800d030a300c5c48be517463cdc18c917f0079061603a868d214a5c6c5f881c72d61058e0578017305606da057c0170062591c00680930c8636ac6ec83890776062c08e802d08ca40c457f80af02c6007200bc00d0126005c4a181851fe604720c2c8eb002e003404989432c8e012c0c281b7809e024c172800d2c8e5bac05c4181809e01d400e800d005a00c4004809305ca0a0406f81810c52610a0c0cab712c22ad47618ab110ce1a344d08fb32ba62e2478d8be4817300b40189031201202e206fc02d00620034049838907760e9408e903105ca02e6c2480b8802f23ac0279647001a01d404980310012009c00e891d002e0eec1d2818b09664e048fb82e5105218acb3f8a60802f024c00b80df1156009c01887530ed25dfc0e785f881bf22743a9821104321daca318f32802f005c44e82dc802f009cb23800d012600c48d18181019e06dc743835103162234a8e80df002e08bc64792bc836f033c01380312a360d1420f901b059607cc0414149838a1e1a09ad7b5036e59da07dcff304b5003607d800d00ea024c0188009009e33dc0a48bf917ce0b9409a875f12160fdc5c58c130c7219b4534896121620d8c5d241498f6a48f40a483bb1b4d0526bd2875f009e0524013801d1b4e058caa78759287632aa0b1d009009e01d43468065101200c400483f70052058c8fa8b811c822c9a0b1c031001228245038ed9136e39ec86586708293024c4a190c8801b)) (q (ReplayFast.packedGroup 6 0x4f9c1a58d8d01261d5407b85d281271cc46de406780ba116419a80670126025c94a97f4812f009c72f806b02fa1ad45ad409388b20cd41c38381211e0be442883a1048d019e02e8459066a009c04881f700ce0e1a048c3e70a060fba033c335004e116413e8ef900ba0bd400788430b7a31640338081874603f2033c02708b6000c768894680bb000c22c8335004e022c044805d036606ac22a93e72bf61dbcb3c83e901de07fc13e8f9f00ce251c03ad36d07bd019e43a876c80bb116419a838700ba4f9ca2a81af1cf1017619a8459070e0224045805d273e07ec6ee81ef03ee21541f78065835e002c3b6405d866a11641c3875500ba1e346a9405d81160cd400c8459070e022442a8275048d013e19d80e48063172c3f9402f80060e041c3824718da038c13493e8805b02f405b402b8006238c19b88e8804b248c3a5400d98625a642be40099c6e121c422800e800b000c60a91d11d6d000e40f800300120072001c003005a303c00292331852003431580df186e173c01585132c8e02c407f8b912f2a2eac02780431aca1a349298a6114be28944db90e116fe19c43fd80248013000c0168c0f01be30dc0029233185200c4004802726be292c017804f199a2e440588bab0ff630d4b75806501b60e44048402d8126000c06f80fb186e00149198c290c8603740279547005a0edc6d588eb00560034018801d0d1a1fec61a806700ba51945c890cd14ba34bcb7595fc80cf03ec002864301ba48cc006851300de01ac16a930f053a0dc202ec005076e2f747c080cf235500ae00283b700621af4015805d0c86369c9e79547005a1b0c00e878904f1017635e8003000a48cc172880b01720172015c0052466000c0158c2880bb001491982e5023a4192015c00524660edc6cd80ff05ca013a001c0df000a48cc00680310012000c04080ff009e025c46494b500560b9403a8643185a4354a498ab121a23634032402b80ba037c0029233001a019c616863901be1dd4018809701fe001491988c9296a0edc015864324d6033c055880f04ca030c52e8d2f11a2590c210829d148e01bc26d8b4f01824b8a061c0df001a000c12780810156099404b882d105e203c07f804f0056024c00e80052466019c616868d15e600c446494b5076e190c93580cf2926017434a8dcf0e3e2b0c0dc896d12660acc03884db25c61dc4060834f04ae2d2c17996848157037c07f804f0056024c00e80052466019c6168097119252d401ec03d1199019e06f800d000602040158093003a03fc0029233012e2324a5a804f00ba20644668ab121aa1a345a0402b81be003400180ff000a48cc04b88c9296a00ac027805d00861ea4018800918262b7c60688190b9e18e403340978056037c00685130006093c3ba80ff009e00141db8893032e248406b8dab00ca304c13093b68057003400180ff009e01743d480052466224c301863305ca00ac0cb892124f237240328a49080a113c65a821b1e0a1dfa015c0052466180c06f800d0006093c3ba80ff009e0b94273805d0c66010cb2387a9076e00c446494b51a2e288429084c500564d8404b8ab12a0a590c210832d07021dc410882c2812f003406f800301fe013c00292330c060b9402e87a9012d00ae006805d0c66000c02184e70f520014919860301be093c07f804f05ca02ac96f8d171442148426283b700620024bb085ff274a1fac015806481571dd4002923301be434c61688c90c06003400187a929660b947254081801a000c3d4877501be001491983b71b2628d47a18da7005a23ac02782e5010202ac8698e4a81570034040800524663d0c02783b71b4e0b946c98775115618a451a88eb005a000c3d480df006202ac558802b2c8502ae0068081000a48cc7a1804f076e369c172805d00061ea406f809790ce46c49fa82652dd60192040c00524663d0c02783b71b4e0b946c988ab0c5228d4475802d0006003402e80430f52037c018800918262b7c60688190b9e019e466823915622ad45128ec326e617b202ed64701be001491983b7001a5ac402e802d171e03fc027806725be445c455406781be003402e802d2d6200149199647171e206402792df1716024c03a801d012e00f6346837a8007001491983b7001a144c01e8003222e385c45580f300ce03349188081009a09dc9ea872080cf00140588b80800700f402e802d01be5ac40029233001a000c00e935f1496013c96f8b8e80071dd401e805d000600b406f96b1000a48cc006806711d63bac315820680cf017401680df2d620014919800d20de385c5c7862911f64b1202ec00d01be5ac40029233076e009c00e89211ef2551c07f8dab171e445c027805d120e1a34852403d820a1dd40029233076e003428980ab018624846c980671b5601945d28405065a113c1358dc50079030e055877501be0014919800d005a000c07f804f296a03cc0938baf1752024c0618b40824f00141db80ab01e60b046d540f3800a2e94058c7cf0161000e0029233076e000c9af892d1b564192001c6bd005a001491983b70062013c17286431b4e09e400195d4815704140029233076e003401880090c0618cc27380ab005a03cc210843900ca0cb41c080d10c22219c558812b009e0b9406f8005246652d4016800d1dd6049c616412b800a48cc1388f42824f00b43ba80df000a) (q (ReplayFast.packedGroup 6 0x37e0018c2e81bb000c57b40d780062fca061c003188103060018bc8817b000c62340b9800624f2058c003128102ae0018c4c812f000c4a3409380063012048c0030ccd01d60018c1480d3000c5cb406780061f6a02ec0031871011e00193cb179231845f9402f906e00bc491804700ba1bf477786f308a256da02ec02f144e011e01789230ea620dc3f88dd7004e51fc2ee92c3008e5ecc007845d2e6d011e0178923106e375ca3f85dd0ea61fc401385e30ad2239c777872f05320ad2017c02f1bae0a9441b87530fe2011c22e800f0ac6276a023c02f1bae20dc82387530fe201a46ff92ef0b1200ca017c067106e00bc49288e0805f1d4c41b87f1004e375c0488b4b0ee24b0c03a87c926621f2c3ce805d00ce00bc0238607003a51fc65d88eb09de2a5c2788891039102463a988370fe2009c6eb80750f924cc402e80470f9600bc30382f32db256dc30c88911e8d01d63a9807480bb1d4c41b87f11bae009c02e87c900eb1db441d8f6480bb1d4c41b87f11bae4cc40ab8753106e1fc49988067008e375c3e5804d00ba1bf44928ad12b6e13cc8e194db110e2d2c15484930ee2040c09b85f5025d01763e588370ea61fc4023805d266200bc6eb947f122e224482695932db22d2a033c0470ea620dc3f88dd7004e16d42e992c308d9011e3a988370fe2375c013840b122e019c023812c80cf20dc3a98dd700ce23a4207883700ce23a4bd987531bae2d2c3b690df0f9202ca033c8370ea6102c48b88eb006e00bc3f88dd7004e486c37f82a530c20bc4961849100ce1f247b240678006405499888850f3a1f2c2778a97192e224461d8d8d2f2100be0018753106e1fc46eb8027185e00bc5cb8067006e102c28e8bf3122e071c626906100ea024444287c90f661f2c80a8bb101261af490d871f054a29845ef8d8d2a49024e41b80670ea6102c3f88075012222143e487b3016502463a980371bae0ba41638057064901d601385850b5621ec04840678ea620dc3f8802700ce16142d593310ad21f2419440678ea620dc3f880671e3201d2017c53d005d011e3e48027006e011c2c285ab01230ca42b440478c9e221417482c7064a011c2a2854709f64b0a017c753106e1fc49988067005e01d60018c05185e152460a8b4900ba30e498f855100c9019e6eb8837122e4994a3f40658006009c00e8b49189a4184338405d93ae1ecc1e2402f80061d4c41b87f12662375c143802f006e102c5e48bf3122e313402e921b054a61841788bdf110a124421183f7079e1f2c4fd9525176101763a988370fe223a402e97b3039a1174823800f0ac616ccb85862680bb20dc4748037004e0f247b08b052e6d00be8618f7d11ba321a005c459066a01741c3800b1fb22d6c178802f06be091a017c05d00cd002e19a845900ba0e1c00581f705e20f74bfa400b8006002c19a845907de05f402e8381005e009c03280e300ea17bc3ed809102be22441a480ad22d613642ff8653020d01d619a845907020e1c3c6824315c2126c0154065866a116402e83810742002c19a845907de05f402e8387004e019403a80930bde02440af908f273202b49f384c90e561cc42fd4093866a116402e83810ea233a203ac459066a009c045808d0122091c4288751311e4f9a032c33508b20fbc1c3802700ea0244032808d23ce091a03ac3350bde1e44659406580060cd422c8381070e423c9cc93e709365b72005c33508b20fbc02e8387004e019c032809300ea486c00c8ddd03de024400587730116189c31085290a15024e0018519005e01740be8813066a11641c08387004e023404482f905d6090c0af85710692024c43d933d25de16444488106812722143b9858b0126179c29386228127162c82d85e680cb204c19a8459070e019403a82f90ba64f9a032c33508b20fbc1c380270eae07bc032809080eb091c41e89d70f664f9c2dc9455274d019e19a845907420e0202ec459066a009c02e83e307cd017602e8459066a009c03382f527ce01d48e285d330b603da03ac003066a009c22c805d00ce0bd457082f100ea0fa47cf8ef927ce251c39587310dda0e8c044883280eb0cd402e8a390a55019ebfa82ab00d6397a02ec459066a009c03382a100b9019ea4c809080bb0cd422c87570536017403381ab00ea0fa2033c335004e116413e8ef90746017476880fc80bb000c013805d27ce316403380f9001e210c22d89468103000ca574067866a1164013827d1df200bc02e93e718b2019c06888910006009c00e8c1520c22d24080860e80cf000c3148b2f29fa0ea40908cf7047a21d44a3405d866a009c22c827d1df206cc90d8080805f116419a802700ba019c9f3802f01220a840fb921b070e020477c402f88b20cd404983870a5e000c19a845901260e1c1c0806715c24f9c35e805d189a009c017824305e230ec1f3817d0936057c056809710261cc4376938b182e05cc8b58c06812f000c626833505622ecc22c8387048630ec3d3808d0d7a174c04b81130a15025e0018c3117ea31346d68f77173239740f38e80805f019c9f3944b00ba003c2d7833508b2024c570835f005d024e22c8335004e047c03393e700ba116419a8027011a115417882971df2024cb53852b1cbe01b40bf856d012e4d340918d50812f18745ab4093804e1164046845505e23be414b806715c2) (ReplayFast.packedGroup 6 0x174001810501fe01d4bd38ab11db257247db829b00d2038c0b6832f02ce03020b6c22712b903fe02e812501c603fc1bc809282834d8408940ff8f5203fc5368cb514ee2acc687842100521f9c14385d481ff3a0c76f821b0182110c19a80ff1eed041602e81230156037c361868d06f6576a07fc1b9070d031e06382e10081006e00d8aaf2bb5006e3618029104626dc53b80e70cee45443f3858302820a3415d828f079a20344a589770036235c4b98ab509d216a2063c041018e030a078c7510f723fba063c0df05da1b0c35984170d12499405e825706f63a92020c0c306ce0414020805d01be035c0da83a5156a3b0c55789b7136a2ac44338ed900d202ac46482c506b603fc06381cd1ad2077c29e809301e223149da84db217a0dac03a40f181260bb47d980750c8a3ddc078948c818f02ac063868901ce0bb2063c0d7085202ac0da88c901be037446288bd07e2077c1e883cf10ba14f414682bb012605b4314811f1aa245cc0638cbd017d05b61bf857f0b8a20340b68b1286ff585485582e58b062032162c0d701820b140e68f970c12038a162cf8701550106082806906ce02ac67b87510c12033428f88d31376106c47a9173008208443b4838d212904161b380ab036a232406f80c3020a3e1c20d93c7039a0b940ef82c500ba472ca7642c58716035c21481c7141e343c1fa8ab5058a3b0c70442c590ba03741bf82c510190dfe06b842901ba21741c5880d1e260aec8a24367916602041bf836700d10e966878fcb085e03fa1b3c53d0126232445780b101ae037c304836701c6017400187a915ea01d411a80c102c60abc7c8437f818602041be838b116a0dfa1c5c10501ae011c1cb838384ea038a1bfc8c9115e02c41b3805d01ae037c0e381b5141e10a40b1837f039a4d847bb436799ee16641b3437f81ae037c0e388c9036a058c1bf871f14ba34bc7e58d8f00b90dfe464816301ae10a40e6833501be069436194f91b1a1d540dc819886fb041407e80fb06f3044c1b9d3611e310dc64cc854e86cf437c8e587b306cd0dbe10b805703ce1dca0ccc15b016d05a632084d922ee38b469d841b10be01bc18b41198f52010c1cb81c70e3e298452f8a6913323b544db8961023209b4a4486730ce238e40b4819886d75e9c68f931e86cf08642454363819a223c0f392aa86c31ffc30a429b85e20bbc03882192d1e0a6c803835998de020a1aac39f04ea41645ee829d0b1a472c71683491b1a0d2e13a8049073e1d549b08aa7181249acab680910a8216ec28843499b1e137a0b3c39f20b20a7426d816685cb18a470980fc858750e4b7a80ee827b0b94161800e800f001c09e43458606572c00e43438ba60bca0dfc1c5037e2cb200fc6c5003d0d06303833d8ba2060206cc85101b2275a19bc9231ddd03662dc85ad283616643d9980301b10c161568b98822304444724215904a27020a4c53d042a475a022c5cf0c6e243c6d78873060a0cf427283370d8a25bc4b2833f0292071c2c08044867f1c94704868f14550cf62e7890f10e60c1415f8daf0c6e148c28d858123022ccc39286c50d821a3c00f43378b9e1c8c85d81488667249441e905d1cd50abe15780c10716038a0c1c7bd065a0e0c1bf875103050cc62bf887285ef4c6c17b8c8680671d4c019411b9226046a0ddd30b0ef502be32080ae834306ec0d040f5924e03d2018d0470061060e1b98182828f1d540a343298dd637e218cc6690e190c5e33486ba802b19a400a415f8cd2057a188c6690add0c2e334856c861319a42b441618cd2058200ec68500390c0e33f801c85e71a0400e415b82b600720a8c15100390bc6351801c85df1a9c00e414d829a00720a9c153003905660ac801c85db1a9400e42eb8ab60072172c6f900390b76374801c85b71b9400e42d78dc6007216ac6a100390b4634e801c859f1a6c00e42c78aca0072161c6f500390b062ab801c857b159c00e42b78abe00720e1c43f03850ad62fb8308823718e408d401980321732159c8fb289907e66a5850c815f07e405741a18daa0682084c38b02110ac6b7080aa81eb0cb407a42ad957202aa154c3a91e110a8682080aa84f71c9c13d428b8dee02aa140c1571fed031632980c484fb1f2c188427988364caa013c0270c4909de3d884cc83070de40c1427197ee02aa135c7ab118d000600082ee84d316344ef4265849e28a2131c06f2941098604a953a84bf112c6fe4147aa3a051a094c3b50251096e3de85da84af19bc09042558eb650d2129c9250c59094619788f6849f248cab7423d924e37a211cc39f06f908c63ab8230845f2234a314207907e3fc2100c6530d6d07fe3ac98a883f7546405541f787720d020f4c2b703d107d63ab820083e755e405541ef834e487a0f1c6830039073e343801c83731d543ab80f6836f2214440831b016100b6b85802c8007000c88d41b5800614720d5c0030b9106960018b488317000c1d64011800600420c2c0032cd9060600191fc82f7000c8f64177800625120b9c0031951058e001966282af000caca4145800650a209ac0032b7104be0019560825b000ca70412b8006565a093c003275d048e00194ce8243000ca51411f800653f208ec00326f9041e00192608207000c8e840ff8006446207ec003202903ee0018b2e81e7000c1e340e5800624fa071c0031761))))) (q (q (q (ReplayFast.packedGroup 6 0x182410b94491af64d84034804b008e00dc0518007043609fc18f881708ce01d2003c4231f2a27b44f889b5196a0f441e787e1051a1e1427284e1000d01ce060842300ba038c15781770f52089c4f682891971019602e80d70126030401f80e3055e1ea4113881300ba03040cb8163000632e201fc7cb06dd00de21181e504520a3c04183cf234627ec1c48ed91f2900d600f80d70182004c0618081017a02ac6da86af032e058c0c2929b15623b645b786af0c7e195c03a80691cfa2c0c0e6401f8026007c0408ae50155007e0098035003e01b403791ee803f00d400f8bb50bf900d600f88650032024c06080130c7e195c03a806900ba49e407f401f8032004c06184db083202ac4018801006e4f542fa84db09a6024c09a865700d218fc03a85f10bea18a426d84190156030406e8769007e0c8c19080e300e20e44021816503ae06344a589af006a065c00f927900b900d60b287690182036c26d8419015611bc38780350a0e063c0a681cb15d900fe06d862912763ffc441888b1c9e1cbc3a184a9095a05cc2d082fb0712065c0e6800f2b3606b44f98aa903c500de26d8013003258cc01b8197007e24ec190831b26da01c4a2581d70e9100fe49d9079047a05cc0078e5509521cd4473403789b61064055803700ba134c49d80930182030c4648003006a00fc07187a9044e3da453a8cb513ea2acc032876300e6036403882d3011e17dc09a408f9276023c0e981d900d20e4473781cd052e14dc007887710e103660eb86b1011f12a43a484211c9901ce49d832110fe4db467a81d70e9d019626d84d30eda1d5c032832126da2a3c03840659276220c42d82fb05ea12a4169950e807f24ec25a87cb06463754025885b05f209fa01ac8c909b624ec3b48767006a0c8c6ea827d10b60bec4b440358ece1da410188c900ba136c269893b0182030c07187a9044e3da453a810f006a220c42d82fb0952075c8ea403585fe0c8412c8071071200d201bc4d30ea21ecc86f80370d62475201bc50703a6022449d87490e9e43a459b887906464fdc6418798803f1ecc71a4019802605240408d410155004e0618019032e005c06c805d006e020405e80ab0ffe204467980d7036a004c04984d9003e0304032803f0cb6023a032c4d9017a01746e3877100e6038c1019508807f01a420d80df038e0374462917907e201d40d2803f2bc6290c347842d085625da00fd85329f2020c13c4013806e02040558019032e33cc0da80d70186036402e80bd1022005c06f8513027e2a2c5448a911526219c53b8ec312c23ecc03a801f002603c403280672891004e06f85cf0a261ff43ff80dd00d203f40e3801302361c8c344868f0fce1b1436088c512660cfc1f8896d05be120200fc0d900ba00640cb801701be00dc04080ab018602f43ff87fd027e2a2c5488ec31daa28942e787a119e606d406b881101823b7cbd5821501c6046406e80df037e144c26281050e4a1494391868f003d04fe67980d70186017405e881101be4acc071822d0233106c10b815d0bf1041630480fc80cb062c86140399f6a600ca3e4037807200640cb80d900ba33cc014812501c6041478c8093006e005c06f807500ca15447d9410599e6005c06f814b006e030403a806514a63b64433816d1f66055201cc0d900ba00640cb801701be035c0da945901561a3401c8075034a037c01480e714a6219c7d980930a7a01a407d81c7023100e600c8197002e037ca2c80ab0d1a030c0da80d701b20174014802d00d200e40e3837d039a002c28c94dd30b60cbc75a81050106079c0db85ff0bfa4bbc2c6858902321af447493ef07b616742df41198ce226cc38f402da8ca134c01640398052180c06f868d036a035c06e806906fa00e41c5835b04ea038c0b480930232010c36286c1032a10944b7896d131e2d342a7813f132e26dc33a4195838e22d40ca847f169a28244c583708073035c03481c70d1a03740608423008e47d45048039032a3b6436286c1169a08ac4b6402daa3a1914a32930f0b1e0c5cac8817f042200b20dbc35306ae085c0794105908a210c46d8b59001d03c66d69495218503663a88019032e363c063808106be02aca8e84d30ee20d1c13c40c78b321d443d990df028620f43b5821128ba09144eb80d9311a221429390b680834dbcc3980f9047100660618041018e02ac091808100320734078805d000606dc082879d0f96038caba8d8d018106de02e81250246038c0a580c10872089caba91070f520e440aac0930a7a01a20a5c88d028e0d540b34105a892017478c8093024a038c3d4951d23aa41641c48105073e0302082c4391f2103fe09280e281e3472c3d9944907da437c10887b3289233b43d98751289210049b74019818e02ac0408041119203fc3a88cf723961ecc86f8403289200646b685a1216e03c40a5810502aa2b220a5d0df0f66083c0f8989300e2052c1f54105a6de04140aac08902aa03bc1f54105908206dca0a40f18f661d44078827d1af6150a00ccfb719ee472c3d994490032100c86f8105088e11144208c832bfe4fdc7cd8495110104163d9944906761d443b590df19ee0414a968fdd0ea24dba082c08d107e320c3ca40198806437c3d9875108861ccc00c80ef07d605540a78841316201c44eb85ad014903fe06380ab0102048c02080df0186) (ReplayFast.packedGroup 6 0x10a4b2586b9039a1af419a93b506060bcc16082eb02b228cc0ad8231001d027600980070032020405580c31b1e1abc46283f11b6a2b940c280d7032e021408a8075017a038c186805d0f4636d40cb86af01ba3504049806713ee139c4b18a75196a61740348961156610c421980a3090a02744b681c106c10456357863f16be53e46a8808281ff020c8cd81f5052a47ba051c3972492035a02bcde730820e02010c7510f36447474d914920850066003801300320084051805701fb03f407f40259246022c04685dd10860094443888103b61f2c035832481ff43040a4863f242641446a8861f2692142c2ee874681fb1bac0a4863f242617e46a889cf29f2577202bc013000e006401080a300ae03f40cb8923161e512a07ec07500ba052404986bd1a1202ac06180d7000623cc7e58ab11daa23fc1c140578146030c00980070032008468480ab1006017406b805711d6248c0cb800304ea038c07e81cd066a073403a81490126139c3d49823022a046c2108629030217e42fd8d5109b6032cadf80be81fb01d402e8eb915623b5447f80fc80af028c0618013000e00640108d090156200c07f8119039a015c0828196826b0e5c02187a909ce23fc9728a7314ea3b5436a86d10e2e043c537828d05b20c0411289a680af01d402e80d71192000c4798eb915623b54bc480e311fe024c2f287c9050a015c3a598452b6a051c03581da823303fc03a8d09018601740058197020e000c0a4809309ce04d409f86b915623b5408c89f6827f0c0c32b85f90e8a1774727413580ea024c27383350302046408dc77d30461f04536842114ee0f9cb78830281ff01d4684805d01fe07340058197020e000c08d84e701261794142874b0e8a56d433094128237073403a80d70186045408cc79d00ea0524a2480930f52038c6bd81190da61ae455a82370c522f440c0411982b60bca08ac1cd0efa608c5368cb5086210cc53b8ab3192a1ae44b9830305e627642a4817d0fce0a440f2815b05d6541c63740ff80ea3424061805d01ae2174387814904ea53bc04980e300d2060427387a90716010c07f8017022a239c40788ff1c9229cc53a86d50da21c5c087857b051a0b64173411584de07bc2ee8024820b23949ae884304dd03fe06b8197020e10a4c11405780ae17943e49803308903f60a4809281e3248c9338b0f04de3ce2052c84120424c8c00785dd1a6a2212051c00700cb1ecc126402180261abc00980210bba00640038065011a20fc3a887b30cf22214052832480cb019400c8107032e0084046808b000e004c02e800301e20b3c05194f904c103c60a4801281b30e8cbfc40a3812601d435c86d31562219c19e8dc880cb004c01085dd011a006400380171246512c4218eef110e220414287b30f9622b403782cd037631bc28683110b7d008600c80070026008439587270e520b3c35786ad26da0c2c0a4809300ca036405193372895028e03a86bd0632041c05140d98f665e0486f40a3832e030c02e80032b6a3f2c4408ab10f3a46c2032c6bd01861bb404a86ef032e041c18a8065110e222c02e800305ea0be43ce8fcb15623b543be84dd16ae188c0fa80f680cb1d4405140218032001c00982cf0d5e4db40a480210c7e18847fc905103720194051c7b315910196285821918dd00de13788c28043052401085d100ea024c0c08037032e041c36988cd1562219c701805d0432437a01bc92304de2392010c80f006e000c0cb826f004100de432952d13ad008649188e68033004c00c80070d621ab414e401980ca004c00380a30032112ca13848909261774a8185b7121a00da00cc0131a16004c05181d31276019496d80ab0042006431f861f0e8a35442ee850a8033006400980a303a624ec00380d9001e0c6c1cf84a481b3006400980a303a602ac01080651276324c003808d073e558c2a98c090152084425583848033004c032893b01b21d1431f801881b3004c05181d30156008449d806525b617743a180191aa2142c30f40a380ca004c49d80070e9218fc00c893b0e961774a1385e309520c6c01b408f85a20b54038401980ea0194009893b000e030c1278197003212e409493d5082212f40c086ad0b0e472c26d80930e96038c02e81d30f5217fca9c8073a9f60bca032c01315ca004c003824f015601943ce87b300ba065c35e80c300e6086c4588eec80e7001c032879d0f921ecc02e87cb009a01cc22585c680e7030c04980131276001ca258095032e01d4039800f0bba0b6c2de91c32a724db43149005030101ce16e95390c5206041d481d080cb001c009893b1ece02ac0328073001e0c6c25c888a80e7030c02e893b0116022437982dd0dde56d40cb80751baa0a1407180930f5254e4154818080cb1d442838d950366360a01bc03700ca509a01bc037001e01962ee9277053900de49d81d31bc100660038019002500d618d82f9110d00863d98506803f0c6c17a88868033110c49d839f07fe255c252821904220c6c15585d4800f030400980c301ba0064049801f01ae00d468580ab000e1d448e587b321be1664a2491d53006084407182af2a3a020c0b280a3102e06ac9f98a5100ea06049778069130e036c0e680430042108c08a40078186017400980c1003e00d468580ab1002200c06b80190126037403281cd07ee108c03987cb00ae)) (q (ReplayFast.packedGroup 6 0x233416e80f906d6019c1b841679122096c144812504e61e9c1418167052e337c54a89f505362a8c3a98f1904fe0de480f81fe86f304b4982828486e70cb41cf905906e60a7209bc1d9076a192c09b437389b601bc3a980c5046d0d2e26b8478846f47543b8821700cd079626d82f10bfe4d842fc8c651c5a14ec0f2808283a724ec196839f0972416414e84db0d5a38b42ff859126c2020c2aa8771284e0d3c25384a503a608da01cc32d073e416414e84db00723c642f0834a83ff0b3c11681ff06de17fc9b0837286df136c269876906dd0dce16787710bfe2ed404185e305d64772116c2cf03ae104c067818d0bfe0c1c11641ffa3aa5124446875726c220c42ff876719b902761678753203e027403f850f03fd00e61cf87c9065a051c01c4327873e0cb482c829d09b60bc42ff837302890b4e2758bae8283050463240ff873e0cb403584132df65e2419340958c7e466c8f7806f053a104410c893b064231bc169951d2e12556407f9361176a02543b685f71b5246449dc4377824a0cb41cf9059053a136c7168348811718fc16b8073059e35442fd861f0116142a1b8c32d073e4164bc3829d09824bdc1788d5105d6186c5ab40f98766085c8d19361065a53942bb82f101f21084b674167865a0e7c82c829d05e2059a1b7d51d0106556212fc3b50c8a1c22106c4d902260dac5da41558ca6132a01ac93b0c7e466c8288035284e112c3758da92a6a535c356820d29c900d625c839f0c7e466c2e38f4d00de535c01a809480e718fc16780730bf501b61d0863f20a20cb412f8087012a003c356806d0c3e175c28096b302a901ce16b905100e50dae17891da80330bc409e8018845708acac94367860201121b0c44f1c610d764d684a2863f10f418f4099813243f41bb432b8b860caa02fcdd31426285c4b685a500bd0d567f0925486a70b5c86041ff857a2d5a0efc1df013a003a0edc63f059e3afc0ed863f059e07fa0dec6dd087a23420c9c1930d8a06f41a940b3802e0a3414482a9101e0c047f0881b0ea625dc4a58dc70d165cbc059435396661a248bc827e862f27f413f41118222365447041f983f20d7413741898f92190408984d922f206242a385e1062d0d1e90d941a867f13dc7f64009801218fc828433b91da0cea050c84101410cf615d8acd04f90cee14182c511da09f41488d47052d0b8e5378043044a0b8c3c14335851209fc13e82db13c907fe16b81fe837320d411e4199866a3ddca6e87550372020c0cc433185de01c2191c12d05120b747e5829a83fb4d040fe424b889a092a18fc6d911a10c6e50d896d087e233a016d32500590c169928304862f4c9418b4319a64a573a0fdd32503f5002e992800a80574c94015400da64a0032074d32501d109c69928270862b4c945b641c9a64a0722158d32505610c4699296c686134c94b144303a64a35fa180d32527150ab699282ac85ff4c94a3b42a1a64a0a8217dd3252de50be6992969885ef4c948e942f5a64a5a7a179d3252d6d0a2e992828a83e74c940f942eda64a52b2174d32520990b9e992979085c34c9443e4281a64a0a020abd32502ad0b7e99284ee85bb4c94a6442dba64a54a2097d325025d04b6992812c85b34c94ae842d5a64a55a2166d3252b450b1699295c285774c94add4123a64a048a090d3250241041e9928106855f4c9492342a9a64a2bea072d32501c90a6e9928c4281734c9405c40b1a64a02c214bd325179502ae99280aa812f4c9404b4291a64a2e62146d32518910a269928c3a850b4c946184283a64a314213fd325180d09f69928c1684f34c9420f4273a64a2eca12dd32517c106561788194837709bc2ee81ba84b34c940178e7502ad095e64b8d2f08723614468423d8fe62cfc44182e90649016649d87bd00b217945f140598f7a194c02c95df0092210412d8fb9046f0c6c0074231822a0f820eac3b503aa032409c422d89a60542115c2f701524c6a0e7d42702e9056609e815882c70af40e7415982c60bcc0ac800e8453271c0e741ff86060bcc1e983d883271b140c9871e83e31bc4a25826f27fd07be41a8490838b07141fa847e83cb0bac2c841df82b20b7417941db85ae3ddc0dc862083a30b5c30f4055866201520e5c15105e5015602a8872809f0a9c02741c780ce1daa0e0c02f000d06fe2d98308835f1a3c91c4195856e007408cc11902b220e20c3c18702fa06542ff41ad89c61b44305419f86121fe20cac01d21ba0bca0c5c45d02bd058635f86c3183103e6196838127fe03e40078f7101ef0a0c04185f50c36370a036c06d065a067c2ff84cf01ee2d0c05b958b02c106162148b2a82e70abc62f80d68117022c1394163858e0c0a0aec58906210556a8e93bf0105053615b87f68297085c9698576827f0d4c98b951c806300c4644411b87fe030c8ef85a1001e05646ff4119822a411c0ad4115857a3cea065c0c3056e4da400e8303035e032a06ac68d01a9037632580dc81871d6442480c281bb025438340cb801e0a8c0ff40c3858e1fc2051c7511ad9027616382db060502168f780cb102d006615b830280270b3c75f40078026001c00c808101561abc6da819715ca23140c28d8f013a02148ca863f16be4144a7c8d5104c25774046850a810b017457280d7010a030c35780bd00ea350404987a113ee139c65a985d1566) (q (ReplayFast.packedGroup 6 0x1bc06240378cae03341da81d901ea04e403e804c804b2244012801b0002096c14881fb006e0be47d28289051a1e7c090889b154625845508ec3152e13c464b8a9f1ae63d1414282a9002e014c14b82e706323a442e0847f038a09f41f989fd0166011413f405385120a343cf82a9002e0cb4029827303c209fc2cd836680a70aa4029403788de0a24146879f0242226c5508ec3152e13c464b8a9f196a3d1414282a9002e00dc13f82fb035e01cc14b835500be0c0414d82bf2562548c3fe830e80e70a2419684050b36086c180828a806f0a1400b8073052e3a4401b827c80e70a1400b8ca503c20344500816904f9017e0a5859b00ce5124a8e405580be148a01cd7892ac6302403382112892020a01bc9fd02d1009600081210036005c44882a905120a34142879f004a3e9404b800d04fe18dc44d8a9f152e2a847a28d7309e23b0c0228fb3101e0c0413e875308150096448828900020a343cf81210c12097c006827300ce09f40f9827f0012226cb0c8296801b033432d916a80130ed419681470931000600d88910512096c01c800d00e609cc3d380550292000417382e913e232d401b4001852209fc021863d05121e9c3878fa5005e0a6c42e8017001209f41888135101e209c4128001144215ec0d08a4d1bd9000600b827d05120c44196829104fe18f43d3802f19c613c43c082d91432086c11086bd01a200041c384af04de14342ee85bf02ba009202ac89100e6006c006803900f2174402a82e880f319842a64073801a224401c8fa50512006c03682910f9601e414b8319029209fc039846704f901ce49186ed2e5601ca006c89100723e9400d802f0536096c14482a9002e06d414280d304e61e9c073829105f207ec1588a9f152e2a845518db9196a325c2788e431d862584a448f97001a09fc02182151f6609b4300819d084e42ec6e78130801b07ec17c8291050a06d442e85130f92050413e86bf1bda1b1c085800c81cf22440698273050a00e40da82890036005c29e827f0c6e332454b8c9709e20b9c7d986cb04f9034e4488285007206d47d282890036182414882f903f6085c3e580d304fe012c3d28e23152e2a8c64b896104ea0c644e182ae81a71f2c1488fa504b6005c0f082970282516c13e403991220a2400d8039049e0a5c0948291024a09cc0a4827f24f2018e04a827c807311bc4488289003600bc14d825b10ba005c142803904fe1e9431b812504e603c4148804302060a5c113806301ce27c41b280d3086a2734511810481cf010c31b87a51b7235cc65a825d04ee4dcca448b3080c71b1403140d38c6e49e413e822700861e941b28369086a10dc06880d301ce1e045398a750e2e043c082d37304ba2cc413b40e7936e0aa426e8a7b0c4e0a3c35e81ed01ce454410282e482070a1431b82890f4a005c20282530436040a078c27f0c6e1e9400b80f1052e089c12f8103aca209f2078c405194a094c10d80d104fa0c449054039850a0a2400b821305220494139804900720a5c0c4952f04f900e6129803880f3248c0f881048013248c0dd800880e718fc38d861e80db085c3e583b905921db202ac0f10cae248c37694650c3e5cac4e7403792461bb431f8d790c3e0154a5d81b10a024d4401b824a80ab1bb431f8e371ce6187a00dc06d020e2244144825b05060aec00d8303051a0a043cf8abf15622acc55b8ed51c3e3d144b086e70efa0d24146879f1f4a0aa41398daf28be0c34112821d0b2e14541fa86ab00a9006e448828300da3e9412d8289020e01cc00d827f00f20a5c081827305ce0ba408495c11db2180c18a84dd156240ac35e861e820701b4448828900e6041c12d8283003609fc03c87a508ee182416d82912daa3dea03cc85d04ea01e4139401b85120aa43e4814909b20a147b2801b053501e63d38283020e01e471183790ba20a4203cc7a705763e9412d8a9f152e36e46b98cb51a5e01e419e831f22c63a5456682350d7a0c5430f829109ba18f4171407391220a24036807302061e743d287a704fe09cc0a4814103ee0bda081c89100e60a5c141806d04b60a24083810305b60a6c7bd8a9506e22ac2081c07311220a0c03682bb0512041c3a984771e320b9c13f82e91db227d45588aa302060de2039c891050601b415d8fa504b60a24083827504e61e9cb7582db05363ae4c118ab11c3e226c314854d04fe0c44039837882070b5c301870f1ef640ac2d3880f105e04543f987f10a720adc163818f001e0a8c14c808f039601c2036c8910512040c146879f060604bc141825b00da0a5c16290d1220e2ac411383719c3e09cc1a4c9fd0c1209fc045ce23052101b644882830116040c097830305120a343cf81670ba20a44036827d27fa18d428b406d873e01b4a7c834882cf0a1436188cd1562387c1b8889a8207224409282730512040c04a81490252074c13e827f052249e414b410391220494139808b0506096c144812d050a1b0c081829719be3b6c814410391220a0c04582850d8604b4144812504e61e9c1bb81f30072226c75d82d8811722441448167051a1e7c097828306fa004c167827f29de0a440458e2302062a7c55f8cb5058a0dcc19a437d9122059c1468283051203e41628abf06e307cc12f81fa81f302e4144828d0f3e0c0c097828301fe0a7426d82f10bf218a444d8a971a5e) (ReplayFast.packedGroup 6 0x42ec0b84055912200d413e810504fe18c400780010ea2050c3d9821b00aa0ccc15789f51546332402ccd6f04e5015641e89d70f6609f413f8631002e1d442cc932304e6332454b84f10392248c0fc8336806b224402d8273020a09fc01a828d0f560004007805911362a8c4b08a97192e096c6c78297002e01547d28319061a39ec24180d11af200b417c405584fe0a343d5805911362a847618a97192e2a7c6b98f450c06005c1548775093e097c14282fb05220d540d7804303260cac02a405b8b32000202cc7510c5205ec31b828504e235e419486ed01ba0214269970b063a086414a823e806b0004448800f020a363c13f875102861ecc10d8d6d006a16641398cc9152e325c157801b05c20c4c1a34035907a275c3d9817b0c6e03ac6bc8284804309f431a88690521003e448825b00020a0c01a828d020a09fc3d5800f052e0b14010805904fa18c4a78405984fe1eac141805915623b6470f90971c460de444d80d1052218a4138860928d61884026827a80b31d4413f87ab1b164a6c46782850536203c02c8e2305220ca406680dd2bea4fca02cc5a7234a0c7c1338a1f12d626c44c488cf101e25cc6c5827f153e2a5c5508aa31c3e36e46b98c971c862584737909704365184139804d043e01647d2830d0176517c1f9918c80b3034414286030f561dd42378137052205ec02184c710d6463402d80c480430a5c3d58283004209f4318889b15322a5c4da8d2f192e4a7c8d281bd253639bc84b896b00f626944ee810a80430a5c3d5828300422ac476c8e1f212e0de444d80d105ae18a43104021852e1d443d5828325360a6c069954d06f232646ab400f912200d4146810504fe1eac141825b00021dd41ad859904e6003c0108fa505760164664808b0681016618687ab152e34bc8d285a7063e362c03d89c900b1022e664823502f5016654f8e1f1b72426405d40218506008413e83410da6226c54b8d2f09e23dac46840218b3209cc13f8283022a50940108ab11c3e33241bc809902f5008621088cf1b16203c0108284801f2244000859904e600d4146810504fe1eac141825b001e3e9415d80590682226c54b8d2f1d724a6c40782310535016614687ab05065bac14d830925360acc55882851c3e0d4c045400f912200d4146810504fe1eac1418001023a09f41a0889b152e34bc94f805908424a6c007829a80b3096c14181bd073e0cb414682a91b06171c6f382410ac20a6c81f87ff0ffa3a9414280590d7a059414e920705a2078c17582c11e1504762cc827f0f565bac14d81150842112ca12929b027a0db430f4115873e0cb46c185c7190e034410d82a11cce0c12085c16b03d60a4c15c805b2f9d00d6448828304b600043d9810504fe017c0858115052e0b1401a88911f4a096c000811d04fa0cf4318818501b62ac41488e1f0c123324139411da3961ecc051835f2a9a0c2c104403584fe1664139804d0f621ecc01b91cb006a01c454b807911350456126800082170414000805f0f6600dc3a891cb00e2033c17780e78bfe134c0738187060d041667b8000806b34bc6c58acd050a09f418a803504ae0a5a02cc93313a60162081cd8f0b32031c491850881eb02c4702848a81e302c424540e7aa3a054405b870503c6623c9d181b33161034e16b835f2a9a034ca8e8627057a08a2069d54d0c960742065c63f200503162519196816738b43b587712e3a4db42ff85f901062ed41a6834f0aba02ca061c3b50cae1c2203bc5ff0bf61da42698076816715e48ee407d868a0af434b40538672211c3f9805308e646cc931403b807601f404b976306dd025eb8e8bb5066217fa03ec7510ed630cc117835e803716643d98751124a050c00d807c808316643d987512a9a010203ed3a9048901e631481d502f501ce8e593d50f6600dc03880cf060e16643a881ff05de17fc09f85fb09a60ed4a8e8151012202dc6b6861b0081017e3d9803713aa2d3c0f740599436233a02bc12f04b20472029c7592bce15843f9807f08e60952007c39f065a003c06181ce808b005c3db8751108e30cc73b93450f262d3c27e84f9033d00ee3ac806f05e2032a007c39f065a030ca1382390b8e379c02b809f0482003c01d81b302c500de3a89802804b1f5c02c401b907a2b42000c05311220a24012827f006e0a4413e801b00020a343cf804502ae388c4ad8a9f01b632d414b96eb05990116144831104fe09f431a828d0f3e011414b92791f5209cc5248cb502960b32022c40526063292012c891006e014c13e801b0002096c0128291008a3e9414682890f3e18d40ab889b152e325c73e8297153e32d47a2865313fa136413980492dd60c041798fbf1b5d011649382910c6a0a34144879f0ca6011414b80db13fa1364139804902da089c4f889f3241632d44d484dd0dce183c29f880f0d7a176417088e680a7224401b829100020a34144879f04b6009400d805304fe017c7d281571c462a7c54b8cb5192e1bb4144863f1af2187c06884dd1cf60bcc14b819120a2407c130405f8c7e47a2029c0250c8e466c062811309b24d849f540378002224414682890f3e009400d803702ae014c13e800d04fe18c444d8a97192e18242e882e680a7000400d8025001a192c37680cd1af2519430f8817096e5474b85807d00ce083a01bc213006d011649380ff053a)))) (q (q (ReplayFast.packedGroup 6 0x1241ff8289088623041b98087053a0a6c13e8021014254e413f40198096224400480011f6e02641418291004a006416a8cb5153e0b7c71181fb002609fa00cc001001e011c0ac801900aa17dc04b4025801200047db809907fe03e401280388097224400480011f6e026413982890506012c04d8297044e027c16d82ed02ce1b4c031409f851200047db8273052e089c1ff8009065e1d4c1248f192dfa0c14101835906ad026e0258891001200047db809907fe0a0c22181d31812059c9b0880f00620b6a025c04b0001023ea988000811b1d443d98477003a02c40dc408b8b321d444ea87b3106a11cc7b2811b0fe21e6473b8c79037d021e0048001065e0ffc7db839f118230246c185c706a2016c14e860d26c24f84108845301ee02e4934406d8a0a0002035c63f2336183202dc06f04324bc2027c63f233649ac1ac82190c19012e75a81e726c201542ff404780023edc0428001001e0ffc0049563073e110ca1980a9013e0e1200ec01d080e0cbc08c820b003900ae197819502324bbcb7a943902b20a7c198402787fe0944223804e801f111415285d48013003c448828d001201b43d6859904e500264488001065e011c004804b00550026448827d0012009c05d800f02ae016a025c891008e09f43048273004e0a5cb0c804a80b7226c006863104fd0106035802c80570d7c1444027828e003c448828d0012000430485d1046a21a4020800d00b60a141ef802704fe0584344826a804f0cbc1d1800b08b20e0405a92bd208e00acb728ecd004e05f40af406d801e026c0fb80e905a5015617882ef0839003e000800f10262244000800f005e002c02a80c70511015600780171122011c13e82850d7e181c000806d04e600bc00582970f4e089c4c9804b801a09fa023c001065e0d8a007c0090002003c023804b001e22441418009020e0a24006827f00aa09f4188863112be174417a4055801e01ac000404b8096003e448806d0012016c139800f00aa0a243a887b3006e003407a4055850a1e9c006802d04fe09f41bc8ebb1f65003e000806d0012003c043800100da0024448805b04e6003c13f87b106f22a5c6978a9f196a01040588283020e0bd416a88cf0ea6203c02a40878ea21ecc01b80f4808f011c3a887b330060cbc06691cb25de06aa023c7b30ea23cb402380a4810b0cbc3a982492dfa3cca035c64b019a519404284db2999010606c814710d20bc41ef401d811e0072007c0b103ee0cbc0358753008204640078055017e1c6441c406b816201ac3e481f7065e021c3aa875716ca056c13180b72e2e4cb4b8592ef08d609a41a140878f923ed4c0192ef00e2054c06483072e2d01ae0a38fb501b1012e16794ee803b0cbc08c801c808f115c05a401d803a077c15b8b5c8083046415392c70ec205349774009ab9200060008389001201041ba804b008d010630480010116002604380010146021c02080010712224406980cd2786097c00680cd194a10140a3806b00125b9426d80770b12130c3c78247011a143a043c0870b3218240a581250002031496b83952971021e020860904ca00041c4832d06c2416406e808680830004020808b0002010430480470712012e10b86a903c25e2463780cf0096020c119827881d31e7ca01406b865a0a7403596aa81431ab43298cf722f2177c10081551aa240d410896b32ac5010600080a10082028a070c16906d50106050804100020e24109804d01c2097c44880d301d2363c14440e183b231da050c59901d6028400083fd01c103aebc493d50826010406ec9fd01b902862cc80010c120284070c8910189028602080b901425e2407f93d501bb1aa49b084db046d0286bc4834b27a90106050800100822244069c27307260a5a062c297072a0a42020c5990081028600080c50712010406980a10ba20dd2050c041000203141c480d30ea202c43d9803701ea0cb41c487b31e5a00dc1ba87511f6a060c10380a1074e090c0ba80ed034e0d3c19285330265034e19687bf0476505c3a890be818b0cb40208001071241648e5829c8147224404cc273073a0a42020c0410132028a05dcfa5071e0a5a051c001008e182462f40998082000413a808b9122016e7d2839904e501563f887f3047a0adc1638ac128fd0106000889100820a441ce839504e609d414b404191220004020829707260494139404182522244109827504fe0a1431b822b10d20b749ea802905b20c9c26d8a45028a26dc4364025859e194c0aa85f90bf61354a7f400f8f923f1a000c001001e009402080250002003c4758055036a1d443d9883d022101560a1801b04820cca020c157093e0482012c00f112200040978107050604b4020827d004a09fc318805500e604a419d40559b1e0002012c00f025e041c0968025000101060078107025e000401ac7b301465e1c020400f9122096c1548001001e005c01a827d020a09fc3188055051a1eac44d8a9715422a8c64b84f11d8625846c78297035a016c7d282af063239f473d80e10b3209cc186922b044649441f9896d14ce24cc345925280b711bc6c7829704fe18c414687ab11362a847618e43152e13c464b8a9f1e8a005c3a8859904e6014c14d805b0e1e030c1488caf01b637b402184350b460a8408b896d02de0d7202dc28d05520a1417d8e910d7e455c17e83550ffe) (ReplayFast.packedGroup 6 0x1ecc0098005107a248c08840058002000c3d98037002601ac03a8015000e035c67b80930336065c08386d30032030432f8ab110ce00149f9806880330194001401580061ecc01b801326da472c038819b19ee1d4400b801501cd004e0018103002500560038003011a017a009c00700061ecc01b91cb19ee166407840078002000c8e587b3006e01c40cd8cf70b3201cc9ea80e3009a0c1c6048079003603040cb8007018601ac9b681d700d201d42ff818d0fb2134c0a781cc800f00040018cf70f66066c8e593d5060e006c0cb8c09018200dc0388599009a01e407180730ea204b40038069002601d404880db0fb217ec59581cd02fe108404581a8802700d40014007800203040388cf7009a01e4b5595c904be54749b881cd00ea137421c895e800700040e08001000e00040098107000600fc0718015032e01743a98f1901261ea400e80750da6139c00c801f101e392a00fc00100ea1d4c78c9341208e4db4b808033030210844af40198002065c36987531e32024c08380df00323ecc40790a2803b000402e8003007e038c00980d7002a065c02085050182092407996fd009e042406f40138002001c0008015032e01743a98f19003e0004001803f01c6572403487531e32024c021805d0f5200540cb80950a0a037c09680c10d86089c1c88013101e20e44668027156231bc4a988ca80270cbc3f8803126621684a6d905903f9000e00081cd032e0174001801301ae041c75c8ab11db23b54005801d00ea000406b8015032e11dc0718177004218fc01290511071004e0008013000d000e00081cd002a065c02e80030ea611dc78c80e30126004c06b81070852008c03a84e7159a257c558811f03023b642e88176804700040cb80030026035c23b80e30ea6203c0e68015004201ac10c8c6f2a3a00940118126804b01ac10c8c6f2a3a438c3a980fd0bee0d5c011c2cb0fe50086004800101be00b4361950d00d1004e00087531e3200540cb805d0026007e03a801f00021d4c78c809308ee038c06181d300d249e4060401f8002002403a86d30126037c34681dc802700040e68377012a097c06080df025a004c03440158002001c7678014803b00043a984771e32038c47f8092803302c401140158002001c3a9901f00fe134c15e971d26d1004e000812501c60e4402e822708de065c42e843906ca441c4f88ed9000620b44178db915621d4c7ef8f1900f6024c4f487a900c1002e0008006801302ac000c0090f3a002c4488001051a1eb43a88058800322440058009000233dc01f827f0f6209ca005c00900022244144879f0f4e0a3401f827280130004197835f112200040098009065e005400c800b003a008413e888f003e4d840db40219122006400e8301002a055c000801300160a5c00482911f4a0e6c14493a101b6215c4ad8020803f000497784db080e055c00482911f4a0e6c197888f00d64d840fd81130bfe226c3448aa11d860bfa00ec8910002004c00c800b052e00541448009007e09cc00e80f3044e4bbc20384db1c5a009413e851911d6007a012c001002a006401f801d25de136c44882890026002c14b8273044e002402482910c6a036c93c920b04fe13743e497fc803f0024148800130b601ac0708083055a080c8d140199d9e000200ac8910512000400984491f6e00542ea8273050e006414d800b06020a5c76f855914d90076000801300160024079805b002e0cbc0db8127019e084400e82c3031602b200ec017065e0f9c1f482ab015a02240af401988920ffc19787531f923cca00ac013124a00bc00084490baa355400b8009003205e40d18fc1002a057c228801f0556020cb33401987fe0cbc254958906423f5c0778357019e33d2009c08f11220a0c0048291051200647d2839b003a0a34009829705ea2afc594863d00430c5c1394013803200740728891051a00241488fa50736041c1448283000201b414d801300420094014827d274234dc9fe402980120004197806b0c7e101c10c835726c200a403382b50ed500a6197806b080e08641ab93610c7e414403792a30616542c19f8082804b07841d096a304fe01acb5a827c802701b400e800911220a4400c8fa50736041c00080250026076c13f8c4b05990096448806d00120a4400c8fa50736041c141800103f6226c54b8d2f03320c8a00ec019020e22447d2828905060024000803f003a0a5c07980250512000401f8273052e089c004875304923c64b7e830504060d648d1401d803a0024448829100323e941cd810705120a0c036829b05b600840a4827f1c4618f4a9c8a9f152e09f465a8d2f0efa233426e86bd1ff100864488283001207ec142889b1a6e576a00ec001007e224400c8fa505120a0c0108297003a009614d82d51dae380200ec009000200ac00e82f68043000400c810711223e94141800905223b3c0cc827d27422a7c54b8cb51a5e0cd40a4832280332244144828300120a440008fb704e60064091812f03a6052404a829704fe49e413e4019912200240008fb7013209cc14482830522012c181801902ce008414b8227004a0a6c16a82ed14da29d465a86d90dae29dc08789f5153e2acc18d802905be26e41b487e703d2043412e402580023edc3a98047049202cc03596fd06de30ca010c8910506012c181800900023edc04c801902ce)) (q (ReplayFast.packedGroup 4 0x4b7580c1032e073402b80df001e1a34361837b2051003e01d8006801b1664003c0090002000c04080010012000c0068007001e0214095400f8ea6085c63789e6801b0cb400080030012166c04040078006002400080810002001c00b805d2dd603040a580e3001e01d4006809324f201a406180010006002400280df02420352006c0010182005c000800900ea005400680df034a01a407d868d02023ada007c0030ea65bac0a5888f2a3a02bc26981c6800f000c00080090102000c002800100260304007805d000e024c3d08197103204bc0a580e3044e0064b5080748033000c000800700ba024c007814b00ce30cc0cb80010012001412f806b00d2037c361868d00a1004e00480010006020400180070296019c1cf832d20b21052007c001000600240408009000a000402e80070126065c007807525be027406f400f800a0004001805d0296038cb7580c1044e001c0338197103204bc00080c104be105403482ef0722004c0078158800f000c00080090102001c00ac0030ea627f426c80b2800f000c0028009000201740cb8819025e037c00386c30079004e00080c11c520732003c0050012000400380c101be01740cb8819001a01a41068075034a03ec7ea8aba800f000c05c80ff03ca0a72002c003000202f2001c0030ea2) (q (ReplayFast.packedGroup 2 0x15c0cb96eb018210e400780d702e60fdc1868e4103864bcc5048a07140a0a1c76c89b51a5e4eb473d8e0b1f5e169c22080d1043604ec05381f5002212bca8e882a801f00040cb81cd2dd6030400780130002001c00680e3018601a40bd87d9019601d2009c00f059e08b420a807d00ed003e00180070012) (ReplayFast.packedGroup 1 0x58007197e001c0008045001a1d646c780528003000c0038005001200040e6800d01c6))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471399 : (runProg 6 (evenMask 217) (s2471399,get4 s2471399 0) p2471399).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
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
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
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
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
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
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h54 h58 h59 h90 h105 h106 h114 h123 h125
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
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
  have u42 := (R u106 Z2117 106)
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
  have good : Claims4 f s2471399 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u54 Z2761 54),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z840,Z3602,Z840,Z840⟩,⟨Z1509,Z4108,Z1509,Z1509⟩,(R (R u106 Z2169 106) u122 122)⟩,⟨⟨(R u71 Z303 71),(R Z2906 u118 118),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1001,Z3823,Z1001,Z1001⟩,Z1611,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z525,Z3275,Z525,Z525⟩,⟨Z1168,Z3938,Z1168,Z1168⟩,Z1783,Z2427⟩,⟨⟨(R u70 Z670 70),Z3403,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1371 u123 123),Z4015,(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u54 (R u6 Z1924 6) 54),(R (R Z2618 u49 49) u59 59)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2815,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z902,Z3652,Z902,Z902⟩,⟨Z1534,Z4136,Z1534,Z1534⟩,(R (R Z2219 u105 105) u123 123)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3097,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1041,Z3863,Z1041,Z1041⟩,Z1632,Z2359⟩,⟨⟨Z561,Z3297,Z561,Z561⟩,⟨Z1204,Z3959,Z1204,Z1204⟩,Z1823,Z2459⟩,⟨⟨Z709,Z3441,Z709,Z709⟩,⟨(R u90 Z1403 90),Z4035,(R u90 Z1403 90),(R u90 Z1403 90)⟩,(R u7 Z1974 7),Z2653⟩⟩,⟨⟨⟨Z141,Z2839,Z141,Z141⟩,⟨Z939,Z3696,Z939,Z939⟩,⟨Z1553,Z4159,Z1553,Z1553⟩,(R u106 Z2251 106)⟩,⟨⟨(R u106 Z451 106),(R (R Z3207 u122 122) u125 125),(R u106 Z451 106),(R u106 Z451 106)⟩,⟨(R u6 Z1074 6),Z3899,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u65 Z1685 65),Z2384⟩,⟨⟨Z596,Z3313,Z596,Z596⟩,⟨(R u90 Z1298 90),Z3977,(R u90 Z1298 90),(R u90 Z1298 90)⟩,Z1848,Z2478⟩,⟨⟨Z751,Z3498,Z751,Z751⟩,⟨Z1419,Z4069,Z1419,Z1419⟩,Z2011,Z2681⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u54 Z2862 54),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z977,Z3760,Z977,Z977⟩,Z1579,Z2267⟩,⟨⟨Z493,(R (R Z3258 u123 123) u125 125),Z493,Z493⟩,⟨(R u7 Z1127 7),Z3920,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1749,Z2408⟩,⟨⟨(R Z630 u69 69),Z3339,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1339,Z3997,Z1339,Z1339⟩,Z1889,(R u121 Z2532 121)⟩,⟨⟨Z790,Z3543,Z790,Z790⟩,⟨Z1466,Z4088,Z1466,Z1466⟩,Z2049,(R u54 Z2704 54)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u54 (R Z2776 u50 50) 54),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u90 Z873 90),Z3616,(R u90 Z873 90),(R u90 Z873 90)⟩,⟨(R u90 Z1513 90),Z4112,(R u90 Z1513 90),(R u90 Z1513 90)⟩,Z2188⟩,⟨⟨(R u71 Z311 71),Z2910,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1011,Z3827,Z1011,Z1011⟩,Z1616,Z2329⟩,⟨⟨Z533,Z3279,Z533,Z533⟩,⟨Z1176,Z3943,Z1176,Z1176⟩,Z1794,Z2432⟩,⟨⟨(R u70 Z677 70),Z3417,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1375,Z4020,Z1375,Z1375⟩,(R u70 Z1940 70),Z2623⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2820,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z913,Z3658,Z913,Z913⟩,⟨Z1538,Z4141,Z1538,Z1538⟩,Z2223⟩,⟨⟨(R (R Z391 u25 25) u41 41),(R (R Z3101 u122 122) u123 123),(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R Z1051 u69 69),Z3875,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1637,Z2363⟩,⟨⟨Z566,Z3301,Z566,Z566⟩,⟨Z1213,Z3963,Z1213,Z1213⟩,Z1827,Z2463⟩,⟨⟨(R u71 Z721 71),Z3463,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1407,Z4040,Z1407,Z1407⟩,Z1979,Z2657⟩⟩,⟨⟨⟨Z188,Z2844,Z188,Z188⟩,⟨Z948,Z3721,Z948,Z948⟩,⟨Z1564,Z4163,Z1564,Z1564⟩,Z2255⟩,⟨⟨(R u90 Z459 90),Z3211,(R u90 Z459 90),(R u90 Z459 90)⟩,⟨(R u70 Z1089 70),Z3904,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1720,Z2388⟩,⟨⟨Z607,Z3317,Z607,Z607⟩,⟨(R u90 Z1306 90),Z3981,(R u90 Z1306 90),(R u90 Z1306 90)⟩,Z1852,Z2484⟩,⟨⟨Z760,Z3505,Z760,Z760⟩,⟨Z1428,Z4074,Z1428,Z1428⟩,Z2019,(R u114 Z2685 114)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2867,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z982,Z3764,Z982,Z982⟩,Z1584,Z2276⟩,⟨⟨Z503,(R (R Z3263 u123 123) u125 125),Z503,Z503⟩,⟨(R u71 Z1139 71),Z3924,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1758,Z2412⟩,⟨⟨(R u6 Z638 6),Z3373,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R (R Z1346 u25 25) u59 59),Z4003,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,(R Z1900 u69 69),(R u114 Z2583 114)⟩,⟨⟨(R u1 Z798 1),Z3550,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨(R Z1477 u125 125),Z4093,(R Z1477 u125 125),(R Z1477 u125 125)⟩,Z2060,Z2738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2807,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u114 (R u90 Z880 90) 114),Z3620,(R u114 (R u90 Z880 90) 114),(R u114 (R u90 Z880 90) 114)⟩,⟨(R u90 Z1518 90),Z4127,(R u90 Z1518 90),(R u90 Z1518 90)⟩,(R (R Z2194 u41 41) u59 59)⟩,⟨⟨Z315,(R u58 (R u57 Z2947 57) 58),Z315,Z315⟩,⟨(R Z1025 u5 5),Z3831,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1620,Z2337⟩,⟨⟨Z548,Z3283,Z548,Z548⟩,⟨Z1186,Z3949,Z1186,Z1186⟩,Z1798,Z2439⟩,⟨⟨(R u7 Z688 7),Z3427,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1383,Z4026,Z1383,Z1383⟩,(R Z1952 u118 118),Z2639⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2830,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z925,Z3666,Z925,Z925⟩,⟨Z1543,Z4145,Z1543,Z1543⟩,Z2231⟩,⟨⟨(R u65 Z405 65),(R u58 (R u54 Z3169 54) 58),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1056 u69 69),Z3883,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u1 Z1644 1),(R u106 Z2368 106)⟩,⟨⟨Z575,Z3305,Z575,Z575⟩,⟨(R u121 (R u90 Z1251 90) 121),Z3969,(R u121 (R u90 Z1251 90) 121),(R u121 (R u90 Z1251 90) 121)⟩,Z1835,Z2467⟩,⟨⟨(R u71 Z729 71),Z3472,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1411,Z4045,Z1411,Z1411⟩,(R u71 Z1994 71),Z2667⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2849,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z958,Z3735,Z958,Z958⟩,⟨Z1569,Z4167,Z1569,Z1569⟩,Z2259⟩,⟨⟨Z474,(R (R Z3234 u59 59) u61 61),Z474,Z474⟩,⟨(R u70 Z1100 70),Z3910,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u114 Z1725 114),Z2393⟩,⟨⟨Z613,Z3321,Z613,Z613⟩,⟨(R (R u90 Z1317 90) u122 122),Z3987,(R (R u90 Z1317 90) u122 122),(R (R u90 Z1317 90) u122 122)⟩,(R Z1875 u5 5),(R u121 (R u114 Z2516 114) 121)⟩,⟨⟨Z772,Z3512,Z772,Z772⟩,⟨(R (R Z1451 u25 25) u61 61),Z4078,(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,Z2033,(R u114 Z2689 114)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2878,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z990,Z3789,Z990,Z990⟩,Z1593,(R (R Z2297 u41 41) u61 61)⟩,⟨⟨Z510,Z3267,Z510,Z510⟩,⟨(R u71 Z1148 71),Z3930,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1770,Z2416⟩,⟨⟨(R u6 Z647 6),Z3380,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1353,Z4007,Z1353,Z1353⟩,(R Z1904 u69 69),(R (R (R u114 Z2592 114) u118 118) u122 122)⟩,⟨⟨(R u65 Z824 65),Z3577,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1481,Z4098,Z1481,Z1481⟩,(R u106 Z2154 106),(R (R Z2747 u118 118) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2811,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u114 (R u90 Z889 90) 114),Z3642,(R u114 (R u90 Z889 90) 114),(R u114 (R u90 Z889 90) 114)⟩,⟨Z1523,Z4131,Z1523,Z1523⟩,Z2203⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u58 Z3068 58),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1034,Z3859,Z1034,Z1034⟩,Z1624,(R Z2355 u42 42)⟩,⟨⟨Z553,Z3293,Z553,Z553⟩,⟨Z1196,Z3953,Z1196,Z1196⟩,Z1806,Z2453⟩,⟨⟨(R u7 Z697 7),Z3434,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1393,Z4030,Z1393,Z1393⟩,(R u7 Z1967 7),(R Z2645 u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2835,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z931,Z3686,Z931,Z931⟩,⟨Z1547,Z4155,Z1547,Z1547⟩,Z2241⟩,⟨⟨Z421,(R u54 Z3178 54),Z421,Z421⟩,⟨(R u6 Z1065 6),Z3895,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u65 Z1673 65),(R u106 Z2374 106)⟩,⟨⟨Z579,Z3309,Z579,Z579⟩,⟨(R u121 Z1258 121),Z3973,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1840,Z2473⟩,⟨⟨Z739,Z3488,Z739,Z739⟩,⟨(R u90 Z1415 90),Z4064,(R u90 Z1415 90),(R u90 Z1415 90)⟩,(R u71 Z2002 71),(R u114 Z2677 114)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z2857,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z973,Z3756,Z973,Z973⟩,Z1573,(R u106 Z2263 106)⟩,⟨⟨Z481,Z3245,Z481,Z481⟩,⟨(R u7 Z1118 7),Z3914,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u114 (R u106 Z1733 106) 114),Z2398⟩,⟨⟨Z622,Z3331,Z622,Z622⟩,⟨(R (R u90 Z1321 90) u122 122),Z3991,(R (R u90 Z1321 90) u122 122),(R (R u90 Z1321 90) u122 122)⟩,Z1881,(R u121 Z2525 121)⟩,⟨⟨Z784,Z3519,Z784,Z784⟩,⟨Z1456,Z4084,Z1456,Z1456⟩,Z2042,Z2693⟩⟩,⟨⟨⟨(R u7 Z297 7),Z2895,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z995,Z3810,Z995,Z995⟩,Z1607,Z2304⟩,⟨⟨Z519,Z3271,Z519,Z519⟩,⟨(R u71 Z1155 71),Z3934,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1775,Z2421⟩,⟨⟨(R u70 Z661 70),Z3386,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1360,Z4011,Z1360,Z1360⟩,(R u54 (R u6 Z1915 6) 54),Z2601⟩,⟨⟨(R u65 Z832 65),Z3591,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1496,Z4103,Z1496,Z1496⟩,(R (R u106 (R Z2164 u105 105) 106) u122 122),(R Z2752 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u54 Z2762 54),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z845,Z3613,Z845,Z845⟩,⟨Z1510,Z4109,Z1510,Z1510⟩,Z2170⟩,⟨⟨(R u71 Z308 71),(R Z2907 u118 118),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1002,Z3824,Z1002,Z1002⟩,Z1612,(R Z2326 u125 125)⟩,⟨⟨Z526,Z3276,Z526,Z526⟩,⟨Z1170,Z3940,Z1170,Z1170⟩,Z1784,Z2429⟩,⟨⟨(R u70 Z673 70),Z3412,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1372 u123 123),Z4017,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u54 (R u6 Z1925 6) 54),(R Z2619 u59 59)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2817,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z903,Z3653,Z903,Z903⟩,⟨Z1535,Z4137,Z1535,Z1535⟩,(R (R Z2220 u105 105) u123 123)⟩,⟨⟨Z368,Z3098,Z368,Z368⟩,⟨Z1043,Z3864,Z1043,Z1043⟩,Z1634,(R u106 Z2360 106)⟩,⟨⟨Z563,Z3298,Z563,Z563⟩,⟨Z1207,Z3960,Z1207,Z1207⟩,Z1824,Z2460⟩,⟨⟨(R u71 Z714 71),Z3443,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R u90 Z1404 90),Z4036,(R u90 Z1404 90),(R u90 Z1404 90)⟩,(R u7 Z1976 7),Z2654⟩⟩,⟨⟨⟨Z161,Z2840,Z161,Z161⟩,⟨Z942,Z3716,Z942,Z942⟩,⟨Z1561,Z4160,Z1561,Z1561⟩,(R u106 Z2252 106)⟩,⟨⟨(R u90 Z453 90),(R (R Z3208 u118 118) u125 125),(R u90 Z453 90),(R u90 Z453 90)⟩,⟨(R u54 (R u6 Z1076 6) 54),Z3900,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,(R Z1687 u105 105),Z2385⟩,⟨⟨Z599,Z3314,Z599,Z599⟩,⟨(R u90 Z1300 90),Z3978,(R u90 Z1300 90),(R u90 Z1300 90)⟩,Z1849,Z2479⟩,⟨⟨Z752,Z3500,Z752,Z752⟩,⟨Z1420,Z4071,Z1420,Z1420⟩,Z2013,Z2682⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u54 Z2863 54),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z978,Z3761,Z978,Z978⟩,Z1581,Z2268⟩,⟨⟨Z495,(R (R Z3259 u123 123) u125 125),Z495,Z495⟩,⟨(R u7 Z1129 7),Z3921,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1751,Z2409⟩,⟨⟨(R Z631 u69 69),Z3341,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R Z1343 u25 25),Z3998,(R Z1343 u25 25),(R Z1343 u25 25)⟩,Z1890,(R u114 Z2570 114)⟩,⟨⟨Z791,Z3545,Z791,Z791⟩,⟨Z1468,Z4089,Z1468,Z1468⟩,Z2051,(R u54 Z2710 54)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u54 (R Z2778 u50 50) 54),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u114 Z875 114),Z3617,(R u114 Z875 114),(R u114 Z875 114)⟩,⟨(R u90 Z1514 90),Z4123,(R u90 Z1514 90),(R u90 Z1514 90)⟩,(R (R Z2191 u41 41) u59 59)⟩,⟨⟨(R u71 Z312 71),(R Z2911 u118 118),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1013,Z3828,Z1013,Z1013⟩,Z1617,Z2331⟩,⟨⟨Z534,Z3280,Z534,Z534⟩,⟨Z1178,Z3944,Z1178,Z1178⟩,Z1795,Z2433⟩,⟨⟨(R u70 Z679 70),Z3422,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1380,Z4022,Z1380,Z1380⟩,(R u70 Z1944 70),Z2626⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2821,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z916,Z3660,Z916,Z916⟩,⟨Z1539,Z4142,Z1539,Z1539⟩,Z2228⟩,⟨⟨(R u65 Z396 65),(R (R Z3102 u122 122) u123 123),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1053 u69 69),Z3880,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1638,Z2365⟩,⟨⟨Z567,Z3302,Z567,Z567⟩,⟨Z1214,Z3964,Z1214,Z1214⟩,Z1828,Z2464⟩,⟨⟨(R u71 Z723 71),Z3467,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1408,Z4042,Z1408,Z1408⟩,(R u71 Z1988 71),Z2664⟩⟩,⟨⟨⟨Z189,Z2845,Z189,Z189⟩,⟨Z949,Z3722,Z949,Z949⟩,⟨Z1565,Z4164,Z1565,Z1565⟩,Z2256⟩,⟨⟨(R u106 Z460 106),Z3231,(R u106 Z460 106),(R u106 Z460 106)⟩,⟨(R u70 Z1091 70),Z3905,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u106 Z1721 106),Z2389⟩,⟨⟨Z609,Z3318,Z609,Z609⟩,⟨(R u90 Z1307 90),Z3982,(R u90 Z1307 90),(R u90 Z1307 90)⟩,Z1860,Z2485⟩,⟨⟨Z761,Z3508,Z761,Z761⟩,⟨Z1431,Z4075,Z1431,Z1431⟩,Z2022,(R u114 Z2686 114)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2869,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z984,Z3784,Z984,Z984⟩,Z1585,Z2278⟩,⟨⟨Z504,Z3264,Z504,Z504⟩,⟨(R u71 Z1142 71),Z3927,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1760,Z2413⟩,⟨⟨(R u6 Z641 6),Z3375,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1347 u59 59),Z4004,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R Z1901 u69 69),(R (R (R u114 Z2588 114) u118 118) u122 122)⟩,⟨⟨(R u1 Z804 1),Z3572,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨(R Z1478 u125 125),Z4094,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2061,Z2739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2808,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u90 Z882 90),Z3632,(R u90 Z882 90),(R u90 Z882 90)⟩,⟨(R u90 Z1519 90),Z4128,(R u90 Z1519 90),(R u90 Z1519 90)⟩,(R Z2195 u59 59)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3052,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1027 u5 5),Z3832,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1621,Z2339⟩,⟨⟨Z550,Z3284,Z550,Z550⟩,⟨Z1187,Z3950,Z1187,Z1187⟩,Z1799,Z2444⟩,⟨⟨(R u7 Z691 7),Z3430,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1384,Z4027,Z1384,Z1384⟩,Z1958,(R Z2641 u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2832,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z926,Z3670,Z926,Z926⟩,⟨Z1544,Z4146,Z1544,Z1544⟩,Z2232⟩,⟨⟨(R u65 Z408 65),(R u58 (R u54 Z3175 54) 58),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1057,Z3884,Z1057,Z1057⟩,(R u1 Z1647 1),Z2369⟩,⟨⟨Z576,Z3306,Z576,Z576⟩,⟨(R u121 (R u90 Z1252 90) 121),Z3970,(R u121 (R u90 Z1252 90) 121),(R u121 (R u90 Z1252 90) 121)⟩,Z1836,Z2468⟩,⟨⟨(R u71 Z730 71),Z3477,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R u90 Z1412 90),Z4046,(R u90 Z1412 90),(R u90 Z1412 90)⟩,(R u71 Z1997 71),(R u114 Z2674 114)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2850,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z959,Z3737,Z959,Z959⟩,Z1570,(R u106 Z2260 106)⟩,⟨⟨Z477,(R Z3235 u61 61),Z477,Z477⟩,⟨(R Z1105 u118 118),Z3911,(R Z1105 u118 118),(R Z1105 u118 118)⟩,(R u114 (R u106 Z1727 106) 114),Z2394⟩,⟨⟨Z616,Z3322,Z616,Z616⟩,⟨(R (R u90 Z1318 90) u122 122),Z3988,(R (R u90 Z1318 90) u122 122),(R (R u90 Z1318 90) u122 122)⟩,(R Z1877 u5 5),(R u121 (R u114 Z2519 114) 121)⟩,⟨⟨Z775,Z3514,Z775,Z775⟩,⟨(R Z1452 u61 61),Z4080,(R Z1452 u61 61),(R Z1452 u61 61)⟩,Z2034,Z2690⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2884,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z991,Z3791,Z991,Z991⟩,Z1595,(R (R Z2299 u41 41) u61 61)⟩,⟨⟨Z512,Z3268,Z512,Z512⟩,⟨(R u71 Z1150 71),Z3931,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1772,Z2418⟩,⟨⟨(R u6 Z648 6),Z3382,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1354,Z4008,Z1354,Z1354⟩,Z1905,(R (R (R u114 Z2593 114) u118 118) u122 122)⟩,⟨⟨(R u65 Z826 65),Z3578,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1483,Z4099,Z1483,Z1483⟩,(R u106 Z2156 106),(R (R Z2748 u118 118) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2812,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z898,Z3645,Z898,Z898⟩,⟨(R u90 Z1525 90),Z4132,(R u90 Z1525 90),(R u90 Z1525 90)⟩,Z2205⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z3077 u59 59),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1035,Z3860,Z1035,Z1035⟩,Z1626,(R u106 Z2356 106)⟩,⟨⟨Z554,Z3294,Z554,Z554⟩,⟨Z1198,Z3954,Z1198,Z1198⟩,Z1820,Z2455⟩,⟨⟨(R u7 Z703 7),Z3436,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1394,Z4031,Z1394,Z1394⟩,(R u7 Z1968 7),(R Z2646 u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2836,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z933,Z3689,Z933,Z933⟩,⟨Z1549,Z4156,Z1549,Z1549⟩,Z2242⟩,⟨⟨(R (R Z446 u26 26) u42 42),Z3200,(R (R Z446 u26 26) u42 42),(R (R Z446 u26 26) u42 42)⟩,⟨(R u54 (R u6 Z1067 6) 54),Z3896,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,(R u65 Z1676 65),Z2379⟩,⟨⟨Z580,Z3310,Z580,Z580⟩,⟨(R u121 Z1260 121),Z3974,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1842,Z2474⟩,⟨⟨Z745,Z3489,Z745,Z745⟩,⟨(R u90 Z1416 90),Z4065,(R u90 Z1416 90),(R u90 Z1416 90)⟩,(R u71 Z2003 71),Z2678⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2858,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z974,Z3757,Z974,Z974⟩,Z1575,(R u106 Z2264 106)⟩,⟨⟨Z484,Z3246,Z484,Z484⟩,⟨(R u7 Z1120 7),Z3915,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u114 (R u106 Z1736 106) 114),Z2399⟩,⟨⟨Z625,Z3333,Z625,Z625⟩,⟨Z1322,Z3992,Z1322,Z1322⟩,Z1883,(R u121 Z2528 121)⟩,⟨⟨Z786,Z3522,Z786,Z786⟩,⟨Z1457,Z4085,Z1457,Z1457⟩,Z2043,Z2698⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z2902,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z998,Z3813,Z998,Z998⟩,Z1608,Z2306⟩,⟨⟨Z521,Z3272,Z521,Z521⟩,⟨(R u71 Z1156 71),Z3935,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1777,Z2422⟩,⟨⟨(R u70 Z664 70),Z3388,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1365,Z4012,Z1365,Z1365⟩,(R u6 Z1918 6),Z2613⟩,⟨⟨(R u65 Z834 65),Z3593,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1497,Z4104,Z1497,Z1497⟩,(R (R u106 (R Z2166 u105 105) 106) u122 122),(R u54 Z2755 54)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u54 Z2767 54),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z846,Z3614,Z846,Z846⟩,⟨Z1511,Z4110,Z1511,Z1511⟩,Z2175⟩,⟨⟨(R u71 Z309 71),(R Z2908 u118 118),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1003,Z3825,Z1003,Z1003⟩,Z1613,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z527,Z3277,Z527,Z527⟩,⟨Z1172,Z3941,Z1172,Z1172⟩,Z1786,Z2430⟩,⟨⟨(R u70 Z674 70),Z3413,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R Z1373 u123 123),Z4018,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u70 Z1935 70),(R (R Z2620 u49 49) u59 59)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2818,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z905,Z3654,Z905,Z905⟩,⟨Z1536,Z4138,Z1536,Z1536⟩,(R Z2221 u123 123)⟩,⟨⟨(R u1 Z370 1),(R (R Z3099 u122 122) u123 123),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1045,Z3866,Z1045,Z1045⟩,Z1635,(R u106 Z2361 106)⟩,⟨⟨Z564,Z3299,Z564,Z564⟩,⟨Z1210,Z3961,Z1210,Z1210⟩,Z1825,Z2461⟩,⟨⟨(R u71 Z717 71),Z3446,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R u90 Z1405 90),Z4038,(R u90 Z1405 90),(R u90 Z1405 90)⟩,(R u7 Z1977 7),Z2655⟩⟩,⟨⟨⟨Z162,Z2841,Z162,Z162⟩,⟨Z945,Z3718,Z945,Z945⟩,⟨Z1562,Z4161,Z1562,Z1562⟩,(R u106 Z2253 106)⟩,⟨⟨(R u106 Z454 106),(R (R (R Z3209 u118 118) u122 122) u125 125),(R u106 Z454 106),(R u106 Z454 106)⟩,⟨(R u54 (R u6 Z1077 6) 54),Z3901,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,Z1693,Z2386⟩,⟨⟨(R Z601 u5 5),Z3315,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u90 Z1301 90),Z3979,(R u90 Z1301 90),(R u90 Z1301 90)⟩,Z1850,Z2482⟩,⟨⟨Z755,Z3501,Z755,Z755⟩,⟨Z1421,Z4072,Z1421,Z1421⟩,Z2016,Z2683⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2865,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z979,Z3762,Z979,Z979⟩,Z1582,Z2269⟩,⟨⟨Z500,(R (R Z3260 u123 123) u125 125),Z500,Z500⟩,⟨(R u7 Z1130 7),Z3922,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1752,Z2410⟩,⟨⟨Z633,Z3353,Z633,Z633⟩,⟨(R (R Z1344 u25 25) u59 59),Z3999,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,Z1892,(R u114 Z2571 114)⟩,⟨⟨Z792,Z3546,Z792,Z792⟩,⟨Z1471,Z4090,Z1471,Z1471⟩,Z2054,Z2716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u54 (R Z2779 u50 50) 54),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u90 Z876 90),Z3618,(R u90 Z876 90),(R u90 Z876 90)⟩,⟨Z1516,Z4124,Z1516,Z1516⟩,(R Z2192 u41 41)⟩,⟨⟨(R u71 Z313 71),(R u121 Z2943 121),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1019,Z3829,Z1019,Z1019⟩,Z1618,Z2332⟩,⟨⟨Z536,Z3281,Z536,Z536⟩,⟨Z1181,Z3945,Z1181,Z1181⟩,Z1796,Z2434⟩,⟨⟨Z682,Z3424,Z682,Z682⟩,⟨Z1381,Z4023,Z1381,Z1381⟩,(R u70 Z1946 70),Z2627⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2823,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z921,Z3661,Z921,Z921⟩,⟨Z1540,Z4143,Z1540,Z1540⟩,Z2229⟩,⟨⟨(R u65 Z399 65),(R Z3104 u122 122),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1054 u69 69),Z3881,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1639,(R u106 Z2366 106)⟩,⟨⟨Z569,Z3303,Z569,Z569⟩,⟨(R u121 (R u90 Z1246 90) 121),Z3967,(R u121 (R u90 Z1246 90) 121),(R u121 (R u90 Z1246 90) 121)⟩,Z1831,Z2465⟩,⟨⟨(R u71 Z726 71),Z3469,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1409,Z4043,Z1409,Z1409⟩,(R u71 Z1991 71),Z2665⟩⟩,⟨⟨⟨Z190,Z2846,Z190,Z190⟩,⟨Z950,Z3724,Z950,Z950⟩,⟨Z1566,Z4165,Z1566,Z1566⟩,Z2257⟩,⟨⟨(R u106 (R u90 Z463 90) 106),(R (R Z3232 u59 59) u61 61),(R u106 (R u90 Z463 90) 106),(R u106 (R u90 Z463 90) 106)⟩,⟨(R u70 Z1095 70),Z3906,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u114 Z1722 114),Z2390⟩,⟨⟨Z610,Z3319,Z610,Z610⟩,⟨(R u90 Z1309 90),Z3985,(R u90 Z1309 90),(R u90 Z1309 90)⟩,Z1866,Z2486⟩,⟨⟨Z763,Z3509,Z763,Z763⟩,⟨Z1442,Z4076,Z1442,Z1442⟩,Z2025,(R u114 Z2687 114)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u54 Z2874 54),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z986,Z3786,Z986,Z986⟩,Z1586,Z2285⟩,⟨⟨Z506,Z3265,Z506,Z506⟩,⟨(R u71 Z1144 71),Z3928,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1763,Z2414⟩,⟨⟨(R u6 Z642 6),Z3376,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R (R Z1348 u25 25) u59 59),Z4005,(R (R Z1348 u25 25) u59 59),(R (R Z1348 u25 25) u59 59)⟩,(R Z1902 u69 69),(R (R (R u114 Z2589 114) u118 118) u122 122)⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3574,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,⟨(R Z1479 u125 125),Z4096,(R Z1479 u125 125),(R Z1479 u125 125)⟩,Z2062,Z2742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2809,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u114 Z884 114),Z3635,(R u114 Z884 114),(R u114 Z884 114)⟩,⟨(R u90 Z1520 90),Z4129,(R u90 Z1520 90),(R u90 Z1520 90)⟩,(R (R Z2196 u41 41) u59 59)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u58 Z3064 58),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1031,Z3854,Z1031,Z1031⟩,Z1622,Z2343⟩,⟨⟨Z551,Z3291,Z551,Z551⟩,⟨Z1193,Z3951,Z1193,Z1193⟩,Z1804,Z2445⟩,⟨⟨(R u7 Z694 7),Z3432,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1385,Z4028,Z1385,Z1385⟩,(R u7 Z1962 7),(R Z2642 u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2833,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z928,Z3680,Z928,Z928⟩,⟨Z1545,Z4153,Z1545,Z1545⟩,Z2233⟩,⟨⟨(R u65 Z411 65),(R u58 (R u54 Z3176 54) 58),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1060 6),Z3885,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u1 Z1653 1),Z2371⟩,⟨⟨Z577,Z3307,Z577,Z577⟩,⟨(R u121 Z1255 121),Z3971,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1837,Z2470⟩,⟨⟨(R u71 Z732 71),Z3479,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R u90 Z1413 90),Z4047,(R u90 Z1413 90),(R u90 Z1413 90)⟩,(R u71 Z1999 71),(R u114 Z2675 114)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z2855,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z970,Z3741,Z970,Z970⟩,Z1571,(R u106 Z2261 106)⟩,⟨⟨Z478,(R Z3236 u59 59),Z478,Z478⟩,⟨Z1110,Z3912,Z1110,Z1110⟩,(R u106 Z1730 106),Z2395⟩,⟨⟨Z618,Z3324,Z618,Z618⟩,⟨(R (R u90 Z1319 90) u122 122),Z3989,(R (R u90 Z1319 90) u122 122),(R (R u90 Z1319 90) u122 122)⟩,Z1879,(R u121 (R u114 Z2522 114) 121)⟩,⟨⟨Z777,Z3515,Z777,Z777⟩,⟨(R (R Z1453 u25 25) u61 61),Z4081,(R (R Z1453 u25 25) u61 61),(R (R Z1453 u25 25) u61 61)⟩,Z2035,Z2691⟩⟩,⟨⟨⟨(R u7 Z286 7),Z2890,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z992,Z3792,Z992,Z992⟩,Z1597,(R (R Z2301 u41 41) u61 61)⟩,⟨⟨Z513,Z3269,Z513,Z513⟩,⟨(R u71 Z1152 71),Z3932,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1773,Z2419⟩,⟨⟨(R u6 Z650 6),Z3384,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1356,Z4009,Z1356,Z1356⟩,(R u6 Z1909 6),Z2594⟩,⟨⟨(R u65 Z828 65),Z3579,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1484,Z4100,Z1484,Z1484⟩,(R u106 Z2158 106),(R (R Z2750 u118 118) u125 125)⟩⟩⟩,⟨⟨⟨⟨Z35,Z2813,Z35,Z35⟩,⟨Z899,Z3647,Z899,Z899⟩,⟨(R u90 Z1526 90),Z4134,(R u90 Z1526 90),(R u90 Z1526 90)⟩,Z2214⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3095,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1037,Z3861,Z1037,Z1037⟩,Z1628,Z2357⟩,⟨⟨Z556,Z3295,Z556,Z556⟩,⟨Z1200,Z3955,Z1200,Z1200⟩,Z1821,Z2456⟩,⟨⟨(R u7 Z704 7),Z3437,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1395,Z4033,Z1395,Z1395⟩,(R u7 Z1971 7),Z2647⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2837,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z935,Z3690,Z935,Z935⟩,⟨Z1550,Z4157,Z1550,Z1550⟩,Z2243⟩,⟨⟨Z448,(R (R (R Z3205 u118 118) u122 122) u125 125),Z448,Z448⟩,⟨(R u6 Z1069 6),Z3897,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u65 Z1679 65),Z2382⟩,⟨⟨Z583,Z3311,Z583,Z583⟩,⟨(R u121 Z1261 121),Z3975,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1846,Z2475⟩,⟨⟨Z746,Z3491,Z746,Z746⟩,⟨(R u90 Z1417 90),Z4067,(R u90 Z1417 90),(R u90 Z1417 90)⟩,(R u71 Z2004 71),Z2679⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2859,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z975,Z3758,Z975,Z975⟩,Z1576,(R u106 Z2265 106)⟩,⟨⟨Z487,Z3247,Z487,Z487⟩,⟨(R u7 Z1122 7),Z3916,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1746,Z2401⟩,⟨⟨(R Z627 u69 69),Z3335,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1328,Z3995,Z1328,Z1328⟩,Z1884,(R u121 Z2529 121)⟩,⟨⟨Z787,Z3524,Z787,Z787⟩,⟨Z1462,Z4086,Z1462,Z1462⟩,Z2045,Z2700⟩⟩,⟨⟨⟨(R u71 Z301 71),Z2903,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z999,Z3816,Z999,Z999⟩,Z1609,Z2317⟩,⟨⟨Z522,Z3273,Z522,Z522⟩,⟨Z1158,Z3936,Z1158,Z1158⟩,Z1778,Z2424⟩,⟨⟨(R u70 Z667 70),Z3390,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1369,Z4013,Z1369,Z1369⟩,(R u6 Z1920 6),(R (R Z2615 u49 49) u59 59)⟩,⟨⟨(R u65 Z835 65),Z3594,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨(R Z1506 u26 26),Z4105,(R Z1506 u26 26),(R Z1506 u26 26)⟩,(R (R u106 (R Z2167 u105 105) 106) u122 122),(R u54 Z2756 54)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u54 Z2768 54),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R (R Z870 u26 26) u50 50),Z3615,(R (R Z870 u26 26) u50 50),(R (R Z870 u26 26) u50 50)⟩,⟨(R u90 Z1512 90),Z4111,(R u90 Z1512 90),(R u90 Z1512 90)⟩,Z2177⟩,⟨⟨(R u71 Z310 71),(R Z2909 u118 118),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1004,Z3826,Z1004,Z1004⟩,Z1614,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z532,Z3278,Z532,Z532⟩,⟨Z1174,Z3942,Z1174,Z1174⟩,Z1789,Z2431⟩,⟨⟨(R u70 Z676 70),Z3415,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R Z1374 u123 123),Z4019,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u70 Z1938 70),Z2621⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2819,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z907,Z3656,Z907,Z907⟩,⟨Z1537,Z4139,Z1537,Z1537⟩,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨(R u1 Z379 1),(R (R Z3100 u122 122) u123 123),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1048,Z3868,Z1048,Z1048⟩,Z1636,(R u106 Z2362 106)⟩,⟨⟨Z565,Z3300,Z565,Z565⟩,⟨Z1212,Z3962,Z1212,Z1212⟩,Z1826,Z2462⟩,⟨⟨(R u71 Z720 71),Z3460,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1406,Z4039,Z1406,Z1406⟩,(R u7 Z1978 7),Z2656⟩⟩,⟨⟨⟨Z187,Z2843,Z187,Z187⟩,⟨Z947,Z3719,Z947,Z947⟩,⟨Z1563,Z4162,Z1563,Z1563⟩,Z2254⟩,⟨⟨(R u106 (R u90 Z457 90) 106),(R (R Z3210 u118 118) u122 122),(R u106 (R u90 Z457 90) 106),(R u106 (R u90 Z457 90) 106)⟩,⟨(R u70 Z1086 70),Z3902,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R (R Z1718 u42 42) u50 50),Z2387⟩,⟨⟨(R Z602 u5 5),Z3316,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u90 Z1303 90),Z3980,(R u90 Z1303 90),(R u90 Z1303 90)⟩,Z1851,Z2483⟩,⟨⟨Z758,Z3503,Z758,Z758⟩,⟨Z1426,Z4073,Z1426,Z1426⟩,Z2017,(R u114 Z2684 114)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2866,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z981,Z3763,Z981,Z981⟩,Z1583,Z2274⟩,⟨⟨Z501,(R Z3262 u123 123),Z501,Z501⟩,⟨Z1132,Z3923,Z1132,Z1132⟩,Z1754,Z2411⟩,⟨⟨(R u6 Z635 6),Z3372,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R (R Z1345 u25 25) u59 59),Z4000,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,Z1895,(R u114 Z2577 114)⟩,⟨⟨(R u1 Z795 1),Z3548,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨(R Z1476 u125 125),Z4092,(R Z1476 u125 125),(R Z1476 u125 125)⟩,Z2059,(R (R Z2726 u49 49) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2806,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u114 Z878 114),Z3619,(R u114 Z878 114),(R u114 Z878 114)⟩,⟨Z1517,Z4126,Z1517,Z1517⟩,(R (R Z2193 u41 41) u59 59)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1022,Z3830,Z1022,Z1022⟩,Z1619,Z2333⟩,⟨⟨Z537,Z3282,Z537,Z537⟩,⟨Z1184,Z3946,Z1184,Z1184⟩,Z1797,Z2435⟩,⟨⟨Z686,Z3425,Z686,Z686⟩,⟨Z1382,Z4024,Z1382,Z1382⟩,(R u70 Z1949 70),Z2630⟩⟩,⟨⟨⟨Z88,Z2824,Z88,Z88⟩,⟨Z924,Z3663,Z924,Z924⟩,⟨Z1541,Z4144,Z1541,Z1541⟩,Z2230⟩,⟨⟨(R u65 Z402 65),Z3158,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R Z1055 u69 69),Z3882,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1640,(R u106 Z2367 106)⟩,⟨⟨Z574,Z3304,Z574,Z574⟩,⟨(R u121 (R u90 Z1249 90) 121),Z3968,(R u121 (R u90 Z1249 90) 121),(R u121 (R u90 Z1249 90) 121)⟩,Z1833,Z2466⟩,⟨⟨(R u71 Z727 71),Z3470,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1410,Z4044,Z1410,Z1410⟩,(R u71 Z1993 71),Z2666⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2847,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z951,Z3733,Z951,Z951⟩,⟨Z1567,Z4166,Z1567,Z1567⟩,Z2258⟩,⟨⟨(R u106 (R u90 Z466 90) 106),(R (R Z3233 u59 59) u61 61),(R u106 (R u90 Z466 90) 106),(R u106 (R u90 Z466 90) 106)⟩,⟨(R u70 Z1097 70),Z3909,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u106 Z1724 106),Z2392⟩,⟨⟨Z612,Z3320,Z612,Z612⟩,⟨(R u90 Z1312 90),Z3986,(R u90 Z1312 90),(R u90 Z1312 90)⟩,Z1869,Z2487⟩,⟨⟨Z771,Z3510,Z771,Z771⟩,⟨(R (R Z1450 u25 25) u61 61),Z4077,(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,Z2028,(R u114 Z2688 114)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u54 Z2875 54),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z987,Z3787,Z987,Z987⟩,Z1587,Z2291⟩,⟨⟨Z507,Z3266,Z507,Z507⟩,⟨(R u71 Z1146 71),Z3929,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1768,Z2415⟩,⟨⟨(R u6 Z644 6),Z3378,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1349,Z4006,Z1349,Z1349⟩,(R Z1903 u69 69),(R (R u114 Z2591 114) u122 122)⟩,⟨⟨(R u65 Z821 65),Z3575,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨(R Z1480 u125 125),Z4097,(R Z1480 u125 125),(R Z1480 u125 125)⟩,Z2063,Z2745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2810,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u114 (R u90 Z886 90) 114),Z3641,(R u114 (R u90 Z886 90) 114),(R u114 (R u90 Z886 90) 114)⟩,⟨Z1522,Z4130,Z1522,Z1522⟩,Z2201⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u58 Z3065 58),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1032,Z3858,Z1032,Z1032⟩,Z1623,Z2345⟩,⟨⟨Z552,Z3292,Z552,Z552⟩,⟨Z1194,Z3952,Z1194,Z1194⟩,Z1805,Z2451⟩,⟨⟨(R u7 Z695 7),Z3433,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1392,Z4029,Z1392,Z1392⟩,(R u7 Z1965 7),(R Z2644 u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2834,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z929,Z3684,Z929,Z929⟩,⟨Z1546,Z4154,Z1546,Z1546⟩,Z2240⟩,⟨⟨(R Z417 u105 105),(R u58 Z3177 58),(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u6 Z1063 6),Z3886,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u65 Z1670 65),(R u106 Z2372 106)⟩,⟨⟨Z578,Z3308,Z578,Z578⟩,⟨(R u121 Z1257 121),Z3972,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1839,Z2472⟩,⟨⟨Z735,Z3486,Z735,Z735⟩,⟨(R u90 Z1414 90),Z4063,(R u90 Z1414 90),(R u90 Z1414 90)⟩,(R u71 Z2000 71),(R u114 Z2676 114)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z2856,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z972,Z3742,Z972,Z972⟩,Z1572,(R u106 Z2262 106)⟩,⟨⟨Z480,(R (R Z3237 u59 59) u61 61),Z480,Z480⟩,⟨(R u7 Z1116 7),Z3913,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u114 Z1731 114),Z2396⟩,⟨⟨Z619,Z3328,Z619,Z619⟩,⟨(R (R u90 Z1320 90) u122 122),Z3990,(R (R u90 Z1320 90) u122 122),(R (R u90 Z1320 90) u122 122)⟩,Z1880,(R u121 (R u114 Z2523 114) 121)⟩,⟨⟨Z781,Z3517,Z781,Z781⟩,⟨(R (R Z1454 u25 25) u61 61),Z4082,(R (R Z1454 u25 25) u61 61),(R (R Z1454 u25 25) u61 61)⟩,Z2039,Z2692⟩⟩,⟨⟨⟨(R u7 Z287 7),Z2891,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z993,Z3803,Z993,Z993⟩,Z1601,(R (R Z2302 u41 41) u61 61)⟩,⟨⟨Z516,Z3270,Z516,Z516⟩,⟨(R u71 Z1153 71),Z3933,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1774,Z2420⟩,⟨⟨(R u6 Z653 6),Z3385,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1359,Z4010,Z1359,Z1359⟩,(R u6 Z1912 6),Z2600⟩,⟨⟨(R u65 Z830 65),Z3589,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1485,Z4101,Z1485,Z1485⟩,(R u106 Z2161 106),(R (R Z2751 u118 118) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2814,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z900,Z3651,Z900,Z900⟩,⟨Z1531,Z4135,Z1531,Z1531⟩,(R (R Z2217 u105 105) u123 123)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3096,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1039,Z3862,Z1039,Z1039⟩,Z1629,Z2358⟩,⟨⟨Z557,Z3296,Z557,Z557⟩,⟨Z1202,Z3956,Z1202,Z1202⟩,Z1822,Z2458⟩,⟨⟨(R u7 Z706 7),Z3439,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R u90 Z1402 90),Z4034,(R u90 Z1402 90),(R u90 Z1402 90)⟩,(R u7 Z1973 7),Z2652⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2838,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z937,Z3691,Z937,Z937⟩,⟨Z1552,Z4158,Z1552,Z1552⟩,(R u106 Z2250 106)⟩,⟨⟨(R u90 Z450 90),(R (R (R Z3206 u118 118) u122 122) u125 125),(R u90 Z450 90),(R u90 Z450 90)⟩,⟨(R u54 (R u6 Z1073 6) 54),Z3898,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,(R u65 Z1682 65),Z2383⟩,⟨⟨Z590,Z3312,Z590,Z590⟩,⟨(R u90 Z1297 90),Z3976,(R u90 Z1297 90),(R u90 Z1297 90)⟩,Z1847,Z2477⟩,⟨⟨Z749,Z3495,Z749,Z749⟩,⟨Z1418,Z4068,Z1418,Z1418⟩,Z2005,Z2680⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u54 Z2860 54),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z976,Z3759,Z976,Z976⟩,Z1578,Z2266⟩,⟨⟨Z490,Z3257,Z490,Z490⟩,⟨(R u7 Z1124 7),Z3919,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1748,Z2404⟩,⟨⟨(R Z628 u69 69),Z3337,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1330,Z3996,Z1330,Z1330⟩,Z1886,(R u121 Z2531 121)⟩,⟨⟨Z789,Z3539,Z789,Z789⟩,⟨Z1465,Z4087,Z1465,Z1465⟩,Z2048,(R u54 Z2703 54)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z2904,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1000,Z3817,Z1000,Z1000⟩,Z1610,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z524,Z3274,Z524,Z524⟩,⟨Z1163,Z3937,Z1163,Z1163⟩,Z1780,Z2425⟩,⟨⟨(R u70 Z668 70),Z3401,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1370 u123 123),Z4014,(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u54 (R u6 Z1921 6) 54),(R (R Z2616 u49 49) u59 59)⟩,⟨⟨(R u65 Z837 65),Z3596,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨(R u90 Z1508 90),Z4107,(R u90 Z1508 90),(R u90 Z1508 90)⟩,(R (R u106 (R Z2168 u105 105) 106) u122 122),(R u54 Z2757 54)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471399 ok2471399)
