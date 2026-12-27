import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2458323 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 3375413) (lf 1204357) (lf 1204357)) (node (lf 103915996881045) (lf 136354743648356) (lf 103915996881045) (lf 103915996881045)) (lf 16040730831) (lf 136904835916005)) (node (node (lf 29139004497941) (lf 3375461) (lf 29139004497941) (lf 29139004497941)) (lf 103916399648923) (lf 14564253847) (lf 17248886993)) (node (node (lf 10805813397) (lf 16912523388) (lf 10805813397) (lf 10805813397)) (lf 9371810785588483047582) (lf 105180088500219139439820828) (lf 1040507)) (node (node (lf 1333122667527872520) (lf 119858042454056) (lf 1333122667527872520) (lf 1333122667527872520)) (lf 127007486173379) (lf 141302345490641) (lf 17249067257))) (node (node (node (lf 145138219352073) (lf 3277119) (lf 145138219352073) (lf 145138219352073)) (lf 105015777091735) (lf 1712333) (lf 16712016041)) (node (node (lf 152834129723415) (lf 3441003) (lf 152834129723415) (lf 152834129723415)) (lf 106115557187765) (lf 1777877) (lf 2007219)) (node (node (lf 10805829787) (lf 16912539772) (lf 10805829787) (lf 10805829787)) (lf 141300197744825) (lf 139103053717709) (lf 14020088513050138345532)) (node (node (lf 8560081976655523119240) (lf 138550545711156) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1044953874766020744) (lf 1876069) (lf 9482770506747171569856))) (node (node (node (lf 253969) (lf 3227975) (lf 253969) (lf 253969)) (lf 35737953558569) (lf 51133264076883) (lf 16980484269)) (node (node (lf 84628054252200188107194376) (lf 3539321) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 7084401006900703232156) (lf 104576584825608357357895706) (lf 16443547829)) (node (node (lf 53328528777241) (lf 14630469649) (lf 53328528777241) (lf 53328528777241)) (lf 9445602263833815416992) (lf 12913153249393756454942) (lf 9445872513900345000124)) (node (node (lf 16040583343) (lf 15302344804) (lf 16040583343) (lf 16040583343)) (lf 7315497035) (lf 9003074085041039229124) (lf 3260685))) (node (node (node (lf 401425) (lf 3178841) (lf 401425) (lf 401425)) (lf 94300641436780481776779288) (lf 121510599237829) (lf 1144045712428351662)) (node (node (lf 981886983952629915) (lf 3539327) (lf 981886983952629915) (lf 981886983952629915)) (lf 106115691372719) (lf 53332555817045) (lf 1693419987324829752)) (node (node (lf 810742502202318980) (lf 12214255640) (lf 810742502202318980) (lf 810742502202318980)) (lf 117111747289283) (lf 17114587343) (lf 141304358887647)) (node (node (lf 12148170899) (lf 126458065109076) (lf 12148170899) (lf 12148170899)) (lf 15906611405) (lf 131407143526567) (lf 3424537)))) (node (node (node (node (lf 1597587) (lf 3506485) (lf 1597587) (lf 1597587)) (node (lf 9002857885867424759956) (lf 138553901154406) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 14966972615) (lf 1908967)) (node (node (lf 1243022086335823893) (lf 3506533) (lf 1243022086335823893) (lf 1243022086335823893)) (lf 9224227824150620029082) (lf 999917878626533526) (lf 1153052362330144944)) (node (node (lf 14832345237) (lf 1105944) (lf 14832345237) (lf 14832345237)) (lf 35738356260897) (lf 139103322218715) (lf 16980599003)) (node (node (lf 101716168335525) (lf 136350717116456) (lf 101716168335525) (lf 101716168335525)) (lf 14564253893) (lf 141302345474257) (lf 17249067201))) (node (node (node (lf 630813) (lf 3408193) (lf 630813) (lf 630813)) (lf 100617327796375) (lf 6107603027) (lf 909421)) (node (node (lf 12282159251) (lf 3482023) (lf 12282159251) (lf 12282159251)) (lf 103916399665325) (lf 2040025) (lf 1859795)) (node (node (lf 10671579287) (lf 11274616849) (lf 10671579287) (lf 10671579287)) (lf 106115557171377) (lf 9298167940976811344028) (lf 139105067180253)) (node (node (lf 11879686309) (lf 116560447045686) (lf 11879686309) (lf 11879686309)) (lf 6107553867) (lf 1603340847951945796) (lf 3449251))) (node (node (node (lf 1433745) (lf 3195211) (lf 1433745) (lf 1433745)) (lf 66524279136297) (lf 51132995624981) (lf 1957999)) (node (node (lf 87421711769747) (lf 3391869) (lf 87421711769747) (lf 87421711769747)) (lf 1564735) (lf 138003676373211) (lf 8121147495)) (node (node (lf 87046200935750735069642768) (lf 15301640209) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 13624729795) (lf 140202833862875) (lf 2089087)) (node (node (lf 167130062790672) (lf 17047175294) (lf 167130062790672) (lf 167130062790672)) (lf 6241755205) (lf 9003074083391570215076) (lf 3211535))) (node (node (node (lf 1450129) (lf 3490139) (lf 1450129) (lf 1450129)) (lf 106115288719529) (lf 119311307415701) (lf 16040960177)) (node (node (lf 4093878299) (lf 1089560) (lf 4093878299) (lf 4093878299)) (lf 140200686117023) (lf 51133398294605) (lf 136905641107641)) (node (node (lf 100617059377319) (lf 14630469656) (lf 100617059377319) (lf 100617059377319)) (lf 15369609413) (lf 53332690051161) (lf 140204578824383)) (node (node (lf 837769598330101906) (lf 123159932829786) (lf 837769598330101906) (lf 837769598330101906)) (lf 5436465223) (lf 1044962122311188646) (lf 3277083)))) (node (node (node (node (lf 1351813) (lf 3424567) (lf 1351813) (lf 1351813)) (node (lf 1499191) (lf 139654889193596) (lf 1499191) (lf 1499191)) (lf 1712209) (lf 15638257833)) (node (node (lf 117108525670547) (lf 3424615) (lf 117108525670547) (lf 117108525670547)) (lf 1548349) (lf 122059885166742) (lf 1153051262549885104)) (node (node (lf 4228128799) (lf 1523847) (lf 4228128799) (lf 4228128799)) (lf 11806208975238779502624) (lf 121510733455517) (lf 16846119099)) (node (node (lf 101716168335497) (lf 12483723316) (lf 101716168335497) (lf 101716168335497)) (lf 15638143175) (lf 9445746397716005191840) (lf 141304224751809))) (node (node (node (lf 1679505) (lf 3547567) (lf 1679505) (lf 1679505)) (lf 828762948696850582) (lf 14295916739) (lf 7315693645)) (node (node (lf 48930482233367) (lf 3506547) (lf 48930482233367) (lf 48930482233367)) (lf 139100906021021) (lf 16711950553) (lf 16980582645)) (node (node (lf 14966579351) (lf 12214255633) (lf 14966579351) (lf 14966579351)) (lf 141300197728433) (lf 1826911) (lf 141304224653533)) (node (node (lf 15906218149) (lf 126456051843126) (lf 15906218149) (lf 15906218149)) (lf 120410282221763) (lf 128108474425541) (lf 3383707))) (node (node (node (lf 1695879) (lf 3342673) (lf 1695879) (lf 1695879)) (lf 66524816023605) (lf 48933972254741) (lf 69826438291535)) (node (node (lf 120407060603027) (lf 3506557) (lf 120407060603027) (lf 120407060603027)) (lf 69823216672799) (lf 138003676356763) (lf 7986798647)) (node (node (lf 123708011454621) (lf 16643981329) (lf 123708011454621) (lf 123708011454621)) (lf 8338874188302428700867) (lf 15101321375) (lf 14093884496544902529118)) (node (node (lf 12953460911) (lf 125357211287616) (lf 12953460911) (lf 12953460911)) (lf 13758980293) (lf 1612353545167503463) (lf 3326223))) (node (node (node (lf 12013707411) (lf 3277151) (lf 12013707411) (lf 12013707411)) (lf 136902151184565) (lf 8117540287063797563540) (lf 17248936145)) (node (node (lf 4093878293) (lf 1523845) (lf 4093878293) (lf 4093878293)) (lf 140200551866543) (lf 68725718605853) (lf 1153058410180968632)) (node (node (lf 819750800968704134) (lf 16643981336) (lf 819750800968704134) (lf 819750800968704134)) (lf 1630279) (lf 12986944728738332016672) (lf 1153061709118554302)) (node (node (lf 1387141674337476628) (lf 138553095848026) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 6375989323) (lf 66527500755045) (lf 3178785)))) (node (node (node (node (lf 1368199) (lf 3178813) (lf 1368199) (lf 1368199)) (lf 11437512784544570728470) (lf 15101206735) (lf 16712016101)) (node (node (lf 954848892909928580) (lf 3178857) (lf 954848892909928580) (lf 954848892909928580)) (lf 68723570810909) (lf 66526426865689) (lf 203417839386706)) (node (node (lf 4228112407) (lf 15033491552) (lf 4228112407) (lf 4228112407)) (lf 106115691421873) (lf 139103322218709) (lf 68726792364093)) (node (node (lf 128105521160357) (lf 123157382692916) (lf 128105521160357) (lf 128105521160357)) (lf 1044953874766020804) (lf 15504023779) (lf 17249018081))) (node (node (node (lf 1417373) (lf 3260741) (lf 1417373) (lf 1417373)) (lf 35737953558581) (lf 1728659) (lf 16980484325)) (node (node (lf 84628054144109948558278664) (lf 3424633) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 139101174472877) (lf 51133398278219) (lf 16980549861)) (node (node (lf 35736342749209) (lf 12885426193) (lf 35736342749209) (lf 35736342749209)) (lf 9445602264933595545776) (lf 69825498701903) (lf 139104664527037)) (node (node (lf 12819243183) (lf 12886425664) (lf 12819243183) (lf 12819243183)) (lf 119860459299010) (lf 134705812644037) (lf 3326217))) (node (node (node (lf 927837191354318982) (lf 3424597) (lf 927837191354318982) (lf 927837191354318982)) (lf 35737953443865) (lf 12544182333624451366932) (lf 17114718415)) (node (node (lf 120409073901723) (lf 3408255) (lf 120409073901723) (lf 120409073901723)) (lf 106115691405495) (lf 9224371956933029609626) (lf 1693419988264484952)) (node (node (lf 99517413531813) (lf 17046683665) (lf 99517413531813) (lf 99517413531813)) (lf 178127595208773) (lf 17114587355) (lf 14093884494345342271550)) (node (node (lf 12953460905) (lf 139650862661696) (lf 12953460905) (lf 12953460905)) (lf 14832771277) (lf 128108608643239) (lf 3227927))) (node (node (node (lf 12013756563) (lf 3408225) (lf 12013756563) (lf 12013756563)) (lf 1116994424628740264) (lf 9003002018649834291348) (lf 15906709713)) (node (node (lf 10805813403) (lf 15033475168) (lf 10805813403) (lf 10805813403)) (lf 7084410014100092207262) (lf 68725987057741) (lf 2056315)) (node (node (lf 1384489) (lf 100066832859176) (lf 1384489) (lf 1384489)) (lf 1695943) (lf 141302345490653) (lf 141304359002361)) (node (node (lf 103916265447603) (lf 136354475212896) (lf 103916265447603) (lf 103916265447603)) (lf 7449862223) (lf 1621353597059760168) (lf 3457321))))) (node (node (node (node (node (lf 1597573) (lf 3391797) (lf 1597573) (lf 1597573)) (node (lf 134702859460773) (lf 138553766936676) (lf 134702859460773) (lf 134702859460773)) (lf 13893198023) (lf 15638257893)) (node (node (lf 46731190542357) (lf 3391845) (lf 46731190542357) (lf 46731190542357)) (lf 105015911276699) (lf 14967005335) (lf 17248886961)) (node (node (lf 12684894365) (lf 17046741118) (lf 12684894365) (lf 12684894365)) (lf 9371806279240076607646) (lf 105181121517887267174711324) (lf 8523833435)) (node (node (lf 1333122668064743432) (lf 123156577386536) (lf 1333122668064743432) (lf 1333122668064743432)) (lf 15503777987) (lf 123710025113761) (lf 141304358969569))) (node (node (node (lf 756683911430455428) (lf 3309887) (lf 756683911430455428) (lf 756683911430455428)) (lf 101717107859607) (lf 15101206733) (lf 1908905)) (node (node (lf 152835740385303) (lf 3457387) (lf 152835740385303) (lf 152835740385303)) (lf 106115557187757) (lf 16711885013) (lf 2056419)) (node (node (lf 10805829783) (lf 17046757502) (lf 10805829783) (lf 10805829783)) (lf 106115691323553) (lf 139103053717661) (lf 1711436585126035516)) (node (node (lf 8560118005452542083208) (lf 139650057355316) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1044953874766004360) (lf 59930430971973) (lf 3219847))) (node (node (node (lf 647185) (lf 3260743) (lf 647185) (lf 647185)) (lf 35737953558553) (lf 48933972369477) (lf 139104127590605)) (node (node (lf 1269787) (lf 3187075) (lf 1269787) (lf 1269787)) (lf 9298023808194401632412) (lf 104576584816600607743361050) (lf 16443416757)) (node (node (lf 53330676293661) (lf 14630920282) (lf 53330676293661) (lf 53330676293661)) (lf 13356277955) (lf 12913288357382577569822) (lf 9445872513899808129212)) (node (node (lf 1071961176731410598) (lf 15436562534) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 5436448837) (lf 9003074085041039229092) (lf 3293453))) (node (node (node (lf 663569) (lf 3359067) (lf 663569) (lf 663569)) (lf 106115288719541) (lf 134705007239381) (lf 16040960233)) (node (node (lf 981886983952621714) (lf 1106053) (lf 981886983952621714) (lf 981886983952621714)) (lf 106115691372703) (lf 53332555817037) (lf 141303956283609)) (node (node (lf 1026915284316102788) (lf 1523736) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 125907840311491) (lf 17114587295) (lf 141304358887615)) (node (node (lf 12550856883) (lf 136353669906516) (lf 12550856883) (lf 12550856883)) (lf 8707854109071898132676) (lf 131407143297191) (lf 3490073)))) (node (node (node (node (lf 106662426886276) (lf 3522869) (lf 106662426886276) (lf 106662426886276)) (node (lf 9002839869819446395028) (lf 139653412798566) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 16040714439) (lf 15638257833)) (node (node (lf 1243039678521868309) (lf 3539301) (lf 1243039678521868309) (lf 1243039678521868309)) (lf 1126004373065261210) (lf 122060287918230) (lf 1071986469257216176)) (node (node (lf 14832607389) (lf 11275395112) (lf 14832607389) (lf 14832607389)) (lf 35738356228129) (lf 123709890977949) (lf 16980598971)) (node (node (lf 92919941079177) (lf 138549740404776) (lf 92919941079177) (lf 92919941079177)) (lf 15637995717) (lf 123709890896033) (lf 141304358772929))) (node (node (node (lf 147339658625040) (lf 3440961) (lf 147339658625040) (lf 147339658625040)) (lf 105015642742935) (lf 185823505580115) (lf 1630370142700273738)) (node (node (lf 12282224791) (lf 3359091) (lf 12282224791) (lf 12282224791)) (lf 103916399665309) (lf 15101272277) (lf 1859763)) (node (node (lf 12819095707) (lf 11275477032) (lf 12819095707) (lf 12819095707)) (lf 106115557171361) (lf 9298167940976811278492) (lf 141304224719085)) (node (node (lf 12685025453) (lf 119858981978166) (lf 12685025453) (lf 12685025453)) (lf 1486237360290627659) (lf 195720049893444) (lf 3482023))) (node (node (node (lf 1695889) (lf 3178833) (lf 1695889) (lf 1695889)) (lf 66524279136281) (lf 46734814781461) (lf 8523735143)) (node (node (lf 102815008792731) (lf 3416479) (lf 102815008792731) (lf 102815008792731)) (lf 35738356211743) (lf 122610379350171) (lf 8121147447)) (node (node (lf 106113677910173) (lf 15302008932) (lf 106113677910173) (lf 106113677910173)) (lf 15235342531) (lf 123710025195679) (lf 69827243532351)) (node (node (lf 11879702701) (lf 116561118134336) (lf 11879702701) (lf 11879702701)) (lf 7315497029) (lf 9003074085041038983332) (lf 3244303))) (node (node (node (lf 1712273) (lf 3178845) (lf 1712273) (lf 1712273)) (lf 136902151184567) (lf 134705007206597) (lf 17248936169)) (node (node (lf 2214830101) (lf 11275378728) (lf 2214830101) (lf 2214830101)) (lf 105015911309487) (lf 68725718605909) (lf 141303956185305)) (node (node (lf 127005338443943) (lf 15033171992) (lf 127005338443943) (lf 127005338443943)) (lf 15369674949) (lf 12986944728738600517712) (lf 140204578693311)) (node (node (lf 1482805) (lf 125358956118106) (lf 1482805) (lf 1482805)) (lf 6376005711) (lf 1071984270166769830) (lf 3522845)))) (node (node (node (node (lf 1613957) (lf 3473719) (lf 1613957) (lf 1613957)) (lf 1396180759832100919) (lf 1513254010252525584) (lf 16712016101)) (node (node (lf 117110136283283) (lf 3457383) (lf 117110136283283) (lf 117110136283283)) (lf 35738221977629) (lf 1777753) (lf 1007735)) (node (node (lf 6375612447) (lf 12886007872) (lf 6375612447) (lf 6375612447)) (lf 11806208975238511067168) (lf 139103053766861) (lf 1144052860663316666)) (node (node (lf 128105521160359) (lf 105565196386356) (lf 128105521160359) (lf 128105521160359)) (lf 14564335813) (lf 9445746397716005126304) (lf 17249050849))) (node (node (node (lf 1286277) (lf 3178821) (lf 1286277) (lf 1286277)) (lf 855785096552431766) (lf 14295916691) (lf 8389501005)) (node (node (lf 31338296188949) (lf 3252619) (lf 31338296188949) (lf 31338296188949)) (lf 106115557138605) (lf 1794139) (lf 16712114405)) (node (node (lf 14966841503) (lf 12215001142) (lf 14966841503) (lf 14966841503)) (lf 141300197728417) (lf 53332690034767) (lf 141304224653501)) (node (node (lf 15906349229) (lf 136351656640566) (lf 15906349229) (lf 15906349229)) (lf 120410416439491) (lf 128108474425509) (lf 3178761))) (node (node (node (lf 1433759) (lf 3277139) (lf 1433759) (lf 1433759)) (lf 31339638497305) (lf 51132995510293) (lf 17114718439)) (node (node (lf 120409073885339) (lf 3539325) (lf 120409073885339) (lf 120409073885339)) (lf 1432179870104207390) (lf 9224371956933029675210) (lf 2039929)) (node (node (lf 864779649745649808) (lf 16644186232) (lf 864779649745649808) (lf 864779649745649808)) (lf 1613893) (lf 140202833862863) (lf 14093884496544902529086)) (node (node (lf 106114751766697) (lf 126456722931776) (lf 106114751766697) (lf 106114751766697)) (lf 14832738507) (lf 1612353544764842054) (lf 3227925))) (node (node (node (lf 14161191059) (lf 3318163) (lf 14161191059) (lf 14161191059)) (lf 136901614280873) (lf 9003002018649834406036) (lf 17248936113)) (node (node (lf 6241361941) (lf 12885991488) (lf 6241361941) (lf 6241361941)) (lf 140200551866527) (lf 53332555767885) (lf 1153058410180837560)) (node (node (lf 1035923583082487942) (lf 16912449560) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 21878128711) (lf 12986944727638820388896) (lf 1153061709118423230)) (node (node (lf 169328549208084) (lf 139652607492186) (lf 169328549208084) (lf 169328549208084)) (lf 7449731147) (lf 57731273498665) (lf 3277089)))) (node (node (node (node (lf 1630343) (lf 3277117) (lf 1630343) (lf 1630343)) (lf 1396180759832092694) (lf 1712335) (lf 136904835899561)) (node (node (lf 954862087519248516) (lf 3228009) (lf 954862087519248516) (lf 954862087519248516)) (lf 1423172670715232284) (lf 66526963769369) (lf 2056437)) (node (node (lf 6375596055) (lf 15301927012) (lf 6375596055) (lf 6375596055)) (lf 141300197744829) (lf 123709890928797) (lf 1711436586065690716)) (node (node (lf 101716705222793) (lf 125356405981236) (lf 101716705222793) (lf 101716705222793)) (lf 972891882010476680) (lf 15369789635) (lf 17249018049))) (node (node (node (lf 1679517) (lf 3342661) (lf 1679517) (lf 1679517)) (lf 31339772813353) (lf 14698569923) (lf 15906676941)) (node (node (lf 84628054252200188107210772) (lf 3449251) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 139101174472861) (lf 52232909905995) (lf 16980549845)) (node (node (lf 53328528793625) (lf 12886089792) (lf 53328528793625) (lf 53328528793625)) (lf 9445602264933595545760) (lf 69825498701855) (lf 139104664395965)) (node (node (lf 16040468655) (lf 14228602964) (lf 16040468655) (lf 16040468655)) (lf 1679437) (lf 128108474179749) (lf 3178765))) (node (node (node (lf 1187857) (lf 3473749) (lf 1187857) (lf 1187857)) (lf 66524816023593) (lf 12544200348022960848916) (lf 17114718383)) (node (node (lf 120409073868947) (lf 3441023) (lf 120409073868947) (lf 120409073868947)) (lf 106115691405487) (lf 9224362949183415074970) (lf 1693419988264484920)) (node (node (lf 125905692598437) (lf 17046839422) (lf 125905692598437) (lf 125905692598437)) (lf 13758931139) (lf 14967070879) (lf 115457101795695841518534718)) (node (node (lf 7084346957107568115856) (lf 119860995244116) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 15906513101) (lf 131407277777095) (lf 3277079))) (node (node (node (lf 14161240211) (lf 3440993) (lf 14161240211) (lf 14161240211)) (lf 1116998273120780456) (lf 14564352199) (lf 15906709681)) (node (node (lf 10537361557) (lf 15301910628) (lf 10537361557) (lf 10537361557)) (lf 9371810785588751548590) (lf 68725987057693) (lf 8523849851)) (node (node (lf 57727649128457) (lf 12483625000) (lf 57727649128457) (lf 57727649128457)) (lf 15503843527) (lf 123710025212065) (lf 17249067261)) (node (node (lf 103916265447589) (lf 138553498501216) (lf 103916265447589) (lf 103916265447589)) (lf 14027448523) (lf 1621361843598311464) (lf 3178801))))) (node (node (node (node (node (lf 1204359) (lf 3424565) (lf 1204359) (lf 1204359)) (node (lf 6936804533563976614036) (lf 139653278580836) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 14966972619) (lf 128108608659625)) (node (node (lf 46732801155093) (lf 3424613) (lf 46732801155093) (lf 46732801155093)) (lf 855787295844221082) (lf 14966907031) (lf 15638077617)) (node (node (lf 14832378013) (lf 1105937) (lf 14832378013) (lf 14832378013)) (lf 1581121) (lf 123709890978005) (lf 1007707)) (node (node (lf 10920940896786848227336) (lf 125355600674856) (lf 10920940896786848227336) (lf 10920940896786848227336)) (lf 15503843527) (lf 141302345474265) (lf 141304358969537))) (node (node (node (lf 237585) (lf 3350935) (lf 237585) (lf 237585)) (lf 105015642841255) (lf 1843409) (lf 16712016041)) (node (node (lf 100615985488019) (lf 3342701) (lf 100615985488019) (lf 100615985488019)) (lf 106115557187741) (lf 1843417) (lf 2056403)) (node (node (lf 12819112095) (lf 196625) (lf 12819112095) (lf 12819112095)) (lf 141300197744817) (lf 9298167940976811344076) (lf 141304224768237)) (node (node (lf 8560118009301034123400) (lf 12483739702) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1663051) (lf 1603340847951945796) (lf 3350935))) (node (node (node (lf 148439304486928) (lf 3342663) (lf 148439304486928) (lf 148439304486928)) (lf 66524816023607) (lf 48933972369429) (lf 139104127590573)) (node (node (lf 50029859676187) (lf 3219847) (lf 50029859676187) (lf 50029859676187)) (lf 9298010295745849426076) (lf 104576584825607806998102042) (lf 9298276040562678857908)) (node (node (lf 53330676293657) (lf 15033171985) (lf 53330676293657) (lf 53330676293657)) (lf 13624713411) (lf 15101321435) (lf 9335178535360133824700)) (node (node (lf 1450033) (lf 16644522104) (lf 1450033) (lf 1450033)) (lf 6241787981) (lf 8707908163813707907236) (lf 3326221))) (node (node (node (lf 1187977) (lf 3391835) (lf 1187977) (lf 1187977)) (lf 101717107974313) (lf 121510599237781) (lf 17248936173)) (node (node (lf 1286173) (lf 1089553) (lf 1286173) (lf 1286173)) (lf 140200686117047) (lf 68725987057755) (lf 141303956283577)) (node (node (lf 1026919682362613892) (lf 12885426200) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 125908377182403) (lf 9371954918371161129118) (lf 141304358756543)) (node (node (lf 12282388627) (lf 138552693194836) (lf 12282388627) (lf 12282388627)) (lf 1695823) (lf 1071984270166999238) (lf 3522841)))) (node (node (node (node (lf 1122437) (lf 3359031) (lf 1122437) (lf 1122437)) (node (lf 9002857884217955877012) (lf 138555109113976) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 16040845519) (lf 16712016103)) (node (node (lf 1243039680132513813) (lf 3359079) (lf 1243039680132513813) (lf 1243039680132513813)) (lf 1126003273486450842) (lf 118761350283414) (lf 1153052362329948336)) (node (node (lf 8117414157133615939732) (lf 12080701492) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 11806208975238779568176) (lf 121510733455565) (lf 17114816731)) (node (node (lf 128104447402149) (lf 139649252048936) (lf 128104447402149) (lf 128104447402149)) (lf 14564335815) (lf 9445746397716005191888) (lf 17249050873))) (node (node (node (lf 1286289) (lf 3506497) (lf 1286289) (lf 1286289)) (lf 855785096552530086) (lf 1745107) (lf 1941613)) (node (node (lf 819742003734659206) (lf 3391859) (lf 819742003734659206) (lf 819742003734659206)) (lf 139100906021045) (lf 136904298930389) (lf 1728691)) (node (node (lf 14966579355) (lf 12080021521) (lf 14966579355) (lf 14966579355)) (lf 141300197728441) (lf 9298154428528259072156) (lf 141304224719069)) (node (node (lf 15906250925) (lf 123157516910646) (lf 15906250925) (lf 15906250925)) (lf 113813212455107) (lf 195720318328900) (lf 3514795))) (node (node (node (lf 1302663) (lf 3211601) (lf 1302663) (lf 1302663)) (lf 35737953542185) (lf 51133264076869) (lf 7449927759)) (node (node (lf 120407194837147) (lf 3441021) (lf 120407194837147) (lf 120407194837147)) (lf 69823350956087) (lf 121510733439131) (lf 8523800679)) (node (node (lf 123705863954589) (lf 15435874321) (lf 123705863954589) (lf 123705863954589)) (lf 14161633475) (lf 15101321423) (lf 69826975227967)) (node (node (lf 106114751783081) (lf 119859653066816) (lf 106114751783081) (lf 106114751783081)) (lf 7315628109) (lf 1892455) (lf 3260687))) (node (node (node (lf 10134659219) (lf 3277149) (lf 10134659219) (lf 10134659219)) (lf 136901614297257) (lf 121510330671253) (lf 16040927441)) (node (node (lf 4093911069) (lf 12080685108) (lf 4093911069) (lf 4093911069)) (lf 105015911309471) (lf 51133398294557) (lf 141303956054201)) (node (node (lf 127005875314855) (lf 15301640216) (lf 127005875314855) (lf 127005875314855)) (lf 125908377247941) (lf 12986944728738600517664) (lf 140203773386943)) (node (node (lf 1387141674337476628) (lf 126458467762266) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 7449747535) (lf 1071983720075411622) (lf 3490079)))) (node (node (node (node (lf 1122439) (lf 3522871) (lf 1122439) (lf 1122439)) (lf 11437512784544570728470) (lf 14027448525) (lf 1908965)) (node (node (lf 117110136348821) (lf 3506535) (lf 117110136348821) (lf 117110136348821)) (lf 68723839311925) (lf 66526963769429) (lf 974931)) (node (node (lf 4228112411) (lf 14228185172) (lf 4228112411) (lf 4228112411)) (lf 11806208974138999439392) (lf 139103053766813) (lf 2072701)) (node (node (lf 97318121808009) (lf 116560312827956) (lf 97318121808009) (lf 97318121808009)) (lf 15638077637) (lf 9445746397715736690848) (lf 17249050817))) (node (node (node (lf 1417349) (lf 3195205) (lf 1417349) (lf 1417349)) (lf 855784546461073558) (lf 1794259) (lf 68726792429645)) (node (node (lf 48930482233365) (lf 3375481) (lf 48930482233365) (lf 48930482233365)) (lf 106115557138589) (lf 52233044189267) (lf 16712114389)) (node (node (lf 8191210140627843104918) (lf 1523729) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115288670369) (lf 69825498701915) (lf 141304224522429)) (node (node (lf 1062952877965025444) (lf 138550679928886) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 113263389532354) (lf 130307497681093) (lf 3211529))) (node (node (node (lf 1695903) (lf 3375445) (lf 1695903) (lf 1695903)) (lf 66524279119913) (lf 12544200349672429731908) (lf 16040911055)) (node (node (lf 102815008776339) (lf 3359103) (lf 102815008776339) (lf 102815008776339)) (lf 1432213955031851038) (lf 8191345281055680184474) (lf 66528440295513)) (node (node (lf 1008894837821505680) (lf 16912449553) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 55531042086981) (lf 140202833862815) (lf 14093884496544902398014)) (node (node (lf 11879686313) (lf 136352327729216) (lf 11879686313) (lf 11879686313)) (lf 15906480331) (lf 1612353545167495238) (lf 3277077))) (node (node (node (lf 10403111059) (lf 3342687) (lf 10403111059) (lf 10403111059)) (lf 136902151184553) (lf 9002984002601856041108) (lf 16040730801)) (node (node (lf 6241624093) (lf 14228168788) (lf 6241624093) (lf 6241624093)) (lf 140200551833775) (lf 68725987057749) (lf 1121530463204868280)) (node (node (lf 1035927981128999046) (lf 17046683672) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 1630403) (lf 123710025212121) (lf 1153061708313116862)) (node (node (lf 169328817643540) (lf 125359358771296) (lf 169328817643540) (lf 169328817643540)) (lf 6375989319) (lf 66527500754985) (lf 3408169)))) (node (node (node (node (lf 1122313) (lf 3309885) (lf 1122313) (lf 1122313)) (lf 105015777091763) (lf 15101206735) (lf 15638241449)) (node (node (lf 1237015) (lf 3359083) (lf 1237015) (lf 1237015)) (lf 1423205656265465884) (lf 1549291054346960920) (lf 2007267)) (node (node (lf 6375858207) (lf 15436144742) (lf 6375858207) (lf 6375858207)) (lf 106115691389105) (lf 139103322218701) (lf 1711436586065690684)) (node (node (lf 6789194545579406164104) (lf 126455917625396) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1044949476048404616) (lf 15504007363) (lf 141303956119745))) (node (node (node (lf 1679533) (lf 3162439) (lf 1679533) (lf 1679533)) (lf 31339772813337) (lf 14698569875) (lf 15906676909)) (node (node (lf 84628054252196339615170568) (lf 3473785) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 139100905971885) (lf 104576584825608357357961290) (lf 16980549813)) (node (node (lf 53330676293663) (lf 14227767313) (lf 53330676293663) (lf 53330676293663)) (lf 9445602264933595480224) (lf 69825364451407) (lf 9445872513900345131228)) (node (node (lf 12819226791) (lf 14631256154) (lf 12819226791) (lf 12819226791)) (lf 5436448843) (lf 134706081079461) (lf 3195149))) (node (node (node (lf 139273) (lf 3490133) (lf 139273) (lf 139273)) (lf 66524816023577) (lf 12544200349672429617172) (lf 140203773452495)) (node (node (lf 837756402579759250) (lf 3473791) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115691405471) (lf 9224371956382669815962) (lf 1693419988264353848)) (node (node (lf 125906229469349) (lf 11274616856) (lf 125906229469349) (lf 125906229469349)) (lf 14295802051) (lf 140202699612367) (lf 141304358985967)) (node (node (lf 12282405043) (lf 123159530176596) (lf 12282405043) (lf 12282405043)) (lf 14832738501) (lf 131407277777063) (lf 3375385))) (node (node (node (lf 7748434236364146507923) (lf 3490145) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1116998273120764072) (lf 14967054535) (lf 17248919761)) (node (node (lf 12684861595) (lf 15436128358) (lf 12684861595) (lf 12684861595)) (lf 9371810785588751548574) (lf 68725718556749) (lf 1024123)) (node (node (lf 1333096279248805896) (lf 105564391079976) (lf 1333096279248805896) (lf 1333096279248805896)) (lf 1892551) (lf 141302345490649) (lf 141304359002337)) (node (node (lf 103916265447573) (lf 139653010145376) (lf 103916265447573) (lf 103916265447573)) (lf 14027448519) (lf 1621361843598295080) (lf 3211569))))) (node (node (node (node (node (lf 1597575) (lf 3473717) (lf 1597575) (lf 1597575)) (node (lf 9002857885867424759972) (lf 136354877866086) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 16040714443) (lf 16712016103)) (node (node (lf 46732801187861) (lf 3457381) (lf 46732801187861) (lf 46732801187861)) (lf 1126004373065261234) (lf 122060287918278) (lf 1153052362330144976)) (node (node (lf 12684861589) (lf 1187975) (lf 12684861589) (lf 12684861589)) (lf 35738356260913) (lf 123709890977997) (lf 17114833147)) (node (node (lf 97318121824421) (lf 126455112319016) (lf 97318121824421) (lf 97318121824421)) (lf 14027382981) (lf 123709890961569) (lf 17249067233))) (node (node (node (lf 630801) (lf 3375425) (lf 630801) (lf 630801)) (lf 105015642841239) (lf 1728595) (lf 7449976907)) (node (node (lf 10671546515) (lf 3285391) (lf 10671546515) (lf 10671546515)) (lf 139101174472891) (lf 16711950553) (lf 2056371)) (node (node (lf 14966595743) (lf 1187864) (lf 14966595743) (lf 14966595743)) (lf 141300197744801) (lf 8265136760400524181660) (lf 141304224768221)) (node (node (lf 8560118009301034107016) (lf 105565330604086) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 6107537483) (lf 195720318353509) (lf 3416479))) (node (node (node (lf 1302673) (lf 3162443) (lf 1302673) (lf 1302673)) (lf 31339772715033) (lf 51132995625029) (lf 1135037413527748780)) (node (node (lf 155033153011739) (lf 3375485) (lf 155033153011739) (lf 155033153011739)) (lf 9298023808193998979228) (lf 122610379350227) (lf 8523817079)) (node (node (lf 87045020344130017658339344) (lf 15033573472) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 15235326147) (lf 123710025195727) (lf 9445872510601273245884)) (node (node (lf 167129056083984) (lf 16912957564) (lf 167129056083984) (lf 167129056083984)) (lf 7315529805) (lf 9003056068993060733092) (lf 3162383))) (node (node (node (lf 1319057) (lf 3440987) (lf 1319057) (lf 1319057)) (lf 136901614297269) (lf 134704738771141) (lf 16040960209)) (node (node (lf 1946378261) (lf 1187973) (lf 1946378261) (lf 1946378261)) (lf 140200686117039) (lf 53332555816989) (lf 136905641238745)) (node (node (lf 1026919682631049348) (lf 14227767320) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 14295867589) (lf 1843297) (lf 140204578824415)) (node (node (lf 12550824083) (lf 139652204838996) (lf 12550824083) (lf 12550824083)) (lf 5436465227) (lf 1071984270166999206) (lf 3195163)))) (node (node (node (node (lf 1220741) (lf 3408183) (lf 1220741) (lf 1220741)) (node (lf 9002857885867424645268) (lf 139654620758136) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 8781650092566125297862) (lf 136904835915945)) (node (node (lf 99516339626131) (lf 3408231) (lf 99516339626131) (lf 99516339626131)) (lf 1126004372998078618) (lf 122060287819926) (lf 1153052362061512880)) (node (node (lf 1302559) (lf 12214919222) (lf 1302559) (lf 1302559)) (lf 11806208975238779568160) (lf 139103053766869) (lf 17114816699)) (node (node (lf 101716705222823) (lf 100067638165556) (lf 101716705222823) (lf 101716705222823)) (lf 14027382921) (lf 8302034753247350751392) (lf 141304224751841))) (node (node (node (lf 1417361) (lf 3522881) (lf 1417361) (lf 1417361)) (lf 855785096552530070) (lf 14698586323) (lf 8389501029)) (node (node (lf 18143619768341) (lf 3424627) (lf 18143619768341) (lf 18143619768341)) (lf 139100906021037) (lf 16711885013) (lf 1126034062429536434)) (node (node (lf 12819095703) (lf 12080783412) (lf 12819095703) (lf 12819095703)) (lf 106115557105825) (lf 9298167940976408625308) (lf 141304224719037)) (node (node (lf 12684992677) (lf 125356540198966) (lf 12684992677) (lf 12684992677)) (lf 120410416455883) (lf 130307766132963) (lf 3547567))) (node (node (node (lf 1433735) (lf 3260753) (lf 1433735) (lf 1433735)) (lf 35737953542169) (lf 51133264076821) (lf 8523735119)) (node (node (lf 102814874558611) (lf 3473789) (lf 102814874558611) (lf 102814874558611)) (lf 69823350956063) (lf 122610245001371) (lf 8523800631)) (node (node (lf 123708011454623) (lf 15436226662) (lf 123708011454623) (lf 123708011454623)) (lf 15235375299) (lf 17114603743) (lf 69826438225983)) (node (node (lf 11879702697) (lf 123158187999296) (lf 11879702697) (lf 11879702697)) (lf 14027432139) (lf 13208400242012188368966) (lf 3293455))) (node (node (node (lf 10403094675) (lf 3162463) (lf 10403094675) (lf 10403094675)) (lf 106115288703145) (lf 9003002018649834406084) (lf 16040927409)) (node (node (lf 6241394717) (lf 12214902838) (lf 6241394717) (lf 6241394717)) (lf 140200551866551) (lf 68725718605901) (lf 1153058410180968664)) (node (node (lf 127005875364007) (lf 15435874328) (lf 127005875364007) (lf 127005875364007)) (lf 8412670172895966150788) (lf 12986944728738600452128) (lf 1153061709118554334)) (node (node (lf 169328817668149) (lf 136354072559706) (lf 169328817668149) (lf 169328817668149)) (lf 5302214727) (lf 1908841) (lf 3522847)))) (node (node (node (node (lf 1237127) (lf 3211577) (lf 1237127) (lf 1237127)) (lf 1396180759429439510) (lf 14027448525) (lf 15638241449)) (node (node (lf 810733704834072708) (lf 3539303) (lf 810733704834072708) (lf 810733704834072708)) (lf 68723839311901) (lf 53332287332377) (lf 1007699)) (node (node (lf 6375596059) (lf 14630838362) (lf 6375596059) (lf 6375596059)) (lf 106115691421881) (lf 123709890928845) (lf 68727732019261)) (node (node (lf 101716168319113) (lf 119858847760436) (lf 101716168319113) (lf 101716168319113)) (lf 15638143173) (lf 9445746396616225063072) (lf 141304224555201))) (node (node (node (lf 1679493) (lf 3227973) (lf 1679493) (lf 1679493)) (lf 1515577) (lf 1728707) (lf 1639378441399468108)) (node (node (lf 84626873552489231146975240) (lf 3408249) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 139101174472885) (lf 52233044189259) (lf 16712114357)) (node (node (lf 1318945) (lf 1523857) (lf 1318945) (lf 1318945)) (lf 7121298999747529801888) (lf 53332690034719) (lf 139104664527069)) (node (node (lf 11879702695) (lf 139650191573046) (lf 11879702695) (lf 11879702695)) (lf 119860593524939) (lf 125909316706469) (lf 3227913))) (node (node (node (lf 1695919) (lf 3391829) (lf 1695919) (lf 1695919)) (lf 66524279119897) (lf 12544200349672429731860) (lf 16040911023)) (node (node (lf 120407194820755) (lf 3383707) (lf 120407194820755) (lf 120407194820755)) (lf 1432213954964668446) (lf 9224371956933029675162) (lf 66527500640313)) (node (node (lf 1008911880453062800) (lf 16912621692) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 178126521466949) (lf 14967070927) (lf 14093884496544365527102)) (node (node (lf 12953460909) (lf 138551351017536) (lf 12953460909) (lf 12953460909)) (lf 14027432133) (lf 128108608643271) (lf 3162391))) (node (node (node (lf 12013723795) (lf 3375457) (lf 12013723795) (lf 12013723795)) (lf 864792845495992488) (lf 9003002017000365523092) (lf 17248919785)) (node (node (lf 85837127663781805736280084) (lf 14630821978) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 140200551833759) (lf 53332555767837) (lf 1153058409375531192)) (node (node (lf 1035927981531652230) (lf 98967321215016) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 15503777987) (lf 123710025212113) (lf 1148555359906676926)) (node (node (lf 1387141674337476628) (lf 126458870415456) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 7449731143) (lf 66527500738601) (lf 3424553)))) (node (node (node (node (lf 145137145610249) (lf 3162431) (lf 145137145610249) (lf 145137145610249)) (lf 105015777091751) (lf 15101206733) (lf 2040041)) (node (node (lf 30238650343447) (lf 3391851) (lf 30238650343447) (lf 30238650343447)) (lf 1423205656064065564) (lf 15101272277) (lf 2007251)) (node (node (lf 86441664369572614550798358) (lf 16644104312) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 106115691389089) (lf 139103322218653) (lf 1711436586065559612)) (node (node (lf 8560118009301034123428) (lf 136351522422836) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1044953874094915720) (lf 126459139875010) (lf 17248821441))) (node (node (node (lf 918828892453732484) (lf 3211591) (lf 918828892453732484) (lf 918828892453732484)) (lf 66524279136309) (lf 1744981) (lf 16980484301)) (node (node (lf 84628054252200188107210760) (lf 3506553) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 139100905971869) (lf 104576584825608357357961242) (lf 16443547861)) (node (node (lf 35736342732825) (lf 14228267092) (lf 35736342732825) (lf 35736342732825)) (lf 9445602264933327044768) (lf 69825364451359) (lf 9445872513900345131196)) (node (node (lf 16040452263) (lf 15033909344) (lf 16040452263) (lf 16040452263)) (lf 5167996997) (lf 130307497435301) (lf 3244301))) (node (node (node (lf 270353) (lf 3539285) (lf 270353) (lf 270353)) (lf 66524279021593) (lf 119311307530437) (lf 140203773452463)) (node (node (lf 981871590655615122) (lf 3506559) (lf 981871590655615122) (lf 981871590655615122)) (lf 140200686117051) (lf 1810525) (lf 13872496543862660726840)) (node (node (lf 125906229502117) (lf 12080021528) (lf 125906229502117) (lf 125906229502117)) (lf 15369543875) (lf 140202699612319) (lf 141304358985951)) (node (node (lf 12550840499) (lf 125358553464916) (lf 12550840499) (lf 12550840499)) (lf 15906480325) (lf 131407143526599) (lf 3408153))) (node (node (node (lf 1220629) (lf 3514795) (lf 1220629) (lf 1220629)) (lf 105016045559963) (lf 14967054487) (lf 15906513073)) (node (node (lf 14832345243) (lf 16644087928) (lf 14832345243) (lf 14832345243)) (lf 9371810785588751483038) (lf 68725718556701) (lf 8389615707)) (node (node (lf 1333122668064800809) (lf 116559507521576) (lf 1333122668064800809) (lf 1333122668064800809)) (lf 13893165251) (lf 123710025179297) (lf 141304359002305)) (node (node (lf 134702859493557) (lf 126459138850916) (lf 134702859493557) (lf 134702859493557)) (lf 14966989007) (lf 15638257893) (lf 3309873))))))
set_option maxRecDepth 524288 in
private def p2458323 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x29525e0c4a313cd2efe3838709141e14d44f74bbd89160e342484bbb824604bc19e4a558a2a29525dcc40707f61a3a390c721118e1ec444e88ab0c5612ec34c4bb78cb22ed620d868e97670b94383877297630adc1044baf86f617925d6c6530bc92eae2a6858c950f195c5434ba98c12179a522c10507c229125d3c1d906712e961af85c6974729cc36c4ba18e062e325cfc69103761a1a5cec8db16721b625cdc54d06f2123a5ccc6550bc92e5e31685c0972b2b3c45b4b93835e00fa5c8c71b171f2b1c4634b8d8d9e0b343aa4b8b95262202410c04505a61f34453882096a30fac5a84b2584de2c92572c26f15c921be461886e9713077c150820690eb09bc0ec83368fa321d43d2c0450f4a1f425a4c43516912e1e42b88cb10f12e1636686510ea12e0e13386f49703036c1474b7f8c7600fa5bec2b70e811fde45d87f696f72b1c44041f783ee2dc438f4b798c7e1a425bbc63b0d212dd631f8a4496e70b945784b71945620125b7ca2b10b12c8616c8b2096db05b42f34b2d83c60bbc5964b6b8ac22da632e876e96cf16645b2c37d0bc92d8e3a88b61958e21da5afcb4d0fbd2d760de805896b71ea443d4b598c0e1bba5abc3710b9d2d5613386b70de52d4e29c857116a30fb43a84b4f8d6e09c43794b4d9196200a5a5c4a509152d262a2848a968f232c4414b4590fe1f8a5a1c61f0ddd2d0632585d4967f145c59ec36708dd2cee40688d7104d2ce63d488b8966f22e445d882a966b18945664b338d961b72598c75507f21d4a597c56100b12cb63878288965723143f34b2983c60a9c1444b2795921d52592c1d9067d2c8e15682889643078c1174b1f94d2174a58ec41d0d192c6e0ee8267045d1fe63d587f896331a6440088d711552c5e1b0846e962b191401f4b1384ea1bc2588c6530ee12c3e1c18490961b148439e4b0b8e3e2c2645b8b0791962322582c7a711921c7a581c4a70f3a1bba580cac710012bfe35a84a30de92bf625186f295f712a43774af99492200257bc70909ad2bd629a875495e714c42454af183ba098c1174aef884a1652576c42d093e153c2454aeb8f120cfa55dcabb0ff12ba62ad849095cf0574360820695cb07641a04ae38f5e202a570c1d903492b7e15c803e95bb2b2436e4adb916e2b66465880303e52b5e0ee826504611eb63d6885c95ab0dc4246485b910e22a442d4ad383e62b4642e887f10112b3e4658856959b1adc13986f4959729744034ac9916a2b1e46b88d4958b173c561ca9311692b062ac8490957f139438f4abd917a1b8255dc8a911792ae60f2800a956f09ac3784ab58ca617aa559c26b0de52ac61be8aa2955f0dc45514aad895e1bba555c2710f361bc2554c37d0bd12a9e3e5884191662102552c26315392a8e21684a109192a86329868e953f1e2c252854f0b2929c65388802953b0adc1a04a9b83ba099c1184a998f321bba54bc37d0c1a12a42f486a909192a5611d81f30ba62004549c8d711192a461ee803e951f1c142148698951b10b4251848a9517235446d87b10f522004413881103e20c3c05782149067211c46188329513171c2e183df0c7a00fa523c40b148d2a1e32a8058950b1adc3574a838d8e1d4a540c62f0c5529ee3178a350c56296646388d71139291e0e0805894831e043b74281928e246447c86f90e0a1c044f489fd14b229ec540828101b629042698777148e29f2520c70513d2246447c8a5685031be45208281051929065408a7b14b21c044fe86fd13f61c144f486f9128e246447c82b1055e00fc52084d9075e29f43bb4a41950229ec38089fd0df209fc3bb42819502296438289e90df20a045204a818e0a27a4380855913f929ee38089fd0e0a27a42ac8a7a94ff1a841434a7b94b21c044fe86fd13f61c144f486f9128e246453d876314fa101c26984d90d3e09fc3a042818d5a0a0426b4a7b8e0227f437e89fb0df229e2520ca590dfa27ec38289e90df21a8435687451482135a52cc70113fa1bf44fd870513d21be44a3891911f2144c28a803f055e296453e8a7f14f61dca53fc4cb051529f617982f100b129ee37e89fb0e021dec4fe4a5994b2079c48c88f900161ab438289e90dfa27ec38089fd0df215741d984dd050629e63bd877294b31bf44fd870513d2144c4a388f90a2a00fc15786f9050e1c144f489470e0227f448c82f305e2016452c86fd13f61c044fe86f914ef1dec53ac6590edd29ce4418a71919622da537c96b010a2662536c2130ba229ae4098a699152224a533c2f314cb158c3bb4a6380fe07ca530c10b0511297e06d84d694bb1eac4434a5b8926121a52cc55f0aba016252bc43d0876002a52ac513007d294e0f3800a94a31f243d1c02b0f461ef2527c8b70f4e200c0f74a4d8426292e45a8a4991ae2032523c3b300152906069894711f229041ea8a458c8200fa521c8b50f6222342e84a418e0227f451fc55909a528f606d800a94771aec3a24a3983be0a841444a378d56287a51ac2950e3928ce1be848694630ecc1a84a2f8f920112516c0c300fe01f2515c7a9119928a64558a2791ae22d2512c3710ba5288e21b8439001528861be8a1f82da17a250ec09308e9285e50b8a14943309444d34a17942e28640ae8a1b934e096c4bc4a19942e0924122815d12f9285e11b8207142b284c4d38251131d284e11f82451325) (ReplayFast.packedGroup 6 0xed42694c61833a080c249804b006200b4473862d0c5e255c3d5895b18c21e343ca879312a624ec4a386c704ba051436e88b90f5221ec648874509be1194293856d013210d4298800900de324e1da84dc99231c2c49b4c6184060674316862f12ae1eac035806900960124018802d11ce3184346873f0e8e1984352870908ca176c29380990aea01b424847ab8e0e1dec39f419d8f5618bc4ab8c5b033931d6383877b0e7906763d584a912a60a4403f85a1092600bc473892f04ae07b40b388030f4e22dc0ce86e0910f1c1c39e419d8bde17c462a894f033a24ea3d5c4a912a60a4403f8493005a239c63a892f0136095c23481ed100e1eac44385a70bee17c4640c92b18a2253a63ac291040207f464885a7110622143d387a9116e233463a82b71276097464086de992301a403285ef0bee069c495419d99020672647c59f0d5d3236470882f861e1ebe3d7882e9917192c2e74c898e1e1dc2515ca2b1109321e13381dd040d3216034806504da069a641c6c90be21b620cecc830dbe08dc122825b033a24ca641c06900ca17bc2fb892b034e08dc36e4c818b421b1c364895b129e31fc37085ef189531fe36589330d92253c11b825b033b24ac034806502da067263ec2c918f730f419e4c7984c60d0263bc1dd126531d64ab8c738dfa31ba638c4df06a611da637c62f0e3931b6525821498d707840054c698c620d542d24c67805a239c103820f03c20262632c6070f1a1bc2631c8d70fb93186035806918bf18b43484c5d9896253a62dc2ad126d31660ef893698af1c2c1434c5580d601a4316862f0d221e544ab4c53827e020405d4c5180d601943088c46989f051418a4c4d828629465288044989701ac0348031005e194c55086470d15289e380864b059a2a0a397c273034d1cae36486de8407124c10186b10d7a1ae44a9892f1296289c49d82510e5e1cac4a786c90be21b7c45a88b70f621e9c44688831896256c2f886c900d601a42d3862d0ef631143464c4b8926080c35e892f0d62254c513893b04a21ae44a5872f0e56253c2f886c90dbe30fe45a87b1111a305632585d08e571af449786b112a6094435c894b187e17bc2fb892b1542256c3638c150d62254c550895b0e021a8434e869b00d601a446a8c4b0e561a2c3248a83059a28844994c4b91aa1c0403580690d1e192454182c918992a8603580690ef62a8261fc6b912961af449786b112a601ac0348c4b0d8e256c61f88b70f4e220c2d3862d0c121dec3484c3f8d7a24bc3588c3f12a5312e12886df116e1e9c4418c4a989b0a1c49b4c4b80d601942d5835318931824623c37d0739311632485d09887138422a472f84061ac44a986bd125e289c49d82510522124c39787391866293c61f4c418c22179261fc2510dc1289e1018a27187b0a9c49b4c3b949e1b7a61bc7bb005530ce03580690bde1a42513ca270405309604281f2944f124c6198c370d72252c35e892f0d62254c6128a27187530de3808c36984b01a40328c250bde17dc2f8892b129e2f9c499823f166530ee0348067187630f43ca8340987b1924035806906422fec4ad864b129e18243474c3b91aa0b244a98a83186f2fec4ad4c3380d2019c60dc7950679306629885351835080e10185bd894224fa101c4a5128e255c37e849300d601a4032804b009213d410186b30d82254c4978c37127630cc4ad86c71832309436e85ef046e08fc12a89331256069c5f385bd187319843454c198d66254c37e86a10d3601ac03488b5116e1ec43d388d511921c6c38f862d052224dc30a868b0c92306261bc29504a207dc61ac085124d30ce4ab84a5128e13d410186b312a61b0449786fd0d421a6c4938257010a07dc148893705be0a1a618c8cd185f1ea4616c80503e130ae16f833c98530694613c16d1265309635086e10db2094411f82550d8e1b2449d89331256256c4a782e5184705b45f042038406308625489529803021422b420392ae252c3178031005e191c252894709ea10fc37e806b00d2019c03286d30d8a1c6c46388c9119a1ec43d387a911aa22dc4428c210bde30042fb85f11256253c34586490ca6256c3d08a8304de0b240d3820310e930864a5849300d6019436c86e10b4a1b241a9894f06fa0e74493861104be24aa60fc29503e1307612b86dc9837134c4a14c199506305e1648286982b1ec445a86dc98271b7c608c8b7181f1e9c44185a6981b0b24148833c981718bc2d34c098db2301e45a8c058f62300e455869897ff2ffc45f4c018bde2f360348bcc97ff1eb422b4bfd85ca0cfa5fdc2df126d2fe614a871e97ef02140f84bf59596169a5f9c08504a607ca5f8c6a30c122a1c2f248479186211a5f7c34507a20dba5f6c42f09ad2c3635d879517d62b7c31f8b0c97d71aec3a0873f0a462dd25bbc42316ed2fa603b80ac97cf09a45f2c16d03492b7e15d8ade97c70f6c1eb85c097c309a41164bdb97b62f7e28e86430e792f6e58a8bda97bb054428f859097b71cf439f851f15bd2e661c28b9897b30f8401f851f0c8d2f5e21b838317aa179424886570caa02ac02c4bd5870617942f4865702e12f4e1ee836e97a3195c3474bcf80ce01ac4a384a70b292f36017803100d6191c3484bc79786190c3228bc6979716642e34bc99786190431f8bc794aa00fc5e2c2bb0e812f0e39e873f0572)) (q (ReplayFast.packedGroup 6 0x2d0a6abca93118d3556023890700da02b26a9c71f1aa3234c57181ee9a77346c5508d330a62137c02580470af2159426584c91a7635444a948118f5220441094d5192ae1e6c499895b0df60124023893b06022e3446a87b1118e1c7c1488295125e24dc6a7c1df051134ee550804b008e15e42b284c90996251c69986d30f4234ec190832d051624da6a3c36b129534ee68d89331a122a8469989571a72256c29884df1a7634f66a186dc9a771bec0348067116a22dc3d887a711aa23243aa871f05920a4419b4d1b9542256c69989570df634e429884df00d2019c69d89531a3608dc664893b1a9e15e46a389471a7a08444ab86fb00b6231c46487b10f4e235443c87550ad615b45a881111041353e37d806900ce0cfc1a082c905221d546a6cb8f0e3d346e68d8aa11a66255c69d895312b61bec69c853109be01ac03486dd0db617bc6a38d4b8d221a3c31686490e3635265c787509a8f34ec4a985791a8b251c6a1c49b124d346e5508d3312ae256c37d8d390a62137c03580690096011c45a88b70f621e9c46a88c90ea21d5438f871b0c920b24148862d0d1a15e42b284cb0992346c49b4d4180d601942f783a29a77309c35a84a31a7634fe30f86f49a7b1c7c1488cc399860cda69dcc2709461ad4550895b1a66255c37d8d390a62137c0258047005e00b4135826712760b1c49782950e3e231c46687b10f52235444287510eaa1924164893703c634ec3cc8565099613241444d3b80d601a437785ef0d1a184c31685a7129534e65508d1912b534de2b6871f1a6b2c1c43c4d33984e012c023850f0a321592698c3830015345e36586d11a2d34be19e893a9a5b0b241094ad5813a2b52695c0c3097d34a60f18286994b0dc46524cd580fe3352693c80d111a084c2e882c91a4b19243b84cd783be0a1a5fdca430db52a8601680310a9e15642958cd712a62fec364894f0c122a825fdc54f19ae254c4a3853109be2fec49d89271983126c6604d2386e20e82690cc110db5335e01680310a9e1564295877b184e1aec2518b4299ab0d4c23a4c7b999a1aba5fdc0310ab200b42a7852b0ef61c1c5fd8559005a00c42a7852b0ef601a4033876d18f5309e018802d184e153c2ac8526984f335449f8531006200b466b89470a4e13246134d1f892a1b6268ec9371266346e0f18288984f256c68c8435184d346636386cd1a2f341c4a94c2792b61c0461387510c92192c4a786091a2b01ac034868f0e621a2a689c06b00d21e34303868e984f23543d888b5184e254c688c6b11a171e3463bc61f15f5309e0348065092a1b6436e85ef046e31dc4a585f10bee253c49581a51a16309a63bc06b00d2012c02486b90c721a4434587950cc224ec2cc8251048a1abc63b892e9a1f18b42d24d0d86fa253a553caa70089342e36e8d098496249a683c94f1a0b01ac0328d0386fa183425483a09a0312a437a4cb7892e32da67fc5ef0ba1335e66a85750af2335c4a98cfd8d622d0a67dc21319f3236c67bc8bb102133d630c894a99e71d5c678c5d119df236c676c8bb112133a646f87ad08a9335e26f893f12b615144a184290e06335c4978ce9124d33ae0f984510b5533a63638499010a115c673cc0510a932d665a845699cb12640428bff0dbd338e12b892699af15144a1893f0af2335426f8c9119ad336e03480670092011c55283030679335e4ad87030a62335c66d893299c31b7c455c8b50f6222ac5474cdb99c21b1c298806900ce336c3d888d5171a1d5449d82c9056e0cf266dc8b519b533860348067046e091454e893a99af1b1c2148aa51276335c3d888b519bf249c66ec49904ba1b7266dc6dd0932249a66bc6c70e06218c46a84bf0eaa030c1648cd699b300b447380a901312a9603480671549335e0ee8b23126d3356018802d0a5e15142964cd3805e239c0b04cd19266333e0f18936999b00242cf4bfb97f61dc242bc8570f4e21e42b64ccb920e239c2ce800a999309744934cc78d1e1a443298639129e33162f8894a99870b6449b4cc184ba051436e856d16b72d6c45c4cbf85221c7a65ec94b19770d4c2d54cb990ee15b265bc1450ad932d642b87a7116e1b72659c209125d32c6023802d195f01ec06f4cad8d621bcc18b8049008e0ab45aa82f8995731643574ca98c921a2a653c29103dd329632485ce994701a4032826d17c93286345868f0f1a191a64fc50f09a532765bd85a6992f169c640cc0511013186330868c98bb09b4118419d833a249a610c6950db12e8e46b88008f770a443a2419d892606746308c810f76308244ec2730de11eee4ab8031005e16843238c5d12b61b1c3dd88479746169a3ddc6c70dfa01ac034805b0bde17dc2f8892b129e1a2c3248c290dba22d445b87b10f4e227446a888311922a043a885ad18de1c6c1df84b707e203d401583ab108e1eea614c06900ca08dc1258c2898bb168464b85ef0be2317264bc06900ce169c44187a7116e1b6437086cb046e0974499893b05ca0cda640cc810ef6325a64dcc110dc1325e0ce8c8104061c1c01688e7192e1d02514c5f10d3228a43954c819902308264cc7090a121d0264bc465013602640f0806f051a24da640c95b092601a403286c71902220c3d388b719061b7436c894f04ba092c12f85ef127624cc5f3892a990331842d385ad0bee17c41a98c80992b) (ReplayFast.packedGroup 6 0x253c329877705ca24ec66486e11b9b124c6d04dcb9a861b626e4c7270e1a10d43578aa10092011c32985ff0eee1dbc2f387890f4e089417c4dc78e021d4a6e2c2a7050d36be1648933059a24dc49d82a71b5d370e3578a531926011c016807901b93706042845c9b7f239c483800a9573239c4838ab89b7b011c01681e303ca03726ddc5991b6d36e60048383015a12426dbc1dd0d821aba698c8e7120e34c26dac8e7120e1b0463586ae9b67232c6c84db1813a085a6d7c047120e36b60568be91b5301d41444d8d8d5e0d2c0054d7f815a35ce004807519251c9e550806b00ce00b40188d730e4e149c6c2852c8e4f35cc5508da10e4d343602287c90fcf23143f380c6985b1dec3298d8891231c0c6164727929e1c9c4484cb18e0a28f2616c6d917472b243a847279746254c3648d7f129617c46868519128e35cc4a18aa10e6a1c9c3bd879512b624ec29a89430e0632c46648c039b1a1d52448cba312a6253c6bf894b0be2343428c89471ae6250c550889112b636243248c2c947b28f46014c2d9746254c3648d7f129617c46868d73154230b445e88a9112636a2616cc2d0db5224636487030a6a192c3a888db117622446d4c5cf1b3f0dc46be4cff917222ec46d8cad8c961d425d1cd0d0d7635cc550802f005a367c67f895b0e0e1dcc37986ef1b1208dc2f786530cc6253c39f8291062e32b4160892f05de24cc36881ef1746349a67fcd0d0a32251c4a185350e061d246cf86bb1ae636a45ac894f0d9a1d4446d88bb112233fc6d5c0490096198468a4da98c92344c6d3c64b129d31f6034806718f9367e3c68d0d9ae62a840358067005a00c429585951a1a36563cf8799127633244a94d0d954201ac6b98067005a00c429585950f32254c68685ef00d635cc6bf894b00ca17c46c54d0d954201ac6b98067005a00c429585951286255c37f84df085a365435a86c3090e254c4978d9f0d9234326cacaa100d635cc033802d006214ac2ca8d951b2d36964668da3917622142d34d95954201ac6b98067005a00c429585951afe252c4ab84df1b461b1c6ca4da392861bfc36d8d9b916e232c4648d938c5e1c6a6bfcd731afe00b4018852b0a5a250c4ab86ff1b262a8403580670b2a137c6cd89531b1e368c4978ce31b3f1b6c45b88cb1192367a6d1c42d00d61afc03288e7120e0dac1cd847506ea024c0054da1885a28ca6cfcbf91b3b1e7c49d4d9b80d6019c3cc85949b3319243a94d93954201ac03385951b26256c3638d978f32254a6c9caa100d6019c2ca86bf1b2536564ad8d938f4e24da6c3c6191b0d3646464871a9b1f17bc6c34d1d85920b3468e4d7f9afe185468a4d8d95921b6a6c5cd0d074132c61648047005a0b34499893703c60a2406f8cb100ea122a6c4c7070edd361e1b5806b00ca0e8a5cac6d9172a11526c2c7930b29360e31c806b00d21e346c0c6130d2135fe31c86b900d601a401680311afe16642ff85c10d221e4c1b585269aff18e403580690092012c330877b1af135f621684869ae712946b94d7b8b32057430285c69af3185434847cb8f960112456c8cb115a2a3a6bbc0e7018d35d62ff85c0954b09741258257127624cc552892e9ae700b401884a10a4d35c631c87aa998f01ac03485ef198d34f65b0856c998b33e410a4b5b828a15b45ad86e0985b34246648933176624ea614c25f185224aa5d9c77f176528f646b88b50dbd21f610a8a4b0db91ea643f887c8f4f00c401687a70f0e14aa3d3c78712ae1ea4177893305be24ec164870f09be00c401689470a5e10bc51e86af03be24bc14a82390dfa1c7c46487a710520c3c0a28926947b00b4018852f085e1ea4177893305be24ec3b1870f154201ac0328a4112a61b2c1228a3d0dba1b6c24985ef090e0df41d1894f06d6331251ec9570d561c3c26f890711ce22dc3d388c90dfa1c6c38f862f0522252c2cd8a3d05191ec600480db19251ea63c087b1006200b44a9877b0f121e1c4ab852b0a5e10bc49d870f1542137c37e828703c6077c3bb8933125e284c5fc8295119a34f43d4807f185935be104820d02ba09ea6b6c37706a135ae04e82149ad317042ed83508f6300bc01687350f62077c6b447b18e6a00bc01687b11ad31e2416347b18f0e1ec252bc90711ce295a3d8c7810f6224cc01680310e6a14bc295842f054224ec4ab82911542011c48389531ad2119404980ad091535a6122842f0e1e2a8426f87771a7b1b2c329894f0dfa1c7c46487a7116e2ccc36d84930be2351c23a47b18e6a251c4ab82910e1e2a8426f87770c921e044a9866b0ca6253c36486fd0e3e231c46487b10f4e223445b8d69046e34f26b4c94f0d9201a40328049120e08b42e881730be2069c0ae894a9acf078c177870f050d35966a88d1a9ac7109c3574d618f5220140f74d5f8f62203410b4d5d8f0a01a403382e504d60cfa6adc92b17ce253a6a5c6fd12ad34ee37e8bf89a7322dc3d388c91a671bf438d4d1b8dfa1c7a582c8b70dfa2c12613c1e3051d2bf63d388ad0d312a866138d3b1ab62a844a986b515f92a8669d8d1b126634e45508d3312ae256c29884df1a12352a6adcd3b1a722a84699895712b6309c29884df046e35644a98d4b8df601ac0348d4b0bde1b6c45a88b70f621e9c46a88c90ea21c6c324862d0d19352e37d806b00d2352a6acc4a30d6a))) (q (q (ReplayFast.packedGroup 6 0x23f40054dd5959607ba6e9c3450769373625789ee9717173c5c585a49b93003c0838b749b87003c0098476963f2c7c45e4dbd8826212c6d9c8c30f8e011242dc45510b616aa6d7c2ef046936ae46588c91b0f1bf46c94d7f8c5a31ae37d871a920f239c4838c6a9a6312bc6c348599176216267ec6fb1b6522360f186ae910b22ec44242298452254c254888c98c72b644474bcf86920ed2446cbcf0452254c446877919f922363938435154208a44a9848706e2122c04e8bcf0a1e24fc28489470d621c244ad8d310152249c24b8d7f0d5e332c6d5894f0de61bbc5aa86cd0c9608dc13585ef125e173c49d8085111a051463180ba9b5708a44a9878d179d1f8645d87e09aff36f455c834909b934c65508727086a2f3c2458709008e241c02580311afd2f3e5e7822912a600b401884a3094e14ba66cc2cd10f92f3e3938aa1086a122c5e78047120e02b421a804b006224dc38887b090fb2fe411c887c979f255c11489530e4e10d455084df1a62159c28284a7179e24fc24584870f061e740548cd9124e256c49d86fb1b5e1adc6d5892e9b5f24ec4ab802f005a36bc497826703ba082410586f505861c443578ccb069616cc2cf4daf8df636ae14a80851b43093c6188bf89a6308a44a98727086a2a8401688e70062137c29784a30d6a2a3424380a9186634c44ad8da1012e11d41a18dbe9b431c9c3868435154208a44a98487008e00b4025803116aa07743d386af01ba0d2c6494d3192ae1bec251893b0d6a10d46988d3f129e1ad401688e704ce09b4497809712562fe423a88cd06a622ec6c388851296330e2f985aa98671ad4251858584d61e6c3794229954200b40188dc912b61b1c1148c330b0a1b64661852f1ba234be4a78cdf89423682661caa100d6019c6e787270a0a24fc6e4895b0d8e1e7c40accdf127516162c288151b92256c4ab84df0df622dc46588c90e3e0a4411b806900ce3324661893a8b0b30cc6e4895b0d8e161436e4c338e4e249c24d8499128e141449f458592ae137c6e4895b0df622dc46588c90e3e0a4461988150da61c9c2c287a1126e1c44684c1e318c30b6414345858e4e10d455085850916121c05483751b7d30ce6e4895b12ae1bec3638aa100d601a4024804b09be30cc36e88b71196232438d862d1b5e3182619c06b00ce124c2ca8d44902b37244ad89570d8e2a840358067005a00c426f8933102a3424619894f1a5e1b6c36e8dd1092616542974d2f8df601ac0348067116e22e446588bb1192236c38d871f0c5a0a44346864915060b241668d2e9a1334244994c3392ae37244ad86fb09be20546d7871b119a22ec45c86c7154236ac6194daf80d601a431686910bfe3632619c815154201ac033802d0062373c29748159266255c3938435154200b40188d09102a30cc2978585146530ce6e4895b0d8e2a846198dab9b9a1b72619c7270df6137c45b88cb11921c6c49b87110c5a1c9c21a8c331b1b18bc4a54c3391ce241c2cc86bf0bfe1abc2e0836514a520564998d091b92256c363802d0062253c40a82cd12761e7c2978dd1187e1b6a40ac815013a30cc4994d1591ae23545134c33929e37244ad89570df61c9c21a8aa10916124c59988b91176236c54ec64b150520564a789331b92256c4ab86c709be2a7449d824510fa1b1c49982450df601ac034871b0c5a0864406881511ae20c445a88e10db62a0c2f78ca8953b37244ad86c7005a00c43cf852f1a12374463686da90fb233467b82148bb7024c10442298e4e14244a3850f127e12543848dc912b610d4550806900ce08a449985db092202746d7887d046e091411f893b125e1e5454e487d8d8e21f2562c8311029176e6e485db12b601240258661129e0dc43938509128e143c49f86c71a2a17bc68f88bd1152224c64545db8e4e1c2421a8aa111ce241c0258031070630cc6e1806b00d2176a114c7270e1210d455082290922122c562838315723754619c5d70bbe3452562c3711b92256c3938509128e143c49f86c7129e192c6d585ef158a347a114c7270a12251c287893f092a37244ad87090d8e10d44738907013a02a4493822906e2374c4a78c331bae1e5449d8cdd04ba051445f887f0fc602ec042892f03ba36326ebc94f0e4e14244a3850f127e12544ad86c70c962a946d586dd0bde2b12619c7270a12251c287893f092a1b1c39687370c962a946198ac50e55374e3938709086a01ac0348ccb07062ae435785db8e5a1cdc34685db0d2108a605487270e1210d455084871ba6332c30485e90452375610186ae9ba737246e985ef1b55374e4a78dd31b92192c4ad4dd38e4e37244ad86c70a1e24fc28489471a3e22f445488930ba2253a6e4c72715421c346e485090a1e1dec6638c2d128e24fc3b7894f0c921b245218d1e9b933724550806b00ce1e1c6e7c4a50b2937264ab87270e1a10d45508047005a241c025803109be251c2978dc91b9e22dc45e88cb115223244498dd30c92194c4a786c90b9e1bf41b8871b1afa1244316862f08c611844a58d73015a36fc2cd85c90b8236dc30b8cd29ba72a8439384350e1a251c01680310a5e37246e788b511ae20343bb876f05921e2449d8cc9126e1e9c17784631266122c3658d6a9b9317bc6e8894f189616646e44dd18be2252c2508d8e9b93312c35f8dc89b9f372c36586c91266) (ReplayFast.packedGroup 6 0x22dc46588c911061e243ca879f13ce27944ee86fb127a18bc38e871b0b4a0a6427c87bf80560d5c3df8837916620da731ce550bd12f6e35c8bda9cc30a4472fc07f03e120d642688c510693976153873e9cb70a441434d238822348a72cc6a31cab1aac1434b898d6e2e22726c6ff09ca1c6a721c7bf005538fe52983770bc936b646588c90e391f8e6c889a9122a24fc47a87e313c20df43088a231b5a16646d48e390bd217944ca89e302d6192411f86cb165e39344f386db116a235c4068217013a123424884931c7d2cbe3658915127e1b6c45a88d7101a085c04e848d0922124c5978e3f13cd36b647a89150fc627841be8a23127e36b4721848d092212940ec8e4586720cfc152812702a9390e6d6893f122a1f8c4f088f503b20df43088a2306720cfc15082a50546048c0aa84a502ce121c0cf854d02d601626d6c1d91b592cbe3b08b2e9b5b277c3f189e10c220df46c889a9122a24fc3c489e70d9e259c6d68e4113c6092c72286db13ca22dc37d88cb11921e7c7218bf18c220df419b8e551c7a1a945f881270921395635586ad0bd22e64248816b024e0162722c9671b2226a4367893f0e160a9c3cb8e3d13ba1aac356849b0bd21794248816b0c9238fa720c4a90dea1a7c2464dad927e24543f189e112ce36444d489e70d9e0df470e89e30496390436d89e5116e1bec46588c91b5a390c19b4dad82462fc46d64e418e160a9c6d683369c3b18441be84a90dea1a7434f85e90bca121c0b58e1c8fc736444d486d10fc6391430e8da91c7226544f1823f1c821b6c45b88cb1006329c5d345cb8da217422e2c5c50d3a172a720c1d91c812cbe3878b2e9c8318746d489951b2226a471c89e3047e1b4436d88b71196200c4b388b91176236c43d8915127a24fc47a8e5513ce1e543cf89e513ba1bec24d8e47194e390272bc6a5091532be5a48caf0915395630e8e3913c636444d48da9132a08fc36886db116e232c401893f0e1e1e2c6538e53866e3946714828a9c8b36444d486d1122a24fc47a89671c8a392c4f1824b1c9a279c36d88b703b2188c46583391192317e14882a7054a0a8c4f2803f0df6108462f871c9c9f38a41444e4d8e1e1dc43b9840d0ac6153c53e81cd06720cfc15281549c971894724c4a90ded39164b389df0fc636444d486d10f36278c12586db117222ec46d878913ce07643ca879f13ca277437d8e451c8f1c444ed8535195939164b3879f13ba126c3ca89e50df61b4412586db117222ec46d887b116e232c4648915127a24fc47a8e411c870a446374e418da238f419b86ad14a604dc1ba8b53092214c43aa85710ada0b441e28dbc965f299c5978776912314d44484e3f922a24fc2988e3f112201642ad89da9c7f14c42ab889113b538f61448e29066d38ee1ba848c9c6314c43a847e39b2226a4368809d0fc618746d489951c6238e62548e378d661bd2718c9e3047e1b6c6af88b49c430d7c2e04da982ba1b045c447e39b2226a43688915127e38844f18e3113ce1f8c4b3824b0db622dc46588c91b52279437d81d90c4638dc19c812305220a9438e81550c5a10943484da98e160a9c19d8da9024602b23f1cd91135238844f18e3113ce02743688915127e23d44b3824b0db622fc43f87e303b2188c3ca879f13ca277437d849b1c6e04dc091833302aa36b405f8be90072040434d801d0412059c0d34e378c4607646c889a90da21b6c45e88a9112622dc46588c9188a385a6d6c123066636b26d4c1e71b5138d629884869c670dd42434c57854e315a718c70f122a24fc3c487710ee6158432d8a7c9c5f15643bb4e2d886a1aba715c42502a2384a714c12101f20552713c0f905113896388828e9c471acc30d86f09b2309a46c889e31c43189470dc4a90f361bda708c6250ded364613481e3045a05a45908d910926245449f88f5144602ac054896700b2002c24d837f13ba15342434d91922a24fc13481e3045a05a459080ab00b223d4054800b06fe259c511816d13c21b2470d85ef0be2076420d89df1c22166c1af899506a20e6460e840717720ecc25288b70d161e243ca89db13ba232c31689e713ca1c0c2728d909c3709a40f1822d02da278448a893f02d22c8405580590d921b6445e88a91126386c4f385d104d2078c116816d1c3f192c4f04e1b8e1e158470d4e1d881a04c402c4e1b988a1dda70cc79f084a1a3a70bc93f11ea0cfc19b879505220a9415189e50e3a00fc31684210d15385620d839c9c272dfc3484e1184d2078c1508ae69c1f033c1444e0d86d21702705c237047e2654704c2a1066d2dfe31e8b7e98f701ec63d4e078dfa1c7241ec8c3107938160b6822c85fb04bc0998a8c85f70bf402982fa9c07233443d84fb0e3e03b42b64e0185da291a6ffc693149e1b726fec5230a4200fa6fdc51d0a3e00fa0ccc6c709c214d466041978332065c1d14df9807600f41604df78f021bba6fac6c90be22c7c36d4df38416081c08380989be31c3438889c89bdf27cc38789bc9bdb004c2e34deb8f021ac463b4de98c4222725aec6d114d92a3e00c8b5c90bb2174547887f1161379e32d82f10ee137960e7865b0d1d378e007801308e9378630985ca9bbf06ac1604ddd885a128c2394a7d80b229f46edc5630ee537566ea85a69bb3247c02c4dd7825e12421a6c4d709b20d341da491d923a)) (q (ReplayFast.packedGroup 6 0x22a446b83df07c222e445188d514462ccc54087510656124c1f885310b2217e44ee43db901632e4151893f11ea0a9401f87e30bde0da4511837d06d216642f48189032217141ed839c9447288c65c82a3127e23d4152803f10161f8c2f7841f14fb0df46374a2394a60cfc4058cb9054a245449f88f506fa288c0aa8e45024612423deca5310161ef448a893f0e1e197432f8a7c9b5b36b436e4cb983b2202c52987bd067a245449f88f5150e2eec093837d14461242637c4a507312fc649f88f50e161ae439f87411c9e190c082852694a7202c3de87e30bde36444d4893f11ea2fc414882a7054a0ccc151833113ca00fc3cd89e30d96382c52989df0b320da433886650b8a0df42f4818b0739294e4f187890f3e279c4ee86fb18de294c4b34bf1901617343e387e31b2226a43cd89e30d961e243ca879f13ce27944ee86fb17e208dc4b3849b1ca61b725f8c93f122a202c3de8a8703b20cdc0918bf095bb12942434a538936233459c86dc90171f8c2f7893f11ea27844058a53054a0a8c01f8e0f13c617c40ec84211c26277a529c80b1b2226a44f086d10fc617bc49f88f514a6278c2f881d913be0cf444189671c56277424d8e510dba1be438788b913ce22ec46d8e4694a709d45d3480b9b2226a44f086d10f8e1f8c3cd89e30be21e243ca879f13be279c4f289dd11061bec5298291054226540f7880b1062234c46088e10e3e2ccc2b4875094a727843f1879b13c617c44ef87bd0cca17bc48a893f11ea294c351869b0d4e17042e1835f06d2056c005803f019e0a12529c7e30f36278c4f085f113be1ef433285ef122a24fc47a8a7f1caa17042e18a5306d2056c01f47bd8f7a1f8c2f7893f11ea32e43518b1313c62b7415282a3007e2d940ec8e3c95bb076456e4b138d362c4a56ecd91135232e438789e70d9e1a8c3de87e30bde0ce411b827513c6259c5b2870f13ce1be42f789e11c32277424d8add1c8d32e60ec8cb9054624fc47a82a5007e1ef43f185ef165d383e13a8e4a997307643de87e30bde245447a833904ea278c65c833d0bde27842f886891cea277a3dec1d90f79294e2e0835f14a6383c0054883846e08fc44147bd9b2226a43cd89e30d961f8c2f7893f11ea1e244f387bd054e0a94196833305462794705803f0df6385c71e48059176201270bc9e30842385c34588cd07be22ec45c86dd092638c271ec5ef127e23d44f085f10842277c5bf868a8f7b1f8c2f787bd1c7e38f2729c8b91176236c3a885390bf138f63f188f5122a17bc65cce3d050d1ef63c489e71b2226a43cd89e30d961f1c49e87950f3e27944ee86fb197208dc1378967132a126c36e88b71172232c45d88c911b639e43a88e730a721ef265cc6fb13ba27846c889a90d960cdc09b8e530e22391c4ed88d512ce14d427288d7093632e2729c93f1ca539d649f88f516fe03e4145489f9196227a70ece1d06fa39023e3c1d90f8d2d9e07c833a8f8f1f8c3e386490bde2d9c152893f11ea0a8c597803e96cf1f1c32487e30bde32244f38e1f16ce38fe3518b6496cf23d448a87e30bde19243e38c8913ce387c71e893f1c322d9a71ec6ab1c7d1f1e3f185ef1b2226a449f88f503b21e243cd879513ce278c4f286cf0df61f1c152832d06660a8c705803f13c6192470b8421119a1a2c45d83df11721b74325849313c238c61be83988f931bec73c864f0f7b01143e488c50f7a39ec73a47c78f12279c32487e30bde1f1c351864b16ca27823e3c79f13ba1e544f2879b13c61e244f381d90c921f8c2f78d911352245449f88f50c96193c4f085f90f8e05ac14386ab1c611f1e71e86ab0bcd17e637d86cf02f224f411b826f12ce265424d86dd116e22e446588bb1192236c73980450f921f1c46288c30f7a226473a862f0bf138c62f2837b06ee38c2745c3690b8936b66d688b69d1304b41444e878846164a522c73f148a1d02742ca4f0db53a0e35e873e9d03153c3b94e7f8a6239f620885709cf718cc0154e7989f639de14c871e9ceb1c7438d829909f200aa739c2d11cdb14ec3aa4e6381020a640f84e3180b2294c71882888f8700ac43987c29c6303540054d2789ca276a597c68907b61a3a441cda91329200e093833e8fc723d448a8e6d13c20df45118d271b2226a43f1823704ea278c4b38883165e279c36586db117222ec46d88030df21c443a889db0a6214d424384a513b9200e3f1823704de265413a89e31b2226a44b38883165e279c36586db116e232c4018ca7117222ec46d88f5122a39b44f0861106fa288c6938e631ce612943808e31090d398e0c78e629ce724fc728ce510679317e49f88f518bd39c60a8833c9cdf1bec38e4e6d9a4e36444d487e3046e09d44f186cb1cd21b6a727c6b9178d349e6c889a90fc608dc13a89e312ce220c59789e7127e192432589e106fa18442f585e5031e1a8c35585990d1e386434483db16ce0a9c151864696cf393c19e4b2f8e1e1b2c48a893f0ee21dcc2a7856113ba29f424d865f0dbe278445a88d71a4d220e3f1827513c636444d486cb046e1b6c44189df0c3a2d9c45e88a911262cbc2e889e09cd714c42484b2f8c3a245447a837d0b32288c2f4816b165d39a645e88a91126172a733c9e11ccb192c4f34b678c921e244f3864b16ce2782441c7e3046e09d44f18d9113521b2c13789950db6) (q (ReplayFast.packedGroup 6 0x2d6a722c409080a0d4271fc01b002e123271ec1450add38e63668c149c5738ac71bc62f140938c609680dc9c5716945024e29833a252a70fc62f0b4938764dc8b8d1349385e2d288689bdb00446f64e13941626dc36885d29c1f0044007820a9bab1bec4e44db986ce0e6a5edc35d07352f5e2ce85e497ab058c1074bc9979225e4121895c979309641208960968300040f44b2993ea126c4b64b2393ea13944f5492388ea04242374921815208ba48fc6ff1379246e42984e5115d245636181e11229246601d80dc922f006c00c85ec922b024c489c20b041206bc0b149118d6a12bc487c60d0de9243612681ee92171ad425789098c321bd23f1c7950fc524162f98dd4920316745eb48f78f2e2f6a473c59d17a9238e21b8db88f631c443d848d78e122f22465c6cd1681002e47a800a917723cc45d48b391de22ca458c901116122be47c88ae914f23fc453489b9206226a43fc8ed10fd21ce474887290d323ec434486591d62192431c8f110c5214e47b8852918b1c2c59148c385b22ca202cc8e700b120964728824802b003400a4023801a008a00fc05d003d008602e802080b3238c02c4007800e0162002c00500b1002e48a800a9177244c00548b3921e002a458c921001522be48c800a914f247c005489b9246002a43fc90d001521ce484800a90d3246c00548659216002a431c9110015214e48b800a904b2414005404f809e002a026c04d0015006e00d800a803300640054015802a002a028c0510015005e00b800a8057209401547b9904a1ee2022c87300891f1645387c48f83229c3e0484f914e213a421c8a7108520e64538838909322cc44d47d991661f623e9c8b30fa51ede45987b690632314424481f9186207a3ebc8c30fad1f3e45d87ce8fdf232c43247ed91ae218a08fc831023d03de41880f68fcb20c43f247cd90fe1f323f5c87f10d11a6645886988f9f22bc34c442b90a610aa08fc7ef023d1f363f6811e81ef1fac07b40458f9e01123e2c7cd008900ae3e2802a8f831f040154e0b8da2084a390c6fd0e411f8e38587e2952b1b4454a4a8b847a2a2a6b4c59d1ad12f5e0038bd697ab001c5ea4b538d8e2d4a522c067148931ee03c8c7a91231b1c4484d73887a35ca672c25719c936e60038db88f6310f43d84bc98f2a2f2253dc6fd14f538063678e7299b70adc66d4c53849e314a6f7c6c70db52df635e8b7c9bd3006c7004de18d663782591c1df164537762f985a6998f1dec6634dd38d6e37a25eec79717b92ca63858b289b53091459941c980c207220e3c061038d051e02f81468293017c0a44a778e0e29da209c063082535ee37d8a3499471bec5414a818dfa2a02637c6191c712a763c88a9c971309c45c44bf184de36a25f7c6b51bb92fa63608d7a97a7183c6514bb980262f4a5dac01717d1299e3878a66812f003c04b4099801e02620edc06903b5054e033815280470054011415780ce055a0aac06702a9291e00d8a46815b005c0564171803205c204dc00f013505d600c817482ef00640bb4173803205ca1b7c01306dd059e008816682c700440b14165802205920b0c01102c12a1e0338e2894a70f446e948d59be237ba464c01317dd22e630d8e369153078c70248a3828a093c1874883821614bc405c03d058d1f8e1538a4506810f6e1ed8915127e0b6c16e805911aa1f8c0ec8a870c162ed23f1c9e111aa0f6c16c89a905be279c3678915127e0b6c16e80590592202c4ee841d101a278c4518883063e387c3f188b90dba124c2a685949107228c48a893f07b60b6c16e805903b20b644d482df13ce1b3c16488830c96294c49f88f50bde17c465c8b7f13bd228e1ed82d9112726a4125896691070a940a88340901b09d431084b10ded202e1ed82d913520b7c4f386cf0592202c11b827513c6259c24d86dd117222ec46d8c6f1b8d202e2b381d913c223541ed82d913520b7c4f386cf059224fc47a880b13ca1c2c1538341148a2fc434f86b10d7a277c4f189950be208fc36d88bd117222d445488bb11ae224c46d880d042a027463785cf0eb20dc4735480b93c20f6c16c89a905be279c36782c90df623244f18c6f0ea6236c45d88b91146277c441880a91930f6c16f89e70df6076446a82d913521b3c48a893f05b60b7402c82c90c421bc45898bb90d3e31bc3a988d91196232465c862d0e36137c27289db09a6364620683ff0d1d32e634484010d2131be1ed89e105be39923e3cda30f8d2a7638586b11cb923561ed879513ca1e7c4ee88d50c1624fc48a82dd06422a744f1831b05b601645cc83db05be279c37d891511ea1a7435186ab0b3a002c1ed82d913520b7c4f386cf05920a3406d806f13b6082429a899512ce1d5424d8ac91839317e367821319f2371a54ec3db064223543078915127e387246ac3db05b226a416f89e7059227843cd89e311aa277c441879513ca1bec3cf89dd13c61b3c54e88db117622e4405c80b0db9294e36d8a238fc622e246ac3db0f36278416f89e705921e543cf89e50df62774451c9e3153a236c45d88b91906202e24d89668fc722ec3e3c8db1b8d1ef621a848687b707641ed45f99152228a1edccb90542265415389e5054624fc47a82a5007e294c40585cd0f8e1f8c2f78d911352383c4f186cb047e1ef44f386fb07b6277c62f8421119a233c46386911176) (ReplayFast.packedGroup 6 0x2d3445988fd116e194c37087710bde08942f3500b800600042bf9009914e401e24c88e8a00b000c000857f114e09443638f8111d1400e35686a10026003c001800108ee143c28c88530a6a23e2800c8eb1fff07640d34fe78cb6196402c457f8afe3f9a5a7c4a70f3a2d3a7fec5e51ff717a432b81708aff000c000857f11621e343508c7698c7318c2e8457f8c3e15fa7fccda514693fde3b78fed8ee2158c2b082e700b115fe00180010afe3fa67fb88728aff1a843558ded11f615fc47a8013001a000c00084a9073e1bbc37a837106fa24747f4808511d13fa600180011fd221942f98a951fd93fa62bf88f50d4e1ab4001800104ea09b4479829503e220144668fe909be13ac27a885311f2151426b8faf16913fde11e8fec9feb22cc0ee88ec9fe72b1410b4ff185be23c27f7c2df0f0a1dca7f6cfe111653fae31286f49fd3000c000886303be21fc5fc86fb0f02240a7f3cfe311d93f9660288c69fc7077c4784fe183c623c27efc40509b53f7647681df10c53f6e00082b7054e07a22bfc6ad0d42128c6f1415782ae054c2bf81250ee53f6624f8f689faf00ec01c86469fab187c1d14fd3857a0afc01f4a918e7e1cf415e82bf15212e4e39f873d0b86042c5c94fd1885213846004fcf852a07ba7e6c42507413f2e21285969f9303fc1464fc79e560a3a7e2c6c102ba170a7cec6a91f3a16927e1c12702a53f061df83569cbb1a9c3508e5c9f7f32042d24281850226fa7dec947000a22ba7ddc26704593ee61fa83729f6f1e8c7d64fb58ac23ece32e87769f631e2c7404faf825202b27d6c3f5023a28ba7d5c295049e358278cc79b1e313ea62fb86da9f4f0d9c7a64fa589be14c42c64fa3800e005a7d0c53d17093e7e007801308f12eae20e8baa9e2712b47894f9d86a611ba7cdc1f31596330a7ccc36d1ae93e5e29e87509f2b18b42d34f93980a20040f94f918846165a7c7c1d706793e3621484be9f1701b404b4f8983ae1a325eec54517b93e1e0e4817e9f0b1a947c1c7930e813e0624c8085183a29c40f84f7f84ae257205ec08501793df635a86b313bd3dee67384589ef3093c5fb4f778202025a7bac42f0a0a11ca3e8c7d10a813dce28f87409edb15442a68ee2962b019c03582290b25190e3218b1495432a847b64f71801e004c47a851908f12a86033806b1542165a7b7c6bb0a323da6216847297bb2f7428484351ed22bdc0a780dd00ea2d227b6c06700d616527b5c69f090d3da628485450b213d9e01588509e4f16647934f65829e0cf27b1c4e908a93d8612a824d13a93d7e2168f0c946712945194f5d86d61afc2e04f2185c63c827adc535132d3d6669a856e9eaf04dc3d4856e9eab1edc7214f5386a63d4621484549e9f0dac7a6c42d094211ba7a5c6bb085e143c2394f498d6618642e14f4784a62fda7a2c36b08e93d0e5838f029e6f2a345f7806d1e6d242635989089e8318345b24f3f895228ca79ec7ed10ed3cee7958bee9e7312bc7864f37894610bc35a8bef08de3cac04b834309aa00ec79ac40307691fce3f984d29e6710f40f286ae9e6317fc2cc86390b853cbe55785ce9e5b04b403e47f3825a136a0a3c1470f8a1fca1e2c571078a15b2795c0fb00de025a794c4a109153c9e3018b649e4b0f343d14f23892a25c2790c2e11e213c7e0a2830e9e2324bc002800710fd3b4677a8db31e221fc41e38ed09a4f13d46934f1d885a11d2436c5010f8221b278dc49b18393abe757808a9e231e8c7888a2e9e331acc3098ab69e2f075c3484f158c96281a789c26b0d6a1bca788c5391dea2d4427c8ea70ae13c3e1b585c49e1b1afc1b5846e9e170d942374ef58a723bd2784c7090e821cfc3228a549e0f18245b24f058952122a781c80f11b208543aa809d15e53c060438e430f6e007c0c14eff83ca226a77ec4351df212442ab8ee29df70df42464ef9870a3b8a0c2c05d00c2061277bcdb3145e30dc279835508b93aae10a8eab01413bd65a8856a9de7125436e4bc38e122f0a778c4a916b13bbe31c88fa9ddb12a41d14eeb8c261bc2774c13d061d3b9e04381f09dcb049c19e4ee3800e001400c4ee18b3217fc2e14edf880a294a76ec1af02c113ce27b84f30f45112e22585aa9db72b2c0f94ad195a2117276cc08515a6300624b8c009daf14c404e8a8c9dab1ad45564ed3929a294266acb47169a16ac66a81f29da3051c2b94ecf97461b6a766c13706793b2e66f8ab116ca103409885649d93095436e4ec78b8e17040d881609d8b22fc3d4856a9d871ebc4704ec18c963afe57e8ebd91b21d4275dc5990c02179275cc43106ca0d4275bc5a7145e18c43d14eb58d5608ba759c6070de13ac62f785a69d5f1f4c7214ead80c6017c2b849439286001c00288529d571f643e54ea995fa2362753c1470f821fca752c4f31d470d5422a4ea1965628ba74fce9f04b609444bb4e9f92fa09544c94e9d9d3a092412a898e9d3b25dc11f89789d371c0c4de4bbf977e27e274cc9f909ca27ba74bc5610ac6001a74ace3f06961232749c393072e1a2a748c8a7117621a44598da91d1f2c246394e8d8d86025415a82089cf739ec4bc825f12c139ee125824912b939d631789ae9ce71b6436386cb136d39ae09680de9ccb27f427289f29cab28142fb898c9ca7049c0aa4e5196fe00fc1b685c89c9f18242f24e478bee))))) (q (q (q (ReplayFast.packedGroup 6 0x23e400080030ef622c47fb86fd0cc53fde35686a11fbb000c00084df09ea370c005466383d21e24479800100061dec4588bf91fb9089600180010afe229c35586c70d92240c47e821d8ca63c1a0f4c003000215fc45386a7044a198c0f486c70d96240c459821d0ee13f6e37f8afc9bb70b24525ca49042507a611286630d4e07a44818771043a23bc16482370426292c6ed41e9844a08dc0f488f31bb622d45248e179fc223bc6f6c2cd0425376e3318225046e000c000857f114e1a8435586db0bde37b447d85f12031198e1128237000600042bf88a70d5a1a84009800f0cc6240c3638ddb0db6402c2f784930cf611d447a8495084a23e26edc1e911e6000c000857f114e198c48186c70c9222d4563886303c623bc5fdc2cd1b8d198e3248225046e000c000857f114e1a8435580130022194c48e86c90cc6172447d8b418be22fea331c0030002194c48e857f114e1b2435086ab0c5a198c3338ded11f617c4609867b8026003424983a283f30ba46ed41e983f2240c8099003044a08dc00180010afe229c35386a10d56004c00881e911f6171c2e485ef0cc61b7c3b888b505920874524901c83d3000c00081e910ca15fc45381f91206404c8018225046e1a9c2fb86df117a29a47fb80030002192432985d1123907a60fc8903044a1a9c000826f04d22d040f487710ee6379c33d41f9a006089411b8003000215fc45386ad0d421aac00980110d8e1c040fc8dc311ea3f6c45886dd116e2d3481085c91c2e407c4754e1791f6000c000857f114e1b1c11b86dd116e17dc47d8b07168e000c000862f0e36385c2238afca043000c000857f114e1b1c11b86dd117a29a435086ab0026004481088fb0b8e17bc813c5ff194d408601a80370b42191a80fc26f203e21fa803c45303e53f6e35086ad03f2370c47a8701000600042bf88a70d8e08943538b7d0e7a1d0443f862d0c723f6c47d826910ca17dc81041f98e0207e4801c003000215fc45386ad0d42004c007849308ea401c47a41f989be000c000857f114e1b1c1128237201622dc583902311f607e46c988b083f3000c000857f114e089411b86c7200623d435386a1204e1cfc14881f910fe3e04439502789be08dc00180010afe229c363900b116e2c1c81188fb0d56004c006862d204e40a62f785f111fa3c1c1be86670739409e11b8003000215fc45386c7201622dc5839023181e23ea812c413028215ca811c6a10d56004c00180010022172431686390e3622c2805c003000215fc36e88a6a0071a843568fe38942378a401c11114a1089600180010afe229c35686a10d56004c00780111fc621fc112800b1bc611dc24984df1006240c363900b1176400480188b10df61b6445b8b070e3618b42e490118c5e23ea801c00300023f8c43f82250016200c481900b117640042bf88a70d8e1a84009800f0d5a11dc26f8de30926143c801851910a623e438186d9116a22fc56387a90eaa15b4164813706760a9c478500b800600042bf88a70d8e1a84009800f0d5a11dc26f8de30926094436e8863116e22d40f18b07158e23bc80288b10a1e400c5d08852a00b1bec5fc48039fc61a9c401900520221a9c61dc6590ac21dba401c6a70ee21dcc32d867b8cb2158c02c42259fc61a9c112867b120630ec5a087710ee6196c32c8669100601625a0c2df05ca2d0261dc2250cf6240c809843f201630ea809c003000215fc45386a70d961b2445988fd201b0b94588500b8d4e1a8401980370f561cf47ed901305ca2ecc3b8900d0cb6149c2af80589877408c33d89032016089400080031fc621fc2bf88a7006a00cc61d8255047e23ac45981d903c60b9416283389877400400180010afe30ec45350238cf6240c112800100061a9c148886305be379c3b88773067619640938058a04309542d38881111629746028ae3117a07cc22286de9fd322f45348e388cf7000c000857f114e1b1c11290011fc621fc7f488bd14d219ec12a88eb1ffe182c653ce39123919ee00080031fc621fc2bf88a70d8e3fa445b8b4d194e19ea80fcc2510e519ee112800100063f8c43f90010afe229c3638fe9116e408433d8339059222d4524901e8cf72d345a38003000215fc45386c70d4e1a843558013002219ec2e488fb03de07cc148844b0e7e22c437d8afca04300040018fe310fe08942bf88a70d8e3fa445a8a49117a1fe445b8b4d20023ffc43281ef052240840e2817ea043000c000857f114e1b1c19c82c9203f218c0f1901d842623ba7ffc00d00223ffa800c003000215fc45386a10d56003400885ef1bda23ec2fb90009fd3000c000857f114e004c0068fe90dba1b6c24984950bde23e480dc42507453fa600180011fd1405e12b88e8844b10fc00180010afe229c7f1887f0d4e1a84009800d11e609441128291052a22c4431873f03c618e447788fb0d96405c481901b0dba1b6c24985ef0be20e7c1be88fca0371c041668003000215fc45386ab116a2b1c5418a270c92406678388fc9a4317dc69050158266405280bc6a70d421d046f3901300b20bcc3b99015825a0a2a809c033006e29dc807855d0a4d404602c8de705ea2d02807c55314ed403635387710ee6196c32c855500b1401617982f71681089600080031fc621fc47990051206402c2bf88a704a21a9c3558873010a3e040f886cb0d92) (ReplayFast.packedGroup 6 0x13d424b81f1101220143d688cd08ae1a5c5fc506d91de207447980010006366c45882951fe208e435a8d61119a34ec80fc8f90006000480f891a9b3712a46cd482d968a20b26cdc78d1b3541ae40281f29b371ac440e8d9aa05b128c8164e6b9cd60a3a833c00300020a4414a88b110c61e3c818c70b0e8140b6009800f0d6a3c727f8c61f20ad366e0f58b898de61bbc3128276953b1cfc3858862903b23bc001800100223fc448186cf11e2207447f8b8910fe366c45882a70d621e4454e902d2062326442988730e0610a45fac0851f252a7647880010006366c45882a70e16207447f86b10f221d0454e8011171221fc4778013001e12a44398f1d047a18b40f48033006e23d42938085086a1bbc35785ef0b5e23ec5fa81f29b370004001881d11fe1c546cd800b0d6a419c25190698066004c007803708ea3e7c217852aa0cf1ad4009800f095a3c726cdc011103a23fc6cd88fb0d66004c830c00d0c3212a42e283a30cfa1bba815ca4910ed366e6cd88e8a0331e6c800c61f0ded366e477800100060044478881d11fe2e2443f8ff1120618bc11e808503e61bec3678003000220044028a49119a085c38d809d09ea13ac47c8853094e2d22618cc310e39329e3108ffe982712a41cf481d91e223bc7f889030d9e07a400780030002004440e88ed0542083410286c1046e09bc47d88650bee37bc45e8a691826305448e4c139fe2240c0008003103a23b480088b1002207a400788f10542081411b826f10ca083436088fb0bee37bc45a8ac70d361a7437d828705920b6c16e8a8302e20164324837b0bd9207647888ef1fe2240c36781e9002600340018001002208fc6098865103a23ec6cd88b10df6406434d8ca70bde17d42e288fd0c5a3c9c33386570caa0e8c02c849305ba40aa653c8ef1fe2240c0018001047e37bc45e8a69194e00444778ff11206000c0008c1310ca207447d80131b3622c480c869b0d3e1afc47a90610c061712832c29109be1c7a830c23f0df637bc45a8ac71492416c45b8b0711ca000c000862d0e36137c27e84eb09fe30dc429906120c7193c6d950618d9e239400180370ea214c46d984d307ca0ed280cc0130022406447e8bcb8c062f2a80cc23f1bb63bbe7f48dee9bb7004c0088dda9b37000c0008865103a23ec00980110d72366c6edc5ef0bea40626cdc23f00060004432881d0d9e1b6c45e8a6911f63bbc00980111bb6171240ecd9b0bee08fc36786db116e2d1c5a681f303de3484078830511ca0a7614e881d0f86417e1e585aaa0b71b3c168821502361d52829c6350b520f2438d4d9b8bee414c37d823f1b35414e11f85f71bde22dc5a681ef0d9e1c646904c139826416c829505d8d9e0b4404f8214a0b7137c009800f00060004311905711f2246c27a8435001641662508470a0af004c0068425094a0e8a829cc131fe2240c4778013001a00440ec905311f2188c21281a11c320e740df85e302ed414e8299055893623a2829c6fb047e1b3c47286dd116e22d445f8b07158e1ea438d8e791c023bd43168ecd11f640a631a8a509aaf355c71c4d9b9b3637ba225c44b15f93b3600980110c2e1712609c8ef047e23c47f889030d9e000c00088b10e160a9c439879503b23b3447a808520a6304c28488f915b63c6a609c4990e821d0c34e86b90c5a23ec6098013001a40a2829c8f5010a000c00088530e0610a47c94ecd8006000435d904f0e82214c26f85190e0623e424d8f1b0a6a22d445f8ac70f521d542b682c91d9941462168476a09f1aec009800f0a1e41362178476a09714d43818755097e0b240618288a09322dc823cb4d1849411601080c0a087309447a4459810a12644728ce508b203d41e49041853a206e3e0881aa07f305c109503d8f2a2e9a81dc013001a17bc80d50398c0a2f2a800c6bd200140de2168de2a06b2bf4819c80f042540c635880030002002c2568f70a05f3e7c34f8470a05b08f4474501f8006000427a8fdd085e002a7f8cff1203d0c5e1058317041940ae72d8daca04f2c24779501f8f12407c7fa87709fdb1dfc3838feca0471a943b75021854223c214dc7c110360a6a80fcfe71fea0ba42b187890ee540665e588fca02717c42e8500b980e1b6a801c49910e540060f4800f00220adc1064ff79c1e23b27fac70f11e13f8615082869c2f000c00084df0a12214c21484569bb7000c00090269007376c45a467b82d607340e146638a921dca2bfc65f00b108960b482e1046507a6331890303d20004001867b11621e544798fe111de0b347fa82250afe229c3c988f92006293436e467b8cf622d452481e9100623e43cf88f31fea198c48182251c2d19ee0f4880311f21e7c4798ff50cc6240c1128003000215fc45386dd1bde17bc212867a9feb000c000857f114e09441228ff490071c54331822503d2000c000857f114e159c3d090031006402c36c82372001200e4788663120608947fb9003167222d456388bf0f521bec45b8b070e36408c47d8635100614ec77a8003000223940ef887f1cf22942401c6fb1dea1d443aa86fb11ca1d3c70188030ad9400e00180010afe229c35686a10026003c24984952005198e80988b7160e198a809c003000215fc45381e90f1223cc7f088ef048a1e1c47c82250d5a1a84009800f20163bcc249900388ea002a331c1e90f0e)) (q (ReplayFast.packedGroup 6 0x3f763548fdd0926378c47a9097892a23e430a90569fbb1aa481c88f30d9217340018001102621947fb8ddb03d22394009800f00221b8445b88bd116a23045838a69158e1ebc84b88ed041a0a444398fdd1206192c38087530ea2322c16783f510c636cc84a88b11b5a1c7c31984df186e11dc27f88f49fbb0a443548003000221947fb909f1fba427284fc29111e6055c01a803305920bbc17a82f7061e0b0c02c8145201e23e284bc0030002204c4328ff71bb61b8445b8b07207223cc2e681572142240c84b909ea14322f453480030002204c4328ddb1c71427e3548003000242743bd8fdd052a22c284ec6a302ae07a43b887731fce196c098909b82e608d27eec00300021e1c3bd88f911623f7468d509785de23c281cc6c90006000440988651fee376c36d88bd14d21744000800302ae004c0088649207217242e386770c96240c43182e5191140e632481570d46192c4818e918f123a427fbc1e9046e09547fb5037823a2082409c0030002204c45d901d82ae09a430b8ffe9d9b1b242e84e9185ca1dc2477c2e51205204e00080031d2221fc477891d0d920944409849310e6126481b4e9182ae07a4007801104ca082a409c003000207a4007801110260a44106887f052a22c431c8ecc9027204c3168ecc91df004c00890389027000c0008ecd0c72426c458415791de000c0009097114e1b2c4098493203a1b7445a8a4902ae084a735c57307d6104a40ed09511e1055e0f481570522000400188ef103a23cc43182cd12061c3c60b41578006000484b88a7103a23cc47788130926055c4768863212a22c46d488b7160e0b34481870f1d221bf4360871f203e1e1c735509b8dfa36b284bc4a91027055c47688ef10261b2c36886cf11fe23f448186b70f022d6284ac1e9001e004435e8f43855a0832409c15711da07a40078003000200444319095212e083414882ad1162407c68d9097212a055c4768001000623bc40e88f31026218c0f4800f00220834156906911ea22c480f88f9059a240c38782c9203a23344688b390f523d0c47f8873028a125c2b685310f021dca84cc29118e5425e84a88f90002000c477881d11e6204c43182cd12061c3c164815711da07a435e86b70d861b0445888a711ea125472d8e90a12b207447988ef10260b3448187870006000440988ef103a23cc43182cd12061c3c1648e80a1271bf457e4813902640760ab88ed103a23cc47781e9046e091470786b711fd204e0ab88ed103a23cc0f4800f00060004008901d101e204c67b8ac5168e29a441588c11e8623fc35b820b041a09cc148886510e60c3c09c8145027e23e43cc903b16b2247484888fb212640b4005509391ca174c2e883f7145e1e8c1aa8cc2a123184c3774f4382ae23b47a1881d11e6000c000909110e53d0e36186c10dba1b6c47a88fb092a17dc47c8f4311d5424666e9037a06e002a847c4eb0dfe1c7a846c78d16b1422e21484eb08ad42263cc8b58a10f0bc4143415782ae23a2842c4f52009420e37f8bf8a1030fd42e7507f885a1aec6f14a4f949e36a283ec2391aa115fe32e857ea0f720a45838bf8a0f31c2c478507783820c02735c1e90066000c00082c90ee6218c2a48e6aa0eb0a5411c906d9ac2236a773c2931dcd40be3858744a0370a1c4314f4380260034311901a9b87183c37a4d9b8026003c817415791de20744798239000600046cd88a70d9641b447c815709be370c4588f431ee3002c238c013001e127c21684709b87370c47786bb11ea021440e88f30472000c0008d9b114e1b2c7b84dc38002000c40e88f311de08e46cd88a720da23e40ab84df1b86218c38582911f053e7e3aa8b310fa1370e365800300023e0400586bb1b863e7a838c1a311d5055e0008003103a23cc47782391b36229c365815711ea02147b8cadb19b93d0e14a8f8082af41b447c80030002366c45388ef0d96207447982390026003c0ab8853209e10bc28288b108e20a546e1c493149e30720abd06d11f207ac6e18157103a23cc47782cd1206000400188630e1e0b240f480350066003c2498aed1ede3ebc163828882af207447988ef1b860b3448180010006218c164906d11f2366c45381eb1e86055c45886ff17f22c246d44f438e1e12cc00081e9006639aa6e1d06d11f23d0c7b889030a9e370a7b8c43f20da23e400180011b36229c47786cb103a23cc11c8703171a236c5458b39052a1b7445884930d763dc27a1d06d11f223bc00180011b36229c365881d11e608e400785311b86240c381849f085a3dbc4588f432009370e83688f911de000c0008d9b114e1b2c0f5881d11e6055c45886ff10fa02745764157887e00d401986bb0a323dc43be87071b861d0481182c102ae1dcc2c982f105e6100402c506d800600046cd88a711de1b2c40e88f30472126c60e88b51492084c000800320da22c4838800b20e71aec2168fe2a0e3207447988ef11ca0b2c00180011b36229c36590711982126c0a28c1d117e1ea42b983eb0f8a21c416688b7159e30042148542a0e30004001906d116223bc40e88f310c61c2c1648d9b114e1b2c11c81e909be41c447a8e5b1f0141c635d842d1b8541b600180011b36229c24d88ef0d9620744798c1d116e2d3411c8fce9b3723bc40e88f30472000c0008ff111f2366c458906f20da002a837c295010a) (ReplayFast.packedGroup 6 0x413e0ab81e900a602ac84d501b902623ec0018001114e1b244328d21202241e44585011902640427ffc003000215fc0ab826b114e098c43f8873102623ec364826910ca068c6908c83116e2d343178003000222c482790429feb02ac11a4c15902623ec0018001182a3fb631788b0982b055c5d98c451fd911660d1800300021a5c37d87031bfe22c44298459215123be36485f1182915fe477815703d2406c48182e5045e08b47ff87891fea1dc43b981310afd3ffe7ff88eea03723bc80d8fff8c463ffa80dc0030002219480d88ef060a068c40988fb02ae07a482b85ef0c3e182445386c70dc222dc45e8b07210621fc69088630c5a0b64116817320a606fc0db88f90f3e10943465083902623ec80d81e9001e004484c8204a0af415c45e88f111de055c16c9083216623fa82bd01b11de0c140d181570006000443182d92166229c84188b7160e42d443f905320ae23e285ac1e9001e00441508204a0a7204c47d85f70ff2297437d88e520a639e40bf87c30ffe0722859c4a92031406e0018001203622c2858c2d918ad406e4778157203623c40f48c56a153413c0055001968e16aa780c33b0d060cda707c1c50d1523be4788f0103d2004c007800d000600040089001040a21fc82b88f911de016420d8379073923be00180011c1e229c47788f511e6068c0ab81e9210608bc45f8b45214901660ab82ed05d60162809c8bd14d2404a800c29102ae07a4800870b2152240c177877b045e1dc43b981311fcd42be1b88df4a1530004001909510fe42a47809056a15b151426950ab883a1a1a854c8ef11ea068c00180011c1e229c36386dd11821ebc45f8b4511e623e485288f911e6055c0f4822f0592228c47450a58006000404e8ff710e5428e0a280baa0030a4400180011c1e229c40988fb034622c480089030d8e1bec810c62f1b59400600080031162383c453881311f6055c1779083116e2c1c84c4f018006000470788a7102623ec0d181e9001e00442f786e1116e2c1c85181a30006000470788a70bde1b8445e87f9116e2d345a388ef11ea3c0431188ea9e0317bc40988fb00060004304891d19860d5447281f3010a3c02707ce0f11f21e6470788f9094e4002707c0010006383c45886b1204212a4379502180060004707878d1161383e00080031c1e21fc47788f511e6068c837887291df40b440988fb0002000c477887f11e6068c009800f114e40842168471093e137c28c850508ea22c442986ff17f2233459c86dd0dc2320c36385ef11fa29944815071859e2942810c0030002229c43988f311f24084000800311de21fc0d1881311f6055c0f4822f04620b2483988b1052a228c4158b390dc2320c2fb88fd02da23aa810c8f90006000443988ef10fe23cc0d1881311f6055c006801120420b24115907311620a54451882b16721b842f785f720e14086000800311de10b4841902111621aec7f14a798e0e29e2810c001000621fc81088f2a107068c40988fb02ae07a43708c830bee23f470288eaa0430a544098e8f11f5405e5838c729fbb413c4588ca7852a31ca589c8b12106214a0d1c0030002068c005902d114e08dc477901710fd23be0f4800f00221b0c10541a38002000c11b88ef119a2ce40d188ff1c1e21fc4398253049e23ac65388ba91df00040018237204223fc707887f02ae07a44778903214a22ec1728785045e21cc12988eb0c4a2c4c85481310ee515fe2bf8fdca153055c11b81e90006000485288bb05ca08b43c28625162605a43b98771081a0162852c001000608dc707887f049e23a2477c001000608dc81088ff1c1e21fc47790a510c923be81088ff0c4a000400182371c1e21fc40988fb1ffe23cc47786b1116218bc6bd50a78d361dca852c25311d1383e0f4800f00221adc10548ef83d2000c0008e0f0de221fc3cc878d11f2421445841a3846e204c47d8157001a004464188fd11de23ac0b6860b034523be852881311f6055c00180010bee096c36c88bb0d8e23ba852c157102623ec64188fd046e07a400180011c0a219412f88e8a04323a411b81e9001e000c000801104ba095c81088baa14723b410586bd040a4264458502191da408410250a18222044c3aa509f880e0ed280ec5ed201b08ac24850038eee19ac3b94813a006000c00088130d66229c360887f04a2095445d901d11d5400e001800110261acc4539003123a1b2480686dd116e2d3447488130d7e23d400080030d82309443f50978dfa28d2806c8130d7e23d400180010d66425c453500390261afc47a800300021acc45386b911621b0443f8013002217fc2e2862d0dfa400c4798a35119a2ce453289030d8e33744744a6582ae1a7432985e702de1a6c5cc805905ee2992801c0030002204c35988a702ae400c36389030f124032801c1572006406e16c88f0a007000400188130d8221fc35988a7203a219412a86b91162004400985ff0b8a1bf431686bf11ea406c8018daca037000400188130d3607a4148901aa01b1a6c806506182a61652409c0130022204c83088fea13b1c043668752a07306f40b94ff7828a021405d4fdd837e05ca6edc71d17972c1c4144813902623f400880131795204e81c88f30d92000c000881310ca3fdc6ed81e90026003c0088fdd0b9218b431c88b10dfa1b6c45b8b070e3a28d4148820d11d9))) (q (q (ReplayFast.packedGroup 6 0xadc026804f1b7e1e5446b87e3118a214c1388263114e21cc47e80390c821d1c47c84df067a05540da858b0a32057c348800b10d217bc214849911d2216a47ec0010fc6098c13788c50f2a1af415b804d009e36fc47e87470e822dd431c86a70e0e1c2c0b18303041a23fe080833c91fb00043f18263116609c445386cb10e609bc43282370d7a36fc46b8853118a1e5415b804d009e37ec6fe88af0016126c21488f5067a23e431c88690e0a23ee2fb8a3c91f31eac39f870b060523d60828154918b00043f186bd1b7e235c3ca804d063a218c38588c516fa03fc06f47e380021af46df8795056e013400c8017009e1f8c0ec81d7153a000435e8b750c72058c5ea820702121a9c3a047e380021e5435e82b70fc60ce41a088f5148a2dd43538101041123d63d5873f0d4e08c418148f3847e1b2c74248f183be0c0a476c26502c5221e3be888691d70a5439148e98002006c00a8353084a12941cd48a984d20b6445448e585ca207613482329027187c25886ee88e312c480c444b815608ba0d1c26d1c2100361728fb080071e747894001801a000c00081a32012068c006844b1fe223e2225c49711d1068e40988fb001a124c00180010016366c26f844b116211c428288530dfe068c38d88cd2076368a2bfc54f19bd068e0008003001a068c00544718896124c001800111f241a435a9055114d112e249907e8347124c40988fb00060004317907f1161003600688e8801f112c56c400d801a23b440e800e82af1dec3b8400f801e00344768001000615fc0ab81a304ce229c40988fb04ca2194008c5f71935003e0008003202222c2006c001000600340058011001e41cc45844598cce164a007c81311f60a5400788cd18e5003e2bf800f11fa07ac18290110346000c0008b3908b2229c13e86dd0c161b1c481842d14ca3f8a22cc715102623ec35a8da3095e40ec834429d8c162db2008c0010006204c47d81570afe068c45d826b04d2229c43285f70dc222dc5a681ef0346000c000857f02ae22ec13588a7102623ec13488650bee1b8445b8b4d03e602040084013906e0d5a008c1a3000600042bf8157117609ac453881311f609a443285f70dc222dc5a388e500220a74009405987964102009c8130b4e23ea008c1a3000600042bf815704d6229c40988fb04d221942fb86e1116e2d1c80885a6801b204c47d857f0346055c0018001010a003445d826b04d2229c43285f715b61b82006c00f11fa0044182857f03d605e413e860d002600341be8c12806f1ac48464011834623ac82480030002055c2bf826d114e003c47e816d03461b8436e85ef0d8e0df455a8902801f15fc0d1881311f6055c0018001001e09b413288a710e621fc64188b7169a410c02c8037085a12840084059902623ec001800102ae15fc007826d114e320c45b8b0704ca21fc22c8fdd11e500de40988fb000600040ab857f001e09b44538c83116e2c1c132887f08b223cc23880030002137c2828519162500ce7d588cc802300cc01b8de31b361aec295400f902623ec00180010afe055c22c800f086a0044481805911f215144788267114e320c45e8a6910ca17cc36684a5090e0dc464548f19fe209f202cc011120623c400784350006000422c88f30346004c00680590ca22c7443f8c1511fe40b443988f5028a021456c87df10f24294254848b1cfe3f5260ac8f10022240c02c8651163a11642bf86d304f92c76366845911e615fc40988fb02ae2394001800104ce425445388731162320c0a286fb116e22fc58387a9163a33042b9871b0e3e14ec1e3829714a12c762b380030002407c27a86c3001522261bc849080b3004448186cd02ae204c47d8003000221942f984590afe068c02c8267114e290c64140598002000c43f881311f621942f9887304fa40b447a8035810a318a008c00f11e21c440ab85cd05de15648278fe70eed003e47880010006214c40988fb10ca17cc22c88f30346055c01a800f05920bbc02c82eb12060f940ed86cd0e06004443f8b1d0b4e348444088891116297447f8ac70f5a2b8c467902d0eaa35ec43988f50a6a22c404288f90d6207b470b9066963b1c0c366862d182a40b447a8f7111b21d543a985350c9223e43cc8b1c9ee310a457e4c1588b209f42bf40118e061b3422c88f30afe204c47d815711ca000c0008267212a229c4588c83116e22d45838ac70eaa14fc5178db3002218d461b81e9852e13c438f4011902623ec64188b7160e2d1c2f9845911e6068c4728dad0b4a1c6c14b83c90f45003e000800310a617342bf81a302ae07a4019800f0022413c06f8f71182a23b41339095114e22c436486ff1b5a0a446a7869b04193056001800110ca204c47d8c15159637727b8c0010066173482780df0006214c40988fb10ca17cc0d1862d1ee221fc60a8809169a1eb445b86e111fe40b443988f5010a10a484584571162137c270870b0d621cf43c788f89ee30004001881311f642547f64c158006000422c88f3034607a460a902d10e623d404281ed05220a54144870b116130560d181e920360a3a22cc81311f617342bf81a302ae07a4019800300020c14135826304d2229c43f887310ca17c464186c91a4222dc45e8acf160e29a460a890308b23ffc429901b10c60b6482780df11860a2445882910e3e137c48d84eb1ee1) (ReplayFast.packedGroup 6 0x43445e6868b0bc2177c0d281a1073a059c863826f09561e8240acd1d12a600c45ca895b0d8e1bec40a84931b96252c67f862f108e17dc49584a1218e314267fcd1d12a62e544ad86fb102a124c6e5894b0d8e14c44a78cff19053e763558269045d372e68e895312b61b1c298806b00d2012402585991b2a19843a888db16721b642f790d70d1536562cc8da6902b2e5403580690092012c40a894b0b32185486b8c38902b20544a38d1d12a62e544ad86c70e2a1a7401780310b4218bc32390df1b2a3e7449f8d1f09ea33f445b4d959a3a254c5ca895b0d8e297445e8dca902b34744a98b9512b614c438a86a90d3a0124023802f009600c42a28aa112862054786894b0c8e18bc6ca90df1bde29cc7ce50df9a3a254c035806900ca17bc2f8868b0742177c4a7481595421e7c68e89530d8e24fc40a842909d61bec45b88b5160e1fbc5638c6b21bb12f43138750972b1c540178031172a191c86bc06b00ca18542da839d08fa0e8a868c02f0062166432350cb805e00c43234c4b8b32312a862c6ab0d46396a5cad0c521a21aa434e8615172a435c8654b95a18a4344304894f0c2a17bc354869d0a9e251c5ca90cb927e432c2374b959a3a254c36485310092011c0258b950ab2250a7b3cf6708252e5668e8953092a347c45f87a90ad622dc3f78b071672016c37f84290e36380c5ca84bd0796436e3d183e721b3213420950d78092011c02584f509d6251c2a48942a1ab0124023804b0ab2153c4a184e5128d434e059856ca18b0d1c354869d006243442d890c709420e2c8628472a003400445b50d180d601a434587610d2134762548d1ca19f1d44866c8db19da38e2865ce2908ed43166df90c180da123268ec6a90d3a08a4862893f08de430403580690092012c3c08d1d129616642d885b51871347634e86a90452431449f846f068e187c37a823721821e644a3878112b61e344ab879b08e618bc6df89570df624ec3518049008e00bc016804b00de024c4938f11058e051414a8a351a3a2f2e5e5830ea18b01ac0328031087e43148638fd4a193051469e50c7868e0dba60cc6a90d463062862c599218201ac03480650092012c3c086130cc21a2c2da8fd4a187036c26d50c18d3a2d0a85fc88b15c630ac7e7893a985701a40338c2aa17b129c55050bb854224da85cc33f05be0b1258ac02f0b3207ac0b380490452252c66586ab0d461a74148806900ca011c58a89570e821d14316878d0f2a1dec33b89531276256c36382511a4224dc4958287034205b41804b158d561a8c34e82910092011c02586fd0c5e0a5449d8937050e0a3406d82c905be0b64037894312b624cc3678b1511b623643e78b0708521c6c49f84e51fb2251a58ac7550a6214d44a3879f162942de45b90b58e022bf2854cbf102e14296316868aa13707cc788509580da36fa846c62f18d5382603480671c11420e16c908301f60a12841c2d904c6082434d8286a0ff076434450798c4209b43785073855a335a834c6930ba5419e71c89c8a07308c481c822ea0af002404c504f8416081c083904ea0ab077c103905385520aac01f504f836600fa821c1e7116540ee3078acca05b09cc011501f8fd6237a804c42d2011406e21e855b01ae135a804c6b5094611ba7ffc3e1021600fa7f8c4d309aa1c4409080f901b93fb6212860912660df42528a7d1fe23ffc7f6900906de23241ef901b203e3b8c2a8858f0246123a80fc6550a9a103a80dc657202317ac0db868aa01324cc304837d094a109453e8fed1ffe10b45588cdf0262153477186571e0e22cc34e806d08e53ffe7f889330c120df4252842514fa3fb41ee8bb90a362ac466f803f026215e42a68ee303962f427f8c9330c120df4252842514fa3fb41d085991e4e2e6432b8ee30aa2123c05380149fdb10dc1a38bd7090e17a432b8de29a1b1fbc38184bd1f1a1d541f9811501ce34327f3c7e9018d36f638185351a3e125445b88b5117e2e543f78ac70f520d547c687551dea15ac08a8dbc9fc73f74385851f16ea2b7c7efc2af0e7d3f7638587410e7a0ac456f4fd38e821d1c35286a708ee16fc1064fb1910a16aa7d5c425095616327d1c60b02d6179a0a5c79b1f460cec0a5803e9f471e6c7b6c1d706710b4e169881f186d3c4e17487729e131dfc3838efd8cbe3be617387709dc724cc002800711653a5666f8ab1026202b2742c7951cff0764348420f966242845174205841e1a841024e51884a1e7c2cb4e3f8126025406f4e17885e3f7c5f64dfd924e001c00288729bf708e41094a91828613dc2b64073841601cc58e400180022a426f9c0011fa5378e0008f6c9b3700047d146438002190a5c9c0011725326e0008f08978700045e14c6380023be260ac0011dc5304e0008efc97d70004728404f8002013a026c0010099005e000801680a300040284019800200625ecc0011c7d006e000801a922f000448b4bd580023a52522c00114892f1e0008dfc96ff00045bf4b75800237ea58ec0011be52c4e0008bea961b00045ec4adf80022dd255ac00116192a760008bc691ef000447b4a8980022b7a46bc00111ad29560008a5494cb0004544403f800200fa481c10b01fe0a2a47ec001002e006c55148f981fa03723b6c76d092123a616c8862863f1af415b831f020a04043a088c58d4e08223f1c0010d7a)) (q (ReplayFast.packedGroup 6 0x1bec381893712ae250c3588bd3886a22323e3cbfb0f8e24ac5e989531993288c497ccc90db51f1e5fd85a1005e05e46e388db11b22ce45838ccf1942254c3e389570df618bc51a871d125e0a4435b826702c6081a6b5c5bd128e0124023804b0e22250c689c4e51b0d1f1e6e388db167232843e389529943096c7d44bfb92661b3c5fd892b04823284686894f1a0a254c6c58fa89a1b090436785f30ba2225c5628dec8f8f01ac03486070f1a1a4431687c69943192c4a78ca10c92344c6864a5794ae1aba686c95312662fec49582410d9e01ac0348d210c5a18243454ca192ae18bc6b589570df62fec49589330d9e0b340248749008e0c1418085bd128e012c6cb8ca1128624bc6ce875311b22c1c686871c9b3b1d242de806b00d21924325868b0d1a253c30387a09ad716848654ca184820a546a88d7a97f716840358069005e00c45fd86491ad6254c3108ca09b2f13945d08b8f18d535ae49986cf17f619241228d6b1b1722d45248aa0974314d45d04d6b833a1b6c2f88d439e0e253a5fdc9330d9e01ac0328d4312a609145fd88db16721b6c36e85ef0be2124c6c54d4392661b3c1668dc70c4224cc36782cd00d2019402488db189224bc13981a51a0a05da624ccf71bf52fee49986cf17f52a863678dec8e4f35ac24845bd8b7a365c2de872719923672393caa1127e12ac393842d1e1a252c624837106fa37d44a74c49954224fc255872700d6350c4ad842d1e1a252c624895700ca0e6c1d083530bde37bc45b8b471c3d3e06077830e9c53036c5f64d43954224fc24f8d428e4f2a8449f85050e4d382616c8e089b970a5c6cac4ff0e3d364e12282189b1b05cc1194d4380d6019c114854f0b1d350645b8d2f8c5e303a68ec2e50ee5343614889370e22335a67fc43d01b61c4426b4aa19542254c3cc90bc972f236c46c8859160e115438d8353172d331e5b7908a9543249c550825d127608a403384a51ca12a8624c8c4912ae016c02480470096331c55085310a9e15144ad89430d8e13ac21486dd196a22dc45a8ac71a1a1d42550c22900d6019c5504cc7845231244ab806b00ce0124023804b0dfe250c2a28aa098cf249c11b825704be24bc49586c102ba319a624c7930b792a86252858e943f181450f474783de3c423a1cc110e5516f62528aa08b5f1d1c34d8742833b16f44a780310b5e0674863806b00ca3122659c493108d16f62d7894b1a3a254c2f886c9198e124c36c88b7168e16f44ab82290d461a7467f893b0f2a32ca67fc5af129634744a985f10d92331c24986d9116e2d1c2d38d1d12a616f44ab82290d92067449f892704ba1a8c34e8049008e012c3168745052224dc1568f811e21331e2de8957198e251c3c98aa09997082c0368b1c998f34744a986c9033a24fc2d7894b0be2347c45e8a690062431c0358065144a0e6a65ec13b0ad932ce7ca873c98ab1e545be419d98aa06720c9c235032608ba62ac69d0d5208a425084731a3a254c364894f199601b4558419d996616bc4a58d1d12a60674250806b00ca0e841be894f0be20dc41a98cbd111e29a45a388bd0b4a1b6c62a8cc9127532f62d7894b1a3a254c2f885bd12ae01ac0348c8b0b9e256c324877b0d1d32ce34e86a904521284239819d068e0e2c84a8aa298a3400436c419d8b5e08a44a586a90d3a11dc0ce846e9843143c3934c1980d601941b5839c8b5f16642de89570b5e01ac0348049009618e434586910ef619822d7cc2111b616bc1148d1d12a616644a786c90062012c2cd83b50b7a255c351869d0e7a31d43c9895b128e30646ca8c398e021d42610c615167233b468e89530b32253c364806b00d2019461086d909260e8c1d085b506e232a42e74c218b3216f44ab8d1d12a601ac03480490096331c31c8c388b7b08a42de4b95990620566d588b68bbf036c14645bd9a3a254c0358067102a16f42c789471a8616f468e89530e2a177c49f8b95129630842f8894f21a2437a610c5bd0bbe24fc68e8953102a2e544a58c2114ba22f46418d2e98431aa42de869d0bbe24fc2378cbd172b1aa478645df8bbe16f440a86a9172a166c6df806d09152e5640a806700d616f42c7894709ea10fc2ef807f1a3a254c018894b218e35045ca88cd1842115c56788b70db21a4c6c94c219a3a254c2ef807f102a019c03585bd0b1e251c27a8031087e431c4a58d41172a233434b8d92972b216459c8c2108ad177e68e89530d561a7449385df046e095c12e892f127642ec10445df9a3a254c40a806700d616f42c789470d3a1aa4239893f092a122c2ef88b70dba2ccc3648933129e02a466545df902a16f435484870696122c493806700d6163c4a3869d08e624fc27a8d1d12a612543518049008e012c5838dbf00ea135c4a186ff172a363438d45bd808e012402586a30d52205401885df0b360ed426989430926249c6288b950b79314668e895300d2019411b825704be24bc4958c4b82ba18740d34b95885213ac37e8d1d12a616644a786c90d561a7403580690dba32d445b88bd00fe02145838a69125e423c38d82910c5a08342d9815d0d1624ac3248b158bea17422efc7150bbe252c2498d1d12a61aac34e8e290c5e211c2d386c914ba253c45e88cf0dc231cc11b8291162a32ca2efc94b1a3a254c035806900ca00bc01885ef0be217dc4a7892b1896) (q (ReplayFast.packedGroup 6 0x12c391871d09ea332437c893f126e1ad435781df03c63c44499823d009601240238f11154a00d44ad8bcd0e8e255c6d390be954b2f3452e874712ae233c84c47479b4e2f3452e88bd0f7e253c2de89470e8e254c24d85f1154a1caa3a3c03512b61c1c1148da7179a222c5718049008e012c35887410522306c3a3803512b6369c38382290d6230a26d3cbcd14ba22f43df894f006a256c2de89471a861e044a94cc98b7a251c0248047009613d42728cc9127d350e24d8c82979b1efc4a7803512b616f44a38d4312ae2f343c089531b3b126c36485f10c5e211a5e6c9570c5e3ac45e64d8b838e0c526aec2df0ee1356e49b804b0092011c788807f1e5607c4148829505120b7c49d4d438f7e350c01a895b0ef61c1c11486bb0e7a18b44a78d5b095e254c2f885a69ab7356c01a895b0ef61c1c11486bb0e7a18b44a7806b00ca37dc1d1895306a637442d24d5b845200d44ad86bb0ef61c1c39e862d1d61350e11485bd128e24fc24b803512b6350c3bd87bf129e356c4a98aa50be21b2436f88b7169a169c01a895b0ef60124023804b0c5a31d42d786bd05222fdc7884d5b806a37ac4ad4d43806a256c4ab8d430f02187c5e6c5a11799350e49f85bd128e13d424b87bf129e2e544a94cdb84ba020c6e586971969316e61589369853316c3a04c1b8ef21ac411b86f1183624ec12c86211255306e02480470096357415b8933047a3c423dfc6090f7d23c621c84371b7d1efe01a895b0ca606745b2472595c62fca101c653175100d60248047009600d44a986c70e4a3c4466d88b7116a2d3452482030bde17c4478894f1266249c6148c25127e085c04e8ab08407336c45b8b4d0096012402387251e2200d44a986c70b7a251c02d89270936095c101892b1a4231440f98c25079602043df4203806a254c2de894719b622d456386c7033a24dc60d89570df6080c29c8b850ea2253c324860b16c9080e01a89530096012402387251e2216f44a389270936336c45b8b071836255c37d8e79117e1ea445a8a49040624ec02d8d430c6a00ac3d18851145e04ec29d84130ae1350e2de89470df639e412b849b0d8e016c6d68c6b09f20a443d18d43126641745174c1b924e080c49d806900ce0a9c6a189331836336c45a8a490096012402387251e2200d44a982570d8e34b26a1c06900ce09a416c833699b7012c02480470e4a3c4401a89530d8e16f44a38f1b124d1c9601a89530d8e2fec39288b70db21b7464185ef129e30a44934725840624ec3928c559266098c704893691e300d44a98203127601a403285ef0bee17c46ad4725808e0124025872512ae16f44a38cdb09ca250c583803512a6080c49d874900ce084447887110606350c63985f7052221d449548f198aa24fc023804900961c944ab85bd128e336c2728943085e2c1c361803512a6080c49d8749033a019c63982911a8617dc495887511e21aba6a1c72512ae18bc01a895317f61b1c4234cdb960e1c946c3895698ab1c944ab85bd128e13d462a88d9160e423262ac03512a616f44a384950d8e1c944ab84f5040624ec0348067126e0a8462a8337046e205436e4c55806a254c0ce82c9194619246c388cd1672320c6a148f18092011c0ee88f08e4b080c49d82b704521d246c58c550e161c9466d4d8b8452080c49d87950b5d341e5a385a898fb002404b4035806a24fc101893b187b1ad4536c79b18ed00d66838203127600d44ab879118fa192c366806900ce29b461e834094db08dc1358275126624ac2f98a6c806b192c3668203127616f44a38049008e012c27a879b1b1608dc13882751e2224ac49385f30069362e37d806900ce0cfc1a082c9052235ae6a687529a8b13d46354d358c0e1792510cd3518d5080e1018a211b4d32161e683c70ae52fee2de8d4497cb14c466f4a21840619240ce8f0684072fec10185ef0b4200bc5f28a2112a635ac4a785f31256059c6424d6b944234144a94a218bde06742fb85f1125628844a74be58bde01a40328d6b12a617dc2f8892b129e09945f24d6b8bde346635b8cf184ce3402101cd1904051f1e42c908a840716f44a38bfb0f8e0b2449b81e319e2254c49788bd14d222d45638d8b117e2d1445b8b07060a0124023804b2196080c3a886fb12ae1aec35e893f1e2212541288d6b046a08bc2e8894f02da09f26b5c5bd128e02747fb8926840716f44a38bfb126e33c44a9892f116e2c1c45e8a69116a2b1c6c590cb045235ac0248047009614c429a894309ae036c2e8894f1b7e0e0c10184869b1716f44a38049008e012c34f8d8a99e324dc6b58bfb03c60674678893f21a21abc6ce88df0f5242ea6cec1e3033a1abc2de89470092011c0258d8b9b3a10d46c550bb8b7a251c4938145217543462de89470092011c02586b10d6e255c788892720df093c8374d6b8b7a251c024804700961be4385871112ae250c6b585351a9133c65fd81e30b7a251c0ce8049008e012c35a8cf1085a432c35788c70e222b1c6c5c9430a6a1d42678c19d0092011c02586f90e061abc664c42f12851f1e66489530f8e253c5fd8cf11b15432e0ce90bd111a35ac4ab4fbb83ba3eea85ec70b111942ee2de89470092011c0258435085a250c49f8535092e4256270856c9b3b0674024804700961be4381893717a6250a6c5c19d0092011c02587530df2) (ReplayFast.packedGroup 6 0xd44a5819d0092011c0258427085236dc38489429ab708e40f74d3980fe117267ac6171f89313609e8c4c99a700d44a5806b00d23602668c42d0d5d3326385873e98ff14d4272856a98cf30dc62cc53b1b65311e12882951bfe2fe2575c1e305de08b2497c035129618b431c892e926f07746659038925f00b44ab445f8d721cf2017c00901b900b601a894b0b7a251c016893f09ea00bc35986c1126e069c4668d32834f16f44a3803512961acc4a984950096012402386c11e2213d422f403189ea31ac3639026805f069c0178035129600c44a9872384e231ba018c1a7005e00c4016893f0b7a251c27a80351296067424a8723119a216459c8067125e01fc22b845d0d2a0d4c36c85ef0b8e0804633492f846e00d44a5820b02ba24ac12f892680cf16f44a3849500d2019c7798b330d8e24cc4ad826305ca2baa0d3c02d127e16f44a384f500d601940d38723119a216459c892f12a6125477986e10d2a1b242f78455129e0d4c623492f805e24bc4998be784ce295e01a8c6f129524be2de8947006224ec39188c7158e06740248047009623c43578c1912b62e8455c47238b7a251c018802d127e13d40ce8049008e012c39141a78b7a251c0178031005a24fc27a819d0092011c02581a70e471c6c72686f914ae250a0d3c237127600d44a5806900ca233459c872312a6096c495815d18fe069c2f7892e8e4724ec391892b04b2249a017c049008e012c788802f17ce24ec615c24f124d2f9e49b804b0092011c7888be7126608f44934be7806a3c644a54937809601240238f1119c6254a397c035129601a4032860517cd00be3978953126e00bc016893f0b7a251c62c88eb892e249a017c04b0092011c788802d127e16f44a384f50e2a217c42c8ae3119a23ac635893b12b600bc3c2892b18560a447a3892698b324dc0258049008e3c44018802d127e16f44a384f5033a249c0428c012116109c4a187110d5d1cbe016893f0b7a251c24a804b0092011c78884f50dfa1c6c466845f90b22ce436e86951802249a018c02d127e16f44a384f50092011c025803112a6125462c8f11126e078c499823f1a722cca04bc085047a07c2018cc59012e16f44a3802d127e13d401a894b033a0124023804b1e22334c4938497010a117c2e3835315a2249c016893f0096012402380311e21117e01a8cf4812f00b449f85bd128e13d4024804700961c8c78886fd0e36233440289270063309411e8cd0805f1c8c3c28275005d00b637e845f12a608a45f780351296117c4a980310e461afc0ce802d012e1cbc21980710d5e306638789368e5f30644a7895b0d9a00c422f8953124e1cbc0258049008e1c8c788827504da24ec4998cc9052a35561668ccf95162e32397c03108be254c01a894b094622e2391c0351296186c03480650e5d117e60c894f006a252c35f85bd128e0124023802d00961b2422f8f11124e126c60e872304ae22dc45a8b07169a2b1c72689431aaa025c79580711ab61c7451a8291126e24ec3888ccf051214c416482df0eaa256a6adc02d012e01c437c86fb1ab6256a6aac0470092012c2de89471832253c36489270936117c7888c1d116e2c1c7268943085e00d44a586bf0e46351e1b584768f4f14e45c2445f806a252c6aa8c19129e1b242de89470d7e249c24d845f1b1e10b436c88b7160e351c23784df0f4e1c6a6a3c0351a8d1e9e01a894b033a369a22fc5bd128e249c24d8d55120e00d44a5803102ba30644a786c90d7e06743d3845f08d2082c1068237052236b46d3c6f91b691e9e01a894b0062057435f819d0f4d3556018803512961afc0ce802d00120d94218822908ee025c0ae87a78c2e171a391c5bd128e1c8c4668b391e351c8e26f871518d623ac391895b127624dc14887a71855352e14a8d508e5f05743974ccf8e2238a260cc031006a252c3028c1898b71c3c3574031806a252c49580310bde316c4a78c1986fa3062664c2290a622fbc6aa8a8c992b0b346fd4c5b806a252c2fa8d3112a500c662d89530062253c364892b192a24cc12486db116a292445e8a69116e2c1c37e8cc90e36084c1648e390ba2256c32490d50eed325621686c9006a252c35f819d0dfa333c3578c95199316f44a38049008e012c45b8b070e36139455cc9370e22250a018cc5b006a252c35f819d006210b46648ab903ba0d942ff8ec69993254c0ce86af126e16f44a38049008e012c387871112b6250c36384e518d6233459c8c9597f61b62018c03112b6194c024819d006a252c0b8805b8bfe179a018cc5b12a624ac49982490d961b6c45b8b0718d6011c024804b0b7a251c2728943199213ec27c84df12a624ac49982490d961b6c45a8ac70df6380402d80310c9e2942018c035129617fc37d804b00621d44298893711ce1c4464a4cab9fe6225a62dc0351a62252a614ca5d119e361a60dc6b10e792f3635e82ad0e89206e40d829e958305c42f34aa5886a2b023dfcd410dc100d601a8926805f01a4033802f005a42e41a04747852223ca01acda70e8e255c31785bd128e1efc4a78bcd14ba22f46a18953119e00d44ad8049008e012c552829118361c6c27a84e5199224fc4a186b518523c4414a8c5b127530a6386819d1955306e3a38d4a954b1d1c4ab862f0b7a251c3df894f179a297445e8d4312a6233c0ce8049008e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b4403289b497ab1a7c34d8bd50ac2310c3b7840b0952121a621c5610dc630661bc8f6a97ab2aac5ea8c1913a60ba4173806898331e0435b8aab17aa267460c89b1052a1ad44f08693185627dc27a8c35a0fa2fe2615c02d0d3e1a6c253854f09161dbc7b58c21825e291a5eacc190d6a1adc34f86d1131e26a45ea8ee305e226925eac2e9025e158c4d3848b094e2f544d64c19805a1a8434f82f705ea00d4003800517b2366c374823095572aac599c69b0ac21dcc3bb86e308163daa555caab0f022cca60ac353073d2fee0df8b5a97cf02ac2454bd5a0de25825adc02d18292cce34d87730ee21b44350865b157300b42b18e97000a3b8c00c801704692aae34d8aab15721dcc2b1865b00d12b46061828e95731ac450486b513c21adc4ce87830f0a2a3e54789f695571a6c3c08770951f25bc83789d285a70a5416949578d9a255a4a9c25b12a5251e24d8946927f1afc49f4a578d9a322a490c1e5124114a601680fb007d1496292803b0a510b4e14c82d292b7125c79149578e023b024a9c49b1c8d253e3618fd292970954690414780be051a4a3c25d16b524fe31d8f9892771aa45ea49338d6e2aaa497c64b2139249e32b8fa291d71c0c7d047bb8e1e379a391c70b20e5089613482248b7b127c7b742298b363ae20d3c0751f5d067617789c280d70e7c1fe83a280d300b400280071239019e0168005000e22ea032c2ef138d012e5d78049805a00140038916808f04c411a4035951e00b60258047009216f44a38035129601947888067005a1ae435986bf12ae254c49f84f504a212540d388cd188d00b601a894b0c2a019c0258049008e01947888c2b006a252c016895700d2360c4a9406980d223ac49f40698f7616f44a38495005a255c01a894b033a01ac034892f0d2217043bd895b0d8e1b7445b8b4d192208a439147bb806a252c0ce892f0b851c8e0258049008e01947888035129616fc3dd81ee88f71f9442f402d805a18b452b893f124e019c0258049008e019478885bd20de251a033c06712a611ec0258049008e019478880351296019c4a98d31127e186435985bd128e06744938497010a1c8c4ab802d09ea18b42e0835315a23092495c2a720611cbe27a8ed880cf00d44a58067127e1afc475406780ce24ac49d872f116e2d344998ab9124d24ce0258049008e01946718f108e5f16f44a384950096012402380651e22338c36e8b330d9224cc397894e80cf012c024804700ca3c4449d85bd128e01ac03482551c121c8c4ab802d0c5a295c49f849500ce3b24363895b0f121a42033c02d0c5a295c49f804b0092011c0328f11116e30d40334ab9809601240238065184a3c4252bc035129606747ae47239c1224ec0358069125e1e543484067969a012c024804721360196033872312a601944958a5704b624ea52bc72312a6019c52b806580ce08dc01a894b00d201946254a579256092462a472380ce11ee11b8a5680cf00d44a5847b12761c8c7048066920f098c172822c80cf254c01a894b0d820674033890691e317d471c48eb845200d47a7894a80cf00d44a586c1033a24bc2e08d05006a252c0ce86c1125e17041af8dbf1f8a1a9c35286f911d6012403388f1126605c436586df117a29a455c894f1c7230644ad4ab9833a2aa2478c47b127623ac01a894b04c602a44908b7320720b244ad837d1e4e124432486e10a622b243ab406788f624ec4978ab911e222dc0334ab9806a252c0ce80491f8a24ac2fa81711552253a478cb07159e2fec1a986a70df223ac01a894b0d8216f44a3806b00d2098c49786910f2a255c27a871f08ba0a4403f820888f723ac01a894b0d8211ec46d88d9167223c461086a717ce254c5fd835306d624fc36e8ab91ba2255a5f3cbe7126611ec46d8cf71a2e24bc66987811b013086475847b11b62ce4478803512961b040ce890797f60d7c4838da697f700d44a586c1033a37aa478c035129617bc30c86e112a511ee01a894b0c2a23c44ab8c91006a252c0ce806b00ca2fec1d1839d08f60dd46da4bfb984224cc5fd89530d9623c44ab8c9111d600d44a5835306d60d7c49f89070dba22dc56788eb006a252c36085bd128e0674024804700961abc6c784271886250a478cc2112662fec4a986cb11d600d44a586c1033a00b436e862d116e38242e0835306d60d7c49f890711e22ae43574d819bda256a682c36b127d2fee01a894b0c32308449986c10b7a251c0ce806b00ca0124023804b09521bbc1d1835f120e2fec6c7877912862e844ad4bfb806a252c30c806b00ca12a41d1835f120e30844998d05129e1b44360819d00d2255c016862d11e21abc37c8c1912b60b346cc868a91d700d44a585bd128e2fec4a98d3111d624fa610c035129630842498bfb12a6099c4844c21806a252c360819d1b020dac6108957005a18b430a85c0984300d44a586c106d630847a64d819b02255c016862d127e16f44a38be712a600d44a586c1033a38242e0835311e236dc55c88b71de61b1c364895b129e38a63298f26957316f44a384f50092011c0258acf08aa10a455c4e09806a18544a54d81806a252c30a8be712a624fc2de894703ba00d44a586c1033a0124023804b1b02363c4a184e11ba21b7445b8acf08aa0d4c6f5c92f0b8137460ce86c712b61c1c6d3c8f10d5d363e3848e2c9b03) (ReplayFast.packedGroup 6 0x36f62f886c909c210a46de4d31825234c25d7ceb1175e22d4563872713460b2486a892f070a267286acbaf116a2b1c69a899f0e4e268c36382c90d3a24bc6e3899d0c92393a865c10102a52f3e26b83d3179d42fe2758c6aa1771c043aa4eb981f2164a758ceb90d3e3c44099812f09220df4758899c9d732ebc45a8ac70e4e268c16481c1037a3ae4497899c9d731a745d44eb18e4e268c5d788b5158e37ae164892e975f34d44cf872713461b1c34e8baf09263ac436d85ef12be126c24c8eb9133226546f586bf0382266c5b290278be226726f5c69f1e22409c6f54f2186f2121a758cd35133e3ac44af8eb98926126c24c8999132a15341bc8d7c9d6334d4790899e9bd704bc2454baf805a37ac0e08baf133234d44cf872713461b1c36c85ef0dba0b24496869f0d3a3ac45238f11081a2e642038491133a320c380892f1336236c46c86bf0d722c1c4ca89a112be13d412e824b2176264c4c7842905b202a46cc89969d6334d44cf895f04ba092c4c982e3131d37ae5d789991a6a267c39389a30d8e1b7475c899d1d6237ac20d8f2192be097412589931e42263a75ccd35133e1c9c4d186c70db217bc34e8b64975f34d44cf872713461b1c36c85ef0dba1a7485f90cb133a3ae45d790d1931e092c4af50cb9a6a267c39389a30d8e1b6436e90bf0bde17d44bb895f04ba264c0ec8e18a17f00b434f81c1204e12947b58c21091542ee42c871b08ae115438f90b9879603c4851ce43106e0d6280ec6fb1e473aa44974baf8d3a17bc2f382e3175e00d275cca131e463a7a758c62d0e4e268c1648d35133e320c4cd86bf0d7226544d084f50df62e444974deb9a6a267c39389a30d8e1b7436c85ef0d0e1a2c1928803932609744af47278e4e15844014dd1916e36d63828afc90071c9c0998eb88e4f1c9c0e08dea8e4f36d47588f11059240744018dd106f21c9a84ec0db00a11c9e69a899f0d361dbc3c4898f142617bc3c389990d3e1a742f2899d0be2266c35f89951de622d45248726975f17bc34e8baea03b34d44cf869f0d3a1b2c364898f133a0e1480e509b8dfa3dc2846c4c3097a045c0634803900637444c748039a6a267c34d876f0f12284c40186daa0fb154c53a50738c461a4264ec1cb0d191cde016907d0e021ae44cd8d35133e42344ce85f10d8e1cdc29890730b5e18b456f81510c960cec1648c9d0eb541ce0168b750af63a1e0eb83408e6f41f4743802d15be1cdc0a885930cfe0d02743c02d20fa1a7c2d78b7503ae0d0474383390b0e162c8398a47090d42360168ec12136075c3348b752119426e76086570caa3c440a78609084a1a4439c8737067a04cc2c94e87805a053c1a0833f0e762a240998e86a11b16bc83ec2a7132141ce01687371f122dd2818c02d0d121a1c0eb842316ea2a242d74ff7814e0132510c68f0d1210443168a210ad5066e016819b00453fce06b804c9a931bec63586cf1a913d6e37d8c6b171e2e32723c6a1026204cc1174ded82d22f8269ac6b71a6a37b43c085610ac63c443dd89909bdb34d43c0869b148237b43b94d359c8e34d435b869f0952122c7b583791e22048c7ad89990f322bba7adc69f1a6a12a424586b71c8e3dac1bc8f110252268c6df899d0d9a192c35889a10d6a2654359899b09ea3e847ad869f0d36137426b83a509be2a0452c8d869c8f3fdc35b8ec1133a12a435b89a31fee3fcc35889a10d66266c31786b5132a391c4cc84f518d6233c2fc8d350d3e1a6c3258a811f420e9429a8f6b0916265c1ba84dd00ea006a7fbc6b70d622684359899b0c5e268c35a89951c8e266427a8c6b119a33b469a8657133a12a47b58f4f86e2232a723cf4f037607047234faf894e121a723c02d0d6e1e6469a86b30d421a6c30f8425096216343488b0d0366391a7a7c7991a6a1acc25384250b1a187c016868f0d0e072c5864ec18d3a3c1a69ac6b713461adc69a864b133a1a747d78f069a6b3ebc7a785310d6e1ac44d086b313361a747fb8ec11f423c4436684091a6a2672813c5510a9a3c427fbcfaf1e9e14c435b86b113421acc4cd8fa11fe71adc34e86cd0d9e26744c786071fa705bc2f34faf9e9e14c435b86b113421acc4cd8649081a3b047d08f110d9a195c4ce4fa395fa23643ad4fa18dfa35246c34f4f8d6e1ac44d086b5132a13d47a74ec18d6e1a8434d8133025a3b027cccd871edf23344428c0a9e9f26642758545132d3d1e099869d0bce179420480349e472db44c74ec1851e264275ccf111d630bc44c84e47850e2642716c64b1a193826016861f084a12c480c858d04ea008c7ea83a106862ee26f6c1c10d6e37ae32c8db51e21379e37e8da69ba30bbc4c84dbf86fa3daa6dac2f31321369e7f2871a9b331a7c34d8d8389ba134c07f80dc9b0300e42974d3180ea0372693c02d0ee630843b74d21805a00146cd4a8f93c22a3c4ce4d179a4e277427589e898871e046214d0587a60ed2671c8c909ba134c07f8cd387ba14ba648c3531985322e24b814510ae300262ac1690459311e042824f2145310e34d8c430ee2196c6234c438d621a6c62a876f038219646218c2a98ab04cc62a8561185531563dd89c6989704c45fd4c478d621a6c3b98b330ac630aa621c2f3138d30ae0168007000a22c25eac39f07420f5c1b74aab8f061a6c6158e8080cb1ac45558bd51412)) (q (ReplayFast.packedGroup 6 0x22dc56787ef15620e5c4f38e4509c2226c22b8a2d097d47363638fb3175247243648a0b239718242f54f838e7a452c7c151c9826610340e091c7800a001c44d4ba98d8e3ecc3648a0b06fa2ea436386c91f66282c8e2889b086e1244097918aa38b02a421c8490a387088410451c185c600d40ee826305c246f66908230a31702a4115918b237346442f64ba98d8e1b247d98a0b03ba46b44c68ba906fa46f40549191237236ec35784871caa1b0c35e89e71422124c7d986c7140a25d412f86e1116e2c1c252910313f946fe8c585eca37302a48dc51bd892246ee21c91b9886e226a5d4c6c71f661b2450581dd0d4a46dc5d491b90706178c86b889aa37312448c5c6550cae34825d4c6c71f661b2450586a3175246dc352869b0d4646b40ee91a5044605bc0548c63090e462c7938912a31712848a1918b199546de35291b5815646ca8d1c68f0d0e06b40ed4fb383ba3ecc17b80ab045e099411a856300a6468c3bb91b102e5468e8d180ab0ac61a948d9c37d092146c62b180ab00a6178c8bd8491087201328d7c6530f121dd28d6c1dd04ca38128d4c383070a001400d51198206054a7d9cfb305de1b2488c89c2a33b0774132916ea2333ecc17a9119233a1d8c3b285d7070a45ec248843900a1175e89080490bae1aa4248519da2323ecc17a919d0ca6408a8cecfb305ea0bbc2b090e4a0471dbc81186a309220e140244fb383ba446411a919d235205bc5ad85531f6646928d4d11723471b2487d519d83ba446411a8b730d92467429891a912de274c4fb855913da43ec0a2849b0d92270c8d18286a3571c8c4e151a982de469e2b08b5aa33b077488c8235233a05bc5ad865d0eee1a948d2c16f18c612428cec6c921f61ddc8c7c65917f544668ce9119231d468e3498291055a28248d0c4e51a6d446638780a903ba46842ac828f2232359a8d0d19b22f1463e364918f13850eb61d6840f07ae0d428cfc2b502a938be3868e2ea33b1b248c7819ca337196c32c8d9aa3330dfc028519783ba099462a518f815245f48c79195a32217b41c18016a32700fc1b6846ea323167400b518fa2fa02a40ee8223045605bc0b68d9b1f6a158434d8f271226337c8c6cb1d2317026401c8162a31322dc3179187960e39328c2c5e702de012a8c1c6110bd546060b782f51d621a8c2f6517f82de0bd4116517d8cba197c6904bb18d7a2ec28bdce97086e12428bcc2ef0e1e1dda8bbc6bf21c52d8e5b1856ea2eb17c411f86dea2e70ba43b851718f761dc432c8d20a2df05b4118516d893230728b5c6db22d3095c4b6516789d6130a8b2c6830cee06d2792c2b5056600fa107c2950df620ac46688db061e35ec5fc820f01de3c928b1c26d004545862518d7ca2bf1c1c3be8e80a2bb1ad431284af04da1bd28adc6c90d9626c2827c26503ba413a8acd15912ca09144b0515984ba092c4d34fc38b2e3f0c2c651578e0a26f28a7cb130d76452c8a75155895e454e30f8df6a2a30a4459689c2a29f1cfc39e85211be5433e32590cea29b1d0439e914b8c7e37ca8a4c4f114a11a063408590a28f0a3409580dea28b0a94151803ea287180c025514185620abc01f513f8e821cf41588642a27b0e9c528513ba26e2c4c89cc2af178d44de3bd8fdca26b09ec1034fe38f263f8a7d9c6a50aa63eca899c2d9045944c61208aa0957f12cc48f8abea25f1aa4519512da25a26142fa89fea25b17c42fb89868297280c2fb898a805b00b40a54fff805a3ffa816c02d2059413e016904ea0ab00b482a4fe3805a3f8a7eec02d1fb9000601680009be700b46f94de3805a378a6cdc02d1b35190e0168642972700b45c94c9b805a326a5e1c02d1785318e0168c62982700b46094beb805a2faa002c02d0009001e01680069d2f00b474b4bc7805a2f1a5bfc02d16fd37a60168de896eb00b45ba4dc9805a3722480c02d12012c4e0168b12961b00b45864adf805a2b7a55ac02d15692a760168a9c91ef00b447b4a89805a2a2246bc02d11ad29560168a5494cb00b45324023805a008a523c02d148d00fe016803ea25744ac50186b1140144ae35c86b3141944a669a899f0d822802526c6c90bea293436d512783de07cc2d580f10796390a892c6090caa448e1bd85eaa24300b45ad8005000e006c2f542038ca6080c2f2837b0069447e2f885a4a23b00b4288850d007d446e0d78166a1df10b40f1870f15da153c24f80a901561ddc243840b1a4243bc147911981fa037a88bc7871d0144560d8820ca22700b400388a69bb300b42ae855f1bb144463b88bfb0469443e016815d0d823f142e383df209d29ae5358214a21b00b42a7870f1d021dbc1798a472217121c2478439015944263cc8c76a0a700b48295107835e042c1615105836606c4102510389ea361a880c0ad092143fe016843b007e29541d884d288b3199422c50fd805a001c4324c21805a08c42f48c210bcd43ee38789c2a1f3101c87bc43509ba2a9426990f581fe34c2879d0f1091610b421c8098a1e301b405650ef8e1e421a744c1331d1143b635585e917ae06fc0b850eb805a145c28d803ea1d3439c50886ff13e5439e37d870313e143960168005000e218a871c02d06d63c342e085c712460f840d8803ea1c309d43cd8e109e5b1aac35481311e59437e3088aa8a1af02a411a50d583ce21fa758c65f0eed) (ReplayFast.packedGroup 6 0x127c7ec80a91eee16420cec6c9044a038c24085dd0da606743bb87730cb619643c48069015609f46c6419d8d92067274bc6c9044a120453c82f51d2d411614a890d97f22334402890c9e431b242408225208a3c844e989c30e1e1e2468e4f218d9217744ce80e3130e09543498f20a08b1b2424082251412411417a8a78a08b1b24112848114123a5e53c8a7705ee01a2596c70f051d08962ee86c9133a038c4c38255090214c42a785630ac215644fb806913da089450484e5165a21e445b8e9712dd3c8614a8d5117f13a5e24d856d0ad61b840a284110bde274c32d878903a21a3a596c6950d262c1c3f7871f097e0a444e180c31659089624086c90ac2158c03482f502af1c1c32d815681c71204364919501c608942b1856100d246ec48e422581c61b24112919513c210b4250848b015224720cec19d09012bae2508f2081c71b248ca8481033a1b248ca848121f61b248ca848101c6274c13490451d2e05a457589c2a08b1b248ca822513c20dd48a840e38d924654240822513c20dd4822915f13ee038c8a8c4a11af9038e3648225232a278435d8009085a17744ce84810ac615648d091511e56038c06f90bd0a460d1c23b51a18d9225bc12b91a11ac221ea8d0c6c90ab227b42988145093605e41e2856d09ce095c364894d0f861ffc8d08b4d1052362a8d0c25703dd466e3ff8d8aa08b46543648481044a27844b78375001210b42ee899d0d26282414a90450a62153c2ac89f713da126c0a291a0a08b12443bb80ab2335406e0a282951b15304e0b4823497670bd417b80068f5b15f43d64ba98c220ddc51b47ad8af211ba3b6c5d9122a0bd43b491a90bd908962ee822509021b243b6899c844b12043b6822504ae1b244b7422589021b248ca822512de2ea45d98a090f5a304c4fb47ad8d9212048ca822512de12645d48bb3141243ec04280a90d2a00344e9829503e220243d684572116137c4f6843509a612942438349002d304e34a872e97531a542a7855913ee2ea44f64bb38d9225bc04e89c30d9212045d989d309320bbc8af91d913ed1f968e2856318251f5e003837f22f508963649195044a24743649195090210e48dd91c90ac6122c25289f705ee1b248ca8481021e05e43658695124225bc134849913a605148378a090e0e1f5c26f84e1203627b23ebc0851802217c3f280bb208a028c3eb87b2a39300141bc8c12a377079417a816921ad089636484810d2a10dc1ba848d092245ec55284a50a6208944f6896f13ee274c2708c8aa32b1db424051238cba448a3b6c61102da0df486f8a370bd61aa448a8e470ed945f61c1801a9c8f02ac8be4c13a38a158400249158bb208d486b917d2329176617b8ff489031b1c8dd86c70d92282c2408e47015602a42ec816f18c62d6c44d8915090d176672386c70d92282c0549191090217642ee86d306fa437c24385ed04fa4724609822ca3bb0a541874efb85d62722723c6c70d92282c77d84818bba1b1c2ec86c914161b4c7238383090211f477f91df23ba09f411751df8d8e1b245058e4707063bfc23e848102da08d48eec9c9070a37a417582ed0bad391e2ee86c7134617644ec8e47013a11fc4ba849304a21b1c3648a0b19be12944f389fd23b3311c82387de9c8f124c2ee86c7134617644ec82510d92282c2488e47156225d44f391d9131a39545f98a710dc14766308816d0bd628dc8e48234a3732fec2f44e478d8e1b2450584910bba17643698e46943f166450f4e478b3217fc5cc85e90bca05b45fd91c904fa2484723889b06be3b1a2ecc5dd0d8e268c3648a0b23b246e40b7816d131a09542ec91dd17322d6c05589750922378c2ad89fd13e6268c34a8ab123a9477636386c90c12282a8eacba913cd17662ee86c713461b2450591b902da263412a91d90b3a16642f085d91136281472a80a9091a124c37088b7117a2d1c3fc85a7181605fc3168a11038a1e5434451b9a3b21b1c3648a0b23721aac30485e8a373476436386c91416476c8ee91c705c2195c8ea91b90469477636386c9224a282a8edc0ab05c608d28ecc6c70d920df45054cd599aa22da609c6c71825475e1c185eca3ab07940b782e121ad474e16c8288a3a30b8c17091a8a39f05b4134860b1f65473655891bf815246427d9cc211845391666f84a107fe2f6a609c1e313912ea62708ed890b706e434645dd8d921b1c7d98a0b06fa1b1c7d991bb175214c43648a0b12ea077434a885b235a177444d80a921ae1234578816f1bc6124c4ec89fd028a2ac44f38c13000a04b42ad807d13e601fc270885708ad304e2988557081a27cc79384e11caa251a516c10102a917765d486c71f66177409886c91416167448a800702de46fa48ac6c70d92282c2ce840d1e0d177636386c91f66282c2ce91bb10b646b45d4853112ea077434a8693046a1234578816f092627646f189fd028a17745eb840d000e156c4f98ab113ce13844a3856d1caa21e41af87ef06a20e9425e45dd92ea27f429885ef0bba251c2ce8ab1072e279c72284e10092156c4f9485b8d8e3ecc4ba8ba90266473401a854d13fa126c11586c9141605bc60989f302da008c1ff821f2392077434a848d145a2f5c2f2889b0b3224545028e5513ce13841ce835310b528b636389750a9a27f424d898d04be14c43648a0b0d2a1a4c2f785d90dc2))) (q (q (ReplayFast.packedGroup 6 0x2ce436d91f4805f00bc2688918976307745d849199192136490989192476155c26952139192484a925c55d09a648ee21d843d00a1484e21a84da89a30e2c90983970d4a13442434919800e001448c836ea42700bc464921309a9488e2ab8006a42704cc3528557000e00141cb8bd898f71e54346402fa476232492184db2446014c017860d0d6231ec47c8744805f48ec464924309b6488c269802f06a6484a924c7011391484e16485ef139227044e287012425491e0248a070d9a283a017c05305ce1d9439e85af0d7a37e407e802f06dd488e464923b2486488c269520780de481a922c6fd138d488e0dc81c1072a0b241a985ef0d1a1d94304861f2436488a921c43b087a013a91dc61f247549064dd89b9138e26fc4c8923fa0de258a91ec04913ca347c4fd4e2b9c56284291dd23b0e1a1a8c1c581bd038217b438486f905920d4c2f79223a4220b241a985ef2446484c866523b8d4a47e291cc16304190b0e01d803d058548de4e8829513353ec67d888da920b28144d189b7131a282c4ec8e3704760a544825235a42e26dc3688a0aa46722d456387551391487690e922924631d54564921ea45f04cc0958a5309a948b69088049245a1d548f488db1f622ca2916c9fd23ca48ae24d8974a453012436789b2a44f456436d5225916e22d45a38ac70b5647ac3ac51ed8092284450291ed2441488e5029213141d43364ff90cd125d486637e9218a443263465089d8a43f271474ece9d0db548764c68a0f134609544c68a0b141e29344db521b9baa48663808a10a42f1b3436789b0a42b1e7c3465213809214c42d58c5111022b1c3aa8f739ee6279a908cb7b141d483e346920d8a8a1e82905c88114ba2b1c45e87550db6283a26cc1330256135626a86a509b148264e3897b23de2702903c0fb01b94816203868c9e6f3cdc8b05203938a012436c8df1116a270c900cac7125d47fe5a385ab138147f679291fb84c6081a8fcc39723ef0e2c24351a7a34e277a8faca011c3e28328f9c6c3040d0c86190831d0d1947c6507898d142228144d191ef8c5e252a5bdca01140e28344978b7b1c3d47b65398e2aa3d347a48f58c511e2947ae32589fea3d31d4c46d8885167216ac36c8a00a3c3478450851e798a228128f2ca0f140a478e0248c50a3c3283c4c68a051c6e268c8efc049129547261398206a377074c0da4b9d973a1d528dbc75516f616928d3c4f513e9468638884d309b21a7c13f8744a32b1bf48c0ca350e36272c27a89cea2f701246e3517381ea21b2865c5051f5612ac212879f1eea432c2c74bad8d46181c5d64b4180922d028adc6151eb945460f3828e9de701247794f73892a15144fe4a5f887a297a47bc7971ee623da8a1c5510a9a471a7c8c79f1f21449e0ec860b034943ee52a82b90a2a142446182d901b2055419e50e3857a19047414f438d7a077c7a14aa7917a29a42e883f7116a292410b821306e604645535023885e385c7bbca5309b53c8630b910e928f12ac0ce48238d821abc0f0801a8ed3121c24784370872005a3b3c69d0d56082a3afc439014e124236ac15904091b2e0b585dc85af208c16b46c78b3218142f345dd86fa460a024c6c70d9601244db915b0ca617744d38789128e1a8c5b5877122e60b9c77145dd8d8e1b2c02489b70ece1b542ee85310a9e158c2b085591d2e26b401a89ab02ae26d427287688dc306f40b845dd8bba1b2c024915b0d8e26dc3b3865302e206f4370475d8d8633422eec6cb0092456c36389b70ca617743b3804922b605ac30586cb0d8e26dc61689b50daa1d7c3ae89af16b646a45cc86a9090e124c3df46d58ece1d7c02486cb0eba26bc8ad86c7136e194c2f786d50bee25e40b5837d16ca3fb4354876d135a391c4d48e97185a12444da809d014e440c4b08b5b119a051420d87e1017e103c00e88c907393a5e2b191a69c8f337c55885630ac234826c6c37d0bd5251e365804922b61b1c10e89b68edb1674459476b8e0e1daa3b3c6cb0092456c36389b70ca61d9c8e5476b8ef6453a3b4c0490d96251c4b0476780920df48ad475f860a01248ac475d8092456c36386cb1c5226da370c7770e1e26922eeca67134912062cc9142833b1afc2cc860321c5038e0968c268093067424086cb0fae1a8c35286a701c601242ee82f505ee1da4811822b0ed917763ba8e47046a46c48d240498d46158c2b0876b0ece245402440e389021b2c0ce87d70ebe1d742ee80e306fa46022eec481033a1b2c3eb875f236d038e36585dd090206743eb875d0ebe1c3c35286a32352121c2f2899101c61b8455cc2551efd1b8624086cb01c606743eb870f12f61204365819d0fae17bc24986e1116e2d3445e87f9168e1204387819d0c0606144e085ab0b4e0f2c893883712c62fcc1ab47d78fae158c2b08d8d0eca1d8448a8ab90d56012248ac5630ac2366c0b789150d5645f42f6491582de24526cdc1e5000a05bc86b4d8d8fae15842b186530ee20bbc17a90e48faf366c3eb8d8c9b3747146cd82f505ee46a26cdd1c503ca1ddc2f190d68faf1f5c3bb8eb11c8e45f4248917b0d5a006411a47d785ea0bdc3b191a91b3601442ce87d7045617b26cdcd9b0bad36365b587730d930bbc17a822585ee43920cec4810bba1b241128f211d2e28240ce84df0d361c344f684e509d627dc4f0878715da) (ReplayFast.packedGroup 6 0x484e017839507161cb47a4850f0a0a10bc1cb82fb0f42216c8c550c38266430a8c5d18b060204bc099848ea3170bb48c587bca40715648f48a470edd47a62ac87bc8ecb077c3b24f49805e18545dc4e9f825e348254ed05305191cb62ac92528b63092452642fb8e5a0d7c17d43218a1600fa17dc72d06d6494c01784c9098e1cb42dd85b10b720f741cb8f490716180c30e8559064229549098a9d05f50c8692381330a620b242f792590642271490186db23d23a7a92cc4c70a8a14bc921925583c22f62927d24f13cd494632485eca49f24bc4f052438212042c106520f84ca483a8fec0a9002d2a7654e8a89064a06d28d0c1dd23f9431e79282088e5b187c017872d0a1e431c26f82c906a617bc30492472341216e0e0885aa34349144e089c70c5e4682911c2630411431e2ac872d005e118492850c380aa04ac52984dc8e5b00bc1ee88c907160e545dc90c7001210ec1cb8e7321861c2426e8559026610ec396922298f7075c63d472d838206e463d868d05f61cb4909cd8f044e1232861c02f07ba431c5dc8395071623241a990c3242604cc911861f246706e40de81c10a620b242f785450bda491c90884d10c461a343d082e11cf5484e017838b17720e5c21d8486a3431c6c46688c7110a2b1c71585a523d61d4a861c0091ce610ec386855909b939ce07f812b01b91d96829820c8637091436d4303886a462a13fc9af049625b2017c02f0b7216ec73983030e2209fc18d845f0e8a0abc15882a7007e0f448d0876521850c6e017836b005e186418d51e799de24ba18dc02f0b760c0c13f8e730b6216e416485ef0636479c16c9257243210d490585310a8a155c8e38007000a1d54453800b115e236c59c8d1ea4171c4452f921309a5479e2dc85b1063639cc861d0c3060109fe38880570372490c5298bd309b6013c13f80d306c6482a202c005080a2f4a861c5b90b6228fa5e9c711087a430a51fc71117a513663888a5f2426479a18dc55909b10c0e01785b9147e0c0c384845f06361d12860cbef09464302181c02f0c320c0a918ce3913c1487e71c8a08a43b069c2485203a4ae487a190d24524650c0e9279255248a00bc16483210a620c0c90192450bde187490e52038a62495c2f7860524622722181c02f147e493c92a8e730606490c2dd85b9072e0e2c1af8bd9091a07840368316864339cc18192430b6216e416483210bfe17bc1c59202a0cf419c4e15203890e124c9015257809248a45075255947e39cc8f49253872e49461c587bca49f00bc2d885b9249e10ec21e8862a49f1c342ac8320a49b3a7c36d520b836a00fa51fca3f1ce60bfc92182fb005e0e5c1c5835f2416123291dc1dd199608c251fc559147d48be50886cd141148b649789d2947f1c3451f922d087610f4921804d05f148b626b84d30256294c559c05705f128fe386802f0b7616c42dc82f706421ab421d843d0032005c909823109aa481c06e80fd1e92083430e827c89b31c3421a83218d5e135c2698079242500be16483530bde00bc2178e7306421c4481180db04fe28ec90984d309b20b6c16c82df243214c42ab91c7000e30ac77188690d9e2aca26cc02f085e0c84388902301b6484c269827f14760a0c73985ef09b228fc180835d009d4896325875a947f10bc3888a3e89b31c4417582ef085e136435a86af068e128c5ec44d986a614c41648557006a3484889823100921362909ca53068a0142190c02f1ce60c843849023240e0e5c7a5520f83ba082a8dbc49f233131b6325899c89b308dc26843218642151426c4ab38c5e46da26cc02f241e0c843cf8faa88cf098c4894321a41e1364922802f1ce60b241a985ef15660c0c0e081bd037231b41ca868d0a621e6c909846708d211f419086ab0bda48b2909c5311ce60c0c21782c906a617bc304923524221344909847307160d74551806d009d484e3618baf047e2692559d20f09b200bc7398ab323d30b842ab90e4a0430124810518b8aae001c0028bd89567462c35a879b156611a45f7518b9ce610bc17083530bde462c8cc8493248e4914164921123d21b628ccc48b1afa34840549198a31746a48c58490a41f13640178e7305fe0bec1c5835d1546482e054804e9ce701549174c6d805e10bc02b805314a6135490384d30d360e5c23943218926491416483530bde0e5434683210dd60c6c1048c6d0c1648449238e7323d322dc5a391e91c5531b68f292291382271c4e2897b23de264248cc64b141113662ac802f0e1a10bc2698a5308060e5c3de402f805e232463691a11232136491188c9072e10d438884db01b62f62636c02f1232187c63688c909b20b2490783530bde482c2988557238e00148898ee324521344311824921f9483e63688c909b20b2416c83530bde482c2988557000a019c88980490c46134412d90fca4171c4446491e7886a134a636c711119213641c5924b1a422a9248cc02f0e2223241c582c9038206f416d82f103720bac92184db09a6036c13f804f068e24645e687450b5e1ac45d785ed143248d4298838b06a617bc3c98c6d013a123424991e7141e281c8fac701219d479e36d922523cd286650c89b30472275250cca13143131b663691f511b642ea8faccf716721b6c10a89b298db279c4fe8a0f136e31b468f4919872a187c90744d1a432482c715875511b6)) (q (ReplayFast.packedGroup 6 0x16e435e83530a6217bc3bd87950c12188c924924725a24b344e2446790fe1c3437c81650a621bac2f78cd70a8a0d743048623248e119c6f889c506c24aec46d88851672302c91e44678bde0d4c37c870d19ae18243118a7306b600bc792868324be1a9c34d84670202394a718c6a71bd9335e29885ef0bfe491c94d89c890ff156443f4b7b892a26fa43fc02f0dd605941a2835f0876136c0048e3101f200e43f988f923fe14c41a985ef0d06182431192471392058c4e2925d252e4b52341cf010bde271411b80491fe116ee4e4924525350d8694c875082cb1bac1ad86eb0e220d1421d84db01a60594017803f055e29fc3a241658ab21bac1a2871108761fcc26d83610c120592268c9b3059a27520b2c0d302ca16ec26882a1241913462f7835305221a0c335802f09a20d6c8a244d1a59e42b492392190a621e8496684d10a8e001c0b481c28b770d8c8a2920c82cb1c440178cd70c4616ec0b2835b10fd16ee2dd836310ff459401f43618dd60d141a3871108761fcc1a1802f10fe182c1b081df050e414c15482a107ae4ad45bd4a1b94360914124897c96f7001c0ed920a86c321fc30586eb068a10ec38884db0fe60d7c069802f06c2155c003865716f600f41eb918b058d2dee43f86eb08760d1438887f309b6034c1af860b005e0d842ab80070cae00fc0d583950d190d860b283470686494c01f83d706c21b144468b7b256b195c34681b70bd92dee5bd8006a4a70d1c9298007050e078c5bdc171259121fe3758711005e21fc0ef835b256921fe92386eb068a10ec38884db0fe60d7c90c80d30a6200bc1a985ef072a0d6c1ae8623007e4b4443f816516f6001c929c1cb03692dee298840d1f124b3414381e316f5482e1ff840d0d1921fe1489145259a42b2268d2cf215a491c90c925309a23b3c32592c68dd710d4396920b10fe10d439687111dbe2f4c96c86b10e7a1bac5ec52d98e5a4b6443f52db8f021eea96cc55924323b7c298860717a617bc44d891d25af1b3486752d58e024b32969c64b130d4b465078f7323c94b3e50292bf14214b3692688b7168e16ac95d52cb8cb61e248c550ad941a4afc500487f8c1210d439690ad005e17bc90585311dbe2f4c453887f123a4b2c02485591136192c3808ecea597005c00c8237047e08cc45952c9881210342f652c793a60b344d852b7828a25ba856d0ad0e5a1c4401792b6a19b26bc4e882cd21994ade0ef92b6a58b0b34961c62f13a14b061b68764a573077c95a52b786ce4ad2856c72d03be1c4401790ad07ba4ad2919c8bd14d2295a856c61f25721cb401792b717a60d4c2f790ad24654afe70f8a2b18e54aee500898513a247ac95d5233914e002c43488af009248ca95ec9e112fe272c71689a896f727545bd82cd136547b68f68a0ea15b1cb401792b70e2242b295dc25b1d9d4ae6396802f03be1c441b492b4a56f077c38883d1256b414c14352b38d9e2692958c09317b14abe0b7822ca55b49c481c4cf999f237ea955c92120cd4aa62e8899ca54f10bc8ff902314a64a9602a9206a4f349e450446638e1a1e0c33152a3890e0dc452b52a19392264480289b8a53f26445fc89b8a53b4a0c4c850ad886a42b2396c6150e594a6e86789c2a533192c4e15297846e081294ac1511a62135a949c26912424a225d1c53117452ba621a8ae8a523271c947d281137d4a3616689b8a517160c19e5289802e006440e5287934609444ec528583ba09941035283852a26e25b3c0fd16cd23fe08388fe9d5b3ab44a2528189ea26ea93fca87067949f613d8912a4f717444e1527989ea27da93bc23f04ae2582235c46b177149d603a8016a4c31a84930527382b247ca938c06d002d497692e89c4a4df101c529526d80923b3a935c9b9059a2692934c14f1ca129ce4e289c112f626444e189c904aa29ca933c48d00da2f62539cdef14e6330a8ffc4d324ca136a833c017045d1cb639683530bde18248ff888f20cd49960969206a4c7058c49b525da492497436d4ff19fe21b6a930c16f0469497e92389c51fe239ec36d525d916e22d45a38ac70ea227043258e1f1411496e8fe848ca4b327e44b8849713c5494e5098a19131d38ae3538192985328145088c291c55432e60589c09fe322dc5a389c11c3e271a337c47301263fc433790caa4270e2c4e352118c962d028c5c1d10d19314600280dc8cdf0154529438b9b0e2702017c61f07160d7c01742fb837206d2017c38b06ba484417d802f14aa0abc28486230c120e5c1ca838b06860d1421d871106a6430c62882db11ae31ec00386bd081a05943374c51a42610ec2f7918b248e0b241758c511402283c4c48a07136638b44ea4c51a4a6433462885ab1102297456388bd249e48b465084951305494e50289fd13ce48ce24a8c50a42300bc30482fb07160d141a183952426188c1cb843b0e22137c1a985ef2466484426e466fa2ca06d442d866f081e001a908d21105b2494a908c2c9242247b416490cd0b56220452e8a93119e361c90f523385f60e2c1a28343072a484c1a383530266155c9198006a4270bc417980070aba1964207438b8c460e2a800c1e717b13d260eb81b487173d241b5802f1e92143c396839705f60b241a985ef0716182490982d924b2491c90891f11d3a40048665259a23a0a8c38881df051a132c929c1a7091d) (q (ReplayFast.packedGroup 6 0x41968328592a04b212c81252ab84c607741bc837523824aaa96ac6fb0a7214ec51787a323eb13ec14b871ea3570f342d24f8191821ebc45b8b07052e3e0438f5071960e2d1c31a911f079231aa4a5c0851295365614c8d949a1f17bc1a98d0f005d3ba63d1881b1dd228ba337cdcb20e116e6361842f0956141433785b8a2e70dcc2e94e6186aa18d42d2494b893202ea226c7011296185492385ef089a261c4ff91ab1cc234bc50486bd22e6235c3aa89d311b62ce46504e618bde22dc73051ab93fe253438085ef1cc222dc45a88bf168e34bc56387a914121af446b89d322e62a0c59891ab13c231a47c189f70a7612548318a2f1096104c76984f3028615ca7c1c6bd0e1214243c98f82a3571af4384850f229e19dc0178f4ca2e70b248d54e618db6097c4b7444d9296491c2f78e61089a45cc35e88d712fa4b5490851739d9e262a226d21104b6097c22686bd11ae2592226d1f5089a3b3c4aa444da3f2097c2598b47160e3fa436c89731c3e361c63983c90ad211348b94ecf9a5e47e274ec2c90e462702730c615130a17bc730466f8cde11ba730ceef1b8b097c4b64c3f854e16ba561c293061d252e30a8ac30e12491c2f78701187e261c4ce89ff1296095431686310db600bc45b88b5169a2b1c73089e11d3a235c3508ecf25ca37143aa52e58c921e544a6853125ca27dc2848425242a16bc1978592a5cb193c12a86db116e2d345a3853b1d6e021c0f94ecf8d42491c12a86db116a2b1c3848dc71b8b0b246e289c29d3b26744c382551d3a27fa730c7090a1e1aec8268e6114753a764e986db116a2b1c45b8b4d168e25343808ecf0c9e3a743aa82cf1dce3ada74ec64f0db623043d788b5158e22dc5a687010e9e3a74850853b061e27dc148850923df1e4c2d74ecf93a61b6c45a8ac7116e2d343808ecf1b8e04748f752e3824203e40a951ef8a623a7429c89f70a121e4c8b5c425206f12942c64e9d9dce3b4a61fc61515861c2492385ef187e2ad474e89771c7229a445e92cf0db53a7681b8e9d12fe38e453488bd22da257274ec64b1d3940de4cd8fe922d530fe2f79247187d2b0e30a8ac31412280c4c5891913423a7612a8b4095874b9418286150bde2b0c92391ef1d3a084490c9247206e34bc325888f11b2295c3a883710a624b9a81bc64b129226144cd82551bde3b3c45e88b514d22b1c52b892f07ea40da561d247158647be4c3899d23de27fa561cac30e2238d48fcc88f1c7138d65a390ca95873a7490c92470c9610d4561888f116e236452b86d90ea20dc42498e34958708445a38b071586302c3258985133627d48d3916b04aa22d47678ac70a764b8c4974ac3886a192c2528545090e48341b8899b14ae2b0c8b54e9da48e3a7445b8b4723f2302c4ff52e5a48e17bc92688bd14d24b9490f52e789421ef2906c89f160e361c9068a80a5cb17bc30a9247249a22dc58388bd14d238e44ce89d3194e27fa971c71b1a36361c319894905a6266a970c0a925bf0dd400d52dda38208ba827d04f05864a1296cc25b25ab09744ae51bb951246ea968c5f911b930fe61f924c891310d42a284a509110e46248839109154b3e12a825f12bd4b364bd824913494b2644f862aa577077c14651d383c6474a268c4d1141d4ad688e8bec914f0bcc17782f1000a229a5e9c3b517a54a6e32d81d10385229e16482f105e6229a925d165249529d6265828e8abb157453a48a7800e229a94bc6590d19497e32c8774a4bb0abc52a525385920a3a2efc1e70bbd2e465c88752953b077c54e520d89be0e9426951ff87a614ba199c58d0666163a7f0cfe102c1444e0029112a087078c82143218a0e0c82341c2db0d052a7606d8a9d14bd47e67f48e9ca00347148004b8183ce2e028fbcdb30ff607228c5cc17125d0b5616a8119042d45961d98050a15b0ecc0034d81807a3602800cfb109212a7626e83d315393b7676e8286949b28244c58a0d13ae26d412d8a4c923b06bc16348a79166247445385b110c93f860d7828a9f63166c00b4f8f959224ba2ddc43b000e036426e41658e023012017c16507ba16ec30a836f087600bc8fc4c9d93aa0a544cf4bc39f1e00fa539c049140e1b444d9472d8b160cf22ddc42f005e059423091f6898f006c00b848e872f451414543958d621e445e1402f8c3e00ba000c6bd000100be1ca802f02ca1324265839714aa1cb466b84c70396142428a83dd0bde16ec304862314e6491c924853113920d4c95d8fb106c129ce3ca8a891ca60cf22ddc3950bfe491c1cb802f02ca13242658a55098e492429885ef25360e541cb802f02ca13242658a551392131e157828a872b05941cb8a550e5a15742af877b072a001c32d8c9c872f05941ee8fe10a8a14bc085810900721cb41a1800909961324263853109be00bc1a985ef0ab2156c2dd8c29072e1824311924702c64004539929724b94006144848d03c602b27f8c64b1f4116ee2a2855902ca0f747f0852f0216132c2648531005e17bc2ff9247051616ea7f0c35d0e593c060ee86ae8e5b0594017872d09960e5c26484c720020a3a66bc5570ab6001a47cc1df0d5d21fe4d684f513511bae0ef8fe08d07074419e41658c3e1bac21d816523f11a060ec8269066d16e6340858e88cf18bc4e041658dd60d1421d800902ca119c38484db0fe623e42d787451476) (ReplayFast.packedGroup 6 0x1c9c25092028e4f15640978390805f0ac42ac802e8cef19dc36c44cf9c6a22da017c2b10ef61e1c01784cf0cef22dc583904c899f1e1c2f79098805f1c9c158877b0bde00bc45b8b472196271a017c6c3085e19dc01780490bde1b6424991e9099e11d2393c2b10ef619dc017878723e222dc58391f90e4e41364e38ca7a5220e2a393c9c70e1a2fb4393904d240e04ac8014727a0061c9c4e08ca7137147e658384df242547c602485ef0c4649328f6c1510b254796173929aa3c315b44df50ff8e1a15643b750998092426436c483b991a24ba3dcc7b91075433e7959022a133401c84c896691af151446b50999a3e25aa803c49b093227727c1c9990936257a7b9c99104ae258a7a5ca550e62074c19c4ee987b626ea1a5c34b0b3d3b9616487229c6709149084cdb89fe336a6e4c9fb093625ca6c7c9f7093625ba6a1c9df1a1f12644b64cb3847e0852630c4f918d5235e2528f6a8cf3040408182088b7338cc92a44cf87220dd4938444d8a0e107c2c643ed854e0b6c93f82888563188c1f687090562113450792470bde263426788d7156a1a8435e8f7318c2268a267c44d248e185450783ed131a28142f789d904b61b6c45b8b471a1e433c22689c9089a27649238615141e0ac41f684cf13fa3dcc4f38a0b0b72283c4c685ef04b61b6c45b8b4d1b1d16e61f687091dd24262267c98d140a282c2f78f83134609542dc86df099e22da2dcc7930a121c242498f731e961aec5898dc90e79133e2a3854b238e1e4c2848b471bba18b44e484cf0b5d0fb63118615089a263450882b1141e491c1f685b923c227f41828531140a282c4ac81eb12ea350c24d825f116e2ce458386fd1c6e380c6d6871b09f20a6a2dcc54505610fb630a844d14220ac42988a051416283c4ac92470bde2764772922110f622f4534854513fa25d424d8cc1028a13e427d85710f46213420983ed25d50ac6311844d141e16e438482b1156a279c33c89fd092a235c35e89a30d42491c2f7898d18c3095436f8cb313921c241538c609967282c45e8a6912b226dc5538e128cf311342dc82b111ae1a7c3ca8679054e27222dcc44d0c2a491c2dc862323e116e62268a110c2a281450792470bde32cc4ba8e370b7227f424d8846996711345088615140a283c92385ef13ce38dc60788b70db2326624c8974856311344e48c9919661c2422682af0562295487f8a5f1135326622689c91966326422689fd0e1227645078a0b0c2a491c7749099250e401c58986771475401e2f78a0f0db622dc5a689e7092a363e6c789a3200e47926c7ca0f092a17bc36d88b7168e281463489a3117e1ea445e8a69169a25646c74c998f26326434f8678a1331af45e686771fb93ba622689d90c2a28145058a0f12b2491c2f784df0a1e144c28489e713fa347c24a88b7117a22fc5a38b4d14d21ea46348ee913464a1c6c7cd8f1dce426461b4ee98e121c54923844d1416185450289e7141e12542f78d1f116e22f453488bf0f522d1c63481eb23da07ac2f78d1f11821ebc45f87a9117a29a424a89590c46263412d8d8f1dd2050c18782c925713ba661b87a31dd236cc426811d25e5363e32685cf07ea363a8f6c9590bde206c54881430ae60fac209884b213320f48b94cb3889a18545028a111dca233484c844d1392491c30a844d140a3b9446693071422276450785ef0e221bf471b91f9146a268c0ef8cb31fae47b44f3842f09a60f5401f81b123e608dc6a086daa3db17bc8f64cb3a48e18542268ee5119a284471b86fd13b228d44d18a05141e17bc0179309085e1b0c659846ea61347e42f789e723db188c5088a05141e48848f688b7088e424a983c4df23f13b9630a844d140a283c9238ee4a3f3284450291f9141d47fe26e810923fd47e637e8e370e362334772cb390c464882267c5090e123f748a086a10e72108c017885b07c6133c1474eb982663b9257bc701047647e233cc5090b5e19e456f85091d722bda640cc811bb94c16384850f0d762c4c39e8adf1b9203f4811904c9f7b001c7de51f9a3f2003e5a3800ea60733340f386ae995b1c04656530180c6017c2b952ff81de362a97ec1d904de1e7c7928338a5f313e431a8c6a889b188c22651d98d860aa40ac81df040d470e3cf8ae49e3f0a4478f50fb801613d4457495b82120812226c615248e11345038a011312256c31687010c9643ec3a888db110a377287dd2f912b6190452a8adf0cee113429889c51fba034c34f8af692b711344e292f9005e256c867c50f25f5256e2268a070e02491c2f7895b219d363e548856b0f460fa4655c84d25e5256e22692f91312281c92385ef0a62256c46b8795054e1a7c35e85af133e29540eb90fb072226cc04e8e39047632aa4adc5310c2a11344f18a070c964be4500898913aa34344d98d8f133e3d848e189f912b610d41c8809d23b225c28e1c7090a121e4c21285931fc616bc081869f09ae03640a94d8f83c614c438486150d7a0ab45e685130a2a10d46c78391199a02648e192b8a5f71aec7a652f9889a18545008a0d0bde3b3c50352f78df62334337820ea5eb0bb41759112a5e728bc209813d0add4bc631a8e6114563512977c49b12494bb602f8061062543f600290fca5d70fa42e752e98d7a37cc3a252e79096104a972c8bf0f5222dc5a38145093632142b983c3223d))))) (q (q (q (ReplayFast.packedGroup 6 0xaac7d44bdf8d7a1e4c8718b75229923de35c879711ee2f7c5445341849e3092904c23d18492a9e3688aa69d6f193c75b466f8df619ba80dc24f2035407602492089e071b3c7814cdb80923e4a57bc6d115ed1e4624c8cda87db1b3480e41d38f22074a0e6c1cd07d944d636191348e6f1af439b506784c6419a8fbc06123ed489e16d8286a443012491351b7809248828ccc42d233145d621691b6922b197c48a45d79a42175a704c6d122e936b63cd8e08908f01244234cb5809236b25c9c6b9172529d60248cb4914f1c3c45344c9899229d22ddc7110b754a9e23692a68637012418d4e4586f2391257ac70315e9459e37f9166988f125c62350f78ab243da818c79f206143be17790ee840718241014bdd8f2e2f725f5c6bf17d533960248ce49983012466045b98d5a16e2659c049196532b63668caca18f1554863455d8e1a1572800c6a92001430621990c098f7190463d4405880a33fa8b6c04922d923de35c88f6a39310b4575405b8b32016a395c5f10e55420e35b91c89f5307748414ca180923ea2193c04919410c7e193831e9e37012478d4c6382de318a764c0491d91347e0248d1e99bb012466e4c1d8092307236fc0490dbd1b7602486dc8db7012436d46d980921b62993c305264d2af63c48abca6131ad49844e3185c238c22efc7110bbd28660f58a189763098c5d851438a9e450a8aac6b522a92f363858bcca67f0efc1d5493f8b3224fa99ec749243543560ef90d49fff06cc7ff533b80be018418a5339827a15b2112c77b14ee362453c865b04494cde00c801704611cce3998e8b1be54cd62548acca66710d464dc4a909164b8424340dd9a22037260dc78d0d621c2464d8639183629540d781ab1bc23d2e1c986908ddb48d47a589f681bb4ae406e86b30dda4cbe2538a988ddb037435992b90dda12a43cd86ee8ddb4cbc99986ed0f0210d4245809d2482099c11b89c3246a26e44e489a5059a3314497533381ba1acc95c8afaa66326fc24b8962a65f31bc06e532d82ba4a12995c3dd0b814ca60428c2ea47f0b3411c923ea64f3664121895ea64b06a434853239fca2fe254ac5f315294c7e35b82670de1037606e87991c1203743cc8435094e122c21285950b1a041409181529b3308e411e89648dc741bc4cd40dd8dc64ae406e8a6b895237da06ec6e30e1a290432d87810aba1dcc34f80dd025604bc26e84d707a6427c1a48aa481bb1a7c00280071b32427c01d83d301ba135a371c9c3137e271c53586e3264626ec27a931ea647099c13989c9138226e44d2897b2532343291fc7cf041d29ae53589be9c93093c0428e1b985e083a68cc9d9263a268a535ca6b0dc648fc4c84a6b8d6e4ae468046e38dc64ae43cd8a6b04d610d4254848b0dde069c34d84d694d74ae470d409980de03ec04c46e3a572137c724879b0dc61a4c34a922f246a346494f88cd10b22a3c36689e713fa25d460089a28dc7270c724843514d61a6c3718f6b091630641ba8d0521e929ae21a8e490f36137c95c84a90916121c37a809d06e227244e089b914d64c7e98f899094d708dc139826712f626942f982cd14d6174a990c5f318154c7683789749c93392498e8c76a63f08dc4e389b92436352c94f531d9a6a4c6e4df923f9376271c91f89b89c9331dc69a92b91c9209d413586e913863dac1b889bb138225ec4b189a5261b17cc9865319a0de26427a5c9f513ba27f44cc8983135a17cc57b439587c20f6434841d394aa1454289826d072a2a240e98f4b06820b8c0aa53178692006a98acce708a94c460d891052622081a989c6b10e121e348718a551836452e8a58740a62301c404c530f837a05da986c08515294c2e0268051009e1c9a984c42f0a0a12b4237530783ba40e2979d27112254bae0d481ab041919ae002866aa0cf07748e09066a573187c017529b801202b293fcc6d134549ee8f58a04a4ab06a40d7833ca49b29dc88950f589a643d426e524b85ce0ba4889520f82be1722903c9cb132630944b25203937e26ec4c889b9188e258a8fcc15d241d2ace02a8ab2a357015400483b301ba13728b8c3c9235543e6205840706a20142863c78b1e2535ce03a8d7309ba0f4c26b50038e1a102c87c4f9984de431a628c1d3066d2af632d82e70ee9297e5348abc805f18540174121824203e4628439187a61372017c2b1005e45c452f83911bb20bc40ab43918ef61c343b982f105e60e4252fc2b10ab20ac43869003056200bc8b88a0d14021c3417882f3222617bc7cc8a5f24953e6626f8f98a2e300bc4e243918aba444a017c2b1005e1e241c848a783c6229a71acc450ee900be158802f0721229e1779171222119ae00388688723156471a402f85621564158866b005e229c8bc870d086a299c717839105e234841bc8a9d220142663618912914f188c158802f0cd61dec84c86c522f21c3421a8a671c5e229c1bc90ffa606440284cc42f1c5e2bac45346779bf62682017c2b10ab20ac401786770bde42646c4864900921b6445e8a6924f538d6386843521fe0e442ae90030cb63a7a649c05500ae196417c87748e4f31440038c928cef00bc15886770e1a10d47408727094a480a33bc02f00920ac42f78e35213219da8f8c2f50ee14266386849323d210d42ac8d27091538d6158802f1c6941363248a809c6b10bc38685592006) (ReplayFast.packedGroup 6 0x49743508d350d6612a462e90e11376270c4e4897b13822bdc4d24c5d8f3609ac0e98b5b2379074e0e882e126f9026e054843503a6317425492410ab6497435086b70d66187c01180ad0e2210d400480db17aa0a34242809aa4bb29b405452418952074c7824af78be62bda8f0c71103ce036c03e9389051939264a48a50802f006c00b84909a171adc1a54c5d8152306e13a90b2813701f4152809a951f26844da920912e528fe13a879b0c421bc2482c71100aa014c06c804d0b760f4c1cb434b89523faa0e9c0a905b2074c0f1826b26ca1c440b981b7051e2a1c3cd833e83a702a41358b2101560b6449093650e2210d462e8c5516b64a241d984dd09a6034c0e9852f07b20f843cd81d90c421a42054c34b0d6234d4054931a8ddb073c0b481a4869702a406e853106964c4c37689c913764cc499e8e1d11be1ea44dc89c7137e13d44b1814523c11bb61a580a901ba156c2ab8267274211fc69f434b81520374298834b1a16271c6538a8f13910d2e0548c1b248102a6054834b0d621adc3598a3f246a4974298890524324dcc376935b1c922e3c68c4905920a284292eca3f09523c163889382947f0d2c35886b30d6e34d4350861f095202a421a802324324ccc298830327162f641ba839f07420d4c2088a3f141627644c68a11140a0a5492e4a3f947e2a3c9d39181052a1c646c389d0951f231c5638cad151d28fe4f28a0913f6275c4b9849727310d2e30f84a90e2210d437a8a3f03be40b43578f0506964e5292ec5f3257d3c160ef84a90e2210d42cd8bd901b60a3482981fb26d528fe51f84a90c3e1bd405482769a3313d468c4a3f8952187c37a8711086a28fc13391631e0a4e5498192de9e0b078c25484350b362f6464d938b0605392695e8f7c9ae71a4434381bb03b52a2e44b8531158a36c424546e38f1a49747ee851515bd02a631084a9159a02a44f389fd0dc61ac49c046e38c4212a45668c770f1a4e02054c0a90c4212a45668a8b0d6234d478292351ae614c472486e313ca28244b989d71fe34d646564d738d6218842548acd1ae52a2e05484a90e2210d49cf93032706156c05646e38dc627844e589a9195a0b3454546e389ea1b8c4e98ff113a11b8e27a86e326ea47fa782c4a904da31747828c55183238ee0558d20815b2f640568e3aa74f1c7c737862f234d4e7621a921d09b94dfe5838f02a6970a5416682391e062c1c5a68afd26961c7a68cd1031a322742371c6e312d94cd67db8a569e0b317421a8f0498bb09b462a830304da315462e4d1998d6401433bc62f133502a63108c1b0152279c4fe8a11266a3462054cc1b015248d438884a9166a31bc90c93830a6219dc9adccad258e1d5233bc2370b4219da851c085018119de72490a30cee272c24b89648cef23843d788d9160e236c9bf82cd151619dc24b93a712be47744b950a391be1ea446c8b0711b621647248ead273a272c4eb8965132613d4635935b010a18cc851845ca73b237c3d488d9160e236c9bf82cd151619dc9d3856c9517259c4f28995052a2a2a33bccf70ced4e0e21a848709164e0c1bc939c9c9327744a289cf13f626b44b58999059a392233bc4f50ced4e9e0a2895f200a25ca9bfc9b5135247fe4b0906f131d10164da8bf9131d02a63598711086a078c1368a3f18aa166c99b80db0152248403e82ed26fe10142ab91fea51b4a3410a53a593964e3c4ca53a1a7422a6a9d1c6b109524e7a9d0c03516354e7e1368fea9c4709b4711539d834e341626e8d0509ad4e0668c8a10a6b34d6446d4d738e2210d42458c191ae64e029cdc26d1c954e660a2938c98bb155c2ad847f16b631729cbcb4d26814e561cf834717a931560f182eb18a94e4e8f38a56a72308e41208976a71f08e410a538d8ae22d84656538b81b61c4421a80a905d601f41449389820e026a5afcb5f188d4e1e4c789a7135a311c4b05385a5ae274a9c1c435090e122c1a481a709b94e0635084350916492c056537f83ce02a417582ed16b608c29bec33f0672040c0aa537b86c6170267dccfb0ea5420e0ae9082a6f30b3437d8e01171a28bc96a87a311a6050c14b882ea6c31c449b05373942224649b953778be63b3a9bac62f1eb54dce50489d7140628444c58d0d1369383631d8e0ca6e300e40af8a64a6df08249b6c09925754dae31d83691bc14da630d8273221d36be5ad80071a423b8c8218daea6cf0a446b3531da63a28429b2c1e304592a8667b8aa08f7300843dc8358a653093c9945363852a3de29b0c55f26bf0bcc3b9535d84722a829adc4f71e6705042b64c5d83c63172666cccd1e654d664029340a4bb1c4439e925d0e7d4d5e5048957142148fe37d923ea69b369438e524b8e22036426b88830519242625889089bb31e2438693570aba3764925934ca6af1c343c487730aba492a8a5d14b18e94d561c985c0a69f0bd49a74e1184ea3842848c6b3096242427e5c4b11f952e7e3cc861f084a2e7a9a9cce718014d46173934f8f024d3632d8770a69711240f84c1b8f1a1ac43098c1b0ddd4d261b4803e96f310845bc5347810e13dc22b5345810e115a553c5f3154d392614a8e4883a714240e941cd8e16073239bc7970e6d0c0e2ad8302922b0bd448a53438266038a96bc70125ad459e3888b8095eb012457a50f78852459a871c70d21ed435e0f290d69f53)) (q (ReplayFast.packedGroup 6 0xcf25e7c8f506791c9e23086c30ab22cec9ee842f0e1a2f3c288911d0a1a33341b5835d08da3f049f581dd1e02445497587270ca6167a393c42f0e1a3fbc3bb868b2186106c3935099a25a1b6a7e0c6c31676077c82993c30eca08240ac827a999b2f3c88e851108c22cec9ee8ccd16fe4f6a666d3e708c22f3c28685110ab22cec9ee842f0e1a4fac666865b27e133360ee850d0a221b0c217870d1fde1ddc17b87271f823334049912327da087c84c4fc18a2210bc8d5850d26152f3e2ac8bcf1f82118282cc78924de294c20d8bb70d0e075c3234aeb8f121c3462e4461a0b20d9c1ae8559085e1c342308aeb24de196c32c84d30a224f42575c46120b20d9c2ac842f0e1a4f3c28893eb1fde1ddc8618aeaa79f4f3c82c4461a0b21564217870d27c249bc32d865909a613741c8846101b24f929f0c55922f24f829f1d3b90e4d416682c850d0a224f9c9f18559085e1c349f593ef0eee4fc632c872709422f9a9f7d3e720b24fac286851127c61564217870d05ee2bae5758726a7db05b489153eb8ab24f82201c40309b941662ac842f0e1a135c7959058a7d3320c60e896ca7cf15649e193e0a7cb001c26353e38ab21c3432d8fef27c31c342509382a7bf196c1788e2ea7bb182401753db82be17129ecc65323954f5e37e81f6a7ab061449453d38dfa30c2627c9bf12c6313c4dc4cc39406330c4c551159ffe445293bc2f51825434693b90d0a7a31c9c68280d726154f3e2ac8bcf885e1c342698aeb14a5100e2018bce9f831b0c7a64a5994b22a02419cfc110664cfa9e6c1df09914f2e2e78a08a7930f241e1856aa78f008c1ce53c5860e05fa9e1c2ef278532a62088ca8a7871c3410881e322f20a3c32d865901b236ba809d01319054f0646693bf96721b729dec6fd19694eee50189a123be262a9dcc0d71a094ede68280d700354ed68ac86dca767167402653058ef64c129d0c59d2742001a89bc6bb226d4ec635f859906ca1abc0f393aaa75f28043178a0c8d8f05ac3634d31a1ea0ed4682803b1a614eb60b585eaa713050c18751e183be4e228c6c14512d9459e3c08eb29483194c5204b3b885e2cec2ac8c9aa13b078c2644fef85ea1dda6cdc24d12b92f4e14a925c9707001400380149677156438684a327052ade2578b3495371ad454d4aad842a2cec8ee4a9b895e22ee31286ee915f1ad430c8aac913b2d1c6ee487f8d6e2272439c6b71705202e0b6826d184238123b6c6b10f1e1bba331c28306924e2a2afd18d1225157626e84d301fe46aa23ec711003211f42af82f326c23fbc3318779069b0364179855f00aa1c4414781df069a0a2a23ec0190136181c3c092db0aba194c890432185e23ac200cc71101360c8484e859d0032036409991508033427434e809b0c0e11f400c86e38f362ada00cc87f08fa1b8c04d909d0642155c00c800505d6366a00cc59d232222bc00c800b009e22ec4588873153641bc788447d8136181c84e86a90d3a0c8423e879b12661bbc3b6847f23c11db62ce919100322a5a23ec87f0dc6026c303909d0b3a1aac354869d064214c4388876d01b64d9402b8657051a202c23e85eb006a459a23ec48508fa01f40fe86f49017202c4418bd2a6eb16641be84a900464e523b6c5990b3a1db4457889b001621a445d88b109ea4dd29d4ccf7271d295652a8882a6cb0c041475151a2a2013298bc37d2715353637d8d4d0ea1492e1d88396a373275c16689b4a13b026c190855b213932564d08c9513ad42763038faf25a242748b393aaa13b181c9d48faf881210342f2487f8a8a0c822ddc1bb036e179a190c5bb01360c84354887f072246e243fcfaf01350c862dd8711013621fc30387990caa1074141868f0d0e06b419084d30b26135434f936525c53ebe1c28fae950b1e7425883a11c22008a43fc09b0c0e4c5c2dd839122fa3eba3d8c6b3257916ee388809b0dc616ec354887f01b633fc1c884dd075e1ec243fc6a923710e4638880db072233fa1a6c883069a202e01d880a8b77026c3038711262e16ec32a82830bca13741c0909c8b771b8c2dd809b0c0e4b4416e812f01b21c4454284dd03ce01341a48ae88f6314bc08585de87230e443d84405934e26d443f8404950b1c44542924aa62f10ec21e93aaa5a34e2c01a8a470bcd2416380862b25a2371a2ddc09b0c0e459c21a91b9173216ec8b3809b0c0e4eac21d9317120a4ea61bb938a8b771b8c8b3809b0c0e1c449d5843b262e4ea41a485bb09ba195c06985e70a5e06dc1f083d90d154eae00c801b0bd14c5e38884d309ae036498b938aa7531b8c04d86070e2217a42f2801917f610ec06c8a8511060a2a371c6b10dc54e861c08a30950b077c5424017800e005a8dcc59d002d245e8dc8916a1db0ddc876538b8bd22fec2f24283880e100c2f240dd89ba036c141937d0d5d026e04d854501ba1c4421a8545094e326c9c1531ba0ee4c6c180538985520a329c0c17304594df62cd8050a6d739c45bf53658f32075c1908593066a1bc29acc6fb0eaa2e3c737533391b624ba962d2c51ce935ae37d8d6aa663076c0d5828682cf06c40b3531b83721a3a981c2eb051d2e4637d8b90a5bf428418752bd8b8e06c42e0525d847207da920c2ed184d026e21a809b0ab246f638684a923d2122c3c08d2698bb0b7c3b9409b8152026c06e85570ab6) (q (ReplayFast.packedGroup 6 0x16640f0936900a6029c793475f8c0e166455445e388f60302053c0a70bc605c4a07875ea823166435b86070b82195c32a8fc50686001c2f48171120202aca07c1331635502e23e89bea753153c2c65283a50630c299ec6fb18d61c7c1e080e905354ace5c682cd2752236a5f6c71117d92be699e8531151a027495992a109be2fbc03f8af8a51b26b429a89aa95f34a3457c940aa5674acc466533d8df6128c21686b5267a01fc23984df237950364ec89a3183e284299ed33d1c3a236c40289c72817264494181f0a56733dc946d2b325194fce385914127e60a22a04d26b0ea5501e2519405885a2f62946d28d1349500e4cc89cf135a0b349c7540189be40229ffd273007d4ff6310878d1da94fee4db9235042d4fe60af803ea7ef05b486f53f58c72456a9f9c1e711f911e61b584af0d6a397c23c53f1900a3de44f34b438f362d0a799c4e71e654fbe68b89f113f613844f253eb8e161cfc39e82af16e9386e14a8e1a982b0dc460a53e78d421a749f2c60f10154f8e14183b4a7c316645b68a1f05c6291a9efc37706be0e729edc421082a19541ef868aa7a317c44e150a58ba2169c32490a4918b1a6c46253c387c2149a9dbcbb90b1d31467928c51007d10561bd841507394e963c48ae48dab3c9436a803e9aeb16646ba53a1880210342ca489b83d634d4257836b124610c4219889a87273d2c2e081bb07261a1a7a5cf4b0b814df621489f2a4bb14746f951d5a3aa47c600c89c8a3ab09cc4d189e704da26dc4ba808504ea276411b89f323aa27f43b68a1121d20a54275925ca3ab279c21489a323aa25d2632c6b118c946f670e8b8f254146c614a82cd1ac2083a8b2c295060a07ac55f92a101ba26f288ac7931f5543fe2878519137a438e29a89bea0b3166435741118222084a419c8330b59400e9df88da9ce739cc46d4e2f91b6091459c8ef29bb31c049364d839b32084a698c24312e133fe0d681b30679338e6908b5b20b132ce3028fc4954b424c8194a55a18e4392386c6331c85156617787728a9325f412f896481bb295406e85490e1a156421a8e810ede4f6c00b8a47080e400c55284dd05de069a5d7c04915f92e060248dfa94ab1c3406e85490ab2285674081c10edd177e32f876e8ab31e1c06e434d86e22b72090c65b23e1037609080dd0136156421a8f3e81bb03744e285590bbe45e432c834c8bb346c42ec45df81ba285421a85591bb2295402a91150bbd295606e93c2942b03746c185590ef646f23f2c0d91a0903766c18d3101ba28541bc87e521c528c631e868a942b15643868d3101ba400c3b78789276d101665989b481bb34c42ac80dd0cb245e206eca3102424e9469884350ab21c3406e82df1c5e2e04203937d09a61374069852f07ba43e206ec559086a28c452a848709262a9404e93a51a62037432c8e2e81bb048416480dd0d822ebc50a86dd116e22d45838a49196626d437e840481bb10d42ac870d01ba0ecc2ef4a9d8b3217fc2f24a319a62015421a85590e1a295451882df17024402518c559086a29543868121274a338c6988a9d0d3a28c42ef4a9d8ab210d452a8a9d1a62015438690fe94ab4e94698843508160dfc52a8e2e953b1c340908435274a15646718d3100aa360c7da93a114ab0b7c2efc55902421c340288cff1b022a7452a85de8fcb1f948b253b7a0062acc71753a59a62156453b5337a74a26a2982c35308b947a68038967092a25aa698c5591b0610d400b8d3101564edc5524d318ab2360c21a801727b638bc3868773266e19c43328789069a4ae49e89245024247a44dd89c327be438c574926f013a04a46989159276a135c1a7839d116e22fc26f801d00462c1c5a68b4512c602fc9828fc5253e2a3a982d305071605144fd53df8ab2360c21a8017276f1c341ba93b68faf08443eb5337886a15643868d83002e4cdc9edc4350e1a04bc095840315490e4606b917c802f001400b434d886a360c2ac81210e1a0e449ed877327a21e241a68016a7b70bcc00b53d18ab229e29e7c6530f121dba9e1c1211b060d3488953ad9fca440a99bc6530eed2ece17b8bb3000a4cda8fcc6c123f14d8634e8912a61705742e25305939e275c4e891031612320a926c049212546f69b0924ca35709144d24d839b06156421a91bc9b07360c386855923560bc44e251ab8cb61dda88ac00923553fbe4f089cb1352277c2f8831a96f72dec4dd4d83a7be015c2ac870d23d2196c55e8fef276a4f7c88a81210e1a156455e865b1fde38bc1648d8300ae47a44dd92b9037222fc3d488b5149222dc5839245009226fc49a89c7252226e44d28dcb0e36091431686330d161f0420887db0ae604f40a280a1043144562ac9114a5d7056410651e9886a1c3424991e909160dd46984d83886a4f7c02980570ab21c34758865f037a360c698837d154923e636088f8a3570dd4880512394ca056c01f51158e1a196c3bd876e9b0700242ce85ed08760d246c150599e222b5c87e50219b5e4392538c1ef14e21b72162c339067e451479281b302060b127e0c25127822fe2739cb390db133364668b390db217dc4bd4b3b93c6277c4f286fd20412bae1488d5a8e4f18449d64461817e2492090d305167610bc38693dd0ab211843938abd0f1233341b5835d06ce2bac792905909a61374288911d03ae2edc9f181211ce6) (ReplayFast.packedGroup 6 0x44045518531212a002a959c7071569450e00380050036005425284250c460e82893c1d90c46386287dca972226131c4325067980e2192814c0dd0e0a250a810d021238d08ce17282329f9b36bc4314a97800e0014a03861f000e001400d801517b234845ad8a970952026c5ea848f0d6637dc2b24bd989622f6270dc2cd0472386a671c45103e52f6630f8fcc898f001c249800509122f6434f9109000e124c002848917b210d434f84c72836159249dc6bb0a3211ca244d1131276124c0038005003634846719029001612547de8489098e182431189430a62450c03490fd0e061234690800716b60014325926d0d5a08dc1248231116540a62498007000a501274ac4250735338e8898493000e001400d8015074210947de849b1bf924ee2498007000a006c00a85ef127601a474a91130be2338a74ac5ef0926001c002801b002a348474a8aa317a93a562498007000a006c2f78015074210941cf893b1a421acc1b58df701361594247493b8bde124c0038005003634845ad893b0bd1338e335839f07420dac212800b092a3ef2432c6dd10ca338c03348658db217bc11b8007000a00545ad8e9500d217d457088649d2b08dc0038005002a2d6c74a8007000a3b241248f1120ce22ca671c007000a1b746d4825b04a2338c4594c758c7231d264ac36b0036005430a8b8389420e7a5b0c6fb0ace1b3c0028007104a2e0c5ad800b21f612545b08b8d1c02019c64a8ef3190608dc12480691d2b449c4324c958df622dc45f8b39160e1ea47018d451dea40a25b0c8d9160e440a50ec2732679243e4878a1d0032271a50ec9fb27de502a487c6b5085a325450e8607121e2d8474a8472992b2cd435a8c9514124acc6e14c9593ae26d450882cd0d9e325467b9332a6e7121c246855b034e2ed41464a1d89461ad450e82771a7d28769b984a3085a1ad43098a1c9a0711d41ee8bee943b45dc2cd836b143a22c25b0c6b513f6128c37a897309be28444eb89b52566008c66f8d030a62104490c8b611c794ace30386b5136a28fc13989d71342128c6fb8a1124321b3c5588cdf013a14c4959543d8b3a49c45584e959d2a024c13b943b8f363b52a1cc4a506fa123aa1bc3d707ba164a145c28b0d4e0a12a1ac2451de550ce4f384f5142150c60ee910ea85f1214098938a9de312a41be860d1de23dac34e869f285b3ebc9c58131091950ae0418456a8534cf41338036a84f0e344f8542584e60d2a56ac64b125e236c67b8ced04322b542ea4ffb86fa16647fd8ebaa847095c0f850d7943e0e0c0b686050b32435c9d55421856e18e43ca8e82a4870f74106924308da149aa0ec58d0b2a505e0828152a183102c1d04fdd98de40b477648b984da22e27bac3a90c9a18aa406c79d10193c2e58586da8f7f17dc3df4dab8d7e3c2a62ec26f23b12eb64a080dd12b12ace3878c5c94d712b47ba438da82a181c35b90c1071a29ac4fe438d9b5614c47ee933d04e6099c30389330d6e1e046fb865314821dd43518bad0e1e2acc9688053071a468a7eecdab0a621c5499e827304ce337c7ee4daba1824cf48168913014e181c499941d2842276450281451b56505c2b754218d6e506aa0fc70f0519507686086b712ea506e3c08c76a1831c5499e827304ce1d247ee8be5218136ae6d58878a79b00e429550c18d6e4cf413982670e2a1d247ee84af16b21bec81694150c0e24cc6818cdf06fa2ac474a841b0ce217ac09890c1006a15949e6941b1226029c1c5541b918e2b1c70e5419942214d44f8533d8d6e12a44874b6196c22e328a5c867119a12f499e84be9ccb2d845d049138c0e452c43984a3122531967328a1087030e045eb4913a296099c63294152831157e489806d0abd452ea0a8607229609cc5668c65094650669f7847d25214de63c08ed4a6272b1c5d052b18d464a9a909c59d2425452e26f914b2626181c4738bef085a4ac2989c4a32295484e1a18ffca2975054909914b1fba4c4c3c689bb09c226f28a5c4df0d6e03743c093ef0e0e452a909d41526f2037490993eea6f350547ee92138f1a26fa01bcfdd095200da7eec6070046505405389331fba484c9f790e928164de44ec89e712ea125c0a294191c6e1c6aa0cc8d10f52505c2b95379814e181c499937913a2269c4e589cd0d9e10a49d65379814e4de44b0896d283225a29bccbc9282a4fbc053814526f226a494684970ada21e45838e750e354de6011937913be276ca0cc62f1b2d4de616686cf028a125c6338ba1166227ac4a094170ae621e4583871b0c6a4de2a0bc4111a05319e46c88df160e1ea46e5871b0ada15cc98083c70a72319aa05c97313ae26d44f28a1113e2051424b85351a7a2e82909c6071266029c23e940b282e2334909541799ee26944e489b9226225eaa05c47d282a4a427eed41513fa502c3038933282a273c4d682cd0d9e27ec14080a713ea4fbc6c388c7158e1d4c32493751e0d1e360ef86b70f1a1c2c7ee82ad0e7e3f2456f54158c0e1adc9975413851a0a1c0959076a4d749ac4e44e759cea26d271bce37142150464f5862f13e14c7e4d582cd1399029e053931f07063aea98fd31f014e1994a08540f86be0ddc5f4875ea63f029c303931f10fe239a9b4c9d709d6272a98bc5bb17a11d7e2cc8ffb1539029e303859927562e643af80a7262d2aa61558284814f)))) (q (q (ReplayFast.packedGroup 6 0x3b2445b8255009217dc55a800f001520960028007002e01a400d8b5b0c92472a2ebc00516b6001c690801700d2239454b9113002a43f412d8869116a2b1c0248701104a19243aa85310bad21a654b9113098e1b72412c8e50ea51dfe5c28651210108ce2fa85cb0e9e16c200bca972226131c00a90fd0bea1b6445e8a69002e471c00a90fd152e23c48894017802a43f454b91130bea131c003800501ba250c00b86df116e08cc21488fd0015005e00a90fd152e444c690800716b6001412d801700cd08ce54b9113009203744a182331fb630aa119c007000a08cc4348a972226005487e85f50092131c412877f0d761af40058f1104aa1b7c00788bd14d2218c6d78aa720d11dfe3838b4d168e001c002823310d22a5c889801521fa17d402484c7110e3c4412a86df1bba07bc45e88b50c5a0a443fc8a490e7e218c3bf8daf00ce4f146fd4887968e2a5c8898007000a08cc434801521fa17d47ca8007000a08cc434801521fa2a5c88987e300ce1c1c19388c10f5e246c5388b611f7a1df4443925d0e7d2d860ee80151a4237f45ad823505922a5c88990fd000a001c3f1806704b63c7c3d54a71952e444c00a90fd000a001c3f1806704b6131c43182ad03be3d0c5e6913500fe137c53a800a923708cc00a8163057a1eaa119c4c7000e0014119800b01ba250c214801521fa2a5c88985f50db222ce45b88b1809236d2261c6d9116e0ac6214924c846708cc61590e509861e248728daf00ce0ac400a90fd152e444c12484c710ca22f43fc85f502fe0c1c2d842b1802a43f454b911321ca36bc12480dd12861bfc2fa82b08987005487e8daf04221c3c54b9113098e08cc6158865117a29a406e85f50092174432484c31aba0a4435f8015152e001c03382951e22435495d8e3f04f60822261c01521fa2a5c889824901ba250c37f82b1800e00146908f0b15da246a119c6bf000e001438388630ef644ea00bc237049208cc4594015800e001400a866b002e325400540158562471c06e89431a42001c0028017001600546158a972226131c43288b7160e130c7268aed1f79130e00a862f1855045e45b8b4d04a23f3a00ac007000a005c00582b1238e1c1c2d0801516b61dec8a78b132236045c5e381ab0c46068208bc2b1238e001c0028017001644dc43140178562471c003800501ba250c08b84eb11621c1c2708fbd0efa137c00b8f110d7a1d041568862802f2a5c88984c7034a019c53882450dba22d452480171701045e0d28067152e444c08b8dfd1982130a538c2b12041045e15891c7000e00147e68a972226131c0d28067048a1b7446087af116e0ac48e380dd128610a453a801714e20c3c075811316c20ac48e380dd1286131c0038005104a3a8408b8a509d430ac48e380dd1d42250a5b0c2b12052471a538c2b1238e03744a18705098e0ac48e380dd128610a454b9113034a019c1228a7501e21b7445b8a71002e001c002882516c2045c750c5330987450c7de411788522b3c22a87ef077e130c84681171d412d861228a7501e21b7445a8a49009220946fd881a94e30ac48e380dd128610a454b91130092131c37f9066802f0ac48e380dd128606940338a972226131c0038005104a0b245388c2b0dfe219445b8acf160e1fbc00b800b085213ac8478dcb1f82218c38d845505223c446d7870f0796353c61b82cb018636cc7c683f121ed005e54b911314e230ac15891c701ba06940338007000a3484576842d1f7a246c00b8dfd0a623302538c007000a006c6908a711546002a538c1a500ce2a5c88982b1238e43946d782450592457c26380dd0dba22fc3d48fbd1286138453883090ada14c453c4a718562471c06e81a500ce2a5c88990e51b5e091416484c70e0e29c45b04ee3980e1b725b0c007000a3c4486a828f01be0aac1434ae189860f0438d48e98092094410742b1a1f622d456388e9125e0ac403448e9834a019c00380051a422d6c472c2c9059a218c459904304690ac687d88b5158e2a5c8898049000e001400d8b5b0c1617ac3248dc6834b2a5c88984c7000e00148a18fbd034a471c47287e31856219445b886317e221a447485310a6a0ac442984350e224832474c007000a23944318bf110d207ac86a82a122863ef454b9113034a471c26387e31856219445a8ac711d23b8c37d826f00921d545b082c91d1a055443a42b1800e001447291431f7a06948e38a970c9209bc00a8b5b0a6a214c2ee82b115c1239654b9113000e001478888e5047e23a445948e59e2242540038005034a471c4728a972226131c36e88b5158e214c02487010ea214c4880c435002d42560d291c7000e001400d8b5b0c92192c8c1806891d3001c00288e925112e0e3808e0091cb450c7de81a5096615946fe8a972226131c36e88b7159e001c002801b1a423f4400584a1091d06968a18fbd152e444c0038005003600545ad80dd128623942f781d927b20694034823704de17c47888dfd0cd63b64005836b17053b6627084291db1239654b9113098e1b6484a88e50d5a1a7c45b8acf01ba250c8a18fbd000e00146fe8155007604042168f9900163f447885095916e2c1c5678d2101ba250c8a18fbd000e001400d8dfd1546002c7e88f110fc630ac8478291274923966908b5b11ca450c09b88bf0f5203744a18fbd098e001c002801b1a42) (ReplayFast.packedGroup 6 0xd2a9cec5e7031e1a3a141d39d000a46a47d78282a73b156c21e428385064e7221ec43d001201549dc546b84da4f9c6e14d0b84e6342a8f8c0dd23e151a61a08339024a23d2a33c59d009951961c18bd68583041c0d782010581517ea2f80dd1a224862a31c70113b1518638089a2a8bf34447ef45df8ee62da42ef945385e600127efc6fd28a5191689f8bc70c8a3f7aa2ec7010e0a27caa2dc88f0b9551662a7876ea363093436791b0a8af345c663ccc717f14c7698e89d8a8ab0a544ca4bf797ee26ea9f2c6ad0d524f926cdd45512ca366c4af5455a8aa094c127897ca8ab264c12c8976a8a71c144f853279396273c6008964815b10dc004834b09520dd41368487091a04c40564d99a64e36644c94f559eaa0082a28c535195944fe385913e9d7716641be8ebb08725112a27c533097951364de89bb12c63f444c8513d875244f22c3d27b0ba10ae62c382b8a89714745445035859a40d2815d02b13b551264f5842913bd4ece4b3842912d1339e6738fd0a01f0154029866090cb403c8af812110c901f603e804c9e5b3cb49d94d898ee204cc6c4544785d20cf29becc8b12dd221e9be89e688bf221c22f4f4b837e06dc34443939e960e4c2e15445895218341be8f3f2887103487b4d5d8e1e1e146ae4c879a6a321a87cc04d000a12041af90f883a7014c0e94e0d8c2a38320d8c3e103622dfc323544183ba0b9411694411dfe46bc0b954418a9e2af2a1fc1210aa5505e37f8b070fde1c7c25f829101860a2a198c68b06621a1a7bfc62f13093a1e7bf897685732dd415c8e868aa734748638552a3df14648f7540b856e501e3cb85aea7871d049e1873e8aa7154c0025305a60a0e72472c4a711c9407e80f84bca80b00f40b14393872606a40ed41e183c20132921d2430e894ffe00e80c0a78b19145ba408f811e0132772cee513754eae55088da9dff154c77f51918a6a4e3277fc5550009079e0f3804c9df71024098800480eb27240b6860b278a3bfc77d82352756464403a86a3051d4eae77f82350bce3d0c052c0a500993bee0b6912527563bec00253ed82da182c702916f237e30829e2c60b02da16741bb85e8a7570bb44e453a58d6a12b454c4bc18c421ad421f826d17821bd2999cdb30ff6362a046c08d01814a261268ad8a4bb10e482c485380aa214a92cc8cd16721b6a926c76f0ee21eec906c13300092fde14a8bf6a3db3cac14451e984d22c8251bc47307ba11d217fc05500ae0bfa180ca3722dd04ae146828702560c028e5c4291915215e042814510ae11728e3c2f305e200128c9c5630009460e3128afaa29f1ac41a54d498a6a3522048c091009945262828beca28f077c8a1c1a7051944ee66390bea26b0774133903900a604bc0b98fba8cf319e40aa511b916e2c1c83891490e3d30260248c08a2271e7c8f6401785d20b9c00b507d8f0e1a9483e510f86ee44061ae8398a1fb16741c190fb890e153487bc48d285e121a86ed0eb23254356049804ca12b01b4249908d88660672840c6c30b8617040af836d007d41a636180950a3611ca219c43308620132036c06d087310dc21c804c80db0df4249848d090e04c403691910c12410a5ead1e924b101b6249837d090e1234098800900da2f52833c49913752f5683086091e86410c5ea85eb004606440c58766a0c3166430190439f5e4e2a1eac60507a901ce34f86ad00e5410638d8a10a05714d44ee502985ba0a1a810c2dd0009402e4ba824b136d3f6e21e843b0099198e59486629baf04cc6eb466384fe1b721eac599221d014602882c507be0f541f08fdb0cc601327edc6c3012610cc23b404fa38246b2026c04d009d198e2ce84311fb50b161378e8d1e4a4ffa028c6ab03c218449d5835d0c22078435593ab0d5a01441ea8d6c80a3014430881d903c21aac9d586ad04de3c941bb8d6d0bca198c33282c480a31a9c55a404f80a2013c0024fdba2fa0d42162c341024a0b127e7d02b0ae53f3627589e69f7b451416e833c9e87195c32a80049e3f378c2484f1186f6393a77eca0d1a9a283a757c78b1df93a862b0856306fa38fe39380049bff4ea4576854f0a3602ac8304dfd89563c326d7cdb511b134862f8900a992b12644b24c9393a617d44be4c2b916a2b1c45b87ef21b92e4e3c3854f0ee92d862128b6097031a9c34d867902a52d862a78b6127521654029941696c3109438786a5094a153c649848b0b2a048c0024b5b8c7233d2553c4291b4d29c61ee8a15821614aa4a1c1f303de03c4757491b85ea0bdc9f68004922f158c2b0801684e309c447ec79d0ded23963c186ee910f0f745c94869894e1db2432c2f70009218e1ef846e90a7015c1804759970e115a3abc267041119ae0d8816280d3077c156870b00d1131e3ac86930ead01a68a3872280370ab43858e830e82190c00ac0ff2575002e2a78a14800f0af474140058016471c00380050036005c0348b5b27b1002e54b9113098e002c6158865116e2d1c00a90fd104a19ac00b80690b32001c002801b0bfe245a412c5f718151f8e27e85d78c6631aa033c1f303de03c482040599bfe169c8f181f301e20162005c825002a43f454b9113098e001400385d700ce1f8c7888ec9116a2b1c02487010ea214c4431870b001619ac47b8fbd0a6a4404429400b802a43f454b9113098e001400387e31e22)) (q (ReplayFast.packedGroup 6 0x1e6434e802317b212c42128fcb06f6163498b812721c90aee4d282bb072227142b1843b11b6236442c8b071a6a1c5435a9291137e45944dc86b7289a026c362c79b1de1158e38a86b5252226ec69a89bf0d2a158c4e486cd12c6270ca3f93e710be1c944bd443b85761c541c889c50d6a4a444df89a50876158e06e891f1a6a1ad435b856305ca26e45fc88cd10b251322b1c6a10d3e1a6c59986c5045e1ba4372848b0ac64442362c0ab269e439221dc2bb0722271435a89bb0d66270469a89bf134a1a8434d89c91baa258c24b808520de26e413586c5045e08b421d89bd0c5e44ea21dc0ab013605bc87291fd0aae42b421d46c58d6a1a7c34e82c90eaa14c429a89bd013651148e886e71ed50e4615d89bf134a1b144dd86c31322205426f84e509f213ec4de89630936307445b88b5160e2b1c1c880dd1baa272402489350592328c3aa853b0f910e463618991137e126c60e88b5158e03746ea89c90d7e012434e8deb072249840b78cdf203714c424292510ea10e461c885570ab643921c8c69f0d36134c26b8391215a439434f838523fa12421c8c69f01560e442484deb926a264406e8dd5137e126c60e87a30ffa22d456389c9138637ac80d90e5021e1e9c517501b81ba272449a83e5145e14ec6564deb8e2a26444df849b183a23043d786a11bd608b480e817904d2406c4dc4deb932205a480e4815902a258a65ec53b214215b240ac6c513761afc4e086c313220aec4df849b102a30725cac53b19791b1615d89bf134a13d424a8deb12c61b144e18c230d822e544e04c23892a26447b9904918391b164b18495087e1b4c38a86a122ae26443628c1d010a181445b8c23169a4a74a11515782da1a8434e8265235a184461051038c0a308e9f08c229bd725ec6f5825f12c537ae4df849505761b7445b8deb13222c1c36089c1220626fa6f5c9bf092a1b7445b8b4d184a258a15dc9bf134a271c35d86b90d621af44dd89c1138a264424a82bb12f609542fb86df116e0124a488afd1a3b455c06e92488577271c35d89bb137e1ac44e286bd13220aec4e4877b1ee63474a498ef29a3b1a6c09086a11d2209a41728d1d0cb208bc09881a48577271c35889c50d7a3dcc4e386b1138a26fc35d89bb092a1a8434e86dd116a2b1ca4a82690f2a07648e789c31bd608bc19c833f01560aec0aa5495938e1ac44e286bb137626fc24a86dd0d7626ec35e8991292726e445b8b4d2682258aa48c697001d50a677f877291cb2aac47253a78b3a49c29b9c6a50d464d6e2509176a5e71a94351837d21f7129487d40c9819201f2933c7790e0e1dc22f1c5e308ad319e37d8c66a38b1b4491f4c2b8e0230aa8a8c43526e52a963688aa4a22b1c049d34ca78e2a329a42bc49710ad43f6366877e9c371b3c70d4f1fa42e4d6a67dc6cf19f5287621c8f1e806f287401b455d83c24bca21dc43b0ab943e606a9150a1df10e49334dab886e43f264dc51922292aa60ef8aa8990f2874a1440a981ba02a25d9c43919352ea606e90ee963b07ac64341e5886236aa067cba901bd0136067804c8193032402640d581aa013206dc0db009901e603c804c80e301c4026407b80f6013203bc0770099037e0f2804c8013002406f492183ba2c742b18561006a2ecc1178921004611fc242804d06be18541cf4fb1980e337258ecb1d21f20774117843912423ec402686c101ba0dd41af83511c1a0eda87cc2f700692ece0ee86c102ba05a46658bb3045d2c760ee86c10872015402b83792002471487c8b1d02ba05caa47c6c120a9523609b858e9b2701246c9533989c24ce215ac26f0569522e2198dfca913021489d5487939a41bc4b451b9a37228429afc191131d2dbe5b79326922f245c9af8a96a90b04dc18a548393f6275c0a28972a90350cc4fe547f89ea3002a3ec9f71e3625baa3dc92100990346068804c9737023c1044093894a2e6a034c1090a1e024c034410587c20cec19c8105035a00faa3cc04911f551de0248c069a9313946a454758be61fd4407888f11b205fc82d877f23ed51ce2148fe5211d30d614a8c34a8e309046b0546f8dfe13946a954678472358610782951ac1516e9d58ba0a88b474417185e9208608ac8d242b5856a0cda984c13325a14a9e27286938d26411266bc60d19ad46f69ba8439050514a6217911d08de11cc81183670a5145f6697945aa1eb1ad42578d3ea07727dc7bbc64b13f93cfe6568f3f14ad01be037804c9e7f14c41b891608bb71aac2ed94669b33006425180d69b073d0c2f547e59b3225844c7824f134d06464c982cd1345035e00c81910fca195c32a80d694d727644d18e3714691f9600c8191085e5112365c7110fc9064600c86b51b86183c21786cb0322035c141419186f617ac0c8843d88360e8206bc6a32076001406b842f0d6a29ac98485051e563dda06bd4670d561a8c68880dd0d6a370c13a826d121e40ec217945f01ae10f429881331e5a0a3c953846f09be46f44e44cd78d3a1a7c1414a598d3a0a0ea228b648033306c04d843500323cfc2ee855b1e85006606e80190136342c9dc926b0c1e34440b58283265e27244e38ca7119a33dc4d289910d9e360a141c4350136037400c8d110d3a1a6c1418b9922fa01340028ae921ee179466b90f5094e19241d289c1138e2964653546d8bf22a029dcc26d27ce) (q (ReplayFast.packedGroup 6 0xaec86489c7203a439435f89c10be2462436d50e5806627145bd89bb138e436e02486dd213622da864c2bb0066271402486bd0d721aec4c889c113762dec4558e08a17303744de8493094212944dd89bf0576258c01989c504961384214804914ea1b7404288b713221af484d89c6a1671a745b2837d0d3e510c6df4db18d3a42b415d89bf16ca192434f8033138a012410e8d1d12c6272424d824b0dba22d45638a490ea214c46d891b2a15b0df434f869d21f5407601989c50496258a6e1d4770db929666a086da80971a74212879f262e3d0c02548fd810a515a3b6c26b11f9049e13a843914b2370a019c963216626e42548d11138e049c3b690ad282a42243cc8991203a0bdc4e480332009407680e89bb024e42cc4dc90ad282a26440428d11248a271c3b68bd2a1671b1409350ad937e34444e3901d1376049c1c693188c03166430084af086645da80ed0b311a6344485689b9203a264435a876d024e271c8029165139226fc30384ad1bed42ce80e899112c642b44dc824f15c634444e3929d03dd42b609390498c0e50ea80ec1271a220e344e349478b3a4352489c42d128d1db648981270eda26ec7e5c6b5095a4222489c76d1376128c7e589a5137e34444e384e5137a03744e4876d137610bc09389131322181c35a84df126a1bbc239879b00fe386c4dc4fcb937e34444e384e5137a049c48986070eda26ec26f84a317de402479b855b06063d0c9588fd29daf0d4c2d64e9b8d6a12bc5ac4aa1954220aa3b6c43f0eda159c688929096d3183421a82828edb049c4df860d09621db44e384eb16d226f23cec545094e2c0c3ce869b252a16425b4c37d086a151424342f9a1362362093c2f9024d213e359910885f30be44278b6904d6242a6f5c6191eb92da617c8b69095a2a66359861315313616251887296d32da44dc4c4f8f5e313a5b4c9bf109e2da417c89c3095e22bc1b5861912c6008c1d18145082234448aa867d248a272494c8f5d0d9a1aa479c8bb309be33162988b62909f0be4309937916d225ec4d28cc5132236143cd89b9048249ac4e48d11248a0be430989c30da212bc485836b205a0e7c1b8884f1195361645782f8998b34444e382f90c26270c4d286d128762fde4e489a5126a2fda5b4c2f90d66186c5b493fd0946271c6fb87bd13912fde4dc926b28cd2da617c84a311712d5ea1891f915f3166c86a47c78f0241e217cc2f922aa049a17ccd11024e1ad425182f9137a1f1c2c2910909461ad457c939f12f52be657c826721e92be64e389bf09ca26e49228991253a24323e3c9c11a22271c4e4812713861ef44bd85f30f8d1ef62518d110f791f1e4e181271392344492289a50c3e2be217cc1271382344492289c913860be44d287c712f617cc95c8af9894610b436686b50dea1bbc11b879b24d6213c2e9837122c21234298809d198a3872427c89714d22b1446e82191dae38723e3c4a31a22271c4e487bd8d6a2cd451f87e515f10be609384a30d6a4e7c09384a3138234444e389c313921b344bd85f3253218bc17c900906a616945c58881158e0dc43de85538a6232b217cc62f0d9a137c6358fa1119a14c46768b5722c1049e4dd809b137a10a417c89c912c6049c3e389bf09c214d42a989b91916213c4c845538aa62694555c26b21651f1e2a989a508e2049c2a989a501360be44de89bb12c612c46888799138e2d5427592a11322233404287c6824f154c4d289631376125c4df847114aa049a238c26b08e1049e4b1855305f226444dc824f1376125c4df8d112212049c4e38bf716e24a82523c7992735154e4b1809b05f2272474d89c30d9a26ec4de84290aa6291c52ac6b72211291e4c8877d980a20049044553842226fc2708535092e154c18289c30d9a10a449a8d110f9e271c9a9914a8aa726fc4dc90c91c390be64dd809b137a10a4a0d8065188613ac4b186b1248a34d45559353137d002e38382f90efa002a17cc70705f21df42a98eff14aa457c3b78055148e12948854a558e0e1df452a89c31dfe005c3b94a559dfe2da452a4b338c46379217cc77d0e0e153c8af800b094a158c21282f9024a3612586c3f91b6521960f0820c85630ac44e2484f8ace10a468889c7137e139437f8935109e215456788590fda21e44668e03097a15ac38d83c121b5213e68889c7085226fc27284550dfe213c43288c711a21fb43d4891f897a15ac9e483e7106b0d6441a841290cb271c21489bf09ca115484586ff126a1c7c85c871a909f34444e389bf09ca10fc37f86b714da26e46c389bb09d610a446688c711a221643f687a9211611541aa8865097e12f40739109137e4ce42b580c707ce104c42787e890cb219488489be90cb14d4a0d89c8902b17dc36c472583b21e241728b730dd22c94091919e8dd30b941348338834b07642128623224e1a4431c864115be2c348898151081a3ae419e81c103491b9e5bb86b90c722a2477085af02b62dd2372c4391465158e38388648a0313fc0418a748877372c3f18c370cde418c54140f3916e2d1c2fa8991126a27046ee85ab1b6628bc1e5886b01e64a2404387a281e722dc5a68b07126a26ec35d89c7052a401488d81ed01e614021c8d07114a10bde15d89a50d36048477f87730ede0bdc32c90e4824f269435a89bb0d62271c27589bd01364f9c26f82bb0c0e) (ReplayFast.packedGroup 6 0x1c4406c8a3881d313c478580e90c4e1302944c6331c0211a2931cf81166211a2928cfe5200949268fe822b0b3a17b2682d46523fa34128b7c60b02da17aa888c4390921390606c8e249a0b17ac0b78a1c8ddb11f4388842f1a09087e30491110e2a18b410f86ed0c120df421c80231ed600b45588491091a11942988493094a12a458e93af09ea3bcc66088b7117e4b0c56787a915e215ac33b8411010a4c1210fc60906fa10e46eb8f430bd605bc10f822b006a39048d28a1d1c16106c2b087a1064a1a2a376c16d019e1bb405593f706fa08d43548dd68ddb05b47a185dc871f05b489280cf0c1238148b7812f000a3d0c0dc86ed0e4e0e3c3454ff58d4e3fd2922c1d90c5a188c34552058f124a5a8fbc55b0aae00128e7c0dd0cc2102c2ab8490a3831a2465c8660a35f18bc4ff4b4f8e2a00b48968f0a88e311c4303915e88e31bf438a89ff1ed646bc232809b282251242758b4f0cee02142388e750da2301442a908b08b6124c1a990e1084a008c7ea51af8d6a442273fc5ef1cfe44b28cfc0850bc546264e887151cea25249629466a2cb11f401950ab8f3e3d0c855901c85d30ba48d7515f887218b48a5d0af146544460558f43219751948fe50af8f3e15342a8901d9e8600140e886889eff10e42464f6d83b21a2a58ec62f13e911a63178e4888cb18bc4ef431985c20b8c002431783ba4b72016c3191efe3dac12c92c3215e39d418c8f6b1efe094c33b825f275e34d411b862d062e119401e82b3005a432a232c3191efe3dac12f93af04a634d48578e750f3608dc75986770c5a407418bc2e105c600143cd8eb30b0a077418b4319a15e39d411b862d131625cc129825904be26844eb93af03ba34d499e879b16aa3db48e082e3062f432c0b18b1d062e468449b8319082e1194234920507c5432e3cd933d03ba0acc0eb8c790cf240e4001855e9edb25cc4c5825913ae097c9d7879b04a6268411b90cb05663db2865d0af1cea262c4b9825f275e094c4d0825913ae1e6c11b933d203b077480e81d3270142be857898b048e25ca857cf7f048e3daa80ec1eb1a6a000c9314f6b8c5e25b2768c79f1e4a0cec19c81511c67075c01f45e59dfe1dd21fec7890ca61a1c1ff83fd279e1a8c2f24e0b8c12106c3434db18f12194c16f8c889a4f23344638b39158e1b743aa89ef0a6a27e2626c2a11f52098c16c8b210516308e93a812900112ff63c58bfc97ef127c1c2848697bb053ca23494ba5963bfa46bc1d520e5154e2b5856d078e3132183cc2104590aee302802e85631b645848d9482ff08fc82d40f38a72193c93640ed859a23a202cc05901da18244e140ed80b217bc01989c501e61b6407689910d8626ec08cc49912c503ce01980590b9a00bc4de88b701da264436186bd138e26ec01982b081db03b44bd862300b103b60f5803300b2173401789bd0bde271402482550db622d4563811904220aec2b38d1d0c2a03b44e488eb02fe03cc17bc53f059e1d520bfc0590bde00cc4e282550db622dc5a38615138237742d583cb169a24d40338033138a01642f782550db622dc5a386152195046602c8033138a09542f786db116a29244d28e0b0092085c08c88bd0ff222dc5a6861513822d046fa81ef02fe0fdc18391f681db1e1c17b40599b62270c01989c5009224d469389c90aa60aec80e88d7060a252c4e085f10db622dc5a38b4d01da1c5435e86bb132226ec5bd8059001d03b601989c5137e17c436d88bf0f5222d456388b7160e0aec49a89c7248a41c470087a7145e1e9442884130f4613ec73c8f0b132203b43618b7b0ae5252e15d8033138a26fc02489350d7e1b0435c89bb16f626444e3924525223bcc0188c23116e22d445f8b07158e1ea46ca8e011da1235e01989c50aa626e446b86bf0d821ae45bd8991138e49149488fc091af00cc4e28db11386349c4e48553057626e471989c08aa736c44e18d27139200cc4e28d1d094a235c108901d0aa626e44a589c10be20c6c45a8ac71c3a14c48578f6a929700cc10889c500921b0435c899117ee271a2a9c79f11ae40746d889c31a4e27245ee86b9138e00cc4e284a50d7e1b044c89111160e452c6f788bf168a22d456389bb0d3e10942a9848b0b2a02744b181371295452e01989c50bea25ec3cf842503b21a443168b7f18d6054426f8e50a22326ec01989c5116e442a5eec8d7203a129468e8db11386349c4e48033138a01244e085f12222271c35d8bdd137626f42148afd116e37ba888cdb11386349c46b8033138a27042f8901d229542e632485ca91af36c44e18d27139200cc4e289a52172258c7b9825d04be1b0435e86c3137225ec4e089c71376235c2f88499137a1b643cf842503b222dc3488b070c5a42fa85cc9a5094a347401989c52172258c88889c70d7a1aec5ee8991137626f48abc0850852336a888cdb1138600cc4e289a5222227042f88d272297272488dcd411bdd235e95588d6a22312944b18033138a1afc36086b9137626444e39111116e2b3c24c8085211626f446b92e11691444601989c5221745b44b150b99b62270c01989c5137242e436d85f113821afc87dc9bb21cb33744b150b99b62270c69389c9116a2b1c2a990b8a1930a5484750b9894a1a7c7b592e10915349e34f869b217243242a78f6b09161e1c69350c981ba26f401989c5137e))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x9a455993e90cee02e418c8317232e38ea05cc6771ed638c44a585f11292044489681d90bea17bc00b87151c6e03a458e86330c5a015402b83e508361a2c2068407239211948d384d511ea05040418b4f10b21f84845845708ba504421387b9239e027405c4b4f9c62233446d9115125e0a44164887491eb03a4718894b0be2252458e8633186e23d409d8db291eb18cc718894b0be225243d1884d082630dc07491a7002e044493d86fd0e2a38dc58e804918b22d8a26ac137150e23d40aa84d501ca50443d190d923212ace718894b0be203a4594494b81d22c744a58f6d0db1252e00b87151c6e3fa471840178f12005c1ffcab308cd005e0748b1d0e2a0374a0884e51fbe1e2471881110c5a14c44a5841107fe005c22681d10cb61a242f78623005a2d3c36d8291117e3d5c19e494b8c5a4b2c226c561232503a6316844d084a252c31681110f3e109473f8715163200b436d88b5158e008c226853100921b4c71b86fd0ea2192490a86871f120744017941101d2119487584ab0b2e49a40a88005007e10246dc444d8e2a113406e94111fbe1e7c02481110c5a109473f8b19005a1b6c45b8b07188a075c89790659ee21192622cabd0f3e24cc002814f20ca2f7258cc79f03b241ca226c79f009238c4088862d0e2a2c64016912d0db622f45348425089a31147c4444d96321094088912d0e2a00b436d88bd14d21bf471b8e31009222d4563877f116e2b3c7b5879f0da618b48978465093211348af920524da03a48d7520580921b4c316811d0a7e1d4c8d7d4110c9200bc343518f995a4cd4497515f8c6611a2226d12f08ca1c54072803f0106422ca0884a5089944be8758faaa0e7109483950759f1e1b6258cc425163139de2788e769c6304448d74b1983b21e7c316907281d310a427580490c661c5456387ed0ea21d547c684bd0c9204541f9912708d200b40744933883a48122efc26f03b20b94a1f8e3103ba2ff42f2822d029e463a0fcd351187607e454b44718c5e11c210fc6d11632025a088cf6b0e2a04449d7860720ea4b0c4998677043e236c402915f1b3200b48978715022241249d7421fa2be1c5410f8e750bbe194c71b86cf0c9204449d7860728be1d4c01992c5287611f28afc715043e39d42ef86531c6e1b3c7a1810f0c9204449d7860728be18cca089075258624cc3cd86771ed6457c46688db0ea214f42348ed51b2a11928afc71502224ebc3cd86071daa201438a8111275e181c4998677043e39d411e912f984a119283ac715043e39d42ef86531c6e1b3c3248111275e517c1668753225e41d433b512f8e2a04441c693ae8bbf1c5408893af28be087c73a85df1c6e44bc3cd879925862c74931941109ca2e8446c8b0717f2457a931c71502224ebc30392630d6a44bc3cd821f09461bd46cc838d04ed498e38a8111275e44bc3cc8b1d0f364b0c10f8e750bbe38dc2328c8722ca3464a089245a626231a8afc38d0ced44be38a81111de24eba2efc71502224ebc303862d0f021a1c01983e78f021c3c2ef83ff2499044638a83e7163a044471b865308ce40463c3882f8e1e1eec77f876e822304447b54331852e01246518d6b11c203bc417411186624b0c10f92c50e2a39d412286fb02223e0418d85ef1b52124c1f38b1d0c5a3374232901118ff153466f4111a25e043c7a183312586087c96287151cea091463f88e10f5e236c59c831b0bde33dc1f38b1d009218b4212868b038a0444189512f86624b0c10f87151cea31fc31988db16720c6c2f78da909260f9c58e862d08d20f94808c4251b560df453e912f0aa23d0c8088004a25f10942aa943919be3d0c09193b6a03b071c1894c7f8662087c9628ca30c924b0c38a8e750df62e3429883e7163a15568978f0687cf0cc49618715043e39d412280490c663db46d488b5158e0f9c71b86fd258a380493143e786624b0c38a80dd1fbe087c73a8f6d1b5222dc583941109ca1c7c14b863307ce14cc29b846887cf119c38a80dd1fbe0cc49618f6d282213947e0867703be087c73a8da9116e2c1c38f829705221c3c45f87a90fde15ac2b6813d0c660a3423480c307ce13021fec65314cd0cc663f8b1d1eda31fc58e87150aaa194c71b86fd0c920cc410f8e752562043c02486330e2a22dc45a83fd160e2b1ca0887511946119c29c82c9252a11a4762ce790ced31fe304915e8ceb053c3cf867508463ef22aac60918fe457c58e42e98aaa0ba263fc3310c1218b438a8f6d18fe38dc06e878905d2504483f86870a62139401684111d8a1b7263fc3310e2a31fca08901d09be13d4232842f08ce014c38880d923ee135a80ec71518fe504437d8f6d0662182480e86dd116e2c1c38f846705220b7438880d9051251940f3501d8e2a087c80e8e7498ff3db438a821f1cea4ac41fec53509ca1bec02488b5117e2ce456387a91c063bd49444331a57200147a1862d0c1242ac58e8f6d0e2a0ff471b83312822087c73a83850bd605c463f9244a5733d0c316860921562c747b6871507fa38dc1989411043e39d40e8868b18ff104463f887b16724ac636e901d84963daa7b6c49b1ed50ff63c483fd20390cc6233862d0c12087c19882db000a1c447a18435252e47dc1c284dd0bd60fec7b6817086631c4431686091e86519494b81e7051245142108330a52f3d0ca3280daa52b) (ReplayFast.packedGroup 6 0x35c44c89ab20c636cc1d48a7a833709dc4bc85f3071a26c2088cff9131d03be7b58715005a4ebc30f80ef022238dc8aa8465092e239458e41118e2a03a49618e310d9a044473a92c50486066c232892f11b633dc676821911960274557419b8e2a044473a80e9258638c436680ef092600b49d7945f092e2c74884869f269634d2088c74901de124c38a802d275e187c088862d0336119424b8b1d0f3210945cf86f70d0e458c330840b17b1066e07492c30e2a00b49d7861f01de124c4398677052a38c4366819b0f322c7401981e92822139429a864b1a9907a60f1861f10e61c445d9830305d60a3c84e8f3a81df1c5401693af0c3e517c07492c30c6603bc2329155095e38dc0cd8799163a05140f48c59042a14c429d85350a724724a0886d710e619dc79b82950066137c3768bf908d2030c469808101ed1b5e38a802d275e03bc23291551c6e066c3cc8b1d01d24b0c0a282150a6a504429884af27061c4401942158e2a00b49d784af0c3e1ad437a8237163a03a496191551c6e517c08882150ada137c38c84e517de4024a0886d7258a323478f46d7895e21cc795803308cf1c44811421581d24b0c71886cd0e2a00b49d7861f28be0444319887910ee2c1c5638f1f12961e9c23488731d8907a638a802d275e03bc23284af0c3e1ad437a823701d24b0c0cd8799163a05148aa8e371c621b34a2f81110822085433b88731cea4b14233853103d215c2233c41122c22a341c3809d2012086426f8fce842b10440778465085a1c5401693af03361e6458e91551c6e12bc35a80e9258638c40f58033273214c429a916128220e1c38884031e5611d20cdc715005a35649d740ef8e2a00b49d7861f022218b407784a9042a1e642128b9f0dee1a44343819b0717430433042158e2a00b49d784a901d24b0c0778e37022210fc04d941109d6187ca2f8b1d11fa14d40a286770ada21cc0f4c877158e3c7a077c715005a4ebc088843f01365044275945f01d24b0c0778085198d03be38a802d275e02c63c08d3518ed00b60888715009200b471b80dd1fbe50440778215116e41947b58715005a38dc0588b1d084a1e1c25581e909be4ea20f4cf6b01622c742558715005a38dc3c38425022203a40778215116e2c1c1c58dff221903be0778b1d1ed602c638a802d1c6e0374a0884e501d24b0c66085370e2a00b471b80dd2822139405880e9258618cc660853308d103be38a802d1c6e188c3c384251bca3bfc31688d7225e119406e941108523f7c07492c300923ec47b540b18e2a00b471b80dd28223f7c07492c3022218b414b84f10e3e23344698b390f5e085431180ef0dba124c05884250f0e37948398eff038a52142ca40b181d24b0c38a802d1c6e03747ef8297282213c438f88cd167203bc36e8e31016217c459440ef81d2245c96140b18e2a03a4961802d1c6e03747ef8297282213c438f88cd1672245c36d402d81d24b0c02486d31c62044438a86fb016222dc45e88b5160e29a4563802d0bde00bc3bf941105ee07a48af402d95662c7421280b111821ebc45a8ac7117a29a437d80e92586012471881110c5a1c5436b802d225a03bc3bf915f059e428465183130c92383a077c1110dae44b438a802d15662c7421280b111821ebc45e8a69116e2c1c37d80e925860124718862d052e372c38f846509be13c407784ab282210bc2338711062a0714345864924da173c298837109a649bc1cc46d781d24b0c48b86d6956738c407492c30df602c445a8ac7116e2c1c02486330f4e252c8fa846892970b3c73646d79c6202c445a8ac7117a29a431986d70be225244978cad12963edc465494b81d24b0c3198e310dae17c44a486fb016222d456388b7160e32b496a8b1d084a14c44e08715052e372c38f846509be13c4255858f28224b8c8a446d782f238c407492c30df602c445a8ac711821ebc45e8a69009218cc3bf86d7059e11a47b58025052e04fc99946d781d24b0c37d80b1116a2b1c46087af009218cc9768f810f4611a43fe8331a142407210ac02d213102c607492c30162119466e8f6a816303a496180b1122e1b72058c94b085a38c42f88b290dae38c42f88111225a17bc369862d15662f9c7b58e310be2252431980e9258604448f586d7258a0cc43d187fd0e2a39d451388e10f5e236c67b85f50092071c18980b104292f9e2128493169e2f2c24481cf232e07043454ab389263dac4a4843f01d24b0c7188677246e2acc5a78be7059e311262cc375220131167b584250ace1bec0748e310c6607bc6a98c45100221b42348ac711d5311637d80e51cc6054c4008805158e2334656871f0a62137c2c74be791d220ec40280b503e12f2e2a691c8969f15445f34ab381d219dc0249188929703a49618def122f09747b548f5859e4b7a3dccbcb0e3d135601984718f024b6c3878c3b122d0ffe01d842307ba3f0a074c715002e4ebc61e8715002e4ebc0748e370f3600cc38781f881d338c43668715002e4ebc088809b2822119405c945f0c9610a475f40b98e2a005c9d78111017238dc074809b282214d42388b1c81d31c5400b8c3d275d02e63c4853107fd005e0748b1d1c621c5400b8e370dfa252c2f88949017222d445f8ac70f521e9c656853b1ed62ca431984691b6613ec81240b99c62252c2f880e90cc604444a5912d1c62)) (q (ReplayFast.packedGroup 6 0x1cbc4ec80a70136221c4f98d11142211aca4089e70c321acc4fe802312ea272424b84a918ee289422b845500fe0d4c7ee839f084219f41ba90530eca17040af86a3007e013495d4a2593ce125c0a28a1112b22b3c42c8879119a15b42b98dcb208214cc6428f668e5f1acc53641ed86ee1acc0f68a6d13b107b66888a1106ee09c44c6824d052a07b4a40846b17f223349f8897483db344450889fd28be07b461a89b683db242c1b588af095e344450882950c321acc8b189751e3a0e8c03f84110cfa37ac3548f39176607b426f853110121ea471e4377931a281451289a314d6282c2f9837713b234445088a0528be38dc7fc4377987a29ac138898d144a268c1bb89e713fa026c443897504a61cba535c98d144a268c13886c513b209346888a11052a29aca40846b1aa529ae51289a30d8a27646888a11052a26341268a050d6a12bca2f8e3714d62334442880518cb16b40f6835300fe3c72614c60d085a0a0a512ca251a220e345084bd983ba43b40f04a25939239b41388a051416383c5ec898d004612a42f986b70f1a284469f945f01de289410a84df18ca223c5f787110ba607f46194a25942212a450280ef1852187c10a8353111e28941cf4e6d84e2281470789fd13ce026c44380330f1a284487493ac97b3099c35b8bd89c1f1adc91a8dd584ce2f662548d3e87370f641cd4b5998ca354a235ce0f1ba90dde6888a1084e3187c0258a0b09620ffc138876d17b2268a025c60d09621e641ff842516b22a64542802300960ddc1d1846b24d12f664ba8023136e263430f8799274a2f6484889e706e24c345024b7196e24d8a734c287282604ac0de85e69c630a1c17682eb0009213e25883a307420d0c42743ff884a1e6430f84b100462f641d1834307fe213e4278ed506dd383e23e90e8986b30d426f8c65085e3ce2702c2951ab626da6dcc5311765246e48d826d019e38126acc91b2359331e34d87711e8e1dba658c5991f893116355859d21aa4d82619c37122a102be05791dc97ef273427289d697cf1c3c47c4a2b945631aa562c9d3129a485c4d892c728e129ee25184a722ca345a509c0490bea32c244bc2f71b66418c7cb45b39326225c4ea945f0b361aa435f846f08ea248c03f806f0fca16cc6f086ab0d4618b47ff864313ae0a3494145b3912e27542cd86bf0d5211d4037846f12461aac35185b30dea09dc0ad8bc7058e0a3401948978b32274c35489a70d7e29ec4c98a13112e17bc2fa897d06d63c3423a892300fe2dfc4b28ac50b89225e53d859913a6166c35586a90d461afc1b58896958b056c0f990eb169a273c45b8f1a94f71afc57c8a7a912f11d4491927100de269c4c989650fca01fc368878306e2174c447889714d22d3456288bd03e2084c36f82910592126c14489cf15da49aa58ec6b90e824f1439f467195620df41d082230ce217aa585d0d508e51d5e0ee8756955f2c2c36c4a7b8d523d12489cbc7057a1b0c2918bc70c86057c489820d0d56078448bc3650b91244e5e3815f0a46190c361846d122d1cc6361870b0c8a077c4898bc70a1e1cc40af9243041a245e57c85c8922718e45e648fd86fa16643018ffc91cb426c4ca489d92ee23f44cf88e5113a244c4d0897711fa267c472899d131e264c9c88707122e19244c8877b0ede1dc4178844c922f17d44c7895f122e265424c8e690dbd245e383877b122e2d044cd49178d7619144c8489d934631b444e491392ee23f44cf88e5133a17d44c7895f13264e4491088bd14d2244c4cb80dd1c72268a489c6ff116a2b1c4c9899f122614c458e8b8d1345244e4cf88bd14d222d452489910bea012410982c903221c3c85c877691cb263c4c98977122e2abc4c8899312be23f44cf891314f626844bb88e5163a22dc583870f0642194c533800502e219741c285ed0d5216644cd8d131b0e26642758bf713292c76298854f133213946604ab39dfe17ea53dc91712ee29ec4c78993155f44c44d14a7b8e0e194c3bd8b6b249a264248bc8fd133e2b1446088e512ed244e47e899f12ee265c06e89a3113a19244cb8f0706fa4f7435186ab0bd605c44c88053037a4a5c14748fd84ee12a469a8d3e913b1d249af898f0b62267444e8a8311b62ce4472c95f132633744ca832713364ed44898f82913b1d24a3048998b8e1714351859b16fe0a94026828c905f166c8fe41a182b606823c1cc7d21dd1bce37d82cd26fe28d21ebc03f21d616341eb846e80f701ec647466d83823a7a232c8e50f06129c232854f0cb6196433680050b2a04940918e571d0111963c1882f00650c0e0a7800483d325a404289da822330cc06bc0ef135e035c3cd8e9b0f3626c408885f312f212bc70841118f36044454d8978822326c4181889d1361035e4d7945f01de035c0f4811104ee0e3423246ed842a23644478f3e8daf19642fdd4530ee511964d882150607223c46c8f3f09aa26da10acb47160e169438d8353280104460f480d7134e26bca2f80ef04e604420f4c0ef135e035c4d3945f1ff207a499e898e83d326c435a84a30de61e0476789b681af26bc06b81e912f217cc48889b083d3035c0cdc6b50695035e4d7819b0d6a455425789b718ee03bc139898f134e35ec46987af118e2b1c14a89610f3226b44d288a301ae32b42988f052519035e1678179126226bc36989b10bf6) (ReplayFast.packedGroup 6 0x2e6492820b009e012407d892900ba010c020802700be009405c88bd117e29a45a280bf013a467476985f10082010c012802701f624a404e919d1da6084405187db108645ca05cc073128a013c7794073924a010c0208027004a01cc72484a5017202ac2e9854d031b0de43b44073905a077407d892904ca1b040ae8073199648ec0b48de3169502e6492820b01f624a4132804f009201740218041004e017c012919d1da61cac2f888b7117a22fc5a38a69168a030403f80b9040a2b5c0c3818d084a429205cc04f04161cac46087af01f624a4132829101723e22416c82d124928b6132861d16ad20b624f842d169e2f2c2e9c20b009e03ec494805d00be00148cb816905920c6456b8939013a4bb441680be8417077407d892904ca013c02e805f0926249424d8499128a24f4361842d169e2f2c0028c55232e05a4164831915ae24e404e92ed10561f8405b807f1ed224ec10591070411013e2e9804f125a095c49244898df6017c031853509ca3d6438f404f809e122221bc4e51f5e1b62027c04f086e03ec3928928809f03ec4948925049624c4516894d02da44940274a2d92b203ec4948237086e24941258931145a255437d81dd128a4bbc36980430082009c0128ae709ca13d44a0893d1c1e2d5c6ce8e4895cf10dc4a2823701f624a4980887b10f22ce45838c830e3e25241488ae6945b07645d882b70f2a40f41a082e3145910de2448437046e249412b825d125a24e405ccfdb009203ec49480430082009c01281d90f3e177c63c895912aa3f7405c86d90bde408c76985f112921b040ae8b772341408e32a804e81731bec3cf81d9116e22d45838ac70ea61d441648ed106720a4473780b92033185c5bb4fdd81f6449c4944fdb81f624a4324912698f31e7c0ec8a1d056e056463c8b7502a22b7ca054fcf819e440a7b6c2d912692cfe30e9430886f10dc2e9c93904ba249221bc437091324c41258924886f10dc492849301f624a412b8499125a24f42e9842d0d862cfa21bc4930da603ec494843706ea2d3c24389250a9a095c2448319232e24b20c2d145126903ee07d89511eda06127ddc1e3226528760ee86bd056e47ea0c2c041008600940138a1d1da603ec0c289509f6317d436d4faf917e1ea4980490792a2126449e842515da153c8e48a9f157a048c24447f784c651023abc1dd120d06162fa81848bc7017402f893d0852138424b919e81f703ec7d8447989c215ca234c295267503ee0208043004a009c50e8ed302f2017402f80fb127211a43598d350d6a392449e809b0be6250421484eb124a094c04293d50bc61fd42498b4d20324824135893088d303ec536893881f703ec12c892481f711a469a892d0082010c0128027143a3b4c0bc847926764bb414882c9126a03ec49882cd08e2256207dc1df0eae3eec58d8173226a49c402b8e3105161c4407d800888f3018402e882b02fb1fdc0be4469852a093499d8829160e20ac40283050e2a01040218025004e28740bc86fd1f5e11a45fc84df07fe11e404d93ee9d770d742374a1d943a3aec4a880270082010c0128e490bee3db40c24ebb99ae009c0208043004a2874688895508d231dc688895528be1e6c1c689391f5e24b2727c571277e21ea50ec17906fa3aec30185991c9e17a43248f430ca6195c4ac81710e0228727e2d25502c128764a8804900be018c0558ae90872287455191b31282251449e853109c22d8a7d8cd1112a93ebe14a824d1bb7376c99d4f978bee1b7a7c4d33b12713a3e74786d89edb097c4924f6b9e863c9a0c2c1850db53d9e37f8bac96cf2d9c6114abb84aa32820c2cabb03093b165088919279539ae0ee92228ba7078416243f78ba2174c1fb83729be339ac2b64d6993fa12544f34bc184de0a840ef91f2967b00fc8758b3c96b312640428a74814f2f045ac84a716b2029c3cc8ec497832d6425686b5014e22ee3cc88ba96b312a44fe80a71a2243845ac89e7263a2cd44d14b599ad212a435a89a316b22f04217846f08e63cac6f8902296b3029c4ba8d11142212a487089d9052a093c90c8b589ad32adc0534665869219941a18d689eaf12ac7284f3fa3fa01f23b8c7710ede0b9c77f4f398d461dca782c61720fd3b1631091d50ded397e7d793088deb1ad437a8473046e397a75fc4f11e153a6e92c871a978347c406e850513fa1ad4288842f1a2228445e080a709be12bc87089d91d3608dc13989751346051414a8e9f1d7e486c93587b89d7f0a5426f81e709920b24a2f87b889931c44264828f034e2a3274fc35d18fa11d274dc0dd0336029a5e0c0dd014e01d45e0809a9d03056c7874e7f8d82057414892849ceb19342e54e6d8bea2632730c6290b9513667ed871109b23b7c26d4e378b36036c14647179d9222dc5a68255009217dc423949115fa1c5c0f74e0f8c1600ba6f5c35d23f937860ee826323e530d624a8846873710cc2508f4d08ea248c01190d5007e0dd41cd4b8f959e2c1c6ca8697268d2bee50886fd2081253e2d7894f012a190a535c6b9227d28ae21c8b4e944b18cc8c7489b835e041c01f48878c6a28ac730467da1d211f490d441f971e42fa1bbc41f06d20e8a138d141050d07b630c86b315f503267fb80c8814f0ddc30c81ed1346029c257836b1216226c8168b7f0746378421093f8814f09c41bb81ed1346))) (q (q (ReplayFast.packedGroup 6 0x22fc5a38b07168a24d400b81570d361a94388870b128225540168d870b4a42fc26f8353127a11dc492846f00fe124c0604157809e1b6c45a8a4900e624c40248d2d01f624a402786db002e23043d788431272076449a815712aa1e54153833d14fe29120abc04f004e0104021802500c6296472440b78f3e0cf4347814f11dd005e02786db126a23043d789590e1e29e449c80b70592005c3298674802f1c3c00b804f26760a440398177050e077c0ab893a94f3256438780270082010c01280631c92013c3c48db105be3b4c6928b40927724b423489548ceb005c07d892902d6013c030805f0cea0b24189893905be24d233ac0171d2e1dda0cec6491e4d018e02780fb1252067449e86bf0cea24e4031862d0c7218ec5bf89550dfa376c14a8935125a057404a876480c7018c0c28675127203ec494861700e624c40218041004e009449d8843125a209c6588ac7144e3b4a33ac063033a24f407d89290c2e19d431e8b7f21d605447ab4949916e22d45838ac71cde303465144598092192433384590b2e14c424990030ea119d63cf80fb1252076400b907f19721a445fd867512690676027819d0dba1264492493b80e624c40248843059a2046624882a833b018c07d8929009e017402f88bf168a067449c893517e224b44928085093203020cec8c10f5e210c0c2c9350ba62562031c94500c624e40c28bad12b2013c0ce82c925de1b7410588bf0a621ea453c930109ca25520cec0731262013c024806100be0c4c408882a830b01cc498804f1542210a031c94501f624a430b804900860104013805f004a018c0c287890f2a25644aa86fb129224f435f842d09420dac9ad819d1e1a11d42cd8ed309be49c43258af316c506164a2893b12aa06145bf8949127a2ace35f84a106d610cc4914949809e125427a8faf1de506164a280fb1252076449d89551292185c00b8cb920fe3d2c3488bfb156610e40c24ab39d2e47dc75c895912820a442444185977a06145dd494981f624a430b863b08421a4249dc0fb1252185c31c86b91d0a24ec1ec8be30d461cf249dc01701f624a40ec8cb920fe2fec7428a890e7e2eec75c86a51779241e20e8d910b1923be20e800490cb1ae47f1484380e624c4027806100be0b341894839922611dc1b683651be6219200bc0fb1252005c4a690df0bba0df435186a90b3a3d0c6eb90f9126911e623c8958905b14c43f0c09d28711da624985510b2911e60398931009e012416692ed1d86371a21bc623084a379477f91271632076432c8005029e2f747ff8592802f005c3b48945105a005c49c8769128a1f845d6895901f624a4311804f00c2010c020802700be009445f88c10f521ebc189933b05920a4449a870f08f224f441c8e490be24bbc4a28ead086e14c453c895488f3017c031849508f120e621984a10d7e0dac8bb84750d56166c0378288905b013c97786dc8fc301cc498804f0fc11da649c80731262013c3b489590fc30b349768d15104d1da649a85d38e1e06963c390110f76196455940bf95f211da00bc935009e03ec494805d00be018c492801712aa1c2c1538795156a069449e8945200e1b7445f8b450f5203042b9808509be2df4496401781f624a4492804f002e1b7436d849325de12642f88945127a252458c842d0c7a43ac786401781f624a44928935009e0124369805d00be22dc45a88bf160e2b1c5a287a9002e24b42e9809d017e124c97789450f3e449c58c8425120e192431689590df631ac7d287508ba7017c03185d3128a4bbc2b885730a62139427a8941127a10d479445d38e2a249407d892900921b4c3cf91270c921da424c8907127a256421686fb0ba51da64928073009e012402e805f018202142528b49221a24f48748959085a174e3a885311695005e45b8b4701f624a449a80430082009c0128bf11c9217c400b85a688c318740ae82070d562e940f040b99632069431f8a88816f01cc498804f06362cdc9764073809e018402f80b9127202dc36e88bf11822d143d78313059224d40f1807300ba017c102823480e701040218025004e03ec494816d1da602e449c8073125a013c05b86dd11821ebc99d893508d225543858291117a29a423087930ac62c744ac88ef1c9102de2498461017224e4039892d009e03ec494805d00860104013805f004a249424c893d085a2f2c5a7800502d224d40f182eb175208d44ac809d0ba620ac41487e116722c1c05b86db00fe17bc2de8955200a137c6fe8fd91c9242b42f88ed28ba724b499d84690522255449d870b23d911864a292ef017224e4039892d009e018402e805f0dba082c45f88c10a622d143d487af26024cec189846909be0a441648955126a078c38582891e56249405f80c1013a021449e842d0d7611dc239835787121242105c04f00be018c72740b98172251497780fb125209a4027805d00be1b7449a88bf16422d14102c09d08c102e607d892904d23db405c80fb125210e4117822d23fa02ac0b48de3000a0dfc56e40b983c624d2039c20b01f624a4027805d00be24940398945017225248fc807f01822d1445f8a2d1de624f205cc9250416010c0208027004a02e41ab82051da50d5e49280fb125205b48d6919d025e44942e9420583d6013c02e802700be009439585f1116e22fc5a38b45011a1f5441c83570b55) (ReplayFast.packedGroup 6 0x21f2655c2ed051d31e616e846701b210bc3888c7924961fca63cc71105ba03642868396989318c40334c37a25a3a6a231c6a101b210bc3888e4102662fb42018463090d1b2e077871a88cf079c06c8055085e1b2c0998e24857728346398a00805f1c44233802f21f20d942cd8467005e1afc06c8711051e077c15d87b125690aee38892bd057630da3d8c42f0e2244743f98477202a0ec48a08107228a0b1a233c6bf01b210bc38887b1223a4ad43f9813308ce11dc87c83b1007e041c80a47b181b210bc38887b106ca079c861828e8f631afc38880d905fa0a3c35581df0f62186c61bcfe10b9206cc145402f8e22036409992b50d7e10bc63c8c37005e10bc35f812f189131e6388842f218531263888ae920b20e0c0f34c3780aa4af42cd86ca981b1c4471b4bdd8f120b943ba40c98d4e1a940644bd18c6629424acc95908e52f2e149938891bb223c5348b0711ba372c17b8024802f005c75340ed802e03b2512c01714492eb600b8f9e8aa7005c2a94897802e225a5d4c01722792c3600b8b0c9043005c4104391802e0e425d2c01728cd2e6e00b8d6096fb005c8d8443b802e10ea4a1c017128523a600b88e896af005c70d4067802e019a386c0170e192d2600b923e966f005c8e24b1d802e4bda581c01719551f4600b87d08cdf005c3374af3802e4b52107c017041d2bbe00b90628537005c14d481b802e206a573c0171b790b4e00b82d295bb005c7d64ad7802e3eda279c01709e52b3600b8eb6958b005c77b486d802e21b2556c0171d5528be00b8a2e8f97005c3e54aa1802e36ca3d2c0170f491f1600b87c4808b005c02247c1802e1f023e1c0170f8500ae00b802a94f3005c72147a3802e1e8a528c017186d1f2600b87c892b311bc1ae90d483cb079486a4955933a261c5628a0892a34a3c38d494d8cb62e4a4a4c68d10b6076a4a2c60925e525068758fd8927b1af41568fc9278524ee3118398927310a4a3c49358d460872498c439236524b6370828a925316747fb4925937e22444de48118f1230ec408491b916a02746af48ef8e1626fa45cc42909c2125453a48438a9a1544002482d9d721652408cabd00091e760f08b9a86030df4308826927ee46fc180478f8aa23d0a373c1d90c161b9a3b4c1d716e91bd67a191848de339cc57a46758d723cc22f1c56124bd171e36085c70b8a1aac2cd8b7f011e0832244c6c104de118430b815d1e4a11e631d8e8a88d3166c6db4401894e22e210cc29108c100060ae80010b89082e301859906fa2d941cc8401087243da102c609262e2f4435181b9162106162498aee82ef157c81c415783ba05b48d68265233a30849d38208824f1fbc7c640fb80a60154718812a80e70adc74140638c4641fa030cd1113dd017e3c08cc722cd01761f3939c809f1ad4668404389fa3a8a013c0171ea900965288017804a005c4a880fb1252010c11b8273125a249401389550d624ff404d89410bc625143c79182804f03ec494801712a2010c139892d124a08dc0138939052a11a44158829100a2c1c0f88f7900fe24f45f784df0e3e40147b34043802e254407d89290336005c4a880250136250402789450086009c49c80fb1252189468086b11a6a255414a84890f022562027c043002e1e644a84043802e254407d8e4b1251009e07d8929002e306c4a84025802e25440218945004a3f2c49e4025804a005c4a880fb1252010c4a284a728d624c4367860f159a24b401389550e92017c21f804f09be13ac4a08b49086a11f404e879d24d624e411c8aac809f005c4a880fb1252183c0218945215a005c4a880fb1252183c0218945094e2b34496946b1262009401389550df62c0c49c8925010a2f4a021c01712a212a400b895101f624a43078043024e24e2021c025004e255437d80fb1252005c4a8860f00be010ca358acd126224b4166823908d20a5441584890f7220144a084df09ea10d437a893c808725540128749002e25442518925127a321c837892c804f009c07d8929002e453c4a84027804a03ec494801712a2018402f823704e609d4136892d127224c416686cf10220c4a012c0fb1252005c4a8860f12b22eb42328945004a2554358877910fe1bc4492892d046e3b542f14025804a24e44ac801712a211944a28bad01f624a430786ff09ca009c3c08eb30083194c6634027802e254407d8929046e09cc496907b08d100964ac801712a21e1400b895101f624a4307887f125a25642328945175a246c54d8925126208f42f1401780e625140138041008600940318e49002e17c44a6804f00ba017c21c837d02ae24f424a86dd041622fc2988b45040a12420abc0270082010c01280631c92005c2f8894d00e6251466f853125de082a039c0270082010c01280631c92005c2f8894d009e03ec494842502ae2554039893903b21e7c21b9127163225643248f430c5a053c4a487690db901ce0c2815712aa009c0208043004a018c72480170be225340398931009e012442182cd0df620ac4138cf7158e08644168b8c82af009c0208043004a018c7248017084a03ec49485f1129a17bc0398793017224e40ab86870c7e05dc49a8fe30e161a743508cc71cd105de8a0893482af009c0208043004a018c72480170be22534324865308f1005e0138041008600940318e49009e017402f86db116e)) (q (ReplayFast.packedGroup 6 0x262c3008a090416280c6488fd48c031804332898a8c031ad451f915d0c0119963038179004619944da867189463b543388afe90af2d44405caa125cd199610890490c03181c35a84a30ddd0a0e359859910162db450f93e50cca037a105cba509522d0c4eb86190d66340499789fb1836099c4b989a10c022794105835301524fbca0c88568153186421a80a90b320a0a105cba50c0219f42548b430c321acc9978c1b290634048b189fb1422082c776922f0136246420893ef28322d8a300cba509522d0c30c86b3265e306ca418d0122c627ec5088601085a0dac9178f0d1dda137ca2f8919176610446624c1b8c321acc25486ef16871acc5a14ba58952310c8a94b9b8f023bc25b3c35326290bce38782f3051d0d162cd83450b812b8e31d932a95ab00fc792810911892aae07e8c2295372a845e84a938e1e156253dccab24ad222e66f837d0ab6410a43fc269019e05b47d945238a462b7a434c69d0d5211ca36bc62308420e8a314c7c30ffd18863ec87ca887b335436d437b86f610f22dacd411941135626a81ed13de096c36e89f3059e22dc38a90e9009222d456385b521421d5408d88bf168a2bf422480bb12d116d60f689ef04b61b7416788b7160e22d45638a830c5231aa26ac5670fa207b44f7825b0dba22dc583871521d227cc45a8ac700921d543f189f303da27bc36e88b7160e19ba1a5c6090ca608148d141ed869607b44f58d1113e213544cb85b5139a517ca088ff88b6b16d40f689eb1a2227c402587810696302c4408a9300661b5c6d88d5d01c627b432485cb135516d6644804a89ab16d44f684d5009516d66889426869707b41a5804b130227ac3c085f31de227b2235c26b16420b645b391d28097012c2358996809707b44f585b513e201844f4804b1816222c57188811526029c31087c79c7227b2310c34b13023f2c4ed8bf312d1012e1a5898103da27ac2f9804b13d901860308037187a276a030c6d300c227c40f689eb006e276c35a834b130227342358997049a0a54a088c73119a22144028dcd18c911ae05386d300c227c41c68620806f1b4c03080a713e210fc3e389ab03da27ac1a5898108d627345be8997006e38b44f6446b8f8e29b44f8843f08d6029c4d586cf069626040f689eb1a6a08ec5be89cd0d8a27b42f9800f28e91f1e21f85670b6a27c49f7896910d234d455587c690d329b42b3843f0b6a27c44b480a727de1f1c4cb8267267a18861a5898103da27ac9bb89ec86971b4c0308a9b06964fbc23280a713e2276c310879910fe25a44cb808514f6438437b89cd04da21a254dca9b15aa2adc4cb4ad58d6a0d2c26f93fd09462fbc4f8807f0f361e044e680a7273e21a65ab89aa901b1e6454d434b8696276c54d880d132e0d2c4ed8d110c421e6c3c0879913e2273405389e9052a401446987af12d2228c5cd931e90bf1ad421684a32012248c295480d86962adc4ed434b92d20d2c6858996869702141a5849713d21894232880d10d2029c4e689f116ae291c4d5434b86961ac44f88c1b0f8f02144e6824f052a30bc4669005014e1194a4389e88b6b1b4c030434b8da60d2c03089f0869702142da84570d2e0d2c11b827503ee0a544e645b590be216457188cd147e27348028295014e025c3e389aa83db07b42da879b139916d60f685b50f02029a484d3ef1aa51dbe3678ba48b6b07b43cc876f0c021dbc688861312d227a40a28909130209644f886b313da2b544cb82950066319c0f1883b0592361435185b51dba3c3a2dac59b0d521a8c5bf85b50122013423b8fff051136163098cf1885a4d6a633c6cd060a26ac98f8ba495ab27b418286131b0a26ac98f842d094624244c086cd04b22b523b7cd110e92184c4b489e913e21acc4ed93ef20de265c64389ed19e234444f88497028a0c1498f876e973709b457f49099a2227c4182896918ce265c127890913564c7c3678b9a9213319c4cb89691a2227c4136915d1212276c83789e898cf1acc30d82731a011dbe633892e8daf1d2401988d525b61b5c3b74c898e922352071c2ef1912103407188a69c4b1af408482bf0411386e54494069c1f3c1c66f8ab10c121954a174dff8c7e16ba6fec61526e5379625786a50d4618648bb4de3881243ca6edc0df23fa40e26dec0df046915862b091c883cb127c0f24db3807a4f326cec1dd04ca49ca6b6ca3b036a2f1a17dc2fb050d35862ce8d6c993f190456f809524712efe56f85af178e075ca34490f93f214c429a8bbf193e27ba26cc4df1fb10f661b684d8832f0dac1f083d9032e3c3a377c6ef0f3237dc4874d5f81be088c03e4d25807228c40d48a649a2b127c6ff4cc7812a2be4907803e996314dc0124cab81be1aba63cc6151e1d2fb60988bb495d3206c187487d86ce4bea3f9c72313791ec624f89fa8b0f078c655800488f31b040ae826508f2415226cc63b0b89119e60886da88c717c442344059906198a201c58713fd00be38880d9005e077c147813323c24ad2017c46308ce03642178711005e143c3f98bed09b20ec43d891410c8228ea017c0d900a61c44017834f885e47dc2019160805f31e4017846308ce0364029842f0e2247dc5f684dd0806137c1a7888d00a647dc06e921915d235f404e849310fa4ed445b88b5160e292436589a12372101243ed257136628344ea899f09a2) (q (ReplayFast.packedGroup 6 0x13d43e788cd17f200cc3c0870f08e207e44e940b1816200da1dfc5f30ba10cd60a1802486533bc4254837d0872121c3b08ea085f32e6c01b40e3922a1132054c2ef03c61c3c359826d087208bc417888c81131e0438780e3152500de35b84f5014e02a41df80370d9a022417c8329066a274c4ce8693130d0cd6194843f0c0e46f2194c2f90d6e13d405380a9077e00dc04493b90d9a1a5421f809b13a627b44ce853526f90be605483bf1ba9022630f86e2806f0efc05482110d6e029c38a843f0cfa13d401b83050dc63c64303809b03da10a429a8461118e1b2a01bc3bf01521c5421f867d014e1adc01b8a8503da0ca41338b6f03d614d427a82f90eaa0bdc7b888790ada3bd418487cb211e1f4c21488cd11a221643d48457196e2a4404443298d6e13d40538037150a07b429a84290e2a10fc33e8497065216844099005052a23344638d4d10b22b1c3f682f7097a12fc1f987cb0f8a20dc3f48d77066a116a409c53505f231b43a84329892e1adc0538037150a07b429a8715087e19f427a8b71133626745cb8dcb25f21e8c0538715087e19f440983290ca21bba5cbc8d10f5232dc4af4b71892e1adc27a80a7006e2a140f685350852401464588c7158e32b44b744978d6e13d401b8a8503da10a438a843f0cfa125c10c4813814e14d438a843f0cfa0ca43a844978c0e1adc27a80a7150a07b429a8429077e1c5421f867d0b323c9c32487511a9a2e5c14a849712bd00de35b843f006e1adc053853508520efc05482110e2a10fc33e84f5006611840f18855118e1c7c14888131326099c104807f08ae2dbe2498d3e90271adc27a843f10aa10a499343bf8152084435b80a70e2a10fc33e84f50d361a8469a803308fa07b42148535077e204c5b88b6f08c32b1c3f6875508c21d425b8c535085213d480288c7158e1fb43aa84bf05922b425b7c855264d288629a8ac70fda1d543d384bf022a2082409c43f006611f40f6842904220c143cd846b0522423c6a688c7158e1fb43aa8461897a12fc08a83f310410efe21f803308fa07b469a869b01521adc05387150cfa13d43668cd7077e41bc7e889d310b21e6c4668cbf08d50efe05386cd12dd0d661a98d38866b0efc1ac4037a2ca00da194c715087e19f427a8460815302a421f809b03da10a491a87150cfa3f9419486b7087e1c5433e84f50d950ca635b80a90c3e029c21f809b03da1c5429292350cfa1acc5b78b430f36204c01982f9092614d421484f50ea21d5432482c91442075c19a83291cb2383401f8b710c5a393489d88c700fe1fb4695810c96e34d543434b6f8d6e02a4053843f013607b429a92350e2a19f417c8f1e96d3255c4e9489591be1ea446d88590852125c44a8455196e0f2c14d4a95958e1fb4825476d81de365a054c60d015212a48598a6c815302a43b6860d1ff51db630680a90d6e029c27a843f26ea2da47a08c8703da192407785351a92263c4bc89af134e4a9c7d042199fca1b2a054c6b7087e02a438a867d09ea0864230c8d904e72c1c3654219843212a435b80a7087e00cc23e81ed0a6a1c5433e90e11e3d0866254843f006611f40f68429043207ac05486250d6e029c27a90b30eda28fc5b78d18843302a421f80191a6a189410c82751a0108660f686b7014e13d4685853512be263c4c98e65196d02a635b80a70e2a10fc33e84f50d6628fc54a8b71015207b429a846112c2263c24b814504e6086469b44618d6613d429a8ba111b2237c58387a9211e32dc148895f04e611825b8c6b3147e50944c94a958d6e029c38a843f0cfa13d405481ed08521db44b289a70d9e4d4a3b6c1eb09ea401492291fe8da311845f483691e491ade21f861f09521adc5368d010da2458c3b680a901362da41be93948edb1adc30f8a6d0da23404133899912d6273c0f68b7121911b4621f861f09521adc6fb86d11332321c68089f7014e29b44e789ad059a08dc1408f7719f51b4630f84a90d6e37dc0538a6d0eda273a35bc4a90c3e0a0421f8d352166026c4fb81ed085225ac35b89ad0da21df235bc6b7087e187c25490b3013629bc4b58d171a6a0a0454a879b139e0a546d04a95887e187c25490b30136345c69a828127361bdc4c1826b208a273a542c43f22c9204e359879b1dd51e166ae878504d62a4c7dd8b21081a312a3b6c9ad0b0b0b343b7420b9a22012e105804b0f323bc2025c9730eda2e944fd89d70b0a082c64389a113ca459402593ef2832472a3b6c6c50417187c2c289e50416280c5048c1b084a1e642588973102634d40428c2f21c21db4542898b136a0dc454a4c2f98361e644098d350d3e12c430f86f70b0a27945d2809b009610a4917867d1422275c1ff826d136a46e457e880f271e0274245853112323e8a60dc58501362e944fd941913ca012c2149356983310a43e74c158a9a306244ac8d90fde236c42c84ed08ae039c25f46ef85ee28ba300d057191d16162c286b5095e30f430f86ee8b0b1ad42c2910913f516165d28a110c02282491786b50416280c2c28493273e262c011861f1b7217cc48c8cad11b622146768cc3182a173a332c9190ba116163008a090416280c35a84a30ace2e942c2939f131617cc0119483245e284430f8db90cca3b14691938c8ccb1ad42b38585273e520c4478895168e1ea473e8664976748bc76246658046) (ReplayFast.packedGroup 6 0xc1434792150c5a3a6c73785a913d617fc3e345a9968e07ac07a85a907920a6a65ec6350f4532c60e881ed13de0a143c58def117a29a442185550f8d1e2e0f689ef0ee207644c085f50bee27b479389ea8ee317bc70c465d8f163abc86387710cba0012655c26f0da132464f88c8f8d7a3f8c4de4c898d86337c5588fd90aa243c263dc8430319313662689bc98ef12244c04b1784c6077418c83370cf2048c18b4b0b8d8610cc58b8b0a974f1b0c1008f68850b26f4632828518ee08dc0f689ef12d2097412589cd13560a8416c879f174d31de0f68c7713dd0a160f689ef050a31de4c0825f12d12e965d289cc850b31940f689ef12d2097412589cd135607744de82a105b20a14633ca870d0131964cb81ed13de095c4b441a593e623540d24c4b859628ba078c0f10535310e4f481ed13de30ee24d8968985f17d44f64c21878e1e8a60fc8b7169a306e21f8b8583d207ca523c9ed173e07b44f789f30e2a43a445a8ac7149205fc45b8b071b2a22f45348acf0092085c5238b85181b0fd44654a47887e2a8451787c514a2291c3ed8c6b079637040504bf7917a29a44784b3781da201460f8445166d1a5e0f689ef0d2e233459c8bd399ba25a234bc1ed13de1a5c5d2c25d12d11a5e0f689ef0dba22dc56784fd174a1a5c319871a974b13f422a83cb1a652e7e0f689ef173712644b44b9793d60374502489b9e56226c1464b6f8c061664678422b845630825a1c43308de11cc1b38091007d2c2e21986c316152ade45f87a90d6e3bd44104a6183b20ce4572907f024a3d0a16bc04505ad208e2998cb0873f2dbc589419b89de298206bcb9f0336035c5d2419b974a066c13ac0230c32242c6f284af06d62d0c1cf8277085a0dd44118af909d1066e0cd8d11136a00dc4d484a3211a2e6a0cdcbd303362e9425189b5156e263c5cb8018833709d40cd8ba497a74ff45d2c9a9006e2e7e68889b4973726bc68889b5006e26a42d080d6972f00dc8aa89a8971326c424484048da31b0436846fb8df621ec4668e030ad61c6c38f83c705352dc65b789c494ef482c53b4b6fa27244da570cb2b1aed2a666168653162245bc20486c895171af48a680dd127b077c49e4a8586fa4f62538c8ad13c5152696c854894c31bfc43388cd15c1291e52384ef0f45291e4ed898789fa1e8a499c8b7122b2c1c7034853894a0df43048dab0872496a427c0ef146920de17c820a8fef058478745df8bbe1fda409c42509564b2c77f912f0b2a075c0a7893300091ef63558161181a36ca3ddc61506d612ac21286f70746056c01146f7895643ac7af46e3941227dc72688cd16723c6a274c6bf1e890e9e1d384e909791ade45f87a9116a2b1c65e46ad84c6108c20e83191da11a4e2128e510c4b31ec5ba44c99d5242ea17ec4a11ebd08ee3cf861703b24dac83f409b80c207ac00c8d9b014e352c8024019814e1bec17c8061052a00dc00c939f047648d435486a50d5a013c04d401982f21bec14a80370d661ad400c89dd13c2259c68b902b0d9a051412790051a9a1ee44698651059e1ebc022919a8477029c37d82f900c20a5401b939f246a08ec04dc09b12ce26a48158d5484770be4312939f246a3fac11b80a700c20a540f5823b26e603bc37980d68477029c38a939f0c4a1ef405681e709920b2442982fd047614a49c1853126b218b474080ee8477159424590f1034e11cc23a8a710519018617c81eb006e1c544e789cb13a61ad42579155014e1adc11d87bd0d26018211dc1eb006e272c257861f05f2274c35b85b313a2269c216915512fa17cc11d406183d600dc4e584af0c3e1adc2d9915521ea08dc05386b5139e09dc05687bd03ce0182264c42d0d6a3f1c239847509920f7429580ff14c101864d380a70df600dc4e581eb00c21b2a2d9c42d06d616cc9ad4061885a029c4638b07158e3c0c6569451059214c403084c91e6d1ade01b89cb085a45540538715095e1ad44e781eb00661a4c35b88c7158e36e465646b783c6455405386fb095e1ad430f81eb0e2a1b2c635836b1bca18b478e89231e1e3cac48e828c8d2710b426f8bf71e9a11cc38890ce8baf13e42eb423b92fa274c11d80a70d9a4e145458e3885f30ffc05784ad0d6a07ac3cc907905f119f614a86fb119a236c802871d034613c45e844b58b0a26a2126c61b0d664cba057c0af08ca029c01b89e10d9a026c4ed89cb052a1bec1268967148e26a45a482cd096a333a126c03708ca026c4ed80af09de13c405389e113960a5437d897f049a294483681a38d9a0bdc4758aa0815f1194053803713c2026c4e582950df61e6425380af034624344bf40af88ca029c80288d30f5e1b3401b86fb13522cdc66c8bd3059a08e405793b28bf70b344d444b1800a1534a0e446b88520866275821885f31e645c44037806e12c454c8033087e11f40f68037096210943cc91090c3e305417c8e111b5a008c2a88fd5109e00141ef8b9e85f300dc3cc8ef108ca0be491a84b10c3e1bdc11b91091a6a1c5421f8a55085219f4053846b180a2004903446b89d610a492842f98962187c3cc86f7273609ac1ff41f9859a08e478140b18d421a6c13582d908d608bc1528c23051d01966da888e806f02c417c80370f0207e40328c76892f1e04230c70f07e71eec61d844d0bf507e601b82f901ba07b437f84290d6e))))) (q (q (q (ReplayFast.packedGroup 6 0x27ca023c255008e26041738011139a07b44f7825b0c9214c46ec8399930200440f689ef0bde17dc2fa89eb13da109431c8675264a35ca173c011139a07b44f7825b0c9214c4873926d0bea0b9a023c047137903e65ef86a316b5011e12a8047135614c43248011263e131c46d8b3911b22c1c206878f01f10c6e0f689ef00220c6c4e640f98e0207b44f78011139a09143a489ed0cc206ec18d8011139a07b44f78649009217c44f5886520e627c43168b7f172235ec26f899708b203e4554404783da27bc3a4840d0c9214c402481e30b52439c142875124da236c2f78b390dba124c02389ed0cc217c44f58c13084a12148fe835f0731011e0b680471e8516a62d481ed13de19242988dd910ca3f8c4f5869d0be24fdc4f645a98e1600444e681ed13de09445ef899684ab1d844f987010ec227cc324853103da27bc024875111b62ce41428def04aa27ac2f882e78f1e27b212ac1ed13de0a1436e857905fa19fa0c2c1c12419004600881ed13de1e7c0c2862d0cce10644f882e709be16a42c991130b1a09545bf8493108e27aa2d4c0110a6216a44f9865b1dfd16a60088185083227c417384df0dfa0a143cf864903da27bc22c825524d9106633386690f3e18fc56f8a890a3e054419e8593038204cc206800485cf1bf41428011030a199c334862d0f3e07b44f78e9b0e36233459c86dd092609542cb93a10b2a3ffc75c833d0382001212ac185002207b44f78151029e2dfc7a18cbe830b1e7c00882e7132e07b44f78b19130209542d484df083217bc2fa878b13da276c7a1814f0e2e204c0c281e914e9204e0f689ef1632260420c85f513da17bc8574717884e452a20cc5a909be10644f88b19084a1e7c17389970e2e22dc5838b4d148e204c87589f303ae31ac348861501dd291e4ed81ed13de260412a8c1a8e2f07b44f782e7132e2c644c082550f3e37bc36f89f3102619fe5cd89da8b5326f42d4841913e21bf40f689ef05ce265c58c898104aa10943cf80110c9212940d2858d0a6249b22d4c4250f3e25a420c89f10dfa2c644c080110c920b9c4cb81ed13de01242fa878b13da276c3298f43093227cc0a785931746307220cc79f083207b44f782e7132e2c644c08255084a1e7c26f851916ea276c0eb86910bde18544f585a917361b7a2d4c2e7132e07b44f78255009222dca488ce512d1106616d85ae864b1b7c11dc00f116d06e60ec9018802306e420c8717047626040f689ef00220c944f685f50cfe16a23bac4250c2a1a1a33fc011064a27b40dc84190e2e08ec4c0879f03da27bc45e8a69137a23c44f987750bca4b2c2c18682864b06e420c87170f3e17fc85586870d12108c0eb803f137a032e065828a802306e420c8717047626040f689ef002217d479389ec802307b44f7801113e206e43cf84190e2e2dfc0a8833d0cfe074431686fd050a0c9474d4717802227c44f58717199d1dc693a82348e2f07b44f785f70e2d106620c8423228a26f22d4c28503da27bc6f78b9313e5106614884190c5a16a44f58b7f054a26f22d4c5a90e2f449c4c045a9802227c437e81ed13de17dc9a64419852200444f886fd050a1e7c0f689ef0d0e1a342f7832f03a23c2c192c4df1086164a008c01113d621944de4011837210643cf82db00220c942c1867f0679004616d879f037207b44f786250b5e18b456f815106760cf42cb823703b2124c0088980886f17dc60844198f3e1064544851d084618fc2c9832f0d1910663cf8323064a2b7c33f8e70864b108c3cf90311c361a1439643238f3e18942d7911315bd0c7629886e485b70a9c4de41b985ce319416d879f03da27bc3b889f3063a43a40dc82c90ace012434785ef1bde22d45638a49137a0b644d5905b17590c763b889f303720b240f689ef00921e5c16d92150d1e189431c863f15be17bca2e89eb1512054488985970a62124c18e86df130222d43058ac7244a27b216dc419137a0ae616d902083730ae40dc8419000a0b744de431d83da27bc17389970bee0c744f886250b5e165c316849318223e5a15cc2b90372210a18ec0490dfa2c9c55d42b983b226040eb8323063a0c940f689ef05ce265c2ca859309260ae426f90eb13e2276c3b889f31d9222dc5838c6b137a18b438b82d90d0e27ac4d585ff148d0b9e3cf828503da27bc2d489f3086e260417389ed0bea1b6c45e8a690ee2153c0f689ef009238d23b8c2df13790b9e3cf85a913e6194c174865d0d460b9c0e882030bc90b9e2d489f305d20b9c329879f19221dc434785ff199d0b9e3cf841d084600147928abd05ce074494544378f3e16a421b89f2999f07b44f782850db622dc5a38cce989b31344d54ccf981627aa2d4c28503da27bc2d488db16721b746f78493173e276c3c58981085a41a458c8b7f00a232fe4f585f113d91e2e0f689ef0bea17dc4f68b6f13d516a63cf8c910dfa07b44f780490b5219243a88a830a620b244de82a1198a26043c585f5197e27b43348f651e8533160ec826f067132fe2f782a10f3e324438a81ed13de26042fa85f713da27ac2128f430b321b047ae8023029e38349ef85930a5a32c6026828a8f1707b44f78c91050a37bc45e8a690dfa16a432480490ea214c43cf84250f16053c6e7478b9e861f1a2d4ccb1084a07b44f78c91050a1e2c6f786fd116e2c1c45e8a690f3e) (ReplayFast.packedGroup 6 0x120233fc23f13da36c44de45d989260df47bf42db8bb20b6c33f89bd0e160a9c80a467f847e27b42ec867f002215941c2906085b708fc4f685d90cfe07b44f78541132e00444f5879505b615947a1878b1302477c3168e0a8f1707643058d9085b71e542ec878b03b20b6c75c478b8bb207b44f78541132e26048ef89bd0c5a1c2c1538e5d1d1119fe784844c8bb308fc4f682df0cfe26f43858ab50bb11dfe16c81e318ad19fe2a08c648bb307b44f78541132e1b7445b8b4d17090b7e00889e903da27bc24a8cdf13b508fe0f689ef0a82265c00889e9137a19fc4ed84950bb20b2416f82d913e626ac11f875f9f1e1b722ecc5d913e219fc4de82a70e16004453f8795054e1c2c9e18903125519fe2ec89f1137a1c2c55a45438a861f1443845d9937a00444f4871713e61dfc29d867f13b61d7c2ec88b5158e1c5487487a70a82265c45b8b071cf228bc2eb87a28eff19fc4ed87170ebe176445a8ac7195a27ca2ecc1ed13de17642f882fd13d51d7e0f680110a82265c4f489ef0ec21c5c4f9801113d2137c3af85390a761c548748541132e22dc5838e7915361c6a3afc7150e2e43a44f981ed00220c144f489ef00921d7c3bf88b5158e1d5434b8ab68eff07b40088541132e27a44f787619e3625a23afc71521d227cc008828513d21d7c70088db19ee41744b4475f83da004414289e913de30ec36e88b7116a22fc59c8b07158e1ea4701871b0f4e15ac6108a2e8e2f1c3c368467f83da27bc142801113d23bcc2a08c1f132d19a615081df041a082413781628bd313e43198e9a8a8317a446a85e90a8219fc4f88c4d042219a43a48ccf0e2e1c4c2ff8bf10ebd17a633f89f10a8219a462682110da227cc66787170b3217fc34b801103da27bc54e86490cae17a485489248e2f15042ec88bd14d21f1a368c7890da2113432d8ef88da31e2478988108a833134108866903da27bc2f785410da226042fb875f13d51b462a0867f13e207b400889ef050a1a5c36e88b7160e3f7c13786d113d61b2c63993ef05221b0c2ed8e0e8d2f0044621467f802226f43ca86bd0e1624ac55a893c8cd30dc40f689ef00920df44f68541163e1762333c4df0d9517660f689ef050a1b6a19bc1dd04c62bc419b80ab0cf116060e9844c8a8307b44f789ed0be217d463b89ea89ab098c0ee822c85e707b44f782850db90b9e09682f2805b07b44f789eb005a16920d2c5d90009011e09c809f017500462c081a50dfa0a1400881ed008e26ac4e6856713de01241738def117a22d45348ac710a627b44978cad0efe0d2e16787d085cf011c4d584d50bde07b44f785f513020d2c4f581a5002207b402389ab05ce27344f7896919ba22dc4de8b4d08f24d8c4cb434b808e26ac1a584d590a627b21a5c1a503da0d2c4f741a593e2069400881ed174a27ba0d2c1a5137a3f8c35e8997116e2d3460d82e686631094252941c834b00440f689ef05ce2f4c4e640ed81561242023c047132e324400889cd03da27bc02482e7048a069436e88b7160e22d456388c10f5e160416686fd1b962cc45c687490ace135434b8a510f4621bc3fe83310a81011e07689f1002227344de8fe30ba627cc16681ed13de09140238049034a1b7445a8a49271e02742d4c69f169506965cf82e681db00444e689bd03da27bc12282e7008e01242d481a5059a03b459b8cf713da1f849c745a98022273414a81ed13de09145274581834a26f2242c43311190bc617889f0890710cc75d8b428793187474042e793b612ac17389eb0c2a3d7c87587bb0c7a3c3a173c04713b6326c4f881ed13de0b9c4f6834b8be20bc60f689ef050a2962173c9db008e337a12ac4250f0e0d2a0ded0d504f904ce21986c312b1011e0de89f1050a07b44f7854f13e6439c00889cd1086011c29882550bde04cc4d5931f171a236c46c88e1110a2ce458387af05e20a5c14a899712d233744ed878b13020f240e7862d05cd0f264ed81ed13de159c38d84df10da0bf464483c913d6447c4f642f18e3a0c3431681c505cf1a242c0868a826726f412a85ef002227340f689ef0a9e27cc4218133008e14c40f182f1090a11fc24182e7030a34144b486a313d627b465688db22ee2ce466e89da85e307b44f78c13046a26040b78c2e85cf1534099839884ab06f414281ed13de153c4f990e70022153442181330a621b6c93682e7116a4c7c4de8ac704aa0bc41ccc1e31c620c6e555828e85e3153c4f981bd050a004409988430a620b9c98f89bd03c608d40b792d713d909560f181ed13de0124351864b13da05bc80d8234837b06f46478996837b06f44d58011139a07b44f7854f13e6210c09980470a62012412889bd1fc6219434e89eb0e02095436d926d116a192c56389ed24c205bc80d42558f260c6c0b48398837b00444e681ed13de153c4f9853100920b34647899719f242ea099c84302660bc44de4133908606f4023853104aa0c6c4f5813313790c6e0f689ef0bee17c44c085dd13d904ce0f689ef00920b244f98011139a14c4421813304aa0c6c873875511b62ce417585ef084a4c6c2bc82fd17a6276a18dc5ef008e07b44f78fe310ca3d1c65f4255802227344f9825513560c6c45a8ac708b31c045c642e783da27bc02490e71805095617589bc830b07b44f785f70be226048b789ec808f10340c280470a9e)) (q (ReplayFast.packedGroup 6 0x22637c826d01121ac4025803712fe11f400886ff1a6a02c44e582f9052a4fbc48640b184da11f43cd80b084db125c688804b08fa09b41828401094e00dc3cc908916aa0be44ca4401814e012c01b93ef2056100436686f913c1100605380370df212a430f8e6710e651546a6426d9a22012c01b8a6d139502a63bc8a9281134e8c13681e327da012c01b83db0802277423e93ef0152277c4e580110dfe09b404489e1014e40ac30d8feb09261eac97c871f052e1e8c3d9878b11bd1ece36688eb0ddd1eae468878b8f5215b43b0c14512cd186e23e804b006e0f6c2008089014e40ac4f086cd27de272c69a82951cce3532200c7991ba641e44ca93e7106d0a0e226917881531b4c14180a907e50a0e02580370802186c711847d0506278481586cd0e92388c0f1804b006e0f6c4e587610c3611f49f78d4d0506399a3b0c03705220a5484189948df318349dc91bc8d2f04f4167830e8bb300cc4e2450395f203a21f9c0a7141d0b6e91586dc83db2f1c24140118022006ca2e41e983aa06d200dc9bd00221be400d82db13e103a635e847710720db42df92e8811b1e8c86c401b8dfa0046046899703d227c407489cd03da27bc00d801113d21a5c142c25100923f0436e84fb09f222d456387a3129617620f4c1ed13de0fcc4f681e90be2006c04689971fd20a120f4c1ed13de00444f480e9139a012400d808d132e0a1445a8ac712960fcc4f687a715421ecc34b88bf168a22f4534825113d6140c29887610ea64c7c4b4814511e2232c1b8802120024fd40f480c08ec3006c1f9864b13d9140e1f989ed011a265c14288b5158e32b400d43f392d2006c07489cd07e60b3434b81ed13de00444f48049011a265c14288b5158e252c45f87a9168a05145a987cb0fb2140c0518c468a0703a44e6808d132e07b44f78285117e2d1400889e90092006c45a8ac712961a5c1f982cd0f5205145a987cb0fb216dc550886b263e0b244de870b0e2a276c35d84330a8214c466083c50a0516de0518c528a83078c446859d21f247f48d2823487e707b44f78049003602344cb8285116a2b1c45f8b450eaa14c44b48cdf01d2273400889e913b60fae623809d12610a160f689ef00221d844f4408d83da27bc00889e901d227344b4849b04ba023445a86dc811b03a44e6801113d225a40a281ed13de097424d801b00922b1c4a5808d13e21b7445b88bf16722c1c3d48b5315420a1414fce03078a2942046cac7011a0b243f9408d83da27bc00889e901d22734024801b129625a43aa8a8316620a7c04689f0853f03a44e6801113d205140f689ef04ba126c00d80490dba349c45f87a9050b2bcc08bcc8518c1023607489cd002227a40a281ed13de097424d81eb0e2a1b7445f88c10f521ebc1878b0d1032212c14f802901ea104c2b9402780922ab200dc01b13e227cc142808d116e2c1c00889bd004e4fbc9b3871e804f26f414289f305de235408b8997004e27ac00d89f1011a22dc58386c108663c0419a8af908ee137c862871e850b045c4cb89bd03be0a141f58117132e009c4f586c111aa3342142c3eb003627c414281ed13de045c4cb802713d61b0400889e901d2276c9f78ef3116e2c1c38f89bd11aa0a440ef83f300fe35ba1f9c1ed13de0a1400889e9092a358c53a43eb9356006c4f8828503da27bc01389eb022e265c00880490d461aac04688b7116a2c1c52483eb27de346c4de829107e602646968d4e87e707b44cb86c101d235ba1f5c08d116e2c1c35586a903da1b040748af9137a0cd423b84df1a360a446b7433595f21b042db92c085e71284274408d83da27bc00889e918760bca00dc9bd022e265c01389eb0d8227cc3bd801a804f045c4cb80270d7a0232013c02713b607b44f7801101d227344b48cdd116e2c1c2d089f127de1b2a16fc3eb0a85023608b8997011a0ab44de408d93e607b44f7808d0be217dc4f689810ca63a84616408d93e6023431687aa811b009c0f689ef002227a461a89da805b04f419a402783da27bc00889e905be27c414285a112d2126c01394111969009e07489cd05be27c40f689ef002227a424d8285004e260465088b7160e2d1c2fb8297137a00b44f6808d0e32211a046c49b1942051445f87a912a64b942b9802b07d62144209402785be27c408b8026805b27cc21982df13e2045c4cb86c30b42077c62d86cb005a251c638402782f20a1421f81ed13de168400889e901d227344b4849b028a1b7445b88bf160e2d1436584fb09f229e401387d301190b7e4f981170ed6265a08bc11713e2235416f89f2873f166c48b42df937a0b6e3bd83f2847f1dec1cf411783da27bc00889e90ec203a44e681ed022e27ba074c23f13da03a416d89f311aa4f3a16dc01113d207b416d89f113de0a1411f89ed01d20b7c36e88b7160e15044cb86fd1cf2175c3d189bd116a2b1c5a380490bb2043c70089ab1152260441289eb0cff16642ff86f48bb30614178c539145d03a6074867f13e503a600882db21ce03a4098810f0a6207b44f8823f13da15044cb89e913de01240c285d905e5061645b88b5160e2b1c3e4875081d307b400882db13e20a1411f89ed0a82265c4f489ef009219fc4f98565070a10343c589eb05e206144d580e9006225a44ed8f1b12362a8a178c2db05e11e2e008867f0aca103411f89ed00ae) (q (ReplayFast.packedGroup 6 0xc0f182ef045e01ec387820b24ee0a1c19681ff04f901ee0c482ef03c61c3c06e819300a6064411a816f050e0a3c03d80fd001106460c881928417014c02b88a68327078c06e82ef03261c3c1054215800628345008c9d257d064e0c980cf889a000c8f485d303c60bbc1178265046a05b411b81890422037400d811122f21964002810f019e03bc17c88cd1672090464e821484831b7436d8b29047317c46c740cf9406033c50442158006037400d8749022228349d78a0713aa27e474c89710e3a051446787b90bf23dd416b41b78ca60a0a0c9c1e305de08d438784390d5e05cc2f082828313359c0f182ef0e1e0a3c02782350312064c387804f031203f45bf81e305de08bc11a81bf036e10e410a86150d1617147498387091908560fd8edc83271c3c0b98653153a17fc8bc8409268644820c4c0fd16fe078c177822f046a49dc0c981890b8a113421c83570915082e18d8286809f0bbc0f1870f009d0646177870f01ba015c1cc404f851e0374027418f8b8a17043608edc82233f7c06e921881af0d4c68340cf80061924506822f046e2d02057c25d12e902b638184c481532e4c2f1865b0009029e2a7826903b20b945fe8abd0bc60c0a030c0030d8610b423a8209041a0d1c0ac91fd04f5017e0b680cf0b320c1a02ec9b91322271c7e085d8809727f416d83f280670adc489894e8007000c019403781ba006a017d18d13a100660f085b906ea2fb45514003805e517c00180d700ba006468884970096029c91a80ef006e1ad421684a300be01844e8927b219a26144ff82cd048217bc5c887530de62bfc99784df11b6266c5918bef19da1c440fe8c330ba9018602f803709461ad402e8d11009603bc24b80a7003200bca2f800301ae018405489d312aa4b1c32781df015a17bc99784a912de365c0a280110e2214a49c182a90a622e347ad828d11be13ec27c80c31da6027c3e640ad8032125c053802f00c24b4c00180d700be02a44e98241258e344402e804b006e128c21680ef28be085478140a9892e029c325806180be00dc02e8d11009603bc24b80a70032517c0548061080225f2030cd11009600dc02e80ef005e000c24b9235014e517c06b82cd00c102a6688804b00be00dc02e80ef005e000c24b9235014e517c963806197221d4c26f88db2012221476b405f987a00de02e8d11009600dc0178003092e006406b8e6713c225fc4ef85f322f9006600c802f00ba017c40693fd009603bc251842d0d6a000c06b8a3f166a125c3f2927f014e48d40c880611722241400884df074a1c4479d84da8033017c9fe804b09461ad40178a3f092e006202fc02f01520f6c02f820b094e02bc59a899480bf02a41ed89cb08fa00444ee805d0006035c688849700961db4053405d8e5e017423e86b3005e517c637823700be3444a12804b006e26544e580af052a242202fcc6f046e017423e8011005e000c06b82770f1a2954025803713c227744e5847100bd017602e83650d66166c21684a3124611d463e8de511f101860178003246a029c251842d28be035c05686f300c102b693f810b13310176216805d24e20bca02ec05d03ce128c21686b300062a3403e90d5012222bc485836b0c3234446f287ad015a14a413a863d079102b67868db30a56065c04487f680bb10b403782f2805f000c02e802f015a24443628276821714d48c38ebc815b1e341c6804a805f183c02e86b502163b546148b6f19be2ac405686a30d5636649d39275005e2fbc14685791429042e9fe805d80ba02a601b820a80bb0174105405fa8b6029a02ec6c500ba1c3c303865314821e0496d924d07ce468c02f868f0812063c2f5405d8e2a1b144e5847d0022517c00180d7014e01744ee93ef174223645838c8717f2265202ec6c51396029c02e84a7190e181c4ca800301ae517c997869f1efa34bc0fc405d8d8a272c23e80110006035c0858995047201743178497014e1b3c5a48d97084e277425386f280bb042c4ca80a912fe17bc38a86c5139611f4008945f0006035c36989df1efa166412689dd27de2fe44638ac717420fcc32991670f020172085c0a912fe0ca464340a981520e344ca40a98d8a272c14a800301ae090438a847d28be1b4c5be83f308ca242204dc9cb09c2273a044c3e110c500be21986b50946340a001c09b04ce000c0f1871101121ad421784af0a5200e474f802f09d2036c7e382eb069d00be04d8267011212bc001842f0d6a1c4429480391d3e458c0f186af005e167c06d860d051e0bac1108a9700fa385c236806a813743d4044404f984603f46b3400380060bbc387808903c6013c04d926701522f1c20682e7055e421c54b409b809e000c177878508ca078c6d98d670216026c58d8c231659026e08582c6809f000c387808903c6013c04d91fd068e402204dc0030e1e02240f182ef16363f1c5f740038416000c13580891216000c04482110221000e1ff8003014e09b4008870301121ad4251939f095214d405384ad0d9a026c4ff44ad8022029c38180ef230e23643a8927b0137004427280a71b0e231c5638cad21ea099c04d899c895303bc4fa89f7130610062f986ec87ff1c5400180890c260dac48591631dda108442f42f99c9a1c744cc8295139d09b6303808922ba008c33840b1a3fa08d2001c089000612b435a88bb07fd) (ReplayFast.packedGroup 6 0x1e1c2f240078c5a062407181a505ca1b2417a822b0ef620dc00381da84832e1c65b40e38312077412080e316d61b22120c1a50ec61eec17a86c9070a09042f647bb8b321eea3ebd24909211eee077804f138d06960c481dd01c7038c7da87771d6206920c4c1891332174c4c8438f8c0a08dc02f87e4831306241c782770ace094402480370fae14c466f899511561eea3ebc7d710e521f66e886dc90e706241c782770ace0944024803706fa1c143dd88b715fa10a44ca8e470cbe1c9c44e47bb8f7609da3ebc189071e159c4c9803710e6099c38387d690e709dc660895e90df10a4459480384ee159c3ddc60d0db9062613b899d0312266c2f8838f006e1c14401887313421eec077886e90e700dc4398429132a08fc4c8487384ee26740c4899b0be2200c36d88b7116200da112c77b0e0e0894090844c90070e3c40182768f7709dc4ce85f11342200c94e925918e506260c489908e37056c0f443098f761bdc31e8c7883130e3c4c98277009200dc43889a11006062438d898f0c66174c4cc82670c1a36a445b88b5117e2c1c52487a91a360a5c3d1821305960c2451785330ad921c63bd84608e3700dc382838f04ee268440188710e36233459c86dd0ba61832438c9a109be13ac133948b132921be74d85d304cd0e3e3c4838e90db1c1c368463f82e63fd21c7c46113210b0e22680ab23fa121c1bf8004857f07ac30742218c120774118822d224a0884097869d0b3216749d380050aba0824175838f057e18fc16142bf84ca46b402f838f0442441434e803f0c8e0afc0ab486b89260bbc1be896508723dfc24d84870262273c421816b82d6360a428c70917bd06362528843031a001240cc04917390fde2f983f68dfb129437e424d89f609323d6c60b10a11e762f0940c8033128400c41978c3a065a389c6c10f39090e01c881881d310cc074422b8ef6090a113c7050455088611082268c8b1aac3d6452b8e161912259c4b30a55159625987128a5b12cc2b24527896614b2292c4b30a4d0026259800889b712cc29243b989660ee21dbc4b3076d038625980e08023136c00844d389a6004226bc4d70021218e7f9801081b7036c00840d181a200421d9c3b30021143628680108a23144400845158a2a0042066c0cd0021132e265801081a7034c00840d981b20042266c4cd0021143e287801087630ec400845138a2600422adc55b0021152e2a580108a8f151c00845458a8a0042285c50b0021142628480108a0f141c00845058a0a00422abc55700210ebe1d78010886b10d4008442f885e0042384c70900211c46388801090bf1c540888e788dfb1e1c5b042858dfa0a12377c7030ddd16ce25085b290a309bc53048398e02225a37fc0dd24050d8668e836080bb044402e410b8dfe042a41bc77b14ed068e38181a28bd31bf42f44197832e3d7a41ac88b1d950e6e361839a886310c474f48258d2a5242280c4990a01198e331826a903306cc98848138c12503a408c34f281120367f782828fef4eec15746cf8d9e2d223f9c5b91c251f862558b3c8787185c89140e9922603a21d3c3c31069090e3838a98845710a41d34227844e08aa023c243008d1f4e01e91ba88f3185423c40fba05203ea17bc70305ed1cc615687308e4b177c39247cd8d7e43723e3c60927b51ece1378c508f5b16649b047aba47a0aba3d0d1b707e51e6e42191748f2301243c8479985c237b20f6c6bb03d90dee304837a8f1b18446ac478b8c2221fa3c2c265167d1e062ce91d68bbf1e1c2ef477983c638c23b6c4a118b10c5e13183168e5f1954705471f8b323112082cfff0209191635c864481731e5c05c45db8d3a176a37cc6551e211bce13294308ddb1c1c6c446d584de1b52369c6bd22991b1630193de8d6b18149f046b38d824dc2358c8531fd919c66e482ae85e710b4179465b8d7235c21cfc6bf073d08fe387823e8c3f129460a405b8ca6016a290c52110f9186e35c8c748ac71dec2b141b195be06c230cc5991965184e5bd85d886431c3c190460f9ee61762306cf8304ed181e96685d88bc34a1c1f9414b82960aba2dcce5507e51566594826a8a533a1c18142519006094412b896489bb137400842258ef61c1c2ac822489a3182c5b684c58d564fb2257c40b17f619840e08234895b1aac0b7859d016112a6345868703a20b1a0ffc6c3012a07fa251c4a32769129e36d86dd0be251f47c144a3880a1b745c4824b12dd000e0018f14837b000c0de449780062dc223ec00314e111c60018a7a88db000c48742bb80060aea232c00324f910260018efc8803000c59d43ff80064eba1f3c00325e90f860018a728733000c526438d800613421abc00319390d3e0019228865b000c92b43298006286218dc003248d0c1e0018f6084f7000c13d427d800609f2181c00313110be600189f885df000c4ea4279800609e2173c00313650b1e00187a0855f000c50642838006278a13bc003133d09d6001897084db000c503426b80062802133c9a109ca2662126c297028634da06ec00317a9006e58380dd00364a7455f89be8483113421c900d0eed082e12e849b0db907fe2508472836f09140c9c5f108cd06460019159136634c44ea40fd8006013c4e2407b86ba0d42027c04f05de078c11a807b02de06da067c0ef05f101ee03d81e305de08d4067817280f7)))) (q (q (ReplayFast.packedGroup 6 0xd5c6d0490996de09b2461c291052a40bc157456f852618da1e0c62d07760f1c1e683c10c660abc38591411476143c29a856f1e7a12f2120c24108a922ee337892e9167057467a83350b89086e28a821a9163036c03e48a58e620ab49b7489da28240ba1cdc42d0d7e12841b58f4d1246244c1cd803d096512162cc86bf0e16121244bc43520b118de01588a50c6d1fa6209856a873f0e7c86a47638bde17fc073475b8e16136c38844699b7611a46ed462189263d7c06e455380063532266c3a509a50efe3518a1d02be05745d882630d72244c7128ad520ae0f7493885c10bfe4c1a17ac0db099a166c357409f8e02027a10dc513007d039e71c826c813f252c5988a2e80f716841ff85d900f610fc3b183f30e020be431680e704da027c164847b05de0b34167827501ba086c3918276843705149cb824f010a1f7c46c80bb0f4e1884051409f80f618b42d083ff0ec60fcc2ec80e704da0ea404f82e704361e54153888b11860b6428a8513150e2f0a10dc09f05ce1d8c1f980e704da0c6c001892f11b6201467683bf05de01ec07385a107fe1764385862d04ea4d0413b82ad05e9027e3b183f301ce000c18d826d0bb21c042d083ff05f218b4108809f0a721d6c46d8cf719e6084c2f785f3060606443ca8e5d03b207348e0409f8aa61c0417c853b0eb6236c67b821b013e09d22a9d1e7027b1f2c420813c88f71e5472e8c5687530be408ac5350852255a073c5a107fe01ec3b1847b10fe0be4270842907e614d42ec870101ce215456787ed180a21e425e8f8d065a0ea406188c30aa60bba073c4e108520fcc29a85d90e0218c422b845506a6225c19687cf10ce3e3407387c10fd2045244bc37d0c121c2c13a808504ee1af41568157004638543bc411588521c043e7886711b612f47c68627018e04543ad447b8b420ffc2ec807b0ec618b4415847b113a1a74350862d105609dc21a8275112e0bbc458838c912f1c2c3ca82a7112d227616484350e1603141c688738f2a161a415c4350e161af45e681df0d5e1454289859d007e036c8f0447b8b4201ec21a83ff0bb21c2c3b183f30c620be4316827710e620ac43d88db113a0bbc457832d08f6137c13a88a305221d1434e88b1845a1d6441e93970fbd08b60f1892705d605bc13e822c88f71a5417c8275196e14c4600847b107922be17782770e021d4c59888a70c9200b452884d11585229e380894b15de1d4a44ec70b0f2a397415385870d3a225e783872f1e860ae406c828890e718b44028275010a4d041778795054e222c28a8513007e075c439488b8f2a30fa194c805065a0ca43e7844903e521fe21f80dc90e720140f9823728d120f617c8275101746cc3eac09d188d1eee35e84350d5e167493a93a709ae119428a85131be64bac01f47598ab6155c002474d885213843ac8cb68e7b1af43ca82b7143a2ec42c387ad0b5e0424a0285248d2f09d45f983010605161e384873f0e7a144c54444c784a609d2246c4f7285511b6357859d23fa46ca03dc5a107fe0a0c03d8347956a050e38585d880f716841ff82830c5a01ec0a185d88623134c9328010838f3b7c52992a509ad050e35d87090a1e1d142909140815b143c21787090d76031413680ad1959047e06d828e818b22342a084ad0b3a155c06d8586815b14c423684d707a23cac828408b885a223424691fd068e2f6c49d802280f702b42d083ff0506176438582f90ec60fcc29a82ef0d761c04318862d018a0f9408f875111b6201403d84df09ce1d145e687c1052209dc3ea81ef03ea093c045407b80f6176208fc31b065a10b444683e70b3a12b487c800480f70ea41f2870b0a6a1c043a888d90fde12f42608427018614848a083b7051a1aac0f3837500f5031605682830bb20be43b183f30a6a0bbc2d083ff0d7618c431680c504da0c6c65688e10f5e047c0168535195a236c676870116c6104c425883d027b0dcc465411f8e160bbc26f84e70e8a2f343e187a3052209dc3ff8a2f059e04f434b8311060e071a062c5a107fe176438582f90ec60fcc35d87010c6218b43a6887f018a21cc1c640c585de0be40a183f30a6a131c46c88df11c21fbc3d485530ade124c40582f907e614d408780c5023e12fc04e842709161eec246487f8c5a1aec3a6853505de1e8c51782cf098e237c3d48b028e9b1c2c29a82ef09be139c3a28bcd0f460a44517810f059e04f47a184c709a23232056c5a107fe0a0c2ec870b05f21d8c1f9853505de1aec38086310c5a192432780030c4e21fc3a6888b015a130434a84df09ce1d543a28bcd0f46238414884d1145e1ebc34b488b8e160be417786bb0fde23645d0887305cd1d3631383f305f214d41778701059e1d345778a5109ce050c26087ef10f2236442b856e90ff1d8c1f980030c9e19242d083ff0bb21c2c3808631018621fc1648c27071921fe061870b05f20fcc29a82830c5a21fc3aa88db11be238440287a90f5e222c5e691e1178d222e29a82ef05061aec13b84d11796250c3d188a305221d1426f8b0289a309dc11b8329060e1344181487f8e161aec1968873885a20de8e6888c8f770e1429647638b420ffc300c77b08c217621dfc3bf0605160615685d885eb099435e81dd0e8a4a141048e2502b210e45e38600845712847b441a597ba098c3c485df0b01001e49a800681c7) (ReplayFast.packedGroup 6 0x2fc05283fb0c5a01ac1a182c9022a18142cc8b99000a176421c81290b8238341af9145015904a634d86a121f20a3c1c18129025a12421fdc6050b320cb435a816d07f61bd21a1c26b022a18142cc828317320d0c00282e70d6a05b41fdc0ab10390d0e135862d0c3209dc0ce8342871f1d6426b43439b8e236c186c80502fb482413a40a5817e01ec135862d0c3209dc302859900d60bbc052817d053a0b9c2f381870b0a19d4157417d838a0bbc135861904ee1d2432486550ce605f419682e7071a1f946e388e10f5e1dbc18682af22560a4439f85af0eb617620bec5d907ce435a052c62d00f609ac03580bf0c0a1664380874902fa19247a1838f0d220b1c35c85c107f605b450f834301be029411a8de90bb10fee135862d0c321c043a482e7071a1f9467d438f85de09ac30c827705060be41c7912b07d341bc13a438f8c92186430285990e9217041c3838f143e0b9c1c68cfa82fb18142cc87490d161a2416386b90b820e1c54e41158b32249a05fc06b05061d2403d826b05f218b418d8003017e04542ec817d05de0f3415782c70c6613d430b83e9039e1a441e784110522353468d853911a200b43d480dd0ae50fa617c82830e920c6c001826b022a0f3415784f50e221c041f482911ad60b241c681e3051e09d406e809923f224321f4c74907d235ac1648d2907190fa6177826b052a0d5c89481df02ba4a1409543cf8c2e1c4434891c10d120704145828701a61aac3508be307850f3621a86b9062a185c1da8759039e0f1c1e685150a261cd438d803e879b1ae4388902f002245041a283cf03ce1a2c0e0828e878f1ae426580db205e166c9bd9140876b1ae430b87110752034c06d859b068a17041e183dd09a50ea630b86b909ae137428a8513068a0ed484f803f07f60754518417d8c5a01ec135806b017e04542ec817d0d720a9c81785150a2600fc0ad87d282fb01ec135806b017e0454141826d086a17645f882770e2205e400182f9055e05f417381e305b209a41178c55105e02ac8fe8759051e00141d980d306fe134c669835082fb1c040be88d90f4e38045508bd11b2a0a6404388cd100a07d20bec6330e022c1c6ca870d0f4621240be87a71c0228ba0bec8db19da17f42e5411584da0ea414140bf800609b403582830e0201ec13582f9060617640be80bf060e04541e3430784d61b04895912906ae13d418343c7886a1c440f1888d0b36376c06d824709ae155c1f3828e848f10d4388888d0b36036c0f1882f00fa0e6c0fe8247110502fe3a4838d017d0e6e38881e305ea0a3218ac71114d61cfc123c513228105f62ec826d00d60a0c17c817d04ea0374123826d195a237c3d488db19da18b4465831507d215ac26f84f511160aba18ac373107e21143d284f31729091e108830505f214ec29c88210f9624bc42088db19da3ee44654217842e4824050417d85ce01ec18a82d1060609b4182806b05061c0417c8247073644ac0be9128873709b4181824705ce0c5416882c9060a01ac141870105f218b41cd8277079a0abc0bec4f5078e05f4043829903ed05f6319870117a21c343e18aa10f6e1ffc3d3801f039205f446d43cd875221ca1e3c0850e0213d40fb829917a22a846128b010f4d0e6e2ec806b05060be40f582750dd61764136874906361c0438582af0e2213d429a9451112a51ca123c2e7048e0c0a18ac30305ce000c3808cfb048f091c13a40bf85ce0bbc5e48cfa80d7176403d826b16de01aa056c59919620f0a035c0bf015a01ec13582f900060c5438882af0c5a0e6c1b5861522b631e425082f3004601ac3558af907830ae476e439b84da1d2418d843f0e0218b4244861704ee03dc0f380db0782236c46c839b0f9d0f06388842f0e021d4449785310592135c144850d22890e6e3198b0710be0db63e0842a85e34b5c29d82f0862b09b43a4831b055e09ac17c862d09ca514446c8b071a36424c1488427062a1afc1b5915b18f212841cd87bd08dd0c56136945111b22c1c46d8ced0e920c6c135862d0912185c13b885f0e1a212407b831502f217f47974315a4e20bca07bc6bf0b360d942e040bf815a01ec13585d90f2a14aa056c275017e0abc03d826b015a05ec13b40ad862a0bbc17c8145017e0abc3a4807b04d618b40f585d90e160db41e088a305920e3405681e311c209c431b808115a203da138c70b077609c21e0c0bf055e1764385807b04d60c5417782f9028a1afc380862d0ade230c1e383c1178e143c21386950a6a2d8c00185990bfe4ec495e436d8bb201ec13580bf055e07ac3168827158e02b44978908815b1afc3a482f905920e34242826d28a2143c056889c862b0bbc03d80bf062a09dc1e682af04d618b42b7863705de09dc12784df05f2051435f80e509ce10bc3848a3b0bb245041b6893f08ee09b47958c7d00e2494c41d4315855e09ac0bdc7310bb102fe03d826b0d7e0be431686331222137c38c84e509f610bc3e187ff04ea05ec13b836b017e456a0bdc621085e1afc0bd807f1a8d05ee177824f05f205145ab81f105ce201c4048b4d14d22d1441480c11146362c18a817b0bb20b2471c8711018a09b2488c91104e90c1e1838d52922301ec13587010c5a242a487ca69158e2892486c2ef028a09dc1ab824f1a6e07dc29d853901020092485c2ef05e6456c03f8af904ee)) (q (ReplayFast.packedGroup 6 0x5cc1b1877080df0b640f1879f04c60a847d486c1067608240a786eb05161c44004806e80cb010431685d900ca01cc0be80970542185407285070a1638cc10f40e58c2a1e7c38883e3084a1dd434881bb000a151c20380ac812f01cc02085d900ca1c440be88f7055e1e7c01b83f301ca0b9c31681b5012e141c2859145007e075c10f85ef0bfe185c13685fd16b9087e3cf8cb90d220ae4396409785ce09dc032803707e601cc02085d90e2205f438084d1050618b41e78275012e201c53483e30ec642ac136821f084e151426b81a711960dc4252848e87c71c4406c854b086a135a1e8c41d0a8e164a1e7c065006e0fcc17383d105a20b2413b807300821764388817d11ee0abc316829105322f4455083e50f3e0f3c002875b029e09e419d43cf806e074419c8279022a0f3a1e8c0410bb201cc0be80650e2223dc15781b505ce00dc1f980e518bd06d613b823d05cd05f603980650bb2010431683ff0a12222a039c065006e0cb417380410c5a0bbc1c6807304ee1f940be83ff0a121e4c2d782911ab6292c400417d85ce01cc032803707e61764020817d10ca0aba0bec27702571614177407380ca176402080730a0e142c829812b007d01ce31680410bb2019403983ff0d8200dc0ef838d07e61c44173817d084e151482c84d709a609b4001892f11b633b42e580db0bde0d120bec17d0c5a01042ec806500e60abc1ff86c1006e0e341f99053036a35d41f6826c836b0f441b180db0e2210d4008417d8c5a01042ec806500e60ffc0ef871102560a3406980db007e0ec4211836307c504ae31680410bb20194039803707fe077c388812b02be06d2039c5091799019603982ef0bb20194157870b09a20a0c214870505ce01042e98bdf07e60cb413b8afd101e4d72095c1cb025501ce2ec8065055e1c2c268828308521c1417380410c5a1e5c03982770e323014400817c81d71a0c002406589a20a0c21480410c5a03bc38d83f3065a1b3c075879f00ca102c0a8814f215609b46da888f11960dc42128691278e075c9a4445b81aa04d2205c0eb008213442ec8283085203bc38d83f3065a1b3c032862d08161e7c212869103ae42ac34490ad08b51a2616e9145019600fa205c42907e60cb4032879f0816451434187750cc212949d0406580ca1d8a205c4230f3e1a4434381d1201e0014206840b286e4f1a317c4251af1116e2ff90ab029e1e7c6ba90af286d0396020879f01de18b432480030bfe42ac3448687021e075c2118aef007e03945e840eb8d9e0c0c38d832d07e6134414184eb0c5e03bc214870505ce18b4177838d17922df489487310006189c6ba83530e7e2f446e58297119a1ee442c80eb08b51cfe3828aef107214fc80f4731871a0cb41f984290e611b3e38d83f301de134414184290bb20b9c020862d0c2e1cfc00185990c3204545cc8277000a1b3c177875b8c2e1e7c0ec814f16ee3ef239fc71b09a20a0c21480410c5a2c6419683f3071a1cc66d78dc68e3717642e98040847b08f413a434986923cd238cc86d06591c3630b88b28d6b174c2ec469986a635d2339c8650bb118de9ae82768c0b1afc66345fd859209e419c44d1808213441ff85d58d7614967f185d889a30c2402041bd81be06f495642c194760b0423b4497854e17621c3c2f9196e0bba035c3730ba90106020806b07e601ee38b85d8808301ac1f9807b000e18b40204187897a3cf42b64041806e09ac382803705f2010415784e5121609d202dc209041a057413d4041892e196a003c06b07e6001c30082ae800f01ec03583f3000e0104135861504ee1c5403583f3006e001c03d826b01fa0be414184e108520bbc13687050c5a0f8434c94730fd60a5c5e8805b02ba171406e8b6680b70b9c14184e108521c145e48aa505962a845d4944e80831c5401b828305de1c1414a947301fa0f82003c06b07e600dc382807b04d60be400386c1225644a427285ff0ca601043c4835709a2354a003c07b04d6166403583f30c5a001c2ff8ee100b6194c2e08a9d070e3494345818702c1001e03d826b00d60fcc31681eb000e0d0e30c85990bfe016c32985c102e22a742dd818f870e1a2a0b2c2c90e461762035c06b0bb102fe2cc85ff24261702052cffd271602ac18b406b80f602948948277017e01ac141826b05f218b40ef818f02ca137c27a8bcd055d063e214871124b9059603d80a5225209ac05f85990c5a17fc2e0835304ee077c03580dd0506115442a925d00f609ac0528277017e18b42cc85ff0d6644a42e0806b05060be43888535269210a438087490fda05947c6832d01862e641f38aa882531c2c1568bcd25762b8c07f8524814b01ec13587490bb2029418180bf0b3201ac14182f90bfe2e640c7832d0dea078c1f3843902521abc1a18710860f0d5c6a9418f817e01ec13585ff0b3201ac05283030bb22e64141870105f2063c21384290e2214ac0f386af060e047e15c811e8adf137426b83d327c5047e0f38711023d12a6298855b0eb215ac7a18411095114ae47389010ab61bd20c7c26b0bfe16641818b990c5a0a0c38082f90a5614c429a89010e2210d40f3887f0d5e44ac18384f50572063c42c88cd1cb6346a0c7c4f50b3211541a9818e8a571c04754826b0e0206743a84485854e33221a1c4c71db209d2056c43509a5029603d826b0e92) (q (ReplayFast.packedGroup 6 0x7742198583012a148401f45838d76082423b83671be515e615e8d9c81c3038403e4575a35626e2292cbc914360bba28ec7030a6a49b2268c0551bc5125e66f8e470cbe3a82035c7cb108201aa247c37d094a195c30484250e4e008c1d0447f8a6245aa23ec5d908fa142428c828308522dd4320851d0f261c043a4870b22824fac5ef86a108fe0cb411e82e715fa203c81f44818bde325a23fc70b16ea19043c9851d228209b4397877888fb2dd43208793084a235c18186cd0a12146414184290e02010460288810bb221946ee826a881711f42058adf08320544252869288fb09b421287930e021b3402085090a322dd414181d70c8210a434881b90bde325c135440b91161762203c75909a60ecc0da43ff8c2e4c2a1f6c275047a3b6413b40a78872166405343cfa85a121a1a6c2af069a27ea1dbc6c12659067e311819e871713ac553401189ae3b7c00843838f2e14242d7432b8ea232a42b5423d8656434411e8276869b10a468f849509c22ffa1a5c59917310cbe383865c86574344173429d81de118a054cbcd0bb1029e85e85d880cb4abc71d822e80af0574132923a8083019402080570872063c1848283014e12943c38b4f275202a420e86c8814f029c1f980030082019400680570872063c339831b055e0a7413a811104da0bbc195832f19da0d34465432f8c66233446d81cb1b961d4c3a883e50bb22b5c38884d70ef2232c148888f01b62d342cd8f7911f209da195c3f3055e18cc08882ef1832236c47581ca853b09b4298854f0a8a0fcc18d8cad11b20c2423e422992ae09b2111c71109a5076e3888286836b1c4406d84d6835733d421286150d6635ca0c7c057001a010431683ff0f2616bc0c7854d083a01543c991190b25063e053862d008200341ff879300ae16bc0c780650ac61984212868d0d0e06ac31181da831f01041ff862d00ae0034029c793084a014c2d784a52232165a090c6a50f0e41f409086c9285104d643180d50ac9025e2ff8599053a2a74998818e80af0104316809700ae1e4c397804100ae1e4c04b800d044606d41f9831b0082015c2848519050610a426f80650a6204d202bc09707fe08a402b80550caa1202114c09700ae015403280410f36003404b81b504da0c6c1f982af0c661c041f282ef0506072c60c800d012e0f940da83f309be0c6c00185d907fe01940208567038608a415783f305de0d5c204834b1ad508a636082a90735088e02a83308397233446d88ba836b010404b841d00ae0034032862d006e1e1c2b1865907fe17943438617129234540df409780ca010431680970af215d42bb81b50a0a146428b90eb07fe0edc298854f1086154421683f3039619fc348826d0636000c2f78cad11b633b42e783710452496a0dac041012e15dc2bc853109be019431682830a8a153c421855108520fcc0da8b7503961a347a1831b026906d6316885b07e601941ff82af0cfe09b465681b50bb106fe01e80390a4d06d6a0b88d8826b1c143e78867097e12f406186271f460b242ec81e30e160a3a04bc00d00ca010404b83ff026a1a7c2924135826a05362528b4e826b1e4c19840ff8b3a0e0c21c8350812f025c3398040812f019404b828309be0034177804102220abc0df81c301fe001433f81b504da0fcc18d85d907ce10e41a68633119610a444788dd0a7a505a07fc0410c5a01940068097037e070c26f8053015604d407f852707ba05343c386c91e72429c3b985c11fea38ac0b9414d84da0abc1f985d903c60f9c11a822f029a346c4668ced11960dc4888414d86ae09940b9413580ca02ac04b80410c5a003411180ff829a03fc09a83e70bb1088e2ff8599037e070c29383dd15c6171434d86c1123a1de42ec41bf89be00f401c852704ea00f4157828305de17640f183e70e220a1c14890531a3609dc99488cc812f025c02041b58d922532006c041001a0a0c0da80978a320c241ff400d836a06fc04b80410f3e019400685630a122dd4382842903ae088c0a7858b04ea0c8c7a1831b043e0ce411b826317ea09da111c041001a2dd40eb8065037e1e7c10f833c801b010403288530019087e16c85d88387141c285803e801b0ffc04b804100ca18b430a879f084a1a440e88b1900461dd400684a5071506fe04b80410f3e18b40da944b07fe109430a84a50d220cbc2ca40a78082214c032400d8f3e003417280a9157a029c31f41bb829e3d0a04bc04100ca18b404b83ff092e1e7c2d78b750af615dc31281d7081a0c6419e41b991ee1a8c35c879f084a185470686910ed2386a04bc6150c5a01043cf80970aa200140e886910aee06d603785d8812f1074206868680df0104032862d03c60b640378711050e1c4416c81e30f3e4514211828f01b2151421a809709a603941d7800482fb1e7c0dc406f8c5a0194020806f228a108c3cf809701ca210c81b40e583a206fc3464097a28a108c16c81e30f3e3eec11a832b1f2211fc2c940738bfe42aa037c06505b2078c143804100ca18b444583ff0d4a01bc16c879f06720cf40a7815100e6025c90a81c30446160c5de409780ae078c5fd823500130a2c004927480e71e7c0028615197101be34d86a300820194316888b07fe01bc0ec81d703a201cc0b085c30d0a210c889407380de07640e881d705b200fc34d86a303c6058477085c90516) (ReplayFast.packedGroup 6 0x1e4c67d86490ee90d260748521004a26e419390e510190c9e68e85c281d31484935832d0f2603a435c86390bfe16646ba894508bd03a607480250b921ac41a485fd137234747b883268bfb08f4819432793be0c9c2eac97f0dca1e3c16045c9928a2f7a1a4c8b71a3a3dc44dd40e98f261c244288509086a151407484d70b920d2490e45c99bf237fa290c32d004a1c2c4328bdf0a42279c50289b7134617242f28a0b085236d445b8c991c1117262ea8fe28a431c2c5ef8fe30d3e219401285c90bca1c0c11e832d0a42272c4e889d308523482290c23d0bfa26bc4d489b1085217c429045fd8e0608f419682cd0bfa1b7440686db092610a43018afd03f1180e813899a8bfb1c0c45b88b5158e3dc492745e58f2614242a2916a8b931c2c5ef8fe3065a00942e485248bab182485645c98e0608f434e85d5116e1ac42e48f711395172616685c88bab1b7436d84930bde42ca2e4c703116a2b1c54186491e0d14967f1869f0e1614242a2854b09ae238c06d40f9847a03e429245c3916a2b1c94c88108b7b14c42dbc7011e3d164e2c992e309ad152e385850901b2152c26b416582ca371a2c0c8f112f515e625286031b56037c30192f324b915c641c8a508a4301246e886da8a1f10d42a2888d105e122a000c61d23f205741db8785020e1ccc35186430001017e11b860300be152225ec0d3051911ce15683b686bb1c0c29e83ef09790d5621a8545090d0b5e21a8a3285830df439388430dc908fe01289ba840310a485b41e986fa129437286110aa2210c6d58f7f0e4e079c93a91fd20ee0a3a0dac54b0009050e21483551ec5040635c8709112d03a62a28509015902a606992ba809710d4446403b886a06d2012c02500761762012c0250096186c32d8639178e06bc63c404b809600ec4dc404b804a040431c803b06d6456c63c86a30d52012c26f89c921fe26fc660896280971aec160403b804a18e401d915b18f21aac38582f30a42226a012c04b0bb2012c4e080a9044a0092054c04b007602a40128189134a270c2f887070ef61d1c58940a9804a1c1c3bd8b110ca62dac37680351509012e11f8025804a272401285d9004a26e40808025137e012c46d8b390416258a025c101004a012c87189bf0e0601243a88e1d0c9202a45588cdf06fa47340558c410a5a47f40118e4480971284012850f01d10096219870b0076040435d81e913460fcc4ec85e113fa012c4ba81430402137c0128cc0840314848a084a10e161aec97d847304020d74048402591821ebc1f98a050a6214dc2998cdf141617c4189802505ae26dc62588f305261e8a2a0c8bf0f5205141898f33011a15c20f4c5212282128408081e905f200ec177870b0d76050c29a854111b633dc2bc81e3051a1de4795837908ea37ac551457984ee0bbc9ae82e68a831c045c68cad05ce20dc13641e98e1600ec08082510a4245040f4854111b62ce436e86db093617bc2c08835239a15e22c0c03b02020944253896c8af320d455886ab228515060a181e90a6a1c0c57a82c90a4245043858d290a423c7c7078ab10b3a069c9f941e9828600ec0808251009227d42a081e911b633dc59c86db0be227dc7078ab10b3a02748fe940283d314c429091410e061c2c080875503d207b22a0c10113ea128401d825119be27dc2f886db117a29a44fa89f70be24a8a0a1c70b00761aec28784a125f6050c23945038e061d4441c864f14a200b4273856c85af08441f9849b183a23043d78a050a6214dc0ff8a0b06260b5c012cbcb00490c4e27192e484573ccc52841ff911a15042ce82eb05da47f48d4849083db273c5c689ac83d3078c60b410384e216dc52841018a321aec2558793084a3f0c2cb810102063e1423941c7807207b20a1cf2b002104b60088476807700ec2908df281d31aec21781c708e500ee3b5803a80c30b24391926a80771aec03081ff0076050c2878bc70866128423a835d03c203a48fe8aa3091601f41bc812d0a59050e03086bb045501a62f88a0480c307fc01d81430a1e148c29080610af201a44e48311012a00fc02482bd11b62ce484c815903d10c464a38e0e857b02a44df420195be28ea0ffc51903c9071e35d8709085e0c440e3846e81d308340ac8464815314d41b0408ba4d62bd481d881080c3176435d80e903ba02a426f85190a1e2f1c15e891305f20bbc13a81450ed60fcc29a84a10e0a10cc38590bd00c2167c18d800306ea2d8c208808a815302a40f2c4ab026505ee585803e807718e401d86a322b502a62c0817b01d2077435d80a90c822b7c04a820d11da0822074c0e90ed60fca030c4a100c22ac20a1c4a1026503a62ea814305ce0bbc17c81e50a1e2e8447087af11be1ea45e382bd0a6a148c26f82cd01d209ac2bc8275028a0c4c2b681c5092607fc5588e0f003201864a3806083ff0af413680031a1a0c0c0ac8d6c83cb07fc1778579028610b417c82e7059a07945d0892f09ae09b40d38ab083ff050c17382ef059a0d3c29890bb05f215e40f2c8e10f5e10b413a8145061e0a4451d81ff15bd03a60bd891303ca16f201dc639122610cc97480e90a0628ec01d803d04022faa2bcc5210af1162e4b1825d1371160e4ec825b131915e62bc819103ba08dc35d8df3041247cc04a803f02b215222bcc2ef0af20c0c12c82748af308dc0c88579178e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25f20b7c16f042f027c02989cf004a272c24a8027276a518c01288b7116a2d345638e1d01520944903409f842e027c01385250bba3bcc11b825107ea15222eec027013e085c292816f916a22fc5638b45086a1c24013804900a6009438090bb0ea20b2432485c90c3a1d640b784ad0f02406c6de45c9886a1c2435e81dd08da1abc25687588a4b12549da88b5158e01243808b8d0ea2252c3278a2f12c209c645f87a909e632da10bc09f004e01240128701042e26a40898435004a1c04384875513760b2405480c5818a09c40ff4413846e0fd41284217971a044e46d8b390b25027e013804900a600944ee8281013e044c3a8409f804a014c0138217050227743848649086a170c04f80dd117e20645a282c9137e1c8c062861d04e31a741168758842f0a044ee81ed0227236c59c85c2820727d44fb802d81ba320a013c02700a6009429a89cf0e0600b204fc9f50bee260c017c16d0bb900b64ee85c3085251da013c049004a044c0818027139627444e984950825009e08181130a7614e4012821704a2149424a8ef3117a22fc5348b45004e49ec4ff899b0f961edc76685f5004225b401790a2804f00940898103042e094429c853b0a4a009c0168ef3116a2b1c0248dc716820b2477988b7169a270c4ce81e31dce09c4769402d84a214ec29c874f1de622d456380490c962bbc016809e804f3bcc45a8ac7004e27fc2a5ca27135d009e77988b7004e1724963874b26be17c418a452584a2277c4f08e671681085e0818435022614c40248025042e14942a58627116a2b1c74e8dc68c4f082c4b6454b8226040c0128531086a085c292854b05921c8c4e189630c3709745a0454b8092371c2a588db1672082c4b745c9809217244d78e2f1b8d17260248a230b9117863ff901c8b93125464194351361149629d853924f61d3c3258aef145e00b412e896e805b1fec24a8ef3116e22fc4608b470f521ebc01685f7256e4072013c74f092a14ec29c864b15de26c451787fb048a50d445b88b5117e23045a38a490f521ebc01685f7203a0514013421793be2784772854a820710d4089853b0a721c24298804900a6009408189cb092a149412889930dba22dc45a88bf14922d142e48b4d0f8a1f6c10b45c98c3a269a292c0a91371040e21a8113004a040c2e4825113be3bcc45f8b45133614c429245c981522702081c435022614ec29c87090a62014c01285c90c3609440818ef3117e2d1430e82511de622d456380491b8e0b342f0461d83fe46cc04e86fe83ff07fc34e91b301563d0c78345e184a23bcc45f8b450bc24e1a081c053009200944ca85930e0222d445f8ac7168a1d4c4dd82c9059a1f1455089a90fb6078c4b380dd0205186e21a8709004a1af4054846d1a3a204446d8b390b2612549da45c9886a044c29d85390e1214c4012874f0b92094430d8ef3117e1ea445a8ac7116e2d1c24a874f0c9214ec29c853100922bbc04f861d236600b42f790ca8c3b1fec77988c10f5e22fc3d488b5149222dc5a38495005a17dc80e8145004e258230dc6490092164c4dd85fd1d8207fa2fec8b514924cdc2f0c09d2365172605484350e121af42368191145e2bbc01289bb0c923bcc45f87a9116e2d1c24a8709086a1af4236802d0bde51940f087bb1261164e10589668827192c80943f582da0882016c84b18d2104c01641138a62014c4e789f5086a044c4fb85f10a960b244df82cf0e461f4412883f524661b6a2a5c5f1125e4e4c46d83711672296c641411380a600944ee89cf0e12152c2e189bf116a2b1c1288435139e14c402481131b8e0b2416782cd0fa226b41f281ff03c6019434e93f704f9044e32787d10226046c2c945c399ba25aa2c9c9dd117e2d144b580dd14de02ea2a5c0a9137d11b60ee846c81531c2441582ad01522b7a292c80b12d914267c68ae10ddd00b601684f30ae512f6196838d1b8d12c64e58495139d0c56024800e83571c2c1568e8281d31ae453583150a2a190a029c0530a961762029c1ab00a621944e44053835603a4258849300a62722258c1ab139206ac50284bd141600944f380490e162f7c2f0872b116e22b428480e8847f1c1449c41ab8f2612c431c80e90a4a219411f81ab0232164c2cbc2510db9164e02488b5158e0d8429884250eea1294807941c835712c431c879317be1a8c0d5423f8962219411f457984b63ec2292c6b90af112c62a585e5097a009425889bb0a4a164c24c896f0be225b22c9c2511382164c4e1452588521c0ca3b82510db512c62a585e5097a03a43c9802517be1a944dd8525225a099421284a5169e2e042588597232e1ca442d4525823214922c9c5f108521c0c0248a3c8a9703a425280539fc61a7c5a781e30e161e4c212861f000a0bac2a5859700a62b7c39c8e268a971c2c39d82868a4b10a43818c088a4314840a18a508a4310a427693448a1314243c981e301f216bc8a084231fc61a7c2a587090b26151c0298004897b214c074447f8bee08ec6504349852607ba07ccfe30e162b7c39c84bc81d303a41f980f9000603a41f9870108fa0e340128283065a1e4c2f2842908fe3e8a07cc0e90bb203a41f9870105ce009414182ef065a1c2c5ef823d0a4a10a481a40e98a42272407485e50a423474935832d004a03e44d489b108523c8a07cc34901f218e42908d1d24d6) (ReplayFast.packedGroup 6 0x144c01f815f04f6081a035c05313fa27644db9435116e2d3400386390d7217fc2cc806b1346356c14889c9205e145428983c311f9018600386390e0201d403082510dba22f445a8a69158e3c7c05f89a713a648b493583cd046625f205fc0750e02018412886dd116a2b1c45e8a69000e012431c80bf1362192c40883cd162a25e205fc6dd116a29245638049059a289c6fd899c80c301d403089d31372001c31c86b903be0ab41e68a1712fa2fdc36e406180ea1c049da88b5158e3c7c9da805300ea02a405f89b100c224ba05fc8c10f5e22d4524853b0a7201241668245114e1fec5569131028a4072054c9cf135a27dc1229003144d01d63808709000e18e435c86750bfe16646ba807504a21b7445a8ac7086a04041a58a5300f214c42ad87591cbe38747a186c7078e3f8203cc5990e1218e435c84d309ba14542898079078602fa03ac6390bfe01ae30c8bd90201009e01380251396279c02980070d7201ac73389e100ea09444dd86dd116a2b1c9278cad059214c421a90bd0b3620bc75a8247007501d638089dd009201d4089875080eb27743848531086a36dc800896706e2082c45e800114d225fc2fa8a5680d7009438486b90b32012c4dd4027804a279c38089cb0092001c4d482cd048a1b7445a8ac7249e2e3454185ff0a62192421a810128ca07842fe400780a6009406e8053004e0be40128283000e138421483f30a6a1c04177802d00ea01ac02982f907e614d401281dd04ea028e17c828309c210a417781450e9a0e1c120818700fe21e41a983a50fde03fc7c680c308723cfa03ac4290a6a08a2035c277191609d2016c42907e614d4380832d071a1322003c02707e600b4001826d00a6009414182f905de0314108800704ee09d47f885390a76021412787c50fb607cc0518b5e800f009c1f98053004a001c016800306360a0c054807511be1ea446d8ced110a09ac17c827500d60e1c22385ac80d7000c13685390a7601aa062c3f30e020e34173819119f502a601383f3005a0c6c012828305de02a413b82750e02301440093408153009c1f9802d0636000c3808ea900eb05941f9402d804a009c141805310fe1c240138053004a01d4213802d015217640ff855702061d62054c27705061a541f98701071a02a485d88db11be1ea413a8329070d02a6173838d0d2a109c1778531050620f48d987dd013a29249c74075804e014c012828307e60bbc03a834f015209dc06287df04ee10d4177883d0aae1d642ec810387ce12b411640c585062d349a08274815310d4384830b0b92155c2ad80351e8618246c6407581521c24013826b00a6009414183f305f210d40168075216a236485d85d905920312054c709004e0fcc2988435020602a41a74103804e014c21a85310e1209ac012828305f200b403a80a983fe176203ac3f30e020e3457e8c051052236442a8ea5115d00b601380a90bb1009e0298025004e27644f389fd140a125401687a1286a320c03a402d804a009c4f38049116e22b40164075936e01d450540bb811a15ca016c027005a268c128802513ce22dc5a68c2512e900b6013802d015f02bc4ec402d804a009c4ec805313fa02ec0168a0b1392040c0a28974820722dc5a389e7140a17c46348495117e1ea454888c10f5e0fd2016c027005902ee45b8b4d004a009c4f389d902060b7c68e80bb28c24d044ba40bb80a627f44ec8025015e02ea16fc027140a040c50585f1116e00944f3804905be094400789a285bf009c4ec80af004e040c4e4805313fa00944ec80bb92ea07ac21a88b7168e279c5028a0b0be231a429888c10f5e22fc5a284950e2a051416f872307ea0bb41758083000a02ec04e888885bf281450585f1028a22dc5a38c6911821ebc45e8a69117e12544db82df08261e8c0bc85b115ba1fca16fc1450f522d1427b80830ae6011c16f441390361f0c8cd43f583d61c5439182c915d10c2e35e846c820714c445f8b45004a009c4f3805313fa276421a802d13460df424887d512e900b605489c8804f01240298025005a1c0c08180271396273c4e8842915ce125440a89d30dba25f4128830b1d522bd2185c2c9235a4ed2113c42904e2085e46d88d911be21643f787a9123e1152013c10300a60094013802d0e06085c2148049044e12547798ea904e3138421487030ea21d5417b864f06161bbc2b68b2b10f621e442c87ef08ae35dc7c642278206014c012821700a6170a10bc59313b9040e0168703004e01240298025116e22d445f87ef158e1ea408189cb139e026c11384950ad61adc42b4103805a1c0c0248053004e22d45638751116e1fbc567802505ee040c4fa89df09c21254214864f0a12115a081c02d004e012438188b5158e1d4445b87ef1072193c4258103044e085c45f87a909c212543f4421782061c0c0248053116a2b1c41c8755059222dc5678025137e1c8c06e85211331040e029802513ba03743b0809f809222d456388bf0f520f14281402d804e014c012809f005a272c4e789d113a612546568ac9190500b604f802700a60094016821719ba040c68f896f0be2189a10bc02500a6009c04f802d116a2b1c0b788b5158e01243808cad0ea2252c3278a2f04e225ba0b7ccad13ed00b64ef89e1195a236c59c802c813f014c012809f1396273c4e88495042e05bc40a86dd0826)) (q (ReplayFast.packedGroup 6 0x1e540c340b9868e0002031c06300021c64114812680c708a406280b90c7206ac0e38062835700043ca86170c723c143738226818b00043ca86bd056e09bc6628ae5063e04945228adf0d4e16bc103815916ea19e205cc229000206ac55a870b139200040d5879503b203140e0800103562ad4384870b0f2a1aec05c81c70452076411e84a100c6148c56f8f6911fe0b244df8af511b62ce42538662818b031431183191b2247220e0c001068e06ae05c81c704520374031862d03560fcc4d18a0512ea282c12b85f10e8506ae11481c70172018c56f864100020764311879516f22a240d5870904361d043508059086a1c2400080d3039a0e3a031c00103b2188c3ca8b791512018c8e085af201e07045e741ab80020764311879516f22a2405c80dd038e08a40d5820113ba277c4f08e670be22242100c703038e02e400081d90f2a10a41008269068240f409b82c9045a14d42708d3d15e908b64cc896b14de095c66d420188521c0c1008603045a27d4094896c845b17c44d8877d12dd06ae05c82290355080611e82010dbd08a64368000844f00040ec87950832470474281c108462a243968e1a842f102c00041fb829e0b8c19f41c78c1600040ec879506fa2de421c8a89038e3d0c3478727083600120e3cbbb1d7246ca0d5c27707e60a0c17c82750e0604a20c3c5870c822b7c10d8bc4817302e4000416585720cf204dc69f094a026a0a3c0bf0bb104a62148ce6824f0c0418d411b8852284a089c4ab0745040e24a823e82033bd42b5856d10ae00a40a340bd84ae02f207fc31900c903a6858800081a3259c12b8994818b000413486bb094251ec0e38430817f1dfc00040a78852138454a40a1885a251c357409b969e187c0024097a59e14a2045cc051102200467540799db616aa03ac42708521514519406ba74e21a2019c033000100962148ee2800300040128600805b1c1418a4025805a01ac012800110e2184a016c001006e1c14000803700f200b4214807480f300040128871137501d61288dc280d700042e9800a805b00b42ec88710001017e0ef827b26dd014e132815d124248ea016c001044a0004383877b002a00b402989b9000200dc2148705009226fc4d28c072869005636982ad0356005456f4053804a26ec01280010ef61c1c545402d80021c1c5ef40278be227da003c6dd062a22da000c00100a6009414183f305f2009c29a84290452000402982f9004a0a0c01380070d72029c016402780021764013806b000d009e00085d900020b9c1f9802711b633dc1778637000e000401388df0f521c24012828300a60be417786390d72077c5e684df04ea229465b827b0a6202fa013c00105ce0fcc38082ef000e12f45c680030a62009a000c053004a037403c89c900f2347403a80010092001c31c86b900a600944dd8429011614d427080970dba026c02f8b68813701242d084e10a6a089a04bc429116e22d45678ac708aa1a6415e408b80a626fc03cc075000e01e404586dd04a211cc2c1408b80f20004012886f13cd01e600080070b4201e4045809709c214d42148703042e138429a8703009251443a889d30c9e0bdc1388a2f0dba22e459588b71aee049a04bc08b00f201d4000800700a627dc2148049012e094443e409780a610a423989830a92284a045c07503c61c2c00386b924b901e6000870300ea01240038053004a277429a80791cce278444887510bea236c4bf8b3908f2165a03cc0010a6a1c0c03a81e30e16012400386390d72014c01285ff0b3235d409482510dba22d45638af50ea20b243248fd3012d01d6029802501ba000400386390d72014c0128075139249ac68e85a11376026c04588d911be1fbc3d48429015214d4270891f00f1026e6ba8353137e01e62148af509c233a203ad3b5116e000402480250e0a01d47b889e680eb000438293b5116a2b1c45b8b4d159e014c012807500f202a429a8f1e80f310a438580070c721ae402980250bfe16646ba812906a6115426f84e101361d144d68aeb133101d64ee89cb174226a2000c053004a037400040618ff64072013c4350c721ae42ff8d7502020d2c52980788003001c013800100d62722000c0270092001c030800104a21b7445e88b514d22b1c03583610a6201d44bd9299162a270a03ac4350e12001c31c86b90c2e01d435580df0b820d8c1a283c30a2a134a03ac4350e12001c31c83a90c2e018403586b90d5e166c4179001177a034443184af0d1607546ef803f0a261d12035c6b90e1210d40f1888d0b36036c035803b26061d62035c0e90d721cd41cd4001800e018421a8709009218e40ee8db7105e01ac00085310eb20d8446d8b390dba08dc2a481690461000621a87091b6e20bc35c86390922122c30a8001071211a42e281fb02be086c3a2406b8d720ab41cd8bcc80c310d4080867f01be156c0558b0e804f009c003805300c227644fe806b00ea268c4e48a0b136e50d445a8a49048a22f453488b7169a031407f898d0bea4fec2d885cb0596193451787cb09e61f6466080a081ff10d438486390d720ed430b83c715d640bc14685150a261aac1e140c5941626dc29880bf131a17d49fd85cb02360fe42a140bf8c7210d41da4075800e10d403a863913921c240ef82ad179a132c14640759392001c31c86b903be0ab45e683b50a2a) (ReplayFast.packedGroup 6 0x1d43c38653128a5162062c00b22ad02e600089c680eb000403a828304ee09d404283f3055e214c1738b5705de02e4249860906fa10946d58a7d07420dbc01183df163102e6000807505060abc429832d017102fe0058f7a8173002c304837d094a10941aa8a7d085213ac5b34075817201d400089e513be03bc8ef85d4811700044f280ef13be477c4bf8401052a26ec1ed89ca80eb002c05c8853047a012405f80ef00ea124c1be838b06a901d6005823d011601d44ba408b847a02fc07786dd116e2c1c04540bf801600044b9807580ea03a205cc853047a268c4ca895f09321b7445b8b0700022684077808ba17e01e62a282d680cf0a940b240638002002c4e8884f1405016638880d9051d00e60008a11140a1efc4c6403383c60b640ed400b8222000600580010f2a1c6401c80330d7a0adc50e826300b2508431c85990bfe057c2d78ae315a9016600580010e3200cc13181dd007205dc1718f4300b2070405f4039801608a418d40338016012413a800b009200040198347050500ce005804904ee018c181825300660be476c80370e12031418d869d0d3e061a019c00b00021c642b1801590a60c6a005c00b0066000431c81b88017002c03380330016005403c8039138101e65ef86a700020adc35e8063193e47ba01cc0330016005403180391cf601e44bd4039800200e402c8419281501e6019800b002a347442889bb12c610a424c88fa80b3000415b81770d5a0b8442183228073147c5ef86a700021af403181771762098c356831920ae157431286552071002e00080330f2e002c35d85191256176400080330f2e002c28c86bb12562704031800b000200cc04b8ab50d4a1aec3cb8519125600e47ec849f00fe11bc1a9897b0bee01e201cc00b000200cc35d87970a3224ac4c8400b801609ac01c803301f2176201cc041050610a4382805900720fca02cc063060600cc000832f190209b201cc70508520104031800100661e5c10b847d0bb20a9c7f1888b0d3a106456f81510d0601642408ac0801700cc2f280630072022c00582291319022e01c82291409002e01c80b900c62ae401980010e0a022c4f38717001502e60c489a28073018c38180b9042208f408180b90e0600e44ef8429138200cc7f186a100020a9c3858211047a1e5c031827912da489c24c81c7024e107432a854d0645049e15c8005029e0cea01cc0b9042208f43a480010066018c13c81270e160a9c7f186a10e6e489c21280390926187c4218005064636fc8074127842208f43818991011626ea05cc70300c6025c05c810392ee25fc8ab895c81d3021466d40b9806602e44b1803301722704031809720ce08fc4dd40b99fc61a8405c80e912c102e6031809700b226bc4d48499047d01660938fe280733e5c45b8b4d168e17dc00083050e2a31242d3403380b200e400080b90f2a00ca05cc0590d7a031408180b8823717cc707826c820700e4000805900c62ad495980150d4627244df897b1382258c2fb849b112219247839298807300e405cc05900cf00542ec40398452016400a806312f6016400a89c90072016406e80150d7a031405c824900cd02e64d2801580021e54385801480b3016405c80590bb2040c35c80010f2a18e40a3410382060164300410380b20fcc2ec805900720b9c141827704d6018c1818af704da1c0417c8103018a1a7402c827704d600e4173823d0002081c16482b9173217bc007903282070fb4141405980b2000408d80010f2a016435c8639028e184c114810300b200043ca86b90c72051c4e4410380021e5402c86b90c72051c0628039047a019e01289ba80b300e40008059156a1c2c0338493132227040008ab50e161a9435d823d00c625ec2fb843c80cf00e40008059156a1c2c4e0899100022ad438580670d76031495989c9047a018c00083050e2a14d436e897b116e22fc2fb91e3169a1ea40e64067800223bc55a405981ba040c01b8039047a018c00083050e2a016450289a3131a16e44f38f97116e2d1c5a68c6900cd016601c8103006e031434e800100b2080410386f90571081e00082a7018a1a84384847b0512034c56f4201847a1b7445e8a6900c644b4201870104020c949184201a4fe4aa20e3d12d1479040e06e81c7045200e411e8063020600e411e86dd116e2d340318001060a1c54012899513be25fc62491de804b1c0c01241cda792019a081ca05131a040c4f341c7807208f403189f513060a044cc89dd011710a42fb808b047d05de0008263143a0adc3ca80630672075c0b1403980720774000826303820adc3ca81770c7250841df85ae8383000415b87951d1a2efa0bbc0010072077413186bd00c605dc05fc001143a018c335873c807300043ca80bf0d7218e40a385d900021e5405f86b90c72051c4c881c1000202fc01c811b956a1a8c9fa4039844a00043ca86b90c72051c062806300722ae40e3898d13ce282c6b4811a838f25ec3099299138617d444841c180021e5405f86b90c72051c4df40398c721ae4000879500c619fc33a85ff0b3235d417180ab08be1a940b08fc50072394c8d94147890a000205fc0bf1322051c0318ab900020c1438a89c112f6328445b91df03572d3462441878df218241be938b0a56156c431856e824f1a8407440f99fc61a8400082a701f20e0a062c7090002))) (q (q (ReplayFast.packedGroup 6 0x4a20b2c9990277082c4af41298e221de207ec001001626844298999019e233459c880281f3266c18089770bee031636d88b7168e266c01685a681831824255926900463d0c1bd8e1903a2001205fc00b11e902360058bae8043002c0b2400f89d601e2003c00704ee003c0b38001001e08f400380fd011a001c010800f05f20a0c182823d04220004135831b07e60abc27a804100063e845c8853b0a722082046c00f047a001c01cc277060202fa007c0010016001c157828300420be427a8277060e001c010828301ba000400582af05f213d413b8039001e00dc214807507c24d4c13a4075800203f2007c03904ee0c6c00782e704ea000400582af01820fcc13582f909ea0214823880f10f2236482e8ef515a62b12007c001055e09ac13b82f9007209b418d83f3001e0c0c13a800100160abc17c84f5010a04a40fb82910bb20b64388801f98ce474a007c00b09ea17cc97880c1001e29e43d187f510f223643db884d1dea060c6f88a2f0276007a01cc2770002002c15782f909ea00e417386cb061a233201cc00100160abc17c84f50d9623344028696800f001c1288039132a3ba455c4039800e00e48b4899a80730004010800704a208f411b80391572095c0ec807501ba02343c486e9052225bc4b985f11d1d023601080070072095c04589750016001c11b802104a208f401c8ab900ea095c024896b09ea25bc9f485f1056222dc45a86b7158e1e9c1c8408b800225ca03ac4c50f1500e60008189134226644d184f5092a00e430186d9116e00b467e403984a2005e11e8301012d001e01080dd000e022c4ca40078002002c01080071406469c4fa8ef304e622da003c02101ba002c01080070dba22dc5838075002e03bc8c040178002008400386dd116e2d3403a89d7268225ca003c02100ea00e406e800b0092001c01b846b0002002c214804914522822003c00100160c1402486dd116e22d445f8b07169a2b1c3d480c51b2a001c2f889f724f2282c97c86b71dea07cc0468085002e15ca062c00100161b7445b8049141217c40074039804203740108075009200e401b84290206031445b8ef312d500e6005802100ea012436e88b7160e00e457e86cb08922b6201cc00100721b7445b8b4d06022a3a01cc02100ea07d401c80ef01f207220fac00100161b7445b80490296003a0f8c001138e22a44da41c98062260a03ac001031226844cc89a301de00c2016c0010cee2682010c075005a09dc010816785de04461278274804301d40168277004202fe2638302804301d411e802109262c640b3818080eb00b435a807506360084016826b04da0a0c13b80bf0be60c0c0f88b19039218b4221811083e300040058277055e0bbc1ab81ef03e207dc4008441180907be005844f088a4c8a0e4c02d00ea09b413585f306060a0c13b8b190c5a09d404281c883b70a1c1cb8bb5195d06060ec91270f3e09a40fd8181033d07260f98acb0b5906060b48c7b17f502fe005802d00ea0c6c010828304ee02fc22184511f2502fe000802d00ea0c6c010849304d609b4141827704ea02147cd8303042a002c58c91270c5a19247df8b8b08520dc41aa40438f3e0b6458c912703b209a45f0810503f6241c5fd4021805a1ad403a802d04da0a0c135831b07e6008411e8043085212940bb4043847a08dc1418277008600040058c051002231c15785f30606080405f85a31af607d417782910f3e076410f83388087000400582af0506301442a80431002231c4408afd0fea08f41088277030207241ab81f4839309d412983031f2a2c620c0c001055e021c04287a30b561ed43fe881708a6007c802826103920602010c02d00ea09ac14180210002002c13685f306060fcc18d828304ee0abc0ed842903de0d5c100804118610806042827483df00042a282af0f3e2c648b5862d04ea137c0428c6b20d623320edc00100160a0c13b82af180a20040ed835703dd076e005879f163218b41c58da70a8a137c8b5402187e60c6c136826b0002002c15781cd04ee030401082ef06ae003c44788d903de43f44028b1c839b13f444340c180160a6427f808703ed0086000800b0f3e129421282af039a10a42a2916b0b2a137c13a8137110e02143d187b5107e003c3ef888f01820fdc01041cd801630144008c2504e9071e26f84eb038100b601689df00ea278406881c713ce1e1c23089ba838f00042f8911b13c900b6005802d006e10a40248219000200b4093c78708c2271a016c02d1a1e01d4093802d13fe00040058a0312da4fa404288b7159e2c1c84589c10e22199c0e0c4350a8a1294212916b0b1e135c3cf92e2837322dc5a380ef0b4d051e08188b6805b049c03a802d047a051c2f8896f010a2b6c8b641478016051c5058975093202143958cdb104a22da0b2d0fd072100b60168a0b12ea17c412b8499000d00b6252802d02ca17c44b78499010a45b445b8acf211605de1aa92e101d1059600584250092051c11b8251012e1e7c58c81d9224e18b43248c0f11b2328c3a882c90a620ce40828332828f002c024823b1bdd00b600089730932095c252800114121cac45e8a69116e17c45d98371005a0d52003c00b000d049e03a895f093200044cd899d053a2682088c00b180a22044008ce30b59040e0058afc81f3002c024847e81d3151421a848a80eb) (ReplayFast.packedGroup 6 0x274c14a8a35018a32d4466849316721b6c2f7842516663bfc897859503aa2edc002812315d9044e38b89c28053038c07e8028808b002c2f886db116a2b1c02488bd14d222dc83888c10f5e011485082cf1f0218a480e4045801617c487e8021008a0a5c3ff92ff1e1503f62f88a588053004400380290a0a270c060c711038100a600880fd01c6282c08988b713a6267436e80c102f2001c2b3843f0051044e008899d13a60a5480b409f893e078c3cc809e820710948938ca5127503f607180ef03261e7c00380f900160044505899d000e03040ec879f01c6012407e88b711b21b6c2f78e190c9225bc3a885310a7e3eac26f8d87119a233c40285f91502398c5d440fd80160124583889f1a5e1b2c2f78e190c922a0425c810281f314142a28faa81c700040088a090be200045048eef1421033e0058def116a2b1c0d18a51052e3afa060c0c1002203168968d4121310306008912d213222f45348001141228440248664802712ac3048425018203e487581b3035a1a3c7a1814f10590046000800b002200dc0098a03018a27d427282070d95004e0098011092e001a062c0110afe001a009c0130022062407180c50bee033c0e48982819f002c01b80ef019e39346d889be81c700443298787084a0954102865d05d2038c3518202818b2964009c011000e125c00080110312052c00989c71b62013c4eb89b5052623ca009c0010296262c65088b7168e16ac3fb8631000e10fc0098a78813f210c6be4011813e001c0b5800100222814508898d0b7206e4650402d939e26b4166820e8023004404f81f28023000400580fd013e00b400381131406274491b813b146a32d4466849316721b6c2f789c10ab2109488785050e2210bc00880c4822703f4003809f005a080408980ef0016082c7078cdf119a231c8e6853116722b1c8ef81ab03d9044e000809f01fa1fdc000814b0db622fc3d48201000e18b4000811313f508060168007040203bc282842f0c121094255910f018a0854388801181b6004210ac00b253a1c744668b39157625ea100c00102961b6c45b8b47000e00040a58cbb018b008c06240fd813e03f40f9c00702d7182c7078cdf06fa2ac4494816b0eb1044e338820081fb0004003809f01fa280c089820b1c1e23348e68b390cc503f60f980fd01de085423385f71306126c4ae4215800e1b7445b8b070417182410540fd800200b40a580fd0fed08060008609094220d466f8ab1274e12a426f886883e7027c00381138a0a030204fc0010226027c5018a0503e6274410b89f509ca14d4660896c83e7044c305800703b2085c0e2c4a10435027e0008113013e284407782170293000450889fd05b62c24726409f822600b4003809f042a1b6c36e85ef04320524249886b106a2ac4105821b052a1a8c35591cd1252069c46981c5039e4d946274149842e044a014c0ef0016012451a88c7158e0bdc14a88cd100a234c3d781f70fe21fec1008d8b0052052405a81f28433085436d85ef0dba027c08980070432124c0ec821b800210b441a8cdf156242cc49493a710d211d47a1852d07ba106c2598fd70d15086636e84930db617bc0248007058236ac66f8ab121661924938853109b23e8205bc79f03b22a043248b2f0cf6451405b421782ca001a10ac09f022622dc58380070c16082e0058e0f09422ac485986cb274e137c7b441f5801622fc3d488b5158e22dc5838e4d09ca18b4195409f8002044c00381f5041600044eb816519be520c33889fb0a62027a0fac0010226001c0fa820b8dba059433841f58002002c0898301136a00b40248007116e22d445f87ef158e29243d4817f12e605944fd86710a6a3ccc0fa885716a20ef42718a2f0fce13020b2c60b095610948878165058107d600089fb000e19c42b5818389be01ae7078ab1094201aa089c001001600b400381131406281409d8183246e32d42ac800b0002280c4e88d7b196a124c583800b085a07e435841838002280c0fa85ef030627d47268207919a2ce42ac86dc83eb00040058a031d36137c27280c113e904ee00080ef1405044e08985b9000228442da898c8227002c0168049000e10fc089813b14b217bc2fb81f50ace060c4be82951af632d446388d3158e1ebc17b82070fe21fec6c582010052052405a8b570d61081e0fb897c84031fec4308a511b1604fc24e41f7809220e20fac9831c9a07264668b3903573c6c4ae41838f3e030407c90eb1ffe075c70c8f4317762ac209dc0010fee044e0778001022600b40a589d70db622dc5a3905f0db622d456388b7169a0d24094c0490ae1044e0168113000203bc0a5411381de03f636d88b7060a06aa07cc79f0c1203042128f1721d503163048425022500b607c80c51346001c094802d132601e44cc80fd11b62ce409d40fd8016264c0c1898e805b00044d0802d01fa31ac4668b390dba01e430640fd8002002c18289a1000e137c07e89990c1a13e427d829b196904a6062898f1346001c09489932756002c4c9898f1346060e5f28b8c8253000407c860b13462684003802d025231ac4668b390dba124c30691271b5605965588ff71e8504a600084df04ce03f67ab81bb224d019e0a8806681f325dc016899b086e3282062c0011336268407c8993018a17dc4bb816d224a03f44298165116e2c1c63989910522)) (q (ReplayFast.packedGroup 6 0x4ae2eb81c514a103f645a8ac709ca0cf457a40f7885a1afc1b5861509424dcc1798cf112461e0c355837907822262073c9c312f602362fa8bf70db5005600a82150022185c1b584a105fa2acc5bf83c91e1e00fc36b81950729005600a808d0022039c4c8408d8022010c4c84081885a0dac2508ab305e602043c183790631005600a8011011a039c05c408d808602e200ac011002a0234073c4330c2e12849b98cf105fa2acc179859b16fe3e2c87783c90916134401f82b90a1a43e4296408d83b2185c17e8ab316fe0f244df89c912c600fc24d8f1b01c6143200ac01100860052040c6170d7e11d44918b7f1f163e742e0404385b209a430b947b01ee2dfc1528681150e0a2a014c4e91ebe01fc26f93d6802b09a430b89c3137e27244b18f1b116a2b1c678892f105e0b2475a40118052004435a8043065a005401440438022010c35a80288087010c008802904ee001c040808d040a0fcc17782e7071a083c0208225212e109c583849f03f1023600880810bb200a40468006810300a400382170f3e004a021c01107e609dc102804305ce04ac008820507e6020413680430bb200a4003826b095617cc181879f224e2c6432480fd201e08b40d588d9187224bc29882c901ce44bc28b81ac808700a40038011010209ac13685f3060617bc13b82050bb2010c177835705e1010e0f184ab008502360f1842d093e31fc5a783e700ca0014256892704f90206008820504d609dc040808d05dd06b61518cff0af606b2073c5910b1a05440a78423228a06b204fc09f05b203cc1bf9292816f0a2c1438f2b0d363f62040c01107e6001c008802904d601043cf80e70026001c0148c7f0022176415c807904ee09ac1028d2f11b2203c180827505ce08fc05b829901024f4a05bc60b1752368c45080b681cf0814697888f01cd00a60088029006e0be410284e504ee01ec1b9c3571ac900a60088029040a0d5c177827705e301046a89096811b01041784029802209dc1358205000e02342f7802904da17641b98303023616748e68ab106fa01ac7fb92751b06137c49682911ac90dce008800704d60234014826d0bde076401541c597061f2461c8539154100ae0e2816a80530fcc17c8277040a10fc2e686cd0082000c0858029119a233c46388850bf22b1c5408315106500a610292f910be00ac3d188450052236c46c8ced113e2a0446583ef06e500a618a802919590e0e079929308361db2079c1e323d21e6471d408d802209ac046826d002209ac1028f6f002209ac10280070306361a005c00b01e5040600581008147002c051432b80160e2a0dfc00b0655000600081be826b000409a434d80020d321bdc00109510dbe0058e7686c300042b2434f800212ca1a4c0010a4d0d1e00084da84cf0004133424d801609321a2c0010ce1013e000804e80bb000402e429f80160a7a0c2c00b03090d060058856867f002c35b433d80162ada0fcc00b03f10aee00082ba8677002c61b433980021ec2199c00b0d950cbe0058e9a865300045d9432580162542158c00b056105fe005817e8647002c3dc431f80162eb218ac00b0f4d0c36005894a8617002c557430780025202178c00b1ff10bae005947885bf0004a4142db800246e216bc00b08750b1e0008afa8583000420442bd801643f215bc00b1e150abe0009368855b00043ce42a7800250ca14ec00b10210a4e0008cc2851f002c7e0428980164d4a140c001073109e60058d9484e70004827427180023602130c0011231095600087aa849300049484247800249e2122c00b253d052e000814a8483002c6e5423f8016416a11dc00b214108ce0058f8c845b00047eb422980162cc2113c00b1de9089600587ce8437002c70e4219801612fa10ac001058d081e00089b4840b000415742038002275a100c001134107d600089e483e7000450441ed800227ea0edc00114210726000852e8373000432341b78002280a0d9c00b0c5504ee000898a811b00041f982f904ee0abc0208da525f2217c3d182f0805314ec51740118002002c014899b140603bc00889d1246e354451a40638002280c72689f480230044014871713810046000800b0052280c09d923713a202342b38a05002227fc4cd804924f603bc03188cf118e234c2fc8ac70f5e18ac65680bf07e21f4425d8c048277000409d808d0f3e00a45018a05002227fc0248007093e49ec07781930bde44b48938b19084a403c7eb876d035623644978cad059214c49498fab1382145c7ff81ad83b60a2c0d38e568357002c0778b07113e1b2c31584b915f9064e0058def24da3a6c45b84b7259104ee04680fd800e03e63cf80f881c714d40fa408d805200444fa85590dba266c000800b140a280c4ff88b5158e1e9c45b8b0710be012493d87510bae14ec724402980020044014808d006e06240718a0901de1b8c4b740e3800202342f886db116e34bc07189d7000217c436d88bd14d2271c02789b51cc206da071c001011a17c436d88b71a5e1c5c4e3408d81c603f40464127801618d427c8e9a8227002c2728a20811b038c01480111416044c003843f002200a44ce89f7011a2c1c97c885f0f82344c215408d802200a40468113916e129a062c001243d00a6003801100520624062811301de064a089c0290002049a062c001001628243c380ef0226) (q (ReplayFast.packedGroup 6 0x21c4cc81ed139e00b407b89dd09d60374147402d810e07b44cc803313fa005400880f701ba1b7459c802d01fa26fa043c03301ce03dc043812b03b5021e29a80e30402080c0fa8ef3092a22e427088b7116a22fc19f80870fde2b1c3d48233044e031c59586ee81c7139406e86dd01c60a3c47288b681cf0054073801102fe043c05c417f802a03dc06e86dd116e039c019801102fe043e47e80fd839219fa073c03301ee037407381db054e03f44d140e7802a00cc07b80e7040202e438880dd0dba22d45638203061a07d445f8b45149200442cc8435124e1d640ff82db040e08a41f58aac81cf037436e88b7002217fc2cc817f0e2222fc3d488b5158e22dc58380dd173210d44938759000a07fc08780d909ae137c11380e704d22652073c28f01ce269a0bfcb0725020912019c015002200cc4cc89fd030a03dc0d689dd085207b427588b7116a2c1c5638a49217e0dbc5e88c2b02fe14c44d6867f015624c20bfc17f15de2a8429e8c3883cf2f4452884ef1a6506160198011002a17fc2cc80f7137e061408f41c98e2203649204185937e17fc2cc81be806700cc0ed818501ee07d424a8024830b00cc00880150bfe16640c281c9023e02e20e4c5ff0b3202e40dfc9270eb207220c2c033002a00440c28115017106162178011127e1afc2ff8599078614445cc89270eb2001406684d70e2202e2019c30501ee00cc06e80e38dba22dc09e909b13cd00ce008801501c600cc2ff8599023f2e64295811e806703dc1828011002a17fc4e489910c2626ec12486dd006222fc09e862d00661ea421a837b236a19fa09ec4e5167214d419f81850df5045635f842f0e2217fc2cc852b03ce4162071c011002a17fc2cc80f701ba1b7445b88bf160e1ea407189e7054e34cc4e4862d022a436c1bd81c881c7004406e86dd117e1ea445a8ac703b217fc2cc80e3027a0f6c27a80310c5a04540df853103931c445cc84350572001406c84dd09ae240c1e981c8827b1b744c88fcf006503de0088b6f002900ce07389a4802b005409e8015006603dc0ed89fd02570a9c4d18d6901fb0a3c4ec40f7806603dc00a80fd025627dc4cc81ed139e260c14a85790bea0adc45b88bd116a13fc5838a69158e28948ca412b802a03dc01980fd092a1b7445e8a69025607cc09d85f504c217420cac2db050104ae24a812a81fb26540fa89dd13c2272c11f897f052a15e42fa88b5056e2b1c2b48cac806703dc00a83050066282c4f381db13fa268c4c68d691de617d415888bd0ff217a43d187fd1f0d00ce07b803313ee260c2fa86db117a29a40d54033802a03dc04684950dba22f4534803303e623c409d4033802a03dc04684950dba22f4534820f00662674478897680670c140ca88b7160e13d468d8291092a0c1410880fd0065084e478895c841f125436e816f917a29a44bd88f1138502364f0808d12fd03de00a80f7027b081413b83f305f20a0c09e83e905dd04f614182f9040a09b42ec800d0006351408588cf118e1c442fc8ac703660c5465683a50a6214ec517843509ba134c41880d304e200fc1dd83aa81ef005407b89e703b627f415389a31ad23bcc14789c9116e22d44ec8b07171e29241638d1b05222f4440f88ad11aa007c4db82d5042503de00a80f7027a27dc4cc89dd03da273c06e86dd051e22f445a8b3909fa13fc5348ac711d2083c0b7413d802a03dc06e86dd117a22d45348ac7047e04ac0f98203062a0c3409e412b8dba22fc3d488b5158e22dc58384f5067e089c095826985ae264a095c8b7160e13d445a8ac7117e1ea4113833f210a04ac916423f932a07d414289ca81ef005407b88db167206b606e86dc81ef03dc00a83db035a40ec0f6899913ee05bc65180dd0dba22dc45e8b0714d209e410bc7e3041f2b5c46541ad8022185c24a86dd117a22d45348ac7035a07cc18a8cad0a7604f20e2c711086a47a4079801f252620bc8a283b306fe0d8c1a841ad917e1ea445a8ac7117a29a445b8b07092a076418280e309ea1c4419f8d1b044e0a4400f8195027a26720cac8b7160e13d424a88b5158e22fc3d48227067e0654497812b81ce208200fc2d9003d03de4df8015132226ec12480b90c263bcc19f88b7030a2c1c29c8aa1025500560088015040a09dc1f982f9035a176407b82ef06ae1614173820503f214d4272855281ef00540088277035a176407b8010835b06b42ec82ef04da0be41f982050d7e10b40208003212e042c46788c70e2217e456381b3195a12f41d2853103c6137417a84d2835b0fcc2ec826d05f2081421f804305ce0034001810b035a236c46c8225160e217c2eb836c835b042c18a8b8315421f1409588cd08560892095c85f0bae2942073c8b7116a2c1c563885f02550056008801501ce06b450581db13fa268c4ec898d13920a542bc85f5056e13940ed89d9116e2d340fc8e04835b005407381ad002207144fb899903da273c4c18579167200b433e81f8838b00540738011038a1b7424d895d12ca15e44b741c5916a2b1c0e241f983c610b435f8711111a166c41781bd1161071621686bf06d6185425082f319e2248c7c5859b091606f42de41ad81724a744dc89c3137e25ec2fa8579056e22dc45e88b509f6243c48a41ab93ee23c44c140e7802a004407380f71391039e00a801101ee039a0cac85f1362) (ReplayFast.packedGroup 6 0x26c0929116810f005400d878708c2007494e854f031245ac26f8d648037004400a8e29003a005401b801100360b7c1a2808b0dba051c45f8429168a07d4179802900fe4ffa00dc01d002a062401b801b01ba1b7445b80872136024205bc4e513b9006e00a80370022006c01180298c2a1284179836b05fa04241d18421069d006e00e8011002a006c0088617085a00540c484a10b660a54014401b885a00dc027801b116e1b7436d84930c4217bc17991770ac20424355859b105e1b241a7822f032e06f2048c9dd09ca0a3a043c9cb0962436a02ecb7f1d1600fa00ec0150f1211842ec8015003a017400880858da21a6c3518037084a021c7068a9f02a20d2202ec01d002a062401b805d03ea07b421484e10512022a038c9350da1017600a878908c2007401b861321b626ea00ec011002a37f436840158022005400e80490636081413b805d06ae01e4038828309d609d404293d680bb005400e831b00220cb433f85510bfe01241fd814f05c6240402e85d880ef0bb4225401d802a007403b85510dc901de7b5801080e317fc216849f1b5601c42a88ff7091501c62ff849f1b561afc1a585991e860014968807124ba0d8403b8b7f0c7a02444a040778b3217fc2dd89270bce1afc7a58ee10d1605840d78589016d01c62ff8f43093e36ac21686bf0b3201c403b89411fb2122c2bb8d24816b4f0468d405d8156116a00ec01d016a081413b83f300ba0bbc1ab826d040a01040019097119e231c2fc8ac7036632b425b872081d7107c61c40e7810a081442e908a81c722dc45a8b07113e2b1c63581b3096e32b205ec62d065d02d602e80b503b6268c4ec801d002a004418489e709d6432414788cd100a07bc15640b5803a00540088309016a2654214805d13262674100895f0a02337445b88b5160e2b1c07390be816b0054252801106121854212805d003a03ac05a827d00460e841ba8ddb032a00540088309017a13ac21480e316b237bc087c5f512b903ae0f989e113a625bc2758499051d02d618480b5040607d404588ab19b902d625280b509d610a45ac8965219223344638ced158e10e408740b5861212944e580eb0dba0a544b38179087219f44028ced021e23644708b070f5e0dbc69d84ef0f861ffc6c580b52845043e65685311e9e121a075c8b7116a2c1c563836f212e039e0d18bd081c713ac45b88bd160e29a469d88f112f9037e11288da818f089446640bd896a272a02ec0150022017400e8067816202f40118087094a0c2430a84250f3e0e841bb8379069200140e88066817b021c25283090f3e05f40ec9127069205449d080668163053c3cf8425013715446e7405d8bb2272405c80150136137c00e899100220c2402e83091376442c45b816f160e35fc58c409b80220054043801d00220c2402ec0b91376258c275849900b9021e25284250f3e39442c6815110862dfc0e8862e80df1e7c28582a507a203aa00ec01500f20074102806f06ae0bbc1f98277010e1c4400a85670a8a10d40208003212e00b4467882911b217e405f8c3901be06ca016cb07113e34cc0d984df099900760168015002200744f380651346026c45b916d12e9026e0ed89a313b22c1c69d8b4d03b60ab42249092803b00744ce802d132a0054037899318da026c66e895e8137264c2b388bd116a29a45638dc718720b3c07b401d80de021c388802d002a00744f089d3013645b44b7409b83e622dc58381c71a7500760378087005a02c40fa8015002200748b6808a803b129430a82030e2222f445a88bf14d22b1c5a28a27040e143c47880e90116070404d813b013a126405e81c302d2073c00e81a08163004400a802d010e01bc07185450e22159c2128615094a039c6f7916d0bea259414a81c112ba137c28581c30c96031c6a68b7f03aa056c16482cd059e1f4434585c512c20f948078bfb06be078c05840e7802a00b4043806f01c61c442b388b7116a2c1c56380e70422071c68d87e3125e32b408e82d281cf23043d788b5158e22f453485b701ce0a5405f80f7981a1f42073c8b5158e16dc45b8b0704f222f453482172459038e4e58e67052a151421284a5018e0b340bb89a8818f031c6b540879392021c2ec40df87e21f42043c0b9010e2642063c83b09be5232043c06f002a151401680c7253a005425280110c2a22dc45a8087122a2b1c351869b1cae4a6431685c1053a0d7c8fe40cd9372270c2bc897a818f442c4dd4087802a22dc58389bb038e4a82037c011002a01963cf854522d601942858b7e80cb1e7c2a2916b0c5e075c0e1402d802a0c240084015802a0124102827705f200b42728373002a01241f9802d04ee08140328347050621fc2ec806f291209d2032c015065a0c6c008867f00aa0c6421c804907f60be401685ff0b3209dc10286bf1d8e00341b28e4d01be11c446691db00ca04d44028a631abd00b600a8011065a0c6c21a867f0156156c8d9401580220054016820507e60be404384e50a6a031c1ab819d0581031e01680f70506021c102800d0655021e01683f304ee081400a8011010e0bbc2c282e701fa1762043c02d010e004400a85ff0b32031c08f85d8818f00442ff8599037e1762043c011005a005404381150bb1021e00886bf127e16641e18511085e17fc5cc89270eb2001406684d700671c442ec402d8066))))) (q (q (q (ReplayFast.packedGroup 6 0x4734668416d800e16643594115a1d604520a4c00702da0994110405780ae059c0a441778c123d0c8558e19045a07440eb803f000a0f7c20a4175800e449c0dd91c282cf1b9424788428027001c00980511631052602b814902ce001c32980371e4e01b4077816e82e709ec38f416f820e1b72098c00703ba194c748826316e62f74351917f02623bec8214149800e05240b7817300ae05d4793864900da1b7445a8ac7053a27220bacca7119a2ce430986dc8293001c02b8b6f0d8605cc0b78cdf0622082c00c853101de231c2328ac702d6086c0a44173800e05cc0b7821500ae18241be806d08721b7445b8b07194e0c943608599143e18b41c983ce82e7047c02b416f800e059c02b816f01ba18241be81730b3232ac7fe41738dba22dc5838ca682df001c03686dd116e2c1c052c0070c120774131837d060210e405280ef002e05a42af89310aae0c5a0b4c69d0d36061a052c0070b320d2c052416780ae058608f8157800e2dbc361842d09420c4410580ef08ea23341a98885167216b43314121800e18241318b6f0d86055c2ed8de10df2058c0d48b16823f4734707411989e20332043c1590db5015e02b80b8810b012467081f480af015c042809100ae04642f78087023e053c06e86dd116e2b3c58383250c5a058208fc9c30bea25ea08cc08500ae0464048c54f0f0e0244090811e823302140438057006e18540a780dd02321b6c45b8b07137226fc12489bb0f2233042f4882282c3001c01b83ff06a609247a889ba829b2a840f340c99e42001a042c087024a015c06480870612021208cc4c312cd032604380570232001c04384890046015c01b802901ba1b7c45b8b07019218b400b40c9800e1b4435186150d661b04706803f091200dc2e0835f02ea0ee404780c923ca0014226865906f2106c2074119800e1e2424482630eae074c0b940878232021a048c54f0f0e024208fc14d066104669e889c0820f22dc583801681e7001c3c482e50eae2dcc0d280ab0bc62fea074cb071c0e0336040829a80af02e44e489c3023e015c066832702c103360b380f3019a185c0a7405781d2270a01ac00709260774360815d04ca0edc8fc86f301ba041c82b86a900ae332ca3d8b4f012600d2074c00701e6047c074816f137226ec0b484eb076e0a4408c80b482df001c0798a2d02ce0336074811f253203344bd80e30bea18cc067416981d2047c02489bb019a25ec2758429116a2ce42fa82b7158e0a5c47582f7019e1f147f3819a82cf047c4dc415b93c212644b740e99392270c08f80e924d6056c90088b5023e058687d89b881d3270c0b080f31dde17d400384a501d220bc3c2897a82c327240ad8161023e49ac4e180dd0ebd05864e1815b01e605842fa80070c2609244bd8e7f0169058608f89c302b637bc45b8b07064a22d456388bd14d226e44b189bb0f2228920adc9c9138603cc77781598bde053a08fc11f1391053e0038cf115f20bca0a3c00709121b040ee8263260e10e441783610d5d04ae003842d093e41a43e682b302be2dfc7a4411f81e6047c092c007138617d4244897a823f03cc0038def117a29a44e184890b0102f6003836b05fa0bcc04d860509be02f208ec9bf0936258a08ac1e5000d044e395849901150446003826f0a8a45ac2d48b190486070a084c081211e03c484540f3938203cc4e14101800e0774896879901620632079d2111391039e00384a525560d52072c79f085a127c5a780e506320b842a6919881cb001c3568263085a127c83486c309aa3b4401e808907ae039442140d1800e0564875817a8167001c0ec826f093e10b436192fd198a2c94211851701122e9c0a78bab242a2fec0cf406980d2282a04dc0070d8614347d3409795e62a8414f4087899e1b6a040c1eb000d010e27a82f8807322ac01b401f8b324fda00ec02d11b1006e298802c802f393469984eb13b90056512802c802313ac69988c70fda0862003c011000e0944177811104ed001e00a8011000e00e411e40158022005c003c011047a001c02782bf0311001e0088015003609dc0b38277002208f413a82530606007413b8011047a09d412980070605006e008801504a208f404b801b003b10942528b19013606042df893a8037004400a8251047a025c003c007013e183a00ac31b002208f400a8277003609d4129824f06060bbc00e810100860f6c06e80e6803b004411e827704ea094c181824f05de0424307401b802a09dc008823d000e09d4129824f06060bbc00e801f0c46026c250876d154635f420d801a803f087c949401d84ee004413a824f05de094c181842d047a176438882d901e6007c94985570766451428684d2802b0c6c008823d042209441828015012e045400e89a3040226644ce895f0c1a099c29a86fb10b202040688429211602cc2b6811310ed007608a801104a20054182831b04ae25d44b5808b0a6a139404380dd01a2426c43c88d9003a15b208ac011047a094400a80970202042616c81c48203183c008409b86ea0de418c9292810f004404b8251047a010c15f401d8476040200dc0ab0a590056003801104a2004404b823d0c46183c16c83828023006c0088e290029006e00d8049002a01d41f0401b802a00dc0c4801d00361ad4102835728de0be200dc01500361e1c23080870171024621286fd0662) (ReplayFast.packedGroup 6 0x303c4ff8b97057f152c4e842b5805e075c0e4807718aa1d648e48004813f03bc01781d703b2090c15a8253013e0af415f827f108e169c2498a5d052a233c26f8d32857f0cbc36d84df116e0a545a38b07093e169c03142bd805e075c12181cf085a1c4407c850d0762080454384d3050b07ac2ab82b8813f073c0e282d9013e0a1215ac1c5047e0a22159c25d00890ac654381ea855b07140eb8711085e1aba040c0810825001e8a3800681430284003405f80be001a155d36d000d0aa63868006854f11a4003405b80b6001a151c343000d0a862518006853f1d74003429d8cf2001a14dd307000d0a6619a8006852b2c2c003428f998a001a099c133000d0a263348006850f1eb40034285866e001a140c3d5000d09f6375800684f3119400342779cd6001a139c479000d09c6516800684df1c4c00342699782001a133c5c7000d099657c800684c73b44003425f8e3e001a12dcbe7000d095e5ec8006811f023c0034253a1aa001a128d48f000d093e8348006849b4204003406d80da001a028c051000d092630c8006848b42540034243858a001a11fcc5d000d08f6462800684771b5400342338abe001a118c243000d08be4098006845b191400342218aba001a10fd1d9000d086e8e1800684331d940034217a35a001a108c937000d083e8298006841b332c003420b9f52001a104d055000d080695d800683ff3a3400341fd97e2001a0fdcd4f000d07be5f4800683d721d400341e784c6001a04ac095000d079651c800683bb077400341e383fa001a0f0c20d000d077e104800683af077c00341d38552001a0e8c2ab000d073e150800682bf057c003415d82ba001a0e5c26f000d07261328006838f1b0400341c58d86001a0c5c5a713e9005e077818b002d06f645e8a69018a076a0ddc5fb139506b64bf85f513c103ae4c185f513ed033e89684eb055e13bc07580cf13c1068615e81ca824f25fc2fb89de80af1b6445b88b5158e22f45348b070092272c4ef80eb13ba2784186812700ae00820c4c5a713bd041e211858e815b151405640f383121b72048c6d9116e2c1c1998d2f234d015e579824c80a7469c2f88246805f001c02b802f01e615240c880910d8205748fc827300a60e7c0034091812203cc0d680568123001c01780f3034206bc0778057034a06442a4878d017217c4048802f020e00da0d7c09101b90686077805701e6069400381a100ae03cc01781910a921e3423180b88343124c02b80f30322152411b802f000e10cc0ee85610d92465c161822e8317233459c804906562032091c9e10be2277a079c057024600bc0798e7a831322dc097cb070665048e09181a0820f041c36c4123800e1c9401740eb835e272a059c97f04be259a02ac9330db10066003861108721b0c2508019106a251c51b82c4805f015c017857500ae00bc30380b302ce0152070c655082e1a2a02ac00700ae00bc0cf80b3032e09fc805843903b2182c024837d005603bc06e889300aa1aac0f0892716ca2e649c586491bae03848d98123056a062c43a40e18a6203ac3ac4055800e015c449837d033e065c13f82370872076430580e100aa06240978ff70246519415a88750c92062e3d9829106b644546b088cf074a51b202ac00703b2015437c912521e21a743b38f9903161f1a070c43901c246ca0cfc2070496022a070c53106fa182c02480ef01c206242ad913b01d601fc3248f2d1e0d06267a18e3e81c303bc21c80550caa106c2ab94650d1644ec116807f01c102967a18bd6805f029405980570a92001c8d6919d005e0bfc33640a58166015c11b80a50303001c0ee80e5060203fc02a8655070a153433f8439031206042af91fd1da21a741d640a58166015c11b80ff00aa19fc18080a5036903fe00381dd01fd0296003805701660c0408f819f00da333405241b58276097c04541af84b625fa0d6c20304ba022a0d4cc95139506964b6825d13a102e64b7825d13a502ce059858b00ad02ce05980b8833f37144c241478a8e06d208ec96f049626c2059c057016639ec059811d00ae08dc07381470003001c01180e5094a4aac74a819f00020f74792834902c6256a0cfc007094a4aac0118e950f3e2eac18c8ed106b6376a088c98d04be25d2059c007023a015c11b804909120694088900b0166224c082c4eb0f3e449c58c80ef0c9203ac5c88531059204148b540b3800e07643cf842d093e41a406880b3261e067a088c1a5023a015c11b80f9000e15143cf8111016245ac58c90f1220a070a0d2c00703b204743cf8057046e07740fd87990319068602b8963049626920cec9ad049625aa0cdc0070d821854710417f9306097c4b540198032001a092c25f0936260a08ec9c9000e04744e1817f091204944bd8bf70db105fe08e89c3060a27042f8817f1905015e02b80b882e7001c13783d481db0df421a855b01d9059600384ab0c12109488781e10d860c440b2846482d7001c707816b02e5004e3cf801281e3020436d88b7159e0adc078845c832f32ac0034195800e197435182e90bbe194c2a78b93157a00141c286e10bd90626003826303ba08c4578849105c6318a0c3cf01000d06160fb81e6830347443eb417f916e2d1c58380ef0666381c07a89c122e2033209ec9e7027a277205bc4eb016d05f600386c1112d05ee00381dd0d86)) (q (ReplayFast.packedGroup 6 0x1c4402a8207033e2e0c0058aa11096294427b80e7828237c2072c711039e182c0df859d01c3036c1004081805e073c00081db001207cc13080810f3e03840f382d900aa098c147869b007a058c10840e1800207cc0ed8261001207d40db8049033e290c0894081800200240248a4304a9015601781cf00ad01460eb82430a2e0a5200dc2c904f900260e28001011600bc0eb801b00a20024101825d00aa1c3c32985d3009e0d140f682df244222fc46087a90f5e10b41fe80a104f205e4040853106421ddc8d482c909220c3c148800681033ccc1e2808080ab0004028800903b6006c02a811f02c9015600082030092022c12e86db116a2b1c17b88bf0f520d140f682df00aa14d41e28aef045502ce164821705b50026028801b000200bc6d88017027606d40048207002600040ed81b701160d140f680551f2e14d437888b7117e2d1c3d48f3301650026004802e81670b44566405180a2006e00081c5036e022c01781f3003602cc101825d01c2013c103842d0ba60d140f6840501ca22f413d8a690b9637d4324864d06e2299c073853109224a6c11040e78002022c2a081b681cb00bc00d80b301c2174c000801b016607cc045820304ba1b6c46087af117e1ea40bc81b7068a07b416f83130102139c79985370a662a844258df081c3000404580d7840609740ed82610db6376428e88bd0a6229a419c8d9f065102ce0178717003600040f981db04c201542b380d7004603144478b47085a0ce405983530525035e2b3802f03ae072c13481ff0672034202ac001068a22440f6401b800207cc0db808b006e076c130801b0c36080a00dc001006e076c13081f3036e006c0da8b40803700bc0e781c503ae072c0ef82bd04a5000600d8037000200bc2e98db101de013c02a9220813705dc02cc2dd00b10246388820080af3424017400983ae073c10581e705b22c8403b800880ab22dc5838d2f00c50146017871102f62ac404d820f000d006e000801b01de014403686d900aa22dc45a8b07158e0ccc07a805709de0abc275812913cd015e000807900020144036809080a303bc00d80510a921b6c19788b7116a2d1c5838e0701ea035c27780cd14a2015c6058a0481af03bc00d80510a921b6c45b8b071c0e0a4419784df038a000401781d70e22035c13d80a103bd035e2178711038a061ca1e859d01b604b202bcac703ed0146077801b000205240c88183065d01162788297056d006e00d800100da03bc02a86d9116e2c1c19980f5168e0c1408181888043079c0c0401b8036004c000401b82c2000200bc02f039e075c305824303b20144070828705721e7c158828a8003000401b8017005e03bc0278e7b0676006c2e980b6803700040778017005e013c73d9099116e2c1c7038291168e00dc38782010b4e069c5768062800303bc00b801b00ae000418292d9008a0cea000c00101ae006a000c057003603bc00b80dd0042027c0468001161242fa02bc01b01de015c07288470585039602b801b060a035e07786d900aa22dc583833309de046202bc01b01de005c24980570a920b0c21680d6819f094c0f040b3838a3a5423a837504a5015e24980ef002e10b402b8a050222035a02bc42d0926006c077801700ae039473d80d723d6064a02bc0ef002e033c0bf81251c9a355c4b7401b802e03bc08b80e70166152436f88b5158e22dc5a3833b005e1c4421a801b22e2041402b8306820b00bc388801701de02cc2a4833b09be070202bc0170a921b7c45a8ac7117a29a459c80ef023a0cec02b81a1048d02ce00b80ef022e039c1828105011b02cc04689e681cf00bc38880dd0382137c19d854901ce39ea08bc02f0e2203bc00b842f022e08ec2a486df116e22d45a38ac70b4e006e07789ff140a47ac00d8cac823b005c2a4811d13a108ee08b802f0e22005c0248305056a39ec36f88bd14d2100c08ec6df116e2d1c0778017067601548b880f50199045e217802f0e2203bc00b81170a92033c28281c0822f10bc017871101de005c15a8e7b01f2033e24980d70ab1025e08b80968043005c2a48045056e426445b88b5158e22f453481a9052e350c0ad8021013f32644f34045819e3f32000d099046e000473d402180920bdc0104017813e0114056802f009e00dc2e98016815b1c5c0174045823a03bc056809f02f2064491088b5158e062c0228846823b02b404f8179005e075c0e48077023a315400286d9116e2c1c199823b09be13ac3888435080d011611d81a9093225d44b6804512dd08ee4b389cb13ce277c15989e0823b00bc0e48c5503ae01dc0c680dc820b03bc36c8055116e2c1c19984ff020713f406640ad81de00bc04f83db0396012405684eb1a66233459c86d901ba12640828974815b0c14017809f07b60afc017871101de027c02482b504fe04740568d33119a22146768b390b4a1b641a9849302060372056c435005e1c441ed81cf03ae137c27a819d0436151405683e3244e054426b800501320ebc11d42bf81de1b6c19788b709fe13f407442b5839e34220c5c9ff057e281204fc0ef005e027c38b802f009e064401b9221065e22dc2728b470ba6062a04fc0ef013e0ad4161842d05810b0e50291eb034a064a160c8470926035c0578ecf0171035e0e2832f0db6137c45b80d708dd0ad604f80ef056a488445b88b5158e) (q (ReplayFast.packedGroup 6 0x11c000803d004e048c01780630dba22dc583805301de0ccc85f84df0181014e0348045008e00f436e88b7160e0004013812300a60cca034c03d004e00046a185f102b5018e0348000808b000489681cb005e073c0eb804500c61e7c058828f0572187c04990f103bd018e000803d004e048c896805301ba0ccc58482a0808b000489681cb005e073c0eb820b05b201dc080815503d500f600081b70be207ca013c045005e00f401b804f01de174c0008081116e2c1c726802700c5011e00081a50be202e201ec045038a000489685ef005e10b42508047010a1094127876d0fc2034401e8253043102160008081116e22d45838ac7031617c450589f713a616dc97c8af2810300049da82390cc5011e250842d038a00042f7802f03ae072403b821f022a31540028215083647242068687011206e2014c4a1038a00042f7802f03ae120c014820f1f9200fa014c4a1085a07141b38421005211d2022c1c5000244b42f7802f03ae08fc1218289084200a63b682528013074407140018052022c00081f5093200bc004804f033e021401b4001800200bc004870f03ae0a7c01ac26505e500a6014802f0012013c0c880350e1e00dc00081c703ae06bc36f88b7117e23045678b07168a1ebc040805b00fe026484581fb12ce272c4d491c7008a011c1f2814c810300240148035035e00bc14885d3001200dc05b830a807310e412d4035805e00240278029032200bc004870f0002071c0eb829f085a0a64132847700b6137c01c4029805e1c5c004c009005202040008035033e022c0fa849903b601240128014810300d400480290002007e0468203011607d40ed802f01fa06640f685ff003e071c0eb867f05da02ac03b855124ba08d44808439026a357c0f1828a806b0024045802903ea126401a819f037a1b7a01ac00903e6076c0008029011a080c0fa808b1fd23372014c00116de00d4004808b0052035a01ac0090052080c0f981db006a081c0628cef144d00d60178001010607e4014c009000200bc0fe81b503b604ac062834514bd0026000802f03ae002411b8029006a0a0473d808d0a9100d60148009000201f405780b90002071c11b802f03ae15240ae820d0322032430b8eb5006a0b2483a407d846e071c01781d7039e07f40ef8e7b0416415c938829a8053002411b8001038e00bc0eb80831cf6152410581cf16fe077c132915a8013020404f80290db600040048245116a2b1c45b8b07159e071c03e8045030a279c275832f1ea218b434c407d80fa272a04fc081001200bc0eb800102e6073c1828029048a1b6c0e380490bfe130c09e808d11ce0d2c15c925d051604d4026807396fe01ca046c02f039e071c16c827701320a2a040c00116de0022014c0010012005601781d70e2205f2005c7110a1a0ec42694009801610fc00486db11821ebc45f8b45117a29a445b8b07000200545058975013e27643c88029136e011c73a8aa1145e2f444c3832e808f071c01781d702720b2c02380e7061d00a600586db116e000401780492136012a00ac6db11821ebc45f87a9168a22d456388b7160e2ce400081c7005e075c02480290e2210d402585b70a62020412080bd0932005496389b1045202fc24c80490119005645a8ac7117a29a445b864b002902fe18f80bf008e039e14880e380fe016a05ec96f144e2582040c8bd14d238e44e940298db622d456388b7160e2b3c27590bf00fa090401484991ea20f2c0944029805225ba03ec43f0352130a025c1c703ae1c4421a804b0b3620bc06d807d04e60a9c0f1828c80ab0ab42cd803a8053192c02a400b80121b6c45a8ac7000200bc04080970106002c011827b017a1bdc01440bd807a057c128409793ce06ec927408d828a0c3404b4083838e057430b82a907b22dfc04a82188103002436d88bd14d200040e3802f009202044f089e71396399c6ec85cf0a620dc4800804b008a0152025c711009502060048001005e09c40fc8309004600a40004055916a2b1c45e8a69144a038a01cc291056d002601780390db600040fe80090932130c0328001005e07f436d88bd14d201540d589fc80ab000401781fd00720c1436d8009093222fc3d488bd14d2168402484f5056e015450585e90ba20334078864d02820e9c2b9405589ea126418288bf0f5222d456388b7160e012419f82270fc62a84066884b01cd00e6000802f03fa0234011812b0052002e05e8000801322f45348975042625ba000c001011600240fa8499005e002c027819f0dbe012401c400b800206dc00481f5011601541018cdd116e2d1c634825d0932002c5288083022210a4040400b820a002c081800103b60154101800903ea022c66e88b5158e2bbc8bd885305b50446005807902050416000800b020600240fa808b00aa080c66e88b5158e076c02482f700f1002e00081db00aa080c00481f50116337445a8ac7036e22dc5a38c69117e1ea412e8499009207b416f830d00162a84517884b09e637c2081c00100aa080c045800903ea06f466e408189da29d202ac0010102022c00481f5093206dc02a80790852040c09d81b505d5040e01781cf02e9015600081db011600240fa8499009207b412a88bf0f5201541a68535004a13848694055800206dc00481f504aa22dc5a38c69117e1ea445a8ac703da076c0458499005e) (ReplayFast.packedGroup 6 0x3c388843500160bbc13a82f9028a075c13583f30636072403b8c55000a1d648e4828301ba13d402080030666005401688cf0a7621e446c85f90ae606cc1de8340804f037c22c401d800200241368545086a1c440208003003a24ba00fc13f0645002e000800b001e009c1f98001001209b400f826a804f073c0eb879f04360a3c0a882b9004e15340e5879f1632024c30f916b03620832013c49f00a1002e0048001001609ac1f982f9004b139400bc535002b000400483f30636000c7d0400b80020024136826b07e6002c00a800f002e007e9bb8302802f1c440e781d70f3e0a3c91382b9028e072c3cf8b1922d6187c11881c2802b03e4005c00100120fcc17c800f00160a0c27a8015025e236200ac711039e00040eb918b04d9002e00082f9060a09ac1f9826d00160c0c2f98e3919da0004004826b119a4be419982bb09f60332005c00f0e2210bc0e281cf03ae072c12181df04a603ec14e82850015003e00085d880130814000c00f0116009c01781d7002e080c12e8015006e174c0f6804f0002071c02282a303ea2dfc00488b88003003c0178015009e081c01385d3068a005c329870f0116080c12e800102961b7445a8a491d4224c43bb809d0592364a00ac00f0116005c101825d004e076c0128245002a01140fa86dd033222d40f68ac7003e081c18e8458802b009c00a8025801e005c0138001005e052c012894503d1009600b8027001e00040a580b302f2076c045820304ba012416f834503da1b7445a88c1158e1ebc4538060802f005c013800f005e07f4014804916de06d40fa82451b6200940ed40178052003c01780271b62076c04580010092052c0f88017049607d403680248053009c00a802f004e36c400780010296005c015400f804e00bc0078db10075003e00085ef001e009c0b681c70b32383401f802f041e00c4014827b045e09ba01dc0010bde003c013816d038e1664706803f005e083c0148023060a00f401d879f084a05443628683000217bc007802702da071c2cc8e0d007e00bc1078031005201340b8828b224a0ae201dc029006239ec01d8027001e09140e3804902de02dc36e862d116e04f46ba8acf1ea500f60078015004d00c60078027005e00042f7816d0b32071c70686f5041e00fc17680ca801f00a4013802f001e00dc6d885d30a9203bc02780590079003e0148001004e16e4077803b00da049c0298549006203cc007804680a700a4000803b024e009c03680ef0b72008c01781d700a639ec01880f309d6026c023c0470001014e01781cf03ae015c0f38b210d3608ca01dc029004e00ec029805984f6097c7074053823e009a023c9f50bee260a01dc027005e073c009812102ad00a60178029004e09240e3815d0c7608642cc80010bde29940f7835f011d00a6013802f005200dc6d885d301de013c0c8803b007b009c036816e8077009c24b8029804e00a401d803d0292009c0368191276a03cc45b88b509d60abc2788b07158e06144f3403d81de00ec013802900da05240c893bd0522009c00085ef005e0df404880d9014a036a015c0010bde072c013802f039e075c3888201005603ec06d827d0d3a3d0c1c092d0807700bc01388a9039600a41ed81cf00da075c0248175007613ac077833301e6231c805819d2276029c03f823c807700bc01381cb00521c44015869d0df2249c15c800501b20792015c02f039e075c15581de805300ec00b81c5004e00042f7802f03ae05240c880f3092600a4212910f005604cc28d80d1019d00ae0e2802f041e074c28b84828053009c00085ef106a00ac35181d5005100ee26f806b004d005e00b80278002009c0f985f5008e04ea013c02f00761c3c01b8027038e0004023804f00a600f40d6806300be13ac9da8291160900f6023800100a600bc01d804f1cf600dc01381c70bde075c01e830900b603ac043829109ca2c12029c0ad0075011e017803b004e020c0ae81c703ae01a40f08099283d00ee0138001005e012401d808b03e6076c2fa813b03fa020c139820303ea098416d8a2319b900ee02c8047000201742a481ad192600ec275805300c61b7405a88b7116a0a5c5838ac70309018e00081ad02b61264087405380c6000201dc05900ba011c2a48027038e00bc388806700a600ec025805e807700bc10785070075014e0178711000206b401380eb1de622dc5838d1b1a660a44316805301c1019e0178711000206b401384df09ea03ac01d820101a6036c5bf80528077109401180010bde00bc10781d30c760ddc0298d730afa00ea02ec027005e09cc033802702ba00042f7806904ce0d7c1b48425038e00bc0eb81e1011e49c45bf83c300ba024c35181d505f619845184069800217bc01781d303a20172033c04701ba009c0ae8059038e00042f7802f03ae4ed445b88b5159e2c1c563809700ce346c14881e106b2099a033c059008e03749da88b5158e025c18384f50151018e7368a0a80b3009c017806900ce00bc0e781d700b201bc5bf805300c501be0a8806e80d3009c0238001005e07f40d6807d060a03ac06e86dd09ea22dc5678b071a6618b402980691ea20f2c0844069805e073c031c71101c1014e2cd819a808f009c022c159000100f604a826516fe0932013c001007a009c0918045008e01a4029803709d603ca029c069008a)))) (q (q (ReplayFast.packedGroup 5 0x1046cb816a800f0024000800f039e001419682f907e609ac0018041000e14d47269187119a236444290bb0592002c1818c0b02361a8c13e400b8006001400c40078e22001c5584005823e000e00080030d6a00240008003006e0104002828300160f8419540058002000c002842d0bb200d412d40058002000c0208005050600dc00583e106560022002c0090002000c01b804105f209b42728d33119a2214135800526420c0a002c001001200140058003006e010417782f9001e1394699801504ea1c3c46785f904d6158431191c7003614c425d904d0eed006e004800103ae1c3c14f8041006e139469988d10f5238f4208876d0b3d0056004800105f200dc1f084e51bcd002e0008075000500160018717001d000e00080090016000c141831b00820caa001c009000200141f9800b00820c6c001810b06120be2005c009000200141f9831b0016003c0208003002a012c141838d17220074021401580020fcc002800b001e000c04181f9097a236c676801480170004005800507e60c6c00781cf0e220104001801700ca0be200bc0010012075c14184f5182e2e42005c00101f2002c17c40158ec6053a005c001001200141f9831b04da003c38880410006002c00d8b908017002418284df09f613e400580e911b1002e656853100a90016000800b05de09b413583f3063609d400b80250606001414180090be610a42758015039a0964013801f14a2037c0d140278012031c337401591d6194446d88d919da1fbc1ae85ce800b0004135826d004a0c0c2f98017000a127c000842d04da0fcc00a80270a7e4b5a00ac001001209ac1f9826d06660054466853119da4a8a013c00909e213bc3d18a2f0a7a4b5a012c0010012005c002800f001609b41f9831b004a009c1c68041000624bc5c8890511b612e41124027893e10b412780d1038a0724515821f18aa08240a990eb1086041a012c00104ea0bbc13583f3050600941738191071a009c29f853d001213ac00f8a2f197a0caa00fc009052e007a013c429004d009625281c9145631540c64017801200040028567001e002c177826d07e6151421a8711003a010400182cf005a223c46c80f719590016000800904d60be400284e5002e0fca002c001000a0c0c135826d0be60be4000826d07e6009429d92d6804b000400483f300060104136826b004a0ccc00a88cd119e14e444285f9145e387c0d98831267d009600484fb09f21e8c517853925ad0016000800905f209ac1f98025000205e400582ef04ea0be40a2800503220e34000800907e60c6c1368041000620ec4978b9101ea238427c87c30f5e1782002c0010012) (ReplayFast.packedGroup 4 0x65c2ff8257006605f2003c00100321ad40048001002e004c1c6832d07e6006417782e7000a0a0c00384eb0006003c7ad8b910a6219242aa40198012000400380050506005c177804109d634cc4668859002a09ac0a188d10f520be42148275028a123465b85330175005e0048001001e004c0028283000e000c038832d06550056000800510fe0a0a009c0010026000c0a4860903ba001c002885304ea01b405184390a6246cc48091fc80270004007800700061824009813107e5004e0048001000a0a0c001806d227601fc0f38003060203fc11686f8801f00040c74007800601e4004800105f2000c0028037000e0bbc14184f5066623443d4843510fe09d40a2857308220fcc65b85390a622e5446987af0c120df4007802312020e742ec88c91772088a007c00105de000c0bc8149071a06445508060800f001c005c1670005001e00080070006182400282f9006e0cb41f9837d0082002c47385d9039e1c4400b864901b624b42f5400b8002001400180e50bb1001e0f381dd000610d4002830101fe03b40b491250aae08cc8d2400580062dbc00080070016001400181c50bb2075c38780a1092e09e2005c00100f60012003c00100ea0016002800b000e0594001400b800e004c0014007800200241f9800305f20014173800705de)) (q (ReplayFast.packedGroup 2 0xd2c010819504ae239c92e800f06c2073c15c828b009a0354039400d8006001c2cc821d000200241f9800505060be427a8003000e065c2ff81c704ae003c21483470a6a0054006913b1a8a00448c3807f119a030c43c88590ada3d4409b83531aea49745bf8361054a0432006c0010019003e0008003000e) (q (ReplayFast.packedGroup 1 0x17fc002800d05de010414182f909ea34cc4638ac711a21ea41a583f30b320df4783938b0c9212f407682750a6a32da006c00d0006001c0cb85ff038e) (ReplayFast.packedGroup 0 0x1600040018005000e166401c85d8800b00240008003000e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458323 : (runProg 6 (evenMask 217) (s2458323,get4 s2458323 0) p2458323).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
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
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1313 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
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
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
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
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h17 h21 h53 h58 h64 h76 h100 h107 h120 h123
  have u17 := posOk (f:=f) (i:=17) ((cell (p:=z) (x:=16) (s:=0) (by decide) (by decide)).mpr h17)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u17 (R u1 Z6 1) 17)
  have u3 := (R u17 (R u1 Z10 1) 17)
  have u9 := (R u17 (R u1 Z15 1) 17)
  have u33 := (R u17 (R u1 Z17 1) 17)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u81 := (R u17 Z792 17)
  have u18 := (R u21 (R u17 (R u1 Z798 1) 17) 21)
  have u19 := (R u21 (R u17 (R u1 Z804 1) 17) 21)
  have u25 := (R u21 (R u17 (R u1 Z809 1) 17) 21)
  have u49 := (R u21 (R u17 (R u1 Z811 1) 17) 21)
  have u85 := (R u21 Z1004 21)
  have u22 := (R u53 (R u21 (R u17 Z1011 17) 21) 53)
  have u23 := (R u53 (R u21 (R u17 Z1017 17) 21) 53)
  have u29 := (R u53 (R u21 (R u17 Z1022 17) 21) 53)
  have u36 := (R u100 Z1799 100)
  have u43 := (R u107 Z2170 107)
  have u117 := (R u53 Z2700 53)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458323 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z3563,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1312,Z4150,Z1312,Z1312⟩,(R u71 Z1994 71),Z2675⟩,⟨⟨Z433,Z3775,Z433,Z433⟩,Z1460,(R u107 Z2205 107),(R u120 Z2902 120)⟩,⟨⟨(R u70 Z670 70),Z3936,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1585,Z2351,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R (R Z974 u18 18) u19 19),Z4039,(R (R Z974 u18 18) u19 19),(R (R Z974 u18 18) u19 19)⟩,Z1784,Z2469,(R u120 Z3295 120)⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u36 36),Z3610,(R (R (R Z164 u2 2) u3 3) u36 36),(R (R (R Z164 u2 2) u3 3) u36 36)⟩,Z1354,(R u120 (R u100 Z2049 100) 120),(R u120 Z2691 120)⟩,⟨⟨(R (R (R Z496 u3 3) u9 9) u43 43),Z3805,(R (R (R Z496 u3 3) u9 9) u43 43),(R (R (R Z496 u3 3) u9 9) u43 43)⟩,Z1508,(R u107 (R u100 Z2251 100) 107),(R u121 Z2934 121)⟩,⟨⟨(R u71 Z714 71),Z3976,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1620,Z2372,(R Z3183 u58 58)⟩,⟨⟨Z1000,Z4061,Z1000,Z1000⟩,(R u100 Z1850 100),Z2541,Z3313⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3645,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1380,Z2118,(R u120 Z2794 120)⟩,⟨⟨Z553,Z3864,Z553,Z553⟩,Z1528,Z2300,(R u121 Z2981 121)⟩,⟨⟨Z752,Z3997,Z752,Z752⟩,Z1639,(R Z2404 u43 43),Z3207⟩,⟨⟨(R u71 Z1156 71),(R Z4083 u29 29),(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u6 Z1915 6),Z2588,Z3376⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3725,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1400,Z2154,(R Z2858 u117 117)⟩,⟨⟨(R Z630 u69 69),Z3886,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1565,Z2330,(R (R Z3078 u58 58) u64 64)⟩,⟨⟨(R Z892 u81 81),(R Z4017 u76 76),(R Z892 u81 81),(R Z892 u81 81)⟩,Z1724,(R u107 Z2425 107),Z3245⟩,⟨⟨(R u121 Z1252 121),Z4117,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u70 Z1951 70),Z2633,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3569,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1318,Z4156,Z1318,Z1318⟩,(R u71 Z2002 71),(R u120 (R u100 Z2679 100) 120)⟩,⟨⟨(R (R Z442 u2 2) u9 9),Z3782,(R (R Z442 u2 2) u9 9),(R (R Z442 u2 2) u9 9)⟩,Z1477,(R u107 Z2218 107),(R u120 Z2907 120)⟩,⟨⟨(R u70 Z677 70),(R Z3944 u76 76),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1590,Z2358,(R u121 Z3137 121)⟩,⟨⟨Z979,Z4045,Z979,Z979⟩,(R u100 Z1827 100),Z2475,(R u120 Z3299 120)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3615,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1362,(R u57 Z2070 57),(R u53 (R u21 Z2704 21) 53)⟩,⟨⟨(R u107 Z516 107),Z3830,(R u107 Z516 107),(R u107 Z516 107)⟩,Z1512,(R u107 (R u100 Z2257 100) 107),(R u121 Z2942 121)⟩,⟨⟨(R u71 Z723 71),Z3981,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1624,Z2378,Z3192⟩,⟨⟨(R u70 Z1095 70),Z4066,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u53 Z1866 53),(R (R Z2564 u18 18) u49 49),Z3333⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3663,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1384,Z2124,Z2806⟩,⟨⟨Z607,Z3874,Z607,Z607⟩,Z1534,Z2305,(R u57 Z3001 57)⟩,⟨⟨Z761,Z4001,Z761,Z761⟩,(R u65 Z1679 65),Z2411,Z3211⟩,⟨⟨(R (R (R Z1187 u22 22) u23 23) u56 56),(R Z4089 u29 29),(R (R (R Z1187 u22 22) u23 23) u56 56),(R (R (R Z1187 u22 22) u23 23) u56 56)⟩,(R u6 Z1923 6),Z2592,Z3384⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3739,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1406,Z2158,(R u120 Z2889 120)⟩,⟨⟨(R u6 Z641 6),(R Z3904 u76 76),(R u6 Z641 6),(R u6 Z641 6)⟩,Z1570,Z2334,Z3094⟩,⟨⟨Z929,(R Z4023 u76 76),Z929,Z929⟩,(R u100 Z1731 100),Z2436,Z3252⟩,⟨⟨(R Z1263 u81 81),Z4132,(R Z1263 u81 81),(R Z1263 u81 81)⟩,(R u7 Z1965 7),(R Z2644 u123 123),Z3446⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3575,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1322,Z4167,Z1322,Z1322⟩,Z2011,(R u100 Z2683 100)⟩,⟨⟨Z454,Z3787,Z454,Z454⟩,Z1481,(R (R u107 Z2222 107) u123 123),(R u120 Z2911 120)⟩,⟨⟨(R u7 Z694 7),(R Z3952 u29 29),(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1611 u64 64),Z2362,(R u121 Z3150 121)⟩,⟨⟨Z985,(R Z4049 u29 29),Z985,Z985⟩,(R u100 Z1833 100),Z2484,Z3303⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3620,(R u70 Z273 70),(R u70 Z273 70)⟩,(R Z1372 u123 123),(R u121 Z2098 121),(R u53 Z2759 53)⟩,⟨⟨Z534,Z3840,Z534,Z534⟩,Z1517,(R u100 Z2266 100),(R u121 Z2973 121)⟩,⟨⟨(R u71 Z730 71),Z3985,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1628,Z2382,Z3198⟩,⟨⟨(R u70 Z1102 70),Z4071,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1883,Z2570,Z3341⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3696,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1388,Z2132,Z2823⟩,⟨⟨Z613,Z3878,Z613,Z613⟩,Z1553,Z2318,(R u57 Z3014 57)⟩,⟨⟨Z781,Z4009,Z781,Z781⟩,Z1687,(R u107 Z2415 107),(R Z3232 u64 64)⟩,⟨⟨(R u120 Z1198 120),Z4095,(R u120 Z1198 120),(R u120 Z1198 120)⟩,(R u70 Z1938 70),(R (R Z2616 u19 19) u49 49),Z3390⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3754,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1414,Z2165,(R u120 Z2893 120)⟩,⟨⟨(R u6 Z650 6),(R Z3912 u29 29),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1575,Z2339,(R Z3100 u123 123)⟩,⟨⟨(R Z945 u81 81),(R Z4029 u76 76),(R Z945 u81 81),(R Z945 u81 81)⟩,Z1746,(R Z2460 u64 64),(R Z3259 u123 123)⟩,⟨⟨(R (R Z1292 u25 25) u58 58),Z4138,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,(R u7 Z1973 7),Z2649,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3598,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1347 u19 19),(R u100 Z2042 100),(R u100 Z2687 100)⟩,⟨⟨(R Z469 u76 76),Z3793,(R Z469 u76 76),(R Z469 u76 76)⟩,Z1500,Z2239,(R (R u57 (R (R Z2929 u25 25) u49 49) 57) u58 58)⟩,⟨⟨(R u7 Z703 7),Z3964,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1615,Z2367,Z3178⟩,⟨⟨Z992,Z4055,Z992,Z992⟩,(R u100 Z1846 100),(R u121 Z2516 121),(R u120 Z3307 120)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3637,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1376,(R u121 (R u107 Z2106 107) 121),(R u120 Z2790 120)⟩,⟨⟨Z549,Z3860,Z549,Z549⟩,Z1522,Z2281,(R u121 Z2977 121)⟩,⟨⟨Z745,Z3989,Z745,Z745⟩,Z1635,Z2390,Z3202⟩,⟨⟨(R u71 Z1144 71),(R Z4077 u29 29),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R (R Z1903 u69 69) u117 117),Z2581,Z3359⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3710,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1392,(R Z2141 u58 58),(R u120 Z2840 120)⟩,⟨⟨Z622,Z3882,Z622,Z622⟩,Z1561,Z2326,(R (R Z3073 u58 58) u64 64)⟩,⟨⟨Z882,Z4013,Z882,Z882⟩,(R (R (R Z1716 u2 2) u33 33) u36 36),(R u107 Z2420 107),(R Z3236 u64 64)⟩,⟨⟨(R u120 Z1207 120),Z4101,(R u120 Z1207 120),(R u120 Z1207 120)⟩,(R u70 Z1946 70),Z2624,Z3425⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3759,(R u65 Z411 65),(R u65 Z411 65)⟩,(R Z1425 u76 76),Z2169,(R u120 Z2897 120)⟩,⟨⟨(R u70 Z661 70),Z3924,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1581,Z2343,Z3105⟩,⟨⟨Z951,Z4033,Z951,Z951⟩,(R u107 (R u100 Z1777 100) 107),Z2464,Z3291⟩,⟨⟨Z1296,Z4144,Z1296,Z1296⟩,(R u7 Z1978 7),(R (R Z2670 u36 36) u56 56),Z3512⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3564,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1313,Z4151,Z1313,Z1313⟩,(R u71 Z1997 71),(R u100 Z2676 100)⟩,⟨⟨Z434,Z3776,Z434,Z434⟩,Z1466,(R u107 Z2209 107),(R u120 Z2903 120)⟩,⟨⟨(R u70 Z673 70),Z3938,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1586,Z2354,(R u57 Z3117 57)⟩,⟨⟨(R (R Z975 u18 18) u19 19),Z4040,(R (R Z975 u18 18) u19 19),(R (R Z975 u18 18) u19 19)⟩,(R u107 Z1786 107),Z2470,Z3296⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3611,(R Z188 u76 76),(R Z188 u76 76)⟩,Z1356,(R u120 Z2051 120),(R u120 (R u100 Z2692 100) 120)⟩,⟨⟨(R (R (R Z500 u3 3) u9 9) u43 43),Z3806,(R (R (R Z500 u3 3) u9 9) u43 43),(R (R (R Z500 u3 3) u9 9) u43 43)⟩,Z1509,(R u107 Z2252 107),(R u121 Z2939 121)⟩,⟨⟨(R u71 Z717 71),Z3978,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1621,Z2374,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z1001,Z4062,Z1001,Z1001⟩,(R u100 Z1851 100),Z2553,Z3320⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3647,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1381,Z2119,Z2796⟩,⟨⟨Z580,Z3866,Z580,Z580⟩,Z1531,Z2301,(R u121 Z2982 121)⟩,⟨⟨Z755,Z3998,Z755,Z755⟩,(R u65 Z1670 65),(R Z2408 u43 43),Z3208⟩,⟨⟨(R Z1158 u85 85),(R Z4084 u29 29),(R Z1158 u85 85),(R Z1158 u85 85)⟩,(R u6 Z1918 6),Z2589,Z3378⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3733,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1402,Z2155,(R u120 Z2886 120)⟩,⟨⟨(R Z632 u69 69),Z3898,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1566,Z2331,Z3090⟩,⟨⟨(R Z894 u81 81),(R (R Z4018 u29 29) u76 76),(R Z894 u81 81),(R Z894 u81 81)⟩,Z1725,(R u107 Z2427 107),Z3246⟩,⟨⟨(R u121 Z1255 121),Z4120,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1952,Z2639,Z3437⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3570,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z1319,Z4157,Z1319,Z1319⟩,(R u71 Z2003 71),(R u120 Z2680 120)⟩,⟨⟨(R (R Z443 u2 2) u9 9),Z3783,(R (R Z443 u2 2) u9 9),(R (R Z443 u2 2) u9 9)⟩,(R Z1478 u85 85),(R (R u107 Z2219 107) u123 123),(R u120 Z2908 120)⟩,⟨⟨(R u70 Z679 70),Z3946,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1593,Z2359,(R u121 Z3138 121)⟩,⟨⟨Z980,Z4046,Z980,Z980⟩,(R u100 Z1828 100),Z2476,Z3300⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22),Z3616,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22)⟩,Z1365,(R (R (R Z2086 u9 9) u33 33) u43 43),(R u53 (R Z2721 u49 49) 53)⟩,⟨⟨(R u107 Z519 107),Z3833,(R u107 Z519 107),(R u107 Z519 107)⟩,Z1513,(R u100 Z2260 100),(R u121 Z2943 121)⟩,⟨⟨(R u71 Z726 71),Z3982,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1625,Z2379,Z3195⟩,⟨⟨(R u70 Z1097 70),Z4068,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R (R Z1874 u5 5) u33 33),(R (R (R Z2565 u18 18) u49 49) u58 58),Z3335⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3689,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1385,Z2126,(R u53 Z2817 53)⟩,⟨⟨Z609,Z3875,Z609,Z609⟩,Z1540,Z2306,(R u57 Z3003 57)⟩,⟨⟨Z768,Z4002,Z768,Z768⟩,(R u65 Z1682 65),Z2412,Z3227⟩,⟨⟨(R u120 Z1193 120),Z4091,(R u120 Z1193 120),(R u120 Z1193 120)⟩,(R u6 Z1924 6),Z2593,Z3385⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3742,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1408,Z2160,(R u120 Z2890 120)⟩,⟨⟨(R u6 Z644 6),Z3906,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1571,Z2335,Z3095⟩,⟨⟨Z931,(R Z4024 u76 76),Z931,Z931⟩,(R u100 Z1733 100),(R Z2456 u64 64),Z3253⟩,⟨⟨Z1269,Z4133,Z1269,Z1269⟩,(R u7 Z1967 7),(R Z2645 u123 123),Z3458⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3577,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R (R Z1344 u19 19) u25 25),(R (R Z2034 u36 36) u56 56),(R u120 Z2684 120)⟩,⟨⟨Z457,Z3789,Z457,Z457⟩,Z1493,Z2223,(R u57 Z2919 57)⟩,⟨⟨(R u7 Z695 7),Z3954,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1612 u64 64),Z2363,(R Z3155 u117 117)⟩,⟨⟨Z986,Z4050,Z986,Z986⟩,(R u100 Z1836 100),Z2485,(R u120 Z3304 120)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3632,(R u70 Z274 70),(R u70 Z274 70)⟩,(R Z1373 u123 123),(R u121 Z2100 121),(R u53 Z2761 53)⟩,⟨⟨Z539,Z3854,Z539,Z539⟩,Z1518,Z2276,(R u121 Z2974 121)⟩,⟨⟨(R u71 Z732 71),Z3986,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1629,Z2384,Z3199⟩,⟨⟨(R u70 Z1103 70),Z4074,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1889,Z2571,Z3351⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3703,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1389,Z2135,(R u120 Z2837 120)⟩,⟨⟨Z616,Z3879,Z616,Z616⟩,(R (R Z1555 u23 23) u29 29),Z2323,Z3052⟩,⟨⟨(R Z786 u76 76),Z4010,(R Z786 u76 76),(R Z786 u76 76)⟩,Z1693,Z2416,(R Z3233 u64 64)⟩,⟨⟨Z1200,Z4096,Z1200,Z1200⟩,(R u70 Z1940 70),(R (R Z2618 u19 19) u49 49),Z3415⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3756,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1416,Z2166,(R u120 Z2894 120)⟩,⟨⟨(R u6 Z651 6),Z3914,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1576,Z2340,(R Z3101 u123 123)⟩,⟨⟨(R Z947 u81 81),(R Z4030 u76 76),(R Z947 u81 81),(R Z947 u81 81)⟩,(R (R (R (R Z1768 u3 3) u33 33) u36 36) u43 43),(R Z2461 u64 64),(R Z3260 u123 123)⟩,⟨⟨(R (R (R Z1293 u18 18) u25 25) u58 58),Z4139,(R (R (R Z1293 u18 18) u25 25) u58 58),(R (R (R Z1293 u18 18) u25 25) u58 58)⟩,(R u7 Z1974 7),Z2651,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3602,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z1348 u19 19) u25 25),(R u120 (R u100 Z2043 100) 120),Z2688⟩,⟨⟨(R Z473 u76 76),Z3795,(R Z473 u76 76),(R Z473 u76 76)⟩,(R (R Z1502 u22 22) u29 29),Z2242,(R u121 Z2931 121)⟩,⟨⟨(R u7 Z704 7),Z3966,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1617,Z2368,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z994,Z4056,Z994,Z994⟩,(R u100 Z1847 100),(R u121 Z2522 121),(R u120 Z3308 120)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3641,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1377,(R u121 Z2107 121),(R u120 Z2791 120)⟩,⟨⟨Z550,Z3861,Z550,Z550⟩,Z1523,Z2287,(R u121 Z2978 121)⟩,⟨⟨Z746,Z3990,Z746,Z746⟩,Z1636,Z2392,Z3203⟩,⟨⟨(R u71 Z1146 71),(R Z4079 u29 29),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1905,Z2583,Z3372⟩⟩,⟨⟨⟨Z315,Z3712,Z315,Z315⟩,Z1393,(R Z2142 u58 58),(R u120 Z2841 120)⟩,⟨⟨Z625,Z3883,Z625,Z625⟩,Z1562,Z2327,(R (R Z3074 u58 58) u64 64)⟩,⟨⟨Z884,Z4014,Z884,Z884⟩,(R u100 Z1720 100),(R u107 Z2421 107),Z3237⟩,⟨⟨Z1210,Z4114,Z1210,Z1210⟩,(R u70 Z1947 70),Z2626,Z3427⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3760,(R u65 Z412 65),(R u65 Z412 65)⟩,(R Z1426 u76 76),(R u107 Z2198 107),(R u120 Z2898 120)⟩,⟨⟨(R u70 Z664 70),Z3926,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1582,Z2345,(R u57 Z3106 57)⟩,⟨⟨Z970,(R Z4034 u29 29),Z970,Z970⟩,(R u100 Z1778 100),Z2465,(R u120 Z3292 120)⟩,⟨⟨Z1306,Z4145,Z1306,Z1306⟩,(R u71 Z1988 71),(R (R Z2672 u36 36) u56 56),Z3545⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3566,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1316,Z4152,Z1316,Z1316⟩,(R u71 Z1999 71),Z2677⟩,⟨⟨Z437,Z3778,Z437,Z437⟩,(R Z1475 u85 85),(R u107 Z2214 107),(R u120 Z2904 120)⟩,⟨⟨(R u70 Z674 70),Z3941,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1587,Z2356,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R Z977 u18 18),Z4041,(R Z977 u18 18),(R Z977 u18 18)⟩,(R u107 Z1789 107),Z2473,Z3297⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3613,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1359,(R u120 (R u100 Z2054 100) 120),(R u100 Z2693 100)⟩,⟨⟨Z512,Z3817,Z512,Z512⟩,Z1510,(R u107 (R u100 Z2254 100) 107),(R u121 Z2940 121)⟩,⟨⟨(R u71 Z720 71),(R Z3979 u76 76),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1622,Z2376,Z3186⟩,⟨⟨Z1002,(R Z4063 u29 29),Z1002,Z1002⟩,Z1852,(R (R Z2562 u49 49) u58 58),Z3328⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23),Z3651,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23)⟩,Z1382,Z2121,Z2797⟩,⟨⟨Z584,Z3868,Z584,Z584⟩,Z1532,Z2302,Z2998⟩,⟨⟨Z758,Z3999,Z758,Z758⟩,(R u65 Z1673 65),(R u107 Z2409 107),Z3209⟩,⟨⟨Z1163,(R Z4087 u29 29),Z1163,Z1163⟩,(R u6 Z1920 6),Z2590,Z3380⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3735,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1403,Z2156,(R u120 Z2887 120)⟩,⟨⟨Z633,Z3901,Z633,Z633⟩,Z1567,Z2332,Z3091⟩,⟨⟨(R Z895 u81 81),(R Z4019 u76 76),(R Z895 u81 81),(R Z895 u81 81)⟩,Z1727,Z2432,Z3247⟩,⟨⟨(R u121 Z1258 121),Z4121,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1958,(R Z2641 u123 123),Z3439⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3572,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1320,Z4165,Z1320,Z1320⟩,(R u71 Z2004 71),(R u100 Z2681 100)⟩,⟨⟨(R (R Z446 u2 2) u9 9),Z3784,(R (R Z446 u2 2) u9 9),(R (R Z446 u2 2) u9 9)⟩,(R Z1479 u85 85),(R (R u107 Z2220 107) u123 123),(R u120 Z2909 120)⟩,⟨⟨Z682,Z3948,Z682,Z682⟩,(R Z1609 u64 64),Z2360,(R u121 Z3143 121)⟩,⟨⟨Z981,Z4047,Z981,Z981⟩,(R u100 Z1830 100),Z2482,(R u120 Z3301 120)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3618,(R u70 Z271 70),(R u70 Z271 70)⟩,(R Z1370 u123 123),(R u121 (R u107 Z2093 107) 121),Z2753⟩,⟨⟨(R Z521 u76 76),Z3835,(R Z521 u76 76),(R Z521 u76 76)⟩,Z1514,Z2261,(R u121 Z2944 121)⟩,⟨⟨(R u71 Z727 71),Z3983,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1626,Z2380,Z3196⟩,⟨⟨(R u70 Z1099 70),Z4069,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1879,(R (R (R Z2566 u18 18) u49 49) u58 58),Z3337⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3690,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1386,Z2128,(R u53 Z2818 53)⟩,⟨⟨Z610,Z3876,Z610,Z610⟩,Z1541,Z2309,(R u57 Z3010 57)⟩,⟨⟨Z769,Z4003,Z769,Z769⟩,(R u65 Z1684 65),(R u107 Z2413 107),Z3229⟩,⟨⟨Z1194,Z4093,Z1194,Z1194⟩,(R u6 Z1925 6),Z2594,Z3386⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3746,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1410,Z2161,(R u120 Z2891 120)⟩,⟨⟨(R u6 Z647 6),Z3908,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1572,Z2336,Z3097⟩,⟨⟨Z933,(R Z4025 u76 76),Z933,Z933⟩,Z1736,(R Z2458 u64 64),Z3257⟩,⟨⟨(R (R Z1290 u18 18) u25 25),Z4134,(R (R Z1290 u18 18) u25 25),(R (R Z1290 u18 18) u25 25)⟩,(R u7 Z1968 7),(R Z2646 u123 123),Z3465⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3579,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1345 u25 25),(R u100 Z2038 100),(R u120 (R u100 Z2685 100) 120)⟩,⟨⟨Z466,Z3791,Z466,Z466⟩,Z1494,Z2235,(R u57 Z2921 57)⟩,⟨⟨(R u7 Z700 7),Z3958,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1613 u64 64),Z2365,Z3158⟩,⟨⟨Z989,Z4052,Z989,Z989⟩,(R u100 Z1837 100),Z2486,(R u120 Z3305 120)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3633,(R u70 Z275 70),(R u70 Z275 70)⟩,(R Z1374 u123 123),(R u121 (R u107 Z2102 107) 121),Z2770⟩,⟨⟨Z540,Z3858,Z540,Z540⟩,Z1519,Z2277,(R u121 Z2975 121)⟩,⟨⟨Z735,(R Z3987 u29 29),Z735,Z735⟩,Z1630,Z2385,Z3200⟩,⟨⟨(R Z1105 u85 85),Z4075,(R Z1105 u85 85),(R Z1105 u85 85)⟩,(R (R Z1901 u69 69) u117 117),Z2573,Z3352⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3707,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1390,(R Z2138 u58 58),(R u120 Z2838 120)⟩,⟨⟨Z618,Z3880,Z618,Z618⟩,(R (R Z1558 u23 23) u29 29),Z2324,Z3060⟩,⟨⟨(R Z787 u76 76),Z4011,(R Z787 u76 76),(R Z787 u76 76)⟩,Z1710,Z2418,(R Z3234 u64 64)⟩,⟨⟨(R u120 Z1202 120),Z4099,(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R u70 Z1941 70),(R (R Z2620 u19 19) u49 49),Z3417⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3757,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1419,Z2167,(R u120 Z2895 120)⟩,⟨⟨(R u6 Z653 6),Z3918,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1578,Z2341,(R Z3102 u123 123)⟩,⟨⟨(R Z948 u81 81),(R Z4031 u76 76),(R Z948 u81 81),(R Z948 u81 81)⟩,(R u107 (R u100 Z1774 100) 107),Z2462,(R Z3262 u123 123)⟩,⟨⟨(R (R (R Z1294 u18 18) u25 25) u58 58),Z4140,(R (R (R Z1294 u18 18) u25 25) u58 58),(R (R (R Z1294 u18 18) u25 25) u58 58)⟩,(R u7 Z1976 7),Z2656,Z3509⟩⟩⟩,⟨⟨⟨⟨Z141,Z3603,Z141,Z141⟩,Z1349,(R u120 Z2045 120),(R u100 Z2689 100)⟩,⟨⟨Z474,Z3801,Z474,Z474⟩,(R (R Z1505 u22 22) u29 29),(R (R Z2245 u36 36) u43 43),(R u121 Z2932 121)⟩,⟨⟨(R u7 Z706 7),Z3968,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1618,Z2369,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z998,Z4057,Z998,Z998⟩,(R u100 Z1848 100),(R u121 Z2528 121),Z3309⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3642,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1378,(R u121 Z2109 121),(R u120 Z2792 120)⟩,⟨⟨Z551,Z3862,Z551,Z551⟩,Z1525,Z2297,(R u121 Z2979 121)⟩,⟨⟨Z749,Z3993,Z749,Z749⟩,Z1637,Z2396,Z3205⟩,⟨⟨(R u71 Z1153 71),(R Z4081 u29 29),(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u6 Z1909 6),Z2585,Z3373⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3713,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1394,(R Z2143 u58 58),Z2849⟩,⟨⟨(R Z627 u69 69),Z3884,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1563,Z2328,(R (R Z3075 u58 58) u64 64)⟩,⟨⟨Z886,(R Z4015 u76 76),Z886,Z886⟩,(R u100 Z1721 100),Z2422,Z3239⟩,⟨⟨(R u121 Z1246 121),Z4115,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u70 Z1949 70),Z2627,Z3432⟩⟩,⟨⟨⟨Z417,Z3762,Z417,Z417⟩,(R Z1427 u76 76),(R u107 Z2201 107),(R u120 Z2899 120)⟩,⟨⟨(R u70 Z667 70),Z3928,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1583,Z2346,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R (R Z972 u18 18) u19 19),Z4035,(R (R Z972 u18 18) u19 19),(R (R Z972 u18 18) u19 19)⟩,(R u107 (R u100 Z1780 100) 107),Z2467,Z3293⟩,⟨⟨Z1307,Z4146,Z1307,Z1307⟩,(R u71 Z1991 71),(R (R Z2673 u36 36) u56 56),Z3546⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z3568,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1317,Z4155,Z1317,Z1317⟩,(R u71 Z2000 71),(R u120 Z2678 120)⟩,⟨⟨Z440,Z3780,Z440,Z440⟩,(R Z1476 u85 85),(R (R u107 Z2217 107) u123 123),(R u120 Z2906 120)⟩,⟨⟨(R u70 Z676 70),Z3942,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1589,Z2357,(R u121 Z3132 121)⟩,⟨⟨Z978,Z4042,Z978,Z978⟩,(R u100 Z1826 100),Z2474,(R u120 Z3298 120)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3614,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1360,Z2064,(R u53 Z2703 53)⟩,⟨⟨(R u107 Z513 107),Z3823,(R u107 Z513 107),(R u107 Z513 107)⟩,Z1511,(R u107 Z2255 107),(R u121 Z2941 121)⟩,⟨⟨(R u71 Z721 71),(R Z3980 u76 76),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1623,Z2377,Z3187⟩,⟨⟨Z1003,Z4064,Z1003,Z1003⟩,(R u53 Z1860 53),(R (R (R Z2563 u18 18) u49 49) u58 58),Z3331⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3661,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1383,Z2122,(R Z2804 u117 117)⟩,⟨⟨(R (R (R Z601 u5 5) u9 9) u29 29),Z3873,(R (R (R Z601 u5 5) u9 9) u29 29),(R (R (R Z601 u5 5) u9 9) u29 29)⟩,Z1533,Z2303,(R u57 Z3000 57)⟩,⟨⟨Z760,Z4000,Z760,Z760⟩,(R u65 Z1676 65),Z2410,Z3210⟩,⟨⟨(R (R (R Z1186 u22 22) u23 23) u56 56),(R Z4088 u29 29),(R (R (R Z1186 u22 22) u23 23) u56 56),(R (R (R Z1186 u22 22) u23 23) u56 56)⟩,(R u6 Z1921 6),Z2591,Z3382⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3737,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1405,Z2157,(R u120 Z2888 120)⟩,⟨⟨(R u6 Z638 6),Z3902,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1569,Z2333,Z3092⟩,⟨⟨(R Z896 u81 81),(R Z4021 u76 76),(R Z896 u81 81),(R Z896 u81 81)⟩,(R u100 Z1730 100),Z2435,Z3251⟩,⟨⟨(R u121 Z1261 121),Z4122,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u7 Z1962 7),(R Z2642 u123 123),Z3443⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3574,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1321,Z4166,Z1321,Z1321⟩,Z2005,Z2682⟩,⟨⟨Z453,Z3786,Z453,Z453⟩,(R Z1480 u85 85),(R (R u107 Z2221 107) u123 123),(R u120 Z2910 120)⟩,⟨⟨Z686,Z3950,Z686,Z686⟩,(R Z1610 u64 64),Z2361,(R u121 Z3144 121)⟩,⟨⟨Z982,Z4048,Z982,Z982⟩,(R u100 Z1832 100),Z2483,Z3302⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3619,(R u70 Z272 70),(R u70 Z272 70)⟩,(R Z1371 u123 123),(R u121 Z2096 121),(R u53 Z2758 53)⟩,⟨⟨Z528,Z3837,Z528,Z528⟩,Z1516,(R u100 Z2263 100),(R (R u121 Z2945 121) u123 123)⟩,⟨⟨(R u71 Z729 71),Z3984,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1627,Z2381,Z3197⟩,⟨⟨(R u70 Z1100 70),Z4070,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1880,Z2568,Z3339⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3692,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1387,Z2130,(R u53 Z2820 53)⟩,⟨⟨Z612,Z3877,Z612,Z612⟩,Z1544,Z2317,(R u57 Z3012 57)⟩,⟨⟨Z775,Z4004,Z775,Z775⟩,(R u65 Z1685 65),(R u107 Z2414 107),Z3231⟩,⟨⟨(R u120 Z1196 120),Z4094,(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R u70 Z1935 70),(R Z2615 u49 49),Z3388⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3750,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1412,Z2164,(R u120 Z2892 120)⟩,⟨⟨(R u6 Z648 6),Z3910,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1573,Z2337,(R Z3099 u123 123)⟩,⟨⟨Z942,(R Z4026 u76 76),Z942,Z942⟩,Z1744,(R Z2459 u64 64),(R Z3258 u123 123)⟩,⟨⟨(R (R (R Z1291 u18 18) u25 25) u58 58),Z4137,(R (R (R Z1291 u18 18) u25 25) u58 58),(R (R (R Z1291 u18 18) u25 25) u58 58)⟩,(R u7 Z1971 7),Z2647,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3582,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R Z1346 u19 19) u25 25),(R u120 Z2040 120),(R u120 Z2686 120)⟩,⟨⟨(R Z468 u76 76),Z3792,(R Z468 u76 76),(R Z468 u76 76)⟩,Z1497,Z2236,(R u57 Z2924 57)⟩,⟨⟨(R u7 Z701 7),Z3962,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1614,Z2366,Z3167⟩,⟨⟨Z991,Z4054,Z991,Z991⟩,(R u100 Z1839 100),Z2487,Z3306⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3635,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1375,(R u121 (R u107 Z2104 107) 121),(R (R Z2779 u22 22) u56 56)⟩,⟨⟨Z548,Z3859,Z548,Z548⟩,Z1520,Z2278,(R u121 Z2976 121)⟩,⟨⟨Z739,(R Z3988 u29 29),Z739,Z739⟩,Z1634,Z2386,Z3201⟩,⟨⟨(R u71 Z1142 71),Z4076,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R (R Z1902 u69 69) u117 117),Z2577,Z3353⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3708,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1391,(R Z2140 u58 58),(R u120 Z2839 120)⟩,⟨⟨Z619,Z3881,Z619,Z619⟩,(R (R Z1560 u23 23) u29 29),Z2325,Z3072⟩,⟨⟨(R Z791 u76 76),Z4012,(R Z791 u76 76),(R Z791 u76 76)⟩,(R (R (R Z1715 u2 2) u33 33) u36 36),(R u107 Z2419 107),(R Z3235 u64 64)⟩,⟨⟨(R u120 Z1204 120),Z4100,(R u120 Z1204 120),(R u120 Z1204 120)⟩,(R u70 Z1944 70),Z2623,Z3422⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3758,(R u65 Z408 65),(R u65 Z408 65)⟩,(R Z1422 u76 76),Z2168,(R u120 Z2896 120)⟩,⟨⟨Z656,Z3922,Z656,Z656⟩,Z1579,Z2342,(R Z3103 u123 123)⟩,⟨⟨(R Z950 u81 81),Z4032,(R Z950 u81 81),(R Z950 u81 81)⟩,(R u100 Z1775 100),Z2463,(R Z3263 u123 123)⟩,⟨⟨(R (R Z1295 u18 18) u58 58),Z4141,(R (R Z1295 u18 18) u58 58),(R (R Z1295 u18 18) u58 58)⟩,(R u7 Z1977 7),Z2662,Z3510⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u36 36),Z3606,(R (R (R Z163 u2 2) u3 3) u36 36),(R (R (R Z163 u2 2) u3 3) u36 36)⟩,Z1353,(R u100 Z2048 100),(R u120 (R u100 Z2690 100) 120)⟩,⟨⟨Z480,Z3803,Z480,Z480⟩,(R (R Z1506 u22 22) u29 29),(R u107 Z2250 107),(R u121 Z2933 121)⟩,⟨⟨Z709,Z3974,Z709,Z709⟩,Z1619,Z2371,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z999,Z4060,Z999,Z999⟩,(R u100 Z1849 100),(R (R Z2537 u81 81) u117 117),(R u120 Z3310 120)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3644,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1379,Z2117,(R u120 Z2793 120)⟩,⟨⟨Z552,Z3863,Z552,Z552⟩,Z1526,Z2299,(R u121 Z2980 121)⟩,⟨⟨Z751,Z3994,Z751,Z751⟩,Z1638,Z2398,Z3206⟩,⟨⟨(R u71 Z1155 71),(R Z4082 u29 29),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u6 Z1912 6),Z2586,Z3375⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3715,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1395,Z2145,Z2850⟩,⟨⟨(R Z628 u69 69),Z3885,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1564,Z2329,(R Z3076 u58 58)⟩,⟨⟨Z889,(R Z4016 u76 76),Z889,Z889⟩,(R u100 Z1722 100),Z2424,Z3240⟩,⟨⟨(R u121 Z1249 121),Z4116,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u70 Z1950 70),Z2632,Z3433⟩⟩,⟨⟨⟨Z421,Z3763,Z421,Z421⟩,Z1457,(R u107 Z2203 107),(R u120 Z2901 120)⟩,⟨⟨(R u70 Z668 70),Z3934,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1584,Z2348,(R u57 Z3111 57)⟩,⟨⟨(R (R Z973 u18 18) u19 19),Z4037,(R (R Z973 u18 18) u19 19),(R (R Z973 u18 18) u19 19)⟩,(R u107 Z1783 107),Z2468,Z3294⟩,⟨⟨Z1308,Z4147,Z1308,Z1308⟩,(R u71 Z1993 71),(R u120 Z2674 120),Z3550⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458323 ok2458323)
