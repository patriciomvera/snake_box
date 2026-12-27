import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 132507192107217) (lf 286739) (lf 286739)) (node (lf 56628540203047) (lf 1089543) (lf 56628540203047) (lf 56628540203047)) (lf 140200686117047) (lf 14564384981)) (node (node (lf 1433759) (lf 1720444884026638398) (lf 1433759) (lf 1433759)) (node (lf 8707709976289488486564) (lf 16643981319) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 55531042054213) (lf 8265136760400524181660)) (node (node (lf 14563942551) (lf 3260687) (lf 14563942551) (lf 14563942551)) (node (lf 103916265447589) (lf 125356405981236) (lf 103916265447589) (lf 103916265447589)) (lf 1053955576194228418) (lf 8302034753247350751392)) (node (node (lf 10671579287) (lf 3195211) (lf 10671579287) (lf 10671579287)) (node (lf 103916399648939) (lf 136353669906516) (lf 103916399648939) (lf 103916399648939)) (lf 14295916739) (lf 62129722712141))) (node (node (node (lf 172037) (lf 1859763) (lf 172037) (lf 172037)) (node (lf 97318121824421) (lf 14630469637) (lf 97318121824421) (lf 97318121824421)) (lf 1581121) (lf 16711885001)) (node (node (lf 1234000593027235859) (lf 141304359002361) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 11745452199) (lf 13422362641) (lf 11745452199) (lf 11745452199)) (lf 8412670172896167501956) (lf 69825364418639)) (node (node (lf 972878684649324680) (lf 3211553) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 105015777091735) (lf 128655075131446) (lf 105015777091735) (lf 105015777091735)) (lf 15906513101) (lf 129757741858980)) (node (node (lf 15100813469) (lf 3539287) (lf 15100813469) (lf 15100813469)) (node (lf 68723839311931) (lf 131956025983066) (lf 68723839311931) (lf 68723839311931)) (lf 121510330785989) (lf 139104127639725))) (node (node (node (lf 1122313) (lf 140754200477912) (lf 1122313) (lf 1122313)) (node (lf 96218878664867) (lf 17046741118) (lf 96218878664867) (lf 96218878664867)) (lf 141300197744801) (lf 999920078253867162)) (node (node (lf 10537312403) (lf 141303956250849) (lf 10537312403) (lf 10537312403)) (node (lf 106114751783081) (lf 16107044881) (lf 106114751783081) (lf 106114751783081)) (lf 963883583311200390) (lf 140202699579599)) (node (node (lf 837756402579759250) (lf 3375413) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 66524816023607) (lf 138550948364346) (lf 66524816023607) (lf 66524816023607)) (lf 16040730831) (lf 8121016361)) (node (node (lf 15235113123) (lf 3342701) (lf 15235113123) (lf 15235113123)) (node (lf 139100906021037) (lf 139653278580836) (lf 139100906021037) (lf 139100906021037)) (lf 12617996333166656798742) (lf 62129856929839))) (node (node (node (lf 1417373) (lf 13946306041454304903226) (lf 1417373) (lf 1417373)) (node (lf 3288703013) (lf 14227767303) (lf 3288703013) (lf 3288703013)) (lf 1450199766641705027) (lf 123709890977997)) (node (node (lf 10671546515) (lf 3350935) (lf 10671546515) (lf 10671546515)) (node (lf 12282388643) (lf 123156577386536) (lf 12282388643) (lf 12282388643)) (lf 972891882211803272) (lf 12986944728738332016672)) (node (node (lf 12684861589) (lf 3408193) (lf 12684861589) (lf 12684861589)) (node (lf 106115288703145) (lf 119860189937736) (lf 106115288703145) (lf 106115288703145)) (lf 114912858317001) (lf 131407546245323)) (node (node (lf 99517413531813) (lf 3219847) (lf 99517413531813) (lf 99517413531813)) (lf 35738356244535) (lf 9076798002144061472918) (lf 140203907735727)))) (node (node (node (node (lf 1204357) (lf 141303419347153) (lf 1204357) (lf 1204357)) (node (lf 100617059377319) (lf 1187973) (lf 100617059377319) (lf 100617059377319)) (lf 105015911309471) (lf 136903762043081)) (node (node (lf 1187857) (lf 141304358887647) (lf 1187857) (lf 1187857)) (node (lf 4228259887) (lf 17046683655) (lf 4228259887) (lf 4228259887)) (lf 117111478853827) (lf 9298167940976408625308)) (node (node (lf 10805747849) (lf 3178773) (lf 10805747849) (lf 10805747849)) (node (lf 846777897163571348) (lf 136351522422836) (lf 846777897163571348) (lf 846777897163571348)) (lf 5436448837) (lf 9445746396616225063072)) (node (node (lf 14966579351) (lf 3342673) (lf 14966579351) (lf 14966579351)) (node (lf 105015911276699) (lf 123159664394326) (lf 105015911276699) (lf 105015911276699)) (lf 14430134419) (lf 68727060930605))) (node (node (node (lf 1220741) (lf 16712130775) (lf 1220741) (lf 1220741)) (node (lf 97318121808009) (lf 15301910628) (lf 97318121808009) (lf 97318121808009)) (lf 11806208975238779568176) (lf 12765570287955624935450)) (node (node (lf 14161191059) (lf 141304358969585) (lf 14161191059) (lf 14161191059)) (node (lf 16040452263) (lf 14362001425) (lf 16040452263) (lf 16040452263)) (lf 56630687899719) (lf 140202833862875)) (node (node (lf 10404368998033204142098) (lf 3391779) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 135801968320663) (lf 139650191573046) (lf 135801968320663) (lf 135801968320663)) (lf 8707854109071898132676) (lf 7449927719)) (node (node (lf 1335331) (lf 3375457) (lf 1335331) (lf 1335331)) (node (lf 35738221977629) (lf 125359358771296) (lf 35738221977629) (lf 35738221977629)) (lf 121510330671253) (lf 139104396091597))) (node (node (node (lf 237585) (lf 1153058410315055288) (lf 237585) (lf 237585)) (node (lf 129204227498147) (lf 11274616839) (lf 129204227498147) (lf 129204227498147)) (lf 141300197728433) (lf 1810525)) (node (node (lf 117108525670547) (lf 9482770506747171700960) (lf 117108525670547) (lf 117108525670547)) (node (lf 132503030833321) (lf 16912449553) (lf 132503030833321) (lf 132503030833321)) (lf 5436416069) (lf 9371954918371161194654)) (node (node (lf 2214830101) (lf 3506485) (lf 2214830101) (lf 2214830101)) (node (lf 66524279119913) (lf 117660629778496) (lf 66524279119913) (lf 66524279119913)) (lf 14966972615) (lf 7584129065)) (node (node (lf 29140078338083) (lf 3457393) (lf 29140078338083) (lf 29140078338083)) (node (lf 139101174472885) (lf 16912449638) (lf 139101174472885) (lf 139101174472885)) (lf 135804653084887) (lf 69826572574799))) (node (node (node (lf 253969) (lf 141304224653501) (lf 253969) (lf 253969)) (node (lf 7315234853) (lf 14630469639) (lf 7315234853) (lf 7315234853)) (lf 15235326147) (lf 139103053766869)) (node (node (lf 14429708439) (lf 3514795) (lf 14429708439) (lf 14429708439)) (node (lf 6863008549520194945170) (lf 131952670539816) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 12175328513094859710530) (lf 141302345490653)) (node (node (lf 1302559) (lf 3547567) (lf 1302559) (lf 1302559)) (node (lf 136901614280873) (lf 128656283091016) (lf 136901614280873) (lf 136901614280873)) (lf 132506252353743) (lf 131407411962059)) (node (node (lf 6641602578041397330052) (lf 3416479) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 35738356211759) (lf 48934106603593) (lf 1144046262788374702)))) (node (node (node (node (lf 1335431) (lf 1085498367919390896) (lf 1335431) (lf 1335431)) (node (lf 819750800968704134) (lf 12214255621) (lf 819750800968704134) (lf 819750800968704134)) (lf 140200551833775) (lf 136904298930389)) (node (node (lf 663569) (lf 140204310388927) (lf 663569) (lf 663569)) (node (lf 4228243495) (lf 12080021521) (lf 4228243495) (lf 4228243495)) (lf 125908377182403) (lf 69825498701915)) (node (node (lf 14563844233) (lf 3162391) (lf 14563844233) (lf 14563844233)) (node (lf 1499191) (lf 105565330604086) (lf 1499191) (lf 1499191)) (lf 7315497029) (lf 15772442819)) (node (node (lf 53330676293663) (lf 3473749) (lf 53330676293663) (lf 53330676293663)) (node (lf 855787295844221098) (lf 131955757547606) (lf 855787295844221098) (lf 855787295844221098)) (lf 1744981) (lf 132507057873125))) (node (node (node (lf 73735) (lf 16577650871) (lf 73735) (lf 73735)) (node (lf 828755251310133384) (lf 15704563818) (lf 828755251310133384) (lf 828755251310133384)) (lf 11806208974138999439392) (lf 121510733439179)) (node (node (lf 12013756563) (lf 141304358904001) (lf 12013756563) (lf 12013756563)) (node (lf 62126769446959) (lf 15033171985) (lf 62126769446959) (lf 62126769446959)) (lf 98531217785703672605851654) (lf 123710025162911)) (node (node (lf 120407194837147) (lf 3227943) (lf 120407194837147) (lf 120407194837147)) (node (lf 9076626847213796245654) (lf 117660227125306) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 7449747535) (lf 7584145509)) (node (node (lf 11208532131) (lf 3514795) (lf 11208532131) (lf 11208532131)) (node (lf 95509714830349899919622172) (lf 136354475212896) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 990909030104334484) (lf 8855504637150434525356))) (node (node (node (lf 630829) (lf 1024091) (lf 630829) (lf 630829)) (node (lf 129205167055019) (lf 12214255623) (lf 129205167055019) (lf 129205167055019)) (lf 9445602264933595545776) (lf 68725718605909)) (node (node (lf 14295670933) (lf 9482770504547611443392) (lf 14295670933) (lf 14295670933)) (node (lf 8855234388183685070992) (lf 98967321215016) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 119311039013063) (lf 1843297)) (node (node (lf 6241624093) (lf 3424567) (lf 6241624093) (lf 6241624093)) (node (lf 12416639157) (lf 12885737536) (lf 12416639157) (lf 12416639157)) (lf 1712209) (lf 8121098313)) (node (node (lf 55528894341157) (lf 3408249) (lf 55528894341157) (lf 55528894341157)) (node (lf 139100905971869) (lf 138554169589866) (lf 139100905971869) (lf 139100905971869)) (lf 118211661586583) (lf 69826438291535))) (node (node (node (lf 647199) (lf 140754468831420) (lf 647199) (lf 647199)) (node (lf 12684992683) (lf 15301640199) (lf 12684992683) (lf 12684992683)) (lf 14161633475) (lf 123709890928845)) (node (node (lf 118209782210711) (lf 3178765) (lf 118209782210711) (lf 118209782210711)) (node (lf 1387141674337476628) (lf 100067638165556) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 120410282221763) (lf 141302345490593)) (node (node (lf 2080595991) (lf 3227973) (lf 2080595991) (lf 2080595991)) (node (lf 16711688377) (lf 139651399532616) (lf 16711688377) (lf 16711688377)) (lf 132506252353737) (lf 1071986469458690250)) (node (node (lf 8412526040113757855876) (lf 3359103) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 69823216705591) (lf 66526426882121) (lf 1144045712696787118)))) (node (node (node (node (lf 1597603) (lf 2023651) (lf 1597603) (lf 1597603)) (node (lf 2751782949) (lf 12885991488) (lf 2751782949) (lf 2751782949)) (lf 9371810785588751548574) (lf 16711885013)) (node (node (lf 1712273) (lf 1153061708850118846) (lf 1712273) (lf 1712273)) (node (lf 11879702699) (lf 12482723857) (lf 11879702699) (lf 11879702699)) (lf 125908377247941) (lf 53332690001951)) (node (node (lf 14564139169) (lf 3162395) (lf 14564139169) (lf 14564139169)) (node (lf 1396149973103861782) (lf 119858981978166) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 14832738507) (lf 130307497681093)) (node (node (lf 12953329823) (lf 3408215) (lf 12953329823) (lf 12953329823)) (node (lf 855786745484361882) (lf 123159932829786) (lf 855786745484361882) (lf 855786745484361882)) (lf 1531272257522401300) (lf 139104127639781))) (node (node (node (lf 1122439) (lf 141303956299993) (lf 1122439) (lf 1122439)) (node (lf 58826892337187) (lf 16644087928) (lf 58826892337187) (lf 58826892337187)) (lf 141300197744829) (lf 122610245066907)) (node (node (lf 46732801122323) (lf 141304224751809) (lf 46732801122323) (lf 46732801122323)) (node (lf 91882494582086001678942224) (lf 835601) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 118211393167559) (lf 140202699612375)) (node (node (lf 102815008776339) (lf 3457327) (lf 102815008776339) (lf 102815008776339)) (node (lf 35737953558581) (lf 12483084346) (lf 35737953558581) (lf 35737953558581)) (lf 7449862223) (lf 8121098343)) (node (node (lf 11476983971) (lf 3457383) (lf 11476983971) (lf 11476983971)) (node (lf 139101174472891) (lf 128658162139236) (lf 139101174472891) (lf 139101174472891)) (lf 52232641372183) (lf 1957999))) (node (node (node (lf 1679505) (lf 1040443) (lf 1679505) (lf 1679505)) (node (lf 1053944579064430763) (lf 12885426183) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 9445602263833815416992) (lf 53332555767837)) (node (node (lf 47832446984211) (lf 3195139) (lf 47832446984211) (lf 47832446984211)) (node (lf 12550840499) (lf 109962437656616) (lf 12550840499) (lf 12550840499)) (lf 7969930299079227113608) (lf 53332555735073)) (node (node (lf 14832345243) (lf 3391803) (lf 14832345243) (lf 14832345243)) (node (lf 136902151184567) (lf 138551351017536) (lf 136902151184567) (lf 136902151184567)) (lf 53331750395977) (lf 13282196221107966115880)) (node (node (lf 125905424130211) (lf 3506553) (lf 125905424130211) (lf 125905424130211)) (node (lf 9298023808194401632412) (lf 139654083887216) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 9076798002144061571270) (lf 140203907735787))) (node (node (node (lf 1695889) (lf 1153060608667254972) (lf 1695889) (lf 1695889)) (node (lf 15906250925) (lf 15704342535) (lf 15906250925) (lf 15906250925)) (lf 46734143692867) (lf 139103322218653)) (node (node (lf 12416376981) (lf 3326221) (lf 12416376981) (lf 12416376981)) (node (lf 101716973740197) (lf 116560312827956) (lf 101716973740197) (lf 101716973740197)) (lf 129206509461699) (lf 123709890896033)) (node (node (lf 10805829787) (lf 3260743) (lf 10805829787) (lf 10805829787)) (node (lf 11584834534455803985946) (lf 125358553464916) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 8855446076609906933904) (lf 1071985919098699946)) (node (node (lf 30239724216359) (lf 3473791) (lf 30239724216359) (lf 30239724216359)) (lf 106115691405471) (lf 66526963769417) (lf 62129856716849))))) (node (node (node (node (node (lf 548883) (lf 132507192107185) (lf 548883) (lf 548883)) (node (lf 88859811084653856798556166) (lf 1106053) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 140200686117039) (lf 123709622509769)) (node (node (lf 1695903) (lf 141304358953199) (lf 1695903) (lf 1695903)) (node (lf 1433647) (lf 16644104312) (lf 1433647) (lf 1433647)) (lf 55531042086981) (lf 9298167940976811344028)) (node (node (lf 12416376969) (lf 3293455) (lf 12416376969) (lf 12416376969)) (node (lf 103916265447573) (lf 12080431156) (lf 103916265447573) (lf 103916265447573)) (lf 1053962173398212802) (lf 9445746397716005191840)) (node (node (lf 12819095707) (lf 3440973) (lf 12819095707) (lf 12819095707)) (node (lf 103916399648923) (lf 138552693194836) (lf 103916399648923) (lf 103916399648923)) (lf 14295916691) (lf 68726792478821))) (node (node (node (lf 303109) (lf 1728691) (lf 303109) (lf 303109)) (node (lf 92919941079177) (lf 14630821978) (lf 92919941079177) (lf 92919941079177)) (lf 35738356260897) (lf 9150593986187843240136)) (node (node (lf 10134659219) (lf 141304359002353) (lf 10134659219) (lf 10134659219)) (node (lf 12819226795) (lf 13422960712) (lf 12819226795) (lf 12819226795)) (lf 1630279) (lf 69825364418591)) (node (node (lf 972878685320429704) (lf 3244321) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 135802505339063) (lf 131953610063926) (lf 135802505339063) (lf 135802505339063)) (lf 14832738501) (lf 125909249589412)) (node (node (lf 123708011454621) (lf 3359067) (lf 123708011454621) (lf 123708011454621)) (node (lf 33539064504365) (lf 136354072559706) (lf 33539064504365) (lf 33539064504365)) (lf 121510330785941) (lf 139104396091621))) (node (node (node (lf 9740061023700435124228) (lf 140754200477880) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 102816082665643) (lf 1187847) (lf 102816082665643) (lf 102816082665643)) (lf 106115557171377) (lf 999920078253801626)) (node (node (lf 12147925139) (lf 141303956250817) (lf 12147925139) (lf 12147925139)) (node (lf 132503030849705) (lf 16107315312) (lf 132503030849705) (lf 132503030849705)) (lf 1646665) (lf 140202699579551)) (node (node (lf 981871590655615122) (lf 3391797) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 66524279136297) (lf 139650460008506) (lf 66524279136297) (lf 66524279136297)) (lf 13893198023) (lf 6912811049)) (node (node (lf 8338730055520019054755) (lf 3211631) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 139100906021021) (lf 15704342630) (lf 139100906021021) (lf 139100906021021)) (lf 1540282755446259734) (lf 69826572574823))) (node (node (node (lf 1679517) (lf 2072701) (lf 1679517) (lf 1679517)) (node (lf 4094042157) (lf 14228185172) (lf 4094042157) (lf 4094042157)) (lf 13356277955) (lf 139103322218715)) (node (node (lf 12282159251) (lf 3416479) (lf 12282159251) (lf 12282159251)) (node (lf 12282388627) (lf 125355600674856) (lf 12282388627) (lf 12282388627)) (lf 1663051) (lf 12986944727638820388896)) (node (node (lf 14832345237) (lf 3440961) (lf 14832345237) (lf 14832345237)) (node (lf 12953526453) (lf 123158724870216) (lf 12953526453) (lf 12953526453)) (lf 132505178595533) (lf 131407546245291)) (node (node (lf 125905692598437) (lf 3342715) (lf 125905692598437) (lf 125905692598437)) (lf 35738356244527) (lf 9076798001593970114710) (lf 140203773485263)))) (node (node (node (node (lf 1335429) (lf 141303419117745) (lf 1335429) (lf 1335429)) (node (lf 100617059360931) (lf 11275378728) (lf 100617059360931) (lf 100617059360931)) (lf 140200551866551) (lf 14564384969)) (node (node (lf 139273) (lf 141304358887615) (lf 139273) (lf 139273)) (node (lf 7449485359) (lf 17046757502) (lf 7449485359) (lf 7449485359)) (lf 125907571876035) (lf 1826911)) (node (node (lf 12416458901) (lf 3195157) (lf 12416458901) (lf 12416458901)) (node (lf 828761849185206420) (lf 138550545711156) (lf 828761849185206420) (lf 828761849185206420)) (lf 6241787981) (lf 15772459235)) (node (node (lf 14966841503) (lf 3375445) (lf 14966841503) (lf 14966841503)) (node (lf 105015911211163) (lf 125358687682646) (lf 105015911211163) (lf 105015911211163)) (lf 14698569923) (lf 68726792429645))) (node (node (node (lf 1351813) (lf 16712130743) (lf 1351813) (lf 1351813)) (node (lf 6789194545579406164104) (lf 835589) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 11806208975238779568160) (lf 122610379350227)) (node (node (lf 10403111059) (lf 141304358969569) (lf 10403111059) (lf 10403111059)) (node (lf 16040583343) (lf 14362484822) (lf 16040583343) (lf 16040583343)) (lf 47834057990211) (lf 123710025195679)) (node (node (lf 10404369013426501156891) (lf 3457315) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 7010591510958326464662) (lf 105565599039546) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1695823) (lf 6912794663)) (node (node (lf 2617548835) (lf 3408225) (lf 2617548835) (lf 2617548835)) (node (lf 68723839311925) (lf 15033221216) (lf 68723839311925) (lf 68723839311925)) (lf 990910679573217476) (lf 139104396091565))) (node (node (node (lf 368657) (lf 140754200232120) (lf 368657) (lf 368657)) (node (lf 129205167038635) (lf 11275395112) (lf 129205167038635) (lf 129205167038635)) (lf 141300197728417) (lf 53332555817045)) (node (node (lf 117110136283283) (lf 9482770506747171700928) (lf 117110136283283) (lf 117110136283283)) (node (lf 132504104607917) (lf 16912621692) (lf 132504104607917) (lf 132504104607917)) (lf 99135164195684672269221896) (lf 9371954918371161129118)) (node (node (lf 6241394717) (lf 3522869) (lf 6241394717) (lf 6241394717)) (node (lf 66524816023593) (lf 119859653066816) (lf 66524816023593) (lf 66524816023593)) (lf 16040714439) (lf 8121000009)) (node (node (lf 55528894275619) (lf 3482023) (lf 55528894275619) (lf 55528894275619)) (node (lf 139101174472877) (lf 17046683750) (lf 139101174472877) (lf 139101174472877)) (lf 135804250415303) (lf 69826572574767))) (node (node (node (lf 385041) (lf 141304224522429) (lf 385041) (lf 385041)) (node (lf 7315365933) (lf 14630838362) (lf 7315365933) (lf 7315365933)) (lf 13624729795) (lf 121510733455517)) (node (node (lf 14429905047) (lf 3547567) (lf 14429905047) (lf 14429905047)) (node (lf 1482805) (lf 136350717116456) (lf 1482805) (lf 1482805)) (lf 113813212455107) (lf 141302345490649)) (node (node (lf 2214846491) (lf 3457347) (lf 2214846491) (lf 2214846491)) (node (lf 16711622837) (lf 131954818023496) (lf 16711622837) (lf 16711622837)) (lf 123709085556937) (lf 131407411962027)) (node (node (lf 8412490009117514285188) (lf 3441021) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 35738356211743) (lf 66526426882133) (lf 1080995317913600174)))) (node (node (node (node (lf 1597575) (lf 9445818464107209818288) (lf 1597575) (lf 1597575)) (node (lf 819750800901554310) (lf 12214902838) (lf 819750800901554310) (lf 819750800901554310)) (lf 140200551833759) (lf 15101272277)) (node (node (lf 1187977) (lf 140204310257855) (lf 1187977) (lf 1187977)) (node (lf 7449468967) (lf 12080783412) (lf 7449468967) (lf 7449468967)) (lf 117111747322053) (lf 53332690034719)) (node (node (lf 14564139157) (lf 3211543) (lf 14564139157) (lf 14564139157)) (node (lf 34638307581975) (lf 109963377180726) (lf 34638307581975) (lf 34638307581975)) (lf 100344827939109294114947140) (lf 15772442787)) (node (node (lf 53330676293661) (lf 3490133) (lf 53330676293661) (lf 53330676293661)) (node (lf 855787295844221082) (lf 136353804124246) (lf 855787295844221082) (lf 855787295844221082)) (lf 51133264076821) (lf 139104396091627))) (node (node (node (lf 188423) (lf 1144050661371592886) (lf 188423) (lf 188423)) (node (lf 828759099802173576) (lf 16107044869) (lf 828759099802173576) (lf 828759099802173576)) (lf 106115691421881) (lf 121510733439131)) (node (node (lf 14161240211) (lf 141304358772929) (lf 14161240211) (lf 14161240211)) (node (lf 35737416605737) (lf 15033573472) (lf 35737416605737) (lf 35737416605737)) (lf 98531217821735768159698950) (lf 140202833862863)) (node (node (lf 102814874558611) (lf 3424553) (lf 102814874558611) (lf 102814874558611)) (node (lf 9076653869361651826838) (lf 119859250413626) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 5302214727) (lf 8121016421)) (node (node (lf 11476967587) (lf 3539297) (lf 11476967587) (lf 11476967587)) (node (lf 106115557187765) (lf 138553498501216) (lf 106115557187765) (lf 106115557187765)) (lf 990910679573102740) (lf 9298240007368015970476))) (node (node (node (lf 9887797121271134814212) (lf 1024059) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 129205167022243) (lf 12214919222) (lf 129205167022243) (lf 129205167022243)) (lf 9445602264933595545760) (lf 51133398294557)) (node (node (lf 117110136348821) (lf 9482761497348356702400) (lf 117110136348821) (lf 117110136348821)) (node (lf 8855301943827497320592) (lf 100066832859176) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 119311039013061) (lf 53332690051105)) (node (node (lf 10805813403) (lf 3473719) (lf 10805813403) (lf 10805813403)) (node (lf 136901614297269) (lf 128655746220096) (lf 136901614297269) (lf 136901614297269)) (lf 53331750412365) (lf 8121098281)) (node (node (lf 88255274378863047984037892) (lf 3424633) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7084401006900703232156) (lf 139653681234026) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 135804653068487) (lf 69826438291503))) (node (node (node (lf 9961593105864873607174) (lf 140754468700348) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 15906218155) (lf 15301927012) (lf 15906218155) (lf 15906218155)) (lf 15235375299) (lf 139103322218709)) (node (node (lf 7896026205551422750854) (lf 3195149) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1387139475112755220) (lf 102266661453876) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 129206375243971) (lf 123709890961617)) (node (node (lf 4228112407) (lf 3342661) (lf 4228112407) (lf 4228112407)) (node (lf 16711622825) (lf 117661971955796) (lf 16711622825) (lf 16711622825)) (lf 8265082710607389065360) (lf 1071986469458690218)) (node (node (lf 1368103) (lf 3383707) (lf 1368103) (lf 1368103)) (lf 69823216672815) (lf 53332287332425) (lf 1974385)))) (node (node (node (node (lf 873787397950718084) (lf 2023635) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 3288670247) (lf 13422862408) (lf 3288670247) (lf 3288670247)) (lf 9371810785588751483038) (lf 136904298930377)) (node (node (lf 1204243) (lf 1153061708849987774) (lf 1204243) (lf 1204243)) (node (lf 11879702695) (lf 12483436602) (lf 11879702695) (lf 11879702695)) (lf 7822338331541218279556) (lf 69825498701903)) (node (node (lf 828750302433935496) (lf 3195163) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 1396146674501730326) (lf 123157516910646) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 15906480331) (lf 125909316706469)) (node (node (lf 15100813471) (lf 3424599) (lf 15100813471) (lf 15100813471)) (node (lf 1548349) (lf 125358956118106) (lf 1548349) (lf 1548349)) (lf 1531274456545656852) (lf 130307900350669))) (node (node (node (lf 1237127) (lf 141303956299961) (lf 1237127) (lf 1237127)) (node (lf 58827026554915) (lf 16912449541) (lf 58827026554915) (lf 58827026554915)) (lf 141300197744825) (lf 122610245001371)) (node (node (lf 46732801187861) (lf 141304224686305) (lf 46732801187861) (lf 46732801187861)) (node (lf 97318524526761) (lf 1187942) (lf 97318524526761) (lf 97318524526761)) (lf 118211393151171) (lf 122610245099679)) (node (node (lf 120407194820755) (lf 3178801) (lf 120407194820755) (lf 120407194820755)) (node (lf 31339772813353) (lf 128655343566906) (lf 31339772813353) (lf 31339772813353)) (lf 14027448523) (lf 7584145481)) (node (node (lf 12013854883) (lf 3211625) (lf 12013854883) (lf 12013854883)) (node (lf 103916399665325) (lf 131956697071716) (lf 103916399665325) (lf 103916399665325)) (lf 1540282755513507910) (lf 62129856929895))) (node (node (node (lf 1286277) (lf 876635) (lf 1286277) (lf 1286277)) (node (lf 1417261) (lf 12886007872) (lf 1417261) (lf 1417261)) (lf 1597507) (lf 68725987057741)) (node (node (lf 47832447049751) (lf 3219847) (lf 47832447049751) (lf 47832447049751)) (node (lf 12148170915) (lf 116559507521576) (lf 12148170915) (lf 12148170915)) (lf 936859236700815496) (lf 53332287299617)) (node (node (lf 10805813397) (lf 3277117) (lf 10805813397) (lf 10805813397)) (node (lf 12416639145) (lf 139650862661696) (lf 12416639145) (lf 12416639145)) (lf 62128917192781) (lf 1925227)) (node (node (lf 99517413499043) (lf 3539321) (lf 99517413499043) (lf 99517413499043)) (node (lf 9298010295745849426076) (lf 138555109113976) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 8191327264458147414166) (lf 132507192090831))) (node (node (node (lf 1302663) (lf 2089087) (lf 1302663) (lf 1302663)) (node (lf 12684992677) (lf 15704580202) (lf 12684992677) (lf 12684992677)) (lf 46734412128323) (lf 139103053717709)) (node (node (lf 14563860629) (lf 3162383) (lf 14563860629) (lf 14563860629)) (node (lf 103915996995749) (lf 117659824472116) (lf 103915996995749) (lf 103915996995749)) (lf 129207314800843) (lf 141302345474209)) (node (node (lf 10805829783) (lf 3342663) (lf 10805829783) (lf 10805829783)) (node (lf 105016045559987) (lf 14227914836) (lf 105016045559987) (lf 105016045559987)) (lf 8855446076609772716176) (lf 1941613)) (node (node (lf 56628540153895) (lf 3506559) (lf 56628540153895) (lf 56628540153895)) (lf 140200686117051) (lf 123709622509781) (lf 7584194609))))) (node (node (node (node (node (lf 548899) (lf 141303419363537) (lf 548899) (lf 548899)) (node (lf 96218610196643) (lf 1187845) (lf 96218610196643) (lf 96218610196643)) (lf 140200686117023) (lf 136904298930391)) (node (node (lf 1695919) (lf 141304358953183) (lf 1695919) (lf 1695919)) (node (lf 3288719403) (lf 16912449543) (lf 3288719403) (lf 3288719403)) (lf 97926681079912863791333380) (lf 9298167940976811278492)) (node (node (lf 14563860617) (lf 3326223) (lf 14563860617) (lf 14563860617)) (node (lf 103915996881045) (lf 128654940913716) (lf 103915996881045) (lf 103915996881045)) (lf 1679437) (lf 9445746397716005126304)) (node (node (lf 14966579355) (lf 3178833) (lf 14966579355) (lf 14966579355)) (node (lf 103916399583387) (lf 139652204838996) (lf 103916399583387) (lf 103916399583387)) (lf 14698602707) (lf 68727060930661))) (node (node (node (lf 565253) (lf 135255098540210) (lf 565253) (lf 565253)) (node (lf 101716168335497) (lf 15033475168) (lf 101716168335497) (lf 101716168335497)) (lf 35738356162593) (lf 1794139)) (node (node (lf 10403094675) (lf 141304359002337) (lf 10403094675) (lf 10403094675)) (node (lf 16040452267) (lf 14227767313) (lf 16040452267) (lf 16040452267)) (lf 47833655337027) (lf 123710025195735)) (node (node (lf 972878685320413320) (lf 3277089) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 105015642841239) (lf 136351656640566) (lf 105015642841239) (lf 105015642841239)) (lf 15906480325) (lf 1062975421309026468)) (node (node (lf 15101075617) (lf 3391835) (lf 15101075617) (lf 15101075617)) (node (lf 68723570860085) (lf 138553095848026) (lf 68723570860085) (lf 68723570860085)) (lf 121510599237829) (lf 132507057823949))) (node (node (node (lf 13490266249) (lf 1153058410315055288) (lf 13490266249) (lf 13490266249)) (node (lf 129204361732267) (lf 1105937) (lf 129204361732267) (lf 129204361732267)) (lf 141300197728441) (lf 990912328639266970)) (node (node (lf 14295408787) (lf 141303956119745) (lf 14295408787) (lf 14295408787)) (node (lf 132504104607919) (lf 16643981329) (lf 132504104607919) (lf 132504104607919)) (lf 44535120453701) (lf 9371954918371161194702)) (node (node (lf 981886983952629915) (lf 3424565) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 35737953542185) (lf 109964048269376) (lf 35737953542185) (lf 35737953542185)) (lf 14966972619) (lf 8121098341)) (node (node (lf 1351717) (lf 3285391) (lf 1351717) (lf 1351717)) (node (lf 106115557138605) (lf 16107044966) (lf 106115557138605) (lf 106115557138605)) (lf 122610110882003) (lf 62129856897103))) (node (node (node (lf 1679533) (lf 1711436585126035516) (lf 1679533) (lf 1679533)) (node (lf 7315267629) (lf 14362001415) (lf 7315267629) (lf 7315267629)) (lf 13624713411) (lf 123709890977949)) (node (node (lf 14429642899) (lf 3449251) (lf 14429642899) (lf 14429642899)) (node (lf 12550824099) (lf 11275124776) (lf 12550824099) (lf 12550824099)) (lf 58829040083011) (lf 123710025212121)) (node (node (lf 14832607389) (lf 3506497) (lf 14832607389) (lf 14832607389)) (node (lf 136902151184565) (lf 125357748158536) (lf 136902151184565) (lf 136902151184565)) (lf 123709085573321) (lf 130307900334251)) (node (node (lf 125906229469349) (lf 3375485) (lf 125906229469349) (lf 125906229469349)) (lf 35738356244511) (lf 1777753) (lf 140203773485231)))) (node (node (node (node (lf 1597573) (lf 1153054011731837136) (lf 1597573) (lf 1597573)) (node (lf 783718705347707014) (lf 12080021509) (lf 783718705347707014) (lf 783718705347707014)) (lf 140200551866543) (lf 16711885015)) (node (node (lf 270353) (lf 141304358756543) (lf 270353) (lf 270353)) (node (lf 3154468903) (lf 11274616849) (lf 3154468903) (lf 3154468903)) (lf 117111747289283) (lf 53332690034775)) (node (node (lf 14563942549) (lf 3227925) (lf 14563942549) (lf 14563942549)) (node (lf 846776247694688404) (lf 139650057355316) (lf 846776247694688404) (lf 846776247694688404)) (lf 7315529805) (lf 15369789635)) (node (node (lf 8191210140627843104918) (lf 3391829) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 102816351084699) (lf 14362132566) (lf 102816351084699) (lf 102816351084699)) (lf 14698569875) (lf 68726792429613))) (node (node (node (lf 1613957) (lf 17114783959) (lf 1613957) (lf 1613957)) (node (lf 828759099802173604) (lf 1089638) (lf 828759099802173604) (lf 828759099802173604)) (lf 11806208975238779502624) (lf 122610379350219)) (node (node (lf 12013723795) (lf 141304358969537) (lf 12013723795) (lf 12013723795)) (node (lf 8781505959783715651750) (lf 14630469649) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 56630687883331) (lf 123710025162959)) (node (node (lf 87421711769747) (lf 3227941) (lf 87421711769747) (lf 87421711769747)) (node (lf 9076653869361651925158) (lf 109963645616186) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 5436465223) (lf 61029808136231)) (node (node (lf 2885984291) (lf 3440993) (lf 2885984291) (lf 2885984291)) (node (lf 68723839311917) (lf 128657893703776) (lf 68723839311917) (lf 68723839311917)) (lf 990910679573217428) (lf 139104127590605))) (node (node (node (lf 630801) (lf 1040509) (lf 630801) (lf 630801)) (node (lf 102816082649251) (lf 12080021511) (lf 102816082649251) (lf 102816082649251)) (lf 141300197630113) (lf 53332555817037)) (node (node (lf 12147990677) (lf 9482770506747171569856) (lf 12147990677) (lf 12147990677)) (node (lf 132504104607913) (lf 17046683665) (lf 132504104607913) (lf 132504104607913)) (lf 114912455614661) (lf 9371954918370892693662)) (node (node (lf 4093878293) (lf 3359031) (lf 4093878293) (lf 4093878293)) (node (lf 106115288719541) (lf 123158187999296) (lf 106115288719541) (lf 106115288719541)) (lf 16040845519) (lf 8120999977)) (node (node (lf 29140078370853) (lf 3252619) (lf 29140078370853) (lf 29140078370853)) (node (lf 139101174472861) (lf 131957099724906) (lf 139101174472861) (lf 139101174472861)) (lf 135804250415255) (lf 69826438324327))) (node (node (node (lf 647185) (lf 139104127525053) (lf 647185) (lf 647185)) (node (lf 11879686315) (lf 15033171975) (lf 11879686315) (lf 11879686315)) (lf 14161600707) (lf 139103053766861)) (node (node (lf 100615985488019) (lf 3383707) (lf 100615985488019) (lf 100615985488019)) (node (lf 33538661720085) (lf 138549740404776) (lf 33538661720085) (lf 33538661720085)) (lf 120410416455883) (lf 141302345490641)) (node (node (lf 2214846487) (lf 3178821) (lf 2214846487) (lf 2214846487)) (node (lf 12953526441) (lf 136352864600136) (lf 12953526441) (lf 12953526441)) (lf 132505178579145) (lf 131407411765419)) (node (node (lf 8412526037914533249156) (lf 3506557) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 69823350956087) (lf 53332287348809) (lf 9372026984762365821102)))) (node (node (node (node (lf 1335443) (lf 1153054011731607728) (lf 1335443) (lf 1335443)) (node (lf 1384489) (lf 12482723845) (lf 1384489) (lf 1384489)) (lf 7084410014100092207262) (lf 136903762026697)) (node (node (lf 1319057) (lf 140203773386943) (lf 1319057) (lf 1319057)) (node (lf 7449600047) (lf 12214255633) (lf 7449600047) (lf 7449600047)) (lf 125907840344261) (lf 53332690001999)) (node (node (lf 12416458889) (lf 3227927) (lf 12416458889) (lf 12416458889)) (node (lf 11437260579666835849238) (lf 116560447045686) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 14027432139) (lf 1053967672365564066)) (node (node (lf 10625612834976808796176) (lf 3539285) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 855787295844155546) (lf 138552827412566) (lf 855787295844155546) (lf 855787295844155546)) (lf 1531274456747122756) (lf 132507057873101))) (node (node (node (lf 319495) (lf 2039929) (lf 319495) (lf 319495)) (node (lf 828759099802157192) (lf 16107217008) (lf 828759099802157192) (lf 828759099802157192)) (lf 106115691421873) (lf 121510733373595)) (node (node (lf 7748434236364146507923) (lf 141304224751857) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 62126769446957) (lf 15301640209) (lf 62126769446957) (lf 62126769446957)) (lf 113812943986883) (lf 140202833862815)) (node (node (lf 120407060603027) (lf 3457321) (lf 120407060603027) (lf 120407060603027)) (node (lf 9076653868811560468630) (lf 123157785346106) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 6375989319) (lf 6913040457)) (node (node (lf 12013838499) (lf 3359079) (lf 12013838499) (lf 12013838499)) (node (lf 106115557187757) (lf 139653010145376) (lf 106115557187757) (lf 106115557187757)) (lf 1761367) (lf 9298226494919463764140))) (node (node (node (lf 1286289) (lf 1040491) (lf 1286289) (lf 1286289)) (node (lf 837765199746654370) (lf 12482723847) (lf 837765199746654370) (lf 837765199746654370)) (lf 9445602264933595480224) (lf 53332555767885)) (node (node (lf 7822230220957683957892) (lf 3162371) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8855301943827363070096) (lf 102265856147496) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 114912455598217) (lf 53332690018337)) (node (node (lf 10537361557) (lf 3506487) (lf 10537361557) (lf 10537361557)) (node (lf 106115288719529) (lf 131954281152576) (lf 106115288719529) (lf 106115288719529)) (lf 53331750412361) (lf 7583899689)) (node (node (lf 95119098552483) (lf 3449251) (lf 95119098552483) (lf 95119098552483)) (node (lf 9298023808194401697964) (lf 136355548954736) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 122609976533143) (lf 110620845065368920025317422))) (node (node (node (lf 1302673) (lf 1153060608667254972) (lf 1302673) (lf 1302673)) (node (lf 11879686309) (lf 835591) (lf 11879686309) (lf 11879686309)) (lf 8338874188302428700867) (lf 123709890928797)) (node (node (lf 10805764245) (lf 3244301) (lf 10805764245) (lf 10805764245)) (node (lf 11363464596172608667668) (lf 105565196386356) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 129207314784459) (lf 141302345474265)) (node (node (lf 6375596055) (lf 3211591) (lf 6375596055) (lf 6375596055)) (node (lf 9150449853405433594024) (lf 119860995244116) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 8855378520966094717072) (lf 1071986469458493610)) (node (node (lf 30239321546787) (lf 3408255) (lf 30239321546787) (lf 30239321546787)) (lf 106115691405495) (lf 66526963769429) (lf 7584211053)))) (node (node (node (node (lf 1089541) (lf 2023603) (lf 1089541) (lf 1089541)) (node (lf 3288670245) (lf 14228168788) (lf 3288670245) (lf 3288670245)) (lf 9371810785588483047582) (lf 15101272265)) (node (node (lf 1543675923) (lf 1153061708313116862) (lf 1543675923) (lf 1543675923)) (node (lf 12819243183) (lf 12885426193) (lf 12819243183) (lf 12819243183)) (lf 8412634141899923931268) (lf 69825498701855)) (node (node (lf 972865490509791368) (lf 3277083) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 11437260579666835849238) (lf 125356540198966) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 14027432133) (lf 130307497435301)) (node (node (lf 123708011454623) (lf 3473751) (lf 123708011454623) (lf 123708011454623)) (node (lf 35738222026805) (lf 14630568026) (lf 35738222026805) (lf 35738222026805)) (lf 12544200349672429617172) (lf 130307900350637))) (node (node (node (lf 1368199) (lf 136905775325369) (lf 1368199) (lf 1368199)) (node (lf 10994520702001000833058) (lf 16912523388) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 106115691323553) (lf 120410684874907)) (node (node (lf 10182836931262867980292) (lf 141304224686273) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 106114751783085) (lf 15704342545) (lf 106114751783085) (lf 106114751783085)) (lf 927851487757353094) (lf 140202699612367)) (node (node (lf 120409073901723) (lf 3260721) (lf 120409073901723) (lf 120409073901723)) (node (lf 66524279136309) (lf 131953878499386) (lf 66524279136309) (lf 66524279136309)) (lf 14027448519) (lf 7584145449)) (node (node (lf 15235080355) (lf 3391851) (lf 15235080355) (lf 15235080355)) (node (lf 103916399665309) (lf 136354743648356) (lf 103916399665309) (lf 103916399665309)) (lf 1540282755513507862) (lf 69826572574827))) (node (node (node (lf 1417349) (lf 876603) (lf 1417349) (lf 1417349)) (node (lf 3288703019) (lf 13422362631) (lf 3288703019) (lf 3288703019)) (lf 4765294659) (lf 68725718556749)) (node (node (lf 10256632915856606773254) (lf 3227907) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12148170899) (lf 117659019165736) (lf 12148170899) (lf 12148170899)) (lf 972888033719779464) (lf 12986944728738600517712)) (node (node (lf 12684894365) (lf 3350935) (lf 12684894365) (lf 12684894365)) (node (lf 136901614297257) (lf 116561655005256) (lf 136901614297257) (lf 136901614297257)) (lf 62128917192777) (lf 7315742763)) (node (node (lf 125905692565667) (lf 3187075) (lf 125905692565667) (lf 125905692565667)) (node (lf 9298023808193998979228) (lf 139654620758136) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 9076798002144061571222) (lf 132507192090799))) (node (node (node (lf 1433735) (lf 8523735135) (lf 1433735) (lf 1433735)) (node (lf 15906218149) (lf 16107044871) (lf 15906218149) (lf 15906218149)) (lf 55531042021443) (lf 139103053717661)) (node (node (lf 10805764233) (lf 3211535) (lf 10805764233) (lf 10805764233)) (node (lf 103915996995733) (lf 119858847760436) (lf 103915996995733) (lf 103915996995733)) (lf 129207314768067) (lf 141302345375905)) (node (node (lf 12819112095) (lf 3457353) (lf 12819112095) (lf 12819112095)) (node (lf 105016045559979) (lf 128657088397396) (lf 105016045559979) (lf 105016045559979)) (lf 14430150867) (lf 62129722712165)) (node (node (lf 30239724199971) (lf 3539327) (lf 30239724199971) (lf 30239724199971)) (lf 106115691372719) (lf 119311441764553) (lf 13577312605488510795824))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 132507191877809) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 100616656707747) (lf 1089553) (lf 100616656707747) (lf 100616656707747)) (lf 105015911309487) (lf 15101272279)) (node (node (lf 927837191354318982) (lf 141304358953151) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3288719399) (lf 16912539772) (lf 3288719399) (lf 3288719399)) (lf 112713432342723) (lf 9298154428528259072156)) (node (node (lf 14564139159) (lf 3522835) (lf 14564139159) (lf 14564139159)) (node (lf 846777897163571364) (lf 131953475846196) (lf 846777897163571364) (lf 846777897163571364)) (lf 5167996997) (lf 9445746397715736690848)) (node (node (lf 12819095703) (lf 3211601) (lf 12819095703) (lf 12819095703)) (node (lf 105015911276715) (lf 119861129461846) (lf 105015911276715) (lf 105015911276715)) (lf 14430134467) (lf 68727060930637))) (node (node (node (lf 1122437) (lf 17114800375) (lf 1122437) (lf 1122437)) (node (lf 101716705222821) (lf 15301640197) (lf 101716705222821) (lf 101716705222821)) (lf 35738221944865) (lf 6376104027)) (node (node (lf 12013707411) (lf 141304359002305) (lf 12013707411) (lf 12013707411)) (node (lf 12819226791) (lf 14228267092) (lf 12819226791) (lf 12819226791)) (lf 47834058006599) (lf 123710025195727)) (node (node (lf 10404224882845128286226) (lf 3359011) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 105015642742935) (lf 138550679928886) (lf 105015642742935) (lf 105015642742935)) (lf 15906611405) (lf 129757741613220)) (node (node (lf 8265006124671624773776) (lf 3318163) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 35738221977645) (lf 139652607492186) (lf 35738221977645) (lf 35738221977645)) (lf 121510599237781) (lf 132507057823917))) (node (node (node (lf 7379454313395251101828) (lf 136905708208312) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 102815948431523) (lf 1187975) (lf 102815948431523) (lf 102815948431523)) (lf 106115557105825) (lf 999919527894007962)) (node (node (lf 99516339626131) (lf 141303419248833) (lf 99516339626131) (lf 99516339626131)) (node (lf 106114751766697) (lf 16644186232) (lf 106114751766697) (lf 106114751766697)) (lf 48933166964805) (lf 8265145767599913156766)) (node (node (lf 1286173) (lf 3473717) (lf 1286173) (lf 1286173)) (node (lf 66524816023605) (lf 116561118134336) (lf 66524816023605) (lf 66524816023605)) (lf 16040714443) (lf 7584129097)) (node (node (lf 29139809902627) (lf 3342703) (lf 29139809902627) (lf 29139809902627)) (node (lf 106115557138589) (lf 16643981414) (lf 106115557138589) (lf 106115557138589)) (lf 119311441748167) (lf 62129856897071))) (node (node (node (lf 918828892453732484) (lf 141304224653533) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 4094009381) (lf 14362402902) (lf 4094009381) (lf 4094009381)) (lf 14161584323) (lf 121510733455565)) (node (node (lf 12282224791) (lf 3482023) (lf 12282224791) (lf 12282224791)) (node (lf 12550824083) (lf 128654135607336) (lf 12550824083) (lf 12550824083)) (lf 12175256455500821782594) (lf 123710025212113)) (node (node (lf 8117414157133615939732) (lf 3522881) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12416622761) (lf 13422608456) (lf 12416622761) (lf 12416622761)) (lf 132505178595529) (lf 130307900137643)) (node (node (lf 125906229502117) (lf 3391869) (lf 125906229502117) (lf 125906229502117)) (lf 69823350956091) (lf 53332287348821) (lf 1144046262788374734)))) (node (node (node (node (lf 1204359) (lf 1153054011731837104) (lf 1204359) (lf 1204359)) (node (lf 819747502366670982) (lf 12080685108) (lf 819747502366670982) (lf 819747502366670982)) (lf 140200551866527) (lf 123709622493385)) (node (node (lf 401425) (lf 140204310388959) (lf 401425) (lf 401425)) (node (lf 7449468971) (lf 11275477032) (lf 7449468971) (lf 7449468971)) (lf 125907840311491) (lf 53332690034767)) (node (node (lf 12416360585) (lf 3277077) (lf 12416360585) (lf 12416360585)) (node (lf 846777897163456660) (lf 102266795671606) (lf 846777897163456660) (lf 846777897163456660)) (lf 6241755205) (lf 15369789603)) (node (node (lf 1318945) (lf 3424597) (lf 1318945) (lf 1318945)) (node (lf 7010609527555859234970) (lf 128657222615126) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 8043744303020015894674) (lf 110016382146554406048989228))) (node (node (node (lf 1105927) (lf 17114783927) (lf 1105927) (lf 1105927)) (node (lf 792726454291169416) (lf 15704342533) (lf 792726454291169416) (lf 792726454291169416)) (lf 11806208975238511067168) (lf 122610379350171)) (node (node (lf 14161207443) (lf 141304358904033) (lf 14161207443) (lf 14161207443)) (node (lf 1450033) (lf 14630920282) (lf 1450033) (lf 1450033)) (lf 56630687948871) (lf 140202833862871)) (node (node (lf 102815008792731) (lf 3211559) (lf 102815008792731) (lf 102815008792731)) (node (lf 9076653869361651925142) (lf 116560715481146) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 6376005711) (lf 1612349146650951718)) (node (node (lf 1306066984232058915) (lf 3490145) (lf 1306066984232058915) (lf 1306066984232058915)) (node (lf 68723570810925) (lf 131956428636256) (lf 68723570810925) (lf 68723570810925)) (lf 972894631594852500) (lf 139104127590573))) (node (node (node (lf 368669) (lf 1024107) (lf 368669) (lf 368669)) (node (lf 129204361715875) (lf 12080701492) (lf 129204361715875) (lf 129204361715875)) (lf 7121298999747529801888) (lf 68725987057755)) (node (node (lf 14295474325) (lf 9482770506746634698944) (lf 14295474325) (lf 14295474325)) (node (lf 7084346957107568115856) (lf 17046839422) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 119310502125765) (lf 9371950412022486253726)) (node (node (lf 6241361941) (lf 3408183) (lf 6241361941) (lf 6241361941)) (node (lf 101717107974313) (lf 125357211287616) (lf 101717107974313) (lf 101717107974313)) (lf 8781650092566125297862) (lf 6778593321)) (node (node (lf 55528894308389) (lf 3375481) (lf 55528894308389) (lf 55528894308389)) (node (lf 139100905971885) (lf 136355146301546) (lf 139100905971885) (lf 139100905971885)) (lf 122609976631447) (lf 61030076833839))) (node (node (node (lf 385055) (lf 140754468831452) (lf 385055) (lf 385055)) (node (lf 11611234469) (lf 15033491552) (lf 11611234469) (lf 11611234469)) (lf 15235342531) (lf 139103053766813)) (node (node (lf 118209782145171) (lf 3260681) (lf 118209782145171) (lf 118209782145171)) (node (lf 1387141674337476644) (lf 139649252048936) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 129206509478091) (lf 123710025113761)) (node (node (lf 4228128799) (lf 3195205) (lf 4228128799) (lf 4228128799)) (node (lf 136902151184553) (lf 138551887888456) (lf 136902151184553) (lf 136902151184553)) (lf 132506252353741) (lf 129207851638955)) (node (node (lf 8412526040113556504708) (lf 3539325) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 69823350956079) (lf 66526963769431) (lf 1144046262788145326)))) (node (node (node (node (lf 1597587) (lf 1153054011597390000) (lf 1597587) (lf 1597587)) (node (lf 26940786663461) (lf 12483338298) (lf 26940786663461) (lf 26940786663461)) (lf 9371810785588751548590) (lf 14564368585)) (node (node (lf 1450129) (lf 1153061708850118878) (lf 1450129) (lf 1450129)) (node (lf 91277957943850287122169894) (lf 12215001142) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 125908377215173) (lf 69825498701911)) (node (node (lf 14563942537) (lf 3277079) (lf 14563942537) (lf 14563942537)) (node (lf 1396149973103861798) (lf 117659958689846) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 13758980293) (lf 1876069)) (node (node (lf 10805829789) (lf 3359063) (lf 10805829789) (lf 10805829789)) (node (lf 846779546229620890) (lf 139652339056726) (lf 846779546229620890) (lf 846779546229620890)) (lf 1531274456747122708) (lf 132507057873069))) (node (node (node (lf 581639) (lf 206716306915384) (lf 581639) (lf 581639)) (node (lf 1400875) (lf 16643981317) (lf 1400875) (lf 1400875)) (lf 106115691421857) (lf 122610245066955)) (node (node (lf 1220629) (lf 141304224751841) (lf 1220629) (lf 1220629)) (node (lf 62126769446953) (lf 15302008932) (lf 62126769446953) (lf 62126769446953)) (lf 118210990497987) (lf 122610245099727)) (node (node (lf 120409073885339) (lf 3195179) (lf 120409073885339) (lf 120409073885339)) (node (lf 1515577) (lf 125356808634426) (lf 1515577) (lf 1515577)) (lf 7449731143) (lf 6913040425)) (node (node (lf 15235063971) (lf 3424615) (lf 15235063971) (lf 15235063971)) (node (lf 106115557187741) (lf 15301656676) (lf 106115557187741) (lf 106115557187741)) (lf 48934106488855) (lf 9298240007367613317292))) (node (node (node (lf 1417361) (lf 1040475) (lf 1417361) (lf 1417361)) (node (lf 1053937981860438178) (lf 12483354682) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 9445602264933327044768) (lf 68725987057749)) (node (node (lf 1237015) (lf 3187075) (lf 1237015) (lf 1237015)) (node (lf 12282405043) (lf 105564391079976) (lf 12282405043) (lf 12282405043)) (lf 972891882211819716) (lf 53332689952801)) (node (node (lf 12684861595) (lf 3522871) (lf 12684861595) (lf 12684861595)) (node (lf 12953526455) (lf 136352327729216) (lf 12953526455) (lf 12953526455)) (lf 62128917192783) (lf 8120770601)) (node (node (lf 99517145063587) (lf 3473785) (lf 99517145063587) (lf 99517145063587)) (node (lf 9298023808194401697948) (lf 138554572243056) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 135804116066455) (lf 110621361578709332567638062))) (node (node (node (lf 1433745) (lf 139104060407996) (lf 1433745) (lf 1433745)) (node (lf 12685025453) (lf 1106022) (lf 12685025453) (lf 12685025453)) (lf 1613893) (lf 139103322218701)) (node (node (lf 10134659209) (lf 3260685) (lf 10134659209) (lf 10134659209)) (node (lf 103916265447603) (lf 109963242962996) (lf 103916265447603) (lf 103916265447603)) (lf 120410416439491) (lf 141302345474257)) (node (node (lf 6375858207) (lf 3227975) (lf 6375858207) (lf 6375858207)) (node (lf 1531963) (lf 123159530176596) (lf 1531963) (lf 1531963)) (lf 8855446076609906966672) (lf 1062978719843958954)) (node (node (lf 56627600613411) (lf 3441023) (lf 56627600613411) (lf 56627600613411)) (lf 106115691405487) (lf 66526426865737) (lf 62129856946225)))) (node (node (node (node (lf 73733) (lf 1859795) (lf 73733) (lf 73733)) (node (lf 89462576903014139050622984) (lf 14362386518) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 9371806279240076607646) (lf 16711950553)) (node (node (lf 1812127763) (lf 1148553160883421374) (lf 1812127763) (lf 1812127763)) (node (lf 16040468655) (lf 12886089792) (lf 16040468655) (lf 16040468655)) (lf 8412670172895966150788) (lf 69825364451415)) (node (node (lf 972878685320429716) (lf 3178785) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 101717107957911) (lf 12214648886) (lf 101717107957911) (lf 101717107957911)) (lf 14832771277) (lf 129757741859012)) (node (node (lf 12953329821) (lf 3490135) (lf 12953329821) (lf 12953329821)) (node (lf 35738222026797) (lf 128657491050586) (lf 35738222026797) (lf 35738222026797)) (lf 121510599237843) (lf 139104127639757))) (node (node (node (lf 1630343) (lf 141303956054201) (lf 1630343) (lf 1630343)) (node (lf 10994736881380318609451) (lf 17046683653) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 141300197744817) (lf 999920078253867210)) (node (node (lf 10182981046450943836164) (lf 141304224555201) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 132503030849709) (lf 15704662122) (lf 132503030849709) (lf 132503030849709)) (lf 963883583378350214) (lf 140202699612319)) (node (node (lf 120409073868947) (lf 3309873) (lf 120409073868947) (lf 120409073868947)) (node (lf 35737953558569) (lf 136351925076026) (lf 35737953558569) (lf 35737953558569)) (lf 14966989007) (lf 8121016393)) (node (node (lf 12013887651) (lf 3195245) (lf 12013887651) (lf 12013887651)) (node (lf 139100906021045) (lf 138553766936676) (lf 139100906021045) (lf 139100906021045)) (lf 1540279456911376406) (lf 62129856929871))) (node (node (node (lf 1679493) (lf 745531) (lf 1679493) (lf 1679493)) (node (lf 4094009387) (lf 13422878792) (lf 4094009387) (lf 4094009387)) (lf 5033730115) (lf 123709890978005)) (node (node (lf 10256777031044682629126) (lf 3326211) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12550856883) (lf 119858042454056) (lf 12550856883) (lf 12550856883)) (lf 972891882211819656) (lf 12986944728738600517664)) (node (node (lf 14832378013) (lf 3375425) (lf 14832378013) (lf 14832378013)) (node (lf 16711622839) (lf 117661166649416) (lf 16711622839) (lf 16711622839)) (lf 101553901283135817486237712) (lf 13355938164705535279146)) (node (node (lf 125906229436579) (lf 3195259) (lf 125906229436579) (lf 125906229436579)) (node (lf 1564735) (lf 139654889193596) (lf 1564735) (lf 1564735)) (lf 9076770979996205891734) (lf 140203907735759))) (node (node (node (lf 1695879) (lf 8523735103) (lf 1695879) (lf 1695879)) (node (lf 15906349229) (lf 16107233392) (lf 15906349229) (lf 15906349229)) (lf 46734412161093) (lf 9298167940976811344076)) (node (node (lf 12416458903) (lf 3244303) (lf 12416458903) (lf 12416458903)) (node (lf 99517816152213) (lf 123157382692916) (lf 99517816152213) (lf 99517816152213)) (lf 981897982156300482) (lf 9445746397716005191888)) (node (node (lf 14966595743) (lf 3162443) (lf 14966595743) (lf 14966595743)) (node (lf 105016045559963) (lf 131955623329876) (lf 105016045559963) (lf 105016045559963)) (lf 14698586323) (lf 68727060930667)) (node (node (lf 56628540137507) (lf 1105925) (lf 56628540137507) (lf 56628540137507)) (lf 106115691372703) (lf 136903762043093) (lf 141303419363565))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x30e62de8597186331bc4cb4c1f944a29bc62a825311fa315c5cc88511766215c5da8c39186123f662a825104962acc5378a25183e23f45da884d10ae2ecc5cc813d027e04dc0438c4f186e019c3b8866d0a9a18fa47ecc1f18aa09441258ab314de28946228bb310a22e6409e813f026e31dc47e8c4f00ce18fc639c5270ee1311661c8c7310ee21cc3cc8793188931ce62a8c1f071a30e45598a2502b230dc639876b10e2220c4124c7398aa2acc5128159071630dc6398baf0ee21c2c631cba90e622eaa60fcc7b18aa30e460f86471732215c5da88511766318c63e879910ce1e4c44b882717d531f661c8c1f0c8e2e6442b8bb510a231845d94c7b98aa30e460f86471732215c5da8851176630c63b187d9175e2eac43888a11861318e6318393103a21dc3b1889e98c70e1c439888710ee1d944124c1f9872315412882530496318c5cc885710a22ed45d98c7d18fe31ec60f888d10e5307e62a824b04a609446318b9910a22ecc61c8857176a31f463f87710f262ebc3cc8ba918ce228460f4c7f8ec622244384c7d90421d94438888d072531ee3b8886718ce0e1c449882498cf0e4c40e889898c72acc5378a250c8a31dc5da884d1766318c3378066987331541288253156629bc512838518ce2ed461c8bb310a22e6462b864718ef1afc35e80869873319c5da8c5506fa0e041258ab3144a0f0c6348067187231da63cc8e312860bc263bcc73175e2eac61888271142209463ac76b113131ce45187d918e32264625c8190ee130e640f87710fb22ebc5d58c3910de148c6254c6f91da262a625c7310e3e2ea261cc8a11871074600381d11895319e62a838504a6092c5598a6f144a213442b8bb317320f0c0338c638cda191462bc58d0b16006a62acab3144a315462b881f10420e5c6318c67176a213442b8bb317320f0c1e0864518db19b40334c6798c6315462b8821072e0e6440f8ab314de2894207840d11fa021c3ba8c69176621445cc86bd0c8d318e62a8c5710420e5c1cc8ab314de289462c8bb5081e103404384ef09f6318a62bcc55156629bc5128c57176a31b447e877918de0e5c1ca82e505ce319c00d4c6f94de2acc62b8bb518da23f43bc877318aa28946348c65176621445cc84fb010e103462d839898db315c5da8c55156629bc512840f072a0e6441182e505ce006c632877718d22ecc4288b990d7e191a634c3c3186d31965598a2509fa13cc631cb9910a22ecc1e183c100cd315e62a8ab314de2894426885717662e6462b84fd18b20e5c62dc2e505ce006a62cc84d17660f0c62d4c578eee30dc1e1866f072e208c3224c55956629bc5128c5702ae315409e813f189e317447e8bb5109a316c5d98c3718b131763b9877904fe146c0334c5598ae055c5598a25173231744288c5498af2acc5128c57027e04cc5cc885710a22ed45d98c3718c330ec4384c57956629bc5128c4f18c204f409b8c5700360b941c88c630ee61de461b84fb1766021c4268c6498c331a40a18159173221445d98c61176221dc3c98799187f30fc5d74c69973221445d98857176a31845d88a2514de313c559812f186e1dcc3ec8c1098c328945378c4f18da207417283890036315c5cc8c6910ae21440c28bb518c22eca62bcab314de289409e813718a213f461b87791766213462b4c6d944a29bc6278ab30722060c63187730ef2146c633801b18d204dc27d8067010e09f4635c2a7038531a65cc814310ae21440ac8bb5176622844394c67956629bc27e84f91732021c42b8c65881a2ed2631c183156629bc51282ab010e1f8c2a38bb518b2213442b8bb3173204dc61b4c5d973221445d98857176a31645598a6f144a0dfc0ab83c100ce13cc28c84ef18ba04e40c2801b0e261dcc3ec8baf17561ce45d8882718c3228444d4c5f83e607140e14c5d973221445d98857176a2acc53780870fca1dcc385886f1146311262dcab3144a213442b8bb317320f0427a806698b32acc5378a250eee1dd43888713003604fc09c8b9910ae315e5da88fd8fca1f8c04348f391fa236e02988db11e5315661b8bb298a723540034c518e2213f43bb4c4f8e221c4c00d4c4d800e312e02988d513ba23c2624c9cf188f27cc4a64c41988223ea622c8a117d5310e42a8c3d176931064ee8984987f1d145d44c3d90e630ee45188a1175e30e66048bb0986f1e843cf8066986b13ec35e863e98670b641d9839298631ce45d84c1398262ec2617c4b5185b13dc23a4c2b8e662ea2614c1ff0402309e003807311b2278447e4c2591fa01ca611c0b70169308647289ea983f1d145d84c1d88d211943b84c1b906e1ce41a08b5498330d6c0914c178b0e162400d4c1581d6177a609c8a5114630466048bae981f032c2d74c0d83ae0c2a605c0d10b5d302639c8baa980f2d44602c73916a9300e1a0883698031ce458f4bff96061ce45834bf197e22fba5fbc34716212fc65f88bf703ca2ff65888bfb86962b4a5fccb7b0e722dfa5fbcbf106860d040f28ad697eb17945f185ab092e2fce5f98b890bf22d7a5f9c5ef0be22d8a5f8c337060e2fbe5f68b11068e2bc25f6c33d06822bd25f5cbe717d32ef45e3873117a92f9e5f38bb70e722eea5f3c7330e8a2f125f2cb8b0bde2ea25f1cbe317ca2dcc2f78b7697cb17d42f58b8897c72e045c985e717612f860a0800900cd) (ReplayFast.packedGroup 6 0x102c1c94d3190562102697ccb5135134b615380869a5723944d64d2986a62112693c94312c134961b28844928727a44a14d238d4a1772673c82919cd34863d58066850b20a41424d1f892e1c8a68ec7cd0e5d346e24985aa92bf25344f9895e9a3323944e9491993ba246268bc39b085534564e989d512c5344e41488409a23062c20e491b93c2246a687c2df07720e4a686c615108d342e16684569a130efc1c94d0785be0cba682c1e50e41340e24c8066926b20ac16b8353065d239e47389349a031adc27d864699ff1ebc0334cfd91d6265267dc36f108533e633d886e99ef274467ac9e913cd33ce65a894099e30d4c4234cef804a00842cc4ced915a210a675c365108533a62be85de99cf18244204ce5988e2502671c3fb1865338616b834d065d337e30185710e0d337635d85e299ab15fc66a4cdb99960bba66cc8ed139e20da66bc4fd0c8d335632f8640929723ac4a54cd386de33461668232999333244c64ccf8f46205a666c2f31997250c664c8e313a220da663c3cb00cd331647489929987264c660c9b1129132fe4f4898c997b0da44234cbb8a4e1a1265cc361196f07941164cb593e627c2659c6b90bc532c63088840995f0b8c170801a926327344984cad914e21ba655c02300420bca654c49709c1329e3cc8870994b18544204ca3933627544fb4ca186ca327e461884292ef27344bb4c9d8afa17f42ef4c819902250a64dc3c908b1326616b882b06a60cc264bc8c11081324e45383c910e126d64f989b4991f148c0334c8d82ca1a1428c85270eed31de41388ab0c3e211262cc519192d0a162be85ff0bb908f6142823c9887117c28384e7090a25fc4ee896c987f1c8c39085250f4e019a61ec7230e42149424d4c138a96304a61dc2530ef1304e15580869107209c454889690eb21d45d6884f176621545da8c59187a30ec4418c5910ea2eb442a8bb5109e2ecc42d8b99156629bc51283c30782019c60986410c86206c2768c8f113d304e43a8bad109e2ecc61d888310aa2ed41bf889f113a209c6094c3b90ea2eb442d8b99187604dc42a8bb514de2acc63b840d110631644278bb3144a310c1e08067191a226443788270f521eb461f8bb099171c346494c61849a0e6261dc875175a213c5d98855176a2894559885b173231644418a6f18ee103461d8c67113221bc1e183c11036019c62bc51b0c89220e43a8bad10aa2ed45378ab310b62e644418c7717561f845d7884f176631644448873078628941e0806710de1eb462b488398b221d45d68855176a213c5d9885b17322acc53788831116323c2a3864306fe21ca441cc5910ea2eb442a8bb5109e2ecc42d8b99156628946458c430786019c630881b110618fc64bc51b10dd325641183830c81318643a8bad10aa2ed44278c611765324e387801a991721d45d6884f17660f04621cc5910ea2eb44278c431765316643a8bad10aa2ed44278bb310b62e645598a6f144a19b433780670782316440e8c8b191e324c646889a992731dc3178c9184860e52647c40f081a021a646c875175a213c5d9885518762ed2645cc5905ce29bc51282e50036208c40e8875175a216c5cc884f176621545da86bd09ee191c1c48c619876226a62cc875175a213c5d9885b173219b45598a250cde019c1e08855176a31641c8827318c132262ca84a308ee11d262cc875175a213c5d9885b173219b45598a250cde019c1e08855176a29bc207840d010e31dc62c8827110e21c43d787ab17d5321e3878824990b1f7c451889698b3213c5d9885b173219b45598a250cde019c42a8bb51876225c3ef8bab18b22eba640c9e913a1316643887af18af1cc45d44c5581b6036461449b9939626e260bc1c50e4923f663e859490eb31645bb8c57176a315447e8c1710ea2e2263ec4770e3d305e3b6876f04a2094c5598a6f144a20b460b8c65010e150c27c85450bc6006c056882498cb20b420786c3113d316663e8bb311fa31541258ab3144a316428c867d00cd316663e8bb318aa23f43b3825304962acc5378a2510ee31941e1801b00ce160c28b80c50b61315e63e8bb311fa3154128825304962acc5378a2510ae31645cc84fd09f613d462b801b010e019c09f82e70cde31fa43ac5910b6a31f45d98c5511fa1d9c128825304962acc5378a2519020e6c6328381070a0ee41e183bf00362d340338aff0a3213bc04388751036209c417886f17622f8c5d58b1b11460d1c60d89d111c6250c17880b71907038405a48759566315447e824b144a31f45d98c810786019c28c8c3b10e9320663e8bb318aa23f43b3887718fa2ecc62a88fd0eda1d9c128824b156629bc512851900ce05646408c83081e021c2a28c3b112d320e62a88fd0ece31f45d9824b1566289428c806702b232043b68c3b113131f647e8c5504a2094c1258ab314de28944268851176a2e6427e84fb09ea315c00d808700ce31f409f82e7081e05941c94c81903a21c4443839298ff0e4c0c5864098fb23f462a825104a62acc5378a25109a21445da8b9909fa31dc00d8c63827e190260fc3f9072521d662a88fd0eda1d9c1288c1f176621d41be8c5911322ed260fcab314de21344288bb5173231dc44b48fd98aa094c5378a2511fa207c62b8b9910a22ecc60f87710f321e4c6318bae98f71d1c5b14c6f98562eaa622c1fb062d)) (q (ReplayFast.packedGroup 6 0x1645048e229c13228439b88431bc70dcc5474cfd953e2a9c5558ab30bce025c04988350c4623a46c8883715260cdc1a58e4491d3179c04c8093139e274447688e3132e26342dd8de30b291b965538aab0d16192404c80930dca23a467e8ac70bd6393441b89cf13a223b44718997131a16ec2ca84a308ee13647048aa29c9b025404983370245392640b87a31bcd3916547823515760794721c733156d39065538aab19fa2b1c2f588e90c9202540498123023a0cdc05b8cc89a5734ac4e94cfd812623a404a8cfd024534a61d9841e99fb23a45558aa70c92026404a809300f2291c02a8a09066e34a4374836b023a0d7c1b98371016e035454b8a8f153e005c42088271576130456781fb09be0fb455183170bd2255c67e85969adb35b42cb4d2980f201d402c80550d9a1a2461cc82711422102474caa70d16192403c807500b201546948ab30d9a1a2461c8ac7114223a261ccaab0bce035c04c8095012630e42de80b7132e390c4768a931316273c2ca8d9108ee2a7c092836d1c8134a606b8aa715561a2c3248099012634a456385eb0b7a265c476898b0b2a11dc2708dde9a532a9c324868b0dd223a669480950126015450488e901c60d7c06a812491d3035c5538aab013202540498075148e2a5c07980a3024a0cdc1b98a8f1c0e2554474899f0b7a170c2f484a31c8934a604a80931a52390c563836b0249390e06b8aab0132025404985eb0b7a265c476898b0b2a11dc09283671c832a3c3ab84e1154534a606b8aab00ea291c05b80a301e634a456385eb187134a64158d288c572a9c555868b0c92026404a809300f201d4523805900aa282431586870d9e1a0472088a50dca392406b80af01e6006c236846709b22a8c2f48e4306a2049405b8c389c8702540498e43024a0d6c1af8a8f0eae2b1a725cd6b139d392640d8e49013202540498a47141204740548e43003635f41b3846d08ce2b1c54784d90eae2a8a724c0950126048a664ccc90b2d391e03a80550166050a722c4df1545390e02a8a0901520352720c019002a18ac02c80550d021abc2c74e3f9ba61dc271ec47309fd38ee422843300ee01d41df8d29082938e624085949c6f1a3436e4e358b1a0502719c39b10ed38c67108ac29c5f0da44214e2d8cc621ca715c5010c8d38a64518870996720b46594e27914621ba4b3c8b5102d23ae47589669c4b14043224e23893e130426d4e218e622aea70fc6151c31387604b809500ee01d442184571056209c20f4e1b86a60b5c1834e1995461cd455d4e1788aa0ee454d4e15869a1162709c337106d384610b84289c1f0f8418c4e0d812a024c03a8a4701a20c2c08d82dd05ae03ca705c2db05ba006a704c4a91575381e18d8e0583f62aea6fccdf91575380e003892f11b3278446c4e01832623ce47980729bff099c13084309bfb06441f5842e9bf70da411a4dd7812e02541a3833d1bae2a7a6fcc7330e6a2b1c6fbc621154537d61ce842a9be70d1c1ce82ee9be3192c2ca48f191e2014a6f2cde5158d37be04b8095066e0cf422783f5152d37b64088ac29bd70fec22a4de99bb22b1a6f3cab71bcb1ccc55d4de3894611dc26d4de18c3a377e6ec8aa298a7235c6294ddd9576376e25485ba9baf375c54b4dd98e7e2aea6ebc40108ad375626d8aa29a0316146804dd3904a11c46e2863110dd25fe4ee897e87af119428b849e87ab0f5c03083d49ba315fc3204cf9917a373c66387a919f1373e43988710cfa34ea69ec56f1a79331e1e68cc69b9b148428e871e9b970d541964dc79b8e372633b87ad10dd371e67f886f10e219e46634dc598b213fa6e1c897113610146094dc18e7a2f1a6dfc52700ce19e43da4dbd8a46126a6ddc523093d369e6d38dbb15b21d245b24dbb8eaa1d1c5714db997161cc45c64db79b6e2ba456c873b15c936de6db87550e862f126dbcb6b0e7a2d9a6dac05700b202643da88169b4f369c5dd4dad9b521eb43d78dac9b67286c6d8c743145936be6d487ab0f5236b663680671b570f344394da990de21c41e58c6c9b4f2dac3a78ae89b4b36945b3874f15c9369639a873715b1368e2c286470c7e178c055866f028136862ee84d10bc531b63378c6c9b3f1f7c2b388149b3b100444d4d9b86da06940914d998c3a1c1a6cbc3c9061133a63008ce89a43057c2938d209b2b0b342284d9389161c8a6c8c347106d363e40b829f1019363616382349b17075c6c4c2050461361e10383309b0b208c197497d939625f26c1c28b085d360665f89d09aff09ec0334d7d86d621126bdc36b108535e665f859c9aef23b44cb85ba9aeb1f644414d73905218344204d718ef61ff26b1c8291ac5328e65185ba9adf27544cd4d6d986216ea6b5c9f3132d35a61b5884a9acf09ec1854d6590520dac6b1c60d108d358640c8d049abf15c46544d5d8e162092666c023004233326adc1e51ab31c2c3c887209aaf0b641d98306920b0d84166844e91c301cc47089048ff31fe43704d3786b234da6aac8210ee533c64158cf09a4716146914d53931a27a44d54d519052211a6a7c463097935361df88769a9704fc1cc4d498f4a019a6a3c3c910e524ce4ea89329a8b0d744234d438d3622026a0c4970e3d34fe3d488169a7b1e9440b4d3b8f52348269cc82f08023382610cc21128934de41588429a6b0fd46834d3385be) (ReplayFast.packedGroup 6 0x1ccc11a81e5156d1ba603c8077148e282445489350fd61dac62780ab073118ae3158e9d158e3a9c4f28a971d4633f474e8ac7104e3a2403a805900ae01541ee8e0d153634cc16f840b0c5e050c7238685002a1ba403b8057104a0e4463a82569c1b3a244298aca97cf0d7c42349e59d462a7c3158e9d158e38345618e89159633f45f38aab0d16192404a809300f201d402b80551d4a1ba4446888915661b1c2bf862d0c5e27942f285ed15463a9c54983dd07560ce474c89eb11ca251417782f1016e16bc092849706e62adc0e78a8e93cb2794753c09501260dac30c8e8093cb2a7c5658099012a024c02b805515260f741d583391d3227944f389eb11da238c47289971356251436e82f10aba02dc551861509be047425180d70b813a9667e8e9d158e209c747862a9d4733f47448acb1d460fec74d4ea399fa3a7456388ad012e02541b884569d431dec3904e9f915a025c04a840106b2115a74ece0d1d2b39845614e0d9d122b2c67e8be7155618ac345864900f201dc03a8a4700ae282474a86e9110a223444488a911622acc3638ac7153e17bc2bf862d0c5e383454b8341106e273c4e888ed11c6265c4f38e9d01a2214c54d82d9073220940e08257189e16f406b80b49d3b2b2c54f805700aa2a4c1ee83ab1d33219442788530ef62afc54d877110420e4a706c68b1d1233f474a88a9158e22c43748ab317ce01d403c86c70c5e18ac2bf8889111a22147068acb00ae01541a88e9c9c1b2b2c54f8aab0bde015c02a8e0d139e23b44cb8e991d3b0f746998e9b90a62a6a74cc2d7065e3a5e06b85bc9c1b2aac2f78099012e291c02c8057141220dc6c8881106962a4c54782d71c1a0cbc41281e501c6313c3da4e9599fa3a2404c8097102a1f645658e93909e2afa748c8271d1f18644204e8d9ad626a2745c35708ad3a265f3862b00f201d433486730d8d32264148c889d0f0b641c94e8595963a0e4268ace9d0303440924be797ce33f65678cfd0dc939fe3a98a8e9cfb33d44d54e7b812a024c0758e7786be048a67ec62b00f201d433486730d952f9e31586af19fa2b0c02a80590d721a1473b8ac70ea22a8c3578cfd0c56015402c86b90d0a39dc5638099012617f4270849717cd39de41688a119113996065830c99fb015402c86af0d721a1404c80971146205c02a80590d5e1ae434287a3156e379402a80590d5e1ae434288a30c5620b4644c5ff1081235672a88248c57016402a862b11aa1abc35c868091ab23543158aa70d16016402a8acf19fa2acc340862f1cca2b0c73b8c889c2f025c04a888107be216470b4e798ed60e6273bc7930132025c0498df90f72205c55d886b116a22f45638a9f0bea39cc4f888ed139e20dc3998741066e0d1c55b8a8f152639d60f282349ce7220442c83df07da2a6c54b82df072537e604c8097102a219c4084c898132025c7398ac7116a32244148df9108139ce6f38099012e01e403b8e718f4639be3f888109ccb016402a8cfd0d0218b43158585156623543248e649cdb39845634e6b8e7a2a3a734c855157d399656787f3154e1a2c03c807710aa2afc7308ac71cca2a8c2f98e5d1356238c4c6859509022adc3cc870b1ccf1fbc3b84e65959e216454d8855157e2aec30488290132024c26f8a47141212dc62d88250e16398e3988ab69cc31ce455d4e5f905218244234e5d8be6395e2ae86dc9c83344c5634dd793ee25464ea8950936f27544db4cfd959e18ac3528857155d333e3a08a8e9913333c55b48e981d60d5c09148d781d6048a46ac62b00b2015434486a50d0d18ae03c80750c562b3c36686cf0cc61b964268aca8c57016402a862b0d121aa4343462b8c562a9c555868b0c9201e403a8a4714121b9455986c71c82179c316862f19fa206440e8827110a20bc4498ac70c462a5c47488d7139e274464488ed11c6265c4c685bd0b2e035c05b88d5016a06a400d48d7812e0254709845718062a7a46ac2eb0bce290c50289cf13a2274c47688e311ca265c4c689ad0b7a16ec2ca8597013a117400388d511ae242405e81490dbd23a656388e9152d33f603a80790dca1b1c3168aa715562acc2f38e410c561a2c3248a47141233f44108e57158e188c72e8dd705ae0b7400d80f3191220dc16b8a97012e025404983370682046c54f82fd114e11626ebcac71042179c3458649148e28245498e5f152e0b8c00d8c891b2220dc54f8337114e375a644c9cf13a223b44718997131a32242dd4e5f958e23a6549833d0bce1a2c32488e89cbb1b947208aa7158e188c5558ab30bce1a2c32482db05c22a4c54b833d11d323a441b4e578c92228472b8e5b9142210a72bc821154e2aac55985e70c4235ec1b98aa3151e393472b8ab70e421e8c3aa8ac29caf394455d4e4d80ae28240da81e899fb18ac412807500f21b94363862f1c821a2c3248097012a291c5048cfd114e3934386870f0e16006c55f8e5708ae0fec72cc85d1535395e08981070169393655d8aa715561b9455985e70d1619247264e55802a005c38a4cfd904a33f456388a1154e2aac55985e7148e282455d8e530e1a1c3c00d8621154612a42dd899711da262c2cb80b7016a041c4214e5395762a9c55585e71c9b2adc7288e4d1545394625484811c9f16ec61885949c9b02640498e231c8b11bc23484da9c4702640498079148e))) (q (q (ReplayFast.packedGroup 6 0x2534563882911da21024c6c98d10493b3e215895f06313a163b786469bf318ac4a68ac71596026404a805500b21a2438388ab1d052636627846f1c552536555894d1319326e559865f154d274e07585dc931b3b64742494d95563b645678e61158633f403b80750cc619a45598aa70bea37e440c881d10622aec54b8c9b106e27444e989cf13d227544f9898d13ee25347678a9f083a0fb442a8abf0f263b24435831919fa192476f87b90ee218d41c98ee190b22a6a76fca43011228245238a051102216434e869b0b2e0c5c54d809d07260e44614813f04a6116c00d4ecf917a3b2264dc097012a326a6fccaab1d9e37e264dc33706820cf454f8a93117a326a6fccdf9152d255e4b489569bf33b647308ac3157633f43318ab30cd22a9c2fa807700f219246fc87f10f263b2445e8a9f068220dc4e889e9131a16543998477156e3b76385871e9ba720943b8877309fa06fc6e94ecf99fa2aac2c2862b1dba178c2ee8cfd0b0a18ac52380790c1612f4237846b104a3b3c3234edd81d62aaa76cce6115863a2476c8e61158618ac04c8095115e1c1c3018dde9db3015402c8ed90d113b6e00b80ab1c553b6655d8ddd8e661cfc55b8aa30bfa377276bc83511c53b564108a09148e216442a8a9b157e313c09f86470ede0e62374c62b0dd2226a769c1e504553b4603a805501620502657ca09148e32ba767c07500aa0b7c17181409d9b0b5c4124ecb9412291c70588249c0b0db42274de79c0a2a3a67eccfd1bcd3b1e04c8093148e01e426f84e109121302761c2e91049391e04c80970f721f344098793157d33f67238ec719fa2b3c75ac827108133f667e8ec3158621ec7638eb51d93026404b881700ee01e43c987f11bf1378e19b8429056e378a72bc5ed1cad3b1e75a88b5158633f4761ce21156d3ad631580991c8e025402a80590d0a1c1c67e8eb51bcf379c5634eb5956e23047184de799fa379a6eec73f1bb939b616c8d5c99fb2abc67e8851159537766548aa299fb33f475a8ddd1cd93aee1928824995302640498ca89393272c4e44ddd9d76259c5618e47155e18ac02a80590c92210443388b70d0237747618aba9bbb210445b8ab312ce02640498a4700f21c7c270881f0e1a2a8c25e85d9155617b46ee4ebb92ce2b0c723862b01320254049805500b22aec76387070d023b0c2708eba9d8f2aec40c89671586015402c8867116e1c7c3408ec3892e3aee39d8aa29c77119438f4cfd9c8e18ac03b80791d763b147618ac71d6233f421987ee9ba7316c12a443380ae015403c88a1104e21c4422889b086638ec1e9837d06f6374c3bb4eb180ee01e47584ec580ee01e475c4ec39d862aea6c0cd810b293b0e75d8eac9d833a342dd4ebf905a176275ec2dd10493aee723862b0132025402a80590f463aec3858abb12ce2b1c75f8ebd0d013afe45d870692cf1e8c04c809712cd3af639f871f092e2a8a75dc7a30132025c03b80790fe2228c40b4cc18afa17624c9c99319820bc275cc70b0fd53ade23b85949d6b37e45614ea9905a225a723cea9158e187c7234eb3812e02541b28c9a9d631e643f54eaf802a00642c74ea99c8e1bd402a80591d521a1c724cabb1c923ab639c8ac29d570c6462a831691ff23fc0394ea99c8e183c6ef4ea781ae046a723c05500b21a0430b86191c8d37763468ac30aba1b744d689d513363772752c61515461cec55d4ea38f4638a2744c8a31c93026404b8e489a5f34bc36f4e479bd22a8a66cc8a71b39265e4cb834119b126be4d889ae91db016402a88ed18ea1a12476cc7515961ba4443862b148e016402a8a090d1215fc476882518b60e2432384fd1d25322e41b8ac691db015402c868915661ba42058a9707f62a7c44583df0c5602640498c8b11062b1c1a088ed106e17942fc8aa309c22aec24b8e4291db2b2c54f834100aa01643448e93139e23b44a688210afe18ac523805700aa2824627813f0c8e1dbc1cb83dd0196391c05a4c8b9042015402c86890afe18ac523805714122b0c46988e5189e04fc323876f072e3a9c1ee48e58afe18ac03c805911ca279e00b813f1c5523965238a0915761cc46458ab68dd318ac03c807700b2015437489e7114222a441388ad1156227c54f86850d121fac2bf8acb0c561924523805900ae2824744839110420b7c62d82d9152e383454983390ef61edc1d5849110ca27ac47289451d3b0bbc74cc1c50e453a265238a090ed61d8c4128e0d18b5279e374862b00b2015456389e7114622bc56586851d261f6444f8819103a0e4c55d86350ee21e447214cf799ee2192723c0d70631383641184fd18a20e343234cfd80f201dc3f546e98c5601e403b8a4700b2015c02a8a0910d61ba440e882318b60b641c1889f07ba22c445986850c8e13f43f546e990d6015c02a86e907ba22c445689e68dd31ba463ac8ab115e279e74a8ac691c71c2c5f546e990d618ac03c805900aa1a24342857f0dd222a4413889f104a238c00b813f0c8e0e643b6850091c701e403b8a471412313c3f546e98dd22a5c4358ab307662a7c565839b158e238c46949e5905a1772471c3410c56192404c809713ca227c4168aab0bde20dc4e888e313ce21943bd881093cb1f6474946e980aa016443586890d0a15fc315882f113e20943748ac706a22aec04b809300ee291c19681bd041a) (ReplayFast.packedGroup 6 0x3dbe27d87709ebf3dbc1668b7b1ebe3c1c5318aa707ee0fe40438a1d1ef63dc45bc8f7711aa0edc7bec19f08b13dee7af88429ef3153429f88149eef203c2a088169edf3d5c67d8f5f9e0e0fec5c28f6f17023d7c5fc4f75808a137a7b9c5850bb13dc63998b809edf2dec783843b11862dfc4238f6d8c423dae39d8b5c9e0f3c1c5ae8b7b154e287439d873f0e6a2dfc5c08b79059a0dbc461884308a220641db83b500ce23546e688169ec3346441b4f0f808a0492783caa7143a2dec7838f61076e0ed40338f6b17022fe439982cd0ada3c3c5bc4f619e0e3d845c08bf9059a3d927b0c36f1eda1142783cf0717023d845fc4f6d859a2fe45c08f6b86de3cda4eac7670c8925164ea8944937b27a44de4f6982a6114a7b3c82711313d8e7b18b5c9ecb0db42284f638e7e2dea7b0c8b1170a3d7e45e8f169ebb122c23a4f5b892a1c9a7acc79b0ee2145c38f4f5797f22e027aac185072534864388d2110e53d4e3ca879700cd3d46125839091f723ec0394f4f84e6095a7a6c82d0d5e226a7a5c72d062d3d2614a8293062d3d1e79287269e8b193c5ba4f43901e148440a4f4182fe115a79fc1a308a9236646c80069aab35541c84971939a25c2144c289050e0c5a79ec25107213cee4c3896f93c225ba79cc3b910e13cde310884a909318844244f35814a055406a4f33836607ba798c04502353cbe0dd81b907213cb6022862102453cae3108846988331040394f2984a60e422edc81b0bb53c9e1cd8f25838a0bba791c48b0e3d3c860e2822c9e3f12dc2ec4f1d8d72227a78dc58510493c6602282329e2f21345c14f158e622dfa789c0eb1a693c46463857110293c3e46a88169e1b12d424584dc9e17125438f4f0987320e440ab8c5c9a931e643b948d58f4e3522059c0b311a924ee03988fb12753c1e45c88ad1e0b2e0c781c84d17093c0603180610f6110662bf866910e6374420bc63f04fe055c62c806686671064040841686570ccc40e832a9dff19f433d80669dfb19dc33c80669df71a543708ef98a5a16ea77bc06300ca0f4a77ac5e70b293bce1ff80e7065d30f661e8ef1805a1c8a777c5210ae53bb619f84c787c20c5a262c4c7098a1b72775c1d90e413ba66d28bb71dcf2d943a18ae29a5b00f46964ee58fc2103444c4ee385861f8440a4ee1805200b42d74ec58826226a758c37310853a9613b83d29ce722a46b9498d931a2aea731c4130d86226a729ca83010d390e0c385e29c83209c4168b929c7f005c00c8ec288e3190432184710a01385e0ab864491f7277447d4e0b88ca14026fbc02902c234ea6f1c029005a16c262dc89f112e0fec46949a9894626a2627ce43158d27c603980dd1202271448b49a981ae16fa4c7c40b066910ce7528ac31576398c4c78ea50dd233f47208669154e198c55985e7157616d404c8093148e01e43248e0b154612a42198acf18b61a5c7604433931e3a94720862b00ee01e476487eb1d8a3ac4219499b8246049405180f2931f3904315899b1142209c44d898f153e0fec1b88e1c931f3a945618e4113362284413862b11360f7c55d89f1189e263c4ea8e6312c6209c450879910e20e6c4d44c4f99fa39043318ab30dd219243348aa70bce16543158abb1c823a9456189f108ee1cc455b87991db926a66f188429337192431586e91c8233f43318ab30cd22a9c75289f11586179c03b8a0900f2016456787ef0d2e26a4435886711722a7c627899b183a188424d4c4f95763a9456187c319fa39043318ab30dd21a5c5048a471ce6216431a8a9b0ee204fc62749a995763a945618acf0f8633f4720866315661ba434b86490cd22a9c6fb8a9f1352385a6fbc6e91c8233f43348aa70c92198c5598ea5159e26a477086e91576390467e86690c9218ac3318ab31d4a27c4567807900ee1fbc34b8ac30f8616d444083ed152e20ac16f8df71c7e1c2c7294df7959e2aec7528ac30f8633f4720866315661ba434b888107da2a5c41586490c5619a44f885b510da1e647398e530c6620924f8c07700f22afc3f58ec910aa2b3a4d4c9f113e626a462d8df69d93228441388969d4b390455d8967156e3a94704c8271c113a9672088b51d91390672086191d4a2b0c3728acf1dbf209c45488409db31ed47374ea59c821ba42da8ea515761cec7638aa29dab209c5674ea59d4a39063158099012a015402c86891c82187c3834e418dd22aec2da80990126291c03c86f511822b0c6ea8aa31cc6382e27084df091613026eac8e51575266e04c809313ee27c44ea89f3133626a42dd8e57094637526fcca09148e382a6f6c6151951374e4ea898e98b72b0c56786971cb9253616f88248dd32aac4a68ac70c1a1ba24c6c735156d239639d8ac28dd31ba44a68ac711ca22846898aaa91cb2aac4a68ac71cf618ac67e8aab129a2b1c374882900ee01d4472841d131a219c45a8acf1052161403b80571412291c03c8ed50fde374c734498d9556253472048e591722102374c6e9129a2b1c555805500b217fc30286888dd32b2c47286e91d3523b645688448dd333f44a68ac70c562aac41485850bb228245238c5b08d6191c1c486e91d05239667e894d158e18ac55588290b0a17746fc85d90132025c03b807500ae01545048a4700f201640728825131a313c2378141097a32a43da88ed0fe223946f648ed9556)) (q (ReplayFast.packedGroup 6 0x2fa7f9c37110953fc6577873717953fbe415861906be21127f6c6191fc93fae048808d0dc13fa67ef867d0cf630dc6638870955f2abc009800f00222602522c74d15c925ce15b8a44800f009400389729fcf18844204fe586e221127f1c35f10853f8642c885f174d3f7e4378873079a30da7eec91511fd3f6e0ca8fd991be24927ebc655090616527eacaeb177a1cdc5e34fd38e9a2b7a7e8cb7716ea1a345b94fcf9f9e0d2c1a38ad09f9f2b5c1a48af49f9b3f341a1834915e13f36568833d15a5295e1ce8a569f97216442b8b329f933f247e58b990d3e2e227e5c6910d2e2e1a7e4cbb5172e1a345d34fc7848a1dd27e2c6c10d86004a7e1c53f0a92137a7e0cfa308de177a7dfc2531e113ef62ad855711e53eee42789be9f7311943224fb7830a050a7dac8d500ce3ece24c87249f630a9415481c29f5f094c7a987729f5b3d4c3b84fab810a15147d4c779149609527d3c853109e2cea7d2c5490a8a11d27d1c03f0076177a2bcc53f0af13e862a484c09f3f21444278b9e96230f9c1f88b109f3b06140a0477f8efe2f343c18bba9de300ac7784f9b81021fba7ccc54d0fde3e5e04086cc9f2b00ac014830a8d931c4c16d88248d8b1b2404186c49f2701fc03d86cc9f23214c4268b429f1f160438888249f1b124c26c4f8b831203ca7c4c2db104a06dc1834f8186120c3c16d81ea8063024c018477f8efe1e145dc4f598012002c1744f33803206fc27f87789ca31c44389801a9b8f343c34285aa9a1f16bc0b185aa95170b742c1882494cf18ac3338a66950f03bc1974a8390a229fe4298b3294f709b43b94a7788ca12345354a63802a0b745314a7385d200ec01e832a94df00ac014830e94d71dc452587b6948f06cc5234a678c5a19ac525806694c7032c52fc30b061209ec0f54a5b8afe13f427a862d093a16aa52bc345039e0bba529c3e1067e10a2527c4fd08e9292e3b882730ef1291e13781e8948b0f8419f81fb062e28f64af8428944722fc6e34a038bd2394200dca35003527a650f89e893c728744f149e1943227824efca1313bd277651e89dc939b28944e649cb9472272a4e2ca41138926fe51889be9363286c4d849a7941e269a4d2ca2d1349268e51489a2933f282c4cf4983942e260a4c0ca23130127fe1fa8d0e810f28240434979941225e24b5ca0712d500e60138038805f2804017495d803a25724f9c02b1e65011e14c8f808063009c023401f811600c400f40879406021a009c013010d00460088086801f003c043401b94fe006a4f4ca670035278e531801a93c3296c00d49df94a6006a4eeca8700352736537801a93972a0c00d49c59516006a4dfca7b003526c652f801a934f293c00d49a594ee006a4d1ca730035267e525801a9307295c00d498194d6006a4bcca47003525ae522801a80fb01f400d407b80f6006a01fc03f003500f601e801a807300e400d402f805e006a4aec9ff003501fe03f801a807700ec00d405392ba014a003c95d000d01ce4d3807291ef271447b48df938a237a4b4c9c512f124f64e2893c91df271447748dd939a2372496c9cd125924564e68914921b2734486486193c221824acc9e1137d24e64f08980926f278449b490b93c2242a488c9dd122124064f48900925727a44d2492993d2256247cc9f311f1249e4f989a2814325a405049079362267a230c9cb08c10a5e4e58296835f272c0d7486193be2182481c9e310c1144e4c1851288c325ac230429792720a5a0d7c92b035d240649481ae91f3249c0d740a1920e0282039c90300e523de480807280a723e402948f591ea014a46fc8f700a5001e46f800691bb23740034d218a4e019a61dc713187531560198c54985300d461440b3812a3482058c0b101653b6e2c68eda93cf16344f34dc3807e370a6d7c8bd1b5d2fd641a8bf49e5b1c2c7ac4db5812e36d2779c3731e6d21261b988489b230dcc7964d0986ae3bca666c2d91a11310e19e8ccc896717bc6c840df8066037a15cc08f057106560468194817f008405f41d38046074a06ec03301b9080e01a8202896300dc2594485806e12c2012c0250909010e0128c42803f007c021455f8122157a05ec02101793cce1378f329f0f22e479c4f8586ca355a7c0c0971f013ace45c8eb29ddf02647774e7b8c1a39ea6a7c03f1a9d36f60168dbc99b320bc66c4dbb805a36ea2bcc0990af1130601f84c0897f00fc25f44bd807e12f2023c039008d15ee04c857a8ae702642b94577813215da2bac0990ae9035601480d485a3025c16842cf812e0b3a16ac09705a908f612e823c982700fc6094211807a0842079c03b01e5126e016849a85a7025c16941f1805607c20d3c095034d083e01e820e842700f4109420d807a083224fc02d093d1276016849c894300b425041ef805607ba0f5c02b03d507b601581ec83d300ac0f44f3580523cd2705c5171c150f5e01683d69f07075c0f082569f0309b41694f7f8e161e6c3904f7182ca1a24783c06507b9266e1b6899b059a2a9c50e8f0717063db645e8f709ed701140914f079e0e0fec7814f5789f618fa4cdcf571e0e0fec5c28aa7143a0dbc4cd82cd11863dc478b4f5f8c3e212a4cdcb7f13362dec1b78f6d1095266e78383f51ebe2dec414836f14c60fe441c8441133601147b54f5f86da3d7a7bdc79310e13dc61dc8d2108b1) (ReplayFast.packedGroup 6 0x311c18b83df07c22d0c83e8723204a077452383910732055c1ee5169979620641b98aef22d241f48b6c7a322d71cf45ec516995de2f2c38f907ca2cf1cc45ec516582b20e5a8b1c1c5039e458a63cc31918f2253a8b1c7231781458640e8393073209c41ee515f872609c41cc515d8e622f2a8adc3a112e54566743839705463d3a8abc40b0721455643a885f1669454e0f2879d0f360c1c185816100cd4546429914f90ea2cd28a6cab30022003c4e641d1839607428a5c3530659452601b88db2291355e1b18d56a29314d40bb8c24a28f0c64148831aa28b12942df5143918634da681c5ad0b5e05946815141808a13727d4c8211f5144fe0088013007544f60d28124a27700a401685b2a2731e8c43751378bd616f289ac5eb0b7a392c41b51098172164c8845133856210a2898c27f07a544be2bf865f0b5944b63a48b1ca25719e443951298eaa2c4a893c8c50c36446442088191de2288c33c8daaa2373f7c33c911aa24b1ac43569054a24711dc05b859899ff1eb467f511f8e161e64015802d0e49446688f9118a24300a40168a1d0ce616ca88fc095013218ac384511d8afa16b288dcfdf1c2e0f2c77e5119812a02643835117806e00cc2df511580a626223abc75716d5444e27a8574a2230d241a28b56a21f183c32f857f21294436818908ca1870b84861510b88ee3bd2882d105160d442606e85bca20f1924719510595a21cf4581510388ca41ee28b849ca06341ec81850fd8e762f2a83dc3771f2140ee38781dd0e4140c642c8aef20f62f7c81888b517b2441457788b916b622d45ec82b7073a440c4a1896114a640ec594882b1e5643f2882c7491781440e57788b916b60d141ce82ef038a217483a8bd2a20323ac4d950ff90ba2f4a87ec75516e140c642c9030a1f740bc5ee50f98326053c36f500195de40045ee50f5892e43d287bc0b70b6143d62be85fd0b5543ce04e80dea1e315fc33485aca1df15fc3349094984330841784d518bfe35427dec0911f7943b64158b1ea1d70dc4874504194564102874c619108d439e090812302b6069a872c35f1ac539de075860d1ced438e1af90e190563caa86fc77110ce18fa802c39d2009437630c882b17cd436e29e8576a1b318645f350d78c2a4252862d0c50c7d43563c8871ea1a71c94868ca470eed433e2ad86dca19b163417188249fb31b7c36e816d032a156c7ec50cb85c243263898824a18f061405a50c5830a1912492c19511ee2492861c20b065943063a08bc4a17342e441b50bf82aa16c285ec753174142ee3a98b909b0b20c40758d8513a542e64ec89af1fd542de3cc8876a16b412c61250b38ea62dfa858c46b0a8612f2857cae90e722b92856c7990e4942ae39c8b7aa15316144e9507b86ee3e4483d50a78c2e4252815d02b15a12a4e549800f002600444d34f458cae3d120b8c57d0b5d04a60758831065d027e0b8809f025142960bb86951849428e30c85aca14300444cf4c438022272a508cc431421427e04e85bca13b02dc2d645558aaa1b8284dc4f50ae5426624b8726a12f03ac0905037906240da84ac4970b550e8e17783a3189b071c6265093892216aa848c1951df5423e05c85968a6f14dc2dd508991f64224612508d90b22c32845c87310e21ebc636508991e241ac46c50878d2e16f2842c859176941ee83d908390b22f7a840c8fb184a23fc46e88f1209641aa83fc1b904a941ee7f0885910ba2f4c5778a41159e2f2c83d907d8e6e2f0283dcca70f321c2c437872104f631b2832d065186e36a283ccbc120ef071483ac79920e71c2c390507196b60f8459449939326165a837c5f5106e274465f906e9ff33fe4571506f91f623fc61288f1209641ac46e906d81723322835c47b0b293f7618c8f491fba037a4e9c83113a541a62fa88369cf72a5c73d8aaaa0cf179c2cb50658cde36aa831c60909c13f8e4158fe2a0c3349c178505f8e2609243b9505d873a0644215505b8c42369a82cc0bb05e1415e0bf8454a0ab004c007803ca0a71c2c3ce8724a0a31f345e45049a0922b6a827c0bf121a23fa20bc87310de105c3204e17986e21c220cc66910e621bc13f857f1bc6106470b87990f5a019c0ab81610c8a16c4826c5451c15385e334887310de09fc2bf8de30832385c0b0806718b219140528f9c9c2f09fc2bf86691bc616b42d886150a4a127403384651c2d3fee7fd8ae0a097196432a88daa0931d045bd504799ca295a822cb9d20871cc45d050298caa40a27f2c8290c1a3f9260ac8311829410655c8a7511e540fe3a08bb6a07b1d5c5b2503b94a60d7c59450398c921b7281bc57d0c02274a81acba320671d045ce503197ba2bbc817c741179540b65768bdb0e822f22815c7411605193632690298ab21b72813c1c50e4d4096391871f04fa07a2811c7a3101940866e68572a03f0adc214501d81d60cba1d1c3a32037073417750178f32405c77f886ea0332f342ae8b68a02f1ebc385887104f609c439287730eee12442a38dc4a02b0d2441b50139aa616526bbcd77139d404631084d6a01f20ac7f3500d8e161e6443788710e3e148c805c1650d0140268048b770bd22d8a804c5e70bda2d72803c55511e5401615b83450851400e24b87990e3d40063a98bd89fff160424884749ffb17bc7fdc74117553fe63998ae49fef20841974ff59212)))) (q (q (q (ReplayFast.packedGroup 6 0x63c06b8ecea3870b3411a51c18fc21f7c04351bf80b600a40138125024203a40d351bd80ba009c0158231046a0a6c16951a791321b0c3608403010d425e0148027212d46468d9801a85ef20847788a2905ee2074006800b0012464430491a7108d46de39b899ea3230bdc40e800d001600243069191108d0bde17b881d0c3e21040058009001a46dc1b9899f05ee2084460801b1de21d245144a53856e294a8ddc9a523731cec00d51b785ee20748dac61f108d46ce39889a4a35f28a48d3c373133e1cdc516519f8c36210286dc61f10810e0e092812102f6069a17bc2f70012002c006919f13ba0e0c8d38a2c97c3376c7468e5c8707207445a884285ef287c17b8a410012002c006919f13ba0e0c5f086691eb3215c4c04be1944a2f843248821005a00340058009005628742f38f59116a219c41f801b0e4a28a486d8a1b0902404c72b50db805a009c02f84dd21b613828d3c8211de228a4006800b00124656398801a9eb320748ca42f7943e2894004800b001a467c4ee8be107061924410805b0052009c17b8f5905be3e2c8d791a7143a0dc48c3811d0c4226947788a1b2363280c51451a78012002c006882310423b8430a8a1b1de2469a8d7c009001600348cf89dd114220744214f598012002c006919f13ba0e0c17b882300b6017c7ac86bf0d0218647704f59801a0024005919f13ba0bdc450881d1eb222642a68a17010e1f9442e8a30a307136c4d84f5987060024005800d233e277417b88a100ba062c8d780870d8e10448c18f58a35f285c006800b0012465e35e91ae85ef465c50b800d0016002417b91af90be26028cbc81d1142226c76482ab10420174016805f0056103c1bd808710e21f7c3f187230f612f8640e8823001a002c004868b0d2e1a34520898111423b2444d82ab05ee103c1c48de3010d0bde764881d1142226c15588231412017402d805f05ee104c0438be11bc7151c32342f7903a228444d91971d920aac6f18823082a0bdc041818310e21fac3b08646a32f0fec2008f5905ee465a8d6c7470035378e4548de2a3570eac3718e7d10c946a61fd88ad1135467e1c1805b00be218c41186891dc2185400680090016286c8cf91a79452469639a89a4a3173b0472b4de3903a208c006805f110635d444d87e10fbe140404381830c8d0e0e006800b0012462c4ee8de3070546863c2801a9c4b006c3988a2c9bc70b7c537c853142d0e0e4118de3143a0024005800d231627745128657143e179c410802d0056284c1c18a191c4a29bc4d38339075646848d1c7231451468640e800d00160024421884106e618844cf8a1b039e12041778cc30b2929be02e805b05b20dac1ec8a6ea32b210408381192329467e4108ef0a33b0adc4cf4e258012002c006918b13ba0e0c02d8029004e21444c0919f2342046c41f811c87070024005800d231627741c188ad19d721345204383903a0e0c6758a0e87070024005800d231627748ce82eb05d20e0c1bd884d14820dc4411881d0052009c006805f0012226c44c8f8b0a9a046c0cc80870d8e1f94712519d903a00a4013800b0012465c174884d14820fec44d88991f1615341b8811b08a2066414f8086a32f0d94537518ba33a465c45c918b10e5465e8cb8a41233a016c006800b0012215c4c0919f232a46864118f8b01e60604320519f9046069c0bc91870c8146768cb8a4105be466e42c8a16a3331514322519780ba016c4508873232e0b5c16f8d3707a5465e4508873103a016c004918b05ee0dec44d8f8b230e46560148027001a002c0049193823a046c310919186e6463e6d9899e85ef462c40e805b1eb20bdc63b518d830610528c5c00b00120f241dc82e8a31312f42f1518582fa226a63bc8a1108a00a4013800918ee46143068f8b0236461e0bf81a6a3070dac8c183d107920efc33684330cc6019c004802700523e5450b881d05ae21143068859148246147c586bf034e046a8c2cec911360aac20a818702fa046a8c1ca6f10e610cc6364d21903a0c24183887110e6033413e8d208f1b1e341d68864a3031e743cd8066a2ff0dac8bec0d1061145ee236853d098145b625684af184d41f61e783d100cd323e438886f079e0f446474041979620ec40c8acf148241f4020837315de3fc45e0874316e212548b68d7f90e221bc39081651afd45d63a18b70a2e70f041e18eff00ce14944374947883219a4439886f07820f0c292806680832f2c0208bd906e6239e39e8aee8b6f04dc3224041979601045b8837305671d0c577404180820dc45ad404190522e5c83e91731782125c5c2848b092a2f7c23b882b16520bac5e5883b107a207440c8337159e29041d5837315de07ec8ba80b7017645ec0e28a4705de251c4a085b711ce311c12d82b306360c5c033821f01ae0f7c1f08041168604740a98398a2f71c843c89179909e2f4a2dbcacd151228fc4a38941129226e46238d6b198a0c6c18b80db07d216dc2ca86490cba195c46d8bb5184a15c425786ff0d1616ea2dbc5b70bce2ed442785710e5e2f4c3dc91778f2220328bac337172e0bc44a48cc50b32166c2f38649176a15c438486ff022a3e8426f517386e63fc28b8c57109bd45be23184c0a2d315c438451638e6e2bba83ec82b16520bac5e5881d10320cdc8b48bdf06e60dc45778b5b03f6458c1d582ef1282) (ReplayFast.packedGroup 6 0x4516500801d062606ac8a2421b855e07cc013802b043608bc5054d15906e345421546a18d421bbe25385ba8b1f48f450e800d001600244e585eb142616d45378a1906720bac0148027005648e41ba86ef1036163c8f18a4107da20dc4e789db188e23ac18c831701ae07cc08e818f2487491421751e385d629bc50c8a1305ee017402d800d0016002435491e307be0f8444d889f130622941ee8393072204f492351e3a47a28742f58a6f1432284c19c82eb00ba016c0148027001a002c00491e3114a20dc4ee83dd139e276c1d58c4711d610ac9209209831e04728f1d23d143a17ac5098a6f14320ce40148027001a002c0048837139e276c62388eb0632035c08e818f08560e6c1d58e2d13b91bbe1758a6f0b6a48e41ba800d001600244e58215247a28742f58a130b6a29bc50c8339140e28040148027003a002441b89d1139e276c4a18c471ad623ac8f186ef023a035c0799241228e0c6c2de85bf02d20e6c29a82f105de23fc05c81ab126245b410146ef94de2864509800d001600240c78df50dde260a6fac33907c237d2377c19b031e284c5378a1906720bdc02e805b00160024921839b08560f7c1f68a41114a48240a183990dde2274923c2a5010e1f8c12b46ef805a009c006800b00121a2c37785bb0946136450d84a91349482645286630d5221bc31f86ff113a150490452438336063c5098a6f14320ce4013802b24860c5c21781f3248b0abc117524394de286450982f700b600241ef83ed072629040a188a51c59478e5378a1914260ce491e8a1d0bd620dc4ed88eb139e311c175805d00b600a4013800d001600244ee83dd0756490408e920723c5490650985b514de286419c82f7001a002c00480d701e6060418c818707c248fe1c98982a3c729bc50c8a1306720bdc02e805b001a002c004818f033610ac1ef83e107da260c52083930722050c354889f11360a9437d82571eae021a8e7c00d001600248f1874b146a26c40168027239d48f6006800b00121644309912113ba44ec32f923b90a2260291cc029004e00240908125246f05ec0795145a28a236291ac9a524631ce400d522787ba0e4a90dc541010d155634a8554a3e720a45378a1914260bdc02d800d001600241ef83e107da260c52088a11132226c35c86c10d863edc04382a5073145261d39148a3630034005800907360eac4ee88b710e5466e9138a34a27b1e144324ceb916e2102537d21b147244f48cd80090016003467589dd243628e445c8a6f148247cc51288b90016002400691b113d220a43049230a3630ee445c83710c32188450e91b1143548ce02d802d0052017c2d7913b0afe1a12918ccfb231d48be016802b0c361c8c8e1c819108133ae5378cea9c4b470c712522d86e2003400580090c423894915c8c31095486e006800b0012486c4cf92298e8228b2725c8371c9616fa913c02d004e15c430184e0a44b0aa4109521ba4360034005800923fd488e006800b001247e2910c02d0052487e334895b8afe16c21d8c3b111be256a6cac8bd1b2948762f58836a4370db48e15211894a309a890c009001a002c4f186132241482e3d18726a3fb15f477051b18d2e00b4006800b001200ac43986491086206439191b1134947ce014802700120dc47f2812502420664079513d8c3e0dc489e45938bca003400580090c92164c89d89e2a34f187c4628ff2a27b00a4013913ca33729bc8cd8a409fdb0dbc6b14a6f801a002c0048fed13ba29bc8d344e788be139a8d3c009001600348f991a71396482c004800b001a47cc8d392191395469e41388ad1131465e4bb84849fdb47cc90891a700123e2c006800b1fda465c4e54fed914e016c02f88271132100c20280870d7a1acc7f691fd0d0210dc43951a7914e20b48d35197a42247cc8cb5219a40e22628cbc00b00120034453920711320fec2018405142e465c0435211a3e6002c004800d2422209c90389caa423484444b52179036225a90ac827108529be1fd8a6ea427376c4d252118016002400688ad1162483e8ff89caa41b036c2de520b916247fe8f1801aa3e70034005800923e647fc4e58081004e00ac8f18a35134a084c3a08a0b059a08ba903c00d001600249035209801a017c3b08500a40f2064902c9a5240700b401587332345480635a889aa3ff101441388ad113606240bf91fd8052009c1b8811aa3f741a44e551f98e7e26928f9d1f30fc20a7c154800d0012002c4d2801b004e00ac11791f78e7a267a8fac02d00561c9a8f9c0870fbe152c2a0800d0016002400d89a5230700b4013800d0016002439d9182a3e31ce44e551ef8e6228a282ec29f05a1350e1f2905c8f931f246a1450b8bd6165a0a8c8a5112d0536284850b0b29052e0a6842b029605242cb414d82a205342cb51ed8c1617728f5c201145947a63dc8880a3cf0e0412a51e58d1a395a8f1c739145947862ae86e2a3bf08241fe832aa3bb47444cf51db874e0bba8ecc1ff14590f9e4ef83e705be260a8ebc2510ee547560c780d70052009c778c5e502390bde006800b00120bdc4e588211de147361f683169de33bc48e68a28a3a70c5c8e8c1fb1459470e013802b2385473e2b884e0a39b1ccc51651cb831606141ca51c98d6632128e3c029004e066c0c3811aa30b461c8c281a6a38b035c0c7811a9d9f00a401381250242)) (q (ReplayFast.packedGroup 6 0x284c19c82eb12c634645048a1710a6277445091fa94130bdc02e805b001a002c00483990726095c1ee87d9114227be00d8969a3e22692496ca6f1432284c19c82f7001a002c004842b1bea0e6c91f458f94de03fc25880e900120034005805b004e00a408e91870a6a17742c28f588a6b12c40748a6f01fe009c014811d02f205f40c784cb143a289450c8a1306720bdc006800b001220b44148a4113960fb42fa8859106e260c4ed839311d6345a0b8c60102e112c6006800b001212c426589e2896329bc29a8a4101fe0bdc006800b0012215c42a8981137e161425888290c1a35748d791be8963163c5378a19142614d452083ed01fe289402d81a70b6a0ce41758029004e00340058009139617d48368cc9106e02ec4e889d7139e27644ed8cbf12fa311c4d788eb06320c5c6d980d7074e047408d84b10c160dd42138a1b042a1b7c34e801e8b1f0024006800b0a6a290442b89810b0a21544df8a6f1432284c1f680ff144a016c0d383390052009c49691bf023a035c18c895713b647ec17b800d0016002441483731aba163c4cf492d8012002c0068a6f1432284c29a8a4107da03fc512805b034e0ce41758a07140200a4013801d0bca18344e58837139e276c65a8c4711d60c6406b811b06ea24b4440869d0da61a6c215842f074e0a2485a492d942629bc50c83ed0672273c623831703e6276c47580ff144a16d4013802b12d224b40c8924292d31f44516492d94de28645098339139e311c7a489d112860fb407f8a25140e280400e8fdd184a02e482583a705e117161d3904a8b1f28a439b89a48a6b0bdc53780ff00b6069c29a85c5105a163c41248ef87261fee45083dc8b1f0024006800b0a6a1ae44c086c1010e016c7db82f70b1e217c4c191d30e29173e12883988b1f0024006800b0a6a1ae42c789808b8b00a401385c50b9e04722c7c70b10b628c229ac58f099620b453780ff00b6069c504805f1c220e6c3fd8535147218344508ec9113621cc6098f730d0114d65378a1907520e9c2658a1d01fe289450983390bea27bc25844cb8c0247f2258c8350b6a03fc5128a1314de286419c82eb140e00a4013801d0bea20dc4e889d7139e27644ed8cbf128625f462389af11d60c6418b842f01ae064408e811b0c160dd450d8215003e000405c906d0b320bcc32a848111ea074e49681d2803f281c500801d01be244c48b904b11b623bc4b48559205211fc835801f11b2132c0ff8535096138462c7882d14de03fc02d81a7001a002c004859307be47cc44d89cb114647fa2c9c0ff142629bc50c83390052009c006800b0012164c18c80d7023a179430689cb106e276c4758db28b27289450c800d001600244a8895712c6276c2148e11139620dc2f285f50b25384650c800d001600243068e73237e006c1b9919c9b6729bc50c8a13067210ac2148029004e0034005800901ae475408e860d139627be41b89cf188e086c18b458f905a29bc07f805b034e16d45128a1314320ce41758a0700ba0034005801d001227741ee83ab0ff6163c2f2860d0c1618044e58a1b143a300c32b89d1139e276c8368cbf19ea250c62388eb10ca0bbc82c8319085609a40c8859501be11fc46d89128b1f29bc50c80ff144a284c19c8029004e00340058009237e047406b858f13960c644ab89db20d2164e8fe89e28b1f29bc50c83ab14260ce4006800b00120dcc4cf884f063226fc4a88d7512c6407c00d41cf867227ac4f7894512a223ac1778e11062903fe02e805b05d629bc2c783dd1b662904004800d0016073c4f4882d0d5e164c07f87fb94de286450982f700ba0034005800907be0f844c18391248e227a2c9c6070052009c0cd80e9023903fe004800d0016073c4f48db314821abc4168a6f1432163c4ee83ab0c0e284c19c8a091d9e21444c085851a463afc06b80e901fe0c644a7895112ae33d44a1896313b60bc4214859310ca1fec7548c131e991fee006800b001222bc3fd801a8b2729bc50c8a130c92164c3818c03115628e26d9c009001600346d9858f8b1e2904004800d0016073c4f491210d4a3d62890c009001a002c89088b71176483a890c009001a002c0e789e9224220644149205139544865378a191426163c52083ed22420024006800b039e27a43038339231e035c18c895713b6269442089cb23461ce48cd89b0a34717dc41b518f8012003400581cf13d2181c0148027023a04842ee85e10336207c8d1808709722694006800b0012463c006800b00120dcc90189caa3470024006800b039e27a4303802d0056486c4e591cf234548f64988202a4370214006921aa45f09443bc521b99ce12f28e3c2ab0839163e004800d0016073c4f48607105a1abc452889711360aac8d889cb0b1e471c07f80e924361c1a8e3c607141200a4013811d0bc2066c609458f8012003400591c7238248d20e7c58f0c3e073c75a8a40a3a709442068398a363187c75ac8ab1d69073e006800b0012073c6d9c84d13b9073e006800b00123d642c78a6f1432284c1f6800d001600242da861f24720dcc4cf833923a622dc33191b1129e250c17781cf145248bc6d95223823a03cc7c581871135478e12b83968b1f003400580091396163c30e91e2a3d70fa48f58316989b0ce41f580db063107365038a01003a07346265059875241628f1d2231435) (ReplayFast.packedGroup 6 0x15562068390894f17bc41b89cf1ad6281c500801d20de1a542dd916d0956380c1014261874e0bbc13084288397007c07f804f0c46130c5378a1914260ce450f8a25001a002c00489cb0bde20dc50e89cf188e31346b581cd140e280400e83df01420364189812b0b76128c4d2916d095e30944ac81cb243200b4013802b0e721ccc26d8a351452200439341cb944a00340058009139617bc50c883713a2250c67a8cbf094e277446983ab0cae213c3f982ef10ca16540e581c90a221e3a253c00d00160024451923082570f7c2f7883713ae26e434585b9145a1cbc3dc9207113d02865378a1914260ce400f8a1f01fe28942f7883713a2250c82c89cf188e31344ed88eb1ad632fc5038a01003a0c6c2de85bf0d1a429434a891b11fe04ac4bb80a1094a165422e8c2909091296503801d0da6412c1d3814f9bfe0bba05fc5ef140e007417885c50b2d028605c80a0809f284c5378a19003e287c07f8a25001a002c00489cb0bde0ce441b89cf188e31346b58a071402185c50d821b07d21294027800101b20c6c2de85bf0d2a12a491e88fe809f17bc41b89db11d627644d789cf1ad627444a18a071402013c85286ef1849013e2c88a071402242c05f85551276013a05fc193084602fc178404f92161644503800d00160074004804f017e0bc41d583a713ba236c910855913021a34370404f809e0ea41788431029e478415c44a594de28645098009001a002c10d83e9003e287c07f8a25139617bc19c8837139e311c62689d9135e35ac1758a07140200a4013821506ea12948528c25094e15548e285c0894b0bac537821506ea0024006800b039a260c10d83df0b22284c00f8a1f01fe28944e585ef14320ce441b89d9135e27444a182f700ba016c01480271216163c06b84a502360ea40d3817905e20e4c87c859387ba1a3491089808b1f0024006800b1426007c50f80ff144a272c2f78a6f14320ce441b89cf188e474418d44a59426007c50f80ff144a17bc5378a19067220dc4e889430012003400581cd13060bdc02d8029004e035c06c811b017e069c0bc82f107360e4a10dca13003e287c07f8a25001a002c00489cb14de286419c84a5043514d60c781a702fa12c60bc892c894b17bc1d481931a29086e00f8a1f142629bc50c833901fe28942f78837139e311c18c80d9062e31344ec89af1ad6281c500800d00160074004821b07560e9c4ee922113021a3432685bb11b623d425384a5184a07f446e421b803e287c5098a6f14320ce407f8a250bde086a0e6ca1314de286419c800d001600241f0839d039a278c25885e50c32272c10dc837139e276c62388eb062e086c21444b18012003400581cd13c6007c50f80ff144a132c4e585ef0961132e00f80ff14de016c01480270012209c91988a1230a488a0e6c00d0016002429a801f039a03fc5128a1f0bce12c461c8a38896329bc175805d00b60ddc1e98a19073a284c1f0801f143e0ce40148027106e34544e7818f188e490408e41cd81fe289400f8a1f0bce29bc175805d00b60ddc1e98a19073a284c19c800d0016002425884b31472209c3108a1b0996253c65f894320b20bbc17880b910a6277463b88a106e621cc4cf86490b2a11fc23c81cc8997007c50f8a6f143203fc51284b1096628e44138a1307c20ddc19c805b001a002c004831710a6277463b837323b912c65098a6f14320f8419c800d001600244e889cf1286311c18b84b1099614d642989dc8997209c5378a1914260ce41ce82ef00b60ddc006800b001231dc1b98219133d12c65378a1914260ce41ce89d112860bbc00f8a1f07c2273c62383170356313482c89db11d635ac07f8a250bce281c500800d0016007400489cb08520984144906f0d2a16ec25789a4803f29bc50c8a130672003400580090a6a179430689cb106e276c475801f142e0f841ce88591bea29040c78592803f284c006800b001214d430689cb0bca29bc50c80ff144a12c42658a1d067220dc4e88cbf0c16286c040808305d6017402d802d00be00ac2c78183030a05e409e89810d02192c2ca84811452007c1f68a41105a226c44f8d1707ba21a44518eb90e49345e17b805d00160e4412b90b712fb1f64469401f801a002c00485350c1a272c53780ff096203a42658a1d0bca284c50c8339144a41b41758029004e046c1ba8215106e27444a1905913b623ac4ec89af139e311c4eb897d197e182c50d81690b6a0c6400f83168b1f29bc50c8a13067203fc25880e909962874006800b001214d430689cb0bca289441b89d1128641644ed88eb13b226bc4e78c4713ae25f465f860b143605a42da82eb0052009c2c783df0316103c0be8319062e290408d837510ae08544c085850c821924836801f9b660e9c00f458f89620bac5378a1914260bdc02e805b07260e6c1ee8d1707da290441686c30b1e226a68bca6f1432284c19c800d0016002429a860d1396179441b89db11d6273c623892d0632063c6d9458f81fe12c4006800b001214d4041805f0c1615cc451801b134a12f48c1453594de03fc25880e90102286450982eb00b600a4013800d0016002408e818f230e05f40bc85350b1e290444d889f1a2e37d450489829a2f12c40748027005204740be805b14de03fc8c385350b1e290444d889f099628745128009001a002c0bc80811432))) (q (q (ReplayFast.packedGroup 6 0x44ec0bd86fb246622e40d3464d803a183484b45c58cae16522c9c2f71f2914d629a801a8b1f00ac5148733134914d601591ee899718fc258c54d0ee112963f186bd113d0a1e3a9899e84370a7416940ff8f862692043c741133d01761ab8f12805b03ac3038d22805700b4015805d010e482c51a4087801a002400580ff1472269402e801d10561fcc0438843117246f48fb4087801a002400580ff1472269400e835d23ed017e153820c80bb017410d8a4080bb007407f8a3910560174016802b00be28d44548d3710861c8c1ae82870822104c167808723823de4441405f8fe60174016805f00561c9c391870b0f650a4667a8960850f206400e82f70016226444d91c10fc206241068334839b22c40e6421b801a002c0048855109a26fc88f89dc83eb3a9c2df41cd880222620a7c291029d072e0d582ee829f0a1c21440ff801a002400580ff23fd04ae38590ac81ff0034005800923ea1e443d189dd109e28c205fd22913950286371852f0abd007e1df830c803b007450782f7005200ac00f8a39009f0dac185401f85ee00a4015801d141e0c2c9148367141500765378a191426013c52083ed014202fc00e89fd11d607d200ec0a1004e00a4509801f143e29bc50c8339009e29041f680bf0632035c08e818f189a48e407f8a250d2e281c500800d001600740048881109a215c7a481f513ba26044b18965244225146b78d19135e287425985e714723bec36f8373184a267c253904a817f028405f801f143e03fc512804f14821a5c5378a1914260fb402d8029004e0034005800912aa2544426890712c6277442b8981244228742f385bd01ae04ac08e40a1803e287c07f8a25009e290434b8a6f1432284c1f68339140e28040148027003a1794050814f096628e430c8621143a286c0e5894f12aa254465f8943120e26bc4b189f7029616f4350902904c2220406b80db11b6046c612818f1b05072e50980ff14de2864050804f148202fc1f6833900b600a4013831901ae046c0c781a702f2072c4fe88eb1259072e53780ff00b6028401480271426007c50f8a190672013c52083ed0632035c08d81a702f2063c06c8317189a28940a784b31472188450d85e5017e1a5c17b8a0714020034005801d0012216444089831e920e4c496839b12c625146b782ef0d4216ec0d59210829f02fc5378a191426013c52083ed01fe0ce402d8029004e273c4ed8c4711d60c6406b811b0257063c25881a6817f04ac0be80270052061c05f412b94de03fc00f805b0052009c00481a701e602fe08e811b014302fc0508a1a817f179400f8a1f01fe28940278a410d2e29bc50c8a1307da0ce4006800b001218844e58837139e32d46238d6b134a220418b872d0b7502865378a191426013c52083ed003e03fc2618db114160dcc10d8622809f007c07f82eb14de00a4013800d001600240e68983009e028409580bf081e03cc8c9412b809e186426540bf817e29bc17580ff0012003400581cd1306013c0508029004e053c08e812b0235053e05f8081009e209c004800d001607344c1801f14de0bac7c581811136282444f412b904e0bdc02e805b107e3d9c44d812b030a489a05fc0bf12aa241c53782eb01fe0024006800b039a260c02780a1104e007c50f8029004e03cc08e811b0bca188441f8a1b11361a2c90940bf94de0bac07f8009001a002c0e68983009e02840148027017e464a095c2f700ba016c005805f01021afc0c28681073221bc3b18256817f013c4138009003e287c1758a6f00ba016c0798f8b030e49043fd889a8143209c17b805d00b6069c0be817911de4612027c009001a002c0e689831426007c50f80ff144a29bc50c833905d60bdc02e805b0052009c4e585ef106e273c4ec89db188e26bc475804f03ea0f7c05089e32276192405f811d031e069c0bc86df0b260e4a05fc04f0012003400580a113c644ec5378a1901fe28944e58a13003e287c2f78339106e273c62389db11d607d41ef82eb00ba016c7c5924107ba21ac44d881b1dc10286004800d001607345378a1901fe28944e58a13003e287c2f78339106e273c62389db11d6013c0fa81cb1ad627444a18cbf140e280400e905902560c6c2de85bf0142429405f84a5017216548a2847f22920bba095c01f143e0024006800b039a260c5378a1901fe28944e58a130bde0ce441b89cf188e276c475804f03ea0f7c0e58c4d13b226bc6b589d112860bdc5038a0100b600a4013801d01ae0c4c08e812b031e069c0bc8efb0dbe0e4c612839b029e412a0faca1301fe29bc50c833900b600a4013831901ae14d408e41cb942629bc50c83390052009c1f48289228e10bc06b9208809f284c00f8a1f01fe2894006800b0012272c2f78a6f14320ce441b89d9135e273c6b58c4705d6013c50e81cb042a0dd42c781f507d207e418b41f594de28645098339003e287c07f8a250bde20dc4e88943094e41644e78c47189a27644d78cbf140e280400e8c2520de412c46d81f5029a0c5c18d812b0db9163e2f78029004e1a5477d91c5226d129e1d3901a8397007c07f8a13143e2894006800b0012272c2f78a6f14320ce441b89cf188e47ac5378a1914260ce400f8a1f01fe2894006800b0012272c2f7883713a2250c0278a1d20b2273c6238c4d13b623ac0e58319062e036413091d9094d) (ReplayFast.packedGroup 6 0x554619501f869a0c2280dc2cd101d405e415835d10853fbe1df8fe985b20e4271cc5f71c713f7e60e907a80a7213c67a8cbf0cae165484780bb00a6219202fc05f06613f7612987769f6b0c2c18381611f693f0616c83071f7f0eec1de80669f6f0b6c387830b060e1c8439181610a4a3ed613f80669f5f23844e34c6b8e261d8413e8c6b14713eb617282e713bd3e8e40e83930732059413880669f2b0edc09b81669f27149c0b280669ee70b648be4f6d82a6050a7b0cf590cf229045148f5f878221c27acc87310de0f0c5144f5394160f444394f098b621c741864eff8ae2183c37f4efd880a226a770c40311313b4e54b8011001e004c4ef49c1917a0b3440b478f8ae2231c384405384d20744288805313821e3a767c57f233237426a9c5e7017639cc6a985969d730ce418b458f8ab619542c74e738326196436f4e2589c245ec26e4e1795a22c0c5788b0715ea25cc5794e11988a2e32701c2b511e5373e22e85ba991f01dc03a80790afe16ec3468aae8013002464749478012251a6dfc00922e536ce004907c9b6300248924daf801244fa67fc00919fd36b600491809b53002470b4d8380123fa26bfc00922a534ee0048d7e9a07002468144178012105a692c0092115348600490649a2f00246d44cf980124152679c0091f6933a60048fde998f002480b4c7780123eba636c0091f7d01f6004807c98d300247c94c5d80123eb2533c00914cd01ee004807a8077002401d407f801201fa01ec009007930fe0048fa2807f002401f4c3780123f02059c009016529ce0048f6c94df002477f48d580122352520c0091df928e60048f08946b00247a94a318012373a516c0091b7d28a60048d3a944b002467c4a23801236b250fc009144528760048cc6943700246d74a19801231b250bc009187d019e00480669427002462e4a0b801230da4b4c00918d118ae41186450c56191a07fc16502b20e5202dca13134603fc4d289690c2a016a4b4ca13134a268c39a89b0925b149424e40ff8012284c49680ff104600fc01c89790b56149424e8a171a7630dc5058968942f002407f8823125a16ac2928a13093a16b401f803902c225a643984df001203fc03f8809003615dc45b8968942724b44118a131396435c4d880ff0f4646ea509c0ff0f4648d2505c27f10461ec4503c49313df185c2d5492d801203fc4bc886710da373c00d896901fe219c40e892d194a26c2496c00901fe25e477f87af1346219c4368dcf235903fe496801b01fe25a24acc617023903fe4ac80ff13d12566004881d1046281a07fc00901fe19cc33d807f125a15dc01f803912b226c430a84de92b303fc33489810ce627343468649125a006c2f68e57135a35bc90940ff90de03fc4c089ef114225624f7c92d13dd280628b84fe87cf09c48f342fd84ee0b4a07fc00910de21dc50089e1125a006c03d8a0b0d16284c29a88b70dd627144e5912f01fe0f9c17e8cf31101284e004807b10ee282c4378a01125a006c50988a112d10bf61cd80b705fa269c1a382f09427002440e882300f601fc46886cd140f17fc7d14a0180120f2421c8445077229ca496c009103a01ec01d803f00fe24b450088771c4e281c5058ce90d99283e7b089629417208c3208c951413055c0a04a079eb227121f3c3ed07cd2806334898114020024334898112f23bfc1e0885f13052806714895990ae2712496c6730ff722ec437464d84de0952143c7fb050e22e44f742878ff6006c1438009125a1fec1e4807d12f2351c438864d04f2149c16880670f62058c0f2830e927726c43a889ca925b0f244398009079200f401d8979127624b416b8d21066124b600483c9127611643248979125a385c3fd803d0072277c4388cff0a4e1ec413e822b060e0c3c4cf8823103a02dc0d2810d01a234947d189e313962f8c1a18cc892771fec143801a925b1fec00d83c9125a0a1c22c492d8792057c439428786ca0d8414389ca8ff70d8c3fd48ef82b2050a41fc74d13451fee4bc88bd07921fec16682cb10e2002469d87a31f02058c43947fb801222f41e480b308b11a861b08ed28c9b1e4c00d87992366268a2c9c309061a0da40f540bf801202fa2c7c6970db914d6452886e87070eac43241d1890611f40e840bf917e446a02fc05f065d00260048a2c8057228c44c402790021c1200ec4a9001b1a342dd400b89460bda004c02b145200340058009003a009c05f835d00b502fe0158a29001a002c00491b6804f009c29a800d001600244cf802b14520e0c013800d0016002491680be8a6b00ac514800d001600247124383943600ac514800d001600248d242f78aa2136a02dc7331395009e004800b001a009c2c74029841a0cb2013c027144a002c004800d0052230429a4029804e3d7c5124027801600240068593134e0074415802b14521a8450e8a190052009c36883831482193402d862105ee287c50d811b0902039c3fd89dd0756195c77a8dd313d644f44298a35130622a48e0883e8ff700744158e5a8707007441587fb1085016e02d8029004e0e0a3fdc0090016003442689dd116a0034004800b0a691a8635087fa907f102c44c47fb801a0024005858e8df7228c44d46ef8d1a16f217bc01d05ee016c08081a702fa0cba2c7c58f139514d629a89a48d43007402d8029004e3fbc30c81250242)) (q (ReplayFast.packedGroup 6 0xcb241ecdb5156e1fdc1b88a9f07563a72315caab1b6a2adc4c68ab30fee0254049807700ea01e455786ef01ae046c08e8373107a409475788248aa716d44a88945039e2b1c03c807700ea2a4c63a8095012639ec306912506e60dc45478a9f07560bc405b811d01ae381a1d1c98d1566025404985e50bce04740928e7b01ae0dcc6f3831a839f3a6c03c807700ea2a4c4c68ab3014e31d4553865700b2015443186891b6a2adc03b807500f22134427885120d22b3c55f8aaf13a233d41c18865153e0e6c1fd8deb07260e44129917b230a13f46ae88850c7d029e63a8aa7131a2acc32b805900aa218c34487f700ee01d403c8823014e2b1c2fa83a31526214c54d82e505ce0b7c4bc8a97067a20dc4e889cf197e35ac428884d109e2abc5678595157e13f431f847708ea1ae470f40a798ea073c00a8017014e02b416e8db5156e1fdc04a809300ae046c08e83730c4207a461e41cf839e0e8e16c8e9a839f01e403b8075152631d4553898d1566195c43183a3153e0e0c4f58dd3128a073a1d1c05501aa025c04a809300ae0dc408d83a5064a0b7c1ed844e839f31d402a80d50c56393403c807700ea2a4c5478aa7131a2acc32b805910c61a246da8ab70fee025404983a3152e0cec1d28371153e0eac1c184a720b20bbc17881c70172073c08e860d1556442c39141cf93da26bc54b8db5156e26345598a430132024c0448075140a035c08380f3039e0fb41f483eb07c22b3c54d82e512f2116c46c8c53184a23c42a98ddd0dba17cc551848b096e13626eec823131a2acc03b807500f21a2c3478ebf155e11ac31f43a580aa035404a809300ea37721d1c07900ee01d4549881d131a2acc32b88631486025c04a80930112015c02a8a05062232bc1af82df1cf6116c08d8f2b15360f6c2f38597064a2a8c1d2908f0176113c23f83a3068a2a7a315cc75131a016402a88630d1206ec3158978a36737ec456836f20f9377689291b3023518ae03c807700ea207441187f7109a213c4288853159e2afc5578a9b09fa18ac31f838d0ef222247584c75a376377463a8ac6837736d455b8097012607640dd822e9bf736d455b8097012637ea763c0d11bbf0d9c1854ddd957637746ef86171d8d37ee0f28dfa98eb18641b98c74a3772a3c8dd8abaa37b0fb475c51bb9b6a2adc3a08743158e37b45514ff391863fca8dbc373108d46ce30680f2a35f0dc442151ad836607aa8d2c0eb1a71468e30b85aca23b094c3b94c9b931a2acc2f285f50bde326c5538aab01a24472659c585196541f604b809500ae015483e8458a2a7081c19650a5802a0352710c3670c2e03447874e09876637aa6f2c7d911620fec44c4db59c422b0c6da8abb214a454c7048ace9b6b38845619153159e37944549153159e1c5c04c8097102a1f646da519d914e351a70fc4a3131a2acc03b807500f22aac26085bb08da11ac70f519b8b12161c4bc51998032127a647c98d156615f46478aaa9a53025c04a807700ea115c69484589c3b11641dc8e1c84c7098c15c51938c4232f28a5c2d72295463e2c2894ca10f179c8434e478f862b0c45a8e46a30708cc8c18212a30b16342c58978a307025c0498235036208ca8c0c235046606c40f7517b80ea01548bd801504a605028bdc07700ae25e409f8254a2e7162441251539bca3884561843310aa2afc4268acb116a45263c9886ea28b084c1154c7598ea211a89fc3ab05e12536418894c94ef124453b447f8cba11fc2ca507b84c223ca63ac829105641ea4c6c98d159631d4741513b86d6211a892c0950126015409281230146035288cc3410639380e5218089140a37861588e029a0f102c6834c7598ea446430f8de1158d36764178d9ca243326420e511f8b16209229cc40b065d14de29c853698c716346314ed1951e1d0455d4c4f8fee190441282d91da126364c688b7189e2b1a724c4fd0c7d26364c68e49158d446e2338824931b446430d8aa3131a2a8c4b38dd4989f22ec74a48e58fde1dca3fbcabb11ca313a237c46f097910b63fb842ca22b11bc2604e898186046a132c265085139c645288729c4719a467e48e595761c2c7118acb11ca2b1c04c809700ee01e439c8ac31d1239c2627c8e5189d42d604c8093092e136a852c733158d3a4e09f8396993733f437485ef0bd6326a711ce230e163a4a76cc90d017939be73a8a8e9c63208440c8355065d388e55b88e51bc9386688a855e930f261c2af48e591ca2a8c3108e189c3f1a2c346911a91cb2aec4728e1f156e1c2c55f89672169387e70c8e1f0e2e386404c809300b2447c55d873515461824711846f09b538668528ab71c62207c2198e19154e16ac8e18099012e01dc03c88a91db22adc38587191cdd3b6602c881f0866386455385ab08d21c5c8e188a9116a16b404c809700ee015c03c80c512f21c4c76c4e198132024c02c8591214a2adc88f84e11c31447e234849ea23718fc55750a58e162afc8e190a5158622d485ac84f159542b609f8644a14b20644238abb0e1e026404b809300ee1cec55184e10e361cf4547835d212f084c1174deb812e02546f54e099576259c7048ab6a11711a4496507d88ae0fec1ed507b812a024c03a906a8f970fcc3e58880a0d7049409180a301e5419606885aca0ab137c8b784e0a0531e6c24787710a9611d280fc3f5203e) (ReplayFast.packedGroup 6 0x12dc76541cf8c562b1c7048aab193637545518db5156e1fdc23b849709162a9c6fc883713a2273c65f8c471c8e20b45678855157e26a468281cf151d391e64d898d15661fdc03b807500f23c6c6f88aae839f382455581cf152e20b45678abb07da3112704c62b158e326c7238e091595396632b8ef49c8f391c40e81cf152e18ac563898d1566326c6da8ab70fee39a4553883713a2276c65f88eb1d3611dc77a85990c9202dc74e8721061a26a41df8e59157d3a766da8ab703ca1c74547887707360efc54d885914a62b3c7138ac29d3736d455b87f71d3539a63158ac71b6a2adc6ea8aa30fee125c74d4e479b6a2adc6ea8aa30fee391c5658e9d154e125c7348e230e46208c17f85b09d3b18ac5638db5156e1fdc74d898d156618ac56381cf152e326c41b89cf188e274465f8e47159636d455b8dd515461fdc03b807500ae01e423b848b1dea16646fc864b016e2abc412918503be1c8418689a9077e2a6c12c83e1038607cc18b4e478c562b1c64d8e09906e274465f8ddd80521dec6ea8aa31b6a2adc3fb871f1c12125c553462b839e2a5c6ea8aa30c562aac1b58f2b131a2acc4138ddd159e2b2c55d869707da391c440462b9b6a2adc6ea8aa30fee0264049807700ea01e44148609108213842458df90c563c6c4508aaf10ae2b3a315cdb5156e3754551809901261824270848b1bf220a43fb8acb00521dec39081df0c55326e6ea8aa31b6a2adc4c68ab319362b1c6f68aa70bce2aac67ec36b1cbd073e0e785e5193633c456341cf85ae33f40e78e699b6a2adc6ea8aa3092e1fdc4128a8b0b0225e40ef8722839f36d455b8dd51546125c4178acf039e26a47344cfd9cde2b1c553898d15660b5c6da8ab70fee01dc03a807919fa2aac4188f1b155e192c41b89d1197e165423b8e9b8e461c7c73dc1e517ea2a3c3a98ac299fb39bc5638aa7131a2acc6ea8aa301320254049883713a2273c65f8d6b19fa20bc5678697210e16ec06b835109463a6a67ece6f05ae0d445538ac7106e274465f8cfd139e35ac6ea8aa31b6a2adc04c8095012639ec0ef8c4f0b7644dc25180d71d37136c891811a9cf736d455b87f70e46448c1854cfd9b6a2adc4c68ab30fee192467e8ef508ee209439181df230939be6ea8aa3105639361a98f2a9c1336d455b898d15661fdc01486570ef631f477a4de98756376619c82ee9bab37645638dd517ea38244548acf0dca36d455b8dd512ce37a270fc2e5104938060c88e009c13026404b88169c0f15f44124def917a205a6f5c3470756336a6f3ca470721313e4c68ab300ee01d403c868b0d1a2abc8c28c4e935336d455b877b0f3226a2694c82f05be102c1964c7585ae20c4075835106612fd66da8ab70ef61e8c4d4c029159520f600b8140860300a456589d1197e26345598ef508ee36d455b81cf0f463a520e7cdb5156e1fdc38f402986022b1c74a8029039e213456788b11c123a6a180c029039e0d941808ac32286230c65088271a510c066ee81cf1bf62a3c180875515450c0601481cf06ca3caa0fac60b09c1013e4c69069156500a663a8aa7131a2acc01481f513d634640279069158d029e4288aae809f36d455b81cf18ea26345598aa70cae029c0fa89eb1ba6377402781df0fee0c04555862ba3362092180c1cf18ea26345598aa70cae029c0fa89eb1ba635bc6ee804f0bce165c05b830106d60c22180cdb5156e077c4c68ab30fee0254049807700ea01e41808825230a2abc75386ee809f154c0278aa7131a2acc05b83030b2e17cc7958aa28aa70dac18341f58052263455981cf014e31d4553865700b20154431868900ee01d403c884d10a221945678aaf073607d42a9836b158d154e1cd898d1566195c6da8ab70bea332405b830d03ca3b420facdb5156e26343fb8309060e02dc0ef9185104a209c4168ac717ea3322014c98d15662a7c0e780a718ea2a9c32b88631b6a2adc3fb807700ea01e419b802910a22194557839b060e07940ef8a8f230a0d2c19f8825158e20ac54b4029866e2a7c6da8ab7012e024c0148ac7069639ba014c9eb1ade374c19b8a9f1b6a2adc4c68ab3012a024c03b805700aa37ec547833f1cf62a5c2f38597105602dc08d830b0612035c0ef83d9210e2b3c2058028839f31d4553898d1566195c04a809300ee01d403c8a93039e0cdc2a9862b153e0ce41c189eb1cf6374c6b791250c42179c2cb8abb154602dc25481f48c57154c03c807700ea2a4c431862b152e0cec54791b31d0518ae74f8e828aa70cdc03c807700ea2a4c63a8aa7131a2acc32b8099012a024c56385f5224a154c4f58dd31ade3764551860b1556165c77a80b708ee046c4d484da8aa70d1c54f898d156631d4553865710a6219454d839b1bdd073e0e78ac7107a01e403b8075152631d4553898d1566195c31585e50bce2aac892855306e227ac1c18a9e907b01e403b8075152631d4553898d1566195c4318dd3107918ae0e78ac700f201dc03a8a9318ea2a9c4c68ab30cae218c315883d93d60e0c54f884d159e22b41b8907c8c57214c54d81cf158e029c63a8aa7131a2acc32b87f7128a35bc2a98aab0b2e3bd405b84770c5620f44128ddd904e3a0a41ecaab00f201dc03a8a93154e218c4c68ab3012a024c02b8055103646142c6883d074a046c06b9087159e3a7c20583dd1e5e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fa643d903089d71c4427543a590320e921d1c2e307451f9e014815500cd1a0e3f380850fd119fe33f80630d05014e01080528e333fac7ec41d190f64432011c02303a11ba601b916c89d713ac814464d811a2492315c46914ed166e4108f32894f0d1425343e78a9a3eaa1d2c81f186d0e8e4188a8686031c4c7ee402d906200b20e9c35523bd06ee16f91568083209c02040998e1a3ffa04bc2a120fd025638c908a812706fc1f340898366193203cc4dd0a7a138203bc0290022003c00989a480eb00a4008800f0026278202cc0c50169015e0148d2c80ab004467c404f97062f7c8438b9480530e9403c807700ea0164549805500520d1c04a402980aa02540448055074a01e403b807500b22a4c6ea8aa31b6a2adc4c68ab30fee00a45538ca9216a18ac62785e509462aac4d484b3157e27444e789431ad637cc42a8c8f15362b3c16f882f104900a6027898d156617d40148acb1b6a2adc3fb8e6115862fd438f8477106e274465f89430376192477a86e8809f26341d2807900ee01d402c8a93106a022402a8029159610846ea8aa31b6a2adc3fb80970126015c39087230132013c3bd8bf51352122c6f98a8f158632bc54d82ef073621cc468915704ae06e41178e7e81130714044809980aa250c4e8804f012b2a7c563404f9b6a2adc6ea8aa30fee1c8c24b804f154d022602a8db5156e375455187f7038a1c8c24b8aa7074a01e403b807500b22a4c82c8a9f158e36d455b8dd515461fdc0e28723092e2a9c4c68ab308ee17d441b89d1197e165403c807700ea01645498db5156e375455187f7038a1c8c24b8aa7131a2acc2fa883713a232fc02a848b195e11dc3258aaf012a2aac2cc82ed011102564188f1a81131fdc6da8ab7038a1c8c03c807700ea37545518497154e263455983a50e422fd456185f5106e192c5578655139e276c4758d6b00aa122c65789a9157e02245028855159e20bc4129185035202546ff843111ea0adc0e94095835201e403b807500b22a4c05c8311074a26345598a43140a064436985bb2212244c46c84ad157501560148acb074a01e403b807500b22a4c6ea8aa31b6a2adc4c68ab30fee2a5c19c83a3158e01542f2883713a232fc4a18095154e182c555809908ee3bd432481bb19161c820ddc07900ee01d402c8a931b6a2adc0e2871d1c660bba04cc07900ee01d402c8a93152e0e9419c83a3158e263455980550bca20dc4e78c471baa2a8c04a8aa70c162aac62689d1128641644ed88eb1ad636d455b87f7148602640498089140a1c8c38f84db038a1dec5fa84a305de0c0456185bb074e195482586950da6380c61283e9085d02561d2807900ee01d402c8a93152e0ce41d18ac700aa179441b89cf1ad627444a18029159637545518db5156e1fdc24b90b51c461c8c25181c5191e43dc1794055874636d455b8dd5154632a404c809309c2166c54b83a500f201dc03a805915260ce4563898d15662a9c2fa883713a2250c24584df012e025402a916f0376047405b80d505e600540e2909683771fdc07285d10bae25e40dd88248b370e9402c842106ea44921d1c029159601646ea8aa31b6a2adc6f68967158618848928abb06e639aa014c3a500f201dc03a8059152636d455b898d15661fdc01483ab0ef6313c390871f154e071423b865719362a5c19c8dd9128225244a18c47198a27448348ac70b36165405b83a2993700a43bd8c4f154e1fdc6da8ab70e4207144c68ab300f201dc03a805915260e9454f8ac70bea37aa54fcdd521c62a8a219c35f1e550e962198ac7153e0dc41d246e5877221ca1d2c6e508662b1c54f8097012a326c1d28acb117238721d2c0591b6a2adc6ea8aa31bda1fdc02b80290ef61c840f480150749326e2198ac71baa438455146e588662b1c54f8ddd159e326c69b88b90dc9326e2198ac7153e0dbc64d4ddd88662b1c54f836f1d3e326a645cbf51d2910ce54f8c8b159610cc74a4ccf88ee1c9a64dc097012601dc8c14c8b80521dec04c809715761ce4561881711623a0a627cdd5154636d455b87f71a812a3e32483010dd110ce04c809717ea37ba0e7c4970b6101660e78433158e313c547805906962a7a02ccdb5156e322c0ef80589917326c6ea8aa31b6a2adc4bc848b1b6a2adc3fb8c8b0e3d326e2198ac7039e313c5478343152e0cdc04a809301c63a22645c05908662b1c6da8e7b156d01662198ac7039e313c5478343152e0b5c19b8db5156e1fdc02b8059060e1c841e48bf513521eca627c1cf066e36d455b8097012639d2219c1cf066e36d455b8dd51546263455987f70866397c5558c9b153e3acc56580291bba1dec4c587211ad6077c6278c8a993737ec54781cf1cde0cfc54b4c8b9baa2a8c0e783371cbe2aac64d8099012616ec2518cce839f36d455b8dd51546322c0e78a9f06ca397c7598acb0fee00a43bd871f0132024c03c916f199f188426f4c4f8d2e3b546274c8b958e36d455b87f71576322c6828cce99172fd4756462b8b6a1ba46ea8aa31b6a43d455b43f187e20c5a2e5c0ef00bd171e05b8308839f326c0e789f71a32322c55d8c9b1bf62a3c0e789f71ba636d455b87f70e7a171c561847717ea1c7a2e3cdb5156e37545518ded154e2634559873d1586259c2e28aca839f38245558dd515461fdc04c8093039e138426d85cb0b8e) (ReplayFast.packedGroup 6 0x226444d82a50a9a003a8fec38b1ffd47ee3ed87dd001d40fe06291a298d7291481f8ae2948b1ccc5224029805231aa7c9c0291f253e8e0148fa29f6b00a47da4fc180523f027b0c0291ec13d660148f589f6f00a47db40bf805202fa004c0290011251e01489469b7f00a46df4db3805236ca6d8c0291b6133fe0148cfe9b5b00a46d64da9805236a26c1c0291b0535fe0148d7e9a7700a469d4d038052340a20bc029082d34960148d24883300a420c4d218052348268bc0291a2d33ce0148cf299d300a46744cc78052331a63bc02918ed31b60148c6c98bb00a462e401180520042007c029001d004e01480129f8b00a47e24a73805229ca537c02914dd235601488d4948300a45204a39805228e251ac029146937de0148df6946300a45184a2d805228b2514c029145128960148a24944700a45114a1f8052287a6e1c0291b8528760148a1c943700a450d4a198052286250bc029142d304e0148c1280cf00a40334a138052284a505c029141525a6014896891df060c47751f5914e3ce246bc35b11ad47ce3c98774851f0ac414787fca3e300a4335866700cd47be068815d02be45f441185aca03b0d6c80e51eb8e1a1c3c4e551e784fa0c32621c0290026310a729c0290d7a1afc72951e1894e236a8efc899124a0cd28eec81f0a4a149c2d851d98052079468287230a4a3ed28eac739179547465ec83ed16a9473e40c881b1e293efe0148fbea38b09ec0b283d8a38309fc13e830e9f0303341b18f809c331b7487c8e18a37f00a45058772a377182c2ec51b38052162c0338a1909e218fa8cdc02907860f041bf8067143213d432140278ffe009a850c029002642828c2c84f1785460e2a3917b8b0a191c659863f22db05646f751578bca20da7aac18b1ea9449601486710cea019a891c5ed1bb544263338644a1ef0fb444050e19fba16342c5909793ba21344e24fdd9da22f7c7ecc851174d3b464268857174938265eb8849909a2f622c9c0291ea63b443cc886d14161e840ac816310920b641cb82530b261e4c3cc8bea909321247a98fab1da21e4c7ec87991c113b4601488491ea63eac43883cf1b660efc28c8fcb16863f7484b90c710321c4444d8899130615343f2800f01863b42863c7770ee20a9412a50978052212443883bf1ea60f3c7d58fcb168636cc28c87130ee21f647ec8a6f1672425c39c8b3f104e2114364860d1d5d425e1b58367212d3f76014884910e20efc7a98fab1f962d0c1e78db30a320594004907f205240c415587e31fb22ce4638818703063f74389877701121c9485ac731166d425e59f874115a93f767ff8777103e20843888983018602d2638c0290022003c0098982909300a47a98fab06ee3f8442f8fdd079e36cc0b2886d0a3221245d18c7120fe40c47ec908b8e722e72814c77120521dd283fc81911221dc2638cfe118e2217c7f08b9d06ee1f6439c8fd8a0fb0f84755c3411d5521260148f531f560ddc7f0885f1fba0f3c0b2886d07922d2c6d9851914822e645378b750736192441390311fb241f444d88990d1615345ce87e5155e06243618935170e2c642f38be112e62d844248adea0fb00a44138b4b07360ddc10d907d0eee1dc41528093012e3ffc3f1808900222e742098b1912e62b7c1b4822b06160444422507d8052209c1bb881f10421c4c38889811ffe1dd415587e3001e061c0c180b50606210a818c0290fb231743ba889920531c4c7ffc2a304a93f7642f8f531f560ddc43887931fb2329c5cd8fe10e8a2e8c413884310be0da43a48ade9fb32cf442f8ba09f5700a4336866f1b6636a27a9c0291ea621ba7a2c02911723482799c0290f463c2c69d4f158052125c84a871f0e46343c293827d00cd3c464268b0a91db209c4764ed586de48aa768c821103e06248634ecb8e3e1c9c270870f008a07a2759c54308d613fa756c01909f2095a753c02909ea019c33281310c8137be0c08dee9d3f04dc1cb4e9d8e662c0274dc4b90bb13a561668f109d13011411543ad875a0ad42144e83834a1c1a73fc7df112d39ee2028403152539d6014880f101a0b2c2b78a41143a21e2737c187016939ae0cd87069cd30dcc7874e618d7e2a4a723c6050bb138de01484fd09ea04dc09f806718d601f26eacdd5160138ce28c85009c47179c71b4e1d967a382659b87311671380e57a8af30742385a6ffc187082937ee323863f02b205026fcc0610d1137be055814092f300a444d8979112d37b639a873116d537765838b030e762bda6eacb070e622c0a6d7c029001e36ba6dac85115fa0e0c5a54d379e2a2dea696cd2d05da2f12696c7370e622ba267ccf4516ee19445cc4caf81ca03540924c8f991e2edc654cbbb19371cec5b24c8f989e2f14645c73516d5313e3988c378e8e2d9a5facacb0c8e18fc0ac8acf8a3e1a22565c53b0a2a15da563c3d70c8e18fc0ac8ac38a461a2255fc20906592aee0d3815b008a048255bc16107b92ace1ae839903720832555c411153d2a9e3608aa38fc6225a54fc7e511312a6e5df8a8717912a5e15587ea951f1cd45b74a878e622f5a53bc0290022004c00789dc94871cdc5764a05898226a626e84df0a3a127a4c6cb670e8e2f124bcc1871825259e0228234924b0aa402a48d981e2177202ac02900a91fde39b8ade85db1d24572405385da014a0e8c21503a1)) (q (ReplayFast.packedGroup 6 0x4dae28b846509354da65e48bdb26cf1ce45eb5365a4ba0c329b1cb710bd22e5a9b0c73b17a94d7e3a18ad4a6bb2d145a8873b16a90c8608e832102494d6e39d8b3ca6b344345a15357810a10529aace0b08ca01fa9a9c2d706154d46594833d161941468288bd0a69f0d9c184534d801e006a9a5c5f31711464601d805e97ef46444d14bed97da2c9419c8b5697db2fb45fb534985ae365a9a3c6bd0c7e4d162c5858d00fd43fe87f934390b24d0642a8b3aa1ff43fc5a15317814a4c5a99fcfa7168221745e8533da5d62f6a99dc58b0b1a01f299ccbc116e21cd45e5533796d217dc5be5335969e0eac5804ff19fe22f02999cbd526632f1c997c73b16d94cb65b7873f17911dfe0c581831ba11df63bf877d177d4cae17282a7265309340e15327881a103c008477d97a21df45eb532596f22dec991c73715b54c768bc931ca6433e4442c8b40a63f0aac1518772a63b4c145ef531b8316060c321531988261044008531782aa050212cc06104b14c565f98b6d172617b45d85313977e1d145eb5311904a070c4178210a00b2b9459c8b51200a2c0a987c1210246056c06a526d905e1004936530d8b0a3afa97ad2f5172d4c2e50e8876a6130d3418353078d7a190a982c84d10aa2f42981c36322f94c0645786fea4870da492152f796de4bdc5eb52ff99362eda97ec369060d290e5df8a4317914bee5ef8b950d2e2eca972d2e5171545768ae8bc0a5f32f645c88697175d4bde39d8bc8a5eb2ed45b88b851796195c5f052f3978a12a45b552f196e243f687e8bd8a5df2ed45c285e7172d4bb69768b96a2f321348bc52ed976a39645c252eb909e2f3a974cb930d2e2ec25f2cbe517794b9e43b886f07722342972c69717514b8e1b38306a407480c5c552e18786019a96fc4d30a3a126a91dc13702c20e5a778cef1105e21349454ef182be058c778923b25bd3bc6009800f007236bc77852df8026003c96dc853130548ee009800f1da6058c0b292db106e276c47589cf1ad6311c4e88943197e05640af8649028e018c017896b12ba00e46d78fa307be2134945882d07f601dc4f48075247619ac33289e3229a0c6418b874101b2036c0ff820121421ba408d85bb06ce1a54549826121114b766148316a5b7207419b833d0612269a96bc24b04a2094c40c858500c613d496b92d50ee21e6c2938645027a04fc009807725b346544d152d789ea092c2c286b725ae31cc92c52d789ea092c12985851a021adc2a5813f24b201fc2918474a5ab019c27a8c5ca5a70b643b98795146a4b467df8e9ea59f060405580f29d07231c7414e498b163922895c1e506c20c3a50fc8bf2256287a966c81f0bbe17742a4846ea517004494552cb879e1eac438401f85b2007a964c57f1d9e382c32252c78b6216ac05b85e5258b332c17852c38cd215fc692886f0f3233fc0ab81611d9e191470585b0a5831f6c3ee8dae9fbf206462e8a351fbd4afe24384db0a2a11d295ec06724ba497a95dc08101061faa95cc52324b936662b88d98a56f1a342f785baa56b208418552b383b230f2958cd1f0c024192957c1e1061d4ab60688170a5571b0c955524d91464932955c6c100a94aa60c282df07323d541388256a54f03ac30385db1e9a3aa42098c12a54b4a941cc4cad995a21cc1e68cfe86af03ac1ab832aa54b0a8419a402b8fc200aa74dc5fd1d354a8e208841300254a86104832aa53f16c407d85aaa53b0b041155299a50e1b0c94c529b81ce0caa94cd2870d82003a94bc3ab08554a561ad929380620472946d289251925de4bb88f4a5230fd41c9528f853a204a946c18b0a9a0aac945c00f00262712944c54d03160aac008528781de16242f15285902a203413c82cea50713f486352818026003c00889e8a4ff1d4c572527d8a4e019a93dc233046209d416952798fc6227a93bc2d7069e2afa93ac067093216aa939c06302b615d438052718c2644942d6526f83be0c2a936c8d3112d49ae0188623024149a625c85daa4cf102c44f4ea78d563a9a932c36f08a2114c163815f00cd498e3ba877103820952930c3571a6921b677288990fbe36ba2f0c86d0bc1497e06683088bc30c240668a288bb7176c2f0525d878e0f140335259a4b2190292dc57f1ba2496631f813709ea019a92bc58b0b1a269292ac4291a4e0bba660c8290bfe33027a8c3c11ea139c63398e70a4a722947a652518c2a3512927c85d10b62cca926ca31246a4922925c6151dbd4926438886f0cf636ca809c64b0902404c711524784e209626a3c3c9103a0c1c4388d4704fa149c3d852459172360a921c1d7060d4906439886f246b1ea46d94e119c222b72874c81b21d14806458881b246a1f843ef8011080a480291fc739172148f61278010a47319cc29a52359036485c44c818b0d66100c00852338d8e227a916c81b005548ae5c892298e722e327d9d229079e0f447d9522990460c3491185a319fe21da913c3970306050a911c82301a60c32910c7eb113d486e1db83b500cd486640f872509321684909c87724230f0c907c3c100cd482e439886f078633fa7d9c81f00ce33fc7d94f9b81063e6a904c3c114dd317e62f8316a40f228c7ac520586b634a2901c74517213d8645d8f609a3f15f45c6857d0b0616044f4881f0e7e1d043998b5f15ba2e2c135c1d91a3d09961358264a3ff) (ReplayFast.packedGroup 6 0x4af61b192bca9a7003c62154d190460e627d6c2df1f59475e3ee91d69e7b4c7c79e53b38cc24eca8c4c0131b5e4622a67c4fb0fb61dc2a47c3f7291d533606885b0a9970b642bf8015027e318c06594c30cce079c9c3528790624a1ca6254c9a2be47c247cc27b23e107de0e381f711f1531e27b807ea91713dc0094df980ca37e2a42d48b0bea5212a62c819297a178aa61c6470a323efca60ce87072e0a8c12b54bf84f60f72043c9a5010e272aa5ec70d0e1e00eaa5dc58b002604f432354b98fc22272a5bc8290bc52c465889070a96b208c319915ea9671cf457054b19f7e0b642a94e479052391aa57c6f908a952b656d81fb162952269c382d904de5222a55c7d9183951e69e6824b0c6a13eca4f915f28f20e52a54c03f0076176a9aac647293e457c1739354a94f0b2c90d8280a94b09c43bb54a3a4360e52a50cb2d166a2cbc5f08b389a2f22e468b4c91878232429d5c2d72755527e17282470731525ea4b8bd6a93b1adc35d8012a29720ac8a54cc18bfe33023f6c54d0fd9526e35386ab0025526616c8824a92f2dbc3a38bbea8bf517c5d6549585b20ecc1b2949387220a64228549196d21d3c573548f858a1152a46c6bd28fa004a9edca0927b5522e5ae85f916ed483e43b848d241d4cde99b8b68a9133efc1c8548784120ab2a42c5f716c54cde5e18b8f266e376a5fecbfd06820d0c56b54838a7e153440954818b1643142659401002551fe413889aa8e30b04a38547d904e22a4772547b8eee0e344124f2985ca3ca2a3cc2e7070251de03e88e4a8eb1914a39c3850eed518e1729462a8e3081415653d18fc222c49e8546f8c7e190428b813700cd51b659083ed16a551ae12381c2a8d32f2c8bad17515dd47468e88b22a8cf2d441f68b1ea8cb51345bf546384a60e62a30c2d907664c0aa2fc65716f9517609e86ab0c85516e99d8256a6534ca400853018d524c0296ac7d925a95166180807f28af1dc4a0087eea8ab506c5925453966e2b5439b8b389f2f02147cb4dd79bae3ae2a28c57f246e4b247058083262d513ea0084cb1ccd295e5db8ae516a2295c581535395c62d3c8ad8b1ca6970b5c1a99353104a06dc52f5009a0122d7c9a58b72a807500c5bd540da81a2e529d0d3a116b151365eb8657175d500ea018bc89ddb07ec776544b8b0a2cc2a24c5850d4a18faa23c32d01f20cd2a22c61320c9510e02a8daf0655510659e87e9160d50fe055803aa0e341c45a14cdd8b0a3372a1ecb41166a195c5975439831250e2974d2e917b950ee9bb8bdca873060432154338d5650cc321543790b250d64268b40a86705e43825431819e49c2265c4fb099512c627d84b0a85f2cd434b8b30a85b2c341a38b5aa85731c442c928aa8530b5c1a78306a84f3e6431f542589f61a9c31f45c5968e2d642e28b4ca847190432286bd1c155056411881b066a0154a0a803ca843214c598541f801e04d4a0ed3f300cd506e58994198e7e2c7aa0bc7d9113947868f08c249ed3055c7b454159046206c1058334a8272dec5b98b7722462d72a08cfeb1561503e59f8aeb178e2f545ab915b164950365c4865716e5502e70593eb0d7a2272a04c201280f036437440a3814600eaa02c8850161500e32b8baa9a6f34dc5bc54018ee20a943bb53ff90b22ce29fec00f00ee004496c53fb963a2c0419e82f0a7f3003c03b80110e66268a9fbc95902420db40d353f590a62cf29f9c7e5048a1dca9f8c13b00f54fbe5df93ed8e662f229f5c5471c154fa6138830ca7cf1aac3538010a7cb2cac1f68b0ea7c71c4c91e8772a7c31c4c1248776a7bb04c409d93dd00cd4f7e071803aa46f18fc91b8644a7bb417c03d53dba62e0c329eccb951792376c5b753d786a20cb291bc185262d298e0928a63246e04829ead103093a148c31f53d38cd236ea9e8c2c510254f2e00781408f9b197c6dd47bd8f9a1f0c3de8bc28f9b2f143e68bcc998315fc66088292796177a9d1c2df105620928f1c40705be478a234c46908ca162c3bb931f183a0e2c323818b27454f3e58e833d16014f361258776a7971adc6d7538f83164e3a9e4c2e705ca30fa9cfc8210e264e7a960cdaf258213ec3ba4c138d724c346098ea8a61b1ae4986538785b24e1a9e3d31f04961dcc3bb84fb0fdd4f1603f87eea7870e2c32353c1830e36ba9dfca19078234929dec62d0ee215343f74e039c062c2a9ddc62d112a1dc29dcc853167d4e462c59390a76f20bc7665391802e13f49c853b59172288a9d9c66500cd4ec65af8b8d0e762e429d7c81d05b60b7461f53ad96fa21545c253ab86a20c1a9d4c16302ca0c3220fc083083d4e9e1a79352a74b229c51153a38a9a004a9d0c39d272d4e7e05a807aa73b214c59b539ba4ba0c22947c2ab251d107e042841ea733176c6f78646a72f2d045938b5917922f5c4b98aeca72b0b84171807ea7272ecc2f78b94a7234e2c323538f8106060c7058646a71b36cc761538b82b2060c0a05389a16e0f041e1837d00ce145c3bb53879f7e0c329c2d15d17b13d5e2c68f57001d4e0e1558fc720514e06631937fa6aa18fa9bec00f0a8a42b62c690aca6f72cfc9bcc85317b54dde5b8873f1795399616e8e64a6e34dc49bacbd926e72bbc39e8bcaa6e344143f48b3915aa1cf459e536f8c1a17622bdc57b0a9d074659f8bdd03a22baa9b6d3631709))) (q (q (ReplayFast.packedGroup 6 0x784a14560d8a96151c23a807eac172ce439f8b2cac13197caee56039b5a1d843329602ac0f191c9f093f0ac0b1bd46914f6f8fc63dba753d3b31d4e18fab01c1310c8558060d08700a307152c8c14edb81563b6c32395ff8a321902a84cdf909fa3924a849282a0a7078c8295465a8ca53bc39d9402a83f4f8ca0f807cabfb19ac8f88dad20a609bc3b94a4b89f6292a936c82f24da227aafdc4052bf3214c63855bf905e226c15595beabef13ec53543d9942609c41ec55f582fa061c09151a1801e00448d089a2abe70d840eb830ea7370d849cd4c7389ea31caaf8c403080a29daaf7c2c7089d3a6e4168e9a9c6b018c2938e34abdb1f84201889cabd31e8caf455eb881e01eca97c58d2a5d57a645193beabcf1e9c46a813729e941fe38594cea0631f643c8903120fe2032af2c17902a64f2aaf1c1e723e25332af0c4ed00cd577e28c8646a95b52b418b8b14abbb37444ad8183262d576e385931f0ee60224392550589f65754a828c34ab1313ecac455b58f2656d2aecc2a323e618b48a455d791461f643c995b5112d575651a94ceaba720bc20984111cfe534a78ec82d1e3921b616f886c839b20bc0e655d1970617ac5ca55cf909e2e52436c40b105e21b48ef55cd8022004c4d155c7ab8e2d92a64c62f2991572e00b8500ab9337e4a61545fa8be2f42933c82f24cd570e642882f2b85571e5db8ddb1715571659c8b311bb62cb2ae1c083010a1f7c20a889c9c574f2c0098e2aab83104444c55bf882629daadec1a30e0956ee1b684569de3004477855b9881a31b403e4aab905e2aaa850c853165a273c6b58b39166a448c598483f801e20fc85052db8afe190498b85b0a137003c00992daa0ff41fc35e8572a063018c0329030a0ff1f6444b889d103241fca67909aab6b56d450c8e26a9031c4427e94809d0b207c09f8e851d2556de3b98821073156d603087d9103246fc1388e28a5b74b6c4ee52d5903a0c22818d2d52062019aad9c4050d7e2272527c58b149d5086a108b94ab633bb456d55af881e4c9c009800f13c556b6aa58b6eab57039401d5031903213d481851fd911a47f432355a9819e468a38cc7190b79569e05c8022ab4b282c33795a392d221caad0cacb0aee15043b8559f84963a4aacec13f00fd468e2bf91a2ab371a5c87b559989ea4842acbc0cf225d56565a8834716050aee3d08047057646fc3bb85470fdd275609b89d525a1564e45f8e2cab1f563c43b559185b20efc6a6958fa69e0334505558d8aee13627d5cfab1ea5562e0f08066ab13292c92d53af975617bc5c652b98c164ab495c8489275d4ae6956957f25724c0a94ec2052539561e19e8318ab0b094c0e1558382b605741844f1f903a3c7c9d75581917a21e422c819f145155fe30b9064aafb1e54aa3557b83d606dc0d99540aaf3250c6ec546b85ca51aaabbca352aad55d6aab928b138a0944749557385ca0e5a82bc18b20ad55c615183929c6b18fc71a8642aadf090c1c8556d8cd228c48a4886f145237dc0ab92c912b555ae3d583cb10f14536009914c9f8f28d43ee8fc6aad3486c1fb84549af335e44e8556790aa2da2ab2c57f0b55558e50c862d0c5e55861e0824b279a20841cb555f81220234371515385c2454aaaec85915e53c4e4188f12aab7486ca90553b8f2e54eaaacc07f0a01555e38994cf2aae0042941c0190e224a0aaabc7dd27c555560ea82490501554e3ee8010aaa30db40d28458aa9f1c4427e8a4aaa9b214c59c554b90a62cb2aa4c137276653f40ae8704aa8f13d4180554589ea550e0b18066a9af278c32b89cc9cdf0b9ca6b8e6f001d550696884f50eed54fe09b8646a5a30b649688066aa7b207c31893ccaa770eec164824b03c20a02a9ccdb310e554de1258a18aa6b534c09e915f29e954ce35d8251001d31b638982e518d954c61808f2909ea486aa97c2e729ad496e8f8925aaa5b0b647df9520aa571e5427a856d0926199c2945529811a023c2175527801e4282970d5211ea24b82a92cdb310ed548ea088aa50bea2ac2a90c393072204dca8e551f9ea2546a8a7c859229d293e3888a4ea03f497416b83f5203e0e44a8ec24b00cd546e50c9258a35b09bc8d65519917621e277fc65f1dfd545e25b803eaa2b32046f95513aa26079c50c90b6aa2709ec3cc870b03be36cc27a90c6aa23079ca87ca1910ed543604186ab08e1542e3d186630ff5542632381591b59302e30b8c0a9aff07943858d7f0e49541e066830e981715fc605550582b2191aa81caf7067a2c4a75ed2571d7a2692a80c57f0cbe5112a7fd21b252153f692c864310461d9c1cb54fb9c1221345e48b2716b21f0c87b54f9876a53de1398390a5230b7c94854f5a3e23742a77d4ef16dd310e207840d001e310aa79c501215953c609b83dca9df2d7432b8b62988710342078c42a98f531c9a34c4380ee310c3a090a0a9db254475c4e7f8d7a39faa75cb6f09522e52a74c7df102551e6385827b278e51e485b53bfa77e21baa73c3c11431539620484070021538e1728399055a04f40084e9385ce3a4aa70cd4d03ce2862a6fc4fd08ea1dc42a59456a9bb0c0412981c309f61dcc15487eea9870b6409f94c318c5536e05185aea9b3162c320863f026e13c403354d7827e318c8af83930c8e47c49d981650a321a22617cc2f00fd53561da8f2f28d5) (ReplayFast.packedGroup 6 0x40c0878777038618d405a8038a5bf22d469287a32e1621bc3868a1904f609dc39392df102d524605890fea0b719b43378a19145221c4823c2771a4d3b26b3e8baa9a4f205c7bb8572816309644508fe304b2209c45088410162210c764947f055652447a284150306349c336866f14324e446d48a0b04e2411c3b48d3b06e6416aa48c259104e2284058884306e25992058c25911423f8c12c8a1b2cee575c41388a11082210c764947f055610540c180b1103e5c2c1b986212922514ab85d63d0f4634eab11c85d1609524642e9491177102c673f95d7082e191cb11866d0cde02c42808a29003211cc9c68e28ae132c8c39e8b1eae0f5ae459c57058e862dbab81d645179152de4148ea928fe39fc3f094b6ae035c043a1873b15d15c065b5873d15b15bfe7db81e5046a08c41608212adfb249411956fb8e762cb2b7cc51b0e3d5b36b668baaadef0794a1456f58e163b327dbc1df1f6d5bce39e8adaade359645e556ef8a461c7ab75c43316dd4c8621f823299f7186c6db425984b25bac5a08bc926422f5c8418827115a33ecb76c73d15d94c86b7582592642230c413947f1cfe57c2b75d6eb1f2139a63108e68add709648d7c827115a46bab74c73d15b95b9e4618ed5059a134c40b56e58c423fcab71c61f2d795b8640e8cbcadbf2304b6ec61f1ad15b6e415861f17cd5b6642c8bcaa6bf4d7c59650d18e161e4438f872126d64342b5ec37310955aae40d88190c82191c9d9936b0f4e1c7ab52c8c10c3615c442087070dfe20640d093b3142e235413a881684b35af412c9320ab7f438c5b74259ad4a5af4b55825925ee209cb5f4259910622a43f087df2b7e096453b56abad7a4c84b5e8b0b1792209cb55939797ae4e5c42386212daf1cec5b756bdaa9a5af47c856d5a6d61c7ab69c73b16d15b464548fe2ad9f209c4548d7aad7b5af44298b2d267e35d49ad56cd96c61cec5d756cb8e762d12b64c1df18795b1e9b596c5a80202243bb56c391523ac2b5ed6bd1f215b064678ef2ad7f0dac79556bd90a60be4b5dcb3d104e3cac1b996b98e7a2b52b5bc825036a1c82b5ac3731e550be63108ede84b322a4a3f88271086220c3ef87e11aea38bc10882f9103e208c2c6858b00f6077c50b825903850be60c1938f0c82191c28c85010e1a209417c8722ac47190432385190a025a1cb114d999182186c6cc884aad671cdc57447cd8dee1f32b58c81b0c7e19041eb92cf0c3601146c886fd09c136e66dc8b90ad5f0f5c26b846b0a8613026ccc8c10ae2366437f81150f9b138426f84630f995ab640b88150f2e1fc23a7cae5176e1d3c5b34ced904e33b29cbcb5916820e741b9835f272d5a96b568a9b2a9a5a94b56d6952d5735d499f54b7904e161430491890306061ca5b8646ad53104c94056a78e622f02543ca87177d5a964299656ad472d3c39b8ad6ad434434a1a569f951e2efab4ec27b00cd4c869908bdead371ba42dd569990a62c2ab49d693165d5a5e5018b6ea86b50d45a15695a6423e445ef569390a62e0ab48cb3910a62f22b47d68b2d1e1a22b45c5272d155a3e0b2815f08b15a3651a86892d17147c40b5689878e058c96a4ee7979221345e54da59b4a3b9ab03d2fb27b14016b368bc49a4f2284764886f0ec2190a52bd0051a4e295a823d607103e1dda776cae9167a2f145dd8b0716aa411c77640b181625a1e00b858d2c4e191ab42c66d143236cc13e8870ad073494b1e8db2ad031d245775433916e198c716886f1b66146c29094331c69351eb3b88b906ca351c6bd567f8e6e2b52b3ecba92cf71cdc570567990b22f02b3bc8b5259628649205235a46a21ca51eca3d1d714e869d08b40aceb003c4d156738e6a2cb2b38c73516e14dbe41485850c7e42c49b7566fa8822f62b36cc8b177532a66f68ca8acd70a9c109514597ae1f0c5ef49f397761f0c5e0404793e609140239144a96f42c4a5b56698a4e1edab33c07b00fe01f47155665904e51fc44b9357152d4d4e9a98b36ab1b00fc03f958cacc71ef43dd8bd2acc315fc32f86110b55456e5708b1b22b62d32b2fc011269959763069648acb700ec64c56598e762dc2ae6c00f2b99595e85a8b3cacab21545dc4a6381a20dac30c8a62aca720a42ff9648aca320ac9a54d318c3e34c2b27c1b1007959262c296490bb94d2e1a986c905ae4d2c412805f0e22028ab26c8591709592e3a18ae6a6474c8c5bc56498bb242c48b656478a8645b2b22cb6f2c871d0c57656418fc658bab1fc57f0cd2105ab1ec7ad0cda21bab1dcc8529a55826b04889cac0b104c03a433b86762c22a24d4492c0a45b631f916d0c8d58e60f18280ac6f229c6905635943218c43d093e0ab4f02ecad34c7981b202e463c561bac26586cb0e94d3034e13ec323835b01c64c5c7985633903e18c4b18cc7314d558be201840529a558b63d781dd0e4958ae42e8bccac53217457356278a8e1402776cb5516463bb4574562599fe21dc392827b07a54e9e0f293a6ac4700643868ec29413229433196132576589440d858d1c5a226c5049623152d589633188a5082d588e2a38642ac43054c0d3561f96a60d04590535781064d5ab0ec82f0822227ab0dc82f0826227ab0cc083002e13dc0a08646ac2f42dc320827b02ae019ab0ac7610a69584e33188a5242e105ab08c07507c23b4ab07ca1910d6)) (q (ReplayFast.packedGroup 6 0x2fac33188bb0e6a2db42b8861d0dfd5b1e24a80669eeb18742b88f74abb71e4445787d9113a20343b895db0ae24daab57c0b126f5574e41795d3113509660588b3f20fe096269fc56d1a7d5a6e05d86590b2d598e0cc8456a0ff214c5ed907f0fe633f4b16d3a517d54d8605d8596a0ff214c5ed8a1b17a909660588b3f10a602c45e38b3f05d609645b68bdb20fe4d829b6cbdb278a2ef283fc0b1167e33f4aeb907e9c33008470c52f5a6da4bd21f2c5ef07c94fde02293f6a027179c80953898f324e222e5c0150b954aa60c592a89f030f1c7c0402985ca00a2ab0c7a12ac14e7e388939eac371fccb314aa7905a2a9a663d2c3198d372645d92cb1482490250fc8bf143e372450e52dd8632036c06c92dc8e33179c38c46d7811a1b5a70ccfeb1c314e36908938cac27004c9fc518b8bda462a4eac9d500cd578e2bf95e29cdf04fc73753f78c2e4fda51ec3391479563601c958caa930184aa451df905e477a5f0c5f317c1580e2f3961aa0b7198c82d47cd8dea1f322e5c2e30b95524e1fb9492a9830b64a6054d585ca53529ccc58527314ff600993fca5530204954527382c649ca71bc7671c6d3e060308f808053094c0144d538cb2354a2c7c5e70b1d456616c9158a343004c8d055fd8d56580aaf6c70b2bf9541635e9504ab87228cae1549587ee5252617d345185d529e03294a6a9130194a4454518b5251429cfc81f273d4ca61729328a52b4a5408f4e238c96388a8bdc6b922f539d64638e74a01b331c8064f1f90463c7aacbc6132b2d56a633595a89f8f01847e352b98afa4ae22f4c5e91bb556e63f295b8a50f207c94354c5903e53129bed37d18c54e469c88e48a4870b6c9215299905a4a6281fc583207d4b3640c92cca56316d495852a78d5e4a9a80ec831203900762f6801c80b3160c02c51098afe442263bc71318ed2c461bb8b10aad722f4ab55565916257b29a4c70f2c594a363549612a4df19a4ab24bed85d62fb21a6c34d2691494616d926ea22320ac9284ead810a3ab2273c50709cd3e4e44a928c9edb05e47b64a0188ca280268ac27f1f25259e1b6896687cb0f940c88d14a10b02ec32c850a92930234047843084b3096484280b117622c245ab8cfd20fe44444a4561b817619644c9511196120cdc8888bed15d620bc022969b2d5e163417180e3065e0cc4209841100ae3d5c3f1866f2c355abe4e587110b16392427e866f1432191c8b68a0b01aa58649f995e51e615a6e4179153040e104493d46d783221b5cb4d565d8d3259360c886de92932f541ce8b8117262f1c5f5870b0f321c8438f81c508ee122c24a82ef1292331477a86492c2e16344e581d929231cf457550858162421459c8b3f26f31ce459e508581624de44298ccfa6ce2f223e9c26120dd09660588259199e1e4c8428b39167e2cbc59a8b3116562bcc259834713a232fc4a18733166e1c2c839871f038a11dc17791071de90fbe1f787d3110142160588259199e575c3c98cfd221a5934b2e9491210959765a8965d2cfb1ccc5a7565d8e1641cc38f81d903c6122c24a8a192cba2782a48d49116061ccc580870b20e61c7c0ec81e3091612544d38a192cbb1634b0b5491868e41a44e889431be60714839885922172f2c3998bc099fb21645ee4ccf84b202c467e8b39167e2cbc59a8b3116562cec57984b313a232fc42a8b4311461ccc59b87a31a4a21bc3248a191dea09ec6674cfd84b233f4885885d1759442e885885d16a5442eb11907f01622f8c1a3883713a2250c6f981c5221621745c7510b906e274465f885d21fe2f0c3998bb90f46389c3938649221541fe058907ea867228c41795d30df541fe42e8bce99fb21745be42598fe602c467e8259267d33f65f18a99167e2cbc5a08a55166a50f45988b2b15e60d1c66484b313a2326e0298dea84b302c45f18259063f214c5ac42bb8f2241fa12cd69926f20d1c41b885313a22f244a18df3038a1ccc6ac8bbe81630964b3e9491057602c4414831f19fa597218fc2592cfa524415d80b1105259742c28829057618242ee884722da2b2c18f83d70206418a18fc8290e161e643908f1b015a0c7c0da82e885773d1445b8663286638b443784171dee282c40d815702ba210432187050c3613ec2ba40b184b25244b3e82bb01624f14b8796af2cfa0964a4882bb01624f1464d970ead5f2d9c3a38bb6993737b464d53c58e161e6438f96c70e4102c6a48967d01620964b8b8fab2b420dac31096af108e286443588671032207496a8307018609bc0ed8c510ee601f49e2571781620964a48967d008e4dc2b53c39d1bb10aee05894912cfa09645e58bd905765a9cad0c70b0f32544c39042bb816259f45ec825929224d64b78804786e6188442388191036011c3cc871f0e4212540f18a192c2d011e1b98621108e20ac40c80451de63d14b57866d0cde2864435886705765554ad0804709c20f5c3bb498d931a2edab89c8230b1a162cb89964f03b200ec1985715ae2618fc9b587230e4e20843d68fb4ae27207c2c58c3cad5f1884423881b0c7e2b2cb574f5b90d23d6c6d957118a361ec2b87c85916795c368b38bcaacfb096445a94912cca3f8c9e956658e165c2a9e9c793116a21c48a48a1904e23144331905b19ce09dc7bb84c1101e1f7413d93d31de6188410888411096137440c881b103a) (ReplayFast.packedGroup 6 0x1e2c478869511f608041f48eb9129e250c02982eeaca302dc5018b710dbe063c7349162ac832e149778bb50cae264c5668a891ba62514976962fab4e0bbaa48cb2921c62dc2a46c83519fa209ca3e88a91cfe524434586bf291a29dc0078077201e004494089a329ae280c17c9644a92322a4a3e947f081e524453b553f89f654fcaea5623909a29dab07c081027a190432385191ee237e4344839702c639bca5085010032095aa50c4fd04a601eaa48c8a928fa51fc6ba9327081e003c0098fbaa06302c4354903115e62d0ca509491286d423641583532119528659c8b372cae35a4b395491916e5a0aa03c70b1a0935a6460861b1ad1423630d8846a06340c405886a9211a198c45b8f5321fd4236a0380b0a06302c4354908c9cf7226cb2088969b8322c46e08e7f1ca658bc8184dc19162226c73f962e99fb39ec59f8dc119f949de0f290d59f6e57126e0ce7b04b22c2486a8bdb246a2f545e394a11b8249dca4855d99432190293bc82f2d0607941a7960f285236cc43495d91ca6223493b55d98e4e1254b8a4dc197aa37045758bc703ca0d9c7db95c5008a4cbaae2c23504620a6c10954a19cf6096458490d517b62fac91ac8a32596286491a8e26a1ab39ec9dc4eef8e16435273dc2591cf63bba97ac77301121c82841d4b3175d39ee8418e7aa1874bd45ec5083a106351cb4a508386ca33b26a3d3b51e8a351a73dcaf3211a02c457988270d7a1afc4568e7b152622643f296229f2314b470c4eef84b23bbc59c96d91672209c5818853179222846bd4eef816209648418af31dde3e4459e90c316861cc4a1b9679166d430e1a9882b01621af435f8c71082249dc861914b26760aa444c88a1168259447d34f91acee2d047c886bd0d7e5cbc6384eef96622cbc59a85e7165602c43458b0f1dde2cf4a508b430f860fb444089f71ade5714b8e96b8a9433bbc59e8b3101621a2c41395d915aa1d2459b94a1287a2284b4154a1966a2cbc2f394a0abb3209c59a8b3d16622cbc2f3836910862284a1e94a1ad7e5282777c0b12cee2d047c888270d7a1afc4548eef18e14d7e07d8846a1070964aec908d21064d7cb3cd5a121fd4d7e12c935f2bb259e439896d790b22f62841d0832bb34d7cb6b95d8ae63104493b56d7904e22846bd8b070e7a3ac456855d9a6be209caec5651adea5942b4cc35d1e5557664298b0b17ae1cf457691932dad4d4e3989352a6bf4d7c841967721194d7e05888270d7a1afc45496992cee2a4c9af87e12bb2588ab4cd6cf2d315cbe413841126bd41fe93b965084b309643a78b3f20fe1aa467e57298fca22c41628791101d41fe3a78b3f20fe5ca2b57d3a52d5d5ca63a78be317262cfc5e38ac5146e09643458b5719fa0e7442986bd0d7e394c5ed82832e5221745e787e50e161e649f193f314324a0c43789cb110a026c8668b2507c25cb44a090771bb15cb66238d6b189a3ae42dd972b83fe1ba2950c35b25415ca63a78b3f04b233f44298bdb17d6394c3f088a310ba2f3cada9727abb200aab92c663116e1e6443757218c364eeab8fcbc10f322f4a9adc5e916dd363e30d88c1109615c46c788170e42004413a822703d11d3e12c874f0d524d6cb6c8b38a6b709643a786a92e3e469c5a182eb286e198c45b886f10e609fc1e9815d2e422cb49ad91c30e6a2cdab90c8b72e462cf487f879921695c7e12c874f0d521a9cb90971f116e198c437887304fe0bac77b83d302ba5c94b9385750c3e1c22b93c8b70c3621649ddd3bb10815c9645b866310de1e4c87f57238c3645a2b90c2590e9e501e3549082a77701044254d8f918215c46c7534191860dbca034eef8fc24d7c14e8fe71b4b2054777880e8e9f09646d28b392db21afc35e8077104e2ce44298bc90e9e22845e2934110ba2f0c3f287990e1622649dd886ea6832ce44298bc911422edc3a48ae50e8e3bcc5b3474f9792209c8e196bb05f21d3a6d2cda5235e5c845a194351e8a4d02b90d1af21065c7e7a290fe953f100c54f508390a6420ab31c85314ed501e1668f790d9a062cb315397904e100c9af500f801e004c807535f915240c63f088989b4b096434590311b4a4e5c5988b41167a2cbc59a8b2b0bce4d7c5a1940710560d7cb2b8f2b278a43faa03c7c31532285458783ed067243dc4fb89511ade313418b83190b7608040ff9406a6bf2d0441388a11fce3ac49af539784b236941759397221a5c7442c92f0ae3b18840228fc30d9a06240bf8d90a72f09646d29031104e4e5c4508fe71d625c02b22c00f002600444d85453963a1cdc56952df8f321c2c69d500f8022278a6d2c259206236945a088b523862cdc96f900f2ce54b7e5a088272d76514a807d1c3201e4b7a7f1c70b0f224c7a6d2c2592062369484188b523863f8c96fd3d321fd369612c9031104e22a46d291c31dbe210c31083732c89369612c9031104e0be4b4f96bb1b49470e45a92df23865c2ab5dc8b51d6140c6818885316623e445978863287a2cd42f3868b167a5aeca50571b802e0064174567f8a4215da818c86310a62cc4597943d1f221a2c431882711524cfcb3f9031166d59fe5018b2d1de659fa818cfe720615c6616381e312cd5c5e13d8726ad5f286c5f5425984b25abc33180b1167e5c5c5de9719179e1e6429a8cfcae33217459f571784b25abc0588bc70e2e)))) (q (q (q (ReplayFast.packedGroup 6 0x3c42ba5cc371ade179c0ba873b0fe6071c219883519fa0dccba594910d2e421c2dd80d709465d3c589882b05be559eb898d5d2acd5d3e1b980450c4236448a084df157612540418576ae97179c6e9831106725d2c5b896b50c422064ba3d74d08ee3bd42cc8649016e5d1aba6c0452282138429e8dcd0aed5d2e6b789510d2e473439585baae8f0dccb5a80452e3a188440d8641259e04820e3c175104e071c39e873b15a25ad457b41c7906a33f42198f03104e05d40e3873d0e762bb4ba2d6b516dd071e0ba8433104e30dc0e3873d0e762b84b5a8b62838f0eac41a8cfd0fe625146e98e5908ee1cf439d81c72e02438c5698dd9038a1c8c385884f15cd071e41383732d6a5d140e38b12ae8b0eac4a28dd9038a1c8c385884f16d13c4656c90e315a5071e16f840b2e260cbc9d180e3297905d62198175038e2c1c58691c31e21071e0ba8c370866071cba28baf23862ecaba2cd6f12a2374c2f38cef2e89071e0e3884d1769071e4318dd31cb211dc8bc8eef1c1105d661b8433106a33f44138f0308f205d44db81c7175e51f44548e7f2e7245324dbcbd715da1d0c17c8b6e838f374c2f38cef08f226dc4a889450756195c72c908f08ee5d1c5608ae92e02438c5918c4d1bb207ec0e38eb907d21ba439757479dde0be4b9fc84f2c97592c5b44479904e5cfa0bac8271ade374c1b996b51d6240244548baf15822f5ca2692f316d639642df847901ae05d46838b2282eb35bc2dd86950b7e05d46e9908f19de26dc614872eae8b5d1c6b789512e895d2609b8398ae8f470c5608bd925f2448c2dd8b6b095e12b4871973516455d165648bdf25f6581c2dd90e3095e12b4b9a8b26ae875ad43108ef3008a206446784e110121c7ab9fcb0728fa22a473f8a932e731afcb1ec40f113530de41a8cfd08662dec61b963d1e0a2dec5c2873d15b61cec5ae87f3008e5a6642a8b7cac7b58f461b564199ea0e0ab1ec8270e7a1cec56d8e7dad6a2d7232dc55b0cb61b7473e83829e072284692cd251bdb58f49084c798bca46da61bcb7f23862e0c78189f3904e51f44548e7f2b5e403c35f947e886731e46ea8c79186e10cc41a8cfd2c8237b45e08bb7169e2ea497289f317765cdcb4c89f710aa43dc4408bb9163a0f7c41582df06ba3d449709153223e0cbc1968a1909ea268ca1c9738ad332e2c2f38ab5144e2edc4a88d6f2b8e16ec25784ad2e6a5a6458e573d89ea551c85689e89bdb31e461b84331bda5cf4b9f82ecae830644370573f8e8e2f2c5b38855008e2f0ab9ec7311bdb31e45e28ded2d655cee1ef91d110560b7c7a892e1223e28643cf84f52a8e42b400d4ded98f230dc5e28bd910aa2f346f68c79186e10cc023d71d008d5a664159698ae7308249be573587da0ce496e4c37886631e461b8bb717761cec5b297352e6f1cf45714c37886631e461b566d9caa433261bd66d0e620bb461b973591423bcab36c8a1178a5acc779966ca9cf21bca738870886731e46ea8c7908665cceb3c8a9a886731e42198a9aae575ae45f38a772dd7103c4324433904e31e441a8cfd0866569cb3ac84f1771569eb5c91d38f0a2194ae68be7add60b9c09f91d290cb04f4a3196508f0b1034993840f002659d2219cc791a6e209c41a8cfd086629d455c8b8d17562d44a018bc50bce0eac3c2886513d6374c4a28e590b2e1204ad38b671bb218845f38b1e88671cc4219565181021afcb8a95eaa343103420780748867209c5c88baf16aa51341d5843313d6213c4328bcd0ef65ae4b28972b23421f9412896eb027e56dab95c0810d7e04f4a97946300365c5627e94baaca3103420791a088670eac2f38a7d104e374c4a28e590b2e1204b28843316d55bae3f282512b721c44b6cc4fd0ef15ae635e84a509f61f8c61d9345268e191c6fc966907161dd2ad7c40d2b5d59e64269384ace72f345e18731177159465918ac12b4e3762b20cc791a6d554e6fc966898f320d467e8c79291b22d4a04cf590cda19bc9088a2910e131e6a46940918f20214041948d106a33f4b288bdf17922e0c5df930509f61f6c61d90e12aa619249be864500fe04dc38895d4aaa74bec5648a8514762d645d98bdf172a1fccb399679164d53f627d87db223e30ec03f4c79a91a502441a8cfd291a31e47cb86cd030a06240c58ab30d161fccb208b9517be2ecc5e48b8316b228ec5428ac9177e2c9c982967928c6192487090c509fa31a41738f5522be2adc05a4ab390560b7c1978ab3066931e6a468c7928132c2c4268b0ca0f731b488f89a698f3523441a8cfd2ca22e545ef8bb317922e0c5ac8bbf25f64c1463c8b2710560b7cb39911f0c92318c4ee94e518da554ca314c799aa6179c5648a8514761fcc1f683392cf2192432a8c631c9227740d4871304a650244b189f707de22043dc87d118ee1dcc030813729fa0e6c63c842b2e5a06444a0907aa8130ce44a88d6f189a3ae418c94090b7559e619c83ed0bce280cb3c89ad13ee1b74b2e83ef11021f4447d89850abe05344c58c472e5a000c96e56799ba625446b7908f189a3ae42dd82012e5559ce41592fb172a280cb755651a91a59064269640aaa704f4aa9511f8e22447ab20c7f317962d6c5e09641165220ac1af8f2b2ce159065c28bb50756195c9778acd151228fc5cb83391326580cb2089ad13d65974432878d2ca2) (ReplayFast.packedGroup 6 0x1b744278551085a0a421d6c827075a1af435f853128fa2f9c2e2c84f179914c602a80131b5e3b4c7d6898e885b29e453e88a922ed0eb6441926716450a467f586dd0a623ebc3eb4021904e20d467e87b90e2e1eec2168021160a1c2c5f382910d7a3982148cbe7113e225c2078a93149613ec65540218f8a1f1c32b85e70f720eac19c85c51ba625446b78021012202344a491010dc500862f39117189a39641d586570672264c05c80212c0623fc4b8865b0d16227c1ef8eb903fe42243c483ad05220e0a32dc6570bce2f846e780250a22196a216c7bb104e20d467e87b9085a2c14578870b05be102c866907a885b1f143e387bb0cae179c3dc85c51ba635bc6778e59211e445c23b87cf085a1e1c2de870b0d16499c59047cf812202343fa91aa8f0f17146b791170f8a1f1c41387b9085a16f42df868b0d3212a493386e9162606a4b5a9024885b0eac4f881912cba05cc4d589b319ea23ac21683828b8b27ac3fa8382838f209c3dc81c717ae51f445488831cfe1afc53b41c7950a2b24585882710f61ee41bb86250f761f1c3e28bd10e16171459381c712a23134470890288c303642df41c7961611844f5873b038d171616f840b219a447c63689dc88ff30dc41a8cfd0866011c189847f0f0e21345868bd90b8a1f3c4f58dd31cb211dc777931c8f9f195c1c1877b186245e22e2cacd1512195c2f385c513d627b46e98d6f135e396484785372cba11dc777949117a612a43e789f10b7d1e1e41a8cfd0866011c18987b9228a2f7c8288f2d0e163bbc3c882bb23ae1c8460e87710ee629dc24d8a4729421634173971d2c1d11fe3f987c70f8a1f0cb0d88cf228a2c3438583ab0f0e374c4a28e5908ee11fc74c8dd888ff179c32b969b159a2a2451f8b29292220ac5f0847f1d621a648f08aee8f0f195c1d58acd151228fc2f389ad13d659742e28383184a0ce43c487872c06236a189c7b923863c0c4db8bd90f7a1c2c3cc8312936f3c0c8e187b90e2e1eec3e1961b2e3e1c2c189c3132daa1dc2023c433106a33f402389b716b221345ad882715a2421a661c82728fa22a473f91a100ea1afc44d4ad18e162b448d086bd0fc6292c27d8897195730ec3bc934523f92b465f384a510ca01d24dbd1c31e062d545ad885516a65b2c189c7990e163c0c83a871f09161254a3c82b3a422543a023c047106a21d467e4175a2be095a023c83519fa0acc023817515a21cf423c4175906a33f421982b31e06011c0ba84c308c25c04868973e82eb20d467e843305663c0c023817513d630dc18984610cae0e0c427877b136e264439e870b2c960be45e649b798622b9a189c2b3008e3c4439e831288c35bb44db43138626438c17c8b2286272c4cb688b6a856705d44fb8433106a33f41598b0d0d2e213442a88812b362c2c58283df15e21c2c3cc882b05be4334970911f2a8e269a159c433008e0c4c23082b3109a590a2e2cbdf1652195c1c1882b05be213c3bd8bd31aba438418084fb0c7a5394a3144618986470cb804313986e05d44fb89eb08660c4c23085c52b36195c1c1884f0ef62f4c618c70b13211186a48884d2b7d0c4e023817513ee10cc41a8cfd08c20c4cacd88e6936b3b2c38f872709c209ec13793490e1a3a4c01c43138e7a3c42023c17513ee10cc41a8cfd0626011c57b89b50e7611e24dacaf7161a2134585873b08c1011e02388272d6916e61f482b1085d011e1898433161a213442a8b0b160a470c0234313886605d44fb89eb135a30dc41a8cfd0626130c39d85b9104e3c0c4da8eb1115251345eb884f179a1c2c4c8877b070526461d5872113221c7a4dacf03104e0dcc75888a917ae2c8c16f9713109e35745e645b98e7611844da85b906ba2ca44268b26936b17141d58657109a0e0c5ec877b22f21c2c7778721132311dc0e28e59198637622dcc4c31322448c61885b893231a5c97d8b2910560b7cb898d5d22f116e626185e70b72195c72c84c989921b722dccbdf164e4c1441582df2e263572230d1c317b24be442a88812e762f32189c17513d610cc41a8cfd038e30dc219817513ee27acab3833929de26544a583130b8a0eac32b838305de1dec0e2907322f10c4e219817513ee559c19c8c3729de26544a590591956179c4c58d6b222e311c62689b5132226b44b191c32e861a5434b8b71159a5ad4310804710322f4cba684770b721cbc2df820106263154612826108c2139446d45b98e5616e418d57439fd616ec2de84a3095e12b406b97352e9e2dc2ab3c83519fa524442688552b7e470cab38b13008e2c82ab3c37310560b7c8719566ab7f56fc59354ef8622566c2f38b712d6a188440c94ef17be470cba354ef90c6396423b97428b8b2f7c97d90f6838f209c78196b516de53bc1c1884f0ef62da43858be71ede1c84b2281d92ca105d661b8433106a33f46e98d6f02ea2d342f381c715ae1cf45aa91c316b2171423b8eef210f213c5a941c7969a071c39d85e916aa1a5c5ad88272d85071e5a685e7168a5ad43108373103620744138b5b2e3a1a5c84385bb10aa035c2518b532e9e364415d91c32c1e2aea0bacd6f186e10cc0ba87f3038e5d2c57f8b0d0bce1a5c84391230b76035c57b84a30e7a5d3c568574b906a33f443a81750e761cf461b81c71ade25446e985e719de5d2c5778a8d0d2e16ec25784ad2e6a)) (q (ReplayFast.packedGroup 6 0x5712114c22909b627b44268bcb1782280c5b849ed97925a5c5df4935906a33f401082d9095659dc36c8819198604fc40f8c828ecb1c4440f88192cee20d467e82d913da1d94203907e8ecb35ec8fd83690e220b64007937d09f61d9497e92b51a2a028c3ba837d12691d966bd800f027e207c27d86470a7e47ec1b4871105b2398474983090eca028c4088221193139866bd800f027e13ec323853f26fa47ec16c83051a2a02d4960881106fa08848a54d7b881203b449a46d9804212ac41a8cfd05b21b6474c8f111cc220d467e802109563a6416c86d92cee031c6619097103613f46bd90c5010619246fc94bb03d60b3c3458f5527523efc2918a4f09465a3441d8a5f016e4c946b685e71d91398641a8cfd004212ac74c82d90db23984788c58d027e320c09f841d001e4df41c98d15299d3b2e09f858d1d7b0b64641c0c31905398641a8cfd004212ac74c82d90db259dc66190971036398274cc7dd04a24b4a730c4fd004212ac41a8cfd05b235ec04190c529763d547df8523149e5c7425f4d7b80261074aea80632a59330e88f89eda9fa271403e807b2c4512ae063883519fa0084255882717ce27b4ad396b91ae25944661800f00ee1cc47284d7197ce00449938864998712ac4138021106a33f416c88250b1a031c4f695a7223e465475e49ed91423eaa255c83519fa00844f68819103e1c443898c57095532ae7aa841c98af0b641df8c572b3e3d4401e807d00f600ec8904c57943235343cf89d493db031c41a8cfd004227b4b998af184a60b641df8fef24860e5c09b8a0b0aa64f1cabd49ed906a33f401082d9136e2bc42a98fbf077613d44f68bf70b1a04fc61886470962515a578c83519fa0b6457881eb235a09f413d93c707212bc641a8cfd05b20da40f089ed17ee163409f8c312a822bc425886cd28ae3d5461bc4f51f7d30c63db966918ad2bc609f858d05b24964a97864706fa13d4aa1830895a3030c08280b493db13f42c589ed0f6e59a42928e49218a27e67d286cc93db162c27e944f29be50049de8ac6936f0b641df855305b226dc0f5827d278e3d424dbc1e11432564236cc82b219a447c01e965a818f008406396cf0db1240e35f95ea91071e9478546d99106240c01081e50db226ce3188b7a92070084481836b01864ad2481c70f0e1a00e401e898f06d208c236cc8830e1e207c41a8cfd0042031c36c847903ca263c48190831755263e387870d12e3006c4cf873d1349240e2f381e7104e20d467e82d9027e530ca60868b060a02d406b85bd2d7e35bc4d692f728ca1b744279018910720d467e8021018e209c16c87c5104a220c0ef890291bb018c46e49038e421c8c29294b091bb01843d948838b1a162c00d899f0e7a3af236cc479104e0b643858be7052a1f1436c821111061c2c16c81df2b09220e16c8d5d0b1a1c2c3e2911f23ee006a36cc70b06a63edc36c47f580c2079c50b47d79f7e019c09b94c08f0f42b44e246d990560d4c16c87c52746433402f858b0075031e063883519fa008423c931c8c635bcc5bf40c7906a33f4010847905b21c2c31886d905763bbc3c891d70e42077c0f387872a5a3efc0338469083a3d5403d858d018e39ba3c3c4f5091e148c85690968db3008441a8cfd05b211e436c878710361f1c3e7c36b0f111f1e385879b09ea5004a2b944f277a13ac323813f28b11f161b491d88f130b647df8fc10612079c06680668f0f43846ae46d98e160b640ef825329ba1e7432dc79b25a118c638583531056433488f86310f223edc68291908c6320ac255c8cf1af511e616c9683077e3c0c15984790956219ca70855289570efc6a68cff0f5a1ebc09b92d1199a4564126841d0316020c238447985660efc16c83531f6e0c1ca708cff026e4562159c70b0f3253843904021906a33f401082b3104e11e423fd47d115239fcb9c928088f32e345c893b10e7a5ad456e42b380422e5c1598433909a2e52159c021172e10cc41a8cfd23860acc216c855171d0ace385879905664efc43583ad9432092c9e693c7062718d41ca42b38f3242dca40973d2421011e8719008804310cc41a8cfd186e00845818047104e3c0c5e49185052b1c2c5f38293081e01dc35e87e3149613ec44b87791876495c8fe429397ce12944328076808f2d4441a8cfd1796011c14887b923861ef438587990ee21dcc27a824b0565011e5e58bab008e0a464268bc8808f2f2c8e18bc505222c7c876804705be1a0c38587991aba447c86694590c6213d490942918d2e354c2f38ab914ea28acacd83ed067227dc4fc89fb13fa374c4a289511ade27244d788eb189a3ae418c85bb0b1e098406c88f5052207f415888dd038e117477a4291957228ac47a85bb14ea41047de84ab1df61b7446e81c7084e072a023cb1f21da0b7c023828b90aa2f0a0e3c649085210bc1cd86d91ae221da023c70b0f3235743b9825324ad008641a8cfd10ea20d467e8433008e0c4c0108b59038e209c6618ad116aa1eec5a941c7909a2d6a010c83519fa10cc02383130f7230dc23f887b038e008423c83ab075a0a2c148868b0d2a1a644418ac114fa23844e3884f0fad0a2e1458295052628f2148c3ab0cae179c19c899310f61ee4216894512a235bc6ec8c4d222e16ec396831707be213c7b38291115226ac5608052885b21ec3dc89ad2cba) (ReplayFast.packedGroup 6 0x39fc44d973900ee29dc34595cd229a195c50196e52c8918c6010835314364c74010835314363b9c0638021106a33f4318899b264518c61a980c7004220d467e8631175259ec50d88c3059a0dbc9a0968f1086318c724881b139a496412981d50f2e529a318c353018e008450d883519fa18c44f689c513f21a5c8b149f98cae280cb72884d16e127b650d88c3059a0dbc9a088432d1e392440c881b2a7e49643208797076a04f442695748c632efcb728a8e86a700841a9836519da0d4c0108d471dce031c01083531a8e18c44e287311c1127164268bc08c6300841a98d47018e2a1a1a9c021235e0d4c98e80c7004222e43188ba9175e3b243a38ef316c518c60638d37004220d467e88b90dca345c50c827906a6031c9c283710bce22e437286490772114422c83df031e1a5c69789ec86a7031c010883519fa3d141a98827115a0fec44d96b917ce5cacb9c95a705261a2c6b88013229a403c6d78657001e280c01c964506e218849874353818e00847a296791536031e010883519fa4ed43188f8507660d940ef81e7018e32844618ced103252541a994c10fae04fc3d28dcd0e3e2034247807f0fe10d4e0ef82bb1dde1e441a989f9109a2714765957493f327747658a76852b0a545e448e789f64d143224631804246bc01080c7276a4c7438582bb1dde1e4431896e521a118c646182cd2dce408440b40c7804246bc0634295adda2f5a063c021276a4c7401093b5106a33f40638827115a0fec5f382952e721294a3f8d71201e29dc009800f229a1a2c00d94d717c21e144d840c7906a33f401080c716f6266c31840c780424ed40638ee686b31424003422986b208a23e3c1371b5908a6385879b09ea1f1c9a29456818f08a401093b5109a382406388e68f0b0dc479543598f36551a063c83519fa0084063884d0e161e1441182e505ce271427e83591b5a04dc322864702be1a2c7c58d9121851e163858021106a33f43c2825303b253747bf8dad24363a7a3c2c83519fa0084063884d276a43843e3921b2a420fe41fb928b042613ec3c2868b0c7e26de32381370d111e161b790c31e6e0114990422980424ed45d985e7106a33f48a28bd725f61c2c39e8aed0452208c40e82e505ce277427e83591b5a04dc322864917c25d121acc4fd1c1a3e643b8422980424ed497d8bdf106a33f41148dad0f360edc09b9521072e0f7c12987671102438432289f702c6057c6b78e692c0d08a6385872103b2078c87087c72436019ca908f3d026e0fe453b84fb0962191a063c70b10560fd416f8359223e433469a832d00763cbca9883b71b59008641a8cfd018e08a4216802088ff35c4b289280885b209c23f4021818e08a441380212d7e4ec2114c0c7172e08a4216446983ca4bf2114c0c7172e008441a8cfd045210ca1a9c48f08d254b2114d67705660d4c4db871104510d4e15996770e262bc2114c9e90b1a315a063c78506a6031c41a8cfd0452209ca3e88a91cfe5ce449ac0772b9a1cdca93422980420d4cb3b822926391e1601083532cee08a498e8827115238ba1a9c353018e0bb649a878505da2eda3c2c785126b2eecb598bc48f0b1cc436cd737176d0d4e41a8cfd004208a40638353104e1b643c289352326401249ac7310f7b46145e447859776464c97f46d985b20efc45088732d0a154a1a9c22906a64c72255cbc12d022f621a9c4ab018e20d467e802105b20efc92189350db20d4cb8646d99432076c2a94353818e12ac010883519fa0efc92183531d921a5c11493250bce24d400c82d91a9a154c0ed81b325a25c447f785250a420f7c98d841d13da02144fb84c11ade404436c43538956008441a8cfd077e0b641a9882b060e0c240d8935f193112ae114931d0452031c41a8cfd00420b641df84ab0aa646b40f58fef04fa0f7c6a686490f7a1e14764836b14be02dc2cb898b196a4dd44f6c6970ec91ef65bc8b7f0e922b6a3c2c5e717522ebc3a48ae0895708a406384ab0e2a20d467e8021077e0b6497e81e1143253643458f972e3a3e0c80492f11fde1ef41ef888113ee35bcae386d98b76313c97944ab906a33f401083bf04520b64255858d027e3a4c41294c122b209bc438883b060d12ae41a8cfd00420efc11480c705b212ac99286d90aa646b40f58fef04fa0f7c6a688710c923b2431985e705b2209441d8a5f016e1e1434b937325f124d65db973717751e162cb898b196a3fc43b2c7bd11011b6616c94c1072e01948d694b0895720d467e83bf05b24bf40f08a190fae53046a685250a3604f4255863f13f231a2255c58b25b2495a114c0c7106a33f401082d9095659dc36c8229104e2f9c4f988a91aea1f6488f8e7f1ece1a2c35f8785001e29dc03b94d714060be44d846d985b21c4c1298e9925a61f6c008813d072e55f47df4229804212acb3b883519fa0b6436c88191986158c7cb84ab106a33f401082d9018e59dc36c8819103e08a49a58cc30eca47ec2b1813f083a003c9be915f072614fc68a82cf10211d9609f881f1d79158e09f881f1d0a30dc32342298db2207c40c8021095659dc41a8cfd05b254ec661813f04523e5c128864709ea4b42114c83519fa008416c80c7095659dc36c88190eca330c09f8369108e1c4440f893523f61074007937d2a5a54bc1c986491b7634542b1868b1f422044782822915a2))) (q (q (ReplayFast.packedGroup 6 0x207440c95211f46345431a87768053318c31f942524b2128400880291e7a09eca6e4fe58042040c79b882b13e6206440d881d263a00847f2841d263e1e747f5d3b324b13f9611480212a5e5484a968faf134a518c09b8dad297e1c827d7c4fd1c924ecc68a93cc9e6f00840818f3714bf297ca4b44a197ee1c4427e8e490cc212845358a4f2c1a12fa7d5d6db00413e5e68a87209e6f008479b810326393e1654387209eff1c344d24f378042040c3858f370cca4ecc6d6953d279a092c9e38e1f09f618d427e95b72a5e01f43f74f378e1600846318e491e6e3dfc09b863d1b5a51627bfc0211e6e208c1148e490936318c38589f30c8613ec2ba8f7f1f06107498f8e851b5a057430f87009f071c2c1cc87670e3d3dfe7bf94e513493dfea31803b28293cde7248c630e16509432092591c3e35741c6879d28ed27ce0108103027a27cc40c881b103a190433093b31f464c7478dd3c7049634541cb4f038e4609f438f49f38042040c4f9931c9a6f04f4781945c93e700840818f111e0a27cca4b808301021fbc30f8f1b0c9258cc9d98dbb04962fdc7498e6f073602dc69b4f1b82fa020c98d91130e0134de69b8f1b13d6374c42693630b2d3c6e4268e09227a2f02788cf05027a54bca31807a9e0b020404197149d7b04f4a2e86412a1a4dac40f96f893e7020c010861f033627cc8db80311d7a57d40c3836b023a49cc06a8c630cc2279a75ec0210c3e46dc0cd813d020654bc0c6898f1d7a208c8af93b328723c0e38085152a193af630f91b70c8e209470f936b05b240924f9c08301021fbc09e870b045215d43808665276636b412593c72b6d040e45b86631c5a539c90885210c3e1bfa010c0210b0a20a475e86b9016227cc304930d0bba12e425b8979114222a45fa88651b5e1034a978ee71c3e2b1c423810309c127ce01088291d7a1ae405891a913e622a4a5b884099870fec44d4865810631942078865257527ce64780211d7a1ae405888290b0a3c0c70f936f1bf227cc78d8cc31e6e59448c44cc380423af435c80b11e064dbc6fc8f1b1e0a095c788898f19863dc47494f378b0a357425283891a013c6e78186b9081a2f9ca978f05131e3c42765c06300c21eda75ec0211d7a3b2c1894ebd80420c4c75e8db711863f92479ca2f14f22af44794a27944e29c455a88f29e2316144148e1f104a0b640f487209e0b149c3d94ee7807e00ec2f14ecb90521e124d2c9a500361cec4d84c9f86de327a764d1b900ed3af61898fed00413a7e10982329d33106ca214d478586344e1048232862700846b280211a8e02c435b83131052344c74f88b51d32339c82d858510e621bc77b8a2902ae19142808017003211cc1748f1a9d3f10ccb504e999a260c4c8e193d29a8f0c4ca468d472639387e3878e1e9d0b55c41cb4d638bba176407284b7297a387c61f4d478042351c18989f3291a16146b18e331fe1398640b880d053e0b3a661c70f0e1a0084661803f298930de61b87749a8f27cca348313291a351c98e4e0d8cde28a26a3c3131c1a00846a389f31c6721345214e0d916a27b26ddc2e5219107be0f795c49b7326242af4d8783e635ee0e2822e9ac718244148eef1aba122c9e44d47905216143858eef0f224dac8eb947b0c8e1914a4e8dbc9a5f137c26e851d0aed0c4e1898d2f13e6008441496bf26e134be4f98db69a2f0da493b4c7b975231ec5d74d13a1ca0082661c0210b0a57249b74ca19766213c5d64c9984ae0e52189c0210c1a0c4a634c6471c661902189c313119e344c0104abf85be101c55f4313862627cc176497190ee14a4908447986720c62189c313004211e44b8860d004126d63378a191b7a33fc0f1872692e320a438685850e1e30fc09f89710d6e1aec007882101ca4b3405a8e5f1fce043c4da90ad1c162b2c83149b5943221ac1218e9292e316142ec85dd1db6150c323447986264eb4010860d08f11d9617382e512e111e6010831313e611e42c28829104a0b941738c690d6e32643378cff0cda15dc61f8765091626d264cc5851052209417382e5187e11e462b8cff026e191470590248ecb27cc01880210b0a20a441282e705ca30fc23c894d18d2527434583130c9219b43378a19271a18bc06a918704860e54423811d07be0cdc06b887519321d94b808bca993327dc4fd8951135e0c645918e5d1625320e278921098d320a42c28c3f0bb2118c8124c578e3e21dc2479210989f19bc50c8cff15e3078c3904ad1905246da547c27b03e110b62c285d9216218fa189c3132cf210b2543c27f07b9297e426933893f303ac6c3442d862600844f9842d1485273613d8f3c885b10b44f6882113f204fc4e68d01072e54cc74249f98e261c444fc442d93da20a42c28825085a0b9c17289f9933e269439b89a293e710cc01049edab4a539a4e6c86b242213d485649c5807600f4198443386e6358a216c4fd085a282c43385b6885b5204ab18e0c86270c4c4678d7300410eb64148eb086a71c2ca2787c70c890c4e114870b0f3248441d68876818f0c4c9e64021906a33f401080c7171a0d4c456842d17224ec439e8ef315b90d4e0638021138a2e341a98b8b0e6a10ca4e2c0c706a636e2318c48f0e3d0d4e0638353004110ceb728b5e86a72e5c9da8432818f00841a98a1b1186031c41a8cfd0c62209c1fd89f3272e) (ReplayFast.packedGroup 6 0x190a49ac8252a3632543d088769077328cacd476597162f0497285ba8dfb158c09b8cff0e3e1b9e43b84952421158e32184710a2e5be22a9c73500ed02c601091b101611286323813f0712263c412442d8a8e387c323813f131e58321aec3731e310d4e1ae8abe841f150c26b4103808a0dcc98740b1804200a405888290c0a325a058c02100521a940588103041e10cc6a2422985ca538c1c8839904ee53c2107c5850d4a18144148d630b0a20a470f86a51c8e18142ee842d21624ecc323813f295252f42318f028053008441a802906a507c62508076805300848d380210052186c0f888c10ae2210441582291ad2083a114c2290d5605f4383420f804200a430d81f11182210440e8819109615c410788c12d4a1a9c3558d8f0f4e23549d981372e4605741c94229a38e1b9c20e420f9b321a9c82a81152e4619843178fa283e3083c176802103e21bf42a982291bda4c72114c021107608a42b1876520321eda3b2c66109ea517485691c7083a30ec1518bf70e221de22b1c22905b21d94389871117ee04fc2b186a70d564ff48e382a3186e3a12114c70b04521d943ce93b325a209443b3945d08391d9698f93c70eca550420e93b30b1a5284a2e4553841e07c449a8553077e351249ac1f1004237b449a931c8f670b647df94f70f6524d6114952c8dfb07c4010908d0051083e01080290c361bc437e820e8ecb4c7c9e3841d27661aac92c420f83e20084014861b0de2083c30d8369109622dc98e438589e214a2107c0210c3632f41b4884b116e206ca9687650cc250941c241f1805200841078fab147a1bf46a288b70cc621cc4378935078248441bf851b03e2191440f932b267528f67d5820f07be00846f68f85052a21345e58bd916b62ca45868aef07560adc0fd8a3c9f0b00840148fab0dfa083a3e6ce851d260b9403e46fd8c3601141b995f5083a02141c24683802600440078fba89431cf400d420f8f9a02040428fab094200a4010820f1a8a0e1630d80452dc60dcc82a86fd20d5083e3e680851f56128401080290c3622dc331887310de27b477983c124221a0cb8882d50ad614941c282ad041e006426084d68f9b3eac2508029004224d43e68d45acf2290a3e6c0210c360114b7183730f9a211c93d96b127ce084a49ac8b702063bcc49a4d378e1a1c3c03e498f8e1a1c3c03f48dd9dd630bc245807e8ecb1aac78846f190563512250c0211bda00a430d86f11a6e1284042876511ba005c173813f1d0a457c1cc83dd00c64ecc280838491bb263c7d782e5049a0e441cc905b026e3e123b2c0850e1609443b282a911ba3ebc6a5c2e71a95237646e8f289f5f4094245807c8ecb09443858a3905ce1d9246ec2e520b64ca23b2c2510e1631b43bc902508ca01f2250c61b21c637b469b8211094241447f386a71032206c40e952f11ba1d926f6c6631bd92376b92822920a2548435384fb284a3ebc68a952f28b1128687182110c3622dc69b90510d4e54bc3b284fb094219947c193b28ecb263c46e8765200a122c24a871d20c601fa802c723204a291c80247658e3e1c842458a470eca0e4246ed07b0e461c7c46e94bea0f7122c24a876500fe416c3909063a8d61eca82dca472e9252fa828d623251534de355813d1e22066ca978d37131e4ecca5a93551e051bc687180210c360114b718373116e0bf4040906b0de254bc079930e85fb49ec10981d91e5e0bf411a4029804220d40148352887b15a43538815059610f49d98704870b09341c2945b0c893cfe79f88d4805300a48d38020a00b0b941c8402980524014774455385b20e448d68552a063207440c82511471406613e94b0926b1a9c35589349d7b5a7c5e44de7a02253443204d3190363e8c3204a5f84e62a1c1cb404180822c32373c29d102900a680280211d7a1aac3538d310052230430f96dd1082434440c881b14be379c8e3829d102a34f440786e711aa04dc322936b0a0200648124de7903a20647b09019026e285ca5f8de6a033207440d881922c20e64332824d0c8a4dac812500580423f940144fed8f221c2c8eb4ebd804200a475e8d311fda4012808cc63049a090ca6c807ca00b00c47b088c10c3e5b74420881910362074b558137259e3cd446a8a17023a1c7ca5f8a4726d60e4431f91c7083a0a7437c88149fdb00847f2c8c12dc53af60108f611182020c040813d2d5621047f28ebd0fe2199437988d510193f967778f051e224dac6de931a9a6300a401088c11a61297eb22874f80ee1d0ca934029804220d401483538e9e40c2014c021234e00841a9866314be00841a98663276600a4332862d263a3e0e385824b1b5a1dda1a9c353263a008445b861f2d7a36da1a9c3530042297c41dc8b713d90d4e0108ded263a3f94415881d103620640108ded00521aac353868b04520d4c2ba936b0c763e0c1ef841d05460a0c98f8e851b5a0e6c7df923b02ba3fb45e58b85172e28fc566936316b62ca4586882b1032187c384883b023e1c8c07981c501365cb44a08dd89fdb53ec4fb8d6f109a2e545c1935b17913f96010861f1e6f46dc6db4ded916e37b443940298042469c0144f1ba6d627ce781871f0f8f146c03344a19c92318c38594590f8e190a014c021020627cc79b882b1fca4c7440e881b103200a433093b3049612848e3841d278e3c6c71b8a6a8943)) (q (ReplayFast.packedGroup 6 0x269e35486bd0fc2103478341ef83de016c89080f9134e4dea8c8c82f1951269e02d86a90d7e1af44d389e1a3fa15e24d3c05b01f207bc89086b90d524c542bf888f134e5144964849109321afc35e85790d521af42b986b90d16278446a871d026a01f48c8815705b60c328c8d32d214220dc19b8fcf040a0b0c11649e18fc220344088885057e019c09a8d372d6e01f24d3c57f299a256c91b80cf018a27cc386870f130627848c889a6a53f1cccae64ced8e662ee2447c88f19d949ce3998bc299db2edc5b2c73f16c9223e399874b16cd07be07c81ef19da1afc07c86bd03de534c02d857f111e387c939904d092242b403e527392b6033c06288d523d61c7a676cced16d947f63f088b1058a36928decb6d0e6a2f1a676cbc713631cd45de41ef83de26c4447c88f110a207440c805b0d521af42bf9021101a1e9446a8137237a33b24d8c05b0d7a1aa40f78885111e369435f8ee9058615e20f7c05b0d7e1af40f788b11dca15e20f7c57f03de413485691fd0922387c4d851fd80b644848fcd32d23ef4614399967483df016c2bf81ef1c3e256c06780c511aa1c7c38689b1a3f226c28f0c7e12c25470e3998076a37b1af409b81610c8a3a1414285009a0f1cfc5b741ef8d5215fca66805b22421afc35e895b0b564a7c06781130222341c0f7857300ce31ac16496fd23730b2411a827d102107be0328c95235e07bc77451af85ca00441269327072146ae3998bbe80b7016c334933f00b618bc8f886bd23564c9ca4f51ab8d721af425f919300b618b404c86bf134a430c00751a986ce476202dc0f92666016c8c4960b10ba465639c8bc2a3132f144b8c73f16d5224e39c875116cd016e8c986bf0d7a03e402d9333112641342488499259242b409b8067134a0b940ee8011049a4c9c38794d50e420e443d98a869127016c2bf94cd12e220bc449888512b616ac089810d1906115c49d82c11b6d320e5f792f71bba4d741d592c692e3464c07c89711276394a4b8c57f1c3e256c35c80c5019e1af425f807d1a6e27cc23a493b8d7e1af42bcd18900ed016e8c986a90af203e42bf92c3111a221470f805b209a1244856893b0035016e4ad80cf018a33fc641897100b601f431d8174a32703e45f551319e0244c28c8c39d068e4b1a8c5cdbf10e5462639f9644827704ec63451638ea22d928a2d145106d456e3a38bbca28b540c3a593cea277225c20188d2a00f2294b1f455993b226bcad68fa7282228ec5428bb3172a2d6436f86dd2cba064c2ac9006a243228cab6511390a62cd2861c40d218601f202dc2e500b5320e67f8877190625c2702c1991c0944062b988108f072f3c5de878317b543b65df933527f543963a5874d15b143864278bda9e0f47c4333862f04860afc2b98f070729435e7dd8a76a1a345b42808c6900c637ba864c1930855430e17394c8a0b70b649c383bb04de0e5a4c6c3ab13193cde52b906a9d2345bc6974e1dada62f0a654c2e1190d03e607c882721b10a1635e86bf002503e607c8e911152209c2bf82850d7217fc70e8d63195138761428e91115217fc4138f36850b03e474888a9115615fc1428e1d0c2a125c78a905b0d7a263c84bc13f0c8e2b2c1074e1d904e387483dc619236d0a161428e911152209c83d4c9f8afe327a83dc615195346dc1764c9f8d7a1f8c27d95890c8e1c44ace4c21801e004c01c4a57834e056c0af85ac931b30841c142e9801e004c00d42859d2222a44c68e91115232a207cce911152228464f882705d2186483f884706e6380c9d0907b050a594c07c8171092e295a83dc8270c32211c1b98e91193e22a4450907f1c064e8452b907b1b6d295e52b96a316a142363858f14a0f718541748e91115222ac64f88270afe435c24b905b1e2a199c2d7808326ae1c2c4c793172d0e227a831d61118e13bb63868f029c3b3a444548db685d33a4445488a11156327c41386b90d7a1afc4448e1d05d2214c5954e1da0fe186458591b72741296e2bf906285d341fc30c8a5b05d246dc82d8a579dda387483d83e126a6295a83dd453163d296e30c8bab175e2cd48db915a85d341fc30c857f267e296c385882514ce16b406280cf05d236b49f14a5b8c321a2c2bf8a5b10a62cc459c8b3d165a12a483d5083818a16ba83fc619227541ee8c5864920c748dc2d6505b8afe185486b84971e2a199c88a857709ad414630a8cbc9f5f01dc00780132c8a00448dc4095a2061dd488180950ef13b0e20a88950306191c6348017003211cc7614947928e49ba676c57f2846256a64fcc9f115a209c676884106de3eba80ccca51b6d3ebe30a8db6993f3ebc45688271cfe492c9cb8c9f2a4e59149cb90058e8601da7d7c8ad0d7e1014a3f449b987a40940f4806509353266323863f02b25862481c13d081e1afc0408083120605d42c582d90c8211c46fc8c989f57560c0d34f858a3e15da783cd15102139be64a8f7129e5391e50c8f709bdb0a846a54d99810201ec17381749b1f2d641f68b269ad32c2c8de8b589a8b16ec5c84ca38c7611d20bac1750731325e12587970ee5279e09f89e718c511c67b88471192b018c78349e7abbe279a61bce851cdd2fde00980111dcd2afe04280830b16522c31f4a3d9596136a063c66d242228643378a0b0496031a41dc697107524d649a882325c21e7c27a887728e6) (ReplayFast.packedGroup 6 0x41aa2bcc57f13dd016e07c8c9900b615e44b895d717b644049dc514588061f9444e5101993215e402d80f924b62f9c64f89e119ab5baca694c998af2016c2bf8c990cbe335461a8e490c7e13d44d387d9115e478444b8819214244043c8941f25e9428664b925aa09f1ce45e44c998af2016c4d387d9209e45148508c990e161e4415d8eef0fea3cb43908773295653d4a0f8088a14315fc04191e10cd647c43338a3520be15cc408826d04ee09d46288e6500f532668a289a7209e016c3ec8579220219ac8f88a352142417c2bf808509f6326403f87751f52032c04493e8a143269c02d8579209e44043358a3523e24284b0951e19c9218fc32084f5026228d49ee514580b6269c3ec904f111e1c2c3c882bb20421c843b9881101120b0c52350a180b61f642bc90a1113e20649f951018afe39249ea92daa14315fc9c8829d27aa57743358667146a4402827c0f900b615e43ec925b193e01943cb8c970ae6204440c82c91886227a803c70b1e05327e3f184fb1876327a7bfce490c8212f40c08cb293c319a43d083c110ed15e62bc86a90d7a03e44f08e531efe47f45ea4f7f81f24cc44f0c5790d521afc35e89e1134d341e4538d828af303e402d86bd0d5225c43ec85791ca62f1c5b687430e6a2bac5de82c30e161e4481088108af3016c4b88d070af23a865b2873f0e821c2c3c88d0515b115e64b891211792016c2bc954c9bd72d94b4845318a6220bc7694d0780b61aa44b891210d721a2c2bc8deb1a0e1cfcaa54deb96a22e345d58b031792428425949a58eea09b4408497181f221964d393328af31afc35e8be70af11df61a8832e8d0726945b341ef8e7225c202dc57f00b607bc32f863f19aa03e43418b6d178e1cec5ea88af0efa21942b48e0b2c121f84af286130e051a0e02d81ef200e1a0c6e0d32d10a6582a641cbc318271ce45e6468380b607bc4328c130d062d9a609c05b03de219439f89a58ea22f12432ccd5027a15fc32f863f115e1df42b785690a02522c20694b88efb197c30993008d071ce45b5460181f2370440e88b12aca0fec44e87df2a6907be0f780f9267a07bc02d80f92c7e228c99941ef8d0620b402d86010efa03e40f786690d0620b433391f100b615fc1fd89a52a5e2fac70f8c128efb1a0c416805b0efa180630096488efb07bc3348683105a199c8f8805b10ca1df4641857f2bce387c6ee8c139dce1c342488f029363102c4d84865905a03e44698865113618046094ca18592078411a4c178cd24cfa3bec1ef0cd24cb2341c1ef0cd24cfc07c805b03de47c43338683134a19a41fd952f0ef926961fd88b10596227444d87df103a15cca7c88168efb2fac3be8f03092226940ee94d48efb1c3c7bf468383de199c8f8866b0efa16942d486832912416c9c3840f08164b3c0f081a725251a0e0f7877d01f24c54334866723e2016c2bf8683182e0f7c2058bef23f220dcaf38491139e40ec6238ca11f76377609f89e72d0e191c29d881104da09dc7494ca196b22c9c58589dd08f20b9c09f80d700b1305e02d952f23f2579c248903b1f762772341c1ef0cd203e42c88c1707be1034207840b0d05305e0f7866926ba03e4469877d262a47c4324805b2a5e226c40c882f17de20dc4e891f919ea124497b8ddd134a0e0c0ee8ea08efb07bc33491f10cd6016c3be8c1723f2579caf1872699072d948c24c1781f2016c8fc95e71e061c9c38694bf03c609bc749870f010d26c6188882f05be499c8af87e10fbe04f4298477d81f24c540f791f10cd2199c324805b0afe1644469935d0efa0f7c206840f08161a0c16c8beb1e06532c40c8c5b104a2a5c4c78bea8d074d7498a8bef1362515441b803513a2273c4ed8943188e23ac65092f71bba54a48c283ab252e11e4341820105e205240c8809d0a56413a3bec05b0afe227444d952f10322074417877d1f7e0e4412182472c1a1faa3becbef106e274467a92f71bba0e0c6f5877b182e1df2547c73f15ed07be4d39121267e269c2bf805b0c8218fc09b81ef0afe440c9c0946f11aa40ea0f7c57f00b618fc0f78641027a04dc6318a8f13e6263c2bc4a8f934e44842bf94cd00b618fc0f78641027a522c09b8c6319062a3c1c490d709da14eca6380671dd20b240ea8815110e45125b2c73316c945162bf895b0b5620940de8111045d435e00890d699071f7c8f04a8f8afe016c31f8641027a04dc631889f103220744ad85ab022604442bc84ed0a76531c033824723720e4454793109363515441b89cf188e3ae46ee49a79126462249dccff00ce21dc13d872083df016c2bf863f010a382c04092db0afe016c31f80851c1619044f3813703de34dc4f941ef81f2016c0f78559aaca2faa0f7c1ef224215fc02d863f010a382c0408641299a4b6c3f08085081a04dc808889f103a0e4454383dd192a0afc88041ef81f207bc469857f00b618fc0428e0b0102533496d840d113620bc64141ef810a15fc02d863f1c16190407c921f02aa02945f58cff1a6e1c7a02dc6a90d7a07bc333857323e219ac02d80f90d7e1564a698b6d178e1f8415f881111aa26c22acc05b0d521af435f89e100b603e435486bd03de199c2b991f104b619ac32491210d724c54345893b05061f8415f89a71b4a20444468d1511aa09cc13e82ad0ab220dc635833704124514783c0d1061d)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b6caf6862d146a553c7e387751ca60154610808904da08bc41f41798d7e1af402d89ef010e44845f38d7125b20a14980413b88aa042c228408793de448402d857f040a021c10795651162090424b8489092605e492e820b0c7e191c33591f10596367c09d95e527161152107c087041e19ac8f8866700b6090424485a9182e0c8602d82d9270e416c88081db027e069c01c803b12b1090602d8c0b010d083e9868086828357348e194d2810f081402d89ef224215fc04384970912124c0a09565116205e4105863f0c8e19ac8f882cb1b3e4f2caf2813b271e01ec22b889b08aa206440e924704f60db4988420b91624fac70585671b3e203416587b482f327bc458956500b6124c24b857f243618041fd889d28161f7c31f864723e204f416595cd1eca29120a0c05b010e125c10289ef01f215fc107945102824fac3f087df0c8e45b4af28fd5008a25620a0c08704161694335820f28a2016c2448497040a03e42bf8179113e4e3c0d3824102820c82120c57f26ae43444c64179810e1694335820f28a2016c2448497040a03e44f7857f105e3f5402281790106159c4c6964709bd05e62bf8c6921a226340bc8958841f016c0438489040a27bc890857f041e4fac3f087df0c8e279c09e90d6841f016c043849301f20814933820b0cd647c42d48a8b131a499c4f7912100b615fc107840d1b5e3a6c96780f305ce297c6ee420fa4ce54bc78e80f28417081402d8087092e03e44f791210afe18fc70585430ace185c26f804518d64cf209dc13b1c5505060228fd4823347f4323408793de448499f8141040a016c4f78087041e22c41fd820b113a226c3ef881d0af247c416583b5220211548d784510026308401f811909b9021e07c89ef00b615fcaf385790e4e35048f8866703c607743868ddd010d082e4f7805b0afe487c105420f8282081402d89ef0afe185c10786670416090409e840f1516191c7d1889b23fa201426b420b93ce04fc1058646848308144f7805b01f2050430b820f23e226c43358649224215fc1204a8b827a103c7d1889e8483185c0d38a8b0ace138402282411d360dd405b80f3023d090663582409517004c86b420f8afe18fc3208c63027a522c10580110a0200fc610856d1f19082e2b3820e828303e44f7820500b615fc04280810fc25594966866b041658740a080171db631a498b898d834e185c97f414184164b34333866b01020214102857f1bf6140423989f301f2016c9668081040a15fc1058dfb0cd605048fe8fd50f07185c8a0420b93de4b348f88649040a55943f080f900b644842bf840d24ce227c78e88191e06185c2d780b70482082c97b8be484832c245ed878316ae2fb44c6420b97de20dc4e8894325ee43b2102c2050416032c16e89ef00b6090424b86bd0d7e003c3f0857f2afe47c415f91e7101e221472a8a8a8417082c4f79121040a005435e86bf001e005c861933ea30f2f9439993ae89ab0114117420b93de1af435f8205001e016c1208493259204d403382bf0416125c82687e114b6134ca028814855b3f3c41b4241840a016c2bf91928417005c4f7912100b604fc85682e7081a0e4c280856d0a364f4464a42058d7e1af402d80f925fa125c156805b25fa124c24482050d7e1af435c89ef0fc201f416d897128a24c3433591f1057e076c12091e726ca082c40891871f1613544ac530d80b615fcabf52fd840a302c02d42058d7e1af402d80f925fa125c10282adac26394a102c05b25fa122424b80f913de1ae43f0807d040a19ac8f885a9057e090410582ad080651c47ea42ada30e4c32105c41104160ab2102c9ef0fc24bf4826805b0926125c890820511620b1420188151132203c269881d0f6a53e452d4f9d905e104410582e10669081697e92c900b6122403e89ef092e03e435c820528a23e740a9930d1a8e3f566358fd4a61b185c7c58229823e25640228374840b016c30b89ef0fc21afc35e86b9224203e420691af026e093454383dd230e08a415f820b040a20441ba84d520d54bf635f86bd00b64bf41428011260300fc610861709b94bf602d857f25fa34dc30b8f149a8f0d6c0228d46a5ff4fdc1ba811ea5fb27bc89080f925fa4bdc99e52fd9772213c5df52f78e661ef297ac84f17914bce1619486a5cb011482a4eed80ce27840a049ef81f2016c77689eea5b71afc35e871300221f9453351e79a2a479a866c82f21994b6664f96eb001d464e30b908293df27bc96691f1200e464a969c08309f637ea89dd13b113d4b465f68bef16114b362bc805aa587003c64c52c18e7201da4f7c05b13de03e48878beaa52715942a1870102121362776c49717d527be02d89ef092e464a4f7c9ef00b6464c2bc866723e23bb4781870f0cd615fc38696672526191c8fe8acb0c2e135a949c0a50c2e16ba8fec54308d631a27b5c36d1ed5425e206956e8aab40442aa4eed93de464c02d84970af247c42bf921f1dda425c8fe4eeda43e464c02d91cf0afe27bc4f3921f2326016c24b85790cce47c470f8eed2b19487e30b805aa3fb016c24b898f1e054406207813d22bd3266918807693df27bc333805b2326125c2bf86170b5e031464c86bf0d7a0a14008958c9933125c30b85af018a34dc78a49efa326016c2bf90a692e33efc8d7450f88d63e82284c50f0a121b72222c4450896) (ReplayFast.packedGroup 6 0x69e3998b7882b7117435f86bd1a6e220c3fa89710fad021e02c820b0a1e02b435c8be3056e021c156921d1a8e2fba043c0590d16082c3f986b917c6143c15b80ad09860a0c4e889cf13b232fc6b589af0b7644dc88b952310ea021c32b8e590dba1b7c284852d0abe05b462040878d72082c28780590d162f8c15b89d1197e33bc4e78d6b0b76445c4ec89af2a4621d489b80d70946311c056828317a22c2c5ac8bc91aa612bc2568733177e021c59380d901b6315411c40878d7a1efc2068087105e0b7c7ce81a7066a01f4150848b19460e62056c0590d72082c0ad9235015a370467e44cd97561cfc5b14385939e35acad696912246016a056c20b02b648d499e86b90f6a13340ad82d9081a016410592350d722f8c35f86bd0d16223c31c921d066e3edc0568d4b07220e6469b807d1f7e18bc81087a5091e0e12056c40d05420a646948cb7015918e64e78d6b0dce4cda266c0590999056e31c933f04161f8435e88a31b4a0b0c14e922d005620bc0ad46398416143c99e86b90f6a016435c84cd17c61ecc156921d0c722fba3d9c20b00b2143c34586b917c6273c6b587b3266d1efe40c81a71a6d1ed65c6873f16bd1ece35c868b0dcf213c9ec463984124812287c40d01f2481a266cf63170113164e78d6b0b76508222ec7e1081a04fc6a58e8705323efc2b688111a2a146c85641a7802e0164206813f05ce00ac7378e8482b70dd401886b900b2188c35f86bd20d6069c0a9815b00c6057c93586452b963e2a056c0310c4641ac0d3815302b6057493580ad07250ade5be884f1705082e02c80b1041508be15b8aec84171afc35c8059041611745ea8bc719fa10340438beb0e761cf41178b6d15d6206444281e50e421c8c69284950f6508be16c8825045e47aa22ec6b924562fac35c820b00b22f8c141868b098a2f140f7874115d2079422e8bc514662b045918c1b139e35ac2de85bb01b603643748367008a06a4ae244c58e721d443a98b6715ca109422ec82f2e6110960f28367008a4352117c13f1a96333446991fe815b02b47c5420b90ca082c5e7884f178e2f5439e8aeb17d61ae402c8cfd081a021c5ed80f9008a1ae402c8cfd1a4a221470f86bd045e122c3868c572cfe33fc26d81370a1e1912117c6b900b233f47d089cb027e42b4a118a3c84171ae402c8be305061a2c5f5820b16fe2b0453e8a33175e2e445e68b55160e2f146a984b313a2273c4ec8cbf188e35ac42e89af0b7644dc59e84af01ae1034043884f17ae1cac6928885045e2c8c62680d9047310943748c2504720c82117c2df045e2092212c4af197e354c62680d90dd2309448081c90643412c46d82bf829a1b72105c20b05031ce45e1822990ba2ce2105c0590d161ae443284c317d62f8c206808717f22ffc39c875314562ae45c68a7517862eac5a8959515ca12cc6a989d113ae273c4ec89db197e250c4e48c471ad626bc47591850b7644dc5e480d701f234944428e1f041608a42ab87bf1df61b7432a92a1163e03641408261062e071c47884270396314a140c423084a37643fe81c50ef61b9c393422f9a6e37b419a422988b61174114420b81ae16ec88b8cef0506387c105848508b6373c114c07d0b3204fc1738c22841725d44bd88e12cba05cc130904a840b2dac2628d4483db2dac3a58bba82f321cc898886e81f328643178c90810f208c31c8c612675016e5d58b7716c617a45c4405980b627bc02c86a9115e3bfa02cc9ef010e1f64102866b23e228d402c88b10415016610291f113de021c3ec866b146a417caa781ed02f2016ca9591210afe016407c822900f64f7416e80cb016a061c44f881907b21dcc0448e64845303e402d89ef010e1f6410291f10cd628d414081ed2242091207cc05900b627bc04387d9040a47c43358a350502417caa781ed2a564484b7592d90642308401f85a90b4e137202cc20523e227bc04387d90cd628d482f954f03da05e407c805b2a5608bc15f807b27ba016444f817d082637fc30b80c50451016640e80e100b10afe043805b13de05e40f68205045e44843ec91f10cd628d4140905f21350a062b384fb13490916b318c70845f47c44f787d90cd628d482f912101f2327c85096eb04962064410805518421dd444f863518860e5c16494bf045d081602d857f2afe15fc0438c3503da05e44f787d923c2448453b820511622274107c3fb2bf108162bf8087186a07b40bc89ef0fb247848908a772bf215fc0438c3501f207b40bc89ef0fb24784a69912114ee2a4c03a834707563d5c7248011229a36bc01f8cb3250212cc4e8894305e202dc02d864124b626c409b898c83db05e407c805b13de021ca9587d9224215fc0408be72aca5874102866b23e228d40d3820f2a9e3f1c12282bf2aae2064410870b0c6a204403e889f07be13340f68e21205a31ac9dc41ed87aa0a043da81ec899b17f475f85dd099a536a3dac617018a016478780d7066e1ed49bd8805a30e20da3dac9cf188e0c64593860190a62c3a102c05b13de05e40438e49040915e63998b36840b0204102420b8596203a0bcc08713de05e410591f10c5a3f1a0bcc05b02f2122424b80f90d7e1af49fc8e52848348f43bc420f946a5072105c9ef00b605e424486bf010e081681f95a92aee01f20bcc6bf0d7a03e44f780870fb205e4966866b23e2)) (q (ReplayFast.packedGroup 6 0x11dc4278eef167503e62da8283159228ec5428bb316822c9c5ac834107c248744e889cf13b632fc4948c471ad623ac26383190aa2052c0ff80d90dd2269434a88fb11ee03e448e88f1013f027c0d347b5850a1a644bd47b3a3522c2a35ec699050a1ae6b4891ab0e664e7234cc059050a02140438be7081a1a643f0889f1032206c35c86bd0dfa1c7c7058523136d1bf646a87a5026e34c235ec0851bce18fc09b8e0b13e51ae65f382ac8d330a145f388648aab285c0f180668aa31a6490642b786822fea142c0590b6a021c12e8285056e33f41bc93a5180d0de6043825d17d50ade043825d050a0adc5a88c0516ad0ade20688a70772226c40e82b6850b021c1428beb073e0de41f2d62b16790e7e04080850fca1c2c3cc8f2d27c64fcc941941f267657621bcc0590b6a0a141408cfc85ab0b5c9eb4285884202140438be7081a0de45e38bd517d60b541528d4b1a6e1cec39e8b6d050a2baa1bcc40d17ce1084042808717d60b541528d4b064334dc17bc2f703de1ce43a0828515d10bde5e287510ea62d9c1428ae485ab34942068be7010a227c40c881b103a279c15b886b078621a41e0901128de46cc392807d0362538c0ec82d484bb1f84451825d242e0a744078e0d082d0ade2aa909714310a1662786fc84bb1f84451889c834f0e7c214825d06f103e647b890f20d227444a18cbf00a219546649089017a06ac6f9408780b202c435f86bd010e0044142800f229a1ae494080590d16394c07c8a7729ae069c29895f8834f01dc02c900f0bce00440078055034e01d439c801b11621cccae682b7106e1d0419e952715260b3465c42b78bce27644d786dd0aa23eec3ec9176834f01dc2f38011001e00fc01c8c0313a2273c4ec8cbf1ad626bc72c85e90dba11dc17b964481f3021c35e86bf00ee394c0088285001e25ac4ae802f229a1ae49408059201e1a2c07c83110a6231c40d3801b246a2a4c15b8a1b00e90ade2f38d5309660d1c1ce89d1139e27644ed83e5197e250c6b589af11d60bc489b85bb017212bc4f880dd07c6244c1308320834f021c35e86bf2582394a07cc0590d7a1afc80786b92502179c0088285001e25ac4ae868b1da61ce400d923515260cf441b89cf1ad616ec25784ad01f201d49d2929e81f3016480785e71da648d4549833d106e273c62392dd0842418caf4929e810f016405880f9010e1f940d381cd17ce1ae402c8cfd0f66021c02c86b901f258dc5f38cfd034e1f940e68cce834f021c5f386b900b233f407c81a7171a1ce45c8972902b5069e0d3808717ce1ae402c8cfd01f258dc201842117c61f94141868b056e25ec45882c52e523d0c407881507b6154419b8805139e27646b589af0b7644dc88b86dd0cae24023d9c8530c732cf41c2c73916710ade0438be70d72016467e80f917561ce43998baf2e522ea20d3c08717ce1ae402c8cfd17f201640438be701f22dec35c8cfd2e52069a07cc08717ce03e44c686b901f2021c5f3942100b21ae45f180f9010e2f9c67e897b0c725a4415b88370e7e1d041a387b51d422bda15bc0590d161ae4141808717ce2f8c67e80f912f625c418886392d220adc1c2874110a60c443d942b7966a0adc39984b30e822cdc5798d5b15a913163c88d04856f2cd4a1e8a9914aa27444e789d9098a32fc6b589af095e165c89b965d056d18e602c868b0d72021c5f38cfd12e22dec39f87410c722d724b8d693284225c44c6c31f165525c63f98283131a5a444d28037095e12b44b888370e822fbc3da8ea092e327444e789d9197e311c4d78cef2a4625c24d2c4c5106e1cfc3a083412b5a214c3d9498d966a295454c8b39168250f45878c0313a227642628cbf135e12bc2548e592cba1b7447085091b7125eeb48873912eb2cf44298bd692e341f4471c853164d03e604388e32b6a03e2471c08711c6021c5f386b900b233f45f187e50d7e1af45f587992b4241d49f193f325062ffc0e28a1900fa42dc866839b17de336a287c477149d0ade84f89f081f31f944519726810f016405880870d72016415b8cfd01f24cf215bc6b9010e0adc5c7850f1436573a15bc6b900b22f8c043840305061a2c2878a1b0fc222c416281cd1e86203c40a8551056e0f6c19b883713b225c44d78bad28be1b721edc45108ae486c92e827f02ba0f6a4b8c421139e27646b589af226e445c2dd884f12032f245d98b27095e1b7437080db0cb21932287c50f10cb1efc41fcbcd109e2f5a3dfd1950e724bd2287d62d010d082e42e8b3c81f3229c20183b901f221ca056c05917f1021e02c80b104161ae402c8be3015a021c67e850f28422cc45a48b8d0fc2228c91a86e715f62fbc58b883707c227444e787411286311cb1480451be63ae41618d868f6b48741a087b310a62b546a38b0e8f672bb46a38b268c73351c56d450f8a1e021c99f450f8d7201640438cfd04162f8c3f082830d16228c91a86390dce2fbc41b89cf0a1e35ac5178abd16a62f0c59d8b05164244dc1f080d92e591b9e41795c08a1f0164345820b0fc21ae45f1808719fa228c4ec89af04521b9c287885d0af11b9e42e8b348c732ddc5a38b7b15f212cc4ec89af0e662de4287d0230f46154481c886e810f082c287933d0416143c35c808708bb573c5c7415b8e662e2a043c20b0a1e02b4043815b055b47dc9f7423996f6) (ReplayFast.packedGroup 6 0xac609b95e0851f01645c18059109e2df2140c6fd11b908a667a8cbf1fae1e3446f890f0632036405e40ad8f7e010eb5780f9010e0164021882f015a2f1c67e943324ce0b7c1058bd50a8e1cf439d8beb15d62db411d8931103e313a056c043105e03e404380ad05020a3c1148b910df63214b54428f905e2d5437d8c852c090a064178bcd0df6321420993192546003c4df4229808602b4043882f056232141f280ad008620bc04382b1190a2ebc114805901f20a045f1840b051e2c1c25989d1197e1d040f782f715d10ac604380f9105e0ac416986fb0826217463842d3905e240491042b1905e499c20582978df61faa140c82f16fe1bec6428413201d08a65e1898d045102b6140922900b203e4021882f08160a3c5f18739015908ee412823b0c8d02b63f980f9010e499c3f5840b00b22decaca921d13a232fc056428f877e3fbc16a93ab0372071e1378256815b01645bd87f30ea21d4c5f58b67085a2b92021c059015a33f402187c117a906b6b9c963a808701640568cfd164a2d5c07c80870fe6082c021833717da0cfc5848aeb05b20efc9a780c3060e07840eb8a19298d010e04380f9015a016467e87f304162e4c5e38b25179e2f8c021894f12c2266439e8aeb035a2c2416c83bf038d06b65e78bc70e762db439e8aeb176201645c08551010e03e43f9820b0a562d5c5628a81146e06b44ca8dd3129641645f58045051e0f7c75c92dd04c208047de8c252096236c3c0847b09ca144a147c9b1113e151c2a585411262136c50c8c4f296a4d5411dc13f131d06b62a8852b0fe6021cb4d8beb085a0f7c75c8479040207fc06c9081056a0e9c214404380b233f402181ac838f0a345f541ad96120efc16c87f3178e1cf45f5828d15d5010e65f852b0fe6016467e8bc716ae2e4c5c08bb1158a2a0451b8be301f2021c312873d0e762fac5758b6d085a01141ef80431342255c62682d280871cec3988cbf2d36250c3f9855105a6254c4aa8951135e258c1308043040207fc39584612101010e4a182611372272465f87bb0e5e12b402182b1052e071c3ae828f0476423c1ac8594808732fcb4d89bd12861eec6128fbd11b6412c3c0908f0b2a1b8c3fe86e90086109c3af81ad05dd0b4e65f969b12863ae496e81f3040207fc001908104b60e9c1698d7b05dd082e3f5897129a502b607c8087015a082c5e68bc30f822194676420b815a03e4043820b17222e343e0886502b5082e05687d3010e03e4114820b10ba15e4432d5c3246a228cb858819103e1bec76188968fa702b43e987c116451f4e05687d317de0d0491a8b548fa7021c056898d00b22f8c4328875243a27444e78cbf188e35ac2df87410e7e1f045aa8b6b15d22fac17b8d250fa6222c10089a48fa703e44c6873f0e8248744e78d6b0d7a15444e88cbf19de276c4758c4712862b045b58ae905ee0f7c0a5831703e607fc022927b06ce1f4c58342f797d603e4043842d0fd60bda4d2cb6b15d22fac02282f707be3ae4583836724ed0bde5f5842d113e206417b498d8f822f12432c05916fe1f0442e8b2e8f83228ca0440ad815a465235ec4af10c902b635e92290fe602b416c83bf17d61ce43a98ae5051b079497140ad815a1ce45a840ad97de021c02c8be3106e275c4e78c47131a02b443a8d6b0b7e274465f8cef0e2e276c47589c9137a250c3f980f90c4a1ce43a8875317fe2c7c5b38ae5210a15444db852b13621f0421683df1d7209844d282b1029e0a340e3839b0b2a11dc021875f0ef621dc39381e31431269655c883713b226bc4eb89c913a2250c612906f20823ef482581cb0f021ff421386e2885b26c444f85471262192450c8595296a11dc216493198c6190c4c789a48f8314ac5728ab919de1fcc04387b90f82227c61288ff07be24c475c82610406412c02281a90b2a495c23b84a11596150c26d49b78fd625c403b49b1903620646278c630c82269646e813719fd02b63f980ac931b1fcc5f54971827a103c44f881b1a6219b4320490188264c64951934c8efb0b5c073877c8b7f00dc01985bf14c9219634a85ba8d331d443a98ad885d3103c99382e886430a140f68bd4850b1a648ad8b6c81f30164058808701f20c84720828517b62194201889f0fca4baa432c321050a2f6c04380f91c82219420693b890cb226c44f87e111a50de60758cb2850b03e41908b93050a1f9478e83790e161e6498f428586420a14043825d17aa03e45c985851c82021499881a7053f43448f64285810e0c8407c8e41081a227c14f82a5178e2f9c5c98585010a279c12e8bd517d61cf45758e1f13960a141e087af2c711ed62fa8c6e873f2cbc2fa8b3486431ed443287e501f20c841cf94211e3a3f8c190839f0d71219604387b50fca0e7c07c913b105a48aa3dac321267e0e7e190808704ba1ed41cf8bea8f6b0c841f2919506421af639c82288d331d148b1432181f22f9c20683210d321f8478e845c8d332f9c190883f0e720c845f387bc8643021c12e8be7010a0c8404380f904ba48fc043825d17ce03e45c68085064316144f3832117d50a1650c94d8834f12dc8dd40f980b216d414280f919fa2f9c99e40f98b6a01641428be3010e189434c86bd2d261ed43f095652c3a5a4407c915110a6069a402c79105071c2c63e41a7aaca1f84b0e8b0f1656300c4e88cbf1cb2))) (q (q (ReplayFast.packedGroup 6 0xa7c20282e8853f000c41680870b0a03e41ac809f04520bdc0c396eb272232cc14b84bc8453021c07c8003013e08a42c2882d06b2016414f842d852e4f1214fc08704ca027a14bc0e923d9027e001808701f216144168359013e03a466e409f810e000c07c8585105a0d6408c809f11363c743f582970ffe10b425b829e885b1ae42378d4f0e3d0a163a88b2c83db0a140f643e58e8a2cda08cc585030e060c08c8cb286b3003c5fb4229905a1614a8d87a104960f047498c5104523ca47734297800620b42c280f9010e01644f382291e3a226c04f87eb11622fdc09e8903003231a2114c82d081e4c9c0098ee6813f000c41680f9010e00be14b8f1c80070164017800319f9025e65f89432c5e1652001c02f000603e40438229013e1f8c12284a5112e025c20088d305761ae20a5c4fb0fc601649698c350c8e37e409a8a352051025e01782292842021c001802f0452027c0a587e301f2091444b88b1094a10fc21d83df09f601645f18ccf06b21c2c52587790112025c7ff822d1f6e3f3441b96910e4627444e78477197e311c8898e5929590d66001802f0452027c043814b01f21f8c122889704ab22c45f5424589f6206440d8a4b0ef24b4c00a825482971f8c9ab84a5113a206440d950511a5027e114802f0006021c04f814b08020ab44bd414b810e03e4001809f105e08a401782f70826091204fc0f9000600bc114809f029657ec001802f0452027c0a5808710a60ab431c414b810e57c415693672d21027e001814b00b208a40178be30c4a5084b49969106b22ecc5ac8b41164e0d0404f435990a65a4459a8b2b161e300c4e88cbf1cb211dc77793788297000c043814b06b210041744359810e03e4001814b105e08a417b84132c250bde44f897d1135052e02c8229005e03e4312814b05ee1014b0942f78c4a0164001802f0452052c04382e997d60ab6458941682972f8ca109691185659f4b498579013e0d04169409f906e27444e789db197e24a46238d6b11d633bc47185bf0d7a15441f084c72a52052c18c820103fe309406c891b013e4202114c00304520ab438587991edd0b569ed930685270714b5342298006021caeb802f00b22f8c1148cd9055a1c2c3cc95a120ea4f14866871f038a122c14987390e82006c0ec8ae885272d4459c95951606545441b42298006021caeb802f00b22f8c07c82ad274a1c2c3cc95a120ea4f1438f8bef038a11dc2458495106e08a44e88cbf12862fe42ca8649216e585c1cd858d05de01ec0ec8e168453003c0088c98805f000c07c808700b200bc0218cd50fc613ec61d9345268e191c6fc8137027e019c14989ca80870b5402194d31e0a103c1ac8970805f000c07c808700b20bdc114802f08fe1f8c27d8c3b268a4d1c3238df9026e04fc03389e905271c446394229862220bc20584a51e2214c2017c003010e0a4c11488191036224401784fb27861de2114c2f70006021c01787e309f6316c61d93452a0a191c410813f29f900be149840f00b20bdc07c800317c629dc769800f002600448a6807729ae00bc39c82e8805f103c53b80592b5e0fec8d08c0313a232fc72c847706820f7c4ed88eb0296273c6238cc9001e0044009896b005e25743f98c9b04523bbc8e9429380060a4c40c881b103a0f943f18f6f186a3454639952087cb0a4c17b80872a5e000c788805901f2004c008807707ca3c4453b881d1036206451c824b24b23bc4213cc730d110a4e17b80872a5e000c78880f90526129444f801300220f963ec923080870b543f18043112d0d6609e946306b201ec3b58d4a85ef021c00182d505ee0ab4692870b11160d66063893485ef021c00182d5055a227c385879923361dcca9b90b685ab206c40e89ed2a36221c7a842ad810e000c132d5d717d5010e27d8c3b268a4d1ca8d886704961dd2001c2650006010c99f428f9e32259c056c1b10425000e043804300060fec14780ad0b8a22c444d889d1032206c3ef82ad23ee1bf438f42ad80b2382c323863f026e2b0a147c3fb01f2021c5e4873917ae22c444d889d10361f7c53b813d1a6231a4278864685032c8c19e8b068007000c132c0432679000e0218003267d08f69db872303be4d12001c003105e0c4402c804301f2021c933840b05be226c46987df0a62240c09e823d073211c41de81b30372070450b8d29069e31aa001c04300064cfa12fc1e50e4d000e021800308b908f609e840f0725000e0218003164e213c590400380b22f8c02180ad051e000c8438b5880070ab441f8341243a27444e789d9197e35ac4d785bf000621d432b8e59199211dc05b955f109e2f0c3a08ae719362c140f287270f4a4e1a001c341243a273c6b585bf188e0ddc043862515922ecc5e88bc905aa1d0439f8aed16de097c1ef82810c92318ca63898f03520b9400182011d721eca001c341243a273c6b585bf15922ecc140874115da154435e89d1197e33bc4ed88eb188e26f46128003126e24e4825859909ce099411e91a90ebe2c2c3948eb885030d0490e89cf188e33240018201062d000e1a0921d13a232fc4ed88eb0296273c6b585510d7a33bc6238943184a242c7558003000a02f4130908084bf1f7ca97889f131e0a0211ec23d04be10a216ac0f9010e016453b8903027a103c172870f07320e4c2b181b302ca285a169c7331639) (ReplayFast.packedGroup 6 0x10e07c814b035a010c08c845c8087000c354882f1556010c44b87d904c9046600186a9023208a402c93f50fb2225c90b889d1032576c2308ea7082a0a7440a85711bd511863cb8a7b101d117600186a901f2052c02c8229023206b45eb8bc90fb2225c40c95db2355046611480030d5204643ec8897242e206464b8fea835b03e40a581ac887b079c39042d580061aa42c2882d1e9a09541ac8187030610f20d6c22905aa06b221ecd231966191c30190b085ab1fcc08c822980061aa4aeb820b0452226c12e826500061aa4105822911364b0412ec0030cc64a34b0a931a829703e400188af114a052c158825d12e90b3e00186a90b0a512212ec73904ba03e40a582b12a9908f65f582b100061aa404287e3048a12949c8939509f6020c38596f51ede292c11e858d0e3a4ecc16a42b189f61f8c00186a918764d147f586472a9e5672132c0132cbd097600188a5209d052e00188a5115e03e408c8975000622bc45281ad02332f9c6b896eb00264b0a07cc0030d5203e412e814b04ca2f543ef95d3113a046421e93568233052c00186a904ba03e41328bd50fbe22742b4811907f64a1407c814b04ca2f5412e8e7f0fbe000c2b4881b05620b2440a426581f22f3c12e814b0fe6438400186a904ca282212ec0f90232534c0a582cf04ba4cfa216c74115cd105e33293b305d3078c50b429f8e7e2d1207cc0f910c64cfc14f82e902320b3c1bc841719050ac600186a90561105e00186a90ad239fc3ef880d102a206c13c93b30e0a18fc32081532bc10dfe417840b11350de6009800f002226fa17ec74517710ba600188af19060a7e42780f981f20a7c99f811901f20a7c00186a9199e0b3c53b85691cfe1f7c40a880d103609e4158d3b30c7e0ac432042cf80061aa4207813d2e7234c440d86610c810a7e12e820b0232000c354829f14124724a859612853f000c331928d04ca481c3f5426580061aa4105889b0cc64a342a3930706fe38b212ec0030d52082c44d866303064c6c62c950c8453000c354928d04160aac44d4119845204647d342559e9a0aac754411984524bac0a580030d52103444e87e1023208a6114933f00061aa412e8a088453052c00186a9081a226c44e820b17b62f243f093668417206c00186a90cc6105a0d6c7392d21052e00188a5267a000c45780f9023346144278c1281f3000c45288af199d027e40c8720810f0664add4043905e1afc762402f8fc21b9a001c0590162027c0018bdb00864ee2001c09f00860164001808710c600bcaeb8bd501f213ec8bd84b926da1d1c5b640f9805e010c04f800301f2021ca698059105a16142168264805f027c0218003010e00bc8c18ea9114e0ba41bc882d190a2f545e384b9265d00be04f8003105a03e404394d3023200ba021c09f000620b407c8087008606b40a5845d19a906b6021809f000620b407c8059029633543f184fb1a021294b5c8c3b026e04fc1c582fd1395052e04f8bcf013e4384021c09f000620b407c8087035a052c0218585105a2f1c14f8bd523764cba021c003105a021c07c809f035a010c10541ad914606b20a5cbbd105a16145ea814b0e8e46ec5b6414b97aa010c105874709722db2083c13d18d1027e001882d0b0a021c04f81070452460c78e825524da052c1678cb3250e3aea21dc7a710210b3e04391831e3a10042c28083105a03e402c84b90a8612ec29e8dfb0c7e191c8b693951bf236f409a88d510221c9c167822704420cc20a5c229010e000c04f8255020e0de48c18f1d0b0a49b40a58083105a150cb368dfa84ab021c04f80030452460c083858500b2095421d8d01186a1c2c9698135084d10ee0438003105a161423085d90c16021c001809f0452460c75482e9116211848bd84f709da161441685d91966095478e843f0876041407295591b6e076411a44618452041c0438003013e460c75482e9116212e42304255810e000c04f822923063aa412a82e884772dfc3a28b788453041c04f8003105a021c11d822908bb1f8c15d8c5a845308ec22e80030b0a20b404f8087020e08a41fd91bb1e3a1f7c230c1ef0f7908a60018087105a08ec083809f04523c7444d87df11a508a64168585010e128470f84f704511176083809f000620b42c280f9010e016425c854b0a8612ec29e8f1d18b618fc32383fb1bf236f409b822911aa1c9c40881d9059d08ee083809f000620b402c823b0fc613ec68084a52d7230ec09b813f071601fc17eca3518a108ee00180870b0a20b411d91bb020e47e211dc107013e000c25c91f8845303e4043805900fe318c6fc82572986391c7494107813e000c2c280870452041c11d91831d520bf427d870b21bd0bf60438003013e08a4083823b0b0a4644041882d01f20bf46d1929909da13dcaac42fd810e000c04f82290b0a20b464280590972150c25d863f136a36da11dc82d0b0a499c16f85470475041e11493a5013e000c043810705d3460c9ab8f1c820f08a404f8003105a021c2c2829f0bb2182c00180870b0a20b404f8229053e176465980f91c3e4e946428105020e039403f84f709420bf46db429f905a16142a5854309423c72114c09f000620b40438c8517d5027e114809f010e03e40018585105a0d6414f96eb105a161402c80e9052e32cc7bf950909790a7e001809f0b0a021c07c882d06b2)) (q (ReplayFast.packedGroup 6 0x3edc3918e45007d04ee222836d008a10d417f844d0186144c072844d021a030c222843505fe021430e862101460db402284a504660a3c4b381b11a720c1409d88c91c291136222843505fe0214072862101460db4022844908c23cc42528561059e0a3c26d8ce1088211ba222c0a306da03340cf8f30886b028c1b68045086a5bfc16b83ff1c62476221ac0a3008a0db40cc811b0102039431084a512ce0a3c18283a587fe3812147c36d051d0bfe072862106da011417f80c3001e112423082c1046624945f5856d1022149426d438f814601141b6811b058211fc182896685ff01141b684ed01ca1884051813b17d60794b7f896703a64eac21a944282770db40228ca100ce0db402282cd0ada3c6426d848700790396051836d008a04846cd80e51ed6030c0cc83a5088a13b4226813b20aa1374697851d1942019a09dc0a31ed601141b681210186366c07280d102760e94222819909da113401f846d08d613dc7b6801303a60b0482a95c50466078418282ff00ae24941508067071e14843ba933e89ef18fc5679054889b176c25b94a8888b0e940519269010a028c7b5819906da011427b86f11de6111422692431d3d13de051804506da048406184f717d6144eb7f898f05ae46a227bc36d008a0b342b3823312ce137c0d884b500790e960228fc3074912865ce904317350e960518f6b033201141b681210186366c1ae84ed2a2e01141b680a31ed606642768d9b06ba048406180e5074a1282276c1d7253a0042250c04506da028c09080c301a200f463a96ff13510e961ae80190026161c1d281d32b8a4afcac5435d8d8e000c366413b808a0db405181210186038414383c91ed6066425084b500260b0409d8f19054e365209dc0a3008a0db409080c301c20a1c7b58199096a004c160813b00ae1a841ae8bea8277028c7b5804506da048406180e1050e066425a801305820f2409d88b9029601141b680a30242030c07082871ed6066425a80130582259a250c04506da028c09080c301ca038414384a100ce078416389668943121c26e447b8a4e1a02194c6c11d7d03961b680cd033e3c3a070c1d705b60f2497140a381c20db402280e5010603a407381992dfe388405180191409028e070836d01ca066478780cd01d2039c022808320aa06040c380a30942571426e82ff03c20c1488a846b00ce147c29083932d8a21dc99f40e581c20db402284ed059e11ec2248cbd01ca36bc25c84b506520054071821308bb129411940e581c211ec167836d008a0b044b3823303ae082422e80e5096e17442ea8ee689db03841b6804501a2030c06680f509da028c25084dd096a12dc6d780f30582344a276c01903ae3edc6c48011065212e44d444a18146121c92e8067058e1282273c56109b513964f58dd30b2903ee5e48bbf0e662f6a005c68d00150386022836d01f6112431080e117d511269d396fe81c3040407d836d008a0b3478c896703620794250925d078e11242b68e4500761c540708a3523f62042224c1d703ca03ec31084e50076121c5f580450ada112426d44e583ca03ec310836d008a038c5f5856d0892075c0f284db0a4a2fac1668811244a08ca252c2cd17d5128623f8233089e0c9c109447f810a0204160823300ae113a23dc36d008a3c3c26f84dd033e1474230d25d255e019a224c36d008a112407284b9096e03a401d8d8b1b5d1126167836d008a112411989670362118422e8d0901c608246d784b506511176109808501021172230c2dd05ae084c04080f288930b342308449089a44ac7348bea88c30b3c1b680451c5e118416e82d705b6571407982fb030e06642294461859a46a45f54329807603cc16ac1d7040e08c2167c04506da0b54167823285ab0db440e881923b21184022836d02360ca440e830b03ae0b54040821288c30db440e830b0442075c96a939b1032476402281a5033210dc2258ef308c20484305847b010a0824154883300061b1c44e447b80aa158423784db0a9611c67a18bea88df149440b8bea88c301140808329042602141548f431a5e175c22ec4c1002e03ca16ac36d008a39a408d8f0f0b9a0ca430e88330426000c04286c70ab10b3e1b692d5103a20648ec82cd08923bcc5f540e181c20664798400b8bd627444e789d9197e35ac4d78ef5256e1b7423b800a856321bc290870884bb15042a6870684b318548e7412581a60dac30c91ef024909163688b971f922f8211ec6771b6508a62c880b0831b2224445818c835b20740018779037e3ea47ff8085010248ca08cc119035a000c5ec820f90aa2f32105cc110bea2fe20d6c7390516000c5e5416f8aa22e5a0b6c16f02da0c6208ccbcf000621545ee40f9969217ac5a3405983221fe46fe404387364b1a001c0590162000c354805901f2010c08c8083010a1f8c27d82b1048a227c44b88af11660b3c20a8259047a2c2208cc043041e06b41058118835b010c10780030d5203e416a80591cf6225c44d87e50fb2534c207841304ba09645ed8b09035a503a107c0430006229408ccbdb02324ee20d6cbeb2bfa501a0a5c1e517d5046602180f917ce3352021c0f900061aa40a58043010a1f8c1588245112d010e07c814b035a000c35482290086451408c845d0fb20ab4ad9820e88bb000c35482290232451413296eb27e904665eb95f10559) (ReplayFast.packedGroup 6 0x182605394d30206384a063c07510f636bc009801100aa003ca15888110ae21541ef83ed13020de44ef8fad25c2505419a80630f3e19b427a881928ea031a1acc87b00260044007868b0d2e1a4494089810b0a0d6440e8831083a21344ee885910aa260ca8f8378818f031c2a9ca0b10ed11860538764807301dc05394d3002600440078039059a48c201cc0130022003c01c805506da08ca0f8c96908c1029e0f8928b007e453405388b72c45029e2a980a72a4d154e01f96e3229907c601f914d03e2186c30441f1807e3ad48a640a78022003c00980a703e100fe368800f0022004c05385532c8a00fc01c86211a5d1826b2285538022004c0078ec9014f004c008800f014e1ff42a940a78022004c007803f0072029cb22883f0e9e0d743ff86152496137494584930c1226042bf8a57111221949bf48898026004400780391b5e16a44ac48658afe003c6e885ad02aa3bb4b1146098ffe029cb22924b0c111ffe05396450c4202c476f8aaf0c13215c9454553814e59140088013001e00fc01c883f1b5e182405885db1dbe1b2a053c74f0ffe004c008800f0072029c3fe8619200a267c83d8fe506e6154a3fec8290ff9154e40d8f36814f004c008800f014e154c4d140a789860044009800f01622abc05389dd116a1e8c42d886f06f236f477740a78162029a3a7d6e52c8a01540098011001e00e4669874e8fff450c3ff47fd8bfe1ff241fc61b22e11ffe415835f0ffe22a4421480b8ce645223ffc0130022003c41589c505be3a623fec57d187d1fe612c8d0c8fa739c4339827f0a691f062b58f8c8f7f19cc2d641038bca0044009800f007e00e403b810329a61ccc39f87390f7d040e03b85e50022004c007803f007236bc3e0801b0e621cec39e95cd2c8a267c26e86f1092e345c08147c18bca0044009800f007e00e46d787c12c8a1f4c4d487f9105232723fcc7c12c8a17940088013001e00fc01c87d3135201dc4d18737133e1bc476a84df0ae202b23e9c7c12c8a17940088013001e00fc01c84df0ae2453426e8daf092e3b7c05889e30d96179c2ed92808f8301dc0098011001e1d0c4cf8c7910524a042f68fe522991efe13295cd2c8a137426f84970ae2278c2fa914c8f7b004c008800f0072015441b83370f7a01d41a5834700ee267c549873304620794ae647bd866e004c008800f0072015403b87390e820994668899e8f77004c0078011251621644c1841d109a215c4ee92e113011ece3d18e268f2f183c33990948f2b37143b8478780c2092c8df4781917a3dea3b2c73929a51d7e2c28ee682831b441ae800f0022004c01f8141198202c23aec003251601d476983ed083a004c008800f10aa50ac4408379109a1ee438589dd018e3cb490890b6815b186402291b71de60dcc40d8f370106020482a880b1e3202b411a472b868241a2394cb850cae2f7a38ac2d723b11bf61b582d71cee04a40be8faa8d9b207440d80d31e111b1e1e487a3117a21c235fc523061a4ea42d486808d7302dc068859717091aa668a81650e22148c23294a500cd1a8668a87110e4118e6a408786839b000c58c8b4b17422e7c3ec81cc8baf2ab40018acc8b9b21442e645d18d2e1a342e6cb2900062c622e2c8571651158e308884a8ab320a483f45418c2244ba298c0610d09144e8388b1127c913de58c83ed169513b65ac8651168d139e8af8ab707251346339918a899f2d6c586913f17bd12961ce90611be911c6742841c88df215442b8b9e88d718642c1908288c321cc3d08a4088bb079c033444d96f22e6c3258ba8889333e45d28bb30c962e0a223c6ad24d11116438886f0782290221bd17d20ca10d668a9248874b192c3468bc514062dacb5a882705ff215c5ec42cf86be20ac17f8cbf059e211a17fc71713320a9c41596b516d600745e242cf8bca188430c8b6b16fe12046f842a7905639346d3428783120d720a5d7192d8d04ee24584da81cb019c67f8f0a81c320844118474814700f409d844501ca18841b6804502960b1c16080670146030c0708287059e121c26d82ff17d5028e1e480a306da01146cb8f312be60b740cc82a7050d052e01e813b01ca18840a58966859f0f2428f852110ed04ee1e4844501ca185c30e836d059a286c51495811382147c340403d86da04ec05b803d05ba0b3c1668f19086a0c22167c13b016e0db40728621008a11245f5403d86da04ec05b80450892039431083a503ae00f422e42a7890e0b3c009403d81460db409d80b71e6206642228461008a00f424382a700ae0b3e25a84e6854f0394310861d01460db409d80b71e62066416783a5044210d4153844508c23384228828f11920aa42b688110f2a4c72153c0e50c1618740518d39051e021415482a706ba227a21ac13b016e0e9411082cf01460db4798844508c2011422480e50c4210dc2258ce1051e0aa423843a581460db4798830f088e259a1c7c2cd1e3104ee072860b0c2e187431085e501460db4022813b094613441c7844917d60b341d28d3911623b8c14743a5874a2e4c0adc15b17190e961d28b8117b62ec497486571ad90e9611c8c6f074a266465f85972806195c8d543a58eca16ec399869717950e3e072813b09a2133c310836d008a030c086838f05fe10d40eb8305007e12d4009845d04420e9410944358c4212944b342ff83ca)))) (q (q (q (ReplayFast.packedGroup 6 0x3f240b789991356117c2f385bd0dbe035c0c78d9110ae2f6472b8b7082df02c433f89b1114205bc22fc857172d05be058836f136219fc450816f10ae2d6a0b7c377016219244d8867f116a22844df8cbf1dea11dc2f3969b211e33bc4958fc910ce215c5668bd917a6025c1d3845f0c5205bc093891d11be3f5c76e8bc082df05bc746965c88bf179c283845f11e225fc27485570a663b047114097959a2a2419c8cbf0b2e250c04b90791bb126fe8aa8b98936327bc05886490cfe26c44df83ad1de65aec41389f08b8b171458c49f193e22e9c5b88b971796280c5e0885b0eca2f4a4f8c85716c22e1c5ce8a0310aa2e6c3b28b9e93df02c433f89bf16ea5aec41389ed90ae2e124dfc9bf136202c433f86491de60eb480489e99de60eb4b66837313d22d8442b921516e127a64f489ed090216544c58cbf1ad626ac4f78ddb173a47945e249ef9cba2e424f6cb8b17762f845db49e99086209c3b289e79352279c42a89e3173d279e1228bd893c7215c5e949df96c227765ce873b1741272e78088709393103c2068076938b1b0c03b49bf816226c47798b7f0c922dec1d689bd96ba2dd45bb8b73201247947468dda936326c44138eb0936302c41d68fc886df02c433f836f07723e1c45c852724ca1a041fd815f08b20b344d489b117421cec4dbcef316c126c6058867f11723e1c29383b924ca0fec4d48ef3136126d657b85e915f526c67c3885710b659c4b8f49a9973a215c5e549a5872653e40ac8066934718444ba85ad21260326064807a933f0ee41c8498f9c92318c03d4211842256124c6c58b19ad260e12995729303231cade497d880a100c007497b8b06160403d881f04d5127624e8c0f00f525d6892927492e31c8438f81e70932019a4b5c0d30cea16b24aec27d03d5256640e830692ab0fe403b49358b1a24c62c5807a9253062c721407f973601f63a28ba080f701ec03f807d00ed04c60988644921f486c1fc84549217069430e8f6a92072f6c480c84d17b923be13682d082530d4409448e3969e1ccc5a848dd8f46341246bc0d10c261efa462d1f12afd224639f8b50911701144e980eb11ae05fc55d48898d861b04007487f806600d418d8a5090fb19cc4394865903a21123ffc36d1a151ff62f786de8f7b01dc3598aa28f77111467f8679078621ca3cac365118a212a3b2c70b0f321d7e437871f0ebb148c69d472d96d63bcc5744609951a2b147798aa08abb0b2440b4473882601da234c8730cf236a2230c7751426204c239856909fd11369ab88990a9a226a1bcc5250b550d66042841c86230c44440435385b20efc1cb94c100c2019413986811a990c4642b87c317410b3e2d585ad0a4a1f9a153d11b0e3d081633480b0808f0b641df836b1ee60c1c18480b1019a030c02d826f00ce011c438852710e5011e16c83bf06d60c240668f730162030c02d8307036609bc45c88a1008e0a9c0408257141608143888067010622d42798e66854f0b640a18e85083a3a1a102c07f00fa01ec053405b85b20efc1884047916a228445b82d9077e0dac18480c3019a3dcc05883071056359410281b304de27140338047172e2e145da8ba717b2016c8d68cff0e1a18c202dc4692d6a2f045b8855d2025011e16c83bf06d60c2406683071ee602c4061820504de019c41581b3138a22dc4508d651f92011c02d91ad06a6095c3888a0b2b1e13cc3b887b9054e3a1c1ef8880854f23bc3be8142840b0b641df8fef072e10240a1405b90560b641df836b0612030c0668f7301620c1c3c4846903be079c67f89c51a9a1c3428c805f01ce050c74391e307be47a43b8404786d60efc7b980b1116e0b6418383091aca22847e4882b116a033405b89f713f6374c6b789af054e5afc23481df19fe011c6a6864900b6504c02f859d01ae08142de8e5d16bd0a9e45b882b116a0a9c5d78ba918f61d24b5a8ae0854f0efc1b58d65116a3dcc05882a717422e441678bba854f27dc6e9836b077e3dcc05882d90612359405b82a710ae2dd48338b86854f20ac45b83bf06d63dcc058844d054e1d1c5b087492d6a2b7a153c8b706d60efc7b980b1089a20ac45a864b054e1d1c73e4311a44e3fba132cfc31a5d095616c83bf10e221cc6538cff0f5e05649d481df298107c6357825482830f3c438407780ee003e0079527014e1d04a6940c7914a14d411e887080231e6438590d2801f004c00780110282260c063928b0006217c5574141814e534c063928b00062abc0088013001e214442d89dd06f2326445187d900061e4c0a088991b8a38a41be91f2828320643ca410383e21112063d623018e453403b846104ca004c008800f10b23d844c140c7814e534c08187bd018e1ee4368803910f6004c008800f2c4650ac42b885513020de43048311083a050440c881b103a1e1c51c87bb2a364b5c1ae4141939e311c063887f007201d405394d30c120d0418b8311001e0044009885713020d646b58cb5020601dc3ae872d028216ec3af92808c1321541bc800f0022004c42b8981018e21eca1596230f721b444ef8fad0c120d6c4e246099032206c418878706ba546a1acc87d018f588c01c8359014e534c03a8103018e27dc68c8c03014e534c01c807510f636bc009801100aa003c4ef86091d323eb4198807710621ccc94095cd09662a4c3a7c3bf2ded) (ReplayFast.packedGroup 6 0x216c5d24c578fc61f9403b45c58b8a2e1262acadb18a71cf45bd4c4d8e1e4aca621c73b16c11fb695587ec80574724239802a916b02cc22c446180ca0184340956a862709c413b8460844f22d418988410c42089a620c08301021fc2113cc43044d110e8e4802b005e11ca189c313116a110c7ac87931881310e18988b508863d643c996bb1883209c87f4c3f816a01ea015c02b15261bea3afc46f174e216c5e9444388865aec3af4c359132062c44b4227844e3ba2615c15901fe0e4c0df82568ebf089c2218ee9116a3f9a076c73516c100ee076803a8de7493c59d885f173d110e18987ab14de089c3c98a2d104e110c774836f21fd110e18987ab1432089c3c988b51de6209c2378ff08627110c41388b510de21c418980652d1619dc336867b0a3e1bcc023875f16cf3f845a1475f808e22d4437866d1f951bce45a8827044e1bcc7c382cd1f963fc2379c1651cc20dbc1e943138886209c45a886f10e205940338db3143a484413b88170626198c379875e862722d44138d2706261a0430a875f90963f2c0204313904e22d4ab68312888722d4437887102ca21042218067143a09dc40b86f31a4e18545b384d380060c4a221c8b510860594032968b0cee19ec28f84431cc20dbc71783d2844f22d43d184d30ebe2064421886f10e2059413b844300ce148c28f8727044e39823afc7a3116a1d7a3aec75d10dd134e3d188b5102e134c6e68d3a89a71e8c45a88171032210443788710de65a2c0b28d2700ce134cb8b429b85520a6c4074c2185b20efc00f8397014a055402d4c179136101403b4c0f834a231c22c4ad9858a100c22b40e381c62b7c56c8ae590be2b5256cc0e315be3f3c7e682df07ea2b644cf885115d92b660718adf181e2b641298ae495b33f34071833715b1303e1288ae590b62b9a56ccadf041a34a460740e39f9e3f3419b8003221a2b541fa8ad9002a038c6a58c1706552b660018fcd1f9e443456a83f5066e0b7c8578c2125220e4409b8a4718562b9416f8c6b0e7e1c9c04f8ad909160cb4797807a985723547fc4c2391aa31aa610c00315de3f3c8868ad50772213457649a58a4e34544d24c1b9586226260bc2a10419303e42b8aee981719cca8c4bfb8186377a5fbc3672a0d2fbe45f887888f721cc23d887093970f444e54be7954e2aac731807697cb22dcb714ba9904e22847f34b8b8d1a2f825c4c0190e1e5b225bcc05f054f038ca5e82a700f52adeb5f8819103a10f407283d1156d2dce0c5835c96cf21bc805887096c71c3c0f44b5f93ce25325aec2db05ba01ea5a6cb4d079e0f4467f8b2c969b22945884b1d819a2c72596ca410a692c761a883088d7f1afc43b4b1190e221cc3d78a40887b1ebc21e4a938d662a4a567ceaf1c3d2b0e2a6835c9577206440e87c488bb11741834ab786d6497a168c45308b20a741684aa395461c2c058921109fe42dc2a3836f148e1dca551c70b0eee5b14523921106de42da008cc590a460042549c6b500ed1f363e68e85037e0b9e173807a95170d6c94d4a7b8e3616c253bc6152119297e385871f0e425b145238a459402151c3b94a3d8f224dd2519c2530e161c7c4f88a0106011f763858dbb1aba4094173849100f51f6e3ed87dd00ed28ae25b8c14941322dc437435981060d62502c2d9072d280e3998bdc93fb2f044fdcbdd13eb1ccc5e549f1903e27be3b985470eed27b63b987790a3613fa4f3c5890b0e01ea4d8c3551a6926a629185ae8b9f101c2e7497f819e05942d649778c320dac0688120923b2e1430c8ff306e22f643fc96f091bf020c042841a848b02c412285c58c962e9a283c09725e11216a2785171276440a04bc485161a141c04b8b850866444430a93bb116a22e41b988471036011479b80830a663a442d5409786e616440588e5f090a2c342838fc9012e2d6c45c8ef2890b3bcc2428b8520a2185440d881d22fe21ac68d8db2890b011c5a1859101623f8204bc591084202c45d38e5f172e2c342838bb50c961214b5a8ef3105622d459483390b1e035c2de8999134235bc42d8957135a2f4c18c86df0846025a2c7c621008a4c3c6c880171576020c2608d2e8a0f22dcb904485a5de0dcc72f445f85ce45ca1b7c43302df02c433f89b11142011c0b78afd10ae2c320b7c45f02de02c433f89b110d6228445a836f0c9212144df85072d6a20742c745078eb6279c2838b608b1f0dcc02286210a66020c042841d20d658841c945339f0a4152242c85b16e9117e0b780b10cfe26c44508fc9116a192441596b5090a3f24299845f10aa2f62299c85b170d117e4df845f10aa2f2a22fcbe110aa2dc21d2cb49169a14cc5aa416f816219fc4d888a11f9222d4324816f10560b7cb5a848508be0e92299cb4517c22d421d2c0b10cfe5ad44d88867116a2e845d78b91179a0e945dd870b0e3e35742338dbc88bf3f244d4853308be2e1a299c53317322f845b04533a2aa2f84283c85716e112165bf89bd16f505be058867f136222840b789ed16e905be058867f136222842e280b10c920dbc4d8867f116a22844df8fc902de28845568b4b17422e1c5d383391aa6179c1f68533197e250c77a850713ee27ec4fe89511ade26bc47585bb1b9e395c2c786dd04c214b4b9a89770909141e1f685068a6727d4283c311173905be0588649136219fc45a88a1137e)) (q (ReplayFast.packedGroup 6 0x191202cc00300b224043c8800300b221341d8d1d517b1099e0af84548357518c9448c3a80e30d946d681370f3a01c202cc3230f321e441b28dad026e1e743cd870b17ae2ecc5ed8059170601c62bf91f10c8a3b3c27e876705ce0e641cb923b1aba062c68185c906b901665648a8500062f7c5858a3b0d16051c2fa81ab09922c9c19e883713a2273c4ec89db128632d462389af11d61f2c28386490caa01c41f683a721ee1f248258059184901c65648a3b06ee051c5ac807104ce0ec2038cb0b164e0cf417980b700e1141e36f86dd02da155c7de83a70c99132609b81ab0736260c345850683571a2c09b84c903562c9c283d4ff05be141c5ac93451a02239c1a38b950c92058c89a849d0ea2035c23b8b6f016a30ba0d5c5f515922a140018bdf1476051c19e81ab106e2d644e889cf13b2250c65a8c47135e0bc43e580b700e2192436f86dd02da155c3264507826e0b7c2e780771eaa10240b283990ece04c4856893083570d1c83489db11d6273c6238cb513a2250c1f68dd90f963ae43e4842b04c206ac0c8906e8993518c4c182532512062c90d877916b215141a3906929ca015c99489d1164e0714abc4365864636b409b80030f3a1e6c3cc87910ef61c2ca7a898d01620b9c1b294631306094c1cd921b02ca05840ae86410c86161427d94e50aea141c5938b5917062e545ed92fb068244d406b84c90ab115d66d6813706ca260c0b2864309f6000c3cc87910f3a53d4058879b2436232c0ae95490e0618742ba45598a0e047c08d8623008a0a52283cbe3109a2f749a88bb5106e1ca467b44c9866e0dd40ec81c303e6089408e8c4d0e46179430e8477099220dc48144c993a2273c62384c9164e35a45ef44c9997e213497643659b5a04dc4c682e70f3a1e644c784c900f634540b1858d186d0c8e6d681370f3a1e6c7df850713061d9c1918647131a163403d43238f3a36b409b879b1f7e260c16c8e8500063d5403b93451a020c8c4738d5d203e5a241b288328a0f1c2c32d954086471c2c16c8003268a12c46ae879b1b5a3efca9689d502c64b5419183588993263c9a284fb0c8e056409f806709d601ea24ec5eb1b024872173c2e505cd111e301844680b7058c5378669019609bc02d44858a4e114c228815f04f2019a235d19d0a4e21c21f9c3f31e92220221bd0c115d10dc6068919d06c649248e08a6e80e3067c7ca401b8f5a126433d8528801b2f140388b6b00362dfc0588ba106e21794306861f17222ebc254800d0c961a344cc8d6f197e26b42648ef486e30dc45ec801b01621cb21b8cc39024903ce075835f0062172c37e930e8037006c5d0800317b203cc4268bd681e7186400d8ba10afe0b7400180f300e243c40b786691416031472884848037006c583861910ae2f649dd88a102490c4638187090d6615d216ec0cf0cd616b2079c071178a03ccb80417b8b0219ec53787a127c209244f884fe81e7186407985ab1a1e0c4430c91b710323c0c93e871e824b2f5c4288e0900062e82079c37321d1006e86e861900e20344079812502f616bc41185810a0e006a0bdc07121ba03cc09286192dc203441b586191d8e45f428381e100f6119c246897f00cd049630c8015002e0b742c1846b17f641940f28523093903ce068836b0c3200c40928e8112ee05ec1b8855901e6298c16e849922fa5a74185437192ee0dac30c8e8102f611ac95680f285ff440c17f4311978a2eec0388c8a85ff18ac496877080e301c417f8ba1000602c4ad48bd910b238240b78b3d14163e1a17fc07106e2188447682fe80e301c4188800310a22e82188c84900e301c45c883111aca2c1a188cbd700e22e4421982eb06222284b378bd7062222845ec84370e5b215c5d044378c4202c49378b1709264842188c07119ce2e42038cbd70c420c44583807101622e8421b8857277510de1888b0700e202c45d088a105fd0c462da8047167a0c4445096d68623011c59e836b0c4235f4432881b104e10dc0148fe080e316d40388bbb09862f1418887370e592c6e439867d1b510c4631088a117b2215c5d0926f162e124c908970e80e32d543108bc504b246dc87190ef175233ac5748b2323a22f6497c81fb1bae0c42037c06f00e21f5258bc61902de19a487880cf0aa527a61fd845291f3186476a474986d215fc83f861901a2419440e934f11f20c2a0eac1d50469174658d85d1162d141e1b48c0c8957058413d830507a505be0b78003263a089c05884ab0c2a141c42a92f08a0f38745e644ab82de000c98e90ff040a02c42bf82270b564b2409b89e90956141c42a9672895712ac5e68bb90e922b9a255c855095527a624c8cff242526de5a9885516b51d1e5828855161905be0b783ad9f3e316c5e8416f82de1d7c5e18827044e2284638873d15ce436c0b7875f178622843a38b7d173e27a41d68b8e8e8f1d7c1138c711142209c65296d283771cc45cd416f82de216c3af822718e22e744508827037505be379875f10b6089c4508b9d18e2320c0b78b9b0e8e26da4f4c6f3044e1d7c45088750c96179c34689e8854b482c53787af1ebd06ee6528c4282df10cc3dd816f241502ae16f840b06fe22642a692bb0fd6477c15281bb07320f0c05581429907216c63ec73d15bd31ee3578ea898f30fb492a4c71974231a642d8bcc98c71b043ef8ea898b7) (ReplayFast.packedGroup 6 0xf964da86f2850b2d04b4a8003150501c60388285168622941898b3d10de19dc59c92df21690a1605f807110c63f2c3318a09167e104c45d828510ee0f9457984692b422cda234cfcb0cc601c4504897687cb2cbc59588571f960bac1a38ef70dd6512c1f2441380e23f2c331886e80e302fc038833316863f2c2098b3f116e106405844138f32268a199c82f082501c63cc8b3712ee282c3cc88b708d2058419985cb168601c47e543338666209c59b893121b62cfa189c0030f261f648a48679148219dc18984688dd72d0490e89d112862ccc001866321fe268c352d0751e4e42da1f2c8591f9650dc331952515e6282459f8b2f10f643fc45f88bb16562cf41a383e50cc641d485b81c52c2e0e6c66d86a50bd62cc2142c859167a21ec87f8fcb286e15fc3348285166a02fc567887710de2c741f290750932585c25586eb0f7d2c76309926e959f0d941f2428590b20a12565c66915950a163688fcb286e19a459e887b21fe20d456791a305092b3e334857f019e48dc50584f515974c2c468886e94ef35ac2a84a6396ba0c3251ec4f3218d28ee4f38c75118a08246d849f9804a3cec2af498188020d542284039859a15c474a88170f261e8c3d58a29145a26040d1854d20ae1154155803893d7285c1e38bf693ab3ecc0ef80d4888720bc22149bd816e30fa4dac00321fd268e4988b3693170d6c305888a92ef2cfc498c7331671240605c82f2882722942098aab1526226a476c5fd1e29232e6e78024825b1efc33980cf0f3633fc4ba903b018900ee01d812d187d231630389d2915b22847b348ab81aa2092056d6e5015902ae00180aa8c73000c31c48898006513a0f6c83503d9129619c84a4835b03540d646bd803231322c3c5e70d79069e2c381a690cb0b844fc4849827236623e5cea103dd1f263558ea68b0724d49c042dd8afe0b720bdc58302f51f162bf88c48053000c01447bd8b1630b23cec57d1d35173e16f85ce82530b5c094479b8b02424a2c1d63512690b8e7a2816e81ab160417140cb85c2035203dc0cb00f504ce099807a825b04b403d4139827201ea077c0ef00f50306060807a818b031403d40c3818601ea09fc13f00f502a6054807a85c7160c03d40a5814a01ea06ac2e300f502be057807a8137026c03d4017802e03520a1c0170285005600a81428b13208c41880eb0662279c7ce92ab065e4c642c485872c9e15f440f8c3d0e5b12e430585da8e471ce493f46fd899227c233ac64b2c9913263cc8559099117260678675092e16ca2c6c045183115661b287991fba00363c8879906ca084424d8559236211247ee8827001a18dc2c68b9d17322e1cb5a8b610b922f822c6c8510b1918de5c1885116e91726346845e8b372e945d9868d17291636b5a86fc8ab310cc10844c185ce357224dc21106ca1e6483d88271fb9117e6218b9c874b25ec53b4105820a28f2108c79906ca04147ee41179b1e2f7a082c10506ca1e643c888270b92166c08b8841115a380c54193a0822f166c2e484c1022e209c08283650f321e443bd870b108222b400683a50c6e126c3918477091608442ac845f16951566224855909ca16341c1885115f916364f58dd30aea3bd462a44e5a9662eaa22fc85116b10846412845f13ce56e4108449b904e0d943ce8dad0f221c740f48acf09361f8c25c8c3b1596135a24dc015003256e405393270b190e963c881050b92209c2cd8841115a00343cc8365022e1304224877b0e16208c17282e7204a118c23b848b09361cb480484e5074a3f4437e85951ba627ac6da44e597922c0c5bd8b5109ca0e0a1d2d009089226f437e8595074a262c6e98d6b13d60e0c4da472d9f8a17622cdc7910c4236da24dc3650f361c2c04287e50b36126c812971b08ca48ba394c827111258f405346fd97922e945d98b9517162dba260c4c10b93438c31b458d825e518a2acd6ed1791130608b8827020a0d946d6879b0f221c2c2ac88ad0c6e185424b8a77204a1c8c2be8581019e06cc2d98d1502b2260c2e484d71d6613042a587788aeb5ba45c64559904e1e4480c450783420c42209caab08261ef208bc8ab104e1e4467d8840820b1e442838827020a156408b41ad8cea268a08bccfb1d6904162c682d905ae141c413879d1b5a1e44385857506d2345c0f288472d6a38bc2198117020a0444187907b0e46055c9b581ad0fca1f8c0c68fae8cb718642d745758a0e209c2ba46378f2236da2e5c8ab104e51fc44c87e5152517262bb853f26ae49e22c6c70b0a0e209c3e285758f225afc6db455986d246d2283c79906ca3f72264c79126d10e8e41883a322a601ea1b2c0030f32015cb4a4135826a01ea191c2d7163908be8ea822f0ea62b52117c7e9205502d62f58d77243901c62a080b080b336b4acb80b080af36b402b80b12b2e01c202bc3650d160c8c6d6813700061e743c8870b00b21a949d986ab0d4e01dc12884c90c6e13f43b082e71472173c91d8057045e2f645ee8b9726a2156403d80b501ae44d42838b848ab34ca40ec875315dd08be1b280590d561a9c6d681370f3a4ecc03b84c909fa0b9c128870b0ec228e402b879b0f9a486c1cd923b0b9e18dc35283230f321e44345884d17ae2c2c5ed8b2716b22fb42ac80b500f64ca40e281d9045e31e22accb9501ae44d45c185078c2644ba264c1ab2676))) (q (q (ReplayFast.packedGroup 6 0xcbc198813504421c9c2ce81bc8443000c0108b0d05f60cdc0f182210446019c08d8cc108825a2a17dc10515de0d245ee4021866e000c01092510dea079c0f28a19020a2bbc5ee8343183e33ac5948d1505f6148c38f881916f11bd695a8f97061d008619b800319ee2f740828abb108632f437a85a7004133de0b18cf703be079c03385270a46334c38f4cf7906a058c19b800319ee0c1c410872111aa330267bcd150e4233be386870f018533ae19b8003183e3efc68a925d238a4ad43904c1f866e0c2418782d703ca2ca41a18aee837b148c41a833700060bac1a4942d26a22bbc60f8b85092e47c424885a90b4a19ac32f81e3058e032c660822d0f4e285c0de8d27013e4f7c19784412529307e41a8003183e4eccb8c9376983f1644291800317be330434482cd02ca1c6e0af844f07ea32ca2cec52308ee192400186630cd22ed45c28ceb10421c6c5e5802117ba17d41868b0d0b3a2e5c24e8739285a286c5ec430d9b660c1c1868337016e35e441b459d8cc6000c334802117ba2ed45c285f5179611dc32482eb183e167465f89d10e722f6441b8a1b2859307e6758a190f5e40ec33480b7183d33ae50c80030cd22e143318bb5189e10f40828aef161a2f741a485f5106e274465f8003176a2f743348b850bea192475b4c1f926a2064410870d1b7a56ac3058c3f0c5e17722c1c9350b0641343224abf9bf22afa347c13d183d155e2ab868f0db932764188c9c99cf4944ad54ce187ee500427a955a99bb32fcb4d4ca18e1632843904cd7a18a0d7431f4cd59f6e334e38680c299a3275436694cc9997034c67f46758d2619d258dccb924122c6a660c3b117b932e6ad1886e826324d40b28161026213f461f4cb78cbe04f43558dd09967214c5a14ca580321c4c2a34ca384f605840334ca183b2078c033813529e9327e49a813f0c8a566462d47cf8ab21c2c64f421182de1c2c650821101621c8438f849509161f3c2a396c5011202145004ca182de1c2c10880b1193f1c8438f8a47092a122c2a34c99956e02c4551816e98eb21545734aa38e1641d43cc8a47148b1c7c522877694bf443423447f9916e449c081461b8e1641d43cc96c50e3e280424a848b010a02242a34105a8d23fc464c8ab718ea51a47f8816f19321c2c08287210e3e122c24a861b0ff22a8c0588a5e99333fc4a348c750c3605bc3fc887c820b3fc4082816e8ff31c2c80187f898eb3fc463a946899230b9c412436b86d602c43e280d11ace45f2645c491098132262c085ad0b56033c505920e990731fc5b88bb517b209165c28245179531fe1138bdf01623f6230dc61b28d131e606285ac928f060c00a48459426260a30dc61b128e5c844228102928f2f2c57788c122d5151e3b987770a8e13fa41fcfb10fdd01061b580408d9f215c5ce4103821e186c42596dd236221040208103109a0a52081c115020605ba136c947016109761c88409080e01da08ac4690fd24412087c10f044e46c443e410f8c3623044258571233e206c08a85af021e138208ac8c1233e206c40c8c890c36212c2b891b10912124c63c883f021e04542a092710e0e097404280810d9d0976942825d09fe5ab43f8880304da1dda63cd16f010a152c9424c758c423b7c113816f1dde125c43ec0b11fb91fe63fc825921d6233a0b8c4971aa2043c0b848458f2a2c32268c0c3187d042e30888b7108a19cc268887d0b66042c9084103916e040a638c75516c118162ff8605004233e262dcc5b1d0a1904322854500ed316e09e8c7e98ab208c2d548d981d6236481b81d30d5a01da626cf4f072930f6387870d103e30e606285ae9263125c30a84e109ba14f44984c3789522d12366ca6f079e1b32379c70f0de51b3633e8a6f19fe079c366830d10422d7453dc4910e491b3653781e70cfa33fc2d48a7a8d7f0a9416c86cd14de19a443381e70d7e0c3453dc72526921bca366c2d913aa353467f87ad01a61b349c38a7b10490bd666582f4985f44a45694c2d905a3aa444c840d13893066549963d00ed28ee4328a3a981b0aac9e04c039132225c2068a928217042c15845639182158a5fdc82d138a1e7414b807697ef39ac03b4121808a0b542b8861d1eea138423180c327be048246cc8310d6223625e8c35122f91ca6454947d18c61ca24e9c0c502411e0e25b84890f0523a61aa88310c1601144328d4711d2279c0cc89d31f8601da4e2c6c113892f1646382cd0ae2205a487c5691751201e4578ee51526225a0cec19d118e201c2b7890e975f0a7403b4ba9916253a25c5c6bb0d6e01da5b1c80f1eee1fc259bc4331dd10ffe166881087fb0ff41ff8076963b0b2c033489d952622720c0cb1d0302005258ed43f0302050a58bc5eb18052b3e40c8ff694131e9c6a049b58dba1b7c2868e0082d705ac093480b9176202a303c60718291ffe0d288c70ffd25c6390897103ce077c0d645cb8d3a5d02234c5cb08d25c1a079c60d01e5172e2e58b3c92ef192c5c54931892e59fc2bb8d410e4e01945b147f984b23292379c70d00f510d658d84351ea5172e113828488d30dcc1428469104e396a234cb431f962ce400180b108d2172ca1a86eb8c320b741b9816f162e19a493790f114b612ac1e9827720ea08d402291028b9718641b98ed5167a595c3fc96fa88d31d240584413834a3a2a038c28500e2) (ReplayFast.packedGroup 6 0x214150825c81170d14548842100d201ac025806d009201348208215011e022c4b18965126626bc3a1873715422ad4087843d1dbe2b3460f8cf1038a2a540fd821e983f01a4035804b00da01240268d59181f2154479443d9562218c04680910bca10f430a86e3000611221a2c06900d6012c0368049009a41041a28737144d0d164278abd07560d144a48963128a3c946ac4bd98e862a825bcc4890b5518162fa85f90bde2a945bc8aa0887b17945588acd2822557c34b860515510ace83a82b3087a1e6438f96c50c36145c9b58a6f2a490ace159951296f34ae45544af1891216ba568c70b221509161228cb295774fc4355864094132bbc01090fa94072f74003c0072215028605086de93f70d8c607484b976a17d45c243d580423302122c3d504891dfe04b8bc0848b00845ee824519811d261b28c3104960e5a31cc71109fa52049e693b2848b442c00382bb1fda5204122928b05ce13d41fc955a87ab00845ee83a586ca442a082c70b06ca350204bc02113f5010609b8c5a80430414010809710fa0414010804117b205bc1d2915c80434ce41ea887d004222dc3b2816e87ab2dc402090fc835b1c7c390849903b2078c0d680668083008430888c1108201044254245860218e2010c245004205bc5ec810517960f545e083a52cb10f565e5802122cd07561b982dd008a03140ea8066848b280c0828ad1020a2ed40108bd9048a2dc404b887c804331fc113931d004200fe1138fdc8043041450180210afe16b401f8a5b09ea13f476a82270e920b7406283d5146a019c1649554807f280c010857f0b5a04145da837305ba211c51a8819103a520426591d7018a00fc129813d0efe0e6220ccb1b0831280e30c86210c1a320a3d3c4fd05cd104e46a87a72861009e209802707f9259e3a58b708d631ac403b4027834a303c2b48f77102a3de468a802688270b344638412923b480406a46f9915e1f8454986f88e372a0451b8c268df31c8437ac8191135169e1668355046916960f78b9c8b3b2e74299c7391741115e30c85aa8883230465844178e962a821ffca2700da01ac034804d0092012c399904085f72a84174c06d00d601a4026804900961cfc82042838ea22a8211bc8bf1b0508a616288c7034a303c22b8d15251d088e4288bde8443000c0d7cbcb000e2f040108a02833b011414780850a650086001802117b2001c8ae40218162000c32f819d020a00841b98003020a397c056402180064ce4003c003000e008408286f102de1c2c1b2871f0b4a02c20cec82b21b202c2010c003198206bc0ce93b303c61e9c39384770006197c5c28bdd000e0084324849d005a2e5a0cec1af033a000c5ee80210c922ed4110822323e2078c3938bcb092e1cfc5b8422380062e142fa906913a232fc0018b8500062f7c8bc82830b2908860ce8222835f000c577800321f506762ce8a19269219bc001844105f6079c0f1826f04f620843869359029b04fc1cb400780062f2c0038bdf0cd2286433784410162078c2678bdc800f000c003870b22f1001e003814d033a02c40b791f106ca2bc20cec003198105360019374800f218c0018bcb029a2f740038b0d044634142674007800605340038bdc829b000c08282290161001e17482eb0006001c5c2822904424d62003c00305d206745da84211652218c5e580210e2e192451f8a890c4a175c2c885f510a641a48368b4313a2275c4e789d9197e33746b589af04460ffc7f682bb00ee05a41fc8f110d1618b45c586dd0dbe1ddc5cb92ed029a08dc2c38ddb1b9e001c7ed8c29039206ba1ffc8630597000c98e419d80064ecc33088c705961e9c40788171eee1be4659819d2ad201da174c00305d61fcc43180210c4a175c1ff8b8501622f741748bb500062f2c20b84cf8e822bba1ffc003179647c4504822922e90ba65868bdf16b62a2483489d112860ba426742fb9432167478142e98bea326a114d1f10cd60ba2111c00306ca4c72110d1f10cd63c0c3d383b5142e124481d826f027e06f617383968043000c0108b0d037a2ca49a8833917ba2d6c114891c837b06f411180210442058c37a83370006169c85280b11e6a1c6c5ee8f93285a378c1fe41bd8442058c0018021161a0bec40c882b17ba169ca1681bd002e1c7c0a58dbc844708840b1800300420cdc2d390a501621c6c5ee942d07fa008400185a701622f74a1683370442058c852871b0dea0ffc11145a78006008458682fb0442058c8f885a90cbe078c2d388d50e4d1c6e00b93df01960cba37ac57f214a24d21ffc00300422c3417d822102c61a9c29f85a711aa0ffa2d3c5a70006199c0588cc08b4f08840b1800300422c3417d806703c611043448cc10b4e1bc2220c59d19fe1c9a111c22101060fd498b800300422c3417d81630c8e146427d8067058e078c0b78bdd12ce4dda110c00304420d94111816f17b9088e1108003004250b49a881bd1032207c410870d0e1e4f7c61f9261026a2d0c67f885317bd06f60018021161a0bec9a8942d0a4e345419b8c4f037a4ecc8f88222837b000c0108b0d05f6313c0de8f0284472f7c41a8cc10d120b3438d42218006008458682fb04421c840f18a1923e202c45ee81bd0e3d08860018337103208845ee88470c3202c2110c70f0e1a208440f8819000600845868337106a50b49a882a7187e)) (q (ReplayFast.packedGroup 6 0x4840f78a9c824312ec40e881b135a215455e884d159204847a8941110ae1a2ca8d8aac807b0bec0168a95004e20d40458a8d011e02342da84bb1066258c4d6887b085e175c54e8417024220dc4e78c47008a00f430e8d9b1522035cac344bb9a321ca21c7c02703df283ca94409f805a2a540458a8d00da01ac034804d0092012c04f844507da2a74087838f154217e455887ff03de4102087c02d152a027c22283ed153a022c546806d00d601a4026804900962a942fa8ab10ffe043a1c7c04b009a01a4035806d0092022c546809f0bca473c513802d152a11141f68a9d06da4104398838f158111162f2806d00d601a4026804900962b344168aa9208217ac2f88aa515420d3e8e787c0813f027c4ec8728864b04cc033409f80da01ac034804d0092012c66289af013e2b342eb8003105a2aa48208325082e1114564834f05d111164528444882f2ac43469410869f01b40358069009a012402587c110323504552871f0ca23ada192c733156a03c43d187910759027e4d7881d103600b454a806d00d601a4026808d0092024402583ed153a0c9455886e12abe1a2c3488649155a190409b863f2082027ca7c87c6813f206c31f8641026e20640458a8d0e662ad404f89f303c651ba192c02d152a0fb454e8121050721345644121903a22fc1dc8445134a21ca087c0f1208100b6036806b00d20134024804b208200b4078c739158100b6034806b009601b4024804d208203c454e81211522009c016883713b623ac4a4810f15920e6c14188bb16221f02016cab901162a340168aa90be22a8402285eb154a179414187330e722ad46af8ac0805b20c4141808b151a0d6c0168865155a279c46286af0543215c566428381e2022c5468ab1050617942fc85f50bde2a845528aa906b615f4445428381e22a740908a91004e022c546808f011a20dc16a89db0c0a23ac5548949085e0e741ef8a9905be4072078c0f115520a0c1508ab105c3181416ac02721710a86034806b009601b4024804d01162a341a782fb20820d5449982e115820b344638d3d178a105c1ed428381e22aa41a7808b151a179415085eb0be22ac45528aa10b9225ecb8c897481e303c4558828305430a8416a428381162a341aa82831592214c7898a98850703c45588027106e2764141896481e301a4035804b00da0124026808b151a0d5482083251592105c07882df087b214c54c40f181162a34418915313ce0cbc19680ef01e208246d88077097610f42ec4417869e022c546840107fa2b3439c8ac110aa0b344638f770f222af2192c06900d6012c0368049009a4104170c34f01162a34499873f15822a843d18bc48543032c41185e505422ac42f785f9155228ac55042a1904617940458a8d05420c944858aa10be217dc55488d915490a862f282e101162a341508aa906aa03ac6c2835703a636c2150c5e50196208c0458a8d06aa17ac2f88aa5154206940228489068a3c3c68791250ce20a84af7434f80960134034806b00da01241ff42d581162a342f785f90bea2aa45508aa501d6407464e90370a920ff2141c9af011a024445e841711d21b82090c08b151a04841418a9c8243022c546834f05aa0484558802713020b5c047808d012227644ed89af11d61b844a4842f07360f7c5e88129154a2aa4711860293030b54394c027106d181634686038d2e175a21ec60305d31cfc55042d585ae022c54682d5155217bc2f58ab1154a28ec39442d58bca022c546834f087a20c44328ab113ce18142fc888b1541009e55c8027153a0d1c5488341152a0cdc0458a8d0e662ad438a8cd5274d009e4b2802705aa2a4419e8a9513f62b2445e808b151a0b34036806b00d20134024804b05d22a846a390410e662ad451187a3102e2d8c2b68a1d1301288eb32900c882f01b40358069009a0124025868b19b22b3434b869115522ab48548a230c16105c51349fb93f611b2474c08b151a17bc2fc8aa911d22a824fdc87b10a2175a3e0c733144d0b560458a8d0507028c17d4027866e022c5468027152a0cf41a08a91153a069414182cd0ffe27ec92e83c915920b54236c84d15990b562b788c715b2101454980770e0a149c5d442839582022c54680a30505009e4b2833702422a441a38a9d01162a3416688c7004d04860458a8d0242207c3e08b890c3a011416a80c308ce11b426e4b8981162a3420b8715156928ee76381d701a904860458a8d05ae1ca43e08121082e2ad45c48cd30e2904860458a8d0242259656089338e722ae23e0c08b151a01b40358069009a012402593a7144e105c3a2812115811ca60688ec703c249c221ec83114750e867d087c0868b032c2448c548543022c5468067194636320fdc2d707924c22045c06900d6012c0368049009a410404587411589022e034806b009601b4024804d2082022c564822703f509762be8619206e39dc0bf8a56843f2284566420d8c961b8a045c06900d6012c0368049009a410404581fb8e7a2b02087c3ab1291022e034806b009601b4024804d2082022c54e96e517b1022e034806b009601b4024804d2082022c19b833f152a20ac7958bd881170d14548806900d6012c0368049009a410410a808b129254a41cd83a107be2a6416c810f152a0fb456688270e5246c4454889b11323d54561410f85b2386c8a581b1041a) (ReplayFast.packedGroup 6 0x848d88a6c81230244540821f14da17bc0018a89006e00cc34b85c1120e27643998a71006a26744dc8d1d14f20d9438580f114fa0aec39f874114ba29246828a4d106e12cc19b833d14b2294402282cd07fa169c6a380770332039c7028f311106328a141c73f14b9087e0488a8100062a242da8035006600dc10f8a7d0e7e29741478a610bd616fc72587410e6626745248a711372347453c83650e162f146828282851f0244540873f14ba443c3998a70850729641a38a4c843f0244087c73915010246058857f0122184432f810f043e29f2136c0b10c2222dc136421f8e621cec538909514b9043e0588541016e197c308857f044e158c4608a85066e21044159445234e293452c887f19ca44fa048c003151202444ce89b901e229f41138105909a2a12078c035006e1f0c397409180062a245368697006600dc2e1408f8e1e1c3461c408d926a04d461f408b96822144599406d80e201ae541885f174901a620783930722012c79481390e2204bc505877110e222843ec824b00d242dc5f540699416019c3888523009b1c7c5f5404b84a6092c09c812f09e6019a024c793117a0134025804910e1013645e82270eca2ef2025c2272379012650e88bd0f26089c2b68049177a2f1c39b89c115d501263858f32807b2e841138ba2804f009c4fd8ac8804f00f40138ac5044e2b04034806b009601b4024804d2082022c54683730c321cc439d8847156a0964550403d804e2b141138ac100d201ac025806d00920134820808b007a2a7445c873b0c1100f60138ac5011e2a4402380b1155a2a941138ac1007a2aa4034806b009601b4024804d2082022c0468ab112ee3f2c10f8608811f10840138ac501622ab45528227158201a4035804b00da01240269041007a2aa40458a8d01220bac0468373156218142f38e2312ee26b45508d6f1d2e163a046c027158a02c455691b1054100f60138ac5011610cc546402780da01ac034804d0092012c01383fe805b0ee43c04027957203c4036806b00d20134024804b004e1e443d188f3109e2b22013c10f153a04140458a8d007a07cc0168a95004e023c046828f159a0a0c1ef842f12c625442638eb915322a446b0838e851f043c54e808b151a01b40358069009a012402582d5152234143858c0e850722bc14d8a930dea1764109410f820a022c546803d005a0b344638283159a043c487901b05362494202821303621be2087c10505062b340878aa5123a104a141c105021e2a940458a8d118e0b3469e82830f462874605410f820a022c546803d005a009c036806b00d20134024804b021e487441b8aa90bee2a84820828f153a10f42128a9105aa20b456642d5807a07cc0168a9505c20fb4a768962851f0b3474a820d85520a3a087c591020a022c546803d03e600b454a8027139e311c0878a9d059a231c69e820d07e22a6490d9550841b04142c8810f153a175c50f88511591043e4ed88eb139e311c01e81f3005a2a5401384c72a520b8454c83df021e0e3c5664105804e2ac417d8a9d08da175c0828aa520d234ac106410595620bec54e846d0bae2b340168a95004e04145548d1f105a14741ef83e11532387c301883705aa276434589af0df6557c3278ac88c07022c54685e50bf22a8424b87831871147601e81f3005a2a54013808f011a10bc4b18951062d11b601e81f3005a2a5401382e112c625448e642fb85f622c445e828315990bee036806b00d20134024804b05f62b242368791109e23ca25dc5fd092e25ec687446d9562022c54682cd05f62b2428e8105155200f40168f7720360a6c693892508da180c14b881909761c82301c81f13ce17660d8872088db4aac236451d81162a3401e802d0f4a0a6c40b851d0e4e12ee0ec821285f7022c54687a313820bec28f886e85f72874438403d807a0bea20bcf4b11010b860168a95004e023c04683ed085d04b6309812c82431b342d88499092236cc531403d807a2ae2082c5ef05c100f601e843d156212ec0908a9d007a10f455881050bae00b454a8027011e01b40358069009a0234024804b13b2276c4d788eb085e25241ef83e107362a641068aa5082e1f02106c08d012217d4106441781162a344bd8e1f0bb217942fe84171551176624b8f150b5e208438680a5072512ee013808b151a41a441b8aa50bca17bc3998aa91a3e2ad4222c7831e2a125c3878c38820b00b454a802700da01ac034804d0092012c1f6952912c63464834885710aa2a945568abd020a1f0221ec0f1087a2b2445d8445159a1ccc55a88550eca2af2222c0f1087a2b2445d806d00d601a4026804900960e3c54c831310ba23ca21ec84d159a10f41c7c8af100e3b943ef8c18869f25ec84a42e98de616c20f7c1e5060e20846c98b5c807b00f40f785d710be2a620f7c03d10b22a62090c7391582022c546809f859a027a01ccbc500721ea450e403d92ca00f409083df071e2a741fd8acd109a2b247b08a1b15622ab434882d4824301b40358069009a012402581ef154a17d42f58ab1155220b48208acd0e72048456041ef80da01ac034804d0092012c82085e505d201b40358069009a0124025834e813f0db478c403d80da01ac034804d0092012c04f9041007a0bec2f284450e722b043998ab5239e2a942fa8ab102433d84141403d804e00f4554882d159a))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb64347852b1df601dc0c78458888f00cc0138909121a23ec491909085fb50dc66482d90b8d052608280bf0112088c05184210792286c23689cf13b235ac4d782fd1a420e3c32488671432096c223883517c621648a78a1516622cbc34b8cc90dbe052438c8b3c888f0b646ab824b03b631440a6438f8792154c85b8f8085fb022450d83c904460d8c1c78bcd10b22cec16c8d571b2e03341f882fc871f2154111c0a31411022605f8089071e111c2b18ba70446028c28e45639fba22f4237451d917a1b1c7c0847a88df164c237444787923f721c7c3630c2e034416a8d971fb9022605f8105014602241e2838f0c2e1112044c0bf020a028c1c788350c2e0344a3082d501124af466084930b5e16cc40f85270a3250049a1438f86c620d42368be313a232fc7ee83c9063a0b646cb80b7019a0e3c28e8649088d14762a9875e888f332442b8b74871f2ed42e286b8863b3f2c5b3408986c620d430b80d128c20b54222830b1b2e4af40448cc1092616bc2d9881f191a4d0a05fc0bf045322fc18e40bf9fba18740d280bf071e4974ac99695034a02fc30e80a3071e0d8c3c48c6a817f0d8c41a86a70d5601dc1148447023202fc5ef885916820ecc1fb82511fd1111e426844688db11b485d8adc88db48748598ada88b30fdc7f48299089d111e41a83630d4e1aac03b822901464002114c61d034a15c4114878e888b0b54981443d909a173218ec3c901460d8c0d2831c8827192c2fa8cc887ff028c14dc29b15a50ff60ed80c287e333fca88438f8ad619843804105820a0d0c14d431d9b920c72150cb5d1046185c150429b8e822c7a082c0a3020a0a6c5778003071e2b7a1edcb5d10423c8c635438f85b22b9214dc0a305350c7643882e188b209e416842d596ba208c150c0d115e10a6e16c885915a90a0e2b88e830452054635686b0820b028c7fc80a301e20d8c183830903be079c06192bd0e1a220c85740f181460f2457683b310a62b52048c0a318d500deab28076806b184c45287d30ce639c446b85ab12fe36fc1e9403394ea0244532803301e235ca019ca8101e202445328035006e0414544829b00660544141874114920db4166887f12a626e439787b90e7e1ccc80d88151e86297453887a30ace25f41ed42839b3a00bc4e24151812229940a88a4906860d2452891a5149905460488a6501e20544528833d063a29320a8c0eb05423672019ca81020a2a240488a65105a03c452c8033066e0d041a58a5114924a9c43289e7050500ce540810515120544536873314e20b840198a5105aa0244532835b0b120a0e4c582828067273c623803500660c6a0a8ca5915020a6c0488a65020a2a2441680f1006a00cc01b86af254e0e3c5288a5507c244644298953150a26e40a882f98f721cba150c1d31389041614d82a114a2041453682f9067a0d041a18a4d14b2292418ec0a3021e2d9217cc03505422944019831b006e00d43998a7112a6255c4dc89db1a3a20dc53c873f0bea1e443858a5d1a822982082c2a114a203c401a8033006e1cfc3a0873314ba2924538804505f20fc418e89531372347453c876502090fc61ef83ed0ffe296217cca51066e0cf493b8a4c85430a0c0488a6501d6182c17c84470e8229242c6819b054201da17cc09114ca0be44f382d505f720c41ad886485f30244532860b182a12dc25c80cb0e8229241ad901d07fa222a150c7390e8229f46a38a48821f07941b082cd1f6e08d4116810f225650a4b3581091209043e1b081e51f6e0f1c50b870d01864ad2078c10f149a03c454082a1150a1ccc53887390e7e1d0453e8a5d149223743d188bb03ca208484c872714da3d6c5308477092a21dc2fa864906190a86150884d15110a8600182f8821f03c4540810f1512000c534873914fa228c150429b8e7229f2087c29b14b2043c53e88bd02090b863998a710122299441b90690bca17e43a08a6114ba292468f844485370a6c53682e1021e29f445d82fb10aa29e2087c0f1021d0bee0788a810e6629c4385809114ca2a144298a55231e0be64288a6885c30a6c5368037006a03c454083470e6629c4528887f129e254c4a189b91a3a1ce453c8a7d0e161e4445d8721150a07146f4429b806e00d40788a81068e1ccc538842110f61b44466829b10fe253c4a98957128626e44ed8d1d10ae41a453c8a6914c219a4352429b884221ec07886d111a22a043998a7101222994418829b14c2347c42a8a791aba3bbc24880ca8537108443d80f10da2234401b803515020d1c3998a71119a1e8c0488a6520d227444eb89431372347453c870b05360b563a08a48853720c41ad88650e42279c0e2894d1be6295210fca1304a60f62078c0f114920a6c08280f11492089c10f429b951222a410fc73d14f903c6048843314c902460198037012229a410f8a89053603c48d888270b8629b46b789ad05aa22844548a8514fa193c72b873d14ba5ad452442d5812229a40198037053603c42e189a112ae087c544882705aa292439e874314fa0be452e42d590860cdc80b887e85372a040488a6905360a864288a8485371ccc538874114921cfc52e873914fa087c54485b5006a00dc45187a310de3ccc40c828f14c217ac2df899d13721cbc3dc8897204622644078c350a7e2eba147d09903c629ba10fc09110ae29a2078c69f0d1a) (ReplayFast.packedGroup 6 0x497405180252572013c04483c718d6125433f860b012215b446a8eef1106135c294870d0972140a048c08b01e21d4c860408b804a0d8c048808b096e03d2045c3630122256418780cd0116009430585df01ee02fc07acb5d060d02fe24384d90a2a03841834091819a022c032802501460d8c41a809103d6125405f84b70e1a11d4441851b009902fe5ae80be8123077c04840cd804a028c1b1882313ce050418340379162318c01b408b804a0d8c045882313ce0c1c0ed92bc81170224012860b06c6022c07a81a7019a06643658fc301fa042496a85de819b069c07a80250112022c3058363020a047c2ef80cd103a2564033827504de076c22781b70316050c0fa86ca820b069c07a80250112022c02792b90cfe182c051836301d21b2c7e1853f01ee135c187822300ce04140b38fb7091650fa111c363061e0224051806104ea47041378181089e0f6c0fac397083d069e012860b01460d8c78f830704524af207ac0250112022c027860b01460d8c41a84b70972069c0fa819f00ce03d42ee92d507fa256207ac0f52b56076c18741f586c6088a0d3c3630d9617540cc818b023e114c22780cd163a2322045c60b25720d8c416808b0d8227143618403034e067c03382bd08a222c42bb81f5096e17545ae9097028a093408480c309c23edc24f424d96ba0c3c0ed8c3e83eb182c2ef80fd04c9069e4e284030d82182c95c80a306c6114c22788b1057a15dc03380cd023e0c3c2ea84d7020a05267db848b036d04168cc81ea811720b430592b901460d8c75f8297034e177425c95ab00ee3edcab28403093e15dc27080fd089e0af482e889e81130094305804f00060224045925d029207d41b18105036e093403b84592d290a1692f8066849b182c95c86b71e3e2afc95e410581460d8c08241f581d21aec2ed4149804a182c05183630499022e044804f106a000c012860b01460d8c032808b119207d416883b30292093625b822398d63edc0dbc0c32b56047a0a4c0630b0a176c9cc8def2bfd022e2b680250c16028c1b1808b023e052426b84b719ce31aa0a4c0a3092a31aa045cc6b00ca018c46a8883092a022c3934089809e00940518363011206dc25b8149033e028c1b1822324ba019c187822983ce31aa111c199004a12e403b82c5096e2d740cf80a306c615b4184844b1846205a0dbc1b703321614305836304460b14114856d09be135c07e81090a4a177c40b844b25a908a60cf85850c164ae41b1925d0d12019c114830f25aa076c2ef80fd1bde56ac7dc84dc84531614305810901ea13742ef88190fea0f5c91b41b7833216140db822904472e2c03b8567044508a616c83b306c60fdc7428fe90486094412687d7061204fc2b681091c8a4afa0dbc2d9076612dc25c807707ee3a147f4824d027d02260cc80250b0a000c027860b25720d8c41a88c903ea3c7c5fa8223097202240db80768447182c2ed80fd09bd02261b18025009e066404481f50c163c7c0cf8585014612dc6359251061256ac92e85dd092a20644f98e350e3d07d60128b8b0006013c41a88c906c607d41d982d9292507d60019694836f0ecca494089a572182c0518363021203d40448265096e052606181059f6e31aa044c5850c16176c5fa84b703ea030c7db8ac6809f009430580a306c620d41e4804f0b0a286c044819f029204240db8f1f020a0c1a0dbc60b04ca12dc2e98f890185052650d858507920c3c96a8d9707e23e245ae91ad12ba314408c40899436009430580a306c620d40a48d971e3e0464044866f071d052601280a3106a033404483c906c6182c78f830701460334082c3f118d5022650d83c906c604645c5838f1416116450c862d057a4e0c227404f8792009495c80a30a3a028c01283c90c160d8c044819f009e208c40e82db16ba0f6c25b8cff0bbe257407a830e809f0224012860b06c6365c08480f5009e3f0c396404f81120d8c6cb80f507920c1c0cc80a3004a4ae4027860b0d96176c25b8148811304140444149818605060ef8c6a820b0d8c051806d004a4ae402783c90c16219c1c781051042208c40e82d916ba3c7c25b85df01d21b2c7d2841f0a4a122c22782790f61041605183631b2e033467f8c6a8113028c01292b907920d8c43b83db1b2e0c1c066868100ca148c044808b836e030c38681ea811320d4026406d87920b441708140809f0f241b18088804b028c1b180250006013c03683c904520226453851d08f621c40cf82e080db0414012804f0006028c1b1806d011601ac458800306c60ecc16c8ce307f602247b481990286005405fc0c30611022e41a8be3106e27644d78003089202fc0a4808b07660b641fd83910446113c0c786df137d088e14c88ee829320d45f180030b3605244288b868293000c2248149199202dc14283b305b20c220a4cb750d1a2dda05fc37700d701ac045406d80060d8c0d288b300da02261d989e8809f000c1b1861701a2518416a830b088a365c92e84930b5e16cc40f8d150a325b141d640258112009430b87c5078a1112012c089017e0ffc08283630446052401283b3286d009678b8033004e130c210883517c620dc4ec89af139e35ac6238cb513a232fc17582fd281a21348a7943725f6013c32a865914ee0fcc06c8447017a16646e7846d11f619344b689850dc200943a2855e88db)) (q (ReplayFast.packedGroup 6 0x4741128374805304f40898dd10cd209e4001802913fa213407d4029827a044ca7a82e722be041c0c3857f005236ec0ed4113820e0b9c2bf818b0312532414890c4820f0b9c09e80830afe041c0c583991092070408980291049044e2bf82e70106041c0c594c9027a0e6442481c103722094001857f027a4b242d585b10d7606240c58113065620ca13cc13d010615fc13c828505ce0a0c8af8399103247c4a7a90c503120a4428088490a3606cc3904291827a0e4c8af84f528c604c40334285850a015c6289481049647c2142c4910e1a006413c813d010205d416c8f0329ea095e00c80810afe47c412b90c50b62472c278921102c2486c1ee42839c3e13044244279827a062ca7a857f050609e409e818b29ea061c2bf938f0922015c173903b187d0a0e09e818b1ba253d42bf85a904f3020c78190070e1a041a136c57f0d4e184c31f853b0e01096649a813f0c8907765d88b9325d21a340018ba283773f34575833b164905262bf8c5a807f209c0148fdd044e209c4148029007e3f240a48021105605bc8a78fcb10ae011c5ce8b8715fa2e84136924503ba17b45b08259037509b61138029104e008442b8ba11f96011c57e8829170e2e7401f914f02de3f240a4882b16ea179c0ee88b90dca40341b787f7173507763e18a21169613dc19c90f7107627dc25684af12a20772132cb9d1bb62d82126c3a92191088e33d8a6f143a1ebc438403f844600fc0148835049a099445b803d0e7a3bcc56f4265904e0084014884d17490936413822990ae0082111c827004200a436742059776089c5df403f807e209c010802917ca3b420fac10300b100fe6db8827005200fa013c0270e3507ae0138fda806700cc01389b483bb009c96e41d58066009c6f041b78066009c75540538066009c02940238066009c01141ad804e1ba20d3c033004e41ba0cec0330c990536019802721110456019802718490416019802711fd040e013803311f503de019802711c103c6019802711ed01ce019802700e5033601388f480f7009c46d4059804e23c2020c027185100a60b78041104e0084081807b005203c40db402980b20104066882901ee206ca1280290c2259841368827103a14943db827f020a1fbc3b082ab2a42296a082c041019a09b402c88290052598429287b704f2040c2a0861110320bfc31581d480f720a401486112cc2207440d896b06d201ec292958b1f6901ee1b488290052184440d896b019a03dca12854104da209c40e8819290222243ca807b09ea075c9218fc1107e0f62081c041105200a4a8080590082033441480f71036509401496610a8209b44138021103a20646ea87e908d232dc03b8251247603c4292806704fe1d24a908e37055629aa078c82901ee206ca128029196e01dc12880cd0a8209b4413881d10325204444931f1e7a33843b984f509ce328c41f80a480b30104066882901ee206ca1280292cc215044138021103a206402c8499035a41cc4b88a4719461dcc3f78f3d0229033641480290c22598407b8819019a01643cd84991ab206b44b88a47020503367f2882900521844b3082dd01fa03347ef40ad8fb63172020c0f1020a0674414802901e218540a6816f034e02b402086ea815b069c0ce80f1104e5b044158829005203c405681a683b7031461f41a7905200a40788615029a05bc12c8827004238cc0db8041905200a402081a6833b20a401480f105c60964413819d1c6600820cec829005203c430a882b11f2076c8f882c70339076e1718829005203c412c816f11f2185440d85ab0b5a07ac91b84fb008a3a420a6c81b0cce346a082c81d06d503c60b780f1105200a440e881b10320d94839814d23e252042658cd709ea019c08280d303be023409a828729e90416414802901e2206c1b28819029a47c42658cd709ea5204839810500ce209c0f48a5f24b604dc5b99462829b03c41b29073104e20740f181e704de077413d8c51029a297a078c1db104e03c20f5c8290052209c40d881903d6019427a910924b2222466b8f990a92149461d895b0f7a02920f5c8271052207440d88192ab60fdc1fc80772bee13eca1341db905200a440d8819044e05bc3348419107249bc88188890c8a1e841674149904e00840a481b790b211a20a4c827004220ac0a48b27036e0694020c3c3103a206c1028040836f20ac0a48b27104e00840db81a5044e206c40c816f040a282c44441b7905605245938827004220a40d2802902de13d40d3c9e100cd069642b8b188293209c0a0c84d0041041640e881b1942078c0ec82870c76019c0648c3e820720a440d88190a8e1dcc07b87db157640ec3e440cd819a1f6a07ec8c11fca5b9408140f5ae0a2f22066c61f118220a411391b11032020c620819b2dbe03343838703100203dc07a8d590e3e291c500877681ef197c01440f5844e46c4078c02101ea03c44268b6e81eb21345df40f18e6a0a42066c6ab1fb902fe872903d15c502461df916508f5022e5ee8859167d02263bc854513d9013e1b081ee804b013c01283630112069430582830f1d0226012804f0116022492e81a50c16028c1b18c6b1f6e06dc245870d1e060b4414286ed1e3d022602781a5004a182c051836318d60524044408b809e00940d280a306c615ac63584950113182c6358fb709ae12dc0db404f8116) (ReplayFast.packedGroup 6 0x5c60b88a828aef1ccc5cd4563807a40d22b0c73f16c115662988b9a8a8340cc56f45118bd619741a3849d106e1444b2089d08a6300f45d185298e662e721fcc03d07f114965cd8003178114761b680c102350b96172958484d71c3c135451581aa16ac2d684930192019a0a4cb1b0cd205241738c9e834b0694a0c8b2486e71364518436b834a1ccc59241498cd205244349480834b069430c803f0a2a211a0d2cb15051e2c9c1b588a1165202c40d2436b807e210c58a828f164e089c591837315a60dac5898c99225914561b98ad30a2a5c2228dc79b0b5a16ac06280cf09321c3c49d436b8986089c1b54515844e10f459342338c2e08ca281c49919a113de4178c1b1b3913c6a4195c289bb136459f800310be2e8a26cd209240d134e207840d00ee1f7c3c984d9190a1514269877489b31e4c40c877309a70df44384353905a318c7728077138a58f2048c3bf05b211ec04893a902b206cc1a94255a482000c12a83bf05b238a423d85e101224ea41b391ac89772b7c0018aee840308041f48316896f01ec4288a20893f276c47589cf188e0fac0b6842a82e3218c7ee8f9f115e1f640b8449b8f461d2c5cd448799de4ad2239c43301f911b667f80cf05b5117e1088d4700ed11661b68f7c88a3262c223c2fb13cd111646382cd1e7e406a220c497187a23b216ec2dd0ee910ce8d88140883f027418c43f18336039c091428f87e2000c147436991520da21f8c59110c621f21b4c44106fd03f607a88b7007e436a07ac0f5007e5ad407e40f581ea3af216ec4fb00ed0a5607b898881fb290c07ac36901ea2bb415e887c81eb03d41b48bdf007e1884b5a8785052a03f442b8ba509a60b7446a823286d300fc1b496b5083e0fc2047c57d011d107e454829488334e9c02f441189fe1dd21ffcdf512be383a1f8c41106d30da4b8143a18006103412880ff0eea146434243698866000c15e8b8316de46c45d985f3089200fc2cd8b9527b235bc4d68e572d862f5a1a7c70d1c750c863d296ee851f214401e4087880a021a13ac3631e0d05262bf86690aa604dc2db87a7029108de512823684df491451282370641097612e82379a0e08dc922870b0f3241d438f8499092228745658547216e09bc537425da48a2faa084c8690ce6058413f80670562148429285ab0b021bfc0b0806702120e82119c497187a350210ac67b14de19a41248ca482b708547fe815a843f207c2d6415382a630fa10ac15b0bde2b842f28bf3106a2f8c10a834f18dd08560ad85ef106a2f8c10a8bf3051e31ba10ac15b0bde45449c9415b906a2f8c5f985e502b6347c047c497011e3c52108c04506b6084403380790912085410393df13a50856118827504650846249856109c107be7e1828706ba05fc09141719fba0eb460183f120622272057c713043d00f60578adf007a2e6c079c737173903b601f8840815f2e7401e8b9b02e203b201ec03f007a2d2c3c2841f007a2d2c46189de807b00fc01e8afd03de5afc5b0403d883e00f401088a9174246c45cc88a1174a00fc0b7806b0e1603cc5ba8449042208541b996b50d7a0ffc2198b61173a15645c38be10e3e26442e893a305be119c057832e842305bc17582110f9e2d82108c41f007a008456f88a9083103ce20f803d00422284035816f05d603cc385803f09361c8438f81d909220b9c45540f3807e1f7406a849b146500c601f90e30c1a1bc4018825d01e507be20f803d004222a44ee403d807a3b420b8c03f2d6900f620f817104220da40f2803d1eb607ba01ec83508be00f2108c171106a00f456f8ab718e105c641a803d088a10cc56f8c71086605c41084445973a20d401e8c7d088a2c6441a803d21c6310a222c835007a1f0c43d841f116e3f245c3803f21ee27dc8db96b51ade1794132441f973a00fc2088b610e86107a220c40b1ece1534b97886d03120614559441f9d622b7a20cc7551741104601f8fe687ff2b7c7ee806b075a2e941fd840f081a102c3858b4b00ee2c643f1908b174646c48a8800d0ee634141c3825315fa357445589e70c6e26445c343fd9bd22bf21fcc73917450fc64318fdd075a2a0c207840d00ee1f8c4288819007e221c5d18b9d0e662e6c1f881258e7204921f8c7910ee214ec40643dba1162e8a1ecc89f103228e21ebc0e105cd0f1e042808106b90f161e28bcf0006216c5d143c5914e329c5f5430982c60f44184423d9ea608f46d4438f943a2fba1bac49709ba138429e91151c4a3c520b8c433044e1fe40b8436b985e2c8a19dc67b14de21ac823428f8cfa0a3a187d0f509760a3e67f828e86171b043ce42fd80ca14c2171c36520e50b861b392ae85b716cc2d78a6f269203520b8c17112610b564118a3a8233126408c42d180e624fc15c42c5807e110215ec03f20f50a662088472852f1c2cb628724850b12ac3924283aaba2c3213cc0cf02cd095e30b85b2844b1c4c3bb41db95fa3fbc59941cf92f6073a0e0c2df038201da08cc7a50e4d00a6040813d005200640ed811905b205d40c58dd129ea199c068905a8233076c0148019027a15fc112866902de43146e8858309e2046412b92110f5621da112c2cb03b700a42bf8f0509fa1c4486291f104964f3413f91ca838310240ba411f979e2c1419e8b20823b092ca514113827a02048af839302ea04c41ee4107823e))) (q (q (ReplayFast.packedGroup 6 0xe8407f8cba82f700f45d180a3106d010e00783ad001e2e7c0218855174d010e01e8ba300862d2c512807f02ee168c2cf85a105b505de4538cac808714a401e8ba30086347c92688a315fa28c426c82b8808700f45d180f31a3e2e64294924d144a2bf42598b4a801f06e40bb81bf02f600f45d180431a0e2d2c431800f013a2ccc1299327240e1bf403f41bf808605dc6838b4b001e1c4c00c81bf15fa02745998c91110e2c6a0dfc593110e1b220bbc1770086003c5ce803d17462e940518157106d05de0218713003203cc5cc803d174617e40ad8b610afa0c2c5fd87e5049e27b20abc9cf188e27444a18ba5014600f45d183df0e2601ac20583fb16322d2c3a0831715be07cc17281c503ae0ff2021cfdd02ae2c6c129800f173a1c4c00c803d174606fc648826b129a2c642bb8177001e1c4c01e8ba30f3208dc10a887715fa4e24021426b973a03cc01e8ba310661ccc1fa8409173623443ed8d48837f2e7401e8ba30e662e6c3cc8a3282af2e7401e8ba3166606fc2bb400f973a00f45d18577001e2e740ab826b166609d40dc42378f3208da13ac03d174602745a582ad0a6509ae0ab8b9d007a2e8c63682498fb214ca0abc713003206fc5998c6d1e52518c0ab80151b5a0b447cd84991ddd06fe4298ba5099206fc11bc21503be549424c812a837f214c5d28afd013a08dc5a541b995fa2e7401e8ba30ac61ccc3e58adf04d62e6a007c00f1e52518c0c281570029003e0078b9d08aa1f647e58ba6801f31b4007806b16660c744428d07086a11145a5400f8e26006404481bf036631b4599800f0a8a1dc40dc889900d620946838a0b10d22d2c9118444837303cc0dc400f8e26006404481bf01e6003c0dcce070d89003e6368b330e26006404481b9037e093c5ce800f03120cd458c818502fe06cc44c82490ee213fc031851900d62094683922d0aa62d2c5d0839b1dee25cc7638ade849301ac0df82490e262094683817b0f3e282c4348b4b090e059a0bbc03d17460d041a1833d16962b7c57e83c903ae09d2079c03d1746422c079417382e605dc89b4445813a2bf20b8c447118903ce5d080f315fa372422240f3974205c45d280f30a7e2d2a0b8c1711741145606a8b790a29121e3f3816101a6260c243456184a21c2c51c45419ce248e430781090f7d14fe04e8f611665126e0f2807e890f2bf404e8b3288ab0fe45d042d1aa3a151a079c52901e60b440d1844582e22e920d1c8011006231c3d48a29143a19e40d184550e0a110615583258316153403b42d1807a2e8c2208b61178a1502079c49b05a22e8419280f3088a0c4a079c0f317350c961688ba1064a15c42524441807a11045d14325890e2e941688ba1064a03cc5cd88d5076e29fa079c2d11742126c07987ff15bd0c961688ba1118e2032025c2510496012c03b84ef1d5a0c9224dc53f1fba121e24388bf0ac20b445d0803d174615c45b0849b1ce90fde1fb89548a7f121c202840300ee22cc29f8561902a14a229fc03d174615a42b285a48a530b445d04487807a2e8c2ce82cd06250ffe01e873f1745043e01e8ba30a820b445d0803d17462e74087857681470c4c01e83ff066e2e8c2988b9b03ca14a458c834101462d2c5b0848703ca00f45d1875113d62e82294c3ff0a622e6c0f2833705ae121c8d440a3807a2e8c1a080a316950ffe1ff8afc88bf185c22f44a5973a127e01e856117450ffe5ce8863075a00f45d1833d068e218c3ad8fdd0e7207321edc1e5090e1c5421243138ac62b7a0d6c8a30f4638a47ac85232421036606c81ac84330fac08a414f914a20bc19980aa813b0b441bb831d17420ddc01e8ba3013a1a2c0a78b990d5e2a4c5c383130586150204ecba1073a0ddc01e8ba3068e08641ed8b1907c20ffc4e889cf13b60ae424f8943188e23ac6f9809d05e10ffe0c7803d17460d1c1ff43db86ee10841ed43ff906e17941ff8b99115e1c1c2b88b6108831cfc5ce43ff8daa053a10cc377084208641edc58110a62e9210cc03d17460d1c1bb8421163237d425283ff12c602dc06b894512a2214c6f984c7174a07140f9821911462b7c5ce87330e7e2e6c5b087a30e4e3ccc26a848b103e208438786f50586463461f4313807a2e8c1a382b9096620dc5cc85e50be222bc5b085711b3e20543f08a9317ed0b4601e83da85732ccc4e88853174a276c47589cf188e250c1ce803d17460d1c21087f305721a2c18e858106262c645ce8b9907c2127c10087410d2a0984168842886272ccc4298ba511760c4c42e8b9e85732ccc4298ba5029e21645cc8ba711760c4c1f2414f9666053c29f8853174a21640178ba6829f00f45d183470b6a053c41b90690bca17e45ba8b610afa2e7439984411735085e2948b9a829f00f45d18b33073a0d1c3f989d1139e276c4a18853188e23ac6f982f1174a21646a18ba7005e2c641f0809d898e383c1308429042e053c04e80df057224f448b453f807a2e8c368839d16320f841a08b8702b612cc4e889cf13b6250c6238d6b11d637cc2638429038a07cc10b82af15be1354132402f914620bc01788990fb20f92017c8a30842160414c88950a7e00bc57e82d724820d442f0880c805f10842c082990a7e22541ef803d1746228c2218b99005e27145c38b33068e0e7425989db11d610a415788148b0320bc37d95c30531) (ReplayFast.packedGroup 6 0x126a051c03d174600bc58c80b7010a19240168ba515be028c43988a32179028e01e8ba300b62dd40078b4b01e62e6439589db11d600b45d2839b077e2ccc1f28a530b26228c5d0402f973a00f45d1805b005a2e940178532810b00f45d180f31732016c5ba85f5005a2e940078b4b19920d0458c802f0b39016e0168ba5010a1b3411180a3005a2e940428a6f063a1d7c02d824b1841028e0168ba5010a29bc3668b9b007a2e8c051831d003e07847e940a3807a2e8c0168ba5010a1b341274085805a2e940428d4d063a493429440858a5200b45d2924d0f261d7a019c5b10242126438e9524805b00cc40c8b9d005a2bf47cf803d174614a43a0873302ae2b7a019cb9d10c63f747cf803d174609240428b9d150600b457e82d910c63f747cf80a3007a2e8c0798b99001e2d2c019816918ca103c5c3815b05ee226441b868b1eaa234c4e789d91f7e1fcc6238d6b135e141489185bb0dba1df42578b190abe080414a4085973a2a0c0168afd1f3e218c079803d17461124021808480672e7401e8ba30a6600cc5ba80430299028603d89868067028401980768143003c5a580f31732028c01e8ba320d227644d789d119ea32fc2fa8cc9150600b457e82d910c63f747cf8a2104a210342b08a3907b231b45cd87110d161e347eb809b21f23b640664033807a2e8c0798b990bea003c5a580a320d2274465f859513b226bc4e78d6b19ea33243f98b9d10c63f74541852b00662e1c0508b1924ce1a2c36e91230a12373c70c878d13f102860078b4b01e62e64051803d174641a44ec89af0bea59744e78c470fe62e740168afd1f3e08043a08adf029a207c0508157898a2e6a050c103130a04540078b4b01e62e64051803d174641a44ec89af13a233d465f85f51c721e347eb80a1032612da0a6cb9d005a2bf47cf8a83007a2e8c042ce6d0aed00ce0798b99014600f45d19069139e311c4e88cbf173a00b457e88631fba3e7c54186c124ce49e458c83df02ae0c644f380d71cda178c5cd84b91c722d82016c0f310c600cc2248649001e2d2c1d580a3007a2e8c016883713a2250c17880b7173a00f45d1873f0ac61ccc5b08adf039e2e6a019c08500661292042c03d1746218c7ee8f9f0fb21672019c00f16960eac051803d174603cc5cc802d19b620dc4e88cf5070609a43bd894305e2276c47589cf188e32fc17588631fba2a0c510808500660f7c205840f252e09342148b19155e06441448eb9083e14ac0e5814d02063fd2019c2eb001e2d2c01e8ba301e6028c016883713a233d41c1877b010a218c7ee8f9f00662e1c41689c505ed00ce7cf8a83001e2d2c01e8ba301e62e64051802d106e274467a83830ef60c2c26182eb010a06e43b9877100960eac66d826912860bc44ec89af139e35ac62381c510c63f74510965d061e20bc8b08b9d1632051c10080330d2a040c02c85110f162dd484c8b9a80671b742dd852d00650c3e17b88990d16234c36e85bb0fe614347c841b9801e2d2c1d580a3007a2e8c0798b99005a336c41b89d119ea0e0c134894305e227644d789cf1ad6218c7ee8f9f10321c2c17b8b9b0d16271489e878b0dba2e1c77c8e18810b218c7ee8f9f1506003c042402d801e2d2c1d588631fba3e7c54180a301e62e6401e8ba30bca17d42fc815b16ea2d844168043005a2fec4e8840d0fca250c17b82f103724272185c71322390b960798b99007a2e8c2fc8b610bea2dd40ad856305c90ba601e8ba3001e2d2c1a380f3173241a4259883716ea2e1c2fc856316c20b9656f830f042d0b5e1a882d71b660c8c22e42b9903e1b3424c82e8852f1c3c40c8cef27be0d4420c427584ea2e9a094c129053203ac360872c84eb3a8c294426b914616720c0c2d9105e0d4420583231a6606041974173832205cc215402f801e2d2c07988a304aa00ba133c4b900ed0996068934e8087010c06a424fa49a01fa111d24d094108563868a7a839b228c1b9417b9636219c6aa824b14dd043e44c8c59189502ce3ec88a30f2638a4269889924220f0c40c8c5918b902160428251081a35543ba8773192a38f2016c215007a2e8c0bd85e5211a085a007cb9d001e2e9408780b307f62e9c42a8b9f005a14a2059c03d174614cc0078ba5039a043c0798461117a0ee423d86e50f0202cca478c2a821f00f45d18577093e088c0874237914e1e646538a1d18b2125414b4223801e2e94453803d17461ce43a08ba115be1e8c1668e291a7e2872087c1cd001e2e940878b33007a2e8c079910d07fe2d8430d8739174222f43d182cd08c2406c5b18d3f05562874033826710f107ae453822302ed07360078ba5007a2e8c39c8a251741003e431806b10c6003c7ee40538c2e1452007c03d01e62e8c05183f9174200dc0ad8837139e35ac5c383fb00a62dd443183ad001e0ab46f2868b078e20bc1328213013e0c4a029c3f9174200f407980a310c62e8c0878afd08422e6451085f520d2195c4e889cf13b232fc4a18cdd1ad626bc11b8fdd075a213c2cb81cd006e0fec1568053170e1a2c17785510ffa0ebc0f54237807a2e8c05180f3173241a44ec89af13a232fc32b85f507f22e844318fdd075a16541fd82ad0d16142210ac00f01a900de41688b1006e27143f08ee0806f22c44168efd006d075e1e48780837f279c12989f0837330b444689c504a2)) (q (ReplayFast.packedGroup 6 0x11c04c80e109121234053886305fe0b1406488a918cd032601f86c50a9e202474740a781ea03f411388ad0d8a15ea04ec09d019e282a04ec031007e0034636804702d102562d58dc70a4e14643b84089807e00346368f8f00be00fc0068c6d0062092c044839302ca019c7c780c503590226018803f001a31b406a8f8f049604cc05280670112148c32d4089807e0034636809c808f0944125802924b647c403b85451d9e09641c6911e80630034636803f0062011c41096d905cd011e7c7813f073100c60068c6d007e00c40238f8f014a0e62023c047001a31b406a882105ce1de42328456808f00c400680ff0112011c5058168808f31b46aa87731f7e484490d88210e2202942734031808e00c4044c5270a321dd2018c00d008e03fc0184047801a31b406a803f0b5a16c430a8c8b012900c60068c6d01aa00fc0338031192246fc64b862b0b6216bc3088684806300340338c6d01aa20843858f510192073c342400d806200fc02383890716060c7c7800d01aa04fc05288ab0266357404481570192029c0e58a0b0cf60d6420840a7808e0e2c00680d5007e0e247c780a51156357401881830112055c0648133027e029c1ac91b10d0a13bc8ee87748193087c2d886150129029e07a80a70281022601f8047071200347c7813f001e0fec114400d807e36ec00683fb0afe49147ee400d808e0e2c01f8dbb0afe0e247c78713128e018c2a381830062055c4f6808906b235d40e5800c808f00fc0a48047019236ec3898253130606e4652830b263e27c41fb9327192a089c3f741b98192260c4b480f503720fec0a041b98192260c4b482530e2600640238149150e055499387e3011235d4006c00d1d95032601f80c91f1e0e1c1bd87110372035401881d5044e042c58d81cb06b2076c0f08867263e23920f0c2790aa5076e0be861914ad07560a48168814f103c20680a6819303540a4803f05ce3244064876f072e05a458d886b00bd03260a480c9039605a60b4800e8397228458d40c9839600fc06a8c9105ce06e4018835903aa558453781db00ee061c9cf80c91416154c1be877483b70a8c74289690ee907560dc80470292073c17380d50062031402f8c3f05fa061c0798470839f10cc07a41cb807e035464881b90062055c0c380c5273d06e601f90ea835b035430c89a900bd011e0a4800f008e05a642880f482af315c8e3414d8afe0fdc47384fb0cce47c4323921b049611041cb8821149505260018021007e15fc6dd81490257213407a40f382ca0f7204ecf8f00bf035430c8c7880bb03d41138d2d0db20812018c03f21b20d7c079803f016204ac018814d013a0b7c02f93df0e222094233805d1e563bbc774405d81ea0a3c4d9403181e603d4147803f006201745a3403188e61084018412b813a03cc07a828f15b604ac0ab836916fd055e1478c5282ab050407a412b81e603d41479699004103ce0b7812b21c603ca0a6ceaf219504ae023809d01622a8a079c2271b4e0276079886301fa0dbc09588a119720272095c0b10145048642b800e81e703d4055c0b110a2003a051c229001d0276113803f114202aa048c1d5067210c42dc83a703e902162348b3e80ff1bcc019403d80422f72016ca6f0a29003e0168ba505ca003a017c1c50255003e02d875f001e2d2c01e8ba3005e2bf42988b9b005a2e9417489d112860d1c03f839b20ee0bba03fc05b0ebe003c5a5802f15fa02745998531173601fc125802d174a1e6438582e913a232fc85b864914de23f45ba407f805a2e9402d875f0f321c2c522405b807a2e8c10b8b9d00b600b45d2802f15fa0ba44e88943001e2d2c01e8ba3013a2ccc1a3853300fb3a8c0d6839b1e8d016e0168ba5007a2e8c3d18532805f0c4c017803d1746016c9d3821680b72c64042807d005e00f45d180f300b600b45d282eb001e2d2c1ef83e107d20fac0ed8b3305b20efc00f81e5014601fc4518091240d028e599887b005a2e943ad806904a22184557852b0229021601e8ba300b62dd40078b4b01e62e6458c872b13b623ac4e78c47068201f4017802d174a0c6406b808507360efc21583e5031e164c45183671e621692042c07d10f600b45d2808504ea2e6c1f2859311464112042c02f05b24d3a03ec02f005a2e9418e82d9077e4d3c189402f807a2e8c0798b9900b62dd42fa802d174a003c5a580b7005e2e9c18e875f08de0b6446887931a9a19240b18cc90d020cdc1a5852315be35fc2ac402f8146003c0168ba5016e0214324803d174603cc5cc805b16ea17d45a5802f16321cac4e88cbf0b3211dc090814d1736055443988a300f905561df8db30f3e0f92051c05b16ea02dc01e8ba301e62e642fa800f169600bc58c872b13a232fc2cc802d174a02143248477024205345cd848116c2276c47589cf188e0d046a6887716660e6c18184ab098e0f8405181f308520abc744414d829a353443b83e5095604aa0a6ccff0f321eb41e8815507ca54e416c9159199a221c6434121816e00f45d180850c9200b45d28121060609ac43941219046028c05b803d174603cc5cc805b16ea17d40078b4b005e2c6439589d1197e166423b89db11d6273c6238341010a19240168ba502420e6c1df84ab16660f9426383e11afe07cc2148b9b055e1204115804516c104860168ba5007a2e8c43983071146) (ReplayFast.packedGroup 6 0x23409f863518750236001969501020b9c055806302ca058c3358e852a42260c04680b100ee4f7c1ac40ab80065a5405582530e262112055c00d00065a5404082e70c922f6c49a801716b202ac27d8d010c8e2e5434580ad187e035c9ef85bd132e2c9a056c0c501d902ae0068081000602acb4a8bdb00ee09443e68ed7142502ae00680032d2a020417380ad18ee28d409f8017015601dc12895b7053a203c40886f7119902b6b4a816502b23a1405580768103000cb4a871109fa02b400680c9172a162c27e871100321924001969517be2f6c00b898d16b21a2c070802903161aac0bf818917062ecc07e839302263454354877108ea1ee42518d6d016a20ec05b833706962c9c08d8aed01024e9c02281ec81c3263438880032d2a0384aa78a67276603d41ae40e195864ecca4d8639049609fc1558394819313f4388801900065a540648017131a1aec5c582510b9e50043bc8d1502ae0e52064c4fd0e22000cb4a80ad826e04f405180ad1535028e09e81370b1613f438880571f06500403384eb00ed005e0019695002e032405180b0819324d4473864507ee13d427e82e72ab502c60068b8301ae24d4001969517b602c406483f707ea13ec68080ab164e191c5ca8bd70d1644d419e8751161600945b740c9801a000cb4a82e701ae24d45ed8c330732556c58582510a32191c3458b8b27be2e54593833d226902c600196950e2213f44c680f503120fdc07f8012802f000cb4a80e10146005c05840a3a3e20534333811c802f003405b864900065a545ed8b83002e165c6648d01197e0fdc4e88c33014502c649a80032d2a032407086491706000cb4a871109fa263407a83f7016203fc5c580fd172903fe12894010a4e528a058c0032d2a038407a83f7131a02c41cc8251171503f60068bdb05b20b7c1738b0b164e263419e868b016a1274251850e816300340708935172a2e0c001969517b630fc38884fd131a1a2c07a83f7072630cc35480b108ea241c25189d9014602d207ac98d0e22000c05586a709620d94aa9401780065a540b180ed0e22263400b8c3307ee1104353842681db00345c18bdb172a02dc2858cbf13a2574466480c3014700345ed8b0b202a0cf40718b270146333a070c00d126a000cb4a8bdb0c8a13d427e82e7187e316c05b839b24363efc5ac8b0b068e4b12064c2e7187d02c649a868b0c5a16ec2518a4f07ae30fa055cbdf260a3f7415d8bbf001a4fb45ed40a3801a5a547ee80810fb6028c03b8bdb17920aec8d540a7801a3f7449a969505be206438889b1187e23340b18a35101902060068bc905be2f6c0408409005204f47888b830726518c8af868b0d5606245c5893502b60a440988b95218a28d403385230a3e029c05a85bb066e26741958acf137207cc17c8770814f24d425194eb149e135c26d8111187d028e128840725e502763f08076813301141ad80030ae2187454983f10e0e1bfc270815f0a46117c3434075801a2d5c3a08ad71a8e01d404c8b2b08162d6c42b800f057626da04cc35b07b6351c30e83770836011c18f4095801a2d5c5a8873916aa020c04a829908122d6c42c8b2a812b0d6c567808909161254065832f10361554060803a81132b3c044832f05be1c7c59587a3063d02264178eef136d01e602284511a8e01e404a82070112439c0918acf0106065c82a856d0aa902260738088812b0114118832b15160764044c0751e1a4f7a03ccd47008a57d403a90e70ace01e419384df08c608c40ec93de80bf185c1ba405d801a0d1c19b8bed2b2a1cfc5a28733169e1ce45aa8047013a2d62023c82f00061e8c45182331c4e38a4799816510421c3c34082a70a723bda01fc6cd10e500360068469106a217c42c803e8087225c37389c4807f003c001803c8063000c02d40218366071a006c16f08e6008407a800d0155008600680b1001e00c41b78021197100c600680b101462284431900d00b900864508228801b00342bf8043014e0752006c031001a00fc6dd8095008e0b9c6488133027e04e43b58c570722017c010810b039d008601080890cf604aa044d2110d09017e01f8dbb00be011e04a800d007e3e3c388838d01121ddc232804701fe42fa023c095007e3e3c1c6871101121ddc23284f31b76011c04c8457001e1a14053c1cb0451026604c8089807e3e3c0448a0b146a186407690eb01ea10cc07a88cf013b000c428805a811302541c6800d0c32022204ac03f0062003404a809d0ec60e5413f8d1508ae123403381612145027601f8dbb001a00c404a809d008f011c628409d801a18640b48b1b191221ac537824b0729026631c803f021646c47ee409585ce39e4648408980c203fc1674031801a31b406a80310496022441082e7012a17fc04c809d00ce343c2448491166d0276293837881331dc460e84f31a1e019a04ac03101120b9c410800d18da092c06a80950ee2307427980670c32343a04ac03101120e04173800d014e0224173809908c602740068c6d01aa025406485aa812b0224173809908c600c404e8821007e003463680470496035489280950193185425f409980621d9c04482e70132038424482bd1dd1029e0bd86191911027604e808905ce00c4125800d18da035401f80a708c615242d8889f14de0552053c0310ece02241c6838105ce208401f800d18da)))) (q (q (q (ReplayFast.packedGroup 6 0x26209cc54b124a1fc415583348267178c29e8da1097904c604b812b8e7602ba077c70d0e1e03ba092c0b10247025c39e80f4823f03ac950400d801a137208ec00d023d045e00692d0822700340dd4111801a0772087c00d0789009e006802681170034045404d801a0132085c00d17d1041e006933281ff00340e840fd801a50ea07dc00d25cd03de006862281eb003457540f3801a2ec2076c00d146d03860068b568193003446840c5801a2f3a059c00d164902c60068bd4815f00345b640ad801a2e4a055c00d17c502a60068b80814f003458440a3801a20ca04bc00d178d02360068bbc810300345f540138026001a035c8370e660d1c580405388a25212025c4b90c163afa009c7d90166228c3c991491c52012c1e580131439012e451914900961e4c05987d9000605941e9827704e213c48df87111b8a47ca025c793114602cc3ec92cb10e23d4c6d98013821e14648144007800e0b2c1d64007801a001c0078fdd10a22f6c00987d9199d004e0068007001e21445ed801327dd00a63b9804b0ee1004e00680130052001c007885117b601ac7ee870b0ee61dc4128808d16b202049338b270682014c41689e718ca227c736807707be2c2c2a183290bc6179406b8837189211e2029c00d000e003c428808d16b22f6c7ee806b0102499c593834100261c2c3b980290ee2012c1258b95012e11dc232851705ce0b44051889f0726206c7d18bc902c230fc06b873f16de014c31b849d0c4e44d2051c00700261c2c3b88097140214ec051800d000e00a4009870b0ee201ac3b9808d0102003c4288b95012e0df428b846505a20b9c23b8b5917b63f749338b270682012c6ae80d5015218dc24e8649089206840b340a3801a003c4288bdb1fba221c5e4880d0249025e0098edc811b02040068007001e21447ee806b07f62f6c1568cce8103001c009870b0ee21514500871e8027001c00788510025015e07b89c68053001c007885100d60c2c009c4c9001a001c007885101f5001e0019695000e04f400982e7027e094c38980290ef228e41858e3709f60fdca72841c805300340019695000e04f43ed8029109a3302014c00700065a54009813f05ce04f409b80ab0102015c180863d0051020600380032d2a04f43ed9313002d00a638995470996019c03b89cd1f61005e00689028027000cb4a80070c4a028c0098097001a000cb4a8007014604dc4268bdb0156520451a931280272efc4268524800f000c00b8013109a00f42c584fd000e191200bc00d00065a541738029002e1f341c983971306092c49a8c5b276647c405380771a022f8c040808c814f24d40c581870c8e551461f408180065a541738017130624d462d884d035d005e006802900065a5400b884d014e02041dd8fbf077a13d405782591a2a4ecc28f88cd101a3302040c0032d2a00a400b884d007a02041d2830a8103000cb4a8029002e21340538c9501020b9c056898f11ce02c42e780770316062408940b191ce263c49a8003109a2c345ad803d07360b9c312843d0162019c0b08c3f01ae062403b825107320f7c23c894f12860bbc0e289f505c61492058c003109a00f4125827f15a21dca056c017109a0882053c003048902060018017109a00f40408245285902060068003002e213401e80292d2a18941d983bb1f7e0ef45ad84f5015e0d2c1a0825909762ca49d9851f18e64f7c0538cc0802f003401480032d2a0b9c5ed801716b202041a3834116162c9c05880c5126a1342040c00d0006005c5ed80292d2a0b9c04083bb1f7e0ef427a9109015e09645c189350c9202b4323808d199206244de40178052000cb4a83b5243613d461d8259015a005a040c02900065a5417380810b9e02c449a80c5187e05842738a8706fa102416e40c580065a5401493df016330eca3184fb29c902060068b5916162f6c1cd802900065a541738117164e0204058830b06ca4fba058c00d17b6000cb4a82e7126a30fc06b8479129e25444ab894312c6276c6ec8429085620dc0e2821d031e179457695ab172a57449c985f105c6197c1368b6f262616cc8b78f748103003464a8bdb02c2328c2738067150e02bc1be82770ee61c2cb35902d179213545b24029801a000cb4a82e7010213d427d87690eda1d841cc8397263e0f7c1fb8c0d08820e6c7df8077005205f420492d101621904324816501e652fc13b80c5187e02dc110884d17b62c2c5c189930bee2dbc10984d52059031600680032d2a4294a3580c5109a280a062c00d03e64b445ed8bdf16b22c9c8e6895713b6455c08340b1801a4b440018585126a03145ed8b0b17062e54ae88b2701624872062c00d25a2213421e803d170a2e5c5ad8b0d162e17ac058c9cf19b6311c62f408180065a5404086470c8624d412982251a2a260a040c0032d2a0b9c040854d035624d412c8649276647c42208399072609445c58287187e03b4426824501863dc2040c24b22be0e5c155827f0eee207c19286468027000cb4a84fd0b1626343228081015a004caa740ad801a2f6c9d991f1176617d45c140138a9a1c4412593cd04fe0e548e582ab002502ae0019695026e18d4055813f0e22028c0568c5d2c6102b600680032d2a02ac09f80a3027a2f6c3ed93128157003431a80032d2a04f45ed8253187608943ed83652625023604080032d2a) (ReplayFast.packedGroup 6 0x73c114830103a1027e3b881bb00cd02560a2901a80bb027c19e805d0226027c19e8117066e001c1668099161a29ccaae40898226045c19b814b01120a9c166827d03261d2c04a4193866e045c089814b054e0b3413e80af032602220d2c2cd145222f40d2427d808a460413e8234854f052c085809f067a052c6ea429f83ba01e214ec0e90503182c7b5414b813e045c0a5828101320cf414e800684ff0b1c13f9550853b33fc1e6810e850301e4003879903bb215408e41a5879a116204ec8b1059a406c7bb809c813f027c0d2809483a307440dc81cf03ba088a106c1bb044504361e680e4813f02cc1408113021a0cdc08b809f02971e8c003409fae32051404f8045059a08d40d8901b102222f42b68b2700ce59ac0cf844f076e1802086c10d0111051604f82cd041904361b58b1e8203229c0cf8031008a5c640bb814b19fe019c07282690a3e138426d91f51032207c410870d021a04046e18145187d0a066008280853304dc007405b85d60d2402d408f824a017e047804500bd023e2fe808e852f215c01e4295827e0882124c24901190a464f380ac83b70d443c441d183a2076c033414389be152c82a40a582860292147c47719de1c92144c85901090a0e24b82830c2e30f2141c497009907a64938940829b025c39d80b08087229c66c8401008605341ab40c590b60312006c00d1d4506d62338e3e80c31c8438f8a470eba148c435822700c205640f481b5072d09e624580e5033e1472108c211027e21dc3868631242109d6134824f026e04fc386834f0e3e15542918222849f0884035821703de0d3c280962700ce14ec164843a838306cc16f8831129a387c1278e850382072c943806b097242c2136d20b10e207bc908426b8e1a3d72134c70f1dd5093610b824c84b3045c212805484a702c439e8096849f04fc102870d104909360f78066804328147428020849303d439b8096848b00f40f6c8550189072e0f681cb00ed07d6438886f03de28720a2c185028906fe05781938e6a025a0c8c193032207d20a8c1510189061e457889c82e31a643ab8ae882a3216c01840e393ce06fc4e48f28813300c404c8b070026216c58240998fe6017202ac2b701660cfc07a402b8016045c7e78b51180e00ac5a481511a8e0a7a015c00b022e3f3c5a88c0700aa0cdc2da8891168a01147ba861d0ae2138482a854b096a3e8401591b908ee02645ad824502e2038c0c391252c01038e2da80e3168e13b472741718c3a01140b884e0848b15c430e804509c21a7c0b8c17100ce1254b3e41718342076c3804055894601547ba8c37169105460a881708213042491c418b8a8a062a014c30b005100ce4ea803282df1c340b74157914e055a115c82d17cd08a60308f82844f189434040158c4a00520a1c6250285089631284fe828b18940a2400f8c8a003a111c63f001d0886320800e843b4fc4007413f827e003a09ac135001d085e337800e842718d400742118c5e003a09bc137001d04f609e800e840b18cc00741f38cd2003a0f7c66d001d07b635d800e83c31aac00741dd8d4e003a0edc665001d0756331800e83a3198400741cf89f6003a0e5c6b7001d071e27e800e837713d400741b9926a003a0d9c585001d06be2bf800e835b1fcc04041ab8db61b5a0cbc60b1ac504260848e708317187494940d981b603620c4c40109ed061e30b8210830719dc1584181847202a2029c053015500ce36680328007000c0c0403b819600ea0bdc3bf0d7d012e360804a808720b4021416f96ba0a5a0a7cf61029d05a638582b282af0f2423541559a2a12120a9c6170b91053615487ec807322fc01c4149914e0dc2023ccd9008d04ee1b383da82432844076411b9146110a07cc4cd01e503de60880f281c703e407040c1873e0212053d61f01890256a8180ae81134f3c0464079a6a200f203acbf9015101765ff80a680b7038c07a405585f6279c303400b80160d1c5a8800b068e0a7c7e7811700160d1c02e8209040e01540738daf27be12d40228c050ace136c245967c80ab002c1a38c0500aa002c7e7811700ba081c1a38337010601148738733169e01d4044848b092a2b3c0658555065e016c060881b02a5015602e8fcf022e082402a8fcf022e0174103800b068e1ccc04a8b4e80bb002c1a38fcf022e11445a48c051a8e01e403b805d000d01e619b81171f9e002c1a3807906563014022808321ce01d400583472cf901e66028d47008a08c40738daf0ace59f402281d927be12d409d400bab2a2a3c0058bfe80d7191c007405d868e2d4402e8117068e3f3c19b942d0e7e2d140158617168e59f42c885b510aa2d4c38590751dde07640358321091e125428b93c504b20482035d07503b23bbc38587a301ce15540cb805b278a03dc94a921102c621da02dc48b01823cc2023c8a3008d00ae01580792cf900ae6a3804507e215c47ba88bb00ee152c2a4880d204646e437f87931459002e19b81171f9e001caca800b005650b41418e9d02362154582402b9a8e011441788a3005611440f7804786fe1602005caf51f9e011408b83370bca1874305861715fe2bec57c8149161a000c02d80470c96002c035414990f61d1c08b8fcf066e557474e811b8f26011438590751dde220c0ec848b242215549ef88770182057c08d414184662bda04ccd47115e)) (q (ReplayFast.packedGroup 6 0x349d64145848a0514885414b87da0b4ca334145acaa2154939412d83de0832064c12d003a03243b2808082831e644378ca702ca1c2c3b9877104e23164033412182422832096c12d0489016673980590caa433a096c081003a0f540648859041e215c084838482330efc4384109a41609b410b8cfe81f3003411c40db8ca64d82038c777044a09ec350401d803a22ec07c87931b9201c47b0870b194e21bc77b8a4103aa09c413d89ef0eee1a84112407181b601c43bf40f987ca036e7b0801d81f20ec40388081003a036a07ec00d00e903e601e8071007a020400e824481bb2d0c0b4907505262c3200ec8570039036e1458739041d035621782630855027e296852f0169023e488810307d20372038c85900e101e635180db2269018e505809e80af04dc4c1401d8e161e640a281d5003a052c0dd92108067015c3ea401d83aa21da00cc1b90529003600c801d00c600340478019003a02bc031800d0299006600e803d0512006400e803d0066215c0d780788067091400ec06301aa007401980f900be1c8a07cc05f086d00ce3d98ea30f4629bc13d9098803b224c00c80d500c600740199189105a15f445187b31d46318c537867b04f609dc2b98215102612f43f089c500ee24a437d403380c61e8c8c4401d8066006406a80f90016018c0ad8837139e35ac07e8b6b003a2e4207ec7b31d461e8c19d40e7892e185c236401d8062007434140d580c603543d1823326ee039c42c960a81cf018c06a87a304664ddc42b80e700c603543d180330032002c0f981af10ee0e6c90884990b6216ac05b85e505ea071408c40e780c6035401987a316061cfc0a040d58032018c0648cc7054a0f92069c85f010902fe1f1913280c702fc03183e501a3004c04040cf8dbe1b742ab855b032102fe03181cd0101018e3bf80630512018c032c8591345018e3bf80650efe215c00d801903e6185c50385ad2422033c031407983e62c6c064879310ee484401ac1bb001e00b603c813d0fb5006e447808c803300cc33980190036046c738814f0fa614d445283331dee019c3d8816102ba00b4307849705b500b677b81788037034400c8673006600b43078345006a207c40d80d50102125c2d9934902a611b4b128067243215ac0d8801b288e062ca724035805a1e5c040402d820e0064647802d103e206c41180d5006a05c41ad820703b20cc419681c301ce237c1518076806b00b4647801902e20354411881b103e0d6c10381d9065a51ac10d822c805b04b4647402b868e00aa00cc673017e39c429a88a5005a0064514815d006a183c8b440358ce602fc29a8e71114a00b400c8df70f6619cc29a861302f600d2016c57d105a17ec35780d2803302fc45286730a6a1f4c738803101fa183c0168541021216cc10f80191036125c2498dbf089a019c3d8822502ba1c0c35a8c57048105e6309831081fb19cc05f853501fa1e64040411790be01c207ec0bf114a19cc29a861301fa33fc3d6850681fb00d406a88230c26229433985350fa600c401987b102f23c0429081830dfe066c3598a93002a272463040bf8ce6184c05f80fd117615c438481a1145221ba07ec0bf01021e5c24b815319fe207c02640bf817e03464058f6107c902fe3098673191e03f428d806590ae06ba01fc70b0f320132019c0331b6619ec11b81bf022e00cc6d9867b00ca4ac401f8237079e0efc05f8435019203440c2c8570efd03463cf867b035e06ec111800f078e06143ed9262817f00cc1df83e4807f00cc6d9867b037e08dc12b87fb191d00ce01f82a104ca034401980be82270b640348c570f0d02fe635806480ff003c826822080c721cc10c8876807f00fc53786cd00ca034408980be807f00fc85b88770f26323a01fc03f249a01fa01fc03f10ee37240318c8e84af034430988d702f705ec2d94063999600ca01fc03f00ca09f401f806500c60b5405f4063807e21dc43980c914525334881825707c900fe01f8063019109f64b38bc084af215c14c41bf81a206fa11bcdb3077e27543d6849905720a142d8407f80fe323a0bdc46712590196032817b249a1e4c01e823710ae07ca11bcd4d051105ee0f6803d249a0196032808081a727944bc8ebe80cb01fc032803c80ff1b344ea8b4d006601fc0bd80d319fe549443b84990509019603180b113aa01943cb813080cb21ec064803f0a0636ca031c7a30d9a2754a92803300fe21dc0318065060a33ca10cca29019107765ad834b15dd06fe2498256822f49346474113879e0b82046c1bf0119015602a8bfd01c10276411881b040e372a044c3e90431021e0e7822280f304dc0248c77027d0176166805c802f044c08b8079059a022400b805d9162021c04e401780ba045c03c8017053d01260e387110ee1005e024801680f301e4003419983320a72085c163035901e603c810a832704744f781e0823b2084388813f072d01e608b811d143a0174089808903265c64087806700f221dc42b8216835b182c0228caf0501047608b811d114e01e403280630326042c072870b03b9042e02e810a823b09f4031805d022e064c058811d054e0aa411b81ac85530174042885900f10a9e08b83b91b5104760f7885b023909f6044886e83c3092c9e683f70426528a0e8c2510fca1dca0c9c05d020d052ea00830100ee06e40f08222828b) (ReplayFast.packedGroup 6 0x3c00e80350f321c2c0048049809205a2004c01d006a05a400780310012007401a8799169a1c2c1758377077e0b646a681d1022601a45f890750c92315c03b883703be07946648771005213e427789d1139e276404d84e3199a019c4958c47135e0f7c0a380bd121224648aa80530dbe05ac31440538d1a38442e84049905a0efc07194988077216c5d6403587ca00740078031077e3a8c019c03310b6304a019c85b17850026007801d169a00345a38b15068220dc4e78c4716f601d445187a3005a0024597825f2b61007600780d1003900860078003877e000a00ec00f003a228c1f29241077e0b6408c8a2927520564010402d801a003c4518254803b003c018801d10b62ee200ec00f00621d146344019847a19e47a94015818e229401883bf05b221cc520827323ce3fbc502840f002a0292007c019052e00cc01a80190192003c3c9801d001a00b40558053221a0304024870b00c200ea024c05318d500b6019801d00160064064800f0f26003441b89d1197e00b45c28bb50c96165423b8edd0efd00ee85b870b0f2625341e1921113ce220c78d83008067006414b800f019200b401981dd1ab6442a01ac019052e00ec00b8033801e00cc00c8035019100ee00c82970192003c0198d5b00aa006401ac01d001a00b45c28bb5109641a432589d1197e20142ca4033830a0062016c8570033003c064801d001a0064016806f02d200d48868033010900d601a804900de1c2c3c98269278a41d438f81b911065b140f1848b0aaa073c10b813510ee0194651803b06b900ce00680c9001e0064016806f02d2007400580350092056c41b89db11d627644d789cf1ad632d44e88943197e1e4c5a18b2b165e2cd4579942f166204e459c83ef006501260d988311ab900d6037870b0f26032c0e396c520e900ce597969b16722854598807f0b0e045483a807b038a476a016c02d0116003c00c802d02d200cc01a885916b500d6006800f003200b40b4801d006621645c28bb516520374640815c806700740058513001e1d6c06487f3001a2d0c58780c1142a2cac5978b3515e61cac4e889cf13b2276c65f8943196a311c6b589af11d6098482c91cd063200cc59c8741040207fc01a8881278a1f44261807f034e02842e540358e56276c47580728033003c0648019007a00d40378288806b006401e8289005b03240078793006a003c0648793005a48444c181b9014601246888251023a4c7a024d211072a092c024887681471e4c016921100ca01ac12581c7037900663bf80a30192003c00c806f10b215e2051c0c9001e00649ff806f8f2600b4037803583de06ec01a8301037101be2e782df2422260c1c9839703721024125807700ce073c10b829880cb04b41108049842e019a00cc01d00321ed4006818080331dfc03288e30296007443a800f01921e4c01680a300161d6c3f980f900de0b4c00780c90f2600b441b89db11d6273c6b58c47196a1d6c3f98033188a0c6410080d700e622043dc804906160b9c0dc8c3f016e33243248019006a48441c98e85195501ce34d869d01e201cc48b893f01aa1b4c8798cc880df20dc4ed88eb139e35ac6238cb513a2250c65f8121176e2c7c5818fd700660c5c18c969b04c201ec5c68913125e270c3a681b3014e22041f9806f01b2080a053c68b0d3a088487986491991028e064800f00ca1e4c01683bf1a9a281410b81ef2a39003e007824480ff195415f4079a09217d47fd400f801e278c42d800f801a0074007884b10aa007e5be85f51759003e1f2801f028a05d41bb801f003a028c5d6800d16fa2d4c5e98a2f019205143d18b8f0d2e2f0c0b0800b160a20dc05a8d5313a2273c4ec89db095e12a44a18cb51ad626bc4758b6907de04e4007811515ce24dc253823f03ee069a00fc3e50146007406487f317a600345be8bad28da2c840538b530e56273c65a8c471ad600cc5c789d1128605145e1801f160a01fc216401f8146003400f8b7c80671a5c03c8881016a14dc7a484170065028e0a280c9003a028c42a8b5b026605d45a1814d00162c349ac80ef106e072c4e882c30412250c6f9835b1e4105360a280a302a604ce1f28855029a028c5e58b97003a03240a28133001620dc4e78d6b02f617a45b8800f099d04e6b2e910702e5003e3d1826902f206e4954821106ba2b0c2b385451022003c164824c82671d3c26740ef836603240a287a301de2084065871f091e0d3c2aa8217044503be0d980c9028a1e8c1278175106232a4412870d01de4a1c0998135043a04e440882c91d4a019c0f7887682eb06cc4188ca905be253438680ef027e05d400c81cb080e4a920bac10910d607020a9c1b302a505866a681ef03b5028e0a681450192007442a8b5b176a058458680a307ca2f2c594872b13a2250c03f84ce81b3000406f407f821206cc3d1827504d2072c108807f10ee3a1410b81ef1042155203fc39b10d6376403f902681472f2c5948bb50e56273c6238341040235ac51f87a3172e028c2c383e50212060c2de80b50bd212b406c8b71036e06a41ef81b903162094386813f02ea0e4c1e3886b0031062e4108f2305cd060e5e5817b8d16133c0bcc7a304ea09a40dc416187ca007e06481450f460b646a68649042e07bc03381e7003e0a3c186415da0d21cac12c941a82a720c40b78ecc829b))) (q (q (ReplayFast.packedGroup 6 0x215458282f3038a08d4118843f1e5e313200fc8570102002cb87808110ae002c011801f045d002e3cc8001001609340f78020803f1c2c000802f2e32007a017c00d2789008e0408857035e07cc853802302e100b60009719008a09a438f827909164f7a015c023010205c40738282803300044ff82df003204dc09e8cff01f6093410982050486091c03b813f096a09aa00fc24d003d00a63b894571f36153441e806a804f1c2c013883100020d543cc8ce9216e28741e584390746454c51e402780020ee41fa8f2916bd008e040805f134d008638581e1039e08a200fc10d216d0076385879900023504137401980020fd44cf401581d600540cc81d304cd005617d860b13ce3052009c0051811003e12e8000801b0034005c0010772002c2a980570371003600083b9042e07bc505806704960b1caaa8192801700041dc88770aa60a640e381cf0ece0b9c1fb899e801300041b1806c800b0004001ca1f010100060078031000a00047b081168003002c00780051d461ecc0b28001000600c400680ab044e002477b4005802602c4000800d002a02ac00280a901e617cc0578451024500560078031000a053c08b4013800200341058005000200340108018800b0004005800f00060264018800d003a038405480b10166001407980ab0be620b40578013010a0e740a887990e16025c4b980f520ea09a438f96c513ce06d424a804b0449004e000800d015203cc2f980af001e02ac416800b0062004c06240058016000c0078031114a2c440028ef700aa005400ec001001a082c00f800b0006003c01888a516223bdc02a801f001e2294000800d003220b4929801d18f5007e000800d000a082a009c7990e1607444e2819701c60f041e180e4800b002c00788a50f75000600780130046004c00780310002014c079803f01a6025c005870b0f32003c41780b1001a02a401882df081635747a8800507861c7c072936b015e0c044bb8290800b0b7c699806918ae00a2000c0130162003c018800d015203840768003013202cc00b802b0c9600fc0008085073a0f844c98005129e25844d58e0f1a8602fc2148557020a040c15a891500b21a348794001807e002c3858799001e000c04c8031001a004c05480b301c2005c015864b003e02c4076837703a200044c980b9000a253c4b08999135619d42ab802700a2096c15a80910852063c1ef83e90112246c49c8127005a20b44e292791136227c03b80e9031a041c09780e4805b0144018864b0aae1d6c36880b301da02b40888e230b76025c0d584ad039213a46ec81e90c51009e00980e1001e00c400680a90c96155c33a80030132007c076800b0e2e01342da802f012e01ec1008505020a484448a802701be07fc18d4005801e003400980a901c2002c0018099197e250c2ca802d1bb1000601f802b0006005c00980b3016201244a789991356004c070800f00620034054864b0aae19d40018099074e007c076800b0e2e01940008005009a16d401980970ab6010437184231d71019600980e1001e00c400680a90c96002c0018099074e0e6c013908f132a252c83b8900804f004c070800f00620034054864b0aae19d400587990006026400f8717009a20b407180970982080422d8026809b192c2ab86750da203b405681110dde47947118059019e023c2ad8201062e01ec0fc89bb0eb10126005800f002600fc3cc870b00620034054802b0c9632fc2ca8477009900fe00980148067000403d89130112045406f81fd062900ae009800f009203ca009c0330016003c75187b302ca1e8c0018099005600c400680130da2089c41b8ef713a2250c03e4013806600fc005800f0f661e8c00988a300621cfc3a0885b175a2da45738a410ae2157201fc00f001600cc75187b302ca1e8c4518003001a2eac3dd8a411d4a09ec50b88170e4e1c342b88dbc8067000c00780990056019441b89d1197e00c407e864b0b2a11dc005803f0065019602980f680ab1e6438581410a6a2cb43f1827100e1014e00780498062002c45287bb022d00d6349816d0dbd00be489811501be451a005c00b001e0204011c01302a1007e05d83a91325002e00780d1001e0034017800b003e00c2005c003005e003c04c8031001a002c01a83e48017002c024885b19da455442d864b145e2d4c5dc8b8f0e96332424e906d20d21a3405d848308fa008c4ec80b519b626bc1d38e23019a027c8cb404990b62df2017c00f01a2003c0a8800f005e046c040401980322fe2017c00f01a2003c452802f105a1abc9298c7b03e201242268415152e05f466f888e8093003c017803580120202017c00f114a02047b08c6b111e011430e85711dc6050c972818701061052016c477005d002645183528007000c0078031001200d40698003077e0b6414680f5005a094a01ac00f01a2000c00ac151001d00260078dc9169a0202001c00f001a000c00a8009004204a4a424021801e229495340198bd648aa00ac003001e003400a8019015600843cc870b0091008600780d1002900664528018802b0054001800d001e2d34a42813b00f100560048003001e00c40068015003f216c00f4015801e20b44528dc924a631ec4e58015003b113454b40098006003c00680ab1b922d3411d85eb2405000e007801d0012008400181688043002401083e48013) (ReplayFast.packedGroup 5 0x2704155856f143a52bc1c7400983ea1eac514824d1b55000e00080050162000c1e48081009e04c2001c0010006001400080090062229c00f80c48013001401e81ed001e1c2c3cc80050012005c07f800b00c203ea00bc01d001f0bb4004c005001e00f4058809701021e6442b812b00020064b8c824c800b00040108005143e0bb2002c0210002001400b8157233a229c018802b044e057c00440218002001400b81571926467445380310042008c113827f00cd008e0008005002e46744538c9306c20554201840500ee0fec1e496890612058c410912b2be63c041f38c57112d00860a48000802f00140408017004600940108436804b000450f88a7080220bc0c488990eca4aea010c005013200040408a1f002e016c011815b106e27644d789cf1ad6311c4e88cbf03d605dc324871700621084604904901b6423c14d80210d1a15d2011c017086e000400288a7003e010c0008005114e026400b805b010205dc3248a1f03d61c5c018842109ca412420985f5017602e441b89d1139e276465f8c471ad626bc011868b00420a6a011c01f105a0092010c5f50aae16543a8807f0051005e00280810062005c0138c68802f0014040800102ee287c01081eb0046056c00b86490e2e0264018883713a2273c4ec8cbf188e35ac4d78c09005a1a34914402d8dba156c3a88557084242ac06d8595211e3004014c6df006a06740ca9147123e2484488896f1196037a013c001114e1d92011c0050102008c0008177143e07ac2f2948506da04040858f0e8047000400288a7003e20b40408a1f0042005c41b8023004b330c1f24023800200144538081143e05dc4e2840305821a2c00f8649006227644d7800100761b7c0c795ba8043000466c882f114e100444c854d00424aec3f5811f1585008600088a706aa100466c882f113215341158aab18ae33a4143817f02aa0cbc718845301261ddc28c8a1c803f20b45538a9f138a305a002c00507610066000836d03ea21dc1e6844b035900160008081000a00640b7834d03f60b5c0ef87ad0c62030a00cc001000a00944d34013801605a2002c081000a215c01180130032083c3cc870b0016510401680208033004c42b8081000a269c00c822f000a02040098857134e00640009719049a007c1f2402180021e64385800b03ea007c126821710d6414c163955526d636f40dc8028803f00043cc81f500161c2c85b8027143a0f2c1e684390376018c86394571f362b0c04e80868027007c1078723003e4d0c42b80010102269cb8c824d008a004c1b6801f002e008c00283b90212266c07d85f519fe20dc0cf813713a211fc0b38943016e)) (q (ReplayFast.packedGroup 3 0xc01c801a8007005c447800b0006007600088bd034a025200bc00b002e000401e81a500b9000e00b80030016000416683550efe000445e804708023d040c440178016005642b8008801f000445e800f143a1ea4b45886e801f000445e88b48013000445e800880170004002800b007a00c408783b901a5002e002800b03d9003600280010792043a005c00510b2021442b800c8007000400188bd059a003c00b87a31382002c00a8019800222f43d18d270a3e44e2005c001117a1d943d1800b2035005e0008003117a069400a888f0002000c45e81a5011a005600a8094801f00dc000400b80020b3445e81a316c6) (q (ReplayFast.packedGroup 2 0x31aa008c00b000a00040eb8003002231d45774011a05e0054002400b8016003c00088bd0f46005c1f28001117a000c65391490022287200bcf390001003e007800318d5003e00182488017001409280038002000c50f800f0002002c00187a313820b3400e8018801f000400582cd06aa003a001c00b0002) (ReplayFast.packedGroup 1 0x1c005800f0006004c002800b001e000414b4003800a000c07a80110012094a000c00107923a8c0064011818a0016001800b000a000400883c91d46))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2176902 : (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) p2176902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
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
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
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
  intro h52 h58 h59 h61 h64 h76 h115 h122
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u12 := (R u76 Z527 76)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u61 Z3105 61)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2888,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z916,Z3897,Z916,Z916⟩,Z1567,(R u76 Z2253 76)⟩,⟨⟨(R u71 Z311 71),(R (R Z3236 u59 59) u64 64),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1105,Z3973,Z1105,Z1105⟩,Z1707,Z2377⟩,⟨⟨(R u76 Z560 76),Z3386,(R u76 Z560 76),(R u76 Z560 76)⟩,⟨Z1306,Z4056,Z1306,Z1306⟩,(R Z1901 u69 69),Z2483⟩,⟨⟨(R u71 Z723 71),Z3663,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1459,Z4120,Z1459,Z1459⟩,(R u121 Z2098 121),Z2756⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u121 Z2943 121),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z978,Z3921,Z978,Z978⟩,Z1587,(R u76 Z2269 76)⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3291,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R u71 Z1148 71),Z3991,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1745,Z2399⟩,⟨⟨(R u76 Z577 76),Z3470,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1354,Z4072,Z1354,Z1354⟩,(R u70 Z1947 70),(R (R Z2589 u116 116) u122 122)⟩,⟨⟨(R u76 Z778 76),Z3724,(R u76 Z778 76),(R u76 Z778 76)⟩,⟨Z1485,Z4136,Z1485,Z1485⟩,Z2148,Z2788⟩⟩,⟨⟨⟨Z141,(R (R Z3099 u116 116) u122 122),Z141,Z141⟩,⟨Z1031,Z3938,Z1031,Z1031⟩,Z1623,(R Z2325 u125 125)⟩,⟨⟨(R u76 Z448 76),Z3307,(R u76 Z448 76),(R u76 Z448 76)⟩,⟨Z1194,Z4007,Z1194,Z1194⟩,(R Z1798 u115 115),Z2425⟩,⟨⟨(R Z627 u69 69),Z3563,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1382,Z4088,Z1382,Z1382⟩,(R u71 Z1994 71),(R u52 Z2656 52)⟩,⟨⟨(R u65 Z837 65),Z3817,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1516,Z4152,Z1516,Z1516⟩,(R Z2195 u59 59),Z2810⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u61 Z3129 61),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1069 6),Z3957,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R (R Z1661 u41 41) u49 49),Z2357⟩,⟨⟨(R u76 Z501 76),Z3328,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u121 Z1257 121),Z4040,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R Z1851 u116 116),(R Z2460 u64 64)⟩,⟨⟨(R u70 Z676 70),Z3615,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1412,Z4104,Z1412,Z1412⟩,Z2038,Z2729⟩,⟨⟨Z882,Z3868,Z882,Z882⟩,Z1535,Z2221,Z2841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2899,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z929,Z3902,Z929,Z929⟩,Z1572,Z2257⟩,⟨⟨Z315,Z3245,Z315,Z315⟩,⟨(R u7 Z1118 7),Z3977,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1721,Z2381⟩,⟨⟨(R u76 Z564 76),Z3412,(R u76 Z564 76),(R u76 Z564 76)⟩,⟨(R Z1318 u122 122),Z4060,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u6 Z1918 6),Z2487⟩,⟨⟨(R u71 Z730 71),Z3696,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1466,Z4124,Z1466,Z1466⟩,(R u121 Z2106 121),Z2768⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u121 Z3028 121),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z989,Z3926,Z989,Z989⟩,(R Z1609 u64 64),(R Z2298 u41 41)⟩,⟨⟨(R u65 Z403 65),Z3295,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u71 Z1155 71),Z3995,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1754,Z2411⟩,⟨⟨(R Z602 u5 5),Z3479,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1368,Z4076,Z1368,Z1368⟩,Z1952,(R u52 Z2601 52)⟩,⟨⟨Z792,Z3758,Z792,Z792⟩,⟨Z1493,Z4140,Z1493,Z1493⟩,Z2161,Z2793⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z3103 u116 116),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1037,Z3945,Z1037,Z1037⟩,Z1628,Z2329⟩,⟨⟨Z454,Z3311,Z454,Z454⟩,⟨Z1202,Z4011,Z1202,Z1202⟩,(R u52 Z1811 52),Z2431⟩,⟨⟨(R u6 Z644 6),Z3569,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1390,Z4092,Z1390,Z1390⟩,(R u71 Z2002 71),(R u52 Z2660 52)⟩,⟨⟨Z850,Z3829,Z850,Z850⟩,⟨Z1520,(R Z4156 u115 115),Z1520,Z1520⟩,Z2202,Z2814⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3199,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u6 Z1076 6),Z3961,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u65 Z1676 65),Z2361⟩,⟨⟨(R u76 Z507 76),Z3337,(R u76 Z507 76),(R u76 Z507 76)⟩,⟨Z1263,Z4044,Z1263,Z1263⟩,(R Z1875 u5 5),Z2464⟩,⟨⟨Z686,Z3620,Z686,Z686⟩,⟨Z1416,Z4108,Z1416,Z1416⟩,Z2045,Z2738⟩,⟨⟨Z892,Z3875,Z892,Z892⟩,Z1539,Z2225,(R Z2854 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z2908 u116 116),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z949 u115 115),Z3909,(R Z949 u115 115),(R Z949 u115 115)⟩,Z1578,Z2261⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3255,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1127 7),Z3983,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1727,Z2385⟩,⟨⟨(R u76 Z568 76),Z3422,(R u76 Z568 76),(R u76 Z568 76)⟩,⟨Z1322,Z4064,Z1322,Z1322⟩,(R u6 Z1924 6),(R u121 Z2531 121)⟩,⟨⟨Z749,Z3712,Z749,Z749⟩,⟨(R Z1476 u125 125),Z4128,(R Z1476 u125 125),(R Z1476 u125 125)⟩,Z2117,Z2780⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u121 Z3041 121),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1001 u116 116),Z3930,(R Z1001 u116 116),(R Z1001 u116 116)⟩,(R Z1613 u64 64),Z2307⟩,⟨⟨(R u65 Z411 65),Z3299,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1172,Z3999,Z1172,Z1172⟩,Z1769,Z2415⟩,⟨⟨Z610,Z3501,Z610,Z610⟩,⟨Z1372,Z4080,Z1372,Z1372⟩,(R u7 Z1968 7),(R u52 Z2648 52)⟩,⟨⟨(R u65 Z821 65),Z3763,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1505,Z4144,Z1505,Z1505⟩,(R Z2168 u122 122),Z2802⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u61 (R u57 Z3111 57) 61),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1045,Z3949,Z1045,Z1045⟩,Z1635,Z2335⟩,⟨⟨(R u76 Z463 76),Z3315,(R u76 Z463 76),(R u76 Z463 76)⟩,⟨Z1212,Z4032,Z1212,Z1212⟩,Z1830,Z2435⟩,⟨⟨(R u6 Z653 6),Z3575,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R u76 Z1404 76),(R Z4096 u115 115),(R u76 Z1404 76),(R u76 Z1404 76)⟩,Z2011,(R u52 Z2664 52)⟩,⟨⟨Z863,Z3859,Z863,Z863⟩,⟨Z1526,Z4160,Z1526,Z1526⟩,Z2211,Z2823⟩⟩,⟨⟨⟨(R u7 Z296 7),(R (R Z3206 u122 122) u125 125),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u70 Z1091 70),Z3965,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u65 Z1684 65),Z2366⟩,⟨⟨Z519,Z3372,Z519,Z519⟩,⟨(R (R Z1292 u25 25) u58 58),Z4048,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,Z1883,Z2471⟩,⟨⟨(R u7 Z697 7),Z3635,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R u76 Z1420 76),Z4112,(R u76 Z1420 76),(R u76 Z1420 76)⟩,Z2054,(R Z2747 u125 125)⟩,⟨⟨Z897,Z3880,Z897,Z897⟩,Z1547,Z2231,(R Z2858 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u121 Z2936 121),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u52 Z955 52),Z3914,(R u52 Z955 52),(R u52 Z955 52)⟩,Z1583,(R u76 Z2265 76)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z3259 u125 125),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1139 71),Z3987,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1736,Z2389⟩,⟨⟨(R u76 Z572 76),Z3441,(R u76 Z572 76),(R u76 Z572 76)⟩,⟨(R (R Z1345 u25 25) u59 59),Z4068,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,(R u70 Z1940 70),Z2573⟩,⟨⟨(R u76 Z771 76),Z3718,(R u76 Z771 76),(R u76 Z771 76)⟩,⟨(R Z1480 u125 125),Z4132,(R Z1480 u125 125),(R Z1480 u125 125)⟩,(R (R Z2141 u41 41) u58 58),Z2784⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3084,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1011,Z3934,Z1011,Z1011⟩,Z1617,Z2315⟩,⟨⟨Z431,Z3303,Z431,Z431⟩,⟨Z1186,(R Z4003 u115 115),Z1186,Z1186⟩,Z1777,Z2420⟩,⟨⟨Z618,Z3540,Z618,Z618⟩,⟨Z1376,(R Z4084 u115 115),Z1376,Z1376⟩,(R u7 Z1978 7),(R u52 Z2652 52)⟩,⟨⟨(R u65 Z830 65),Z3789,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1511,Z4148,Z1511,Z1511⟩,Z2188,Z2806⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u61 (R u57 Z3118 57) 61),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1054 u69 69),Z3953,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1639,Z2342⟩,⟨⟨Z490,Z3319,Z490,Z490⟩,⟨(R u121 Z1249 121),Z4036,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1847,Z2450⟩,⟨⟨(R u70 Z668 70),Z3591,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1408,Z4100,Z1408,Z1408⟩,Z2022,(R u52 Z2671 52)⟩,⟨⟨Z875,Z3863,Z875,Z875⟩,⟨Z1531,Z4164,Z1531,Z1531⟩,Z2217,Z2834⟩⟩,⟨⟨⟨(R u71 Z303 71),(R Z3210 u122 122),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1099 70),Z3969,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1695,Z2371⟩,⟨⟨(R u76 Z556 76),Z3380,(R u76 Z556 76),(R u76 Z556 76)⟩,⟨Z1297,Z4052,Z1297,Z1297⟩,Z1890,Z2476⟩,⟨⟨(R u71 Z714 71),Z3647,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R Z1449 u25 25),Z4116,(R Z1449 u25 25),(R Z1449 u25 25)⟩,Z2062,(R Z2752 u125 125)⟩,⟨⟨Z903,Z3884,Z903,Z903⟩,Z1563,Z2240,Z2869⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2889,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z921,Z3898,Z921,Z921⟩,Z1569,Z2254⟩,⟨⟨(R u71 Z312 71),Z3242,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1110,Z3974,Z1110,Z1110⟩,Z1710,Z2378⟩,⟨⟨(R u76 Z561 76),Z3388,(R u76 Z561 76),(R u76 Z561 76)⟩,⟨Z1307,(R Z4057 u115 115),Z1307,Z1307⟩,(R Z1904 u69 69),Z2484⟩,⟨⟨(R u71 Z726 71),Z3674,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1460,Z4121,Z1460,Z1460⟩,(R u121 Z2100 121),Z2758⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u121 Z2944 121),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z980,Z3922,Z980,Z980⟩,Z1590,Z2270⟩,⟨⟨(R u65 Z396 65),Z3292,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1150 71),Z3992,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1746,Z2401⟩,⟨⟨(R u76 Z578 76),Z3471,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1355,Z4073,Z1355,Z1355⟩,(R u70 Z1949 70),(R (R Z2591 u116 116) u122 122)⟩,⟨⟨Z781,Z3733,Z781,Z781⟩,⟨Z1486,Z4137,Z1486,Z1486⟩,Z2150,Z2790⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z3100 u116 116) u122 122),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1032,Z3940,Z1032,Z1032⟩,Z1624,(R Z2326 u125 125)⟩,⟨⟨(R u76 Z450 76),Z3308,(R u76 Z450 76),(R u76 Z450 76)⟩,⟨Z1196,Z4008,Z1196,Z1196⟩,Z1799,Z2427⟩,⟨⟨(R Z628 u69 69),Z3564,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1384,Z4089,Z1384,Z1384⟩,(R u71 Z1997 71),(R u52 Z2657 52)⟩,⟨⟨Z840,Z3820,Z840,Z840⟩,⟨Z1517,(R Z4153 u115 115),Z1517,Z1517⟩,(R (R Z2196 u41 41) u59 59),Z2811⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3158,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1071 6),Z3958,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u65 Z1670 65),Z2358⟩,⟨⟨(R u76 Z503 76),Z3331,(R u76 Z503 76),(R u76 Z503 76)⟩,⟨(R u121 Z1258 121),Z4041,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1852,(R Z2461 u64 64)⟩,⟨⟨(R u70 Z677 70),Z3616,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R u76 Z1413 76),Z4105,(R u76 Z1413 76),(R u76 Z1413 76)⟩,Z2040,Z2730⟩,⟨⟨Z884,Z3872,Z884,Z884⟩,Z1536,Z2222,Z2846⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2905,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z935,Z3906,Z935,Z935⟩,Z1573,(R u76 Z2258 76)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3246,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1120 7),Z3978,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1722,Z2382⟩,⟨⟨(R u76 Z565 76),Z3413,(R u76 Z565 76),(R u76 Z565 76)⟩,⟨(R Z1319 u122 122),Z4061,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u6 Z1920 6),(R u121 Z2519 121)⟩,⟨⟨(R u71 Z732 71),Z3707,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1468,Z4125,Z1468,Z1468⟩,(R u121 Z2107 121),Z2770⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u121 Z3029 121),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z998,(R Z3927 u115 115),Z998,Z998⟩,(R Z1610 u64 64),Z2303⟩,⟨⟨(R u65 Z405 65),Z3296,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1156 71),Z3996,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1757,Z2412⟩,⟨⟨(R Z604 u5 5),Z3483,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨Z1369,Z4077,Z1369,Z1369⟩,Z1958,(R u52 Z2604 52)⟩,⟨⟨(R u1 Z795 1),Z3759,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1494,(R Z4141 u115 115),Z1494,Z1494⟩,(R Z2164 u122 122),Z2794⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R Z3104 u116 116) u122 122),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1039,Z3946,Z1039,Z1039⟩,Z1629,Z2330⟩,⟨⟨Z457,Z3312,Z457,Z457⟩,⟨Z1204,Z4012,Z1204,Z1204⟩,Z1821,Z2432⟩,⟨⟨(R u6 Z648 6),Z3570,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1393,Z4093,Z1393,Z1393⟩,(R u71 Z2003 71),(R u52 Z2661 52)⟩,⟨⟨Z854,Z3830,Z854,Z854⟩,⟨Z1522,(R Z4157 u115 115),Z1522,Z1522⟩,Z2204,Z2815⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3200,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1077 6),Z3962,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u65 Z1679 65),Z2362⟩,⟨⟨(R u76 Z510 76),Z3339,(R u76 Z510 76),(R u76 Z510 76)⟩,⟨Z1269,Z4045,Z1269,Z1269⟩,Z1879,Z2467⟩,⟨⟨(R u7 Z688 7),Z3627,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R u76 Z1417 76),Z4109,(R u76 Z1417 76),(R u76 Z1417 76)⟩,Z2048,Z2739⟩,⟨⟨Z894,Z3876,Z894,Z894⟩,Z1540,Z2226,(R Z2855 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2909,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z950 u115 115),Z3910,(R Z950 u115 115),(R Z950 u115 115)⟩,Z1579,(R u76 Z2262 76)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3256,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1129 7),Z3984,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1730,Z2386⟩,⟨⟨(R u76 Z569 76),Z3424,(R u76 Z569 76),(R u76 Z569 76)⟩,⟨Z1339,Z4065,Z1339,Z1339⟩,Z1926,(R u121 Z2532 121)⟩,⟨⟨Z755,Z3713,Z755,Z755⟩,⟨(R Z1477 u125 125),Z4129,(R Z1477 u125 125),(R Z1477 u125 125)⟩,Z2130,Z2781⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3050 u115 115),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1002 u116 116),Z3931,(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1614,Z2309⟩,⟨⟨(R u65 Z412 65),Z3300,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1174,Z4000,Z1174,Z1174⟩,Z1772,Z2416⟩,⟨⟨Z612,Z3510,Z612,Z612⟩,⟨Z1373,Z4081,Z1373,Z1373⟩,(R u7 Z1971 7),(R u52 Z2649 52)⟩,⟨⟨(R u65 Z824 65),Z3764,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1508,Z4145,Z1508,Z1508⟩,(R Z2169 u122 122),Z2803⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u61 (R u57 Z3112 57) 61),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1048,Z3950,Z1048,Z1048⟩,Z1636,Z2336⟩,⟨⟨Z466,Z3316,Z466,Z466⟩,⟨Z1213,Z4033,Z1213,Z1213⟩,Z1836,Z2439⟩,⟨⟨(R u70 Z661 70),Z3577,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1405,Z4097,Z1405,Z1405⟩,Z2013,(R u52 Z2665 52)⟩,⟨⟨Z868,Z3860,Z868,Z868⟩,⟨Z1528,Z4161,Z1528,Z1528⟩,Z2213,Z2824⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R (R Z3207 u122 122) u125 125),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1093 70),Z3966,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u65 Z1685 65),Z2367⟩,⟨⟨Z526,Z3373,Z526,Z526⟩,⟨(R (R Z1293 u25 25) u58 58),Z4049,(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,Z1884,Z2472⟩,⟨⟨(R u7 Z703 7),Z3641,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R u76 Z1421 76),Z4113,(R u76 Z1421 76),(R u76 Z1421 76)⟩,Z2059,(R Z2748 u125 125)⟩,⟨⟨Z898,Z3881,Z898,Z898⟩,Z1552,Z2234,Z2859⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u121 Z2937 121),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u52 Z958 52),Z3916,(R u52 Z958 52),(R u52 Z958 52)⟩,Z1584,Z2266⟩,⟨⟨Z368,(R Z3260 u125 125),Z368,Z368⟩,⟨(R u71 Z1142 71),Z3988,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1741,Z2390⟩,⟨⟨(R u76 Z574 76),Z3443,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R Z1346 u25 25) u59 59),Z4069,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,(R u70 Z1941 70),Z2577⟩,⟨⟨(R u76 Z772 76),Z3719,(R u76 Z772 76),(R u76 Z772 76)⟩,⟨Z1481,Z4133,Z1481,Z1481⟩,(R (R Z2142 u41 41) u58 58),Z2785⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3085,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1017,Z3935,Z1017,Z1017⟩,Z1620,Z2317⟩,⟨⟨Z440,Z3304,Z440,Z440⟩,⟨Z1190,(R Z4004 u115 115),Z1190,Z1190⟩,Z1783,Z2421⟩,⟨⟨Z619,Z3545,Z619,Z619⟩,⟨Z1377,Z4085,Z1377,Z1377⟩,(R u71 Z1988 71),(R u52 Z2653 52)⟩,⟨⟨(R u65 Z832 65),Z3794,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1512,Z4149,Z1512,Z1512⟩,(R (R Z2191 u41 41) u59 59),Z2807⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u61 (R u57 Z3122 57) 61),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1057,Z3954,Z1057,Z1057⟩,Z1640,Z2343⟩,⟨⟨Z493,Z3320,Z493,Z493⟩,⟨(R u121 Z1251 121),Z4037,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R Z1848 u116 116),Z2453⟩,⟨⟨(R u70 Z670 70),Z3602,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u76 Z1409 76),Z4101,(R u76 Z1409 76),(R u76 Z1409 76)⟩,Z2025,Z2700⟩,⟨⟨Z876,Z3864,Z876,Z876⟩,⟨Z1532,Z4165,Z1532,Z1532⟩,Z2218,Z2835⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3211,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1100 70),Z3970,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1698,Z2372⟩,⟨⟨(R u76 Z557 76),Z3382,(R u76 Z557 76),(R u76 Z557 76)⟩,⟨Z1300,Z4053,Z1300,Z1300⟩,Z1892,Z2477⟩,⟨⟨(R u71 Z717 71),Z3651,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1455,(R Z4117 u115 115),Z1455,Z1455⟩,Z2063,Z2753⟩,⟨⟨Z907,Z3885,Z907,Z907⟩,Z1564,Z2250,(R u52 Z2872 52)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2893,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z925,Z3900,Z925,Z925⟩,Z1570,Z2255⟩,⟨⟨(R u71 Z313 71),Z3243,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1113 7),Z3975,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1716,Z2379⟩,⟨⟨(R u76 Z562 76),Z3390,(R u76 Z562 76),(R u76 Z562 76)⟩,⟨Z1312,Z4058,Z1312,Z1312⟩,Z1905,Z2485⟩,⟨⟨(R u71 Z727 71),Z3689,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1462,Z4122,Z1462,Z1462⟩,(R u121 Z2102 121),Z2764⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R (R u121 Z2945 121) u122 122) u125 125),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z985,Z3924,Z985,Z985⟩,Z1595,Z2276⟩,⟨⟨(R u65 Z399 65),Z3293,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1152 71),Z3993,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1748,Z2409⟩,⟨⟨(R u76 Z579 76),Z3472,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1360,Z4074,Z1360,Z1360⟩,(R u70 Z1950 70),(R Z2592 u122 122)⟩,⟨⟨(R u76 Z784 76),Z3735,(R u76 Z784 76),(R u76 Z784 76)⟩,⟨Z1488,Z4138,Z1488,Z1488⟩,Z2154,Z2791⟩⟩,⟨⟨⟨(R u76 Z187 76),(R Z3101 u122 122),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1034,Z3941,Z1034,Z1034⟩,Z1626,(R Z2327 u125 125)⟩,⟨⟨(R u76 Z451 76),Z3309,(R u76 Z451 76),(R u76 Z451 76)⟩,⟨Z1198,Z4009,Z1198,Z1198⟩,Z1800,Z2429⟩,⟨⟨(R Z630 u69 69),Z3566,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1386,Z4090,Z1386,Z1386⟩,(R u71 Z1999 71),(R u52 Z2658 52)⟩,⟨⟨Z845,Z3823,Z845,Z845⟩,⟨Z1518,(R Z4154 u115 115),Z1518,Z1518⟩,Z2197,Z2812⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z3184 u58 58) u64 64),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1073 6),Z3959,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u65 Z1673 65),Z2359⟩,⟨⟨(R u76 Z504 76),Z3333,(R u76 Z504 76),(R u76 Z504 76)⟩,⟨(R u121 Z1260 121),(R Z4042 u115 115),(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1858,Z2462⟩,⟨⟨(R u70 Z679 70),Z3618,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1414,Z4106,Z1414,Z1414⟩,Z2042,Z2733⟩,⟨⟨Z886,Z3873,Z886,Z886⟩,Z1537,Z2223,Z2847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z2906 u116 116),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z947 u115 115),Z3907,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1575,(R u76 Z2259 76)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3247,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1122 7),Z3981,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1724,Z2383⟩,⟨⟨(R u76 Z566 76),Z3415,(R u76 Z566 76),(R u76 Z566 76)⟩,⟨(R Z1320 u122 122),Z4062,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u6 Z1921 6),(R u121 Z2522 121)⟩,⟨⟨Z735,Z3708,Z735,Z735⟩,⟨Z1471,(R Z4126 u115 115),Z1471,Z1471⟩,(R u121 Z2109 121),Z2771⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u121 Z3037 121),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z999 u116 116),(R Z3928 u115 115),(R Z999 u116 116),(R Z999 u116 116)⟩,(R Z1611 u64 64),Z2304⟩,⟨⟨(R u65 Z408 65),Z3297,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1158,Z3997,Z1158,Z1158⟩,Z1760,Z2413⟩,⟨⟨Z607,Z3491,Z607,Z607⟩,⟨Z1370,Z4078,Z1370,Z1370⟩,(R u7 Z1965 7),Z2613⟩,⟨⟨(R u1 Z798 1),Z3760,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1496,Z4142,Z1496,Z1496⟩,(R Z2166 u122 122),Z2796⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u61 (R u57 Z3106 57) 61),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1041,Z3947,Z1041,Z1041⟩,Z1633,Z2331⟩,⟨⟨(R u76 Z459 76),Z3313,(R u76 Z459 76),(R u76 Z459 76)⟩,⟨Z1207,Z4013,Z1207,Z1207⟩,Z1826,Z2433⟩,⟨⟨(R u6 Z650 6),Z3572,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1402,Z4094,Z1402,Z1402⟩,(R u71 Z2004 71),(R u52 Z2662 52)⟩,⟨⟨Z856,Z3854,Z856,Z856⟩,⟨Z1523,Z4158,Z1523,Z1523⟩,Z2206,Z2817⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3204,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u70 Z1086 70),Z3963,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u65 Z1681 65),Z2363⟩,⟨⟨Z512,Z3341,Z512,Z512⟩,⟨Z1286,Z4046,Z1286,Z1286⟩,Z1880,Z2469⟩,⟨⟨(R u7 Z691 7),Z3632,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R u76 Z1418 76),Z4110,(R u76 Z1418 76),(R u76 Z1418 76)⟩,Z2049,Z2742⟩,⟨⟨Z895,Z3878,Z895,Z895⟩,Z1541,Z2228,Z2856⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z2910 u116 116),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z951,Z3911,Z951,Z951⟩,Z1581,Z2263⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3257,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1130 7),Z3985,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1731,Z2387⟩,⟨⟨(R u76 Z570 76),Z3425,(R u76 Z570 76),(R u76 Z570 76)⟩,⟨(R Z1343 u25 25),Z4066,(R Z1343 u25 25),(R Z1343 u25 25)⟩,(R u70 Z1935 70),(R Z2537 u115 115)⟩,⟨⟨(R Z760 u12 12),Z3715,(R Z760 u12 12),(R Z760 u12 12)⟩,⟨(R Z1478 u125 125),Z4130,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R (R Z2138 u41 41) u58 58),Z2782⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3052,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1003 u116 116),Z3932,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1615,Z2311⟩,⟨⟨Z417,Z3301,Z417,Z417⟩,⟨Z1178,Z4001,Z1178,Z1178⟩,Z1773,Z2418⟩,⟨⟨Z613,Z3512,Z613,Z613⟩,⟨Z1374,Z4082,Z1374,Z1374⟩,(R u7 Z1976 7),(R u52 Z2650 52)⟩,⟨⟨(R u65 Z826 65),Z3784,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1509,Z4146,Z1509,Z1509⟩,Z2170,Z2804⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u61 (R u57 Z3116 57) 61),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z1051 u69 69),Z3951,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1637,Z2340⟩,⟨⟨Z472,Z3317,Z472,Z472⟩,⟨Z1215,Z4034,Z1215,Z1215⟩,Z1838,Z2442⟩,⟨⟨(R u70 Z664 70),Z3578,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1406,Z4098,Z1406,Z1406⟩,Z2016,(R u52 Z2666 52)⟩,⟨⟨Z872,Z3861,Z872,Z872⟩,⟨Z1529,Z4162,Z1529,Z1529⟩,Z2214,Z2829⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z3208 u125 125),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1095 70),(R Z3967 u115 115),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1687,Z2368⟩,⟨⟨(R u76 Z554 76),Z3375,(R u76 Z554 76),(R u76 Z554 76)⟩,⟨(R Z1295 u58 58),Z4050,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1886,Z2473⟩,⟨⟨(R u7 Z704 7),Z3644,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1423,Z4114,Z1423,Z1423⟩,Z2060,(R Z2750 u125 125)⟩,⟨⟨Z900,Z3882,Z900,Z900⟩,Z1561,Z2235,(R u52 Z2860 52)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u121 Z2938 121),Z35,Z35⟩,⟨(R u52 Z964 52),Z3918,(R u52 Z964 52),(R u52 Z964 52)⟩,Z1585,(R u76 Z2267 76)⟩,⟨⟨(R u1 Z370 1),(R Z3261 u125 125),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1144 71),Z3989,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1742,Z2392⟩,⟨⟨(R u76 Z575 76),Z3446,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R Z1347 u59 59),Z4070,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u70 Z1944 70),Z2586⟩,⟨⟨Z775,Z3721,Z775,Z775⟩,⟨Z1482,(R Z4134 u115 115),Z1482,Z1482⟩,(R Z2143 u58 58),Z2786⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3088,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1025 u5 5),Z3936,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1621,Z2320⟩,⟨⟨(R Z442 u12 12),Z3305,(R Z442 u12 12),(R Z442 u12 12)⟩,⟨Z1191,Z4005,Z1191,Z1191⟩,(R Z1795 u115 115),Z2422⟩,⟨⟨Z622,Z3548,Z622,Z622⟩,⟨Z1379,Z4086,Z1379,Z1379⟩,(R u71 Z1991 71),(R u52 Z2654 52)⟩,⟨⟨(R u65 Z834 65),Z3803,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1513,Z4150,Z1513,Z1513⟩,(R (R Z2193 u41 41) u59 59),Z2808⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u61 (R u57 Z3123 57) 61),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u6 Z1060 6),Z3955,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u1 Z1644 1),Z2346⟩,⟨⟨(R Z495 u12 12),Z3321,(R Z495 u12 12),(R Z495 u12 12)⟩,⟨(R u121 Z1252 121),Z4038,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R Z1849 u116 116),(R Z2456 u64 64)⟩,⟨⟨(R u70 Z673 70),Z3613,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1410,Z4102,Z1410,Z1410⟩,Z2028,(R u61 Z2709 61)⟩,⟨⟨Z878,Z3866,Z878,Z878⟩,⟨Z1533,Z4166,Z1533,Z1533⟩,Z2219,Z2836⟩⟩,⟨⟨⟨(R u71 Z309 71),(R u61 Z3225 61),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1102 70),Z3971,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1701,Z2374⟩,⟨⟨(R u76 Z558 76),Z3384,(R u76 Z558 76),(R u76 Z558 76)⟩,⟨Z1301,Z4054,Z1301,Z1301⟩,Z1895,Z2481⟩,⟨⟨(R u71 Z720 71),Z3656,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1456,Z4118,Z1456,Z1456⟩,(R u121 Z2093 121),Z2754⟩,⟨⟨Z909,Z3886,Z909,Z909⟩,Z1565,Z2251,(R Z2883 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2895,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z926,Z3901,Z926,Z926⟩,Z1571,(R u76 Z2256 76)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3244,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1116 7),Z3976,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1720,Z2380⟩,⟨⟨(R u76 Z563 76),Z3410,(R u76 Z563 76),(R u76 Z563 76)⟩,⟨(R Z1317 u122 122),Z4059,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u6 Z1912 6),Z2486⟩,⟨⟨(R u71 Z729 71),Z3690,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1465,Z4123,Z1465,Z1465⟩,(R u121 Z2104 121),Z2767⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u121 Z3026 121),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z988,Z3925,Z988,Z988⟩,Z1601,(R u61 Z2279 61)⟩,⟨⟨(R u65 Z402 65),Z3294,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u71 Z1153 71),Z3994,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1751,Z2410⟩,⟨⟨(R Z601 u5 5),Z3477,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1365,Z4075,Z1365,Z1365⟩,(R u70 Z1951 70),(R (R Z2593 u116 116) u122 122)⟩,⟨⟨Z789,Z3756,Z789,Z789⟩,⟨Z1492,Z4139,Z1492,Z1492⟩,Z2156,Z2792⟩⟩,⟨⟨⟨Z190,(R (R Z3102 u116 116) u122 122),Z190,Z190⟩,⟨Z1035,Z3942,Z1035,Z1035⟩,Z1627,(R Z2328 u125 125)⟩,⟨⟨Z453,Z3310,Z453,Z453⟩,⟨Z1200,Z4010,Z1200,Z1200⟩,Z1801,Z2430⟩,⟨⟨Z633,Z3568,Z633,Z633⟩,⟨Z1388,Z4091,Z1388,Z1388⟩,(R u71 Z2000 71),(R u52 Z2659 52)⟩,⟨⟨Z847,Z3825,Z847,Z847⟩,⟨Z1519,(R Z4155 u115 115),Z1519,Z1519⟩,Z2198,Z2813⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3198,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z1074 6),Z3960,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u65 Z1675 65),Z2360⟩,⟨⟨(R u76 Z506 76),Z3335,(R u76 Z506 76),(R u76 Z506 76)⟩,⟨(R u121 Z1261 121),Z4043,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R Z1874 u5 5),Z2463⟩,⟨⟨Z682,Z3619,Z682,Z682⟩,⟨(R u76 Z1415 76),(R Z4107 u115 115),(R u76 Z1415 76),(R u76 Z1415 76)⟩,Z2043,Z2736⟩,⟨⟨Z889,Z3874,Z889,Z889⟩,Z1538,Z2224,(R Z2853 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z2907 u116 116),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z948 u115 115),Z3908,(R Z948 u115 115),(R Z948 u115 115)⟩,Z1576,Z2260⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3254,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1126 7),Z3982,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1725,Z2384⟩,⟨⟨(R u76 Z567 76),Z3417,(R u76 Z567 76),(R u76 Z567 76)⟩,⟨(R Z1321 u122 122),Z4063,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u6 Z1923 6),(R u121 Z2523 121)⟩,⟨⟨Z739,Z3710,Z739,Z739⟩,⟨Z1475,Z4127,Z1475,Z1475⟩,Z2112,Z2776⟩⟩,⟨⟨⟨Z88,(R u121 Z3038 121),Z88,Z88⟩,⟨(R Z1000 u116 116),Z3929,(R Z1000 u116 116),(R Z1000 u116 116)⟩,(R Z1612 u64 64),Z2306⟩,⟨⟨(R u65 Z409 65),Z3298,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z1163,Z3998,Z1163,Z1163⟩,Z1763,Z2414⟩,⟨⟨Z609,Z3500,Z609,Z609⟩,⟨Z1371,Z4079,Z1371,Z1371⟩,(R u7 Z1967 7),(R (R Z2620 u49 49) u59 59)⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3762,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,⟨Z1499,Z4143,Z1499,Z1499⟩,(R Z2167 u122 122),Z2797⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u61 (R u57 Z3110 57) 61),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1043,Z3948,Z1043,Z1043⟩,Z1634,Z2332⟩,⟨⟨(R u76 Z460 76),Z3314,(R u76 Z460 76),(R u76 Z460 76)⟩,⟨Z1210,Z4014,Z1210,Z1210⟩,Z1827,Z2434⟩,⟨⟨(R u6 Z651 6),Z3574,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1403,Z4095,Z1403,Z1403⟩,Z2005,(R u52 Z2663 52)⟩,⟨⟨Z860,Z3858,Z860,Z860⟩,⟨Z1525,Z4159,Z1525,Z1525⟩,Z2209,Z2819⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R Z3205 u122 122) u125 125),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u70 Z1089 70),Z3964,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u65 Z1682 65),Z2365⟩,⟨⟨Z516,Z3355,Z516,Z516⟩,⟨(R (R Z1291 u25 25) u58 58),Z4047,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,Z1881,Z2470⟩,⟨⟨(R u7 Z694 7),Z3633,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1419,Z4111,Z1419,Z1419⟩,Z2051,Z2745⟩,⟨⟨Z896,Z3879,Z896,Z896⟩,Z1543,Z2229,(R Z2857 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z2911 u116 116),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z952,Z3912,Z952,Z952⟩,Z1582,(R u76 Z2264 76)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z3258 u125 125),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1132,Z3986,Z1132,Z1132⟩,Z1733,Z2388⟩,⟨⟨(R u76 Z571 76),Z3427,(R u76 Z571 76),(R u76 Z571 76)⟩,⟨(R (R Z1344 u25 25) u59 59),Z4067,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,(R u70 Z1938 70),Z2541⟩,⟨⟨(R u76 Z766 76),Z3716,(R u76 Z766 76),(R u76 Z766 76)⟩,⟨(R Z1479 u125 125),Z4131,(R Z1479 u125 125),(R Z1479 u125 125)⟩,(R (R Z2140 u41 41) u58 58),Z2783⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z3075 u58 58) u59 59) u64 64),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1004,Z3933,Z1004,Z1004⟩,Z1616,Z2313⟩,⟨⟨Z421,Z3302,Z421,Z421⟩,⟨Z1181,Z4002,Z1181,Z1181⟩,Z1774,Z2419⟩,⟨⟨Z616,Z3519,Z616,Z616⟩,⟨Z1375,Z4083,Z1375,Z1375⟩,(R u7 Z1977 7),(R u52 Z2651 52)⟩,⟨⟨(R u65 Z828 65),Z3787,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1510,(R Z4147 u115 115),Z1510,Z1510⟩,Z2179,Z2805⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u61 (R u57 Z3117 57) 61),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z1053 u69 69),Z3952,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1638,Z2341⟩,⟨⟨Z474,Z3318,Z474,Z474⟩,⟨(R u121 Z1246 121),Z4035,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R Z1846 u116 116),Z2444⟩,⟨⟨(R u70 Z667 70),Z3579,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u76 Z1407 76),Z4099,(R u76 Z1407 76),(R u76 Z1407 76)⟩,Z2019,(R u52 Z2667 52)⟩,⟨⟨Z873,Z3862,Z873,Z873⟩,⟨Z1530,Z4163,Z1530,Z1530⟩,Z2216,Z2830⟩⟩,⟨⟨⟨(R u71 Z302 71),(R (R Z3209 u122 122) u125 125),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1097 70),(R Z3968 u115 115),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1693,Z2369⟩,⟨⟨(R u76 Z555 76),Z3376,(R u76 Z555 76),(R u76 Z555 76)⟩,⟨Z1296,Z4051,Z1296,Z1296⟩,Z1889,Z2475⟩,⟨⟨(R u7 Z706 7),Z3645,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1428,Z4115,Z1428,Z1428⟩,Z2061,(R Z2751 u125 125)⟩,⟨⟨Z902,Z3883,Z902,Z902⟩,Z1562,Z2237,Z2863⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u121 Z2942 121),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z972,Z3920,Z972,Z972⟩,Z1586,(R u76 Z2268 76)⟩,⟨⟨(R u1 Z379 1),(R Z3263 u125 125),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1146 71),Z3990,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1744,Z2394⟩,⟨⟨(R u76 Z576 76),Z3469,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1351,(R Z4071 u115 115),Z1351,Z1351⟩,(R u70 Z1946 70),(R (R Z2588 u116 116) u122 122)⟩,⟨⟨(R u76 Z777 76),Z3722,(R u76 Z777 76),(R u76 Z777 76)⟩,⟨Z1483,Z4135,Z1483,Z1483⟩,Z2144,Z2787⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3097,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1028 u5 5),Z3937,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1622,(R Z2323 u125 125)⟩,⟨⟨(R Z443 u12 12),Z3306,(R Z443 u12 12),(R Z443 u12 12)⟩,⟨Z1193,Z4006,Z1193,Z1193⟩,(R Z1797 u115 115),Z2424⟩,⟨⟨Z625,Z3550,Z625,Z625⟩,⟨Z1380,Z4087,Z1380,Z1380⟩,(R u71 Z1993 71),(R u52 Z2655 52)⟩,⟨⟨(R u65 Z835 65),Z3811,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1514,Z4151,Z1514,Z1514⟩,(R (R Z2194 u41 41) u59 59),Z2809⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u61 (R u57 Z3124 57) 61),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u6 Z1065 6),Z3956,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u1 Z1647 1),Z2356⟩,⟨⟨(R Z496 u12 12),Z3327,(R Z496 u12 12),(R Z496 u12 12)⟩,⟨(R u121 Z1255 121),Z4039,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R Z1850 u116 116),(R Z2458 u64 64)⟩,⟨⟨(R u70 Z674 70),Z3614,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R u76 Z1411 76),Z4103,(R u76 Z1411 76),(R u76 Z1411 76)⟩,Z2034,(R Z2723 u49 49)⟩,⟨⟨Z880,Z3867,Z880,Z880⟩,⟨Z1534,Z4167,Z1534,Z1534⟩,Z2220,Z2840⟩⟩,⟨⟨⟨(R u71 Z310 71),(R u61 Z3226 61),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1103 70),Z3972,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1704,Z2376⟩,⟨⟨(R u76 Z559 76),Z3385,(R u76 Z559 76),(R u76 Z559 76)⟩,⟨Z1303,Z4055,Z1303,Z1303⟩,(R Z1900 u69 69),Z2482⟩,⟨⟨(R u71 Z721 71),Z3661,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1457,Z4119,Z1457,Z1457⟩,(R u121 Z2096 121),Z2755⟩,⟨⟨Z913,Z3896,Z913,Z913⟩,Z1566,Z2252,Z2887⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
