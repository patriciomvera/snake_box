import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2474030 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 3506545) (lf 548899) (lf 548899)) (lf 15906218155) (lf 7315497029) (lf 139104396091597)) (node (node (lf 1450129) (lf 12886007872) (lf 1450129) (lf 1450129)) (lf 12819308695) (lf 1761367) (lf 1711436585126035516)) (node (node (lf 7969822186296669536392) (lf 10201366552) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 68723839311917) (lf 120960977551514) (lf 141303956250849)) (node (node (lf 123708011454623) (lf 138551887888456) (lf 123708011454623) (lf 123708011454623)) (lf 141300197728441) (lf 53332690018337) (lf 3424565))) (node (node (node (lf 319495) (lf 3506557) (lf 319495) (lf 319495)) (lf 12819243183) (lf 7449862223) (lf 16175194287)) (node (node (lf 46732801187861) (lf 16107233392) (lf 46732801187861) (lf 46732801187861)) (lf 66524816023593) (lf 66526426882133) (lf 69826438225983)) (node (node (lf 2214830107) (lf 131952670539816) (lf 2214830107) (lf 2214830107)) (lf 139101174472877) (lf 121510733455565) (lf 3449251)) (node (node (lf 55528894341157) (lf 136353804124246) (lf 55528894341157) (lf 55528894341157)) (lf 55531042054213) (lf 123709622460577) (lf 3547567))) (node (node (node (lf 9887797121271134814212) (lf 12483338298) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 62126769446953) (lf 62127843418185) (lf 141303419363565)) (node (node (lf 47830433718291) (lf 12886089792) (lf 47830433718291) (lf 47830433718291)) (lf 136902151184565) (lf 66526963769369) (lf 70927023808625)) (node (node (lf 12684861589) (lf 139650057355316) (lf 12684861589) (lf 12684861589)) (lf 12953575611) (lf 9298154428528259072156) (lf 3260687)) (node (node (lf 26940786647049) (lf 868452) (lf 26940786647049) (lf 26940786647049)) (lf 1646665) (lf 1630375) (lf 3473749))) (node (node (node (lf 1433745) (lf 16643981317) (lf 1433745) (lf 1433745)) (lf 1482805) (lf 1744981) (lf 8658034793)) (node (node (lf 84628054144109948558278664) (lf 16107315312) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 855787295844155546) (lf 119311307448473) (lf 141304359002361)) (node (node (lf 12819095703) (lf 14631305280) (lf 12819095703) (lf 12819095703)) (lf 9371810785588751483038) (lf 140202833862815) (lf 3359011)) (node (lf 58827831877675) (lf 114912455598217) (lf 13355938164705535279146) (lf 3375461)))) (node (node (node (node (lf 9798992004) (lf 3424633) (lf 9798992004) (lf 9798992004)) (lf 12684992677) (lf 14832738507) (lf 131957301805228)) (node (node (lf 1812111379) (lf 14228185172) (lf 1812111379) (lf 1812111379)) (lf 12752191638) (lf 122610110881991) (lf 139104127525053)) (node (node (lf 32437673615379) (lf 138548666662936) (lf 32437673615379) (lf 32437673615379)) (lf 106115557187765) (lf 68725987057749) (lf 9482770506747171700960)) (node (node (lf 123708011454617) (lf 123159530176596) (lf 123708011454617) (lf 123708011454617)) (lf 9445602264933595545760) (lf 106390194929471084095471648) (lf 3277113))) (node (node (node (lf 1368199) (lf 3408255) (lf 1368199) (lf 1368199)) (lf 16040452267) (lf 16040730831) (lf 17114718383)) (node (node (lf 99516339626131) (lf 16912539772) (lf 99516339626131) (lf 99516339626131)) (lf 12953526453) (lf 53332287348761) (lf 141304358756543)) (node (node (lf 4093911069) (lf 102266661453876) (lf 4093911069) (lf 4093911069)) (lf 7084401006900703232156) (lf 139103053766813) (lf 3383707)) (node (node (lf 98967590576260) (lf 1785956) (lf 98967590576260) (lf 98967590576260)) (lf 117111747322053) (lf 9445746397716005126304) (lf 3424585))) (node (node (node (lf 1286277) (lf 14227767301) (lf 1286277) (lf 1286277)) (lf 97318524526761) (lf 101553901350691461298487312) (lf 141303419363505)) (node (node (lf 10268893331) (lf 14228267092) (lf 10268893331) (lf 10268893331)) (lf 136902151184537) (lf 136903762043093) (lf 70927023743041)) (node (node (lf 2214846491) (lf 117660227125306) (lf 2214846491) (lf 2214846491)) (lf 12953575599) (lf 69825498701911) (lf 3162391)) (node (node (lf 89464347790445215167578120) (lf 17046683748) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 57729796874249) (lf 62129454227529) (lf 3408215))) (node (node (node (lf 1695879) (lf 17046683653) (lf 1695879) (lf 1695879)) (lf 1387141674136010772) (lf 1531272257522401300) (lf 13872528070709319761976)) (node (node (lf 84628054252200188107194376) (lf 16912621692) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 35738222026805) (lf 136904298930329) (lf 141304358969585)) (node (node (lf 1318945) (lf 131954281152576) (lf 1318945) (lf 1318945)) (lf 96718788228421268288241712) (lf 140202699612367) (lf 3424553)) (node (lf 102816082665643) (lf 972888033719779464) (lf 62129722712165) (lf 3506533)))) (node (node (node (node (lf 303109) (lf 3539321) (lf 303109) (lf 303109)) (lf 1433647) (lf 15906513101) (lf 62129856929871)) (node (node (lf 10403111059) (lf 1785991) (lf 10403111059) (lf 10403111059)) (lf 1515577) (lf 122060287959238) (lf 139104060407996)) (node (node (lf 102815008776339) (lf 105564391079976) (lf 102815008776339) (lf 102815008776339)) (lf 103916399665325) (lf 68725718556749) (lf 9482761497348356702400)) (node (node (lf 2617548835) (lf 136353669906516) (lf 2617548835) (lf 2617548835)) (lf 4765294659) (lf 141302345490653) (lf 3522875))) (node (node (node (lf 79791760605864921497911300) (lf 1106053) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 8781505959783715651750) (lf 14966972615) (lf 62129856946225)) (node (node (lf 117110136316053) (lf 10201735192) (lf 117110136316053) (lf 117110136316053)) (lf 12953526441) (lf 53332287332425) (lf 140754602934462)) (node (node (lf 6241624093) (lf 117659824472116) (lf 6241624093) (lf 6241624093)) (lf 9298010295745849426076) (lf 139103322218701) (lf 3195149)) (node (node (lf 11745435815) (lf 16913219708) (lf 11745435815) (lf 11745435815)) (lf 1630279) (lf 59930162274341) (lf 3162443))) (node (node (node (lf 1679517) (lf 1785861) (lf 1679517) (lf 1679517)) (lf 132504104607919) (lf 132506252353743) (lf 1085498367919390896)) (node (node (lf 14429659287) (lf 1786001) (lf 14429659287) (lf 14429659287)) (lf 34638710399019) (lf 123709622509721) (lf 70926889590849)) (node (node (lf 6375596055) (lf 12483117114) (lf 6375596055) (lf 6375596055)) (lf 140200686117023) (lf 123710025195735) (lf 3473689)) (node (node (lf 6789194545579406164104) (lf 17046683754) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 99135754527527676485861384) (lf 57731139051561) (lf 3318163))) (node (node (node (lf 927837191354318982) (lf 10200743943) (lf 927837191354318982) (lf 927837191354318982)) (lf 103915996881045) (lf 119311307415701) (lf 140754200232120)) (node (node (lf 101715094462601) (lf 98966247473176) (lf 101715094462601) (lf 101715094462601)) (lf 33539064504365) (lf 9150562459341049888920) (lf 141304358904001)) (node (node (lf 35736342732825) (lf 116561655005256) (lf 35736342732825) (lf 35736342732825)) (lf 96718788228420168508112928) (lf 9371954918371161194702) (lf 3162411)) (node (lf 1417261) (lf 1486230763086635074) (lf 59930565189709) (lf 3441003)))) (node (node (node (node (lf 1351813) (lf 3391869) (lf 1351813) (lf 1351813)) (lf 7449485359) (lf 1695823) (lf 69826438324303)) (node (node (lf 46732801122323) (lf 1106020) (lf 46732801122323) (lf 46732801122323)) (lf 31339638497305) (lf 122060220711062) (lf 8658083935)) (node (node (lf 837756402579759250) (lf 14631108648) (lf 837756402579759250) (lf 837756402579759250)) (lf 139100906021021) (lf 123709890978005) (lf 3219847)) (node (node (lf 55528894275619) (lf 123159664394326) (lf 55528894275619) (lf 55528894275619)) (lf 46734412128323) (lf 141302345490641) (lf 3440961))) (node (node (node (lf 7379454313395251101828) (lf 10201636888) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 62126769446959) (lf 1712209) (lf 111225344864161882050265136)) (node (node (lf 7822230218758660702340) (lf 12080783412) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 16711622825) (lf 48933972287513) (lf 70927023841401)) (node (node (lf 14832345243) (lf 12080463924) (lf 14832345243) (lf 14832345243)) (lf 35738356244511) (lf 9298167940976811344076) (lf 3326221)) (node (node (lf 26940786663461) (lf 131956428636256) (lf 26940786663461) (lf 26940786663461)) (lf 13893181639) (lf 1603340847750348836) (lf 3342673))) (node (node (node (lf 385041) (lf 1089636) (lf 385041) (lf 385041)) (lf 7084346957107568115856) (lf 8265082710607389065360) (lf 1040505)) (node (node (lf 14429708439) (lf 1187940) (lf 14429708439) (lf 14429708439)) (lf 1414164371814563866) (lf 123709622493385) (lf 70926621089889)) (node (node (lf 14966595743) (lf 139650460008506) (lf 14966595743) (lf 14966595743)) (lf 140200551866543) (lf 123710025162959) (lf 3195163)) (node (node (lf 828759099802173576) (lf 138555109113976) (lf 828759099802173576) (lf 828759099802173576)) (lf 119311039013063) (lf 66527500509225) (lf 3473761))) (node (node (node (lf 401425) (lf 12080021511) (lf 401425) (lf 401425)) (lf 101167217803412) (lf 120960776315028) (lf 1711438235534458972)) (node (node (lf 119309428007061) (lf 116558433779736) (lf 119309428007061) (lf 119309428007061)) (lf 68723570860061) (lf 121510733373595) (lf 141304224751809)) (node (node (lf 87045020344130017658339344) (lf 13422592072) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 106115691323553) (lf 9371954918370892693662) (lf 3211569)) (node (lf 90673421238059478307651620) (lf 6241755211) (lf 68727060930637) (lf 3408241))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3539313) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11879686309) (lf 7315628109) (lf 139104396091565)) (node (node (lf 1712273) (lf 13422362631) (lf 1712273) (lf 1712273)) (lf 12416508055) (lf 6376054807) (lf 14020102025498287898684)) (node (node (lf 7969822190145161576584) (lf 10201415704) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 68723839311901) (lf 122060489179290) (lf 141303956250817)) (node (node (lf 106113677893785) (lf 139651399532616) (lf 106113677893785) (lf 106113677893785)) (lf 141300197728417) (lf 53332555735073) (lf 3473717))) (node (node (node (lf 581639) (lf 3539325) (lf 581639) (lf 581639)) (lf 16040468655) (lf 14027448523) (lf 140203907735759)) (node (node (lf 83418980840616371454885892) (lf 16643981319) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 66524816023577) (lf 48934106603545) (lf 14093889002892771967038)) (node (node (lf 1946378261) (lf 136350717116456) (lf 1946378261) (lf 1946378261)) (lf 139101174472861) (lf 139103053766869) (lf 3482023)) (node (node (lf 99517413531813) (lf 138552827412566) (lf 99517413531813) (lf 99517413531813)) (lf 55531042086981) (lf 9445746397716005191888) (lf 3178821))) (node (node (node (lf 1286289) (lf 12885426181) (lf 1286289) (lf 1286289)) (lf 91880723694654925561987088) (lf 62128917192781) (lf 132507192107217)) (node (node (lf 47830836387863) (lf 13422362641) (lf 47830836387863) (lf 47830836387863)) (lf 136901614280873) (lf 66526426767385) (lf 70927023808609)) (node (node (lf 14832345237) (lf 105565599039546) (lf 14832345237) (lf 14832345237)) (lf 106115691405487) (lf 9298167940976408625308) (lf 3424531)) (node (node (lf 57727649128457) (lf 16107044964) (lf 57727649128457) (lf 57727649128457)) (lf 57729796874309) (lf 16040648871) (lf 3490133))) (node (node (node (lf 1695889) (lf 16644087928) (lf 1695889) (lf 1695889)) (lf 1387141674337476644) (lf 51132995510293) (lf 8658034777)) (node (node (lf 84628054252200188107210772) (lf 16643981329) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 103366643761306) (lf 136903762026649) (lf 141304359002353)) (node (node (lf 14966579351) (lf 123158187999296) (lf 14966579351) (lf 14966579351)) (lf 1581121) (lf 122610245099727) (lf 3211559)) (node (lf 58827831894059) (lf 972891882211819716) (lf 1630362445917274154) (lf 3391845)))) (node (node (node (node (lf 1089541) (lf 3449251) (lf 1089541) (lf 1089541)) (lf 15906218149) (lf 15906480331) (lf 138554371571884)) (node (node (lf 1234000593027235859) (lf 14362001415) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 12349390998) (lf 122610110881943) (lf 140754468831452)) (node (node (lf 1270031589472165906) (lf 139648178307096) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 106115557187757) (lf 53332555767837) (lf 9482770506747171569856)) (node (node (lf 7084274890716363292816) (lf 14227898452) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 9445602264933595480224) (lf 106390194929471083827036192) (lf 3359035))) (node (node (node (lf 1630343) (lf 3441023) (lf 1630343) (lf 1630343)) (lf 12819226791) (lf 13893198023) (lf 1144046262788145326)) (node (node (lf 117108525670547) (lf 17046683655) (lf 117108525670547) (lf 117108525670547)) (lf 12416622761) (lf 66526426882121) (lf 140203773386943)) (node (node (lf 6241394717) (lf 105565196386356) (lf 6241394717) (lf 6241394717)) (lf 9298023808194401697964) (lf 123709890928845) (lf 3211529)) (node (node (lf 1368103) (lf 1785962) (lf 1368103) (lf 1368103)) (lf 112163609419908) (lf 9445746397715736690848) (lf 3457353))) (node (node (node (lf 1417349) (lf 14228168788) (lf 1417349) (lf 1417349)) (lf 132503030849709) (lf 114912858317001) (lf 132507057660081)) (node (node (lf 118207768879251) (lf 14362001425) (lf 118207768879251) (lf 118207768879251)) (lf 136901614182553) (lf 119311441764505) (lf 70927023611969)) (node (node (lf 4228128799) (lf 14631256122) (lf 4228128799) (lf 4228128799)) (lf 12953575583) (lf 53332690001951) (lf 3227927)) (node (node (lf 89464347826474012186542088) (lf 16107044970) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 99135754527527676485877828) (lf 62129454227497) (lf 3424599))) (node (node (node (lf 1433759) (lf 17046741118) (lf 1433759) (lf 1433759)) (lf 11363464596172608667668) (lf 12544200349672429617172) (lf 141303956054201)) (node (node (lf 101715094462613) (lf 17046683665) (lf 101715094462613) (lf 101715094462613)) (lf 35738222026797) (lf 136903761928345) (lf 141304358969569)) (node (node (lf 35736342749209) (lf 136352327729216) (lf 35736342749209) (lf 35736342749209)) (lf 96718788228421268288241696) (lf 140202699612319) (lf 3457321)) (node (lf 11678351531) (lf 972891882211819656) (lf 68727060930667) (lf 3539301)))) (node (node (node (node (lf 565253) (lf 3187075) (lf 565253) (lf 565253)) (lf 3288719403) (lf 14832738501) (lf 62129856929839)) (node (node (lf 84672462880915) (lf 15033171975) (lf 84672462880915) (lf 84672462880915)) (lf 35737953542185) (lf 122060287959190) (lf 1153060608667254972)) (node (node (lf 120407194820755) (lf 109962437656616) (lf 120407194820755) (lf 120407194820755)) (lf 103916399665309) (lf 68725718556701) (lf 3162371)) (node (node (lf 1306066984232058915) (lf 138552693194836) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 5033730115) (lf 123710025179345) (lf 3350935))) (node (node (node (lf 110512261243017) (lf 1187845) (lf 110512261243017) (lf 110512261243017)) (lf 1450033) (lf 16040714439) (lf 62129856716849)) (node (node (lf 117110136348821) (lf 11274616849) (lf 117110136348821) (lf 117110136348821)) (lf 12953526425) (lf 66526963769429) (lf 1153061708313116862)) (node (node (lf 10805813403) (lf 14631206964) (lf 10805813403) (lf 10805813403)) (lf 9298023808193998979228) (lf 139103322218653) (lf 3244301)) (node (node (lf 1384615) (lf 17047437438) (lf 1384615) (lf 1384615)) (lf 47833655337027) (lf 1603340847951945796) (lf 3195211))) (node (node (node (lf 1679533) (lf 1785989) (lf 1679533) (lf 1679533)) (lf 132503030833321) (lf 132505178579145) (lf 9445818464107209818288)) (node (node (lf 10671546515) (lf 15033171985) (lf 10671546515) (lf 10671546515)) (lf 1414164371881812010) (lf 136903762043081) (lf 70926889525345)) (node (node (lf 10805829787) (lf 131953878499386) (lf 10805829787) (lf 10805829787)) (lf 12819325103) (lf 123710025195727) (lf 3490073)) (node (node (lf 828759099802173604) (lf 136355548954736) (lf 828759099802173604) (lf 828759099802173604)) (lf 114912455614661) (lf 66528037642313) (lf 3375457))) (node (node (node (lf 1187857) (lf 10201653272) (lf 1187857) (lf 1187857)) (lf 846777897163456660) (lf 121510330671253) (lf 16711876792)) (node (node (lf 119307280507017) (lf 102264782405656) (lf 119307280507017) (lf 119307280507017)) (lf 33539064504349) (lf 9150593986187843141784) (lf 141304358772929)) (node (node (lf 53328528777241) (lf 117661166649416) (lf 53328528777241) (lf 53328528777241)) (lf 106115691421881) (lf 8265145767599913156766) (lf 3309867)) (node (lf 3288703019) (lf 120410416455883) (lf 59930565189677) (lf 3457387)))) (node (node (node (node (lf 1613957) (lf 3416479) (lf 1613957) (lf 1613957)) (lf 7449468971) (lf 5436465227) (lf 69826438324271)) (node (node (lf 29139004497941) (lf 868359) (lf 29139004497941) (lf 29139004497941)) (lf 66524279119913) (lf 1777753) (lf 8523735135)) (node (node (lf 981871590655615122) (lf 123156577386536) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115557138605) (lf 123709890977997) (lf 3227907)) (node (node (lf 29140078370853) (lf 14362116182) (lf 29140078370853) (lf 29140078370853)) (lf 55531042021443) (lf 123710025113761) (lf 3473729))) (node (node (node (lf 237585) (lf 11274616837) (lf 237585) (lf 237585)) (lf 35737416605737) (lf 53331750412361) (lf 111225898279995991998988336)) (node (node (lf 7822230220957683957892) (lf 12482723857) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 16711622809) (lf 66526426865689) (lf 70927023841393)) (node (node (lf 10805813397) (lf 131953475846196) (lf 10805813397) (lf 10805813397)) (lf 69823350956091) (lf 8265136760400524181660) (lf 3162383)) (node (node (lf 57728185999399) (lf 136354475212896) (lf 57728185999399) (lf 57728185999399)) (lf 14430052551) (lf 13134568226422339960868) (lf 3375445))) (node (node (node (lf 647185) (lf 868357) (lf 647185) (lf 647185)) (lf 8855234388183685070992) (lf 8855378520966094717072) (lf 991319)) (node (node (lf 7895918115861830975622) (lf 868369) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 103916399583387) (lf 136904298930389) (lf 70926621089857)) (node (node (lf 10671579287) (lf 109964048269376) (lf 10671579287) (lf 10671579287)) (lf 140200551866527) (lf 140202833862871) (lf 3244315)) (node (node (lf 828759099802157192) (lf 139654620758136) (lf 828759099802157192) (lf 828759099802157192)) (lf 114912455614601) (lf 61030211084331) (lf 3490145))) (node (node (node (lf 663569) (lf 12080701492) (lf 663569) (lf 663569)) (lf 103366241058964) (lf 118761551593620) (lf 1711438235534458940)) (node (node (lf 6789122479188201341064) (lf 117657945423896) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 35738221977645) (lf 122060556427466) (lf 141304224686305)) (node (node (lf 87046200935750735069642768) (lf 13422641224) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 141300197744817) (lf 9371950412022486253726) (lf 3309873)) (node (lf 11879686315) (lf 5436448837) (lf 68727060930605) (lf 3441009))))) (node (node (node (node (node (lf 1204357) (lf 3252619) (lf 1204357) (lf 1204357)) (lf 12685025453) (lf 14027432139) (lf 138554573168844)) (node (node (lf 1204243) (lf 13422878792) (lf 1204243) (lf 1204243)) (lf 12819161239) (lf 5839052823) (lf 141304224653533)) (node (node (lf 7969822190145161560200) (lf 131951596797976) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 68723570810925) (lf 1810525) (lf 141303956119745)) (node (node (lf 123705863938201) (lf 117661971955796) (lf 123705863938201) (lf 123705863938201)) (lf 7121298999747529801888) (lf 106390194929471084095537232) (lf 3506485))) (node (node (node (lf 1122439) (lf 3359103) (lf 1122439) (lf 1122439)) (lf 11745452199) (lf 14027448519) (lf 140203907735727)) (node (node (lf 99516071190675) (lf 16644104312) (lf 99516071190675) (lf 99516071190675)) (lf 66524279021593) (lf 53332287348809) (lf 141304358887647)) (node (node (lf 6241361947) (lf 138549740404776) (lf 6241361947) (lf 6241361947)) (lf 139100905971885) (lf 121510733455517) (lf 3514795)) (node (node (lf 94569275629700) (lf 139652339056726) (lf 94569275629700) (lf 94569275629700)) (lf 97926090784102505085681668) (lf 8302034753247350751392) (lf 3227973))) (node (node (node (lf 1417361) (lf 12885991488) (lf 1417361) (lf 1417361)) (lf 91882494582086001678942224) (lf 62128917192777) (lf 132507192107185)) (node (node (lf 47830836371475) (lf 13422960712) (lf 47830836371475) (lf 47830836371475)) (lf 136901614280857) (lf 123709622509781) (lf 70927023808577)) (node (node (lf 14832607389) (lf 109963645616186) (lf 14832607389) (lf 14832607389)) (lf 106115691405471) (lf 1826911) (lf 3178773)) (node (node (lf 89462576903014139050622984) (lf 16643981412) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 44535120437257) (lf 15973531814) (lf 3539285))) (node (node (node (lf 1302663) (lf 16912449541) (lf 1302663) (lf 1302663)) (lf 1387141674337476628) (lf 1531274456747122756) (lf 8658034745)) (node (node (lf 84628054252196339615170568) (lf 16644186232) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 104466155389082) (lf 136904298930377) (lf 141304359002337)) (node (node (lf 14966841503) (lf 12885721152) (lf 14966841503) (lf 14966841503)) (lf 35738222010417) (lf 140202699612375) (lf 3227943)) (node (lf 58827831861283) (lf 7969930299079227113608) (lf 1630363545428901930) (lf 3424613)))) (node (node (node (node (lf 73733) (lf 3473785) (lf 73733) (lf 73733)) (lf 15906349229) (lf 14027432133) (lf 1957999)) (node (node (lf 10134659219) (lf 14362402902) (lf 10134659219) (lf 10134659219)) (lf 104465954029718) (lf 119311441649815) (lf 140754468831420)) (node (node (lf 120407060603027) (lf 98967321215016) (lf 120407060603027) (lf 120407060603027)) (lf 106115557187741) (lf 68725987057741) (lf 9482770506746634698944)) (node (node (lf 8264866511433774596240) (lf 14227947604) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 9445602264933327044768) (lf 106390194929469984315408416) (lf 3391803))) (node (node (node (lf 40134926082057) (lf 3473791) (lf 40134926082057) (lf 40134926082057)) (lf 16040452263) (lf 14966972619) (lf 1974385)) (node (node (lf 117110136283283) (lf 17046757502) (lf 117110136283283) (lf 117110136283283)) (lf 12416622745) (lf 48934106505241) (lf 140754603065566)) (node (node (lf 4093878293) (lf 109963242962996) (lf 4093878293) (lf 4093878293)) (lf 9298023808194401697948) (lf 139103322218709) (lf 3227913)) (node (node (lf 1324083581831888902) (lf 16107913328) (lf 1324083581831888902) (lf 1324083581831888902)) (lf 116561655931012) (lf 9445746396616225063072) (lf 3490121))) (node (node (node (lf 1679493) (lf 14362001413) (lf 1679493) (lf 1679493)) (lf 106114751783081) (lf 123709085573321) (lf 1153054011731837136)) (node (node (lf 10671562903) (lf 14362484822) (lf 10671562903) (lf 10671562903)) (lf 9150449853405299277976) (lf 123709622509769) (lf 70926889590897)) (node (node (lf 6375596059) (lf 123157785346106) (lf 6375596059) (lf 6375596059)) (lf 17114341567) (lf 69825498701903) (lf 3408153)) (node (node (lf 89464347826477860678582280) (lf 16643981418) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 99135754527523827993837576) (lf 66527500738633) (lf 3539287))) (node (node (node (lf 1695903) (lf 1187847) (lf 1695903) (lf 1695903)) (lf 103916265447589) (lf 121510599237829) (lf 17181909208)) (node (node (lf 119307280507029) (lf 17046839422) (lf 119307280507029) (lf 119307280507029)) (lf 35738222026781) (lf 8265118743802991411352) (lf 141304358969537)) (node (node (lf 53328528793625) (lf 138551351017536) (lf 53328528793625) (lf 53328528793625)) (lf 96718788228421268288176160) (lf 140202699579599) (lf 3506473)) (node (lf 12483657899) (lf 972891882211803272) (lf 62129722712109) (lf 3359083)))) (node (node (node (node (lf 1122437) (lf 3219847) (lf 1122437) (lf 1122437)) (lf 3288719399) (lf 15906480325) (lf 69826572574799)) (node (node (lf 1220629) (lf 15033491552) (lf 1220629) (lf 1220629)) (lf 35737953542169) (lf 118761685827734) (lf 2089087)) (node (node (lf 120409073901723) (lf 116559507521576) (lf 120409073901723) (lf 120409073901723)) (lf 139100906021045) (lf 12839366271999003951132) (lf 3187075)) (node (node (lf 1351717) (lf 139652204838996) (lf 1351717) (lf 1351717)) (lf 1613893) (lf 141302345490649) (lf 3375425))) (node (node (node (lf 6198790635083801870468) (lf 1089553) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 35737416622121) (lf 16040845519) (lf 111225898279995991999184976)) (node (node (lf 6641530511650192507012) (lf 11275477032) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 16711688377) (lf 53332287332377) (lf 140203706269886)) (node (node (lf 10537361557) (lf 123157382692916) (lf 10537361557) (lf 10537361557)) (lf 1564735) (lf 139103053717709) (lf 3260685)) (node (node (lf 1433767) (lf 15033204832) (lf 1433767) (lf 1433767)) (lf 47834058006599) (lf 1603340847951945764) (lf 3342667))) (node (node (node (lf 918828892453732484) (lf 15033475168) (lf 918828892453732484) (lf 918828892453732484)) (lf 132504104607917) (lf 132506252353741) (lf 1153054011731607728)) (node (node (lf 118208171532435) (lf 15033573472) (lf 118208171532435) (lf 118208171532435)) (lf 1414164371881811994) (lf 119311441666201) (lf 70926889525313)) (node (node (lf 10805829783) (lf 136351925076026) (lf 10805829783) (lf 10805829783)) (lf 12819325087) (lf 140202833862875) (lf 3522841)) (node (node (lf 792726454291169416) (lf 138554572243056) (lf 792726454291169416) (lf 792726454291169416)) (lf 119310502125765) (lf 66528037642281) (lf 3408225))) (node (node (node (lf 139273) (lf 11274616839) (lf 139273) (lf 139273)) (lf 103366442524836) (lf 120960776315076) (lf 140754200232120)) (node (node (lf 119309428007063) (lf 105563317338136) (lf 119309428007063) (lf 119309428007063)) (lf 68723570860085) (lf 9150593986187708924056) (lf 141304224751857)) (node (node (lf 53330676293661) (lf 14631370824) (lf 53330676293661) (lf 53330676293661)) (lf 141300197744829) (lf 9371954918371161194654) (lf 3457325)) (node (lf 7315234859) (lf 13826097355) (lf 68726792478765) (lf 3285391)))) (node (node (node (node (lf 73735) (lf 3441021) (lf 73735) (lf 73735)) (lf 11879702699) (lf 5436465223) (lf 17114734831)) (node (node (lf 46731190542357) (lf 1106026) (lf 46731190542357) (lf 46731190542357)) (lf 66524279119897) (lf 53332287348821) (lf 8523735103)) (node (node (lf 981886983952629915) (lf 11275108392) (lf 981886983952629915) (lf 981886983952629915)) (lf 106115557138589) (lf 139103322218715) (lf 3252619)) (node (node (lf 55528357437477) (lf 14362165334) (lf 55528357437477) (lf 55528357437477)) (lf 46734412161093) (lf 123709890961617) (lf 3506497))) (node (node (node (lf 368657) (lf 11275378728) (lf 368657) (lf 368657)) (lf 62125695672361) (lf 62128917192783) (lf 111225898279995991730552880)) (node (node (lf 7822230220957885309060) (lf 12483436602) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 106115288703145) (lf 66526963769417) (lf 70927023841377)) (node (node (lf 12684894365) (lf 136351522422836) (lf 12684894365) (lf 12684894365)) (lf 69823350956079) (lf 9298167940976811344028) (lf 3211535)) (node (node (lf 57727112241161) (lf 138553498501216) (lf 57727112241161) (lf 57727112241161)) (lf 14430101703) (lf 1958087) (lf 3391829))) (node (node (node (lf 9961593105864873607174) (lf 1089642) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8855301943827497320592) (lf 8855446076609906966672) (lf 1040471)) (node (node (lf 1253401) (lf 1187946) (lf 1253401) (lf 1253401)) (lf 104466222637226) (lf 123709622493337) (lf 70926620958785)) (node (node (lf 12819095707) (lf 116561118134336) (lf 12819095707) (lf 12819095707)) (lf 17114325167) (lf 123710025162911) (lf 3277083)) (node (node (lf 1400875) (lf 139654889193596) (lf 1400875) (lf 1400875)) (lf 119310502125705) (lf 1630363545496281162) (lf 3514795))) (node (node (node (lf 1187977) (lf 12483354682) (lf 1187977) (lf 1187977)) (lf 846777897163456660) (lf 120960574849172) (lf 1711438235534327868)) (node (node (lf 7969714099905612644488) (lf 14630977560) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 35738221977629) (lf 122060556427418) (lf 141304224686273)) (node (node (lf 106113677910169) (lf 131954818023496) (lf 106113677910169) (lf 106113677910169)) (lf 141300197744801) (lf 1843297) (lf 3375413)) (node (lf 11611234469) (lf 6241787981) (lf 68726792429645) (lf 3457393))))) (node (node (node (node (node (lf 1204359) (lf 3408249) (lf 1204359) (lf 1204359)) (lf 15906250925) (lf 13758980293) (lf 138554573168812)) (node (node (lf 1543675923) (lf 14227767303) (lf 1543675923) (lf 1543675923)) (lf 12752191654) (lf 12617996333166656798742) (lf 141304224522429)) (node (node (lf 1269787) (lf 136349643374616) (lf 1269787) (lf 1269787)) (lf 68723570810909) (lf 53332555767885) (lf 141303419248833)) (node (node (lf 123708011454621) (lf 14631469140) (lf 123708011454621) (lf 123708011454621)) (lf 9445602264933595545776) (lf 106390194929471084095537184) (lf 3522869))) (node (node (node (lf 1237127) (lf 3383707) (lf 1237127) (lf 1237127)) (lf 12819226795) (lf 14966989007) (lf 17114718415)) (node (node (lf 117108257235091) (lf 16912449543) (lf 117108257235091) (lf 117108257235091)) (lf 11511308769138242289688) (lf 66526963769431) (lf 141304358887615)) (node (node (lf 2214830101) (lf 139649252048936) (lf 2214830101) (lf 2214830101)) (lf 139100905971869) (lf 139103053766861) (lf 3547567)) (node (node (lf 98967322140804) (lf 15034171488) (lf 98967322140804) (lf 98967322140804)) (lf 97926681115943859833552900) (lf 9445746397716005191840) (lf 3408201))) (node (node (node (lf 1679505) (lf 13422862408) (lf 1679505) (lf 1679505)) (lf 91882494649641645491191824) (lf 101553901283135817486237712) (lf 141303419363537)) (node (node (lf 10256777031044682629126) (lf 14227767313) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 136902151184553) (lf 119311441764553) (lf 70927023743073)) (node (node (lf 1302559) (lf 116560715481146) (lf 1302559) (lf 1302559)) (lf 140200686117051) (lf 53332690001999) (lf 3227925)) (node (node (lf 89464347826477860678582308) (lf 16912449636) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 48933703852041) (lf 66528037642341) (lf 3359063))) (node (node (node (lf 1433735) (lf 16912523388) (lf 1433735) (lf 1433735)) (lf 1387139475112755220) (lf 1531274456747122708) (lf 8121032793)) (node (node (lf 84628054252200188107210760) (lf 16912449553) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1548349) (lf 123709622395033) (lf 141304359002305)) (node (node (lf 8191210140627843104918) (lf 12885770304) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 35737953509409) (lf 122610245099679) (lf 3408169)) (node (lf 10994520702001000833058) (lf 936859236700815496) (lf 1941613) (lf 3457381)))) (node (node (node (node (lf 172037) (lf 3506553) (lf 172037) (lf 172037)) (lf 8707709976289488486564) (lf 14832771277) (lf 69826572574827)) (node (node (lf 10403094675) (lf 1785863) (lf 10403094675) (lf 10403094675)) (lf 12752044182) (lf 122609976533143) (lf 140754468700348)) (node (node (lf 120409073885339) (lf 102265856147496) (lf 120409073885339) (lf 120409073885339)) (lf 139101174472891) (lf 68725987057693) (lf 9482770504547611443392)) (node (node (lf 8265006124671624773776) (lf 131955623329876) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 9445602263833815416992) (lf 123710025212121) (lf 3440955))) (node (node (node (lf 79791760533807327459983364) (lf 1089543) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 16040583343) (lf 16040714443) (lf 70926084202605)) (node (node (lf 117108525703317) (lf 10200743953) (lf 117108525703317) (lf 117108525703317)) (lf 16711622837) (lf 66526426882073) (lf 140754603065534)) (node (node (lf 6241361941) (lf 116560312827956) (lf 6241361941) (lf 6241361941)) (lf 9298023808194401632412) (lf 123709890928797) (lf 3178765)) (node (node (lf 11745435815) (lf 16644784248) (lf 11745435815) (lf 11745435815)) (lf 116561924366468) (lf 59930430971973) (lf 3539273))) (node (node (node (lf 1417373) (lf 14362386518) (lf 1417373) (lf 1417373)) (lf 132503030849705) (lf 132505178595529) (lf 1153054011731837104)) (node (node (lf 118208171548823) (lf 1785873) (lf 118208171548823) (lf 118208171548823)) (lf 1531963) (lf 136904298930391) (lf 70926889590881)) (node (node (lf 4228112407) (lf 12483067962) (lf 4228112407) (lf 4228112407)) (lf 140200686117039) (lf 69825498701855) (lf 3424537)) (node (node (lf 89464347826477860678565896) (lf 16912449642) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 99135754527527676485877768) (lf 66527500738601) (lf 3277149))) (node (node (node (lf 1695919) (lf 1187975) (lf 1695919) (lf 1695919)) (lf 103916265447573) (lf 121510599237781) (lf 17181909176)) (node (node (lf 119307817394327) (lf 92369177608216) (lf 119307817394327) (lf 119307817394327)) (lf 68723839311931) (lf 9150593986187843240088) (lf 141304358904033)) (node (node (lf 53330676293663) (lf 139650862661696) (lf 53330676293663) (lf 53330676293663)) (lf 96718788228421268019740704) (lf 140202699579551) (lf 3522857)) (node (lf 12483674283) (lf 1663051) (lf 68726792478821) (lf 3391851)))) (node (node (node (node (lf 1220741) (lf 3375485) (lf 1220741) (lf 1220741)) (lf 4228259887) (lf 15906611405) (lf 69826572574767)) (node (node (lf 46730922074131) (lf 819207) (lf 46730922074131) (lf 46730922074131)) (lf 66524816023605) (lf 999917878962077846) (lf 8658083951)) (node (node (lf 120409073868947) (lf 117659019165736) (lf 120409073868947) (lf 120409073868947)) (lf 139100906021037) (lf 12839492372788570325020) (lf 3195139)) (node (node (lf 55528088969251) (lf 14631485526) (lf 55528088969251) (lf 55528088969251)) (lf 55530236715075) (lf 123710025179297) (lf 3408193))) (node (node (node (lf 7379382255801213173892) (lf 1187973) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 62125695688745) (lf 8781650092566125297862) (lf 111225898279995991999184944)) (node (node (lf 7822122132367603810436) (lf 12080021521) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12416524441) (lf 66526426865737) (lf 2105473)) (node (node (lf 12684861595) (lf 12080414772) (lf 12684861595) (lf 12684861595)) (lf 35738356244527) (lf 139103053717661) (lf 3293453)) (node (node (lf 1384489) (lf 15033253984) (lf 1384489) (lf 1384489)) (lf 118211393167559) (lf 1603338648727093284) (lf 3211601))) (node (node (node (lf 253969) (lf 819205) (lf 253969) (lf 253969)) (lf 132504104607913) (lf 132506252353737) (lf 1153054011597390000)) (node (node (lf 14429642899) (lf 819217) (lf 14429642899) (lf 14429642899)) (lf 1414163272302936090) (lf 136903762043033) (lf 70926889394241)) (node (node (lf 12819112095) (lf 138550948364346) (lf 12819112095) (lf 12819112095)) (lf 17114325179) (lf 123710025195679) (lf 3162395)) (node (node (lf 828755251310133384) (lf 139654083887216) (lf 828755251310133384) (lf 828755251310133384)) (lf 110514274869385) (lf 62129453998121) (lf 3440993))) (node (node (node (lf 270353) (lf 11275395112) (lf 270353) (lf 270353)) (lf 103366442524820) (lf 990910679573102740) (lf 2072701)) (node (node (lf 88520954912905) (lf 109961363914776) (lf 88520954912905) (lf 88520954912905)) (lf 68723570860077) (lf 122610379350171) (lf 141304224751841)) (node (node (lf 53330676293657) (lf 123158724870216) (lf 53330676293657) (lf 53330676293657)) (lf 106115691389105) (lf 9371954918371161129118) (lf 3178801)) (node (lf 4094042157) (lf 5167996997) (lf 68727060930661) (lf 3375473)))) (node (node (node (node (lf 188423) (lf 3473789) (lf 188423) (lf 188423)) (lf 11879702695) (lf 7449747535) (lf 16175194319)) (node (node (lf 46732801155093) (lf 16107044871) (lf 46732801155093) (lf 46732801155093)) (lf 35737953443865) (lf 48934106603593) (lf 8523604031)) (node (node (lf 1286173) (lf 11275157544) (lf 1286173) (lf 1286173)) (lf 139101174472885) (lf 123709890977949) (lf 3416479)) (node (node (lf 55528894308389) (lf 131955757547606) (lf 55528894308389) (lf 55528894308389)) (lf 55530505183301) (lf 141302345474265) (lf 3522881))) (node (node (node (lf 630801) (lf 12080685108) (lf 630801) (lf 630801)) (lf 62126769446957) (lf 53331750395977) (lf 111225898279994892218925104)) (node (node (lf 1237015) (lf 12885426193) (lf 1237015) (lf 1237015)) (lf 106115288703129) (lf 53332287234073) (lf 70927023841345)) (node (node (lf 14832378013) (lf 138550545711156) (lf 14832378013) (lf 14832378013)) (lf 69823350956063) (lf 9298167940976811278492) (lf 3244303)) (node (node (lf 31339370061861) (lf 139653010145376) (lf 31339370061861) (lf 31339370061861)) (lf 963883583378350214) (lf 1958055) (lf 3424597))) (node (node (node (lf 1302673) (lf 16107217008) (lf 1302673) (lf 1302673)) (lf 8855301943827497287824) (lf 8855446076609906933904) (lf 2039929)) (node (node (lf 48930482233365) (lf 16107044881) (lf 48930482233365) (lf 48930482233365)) (lf 104466222637210) (lf 136903762026697) (lf 70926084087873)) (node (node (lf 14966579355) (lf 117660629778496) (lf 14966579355) (lf 14966579355)) (lf 17114325151) (lf 140202833862863) (lf 3277089)) (node (lf 32438747504683) (lf 119311039013061) (lf 1630363545496281130) (lf 3539297))) (node (node (node (lf 1319057) (lf 12885426183) (lf 1319057) (lf 1319057)) (lf 12819308711) (lf 990910679573102740) (lf 14020102025498287898684)) (node (node (lf 7969822190145161576596) (lf 123155503644696) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 68723839311925) (lf 999920078253801626) (lf 141304224555201)) (node (node (lf 123705863954585) (lf 136352864600136) (lf 123705863954585) (lf 123705863954585)) (lf 106115557171377) (lf 53332690051153) (lf 3391797)) (node (lf 12684992683) (lf 6241755205) (lf 68726792429613) (lf 3482023))))))
set_option maxRecDepth 524288 in
private def p2474030 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2dec4604b578b9e067c45c81950936232413a82e7063e23045c48b7b1716235447084cd16ad2e3e2f883a30b652e2e2e7849b010601fc5bd88d50df6133446283a108d6141459a85a896f70a940bb86dd0cd2202440787210e4a1e643a98371038203a25bccb67116a067c45c87e30f7a06545bc82af09362e2c46484df118a17445bd4b8d8dea19ba5bdc8dd0b66179c2f785e911d223845b18b7a971711a45c4c09504f12e1e04180810bce17a45984b8596b223825bccb67116a067c45c8197033a1ef40ca849b10da20cc0398043106e2de446284df09ca13ac46488d511620e8c1cd8b8108ce142c020872f0e2a1c4c0018085016e2e0e1578278970321b44198073012e02744fb4b7996e623345bc8b7f91c22df632e8b5911d92dee37a868a96f32d9c45a83a111922dcc2d8819f117220640ca8047008a18b430484db11aa138c02f886f055e09e413a846f015a0b9c06d8a8516f223a4369867a96f3018402f8315063e0d845bbc6e10d152dd636988e90a461a2a5b9c4d3099223141d088c896e3020c04085e70bde195c37e88e896df17a42e385b28e2f205438b4b6d810601f45b5c3bb07cd2da60bb837093fb27f402e4b67832a020403e81b303a92d660418081008e011430e8b5916cb182c3284b638a4623425b0c09b04c92d7e04f846896bb1b0c4764b5b852e0ba41314b59810602043718a3496af23142f48b3e96ab15944684b5391da238430e865296a31cbc0204b4f869a1aba5a6cb2f11c92d2e0cf8a289693131c5994b478cfa2d1640e87210f0209925a1c1b316292d0604f8466967f173459ec3a10b652cee32d88e49673172404f8b3794a216ca4fcc71513f12cd62a888d09667196c4664b318cae2382597c65911d92cb61a6838c9657027c1324b278bde2c9a594c3e711892c9e1d085b3164b293c2324b23833e2c74590ca450b692c7e364833b0d452c7604f819f0532099a3d8c8130f610cb620383ae86570cb4027832a94ef1bf458d8a5d0c0229da58dc68f0d1a14dc54d4b1985622c5e0d981d894bb0c8c52e4b1585620a1a589c9c50b920eec4bf4b11882e0154299860a961f26d4267899a961b2c344bb84cf12e52c3626984e513312c2e20983ae95f32be458589130b9625e2585c5d70b922472584c6210ca92c1e02280470106182c32b4b05930617444e44af995f2270a581c8470ba22162580c3210c0618044ff805515ff0c8c34743218d161a3419089fe95fb0a6401680e895f72694264899495f325f42e8892093ff14a44ff4af7869e18943594af58c46113c32a4af3869a1ac2578c31f04ed2bbe265849495db095c1c34aeb849e1952574c657044619323d5c7ff0f552b9e2e0849895cb291413547cb90161f2a3e3c8270f8d2b8e162867095c309040e74adf8e3e1ef42344a7d8026003c53e4a558e3e295256ec4450b152b6e148866e955b2ab42354ad98f7a206c3ea4ad7852219ca56ac3bb09292b4e08b82e495a30c7c3474acf9022072c3b7c7270edd1da64058768959b20943f04acb84560d82564c2af0ce52b1e560867c958b29445144a9b8c022a6a561c34d14c92b064f18780957f278c3df4abd86820a2255dc35705bd2ae62198654956f15b45434ab583662962559c8250fa52ac6551874c955f08ac0384aad8f7e1634555c7210fad2aa61578670954f2a8c3cb4aa5858219c2551c81b0efd2a862a88492953f1e9c54ec81b0fc52a6e301805495331f743a94a97893619b254ac3a908e92a4e39088088eaf204c3ab4a919012202c3cc4a8f8ab61ac2546c31505bd2a2e157866e8ed71dac1b487230f352a262af8a878c4e1ab2542c2af05112a0e177867c95031c8c3b54a7f858e19ba53ec50908d529ee158828c94f318743574a778a6a1a2a53ac81b103129ce2678a718e0a19b2537c4c90ce129b6264866c94d713243394a69858219ba533c4d30cd927c61a389f094cb0aa41444a638df219ba530c51909f91e1e393878694bf18743564a5d8642015252dc81b0efe099a52cc2ab0515295e39287c294ab1f8c2db4a538df219c2528c469149f1f9c3ff87c0949b099c3e18a4b8fba1e12524c81b0f79291e1618672948b280c3c14825904e2092521c56509311d96402876494831be43c5c2b50cdd1ca6394878a947f18742e24a3d856a19c239ec3bb146d1c6602e87190e791eb639287ac8eb3137c33647198e321d640854a3b858228e6381866e946f131c24a4a358c3a1952519c2af051528c62678a2f8e0219b2516c3bb09a61252515c2f504c528a61d085b6944f0c6c02a4a1188122842512c4c90925288e10981e68f471ec440987a2943310cc50c4a218c5210cc0384a1f8bd2177a50ec5ef0bb9286e40b87ed904e1fb250cc22f00e1285e37486ac942b0bfc35f867a9427102c10080549423102c3454a0f83d20b82506c6230dc61ab2505c7e31036201a504c8ff013e24d2503c35b0ade1ad2502c11709f9280e39187e69403126c24889de93eb000c0d089f493ff149c02a49fd8e7a27ee02087318e321cc24fcc713000527de00189f580821c4c409872e93e71b8435749f186120b7a4f7c5f713db0bfc33d49eb877612424f4c3a112ed279e39e805c93cb041c04a809293c71c8440e49e1816211ea4efc9df13c22614253898893c312cc250899893bf26444d0849d1375) (ReplayFast.packedGroup 6 0x1cbc38a86ad0e76151402e816d0b152ace47480810d6e1b4c58388e0870b23a402380450c16020c04083850d6e1ae43668b52870b2cbc5ab808100fe16d43f1871f100e19a414882a311820d341c24a0b84e2053c04b849b15662e644728b930d6e1b9c37188c111c20a8c2e38669141616d25c9c14f1566011c0228b929733011c02286e117271a345ac860895672acc4684b29810601f42e88b289567025c06e814f04e22acc5c980950936018c02f8047008620dc347850508de232405b808f07ea140c2bc8b2f11ca2dcc5cbc5b9172b293c2354b9391a22dc628e868e96db05dc56e4ab391a2053c02380451566147437d86090d212ace35b88dd11da053c06e849b00c601840238045008620dc46a8b2f11ca1bd437c88e10c122304307869102ee141423780b7011e07ac1fa82e30a0622f42a2858715662c7a138c14f11ba179c2f785e911d223840e888ed04e21bd4598c65911c91dfe1fa850284e3053c2f388dd0bde1a3447441d18dc61a320a7c09511ba126c59888e5029e179c2f785e911d223840e88271172a201c38f87bd0cb223b4238850508de119c46444718dc61a2a0e8c14f166223941738095012e126c022883711720a7413581a90efe1c7c40388dd0bd223845b881d0829f2cc447282e701ba025404b849b008620dc0a788b9017a0a74238826b0f061c8c3f385b50b9a23145b68b32829f0b9c138826f172616d43f187e50e3e1c84403881d172a053c47485050d012e5618f81d183a223025c9c08100fa173c0ed88b497232cfc1d08a509663037404a80970936018c0238043106e2cc446684c916e6232405b808f07ea2e442dc87e70e461f0423585050a0223425c8c8dd0f3f020c04085e70bde17a43cf88e896630b9c46e808301022cc45c885e70bd21e7e47086f50cad1c9e393879e97230b9c59880dd1716025c5c885b50fce1c8c3c1866f05ce0254148826f04d622e25c8cb7f008620dc2e488c509be02f4137866e97171b845aec65d11d92cc604a809711ba126c023804511d2182c2f78b6711aa2d7446484df118a2cc440e87210fca16d45c0c5c916fd2cc604180810e3a1adc3698b3096bb14245ae846696cf126c27284db118a23241d08a510b712d7655f868093c71114369863e812f1c4c472819511ba020403e8b5d012e23044f188b9033e22d416381da93c70b041d988cd099e13245b988d504ea2324173831f11d217bc28485b30d021d4e4f187e48767020403f865d11da0d34376838c812f2d7438988e5012e1c7c3fc87a70f2e1d340ca88dd16ce23842f48753116a067c12083b31172231427284eb11aa22c436f8177053e0dc45bdc2e7090b0abc13a4441888a18d21d9c19d032e090424d8b7911aa133c26d84e9119a232445883a1005a0f341e883b3090a11045c0829f01c92de636f84450c7d2d9e38988e516fa233426b88b1099e23540bb84d3118a025c38f874d032a126c3a988b5033e00b414f88b901d20abc5c44753810201f43a94b5d8e2623940ca808100fa2d9c4708b7d119a134c46285d116b92d9e040807d0b962d7645a87538572076a389c49b012e1c7c4038713118206540e8c6590cb623b4466875303a219a45abc5c71709074614882a103a222d23a9c6db0dba238446a861d0ab61d2635b86ac83a3020403e81b303a11c4e0ca808100fe196c4668713116a067c2e788b90cb223b41a68ac305520e3406886b711620a943344713810201f40d982b103a1025e5bc88e50cb6025a0dcc1b906d10ece1cb83b30799053e46e8083010201fc023804511d2182c38e86b70d9e1b4435c86cd11aa230447688e10b520e343558652818f1b4438e409796ce22d40cf88b9119a2d5c15688cd16ae2de44728b67116a067c40c87e3032a23740a788c9012e23a42f78b3f118a133446a85090d9e19e204bc1950fc62d9c45a819f033a065c5bc88cd16ae053c46488b111ca173c45c87bd11ba126c0318047008620dc04b826f016e021404783f5018e235426688c5167e0e842f385e908ca238428286fb0d25031e5c7886d106601cc5c588090e421f5c063839b00061c4c38a872f0082142c0b988d10a0615142b28b5d0b0d031e2d984650bce141434840978fc62de45b388b5032a067c4668b57029e2324063809711a9031e47288dd099a231459f85e911c21bec5c3409791ba1f8c5bc88e516ce22d42e78195033e06744668b57029e23245c788b1052222e424d886d106601cc5c58809101e1c8439287990ea609ec173831f16f60c544608097013a22f40bb86dd00820dac1b8872f0672070438a80e70e92031a0a7c8b1119a22d447285cf1172126c23084c7098a231446a8b8b1012203c39087250f321f5c3a9814e8e9714143a2c39508f91c762f7867a829f00b414888b910da20cc03982a9118205dc36e80e901ce0254043827b05ce0dac1b8814f046a031c3a4874b0e2a1c743a2873f01460174097843b0b192e2e14886690dba0aa44604b5796ce22d45bc88e5033e22e440c87e3032a23745ab88e90bde2e2c26288d50d9e19ec17382749717232413a8b3f05ce231434084cd0a1223525abc7bd09362d5c45884d50996231446483a1171602542344b8b80fe01f406880fa96af2d9c45a8b7911ca173c0cf88b90fc61ef40ca849b11ba2d5c26288d504ea2e245bdc2e7063e)) (q (ReplayFast.packedGroup 6 0x2344593851d1786197c1d984f507762efc24c4b2791922f0c24d8043008e14144748543099a23142e988d9164e23725e1c3b31783124c5dfc0d717012eee1d0846a94bf1b8c52f47e7894a1f9a5dbc5ef11b92ed626186689757196c32e88e50dd623b25d0c2ff0cf9292e19a833b174128d63ff87fc8f871f0c525826490df187447088dd012e17242a0471391ba17a438985b48e7f1cfc02e48098c3a0d3435947e382ee1b742c388090cd11f763738af28fb71f743ed453f86ae14fa38fc5eb0cf115062f485b48a7f2f24343853f0766018c023804317561c7c2a0453f8d0e0ecc0318047008614fc38fcb810af7045c3bf45778c3a1c421d9c50500be21bc2a287e30aee23342bd83b3146a23845dd88e5177e23045da82af178a22c45db85910d52235454284a91786036c3ea80ad0e3e09dc40c8bc0976f2ed45dd88e5055e2efc2bd87e3176e15dc031806100be01140218aa909b611bc2b9827709ee0cbc1ab81eb05c92ed65df857b176e01140218333176a22f41ab8bc980c201140f582dc976b2edc4748bbf11822eec47287e3146a23841d98577119a15142828a8310321c7c3ea8bb5179216142c3844502ee231445884df178d2f2624d84a911622f1e15d8672978b01fc03e82c509c62d525e1c07f00fa16142c3844502ee231445884df058a2d525dfc57b17762efc4724bc185ce0ecc5db88e90a0a19f25dfc6ed010201fc1a682b507192ef617a867c977715dc5994a358af615dc4668a350dd22cea51ac57b0106020451a4bb98e3e206433c43b3976e23a43f183b311ca1b3c5dacbab11a90ece35b8bb711d215dc46687e3176a19c426d88d50dae0ecc4604bb5976e23a43f18bb509b6235436b82b511812ede2bb87e300c6017c291852d0ae52ed635b866c97571464468457b8aee1f8c031805f0af214642bd4b5581620412566c08300fa1734566457796aa15dc47687e30a8a141432c88e509922e7c4628bab11622d4c47488ed11aa1af425f8bad0cda19cc38182af118222e40bb8bb385fe161c5d8c67d175f29d43ea4bad8cda19cc15a870c975701fc03e80d10576040a2bbc7e300c6017c291852d0aed2cb6040807f0dce2cb25d4c095170d1c9639287da974f0cd430686ae974b02b413d4ba381a22bba5c3c39508f52aae0cf85b48fc7011c0218aab0fc6156c2b2853a8fc72e1c55588c911da1f8c59a88e097430b7c45e4b358106020432c88e50dea2e7c336866f0cae1c8446284d7055e179c45a88b1117223642e88b228d0b020c04086550d0a1942598c08301021bd432a47e38fc62aac46a88ed119215142828b35118a2e7c5984b358d8e12c459a87d50e3e1ef423283a111b12e7e041807d173b0eec26983ea9737134c3394b99896a2e5e0bb8586972b027c1334b3589621f9e22285848fc72cd45554723833e098c5228a28878f0e842dd87e30fce1c7c39187670ff21f040e7863f078e11925c9c0d10566040a5c3caab008e010c2a185510a812aae4668b5d008e010c55585430aaa15025b1c6e10cdd1c965bc872510012aae02f8063155615cc27b8b8716c503d607c80f501252e46039866f013e0b244584b87919a232459988e50dc22e0446c814f00e6024c33780f51162027c15788b8970321bc41b8008955723342c78aaa96eb01fc03e82910546040c4584b63919a2aae5b18b3a90132aac4044b6396a62d8a5b3c24103992d8e031805f008e010c2bc854316af1b843364b538b2219b2566c3ed11892ace04a809f141709dc45c486d848218da419c49b010601fc37584e50b52231428281f68e5f1b4c33c47158aaa16a20fbc3a108c901ce38a81f709d622c446e8b5d0e5e1adc37088e90bde01ca397c71503ee137c46484e511aa025c46e849b008e01145c385b50fce1c8c3e084670a0a1424474868b16fa1822390c08100fa0f0a38ac08100fa2df447085cb116a0f0e15c8b1683ef07dc4624385959a16d20fbc8dd0936025c0fb88c9008e01145c08b7d11c218245ae88dd0bd2138c45884db070a01cc3708b630d150e1646a86b716ea23421b2c2b9051507de1d084690f821c8c3f3879f0b71053e04b88dd093602540a788b103ee23a41b288c9070a13ac46283a108d21f0439187e70b7217a447086f5170d0e164728097029e22c41b288c9012a126c59d88cd09aa23142e683a1158907de2f781f711920d9627184cb166623920fbc49b03ee23941b288d509ce2e44462436589361b3c2848679103a09c639087bf08cd07de24d8b6709d62354462850907422e5a0a7c095012e126c0418081008e0114021883701ba053c1388a0b11d2182c1c288e516ce2354559807303ee195c47085c90b96231445a84df017a0866161866e83ef025c0fb88cd16ce235410c85091192137c5c088c4843307dc4668b6711aa126c33c8819103a1c7c39087d50f7e1f942dc84671192137c46285c9078623842c286e90a9223b20fbcb6711aa126c2648b73119216e42848b9480e7237404b8b6711aa23a424d85b50fc61f9438f87210e9a1f543fc881d0e3a19e409885090a1a232426f84c9118a23345a98b7f10da20cc039844513c618d410c81f70c22183c02088ed0e5e1bb438a88c10e7605dc1b2805d01c605442c54b5391d22374436883300e62df4470844513c618d410c81f70c1a1844307804111da) (ReplayFast.packedGroup 6 0x130447d489d900a129c40d4899977a225633c85f7126d22464dd89a10952241a446c2f50bee2214560867a91130aec4784885833e28aa440c0ad10fb09e413b887b8412069243bc3ab08e921ce149819f04c5219e26f8672906f05dc14f837090631b544f7400990be002240dc84f10352056425881490272114409480b90ce202a402c85510091ffe43187fe8feb21ac3fa47b390ba1eca3d0c8470f411e4e41f87928f2320e43c8478d90b21e323bac83d0ee91dc642087708ec3214c3b04071906e01c2012c015004906a600c81a8904f087460e4039802a00e201ac015006900de00a8036801b01d4006403180ea00c2006c01d001900c600e803080e320c40384007800e01c2004c8a10011206e4468008902b2224004481391020022405c8a90011201644a80088fff229400447f5915a00223d9c89d00111e8644280088f2721ec004479190e600223c6c89900111dd643b80088ee321f4004476191220022033c067001101960328008805700ac004402980520022012c025001101a60348008804f009c00440418f26010202ec7f500b91c6e3fa871a800720140014747900a1d1a396c8050e591d5640a87b28e87204c3b8408b9016022a3a0c81b0f19064e41381928e731e843c847358f421d520fcc7ff0eea07e20c9c7610325022e3a1808a80bb1d0402e40418e720102399c73300811c6e39a804080071c6c00147238ba21c8a419c5f710652c0637e8b00960f02045834be380562fc257bc2b317c528863788af6874b00ac510424780f2091a122c079048905e603b817882f701dc0bd40a3801e028a0d6c021035900be00983a4801b0034017444980f61122223c07b088d00c60068030835307f40d44c0b8df2302a60ec08118392f7e0418bde9617006c585445f8106117a1dfc02b077d0eb600d83ac8073009401c44598106116222ec08308b9116e041845a816b005c05a40b9802e02e205bc017016d02ee00b80ba84b7020412d42598102096212fc08104bd062e03f818a806b009401a4037804a00da511c1f31445063603f818c943300ac50c40db804e036a05ec01701790976040825c831f01fc0c743af80360eba1d5c01b0755308600c81a8834b00640d241a78032069a0a9c07f02a5302600b8c08983f101c1fa432d80360cb260ec1fb04b9306e0bb829506d530660a28543182f014c19944f18b52168c0c484f0982b10d421386548853193c21486568fe71ffc3f94c1384c61e0640587808fdf206c3f74c1182be0b7a39dc73b00b90e9e10081ea87230f3c1e88391074d1f4628783070cf91cde02087d10e6d303e2f5867a8b43168432b47fd8ffa1ffc3ec4bff97fe18d238bc7170005090e121873180821cc43bc47a5900a1e92606c09504c9302e187868c9813023c09a80ba980f183435a4c058aca1ad20a9c15302660632601c70708ae1952600c63717ff19ec303ca750ff1181630280530c0d2ff60d9828697f7172c4364bf980a2013c3044bf78a461a3c5fac4fd09f6083409b8a1100a92fce120833b06d12fc61aa8a188a6f14dc29a805497df14c4299805487030e041ba828697db0144029832897d705941b04be98dd219b25f3c49d08c92f9613c8275028202da5f1c34b019a0a225f0c95105de259a5efc41108b12f7636b8ba08f7b206c3de846497af2f5c5e486e90c3a297c33686af0ade12242e28aaf80522aba5edc62517b30d643574bd78ada28325eac017003611ea5e9c2e912c12f464488070979f0d7c3584bcd840a0ca25e5c4c908f12f2630e8b30978722940384bbf82c2126239dc8130e752ee64d784df12e92eae00b814115352e4600b801b08f92e2e35a86ad068e1c425bfc3c711ca196c1e54b7d85222cb25b9c465149e16da5b4c357051d2ace37086ac90df17bc33c4819848218fa3f2c5f707421efe33c8721957e1192342c80b0f7d14fe31a8bb90ff10f1e1e383cb0cda21bc46e83c70d0a23a447085eb0796234428286b70fca232428c88d50ce60a445ae853f0dda22f446082ef0cfe206440d87970e420aec45a88b104822da23f2c3c70d0a011c1e5804308c22eac2a1468587962e2c33643c7879623441d985050d0a23640a787e50a3a148c46a88c900e62acc5be83c69567234429188c900fe01f4343866b01f62acc45847e5808e0ecc46c83cb008614145b988c90a86167c5ae87e50d592dce46c88e911ba1e7c04b84db09be23544628b7f10671b4c2e488330cf121be3748b5c90671d4c2da47e589ca23144378a4f10651c4e40587e4878f19bc14888e111ba025c03985e9055e22e404f8b911162230427582cb0dbe231445a8af904820f1a1e5c8cd076623441e584990d0b018c0238ae717010f2e466871311ca2f0c26988c5093623445df851d11aa0ec434288e111ba23642228b730b9217a41e58a9f0b652f0e5e188cc8e9f202c3a74bc58e0619b25dfc8cd0e2623941d98bbf099e2f025dfc8cd0e2623941d98043008e150c5df8a248f53202c3d44713919a1c4c5974b85898e27aa342c5bd0d092b9e048877e8e272e14468850517862b9c28c8523098e235447488c50d9e174c46e871f103a202c3f2871311b12c9e30788dc95cf23444648bc30766018c0238b2709aa23142e9877f01a22b9c5c0828b022e236414882b3055a0adc45e88c1117222d41748722964f))) (q (q (ReplayFast.packedGroup 6 0x367e12b81da9b3b189431180709b37133c6ccc7051549365e26b8bc68b07067c2c182669b2b012c00a801903ae076c10f825c9b270b2c3384d919a9a1dd26c7c6af0ade15b41a78070998b005c00a8cc49b1b134c1dd83e89b1713a43394d898e0a29fa6c3c3a1166d3616082810102aa063a675c01b002a01341f48ceb07d9360e24e8d8182ee2d0456c85869aff0e840cf8b729afb0d7c0384d7b8c4e01c26bcc2ff0b1a2ebc3414d77868e1bb43584d7587422dca6b9c5f7001135c61d1839b13ed35be32e886a9adb10b42804d6b802e00540be80cd01f535a60ac818e9acf131423c4d65834216d26b1c2c51ac302c413b4d5f80a2013c3054d5d864a0c9c02a4d5b97ee148c347868b062e0c6420a80549ab3128c5af4d578946027c3e184689aab115c1f54d5389462d026a8c2df03fe0b921d3c2df05c6089c1d34d4f8482175431e4d4d833e35126a5c5cb0c1e16cc6a4cbfb1a8f2a743fc4303860605c41b84d458e2616d26a1c35705b900be1fb802e9a832354003880493eb06644fa4d3f860a17fc33d4d3d8c4e1ad269dc6ed192134e60d982b903ad304e17f8295182530ee381878a944f30ec5134d378312041269ac017003611fa699c4c3095a2682468c4db1479214e28e88d110a62fba698c08d016934be2e3891c9a5b081412d4d2b8bee18d2642c18919091ce639c8822990b0acc6424d298312169a595c2951655349e37b866c9a4b08341944d238a3211e2690c5cb1a3f067c2a04d1d85322e5268dc4e50cd934662ae8559193116ae00e8021112e067c0e543cb80fe020c1e585a887670ecc2d54d17802e006c425852d08fd0ece03f8083076616b268ac52d08f12e4e0c484d11725344e3fc86348b5701fc04185aa9a23073c0e58215048d330e1798cc29a1f0a6c149896a98e70ba46394d0d988626a2685c29f19b133b622284bf190e31d42c5850f19d9342611e863e9a0f17ec33d4d05975e19e2681c29f02ee0dba680c47519ff101c1d54cfd99b611f266ac33b19a933ee6648bbc99f31c9c3ef412f82ea04bc2c347a5812a11f2399c4c708e90e4639987a5072133de265847899bb148c23c417b99ba05ea67acac1177933ce11e85fb0c6d110e03d8442996b0a5465a4cf189d619ca4f5c4d313d533be19d8c6785d2319a676c16d13f933ae212845c99bf337c27d4ce98676339e1748c1a99cb175c6154ce3805a0f32670c15f0125337e0af850099bb01743af43fd8b160ff42c34cdb826a023c05a421b8e821e5a0a6c26505aa0b4c04c814d04352d861798b6083eb0bdc33d81f505a50ed621d83b5079d336619d8cd785de33560bb836a99a722e4003879299a314244c34ccf85aa09943c0878e999b145438d87ce99971d0416a4cc990421f6c2c34c758a1a31d2663c43b0b1533160688100998702841344cc189ae31ea65fc09908cd0e6639d839913cd1c66291868b0d1e1c645fa4cbd9272183c49d4717813a03a21cccb5107321c5a3aac3f10eaa279a65dc9b90c1e26da65cc5071905160e3c28a9914ae1e0c3d5809f096a00b41d081f715fa160c1e84cb78e76279c39f800316a2141c1cc4cb585d2327a659c7c308cd32c626b8c5e95ab034456a4caf995a12642b18c9895ab135456a4cad877a3262655c07500f2073a1ccc39908c932a64e1860f1381329e4b3860f12d13296427883919230b246484ca389d619b2650c6370c6a08dc2214c9f813e306c5538264993b0ba40b7836a993702841324c99800e00a2615c02d07a116ee0cf85ba8e330c8c52e8a11082a1404615847c8437086c38c4bf58d1e2fd43454c97885a307a5fbc5230d1e1a2c1068b9117ee325c0a0805514221404615c08f1855325e291847908fa325626f8c93882a0eaa648c4d70ce1141e285850713f5323e1d0868508c9323604f8a4d1905322e2838c74991317445144c87888a12fc2c24c8581a203fa641c4b51681320604f88ee98ff1114307863498fb2a7455185b71752099a63dc0d1092531e621c858498ef132c23a4c75887e1612639c24106d131c60688288839b066c1314191839e07340c881ac98df090441b4c6d856a256a4e5c9cb088a25ea635c1450a7531a66348989093e25da634c49d094a25c2633c24105260da2632c24116f1318e398824683f30674175823b03c207e2630c4e318bf0aec3384c5d817e0a2262dc4e318ad1d1e3a3873298b301ec03b858a97a323445e84c57859219c262ac65d1261314e4ca8c518cba2612627c65d132d31364e48c4b8cba266a0fcc5f303f1312615d866e988f141c1d18464988b3114150829712193116488829b1255310e1748872988326cc4d38549132d30fe213843107d530f648885cb12d1110e221843d13f90f7e1ef8650987702cc18e827698730a9401681ce986f27242e78926986b173c3f14c338056009c24a445f884e117a618c1770b1130be6148c2d93a217bc4e44c2b82be0462614c5b31391309e0a788d8915b22b44e585ef1385309603585788aeb006400b82788ae315d40368570984701a40328578983b058c06d4bf197e2307425e84c311fd30764bb84c111ed2fc64dd8907097e25fa448c4a7112127be2e585d5138900e603e8038915b17ac2fb89c0894f129c4cc84af11fd2286450894a915311ec0a18474914b035c14448a18cf60bd449944a7894e) (ReplayFast.packedGroup 6 0x1407787ff0036005422783e7076e368a139c01b002e0054002801916c609cc3c98dcb103615fc3d08dd510aa34d46e7844f076e0f9a69ac00501de1ffc5d9884b108a35ac7168289101e2a6469a4dcf86aa0d4c038457f800a03bc3ff8bb3109635ac42c8015003217343348807153a15fc70c4dcb800a03bc6d24b6396c636a443583570dc60a2435786b102c636726d4c00501de36826c8c4510c9934d600280bf01a238343c84c9d82ee038a5b1c00501de1ffc6d88005101603bc3ff885906ae38b44038a751bf1213e06680708fbf09e441f457f96962162077c00501de21542bf880b0ea31bdc337457f81de215400285750f26211442c87510e0200246ca857f0b961dd23a8cd6b108a2ecc42580ef10aa00142ba879305fe1a0e42c8dcb0ce915fe42c80050bee20c440e8e1b1b2103be00285750f2621645d9884b108a005c00a857d0afe21ac3ef88391c421d4427580ef109e211c07d83a1019a2d8c40582ff0a122f9c342881d0d062ef442f87710dd236746f447df8afe21ac2be80050aea1e4c5d9884b108a35ac06e87df0512331c40586e1193a19c4358848b09d9327633884d3183a1ac23efc33506ae32d4420457f8afe19ba3a8c049002e00546c2457f9c46001469a880b0dea00242ba87931766212c4228d6b1c421e4404f81770afe1f5c3ef874f0e4e038c05f8289066a0dbc1208e1e8aff21140028e210f2205dc69a880b0dea002400d80151b9e15fc6d4858a8aff001469a880b1766212c3b08505108a38843c881770aea1e4c04f86f51ad615142bf84fd09f637ac3a8879b01c633a405f87710512126408a8353193937ae0028e210f22002442c87ab0ce6134c4238d950742172461587749b9f006c00a80050b1a36a621c84450f42134c1f64d35800a15d43c98bb3109621146b5865d1036388466387909767211400285750f2634d46f38dfd109e1e446d4886b0cde374c42a81770a92373c37a880b17222eca6e9c4db0ce5373e0028d351b5219bc2be8dcf0e1936a60028d351bfa1e442ba8793108a36cc6f8885510b2001417f8b9117aa137c4238dd31b5137a61ab86ae9ba705dc41088230fb61c9c60d85870b1a0cd42228e1d0dd2217a6d9c4db0dd619c269ac0051a6a374c6d98dea9ba700146d187fe9a6b00143ff8d350f22211442a8de9000a15d43c98d6b10b20a2414583351ba6202c17f8c1b0f322a4c33485cf036620f26f4c855000a34d43c885750f2621146b58859002a00647158335050a374c40582ff18361e6454986690b9e37a2715c0050aea38b47158df09c5f1b8c3584e2b800a1e4c71588449c5b35ac42c86690b9e2ff441e4e2b85fe2164002880714ea36a269acd350996368a077c04901de063c0ab82889a6b00140248017002a04140808d3502aa36cc0c74dfd89c62f526b5c291000a37f443185750f2635ac3c882991c3d35ae6b5886b1bfa218c14880050cba206c710c4d7198935ae00282911bfa218c2ba87931ad621141498e1f9c3620f26b5c2911bfa218c1a686ed1c4235ac70f4e2185220d3400285750f261e4414c8e21107938a6376866e9c4f10d40384e25874214242324e238cba213a710c29117f9387e6bd86ae9c3b15143584e1b802a006469c4dfd8522005400c8dfd1c3320f40d981d69c2f20f432c886b069a2ff270ac34d1b61384e110825c9c230acc0688abc9c1f03442688aa09afb0d746be4da78d6e001436d86c10db2204c43588550fba0d346d385610ab61abc1168287051e0acc06d4e0d82ee027c0714e0b81de036c267818c9c13090417f8c009707005c00c8b829c0f09041b48e058cf6380e53a87969c030b9c422804b00920cd41ab835d06be0dac197807102ee283442a41b984c2204439388071546211400287750cbe06ac700833503713806143828f01a20b320dcc35710820ba40dc8b5a969f1bc45a74dff85ce098a6fec291053636fa224cb910cf1107620e84489bf7005c00c831504f537e61738df7800a36a638e87b29b4f157c6d440cf800a12ec25088391036033c2ad8da69beb1bd43364df38482111431e41cd85f607326f8cdcf101505fe36f86dd10be2f5c43140cf89a2005c00a817f019e03f26f7c2ff0d7e0da26f6c1eb05c5326e17e8c9a9bd7006c00b84c508ed37a60eb883c998f0bfc04f8509096a32ca5c8cb9110a9151e2a38cc69bcf13245ea47c3813e128c3e18b408d071b542fb8682977712e45dd4de5899e349a6f1c2e70d1937860cf8b2104cd160e04f85829bbf348c3b04d3789d234da6eec7030ce9376e0cf8c88968b2d1433d4dd98c1e287a6ebc6190e75341e1828d069bab006c00a8457099a0fb26e9c0051b9d374640a8dcf8ec2006c00b8dcd8a4611f2576c6fd15d9345e002881509ba345a69bc2c91a6d372e00284cf09d213944278791108e37261d08d569a6f005c00a8d369b8f13a469b4dc587260fc26c7c6e71b1d370e01880e49af718a46bd4dc1802e006418f827a9b7f15d441f4c9d885601c219cc339193936f61b7812906d136ee37286ac9b7306c412682309b6f15543584db58dfe1a3a5c8c0050a0a14245c888149b6714643b04db18cb221aa6d7c34d14f1367e00a80191b3d36b622b83ec941b157c5064dab8c4a188c6d4c56100e1369e6ce86ac9b4b196c3ff4da38cb6213a6d0c6590ffd)) (q (ReplayFast.packedGroup 6 0x1400586b7018e00242cd800b000a1b346d3880a81df0d2c06c8288818f001407787ff1b620014063881300161adc2ad880881df001406388130032375415a80ee818f002c35b8859000a031c40586d110c6379c2678dd510962aa4423879305fe1f7c3ba82930e451f7e00586b7057219d2063c00b0d6e031c43586c50b37218c067c4cf0cd9031e00586b7151e28346be401980161adc002849b003220e42cd87ff018e206c66282b3108a1b4436d86dd0d8a202c42f885510d6033c68b40c7800a166c3ff84a1018d166e00c88390936002c35b8c5e8033001400c884b094612e425d881b0f422b7c43141b98e0a2342005c00b0936006c00b8015000a06e43ef87ff096e12ec25984a10f4220e442a881b01a203f41dd84970b360f923efc00b093619cc0dc800b000a0aec3c884b909461e8456f881a8373002c00280c780322052024ccf51455006624d8bd480170014024800b10720aec3ff8db1000a2164024800b10720ab43c982b70eea067c159884505761ffc6b585cf0cd2201c5518b5b0ee229d41ab801910be29e4371880b05fe37da00cc00510b201240058839055a1e4c15b8775033e0acc42282bb0ffe35ac2e78669101a2a0412081c70372368a005c859000a031c005886b003200242f487b280170124005883f000a0abc6d040c78092002c41f8005055e1ffc6d88049001620fc1548845105e05dc42a80c71bf621043ef8d6b000a0abc3ff885905561dd42e7866910221c9c4068a3500321b94004824117f62e9c1b4482f8092002c41f82a9108a031c6fd88410fbe35ac00282af0ffe216415587750b9e19a4408872706d60dc419d824110d6217c00cc0c7001620fc00b801904f635ac0028049055e1ffc42c82ab0eea173c33488110e4e0aa430e8e0108931b8c35740c7801620fc00b8019089200144058d6b0092002c41f82af0ffe216415587750b9e19a44038a750552211406387b2883b00b4615841d07990bee2ff83010cf5002e002800b102a20bc17d8df09683056c06d4b038c8616a217dc2fb160620744f64b0385f621646b5800515262c0c3ff86690cb6173440d87a1098e2f52581c859000a386c3ba8d4d1606137c5ea4a5b8b963532526c5c70cd120be002800b102a0014409882f000a37c2417cd6b000a012415a87ff10b20ac43ba85cf0cd2201c54e819f0b6a0bee00288590bde1eca005c859009235ac002800b10260ad415887ff0eea173c0e1c669100e2a8c58e400b813e216413080dd009235ac00d8015000a0d8c00582fb10ba1e0c5518a030f2e201c4178775059a08ec41b8a5110aa1e8427283ed08ae2d2c004400b813e21646b5800b033e293404f81c308d129461d08a511bb5070e6b5809f10b2002c0cf8a5b0f2e1d341b1804904c203740db82cd000a0e843d082670f06280c5a0850516c613943358855172205dc40580e90d1e1a2c17385e706e2070c2da4b63813e21646b5800b033e0d8c024826101ba06dc166800507421e8413387831406006c00a83ed1696217c22b8855198e37d44054b4b90b200142e58d1f0f652b7e00d80151b1920d637b8d1a801735ac41e882f100e203c54c800a905f001402482b90ffe06cc6b588590cd2196c2e385cd1036196442f87a1077628fc435400b813e216441a801b002a002c0028aa304ce326c0cc8adf07460e841cd89fb0f4220bc395881b00620eec07483e902ee133442a482f906a20bc0058b5113f627e439580c11b85217617d81a104d51f7e174883f002e0064224c2e704f501c606c828e809b0c1c04d826a8093013400287df009221ac1a682891c521ffc716880714ea01c435786b102c635ea038c859000a1bc437980090bee1122024c0050092386c6d040498fbe2164038804d1ad6012c00287751696002432c88630aea1e4c446877106822af414381b504b60124382885d19d52d2e038804d000a36846ee885d89a6388a3efc04d000a202c2bf886b14c636822bfc34d0fba15fc0b182888aff0d343ee86e7050e1abc1168e2684e7215442c80050aea1e4c1d08e1b0eea067c13987e90fd6295c3c384650a0a142440586f91bfe1a3a139cddb10b103be42c80050aea1e4c4238d370e0a1e44468884b0742027c52880050aea1e4c38288d1109621646ed8e1e80e3211c026807110c628e4002804d14c6202c2ba879310b2386c3ba8d6b001222343b88abd0682012c14381b504b601243828855033e2e4441940498092001433a838d02aa382a038c04d1c2e36fc42380ef1ad621642e68669101a2a044038a9d009a067c2da8859033e211c2e680050bce21742f7880b0dfa38541448287035606d40e3823308520e340aa807081df2164002800901de205413985f71be10e5e1cb85b684e7001442c85cd1ad619a44038a9d0aea2aac3c940ef9ad621642e68669100e2a740268b3f10b200142fb880b1b822d2c3c9404d802e006402688470afe1f7a026c845000a03bc3ff8273001236543ba8d6b10b2171c334880d146a20443938da910d6368c00280090482006c00a804d07760f9c1f48439099a13546a7885508ba1e443068d03084e213e19a86b484e709cc4208845000a15d43c982e901de1ffc42c8bb3109635ac2bf87a116c634d47168289050e201c5518c4304ca20f404f81af109e20e269ac00501de1ffc6be8db096c7) (ReplayFast.packedGroup 6 0x204022804716622d92039c0430106020403e80470a8217242e588c5116a2e7c27584df119a22c446483af07ce01cc2e0809f03b20b0c45c4541964e233452588b90c5a010c1e38715008a011c46e8609184e065c1738b5d0a82280c40f871d15c92c9e52588b90c5a010c1e38715008a011c26984c9099e231446488d511ba182461385410bd2065c5018b4d05ce207c593871d11da2b965bb88e89497010c525854191ba025c2a04a4b80860f1c0238a4b0d06232457288c509a613ac46688b1013e01ca572c047078e010c525868311921fa452b862d093601141d08ae51162135c27488cd11aa119428488e916ba18245bb4ae5808e0f1c0218a4b0d0623241d087e914ae126c5af4a4b984e010a3cfc4eb09be02f2021c3c70106020403e806100be011403180470f3e232423a8479012a010c47088d907562e0443388dd015a0fac1488cd31842170445e81d5116a172c68f819f15c9010e46c866d0e02235437488ed0dea23a438183c70f3e232423c867305222e045db88e911821c54030805f008a010c031808f014e02b44588cd3066605dc17f89ed149633d6701836a8f3f19b4041807d008e118446c83af19ea238437a870107da23a446a88c50a1212c41d088e911b21c5446e879f0f7d33d646c866d0e2a33d469a88c50b920e842d98a03103e237469b88d5169a2c9c47686e111d2353e284871e9a6f19b446c8cf51a6a231446e85c9074216cc501881f0e2a1bdc38286eb11d223044768d4b142a22d452388b89a6b011c2308d19875e020c03e83ec9a2f172459e4cf591b217a446e4ceb89f62f425e4c1170a012d3622283a10c6a351c2d947df9406207c33c47158d6e1f7c474871511ca0f1c3458045008e18243ef88e90e2a23945a68bc911d92d363ef88e90e2a239435b83c7008e1a543368c270d0623245ae8b35119929de0228219184229da341c4df0d051c5659787df11d2018402f806316b2238436c88d516fe1c545e847df96fe2d3447686770d6e018402f8063160e238436987de879723342ad83ca8fbf1f7c46a4b4d8d6e1ae435e88e511aa0ecc267865d119922f6022806103d62dfc5c082e7008e22f4474868f0d22182437a86e3169922f6173806100be018c17a88bd05c6045c5e84cc585fe2d1265cc0b108f132be12b864e964317440cf8b21188532b615c866e994b0c5416e4c9b8bd21772189c3110626015264cc2c3058a00d2600c6d518012cf62f48b3c9867159c08984fc9847132423a4bf5882e051402a4bef8da6223242cc61f0ab210da299cbe50a66216442283170d192f96347868b063221125eac45709b2168a094cc750b0a161c21d812913f92ece1a886b0974f1b9c5c8c62917070d3c3574b638dda29fa5a5cb1b12da1b144ee4b1b8d721b444b74b119ada13f2580c49d01422a6c56c846695bf22c40038790953705d42858586951f050405a4a77810201f40ea47158dca1c5252ec2e70d2108fe11f89fc800b00146ad4a27800a289a509c0051ab927fe0028d1893ef00145fa4321800a0c824fac005195923460028c9890d700146574719800a1c62033c00500cd218e0028c2280cb00140324027800a009a034c00500d100a6002802880570014015485f800a30ca29bc0050a6d21660028bee90ab00145f2484b800a2c6a423c005162121160028a9a9083001453b483f800a297241ec005160120e600289fe905f00145094055800a0152018c09f02ee21740748cb90e5600c2404c56517a11f7e5e88715810601fc38a46ab828a04e41704683875611f22cdc52d0aff1bec34545758d5612620cec31f027e1a3a0ccc13f0319046e09c811a832f09dc13d82c3034905fe2a48584818f1b94345404b87460e6c4fa4019833a065c4fb401785620d045fe40158332099a005c34d14f500160638d6f002a002c35b80050032215400b87ff1b4e1b7442f8daf1025005e00c8855002e002c35b804b1c361e2c42286df10be18743578d7d06ba096457a4019802e002c35b80191a36218a00cc01500161adc0028da702fe217c40987dd069a006200bc015000a374442380c7000a005c6d2417f801600546d3885f0d6e1b1436e886b10aa28346be8e2f003336ac357401780161adc00b8c491071005e0028b830f26216400c809f1c3629443ba401580160014405817f108a1b4436b886310aa005426d84e5109615d44234015800a002c405817f108a1b5c42a8017002a211c2ba8ddf102915d6002800b101605fc42286d110c615d415c8775055e1e4c15d87910032216400dc09f14a100560058005101605fc42286d710aa1b5442f801b002a36b22bac00b000a202c0bf88450dae215436888630aea1e4c2bf8295052620e441e84e90fbd15fe002800b101605fc42286d110c615d43c986b70dae215435f886b05fe36cc341884a84e713946ee417f800a031c6d2800b01df1adc3c540c780161adc002881b018e21542bf885f02fe202c36786d70d7a218c409886b056a0d340778d9d0d5d05fe002881b018e21540058273108a1b2c0bf886a84e7001440d857f10be031c42a800b04e61ffc361886b0fba15bc6ce8d8e84e700146e08793103615fc42f80c70032002c35b8de7056a212c5338ca51b3e211c13982990ee915fe06388550016001436c86d30dbe1b1c431880b102621ac15a857e818f)))) (q (q (q (ReplayFast.packedGroup 6 0x212e021884a908f010c423484580862112420c043108120fe021883e907b010c41e4839808620e21d2c043074920be021882e806b010c01a4037808600da50cc04314310156021805482370b8c16e815d023537ee30f8df9877217126fbc04311a2001c01585c49be3010c292852100a937ae09e8d60944f0ab40588a269bd308246104de78086284c3468ddf841609ea5e1c0430ad215ac5e14dd58d5e3364147431380860c4a513c0431ac209e451382091ba30514197427d841a082c13e4dcf981a380c02f4dcb8a1221ba581c04307ce0f8c27580348c83190458143cb8d7a0f2a6e1c503148613ec6e0c13902b536fe6df86cd0d9e26e26dfc9bb0da6274a6d9c6cd0da225a2608c165182136c6021852b0a5e01526d7ca33055e023443e4dad8a4214023b8c043000e1dc26d5cb4b13b136a64a186c512a9369e1638ddc99c3058c6704da581ae0a3a6adc6290d69056e0ad8d5a90b30ef422888589b4705940ae84fc876f0edc2484da186be0d746694d9f846607626cec6230d59035606a80649b2b127c3f24d8f822601926c6c0d50226024a6c0c4cf09211d56369850910de207c3f98a1f143a28d440e87130bde1efc5c786350c6e0e6c21e82130ea935f632e89409af710241fa4d6f929e067c4874d6d8a0613ec09c81189ad7013c2a14d6592a617dc4a74d5d813e2c1a6adc0910231355e0218007004d334666889a69a9734dc28184fb0272103c2a14d378846101422e4d35865a140c27d81390826150a68fc4b51b0134660d78286993b027c14a8c9c866705041994d1598862a9c6394d0b8086001c4054ceb87d20fac20683ae99d315a44cb4c8d833e323266cc22d11a1335e06c849291a3010c4684cd5808615bc0038029198f009c147472f99a21cba2c1c6d30b05006614c801898ff17a463f4c35854230d23f1c4c10fc52d362f98d648a7b010c09a80548a7314e4028853c916b17245a645838b9222d200cc5d10b050046008801899171b54704404b8022012a63fc6c91a9530d62608c3498731b2c6854c278d963352606c6d719b12f9e36b8cd68fc70a8c3f14547894a151a0e6c29303992f063658ce8976f12c464543b5894a0ed25cfc5d918712e0635f8ba08727131468a402f872600ba5bfc3e9084a0fb25bec043000e204a5a0c09116812dde0d9892296eb0aec15b89170cb6248a5b5c0a701252abe0218aae96cb27745afc65d13452d7639a87c496b30aec6784b49861e1a3a59dc50919192cd62848be696671bb45344b3189ae23b2597c02d053e073a596c357050d2ca62eb8c7e964f1af433c4b0785ea2d12572c68519052b8617a867a9417138c5054acd812a2a640744a7789c62f1a525c6ed18b5282e165867291db0b1433948e9859619ba472c5d11b0d238618a869091bb138423c48d985fe23566a688cd903a19ea464c1b30515231604884fc848b0dac1b889fb042e1de412248c1868e1aba45ec2af10f922d61d085090f7d22c61a68b148e63130436c8a4c8e570b043394715896207da1e5c5090cf10ece335828886cf1744016829f02ee0904222858b0fae1f643b487a9146a073c61585b116f10c062718672847f27ec395800c84730a54663414f8bde1c742da82e7032a09d2041c731048902066068bca80ff14441ce846480fb08e411f4073813e09aa031c5d700c300b414f8ae080bf0bbc33d404786020da2022c2991aad010e02188e5008a23a402f804707661b945974047829e232446c8063118a0e8402188e5008e0ebc02f8acd008a23a45bf871511aa12cc03088e100e619a44038a9d0b66179c2388b2e80e7017c5c0804311ca01cc4608b750546032445840738086239402288e916fa2cba030c04311ca053c46484b311b2018c4628061008e0ebc02f8acd11ba011447487150bd22cfc22287e914062a743ed880d0ff2162c33480730cb20a444608b2d11d901ce1b38b7880c7017c023814f1a310186023806307ea2dfc039405f80be010c4728b33008a23a402188e50902196447686e50795017e613814f1192236402188e500fe01f4030805f00c6020c4588a0b010203ec32d88cd056e0ab456a88b519a6231445e8722810302045c04a0b970201fc03e8291019203ea041c047029e0ebc021808300fa03742778b6b09e922e613c808d10a91ede0b685868d071b94347414f96fe1a0c23c8047029e0eac02188e50cb623345c0808d0e791a0e023814f0756010c5a488e4829f2dfc23e88d9029e11d215ec11705c5025e2f785b4808b010c4728b330d0601145e04081808623940658b32808b19dc02288d90936010c472871511ba309c04b85ef0b6a280c406881f0cd21c7414882e7117a282a022c8d900862394041808100fa011402385c70b9a173c47088c5116a2d643db8b070ca216fc2de81d903aa0f9c61083af057a13643854683808623943418b2e8f6f0114023860a888f1edc223468380c2017c03188090d051efe2fb87df0b651a0e4668b3b0087010c46c45418a120f1e2f587be80e7018402f854519d5010e45c807311c2010c24d83c7010601f40238c27012e2d642a0868311da16f446483af07ce23145ae83a1119a133c46a8b3516e6142447448b98086011c52584df075622e2525c047075e22e603988e10086020403e85410b7e16f459488b514ee19ac0ec45418106) (ReplayFast.packedGroup 6 0x4dc3474717836a1adc1448abd02ba21ac71b811d13fe04e409b89bf0d9e11de34789dc825b197c4b782cd0dba0a2414589bf02ba06d44ff8e36824b196432d8e35024a242c4d2812d0a8a1c5c1d883bd0912123c1dd8ab51306249c2ec802d054a2b3472a896f08ee26fc2a88659136511de26186dd02ee1f8c5da8505101a203c3d58a99079a03a41ca809508c611dc4ca4acd891e2ad449382a50776260c01685d90986122442f828f14ca06d44ff896f13ea26fc36e817702be2ed40498acd101d1c5e32c81250cb6269409687170fea36940da8e4d1c66001a726c563136538ce2b389b28e2f1964092865b134a04b40b28717050a06d471947178cb2049409685c50877059421a822f0547001c3fa412d8cb238d4092890b1c9a196c4d28e5d077a39544b782a30776260c26183b11ca60cd43fa80d7156a124c49385d9005a19a4406880f10221eac54c87db0e4e0f341e7839507f604b44ca83a1139108d60b88716825b00b445588eb10d2131405689bf08fa05dc681843b0a0a039c074858706d608ec11a8151025a27f272ec659024a196c4d28e5b0fe92dbe1ca8b6e9cb7035c24c4e538cb2049432d89a51ca6249c72ccc351569394e32c81250cb6269472481250cb2272432d89a51c9a394c33186610d6e38d448583bd1cb2265472d852d137e1b744b78e558696395272dc65b024a196435b89a51c9a394c4fb89b29cb3196432d89a50776260c01683b107420f343d38a9d14922cfc23285e71caf14143454e55955e0aa41a48d570515394e5a58e5186960d24727cdff1c91393632c81250cb626947228e49986a1262722cc351c8717041474d3d8c3e18846ab4ce992de1b6c4eb46b38caa19341038258824b04941af86b301b20a3c2b786b5158715bc06c85c309311d2630e86b48d6704941af865b0a2a0a3c13685bf0d69145606980268807187437886b284db15ac4cb41f585562ff2092ce350cb609b45618d3d066a0d5c1ae8ce91c8623ec42688cb1116257c4a48e4b156a0a8c20c86270abe245c3a48dbb13460bbc7228e4906d21e5c53a87411506017c0fa82d50806049438d87cf0a2a173c4cd45158afa19a425d85149c93189c1198241133e1bbc22886549c8b0bbc403881114ea1d043938a8300be07d4169836906d604ac201821302d627f2721cce91a7a0d74136855b1bfe1262600c241180137fe1de8007005533a669e835d06ae0cd41368ac31c6a196c7228e4311f6257c4cc82a3156a245c6ff899f1c9218743568ce91c97001c40d4e498546196c4a483350d4e1aa452f89a305de2f9c3cb899714ea1d0454182d50a0a041c5888df69c8734f41ae826d1c861a9c3548df7077a1262721c65b04da2b0c69e835d1c8a0cd471a8e43051629641488e490d5a189c30e8d41000e2df43ba8adf1bfe0022724cd3d06ba20262b688089c8b1adc7208e450d5a15b4723cd410dba2df2722c6270c3a350400386d90011390e55b8aae9c83257c36e89989a7b09b4147865b1a7a06d4468856d19d134f6136828f036a34f44684e37836a27d424c4dff898217545488e1484bb07640eb820304b934ce1558d1884db09b461ac0d7004d215642a80b7009e0692567c73510451cc6152802d159e19a2136c65b04da266c6ff89730b9e171c48b899f055606cc6fd8e3d1aad09b6136865b0e620d7469947319c6a196c47d8e4112be09b42a280db0122023471d80bf1c6e0aac48b8731134630d44cc8555132d30d62a287e30a0a14244cb89850ad2140460f847c8e6323ec151865f0d5e267437186e51336267c4488999186a1cc40bb8505100e203c54e8a9916de038c1ca846308fa2612720c26d0cb60aa471bce3d1a6733a46ab426d8cb638ec699826d12be0d3435a4d339a6637fe2e6899a84db196c1368d3392e634cc1dc8e171aad34ce71d86b5173f0a142e24425884a0efa136ce351c76036c046826d04f20a0435a426d8cb638d406d88fb1c761d241518bb5101e2a644068a81100e2a740468195173e09dc13689851452266a5cfc65f1a660a8c05f82ab0502245c3598b9f005a0904073899f02ee37fa136c65b1c6a036c4ce88fb1c761d241518bb5100e29d454e83c1011a197c1368e3713461ab434386e509e611e271bc14f133538d671a80271c6d38fe0ca82789c7b06d41ae82869c77189c3148d569c731c443564e37855a0a2c71a802895232a443344e35814a0324156828b036621f20c1c183023938ce43589b29c6303240134e2d86ae1ad209fc4170df238b41c5813f00aa080416e4e2d882e081c02a813905bd375e30d8dd6863b0acc55e431b863a0c6c02a4e2b86d22a9c1314e2785760ae401a4e2389921242341c52d0d05388626f8e1f857219ca70dc84b1c16386a70ec4df17d1386e346868b0a6a284a70cc1b31161385e1ae8d5a9c2b1b7c1208d029c1b1a3c3458e0b8c02284a704c03507c90c3631486ae86170c3418580549c030c6418b80549bff1bbc4cc45338df614ca6fec6af0d6208a421a80068197115c266849507d6032c01a4bf5814e2372021c04317e932660218c988a67010c2994be580862f92002c0430009284e0218a1293ff010c4ff49f7808627da5fbc04317ed0c86021832093eb010c4fa486b808621aa38cc0430e31001e02180068a6f010c29b4be380862f8a5d5c0431755)) (q (ReplayFast.packedGroup 6 0x1ad218ec65b063a257c25b808306ae2524174899d133617341d08669100e2a745248a75167a2cfc232871d133e179c282847113450e461af80cd05190c7670c80828427036471d419b83661184041865f02e301c40c180cb86ba37fc06581319cb615b400340cb836601c40c1835d1bfe009c42f828b09320adc2ad84f4817312ec25b88f680e30d7c03840838106196432d8c351349020e04181250cb2250405c896f052e032c32d89a5092a0eec4c181311546201c18e8669176a12f448589bf1c1e26ca0b4c2ff06d504c632d8659134a020c249849502620a3c0b2833505160eec1de8125128202e44b782970196197c6ff87f506a608840b889590e820ba45ad879704ca06541b5809502d2066c01b81d50599066e15b803901f905c619a800706a62564174826513ca0b52098c6590cb6269404184950776260c2498125128202e44b782970196197c0da81b313ea27fc49387f502ca057c4df85d9010a0a2404984bd0cd20b3404a8807014e292455181311329020e09286590172032c32d89a50336020c2e0849b128225bc14b83bb1306249c2ec8669100e2a8c246828f0386256462189c88107196432d89a503360eec4c1848d093604944a080b912de0a5c06588eb10d206dc0d988c9051e0adc19a890b03862564174839106d2339c1b589bf02e213144ca809f04ca1df43c28aa30e52295c40382d308d219a40f98213073a174c0414391852e19643cc8a930cd20c762e689c883870ef45f1835306aa37da0cdc6590cb6269461a849b024a19644a080b912de0a5c065865b134a12644e4819b1306135439e890b132a0c744938c370385066e32c89c90cb6269424c849b0336249c18ec1b30b8a10ec147419b824a19644a080b912de0a5c06585cd0cd2201c54e865b134a197c0db819f033628a40d5899515de0b34145419b824a19644a0819f0536196c4d286690e62201c4858a9d01a22bbc51489948173049432c8941063a06cc493829b0356032c05c819b0cb626942df89d10fea272461b80d7033e125424d8669100e203454e8a810b6a025c0e385e713ba08cc37e864e863b02e432c865b134a0c741c882a30692198466343918336187c2e2431d81b20d2c147419b8cb2196c4d2812d1c89060e1478da5004d04b61a583491bfd02e632c865b134a02e409680d70cc232140c18dff0696390a0c1c1250cb22504493829b13ae196c4d280d70e7a260c2e98461019623ac4348e5b15de12542a2890b093613145da802d137e201c406880f088a2a8c3d587db07a2162c2c2839502e614141ff81830f4a099a0c1c19b033e0e4205cc65913ae265405c812d0196196409289410cb6269404280d7190a249c14d85d50306242c04f84bb0cd2201c5248aa30261060e06b8c850cc2024c56a82b3063a2bdc01c871701f621ac0c14131915623ac09840b98cb226544eb80cb115623ac09289410cb6269404a80b9137e12cc096808501ae3214493829b0baa19a44038a49154604c6233846904ce0994098804b1391047606888c88173196432d89a5024a047456680b8823b302433280bd028626cc2a884fc8197196432d89a5024a1adc08e84770196275c36c86db137e25bc22d80d70cca321405e804f02760504330825b07160d2c0038dff0ab2396a330c1b50692369222dc0b90176034456a84d1031201440a184930b5a156422d40cb88ee047433186b70cb2196c4d281250cc227745a586cf137e032c05c80bb15aa0acc0c48b9302820e3c12b80388197025406b8c8518520eec0654c8585622322614c983132a25044938a51139121de1a082de8ccb035c43b46618cb211dc4ca811d012a199433181251282196c4d286610a0a050c23380bb017a1f1406b878704ce27240cf8927056e2322330c65908ee265408e80950cca198435b81251282196c4d28c29124e321434982e70282099405e878315aa280c4c18ddb139130a632c8477023a1adc32d89a5024a06cc38b82b7017a05043474477823a025433286610d6e049432c89410cb6269423b896f16961b6c36e89d7137e1314296853308ea25641ca82e904ca1e0c5018de10d26179c6144de197561a2a23bc65908ee26fc36c86cf13ae21044ee4c858bce37844e44acd81a221de56a82b31726232401c44778cb619644d2847703660ac438bc28b01ae1fd223bc1250cb619644d286b7023a333c26280950cca19844a0892708ee2774296868b08ea105443b4477939230b46f0411d8cb2196c4d2811d124e11dc38b8acd13ba1b3c36689bf13ae131412b8b19190a00dc667cc350e792b3638b8393137e1b6442089d68e2f25bc5a586dd072626fa23bc659023a249c0d98665024a250432d89a5132a1fd406b80931b4a23240838335056e0ac4485896f1696027c36d86dd13ae26fc299895905d2333a08ec6590cb6269461a811c86e71b344eb41858bd22c8a08ec659023a1fd2096c6590fe904760db86590cb62694049812d15aa00e41b9896f0dba26fc2688e0f0926125407e815f1bfe06140da811d06a636921b9c2b30e2e0a2a096c1b70d6e196432d89a5024a04b45668da5051605741a083730692001c6ff8e5b0ab2158c4df811d0d9e04e423b4acd8cb2196c4d28acd1c6e044c4d94acd836a1adc0af89ff000e26fc21384350db21b3c4eb89dd159a21143264acd8272) (ReplayFast.packedGroup 6 0x1b0c4de47d184ce36aa3d2c6bd13751e4e16182748ee327744d1854913791996332899a8e63275c4cf854913711c5e38b89d70d7a26e238bc6bb0e2d1c864df8995093a269238bc6d3137d1b364eb86bf12d119a633489a48a8315044e94669937e2cd44ca4541939a26442a089ba8ccf26842a489ba8ccb15244da46638a1226d2330c6d50da6258a2ecc5d90cc223e425489888cc3127425188fe8bb326644c284b511f517566df89d513b21b644de45ad801627622bac00b1279156e00587fe89ab0144029833082a305b42c3815101cd12f620684130b59129e1a4838c883f0c94301868c863b2c4460f850084db002c4ed4267963625ac35f89da84270eec2e241d1865a0f9a06fc56f01bd04963718e1a81bf15b4468408387421c82005c65b0106084c06f861d169e257c32d8125042624c400589171336067c2e7899d04ce020c06f861d063a0a6c0e888d90b6a268c3f586e30f0e1abc6218357129107462f385ef13461b8c0e886af05ce0cd41ae835f1c56392c11984270ca5099e04180df0c3a196c109831d0016245c09289310d5a297c37889a312be26744cd85cf0bde236206fc65b0106084c18e800b122e0494498829b133e09b406f86b51c5a0cd41a6894912be0ba41208e2b033e266a06fc2130cb6267c06f899b0bd226720a5c0c90599037e32d82130016245c4cf85d501060c7409289310536052c4d180df0cd2201c54e84a6829712f440e865b0426020c18e81251262052c20f40df8cb6049410989310016245c24d80df0cbe277c4cd819f0536267c2ea85b50fd61e1c133809519ba265a25ec65b0016084c48b899f0baa04944988713094f2aac4cd441f95c219ec4a482e7132e30442b48e4a829719dc06f826d0cb6002c1098917133e1754041831d024a24c414d865f00de01ac0da835d0ae61abc388814b0cd2201c53a8ae10cf625241738b2d15760a3c159811701b5052e25382b31c79037e136865b0016084c48b899f0baa020c18e812512620a6c44588cb0afa12dc25e855f1c9608441ae86af0dca1bcc4d1895f05fe090426a89ed19162d1440e881f10462a4c51a87270cd220641b48371083e049c06f814b02f513562f5899c897b38b46dd8949134622344cd44b786be158435a426d8cb6002c1098917133e17540928931010618343138629133a392c1af826d0d6212dc37286f31346257c2f58c8a896f084c32d899f04da020c31486271c96051c4ce860d0016245c2ea831d024a24c414d888b119621344cc84b70fba268c2f584bd0cd22bdc25344bd900e203453a8a350fa2341c65044b78106196c109899f133a18340058917063a0494498895f1336125e69085e91a9109b6041865b042618a4313826d1c9507fe0af82e5182207fc0f5448d83ba0b9218ec6b7063a189c314861d1c96267c1af86d90d6215844cc431d8d6e1abc356835d069a0d7c720855f1c95084e0058083024a084c2b6831d0d52335423bc1b50305116e00381b51b490c76109856d0ade0c7406b800706ba3752224c35d1bed0c7610985650ec1084e22482130d5a187418e44499cb611241ae835f1bfd112672d86b50b863692109c4490d6a084c015849888930d741af86a7076f01a46fb431d863a2adc57986b10d5a311419a835706ba0d7c6d0821314321dc40038b7d092e1dd40048c7309361754548431d8d6e2adc57986b10d5a0d741af861d000e0c721cec2f515c21ce416a439181a20acc146429d8c4a1122071c09504ca2ac4071429785ea303a122c4c7076d066e0d7828e82e311ec45480b4826306bc14640cb856e0e42005c65b0196020c0988171130a002c0d981b71162257c14b899d1036266c21d819b06ba392c12283d112e6173433484c311f60adc06488c8848b04c404180cb02e2196c0d988b112be06dc0058985133a206c4cd819b06ae25241748335052e201c4088aa30e821c9c131826505aa0da40ca8095020e08cc049828103a5066e041843b052e196c32f828f0192023471d88fb0d6a1abc2a2819b13461b9437188911332267c2e38a4d0fc6201c2828a9d16de11f20cdc2970cb6232c42682ff0e3a17bc40e882110462d14389878115261f6c393809b04c606840cd86670b8e267c377899902ee0ff4122419b8cd216cc24d8b8682e306cc038818306ba37fc2e2835d1bfe066a098c1250106196c49881b300e2060c3c9835d1bfe04c2065c083024a196c32f8461019624c41ce81b302e1032e041865b01960a4414b829d08b638644af445b8366386447a80d1051504c672d856f0261032e041865b0366032c1ce83d108b618a4725835f051e020c32d80cb073a06cc1e8845b0c521454725445b810606cc06583d10cb60e7400581b7103626744cd843b1c960d7471e8b15051e1abc5ba895f017e23ec04f845b13321bbc372899f134617ac662445b8976327411c8a991346203c3718a4d133d10ee1af80d3051d0f463138df8873b06cc1dd85c50306066e109857481971184041865b03361adc00580cb0d5e06cc109828e8197197c065431d96fa1b6c00440cb86be032a005c6b700160d741a6835f1c822a24725400b8d6e002c53c899e80171adc0d986cd0db61b644d1895f13321f7400586af0ac238ea0cdc1b30106066c1af8515051d066e0cd865b12e606cc041831d051e38ec2e283bf0862))) (q (q (ReplayFast.packedGroup 6 0x148c425868b108a2eac09b8f19863a11f2576c33506762bb44b54d3f92e615244bb4b4d80f601dc2c64aed907e0ac45764753969a1d4c69f4f178a1a17f433c4f1592720bd44a845ff8bfe0bdc33d4f1380d20fd2788c9451506256a787c8150a122012786c29f184d3c2e08a8d511de53c261aa83531dc53c1e03b807906dd1dd600387749e0b284c34840478476011a770c4d91dc13c0e0fe81a487470e8c2fe85b2829f2a7453a814e9e0311f42708cda97ab14645ea44c3833e025a05cc0b911f2130c4b84eff9caa0a2277ec0ad08f930061778c0093c313844f048918936277c4f088909df73bcc6f88cfc9dd302cc7744ef985ea0b4a77bc29b054a23c277acdf116213bce6f884fc9de33bb44c04eef87ea2f22776c9710a1225da775c5691b390c5e18b88389dd337c423e4ee78a0a0fbc27d4ee5822e28146a882df0a0637c471d81450812150a771c0070ffd12ae0038e4b09561e8271dc51b1c753b8628c84749dbf11d423e80b109e53b766a88df08eef1cec3bb82469ad7014c6b54edb9bda0b7a76cc2c110f93b5e4b582ff12793b562a489849d83262422289709d6335240fe8ec0963724744bc8eb11369012649089d51386254c49d8905033e0a6402443218df20c82360c6c116353b4e36c8968941f0c5c5074ed19a9a207250cc06514313b2e765893e9d8b22a476289d49d9f0b0413a4ecd886a18aa765c981132624944e389bd00322422762c9cf1302264c4e38ec513793ad675a89b69d930b7410e83869c8336fc4ee89bf0dae25ba674c2cd05111b1636289db13a61b244b546c59c8233a2361c6c313b625ac36589ba8d873b2436286c312c53b264df86dd12dd3b1e2f48ec58c1e22d2761c92f033e2452760c31305b93afe0d782309d7b1b4c0044bdb8dd22f6a75dc3730aaa1752733ce67124913c638384f09d3f3a7c4c74eb985fe303a75bc9650bde259a75ac50913193ace08a855709fd3ac659489c09d5f246c4b18ead98fe26da612c06f18493aae73d84789d5333fc73d4ea7836a0a1a752ce7b063a307c751c06d0fc531a63a985b296e712745b94a918cc22a42596cc6912e62cb44c24ea19d16268a74fc9d50a1226e26dbc6eb1b6d3a7633e8df912b224a45c089429d3719f46fc894d12522f744a14e8f9bf23a3c4944be18cfa19e45f085eb12a62a0c4b440eb850e03ac1474e99928a0cec4ad4e9791a2355c1464e958bd618da749c957129a14244a346678cce276a614c95913ba25bc614805e9d230aac13a4cd999b20a32637c4fd0a0215a460f44af91f22454637895c894312844d089910946241a250c4a1130a12bc47c4e8f85fe250a746c6cf1a153a2e4cc8509130928662b48a189d1302340134e878bee2b82742c6b51d0213ea741c55109213a062178c1e9cff0bd416b4e7d892a023442f414b851e0a1c0a580269cf713ec73a85009cf319744ce4e77863a337473ac15f0fc539ce0da828e9ce326ec48384b5132139be4aa89c5139a25fc49189d912d624f42f78b209cdb13145504e6b99fe0eac20984fa9cd3255c19d896c9ccf067c49f4e658a462c2a731c007023139866f0867d10de2f826f6c3531bd936ae0b28daa8da31b444de89d90dba25b2368c6d112d61b5c4dd46d18d9e1b444b14e5f8cba2522707cdf91c1d39763768aa49ca725545de893c9c9b393472989b90d92258a729c6c70d9625a2726c9bf13ae1b7c4b74e4593a61b1c4dd4e418d8a1b044b44e3b8a3e015244ac8951aca19e250cc0670ab51b363668a18912b2ef444a893a894312ec25088fa9c7326ec4e986df12d538ce4c789890dbe257270dce1b1b6736cc4e986d512d5386e4b689d90db6275270cc2ad04f1383e5de873905a537e617a82ef125537864a78a8312c937563868aa89b7f36fc4de86cb12d936fe35f86bd12c536ee0058bc29b5701b40ae8c1f0a0528f637c8a3c9b43095455d4d49862609ea683c81b0cba1fd2639ca0518e5331e003842d17910a5e4aa89cd13b2274c14b893c998b19f4284898d181e263a65ec95913ba25046148ae086e70dcc4ee89d90d822752650ccbd128131ce60484fa873b0e744e685eb13a5311616a8954815702b4055832b041e0152366c6cd13ca1b544b74c379306127c4d24c2993a217ac4eb40fd81fa0a040824c11854619747254c0980d2307a5f1c00b12aa25ac4dd890705aa086c6134bb59ade24a254fca9f18552e1e27f87e308f12dd6154887c96df37fc6ab849496b7124c24880d700552d3e4aa8b0712792d2e2c985950ca50e760058955073a24f2330c66112d21b5c4dc4b3f834e083a59ec85f10c52cd60038008965b12c44cc455b800e156a58dc6c313712c564eb89bf0db2276a577c56909f52b364e48995130627744eb8583137d2aee37e86529527002c54989da86e70dcc4ed86bb13a51f8e04787e2952719744d04a9193aa25b436f89bc8a83277c2ea854113b12a2638b89dd13aa1b1c4de4a4d915a19ea197c05100a60cba50cc9dd13aa1b244b643738d720dca4ffc489077d22a645688a9138d279635d86cc9153273c2f489d490231c9c70a47e3826a04623d2c7a513b61f8c4ee413b93b2196c4d141038202040c09d80ba901f254c4b4893b137232d4482480d869a38e2403c2a904e91f8e36789be8cc7198c4c547a58fc61e944ec47e38d72) (ReplayFast.packedGroup 6 0x346615c8d1886f311442a9865504aa0de471d85a89aff154c2ab8b488b431c042d08d93006d2dc66bf89c896932b7c3ba8f571f563ec400d8cd28b2f09640fd820505b910461058c20843f1c145388341056a165c1c68287043e3a5a18cc2b906ca2abc14443178dee14745b8831716920c647008411142216a42d18eb309d2062a7f9c3470d613fc604f826893fb216c44d88db13f9215e42b889711ae27f27f7c02b004e12627f6c2c7147104fe37c813f16913f3e06882bb1f9e31c27f5c24f035e0762113c22705c5088e32b864d044609627f4c6f5062e2f9429488449fcf17bc49c4fe581b2355a7f1c67d0cf63ca42f786629fc3242464e893e9fbf1bd46564fdd9fba25c425a88f69fbb12c425f88f89fb70b2c7b743e987d60fa4206845c9fb325344c4896311fe24d41748b2a9faf309c4784e999d3225125dbc9b5137225dc68b89b686730ba425887990fae0ce41b48bb7153601f27eaca33155e2a127b6c9951eda26fa6bdc5031af613f27e9c4b5006134661a98d189fa317a45fd4f9992d23e644b24ab1956232727e7caaf05153f360138fcb80520a2a7e4c927191a242a7e3c66d059213b27e2c2c919e13f0e78181a504120af279ac56b1e693f065ac85d896d323446ab8b689f7f35440f54fbd8cba242a7ddc56b06b61ac27d6c9890dbe221c4638849165a25c476089e300fa05bc2a5858a9c17143c286807c80631a143a7878100610c5e34583170d1935f66be893088e31bc42388eeb17863d347d644718de21ac47758f4c883f1b8c20f88391c1611c27dcccad05721aa468c8e96999305dc6644131856e04c26d3c2c70ce9168616385a11b4d3ede4b78b2b12152ba6380845715d13ed64b28b2b12012f7e32a8bdf0c9d377616484eb1bb93ece15a834d1d2d3ec600388149f5f1ba47d6c6250d5d3eae00387a09f233e444d24fa985d22cac62188ee9f4b1bd44744f3b89d62fa275cc4430b15142e050850b08cd383e1308e0e86cf12fc1b34cef8daa3ae2344c5230d11302e1ae847683ff05940ff413f827e302a62cc6c919dd214e35f82fa88431bec20f88531c1900c614a8030829b10840a6412998b204a2676c6d319d9168638385a0993f0a5464f4c298d9a30a26e7c6bd1b9d0d9e36f83669e0312747d24ec98a463c023bbc0790eed39de1a18ec88d1339dc6e241ff80d607fa0c2c5cb030904fe344813e96531b1c5944de780a6379a66ac56d19a92c062858b009d63014c7584ea588e63a9200dc4b90035327625a8c9c9b8715946e1486b836a21aa769c5611e7536863018da0998f1314741437d998e28120cec37d033927d60da89f49b8b148c23a46db8db63b4a578c2a915e1279634a89e493ff10c44ff43f787ee3712021c20d00853e9e03b807906e13e96050850b19653e8e2a5816f0b0d3e861af877e9d333a644bb895b125a32d447b4f9f92ee256c4968bc111ed3e767cd8691026e0ca27cdc40b0c113e664b189671f2a256a7b8c33b101d3dbe26b86729e73147479c8b710d1608347b78f7106511f0e3e189409f2f270c49d890512fa00644904f6d9eda27227cac5e911693e4e32b842908b13e464af86cb13313dde7bb893a9eeb3dd44984f8f93121af44ca4f8d9506380c6064f7d932a25bc4a08f7d13b93e2e3828a689f132ef455f8d529b2713a46c94f8789d22b8a7c2c4e9178d3e0e1628cf09f030b2c6784c578e0a13a462b4de998d2017a2d0c25703b637a4610838f041616827bfc98b125e263c44689149ef7152c4f34f4192de3dec4a04135816e09dc13c832f1e8102de0478135016d3df64df8f7b8472242a7bcc417081e195a7bac949130a26644af8f7511f53dde49586df1269203e407898e9eeb1b7c65a4f739e92140a7b8c13709f93dbe5b8851d107e284427d4f6d9282260c493801912153dae4b2894f126e27244c589b512023da619d8cb4955b111404f8177155935fe4a089831afe249a79cc6f70a3a2dc43458a1308163ce2705ce0b0d1d040e6ab800702053d9e4ab899313ba26f4484896d127e3d967348cb48f8726544d287c312153d8e032806900ce1dfa7b0c51909b611d27afce8910f93d761d089829eb71b5402f4f5989ca36627abc0070f193d563768af2971306545c44c5f89d2317a562c3a104ee09d404a819515893d4e32e89169827304c40e4f5198d2372a4fbc3f309f51b7629189f68db71b6c36e89b89da73b4c4b14dc189f637042814f2181423c827a7c7ed0fed3d361a783511dc53cbe40684b71e5e1ad27a5c95d12562e5447a4f49885e0fd27a3c5231e553d165fc86909e870d7435a4f4184123cfe09b80549e033c0423a4f3d90721a1c748c1a31d213cee3798bb295cf02445738503081213f2704c4ef1c11203640686b49ae7001c6b9878c9e73105c27d4f378dc6212a79ac35b1dca0192799c4090a053cc627e847d02ba1f8a795cf2b09f93cbe1ae8ee29e5b13cc23d4f2b8fc611f276ec4f71db93ca675a89ce8eff398c3bf4f2786ba1aba788ce611d26198c75a85ef00be25746e589629bf337e433d4ee9809e3ba2778c9811de23c42792c9a31d42257c54189489e47258c541894c9e4302640254f1f8a461a3c3458315142610542058e7b08f93c765248c8289830b9c34944bb898212ec4c44f1b89c211d265cc4e11971089e11382de9097)) (q (ReplayFast.packedGroup 6 0x25b44b28c3d0f7d225602488a9112a24944e789c712ae24fc67dcc43148a348244ac895103a208c38987271df60bbc67d824106e235dc4808177136933ee48d891711de24340bb84a919f53bee4a78bb50b71117626f84750a42117471383ec8d4b02ac26f866d0dd638743528efb0c4e38b277dc3dd1dcb009401583e88d4b02ac26f866d0ad215ac35486a51bee019c08b8edd063a11d2055c0ab0aca289471183bd1dca056e6e083f51af601440ad4ee58aca388c1de84c907ba217a705c521075535260d885c497b32f646fb41fd9a920c440fe82e29b5b1ad40ae8d7a98331ba433741718c3a285a055ce0b015633fc0b88e6b0ad215ac1d580510a4236b47558e630cd63ce20b8ccff075639ac29085690ad62f2460c40ab855e0ae415d8bdb1ec23b94055866b19323ce40b885450ad6001c56f8b7d1a821dd47d58f5704523d520b8cf3919323bec3588053009e3e82055c1a71b8a11d423d81710a42336c04680ab0ad215ac0038f1386ba39ca055cbdb1af63dcc0378a1703de097c30280aa9dcb0abc15d83571dca19ac64c8fbb1e722da2772cdc508ea05c476e8ee49c170c047058cff0ce611b418e84fb168219bc35482889c170c0470580371e2615a42b5866f0d523a5e7538e969eab0d9c0044f3986ba0c32789cbdb1c2e19bc37086e90c0a399412f8f131e6b22047e64f1386563bec59fc1ef167d3bbe7898d6c9ccb06cc12e4e0b86ae0a2471e8b4105c934564b68925138e255c68a893e9bfb067c1748e2a9bdb0a4c4774db7800e00926bfc4450faa1fe42a3858b0b1a278c2a58e0a9aef172c3df4d13814e11ea476c4e311d9341e26f8a46800b00146e24cd98a463c7c3478005151e11f25edc6ed17b632662b48a8697b71bb45c888631496001c5ed4c1d953a11146894bdb90c61bb47aa834d056a15943578c1d19b1218e376856b1765215637b8f38900b215443e4029843e00a47dd86e11e6900a610f80290dd22f6c77582298c3a37da014c21f10c608a41ab8029022e201456982df0ad237f45b486e11c7a0abc3fa402990c6087c01485691833019c5b44863843e1bb41a38d77061a15a45b4481185863fe2402c21f0f42045c50280070a06189c1f98ab31cc91e861ac8d5a857b19e43f2882312ee256c489881111ed00a611487b30012204c402802b0052009440a806700d23d5c36f85c50c1a3e543d08ffb16160f9c207845c8453087c6db85550dd62a1c7fa421f857a087c08a816515b1087e1148c3b043e08a47f482bd10c6158c7e78791000e0d4c22d4791804e2014014881500ce204c4058791146608e466948638af230944318431084e10d408b837d0b8a0b946b581b304b237b418bc0430ca1087e11482bd0aa2154c380821f1f0a0c6454583171afe0efc3108b53836a17123fac40918323bba078c3bb09a633ac24a867301e200d2114c22906820ad47538fcd022e0b922dec8ff11ee3b1c481448f94222f22114c2bd16a608a42de8431005637dc2bc8117091e122411380930ce609bc0a08fcf017908a65a982bd045201bc2b18427086a01a42e2811706fa0b942828b0b036609fc7e1866f0e1a1a1c3fa4b53857a15442a98317077e08a61148aaf201a1712114c2291bee1714033822515a508a6766822915a6019a18bc2bd06f20c5c2a984e50cda19cc37b8b530b7a00ac6fb81171792089c64b83f507da32642044b5387d60f8c012832d17912b6603582e48d672b643f34593888a14fa2c7c9d7139217244c142e59f7e0b921bcc5930b3219b218bc58f16a50af615e831720061c0433684e509d21acc7f68a3b06f20f74033806516910de6034861f06f23b92359c7010cda133c33786b307ba341a359c701062e01bc034861f08a23b94359827f05020d92801d00307ba403e03380650c5718ac6fb5003857a0c5c03481171dca2814281842f0856171413f866f0b3e19ca7fecffd12753ffe32e89dc9ffb263c799c9c3120a248400d897c9d433ff44c74d81877a360260bcfb513152dc64be860f12f50d0e65489c8857b0d0c7f48b71022e28141ee85031ad601bc1f982bc96e33fbc68343dd822e0f74502440980a2305a1a1c34300de01a408b8a050a0610245b88e659ad60af62a181eb028a0af25b8c34300d2045c281842b085e34dc5028b0b0812141473288391c020af40fe8e5b0feb1714142827f0366024c13a86731606314c04a849b15f22dc462984670f8219746268a03133e24c448b8d21133915ee32e8ea086870d0c5448fff2006045c1eecf330af50d161ee81d48687399480687f51c9a0d141a18df68feb400c2938b0b08ba15ec012802b07ce1fd2806c22f0c5539967328fe91dca3fbc7328fe91dca341a732ce65027e3b947ff500b87722c0a7ffca891ffd402616381b1049a074a803c6f914fd401632e8972a00728147fd87f49ccb399403481171dca28146a88838a00326544c18941124e242c00d89c89ccb39347328ee51fff1fd469a8d4b005600941f34e659c9a3fdc7ff85271cca11742bd87f500562c0a7ffca0509f631cc3fa802b1a6e2c0a7cbcf9713713ff6307898c997732ec4df4ffb940a13ec639802b004a34dc1f34ff98ce60f740ec4ff785722ff23fac7b30fea002440288150f1a3b1c3d04f999f3225727fac35b06b22da218ccd191aae0c62759c7011b25) (q (ReplayFast.packedGroup 6 0x168c2d283eb0de604cc0c580f71a4504660878ee101d5043e0b6810f023205cc08c8ee90016043c0b680490ffe0e742918efc82e703ac1d481730092203474084fb0a4a0e720b9cea50a4605ca1cec049101a356c31385bf1af6056c147815d1cc50466087816d0092046400589cd13a6271449e839d052e20743898d211ab620345bb86271dc6056c6d5828e873b0124087800b12aa24f44dd81191d4a05b4075852309fa1b6c27d88dd020e25ac740890705d2213c10d41198092002c4e2893d139a274c08c8523021e0a5c40e87131a42248c40f87f3115205b46ad880d16ee183431385dd1dc60fbc1af8dc10d6229ec3884249885635ea08cc10f02da03ac02484fb09fa0fbc0838ec91152002c4e6893d13b225541ce82f5066a301c0f8405180a2019408c42119e3620ba087c16d0092002c4e689c5021e09242918c72821f012400589cd138a08440b6824901d62784087421182da012400589cd138a0844124c04913b2274c3d08b8b0c1a189c771811509fa140c28283ef0e3e286c50e421181d6148c27e8ec909f6083e7408e2c83e3177450d8a4c82db03ac024800b1786274c4e2820f02da0e540f885051be2148c4ec8d77124618a40d881a304921a242e241f182da325c07583a9041e01240058bc30bc63a940b98629198d05ce7828c330c1105b6107804900162f0c10889c51376274c4e688a310c215942a280eb1122278448383d50a0a37c429181f113b221bc41087db0b0a161c0b9816d08850f56107800b00923bf43ff420f8092002c4e689c513a617a45e180eb041e0e541ea85051be2148c4ec86791aee207449186290e2609240d885b90b8a0654344c3d703a90f56024800b139a083c64b831d0bc62554083893d138a274c5e1862907aa276414b86a5103a205c19a87130e520c346908e7f0e22248c0ee8db887ab01245e1862901d61a241ea8b528bc72f243ff420f8092002c4e2893d139a274c5e1820f0a0a148c4ec886f103a1c4c690892306ba089631486af16861c42107c0490016271449e89cd13a617a44dd8225041e0a5c40e87131a42248c0248bc300ce06c423e808d06ba0a3a107c049139a25542a280eb0d123734107849b09c2025473d896b120e0fbc174829502ee09943c1878515461fcc3ed87970bba162c3198370844b012400589cd044a01244e289d30bd22f0c1ac89d90bc601243ff45e395a62f2408b81dd07de0b7c2f182e70fe6207c38e422580922f0c1ac80eb1b8a373476484e10a02283c7cd8691151e2b4c0468225051d00be01787a307ed22562918f1f0d161a3c44a820d0c11331e1ae8d330d5e2dd43884c339e0a284c6ef43fb87fe0fec2c24a279a6e1402503cbed0d2122561d4840b1d921402417ccfd09f91376156828885b71374694421b927a311410d8c1a821f148c27d84fd021e0b6c7168357194a3a0466d8dcc8e330d5c7168d510c4a188c08a8b688dbb1bc47f942db85b620bc34846db8dce1b72224ce8d1a81094e12981db04161942170cbf91a49083e373871883df1b6c71c40eb81d615940f7861d1b5a03ac10781ef0c3a30141708521089211662b283bd1cb63bba170c1ef041e03ac30e8c050aca13ec67f8f30841f03ac2b284588227044c6bd41ef85c2148c02480eb041e07bc2828f0a85c30b84075856509f633fc7958c331fdd07be17080eb041e15946028dad1cd63cc47a3850503de37c2170c0eb041e1594170862707bb0f747f742e18aca1e840248a07171637dc29184f2841f15947368a61198e024401540eb912a03ac107851914c213ec67f8d8f1e55083e44a8e6b1dbe148c282820f0c1a187402482e08ba7174c4bc420f9dbe148c2908df10a0a012444a80eb03de36b41078bdb144e3bba107c8951b5a3b941074dad80da36b2772c6b506ba06cc6fb842b0b89083e44a86b501d601246e0850302ba1f8c46482b71e5907be35a86ad0092356c388837506f618140f7820f032a002c4bf89bb13a6271441989d89dbf225407584fb19fe3cc435a861d01d6225402484fb19fe3b7c7aa8efb0c1a3b947cec00b12fe274c7b9c5c913893d5627d8cff09fa297c36e86e71e8e3e74036805307e9164e2ea800b12fe26ec4e9859313b1289e51380ad1e593c2e30682e180160b826adc6291ab61ab41a787109df73cc435a4ee591521754005897f1376274c4ec8955127a111476ec2f517fd39be1df8b529c171bc45c84bdb801611c47374bd98c5206c41df85c4912b15a41df88950c522d4a3f3c7e70bd6341244ac0491b751a961ce89d881d703ac73580eb0092325c7058bc9143103ae075845889e7281403444598f4238b41ab86271e162da2170c8a90baa25fc4dd89d3138a27642e4859281d701242b4856b0aaa1a9430e8bd91bee1aa4170847d08ea13cc0da80ea862f27344e285ef13b10b866f8852109ee07a41258459062e0b82352c5550ad615a402486a516d218a479c81b50e2217144ff8dc48d4b1a94024855508fa11d427980a714311a961a38edc88bb002c4e940ab80162712024c0ab009215945c240498156219c024845d0c4e0f4413f86b488bb012405584df0cda38743758d7b08ba044c70b800688bb137c77240498156137c33686e11c3a1a943758bdb0ad2137c433866d0d6e117475284790a0a0e542a282911c422b2415d8049112a) (ReplayFast.packedGroup 6 0xc5c1d08f51139903f601885690232019c0e680fd036a0d740a540fd8c4a093c0d88d49035207541ed835d042203f432841a98c4a06a4610823104161aa432741cd80920d6408b829d0fea089a08cc565006215a45ec811906ba0a745ed41318016255208cc359036a052a07bc00b132100c62b58569009200c401480f7021e270c4a9896912763ee44908c430f023ce440e86e11e22275207bc5650ad200c40248119005215ac087813101ee08fc2a28fb9048a3f0431481b506ba3ce42e286e1076222a471e828f05220aec05f81eb039a121a122cc3d12c908fe4a78fb90b96243a07bc0f7128d04c65ec8af8823300c402480290ad615a408c896912a6043c4e1893b1f7224840cf8c430f063ce450186e1115216d208cc049006200a42b5856902322704087895112ce24e40988fb9123d04c612082e9033e0a4c4468e2b139e0cd4370830c823300c402485650ad215ac0148119021e04c2107c5e91a2e09040f6cd4716f104c609885d9057638f2098c6290a8a04c47dc81b506ba3ce42e286e1076222a471e828f05220aec05f81eb090e1f240e68a9d12562444690896483d724c44cd8917111a268a0e6c7c90f9a2a7453a8735033637e47f04131929a24a44a785e91f7235bc2da8a03103e372c4ab86e11e7104660248031005215ac2b4894701ee043e1578e3c81ef3ce437089931f7238f41488f7e806300c400589d3138a043c2e580f71245043e024800b132215944d0896b1376274c4e688e3114600c44ef856b0a8a27142f481b506ba3ce41438f131a661c4415680bf1682036c4918907010a02340bb836712fe04641d8810f090d046601a8565009213bc4ef854502321fa43ed85870b16141421c8c6f1c1104662da85b3032a0e5413d83e50d0e289a087c7c90f962a743eb8b8f0b6a16cc54d81ea81ef0d740fa4031809215944ef85450062002c4e689d3127a25544b5899105d227144d08629036a03dc3c1877d14061f1c69089230b8a0ec408780bf090d03de1ae88731656248c4838067019204c2018c62902320f04024856513be15141ac86af0e2203dc00589cd13a626ec49e89a112d627144c88b01006227bc0e6403193a627142f48049132225ac49e88e310c20d6431483c11246019c0d8811715a62f2411381dd104e06a41f782e7089a0d141488907006205dc3cc87d70fe2162c1b886330bc107362f488e310c234840cf829304821fa43f58a570ede1e1c62381cf1646073411f41eb873600420cdc9b7136a24d4690891a82db3b044c7413b8d1e0b8434541198aca15a43148e6e81fb08040f640f7907213dc50740eb976e2622024c0eb01ee01242aa86ef17a9012607b81190c3a03f407b8f3700920f8c3684133889211c208cc0f71e6e012407e86d10ad215ac23881190c4a112208cc56b0ad203dc79b80490da21adc23886af069e112207ec13b01fa046409980f70c3a148429280eb1e861ad41af877f033602b41e8824b02d9066e29285211ec504ee08c8df102661c6407b411981fa04cc08c813b1d4a13f40758cb909f6307c1228b41156a0f44742816d84fe21f209dc13309f6083c08cc0f70c3a04cc77d813309e613f408a86b506b237da07ec13301d603dc79b8119075203f451086f1027605b427d85030a4a37c412a8af51cc636ac358416d8de23a0460f844f15ea193412a860a82771b7407b40fd81ee18740cd804901ee3cdc099813b0a0a03f41e986b481fb046409d846d0a4a066c75280eb075204cc35a8dab031e0d7407e877f07ae0f8421b84f907a23bbc1428b6a827704640cd80f71e6e03ac024813309f613f460f8107048a05b474283350276002c0f589ba82db03ac08c819b1d4a237208cc13301ee05b40cd81190de20f8c31184030a4a14845d9877e880703dc27e840302ba3caa1f1c0f704931bc4356411382261dfa08cc13301ee1d240cd81190a0a092402480f71e6e0f4e19a800b137624f44aa89d912d6241c7298e0319cd092e0d983d0849303ac27081190a4214940cd816d026603dc124877f06be1d22124c44f07720f8a10dc2490a0507ae4b58ed70436241a0cdc13301ee1b7407b813303361c646f8419b82da04cc07b8f3709f6066c7a48053081207ac6a1419b826638b20b6c0f7026618947a14119823204ce07580f70bc615a42b580070266189464b816d07a60ea418e8bc91d56043402a824b03360f7a0b6c5e30ad215ac003813302da0f4e07b8df1049603ac312835d036a171411883d3040219421a2c1b1006607520b6c0f70ad215ac2f180070c4a16fc2b4856b0bc6001c0758133063a02440248bf50b4904ce07b85690ad6178c003862501d604cc77e80ad1be211ec0b6824b036a1a9451f413381ee15a42b585e3000e18942df80f70ad215ac2f180070d1237c4125862501d60124099835d0b4a38f40da8a3f1d120b34118847b03520d122d2c35d0b491a961ec86508d13178c2b4856b000e11f40468f128bc7012450c45bf8de22e0a2d2c10f19d111360e981a904610f561fa8500873b0a545834211849e3afa0cdc20d04162e920c5c5cf124105ce49285f7124105b60218dde826713846894119842203aa087c35d033503de075804901ee1adc44a8ebb0baa146426c84fb0b46113460f8ee081ef03ac08785190aaa136453084fb0232307c036844d0856)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ee7238ee2813b3dfc4a34031872a0f1a006c031001a01b46c78d7a801b012400680290176053408486a7013a07e46fb4109801a012401480bb00622a1c028409d829a04240068049017600c437486a7013a37dc1258d351a96402a04ec00d0176053437686a70dd20424018810d0a0a0272086c109001a1ba445486ed009200a40868993131e262c0b6897102ea172429f410d8092003405d810900621ba46a58029029a1bb43538225013a014421b806907e613e42a18143173e024a028c0071af601446b6409d8c0a012401484fd09f61f8c028806907e6043402a809d117a0cac12f8b3e80a3001c02883f4844b0124006802902121ba45968225006205343768335077e086c21587e309f637046b58dd1032e08fc15d82b904622404765899b1f1224da11fc5c1051508c659688a905760ae47fe82bd1d9508964a9894f12ae1f944a24175965a22a442488c7110e26244c28993131a25744c7898b12e22f8430885c9103e208453a87bf146a1f6c6bf839f02ea3eb20a6c00d009200a405d80310d621ad4374860d0c4e0e940a641098062003437086b106be0424024800d00622acc30686e1150e297c01480bb029b001c6db81d101ee35b2084c00d00621b843588ab306be0e92008c09f168d00360068109002205346e183f300da11620a6c00d077a0426005800d017600c4771814d180a2b0c21d87fe8023012400589911376003405d803106ae38b4358860d0022276428489cd0212188c21989d30e22290c6a785eb01a2207440f89070d0a1fcc2ef81dd1a860c24641893c80230d5c7168049132200444b58231085e10cc27d85031486141441c80bf01a2241c05b8eb1044908c67168ee300e32b0c0384225927a327478e874c83f301b41de845907e6370a0c8c4bb11f212cc47f414d82c2057410d8a428213003401883dc818b04546bd407d931225744978ce711f1003602480bb0062003403e800b137626444d089d90a1204244aa80c513a620343138ee3029a24f47c48af7120d0426018807d068e02ec35a862702110536062880d0c4e18341a68049055207d4170828709de00d42e183e91152089c2c9410996d20d34118400393f2000c5a8875b03c20bc408582d6818b1874124407d806202ec02489df001a002c4dd896b13b226442848109018a01f44aa8a83103a1a142338465012a0d7c7718627101a08440a6827f1bf50536108824b10f90316018800d02120cd402489df001626844dd896b1322276428480bb018a1f547d189cd11c6228c430893d1742207440b86850e52142c65f807d12aa0d7c77c8ee303c607940f08419196d042635a85770d6101f6018807d0c3a38b2062c9d9009226442848a75062e19e204ec6b506be3b94577408b822a0d6c16f407d801a1c4401886ad01763eec11240118dce3fca006c031001a1b9c3588a8700163d32006c03114be117411f804913be002c4d089cd009226444aa896b1376238c4518861006202ec4e2814d127a09141138923018a3b8c20c86271932213c008800d05220a7c483807d14261a1c4fb407d84ee02943ff40118bd2184c0f1886d1e9e287a006c5e90482004404589e70e7e1cb43b2807d0f321e6c38986850ed207e468b819113f6141c006809d08cd01f66de807c818b09042f4835f0d6a183443687f910061fbc3938a1f05c2241c70a82d1106d022e6238a4f171d00462a5816f06de1e643ce87130fb62e3c2d985b51f462a6c1cd846300220424062808a848b07d41af8244829b25544b58049132202ec0188cfb124605341488295120e38c4464414d92d60ba44dd8f01114621840d9814d1dc6051c1af80cb0d6a241c3068177196a2cac19b87830f0a1fcc54c87db143e32740f084831d7105364b582e91376238c45188610832189c125884f12fe3e5468b87e10fd61c4c3948787029a0ce2122cab5048a355a170c0cd09b9091664c8ab51e7a2314034423f806202ec71683570c4e2da4118c11505c9062e11389d30316270a113c9ef1a5e248a112c6270ab506a60d48f7312fd08464bf83a1138907ae4c489e9136907467d88d411f563d5c3d98f95001106a62e385d281ef34dc0e840bb8062385a03ecf0700fa27ec1758368806301242a285650ad215ac0188fb11c96001c6a080250056127411480090f663d5c05d8d0b1e1e1c7c6ca83c710423eac1ca87db035102ee2b58569006203dc05d81cd9f662df205dc0f70dc215a42b58031000e01244688229005200946ab85651c960d8c519813b1aae23445198cd306c635040038fb10a8a14142948d831ad202ec56f82bb01f506a663c83e681ef36ec018c03101ee1bb45c840fd870e0e34185831b041a04f419840f78aca03dc00589a081ef01240188ba71c1615944ef854501ee196c45188e3139a274c4dd854113b217ac2848679103a208438986850fb6119c1fd8587024e019c04280fd124627141cd85cb0022025a07ecba71c160d3c11240f7809203da018c5690062189407e8faf0dd208ac110814b8cda17145ef83d9161104662848e9a81fb01242b280310a8a03f420f811900ce052c4ef800b13422764788881d0f9606d47898a3f017e0ec4243414b8c4a0d6408b8ad305be087418984530ca2010c2058bc8823300c407e841f009215a42b28bd9015603dc005897f124617444dd897f13b2) (ReplayFast.packedGroup 6 0x2e341be866f0d6e19cc24d80db07ba28ec1898083131225744c98985166223e40bb85870faa29d41fd408386262e3433786b70ce6126c06d83dd1476107c0f789b5161a09740418f2284bb0f741be83e483df28ec1ee80db0ce630645c6866f0d6e0df4189841f093607bc4b789a51662242c0bb85870faa29d4541825c83df28ec1ee80db0ce62e3433786b70626107c0f78685103a2c9c7308b8d06fa00a41e941ef94760f7406d8673171a19bc35b837d0626107c24d845313361164014846503de0e8404a897304ee3e0c1738bb106b5116679288210fb60f8c7c1835a88a728ec1ee80db0ce62e3433786b706fa0c4c20f849b1662134c2328453005225d41d089a888a7114c1d0895b11ee3324778445392ca24046648de0883f126c4de896d138e268c59884d3121226040bb8587076f323c3eb4313971a30647ff83131f0612045c6837d1832036c1ee8a3b0cba04841f0431398320f741898a3b18320edc32e896e876f036c60c8b8d0ce6126c33786b71ffe0edc2c381771f790ede33786b71832036c3ea8a750cba272443789d086fb3cd41808867006e19cc264866f0d6e126c5c68c1901b60f7451d81b3119207645a086490b8a27fc10d8c41136619741ad899d0faa29d44cd886f134503b60328067076d036e15780ed06fa220403282af01da0df44408ac909920c0406d8fca86fb0abc076830110ce00dc56484c9183214141ee8a3b03ea23247f58161004e0d841be8571083e113632e89b281db0abc5c68c19159214141ee8a3b02e2113407688c9085e024401340ed82e200a41578ac9117a03b41458a8508a606d40ae836088a705c401482af0a0a0a2c54281b517d613f2226c3dd055e2e340b8802918322b242828a3b026a10bc22684330916159c435828a889b0f7428282af171a05c40148a3b089704d427e444990fa02344024433855e30945f58f5f150910be46484fd0a02122c2168228883f14144cb8a05103510666048b3d00ca31cc5c34409801a269a201c98903d6093423243fb931621bc4c643e58052269a1f1cb2d1346266c745898512e6020c79243e19c8201444b789590cd22afc541436f812a0dba1eec70115150f664a186bf12ad0f5e61689dc87a726a44d885ef13550e964c083a1138d0dbe4d48987123223944ba435b91f626645cb895e868b2424492896d1e1a255a19cc2ef0cfd0cde2ae84cf09250cce4df83318cba2662189c65d137d0c2e4968b0712890b7e6a8833305bd0bf62648e1e85e3141461142d784da0f04028899513921a1417882fd05ae26fc189819f06150c4e34289c9132a0f0402882f105fa0b5c4df871314522c14185c92708d2119404f850912163e944ee42d785fa0f0413082d712de168462b900085fb275c38989951392345c4e842f187821c4c17e830b0b1e0bc44ee430b932a12e448584b105c226fa17ec9950972242c25889bf05ae315c4b742f189360f0402889c913ae17dc2dd8e1f124d0b8637b8c5e85af0b5c1e0899513920d8c38982e11d66249c0cf8b0514510b863c08fb685af0bfc17489dd0a66256215ec19f0b9617dc6a2425f8f022cac4ca425d82422562126cfdd12ee12e447f424993f20bf45a84245812a21f211fc3a908fd08c633981b3119203cc12e422982c608962b9800d0af107e620b853a83df05c423341cd836209340ec417b8772112c1f34175801626ba0b8ccd1136105364e4899500a230dc59b410581660b142718deb0209052e18f86f90d19038e07180bf12822564531896f05d2242c4ca8fb715461e5c5c6896f052a05dc2be89d71c9a327c1b8833504820a340d9892681c725044ac8a6312de0ba409989950a46038c4d28afb18463aac4338cfe81c725044ac896f05d2242c14a81770952038c4b7894112b20ba40998995029633746e68bed09be0eaa0a5c94112b225bc1748133132a148c66e8dcd192a1a42099c96f12162ac47db4121805226ca025c04b08d1045636b836304c23a74084c00d1295032e2648c2319fe3aaa045c6c1162901464ca8f5d139101261088990801b022c00685550dd6012464c81330052053402840bb80be300440e891f123a244c3898d168117022c64c800b139a003437289d90dde274c2f580490de625ac35b808b0832264447188a30aaa15f431386b5066a0d5c4aa82ef00be207440b88230e261ca439380cb124609041b4836d053e0b5416981e30175032e125814a81770524090817a815728d421c88188117002c05d8ee3029a002c00686f312d61b944ec89cd0dde274c2f580490d6e022c4aa805f103e28d440e878105de264405d8ee30aaa3cbc30680cb12462fec05540cb86be06cc06581f50212241a045c00b139a003437289d90dde274c2f586b701763b8c2aa811506b6022c40f87f30d6a183424685de8297271468b897e80a300342aa80508117303c173808a826718a43564109965624f205dc00d0aaa385a006c00d0d6e02ec0848c990266052c2b5886302e22a420a5c0071a8208a475e8d0a82671adc5c8830d0c5208ac110814b1521042605d800d0d6e1754368814d021a3bac09940bb801a1adc0a680bb19323ce411480071a82002436f81cc817702ec08487dc8177003435b814d03de3bac08680ba829b15ac5e7410d8c4a3c9a084c56b0ad200345d38ee3000e350436c883d0011)) (q (ReplayFast.packedGroup 6 0x92c21d84b7801a26b2125cb630366092c15c86731cca0a2c0798036887700341f4c9a90b962462113c6731c4e30fa069c54101da06a400484b708760d7c06981b30b821abc1448af90cd6389c1f441a98a8606a411381b3049610ec004454393a6270c2e78543124200240d9843a8a87173c2e68921049625f22a0c06f00d6385c605835d044a1abc375853b0cb6266c2e3899e8a7700344d744f98de62e4212dc56d0ade0eec6a4800883f707ec12d44f7855a31c2279c35d06be092c00444ef8776204c26980d7092913762b78808897714b4347444d8572247a1b8c62f0c620dc2151c35f0011080613082e904c6305c7d48ec282872584686891882370e8447b40a9889a050c259811b0dee0a8c18a84bb09ba02dc05482e31db6014c100853b11c11376259811b0dee0c540cb8053009e14ec61944bb828602b417e88bc889b12cc4cb811b0dc21134259c14302361b8410f83a7140a2f2464b8efc895b0abc13b4471882a11d20a1c2af1f99046e18a868f0286046c00683a78a46087a0a1c3150d1a1a3c20b814300aa0e9c0478de68287013c0a1411b862a1a3434784170236080402a81438286065a151c315058a09dc0528fcc83a313241dd8b85020730fc1f4402582ee12fc2c640098ab6001e00380091c961d840068470801300245b784cf09a6001c0818025005623442e2860d03a100265b784cf1a82001c01280090d8e0a8a146c34d05190a8e25982a28953137c5e24025987612cc003802502063042238c65d0545040e264885e804b12a456f8b7d1aae23445198cd3000e205401286f50e02342c11c8d40804b11c415c8d5711a228cc25480251c961dd46698adf000e205404f81031aae28b43c68a511f5500960038815096611c415c82a309522b7c5be8d5711a228cc669802b004a2d242558d410f220a3c2a486cb06c2360c2828be4895713946aa44a9857611c2081c0070ab6040c56f82bb1f99040e0818b35000e126c42f8e4b0056009425684a91f5635546a04103820611c60038fcc820713742ad81030936001c23884ab101511c626e81030ab612ec7d580070936217c72584ad15be316c5be82cb0eea0b14669862d08e21b5417f878d1ae6235226ec4bb1f56126c003885f1c9612946a0855b0dd618b431544bb8c5a156c24d80070056009425d83e90dd6403a25dca970ab512ce0068bd0895700145e841038ab6126c0038025102a12ac725849f09463eac56f84b31f06040a259c55b000e20542558e4b09460aec56f44ab89362dba246c6830a5a083406344718936001c015802511a2171442f8e4b08e21ffc336848d0e02191c6a083eb094a3eaa246c007005619b43c680250012403c2e486eb07d23eaa238c0070936217c23880090b8e3d5a238c007005600942558d55113911b6161808288c700344d8445d932a14244ee4459887e32c4229c98308c215f474c821f12e910fe0068974883f2fe40fc44038bda34221fdc2c107cb112453243e38742174425a8445153e345a1b3c4450b960d9c61587af0f521c9c3fd8e150d4237ca1f0c987134e160c4d8437d8e0a13946d3436d85920c021adc00d13550d16467800d11d50ce66a288cc862721bc4d542ed92de0bae006896084bb0f5c0f7c00d07a504d6157808387ba28ec60c8b8d010607bc09a8c4113622cc44d988fd12c20db44a5413594760f7406d867318322e341be81ef04ba19bc35b83131662134c01b83e1026a0f5c4b789c913ba242c4c1805112b20ce440e87130d0a16e45c48bba826b0c4c51d80db18322e3433786b706fa07bc1ee86730106097459884d3006e0f842a2854f0a9a0f8c4b689c7121226041d289cf1cd205dc34d813505da1f14175872706890bb624d81f685d71f14393835a826b04d44ab8981114e239c24d82e705d6279c0f18277012a11ac3dd87ed0bca0fbc28142eb92ae25b417582ed121205dc43288e7093627ec21f83b70b190f8e5c681ef062628ec06d8c190cde1adc1be83dd0ce6097459884d3006e0f8424d8e61103a1a141f1896503ee256a1f1cb8d06fa28ec06d866f0d6e07bc1898e61103a1a1460c83dd0ce6097459884d3006e0f8424d83e3128a07dc4a743e3971a07bc51d83dd01b619cc60c837d04ba19bc35b83131662134c01b83e109362a0c40e868506da24040fb88f686db2e341be866f0d6e036c54188230e4e207434282ef067628ec60c81ef07ba19cc12e8b3109a600dc1f0849b02ee30e41b68233162e244c0fb891c87c325744ca8993128e23e4541833b05de3e340bb8823053e1c9c48a835b86da06cc6cf431394760f7406d867318322e341be808303de09741898ed513290c4e60c81ef171a0f7404187711476036c339837d04ba19bc35b83131f060f842a483e286272e3460c83dd01061dc451d80db0ce60df40f7825d0cde1adc1ad854912de2564541881d0d0a0c4a1adc3dd0ce60df42768b8d1832020c3b88a3b01b607bc12e85450cde1adc4d2895f129223ec7c6829f122e06cc4648dfb02b50c4e51d80db0ce62e341be808303de151424d8467012a09e409a82770412374427e425d8cde1adc4df89bd1e46207419886851662134c20141ef81060df433786b7171a306433980db07ba00a46208b3109a60f4c4d88679103a1c4c342898712ea26a447e8bbb0742025471f85b88107) (ReplayFast.packedGroup 6 0x37b4478432386460a6414a8910864724ac14f890c84bf15b46ce425993aa25b448489bd0b762602086c13b083e0432111c93b0d8224da0dec45312e1064e37085d2823325b44ae89631c820462099c04512dd044e1288aba821b1a345f6865a818324bc4ae8989122a251c47c806798862a9c5e04065887624c2001c6f500ca21140338be51c1a1a3c191866d0446044c2698d1b09d6000c34a8c530cba24c44a4899911f63e447b4895e808b19744af40039fbe1bd40338e0d0cde0194422868f064619b408984eb1a36134c111849b05220b9c5f2811f0c06179c001810d04b21162001c869115623ac4a089c9137e26944e88959121625bc49389950f863edc0cf8133008a097c04f817707fe1df43c280c101860e6c3c7800315322c8c0f280e9037a064a089c2230dea19b43378fdf00ce383408982bb0dea0ddc276900101db2834076810d05450dde2678bd71ed9044e11186f50cde0a443368fdf00ca2114033868f06460b9c7068be50bce1a541bb83d5099e051426b853106fe0ca408988f5125600644ae411386521744089859d125d044e36583a10b661fac3c387270226306c7d488f28a6325c463686cb1d310f5637a866f05761bd433780670d1e0b9c7068fdf00ca088c422832317ca179c1ea89a9052240142da853087ab088c37a866d07aa13b22dac40f12661c8c2cecb21128d0dde37a8065108a019c347813706462f9430083768a6323bc48a89171b922432207c8f51256006c4ae43d58dea019442280670d1e04dc5f2860110aa154c1ea4377853a1404199c4fd085a0fd214ec9610676252a111cfdf0dea019c33780650d1e212c1488bab0bce26a4425891910963834499819f0d1e0b9c1318a45033e1d142dc4139921e17444a24113926a24a47eb892a8127024c03440f58aaa2bac00440ed853a1584717406780ca180c37a81130c8a019c357866f06ee0884656825880cf1bd465680650c06211c03385370226191442281390a0a1bd43378df5026a0a4415a82590442087435580ed01ea0cca033c6f50cde0ad47ef811300ca180c12c806f00d6088422d806682271bd433782b900ca180c021884502721bd43378edb18921e2c08982910cda14dc4238505044613b42078459821a187452f8af500120594357440f85220cce62682318666314c11883290cba24c464688fa84633f244a042238c0614dc41c88470bce1bd45eb84d31eda0514118822306ff25943658f6a84473db411183299222243448788ef122a0cec3658cb48463256c4b886cb08b1088e49985d1033e16d43f587871e9608044a5414589a6120449a891b12ee2c3c4b18b211299044e37a8a8a80cb1bd4345868d028a19b411180551426380410286570c9e10a42ce8f9309be1e7c32d85550c420194670811284471bd4337814500a63de42988535081e0dfc111823104320ca236cc6ed1181171e2e585e910da1fe43f78a1f03ba1fec00588030e4e1c4c24b893d1252171c19a89330db20e5463f46d984821a540db821f1ec20b740cd82e70cba20dc49888f1111231c22e3c5cb0bd221b40058497127a1fe43f78c9b07de20043ed87f7104a0d8c34a862d0d46151432e89311266087c66084fb0a322e1428285c68d8324b468b892e8d4f0624383838e8d4b003448c46a1923e17bc48e44a7886a1aba124c251094d005600a885d049209aa08dc11b11f11a2639285ba8d0f1bfc34941f98d1e07e434645ed864e17b233fc9c9001a26a2334c9311266152400689408cb71a2c635868c8ac3157c2b0464983fe089221ac435044918ce386800d130d018635d85d7053e0904177833b0ed601822b0c561001110961df84251571028e21881630011009e0d98bfd1192058469e80270b8a035c06480a3084a00dc1298c2103ad028e0d985c51bf600241278feb03a60f6c2088650810f039c0748087014505560ab8155051d18be15c866f0ce618ae272870c8c4738ec4d7407385fe01ca302c2c914a51786316857d12de39346f9453980da01bc1b040e381c638844ca40e38572118429c8835137e26cc10f8cf101c514e6161866f0a72341c4ca45398586118437c80a9045f020c7c18ab503ea06cc45c816103460d84709822f102217120a6c9d7139227442f4814c86a30f844d44231805214e405489330052269c2f08605005214e465686f506a2141411889ad11fa258431189750c4b134c70f46238b762b943eb4605805214e465686e10d6e0d4405485050462261c62085e2846300a429c8cad0dea0d4468c82cb046117b65fc868c8bc724cc4b089a71a3e23f22e9cab71fea2adc2e945e18052261a2e9c6b1061a15bc00445cf8ffa16122e6c627001116ee36f85ba8b8f24ec47889351eee24ac2dd892c8b7f26fc4b78e4d13ae16ee222802486a300a48038538861f0c3c16e434f86a20d3c00445a5816614bc23c44a19216183c48140b98322128405c849b092215440ba4191832239c205cc4a1077602e44838991097225fa2c9c37503e9163e24c8493077613d22bbc165177d15ce37c8a688ae3183c4e9456b9dfa01a22b4ce5503e901a6032806900ce00222b2c6791361156e33c89dc8aab188430f800888c7118c4ee4543915222822a0c9a5001a265a21dc8fb122e25cc4c2801b1335092e376878a8353271c2e5892481a7150407681a901a6))) (q (q (ReplayFast.packedGroup 6 0x1ac4e18af915160dd4562406b93ae19744cf800b13a608c4037806b186a3f52118c9d70cba267c00589d3065208c41b080d9146617042bb42318016274c06b82308653275c32e899f0016274c19082af114a01a2190c00b13a6275c32e899f061624ec06b898f016a3cca0e5c19f053231f43b381ca81af275c32e899f0016274c264830b12fa2b24339893b05220ae415a82bb124225a4482806901ae289424a84310b82270c57c8da5033e31f40b2879700120d4c4a98bc1164226e46f288a88617002c4e984b713ae19744cf84d307760c2c61a8a36863b0bfc5ee8ac110e50c2e00589d31c3e002c4e9865d01e2267a165c1951a7108c601489ac845737c423a8479063a0ea429e421f81623612102c4c914da19cc163870c839b013c002800d1416387c26f84db006e0734236821905861c340edcb1706f607d20e6c04f037b282c064ce1f09be06f2048c5550b8901964b7894107ae27b2027c04f059633c4032804f0596003410f8091039a03241b08bfc839b01bc0d885c51fb60efa048c04f01221554064c2cb019a2322048c065009e0b2c002800d0cde3e143864065809e01a40648c84809f013c7f68065012202d615c8b9b006e02d2048c065012206f601b80e3857202d669c8b1704063082048c00d000a024435b8d1b1c81024600280650122013c006821f016a02f62728a2e816b3d9c0de8c530cba26644af8239126102460068e1f09ca3df2027c00d000a013c31780b5009e024400288a900ca003410f80bd1afa313462981cd01c6027c4b4839d12a5073648581bd8cba23ea071c09f01c6068e1d084b91671038e4ad8295061502f645489c7132624244ea89a3127e26041d284a3167102d6027809100d2019405a84cf0aa22a846c08ae6816b0014454800d043e1c3405a8f7d1ed63d9c5338f11103a207c3898a3501d606f422285c90c6a3a8465084a10472329a027c069058e038c6c481a3032e013c0ed9009006e00242b389ea809f0b1c0328c21009e02f45cd8037039a363400441a381c60b1c0328005036632140e98673168230846b5842e832f01a42b183bd1cb5038e1638a7f06f62ff2048c00d000a1adc53f86cc811b13b470f406580d20b0c5238219001a087c00280650b2a167c382844a80cb01940488197011a2ad2048c005001a11b410c85930e1901961618a47043211b4006800500a6068c3c9831b040a1c340ed802589ca00da002c06510720094192800503461e4a002c22b006a0014032802506421474001800d043e024403488bd159210cc6d780b709da170407b8502812302440028025064208ac006821f055e22f440288a5016e14e46bd4091800a009411585670ac6002415781b51b5e2012012c3210456019428e8505000a02440128003001a087c05a8e4d1c3e26544b789bf1216038c4c1894100a2126c556402581220c84032851d045600340018e4d000a087c7b580b5004a25444a383b30c4a397a012c32901220c84032851d045600340018e4d000a087c7b580b50a0a08c41998625075a0ecc4b8816d11f2262403e8cf900490ece3078e991f2a345c5228fd8875b26dc481898d196a24e2199c65d1ee90ca600180050642019428e800d1c9a329c7cc84ef026508c619a8ff6816b39344b489d71ee2254a048c32100ca1474115800d00063934002821f1ed614141bb8231012202d406083291f2d0c8611580650a4e147441c83210df220fc10382b503330e3c1c38157033108ae52080650a3a2d642828003000a00346cb8b2d0456314c73c8b2d04563934626865d12e62664763899e845726544e889d71306272468b8a4f03ed01960328005001a087c15d800d00d20324144828b1b4608ac5318360827725bc4df892718ca260a048c00501e101960028069148204ec37b809100c902d64ca89d107c6275a048c00d043e0abc05a8449012210bc52340b5801a2a145198da31595019609d86f70d6e29040348003000a003410f8f6b0816140466f84fb012202d41d6833300ca158c435845b06ca0cd44078f6d0653030474c824d0b7a0e84757832906ce103a032c22509da387c03240b5801a28b405a822517d60ecc113440b948204ec37b800d000a087c0348003065a34dc2058f4907ea10b421584fd01221264032841983661712032d00b00c9102e2058a068277000c002800d1482087c09d82190d161a3c1068f9b1cf622f21f1c9bf1216260c4e483e3124d0e9e4c786c713110196032865d20010cce22f84fa816b003461284fa800b148c00280b51b9a39ec1d3869108163714271841919b60cca20cc003016a001429183a70d22373473d840b0c12082c24243a7816a37142718523000a37345fb86f90ad6148c73d8cdb17da0cca05ac523000a3a9466e84df19fe13ec5fb86f71796337c11286f9001a14e418e84e316820eca022cbcb0089001600286f70966148c00184190992138c21d8dcd016a148c1d340b5816a2a3c7a2443b8a460c7408bc11700d110662918475063a001437b8117001a10621d3c00d022e28145888c250af2368c1724005801a0e9c01480050d1e138c700848f19b107b62eb82410bd207b4690441f833e12c46ba43d593ae27744c189c909621f9215ec831057a20721cdc94711e62514487801b129d046e7ee8c8308ca046c480437f9a2a27521bbc32311ea) (ReplayFast.packedGroup 6 0xf4a1d7c4990cee39cc04083d2854b19dc456861d07ae0a9432c8316854b22b42aa83af054a03646cb813507b214e419b84a30022018c1aa8289051e0ad42e18eb7092a08e4264849e875f19dc2d088ac861719dc4568701091d0a8610d83d282b30ebc45681590c3e0c2c22783b90bce0e0c150813507da1c0c5ac853909463adc1ec803504720fac26f849e87db12ac1f6803487b7155455785c482b30c2c1ed815887db1c0465143db96b20ebe33b848e82b30c2c33b8159091e0f6c25188ad0cee04d429c801100c60f4c08b86491af505661508035115a179c33b84570ba6002c18b8ae909ca1c0409c800907da056425e83ae8ba722b415080350cee123c22b84e50e0204e41f68b0b0b45168630e85a087b730d433b83bb092a134c24742a18cee179c45681ef0572123a0f7c1b31bf62ff44648161001215541108feb1a920f6c32840818ace158c00440118cee07bc2e980811d6e17d41ec88ad0e0619dc15082f507ae1af432e82a514da127c28480108beb22b43818677192216f615285bd0b41020633b83d30cee00341eb865d054a020424f82391b2e0f62040c67707ae174c32e82a505420bd4264867305760f645e0844b0f3214143c080808ba719dc2de83d70cba0a941e982fd009d16f633b81ee8b4319741eb45958e0e15546c8855500120944327411d856e0472251c4a3136915ae2fa85ef10ad128e2f789b685430a8424742a5933a17bc4cd42a185420a4404188a885430a9435082a1052222a429c829b14720c5a24fc98d0bde262a185c97b0bde25e2152c2a1054a0a4445489c7124a128c49f8e6705360c5c6ee87030072260418585d113260e9451487e914ae32444c982911346127c2328469012a371c0b8865d001a2772251c2911152020c247c00b062d0d261a4834b00110a8614888a9094624944b682a10526123a251c29111521a842b584a312c915ae3508291115217bc4b384a385420a4c18b80830a710a9625186a107b20a7c75b84a30d420f6415283171152157e3818ada8a733f9c49b44a3852222a4492890905320a94247c93f01060c5a1ecc9030bde24021cdc70706360e241c3818704aa01521c1c44f0c990d3e378861d1181063e262856a82131ab42af834e80c7252c03183830b2a255c30280731aca19e440e810916b223cc4a3800d031e139468d87051c3e2b242de8942831f25642ca8073031e04221c1c1090d6e346c3c5894d091e250a0c7cbad09a6397a084c94500e6254c4a785c900c6251c1d08539031e133c70f810912b21814538894307b21efc4ab86f715520e0a0c7c5391b2e10bc4a2894f021225644a6818f121d0e0e039806312520e6c2748d9718be29c4338418f80e6254c2e586c700c6251c30283a1088a12c423287c114921eac3ea8c2b02fe181c479407380e60e0c4a18a2f031e23cc0398bc687072f14039c07309d623cc272838280e701cc26b894918921ba42e942cb859228e2039c00312ae018c4a3860511e600dc25183dd099e24a44a48d530f8a1e1c1cd85a112860b2c03944a391e60e0e0c78c3b1285063e4a6800312ae018c4a38135047224a209cc4db145d045626d8e1e80c704e4487894f1296018c41180050229018e0c78bb514ee243c4a788f31252128c4a1806312ae304c08ac4a31286063c494860512ae0e0c5c0811512a625644a684db17d1018e3b78a7711e6128c4a1800312a6018c4a284df0eb2349c370862112b1128e2ca84a31876254a251c4a3058e19cc5b184c90cb5128e4a78957121e1b0435d84a28d83172c0c7892912ae17dc30286ab9da219e2338c929129e254c4a4890f12860e0c37085d287070af44ab418f80d20abc4338101006e020c13b8279041221ec10c81f5162e076c7094101855e219c50584e318c202c41948d6300720404104810516aa033402a8383031e1bdc1974605929618144a385050a722f2c7528c228cb7397c4ac46458bae2062310c62d036e00d40e88e5e8c0f365c4a4460588c218142be85951d2514e629c89488c0b253429c8949099e252c61a8aa08ba719744ac45bd92521e045da80728b6b0eec741459f8dd232b2247c6d70dbe123a2cec4eb0c09123e24789568b2b00144a54139801625540e6894a82631b5c4a789510bde243c09c88d9125204d4098459383120acc1c64579893e2c922b6c1b3051d15ae1de84908a7b134c56445398cba128a298c54f0f6d13be1d08d588967158435844a3821225621ecc36307b236a4364848f8006254a22fcae10e723be222ec4d118f5116e2528d7e81771b5405d422f9c4208ba100c36304010d9e363836688b319dc78844538dae35e2225c6bd1f1910ee0018aec80e70a5403940ad82222b62045c65f011501a605680688223044403440a7814e01a2052c0a500d1023e0478068810b021403444339b2e10be72c80b48857241447a88ef18ce23ca205c9ad13621aec4d9424d9fba09344c443e38c0e278a1e5c9bd12da05dc48443bf88ba26fa1d9cae1079624ba1d6c50919050e764ac89951216249c4a082991ab90dee32e8d9713310d8625b8730866700e46e3432981623862190c4b713ad0c2e2718670846312dc03540d7958e098a035c00b13a6275c32e899f1b2e01aa015c8a5005501ae190832901ae263c185897d120a12e44eb865d133e002c4e982af1cb2)) (q (ReplayFast.packedGroup 6 0x64c264810c864305ac1f143058e1a19b217dc16b085d0bb60b58320832f041c049416b8d2a01ac3078e791b2e183c0cb89b702d62b242678e7882d70bb4750860f032e26dc34a84a1097a273c17d86150c2e32844d5802900c63c540b58ca706071c143c5416b813e0a545958b0715461e5c0b542ed8c1e065c4db84db0ce6113430784bd139e1a540cb89b70372329c176852b19410bb63078197136e08f626d8ac882d718c42fc85fb06e20c0c0b589fc832f1a5430784bd139e0bec2718ca7032e328411e87d514ea0bb4570867b00c60b9c15a83af157a2d0443b42ed8c1e12f400889ce847b183c32e899d0866183c25e89cf05f61a54250823d1d42065c650809f123e0a640088b07066e26aa11ec695032e3284250857d0c1e12f44e782fb047a247c45483430b96067c19c830505da25ec1bfc4df17590bb630788db10b6226c247423d8d2a138c653857d097a0b1c433803705d9065e307823d032e247c0e689aa847b138c65382c10ce6183c2698e78832f06dc34a84a109c6329c160860f097a273c46d885b1136185430b8b7106fe1e9c3d587a914ea1fec11e87d919da15244ce8a6b032d08f62eb823d0bf6278a0cbc57d0c1e12f44e782fb1e52065a1bfc60f16e21a542718ca7058219cc24d837f10fa0d0c03483a11d41138e2be84bd0d2a0d8c38684e315163282271c60f09c6247c25e89cf0a570af465444e38d2a12f42be83630e1a183c0db844d0cdd12f600289ad0c1e26aa086c6e1061a001408644818a6e010c1038198841f26ac4ba891913522584107898687c700144d942fb8da61aec4db830d13a10a9626d8d98843f24644b0821f054a26a40f68932843f271c4c081ed127d04161f1871e810f246454888a91362098401c821f19a2143c2868509020a233c428896112ea26a447e84450c8a0a7c0bb802d097e1fec3fc874f14ea0bec3a38086843f2584120821f11fa1a244ba421f848200e4082872f103e28d45bc8974820b0b142718105043d10be1ad89d0848b260c4e889d714e60c2c4ca8d17140626cc40f8029185105362179001029a0abc122442f8372136c2598ac91941100e286850f088a1fa454e87db0ff2100c4fd8f7b19d90f3e03488bc86ff247c4e5897b19ca240a0cbc677115219e204ec08f135a027438f89aa813b134c4ba89b3135a246404e881f146a26ac2f58b28830b16fc4c1409d899e12044dc809d0bee2c3a04ec4cf0992023c33c881d0e26134c075408f8cee132426784d709a63bb41df8cd10052018c217809d1d3e3ad42f5860f011e262447f891b0bae30044b18197126a06143314197856a065c03680d91dfd065e15a8197028b0d2474b40db877a392204ec4c9099e334400880db09ae10bc014808f18760512047c677099e1324668850509ae10bc04e82af026a10bc545870d07f60d2443e8563011d030617384ac813b19dc1df8509122a23e449782990cee05c401486bd0cc6027461d80c085db0ae4337870d03b6038a047c08f09f90b7e3078c9a842b336c16f41cf8a920bb20e5c6770d9a0c34330412998560f3c1ca83b11cfa11ea05ac2610d2a04cc05a8911033e365c01a837711ea21fc42188bf0c5a000c4b6837f0d6e1c044b18b3b12ba1324339840f12b617440168c7d03961d343b387d5039e08544b381290ea6143c2868c62825312fc06b830502a21ddc2a68128881f1cf41dd83eb0506191c2e2437f94ce29b420740b59b2e02d219bc02900c50c2e7c284cf097a29b418585910a5614bc5128d31075611ea185c4cf1c3e15746b38f85097a3a2419b8dff14da1bdc1868705061612cc4a0430b98460e54382830b125624ec49b890d18fe24e2185c70506ee0cdc6b380950e0a1bdc35b89f5051e0cd41a9837f00c60c2c583455d9ace133c73e44b393ba25bc4e484b313ad12f625e853980d2359a25ec4cf0a560eac034847a89670af4493440d80aa36c42d1840d08e912ae314856089470b9c17a82dd00c5127e2fb8f5a86b31abc35683590ac1103e207895a861b0c34375835d06be15845438008861b1bac18684b2876724ec167849f076615d224fc937103a1a1424f849b001624f426484d3099e24bc4968e251269127e2ba88230e4e0b3c49d890d1b2e127c5388e8f12560ddc5f9449f8d2a2eb2247c6170c2a1a6c67643b3926e17dc0318df911320ad42828a73126a0ecc499886701950fb61ec80630d2a2d946258c550bee2b8432e881d14b6245a1ecc69500d50ebe15a8c3515790bc654e8a750b6619e41ca82f0854b25e4489895b11b224b2150c55d19ad097620983aa83070ab46b0415d99ea19f2098c70704ae115c32b40118cee00442de40df80120d54056407398163352008c01101be01cc4fa818280e7037c00880d91c85004606f8677077a0044004815d02ca0a82008c67706a622b400884a31462123a008c8ad0cee002c18b813500e6004429c40df854a17142f388ad054a04c461a825d0946125424c8577075e3adc33b81b5155e037c213864d0e16365c09a84c907b214e411c849e84bb15dc24c84950ab22d2c1108008826304c42518c35093239cc0acc5590aba0022098c8ad054a10641d78eb702b20f042f3867704ba0c5c09a85390b8a004461a8289026206d424a85970cd6193a12ec6770cb209721d7cc350cee12641d783490ac6) (q (ReplayFast.packedGroup 6 0x416316807281df02f42728d2701de13945648940820726c44b089190bee322a077ca71096502ae3828d1a80e701cc0c2892680e700bc4a089d113ae01cc40e87131a422722017c07310421f6c40f87f3146a20743a7871313a2275c0188185124e27242f48c9b0b960f8c4ee80ab012e30bc1608103137e2a240778e950c6a260c0e081bf087a0414230802e820b26fc4ee88eb115626541df87550ce6126c27581511215040e1528d9909ca0142077c9d7137e2a2422040ab93ae25bc366886c80e701cc4ca80ab09b6349c03989950156136c4e889d713ba03bc4a08cef14e225ba077c073132a08f4055c0ef121627444eb807307c627742f58a89137e265447588690062272443789b30a0a143c28681cd124e172c055898309be11d41ca85b30fc22a743f687f9143a287c6798e950c6a2fec39b8041087a25bc3b987b507e2000451182cf0e5632f2055c5cb0bd602ac22087fb0ff21c4c69089410582053a077c03113ae0f8c4ee89d10bd603bc49381031306175c08282c9058a25bc6458940820b01cc1808994820701cc1f189950eb20db438640ef80e6282c4ca40d38df20b0418f8387071e055c0ce818c815725bc2eb85e10147087c4004087843e1e72039c9b300e626fc4e889d7000a04145448d4e80e707b403980ef039501ce33b8461136600a46148f8b197900c6018830300620c340b581650cee274403982ed010e25047c28ac909ca260c01b8223124e175c0a64087861a25bc33b8cef103a021c31784b2810f0c3404384db1c3e12ca043c30d00df0b5c4c1403180e605ac2a0806f0c1a021c0b28677006218bc0d98b430b8a0ee41a4406f810e00c42798ff680630594456810d02d60bb4039808702ca00c403789d10496259a037c6d30cee18343098611015601bc45588eb12de0efc2ad89950e42207441083c70d0a1f2c3ed839508ce0254051802901a6152c02e875f020610e42c6812702f2037476c839c82070ad480583491d4e0a2428a800881a70ad42c284391606402c1d8834918ba121a051c6d3014501be369806e81571b4c33b84df175a01be006806e81471834037c9b312c21b643768b3300c61d64651893319a2261c7c488fc806305ac0cd836302ca19dc043816b0062003438687590cda2a2c2758f7c806305ac4d9816505da1b541b18677010e18345ac803500620d5c1ae835f00120ee41e880d3115209fc433866f08b203dc354881f015610da018c0870c1a2d6401a80730d5e1ad40818229044e126c26f806f02ca33440398229084e0bb436a83630cee021c0518b030c6600c44d54103851e0a242e0866b020505960b5860d020a09640b289b084b713cc0fa425982d607b64d98105801a00144ee40f392e6268c4c287e51335021e0f6860d02ca01cc043825901e62cb40f6800d05da2a440b88105137a26dc4c481eb078d04160b8810512ce257c4ad896d039e1f9a079ce1f0366088c27680f306c904164ba89ab02e2246412085d7136217ac082425983da00344ba81ed001a269c04381ed14ee003412d825911f9096e04382eb03d9059655989f30dc20d740b2866f001209fc21885c484b329dc01b8223001a246417686df088a1834120821f10021e743228d0311520cd44f9421f853e00b42eb8177097e111454c87ad0fb603a461585bb012a1d2a0f6c08702d625bc65d821f03da096454541ed85da05ac4c1892713a232840f689c884b30f8c38642239a7206cc15c8b17050e080c709408782d601cc043822307c62b32111c6ed1f8e38a2043c08716c6087e0b58185839a26ca043c36d02d6021c125890a810f06140b5808703371a94493418582d610fc4c1408782d6021c0c2894103270b0479a4185801a2ccc499408782d619fc520824b010e32ea086c4091975021e57c807305da05ac1a28463033e0a6430686d317de018c36c89d1115621a44d286130c223484201883280e701cc15a80731736021c38284cf0ce9021e535807314c605ac7148acc80e701cc5358f6f0cde19cc35b84cf09a6021c00686e102e222a408687e914061f6c40f8258821b01cc5358f6f0cde1adc33984cf09a6021c00686e111520bb40868185093603ac0c9898d138225ec2c189ce832705c40c9899311f225744c589710b92053c3ea85ba8327097423380951cb221f20c2c8a90326088c4d5410d915205c412e819304b5021e039867309a6133c535816b06422b32039c087030a0c34086800d00e605c45488d9705f60bb430688a90326066c10f822304ba096e075811b04b509765488a490d0a1f5440e82598cf2096212dc24d132623e44ae8ec102ee114a10fc25b13d5066e6cb810d030a00341868a9100e6021c454819305f60bb4306803501a6066c10f83bb09a6040c4f5419382e2280c40f8564810f0614186810d001a01cc0b88a9105da0b0c454853d03262be45018087103e19e44de4193858601cc0c2830d001a0434176853d01d62be40434073830a365c3068a6d032617141dd82451d1228943548072848b13245e5825d08f5064e264830d0b82124473e84dd179611ec0d88413006a07441d54185821a365c17d82ed02d6242c0c2819314da0c2c39e8b851d1216446b34193857203c4176816b05f604346cb890b030a09141a141858d9a27743868a6714da0efc38f8baf03090436157832116ae) (ReplayFast.packedGroup 6 0x15c4fe807900f60b1467880b1010609d446188c711be00c417385d7034a239c18f88bf030218f43fd87131a2e235a0c0c6b70dbe06020d2c07b0bd62ffc35b86d303033e1c4694143833e01e403a81c503920a4c14d82990ba222fc47188af1bba230a098c5b108d1046600588e281ff0afc35340fd80aa36c454a40fb84da033601789b280a304d43868218808713342da400f8016014453a8119001e099c5708677062d003e0a1811900d6002c028800f032a010c49180a38562095c0d981d28087067c4e2400f80a2046417a8aa304c609a404a81a5031a002c4e286770f4a099c35b8291001e248c14c89070312092405180cd00860022051c0fb01fe139c01c404380a2046455182f50cee06343d2826704c6069400589c5001e248c14c89070d6e0a44228804304aa188c0c485a90aa626ba021c18900861a9a007c11900a20bd4551826304d206940c6800b0cee1e942be82670d6e003c14880ef0e8229d454e8261059e095c0e58907013e026c09884290bce03f434085b9066a27340518ef903c23332098c25706920e3407e81810262002401b8fea8397014408c818d04ce069412b82f51546098c33b87a50d6e0a440e581890d4e0d24021c4510852195460a80430c81072e12b87070b2506960a1811900d5050e53a8051023219dc3168261059e0dcc005829681fb0e1c26a80fc821304243574119801a05d4028c18d02320c3402880f7187604642cf80510285063653a81a48233014402289b280a3011402840f7935a1b4c4d3404581ee04640dc821701ee046426d818d154629d417a81cb0cfa141456b82f504ca02540224217823204e407b41198232063410b8c3b12c5085e53a86bd034b0044570411994ea0bd433b86951512293207bca750232069407b89b503db142435e8bbc81ef046407b869514ea066c10b870314ea1a5408c819b042e03dc55182f50cee07b435e8fe2842f19dc74f8a89177907b63378fed0522221448d41a582321a5453a82f50cee3e3c7f14119860603de0c68695154629d452482f50cee0984167811912ba25940cd89690e02069433a829104ca221404f891101ee23d20d2c4e5099e13a44ad895f09de23d20cec2f504ca28ac130888519023b0a0cdc6bb1d0d050e5518142831b29d40088a14830b1c04656413b89d2387a077c345027622fc07788c70016238c5518a7505ea2e0428281851166063404a8265052a282c457418d979604820c2cc4311ad04ee00588e31876002c47180ef118e29d409d88de82f31b4c35d816991d60c34469413b85ea06e446986d3181e236a090c65d119503be53a8121177a03bc47186b9068903be53a8121177a2a8c1a28b810d7a22fc46980ef013e315c457412195461424469800b11c603bc04f8f85115d03de6c98eb318ae1adc11885f71bf103be17a8265052203bc6c588ae81df0bd414c8b2b1166362445f40c3801a223a051c40107fe1a02028c00d005f0734017404d80a20132039c5fd0fbe0e8a028cf5900a101962f681f880a30b045cd857305823f14534803500a201942a283fb16ea0d241ba80b7077209d40d280f71ad613fa032c02f02d62a24032882916be29d4454857b0cf1019601786a3066a0fea028cfc50bb222a454481711362314c33c881d0d0a119c04a8ed8809b2a2c3158ac8805f249c4e4802f128203bc4df805112de01cc00189dd009a0efc18e404d805e2504028896f00e6000c4ee82ff01de39044938293009a27240cf84df07ae019440e87130f0201be2dc8ba904d501460268927139200bc4a080ef00a237742ce836d13ae277454483bf0b9617dc3554051924e27240178941033e013407789bf12160a6402880030952277459d899480a3242c1f189d7124e00bc4a082991392013407789dd15122234031812109be03bc5d6404d809a250402882c1010601ca028c0ef07c639044ee804d128201bc485892713922c14028813513ae17dc0514051937e26541df813507a90136493806f12160a644c180ef00a2269403989d1000627744e48b050022067c26187eb0f0e013461d89dd124e0a6401689bf094a23ac43488ab12de39040bb82ff13da207441088230e9e1f6c393814d0a8e05a441b80c3042e08ec39d8b51090631d2051c983137e249c4b780a30275043610f876c80df01bc165807280df03bc03780e581ca3902037ca7712de01cc077800313ba0efc09a894105fe01bc40e867c80df01bc4a040519b2e0142072c0031c9901461f1810d00a203920abc06305ea2d1a072c15701de27740728c3b0e2d039608680ef077e27740ab8995124e260c485802d137e12fc3de874d01ca00bc4a040e5856a0a6404f80e508d602fc3428abd103a2ef4031402f826a00ba0abc10d01de01cc00189dd137e265409a8f40821b249c4c1890b005a03bc4df84bf0992043424a8e23017e15140ab896f02ee05343a6874f14ea1f5c0bc80031c82000c4ee813500c905e64df89d71c9a2b720abc4c9178a01ca0a6c177053e039a086c10d072a0ec44938983121600b407789bf097e01cc09a894113922c140cf83cd14aa1e9a086c073099211ec04a8c230a0a249c4c1890b005a03bc4df84bf0006041409a89dd12de0ddc720894102ee03a45678ba0820b13245e240ef820a275c09c810513ae1c0433680ef09d204144eb81352001))))) (q (q (q (ReplayFast.packedGroup 6 0x8be151822f11fa0b2415f89b1058a26b438189610dd20334236893317022074342825b134e1c544d442c5845e23f416282c99f0225d2162c25b057e11841a842bf84b6269c11788fd1352197c02b8f8112ea12c41d082a30d6e1b847ed899708ca310435942a3845e23a447e425b845e04ec47e422f854624cc161825b136208bc3a889a6845f0a8c499825b136202a432f8057057e0b0c4d482190ae61b844b082c5045e25d2162c3b70b75096e1518933058a25d412d82a312660b144ba8a4709a609b2162c2a312660b1423689ac858b19dc31682c501ee0c3420542c593520b1433b846107c226a42678d95132d0b161518a4712650afe24d8a4685470a8c24d8e1e84e3027c4b08271103a2e04066830d17ba269a151c09f1352197c15f897517761f0450182a31362015c68b89aa857f0afc4d89007057e26c413080dd0c4a32b437086f718821adc2f142bf813e119c151c685103a0a6c7f689611702167c066429b8cee26a44d685f70cf21adc53f823c852f2e6c6274283813a19ca13fc135126509d66cb88fc84db265c135c65d0199099e4d589a7135a03dc01885d70bd6110212ec5d70bd23074690408b962a022c7224259907e1a1a11dc6d30475092e37c8c5a840f1ec41fb40d38df2316c0698ad1040e14da121c06908f108f6366830d152108ee22285cf088108a647d895f16da25ca113c31f1b69088e031833b178210aa10fc283012508761ae82a2842f0ea439941e1806207820ffc0810436388a0fdc0110cf1031603681ff018907862b889cc807714ec333401d85820df4139804c802b00ec00e801483a7007401d8d70809700ec00e804a839f00ec00e845a839700ec12141c980763f4a0e2c03b003a3c820ddc01d0076375a0d5c03b003a1d520d3c01d007633b20d2c03b0a0d060601d8ccc82f3007401d839882d30074221414d803a00ec4f3405d803a00ec02e414380761c6a090c03b0e6d010601d804081d300ec4fd40c380762d4203dc963039e257a03bc097138e264c1d285b680cb057c21a4023801a0c7c3738064804308740fd401f856230d4464401d803a002c451401d803a222c32e8076803b008400e801f0046225c03d8a671106365c43880c310fe10cc43a85d1053e03a444384b907420f343d787350ede05345b388931462227a074c07b14d9030e03d8a7f1b2e21c403d8a671106225c00e802310ea1744061849b099e13244498887074200641e688790f4e0b040418a9d113e345c44d40c380f6299c44188970ba2365c4388aa510f20a642d58767153a0ad45378ddb110d01ee03d8005111d01ee03d8893112e030c26484d709a621c444188a7110e160c44f8703026a21fc11c88788187229c061889f01d2387c43a40e9912e03a42e8888302330eec077cc35092903a6381887f0d6e225c09a887901c3004446c40c38c5a01ec061887f0dda2eb2061c62d00f60d8c061870c80f71c0437b8705099e227c453887f1c3e21d444b82bd159221e203cc3091fe639dc26e4077818622aa03ac2ab156a3a2413b405b8cd224d202cc31f0d19015e4d68003135d00ee1a28121007622cc005843311c500fe30f8568807b0c7c403403b823200f401f805700b2016c01d885701c206544fe807500ee03bc03c85cb0ba2237c46180bd0006234c473856b02861d340b4866d14ce328c3ac849b119622bc46380e9034a027c03d41698006239c3818135117e05a445b41438006239c5248a7502861adc38181350cf622fc17f88b68287000c4738a6719461d6446588af118e06941d6807b839622da03cc03d00b600fc02c803b00ae27f403c807b19561d9c3b48a9d0ff6025c473800311be00c42f4863881df0a4401e803f00ae016402d803b10ae03840ca89fd0cde050c3b38a9d02f2025c0774179852206dc2e585d111be230c041870319e20dda0a1c291007a00fc02b805900b600ec42b81790b9606ec46f8143010622da0bcc29101c206540db807900ea07240d581a71ebe28ca070c11901c203be4738005119d038607088b7007a016c01f80590076015c4fe807500ee06040b488bf02f2071407788d303c2074c3818c9114da299c45788c7049a027c28480e9159e19e20e9c169117e05e401e805b007e016401d805713fa01e403d81d283c3232c32e834481df00f402d803f00b200ec02b89fd030207140b488bf02f201e403d80ef03a7237c018863b0ff61c4c69088d6838b05a445f8179053222bc6cb88cb038a315c46941c5834a231c525865d11d5069624e85091a0a2d320bcc17911be157c0bc88df01de234c35e834481df01d403b8c57017a04e445788c3118e027c25c80e90e9a03bc45d8029119d05a617f8293034a1b5c35f8168834b38147d3418180b6016402b803f007615aa070c00b11c6074c070827904f60a4416082e7117e3e9c3cd8a350389038600588e303a6060445780e109361cac09a88df034a200c39388bf053e2dec7d341d38396237c0bc88e703a622fc36486df02d1074e18f8ece8397000c1ee8a3b11ce234c36b88be81c3002c47180e1038b069409a88de834b00f402d803f00b200ec02b89fd0c5a00c40d240e1830222bc04a800b11c601d403b87fb0e9e03a40708291053e02fc13a88bf14ca0dd433741a580f201ec31d85e911ad060600588e3007a016c01f80590076) (ReplayFast.packedGroup 6 0x25c74a88fd037e07040a8406580020184499806500c6397416086ed135226ac02b8031135a17dc18680f7003a269c04789190cbe214462d8bb914de23f42228267005a265c5ff853f0ff61fe417c82f70a1a1c4c3d487ef018616cc1da82070bb9019616086ed061a27c47f9807900ca1b62030c057006226ac4d689a900020c3407b8677003a023c48c82611a42040c3f08a030fda207c50f8543181e07741a384a280af0074000830d134e023c48c89a9000626c409a893300ae258436b83d311b1015e000835b026a24cc047891900ae23f414c89a9033e000c4d88001003a130c3f5878714560d3c0314057800234ec4d48ddd12ea0004525898707420c340018171011e246409a8933033e00744d38b73132d007604783e9135a09fc04783e9135a000448c89a90ba225d479d88fd18320a4470e830d0cbe015c0b88987191a269a000c08f00de269c00083e9015226b2000c08f123226a432f800100ae26c4030801d12c202740708932813b000404e89ac80c3197c02b89b1019a1afc4b0801d80de269c539826c80030004031806f134e033432e8997099e007449981a3136228f45e9813e803b033432e89971b2e23f403789a7099e00740008063011e24646cd8aa9090a14f44b086f7032a25d403089b0803b01bc4d380cd003a05fc6cd8c4e82ff05fc4d8806f134e0074382808f123226a449981a3135a073c3c18a0303b6261c6ed8d1b12e9076e0378139134d073e0bf89b1034626b40008063011e24644d4819f003a0b9c03789a7145609a41488299012a09cc19988fc8347000403180cd011e24644d483e9030b17dc768819a82ff0074173806f134e023c48c89a90cbe015c18f89331356067c69087eb0f0e098c148829914a613a447e401d85ce000400e813f8002033414e896100de269c04789191352197c33b805700060b8412086c911fa0a7c1b4879b146a26ac0b28fd0803b0cac4b080cd13621afc000829d00de269c047891913520f744d6810d053e007447e410d8bee381a04ec06f07ba269a00ec06f1f0a269a000c09d00de269c04783d3000224cc086896105820c241528d9904ee007424d836e821b000449989a9135602741e989b100de269c066808f12321afc1ee89ad00620fa4082cbfb0ff20abc0a74001813a0f4c4d589b100de269c066808f123226a400089ad0152130c501881f020a28544b04105935202744d8808f123201bc4d38001135a02a426187eb0f0e023c48c89a9033e04e44c38c571a3a23f2054c08f123226a42e880bd12e900064d4809d13620b3c066808f123221441f486bb0c1e34843a987e114062a743f6881f0ff2287c16f871f181e3a5469583f9060e08dc20d80c30e861ec40f3800107e1027616780cd0cbe015c054809d12c20d0409f409d8d920432037c06f019a00644c3809d135a041462740e38d7a3c5a037c0cd0cbe027402b89b10d7a26a400c8987011e24644b080e31266067c14982ff13560f4c38e88d9103a17443898781177201ba071c09d026a26b204ec09d0c5a00644c3857d06fe033404e89b10032261c4ba89a90bee1b1c04783e90c5a15f448c82670cba1fe41788996813b18b400c8987019a027437c89ab0062038c55284c9189d038e06686c70032261c0478919135224cc12e875912e9027606686c70032261c4b080e3013a0b3c054810d8c5a023c48c89a9135600c42e341018482043459740e3811e246414f829311fa23b4499409d819a0a74031808f1232258412086c7135202746fe8932813b00644c3808f1232040415788fd10ce38540438974803309b400c89b1019a1af404e82b5147226c40478282813b15f4230826d003226c46cb88fd096a033435e8171011e09c449982af010602746ea401984da033400c8b31055e197c02b80e314c62582071c8fd011e24644d480e30a7a25d2071c4b507420d9a00cc08f04da1184499801901e225d200cc08f123226a400c8274811f038c4ba808f019a0ae414b408f8346023a071c18512c2197c04780570432269c36f8003039e261c0bf85051352038c37081db006222d2071c3c104da3f6c01b8e5901c50866047830d1a4e133c13641a38dc232b20c2d007011f073c4c3817f135226c40b88185135a17dc047837d1f16315c4ba8933034623f2047c9b1039e05fc0b8830d019a08644998a47011e313a10cc961039e05fc0b8813b030a26b44d489b1039e20c440e878105fe261c59588fc830b073c0bf818502e1073e0e78a0b11f9076e4d485e70bee1a2c4d841cf839e037410c80c8839f03740e789330586341c01b846d03ea076c58b82211cc9073e06e8261019105fe656817f126608bc4c386b7039e000c38186e90e0226c44b080cd134e2e0441087db141623f40bb82b91c3e29ac24d8c410b0d073e1178987039e26c417e86e104d9073e1178987039e04544d341cf845e261c14d88210fb6282c47e89ad0d6e15f412d8961058e1bb40e78a6b1882321a12dc22f130e0a6c41087db141623f44d685bb1c4225d20e7c65f177219ca0bfc22f130e0b0c535846d058608bc4c38dd3132e08640bf89b10dc209aa0bfc9ad045e261c6838975134e111425282190d6e26a42fb81cf12c21bb4066817f175e2c9a0e7c9ad135217dc1178987141623f44d38d0712ea172410c86b710a205dc0e78a750625)) (q (ReplayFast.packedGroup 6 0x1367c280188087006405e8019008619dc2308019061a1394026805d018603344f28e1f00dd030e33b846100320c34272804d00ba03341be806f0d7608c2037c3ed01990136523804c803301bc00c409d98161372038c6270c5201c40044089821e137402882af08661124542405181b6087200cc09d08c2006407880191b2e02240288509019a1af42308fdd03f620743428467023603ac0fb89368033006404e808900a214240668c3b0cba04cc4988917063a313204ec461009f013c00e4089826a006203fc5d1083d017623080a88033118402880cd0d7a006433b805d0e1a19b4624807f09d9017633b846100a2033435e801900ba01fe04e801c80bb014400c82b50ce6126c03580cd0d7a19dc23085090cba03ca00cc0d30032365c23086770182093472c8051019a1af4284803103f62be4008881f104201ac11d8a350fb62c6c47b897b0a6206aa00ccd9708c219dc060824d01a6014406686bd0a1200640fd881d0d0a29f4230802900c6153c2a686bd0a12119c04a84ad05ce331440b87290d3e0b4c16a81230112042c3ae875700ba078c0ef897b00fe030a069c051019a1af423086770866034c40e8685003a00a403183b31b2e118433b80c100a2142408d40eb925a027c47b40d380a2033435e850903f503062698bac80a30144230808f011b134c5cd8e27077633aa028c01d00a2365c069405180a226e44da85f712ee1724230801d0cee0034544808d126a09340758a031b0e207c04a80c10cf50146028808d147624d2046c8ff12ee118403d891b003626d203dc43301190146230805100f60934504801d00523f643c28a5703d611a203dc06f00ef0dec066405180de11840f589b512c619dc066813500a226e4756891a8003000400a4065861a29cc6294001861a0014000401580ee019405e806f13ba2d7c00a8d9712110056080806f13ba36fc4de8065002a04d449f807b00010406037806500ee27743818a6716bd02a6014801c80cb01dc037806509a602a45d640c9809e0002054c07700ca010e037804300010276014804f009a0fb203bc06f0002260403780151326271c4ee809d127e013c4928e670ba2273c03b87eb0f0e2d7c6cb8d1d1211027600a804f013a005409a89d513260e944e3806f13ba24940328d9b12da31fc4e7409d802a04d403789dd15123b1200ac0a9019200d44e38925002a17444c0809d09be1d6403789dd10ce103c5af40e18376030a064c09d015211b40644015813a04e44de80a91212271c43281b7006a30ec09a896d079624fc1918e6700ca13245368a6b081e260425f80e1072e16dc1ca839f08f6025457e80850e9a2a8c00a40e18152242404e8139137a01942648a6b036e00d4536840f130212fc09a893f18760f2c3f48a9915fa0254122409d80ca132470f8065015200d404e80e101ef07445c28379173903864b689d50352249426480a91212271c0378981061626f438681011552399a04ec09d00c9010602087b8815301bc4ee8d9716bd01ee4b6806f13ba01ec4c9409d856a29aa03dc0291eca018a032c06f16c90186374861d0cda018450b825f0ade12241ed40618dd229e202dcd2d071100be02d8c3b005d016e03780cd0cca0d842fb8695188200bc03285450152073404e806100c600a40c9805b1a421f8450187ed103e0b7c773867880c30b3c1b086951882073404e85cb006202a42fb802f00ca19dc32e8999056a0fb42a7814f03561fe46298b2910ce34fa017c01d0152073404e807b001a03340178063067603dc33b870d00ca04d402d80e1031a0a4c53b87970cba26645f388fa805f003407b86770e1a03142aa80f70cee0034386807b0052040c2a28a77006a041433582af005e018408b8d7a805f016c017809c820b00a43398545022e086c27e8ef308de35445cf8092820700a406285450572282c7108319006e040c5a088c88207140c779842304a503de0548cad013a01ec54580f70cda137c02d801d005f00340178d3f00ca199400885d111b103de5458cad003a038604e807b00ca003401480cd00c63a3c19d865d18a621344cc89311d1607b42a7854d031a0a4c0ab815d1c1e20743cb8047024e02642c081e303ca1a140bc409d9236027448b40d3801a0cc406640a9936e267404ec54900de0332047c99900f301bc135406580ca01e434c80cc80f30194037c00d0039019633b803b0f4a1b3c20440618772113c1f5405783ae080c0ec402382ea00764d4808f1232000418689a7003a015c4d6806113621b8401189610dbe09044d581650bd2125c31b8933100617b43938065041e07e4173883711fa13ac571406580c226ac02b89ad1352023c48c802312c2000418689a70dbe059424b83cf1265008e04789191352000402b80611362008c499819f061a1b844d689ab1a421fac3c38065049623f414c826305ce1a3434782b509010196000806113621b8402b830d00ca0b9c3468bf903f101964d48057135a023c00080611362008c4998919135634843f58787033e098c1488a6280470c340a580d30045018602b89ad135217dc000830d01ee00740478919135600c4030893300ca04144b0406580c224cc02b8031135626b44d485f700020c3407b8677003a269c04789191cba126c032898702e21cbc7ca81ab103a207c41089750e261d3c51a87db09d6) (ReplayFast.packedGroup 6 0x1c03189150bae06144c5402f9876000a006c0031876000c0118005002a003401781b90e2d00be0de8003187600ba02dc3d90245011602d838c805f000c520802f000e197c1f68122805f000c017804480cf04043ee402f80be19dc01283c1000613245e2830b000e018c0668717005e01ac1d98d9700ce23fc4da891b05322232033c0cd000e018c01283c1000613245e2830b0e2e19dc0178d970766003c3d38af900d611140338185120212fc2648025005a04a2033c025088a001c031800f0ff21f541e08af90cee20ec477891d1a5605cc30b869b0d3a185422f863f03e6069a017c00309922f14102402580060094017897100c30064022ca41002900be02f802500060ad45318015003202346294025804a017c01780030952000c0558a670df20302017c05f019a000c25480070eb2219c35b86f9058e0b041f6402580f225cc535800306c631b2001c0030032046400a400380c2000c0178045004a001c031806700de24bc719895d05d2365c2198377095e1e643c0820080df017c01280610992000c08c830480cf000c0358003096d01860308023001a03346288019000a0052030c061005e06f2030c003005e0114012800700be0334072806114ee09ac49888fb12e6257c48b899f010e088a030c05f019a00bc022800700c62d64135893111f6257c48b80671335000e02f802501ca03340018015003200bc003806300c224bc4ae8c53001e0cec6cb879700f901860668061000600540178045000e018c53b803506ee01bc53684c914d6103c038892b11e2112c0118505019501c60178061019a001c03180450006005453b806f099229b401a8a6b081e009400787971f3e01c405a896480e3003c3cb8bc111de24040088b2080df19740998931122e23ec0078797187101860668003002a0064017865d086606f44c240518a46008a017c11900f20114012800700c6005400c805100c225cc4c2895f005e23b409a86d711f6267c25f82290faa29d424f899a80c32cc409a8025055e2a2c53580890e19014629e8015003201e401289850eb204d408b4045804a023c03b8061004a24d448d8963008a26e4003806300a2033462c80f70f31014604e807100a21ad2030c2af00dd01160038063004a258c03b8003002a00644c4804500c2033419d80e5123604d449a800f105203743518545186a289206ec00700c6037407bc781188626d206ec00700c60cec001801505de1e3c40e82d3142a176c4db406f804a017c0668331004a26d4003806312c6017c066833b01ca01bc03b891b053e037449a82e9033e38ac12089b9000600545358019131103760128083137214f44da805f019a01dc48d896301ba07ac75640dd879e01de219804480df017c012807711fd01160478025800219dc00c8025024e08f409c895c804b000400c830d00de03dc012892f148e133c629402581ee000400c806f12ba009409d88f8804b00040038063061a0334022879705de0cec06e829506d208cc70f8025078503de000801900de001c031895d122a03dc497830d019a01143cb8c59131e28c462940f780de000400c8915000e018c4ae82ef061a033419d8f8511f20a7c09a898f021a262a037c139022a008c003806f09b6348c28c8ea91ec101be43382af000219dc186800710ce01bc71380f6824f0c3400086bf0199048e02f8108823714940114119800a008a08bc05f0e1902a620b8470800f008c054800502360abc15a82bb000e08540628d511be23c62062c1170045001e08d82af0046001c15a8119015203141a98009022e001400a8011001a03340ff8b110a0a146472081fb103a3d4c32e8c4d126225cc2e88d4c800f046c05484df004608ac71380c5022e35441a98281000e024c588847316fd046e0548a6b0152374c0118005002a0464054800d019a03141e7811702360d4c1a08007162214147a9865d026631344cc831d1261046e75382e482333fdc0548e210572008c53580c5063229dc01b88c9050a2d0402b8ef4821f05bc19f836a8217018c4aa4109819a276a082c0e9088d040e0568c351c6e0a3a07cc0d118f612640e18c71051e03e410f811113e904065d384dc81e70ef404840f185520a1a075c34d0dce0a340b1804e81b7036424c40d38c9e166432840cf8de6042427c8ed30b99032637f8059044e082c42340bd8256060205dc6e506b212ac358405d825e017202fc00d004501760b4858a809f129c579404d8a761b0a021c4cd02310076154845508a20d241cd40198032007435b80cf00320c34066801d0d7e04cc18180188053029443e401d80320c3402684cf189a006402684cf00860074230802900c60734027830d019a02f40b5801101a6017a026c01900860074230802900c60734027830d019a02f40b58011009a3664064805d00bf017c38985b3074225f405d895a80bf207402f813280bb0174550855102b5013e05e804308c2013c57c40d3809a3e2c00c40c980222be44b280bb138502f602683dd003101762ac8d80809b007402e80190e0232b4026804308c200a4337806306060a4474780111bf220743898781017a24dc486892d01870e842e885b2817b11840ce8fb480bb01340218019061a0334230867700ba2be400e802900c60fb41ec8a7307660ddc008816b160e02ec04f88f480bb006418684610191))) (q (q (ReplayFast.packedGroup 6 0x24e04381d3004a2e642a28c8316ba00a202cc03b0bce1a143c08059004a06b404f829502622e5202cc71315aa01ac08e8ddb011100ee2308087026a12c404c402988c2021c012814b017e3272009c0dd00f2053c08481b1025617cc2f880870bce004c2a2803b0a9e1534014802f038e0164389878103c90166017807901061e3c3f8809305a6016417980e0812700bc1678461010e01e404181e3029a0694074811f01420bcc07281070346015c0c8805507ea3d2421183bd1b4204e40dc8cb280b30b642f2810707de015a014c4610379004e2f38079025606c40a780dd002600bc08080591cb201f42308001021201fc04385e7011200a405c8025053e30d40a58081036a0a2c08285050d220b9c1378c2701261e5c0838cca820b2e643eb87d50fa61a143a088250d46176c23382d9012a065a014c2ad005101fe19a833b03ea13dc03e82a907c9004e08480130386040430d86190c1a17cc2f885e9010e020c2f381cd00fe076437e81d10112067c66180e9029a051c08287e1191201ac0ae81d78692052623b8008820b1ca41698b1d05ce0094349850503a501fe30d86190c1a020c3be87850e521f6c16982d90d2e0b9c17482f300fa03a437e81d1029a1a4c04481490a0a162403f81048387004c08485e70202073408481c30a0a075c3f0877d03cb07640ef80a3023a2b540448c8900d5077e0128b1d03b7007c04441d7904a1ca435182d30d6e13020e1c08703a6009464187bb104a1ca435186b7038507362f381c7867606b603e81998dfa044e346868b032220fa009c10900260cec03e86fd05a207940f180870bce040405181131cae074a089c33b00fa11842f985e9010e020c2f38025026a027c7f887830f0a075c5408a57034a11a40e687630ef216bc04481ad048e0a640e3401383ca176c2f985f1010e179c080801305ce0ba403e86fd01461a4c28281d703a6009458e8b9501120a4412b819881332b54035401382020b3c0418113020e03943c787130f0207641b180a31986098c7f882690286009404c878915aa004c153806b0ba216da089c1010212044c0ec80a31fe209a4012809501a2024a0ecc087000201f465a8c43004a04740444113810e1df441286a30d6e00040eb85050d2620fc01181a3085a10140c68555022600220ebc78514ae320c01281d3823a2b54044807f00d5028e0ca819f014602220e8c6fd195d073e14c8024839b1bf421d81910d15070e6f182d2837b151401d81bb9c6a30d40a540598dfa016206ec12b036200c4420812b0062053c0d885e703760236084805101ba06fc0af8475011a068c0de84cb00d2336a046c42d0386155411280090996122c24481b508320a2c034808c8387063408041bf834e39d4011415f992e307c75181a281bb042403e810b0676014434882e708fa11e40df81a70046041c0af85550202132c244802501ba106414f8088837f325c2038cff1d02068c78283df026e2f320ddc0510d220b9c47081bb004a06fc08041c189c22a520dfc051014e33da0ddc00100fa04240dd833501be06f632e806481bf040c23b817101bd06ee01780870212197460d80650f321e04056887300da03cc04440ad820204a423b80ad001106e601782910156009c04441b180f2016c2f4801882c30a2c1438dfb02c23a240048f5f04ee0d4c0f781b10c020cba0d8c2ab03de09f402a860b064e01d2048c1b1012103ce0d980f28353056422e416d8d9205b205dc3570175063e2ac818e8047140401141a789f6008a0d1c4fd004506762908022832714a401141918a4e008a0c6c5670045062e2ab8022830b154c01141818aa2008a0bfc51f004505e628e802282eb146c01141738a32008a0b8c563004505be1f9802282db183c2e3404f869a013a0b5c5ef1ea103f626c80fc821f1b2c08740138026074a0b2c05303f9058e1548efe82bb187c1c1415b8da6353a0abc535042d03b6005808281671b8c076404d80160222019c03300990206040802280af140c011404d83662c5c02b8e1317f90036059800c8003000402641518002062a01dc0010075053e000853a829700042c7413f80021b1209dc0011f3904e60008a008173000405c413580020642099c001169d01260008048825f0004108412b80020c5a094c0011e11049e0008ed68233000470d411780021b0a08ac00109e1043600083728203000454940f780021e92072c001188903760008be28117000404540cd800236ca065c0010da1030600085d4816b00043e840ab8002343a04ec00117e1023e0008b12811b000416640898002248a043c0011375020e000886080fb00044b5407b80021c3a03cc001139901de000870880e30004385406f80022762035c00112fd019600089a080c700044ef4061800213d2018c001132100be000893c804b000448340198002271200ac00100be2a4a006c47908fa131c6494007805a3442002c0010b59000e18881e905c5000601180010006001c16081cd1e69000600180610006001c16080830cbe048c0008015000a261a000c02300020e9c01283c102da263c4c48003000e0b040e68031131a24542f585d7165214fc3fc814f0cc5001e00680070003000400c80650005001e0018a4100be003400a801918a6003401283c1000e3f6c03d4007805e003400a8019131e24bc02f80cd004a) (ReplayFast.packedGroup 6 0x1bc0178031019614245d0881d0d0a013c035804909621192027c00100fa021c0378031009708e40128ad502010116005801b0062017c017800101ee01bc0438509003207ec40e87810202074c0ef403d8e0e062412481a880731444039401b80be006c080802789a20344011c1810925006e02f800b01ba002c0128031005e040400d8295053201f4009808880370004021806b005e027c00c8023016a004c00d80888047000403781330302031a009c2b1004d003612b8b18800300340008af100d200e40058013001a017c0258001007a3c0c011810b0202042403f808b008a004c025815100160064006800100be00f40ca810901ba07841c286a2808b002c0de800c8073003400080c900790036005800d004a004c025800100721b9c0678067174e0acc1a6804f02fa011201cc00b001a009400c802f0026016c02580890202042401c8087011601e40f0825d013100e6005800d004a0404025800117262b5401c400d8016018c018802f0032012c044805f02020424009805b001a021c04581e100f20974042cccf00d500360098001019e00340804063801600bc02580890032004c0a880dd1645012e00080630202033c025401380021bf40898603108a004c57f4063803e0002025c00105621f7403381b301d500a61a480e4804700041a0830e801b131415083930a5a00040c78349001206d40788391001a055c39e825917f234c2006c001098a14b423a86ff19261a2a001ce8908f1000602f800d001600c401180010076018a000c00b0032000c011800d000200c4084808700fa0404046802f00961d343cb802915aa0474050806b01122c840854029805e021c03e802500522f040b88081021604a423b404b803200c454e8a491546029c2858025052a027c5ca80850095023600c8031037602340b8818d1c6a2abc2aa8c35004a2964044821300d604bc03080c30ba212543f483b10f5a338a053cad5023a01ac0618088811b06ec23b808080b301f405582950112009408e81008007008c07d800b00f20784006803100b6021c03e8083022e00647ca806b000620ac4168a351fa202240808ad5004a072472c802e8007002c02d800d006201e40118117010e03ec0f080191f2a01ac03e865d00ca000c085833b163e2b540128cb5037a00ba001c00b0046021c02d80fb00f21974032811703c2003401880191f2a01ac1678059011a000c0de86a280b30eec0d985c5018e30d476683530ad9008e053800b0216008c0bc86fb00b2060408f40598016008c00c807d084200bc174800d006201640708088814f14cc0114059836605e437d868b00b2115c321864b084a171202cc6fb02f21a3c3458845027a01642d4818b01e900ce03e82950156009401980888047037c011409d80160372046c231001601f403c801902da022203dc4cd01dd000e00683350005014600580788047002c084800d0062016c03c80dd020204ec09780190b661f843f682df07de06040bc81a6800713dc001400d80be003408b813f0b36003408b813f108a14b400686b7024a12ea006c05f001900561278bde801b023408084c7001a014400a400d811a040405384c7001a014403d8733004611e203dc4e1038211e470080af00f5023607d80ad0202003405384610cee01440588545011a02740058025010601f401780190216021c14a817705d22f043cc879d0f021f6c5b08263034202ca046c05119ee023463b40c782060d4c1aa8e4e815b04040068051016205c400580ac81770f241e285b28167161c1fe812a816304b40d181a70996336c67f847c814f003429680a701661a0c05d848d018e2fb430440a7820202c405383928163040400680b080670adc019412d9a02069a011ccdb004504960a0813701fb008c23e40b18a5a0e4c0c08cdb0345005600a84788047008c64b81a280f71a3c09a8690802b06fc0af8474801b002c028800d00f60c9419380fd001a01ec00a83150726131423a808d99fe06fa03dc6830a720402006ce35001a0094043807d016201ec18a812302160b9c02d81e10676309c3cb87950e8220940968b1e80f7017c006807b0d1d0036092800d062a284c300808c801b0034032812502610036348800d108904d6422807a8163002c03e8139026a022414f8025065202c40c184e10412284c29b823e826b0a4409c81350a6e01a413b847d0752284a09cc05f052204c40328f3500a20a44034847d19fe30d40d3828b035e020209ac3251d2104c632e8108825b0144173857d0d2a15142a481a70346047c083807b063e20fc203847d19b631dc16a89488257145c0a187ce823f1a2c347820d034e068c5088f3e820b03740358019006201242bc80c281f3017c04540e980be043206ec0dd036103967538fe50511037606e812a81c302ac391806b01bf010c08040dd8bce03742bf800081bb00040bc812a816f05d40bf8054814b062c0c2800881270944116865280b311440c285a88003000400c402b82020acc5d1812d0055004e0c9819100a9000e18a8ca5151a02dc13b827b05563c0a000c14f020204ac009810b01ba11842f3800300020cd406f400391c2064c0c88055018a059400180a51d1202040a540018362037409580130216021c2f3802f00b21e643eb8199000201f404985050142009452e8c1a814303e4040835301bd)) (q (ReplayFast.packedGroup 6 0x280c54e85130fda207c3fc85df005617fc74a81e3036e072a007c00b000600240288005006600a40b8802101a200941de84910936006408481e100ee010c00f808702a206ac0ad8509175e14c2006c00b025200f2004c2310007017c080800b000a03b4008800900860124035800d017200942be805f000601c403e8109003200c431680dd0046022414f802d0ba2030c01c87e914062a643d6881f046a10744298040801b017c080802700130014005805f000601c403e8019002200c4043850901ba07ec40e88210e261a143a787db0202002401d802502ee2e642c68545029602fc006806b00922eec05d85b9012a039c0ca8291007d0036002800b010e004402f800300fa01c4018850903f620843ed81010076002401281770b1a10e45cc85450776005401a83e7065a2c2c0d34009800a002c001801100be01c401880870a1207ec40e871301ba029c00c400380160044019800d000600740328013011200d400481050a0a005a006c00b000a017c00c80110062021c039801b00d601240078037001a02242e8816b00f1006e02f81010066003c008801f0052006c6fd8171009638da008c05f000e00060268001033a046c062804700a9001e080800b0032014c0448011008a001c03585d100e201f408584c501ba013c1ca817308e900460058005021604240078025010e014c044804500fa0a7c0088dce808b014c000804480a7002c084865d00460192027cde90009013600080c501f90006034800080971124000404782ca0002022cb75000100fe13c8000807b07d4000403385520002017c309000100ae015800080130004004806d0a2a058a001c001007a000c00f802b805215642248020802700040d982570ad200fc20c80131bf60e04212401d800200743838189049202942d48175016e0c6c12a80fe80473964000401b8776063406d4017802e006a010c00105520a2c5328499069627d200dc0010552007408a818b030a051200bc00103020aa472880e5073605bc42c400782e6001a00ac00103660aac0b040098aaa1654601806f04a2095402a8009082a05ea009c0750001003e71a8000800f000426c824280071c1c2628003069215645ad40038002007415484c50b4a03c41cd80530152103404981588003017c005802f0006016400581230d2a0404000800f0036333c09d4001801e002c02d804f0006049c03e802f0002006c0038019098a17dc4188b45103a025438985b3072a012a001c013019e040400180130522006c0c780288027017c080800b0212013c007805b003217dc00d808701f2000c017801500d604ec222802b0026022400b810b03c23b7200ac0030016007c56a80130111000e02f81010006006c262818f0542075a009cef7039e00ba007c00f0026002c0dc401380be002c0078013009a00bc14c80250056006a007c05f001600640178083009e001c2be801b08c20404084804300d6005403e812700e20084085800f06761e5c6f7836b0466008c044819f1642011c06b85fd0179008e00d84c5054215540c78009036a010c08e8037186a0754249841101a50056003801502010086262818f054204a40a440158e0e006c26281730302010c0198022800f017c001c00b010e00bc00c804f0106006c0848073000601f4093800700b617dc41882bd103a208441180890f021f6c393810f02022d14131811d012a068401281771836026c34f833d02d20174618849b0a0a11e2003c00300c6002c027812700fa01cc0848087005e006400d810101ba27b440e88230f021c9c4398089023a0094606810b008a0052001c1010006001c00f8150800f002c02780190006016c2fb806700e6021c0178007021601ec044819f06720b9c1a08e1110ee0b740a98021071501ee00c8087000e005c0854007809e016c5f781da8007002c00c801b0006004c04485d10109000e039800b0212021c0178019009e020c00d80dd00f21d4c03d80a3012e0ce43f58a03060e1dbc40f80e310de0484282877b000601ac31683630016004c7088089000e009203dc073001600bc00c804f02160bd405183388003000408c407780020432039c00101ed0016000800480e3000405a406f8002357a033c00100ed018e0008070809f0004037404b82e611fa00ac1b30096155407980150011012e08880d9031a0d540aa8166808b2e141dd873d01aa024404040338b460b6c2d38455030e0eac698847e80071cf426380028037017c000800b006201bc00c801b00b600cc043858300d600bc022804b00f9011600d804502a2007c08040458002002c0378019005e006c02d85f70066030401880870a12013c33c40338002002c037801b0066043406780cc8067018c005802f003601140a8813b036600cc00f88b102010116031805f00020114033404f903a1c4c02740678002002c00c806f0036016c2fb802f00fa00cc418804918d1018e000801b01d2017c00d800b00b6018c09d8101011e01ea031c00100160064037801b00b617dc018802f00c601f409388310672207438987810b6607141324063800201160058019005e006c02d8045103a1c4c03785f7009f00640808aab03b50116084800100de17dc0cd867b02160b9c1a0804505ba1f8403c81dd0fda3762022c00100de005c04484c300f1006e022805f0002002c03e801b010e) (q (ReplayFast.packedGroup 2 0x3e003802f018a21da003c09d000a000c02880090016042c08481e100ee00640038101001e01f419d849f05de205c0f888250e520fbc16a8b1f020e151402b400f80160274001800500120144076803306c600c400c810903c201dc0148171077a008424880d1001e01ac09d80610092345c01c87bf0fc2) (ReplayFast.packedGroup 1 0x2f81010016001c0008031001e01f40018089001a05c406340038006002400280510016006408481e100ee3f4463f87f9025e29d4021815b010d)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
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
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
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
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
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
  intro h45 h58 h59 h91 h113 h115 h116 h122 h125
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u49 := (R u113 Z2488 113)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u114 := (R u121 (R u115 (R u113 Z2516 113) 115) 121)
  have u117 := (R u121 (R u115 (R u113 Z2525 113) 115) 121)
  have u97 := (R u121 (R u115 (R u113 Z2528 113) 115) 121)
  have u81 := (R u121 (R u115 (R u113 Z2529 113) 115) 121)
  have good : Claims4 f s2474030 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),Z3831,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u70 Z1093 70),(R u6 Z1924 6),Z2793⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3954,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u91 Z1354 91),Z2170,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z577,(R Z4025 u114 114),Z577,Z577⟩,Z1496,(R (R Z2327 u105 105) u125 125),Z3307⟩,⟨⟨Z775,Z4111,Z775,Z775⟩,Z1626,Z2442,Z3566⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3878,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1144 71),(R u7 Z1978 7),(R u115 Z2839 115)⟩,⟨⟨Z440,Z3972,Z440,Z440⟩,Z1393,Z2226,Z3231⟩,⟨⟨(R u6 Z635 6),Z4044,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1522,Z2360,Z3333⟩,⟨⟨Z863,Z4129,Z863,Z863⟩,Z1707,Z2479,Z3620⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3912,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1181,Z2023,Z2887⟩,⟨⟨Z478,Z3990,Z478,Z478⟩,Z1414,Z2242,Z3269⟩,⟨⟨(R u70 Z676 70),Z4062,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u91 Z1561 91),Z2380,Z3386⟩,⟨⟨Z963,(R (R Z4148 u114 114) u117 117),Z963,Z963⟩,Z1799,(R u115 (R u113 Z2636 113) 115),Z3712⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3933,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1269,Z2117,(R u59 Z3057 59)⟩,⟨⟨Z549,Z4008,Z549,Z549⟩,(R Z1478 u125 125),Z2264,Z3291⟩,⟨⟨(R u71 Z729 71),(R Z4093 u45 45),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1584,Z2418,Z3477⟩,⟨Z1013,Z1838,(R Z2724 u61 61),Z3775⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3860,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u70 Z1100 70),(R u70 Z1940 70),(R (R Z2802 u114 114) u117 117)⟩,⟨⟨(R u1 Z373 1),Z3958,(R u1 Z373 1),(R u1 Z373 1)⟩,(R (R u91 (R Z1371 u89 89) 91) u123 123),Z2201,Z3204⟩,⟨⟨Z592,Z4030,Z592,Z592⟩,Z1508,Z2341,Z3311⟩,⟨⟨Z784,Z4115,Z784,Z784⟩,Z1636,Z2459,Z3585⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3882,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1152 71),(R u71 Z1994 71),(R u115 Z2850 115)⟩,⟨⟨Z453,Z3976,Z453,Z453⟩,(R u91 Z1402 91),Z2230,Z3247⟩,⟨⟨(R u6 Z647 6),Z4049,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1528,Z2365,Z3341⟩,⟨⟨(R (R Z896 u81 81) u114 114),(R (R Z4133 u45 45) u114 114),(R (R Z896 u81 81) u114 114),(R (R Z896 u81 81) u114 114)⟩,Z1730,Z2485,Z3654⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3917,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1190,Z2035,Z2894⟩,⟨⟨(R u91 Z503 91),Z3994,(R u91 Z503 91),(R u91 Z503 91)⟩,Z1420,Z2252,Z3273⟩,⟨⟨(R u7 Z688 7),Z4080,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u91 Z1565 91),Z2388,Z3422⟩,⟨⟨Z974,(R Z4152 u114 114),Z974,Z974⟩,Z1818,Z2659,Z3718⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3937,(R u71 Z310 71),(R u71 Z310 71)⟩,(R (R Z1294 u25 25) u58 58),(R (R Z2141 u41 41) u58 58),(R Z3078 u58 58)⟩,⟨⟨Z553,Z4012,Z553,Z553⟩,Z1482,Z2268,Z3295⟩,⟨⟨Z739,Z4098,Z739,Z739⟩,Z1609,Z2422,Z3510⟩,⟨Z1032,(R Z1849 u116 116),Z2754,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3864,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1110,(R u70 Z1947 70),Z2809⟩,⟨⟨(R u65 Z405 65),(R Z3962 u45 45),(R u65 Z405 65),(R u65 Z405 65)⟩,Z1375,(R (R Z2217 u105 105) u123 123),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z618,Z4035,Z618,Z618⟩,Z1512,Z2346,Z3316⟩,⟨⟨(R u1 Z795 1),Z4120,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u1 Z1644 1),Z2464,Z3596⟩⟩,⟨⟨⟨Z164,Z3898,Z164,Z164⟩,Z1158,(R u71 Z2002 71),Z2863⟩,⟨⟨Z463,Z3980,Z463,Z463⟩,(R u91 Z1406 91),Z2234,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u6 Z653 6),Z4053,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1532,Z2369,Z3373⟩,⟨⟨(R u115 Z931 115),(R Z4138 u45 45),(R u115 Z931 115),(R u115 Z931 115)⟩,Z1746,Z2560,Z3661⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z3921 u45 45),(R u70 Z278 70),(R u70 Z278 70)⟩,Z1198,Z2045,(R Z2908 u116 116)⟩,⟨⟨(R u91 Z510 91),(R Z3998 u45 45),(R u91 Z510 91),(R u91 Z510 91)⟩,Z1430,Z2256,Z3277⟩,⟨⟨(R u7 Z704 7),(R Z4085 u117 117),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1570,Z2409,Z3436⟩,⟨⟨Z998,(R Z4161 u117 117),Z998,Z998⟩,Z1825,Z2663,Z3756⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3943,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1312,Z2158,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z561,Z4016,Z561,Z561⟩,Z1486,Z2273,Z3299⟩,⟨⟨Z751,Z4102,Z751,Z751⟩,Z1613,Z2429,Z3517⟩,⟨Z1057,(R (R Z1874 u5 5) u45 45),Z2759,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3874,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u7 Z1120 7),Z1958,Z2820⟩,⟨⟨Z431,(R Z3966 u114 114),Z431,Z431⟩,Z1389,(R (R Z2222 u105 105) u123 123),(R u59 Z3217 59)⟩,⟨⟨(R Z627 u69 69),(R Z4039 u45 45),(R Z627 u69 69),(R Z627 u69 69)⟩,Z1517,Z2356,Z3320⟩,⟨⟨Z854,Z4124,Z854,Z854⟩,Z1698,Z2469,Z3616⟩⟩,⟨⟨⟨Z190,Z3904,Z190,Z190⟩,Z1172,Z2011,Z2882⟩,⟨⟨Z471,Z3984,Z471,Z471⟩,(R u91 Z1410 91),Z2238,Z3265⟩,⟨⟨(R u70 Z668 70),(R Z4058 u117 117),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1537,Z2376,Z3380⟩,⟨⟨Z952,Z4143,Z952,Z952⟩,(R u115 Z1778 115),(R (R Z2566 u49 49) u58 58),Z3696⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z3926 u114 114),(R u7 Z286 7),(R u7 Z286 7)⟩,Z1210,Z2059,(R u59 (R u57 Z3000 57) 59)⟩,⟨⟨(R u91 Z519 91),(R Z4002 u114 114),(R u91 Z519 91),(R u91 Z519 91)⟩,(R (R Z1454 u25 25) u61 61),Z2260,Z3281⟩,⟨⟨(R u71 Z721 71),Z4089,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1575,Z2413,Z3443⟩,⟨⟨(R Z1002 u116 116),Z4165,(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1830,Z2667,Z3761⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3947,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R (R Z1319 u89 89) u122 122),(R (R Z2166 u105 105) u122 122),(R (R Z3179 u58 58) u61 61)⟩,⟨⟨Z569,Z4021,Z569,Z569⟩,Z1491,Z2311,Z3303⟩,⟨⟨Z760,(R Z4106 u114 114),Z760,Z760⟩,Z1621,Z2433,Z3546⟩,⟨Z1079,(R u6 Z1914 6),Z2767,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3832,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u70 Z1095 70),(R u6 Z1925 6),Z2794⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3955,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u91 Z1356 91),(R u59 Z2189 59),(R Z3184 u58 58)⟩,⟨⟨Z578,(R Z4027 u117 117),Z578,Z578⟩,Z1497,(R (R Z2328 u105 105) u125 125),Z3308⟩,⟨⟨Z777,Z4112,Z777,Z777⟩,Z1629,Z2450,Z3568⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3879,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1146 71),(R u71 Z1988 71),Z2840⟩,⟨⟨Z446,Z3973,Z446,Z446⟩,Z1394,Z2227,(R Z3235 u61 61)⟩,⟨⟨(R u6 Z638 6),Z4045,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1523,Z2361,Z3335⟩,⟨⟨Z882,Z4130,Z882,Z882⟩,Z1710,Z2482,Z3632⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3913,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1184,Z2025,Z2888⟩,⟨⟨Z481,Z3991,Z481,Z481⟩,Z1416,Z2243,Z3270⟩,⟨⟨(R u70 Z677 70),Z4077,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1562,Z2381,Z3405⟩,⟨⟨Z970,(R Z4149 u114 114),Z970,Z970⟩,Z1811,(R u115 Z2639 115),Z3713⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3934,(R u71 Z303 71),(R u71 Z303 71)⟩,(R (R Z1291 u25 25) u58 58),Z2135,(R u59 Z3058 59)⟩,⟨⟨Z550,Z4009,Z550,Z550⟩,(R (R Z1479 u89 89) u125 125),Z2265,Z3292⟩,⟨⟨(R u71 Z730 71),Z4094,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1587,Z2419,Z3500⟩,⟨Z1019,(R Z1846 u116 116),(R (R Z2725 u49 49) u61 61),Z3776⟩⟩⟩,⟨⟨⟨⟨Z35,Z3861,Z35,Z35⟩,(R u70 Z1102 70),(R u70 Z1941 70),(R (R Z2804 u114 114) u117 117)⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3959,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,(R (R u91 (R Z1372 u89 89) 91) u123 123),Z2203,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z4031,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,Z1509,Z2342,Z3313⟩,⟨⟨Z786,(R Z4116 u114 114),Z786,Z786⟩,Z1637,Z2460,Z3589⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3883,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1153 71),(R u71 Z1997 71),(R Z2856 u117 117)⟩,⟨⟨Z454,Z3977,Z454,Z454⟩,(R u91 Z1403 91),Z2231,Z3257⟩,⟨⟨(R u6 Z648 6),Z4050,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1529,Z2366,Z3352⟩,⟨⟨Z898,(R (R Z4135 u45 45) u117 117),Z898,Z898⟩,(R (R Z1742 u97 97) u114 114),Z2486,Z3656⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3918,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1193,Z2038,Z2901⟩,⟨⟨Z504,Z3995,Z504,Z504⟩,Z1421,Z2253,Z3274⟩,⟨⟨(R u7 Z694 7),(R Z4081 u45 45),(R u7 Z694 7),(R u7 Z694 7)⟩,(R u91 Z1566 91),Z2389,Z3425⟩,⟨⟨Z975,(R Z4158 u117 117),Z975,Z975⟩,Z1820,Z2660,Z3719⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3938,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1295 u58 58),(R Z2143 u58 58),Z3097⟩,⟨⟨Z556,Z4013,Z556,Z556⟩,Z1483,Z2269,Z3296⟩,⟨⟨Z745,Z4099,Z745,Z745⟩,Z1610,Z2424,Z3512⟩,⟨(R (R (R Z1053 u69 69) u81 81) u117 117),(R Z1850 u116 116),Z2755,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3866,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u7 Z1113 7),(R u70 Z1949 70),Z2810⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3963,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1386,(R (R Z2219 u105 105) u123 123),(R Z3210 u122 122)⟩,⟨⟨Z619,Z4036,Z619,Z619⟩,Z1513,Z2348,Z3317⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z4121,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,(R u1 Z1647 1),Z2466,Z3613⟩⟩,⟨⟨⟨Z187,Z3900,Z187,Z187⟩,Z1163,(R u71 Z2003 71),Z2869⟩,⟨⟨Z466,Z3981,Z466,Z466⟩,(R u91 Z1407 91),Z2235,(R Z3262 u123 123)⟩,⟨⟨(R u70 Z661 70),(R Z4054 u45 45),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1533,Z2371,Z3375⟩,⟨⟨(R u115 (R u91 Z933 91) 115),(R Z4139 u45 45),(R u115 (R u91 Z933 91) 115),(R u115 (R u91 Z933 91) 115)⟩,Z1748,(R (R Z2562 u49 49) u58 58),Z3663⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z3922 u45 45),(R u70 Z279 70),(R u70 Z279 70)⟩,Z1202,Z2049,Z2909⟩,⟨⟨(R u91 Z512 91),Z3999,(R u91 Z512 91),(R u91 Z512 91)⟩,(R (R Z1450 u25 25) u61 61),Z2257,Z3278⟩,⟨⟨(R u71 Z714 71),Z4086,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u91 Z1571 91),Z2410,Z3437⟩,⟨⟨(R Z999 u116 116),Z4162,(R Z999 u116 116),(R Z999 u116 116)⟩,Z1826,Z2664,Z3758⟩⟩,⟨⟨⟨Z315,Z3944,Z315,Z315⟩,(R Z1316 u89 89),Z2161,(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨⟨Z562,Z4018,Z562,Z562⟩,Z1487,Z2274,Z3300⟩,⟨⟨Z752,Z4103,Z752,Z752⟩,Z1614,Z2430,Z3524⟩,⟨(R u6 Z1060 6),Z1880,Z2760,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3875,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u7 Z1126 7),(R u7 Z1962 7),Z2821⟩,⟨⟨Z433,(R Z3969 u117 117),Z433,Z433⟩,Z1390,Z2223,(R u59 Z3228 59)⟩,⟨⟨(R Z628 u69 69),Z4040,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1518,Z2357,Z3321⟩,⟨⟨Z856,(R Z4125 u114 114),Z856,Z856⟩,Z1701,Z2470,Z3617⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3905,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1174,Z2016,Z2883⟩,⟨⟨Z472,Z3987,Z472,Z472⟩,(R u91 Z1411 91),Z2239,Z3266⟩,⟨⟨(R u70 Z670 70),Z4059,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1538,Z2377,Z3382⟩,⟨⟨Z960,Z4144,Z960,Z960⟩,(R u115 Z1780 115),(R Z2567 u58 58),Z3707⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z3929 u117 117),(R u7 Z287 7),(R u7 Z287 7)⟩,Z1212,Z2060,(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨Z522,(R Z4005 u117 117),Z522,Z522⟩,Z1462,Z2261,Z3282⟩,⟨⟨(R u71 Z723 71),Z4090,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1576,Z2414,Z3445⟩,⟨⟨(R Z1003 u116 116),Z4166,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1832,Z2704,Z3762⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3948,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R (R Z1320 u89 89) u122 122),(R (R Z2167 u105 105) u122 122),(R (R Z3180 u58 58) u61 61)⟩,⟨⟨Z574,Z4022,Z574,Z574⟩,Z1492,(R (R Z2323 u105 105) u125 125),Z3304⟩,⟨⟨Z761,(R Z4108 u117 117),Z761,Z761⟩,Z1622,Z2434,Z3550⟩,⟨(R u70 Z1086 70),(R u6 Z1918 6),Z2768,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3854,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u70 Z1097 70),(R u70 Z1935 70),(R (R Z2800 u114 114) u117 117)⟩,⟨⟨Z368,Z3956,Z368,Z368⟩,(R u91 Z1365 91),(R u59 Z2190 59),Z3198⟩,⟨⟨Z579,Z4028,Z579,Z579⟩,Z1499,Z2329,Z3309⟩,⟨⟨Z778,Z4113,Z778,Z778⟩,Z1634,Z2456,Z3569⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3880,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1148 71),(R u71 Z1991 71),Z2841⟩,⟨⟨Z450,Z3974,Z450,Z450⟩,Z1395,Z2228,Z3245⟩,⟨⟨(R u6 Z642 6),Z4046,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1525,Z2362,Z3337⟩,⟨⟨(R (R Z894 u81 81) u114 114),Z4131,(R (R Z894 u81 81) u114 114),(R (R Z894 u81 81) u114 114)⟩,Z1715,Z2483,Z3635⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3914,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1186,Z2028,Z2889⟩,⟨⟨Z487,Z3992,Z487,Z487⟩,Z1417,Z2250,Z3271⟩,⟨⟨(R u70 Z679 70),Z4078,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1563,Z2382,Z3412⟩,⟨⟨Z972,(R Z4150 u114 114),Z972,Z972⟩,Z1812,(R (R (R u115 Z2645 115) u116 116) u123 123),Z3715⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3935,(R u71 Z308 71),(R u71 Z308 71)⟩,(R (R Z1292 u25 25) u58 58),(R (R Z2138 u41 41) u58 58),(R u59 Z3059 59)⟩,⟨⟨Z551,Z4010,Z551,Z551⟩,(R (R Z1480 u89 89) u125 125),Z2266,Z3293⟩,⟨⟨(R u71 Z732 71),(R Z4095 u114 114),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1598,Z2420,Z3501⟩,⟨Z1022,Z1847,(R (R Z2726 u49 49) u61 61),Z3778⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3862,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u70 Z1103 70),(R u70 Z1944 70),Z2806⟩,⟨⟨(R u65 Z396 65),Z3960,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R u91 Z1373 91) u123 123),Z2205,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z613,Z4032,Z613,Z613⟩,Z1510,Z2343,Z3314⟩,⟨⟨Z787,(R Z4118 u117 117),Z787,Z787⟩,Z1638,Z2461,Z3591⟩⟩,⟨⟨⟨Z161,Z3884,Z161,Z161⟩,(R u71 Z1155 71),(R u71 Z1999 71),Z2859⟩,⟨⟨Z457,Z3978,Z457,Z457⟩,(R u91 Z1404 91),Z2232,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u6 Z650 6),Z4051,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1530,Z2367,Z3353⟩,⟨⟨(R (R Z924 u27 27) u51 51),(R Z4136 u45 45),(R (R Z924 u27 27) u51 51),(R (R Z924 u27 27) u51 51)⟩,(R (R Z1743 u97 97) u114 114),Z2487,Z3658⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3919,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1194,Z2042,(R Z2906 u116 116)⟩,⟨⟨(R u91 Z506 91),Z3996,(R u91 Z506 91),(R u91 Z506 91)⟩,Z1427,Z2254,Z3275⟩,⟨⟨(R u7 Z701 7),Z4082,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u91 Z1567 91),Z2390,Z3433⟩,⟨⟨Z976,(R Z4159 u117 117),Z976,Z976⟩,Z1823,Z2661,Z3724⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3940,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1306,Z2154,(R (R (R Z3099 u116 116) u122 122) u123 123)⟩,⟨⟨Z557,Z4014,Z557,Z557⟩,Z1484,Z2271,Z3297⟩,⟨⟨Z746,Z4100,Z746,Z746⟩,Z1611,Z2425,Z3514⟩,⟨(R (R (R Z1055 u69 69) u81 81) u117 117),(R Z1851 u116 116),Z2757,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3868,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u7 Z1116 7),(R u70 Z1950 70),Z2814⟩,⟨⟨Z421,Z3964,Z421,Z421⟩,Z1387,(R (R Z2220 u105 105) u123 123),Z3211⟩,⟨⟨Z622,Z4037,Z622,Z622⟩,Z1514,(R Z2351 u45 45),Z3318⟩,⟨⟨Z845,Z4122,Z845,Z845⟩,Z1693,Z2467,Z3614⟩⟩,⟨⟨⟨Z188,Z3901,Z188,Z188⟩,Z1168,(R u71 Z2004 71),Z2880⟩,⟨⟨Z468,Z3982,Z468,Z468⟩,(R u91 Z1408 91),Z2236,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u70 Z664 70),Z4055,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1534,Z2372,Z3376⟩,⟨⟨(R u115 (R u91 Z942 91) 115),(R Z4140 u114 114),(R u115 (R u91 Z942 91) 115),(R u115 (R u91 Z942 91) 115)⟩,Z1751,(R (R Z2563 u49 49) u58 58),Z3670⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3924,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1204,Z2051,(R Z2910 u116 116)⟩,⟨⟨Z513,Z4000,Z513,Z513⟩,(R (R Z1451 u25 25) u61 61),Z2258,Z3279⟩,⟨⟨(R u71 Z717 71),Z4087,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u91 Z1572 91),Z2411,Z3439⟩,⟨⟨(R Z1000 u116 116),Z4163,(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1827,Z2665,Z3759⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3945,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R (R Z1317 u89 89) u122 122),(R (R Z2164 u105 105) u122 122),(R (R Z3103 u116 116) u123 123)⟩,⟨⟨Z563,Z4019,Z563,Z563⟩,Z1488,Z2275,Z3301⟩,⟨⟨Z755,(R Z4104 u45 45),Z755,Z755⟩,Z1617,Z2431,Z3531⟩,⟨(R u6 Z1067 6),(R (R (R Z1901 u69 69) u97 97) u117 117),Z2762,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3876,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1139 71),(R u7 Z1965 7),(R u115 Z2837 115)⟩,⟨⟨Z434,(R Z3970 u117 117),Z434,Z434⟩,Z1391,Z2224,(R u59 Z3229 59)⟩,⟨⟨(R Z630 u69 69),(R Z4041 u114 114),(R Z630 u69 69),(R Z630 u69 69)⟩,Z1519,Z2358,Z3322⟩,⟨⟨Z858,(R Z4127 u117 117),Z858,Z858⟩,Z1704,Z2472,Z3618⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3906,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1176,Z2019,Z2884⟩,⟨⟨Z473,Z3988,Z473,Z473⟩,Z1412,Z2240,Z3267⟩,⟨⟨(R u70 Z673 70),Z4060,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1543,Z2378,Z3384⟩,⟨⟨Z961,Z4145,Z961,Z961⟩,(R u115 Z1789 115),(R u115 (R u113 Z2632 113) 115),Z3708⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z3930 u117 117),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1213,Z2061,(R u59 (R u57 Z3011 57) 59)⟩,⟨⟨Z527,(R Z4006 u117 117),Z527,Z527⟩,(R (R Z1476 u89 89) u125 125),Z2262,Z3283⟩,⟨⟨(R u71 Z726 71),Z4091,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u91 Z1578 91),Z2415,Z3446⟩,⟨⟨Z1004,Z4167,Z1004,Z1004⟩,Z1834,(R (R Z2721 u49 49) u61 61),Z3763⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3952,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1321 u122 122),(R (R Z2168 u105 105) u122 122),(R (R Z3181 u58 58) u61 61)⟩,⟨⟨Z575,(R Z4023 u45 45),Z575,Z575⟩,Z1493,(R (R Z2325 u105 105) u125 125),Z3305⟩,⟨⟨Z771,Z4109,Z771,Z771⟩,Z1623,Z2435,Z3563⟩,⟨(R u70 Z1089 70),(R u6 Z1920 6),Z2770,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3859,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u70 Z1099 70),(R u70 Z1938 70),(R (R Z2801 u114 114) u117 117)⟩,⟨⟨(R u1 Z370 1),Z3957,(R u1 Z370 1),(R u1 Z370 1)⟩,(R (R u91 (R Z1370 u89 89) 91) u123 123),(R Z2192 u41 41),Z3200⟩,⟨⟨Z580,Z4029,Z580,Z580⟩,Z1500,Z2340,Z3310⟩,⟨⟨Z781,(R Z4114 u45 45),Z781,Z781⟩,Z1635,Z2458,Z3570⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3881,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1150 71),(R u71 Z1993 71),(R u115 Z2849 115)⟩,⟨⟨Z451,Z3975,Z451,Z451⟩,(R Z1400 u27 27),Z2229,Z3246⟩,⟨⟨(R u6 Z644 6),Z4047,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1526,Z2363,Z3339⟩,⟨⟨(R (R Z895 u81 81) u114 114),(R Z4132 u45 45),(R (R Z895 u81 81) u114 114),(R (R Z895 u81 81) u114 114)⟩,Z1718,Z2484,Z3653⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3916,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1187,Z2034,Z2893⟩,⟨⟨(R Z500 u27 27),Z3993,(R Z500 u27 27),(R Z500 u27 27)⟩,Z1419,Z2251,Z3272⟩,⟨⟨Z686,Z4079,Z686,Z686⟩,Z1564,Z2387,Z3415⟩,⟨⟨Z973,(R Z4151 u114 114),Z973,Z973⟩,Z1817,Z2658,Z3716⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3936,(R u71 Z309 71),(R u71 Z309 71)⟩,(R (R Z1293 u25 25) u58 58),(R (R Z2140 u41 41) u58 58),(R u59 Z3060 59)⟩,⟨⟨Z552,Z4011,Z552,Z552⟩,Z1481,Z2267,Z3294⟩,⟨⟨Z735,(R Z4097 u117 117),Z735,Z735⟩,Z1604,Z2421,Z3509⟩,⟨(R Z1025 u5 5),(R Z1848 u116 116),Z2753,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3863,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1105,(R u70 Z1946 70),Z2808⟩,⟨⟨(R u65 Z399 65),(R Z3961 u45 45),(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R u91 (R Z1374 u89 89) 91) u123 123),Z2214,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z616,Z4034,Z616,Z616⟩,Z1511,Z2345,Z3315⟩,⟨⟨Z789,Z4119,Z789,Z789⟩,Z1639,Z2462,Z3593⟩⟩,⟨⟨⟨Z163,Z3897,Z163,Z163⟩,(R u71 Z1156 71),(R u71 Z2000 71),Z2861⟩,⟨⟨Z460,Z3979,Z460,Z460⟩,(R u91 Z1405 91),Z2233,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u6 Z651 6),Z4052,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1531,Z2368,Z3372⟩,⟨⟨(R u91 Z929 91),(R Z4137 u45 45),(R u91 Z929 91),(R u91 Z929 91)⟩,(R (R Z1744 u97 97) u114 114),Z2553,Z3660⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3920,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1196,Z2043,(R Z2907 u116 116)⟩,⟨⟨Z507,(R Z3997 u45 45),Z507,Z507⟩,Z1428,Z2255,Z3276⟩,⟨⟨(R u7 Z703 7),(R Z4083 u114 114),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1569,Z2392,Z3434⟩,⟨⟨Z977,(R Z4160 u117 117),Z977,Z977⟩,Z1824,Z2662,Z3746⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3942,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1307,Z2156,(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨⟨Z560,Z4015,Z560,Z560⟩,Z1485,Z2272,Z3298⟩,⟨⟨Z749,Z4101,Z749,Z749⟩,Z1612,Z2427,Z3515⟩,⟨(R (R (R Z1056 u69 69) u81 81) u117 117),Z1852,Z2758,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3873,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u7 Z1118 7),(R u70 Z1951 70),Z2815⟩,⟨⟨Z425,(R Z3965 u114 114),Z425,Z425⟩,Z1388,(R Z2221 u123 123),(R u59 Z3216 59)⟩,⟨⟨Z625,Z4038,Z625,Z625⟩,Z1516,(R Z2354 u45 45),Z3319⟩,⟨⟨Z849,(R Z4123 u45 45),Z849,Z849⟩,Z1696,Z2468,Z3615⟩⟩,⟨⟨⟨Z189,Z3902,Z189,Z189⟩,Z1170,Z2005,Z2881⟩,⟨⟨Z469,Z3983,Z469,Z469⟩,(R u91 Z1409 91),Z2237,Z3264⟩,⟨⟨(R u70 Z667 70),(R Z4056 u114 114),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1536,Z2374,Z3378⟩,⟨⟨Z951,(R Z4142 u117 117),Z951,Z951⟩,Z1777,(R (R Z2565 u49 49) u58 58),Z3690⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z3925 u114 114),(R u7 Z285 7),(R u7 Z285 7)⟩,Z1207,Z2054,(R Z2911 u116 116)⟩,⟨⟨(R u91 Z516 91),(R Z4001 u114 114),(R u91 Z516 91),(R u91 Z516 91)⟩,(R (R Z1453 u25 25) u61 61),Z2259,Z3280⟩,⟨⟨(R u71 Z720 71),Z4088,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u91 Z1573 91),Z2412,Z3441⟩,⟨⟨(R Z1001 u116 116),Z4164,(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1829,Z2666,Z3760⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3946,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R (R Z1318 u89 89) u122 122),(R Z2165 u105 105),Z3158⟩,⟨⟨Z564,Z4020,Z564,Z564⟩,Z1490,Z2306,Z3302⟩,⟨⟨Z758,Z4105,Z758,Z758⟩,Z1618,Z2432,Z3545⟩,⟨(R u6 Z1071 6),(R u6 Z1912 6),Z2764,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3877,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1142 71),(R u7 Z1968 7),(R u115 Z2838 115)⟩,⟨⟨Z437,Z3971,Z437,Z437⟩,Z1392,Z2225,(R u59 Z3230 59)⟩,⟨⟨Z633,(R Z4043 u117 117),Z633,Z633⟩,Z1520,Z2359,Z3331⟩,⟨⟨Z860,Z4128,Z860,Z860⟩,Z1705,Z2473,Z3619⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3908,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1178,Z2022,Z2885⟩,⟨⟨Z474,Z3989,Z474,Z474⟩,Z1413,Z2241,Z3268⟩,⟨⟨(R u70 Z674 70),Z4061,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1544,Z2379,Z3385⟩,⟨⟨Z962,Z4146,Z962,Z962⟩,(R Z1794 u97 97),(R u115 (R u113 Z2633 113) 115),Z3710⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3932,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1214,Z2062,Z3052⟩,⟨⟨Z540,Z4007,Z540,Z540⟩,(R (R Z1477 u89 89) u125 125),Z2263,Z3284⟩,⟨⟨(R u71 Z727 71),Z4092,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u91 Z1579 91),Z2416,Z3472⟩,⟨Z1006,Z1836,(R (R Z2722 u49 49) u61 61),Z3764⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3953,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u91 Z1353 91),(R Z2169 u122 122),(R Z3182 u61 61)⟩,⟨⟨Z576,Z4024,Z576,Z576⟩,Z1494,(R Z2326 u125 125),Z3306⟩,⟨⟨Z772,Z4110,Z772,Z772⟩,Z1624,Z2437,Z3564⟩,⟨(R u70 Z1091 70),(R u6 Z1923 6),Z2771,Z3830⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474030 ok2474030)
