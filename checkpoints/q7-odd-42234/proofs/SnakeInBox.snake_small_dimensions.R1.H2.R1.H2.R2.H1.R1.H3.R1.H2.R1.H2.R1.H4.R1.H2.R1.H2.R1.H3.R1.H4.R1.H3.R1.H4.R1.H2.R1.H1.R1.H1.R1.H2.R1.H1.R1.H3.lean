import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3473749) (lf 286739) (lf 286739)) (node (lf 15906218155) (lf 128657222615126) (lf 15906218155) (lf 15906218155)) (lf 5436448837) (lf 132507057873125)) (node (node (lf 139273) (lf 3383707) (lf 139273) (lf 139273)) (lf 66524279136297) (lf 52232641372183) (lf 141303419347153)) (node (node (lf 14698143899) (lf 15436144742) (lf 14698143899) (lf 14698143899)) (lf 17114325151) (lf 1135028616763703452) (lf 1153061708313116862)) (node (node (lf 125355601207428) (lf 125355600674856) (lf 125355601207428) (lf 125355601207428)) (lf 56630687899719) (lf 130857454854342) (lf 3211553))) (node (node (node (lf 1105927) (lf 3408225) (lf 1105927) (lf 1105927)) (node (lf 11879702695) (lf 138553766936676) (lf 11879702695) (lf 11879702695)) (lf 8707854109071898132676) (lf 9298240007368016167116)) (node (node (lf 46732801155093) (lf 12885426181) (lf 46732801155093) (lf 46732801155093)) (lf 105565532782744) (lf 119311441764505) (lf 206716307046456)) (node (node (lf 14832345237) (lf 1187892) (lf 14832345237) (lf 14832345237)) (lf 141300197728433) (lf 122610245099727) (lf 3162371)) (node (node (lf 126455112851590) (lf 1966132) (lf 126455112851590) (lf 126455112851590)) (lf 127008023109831) (lf 13282196222757233557544) (lf 3309873))) (node (node (node (lf 7379382255801213173892) (lf 3309929) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 132503030849709) (lf 139654889193596) (lf 132503030849709) (lf 132503030849709)) (lf 16040714443) (lf 140203907735787)) (node (node (lf 84022336846697872777953286) (lf 1966085) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 35738221977645) (lf 122610379350171) (lf 1040491)) (node (node (lf 12819095703) (lf 15436226662) (lf 12819095703) (lf 12819095703)) (lf 1613893) (lf 1585318752055590944) (lf 3227913)) (node (node (lf 101716168335497) (lf 109964048269376) (lf 101716168335497) (lf 101716168335497)) (lf 128106595147973) (lf 128108474212521) (lf 3277119))) (node (node (node (lf 253969) (lf 3473785) (lf 253969) (lf 253969)) (lf 1387139475112755220) (lf 1080978823225868432) (lf 9372026984762366017710)) (node (node (lf 119307817394325) (lf 1105972) (lf 119307817394325) (lf 119307817394325)) (lf 1135012671898615964) (lf 6241820749) (lf 139104060407996)) (node (node (lf 864779649745649808) (lf 117657945423896) (lf 864779649745649808) (lf 864779649745649808)) (lf 125907840311491) (lf 129757943210148) (lf 3178773)) (node (node (lf 11745468587) (lf 16107765832) (lf 11745468587) (lf 11745468587)) (lf 8560262142083443753096) (lf 131407546245291) (lf 3211591)))) (node (node (node (node (lf 1597573) (lf 3408215) (lf 1597573) (lf 1597573)) (node (lf 12684992677) (lf 139652339056726) (lf 12684992677) (lf 12684992677)) (lf 7315497029) (lf 139104127639781)) (node (node (lf 1187977) (lf 1106053) (lf 1187977) (lf 1187977)) (lf 66524816023605) (lf 188022327394326) (lf 132506789224625)) (node (node (lf 6241394717) (lf 1966215) (lf 6241394717) (lf 6241394717)) (lf 35738356260897) (lf 6376087639) (lf 141304359002305)) (node (node (lf 56627600613411) (lf 136350717116456) (lf 56627600613411) (lf 56627600613411)) (lf 56630687948871) (lf 130857387475110) (lf 3457315))) (node (node (node (lf 581639) (lf 3375461) (lf 581639) (lf 581639)) (node (lf 12819226795) (lf 136354877866086) (lf 12819226795) (lf 12819226795)) (lf 6376005711) (lf 9298226494919463764140)) (node (node (lf 117108525703317) (lf 14227767301) (lf 117108525703317) (lf 117108525703317)) (lf 1564861) (lf 136903762026697) (lf 141303956185273)) (node (node (lf 2214846487) (lf 12886089792) (lf 2214846487) (lf 2214846487)) (lf 9445602264933595545776) (lf 140202699612319) (lf 3227907)) (node (node (lf 26940786663433) (lf 12885426230) (lf 26940786663433) (lf 26940786663433)) (lf 8486466157489772093574) (lf 128108608659625) (lf 3473717))) (node (node (node (lf 630801) (lf 3309933) (lf 630801) (lf 630801)) (lf 106114751766697) (lf 8781650092566125297862) (lf 132507192058063)) (node (node (lf 117657945956486) (lf 16912449541) (lf 117657945956486) (lf 117657945956486)) (lf 68723570810925) (lf 122060556427418) (lf 2072701)) (node (node (lf 1318945) (lf 1966225) (lf 1318945) (lf 1318945)) (lf 55530505150531) (lf 59930430971941) (lf 3195149)) (node (node (lf 128104447385737) (lf 125357211287616) (lf 128104447385737) (lf 128104447385737)) (lf 119310502125705) (lf 136904835670185) (lf 3408193))) (node (node (node (lf 9961593105864873607174) (lf 3187075) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1396149973103861782) (lf 186923151433748) (lf 9372022478413690945710)) (node (node (lf 119309428072601) (lf 12886007872) (lf 119309428072601) (lf 119309428072601)) (lf 69823350956087) (lf 8389369885) (lf 8523735103)) (node (node (lf 1351717) (lf 128653061865496) (lf 1351717) (lf 1351717)) (lf 125908377215173) (lf 1892455) (lf 3162391)) (node (node (lf 128654538801323) (lf 117661971955796) (lf 128654538801323) (lf 128654538801323)) (lf 113813212455107) (lf 130857723322538) (lf 3457353)))) (node (node (node (node (lf 73733) (lf 3539287) (lf 73733) (lf 73733)) (node (lf 1433647) (lf 16107913306) (lf 1433647) (lf 1433647)) (lf 14832738507) (lf 139104127639725)) (node (node (lf 1543675923) (lf 10200743941) (lf 1543675923) (lf 1543675923)) (lf 35737953443865) (lf 122609976533143) (lf 8892402629997261095088)) (node (node (lf 10805813403) (lf 16912539772) (lf 10805813403) (lf 10805813403)) (lf 11806208975238779568160) (lf 6376054863) (lf 141304224751857)) (node (node (lf 30239724199971) (lf 12885426228) (lf 30239724199971) (lf 30239724199971)) (lf 118210990497987) (lf 57731273498665) (lf 3375401))) (node (node (node (lf 1630343) (lf 3506533) (lf 1630343) (lf 1630343)) (node (lf 16040583343) (lf 136355146301546) (lf 16040583343) (lf 16040583343)) (lf 7449862223) (lf 61030076833871)) (node (node (lf 30238247673875) (lf 14630469637) (lf 30238247673875) (lf 30238247673875)) (lf 1548443) (lf 1117012018962530504) (lf 140754200363192)) (node (node (lf 6375858207) (lf 14228267092) (lf 6375858207) (lf 6375858207)) (lf 9445602263833815416992) (lf 1144036915530023070) (lf 3416479)) (node (node (lf 89464347826474012186542088) (lf 14630469686) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 40136939708425) (lf 136904835915977) (lf 3408183))) (node (node (node (lf 1679505) (lf 3309935) (lf 1679505) (lf 1679505)) (lf 7084346957107568115856) (lf 5436448841) (lf 140203773485287)) (node (node (lf 10330428900450345598996) (lf 1187847) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 11658900734476825231388) (lf 1810525) (lf 1711436585126035516)) (node (node (lf 2214830105) (lf 16912621692) (lf 2214830105) (lf 2214830105)) (lf 55531042054213) (lf 1603340847951945764) (lf 3326221)) (node (node (lf 8560118009301034123428) (lf 136352327729216) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 128107668906181) (lf 9150634525732254580904) (lf 3547567))) (node (node (node (lf 1302663) (lf 3375485) (lf 1302663) (lf 1302663)) (lf 35737953558581) (lf 121510599237781) (lf 132507192107185)) (node (node (lf 7969822186296669536392) (lf 14228185172) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 69823216672799) (lf 139103053766869) (lf 141304358887647)) (node (node (lf 55528894275619) (lf 139648178307096) (lf 55528894275619) (lf 55528894275619)) (lf 8412670170696942895236) (lf 1612349146718330918) (lf 3375385)) (node (node (lf 4094042157) (lf 128657088397396) (lf 4094042157) (lf 4094042157)) (lf 120410416439491) (lf 1941613) (lf 3293515)))) (node (node (node (node (lf 1122437) (lf 3211615) (lf 1122437) (lf 1122437)) (node (lf 4228243495) (lf 126459138850916) (lf 4228243495) (lf 4228243495)) (lf 15906513101) (lf 139104396091597)) (node (node (lf 46731190509587) (lf 425989) (lf 46731190509587) (lf 46731190509587)) (lf 106115288604825) (lf 999917878962077846) (lf 2039929)) (node (node (lf 10805813397) (lf 10201735192) (lf 10805813397) (lf 10805813397)) (lf 106115691389105) (lf 8523603999) (lf 1157564759124410560)) (node (node (lf 88858040197222780681601030) (lf 14630469684) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 127008023060679) (lf 66527500738633) (lf 3522857))) (node (node (node (lf 79791760533807327459983364) (lf 3424615) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11215841098488869093392) (lf 16913399932) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 14966989007) (lf 13503584176538450182190)) (node (node (lf 47832447000599) (lf 15435874309) (lf 47832447000599) (lf 47832447000599)) (lf 12819194011) (lf 1117012018828214424) (lf 1153058409375531192)) (node (node (lf 14966595743) (lf 14630920282) (lf 14966595743) (lf 14966595743)) (lf 13356277955) (lf 6241787937) (lf 3547567)) (node (node (lf 92919941079177) (lf 1966134) (lf 92919941079177) (lf 92919941079177)) (lf 12101532530700077023300) (lf 132506789388489) (lf 3522871))) (node (node (node (lf 1417373) (lf 3375481) (lf 1417373) (lf 1417373)) (lf 33538661720085) (lf 132505178579145) (lf 140203773485231)) (node (node (lf 88520954929301) (lf 10201653272) (lf 88520954929301) (lf 88520954929301)) (lf 16980091053) (lf 6241869853) (lf 139104127525053)) (node (node (lf 106113677910173) (lf 10200973336) (lf 106113677910173) (lf 106113677910173)) (lf 112713432342723) (lf 130307766132933) (lf 3260687)) (node (node (lf 8560118009301034107016) (lf 119860189937736) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 7969930299079227113608) (lf 7449976939) (lf 3178821))) (node (node (node (lf 1695903) (lf 3473789) (lf 1695903) (lf 1695903)) (lf 35737953558569) (lf 120960776315028) (lf 141303419363537)) (node (node (lf 1270064574955225115) (lf 14630838362) (lf 1270064574955225115) (lf 1270064574955225115)) (lf 17114341567) (lf 139103053717709) (lf 140754603065566)) (node (node (lf 55528894341157) (lf 109962437656616) (lf 55528894341157) (lf 55528894341157)) (lf 47833655337027) (lf 1612349146650951718) (lf 3522841)) (node (node (lf 7315365933) (lf 139652204838996) (lf 7315365933) (lf 7315365933)) (lf 981897982156300482) (lf 68726792429645) (lf 3342673))))) (node (node (node (node (node (lf 548883) (lf 3490133) (lf 548883) (lf 548883)) (node (lf 11879686309) (lf 16107880534) (lf 11879686309) (lf 11879686309)) (lf 6241787981) (lf 139104396091627)) (node (node (lf 270353) (lf 3441023) (lf 270353) (lf 270353)) (lf 66524279136281) (lf 188022797295686) (lf 141303419347121)) (node (node (lf 119857371906203) (lf 15704342535) (lf 119857371906203) (lf 119857371906203)) (lf 1144019871287591070) (lf 1135028616763637916) (lf 140203706269886)) (node (node (lf 125355869642884) (lf 126455112319016) (lf 125355869642884) (lf 125355869642884)) (lf 47834057990211) (lf 130857454854310) (lf 3244321))) (node (node (node (lf 73735) (lf 3440993) (lf 73735) (lf 73735)) (node (lf 12819243183) (lf 139653278580836) (lf 12819243183) (lf 12819243183)) (lf 1695823) (lf 9298240007368016167084)) (node (node (lf 46732801187861) (lf 12885991488) (lf 46732801187861) (lf 46732801187861)) (lf 136352328261800) (lf 136903762043081) (lf 206716307046456)) (node (node (lf 14832607389) (lf 442385) (lf 14832607389) (lf 14832607389)) (lf 141300197695665) (lf 140202699612375) (lf 3187075)) (node (node (lf 126455515504774) (lf 16643981364) (lf 126455515504774) (lf 126455515504774)) (lf 7896134315035445444742) (lf 132506789404901) (lf 3375413))) (node (node (node (lf 7379454313395251101828) (lf 3391851) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 106114751783081) (lf 14966972615) (lf 132507192090831)) (node (node (lf 84023517438318590189256710) (lf 1966213) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 35738221977629) (lf 121510733373595) (lf 1040475)) (node (node (lf 14966579351) (lf 15704342545) (lf 14966579351) (lf 14966579351)) (lf 46734143692867) (lf 193520355377184) (lf 3293449)) (node (node (lf 128105521160359) (lf 116561118134336) (lf 128105521160359) (lf 128105521160359)) (lf 119311039013063) (lf 136905372803273) (lf 3309887))) (node (node (node (lf 385041) (lf 3506553) (lf 385041) (lf 385041)) (lf 34638307581975) (lf 1744981) (lf 8855513644349823500462)) (node (node (lf 101715094446217) (lf 442375) (lf 101715094446217) (lf 101715094446217)) (lf 1564735) (lf 8389369941) (lf 1153060608667254972)) (node (node (lf 864779649611399312) (lf 119856968712216) (lf 864779649611399312) (lf 864779649611399312)) (lf 125908377182403) (lf 1062977070777794724) (lf 3195157)) (node (node (lf 129204361732267) (lf 136352864600136) (lf 129204361732267) (lf 129204361732267)) (lf 1663051) (lf 130307900137643) (lf 3227975)))) (node (node (node (node (lf 1597575) (lf 3424599) (lf 1597575) (lf 1597575)) (node (lf 15906218149) (lf 125358956118106) (lf 15906218149) (lf 15906218149)) (lf 7315628109) (lf 130307900350669)) (node (node (lf 1319057) (lf 1187845) (lf 1319057) (lf 1319057)) (lf 31339638497305) (lf 1540282755446259734) (lf 141303419117745)) (node (node (lf 4093878293) (lf 16643981319) (lf 4093878293) (lf 4093878293)) (lf 35738356162593) (lf 6376087631) (lf 141304358969585)) (node (node (lf 30239724216359) (lf 138549740404776) (lf 30239724216359) (lf 30239724216359)) (lf 98530627489893313900199942) (lf 1908841) (lf 3326245))) (node (node (node (lf 1122439) (lf 3391845) (lf 1122439) (lf 1122439)) (node (lf 16040452267) (lf 138553901154406) (lf 16040452267) (lf 16040452267)) (lf 7449747535) (lf 9298240007367613317292)) (node (node (lf 85772108734596) (lf 14228168788) (lf 85772108734596) (lf 85772108734596)) (lf 12819341483) (lf 119311307448473) (lf 141303956054201)) (node (node (lf 4228128799) (lf 13422362641) (lf 4228128799) (lf 4228128799)) (lf 9445602264933595545760) (lf 140202699579599) (lf 3293443)) (node (node (lf 57727649128487) (lf 13422362678) (lf 57727649128487) (lf 57727649128487)) (lf 8486466157489704943750) (lf 136905372803303) (lf 3506485))) (node (node (node (lf 9887797121271134814212) (lf 3342701) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 132503030833321) (lf 1712209) (lf 132507192058031)) (node (node (lf 963857191877664902) (lf 16912523388) (lf 963857191877664902) (lf 963857191877664902)) (lf 68723570810909) (lf 999920078253801626) (lf 8389501021)) (node (node (lf 2214846489) (lf 16643981329) (lf 2214846489) (lf 2214846489)) (lf 55531042021443) (lf 57731139018789) (lf 3244301)) (node (node (lf 128105521225897) (lf 126456722931776) (lf 128105521225897) (lf 128105521225897)) (lf 128106595147913) (lf 9150666052579048063176) (lf 3440961))) (node (node (node (lf 1302673) (lf 3195259) (lf 1302673) (lf 1302673)) (lf 1396146674501730326) (lf 186922681532436) (lf 132507192107241)) (node (node (lf 6789122479188201341064) (lf 13422362631) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 69823350956079) (lf 68725718556749) (lf 8523604031)) (node (node (lf 29139809902627) (lf 16107372568) (lf 29139809902627) (lf 29139809902627)) (lf 125908377247941) (lf 57731273252903) (lf 3211543)) (node (node (lf 1417261) (lf 119860995244116) (lf 1417261) (lf 1417261)) (lf 120410282221763) (lf 1071986469458493610) (lf 3490121)))) (node (node (node (node (lf 172037) (lf 3391835) (lf 172037) (lf 172037)) (node (lf 3288719399) (lf 136354072559706) (lf 3288719399) (lf 3288719399)) (lf 15906480331) (lf 139104396091621)) (node (node (lf 1234000593027235859) (lf 10201636888) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 66524816023593) (lf 122060287959238) (lf 9445818464107209818288)) (node (node (lf 10537361557) (lf 17046683655) (lf 10537361557) (lf 10537361557)) (lf 11806208975238511067168) (lf 8523604055) (lf 141304224751809)) (node (node (lf 56628003266595) (lf 13422362676) (lf 56628003266595) (lf 56628003266595)) (lf 127007083520195) (lf 66527500755017) (lf 3408169))) (node (node (node (lf 1122313) (lf 3539301) (lf 1122313) (lf 1122313)) (node (lf 8781505959783715651750) (lf 138554169589866) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 100949364644900102929465414) (lf 61030076833839)) (node (node (lf 47830433718291) (lf 14630821978) (lf 47830433718291) (lf 47830433718291)) (lf 12684976283) (lf 977398781112287384) (lf 140754200232120)) (node (node (lf 10805829787) (lf 14362001425) (lf 10805829787) (lf 10805829787)) (lf 1597507) (lf 1144036915261587614) (lf 3449251)) (node (node (lf 89464347826477860678582280) (lf 15301640246) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 44535120453641) (lf 136904835915945) (lf 3424567))) (node (node (node (lf 1286277) (lf 3342703) (lf 1286277) (lf 1286277)) (lf 8855234388183685070992) (lf 12396576851988690042896) (lf 131407411994831)) (node (node (lf 10330428896601853558792) (lf 1105937) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 12953559213) (lf 6241869909) (lf 141304224653533)) (node (node (lf 4362346525) (lf 17046683665) (lf 4362346525) (lf 4362346525)) (lf 55531042086981) (lf 1603338648727093284) (lf 3162383)) (node (node (lf 8560081976655523119240) (lf 138551351017536) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 119310502109321) (lf 9150666052579047833768) (lf 3391811))) (node (node (node (lf 1433735) (lf 3391869) (lf 1433735) (lf 1433735)) (lf 31339772813353) (lf 121510330671253) (lf 141303419363561)) (node (node (lf 7969822190145161576584) (lf 14362001415) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 11732696719620923834398) (lf 121510733455517) (lf 141304358887615)) (node (node (lf 29140078370853) (lf 11274715176) (lf 29140078370853) (lf 29140078370853)) (lf 8412670172895966150788) (lf 13208364209916567142438) (lf 3408153)) (node (node (lf 7315267629) (lf 16107864148) (lf 7315267629) (lf 7315267629)) (lf 129206509461699) (lf 68726792478821) (lf 3440975)))) (node (node (node (node (lf 1220741) (lf 3277151) (lf 1220741) (lf 1220741)) (node (lf 7449468967) (lf 128658162139236) (lf 7449468967) (lf 7449468967)) (lf 14832738501) (lf 139104396091565)) (node (node (lf 46732801122323) (lf 1089588) (lf 46732801122323) (lf 46732801122323)) (lf 136902151184553) (lf 122060220711062) (lf 25233924200)) (node (node (lf 12684894365) (lf 11274616849) (lf 12684894365) (lf 12684894365)) (lf 141300197744825) (lf 52232909938767) (lf 1157564759124345024)) (node (node (lf 88859811084653856798556166) (lf 15301640244) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 118211393151171) (lf 66527500738601) (lf 3178801))) (node (node (node (lf 79791760605864921497911300) (lf 3457383) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11215908654132681342992) (lf 17047617662) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 16040730831) (lf 13503516619794991923246)) (node (node (lf 47830836371475) (lf 15436128358) (lf 47830836371475) (lf 47830836371475)) (lf 1400987) (lf 1794139) (lf 1040509)) (node (node (lf 10671579287) (lf 15301640209) (lf 10671579287) (lf 10671579287)) (lf 13624713411) (lf 193520355475536) (lf 3383707)) (node (node (lf 128104447402149) (lf 16643981366) (lf 128104447402149) (lf 128104447402149)) (lf 12101532526851584983048) (lf 132506789388457) (lf 3178813))) (node (node (node (lf 1679517) (lf 3408249) (lf 1679517) (lf 1679517)) (lf 11363464596172608667668) (lf 941365585509941392) (lf 140203773452495)) (node (node (lf 101715094462613) (lf 11274616839) (lf 101715094462613) (lf 101715094462613)) (lf 16980091037) (lf 51133398294605) (lf 140754468831452)) (node (node (lf 106113677910169) (lf 10200989720) (lf 106113677910169) (lf 106113677910169)) (lf 117111478853827) (lf 128108474179749) (lf 3293455)) (node (node (lf 1400875) (lf 125357748158536) (lf 1400875) (lf 1400875)) (lf 8560226109437932765320) (lf 7449960491) (lf 3227973))) (node (node (node (lf 1695919) (lf 3506557) (lf 1695919) (lf 1695919)) (lf 35737953558553) (lf 118761551593620) (lf 141303419363505)) (node (node (lf 10671595675) (lf 15301640199) (lf 10671595675) (lf 10671595675)) (lf 140200686117039) (lf 139103053717661) (lf 140754603065534)) (node (node (lf 88255274378863047984037892) (lf 116559507521576) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 56629748359235) (lf 131407277777095) (lf 3162395)) (node (node (lf 11879686315) (lf 119861129461846) (lf 11879686315) (lf 11879686315)) (lf 1053955576194228418) (lf 68726792429613) (lf 3375445))))) (node (node (node (node (node (lf 548899) (lf 3539285) (lf 548899) (lf 548899)) (node (lf 12685025453) (lf 136353804124246) (lf 12685025453) (lf 12685025453)) (lf 7315529805) (lf 132507057873101)) (node (node (lf 401425) (lf 1105925) (lf 401425) (lf 401425)) (lf 35737953542185) (lf 1540282755446259734) (lf 141303419314385)) (node (node (lf 1286173) (lf 15704580202) (lf 1286173) (lf 1286173)) (lf 1581121) (lf 1135028616360984732) (lf 141304359002361)) (node (node (lf 1368103) (lf 128654135607336) (lf 1368103) (lf 1368103)) (lf 56630151012419) (lf 1071984270166769830) (lf 3277089))) (node (node (node (lf 188423) (lf 3490145) (lf 188423) (lf 188423)) (node (lf 16040468655) (lf 128658296356966) (lf 16040468655) (lf 16040468655)) (lf 5436465227) (lf 8855504637150434525356)) (node (node (lf 83417800140907063963435012) (lf 13422362629) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 136352328261784) (lf 119311441666201) (lf 206716307046456)) (node (node (lf 8117414157133615939732) (lf 1187894) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 141300197630113) (lf 122610245099679) (lf 3195139)) (node (node (lf 1384489) (lf 16912449588) (lf 1384489) (lf 1384489)) (lf 8486430125394151096454) (lf 136904835916005) (lf 3391797))) (node (node (node (lf 237585) (lf 3178861) (lf 237585) (lf 237585)) (lf 132503030849705) (lf 16040714439) (lf 132507192090799)) (node (node (lf 118208171548823) (lf 16643981317) (lf 118208171548823) (lf 118208171548823)) (lf 68723839311925) (lf 122610245001371) (lf 876635)) (node (node (lf 14966841503) (lf 15704662122) (lf 14966841503) (lf 14966841503)) (lf 55530236715075) (lf 193520221159456) (lf 3326217)) (node (node (lf 128104447402121) (lf 117660629778496) (lf 128104447402121) (lf 128104447402121)) (lf 114912455614601) (lf 136905372803241) (lf 3350935))) (node (node (node (lf 647185) (lf 3539321) (lf 647185) (lf 647185)) (lf 11437260579666835849238) (lf 51132995510293) (lf 9372026984762365821102)) (node (node (lf 119307280490633) (lf 1105974) (lf 119307280490633) (lf 119307280490633)) (lf 35738356211759) (lf 6241820701) (lf 2089087)) (node (node (lf 2617548835) (lf 125354526933016) (lf 2617548835) (lf 2617548835)) (lf 117111747322053) (lf 127558718357668) (lf 3227925)) (node (node (lf 15772000427) (lf 138551887888456) (lf 15772000427) (lf 15772000427)) (lf 58829040083011) (lf 131407411765419) (lf 3375433)))) (node (node (node (node (lf 13020217476) (lf 3473751) (lf 13020217476) (lf 13020217476)) (node (lf 15906349229) (lf 126458467762266) (lf 15906349229) (lf 15906349229)) (lf 14027432139) (lf 130307900350637)) (node (node (lf 1450129) (lf 1089553) (lf 1450129) (lf 1450129)) (lf 66524279119913) (lf 1540282755446259734) (lf 9445818464107210014928)) (node (node (lf 6241361941) (lf 16644104312) (lf 6241361941) (lf 6241361941)) (lf 35738221944865) (lf 8523604059) (lf 141304358969537)) (node (node (lf 56628003282983) (lf 139649252048936) (lf 56628003282983) (lf 56628003282983)) (lf 98531217785703672605851654) (lf 66527500755045) (lf 3162407))) (node (node (node (lf 1237127) (lf 3424613) (lf 1237127) (lf 1237127)) (node (lf 12819226791) (lf 139653412798566) (lf 12819226791) (lf 12819226791)) (lf 6375989319) (lf 1957999)) (node (node (lf 116558702747780) (lf 14362001413) (lf 116558702747780) (lf 116558702747780)) (lf 12819341467) (lf 136903762026649) (lf 136904835801273)) (node (node (lf 4228112407) (lf 13422960712) (lf 4228112407) (lf 4228112407)) (lf 9445602264933595480224) (lf 140202699579551) (lf 3326211)) (node (node (lf 26940786647049) (lf 14227767350) (lf 26940786647049) (lf 26940786647049)) (lf 1646665) (lf 132506789404873) (lf 3522869))) (node (node (node (lf 1286289) (lf 3211631) (lf 1286289) (lf 1286289)) (lf 132504104607917) (lf 5436465229) (lf 140203907735759)) (node (node (lf 117658348609670) (lf 17046683653) (lf 117658348609670) (lf 117658348609670)) (lf 11658630518499183001628) (lf 120960977551514) (lf 8389500989)) (node (node (lf 4362346527) (lf 16644186232) (lf 4362346527) (lf 4362346527)) (lf 46734412161093) (lf 59930162274341) (lf 3260685)) (node (node (lf 128105521160329) (lf 128655746220096) (lf 128105521160329) (lf 128105521160329)) (lf 119311039013061) (lf 9150666052579048063144) (lf 3506497))) (node (node (node (lf 1433745) (lf 3219847) (lf 1433745) (lf 1433745)) (lf 11437260579666835849238) (lf 1531274456545656852) (lf 141303419363565)) (node (node (lf 7969714099905612644488) (lf 13422878792) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 69823350956063) (lf 105181121517887267174711324) (lf 69826438225983)) (node (node (lf 55528088969251) (lf 136349643374616) (lf 55528088969251) (lf 55528088969251)) (lf 7822338331541218279556) (lf 61029808136231) (lf 3227927)) (node (node (lf 7315234859) (lf 125358553464916) (lf 7315234859) (lf 7315234859)) (lf 129206375243971) (lf 129758144315562) (lf 3539273)))) (node (node (node (node (lf 303109) (lf 3277149) (lf 303109) (lf 303109)) (node (lf 4228259887) (lf 138553095848026) (lf 4228259887) (lf 4228259887)) (lf 14027432133) (lf 132507057823949)) (node (node (lf 1220629) (lf 11274616837) (lf 1220629) (lf 1220629)) (lf 66524816023577) (lf 122060287959190) (lf 9445818464106941382832)) (node (node (lf 12684861595) (lf 17046757502) (lf 12684861595) (lf 12684861595)) (lf 11806208974138999439392) (lf 6376054815) (lf 141304224686273)) (node (node (lf 56628540137507) (lf 14227767348) (lf 56628540137507) (lf 56628540137507)) (lf 118211393167559) (lf 66527500754985) (lf 3424553))) (node (node (node (lf 40134926082057) (lf 3359079) (lf 40134926082057) (lf 40134926082057)) (node (lf 1450033) (lf 139653681234026) (lf 1450033) (lf 1450033)) (lf 14027448523) (lf 69826438291535)) (node (node (lf 30238650343447) (lf 15301640197) (lf 30238650343447) (lf 30238650343447)) (lf 1564843) (lf 1117012018962530456) (lf 136904768684216)) (node (node (lf 10805829783) (lf 14362484822) (lf 10805829783) (lf 10805829783)) (lf 4765294659) (lf 6376104017) (lf 3482023)) (node (node (lf 89464347826477860678565896) (lf 15435874358) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 57729796874309) (lf 128108608430249) (lf 3473719))) (node (node (node (lf 1417349) (lf 3482023) (lf 1417349) (lf 1417349)) (lf 8855301943827497320592) (lf 114912858317001) (lf 131407411994799)) (node (node (lf 10330428900450345598984) (lf 1187975) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 12953559197) (lf 6241869901) (lf 141304224653501)) (node (node (lf 4362346521) (lf 17046839422) (lf 4362346521) (lf 4362346521)) (lf 97926090784102505085681668) (lf 1603340847750348836) (lf 3211535)) (node (node (lf 8560118005452542083208) (lf 139650862661696) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 128106595131529) (lf 9150666052578913616040) (lf 3457347))) (node (node (node (lf 1695879) (lf 3416479) (lf 1695879) (lf 1695879)) (lf 31339772813337) (lf 120960776315076) (lf 132507192074449)) (node (node (lf 7969822190145161560200) (lf 14362402902) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12953575599) (lf 139103053766861) (lf 141304358756543)) (node (node (lf 55528357437477) (lf 11274731560) (lf 55528357437477) (lf 55528357437477)) (lf 8412670172896167501956) (lf 1612345848116068390) (lf 3424537)) (node (node (lf 4094009381) (lf 136353669906516) (lf 4094009381) (lf 4094009381)) (lf 129207314800843) (lf 59930565189709) (lf 3178833)))) (node (node (node (node (lf 1351813) (lf 3318163) (lf 1351813) (lf 1351813)) (node (lf 7449600047) (lf 16107995236) (lf 7449600047) (lf 7449600047)) (lf 15906480325) (lf 139104127590605)) (node (node (lf 29139004497941) (lf 442373) (lf 29139004497941) (lf 29139004497941)) (lf 136902151184537) (lf 119311441764553) (lf 206716307046456)) (node (node (lf 14832378013) (lf 11275477032) (lf 14832378013) (lf 14832378013)) (lf 141300197744817) (lf 69825364418591) (lf 1157564758855909568)) (node (node (lf 127005338443943) (lf 15435874356) (lf 127005338443943) (lf 127005338443943)) (lf 127007486173379) (lf 57731139051561) (lf 3211569))) (node (node (node (lf 110512261243017) (lf 3506535) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318524526761) (lf 138555109113976) (lf 97318524526761) (lf 97318524526761)) (lf 13893198023) (lf 13503584176538449985582)) (node (node (lf 47832446984211) (lf 15704342533) (lf 47832446984211) (lf 47832446984211)) (lf 104466222497946) (lf 12765570287955624935450) (lf 1024107)) (node (node (lf 12819095707) (lf 15302008932) (lf 12819095707) (lf 12819095707)) (lf 13624729795) (lf 1585318752055590944) (lf 3178761)) (node (node (lf 101716705222823) (lf 16912449590) (lf 101716705222823) (lf 101716705222823)) (lf 12101532530700077023240) (lf 136904835899593) (lf 3277117))) (node (node (node (lf 1679533) (lf 3424633) (lf 1679533) (lf 1679533)) (lf 1387141674337476644) (lf 1080978823360118928) (lf 140203773452463)) (node (node (lf 119307280507017) (lf 11275395112) (lf 119307280507017) (lf 119307280507017)) (lf 139101174472877) (lf 68725718605909) (lf 140754468831420)) (node (node (lf 106113677893785) (lf 105563317338136) (lf 106113677893785) (lf 106113677893785)) (lf 125907571876035) (lf 130307497435301) (lf 3326223)) (node (node (lf 25841543503907) (lf 126457259802696) (lf 25841543503907) (lf 25841543503907)) (lf 8560262138234951729288) (lf 13355938164705535279146) (lf 3342661))) (node (node (node (lf 927837191354318982) (lf 3539325) (lf 927837191354318982) (lf 927837191354318982)) (lf 66524816023607) (lf 120960574849172) (lf 141303419347177)) (node (node (lf 120407194837147) (lf 15301927012) (lf 120407194837147) (lf 120407194837147)) (lf 140200686117023) (lf 1135028616763703500) (lf 140754602934462)) (node (node (lf 125905692598437) (lf 117659019165736) (lf 125905692598437) (lf 125905692598437)) (lf 47834058006599) (lf 128108608413863) (lf 3195163)) (node (node (lf 11611234469) (lf 125358687682646) (lf 11611234469) (lf 11611234469)) (lf 1053962173398221003) (lf 13429720636300764741676) (lf 3391829))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3359063) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 15906250925) (lf 138552827412566) (lf 15906250925) (lf 15906250925)) (lf 6241755205) (lf 132507057873069)) (node (node (lf 663569) (lf 1089543) (lf 663569) (lf 663569)) (lf 35737953542169) (lf 188022797295638) (lf 141303419314353)) (node (node (lf 2214830101) (lf 1966087) (lf 2214830101) (lf 2214830101)) (lf 35738356260913) (lf 1826911) (lf 141304359002353)) (node (node (lf 30239321546787) (lf 16107503656) (lf 30239321546787) (lf 30239321546787)) (lf 56630687883331) (lf 127558852591782) (lf 3391779))) (node (node (node (lf 319495) (lf 3514795) (lf 319495) (lf 319495)) (node (lf 11745452199) (lf 16108011622) (lf 11745452199) (lf 11745452199)) (lf 5436465223) (lf 9298240007368015970476)) (node (node (lf 83418980732527781374738436) (lf 13422862408) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 136351858360472) (lf 136903762043033) (lf 141303956185305)) (node (node (lf 1302559) (lf 12885426193) (lf 1302559) (lf 1302559)) (lf 7121298999747529801888) (lf 140202699612367) (lf 3219847)) (node (node (lf 26940786663461) (lf 17046683700) (lf 26940786663461) (lf 26940786663461)) (lf 8486466154191170060422) (lf 128108608659657) (lf 3424565))) (node (node (node (lf 368657) (lf 3195245) (lf 368657) (lf 368657)) (lf 132504104607919) (lf 16040845519) (lf 140203907735783)) (node (node (lf 86871620378758) (lf 16644087928) (lf 86871620378758) (lf 86871620378758)) (lf 68723839311917) (lf 122060556427466) (lf 1702429936700964954)) (node (node (lf 8191210140627843104918) (lf 1966097) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 46734412128323) (lf 1876069) (lf 3178765)) (node (node (lf 128104984289445) (lf 119859653066816) (lf 128104984289445) (lf 128104984289445)) (lf 128107668906183) (lf 132506789159081) (lf 3375425))) (node (node (node (lf 647215) (lf 3162491) (lf 647215) (lf 647215)) (lf 1396149973103861798) (lf 186923151433796) (lf 9372026984762097385646)) (node (node (lf 119309428007061) (lf 12885426183) (lf 119309428007061) (lf 119309428007061)) (lf 35738356211743) (lf 8389369933) (lf 8523735135)) (node (node (lf 1306066984232058915) (lf 126454038577176) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 125907840344261) (lf 129757741613220) (lf 3277077)) (node (node (lf 15772016811) (lf 139651399532616) (lf 15772016811) (lf 15772016811)) (lf 12175328519692063703115) (lf 130857723322570) (lf 3408201)))) (node (node (node (node (lf 1089541) (lf 3490135) (lf 1089541) (lf 1089541)) (node (lf 8707709976289488486564) (lf 128657491050586) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 13758980293) (lf 139104127639757)) (node (node (lf 1712273) (lf 1187973) (lf 1712273) (lf 1712273)) (lf 66524279119897) (lf 122610110881943) (lf 9445818464107210014896)) (node (node (lf 6241624093) (lf 16912449543) (lf 6241624093) (lf 6241624093)) (lf 11806208975238779568176) (lf 6376087583) (lf 141304358904001)) (node (node (lf 56628540153895) (lf 442420) (lf 56628540153895) (lf 56628540153895)) (lf 113812943986883) (lf 57731273498697) (lf 3309863))) (node (node (node (lf 1368199) (lf 3457381) (lf 1368199) (lf 1368199)) (node (lf 16040452263) (lf 16108044394) (lf 16040452263) (lf 16040452263)) (lf 7449731143) (lf 69826438324327)) (node (node (lf 1237015) (lf 14362386518) (lf 1237015) (lf 1237015)) (lf 1548459) (lf 136903761928345) (lf 140754200363224)) (node (node (lf 6375596055) (lf 14227767313) (lf 6375596055) (lf 6375596055)) (lf 9445602264933327044768) (lf 1004422578034032798) (lf 3350935)) (node (node (lf 89464347826477860678582308) (lf 14362001462) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 44535120453701) (lf 132506789404841) (lf 3359031))) (node (node (node (lf 1417361) (lf 3285391) (lf 1417361) (lf 1417361)) (lf 132504104607913) (lf 5436465225) (lf 140203907735727)) (node (node (lf 1253401) (lf 17046741118) (lf 1253401) (lf 1253401)) (lf 11658900736126696652828) (lf 122060489179290) (lf 68726792364093)) (node (node (lf 35736342732825) (lf 16912449553) (lf 35736342732825) (lf 35736342732825)) (lf 55530505183301) (lf 1603340847951945796) (lf 3293453)) (node (node (lf 6789194545579406164104) (lf 16107700288) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 128107132035269) (lf 8855486620552901755048) (lf 3522881))) (node (node (node (lf 1695889) (lf 3309947) (lf 1695889) (lf 1695889)) (lf 1515577) (lf 121510599237829) (lf 132507192107217)) (node (node (lf 7969822190145161576596) (lf 14227767303) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 69823216672815) (lf 121510733455565) (lf 1720444884026638398)) (node (node (lf 29140078338083) (lf 138548666662936) (lf 29140078338083) (lf 29140078338083)) (lf 8412634141899923931268) (lf 1612349146718330950) (lf 3277079)) (node (node (lf 3288703013) (lf 126458065109076) (lf 3288703013) (lf 3288703013)) (lf 129207314784459) (lf 130857655943338) (lf 3162443)))) (node (node (node (node (lf 565253) (lf 3342685) (lf 565253) (lf 565253)) (node (lf 7449485359) (lf 139652607492186) (lf 7449485359) (lf 7449485359)) (lf 14832771277) (lf 132507057823917)) (node (node (lf 29138736029715) (lf 11275378728) (lf 29138736029715) (lf 29138736029715)) (lf 66524279021593) (lf 118761685827734) (lf 9445818463007429755056)) (node (node (lf 14832345243) (lf 10200743953) (lf 14832345243) (lf 14832345243)) (lf 106115691421881) (lf 8523604047) (lf 141303956250817)) (node (node (lf 56628540203047) (lf 14362001460) (lf 56628540203047) (lf 56628540203047)) (lf 127007486189767) (lf 57731273269289) (lf 3457321))) (node (node (node (lf 79790579942186610048679940) (lf 3408231) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 35737416605737) (lf 16644964472) (lf 35737416605737) (lf 35737416605737)) (lf 14027448519) (lf 69826438291503)) (node (node (lf 47830836387863) (lf 15301910628) (lf 47830836387863) (lf 47830836387863)) (lf 1564827) (lf 1117012018962432152) (lf 1153058409375531192)) (node (node (lf 12819112095) (lf 14630469649) (lf 12819112095) (lf 12819112095)) (lf 1450199766641705027) (lf 6376103969) (lf 3514795)) (node (node (lf 101716168335525) (lf 15704342582) (lf 101716168335525) (lf 101716168335525)) (lf 57729796874249) (lf 136905372803301) (lf 3506487))) (node (node (node (lf 1679493) (lf 3252619) (lf 1679493) (lf 1679493)) (lf 8855301943827497287824) (lf 132505178595529) (lf 140203773485263)) (node (node (lf 10330428900450345582600) (lf 10200743943) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 16980123837) (lf 8389369947) (lf 141304224522429)) (node (node (lf 87045020344130017658339344) (lf 92369177608216) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 97926681079912863791333380) (lf 13134568226422339960868) (lf 3244303)) (node (node (lf 8560118009301034123400) (lf 116561655005256) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 8560262142083443769540) (lf 1925227) (lf 3490115))) (node (node (node (lf 1433759) (lf 3441021) (lf 1433759) (lf 1433759)) (lf 66524279136309) (lf 990910679573102740) (lf 132507192074417)) (node (node (lf 1270031589472165906) (lf 14630469639) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 12953575583) (lf 139103053766813) (lf 140203773386943)) (node (node (lf 55528894308389) (lf 105564391079976) (lf 55528894308389) (lf 55528894308389)) (lf 1630279) (lf 13208364209916567142438) (lf 3490073)) (node (node (lf 7315234853) (lf 138552693194836) (lf 7315234853) (lf 7315234853)) (lf 129207314768067) (lf 59930565189677) (lf 3211601)))) (node (node (node (node (lf 1613957) (lf 3375457) (lf 1613957) (lf 1613957)) (node (lf 11879702699) (lf 136354743648356) (lf 11879702699) (lf 11879702699)) (lf 15906611405) (lf 139104127590573)) (node (node (lf 46731190542357) (lf 1089590) (lf 46731190542357) (lf 46731190542357)) (lf 136901614182553) (lf 136903762043093) (lf 25233924152)) (node (node (lf 12684861589) (lf 426001) (lf 12684861589) (lf 12684861589)) (lf 106115557171377) (lf 105785658223678075989245982) (lf 1157563659344281792)) (node (node (lf 95668787273862) (lf 15704342580) (lf 95668787273862) (lf 95668787273862)) (lf 127008023044291) (lf 66527500509225) (lf 3244337))) (node (node (node (lf 6198790635083801870468) (lf 3539303) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 106114751783085) (lf 139654620758136) (lf 106114751783085) (lf 106114751783085)) (lf 14966972619) (lf 132507192090855)) (node (node (lf 47832447049751) (lf 15704563818) (lf 47832447049751) (lf 47832447049751)) (lf 1548349) (lf 122610379350219) (lf 1024091)) (node (node (lf 14966579355) (lf 15435874321) (lf 14966579355) (lf 14966579355)) (lf 111063963566275) (lf 193520355475488) (lf 3211529)) (node (node (lf 128104984289447) (lf 17046683702) (lf 128104984289447) (lf 128104984289447)) (lf 12101532530700077006856) (lf 136904835899561) (lf 3309885))) (node (node (node (lf 918828892453732484) (lf 3449251) (lf 918828892453732484) (lf 918828892453732484)) (lf 1387141674337476628) (lf 1080978823360086160) (lf 9372026984762366017742)) (node (node (lf 119309428007063) (lf 425991) (lf 119309428007063) (lf 119309428007063)) (lf 139101174472861) (lf 51133398294557) (lf 140754468700348)) (node (node (lf 725166411895472272) (lf 116558433779736) (lf 725166411895472272) (lf 725166411895472272)) (lf 117111747289283) (lf 129757943210180) (lf 3522835)) (node (node (lf 58826892337187) (lf 128656283091016) (lf 58826892337187) (lf 58826892337187)) (lf 8560262142083443769480) (lf 131407546245323) (lf 3162439))) (node (node (node (lf 1187857) (lf 3359103) (lf 1187857) (lf 1187857)) (lf 31339772715033) (lf 1761367) (lf 132507057856689)) (node (node (lf 14698127515) (lf 15435874311) (lf 14698127515) (lf 14698127515)) (lf 17114325167) (lf 995415378645057692) (lf 1153061708313116862)) (node (node (lf 94569275629700) (lf 119858042454056) (lf 94569275629700) (lf 94569275629700)) (lf 56630151028807) (lf 131407143297191) (lf 3277083)) (node (node (lf 12684992683) (lf 126458199326806) (lf 12684992683) (lf 12684992683)) (lf 1679437) (lf 13429788191944845393964) (lf 3424597))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c1c4a44acd811e02343838acc980b0d441c089350a4624e42698466980716d42c047478e8e012a600c08f011a17c44a486970c8e162c5ffc56f12812ff6257891917f702842344bf98b320d442a74bf79622153a539c37706820f6a391c72314e52fd61c0848297e70a0c4924bf18d2e25225f7c6a117db09dc4924beb85f20cb25f4c0a104bd2f9e1a8854f161e119a5f2c0a102ee0a2c13047ef90d21fba5f1c33b081e0dca5f0c71517be2c6459cc61916712f7e36f86dd09f62e0258cc2df16312f7620c84150abd2f6e55583f897430e845d04bd988360db25ebc39f0b02161c325819e97ab106c1b94bd38c961a525e8c64712812f3e0168031093623d25e6c04f00a2023c31486969797279c2ce8a2297772eec50e4bc59782187430f8bc49793162c00e801f114e16742b288b6978f2f0430d8619178b29ec02f8bc385be1b7a5e0c6db0dba0b7453d4bbf851600d406b4bbd9412127c4fc4bbb93c216744c34bb9977227742ce89829773163c2c88978976f12541e1849a976b04d40a0832c94f713dc53d4bb3888210d434a470185f6193c3804bb1872e16025d7c4a1092d2a6e54d86a0956f192c55b4bad8b5a160a5d5c6a117362cba5b4c11d083e2da25d4c2890d3d2e9e54e869a974b08bc0eb47e990aa1fa25d1c39300192e863248580973f00540098b17962e1a7a5cecb170d392e6e582885a9733082402f4b978e76201c2414b95894e1ad25b1c64115612c36440882895af2b5c241480b90be202a577c881100d2bb6561882895c72e1c45a47c18eb2213c3e048a1870215ba3cbc8990f2e23141478015002609843d2873110b61e5c34f88c48ebb005c0098b908e5f01a4397875c8f2f2bb405788ad0f2e2d8c44e4797802e00540098797093e2c323cbc79715de228400a8013002205545714b7196e211b25aac7fd10ea20825a4c2d70dbd1e5e3cb87350f522b923cbc6af0b16125c1bb801700221e5c3f483bb114a2d245aa889c97270ce41d24b9189c611b25c7c15501ad2e3630a805e910b2214007800c8f331ce43cc4b8b8c021a423cac85f0f292e261cc8496970f005c00a8552970b0da42af4b838c321a5a5c0c61916d12dfe52787a696fb2dac3c94b7b8a562de632d86f896ef0e642c04b7595fe207a5b9c22d00f92dc63ff85450e671ccc4114b6f8b561aba3e4cb6d0f912c7637e86fb0a5a14ac58e47bb8f760b3a5a4c0150022162c2e48b4896db21d43d24b5589462d52571c0d715c61dca5b5c87510552da630d805e96cf299c3c84b65904e1dda5b1c27511312d862e186ae96bf18bc2bc4b2996521f1a5aec36508e92d6e3d788810f8d2d56357818515922d525acc73310b91dee434877a96af217442f87ca96ab22e42e4818f11292d4e0a2830296a3134415f86de969f14ac03e4b4d85d2099a3bec86d0ef92d2e1fb84cc969306c444a4b478e6a1e5a5a2c52116870fd42674b418c3e017a59fc70d167b16cc14d86b09677191c37d4b3989f21b6a59bc85b166b21d44394b33893e1ad2598c49f0d652cbe00b801308d52cb624f86ae9657299c3d14b298e761ebc1334af195e21e5a593c52509352c961fb84ce8f5b1ce43d64b2385362c8612781d6963f191c37c4b1d8c9e01f258dc6130d2d2c6616e805e96032c0434f4b1790b621d43d28260962b1cdc4014b138e261aca588c46b161f20bc42a880095df1c343898aee961b22a444c846b16170984584c803160f209c3d547e78fce2c1643a87fc96072a343d44b0190b22bfe440887e95c71cc45714afd8ade2bee561885895f3005c00a8553153a1a8257bc52309352bd61bf856e95e71fa4578c85510c12bbe46686bb11912bb605c889c95d71c2436d4ae987322b3a573c36907c12b8e3d28ae295cb00540098ae384c22262570c5a50d5d2b7e43183bb0fd71cdc3f54add8c121b7256dc4a90d5d2b661c48483086215ba56bc80b10be220a56ac3990b0d2b4e3ab8ad190ae1f8a28dc51b0712120a567c49d092d2b36323869495972a6c3d24ac9873216c42c34ac784e6063c1308575158b1e8c561c88110692b061a88552955710445554abf893e125255ec5650ac2107430b805e957715942b0841d06d92ace2228ab295731974222807c956f192403e4ab58c7e17ba559c23100f92ac638586f8955f104c100805e955b0ac42664aab88261b6a554c2b109912a9e0f082bc954b0c0417f807c9547119c1bb8341067d2a863268a9f8e0e1be254ec82b153721d442d4a99817e02f454a4a9790aa20ea54ac195032e294e529800695270c04296870295230abc3704a8f812a0982546c735105d2a2e05c826895130d442334a87831e099a53fca7f100d2a1620f85e69507178437886dc9503119c53fc73b0ff529f62b3855f0b7e05fa536c00702f229b253dc4f500bd29e616d8a5e94ef0fdc0064a758e0a1bf23aac7550e4f012c393874894e71c840034a7187ee17b2537c00714db012c39088690e8d29ae1338a6990b2299e44087ae94c329843a94a658e0a1bea531c8070e76216434d4a6190d21fd252fc6110c1e017a52ec3f514b7149c2634a598732124a52bc38f14ab0fc419f4a5380d21c94436875494a31d540344a4f8e6621da526c88110b1292e19d85e694930a244d44a47948a26a4144898e948b09dc13e8990948728dc50e858d144d) (q (ReplayFast.packedGroup 6 0xd442418a7f08cd3006382858b0b221ac44a4891d18aa0a7c60087ce99171a5434b86470c2625042c6893c99130a540aa869f0a7e1cce399885c990f321c49a89310a0e13440458089009a223c6458c891241322e48c80ad01d93226050846918f71fec39d880718f5321e03588d50199321657788589907157c49e4c7f8172121a63bc73b015e31c6403848698cf319c12f4c55811e023432086030d252fbe4a2854b14e62fbc2a888290e7620d461187cf0a8e023c046870b0c521a544a0862d0ade0e0449684a9095e3152600cc0112312fbe5f7894898ab24644988c01814224825f8c2bf04b929ce2a5894514e625544a485c318ee24b42a88aed18a929ce2a58a731292170c4968ac1180224c2539c8290e7625242e185ab125a31e44a0482f8a1214ea3e7c7cf105e170c4a4482f94e620bc3828c70905f29cc63f87cf095224c42a58547011e02340448051009e2fc42a88829105e1cec39a8835100211a423584d109c60d044a883db06ee1b6c31286290d2a2504640c62d0add31fe3e784af1232152c2c58a7318fe141c4a4870b0d621bf413782e3124a248405c8261165609a263fc58b14e61f3c25789190a96252438586b104de249449080b904c2121c633caef0f4529ce4a487cf12aa144c2a58945011e02245f78c670ff6200439d8735100e20bc2418a730aa9319e254893108fe01bc0358533011e0234044806d00a211a423584d109c6134c1a0895112720f6c38886950cd20e4c63347cf8f9e24b2615c4f1098d1f3e4a2854b0f9e24c46158c01129131f62848c7b890e305e05c8924980325146008c1698ef2514047808d00de01b42f88bef0d4e16ac3348692980331dc2a58945011e023438586b10b5625041c08c790e7620a42a885f10be61a4c4a8862d18c63004278883b12721cd4284880d090531e61c0870b100e20d4241856f0a0e18b437c4c778a8e152c4a2808f011a1aac3568bf10d2a154431688290e7620d436089550c5231b2615c9450a8e162c2c78949185625025f7c5f317e21c444a847cf86a211ac4008735105e155456085f30b1631dc4a844718a96251404a87cf12321af44a8847112622fbc257892d06a211ac4008735105e1554560858b18ef25243888bf097df2fbc4a64c7591021e8a5f7c9450a961f3c48c8471012a1af44a880e70a8e013c4478bef030631825f7c9310d36216c39887fd105611a42a884d118e911c635e8951095a12ac238894d124224b42cc8bef10b61cc4415855118eb17c44a48c63182d31ce15f86e098e330144a24c6f8296150a636c8a1128131ae5d3855098d32a742a84c558b1616ac62a894098cf0fec2634c658e0e1b72631c7070db5318604680890b16166c0ec891c8f9f033c62f47398e721f3a62fc04d111e02aa62ec3fb099931660c7892498ab0e04622c62f0add30e617c832e8a9705a4622894d18aa30e44948c45129a152c39887b1128a31644904c5b82aa034262cc6ad0d5609bc0b4808d011205dc48e829f03a6249448c818504d6099c05c82e305d224d44aa86fd0a46304a61ccc45129a316414d8c3898b331144a6816918ab315461c4c578172246262ac08d011207642e28948949f293c4164c458a961cc442d8c4498a7163434d4c51870215d2627c6a1189b09f44924c4b85c60b5c1964c49981a1a82623c62f0ae131160b48c39011a022434d858b03b209bc34f4c4385022492620c1a7061d30fe1a7854e987b063c2ba4c3b94d209a22fac5f506a6153a2a5c54b1873247461bc177124130d606a8c338f5e22043b84bf1811e02342f88bf0986318a44a44c2f8e221b6a616c4a3093e24b41a88930985718a460b454b8a9625220a7c14f013a0342392c86d0e4930a60a987558eaa01a2612c26f04d5152e2a589410b5e3092613c0b9091130962a3862918472554610c6c1128918a6047808d00a2013c3238acd0c521a4260fc1f503de0c5260ec0b904d5152e2a5894898370b5c36e4c1989e214ba607c2e7017e09a22a5c9450a96303c60bc6c112a930560a682e70625303e3838c058d7a25422b9c2c51241152e2b487fd02d22514047808d011201bc036854b0ae617c42f986930d2e254431686690b8a171c36d8c0f129a1ff42a5826f0d42216439d88350ade30142788c138d8a24e2602c92d070224d41bb8931180a126c06f84b88a9716342c7854b129a24b425484af124224c448c8c11814211aa2b9c569105605a404680890a9e15cc1378c0f839e01b446a81a2981b249439bc277124115ce4a28169181a24b41a889310ae6253404680890d42216439d87af106a1cdc0e781850ae218b43178c1112a930260aa85428e6f25140b48c0d125a0d444988573129a1a8443187370eee216439d88350f5e0d142a3808f011a01440278c0f0c5a18bc34989550c523024608c6fb05c6099c4924c098c62249460482e318260a6448c8c1104d130263178c0912a9304e171892511a2222c03f82a504d2128454c8934981f15bc2b8838107620dfc49a84a1123224946088c0f12413046468888b00fe02c405a8a94981f2344445807f04d20354069812b012e2a522b9c08f011a022424f84ad0b8a24d448c869503a607641c0862d030a09bc2b98925107602e439a87b504d530362b4808d011201b446a85c70346074a605ca991249302631686fb180f) (ReplayFast.packedGroup 6 0x218442a883b0ade0ddc2498935070231f4496891907b211cc07a4a4d811e0234316862f0d26180c4a24317924a24e4361895504de31d44a68c13127a163469180cb12721cc437e86f905c619ac36e83170546171c34e892d10b2220452687af19d931d66918c13127a032c3988d271a56255435986af0df209bc2c589490c8e17143358941123a1b7415f892102ee24940c7825d18ea3312695c6c312713286047808d00da01bc65e8ca10d2d34a6047808d0c5a1a4c65d8603128218bc4a24c4b811a022c6254d279a46349638889489a47013402885029a4303b448c4d1f811e02342f885f30d2218fc4a24c13809a0144609850299f3162c2c98cf89a3b0e7c68dc88f11aa0032573c5bd15cd33e6573892c982724e460989490e0e33e2679c2691249304e6098cf312912b9e047808915cd33ce047808d19e5346668789489a2f0aa437e4c139826252268ac69b1a272e6c2334cdf911e235466f4a4d926a14245264c139272304c3208cf89a2316e45c24d0f8c26023c04687111a1b16dc34b4b0788d2200c583825e95372a6c3fe4d0b90b61a82684c0b904f631fc1748c9104d1341e15f86dc9a0b16a42af4d0384d22a6413347578eae01a25ffc58b17fd31b6316864718d934061c0848899ff2bf434d4c9b8b46157a5ffc6950b262f4258dcbf31231032e49c8731009a014427f8503019612842558935125a14243618955149b25243838c9b0df11a8e52686a28197032c39884d11636253424f89350a122ffc67c4c3985c60af25ffc7050dfa2ffc24f89351872249264dc62d011e023432389410702120c4068855107615bc2c5858f193533f617c86fc99f7184c6324c8b811e02342c58c8a96372c6c4a44bff85f224a258dc6c312aa246439887071636218442a883b18fa24d424e892d09361be467883770c5a191c5ff4c7d90b222044038c7c96371c1c047808d19fa33ec323894118a624f42dc8b1a99fb24b4678869a99f721c465e40cb819633e6361895499ef1c544a44b7596ea14fa67ac28f0d3d33ce30986928e67055429f87330d4933c62c5859312822b344a440cb8e62032c660ccc10df9032e057806b11aa0b8c17c8929124a33c449a80cb0a1212b4243894d101e09f441387b704d133c603588d519df12840634825904e2092676cc95092933ae028804d0a062544660873111aa223c00682b7099e0fdc6734ce187b224b2667c70b129133064a4870712a21cc46748702966f2cdc3684c95815e09a262bc3f714e20aec2674c39895a246443fc15518fe21ce672853e8e7709bc14e8c5704d11cc64a4887f199e3304268806f00d61cec378870b0e1e14bc4a68929097e249413e869f10b61cc443989511252248416286d10d7a17c464a473b924a13446608935199e21fc39d892912a2023c0468c39129a33ac34a887110b61cc4439857319c133ae67489509873254461c8ce98c82339e35e894499cb2bbc40f4c39811e023434a858b0b5617142e18941123a24b40c7827907021bec2ba82e30e6921c62c5869a8e770be44928951011a022c197832d04de0afc670887118721cec4a687af05360a7437d891d1232191c05c894119c7063c1354ce1811e023436886bd0be232764a286410d2530e61378c9d10e53066046808b187121fe660887f00de01ac60c4cdf86c6003266ecc991279336e38b894899b324f4649856099af199c2f34cc19982333e6678cd592a2334e35d895499a30b8c15f8326999f21fc037806b09e214c2660ccc112910a9e2e082a6999b01ac46a80c699970afc2f886dc99930b8c37d4c8186ee3202643c095190d33163d7883504ce15c41718cc38c5a1bea660c04d00a2148c281870718aa304e6098944997f31642b84c87868211ea626c1770aa11cd641d87350f6a099a586c2f90df52a8e58687ae90ff01440268aa310fe148c27f487f990e24c42838051009a255427f84bf1292308c626858b0c06023c0468cc10d2618b465f8929198a21fc39d8cc2998f05dc2a94cc5811a022c62586ee997f023404786030d2618b46268cc50e7621fc65f4cc58b16330e41488590d3625342e185c50b6e24b448e893d06a230dc2a94cc1989a180c33985e6989b180c047808d197a18b434b87110e2a25344948cbf10fe1cec42c8c4d0d3d32fe37782e9124932f6047808d0d2a1b4c3484cbb811e02343888cb98b561a5265bc5f10a9d2b4e5698068996b1ccc34d4cb3811e02241cc85b109460f7a658c4a30d6932be0aa853e995b05a4655c0a104c132a60c785708f67217c3d9483990be20e2653c17704ba2c0c5604ca5962a119a651c609183532863018668993f11a43fe8c9d8e62216c34f4c9b963624f264ac5e71289321e028804d0a092a8e037806b0a660144026850500d601bc29784bf126224d46438507192a2494490894d0a0e134446a888f04ee1a7c006885910b61cec39888070ffa2a8c2414c959262134463d87050d6224d426888d5111e326449e8a73193619444a08c8d125a0f1c1e88c9499371bec15a85ee993316dc4a44c95867e003263dc931126a01b446a86ad18f612bc14f892d1926067c64a893d0ac2325e3098948992b32341a8894108ce161c3fd8377172d324e027888f02fd31ee4988935123212cc4908c7b17f9324640788270f6d29ce2c58a72991f063c48e4c8d8702))) (q (ReplayFast.packedGroup 6 0xd4c1a8834b10ea217c44087fd0f4a208c40384690e92144c39b89548e93025449680cf12822344047808b011201fc4458483090e14ec29f8377015e02442138129020e0f6c075838d0b6a09bc3f087e3123a21b442b87490ec61e0c02580a502ae32860b98bfd8582097239bc731062e25220eeca77019613c4498847f11aa253449e88d100fe222c268858d17fa12d406781dd18a6345442d886110b20d2c43a885511021ff441d880708d215bc56c85750912120c10d8a990122145403480c10eb2213c3b741dd91aa253449e858d14c629dc1bb80cb09e2235423f84d1129a2ff425884b5127a1634498808f011a022439b892918a6345442d886106820d4c43a885507b620ac3fe883b08d207744aa89490e0e31542e3854b123a15442f886930e4318b465f41dd929a24f4629885d10be208c42d88750f0e0e1c1c480cf0a26121c29d853f012205340a98949075a234403f888b0b8e114c48e87f50fee21a443687210ea61d243b1800700d2012c052818902e207740b34737819613c446a8a7708fe13444a68bfd096212d449e858d0ad224c4047808b011232844aa851318a63454243885b068202bc43a83db0ffa11a404a80eb0532249439b85cc994324f44a6858d0ad2023c046808b01121c2460686a110b6216443a888110561ff43d784691942119c04a834107b6173414c832f01d60b8c0578cf299431c2462a854b0aa217c463dc2d718c931e62338b0f0aa52ff649e89310b1a234403f888b18a63454430885906820d2c42a8881181620ec4038ad917fa15d246ac8d51291300615b84ce95031c1437c48d5819631ec278893111aa250453b8d0f0e2224f463c8c5515022fbe6008bee98f3032c63d84f11262343c49e871114ee23544a084d112aa328428985c3191a24b2540c0cb18f613c44988d0f127a29dc46a894109a234742c585c3125a0d445408c7899c31c2c3574c7b92921cc463d89509983170c6624c7b8d7625546748ab09817023c0448377070233825fecc0b091129ce60b848891ab032c69484f11a4a348c5398a7708fe1cc426888d507ee133c62b82b70da6330463d86ae91ab24c423f888f11aa01bc0288373124a24845fe83a30b0218fc4a44bfd811e02241f083db095e2ff41bb89190ff634f605c8881100e1222694cd2514e6032c398888f11aa0034027805107ee133c15d8c57156a18aa692ca731a4625245c5c08f011a18fc5c54ae789522b9a3ffc85f0ffd29ce5398d238b562522539ca73128a301468ecd250d5d29ce4a28a73180920b642f882c94e729dc23f80cb09a213c453989491a1e1c443148c7b8d6225542898c7a9007119c40188270f560972539c5a514e624f253bc73100d6235449a8a77129a34742538d231a7a032c49a873100da223c46a806f1a52133c15b82bb001a33041cf8c230bde29c430186669a53223c46a833d0019347653b894d1a7a032c49a8731111e23542498d1d0e0a1bf415b8d2900191dd642f87749a3b255453b894d1a7a349468e4d29867a133a68ec9250e6224d453b894d1a7a12542498d4112520ba435986af1a3a162c137892506ee02bc03588d51282031c14f891d031e09a43da8855107615dc69489489a8301ac46a87131a8534f66a08d3c9a871acc14e80c69a8329dc4a68935009a014424f85049a7b34f44a84d3f8e1a1aca69ec0cb0e6224d4249888f11aa003419e84cf056e33046694d3b8e2e2dba666c2a10d6929de49a8a77199934e624e8a589a6f217c42e869e9a6b023c04685f10d261a5c31f85a3128a17cc49e4cef85c63252666ccef19a9320e35d89508e6f255406584f112621cdc34f885d10be220c43088551076216c43a87fd1282234403f888b09a21c546258ca1149a320c2c586ef0a32145c2b7857108d2119c19a8091152929de49a8cef12aa1cc44928a770926126c0578ccd0e6e30ee61d869e990732842c5869b10b222043d7873704d11ee63e887b894ef33bc4a48d1d12820ddc06584f112622554036806f09a229dc31686690c0634d46508715125209f434f885b10c221d442a87fd107615bc233858d0682320a69ac94106ee162c67f4a7792820ddc0658cbd0b161a6c4308855107629dc3698a4d0add29de44788d50d82251453b85e699df25243988cef0e0e322c18b86fd0df22504171862d182624a434d886110b22154440883b0f5e15bc1bb849b015e249413e82689a6702bc24d4cef92921cc4035804d11aa01442828d331892218442a883b1a6a18b432389410ade0ddc2498cef093534d63988d2e9a67252467c8d31128133e62c68593127a24b424e8cf89a631cc43238d2f99d61be2666c2e3124a023404582e912520b5c19380df199933063988cc09a5b0e7c691c0c7093531f632886f898eb0a641934c138e1233f258fc1550a89032e026805109fe032c4a4483582ee0982065cd230e62032c63e83178e0e2c7a065cc75129a348c609893d019624e44a0858d062e32f43168835126a1424662892d1a570e04693c4830ade33b654b880c998b023c04488d500de0f7c1f0835b075520d66918317197a18b463a894d1282304c49e858d01961cc4606849306ee15bc351c6a310690c5e18b8d230e0e31f66958954862f250449c8731062e1b0c4aa86f90c5a31d44a68c13127a163406589390e62023c04580891892) (q (ReplayFast.packedGroup 6 0x35b4190858b11e222ac194829b13ea35fc2c589ef13e6163434789ed0c02184c58ec9f10d7a27da42fc25d0f4f217c3d3484390ea210a440cacb0d3d21766d789f29077182c2f3840f0abd0c866b68931115627cc127883b0d760c8241dc9f705ae0cb4403c6dd16d21b7a3e0c6050c0e017a3d7ca5f0db91d4e3a980688eef08040f443219b4e27d419089d713f2370414c895f132a26b467a8863104e1ddc42c8881100e1ebc42e885f1046218442a883b10b621d43d2826f1ada330c478893111560104182892f11de27cc1278b1d13d202e4134826b043206143e08dc7057e09740b481d30b5e370a6e3c32d02921bf406a85070766122a6e2c41b0acd37066b68d8305ae37044fb4dc3914227ba6e0cd6d13e61af44f88dbf8c821bea6dec62d0a0e1bfa6ddc56d04cd36e610e821b04cd36de04e82cb04bd1f066db85150a221f026dbc5430916052c1be87c09b6b35dc2b14db38be21b823a7c04b103a1d3a6d8c4d713d536be34784190d2936b609c832e9b5702e413a826b1922122a6d4cb351011369e14d8d9313e636962e286b09b47129c3594da1815e09aa6cfc5bf0d69367659e89ee9adf06f42c34d339a6609aa190c9ad064209bc14d89f5053235b44f9895f1ade27e436189eb126222ac5e38d789adf35bc35088591102201c6ce47258e4a001a6cec6fd0a0e31fa6b7c8f1126235bc4f44d918e2a36166bc89f88fb7012c1aa874b10ae1f6a6b4c19d0b0d32c610a821304cd0c866c089ad064232c44af80b91ada0ca419782bf0292265413a8d8513ea1a8442d885910c621d444088270f4a1ebc3bb825d04d636440b48d689b0b17243584cb19b0200f46b689ad06520afc4ca8cb113ea09dc34d885b10ea1e9412e81691b0a0762658c5c91961366e08980ac9b3300f40754d97807a12bc0794d958172257a6c9c71713e53646019803d12be02e414180d49aff00346b8c3930b0132c625786b4974b19443814b4f98e21a6a190c9ad11e224c44f4832113de0e642da8cb10b0e26544fa8185033a09dc5a78ba513f21a7442c88810f5e09ac0578d7e969f23c4498869d10b222043d7826b015e126c5a78d7113f12d3e3788b4e9b1b07a415e432193d223c449883210b8235b45d28d8c9b0736041944d23832a15c25d2c6fb0dfa360c295803d1a46090c5d247c180d21f041794d8f8826189a190c9e911e224c41908d6d1b0636364fc89f3049e0ca416b8d789b071bec37e84470a5a348c12183291b060cba6c5c5c909461ada6b6cd6d1af536262298a6194c201a26c3c1e505792d3e5498b4f0e0536162e389f29aff126c6b8c8f1126235c4361807d0a4a27aa6b8c5210d8627aa415c1fd03050c961c88496864327b419089e9115600f46bf84a5007a03cc4d683251ae227d44f985c703ae07640c281691ab61a746a4885b06ee21d41ee882b1afb0d042a94d718b921ad2190c9ad13d202bc6b885c1132a32c44fa832104ee1a7442d885910ea22043d287af04d606146be8d81849e27ca6bec32903a20afc6bbc16904b90c862e08cb113ea26b44ca80af1aee257c13a869d10b6216443188751102209c3d287af0eee09ac0c2832113e6093c0eb83270066052406a4d77932a1704252803d0d6a27d413b869d10b6216443a88810f4a1ebc135818503ae07541928169151e03d26bac00d06ba157a190c2bf064235da6b8c8f11ae227e46be8d811aea35e26c1c2d502bd35d616b8d75065536066be88ab007a35fe4f9824f0b8e0ca40ec82d3030535f66b88d7b93f227cc38a8d798d7627da6bbc25d02d207426bac135018d35ce28384929ae327a447889311ada35be37d86fd0a56348c32789f29adb1c3c4f94d6b8a461c0a6b4c185039d359e2e48cb0822304cc088815e9acb04040a34d638b7e1ac26b0c3f3067d357e42a862d107615da638c859110231c26aec3670abd356e13b8994971b120413546238c2e2e32310c62100ba188a3cdc0690ea61e6a3efc8690fbd356602d80590c49355e263820d022a2aac02f4d558282051455f4d538b260e0434d8c850915354634f8d4f959609726a6c4fb09f2017a6a5c5110a86109c2414d498b1a350e34e8afb0ae92aee55d8d41803e1592616c41908b52f3e0c787350add2a966a1870b185a11fc6a085230dfa2f3c5524d419a9235025b9c02f16e535266a18c2d0e16180c3208c650df60aac55285eb00162f6a6a0cd430e1630b46a08d478c9e351617f86fa9a8335046914d438a562a826a0c8f90d8a2412698c01b003e11ea694c4a316c1349624f8478985b1c2c23f8a770dbe0afc63185f11a1e24f462a82d712522484692866b0d621abc137849f094e30b42a589311232155405088330f5a097a692cd0f127a023c046870b0d2a162c2e28925123a09c46794d2380fa2a9429686fc99e705dc6798c4c9a3b243403e475390d21d4a679cb0304b932fe19d83fa95db15bc576854e997b006c08f8b8094e7006c00f847c8ffb191c4a447838f0625223f1c7030df20be438f478392821cdc4aa81dd1a611cde64181dd927a1cc40ee89410e6e162c4a48317197a25543a4c63f18411cde46a894d019629dc278893108fe023c04484d10d36345439b885906820d4448c84b5110224b41ec880706ee29ca39bc94114ee032c278893111aa2534268869b1a2a216c42e88590682) (ReplayFast.packedGroup 6 0x26345168c3d137d373e22386671b9b01dc2994dcb80ea01c42994da58ce619f42f34d91890e33ce648826a95f30d941ec491582860332021c08900852446488897504f6255a488c29104f2256a463c8c7129a017a486c963017226c2484c47b024211d247cc73109de23e2482c253040e07ec2f448fd86760d7c47e4901806200bc2c448fd8bce238431548f9897e13cc470805e91eb0fdc1f784bf06de11d2478c17704b923b61b188e987ee0cfa472c5bd0d6923862f382010bdd23760aa8291062923660fe817e91a72d6c18748cb82ea1542459c7151b21223e2c88cf29113235461748758b1a2be2006c8c3001921b6457886c90d722ac4354869914621a2433c89f10cd215e465885690ab231c42a484f919e213a423c8bf108d209e4538826903b226c40e48139126204a407c8bb101d1fce45b87f28fe3225c3f847d791661f5a03ec88f00f91f1644687c4805700640154021910e0082415c01d105521be10f8da480870064021403f803200fa020c019008100e60408038806f020401b403b810200ea01cc023007100de01180368077008c01d407d911201f2005c00b00f90036484800c90db23d4006486b91e20032434c8e90019219e472800c90af24440064855921a0032427c9150019211e482800c904f23b4006481d91c20032409c8d90019203e480800c8fe723f400647f191ba00323ebc8f900191f16469800c80e701cc006407180e20032018c031001900be017800c805700ac00640218042003203ac075001900b6016800c80971f1402540078f8a001a3c5c7c50f151d163e2874480d32074034472b903a1caa3eac81d0fe11d0e40e87428e9b213c3a6472d909e1cb2394c8570e511db642b876c8ecb215c3b2474190ae1d02363c86d0d8d1f4e43688468ec721b43b1478790d21e1a3c6c8690f191da643487688eb721d43ad475190ea1d423e8c8751025024e3e880928ef31f443bc4759904e1d623c4c827101d0cde42a833682cf21540b346c790d61b1a3c3c8670d8d1d7e43786c688671fcc21943378faa0cda3adc7d3066d1d663eb833682cf1e240b347518f0e059a049c75f012501a63ad80688e9b1d64034404b8ea2012a3a5c74b00951cb63a6804a800f1cb4003472b8e56001a394c729000d30ee1418c3a994f16746534be78b1e2f9a5ebc00b17ad2a660128a98952b009c54a48078116201a696c00b1a592f1e38a8bc6998312a4660414f850e053a5e6c08d1799365e14f8d969b9316446264c8b8e0e322a380c70f0e012e7e13b8b9e9b8f09f434f4ab980622ae2061c025018508ee042823a8473021411c41578106055a053c013014d05ee00a817a81830094060419b804e066a0ccc02703310e2e014838a871b00a41c64357802e0d5a1aac01706a900e60088038806f004401b4453810e114a01dc0110075029600980a49b871c4c60d4da5811a3692616c08f18592e2e2d18b8a972700c45c94c558e0e31525ecc01f17b12f5600f8bd488bf023c22f43ab80620eaa1d1c03107450e9e01883a6875300c41d443a580620e921b8c01f06e1010e015804288c3023c230445b811e116a22ec08f08b902ae00d80aa815b006c0564253811a094a128c08d04a1095e0468256807f00ac01f41638116058a020c02b0081057e045815e956700c455940c7805a031a064c02d0191067e017819e819b00b4066436d803e0db212ac08d04a905860458160834300bc0d041a3805e068a1b9c01f06e50dbe00f836e86eb007c1ba4183803a060a0c0c01d030105fe00e817e8223022c0884d9b8036366a65fc40f197d2f8e00f8be2987702e461d4da583f609526cec155050e0c426c0c1230a0a01741704d5b853636920acc9f31ab6056417c89f9126222ac6c089f70d862f1c4f54d938c061b726c8c2d7100e0cc26c1c3f50bcd36060ac82f91ae935ee0ae83309adf111c21c86949adb1a3c21d86969ab7056417c8d7a94d329a434f4ba387ea131a55bc3f50ca6179a42ec3f508911e961ca84928eef07942f6432184ea2a2a0accd810eee275c5d189ef10ba0c842c589ad11e224c44558d6d1ade27d42cc89f313da192455b8d5b132a1a7c42d88750f4a056415f82d505a60974311805f02d21a5c20a856282b324c4455832d02b2188c34b8bdd08b535be6b6877713ae2e8c6ce4d6d8eee275c5d189ef10ba27cc3238d9097470c842c9858f13e627d44f6829b0e2e358a3bbcba305ae27dc6ba877710ba191c4f94ba3915623c4190858b0eee360c6b68ba31add35b642e87771ada0cb459e89ad1b0609bc14c895f13e623c44988647156e27e45da81391b2637061cc849a9b0735b46c14da783720f6a6c9c9f513d202e434f851318e135d635d89f896d300f407a4777864224c44558b690eee0b5c16a82d313ee017c2c589f3049e116434b86050d7a27c23bbcb6913de2174190858b11e224c44558d9313ea27cc2c6824f13da0ca414c832d02220af41158d750bc21dda6c9c29b1b052da61908d9313ea27cc4f7858d13da2174336858b11e222ac6ba485d8642162c6b6885d13ae2da44f786fb13f22cf44fa859913e627b4127868f0c2635e25b4c3210b1624c445585930b1e27cc4fa89ed049e1a3c14d862305aa0ca242ecd8116d20b4c49888ab05aa017c6b683210b1621725b4cd8116d135fe14d8d6296d3)))) (q (q (ReplayFast.packedGroup 6 0x3cee0048d1710ae3ce600486bb119e1c2c0064c5d8012317479bc71700193cd62b388b698bb226c53988ab0012345c42b8f35113e138c45782b105521aec46786fd18ba141c14e8f331025317644f8a73115622bc00d80190012015c37e86fb0a0e24542238f33112603ac0ad807d0a5e196462e4f35913e138c457801b0032002440e86bb119e0be437e86fb0a0e24542238f3311260a74075832902b6089403e4f3398fe29fc5fd4d179a2e3cb63898b489a2f002440e8d17119e22bc53988ab113e144c4518d091126014c00d8019001209c436187d702663ccc07580ed0d561b6c36f85f1057e3cb2799c915019a04ec264413382c204cc79284c89e63052429f4f2f887e133268bc7050dbe0afc36d85f1115e29cc45580530012227c16b88a31a2e0aa440e86fd04e224547928f2d102602e40aa8c7f1e562042796c01b0032002407680eb0d5a12bc14f8d41114e1fc445b817717920d4412e8b030aad345e38286df0a0e345a795c27b0ef20344050889a9e53127c6984f27826e1bf2792c13902c10b1e2fd82c70da13c8e0bc85508c1b1834305805e9e431224185cced0ae909b60c780b90702165c01a8c27101a20445a387790f7206cc06a830b04d93c7e1c3838914a52e6636e86db0ac2048c5cc4f1d85b20b6c6a6805f083a1b6a78dc4f10dbe1b6c16c82db083a017a78cc0ff09993c5e04a84789e2b18043464f1386720eaa788cac30ae13c3e1348f0905ce1d4a47ac8f5099929b60b88a6c9e1b127c2494f0b8276031a784c269043209aa783c09704bd3c162cd869c9e07002c0164f018c7e160a77fc49708862e4a77ec34108e93bee1b58c9a9df3021c04083bf12553b361a08ecc9def028467a8acb9596097a77ac09b0e513bce3bc881097d30a1c5f44ef187820ce41b74eef8046009c47d8eed82ee06c25a0c61d16813bae738817712753ba6014802509113b9e02587f889b7136c2334ee5851a0a144e84ee38b561ad2770c34108cd3b7e2688c729dbb05541894edb831215c276cc33b081e0dba76bcea708f93b563a0874a9b8b3714769c5670ac219cc2dc8a4b06d93b461bc84829d9f054c086853e9d9b025423e4ecb893a11d2764c169151d3b1e25084789d8b13c423c48e5895e2392761c5610ace16f41b64ec185162fa25bfcb7f04bd29662518a589d7f0afc12f4ebd89523a3a75dcd251d4e1322755ceab098d3ae6300855e9d6f1d940534eb58ace3ace46c85ec9d63168c30985609d5f00d41dd4ead9d4e1332755c13f09993aa62a184030a7d3a9e08980aa9d4b044c23e4ea3893a1252750c5a716ed3a7e30486e09d3b18242b34e9b8bf6232a74cc40d08b53a5e490800b103936c62718db09d2b0da423d4e938b22154a5cfc72d102922765cf889c9c5b139c71647818122121a0abc78114a2055c748c44f0a851e5e00980110f2e034a747c36908e93a360b58a6e9d17026c2344e89885e120a743c5f914dd0d1e3a9834714a13a1636f86dd0c3e29ea04cc75314a2390c64f846706a60d2c3a380990e493a0e1a883ba9d0316b45bb43478e8e0d1c3924e7f8a26121a73ece4317f539ee3d58b65162a1ea43f480a1006a0d445448bbf0a720efa73cce17073e2aea73bc75314a21d5c39487471c860d1a73ac741031239ce01c81b09cbb397452f8bc09cc312bc7304b89894a2e22738c081010a06d2737c217043606ba735c69f10b62c147354e6d8ea629443a38e4306a611b2735c7530eae29443a38e43068e1ca4734c09b193d0d1e1a3846698ef31dc0754e678946383a732c8b70c26230a731c35108d939862de86ae9cbf129c4494e5d89ee2f0a72dc8af1126368e14e8da29cb312bc70747c9814236743e4825e9caf05341884e558146097a729c13906593946005802e8c77214431d4e4f8c02392a726c60d0acd392e2d18560918f17c41a0841d0aae166c4634e49814e1d943ab4d578dbe1b6c6ab84c89c8f10fc65f4e458c7e1602721c4e509c21c9a720cb0304c138fe584846c961702845858bfa9c7b13847164e3b8bfe012c4254e39927e23fc3aa4e378b3e276a71ac3af0a75321e5b58b6d0aa6321c1304e33831a06245294e31889614ea3ecc7530fb138be26a8e2d88a214ea715c1690ac538a6146869e9c4f15942af820b02fd38965ee845a9c47063c6234e21972e216270fc34102d2159270ec5b70ac11ae614e86b89c371d840534e1998fe26e270bc5a50b0138561b1833e9c2716ac3584e118b161542705c4ad1c15383e2d886ae9c1b021c04185429c13382427d84f914be2c6436e49399272002c3eb400786ae001c3ee4e0b853a1aca704c6db0dbe0b7c52f4e0795560cfc20e841b0db51e160ab872d0f093816270835308cd380e4cc8509132d38067008293051225ca700c977051a26426ffcdff05020a344c74dff92e609dc4ba4dfd9bfa143428989fa9bfb28242848a169bf711ec19c84969bf314ac296800a9bef10e422183de9beb1af42438969017226da6f9c6bd108d37c605c848a9bdf26dc2f989b29bdb288c2cd898c9bd704e40af4de98f82179a6f3c5ad0b013796221843f067d378e018802d092d378621c845e9bbf110c1d54ddd8d7e1af45074dd99bb2376e51a85f3144537662a78a2288e311c449e4dd78be6153a6eac54f0fe5374e51785f31439350600e8d409ba3) (q (ReplayFast.packedGroup 6 0xafc16288570dba180c45f889b0d82233a6eac59b18d305dc634869c9a2f051468b489b8dba180c36f80551a8e07a444d807d06021bf468bc13f0579226e02980571542149c27f448f80122074451855710aa0a242478ef71025123e004881d11463754467855710aa0a24029801b0032345c72d886d091e03ac7928f2702c1123e24780c511361be272dc8a30012155c42a80530036006434f885910ca299c57787391cb603ac05784870a0e1bf41718269113d396e0a4831105c63c9437e4d1780a6006c00c8d169bab00242ab885505123bdc44988670012155c42a801b00320ba434f885910ca299c39c8269062202bc0a480ea9793225c5c8c24f03b1226e327864d00f9155e2ab889a918716042c3864b033d200e0bb8e7b04c1155e004855710ae3d64004855710ae200c79488ab1722350435786b1116e128c253826f114e204c1a880a11e6e2f2444b829b1146227c0aa8dd511862a9446782e90f920afc36f84d108da2dc440283b70ef2035a6eac009001a2e4435888031e5222ac6a088b70d5e128c1378009094e204c050855710ae229c1a88f371792225c44f829b11462a9446782e90f920afc36e85f11ba92f26453817717922b025c8c0091ea20024401847f1cbe396c7328b91114e200c79488ab08fe397c72d80a106a2162c004855710ae3cdc2a785f11835397e5c888a710063ca445583510b1600242ab88571146397c4618aa51e5616ac2e288cf057e203c3f886dd02ee180c74988bf113e20a4317818f1e21397e401826f050e397c3594f37906220cc58a87ad04be2d442364e41894e317614f86b2972300247a946cf831e06ba2abc00917223d547af8f391722200c79488ab00a6006c00c800918ba22dc2ab86a909c63d1c050889301ea03c409a8f3702c1155e4018f291156317445b83511ebe3ce45c8858b08fe00243598f41058a21a472d829b01421fc47a381770d9e39042ab4f4190063ca44558c5d116e3ce45c880091e82003262ec00918ba2e427afcf391722200c79488ab0012128c25388a7102602842718f471ea3317445b4f4780120d4423688050f5a09840bb8f47112d3ce679c826f00121acc44f82711e6e21a279cc80300123ce25c8c80300122e4413786b51e73129c73288129723200c5c884a31e712e466a088b710063ca445588a706a23d443d58b151722200c79488ab0142224c2538f399e721aba7a8cd41116e200c79488ab00123d440508893094e1ad414e829f11461fc416288f09ea3350445b80190012007412f8261058a05dc4348897053607647a4c24f00193cae2db8f41116d399613a886698cf02846338c7e90bf217c3e5830e9a6305dc44d4d1781ea03c409a816090073d4445780091a2e215c40184d11a6200344558f2b0e221ac473285c3116e3d244534d319a62233c0048d1710ae3d744014f51915e34c446780091a2e215c4018f511ebb13c47adc6c30fad3d460048f511eb31c440064f5782aa2fec5aa853e9ea322ac79584d100123d444098009103a3ccc44f4f49801232347a488ba9ccb002402b801d0a8e39947614f51915613440048057003a0a7c40e87f10d82211c7a886af1eae22dc3048ec29eaf162c004817718f20d447aac8271ea7170c0064f5180120a7c3f886ad095e35044538bc9116e3d3e1a88f4b82ee31e2698c8af0012345c42b8f2b10061344029801b0032015c3828f4b103a227c48a8f4f1a6222ac27f8f330a4e14a4449807d053a0bfc79286fb01da197435684af101e35044538c8d116d34c67a7826f115e227c0048d1710ae3d2c3828f2b1a6212a425686ad114e204c6a080b918fe22dc40887b904d609a40c282e30df618b422383a30b0e203c1c0858f1a4d3d3e457889f1006002468b88571e96245440e87051e561ac4359858b1e9e203c7a884a9095a229c409838117ea09d405c88110f7209a417186fb0c5a349a7a8c89f0012207426880530036006402b88ab09fe3ccc29385290982224c03e80eb05fe058437d82d704560af27a7c0091a2e215c3828f490d613d3632886fa9e971c1437e82f911462a0411882e30c5a015400f800900ae007418082a9103a227c03e86dd04e2196c3268657101e18942b285bd0b7e162c45387f107022f3a795c0090a0e144c28488cf0fae1c1454086fd04620c0415b807d0882133a68bc803115e014c00480570d92140c68b85070a26233c006870b1e553d0e17c870d0df9345e457880300a6015c36485030a0a34c42548009095a204c7a188a71a2e22dc00c801d1e96203c1c0858f1e9a18b435d8bf5119e20344088a970f72207444f857504ea02e40c2818f04d2225c17181d50d561bea7a6c58f070200242b7883d0f1237c44334f4b9e8a00247a585810746149c21e8c010e053d2e004864700193d0e68b80090d4e3d0c7a4c5ab00193d0e0048f431e8f17140064f438b9e3d0c7a2c6bb119d3d0e79585270a523cee6a3807c9e57002402b8ab116c61bf4327864d07f601f409e84ce9a2f007c004801d0aca31762db800c900729cc45580091a2e215c27188af003e007444f8c5d11463cec7958893103a09c416288c3100622dc2db8564900700247a086b10d5e0a7c25787f1114e05dc1a888029e8300242e285c30fe2329c4534f3f81463cf61a9834b14dd3cae27180b902aa3cac4028bfb1135) (ReplayFast.packedGroup 6 0x426533826a80fb1cb43de82cc80af12840634055844a094a029c5070e05007e200840308cd007600e83110212041c234401d821e042c234401b8be231ca00cc17104c1003e15785e88013002400680090aae2154029801b0032015403e88cf091e215c38a88a311361a7c42d8859160a299c45788ab14e6007c45b889f05d209a4057800f003a069c05e8091016221b42358c9f11260d4426988270fae129409980ec803b01f446780550012123c42b87151146227c174889b0aae215434f885914ce099c0c28019003a061c0ca8897117616bc0e9867b0b05003e00f88b7115e22ac004855710aa015424788570e2a228c44d869f10b62db4582888d001e0d2c23380570f3a390c5c8881c834f221c00787290f3e015a00fc009091e215c00f801d18f5015e53988af0012155c42a8055091e215c38a88a311361a7c432873910b2299c42d8b6d00fa233c02b801d0d82211c3018ed30dc222dc40e889f057e0ba4133825d061e05e40d38cb1047129ce45788ab0012155c42a8055091e215c38a88a311361a7c42d8b6d160a2234443801f001e007426886d30ace22dc40e8e8b193e119c0518353069629cc394874b172305e45fe4a738012007c00e848f10ae01543698567116e22bc45584d10aae215438a88a311361a7c42d8b0508ce0d44413807d119e1b04423889f05d221645338267030a061c0ca88971176171c78048af80fa2e44467489b8012155c42a827d10cd123e7a2807d80aa002438388571136216c59a848f0dea1afc35e8301056e0bfc3eb8847099e0fd403e489b8012155c42a80550e1e228c44f827d1135123e02a80090e0e215c247870f11461afc35e87d7108e207432082c50e061b4429485270be201f4453c1e70bd1123e00484d109c629cc43540559a62216424788a7119e1bec37c814500aa14ac79d405580aa123c45388cf0df6227c13782e314ce099c0c2826915de1be42838009111a221c00788af017a02fc24183770b12203c0cb81951e3d22fe278847c914f007c00e8e7b00aa09bc62388a3091e34c442c8a671a8221843f4885b16d6396c44f82e904ce227c2478c471146015413780090aae0a8c5c881cb0b8e16bc45588a7101e0d442a785f10d26112c1dc856d117d396e00488670012123c02a8c47114634c442c8a671cb6160c40788650e7209bc00c801d05d21b041338847031e225c0e98235061e0afc40e82c51b26215a72dc26f1cb53506004855710aa162c6a088b70b1a22ec2c18e5b830a2d3444f4d3180aa09bc44d448f80aa09bc44d8c471146002424788cf0c5a0154137886110b22a5c44f88bf0d76215c732862d0012155c42a801f003a18fc407856f0c06163479a48bf86ee299c57f800905d209a437780af0a0e120424d886c891f18b402a826f0012155c42a888d110e007c007801d0c8e193c3268641101e01f445f81271a62159c45b858d0d3a218442c8a9714ce15c42b78377091e1bf41718141113e126c691819704d222bc05e8f1e891f00242474d318012191c407855710aa18b400c801d0be219ac3388d41116e1634350885b10c22dac54b85510ae206140e98d310fe131ee3098566988f002462388cf161a193c326864100fa22fc17e848f0df931de0bb846504c104de2cd8136988f002436086bb108e215c3018c1a979318fc740489b8012155c34f885480ab002444d88cf1cbe002402a886b1136233c00f801b1eba11f25c8c009003e006c23e86bb1eba215a44dc89b06023cec44d82f91146007c00d800900aa21ac23e84d10aae215440e80530032193437c85070a563c944578ba91912216463b88929137002437d86fd0c9e1934320807d117e123e29486c50fad01562478055119e226c17c86fb0dfa193c32686711b5a01f244dc48f00aa233c63d8c47003e00742b388b7091e002440e855710aa215c44d8bc90012155c42a888d110e0064007801d0d42216c4308b6b16da2a5c12e825f02ee05c40bc809b0146225c1278b910b8e16bc0e788a7101e06141a885750a9e0dec7434c4780aa233c24782bf05f2351c37d86fd0656193409c807c826f0a3463440558012155c42a881d1136002440e848f1cb6218454b885b16d62f2400c801d00aa04dc2dd824f0b8e16bc45b81cf114e203c0c28351188e15c42a788470c5a17c42f48ef7844e068a09bc009103a396c42d8b6d003e00743f88137057e09740bb8e7b916e159c3008e658d8222fa09bc009103a123c72d885b00aa1fc4732886316ca2db41988149026e204c0508bbf04c2209c0bb85b9116d04de2478009103a155c72d885b00aa1fc47328329066204dc171885914ce118c00d801905ea227c0cf807d04ce063c13488bb015e16b432480f10b120e842584e6596da002400f801d0cfe159c45b817704ba0afc36e8e5f8d76215a02ac009103a123c72d885914ce21845a3885b16da2f246a088b717221fc40bb825d04c20afc05088931cbe08d412381af030a00243f8846300aa014c02b889f031e22ec46185830c7e111433886c303d201f41fd86dd0fae345c28284c69cbf00245c887f106520cc4171815b05ea227c03e819f04ce063c45d86490b052e4600c801d17212f26004855710aa006400e858b1a8222dc2cd8bc89cb700242ab88550d3e00242ab8855113709dc433448f88c6002440e88a3091e))) (q (ReplayFast.packedGroup 6 0x2a3e6418c971f8e02bc58d869f10b62db4582806d00d601bc2af8561068205a474b8d2112622a3c76280cb08f13486045808908d602540508d209637022c0448b1a9f8f144c2438efd125a1cdc4a0878910c61a6c2cc893d129230865c58c209f83168c4a44efd8e6e250477e8fbb8b5a252277ec51308fe023c04483df06ee3bf4710ce210d3d3bf6045808900d609bc5f98fc0963709bc0798b1a8e6f023c04485131dfa21645778737181624b424183771e260f7a605caef17e91cde39b8c0a9e2716e44a44efd88fe1a6c2b4808f011201bc2c585931e2624b2605c513127a314c42c8aef10b62c145b5847f0dca01bc03585330b1a302c77e8553124215a423f8177123a2e5c1c0892d1f763312605c06d00d601bc498848318160d045f1846709a63f1626389389f870d6c68d4fc192323efe06680f29e270f7c78983e09f7b0a2474b4fbb8b8e25227dcc60b06c2179c222833e9ce7093c347484b8b52212a0b6c85914ce09ac05e80b904ce04b44308a97168e15c41c08db91e3e1d4c0b6873d1ce517f635e8b35160a138c2338e8b014617f43684fb78e5e214a7dacac30add3ece24f84749f63107c091805e9f5f0b6436e4fad8dbe1b6c16d8b809f5716bc7d4c19d0b0530fe2fc8c3e9f4f0bf437e4fa58e123e8e32e8fa185f61bea7cfc9250016219a69ccd3915d23e760a180c69f371c541278696909716bc31546cb96da2cd45828289058a3dac74586bd1aa21b2c59585fd83ee29b4204804b109617f2797cf2f09912d560518f8f16aa11a27ccc9190016204a7c8c27104cd3e3e0a984e50a7d3e361e88bd89f170b5c4944f89811a02240e986ad039d322e64589489ea305e47a84f85898e3e0e1fb8d1a9e8f0cd42414f1b830a060c0e9400980123c6a78ec0091e393c0e0048f02968300245a0460d801218323d7c0090f5d38260048e08973300245cc4d578012355a742c0091d0939760048e5c978300245e04e5180123942039c00900e5372e0048dca9bd300246f448f9801223e2038c00900e100b6004802c80eb002403a402f801200ba6f1c0091bc500c600480309203002448048078012201a459c009116535360048d4c8c47002431147c180121f025efc00917bd2e060048b8097c300245f04bc580122f1258cc00916312f1e0048bc694f7002453d4aaf80122aba55ec009157929f60048a7c80bf002402f4a5f8012297a53cc00914f139f605081551e8e035c73e873f00753df62668731099d3d6e19e873100d601bc1cf852f099a0ac415d8f5b12a2301c36f4f5b92922ad46734f598246045c15e46819c1602aa191c009005e00c40158d1b1eb617c47be8f890fe63e2c7c18587101e0c8c25488550b1a0034629885b16d63e1423e83db197a1a0436f43239efa3e3436f83231eb22152191c0091efa3e3436f8f5b1f1200bc0188f830b0e203c3f988270b1e17c4039802b18a6216c5b5855102d23e3c02c881d1b921fc40e981d50d060c8c12a4f8f80123d6c68d8f8e9f1b3df47c84f8380123e2c7c48f7d1eb6346c7c686df1f320f4423e8cbd023e297c7c14f999efa3e3436f8f919f123d6c68d8f9100193e5e23e8f95823e02aa7c9c41d06dd3e4630c8cbd06de11f27c6cf8d1eb53e2e0048f5b1a363e2c7c7cb8100193e2e0048f5b1efa11d420e8f8906de11e4018802b023e1b7c7c583df1f1b19f40064f8b80123d6c03a868108b93e267ad861300193e1e05484b69f0b0d042a74f83841a18946ac8f8186ca3dfe23a847d095602aa7bec0091eb6346c36986d917be00327adcf5b00193dee25580ec9eeb00247ba4f79881e0fe27bac49f1bc53d6e0048071005a00c403a8d1b17c221a47ba86db0dc2318c38882bf109e21547bb8f5b155214cc5d7881314e70a540aa8a729eb73d6c4274f7785d2219a7bac4f10fae3dd463286c3109d3dd60048d1b05b235327b9c11906593dc608e815e9a9f09dc6a7869c9edf19442c44f6d8a2614ea7b5c2c50da129b61a9834b14d93d9e004802f0062162c2c6880f1ecb18fc2c24f639eca3d8c7378f669ed3122421684869ec715444658f629ecf38cc52881af03e61c9a737c18d1cde15c27b2c1751ec705b45374f61817203425cdcb9b08d52c460508b109ebf171435b4f5d8caa229a7aac7070df53d461648d5096230d4458888969e8f0b040bc825a9e8b14242414f418a4a125279dc3a5093508de11b8175035d3ce617186fc8d971b2c68a4f378e4600dc1bd83ba9e6b1c1c37e4f2b8a12121a794c4e308cd3c9e2638f11888e179a76ac6570a4e1c0a769c57f0935086638186730df9084e10c82129d1b059412e421384260c3a743c155191239ee2a2842908a539963858b6e9cb71c445b744dd89ba11a272ac2c104ba07be0f7830e8127026c0494d418586054c5394d318c821c7a642c5af0b0531ee160825e98833b5401b426584e221dc43e87a70f661ce412e8c4104c9311e0f385ee981f08c41814bfd84e2303a0b9c1731d192cae1618e5494e71a7c5ab8310919f16cc35a48bb8a1231fa45bc2c50142138c58348af8a223a42455c6b30d5e16fc15048038142200a451c0d3186609aa44fc18f070236aa44dc7170b861ada44bc1770b3a2b02449c19f0b1122366428488910f0b3c3cfc72d0f79155e595825e891f1ee4135440395a20e320d3c0bf090d) (q (ReplayFast.packedGroup 6 0x61c0c580350d42218443187e916ca0ef41dd844f068a0bcc0a580d485e7234403f888b016a02c4529414b8d422164533801b11a201fc44581550296294403487250f8602c41798268949b05942a848c785f21c0a401c01b0ffa25523c1c01b12aa06140ab89488d030ddc1cc848912690c6e13a892082af191c5d6401b8a8e0234044806d00d6013c0378681129a3a5c526885b10b22db4533801b0b16166c2c68599100624744a0892d124a24645f98157195624c41788f1b04d50bc605780b915d224d20abc01b100624644928681129a25242cc892d0b1a25042cd891d0b16293442c8a67011e0234044816918c2074c0c28c25017224d45bb83990c7e152c1ef401b9906151c18d87830d022534037806d00d63a5c178891d02ee055c48c828f149a216c5b68b6b003624a4027804d05ae0984655809512621b84463847c863701bc036806b1d2e0bc448e8a4d10b62dac00d89290a8e37242f886bb12a2077416b86e085e3320c037806d00d63a5c340894d02ae24641478a4d10b2299c00d89290a8e023404582d705e20c6c67b832c8637151c0ee801b12520c6c36f42f185ae2494046808b0112013c19382e304ce06140c181ce82af006c4948157123a0a64178892482af01bc036806b1d2e1a044a6801b0d762fb40ab8931149a216c5b6807f111605dc6ea825d04c23f540fc80a30812221a178c681129a01bc036806b1d2e09dc00d8929149a2164533885b16da0bc20abc06f00da01ac74b8681129a2fb44928157149a2164533885b16da01bc036806b1d2e1a044a6801b12520bc6046808b01120bc40b48177123a073c0c2826704d60b8c057832701d60afc7f342f1811a022c0448d4f04c20afc04a832719de03aa0abcb67094224d42898681129a293442c8aef095624b47688463019e218c4128a6710b62db4037806d00d63a5c00d892911a201fc4458299123a24940bb8d4f04c2042c3c080a70ec21d8c391818704ce0bbc178815696cf293442c8a6710b62db4037806d00d63a5c340894d003624a439b8a77181a24945b38299123a05dc78b826096cf0234045808901e603d40578fe719a209a2526c06f00da01ac74b8681129a33d448c8c4910071a044a6801b1252151c027859b123a0a640c18c608e772dac2a7473584d62d9c0d84681803624a466d86810dca308c4a4808f011a16ac31f86948d031cec39a8931003624a42a388030d0212b4526806b128224d4289892d07022464037806d009e3a5c0c1894100da24940d18dab1f12323a340c01b12521cd4498880311aa01343408478949b23540268d251b4602aa401c01b19b624a239dc7351262006c494873b12921c5c6948cc08e771cd449884a9003624a466d8e0e8e6b320c39a8941003624a4036806b00de1c4c6258b3d1d2e24744a485ab1976396c358863f053a1cec48c859d014224b43e78fda8e7705dc137829d124a24644018cab125a1e8c6598a670e7624d239ac949003624a435d89510e26312c526808d01161cd4547c2d706611cd6137829b124a247454785910e6a15c2526c01b1252023c046862d149a25244a887170d261a542f885c31a4224b27fdc3df06720dca7fcc4ad1dc53e0e7c189389fef102c20285449feb07c411c4e918a2e3a427c2c73f00712c0614388b68e930a4c782401b924a2c0448e827900363fcc4a08749129a3c1442c8aff1f093fce13c8591031e15c47f8c83f0f722d323a4cc8312921d2465d4fdb996624d2526c9490e22293200dcfdb1282320c316801b19762522548ca910bd1006e4a689251602247413c859b1906151c0ee806d00d601bc74b81771baa006c6a74fdb924a320c580891d04f20ba40c78949149a1c444a6869f10b2299c7c889209603023c0468949160218b47ed894d0b8a1a543888c829fdf060c0ec4fdb924a2524580862d04fa1a7c42c8a671fde25043178945190601ac036806f0d8624e43018fda874b0cf41d24fef8b5e160c0c28b4c960324947f7894d04fa2c047c2c92505d201b4035854700de1aec37786c10d8625442838945127207747c24fef9292235436089450d7625443888fed8c061b6a7f5c4a109293fa62d981a3039d3f9e04a825f12413f96162825e91fb0d8c47e4fe38cce17a25ffc08f011a2ffa7f0c06d00d601bc34f892509d709dc74b434d89d60d342334fdf8116022402680ad01e932e6047808d0c8e32e22abc381172e1f9228ec27b01420b142ab8fde816f02dc28e84869d1310c47444fdf85d22a2a7eec3f7098d3f6e7c185e69fb316641a88fd49faf07cc1874fd58d362a742a94fd39d960eaa7e8c4f101953f3e2f985509f9b0d4449642cb859635427e5c1071dcf3b9c2294fc98fee114a7e2c5070a123f127e3c6ab03ad3bf615f825a9a43138c5f34c9d811e02342f885f31939325e320894497df025406b4beb811a022c5f54b1b9636250455289351a1e2fbc49e4c1796d6202258dc64719752a3e0468089030a063c48e829b0b8a075a39bc73712822a3c7e08a8f0b163f1c77e892d0e6e24f43c1869b10b62dac5828c16951f3bf449687371f8e02bc58d869f10b62c145b58a8f127a1e0c2cc8c17982e24c449e806d00d601bc02886c30d761b0449c8951128a11d41a0836f0a9e0cec2f884cd0bda0acc3704c17815e022c044835108d602540768c171231) (ReplayFast.packedGroup 6 0x27c00d89550a8e013c13882c50306077448e888f05e625020eec09f00a62464046808900da0a7c7f481d8813f006c4aa809f180e0772166c79f05a1077604f894912a20b340ee85f3128a3694036806b00de1afc7c142cd83ba006c4aa808f011a17c42f98c970d210776492894d059a006c4aa809f0e1e24a4627885b16da2cd45b5827d05c21b4426884e30a9e077449842e18036255404f870f05c10b364a6801b12aa151c2c5858d0b32250449689490c5239141c98f66813f253400d8955013e162c64582cc813f253404f89510296014c48c88d100fe01b4035888b00de3a5c5f683ab12520b14627885b10b22dac59a8b6d14ce2bbc2a88f6b02f2134427184e709d21d1c396854f04be24c43b38341012a029c23b8091094224d47b48f0f12490eae00d895500de01b40358e9717da2544029891918320a6448e8d0b16d6052c626431b857e0eaa178c4ab08f1027e4a6809f129107761a08fe708f9027e04f89410036255456685ad125a023404786470d2617c462a854703ba312442d8b6b0a9e2fe42a883411262152c23a409f8036255462a854703ba023c0448c4910b62dac04f892d0db617c4444409f8036255462a8c4910b62dac2a381dd0db617c42a78bf9068211c44984053813e0bc4029858b059b0b344a442e18ae624a2029c06d00d601bc74b892504ea014a0a5c01b12aa32744a4405380de01b40358e9705c2006c4aa814b1282014c546886105e22544629894d11aa027c41987390f5a20a4468807f11162fac4948155058a22dc6ce83151e0e097412f893105c608541738171012a349437d89350c5a3c7c7da42e1803625541788951013e013c02682e10d7a0be44a286fb0c822522178c09f003625540a5894100a62a344308c53129a20cc39c831b125205542a381dd0dbe0bc415f831105c61bf42838315042a1eb4036806b00de3a5c12e805310661eb4783882915de052c4a088d100fe222c0b8892505ce097c04a80a11262349449a8f1f1be10c6e04f854703ba2d2204fc053151a21840a58941003625546298ccf1299014e0a58941003625544a4809f00a60c6c385870f129a1634490892912a20b141d5cd4f12490c6e4a8801b12aa327470882cc80a7027c4a8894900362554468807f00da01ac445806f00a624a43878c9d059a162c2a78e9702ee05e40b8891d0b8a171c4a6892d0d360a3c61f834510b62db46db87470e462fac15f8f0680a7006c4aa8949013e25441d5815500fe01b4035888b00de152474b817702f205c414382c500a6139c27487270f3a2c6c3e587a706360ccc68d4053858a19047b5887b10fa209439c831105c6014c29f45499242252400d8955013e254464e870b129a152434d88650e72216c5b682950bf217ec0aa807f111605dc1628db715d12c6e1888315042a08e2574c311062a1c9c10a879d04711f3e32086818e1e2c321d5c945180a027e04f89490296250400d89550a8e077462a87070db617c41d5892d0b1e153c1a084708757006c4aa87070a8e077436d85f118aa25041d5854b095225342c6855087570eac00d89550e0e151c0ee86db0be22504047808919c20f84662894d068233e42a743ab8a8e077400d895518aa2ba438386db0be2023c044806f0b1615442a7854b06823f4c1ec409f8a8e027c0ee89311292006c4aa809f029625041d5894d0b1a315404780890f9e24b434088898aa2153c2a5834107c2171c48e8dc912411a0600d868112a91f3e49889490036255404f83ab129a2fe4340c5f118c50eae00d895518aa222458d85f10756338204fc9311292006c4aa8951013e1c2c64e82cd0757162c2e18fcd0a9d0b3600d89550a8e023c04686950c822f3204fc93109c625240a589410036255403f888b129a314c42d8863160a209416685fb0bf232743878929013e1c9c3fb8a891d0d027e14a809f193d0b360a5894118a6218c412885b166a2c142c684e300fe222c69085510a9e1b441a981f508d22fec04f87270e5a1fdc3de8e8705990c6e468807f11160a1c1628f071b6e29ba178c06d00d601bc49282751d2d0a5e1bb806d00d601bc49a83ab09060cf47e2414b92420a5c496814b003625543e7865105e2253465985b1126a1604492831b017209ac648868085e3006c4aa87cf0ca20bc414b892d019e151c34c8fbb011e0224028858116ee0e4c25a837307c11f3e178893101420a5c496801b12aa151c3e7894d16ce24742da8c308f9f151c047808900a232cc2d889350f9e3fec1f04b6785e224c414b892d0b362d9c41987ad17c92d9e0bb801b12aa023c0468551129217c432385ad0d212ba61ad847085e32ba44a68297125a052c492831b05e229a6534826a95d30a5c49685b10952023c0448fc307c10a5e14b894888e311d4238847c8f8718b4586478385ae1b8a14bc78300362554067808d0112062c4a682970e1e1c1c4948951052a1a9442d8b6b0f8624742d78d1f0aa205a415281d89007307c2a847c38f060a5c00d8955031625343878929052a1a944308b47029600d43e14297803625540c5894d0c8e023c04686950b5e247401a82970f06052c3508861168e1f0e61b81b08f07006c4aa8599129a0bce4a4818b8e1632e20a5c01b12aa06140a5858b0ffa160a0a5c92506361e0c4968185100616242c18377129216bc2d5891d129a))))) (q (q (q (ReplayFast.packedGroup 6 0x1e7e18d895119a615cc494894900a2006c49e808f011a1cc46278861152e1e7c34885a312820e042ba87310ae624a46278861152e006c49e8949011a0144047879f0d2216ec48e85a318b225023cfcc6d12911cc64a48051011e02342c5859317a21a4218dc94900a2014c1a0801b127a343c4a6831b12aa318c67884d11fa23454498431b803624f44a48d0f129a1cc434d885914ce15cc494806d00d601bc74b831b0b76168c48e8941124a1cde174818f1f210c6e00d893d1292343c4a6873100a215840b4831b0ae624a400d893d1292343c4a682890e621a6c42d8b6d00a2014c1d6847f0e6e12c4237876798e6097218dca7706361b82398c01b127a2524687894d0b2630844a04721829a30a22b9c57304ca336c39085728e57006c49e808f011a3432390c01b127a023c0468d0d12911ae613285608ae724844a6857312a21ae4132894912a2006c49e808f011a01b403787150d261a5c2d18ca30cd11ae60298341181a1ae41328aea8d7313447e8869f1a2624c2314cb0508cd15ce4a6801b127a023c046804d0be2334c4a4870f17fe2fb434986971a6a1a942dd894110c2247454b87208a930a241628d5080a7014c164c01b127a157c132c0511291014e029826512990a5e35680ec847723642f4405380a6006c7e0893c80a72524029893512820e042c5801b127a16ec492891d0502063c6a140cb952e15d203fcc0b10b1014e00d893d129216dc2dd894d123a310c4908925003624f44a485b7129a162c350885b16da014423f8a7700a624c42b38ec908f9014e00d893d129216dc4a685a31282162c350885914ce16ec48e818f04ce0b8c4308a9700a624a40658cd50e1e01fc37d40cb8e2a312a028c01b127a17c4309805080a7006c49e89490b6e25342c585a312821a8442c8a670b7624740c7826705c6218454b885b169a255403f86fb0cfa014a03fc62d0ae1014e231894911a2023c046807f11161a4c38187070a4625446d886ca80a32544026c0cb1262138c028804d0d921414036806b00de014c4a68e971a36249413b869f10b621645828aef0d7e1aec35e893912aa119c4a283f7098e0d0419f85231eb60a5a0c5c0a104ea097a029c18b019624c4271801b127a01b4035806f1d2e324c0298919014209942b283411c7e062c649801b127a24740298919019624c4037806d00d63a5c1328565051622dc05084e311a2222c7608549059205ac68d819f124a0ccc5fd87fb100220145338b470ef20d7419c892d0b0e00d44a080d30b2e063c058826703661cac10a87a10475099600d8cdc80a701bc036806b1d2e032c49884e300a624a47b588770ffe1e9c1324053853a014a132c0cb009a02b40c58c9300de01b40358e97123a24c427180510d92141400d893d01160224492827300a60a7449482c51ed63284595825d04be05ac04d826501da1ab4770856484cb21ec412892511a201fc035888b015e037c066826505ca0b9c68d83330e4a1c8c5288747089a14ec036806b00de141c28584931272152e19e84c680a70134056808b011201ac029418b819624c4028804d0d9214140c58d1a8a9332ac247c2751249014e7ef805301d5062e037806d00d63a5c271801b127a1aec35e86bf12aa251449c83f71efa131c49282bb0a0e148c2f789350de23ccc6b1829f1231032e00d893d0196253446a848f019625340c58c5f003624f4238c5bf05c1032e68d801b127a01341b180cb08fe29dc2a440cb803624f41b180cb08fa025423a84711282062c036806b009a01bc74b80ab095624b42c9869b10b62db42a585bb1291152e00d893d0aca05a45f682608197006c49e84710316032c2e08cc509562464490854b10ee2d6467a454b89a21b2435d8f6b0da2255449482bf19d62faa065c0cb08e2006c49e806f075223b467344718316006c49e86c919a6346c1b184710a961cc43fe8d2e8a972534037806d00d6006c49e8e970b5215940b4847d012a249413b8b168a9311d423e84a1015511c600d893d11aa11c4247ccdf08f911c6026847108ef12b40554471803624f402682f3053e02aa170c4ad03bb0a7c35a418b923a062c0ee8941003624f44a48b8b19cd0a461748f9083bb006c49e85950b2e2534573892c8317062c4a681dd1282247449282810d3a218454b801b127a01b4035806f0d7a1afc61e894512720ddc4768d1a83bb1aec4aa87fd00da006c49e819f1f82160a0c5c91d05c207744a089490316334a0eec949003624f4573892d093e24d41c081dd1232023c04685b7052224a438b86b10d2a2494137862d031e02e42bb83ab891e20fa148c01b127a16dc573892d03ba246446a808f011a0a444aa870b0d2e18046734291852205541c080350a262e5c3b887e501ae3b341dd42e1803624f417089490b6e1ad2179c5a50d690b8600d893d193207744a4801b127a023c046806d00de338417089290e2e2b8434b86950c0219a2170c3050541077600d893d095a25242db8ce119a5052e38b86b8813f1c347054053894e033200dc01b12aa027c46a80530e0a1b7c7c58053013e235400d89550e0a1b7c15f86db0be201bc036806b1d2e24942a3804f00a209c4154818303ba2474447894103163d343124053813e006c4aa8ccf12a2027c0298919003625540a582e112520a7460c42e180de01b40358e97124a) (q (ReplayFast.packedGroup 6 0x33e62c682770d41094e20f871304a60cb4194811d053a017c10081110579094e20f820700be3d6410f82530c0607a2195c29b06520cac124811d00bd33de2d78f9a911b223434d4cf18d0e19f41074cef9a4a3ecc08f841d00bd33ae26484c701fe0fbc02f4ce98e2e34a214ac29512ba09f44ad4295852a0a0c4d44ce78952170c6704cb98e2632e266fc65d0df5337616a82d300bd336e16d8cd985b2017a66ac6df0db60b6c5a04cd399a22f7c16c8c9899a31c1c65e4ccf83f23f5a0f7c1f503dd331666289810b2a2862662c58d0b36260a660ca210b36262a00dc01b1f6132f600d8fac8013006c0044cbb80363c725a0c01b1681183600d860c8f5f006c3d74cb9803638225ccc01b173132ce00d8d56994b006c7424ca3803639725e0c01b1781328600d8de88017006c0054c9d803637e2459c01b1165326600d8d4c8c47006c31147c180361f0264bc01b19792f7e00d8bde9703006c5c04be180362f825e2c01b17892c6600d8b18978f006c5e34a7b803629ea55cc01b15712abe00d8aae957b006c55e403f803600fa020c01b00812ace00d8ab280bf006c02f4a5f8036297a53cc01b14f1324e2ca818f14d61a72647c25d04c2154c08584090e95322e2c681790aa207e412e4c83872e1612639c01b1112002c018858482af191c0ab8581072e013a636c58d0a9d319e30185ea98c3006c27984ef00bd317e2848bf498b7128423d4c598412060a62ac2871e0d313e00d8d1c989b006c29385291a39312e16487269893006c6a68626988728ec17489ce986f14ec7678ee69867006c52f85e89863124c24d84a5018d132e00d82db05b20ab402f8a7b07de132a614c01b00161fc23ddc273031e16440bb8553105220cc5618a670f321eb42b8857504ce09ac73781af04ba0984217812d03e20c1c08587530f7530962c38581184708bc0cf4c2189de133260cc2e90ddd30362898d089817301c52086bf142d301e35d8c058d8628525ffca3917e71aec51d4bed84fa340a5f5c01b0c2635745cc4be580360da4747855f0aca242420f820b00bd2f460c785970ae92f3614d87171ebd2ec621e833d07f12eb61f981e8972f16cc2c14ad58b6a2b525c5c65d0e052da60a28b6896ef168c2c14b738b320d441dc4b69827a13225b3c1e50bd122de2e388b6896b00f425a4b178c9a1be2575c2410d252ba617e82fb1d2d2b9e14f8b68959b10d474c4a8f894602224aac35112a929de3178aec94db18bc7f9496786a20e044aac58f15d9254620883fa929b09c414289749293016428249458b1e27824a0c01b1e051ff63fe899c927b15bc2c88986926b10d4206845c92632f8c26784c7022e106c282492d81420a1c62d49298a56195c37c49258cb21bea490c2310cc5247613880b9014205545458c3301a1246600d800b10ad23b61ee83df082a0dca46ac17716152346142888e919700f40ec48b7807a075a445c22f1113006c72847fd92ce2c044e545fd84b217f22aec5a50ab919862fb8f228cbf006c089805e8a03197c03d866089fb13f402d85008bfb004c2fe479f802a29b2136c27904d91d9e0148f1e8e6718046e24731804e38ca1f4c3e91f711ae613a8c668abb3a8473c448f917238e21d2c2950e650b261428ca084cb185477d408f8b22232a046c5911d35022e3258faa811310f41d2406f8036002c407406d8036002c434406b9762014e00d800b1201013e00d8b72809b290473f8a068037014c496801b127a3c4c0268951009e01bc036806b1d2e006c49e892504e202244a6869f10b62c145b6826512620b241a0846709a21ae4037806d00d63a5c00d893d02d215743b34089809a254400d8d19127901463bc8804809b013c037806d00d63a5c00d893d009a0b142f8879f0ac2157c49881690682138c492831b194a1eaa027c06f00da01ac74b804f00a2123c48c4051809e09bc00d893d00a624b402888e51299013e037806d00d63a5c00d893d00a624b4028894d15ce24c42de8929009e0a7448c80a1011e254402684e30be215842af8169068238fc655404f811201444a68929011a022c02789510e262a3a027c01b127a014c49685bd009e01342f8817f0ac1022600d893d00a624b4028894d15ce24c4494829b011a16f404481d902d201bc036806b1d2e1ff459e871311ca254448c84e316150146029892d003624f4398891d0b820144498826584ca1e7a028c9290e6224744448951003624f4029892d0b820142444c01b127a014c49685c100de01b40358e97011a022c044804d09c617c47f0885b10b22c145b68a67181a24944448919053207640eb8169030a098404a8da11b312226037806d00d63a5c00d893d014232ac23681690682158a3fec01b127a014c49685c1011a022403687e58346075a398c731011e254402685f1034a006c66c479f80a624b400d8b851279023e398892900a32524047808d00a21c5434b473180a624b400d8f1312791cae1b4847c8ae70b1418dc27104b9014e029894d12920144395870b0fc9014e18d894900a215cc047808d0d32014c2c587310e321a5a029c31b12a21e7c49a85731252313c3f2885914ce0eb4029894900a2006c49e808f011a01b4035806f0ffa1a442dd85a3123a25045c98293124a063c13580af15ee21f635f89388ffb1f9418d895119d225223f2c31b19a9) (ReplayFast.packedGroup 6 0x350a1d3cb69209613c40e68c6108360d042c5836f0b5a0e9c169824d1eb60f540f2900487ab3f446ed8e3f1fc2216c5b58fba874f2da420d836f079e07348258c6109e21c646a18303028a40a40c0825783ca17a433b82a8839b2da482584f108e613cc7c6841b05c60bfc17c830102c20f542ad836904ae16a42dd84610e3e1cec1d381cd10ba01b44a08e97123221540159042839b162c51b869b10b23b745338041039a268407789b91492325276ec85910ca299c39c8a39134226e4524826904ce02bc0c280ed054a073c11a86bd1db91cee291905715661be212bd04b07aa156c17c82ff16d2318412b8b692096318482e8b691f1a412c18083d506d2010c17c84f302c211cc15180f50e7613c483185a305c60d042c58e3f10c221643f48a671d5e1af482cca07134a26f4190896e8e77148c063849487ab2da482582f909e60c040b08c6109e211cc7c6841b06820dbc1ea873a90bb149c32b885c8e770c0417c82ff05c6162c82c873b03ca17a432b806d12823a5c48c885520870b1407690428e772684524873b20c728c4830c6bd14791cee6e98a390d3a1af442d873b1435417e17c82ff04af095c15450598b1616b42e38f5b054603d482c905d83ca19042f450599222416482dc6bd1461416634d885b16d63eec4d98a191926260282bc523092541567ed81e50bd217b41fa8666a0a7345443550518572133a827c14112810c7638e831d0551413653d82d91949412e5b48bd517b216e4824c58b20910aa615a82a9041d41261a084d1206b40d451b5047930a324c4db5045897e179c22386669f1b11bc7c6504394e63e62820c28119252f163898bc4a07f27e44d389d51eae25c281ec1450a42013c00582310b1140ee4f890398d8227e281bc70917892a6e54d8466a06b34544f95033888e002a818cfd514412446700891113a1350e1188d42a05f2464626902d8016211c3f985f3174e153a814c079027a408665f84cea03b1c4c6d1501193da345450f4d3590622a3458a88610d36119c4fa4b69a0222da480e8d3506c6397c8109024a03b3a7c16c82db0556017c20785ec9a6b2da480e8d3506ba397e72f884e9a6b40a40a290111fb6407480b85e7088e34d4815c6bb123140a68088b691fba131c80b90278b72003280ed011203a408637b901f856a17a280ec30105f240445b48fdb0ab60b8c7ee84c700ea00bc018886910ce0fbc80b8f6f1d8617040378c4f0fe23d4e13e8c9296d33d4c8108b69204a404480e83d106b601d46f18532a03b3b6480f4f5396d24094813901106821bdc2938a4b0bce3b6480e8f5310a9407680e87f2a04f3f6c8085025856e1322811c27d0d3940868088be3203f17b415c84cca03b002c2c58fd5001a171c3f881771d2d25b650f89a30aa62dac4b64adf947e279c4c689a7145a28244b883811d9200d456f4eaf93be26145128a011d5e25a280dc49b0926129c78550198cca014a80bc40f06760db2757c3811d5d22463cb8890a02b1b044e65013a01e131a808c2b71d35403e65f833b00e940364df8277134d402e19c83a2a01328cc3178a2aa00f0f3c20a845aa00b0604107500393be40065128bf514013ffe2d988929ffb2a746eb4a49949226ec13889d0949329145244ffb879e10541ba4fe993920b144cd4fe7944e261c4f089b912d6227c5014dd39ba628e27f0c6c114353f7e78e8fd29fb708c411485e89faf263451f89a7051a26345168a3f192626fa7e9cfb114813f467d58a3e98a328245168c5113cd3f365cd869a9f8b03c4079811901593f0e27189ec9f83263451a8a411446282451689bf12e2375c0c780b904fe04244144fbb8aa6375c7dcc99f02ee26127d8c6bb1f5b1b045194fab8d8228c276ec9cd1dba25a26ecca3f14821a6c54e8dd89f1738043524f89947e290478b89f89efb3df44d34ddb9bb629027c1cfd514453df651f898d14463d7e0bb8fd49bb728fc4c68a231bb604dc4d34a779ba628ec5138a2f143a280c78f8a769eb72884487894f1456262c4de87bb13493d565208513140d3c8e51d851314053c7e513838113c13c7635d86bd14693c6e79489f89e2f138c68a4a058a262812789c987143a28dc09b89a09e071b8436d82d70e3925b63d8885b0d3626ec4b6832114093bee54a82669dcf017c1f78ca09dc304ec0664ecd82ee0a140d846a38b1a1a8c2b84ec9851e164c3504ec1831a18cc2b84ad3849e16bc0eb462986a218a20b6c18f10c22a5c2b8842f10b2299c0b6826b04ce36e41c5812d15a53a6e7978cbf0999220623e80951102097a74ccf2f099a32fc23e4e878d261a3410f81fb0b760942742c3a10936015e02b84929cf314ac2968f9e9cbb196c72dc5890b0216a40cf4e5182a605546204e3f9bfe1a9271cc5a90b05343e1cc8d0e9c672f8c1ed4e118a5a14ac4444e098b4e2f926fcc4d317f537a63278f548f4b12743d24dd588f624240554c838b6a320a686c00b07363432641c65b190532163238c849b8b0fdc2f34db7858a0c426d0c88b0b0d3666643885a9aaf0e7c2c44d4d96321b8a6a1c2230d2534d60a28447046234be005884e9a3f192432589409a3b1a54346820704a1346e1cf80309a33002c436425583ae075410182549a1f16d42c24d0d993a126a685c043096203c2684cf33017232ac35c84e309ca13844968179110d))) (q (ReplayFast.packedGroup 6 0x193c1ad835f0ba2431402f507d8d7a41f2793c34106c60d8402f8f270b163c5a793c1e10ab63c9a863c2d3210f078484350c5847a0ac40dd50c393760ba44e8500193be298c80050c18be634820ddc1e10376083a85fc2210b1142ee0cf90a8a16f003c19d8aed1fbd41d621c84470d253d7e0f08f2784820ac41074aed9d563c9c833800a8567268450189f320ea26e4799896a801f0acc809800f0566391c55643718e16351a007c2b3001e0724370901306823f7c291884710ae21b4006858b0b6e170c2d5870b0fe6209c40786fb0be60e043168aec8567003485b800f0b6e170c76c8371099a0acc2f5867300123d7a85bc00d0dc23d7a859c70b1b7d3d7e00785b70b863b6442b807500e63aac0e6805d00b63d7a007c00d216642ec0078d43081e42da85ecd4f10cd42ee859800f1a86016c02e840f1d561b84039885700ea3d7e84c86778d7634ba007cf5f001e17441e88677216607242c5834120ee190481790b98e1e1bea83bcde31b95003e85c800e9fc70abc0398fe2801f19dc8598f5f0b16003c74f800d0b72397c291886d10aa203c3f8882707021a6c430907710cd003e859800d001e42dc2078cdb1cbd42de26682b30bd9003e320800e8cef131c20786771a86003233bd0b7216633ac0f28f5f0b9a2aa42f481810cee083a817c855103a1fcc40787f11f1605dc81750b98b76003285bd0b319d607942f4855b1552083c33b800c998f3e2c42d8b6b0d82286c4cf8cc713090c76327870f063942d64db82e9139942ce423800d21661b0442750b399a242c635e8856a15f0b6437050a7857617b27afc58b214e00342d78f5ea15b3f542a785f310b942ae5188a1b133e26144db81771a9d3d7e1a08f5ea153110c2238588a14f168c0064eaf92a6244c511898d134e1eec4df47e79d5e1f9c8454f5f90aa20743f98f5f0fe106ee0dd823290bb21744c550a580e601d4038901897572eac45450a3988626e283ad09113e53c5e51b8a391e2e27ca4d7d075135d155e4ef8a250aae3aba43ccdd3143a153c546887914721af436890a189c627c284fc85b160a422a84ed09b0aa63f5469a89f509c628f284dca211f86404284cc6411dcd425e03a90958bce419c3334dcd80f6373253bca771471424e78f8a0299af419c7938cd6949f293c2a74fe79fce2682836d06d140d42462718a38a11f138c515410982121fea846cd1513ed41e6140838120f21a82845ca331e5227c2502ca05147d3a1e74385e8a11302a423c4f2787ea3c9a843c23f041d3c461fa8f10a10b269c14489d4a107270c79489d2a10313242668527197d41fe02082a5039d41f65008c7f12d12bf61c08afca0f7312c528507990c241de54b8bd0a0eb26ac5fa89b4a0e727bc4f48bf513ad3dce08f8f72a0e327bc4d68ce312f541be0508fcca0db138c4f4506b86520cb414c8110a0d33f340868d1495972b2c34e50678bce08ac2f650659366266c13b825e9ef73dec078829902c1412e32e819d0b11411e6e98341146e40d434d885b16d628e42a78fc2a087090c1945033888232fa818c96f090e02e44de502f953a3a4a814ca0714562fd44f25021948a29244c74def946a1af45204b69936637bc2a74a4b9db20dbc20d84c690bb05dc4d2431d848e1a4a154c5270a5240ba114ca2113ca28ac51e8a0707020a546a441c996d2106c0e4831d0676292c1d382290ab60d8c810885d00b20aa41818dc30a0929b6513862f145d0aa611182a884530c7452583a706762da411484f114d908a618e8a4b074e0cec0e48b6908360dd42e4902110ba3f7c6e182d906060604114485d94f63f7a18ecb69083607240e6800c855b3c3442e8496839b16dc2e1836e83932da420d81cd06760ce452583a70392156c1ae82ad14f60b646528229001640a4230831d04ae1bcc2245029839a292c1d381c90ab62da41568a7b05b208a45e38c6506050ab60e681c906c6292c1d3833b16d2106c15642298452088c107502184ae3002156c50501fe0ab42675005899e3b7608b85048393073452583a706720cec5b4841b03924014278835b08c2172c76e8bfe94970cec2f68fdb14960ae42678145206540165b481c920913e0e53d82d90e3a1b7276ec2ff0016149c32d844894db0ab4600496d94721a2635e8a2e855b3f7c12bc2ff0a4e002a0e4c1cd06762da45368c610eee0734536835b16d23184278846f08e613cc19c833b06820e9c7ef82e30b160bfc17c905704ae002c0b080cd0d121a1421c8b79099e174415c82ad041e05a40e480ed12da40c47ea89c90a92266a536c1cd06762da476e8a7b0eee3b745b48a7b08360dd42e385ad1ff6073419c833b06820e9c5e382d904ae162c18182290446083c0b48f83143e28fc5188989145226ec53689d09f073e0c7ea8fe09dbb073419d8edd18013f46224800a9dbb073419d83391ff6095c0a28fdf1fb6292c321800a84af0bfc180800b0a4e193422441cd96d2106c82584f118c2073412b8d431fa216a476e4fd196d2412c0e6841b04ae350c1b785b518c213c476ed0551fbd350e2dd85c706dd32562898a0084af095c006485d8a4225021d3c1452051095e5b4904b09e2073463083a70ab6095c169824d041e07947ef43d5a08e289212bcb69209613c41d3855b039a318438c83d5060601e4080814504ae40821eac07b200e) (q (ReplayFast.packedGroup 6 0x3f8e0ff85b70b863b640078fb98eee31820ffcfb903fe37342e54fb986c600340ffc1c903fe071410c41ff801e13c40e481ff1f72172c1ad8fdf1fa3397c6304fb983fe307272fc77703ca130c1fa8fe30579350e0f08fd0985f00c4016849883ff003c2788c6103fe3f7c527c33b0eed07fe0ff800f149e106c1a0858b1a8640ba553d00f099d07fe00784f1149e31840e281c9154e0cec1ad84cf0ba23f7c1268a711b4a07fc8354aa7949e003c2788c6109e6106c1a0858b1a862a9c0c0908700ea3d6c038902d10a92a9e0f28181154d293e527800e95d713c472f4aa7849a33741074a4f86c616ec237907890f316942d8837487a316dc2e18374839b07fc2f641c5838a003c26084bf083607241a081cd149e148c2908525154e3ee41e883c10b7a17242d8849712824254575858b0a0a04740918f5910f2087c6174fb9954e293c29285210a4607140e6800f098212fc20d81c906ea0db42d2800b212a3f7c575c7e714f52a9e5278523001e11bc553835b20ed2a9e00784f1038a293c29184bf08362a9c7788aeb21a53e2666e82bc954f14840e285a506c62e4c03990d2949f07140078aa7149e29ec3828fae9bb3261c4f98a1d1e962682527caa70a52149c0e481c5039a003c25f841b0682162c527850500b204740918dd906ea0dcc2e485b10016435c833887990f23d6c4d082c51e2f1af44e64dd9801e106c0e481c5154e293c28285290a4e07342ad85bf0b7a3b0c0058043023a04842838f590456245437d86a7219d373e3688a38949f07345538c1d001e318429485270392130425f841b09a21ddc5278dcd86b60032527c3410b160dbc00581e1057a0afc6e98a39143a293c3684c1d86c60032553c1cd038a003c20d84d106822a9c2788dcd183a0dd42e485b1208a373a5e0c7131781373e364858b1a6b289c7578fe113e61b047dc8c78983b003c55384f1039a07142d285070b7a29ec2df804309ee0b6465280ad122a1a9c35480f11fcd2a9e0e681c5001e106c0e48aa71b9a30741ba85050b6201648228cc783d23d6260ecdcd001e106c5538ef1039a071460e8cc721a23ffa663c00f18c20d646e54c2f865a1aa41934c1d801e31840e68dcf12da003c25f8adf83ca17aa553c1cd038a003c25f85a51b9e179c7ef41cd838a003c20d81c9039a2b7c5534aeba0ce3f7a56fc70b185d2a9e00781c50b6e106c2e1837509e23f7c00781c50b6e106c2e1837518c207341acc1e514e10c7611582270b110aa6293852919be002a0e2c2a9001e071482442a98392003c26082a914f60d6418e90d50fcf0b64553431d8fce003c15484f7038a3e241ac841b06391f9e00782a914f60d6429385290e0e401c005864f15d50c761a0858b063a0dd42d685c70d923df45e38cc71fc2242c4a58a291312268c2abc7bb13750c7628383410b160d742dd85a3178e12c47928043015a0a8c07a8adf0d82155c50042a9838a0d042c58f171f120aa42918fde8553003c20d81c50a0a04847c4835909a20d042c58fdf0a4e14a4803800b063a0aa41ba85c7211a426c69a8fba85530d042c5835d0b76168c84680430962245415180f10d7a1f9a0e2c00f09e20d641b1835b1f120ce41a0858b038a172c2ea8c1d20960aa260ecdd904531aec51c41c5801e13c423783591f120ce40e290571fbd07160e4800f09823184278835906c611cc279846f06b63e2428383410b16245481385270552401c327831d048207847928233057a061415f8c1d0b5e070c0e2906301ea1a6c114885b10b22dac577907d16d1307602190ab01da244460e9060a04f003c2788fdf1f130d6400784bf0682162c5388f1120ce002c813852909a2079453d8f890d7642368468a3ca04f0d640078a711f1b07946304359801e13441a0858b06b23e34278886b1a2a21527c6c41b1f1a0dcc813836c9f1b106c7c6800d1a860d042c5907900e60aa483b50798b160da42d18867101e21546f187f1104e41e44364359801e12fc26883410b16207443385ed10aa09dc0f28c61153621aa007c00f06762ab41ac84c6a19b43344d24aad955a1b8286bc70d065a015437d50d58a42149400550d38a4a0ab624f82aca1a3111c3324359801e0cec1ac8aed12d9433e07682b2a19b27944fb898b14422c444b750cb8d7a277a864c9f3140626e435c896aa18b153c50e50bf83c2173c1588181041e089485f50b793be26144cf89f1162225a2843ccdd210e017a84fc247065930be29385290df6193c005435986b230bc1ac800f06762bb4755909d1fbd3f067d88fc0a13b149c1b8800a86b3003c19d8359098d411e174898e9ffb26540bb897a9e4f1b841af8cd886b3003c19d84cd05621b84007833b15da133407f8eab0672162c85b852700163c9c1ac904706b6172c82585d486b3003c19d84cd01fe2bb485b85231d56149c00590071e4e0ce40e483410b160c743278f2506b216b42d78589030a089c7708ffd0962426c02180ad01da244484e8a3d13c627d44c489a313a20b14653509d8d36307484f4ffd8b5e2cec19d84cd01fe0d7c02f82b11ebd307634d885b10b22dac53390ad13fa26cc60e89649ebf060467843599e4e141c1a0858b218a42740b48f5f06b23ff451e869b2183216457790289ffb426c7fe8a311452278c86089f49ffb1a6c7fe90009ebf3d7c02f50c59e4e) (ReplayFast.packedGroup 6 0x154c77e840913e221144e68715191e07ac53d8782991f0a342ff88490e9e028c130484582ee0a3434e885b16d6154c09b840910c22a5c5a38e6f10ca1ce45b68c8f0c6a21141768ccf0bfe2124595874e908b0a343a98845191617fa647c177051a1a7442d8b6b0aa60d2c4308a9716da04dc76d82c9191e3bd41304efd89e211f437080951df9096e05182c304b5413623a847d09563a9a824c04b1e8e1f741aa4fcf82ee3f3a817c0af01a90f561ea902f147541163b3856e8d0b29ec37043d58d0a0f548178609078140be342861307a93fc624d83c709293b5e08b84ce9cbf07146308ed6988b1564088468597fe0f543008fde8407430c51f41c598c213220d0c9e509c6275a09fc00f0ace07142dd817f0b7623640b485b907aa162c10181a114ee3f440dd82191cbe04fc378870f046631140368e971232313416286849fa30b8c17f83011fa129de53b8a5a9fa33e7c0378c4f208230a272fc58b0376086409f90750a46351c37d8f9f00de313c614800b1a3218b414086a115fa209a6f2c527162d07161ea800f0ace07146f24c3993ca0e0450341c58b7630e417186f505fe0c040e2800b07e30adc1f884ce9bcb003c2b385bb02fe16ec1ea8203129230e417182ff06020714005864d07e21a4c21b8e14987306ec260821887ab003c61c83d50ace14046f290071c4629ec74f82db00be0fbc84b4e238412415472f8e9e9bcb16ec339823a8a03413436d43d59872003c2b383d50a0205f453d8f028d0b42f440e45019872003c1ea85d30ace14040bf8209194a1c740068a57188a0bdc17a800a87ab0f542c58c39178e28fc2dd800f0ace269c7c5885915de218454b85b913ce42144c68a2d02fe08243708ca509a213c43428673109e27e47348fd11bca388a7e8c84f1fa23112711c333119a254c21183f108920ddc1cd857514121cc428a8bf487ab30e45e385bb0b160f545148a31131227444d18ee5137632560c78ff11c45156e3608c9487ab16ec61c800f0ace2f1c700817f04121b842ad84c107aa06ea2adc00f1872159c5e385bb0b1605fc1048ca50d0a19cc2ad8fc18d82211a2adcf8b10c22a5c700855b188a0f5617186c107a931160bf820311b206ec0808fc08ab70fc422483770ab61b04512455b988a42d42ad502787ee003261ccc391fbe003c006900787ee0cfc2f384452129401611786669ff70e4419f4fe38992131c07f83eb00bd3f5e6308f7e9f830684119800a94af295c03a4c39801e16ec7ef8c3919e23b7469781011f823f461718fd69f83159c0ddc8d9037605fa61ccfdf0b76003c61c856711b229c442a4f5f99e23b746278101099e0fdc42a4f539fba215a61ccc391fbd3cee7ac85049dbb19144534c399872373635d8a2a9873162c34d885914ce16ec0078cf10ace37fc0b488d90d7617a44c589a5137a19140c78d4f1232099c15f81011871350e044849a9a6b002c4a08f3a99e30fd432185e695d70bd484f4a7787e201d253ac3f10015252602e89488ab71b044c289b71ea627320e4ca2b131628f44e98f5313790716433880f10aa41043f841bb84120af2007c1110376003c20d88790b4a16c476c81c5099e0dbc2788c611de216cc2d590a7217e3ffc1e8865b1fbd06ee0e48111038a06ec5d287032066196c10c8b8b001a0f460058101099d06ee00781bb09e2044420d84d10682162c1e883750b5a40d21e8c00f037613c408884d10682162c2d19034879f28ec1e0c6c1145d06ee00781bb07820cec57543c18376003c63087771fbd0dce35d8a3c8377156c00781bb06c62baa0ddc1110b4e0f3a088c1c5039229dc0dd8a750222003c20d83c106ea06ec1e88a770b922f8c53d86c909a20d042c587771a6906ee088800f038a13440e483410376162c10c9034837704441e08be3001e106c1b981c514ee133c53d8ffb1de2072416c8777020233c42e685010892002c11e81ba99e304441e08be3001e106c1b981c514ee133c0808a7b05b20dd47fd8ef10b8e33c436e45579216252c51489890aae287a678c6731a863d7a53bc1110782156e0e28930878304440e2800f083607241e0855b0b7a1bf480b87052009156e0078a77022241221e7c1c5001e106c80b9004878329dc2ad8111038a003c20d83c10b7e16f47618043202e0ce426781170202017c76e8bc105b2058465286a70d52406c7df8f231fcd0f0653b855b02220714007841b09a207246788a7b09ee0b64652871d210e3f441e083cf06ba397c2808fc106ba0d042c58dcc9fa3405c1b684610eee0ce428084cf089204040054cf182220714007841b09a207241a0858b19e2017c07f8f59099e403c1fb83f503ce37327e0c44909862a9a6e6c07120a6313a678c111001e106c4a44a778ab604440e2800f083616e480b836d0672133c08b810100be29dc16c8ca50d0a19cc6a18cf094ef0444007841b0b72405c0e2900486b325ec0c789ac83ff28c468a89f08223071400781ff0222072410c84f11b9a3b6426790a712d907fe0e281110392086460e411183fe0714007841b1f823bc4786811109e207241a0858b06b2373453b435998c20d647e84fc1983a04460ff81c5001e106c2db8ef11e1a170c2e28ed909e2318423984f308de07241a0858b099e3f8c02181011dc204440b080ed1f81044638b824d19ba0cb4194829d0221)))) (q (q (ReplayFast.packedGroup 6 0x96c0c4c7470e4e3d8c3ef87230fee150428a81889ca718c42b7842d11712c3e3018b0e9bdf181c5874b8781322e1c64bca411e3a3f744274b8793aa28fc2c58def09a2290448988cd12a62c3c30388a913f21a6c42d86cb134d2c3e637884e95a3154c581831a952305147294675961e37221b9c4f117be04567f686db1702325c08a8e9885bb186c16e86e2813319d47d583d50cea0dcc04c8a911fc2171c2c58ad109e22f8465e867d001e1b8415f86c1139a267c144888095a31a6c28389f510c6209442d8b6b0d921b045c3894313e22b447ec4a9186e6162c1ea80990b8e19d45488cb30cfa1b8416c8fe31f812b465fc81f71c7a17fc314884909ca1d3a548c4d109e21a6c7f0885b160a27d43608a8913e127d636089de8ceb0dcc4fa8a910c06003c83590cf20a619d456850cf8c0641ac7afccdb0dc12a464fa8f5f06e527d61b989f5219e2a443398fec9523180c54850d399b61b8a867c60320d729ec25f877693eb0dcc04c83d520d6171c86789f49ebf180c7af50cf8c06003c27884c9098e1b8423e83ef05b2197a861c47508fa12847535079810e020c2a249f58c0631bc83082d9049607944fa886a974f13c423a43739fbe2e9c1b94e5795a2215430387c107ee318478c4ba787aa395c35d858b0d362e9c515885b16d604444308a9710ae32061fb8c8101fe13cc2664ffb810e0204499838107792e9e5d383728eb70dec3ad4ba787aa2e9c04c4dc5885e10ac5b94ba79cae175c2e3858b0d7623244a789e513ee2e9c4d283511fb205e47fd840b0bfe41e44244ba7974e371285fc07507f541e6834874ea0eb0d444e14c8187ee0cfc6408ca09ff727944fb8ff786a2345277ec037077d3b961fb88e09dbf28846e2ca2b13ca27dc1a88c6c99b3138c4354c6f87ee33c476e83d0940b03fc26749f5841e05a47ec88268133281404c861b14f619f465e48b99f1e080e29d8727084e1fdc2a04099940a2f1c1ea80991452080c518862f143e31bc4c44203940a003c1ea85d1196a080c27886e108fa047c66c4203940a2f1c101455783ca29ea101c099140a0f542e889a311721b241d689891dca287c0bb89d113ea28a44a588c51376080c2ab818f1fe63e441a986350f621edc5b6882504c20b246a6c465186d31be4e88ff313752b466e28854940b02641b948b9801e281467588548f07012c39387f90f05211631a83890add1e0e528845318dd15065288453029a150204cc3d50ba21e0c04c88b915a213c44224ad187aa2b4472b4ceb87ee3fea568c3d50ba21e0c04c8ad109e2180c00786e108ea11f42558f9495a337343c1858b15a20c1435d88c9129e262c4d2885d051a04dc34e885b16d62db47498c8b04c20974204810b110d324e1fb8dca95a3175c35d88c9129e262c4e989a510ba1d2245cc60507de11641b284ef084122a66308cea912b020c0428312831b2d9c63040998f06175c1ea858b013224fc45c8983143227bc6e686c90d36216c5828b6d1c0a26740bb828d026e35440fc8c8e813302641ea87830ba20eb42c58ad10c06003c65a818d116a24ec4f682cd108b336c30186e0859b1a6c431882510c22a5c42d8b0509a2345429d840119260b320c6c58b031a25ec34d885b160a38144b98845178e25da422c69b10c6209442d8b6d16d6246c46d88950c061b242eb8f8f0512322c3a788490bfe31b42a8879f013639a476f825e831b180c0078cb50d92175c1d6858b031a24bc45489951ffa3fdc3a4c13705261d2442d8b6b16da09741648e930586102471d418d8c06175c34d885b10c2218c5b58b0516da2a5c4128b871c0a38340c6884509a20b3429d8c938c6a109c2b748458d92324c5c38e011322322c0bb8c8f026d0b362688a7b08d214fc29d81eb1f95063634d8861152e063483e885b160a38145b58b8710c6209436485d7052621147c79047059932d630183ef08b213d42104c938e2a3532568c3d51cae42fc04c858b15a232d47064ad19af21e0c2c586bb0d36216c5828e0515a20a044de4ad190b62db45b585d71192269442e8dc91916323a166c85915fe219439c86ef1dfa18d4166409987aa1e0c2e8850720ea0264568860320c20794538880e95a3141c568860320c2079453887f095a3162c6498ad10d39324e1498281178e26a2568cad119263fde5e389c299273fdc64989ac9fef0ba44d64cb790c6209442d8b6b02aa3fdc2a2840118d92b464308b470b1641e42c58861152e063483e885b16d60eb465b81751d260d2c28985170a321d5c568838b0dce15ba04ccdcd013242fe35d898a8133162c34d907507aa174404c8281217b1aec4de41f388a6151204cc58b10c2216c5b58b47075a1aec4a789f70132023c0ba81f3035e427e0c789bc996f162c1d6809990c22a5c0c6907d10b62dac5c38b050a26145c28c8099196e1d5a0c6c18d0c6e15c277ec8650e72216c5b58efca13727dc1a9908d210f102c2a7507d8052009c2ba5079923e0a3477550758a0e0f543c18e5720d7180c83081e514e21fca830ca7b19d5414e1f784209caf1aec5104cb795a20622088c58b068232dc08842cd8e4e0b3472b8a509dfb333c04740998a3202620c4c00503120e2c2ba4ef586a617e42a7478387aa162c7ef86c90d82250c48188bd143628944cf8985026e05dc14685f10d3a003c42d8b6b16da) (q (ReplayFast.packedGroup 6 0x1b474b869305121fcc2e38c6918511a4e34d885915de1f620c6cc97161e0264320858b031a1efc1b98b430b8e1a4c57686f90a0e1a6c41388690f8a207440780210fe62214436885710b621644318289058a2dac5b68aef104a09745658c8b187e3b440b88ecf0f0229ba349c64118c213bc6ed824b0d25063604c8707161e19042c58b430b8e2d9c28385230d362164577818d15da209c4078bf510d92d9e3208b671151376e6c4852708b5362632086f8996b29ec27a824b08b61a4a5a7cbf514552bb61fb8aec961f02643e78b4f0b8e02643208cb50e0e2c3c37f906b18c52c3e38386410b160bfc34d885915de2c3a65acb4f0b8e0264320858b196a1a6c42c8aef0df6190417f8b0e996b19042c5869b10b636242f481e70432149c294800b196a24626c4c6f518de215c65accd90f8a20744358869004222143654b4f969e325e3e78098969f2d3c2e8800f01322d0c3838cb514f6434a5a1cb4f0132426407f80990c822d0c29385290bd2079c00589191d2e01b461487f302ee15225a1c09904322d0c7e84b4fa0ba0262587c3010f7e1be46f2850704ae1f6668c806f17ea209a3dfc5230df11d6e17e85290dfd1d167e18a208b9b0c04236c00b10d502ee37a90508133026405d8a3a85e302a41784455887604521eac09b0f3d045608a86da817702ec1ea87d88177026405d8a368877297c27b82cd94f21b7a12dc5510f3e153a05dc099144e026405d83c082231d143ee40bb81320f542e5875b0176096c2f88a5f1342162c166896b19ea216c5b5811118da10ec23e8ecb1d4e047c2648f2f099a14cc2f18d16887717c44b58c6b02f233d442d8b6d051e241c460894714be041436489f306a61e7c53c874f1e0e1b7c3df871d060a0b3a166ca7b0c220f0212dc09907820f5404c85cb0eb6003c12d8f5f07de414c22a909484b702ec3ad83d5013217342c584f109ea29ec34d885b16da3e0c58c81e514e209240f28159041e204c40e8169051e32aa0aecceb185d045627a8cdb0db902ee04c80bb146d03d653d86d304920ca205dc099144e0f5404c85cd0b961d6c58783c105ae23044a3858b017603d4252869b1e46280c4308859169e3ed41c38389152e15c454c89b881eb02ec14c803d0b1604543078a5f02ba03d40798113015e1a6c42d886110b22dac54b8aef022215bc73f837714060f645a2845c822b162c00786e109ea29ec124869b10c22a5c2b8856f030a0ddc0e783d9105624d422e843b0bd502ee4d089071182251c1d6858b0c6a18dc08a84ab094a1a6c4f98f231406216c42c82cd16d62c145778e051cfe1b842f88a5f18d631b408281790f3e1c9c05d8a50822b18dc31a89a1053200f42c581150dc2297c0ae80f3015e1a6c42c8a670dd2096a08ac907128e0eb42c584d109e229ec4f986110d36003c42d885910c62c14577882508da02bc73f8115140511b607880f3012a0524236853f0a8a0d4c28c8d88961f026458783c0990313d436d4c7787ee01ca587c75b18ee29e404c871d161e1b6c3ad4c77961e1d6c04c871d0dbd2e1e52f86e0961f1d6c53d82d901321d6c38e84f70f5d21be308886f047a30cc2f684410ccd29ce22e83d891bb238445447d9813228723adc09917fd15064dc82771341096e4dc81ad84ee09a20d4c2e913790456675800c81331d6c5e380990eb628fc0d484f10a820afc08a867d001e269c8428880822b13c408a41a9813227540d485c713ce069412d850707aa288c5168a3f122623344a9858b13f20d447ec869b10b621844318b6b0fd220945fc8f8f1c7a07dc3a3874b0e82269c0b88fcd0136028479b41a98eb62f1c04c83d5147e096c3ad85d1075a26342838a23145a244c4a9858b13aa0a4c34e885b10c22164431886516d62a5c5778b65104a1ce40888b0f08c613c423e85411d9611d404a82bf141212ac4b8815514e62374754854301ae03440968215035a06a42a985711e8e10ac3ec8354961f02644ea83d5147e17444c682930b161a744fc83ad170e269a3adc3d50132288c51f858b0eb6171c34d885b16d6044451f8a23145a29044f3869b10b62c1463b89f9148228fc34d8861152e2c3c78e4c7789c62a223adc3d5013226345208a23145a28fc2c5875b134e376c14681370d3a17c4430800f152e2c3e640884e8fb70b2c3ed475b87aa026451f89f909c6269c146875a84b7096c5e38b0e970f288c4c68177145a216c5b585530696218454b8913119a254c4df816d1ba12c3e04c8c970132290458789f918c237bc78e4b0f89a2026452083d5147e40343adca230b1628fc34d885b134e18a44f385c7131a04dc0bb86cd1aa1096e12d8b8705b229ec55445418eb61b7a0f9c7470e4e1d4c3fb814d03e5096e5c3809913aa28fc51683d5161e1504842825b17be1d6e33e86e084b7269c2c58a23146a28fc34e885b16d619845b68913119a254c4fc85f504b613943a38c770b8e279c1a88fd902e23f3404d84c70e460f8c3ad4c77934e288c4c68c771ef9096e51f8a350b161a7442d8b6b144617d44d3866110c620944308a97168e2db45828913119a254c3148e8b04b5150604c8a3513aa0f545118a2d147e244c46689530b1613442788a7b13f207ac34d885b10c2218c5b58b6d168e2a5c41285f5134e4214734862904b7279c2e3898d1efa05dc760834b1ca6) (ReplayFast.packedGroup 6 0x36f4450408d8b161a6c431882510b22bbc4308a970fd2216c5828b6b0e1e28944a188bd13e228045198337211607fc77a846906a2171c56c8985011a0b2c283853f1f9614ea165c6ff0bee26da0f9c05701320be416581f30e1e0dcc2c586bd1456262c34d8861152e1d2429385291a8e24623a4c6ff137a17de3168ca886ab193c7d042cb83e6026402b870f06e62d0c2c585c70d36218454b82f90d7a28ac4f28a07198622820f9c18d0132015c387837314662d0c5008a1b08c61b942c581f30ba20eb4512869b10b62dac4c2808d10b22bbc4308a97168e22f44a1899f1f760a340bb8137059639bc2fc8727009621343ee8355066a2b6431e856e83e7026402b870f031a162c5a18a010d36218454b8a250b8e277c3e188a0831324fc7fd892a811f1af450340578132015c5a1818d0b16203c2fb85070d36216c430885910c62db454b8aef104a383443883ad0b8e1d240c4808f143226044e489fd13363b042438ad903e622b245cc00b0fe522b64f68f8f11f622d4808853f0a7604a4200907a811f141c3a481890a52149c04781f389a23342047ce010d36218c4128e0d10b22bbc4308a9710b62dac0478bab03e623fc4ce89ef139601bc33085f5042222e424141f39c022eac34d8863104a383442c8aef10c22a5c5a3885b160a2dac83e81f30bea121c2348d1515b21e041a5853f0a76041c09484531ec61fdc4b986610e4d07ce4e189951ffa25ec29f853b0cc23a4c0a984012091023e4ff89e9115a23cc4e2897d0bea3e3c760808f1ca607ca3a4c69b10c62094706885b143628944cf88bd139a26145a781770d921d22438c58b0132015c40785f70d36218454b85290a4e141c5a1818d0ba221c464b8cb519a117de02b85f70b8e2d9c1d6880f01322d0c0c6858b161e062635e818914412d9e314809883133e2c431882510b22bbc4308a97168e216c5b68b6b1c021af485688c9121e253c51589d313ee2694503898b21360d2c3308ec1106a2b6404d846501460622587c58b1f16216c5b68b051436267c4a188bd13e226145a78177026e1b246688e0514f607ac64745f7813217dc314ccd114f6186c16c8c6483ff286c51289f113be2804801838106a22dcc29a81fe8bef162c407869b10b22bbc4308a9710b62dac04c8057168606342fb862920da1af45874b438a4637bc5a1480f8b16203c2e3805706e606346a0480f8132015c5b38373031a162c34d880f0a0e3e0c800480f8b16026402b837316ce06342fb86bd1442274c4d28289101d17de34d88650e7221645338861152e216c5b58a1b144a28cc4cf89cd13be280445082890c5a3d4437f82e31e6e144461f408f8bee023a3edcddb13b5015e04c80570a46141c383818d0b161f6c34d885b10c221644318b6b16da2a5c57788251c1a21c41d685c71c022d3c35e88c9145628844e989f7134a281c84d898b215a20d43308ad91a992d3e519899f120622f44e689f1066e1b2a438c69b10b22bbc42d90010c52068483686bd169d1f6e04c80570a46141c383818d0b16118c438885b10b22bbc7d583ad0b8e3b7c7008b6b14362894519899f128622f44c28a011f76023463481771e8e17e43ed4fab9e6e3e0e35e90c09efb18c454c85749e6f2164577900280af02640c6870700ae171c2c58d409e0f0e546184d419a823b7e7c58861152e0f9435e8a2b134a26f44c58ca90bb204da6a0ca33133e1d164e682c52155015e6a080990ce61c1c0c6858b20421a7442d80570c520cdc76f880f0e893b7e8128d6a866f4284519405781321c1c2c590211a82063426484c70202022402b8337101e0f92681c6bd1349203e681869c866f1c1c2c58a1b1466267c4e682890d363d4419b405780ae203a6a0c0990e0e06342c584d11a8221c4314885a9d331af44fb89e506a24232314ce990c5228cc4cf8943120622f44e686cb13e13a6645a893b11f628844f689c90d96266a314c6bd13ee18a44f24d418ce60264383818d18c207ac74c833710e121a64e989bd140e21a44b74a6f94de280219bc8650e7221645778a6710c2216c5b583369a071af4464894f145627944de8a071a03218454b83810aea2284318885915de216c5b585d91a02153c1a28a98866f2a5c383858b0432408417182ff06023b7c19b83e58d7a288219bc6bd1192243c4a78a2b13a6279448c89bd134a281c1c08d4108462ff47c881971a061d4c1a2833707ca1d1a76fca2514022b6461f4e9998c202645498d6b05c60bfc69a842303d6162c810869d10b621644328b6b14ce1ce461f86bd013226f413480af093634340184c3f94362894519899f1286240c45e89cd13be26dc6db8c3f1f22065c3904def8f7e3fc46f282190c9e413a6edca1917ea27f265aca7b0c3632d264bc62d0c9e01bc0058d191142209a5a1c5230f7e379410c864f168634d25b3c5230f7e379410c864f16861cec24e8d349687148c0a0813d101e133a587ca2b13ee2b6451085f5129e243c46489e51dbe40a41c088a106a217dc28a8575043641a43aa4a6f939a25a44db886982aa3d82407cff11a85063604c87cf03191a4e14c832e831b02640c6867d1a8e190430185f10b161a4c34d885b166a1be42938529001601b448c8e9719b23daa349c18d0f8203fc04c86410cfa1efc30385f10b1613cc4548a5d099a141c29483f700e6))) (q (ReplayFast.packedGroup 6 0x3532163c2c70feb1c4465e84f509ee336c5c086dc858f427482882c7213a2b9c5208a2b13ee28847d883f50fea134426680ff03191fd67aa894f121e23244e98a41140e1fd44de42c7a13a414484e8f530a66141c1638a07148228ac4fb89d31192243c4a78a21137a3ec43fa84d119263aaa7a9d09d1ea641464d286bb134d3d4e84e8ae7140e290451589f713a628847aa8fb1137a253c48788c90fea13447a94c379caa1d1a3fac27105d2323461b8823110614ec82786370dde18d43a987f508a6007c3fd8a6721ca000c77d4c378ffe1ecc4058e8b17fa3e44241819721c52b9e84e82c78d7628b44ea8a23137e27e45808971058a138c4a98913119a28241388b0720a243644118877209e1b441638ae70bf21d1c2888753032e0b947c887b116da17f412e4ae7812a32344f3853b0a7e10140a48c3715ce10ac213898d0b22349a86cc9f909c62c1c4a989130ffe1e9c78d90a187aa097284ec3710e16379485085070a52427474b891900de11b468c87f319b2323486c908f2131428638583710dfa0c048508918940b0fd4502818ca1d70fdc03850a18e160dc437e8b630602002c6f94bab8e1e43ac6f28c4d17564282875c70f0dfa37945d541d583b2075411081a295d326fc4c68971219e063c13f80b919e5249629385290e1a2ba44928e96a1d3109c61b50e78be21a3a872ca6715de2ff47c8848321c706543b350e19446182451a50df8b8a3e1a86ec29d0d61436e64883209b5b1c5c14d824f1ade14cc0a28dac985b1a54616868ea1b301b47cc8b011231435e17d892491370a74257889aa1a72fec4b850cf92e231fc4df50c185f642b638590a18c9e1bea5a8ca1d128a2d426fbc4af007a17246fb8533028604e46cb50998016209a5a8ca1d13c20d445fa8c8d2132202235cc6b916a23cca84dc29f1ac542665b5854f09a217c436d4fed8e2216dc7f64f378e22171479b508f8b8612bc670508d9d16096a20cc41908b92e0e22c8b82a117028c2344c37802630da7bdc03d1ef53a1e3008e868db3020c36c425384a6370a5f5c5b917d5421e3088776a0f7163c450503d873e40f2677c01b19dd41362e484af1f0d3bee13480bf017a3bea73ec2871cf91e0e70687829a1309d46844c379c1a30da401c5fb10053dee2558f7a8f930a1c3e448d384e2234a539c02b14e53946278904c81eb006c07a4c95850a325236cc0111ca1094e36c825296ab13945aa506d801600322e8c5270ba120be269882e82af16b40ab42f189e60bc212bc14504ad33be1068ceea0d316343504c49883e31227b1c3051ec50b7638a82dc975b01ec5d64f7986763de200dc20d0035232e14c88caa0bb028c2728468a0b7020c0428314a0a718242b0505181461394583504f8a2a1d660a6853e87cf1e243ac84830a220f9a31bc2eb0c6e1bba824c58d1c0a322c56c87470ea618ce31981970ae140962fe8548a04318046784a8f892a2a3c24d4e19940625ac7918e18a023104c3125001943a26844b589e11622261a700ce011445081627a84f714f62e0436e82051fe31a5c6b6845a9fdb18743098b989b2b36544f44fd18b2e262a6a1c6f90dfa37943278d429b1f157c6c7833e9f9727842cb89869f87222c0eb4fbb939e2c044b54fab8e1a1ac2573c4af15cd0f3638b8bcd049e0f3434b4f8b8c02157c2b090171d653e1e14f86b69f0723645384f639dbe09ec4ac4f37853e1ac21d3c8e10e0604f41d384c9099e252420886270abd3bd614f88e49dbf09c413a895c9a87128c69a813d0282350c2674ed793aa269c58089709d33107c20b86969cdf165c4c04e579eaa40a2729c27316152b16562831a9c9b1acc07584b29c03269c4f3898d162225c2651c713194537be4d389e71e9e263263cc35118f1376e139828b12b5234e4698f909b7b0d444f04d898992131c044901a9b0727cc50e8be713c134866e98a391a42287209fc13f12dd353620f862a94e700c403a8a729a830c9c38d4d2193e634844f04cb586a2279a647cc87106d32062788cb28c3b1874640475b91c21d6a634c273134530fe05c827f04d50f5605183d497570bec17e8c4e96cf11041fd4b4f94022a2c4b44b0f82aa25a2542c9f3139e2684496896a94bb273413e89b693ff101c84349cb888a110419f807491c301e403b866291bb195c6c1487182fa3932426c39520ad203e1fa88e08fb30fbc542474985f60bf448c413f93ee2fec4d240578132015c09f87c3147a1f64626874920b51f6604c80570f86213209fc0570b7202642c587c310e2141c29385290a461a6c42c8aef101e04fc3358d4500161f62456c9091f0e11f2407c099101e1f0e30987c290e3015c04c884d901e04fc33586f8901f19f409f47c38e0e14020ffc6170c4603fc0e24057813218a402b809903fe313483187499dba19f46a345f7989a193c72b41ff8132086402b809905fe0c0462781ff1bc917461fa818d1dae2972165c3f511b907fe04c805705fe0c046278a3d0cfa33c482d41f38e0e36220c6c7c119e105b6283853a811b13442664057831a015c0468a1b178e0f92046c057178e015c04c82f903e6162c387869b10c6209442c8aef10c22a5c5a1818d011a023c0ff85d1075a08642838e0d0d7a23244878a2b1316120c1c389bd050205b20ffc08f05f21c3c2c585c702b23a6484781a117ea) (q (ReplayFast.packedGroup 6 0x2dc0bd8357189505ee4ad894518310446059843b1106208c3e5888f022a05ec841835702aa0a1c05081a50a8e1a6408888050ef2035c01d8743108216821abc155050e028405c8f6108161dc45338aef0f161222088c1a50a8e255c5fd84e1182241745978155050e0284706835701ae04442bc8ced1e8d0d5e3b9877116da2bbc7a383570fba31ec02545798076044439e873f000a0e1c3c687270af20b04109819882f7045421d888302f51e2e2b58b8c81670454447843b110602cc46e878b128a228441e8b651949306658089bc8f170684779878a91bb0e0446e894521361c2c60c8fb50ff530664dc88a1106e20f45b687eb0f123fec7749091147211a41628796840b081465e48dd8342254c48989bf04e2228441b8b6d14763fb40b282c509c62c1c3cbc5fd06351e2e5208fed147506862898d2a81670454447843b104621dc44180b3016e05ee0bd8ef5135505ee6208f1e82cb29047aa8c18816f251477a89e503423dac35e85f113be436446e90ef213102ce0d29045210602841438155016e1fec4028ac315de1de43d68d751dd21e5c49680d7016600ec39e87230ae2059465540b7a106055414380a1034a151c05b880d10222a5c3bc8d751e4102de77981a50a8e420c050828702aa2fec60884e106823f4c6a580b7107a2d9406b81111e463d1a05bc155050e02840d285471aea04441ab80d70fba1dcc3c58b6d02f63ba44df89230a2602dc31b872e9fa73fb43ba8fd282f70a1c6918be919560b040bd508392e2144c60c895a994b32945808c4aa08b25148228c4b160228e2822c3710e16312c6f28b011bb2246221dc1150ffe10ec4e78fed13a6420c1a087751e2d3e160c78b4c9e432fec60880d709c2044278fcef513cd35d61c3856e92af144c4df4111807604441ab475d953226f221dc1150eba3e143ae843b111d1d763ae888f022a251471e89571aea3b6e2c58a3913161c2c2cb86b113ca423c1504d758ffe3ca41a0858b1c4d31564ef85971309312e4b583710e1637946ec8f9892af1ffc62a8ef521361c2c4a38a3921223c7c4f08f29068626e440584830a22122409787ff1d162cbc41c8a950af11d7608a875d1f0a223c3ae843b90161ecc3ff8115165e255c625880b0f6610ea4abc7ff0d923ca41a08f1d17fe1dd62db8eb88ebb38f408a89451aea20e444787751db61ffc3ae89569db728e484788a113c9255e3ff84e31e523a2c1a08957128e261c4dc88391db61ecc0c78bfd0aee3e44172876692af16dc7134775822a35d43ff888f165e25143ba8ca510721ffc2718b011e523a2c4b5891712ae0d042db83710e163b6c75c8de512d23e647608127208935d608a8d751e423e164d089a71fda3ce635d89a49e4335d408a888f10161ecc3ff8b2f1e42312e7f6894714763c8c6254f218ffe2cbc40587b31e4210ee4a78a411eaa120c1c48387087626f2790c5bf0ffe3ca41a08fdf1d722ffa70cc80b1c313bce58086bb12e135d64478115128a35d471ec9a106e21c2c6f28e971bb314a46c1c3010df935d641c8c551dea426c3858f1f0add31563ba8c55194b25bc050828710d131562df87ff16023ca44b583411d721af44b4488f911e0452620c5131831305e0d1825496a325ec14289ad06b22d324a2c70511a3329430ec61d19b5223e4f98fed13ee35d4418c3710e1637942e6846d058f14a437e4115858e26841638a1d058e04544e7415182a214fa08ac2c7022a280a416c14d0a851e0e2578fc4881724b47798486822b234408a90e5058e289c7918783130e05dc2c8840b17ea305c560440b850a3c8c5aa8947118228ec51386c9105a1f2c41188830d82428c3778831199e38ec202840b1ed920c62c88177050a37244478829106220cc1608aef162a1e643d684831c0a32ac2b687271f0a3b32416c59102ee251c460882d0f6620e42a9884506962d423c1c2c7022a23447918b55144e251c4608a3b034a31543e5882311061e0c78f894513c2120c1a88e3d101220345b58b050fd2153c5608c11077607dc6204783858e04547918a27147618dc48388c1075a428c377863503ba25ac0aa8d9d1d520b043c14c55928e23043d9880b1897120c1c4838716a310ec4dc48d1858e27ca21dc2e904e23bea08ac2c7143a0b1c4d090e50e0a045421d85f1058e273c50189f318aa208c4684967805200940138f2091a31c145138a2f1896134436f82bf12ce360c468898692cf1c145a889e10a0e259c3168a809b0741344dc896b219224742838f3898972f9c6c189871b9220a4418883315862bbc58a87ad20ba16444c38947120e23046ec835315b23b046258a510fee053428a84530a79360e6c190fd209a20144dc896b0ef202e44964c558e0a1ffc82e8b2f0f4e1dd44168a27128e37244c390fd09a21b7c15f8c550b1e251473e90fa98ab37244c38947120e153c12d835118aa43ec4f050fd97f6360c87dd04d12d543961638bff058e439451c50f99ea643648778918a1ef3d4c87950f58d7a286a879d0ef21b222e2878c2ff060222e2872c2c721c943be03b852921c601c2876c2ff060201b20eec4af0b920772872c6bd145e3d4c87290d920d9439603b8529001a438e1fb83d0a1b3196484ec1e700e641461fb85ee9ea7149c76a83f50cae296c26789491a9a324e15c85ea8b9b0bfc2e64ae79292) (ReplayFast.packedGroup 6 0x128c10b43e9a00211542538216879b02cc1e683e91471182e25185018b921aba1f4c4550166057c10b86a70d56128c02081d51056060c02c86110eee21bc61983f5200a075a1e6ca39094e317410bcde307ee085c52f86d31e31085e576906b18ad057e4f9821702be1c6c05983e9079a398425380430d5e378c62283f7067e401c0d0860d023a03fc09084cf092203b21f4c21702be1c6c84d83cd9f76268210bc15f1471068666b85010999057e10e860919b60684370411581d21dda059c15f042e057c50480b3079a2f1c08a43cd82be280a0bdc33105ee3dc20afc0b302be2f1c38b83cd02f60be441890c11bca1bf471e8dd900de24642838f9f1172138c6468f332132226c625417b8166057c5e3817b1b9a28b20bdc15f01662f1c6c2815f079a02cc5e3817b09c60b541f4860b0a26269c4c689bf02ee16441398def1616226c4b8460b89c6323416a860b11361aec574460b8d76279a1f4c6bb14450b5638b8d5a82f71c5c4d28a2111923d5416a889b13ca395c1a8858f10123d6c6958b6b049e171431690e70a9d057e059817b07d21c3417c86fd0eb61bec2938663044a182c38682f90dfa141c0af85a1944a1af4515415f82be0a7415942d5929e26f42d0896e82bf1c3417c86fb0c5a3eac69f8329065e162c16a815f1a5628e425790ca8c170be438682d7169213d4195825287d305ec7ef80b30e262d245e08a7b040e05ec51d87131692182c14d825305c60a741f48e191105182e3898b4909a20b5c194833105c605242898b7507d105ee1e680b31946182c38682f90dfa3d4c86c90f91bb243dc0bd8507124a002c23689411f3e138c6468f33005642647cc829d0f05182e0598ca317fd168663f880910222db43bc8d0888770fd426643cd81662f1421d85b70e2e0f3417c8831218238f47d58de50dfa376414e85071f3e24647cc84e31e650f36059843b178a0f347ef4579853a12ca1e6c5b7178a40843ba8601079a3e2c44d835d10ae21ac300856102d2168427186bb134e26347298970879b1c5c2db824f079a389434b443b81662f144b680b308761c3417c90d91bb215de76a906c8a0303fc306443b97e602cc5e28a3888170a7447243e98a260ed653686ee82cb1aec4e9816513790d5e3ec805e869b18546ae434380b6016431342c787022f4210ec60b07de42541f49096816f159c0078560816702cc05b8217940607b61b8870b1bca376468c40b78166282405b81158d76281a05bc0b3141204547f680b70d82280205bc609016e140436b81a194f607943bb905501d3130c15e40b78c122bb443640b3822a223c05980b7128a28ac3fe8a270b6e33841b8870b0d62379406f80e900de14a41808d6482f7436476a90ef00dd02de5168dcd1fda289a059c115016602dc0d0862d13aa18bc4e789cd0c02408476e85e721d601b205bc115016602dc316888f02f61b940f68e3d058a0d0c10b82c70a0e144428a8ab1128e241c39788530d7a18f210bc217043a086c46942c7858a138c1388b070dca18b41a687a70f66202c18d8bfd1dd2120c2b6826705c61af437d82c70e1620844a385fc869b1b943168823209e14ec35e844b069a0b1a1a1c3430a4e14a47cf837113710d3648189070e163a1a1a1cab113710b1e706853b085609b67db863c81770fd405d41ed8c5a28e41b8870b15623794294891882f7223c08a817b0d76269c51d82c50b6e26fc1ab88770ffe1e9c7948e1f063505ee08a80b3016e18b451c8a41201218048108edd0bce43ac48c40b78c5a3fb44a28a3b14da182405b85e70bd2405c0f28a7c81670454059817b13a61aec4ea81a1939e064e1b8870b1bca43b4163806c817702ec2f7417b9fda273a05bc609128a16f4829855f06ba0d9c7118cdb0d0902ce05b8e3d022a02dc4a280b3087621dc41187cb111e05ec1d681930342162c76d8fcb1f161af462a41a184e2068416284e320b62c1c4b383b5114106861c08945131609b40c7896f0aee28e441e883f0b6e33841b8870b0f121ee46f286b117ea099c48c80df01d2141c1718d648327064c2cb897483270e044de84e31ed6413c4b38d2b11422c042888837107a2c143f58789165e41741a68f291d1611a47fd8489068603042fe876b0ede1c9c392874d03da064c3a8417b822a02dc4a280b3087621dc447817b0342162c76d835789c61d0a0d0c27110ee1f2c0d082c509c63dac82d8b070be2259c1ab8ca9076b20dc5b6879686af0ed44bc41a193ca16f451c870b211e0a84358417b822a02dc447817b1602312c4d5908f137105ee4a289bc816f10ec44180b7022a02cc447843b110621dc1ab817b034229044df84e31ed617c420585b71475068635d8fd103410d5e447843b110621dc08a83570b42059462084e31ed6279c2f883b58b7a102a1abc43b110605ec08a40b3816638f4059843b110602de4d38513208e1bba059c1150b7e10ec44188771046223c05980b7075a0ed44a2857906ae312c84d870b212228e43a1c40b0be23daa205c2c50ac2102c2af45798b7e15e42598ce1137115e684d870b13710ed62df817b0af20ed22d0d0bd137d15e60b282c509c61aec7b58a3b0be23c743ba856108170d040b48f2916120c6a1dac95717ea29fc4de84e31e520ed429d417b9fda044651d8f2321461bba05bc0b3111e10ec43b81150222)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x297c0f2811498df02cc2d98c4118312b5e4fe8a231366144c56b4c19898e132460c90a49883418455486110dc1147605985b301d2147427b84f506ea2fdc6178c4118af29ec19e84c30b021f9c3324c41816616cc1e8833f033a0ddc2c1862d139e26e45018f2314762b5e56b8c40985f297c62b451d8b66147426384c918330cf40808b018b0e222c2c0451d8b662fda074c0b30b4a03a40168d1b0b0e16045808c25033a11041fb866481d302cc2d280e90e36147403d8c4716ea02cc57084b32136067a28ec0b30b4a03a438d86b11822398415080e90e3602cc6088e610b4a30bc4a4851d02f630642af451d83421474039839306ba23a2617c0b30b4a1324080851d033a131c2c3833d00e5304605985a515c212cc84d8c2f1c4d03a605985a501d2311c03d8c11033d3156220843d0b01311e2c184450b0d30463ad84c9098e03fc1fa900f120903a605985a51822312c07485a5188e29ec1d38c1986ba4292074c4550c12414c60c86d711b203a42f64c4b8eb6311e60c84c901fe2d04809855e9833182474f855f06ce336a608c0b30b4a306460880b30b4a29ec1d38c2fa016309260cc0b30b4a1d6c608cbf71fc6187c3b54bf7874600bc2c34bc5888230025e0c30105fe41b25dcc43d07ad2e361f5842096eb295c1ae807496232ee458889da858f27f44ed8a1913660b1c4c04b71a16e286a588ce6f14312ab6105818294fb180476e451d80da246468c846d1a5e3e7c7cc851d1d2d29b614d904293eb079430685ec92ab173c357461d8c3a1b7a4a8c04103b124161d3855f0826017a45ac05d082629f2420c2c5134d0e9e2b2820b0abd068603880f580ee01e487140b3816603d429181a10946415c1c8802c834302cc07a85231e8606843858b431a861aba0d0c0b301ea0e9c45a81a11ea62102470c6bd144922d605980f50a460e9c3df8d35111f43644b648138d7a28e23dfc079152643bc47043a78a461c1454084550dfa37644908ab308822c020d0c0b301ea148c4a28d8912920e9c3df81a1102643bc69a41a1816603d429189451b1225240d048139daa0adc5a247bf928a43640d043a7816603d429189450b7e23744ab8041074e204c03d81a304aa1aac3df8441088a2c02409c5231a6a0bfc6b586fd111608947e343a780f243bc1d340f592aa03d47ef4627917a240c4a18754843b22d447d893b0ea906860bd817f0ac2311453e417b883e189a016c031005a126a07ac15d016605ec67480b302ba255407a817b034214942519077064a33ac205834117e63d6a0d0c4a3106105ee4aa80f502ba02cc0d0821d0e2e05ec4478da310d61fc441387f310262c4440e417b816605ec1f78605160231bc018421d92aa2ffa0d0c95502ba02cc4a8821d02f6068417a8aac834302cc4aa8951043a05ec292815d120a0a7406380f514da311435684971bc6022486a90070342079c4fa4905816625544a8821d02f61494290815d120a0bd48364905816625544a8821d02f61494290815d19ba03d4536890503ce01cc15e83f709820682482c6670016241483b86a7065129b62908e27155a405c0f39095034227d67ac860c82f702cc0bd8d8892ab03d40ae80b30e26094c6d182f712aa128c1924955816605743898da301ea094c17b8ca3018e0bd44aa83770936148486a8fc11a5d25560ae8ca3207605745e38bc10be22f146518a3b14da3f84513895513e92ba613a8caa81eb02cc0ae82d501ea2ffa556d0d500192a3e03c8077020201c41e881e908223e220bdc50501fe133c54783f7005903d614d871317820b5c5a48da314f603d4124817a84a71c4c1298b4882bf171446e415d82be1fd40ae8fde8e6f0d747134205945626944e9898b0e6e26f20aec0b3040a128c0af87f515d205746f1888f87ee43543228c4682bb24c40ae46858d2e1a341128250840b057c3fa820501661a144ea898d134e290416289e7050a27e46538aad14451a160af87f51fbe057c34280b312a2081435d89f7144227941a88f5a8d0b1c4422a42058166057c2e28205094623743428525064b378c06383248d0b1a14617420582be1714102888f148227e405988dd1dad2c0680d84ce911f223c0af85c5040a2c047ef4b098d8227c2580c5c5040a37342e282051af202cc2e288dd040a175c35d88c912de269451089d3137a27944a78b0101420ba42c7835109c213943e482c11c762fda0eac18303a92c06464896f134a28844e989bd13ca253c050835102aa0ba42c78e6316e21f24400845105820b0c5468e3b0a9d08163888204924b3b5c520488f8166057c7f6892515d23f7a1cac493092a1a141ca888e95d3128c3ba835d1bc52ab64a88fde924b057c05989511249255e2498495011218ba4a8c7750c02405c76e90a7099e133486a8bd8924b057c7f68fde91cb188c2af441587be0f7420a845c91bb0a7c5ca48d391120952447cf0b10df133c4a884c8908334845134461898e112427a84609063124c1c88de2905709c413c897282bf057c1e747fd8dc2108466d47dd84e209a23ecc17d0ac51e5e05088a2876b0ed436090b48f173f2c5134783955a1b843b7c3eb19b51dae2af86e106c2336a3adc4f714f62d043a1c17d0ac11a162498495067a18be78584ce82bf27cc5f9815e87d308940eb43cd883a0dd20afc15f01660f3451c845507d2) (q (ReplayFast.packedGroup 6 0x191c6394109821202b4059870d05f23d0c159c2a90019042605685790a46033405981090b6216cc02185270a0e41b417f8cdf0e0a1a9c3548fc50565042605685790a4e02cc0848705026704cc17f8cde821302b42bc85231822033429380b30266197417f80730b021bec19e8583174606740218109123a1e0a084c1090999247607f8d9b01da3c9448e4c11815a15e429380b302662d2e32e8d7100e515e62bc80b30b4a02cc056899b20da02b4059865b00ea152c540893093370bfc5c5491d8d5603aa076c0ff1b3605840764783896633322bcc0ad016605ee52b8165009e2e2c00541658cb60e742c0414780361a42056c0b3028e05940bd8077015a14942d58dad00e21c5c2d5819f0b0e0e4c5b784558af21ac20bdc0b302ca16ac0bd4165815a05940a380b3028a24745ff431d88360dd20b2c0b3015a0c7422a816520da05942d990ba863b051c05680b3063a247417a901921a2110c7ff8216863b02cc3c185a50c42003c0a380ad214a152c005831d1a3614ca18ec2f5063a0cfc43cc4c507d63e223c1c0b302f711540564147816602b40a385ab042e1fd428387830c7e39142c18377030a21e42928a5707ee3aac2f384d10be205ec50489d5134e29042418da91ed505ee35d817b035306a44e94879983231ca3c1c1470fea3f7a22acc2f042f110c2238580828f051c4cd80ad042e04040a28071079e04545a542978906280a10bc0b3015a30bc14b84550a661a9c10b4297816602b461790a5203214cc68d903d063a1e0c3f382bd14f60a5c66d4783816613042628783067e107443c429787d613320a3c0b31336051c2d28fdf02ca41b403883f71d562b9c2f3800f0af623a20b2c6552139051e4cd80ad01661c6c0a38a57185e1494608839306ba23a414b4147933602b40598c2f1fbe02cc0568a5707ee3aac57385e70c5a02cc1fb8eab09a214942838d8518de0ddc1c98a030906051c404880b160a220c2338165196931be0598c250a4a141c1fb88e91d56106c1ba8df7056530be2998d1b1601306632a81e70bde0fdc0184bbb844a08842c14ba3844e08ac2c1499b816602b422184470b0201ec7ff4321933627f44d9832112c92b5e50489a7137e0c844b84ab7a1a627e2553c1e50c0e17a228ec57f0d210fc66c084c882f7281c7aa89bd134a274c2418c911f21051e56b89c8815b051c3fa80ad1fbe02cc2d58a05016606840274147815a051c0b1c3f100e9051e05682b7016602b428e814702c6133c264841107f60cf40bd8bba828f02cc2d28147015a2a9c15c800d1fba2b9c5384aa7a04e133a28ec0ad0166013c0d08297020202cc267833d2149013e580804f1566160a0a3c0ad028e02ca0b1c2310cc9051e0a382b70992133c27b8163214a0cf45dd823102f708b42c44163856a328c6178c3300e2303a0a3ca5710260adc27b84cf185e0cf414b40ad815a02cc2d581470c9234242c0414782f61c5c3fa80b30b56147452b881312922a3c580800b0726091c3258c2c819303240b1814682f71fd405985ab0a3a295c409817b067a0f44267864b01fe160c2828221083e105c3484a57805e00c42c34813898e13240808b010ca70cf4018451d8a3a18fc3e0890101fe2c920bdc7f5129202cc2d585870b02192c44581e9020204266c082bc81d3124c24d84a7018d02b605980ad123a03a4084817b19d602cc85289310a970e7452a417b80f625242d2854b02f6157c20d81e91e75152e3298e17073a2402084c54b016602b448e8a3b102604222a5c0e9016602b448e81a114ae2b9c2a54a578b4a147430680ff1eb2178c267491d84a61c4c59e40e981662e8c05680b3098e13240808c6f203203a485241098d7628ca074cf2d1fc60cf414b8ca50b4a060431090c6815b02cc07480ad123a0424573893114ae2adc5534a57816602b408480e9126224745738a57154f25248528d1b067e10442828f59063a07a252bc1a11eba1186005802c821302cc056891d01d204241d0849309461182084c115214a042468d8aa718320a5a48ec4c90213346c80d40ad815a03a467681091262295a084ccb309a202cc056807b00f233b42d8806b0ca6311c0c28c5509ee067c0b084cf1dc2365c52b8341123a27e450489d5137e25c42338f630172042248ec6c113e228044e690b5136e267c48e89689a4331542634ced815a02cc6598ced1a130e740184ced81d211840598ceb00f601e48528a7512620cfa230c0b319d601ec03c84f506ea42944e5839d14ea1182675cab7022a2b9a659c0ad01662e8e5d190a5194f01ec03c8a75098d31ee70089f88a3b06847ae813380161472056c0e9015a04cc5738fdf016606842a5cf5d20d904ce0598c6f026616c414b839321490a5e2c38581045e1992099c1330a960e8a099c0ad01d231bc38d80b318f63f8c2648059026604047708d9b001632940218c2518ae0a5c7264ca58b6635a263dd0a5016531be7ee800c8a3b00c4078cda1120102b628e80b3015a045485280f10b620e4c6124c1994f6045419f84c30fce2eee3328ffe81e302b4074851d09a227cc4d08bbb130e28747a789e0815b02cc62080ad0b623062056cc410a3a03a402180b31966132460c86a701fe3b8435480ad01e2315e80089f28a3b147405985b318de0454852839318ae161c0ce83d0822b13d466d8a7b09ee) (ReplayFast.packedGroup 6 0x1324263810114ea0032065c0c90012032c3f1865b13361bd4264810120d91bd617c80c900121f8c32d899b18c213bc169906d02023e2443784cf03f60cf4612846f823612dc6ea411b82b631d2065c0090fc6196c4cd871f14d9032600485270a52032c0648647023631cc38787070dea051c23e8095011624044a28a470d3e216c5b688d308de27342f989d2928b28c450f85f31479240648089d11392264409b89769203418c523869f10b62db423788d394423fa4832446f88de1a9e2cc859b12f111be71f885b16da11bc4d2885d04c111be20a82c51595105635e899e828f318427784c103c2090422d81470579032e2948527074e15942378b0102fe0fa455c819d1c71032606480cb05f20024294847d08ea12dc07380e119d601cc3c18bbb099a0ac419340cb85f2149c63084ef09823e240f083e917ed032600480cb09e2149c2948009019237843788c7300e61e0c2c187fd033a17c478940cb8a4e14a438f80c9823619746754009801212a406585b119ce03244cd841500f2196c03544158d4e0d6c015803108291a9e23a84ef14e611741c983d68193032c00484a90b621abc29385290de22d2c63940098012032c2918f0d073e3dd2004c0090196027e32890d9188a24041f490e28013032404f800888df149c294891c813f032c2d2894514ae0d8c1d385650abe389c63081b708e211f4642834301550026065846f1cca027c76c80c901960024353899b14961ab60b283d08d4f032404f800901960ace293852905650026354800f00121882237c0cb013e032435586ad18223764159d00b160104ce0ce8584813f032c04f870b1bca16ac3238dd90235027e04f8133191d05ee0a983108267032c06486ab0d5a37640bd409f81960324137809f02662e9c23a847b1ba6134404a846f0566095c42b852704ae43b42bb881c88df13042688dd30a52149c064826f01961aa437a86f118e62e8c15e82bf1b9e21dc3d3825f134104ce294852701961aac35681328237351463940c98196032408d85a505530d8c52b411b81923b64065887b023611bc8098a5b20160aa208dc6b30d6a1c1408d42a9819633ac32e82ff00e60aa43538580827b1c0c09e886f099e0cf42c0487b8e16384a064c0cb013e03242d282f3074e1ac42568e2718c2397c38586f1008238e453b8529033a234a064c0cb0192149c294887b06e2306243dcc910192375404f80cb0082149c2948b97019606042948507013e33ac17f8cdf00e61c14353878317462eec43d8ead08f921ee3108dd309a2318410782bf14721b4443d8825139e32bc4b54ceb87d200325cbc5b30d621c2c37888d3033a2e5a064c0cb019232ce3238ab0819332440208cb30196027c72f8ceb0e0a188402c818120be266c381865b019241b2675c0cb199b266c6088dd920d932ce065899b013e16cc358870b04aa00bc659816509e6204a659c17b19470c04064c101019115de16285769923032c2568ee3191f2e9c4b64bc197823efa1f4c5270a52002a065c0cb0e0a0fa43858a3887d3032c38583e916ff43645bf8c4520d931665bf90d91d2e3116293865705952f16005802a9783058408c811d08f12dfe03c90ee96872f440bb8c8e8aef2dfc7b543e981961c2c34440e391a6222c1f440cb8196038c6ec90d90aee038c06581ed0df2195c5e041ed8a4e2f020c9c4ad0541032e071809f06e637946738b430c822d8c37d852905c6032c2e28ce10d6230b4256826f048a3e6448c8d1900da3a5c7cf8155017220ca065c0e30c821bec1718b630a522d0c6738de5013e0dc40f681931f3e42640378c290702063c2cb8e971f22032c3da4b5b9db217ba071c0e30a4e1bf45e286f895b712b462e40e381c62b6c33186f90a5241b25a1cb4316592b6e1b980e314db376449ec00b107337cc48c483384d22d6c6db40e39a8e3514316823104561bf42918833095a038c1ecc009174d038e2568a6d0d66038c04a826f0d5e317456d8e611ba6188451c800f08ea134427784c108ba0f641bb82bd057e287436888770f4e20e412f893d13392b6e1d485cf188a11d425f8e1500e529b63578ec508f62b6c08d4833985e20cc2548a6d0d5e18840078dd4906701dc118888b044a08ac37e85230752010461786fd0a46027c51c8c91134201cc6518621143a20cc0078dd5067e1ab426281cf18b20af2419cc2f1ba6010435881d304de05a40c18c5900b20af405584c108fa0d042aa88330f5a273c162825c994716fc1b183a71b1d32462838fe698df3e5415e4c2f89e21b7c0048f968a0312a42804adb8d5e311423d409f8e1a027c56d8c118a4e2de256dc70d013e3e8c6178c1120d929b62de8ada865f3dcc055411b8c42003a04fc09f0a4e3d0a04fcc2f1822027c637906d05361c3417d8a6d04861bf4197811b1bd531be6178c11013e1c3483682fb00e61bf428385231fce027c1ad84a91ba930be608809f0e1a379467390c105aa30a400590991f3200c4156886d183201bc1c08c2e87570e040c7827f01720eac5e84c2f90ce20740c78f430a0e36aa60cc5ab0af1304638685291f4d195632a8fa8923b0e8c580436d9576389c0bf805d06d91e0e62a833d1601042605980ad021214a41808dd91e862e9438283f182020c04294807709920fc44a48d8c821302b405981090b561c2c1b88de50af3))) (q (ReplayFast.packedGroup 6 0x21843f485610cfa238437a81891e2e291c34f8861152e41f442c8aef14ce1af4500899f136e2ff456c8db904d919f651588c9129e281c4f28a33137a288437a8d008ac3218454b856111c21af450089df20f6286a2b0ca2b140e279437a88a0820f002407084f100aa118c38f867d05c60bfc18089cf148e15844dc869f004e216c42c886516da299c39c8a391342225451382c51b6e1f74836819704be3674083814d0122108c724467d81e21bf22bec70f19f903862be841501e2131c07084c9020229d434382b70cf91bd62c6859313b51a1e32688388cfb03c4381457d81c203c437a456193721a7c42c8a67047f3e444d041479682017c37082090ac1038607881470e02131c03d8cbf09920bec23e84751d4e039c070823f1fc600320a3c14701e215ee327855985fe1c0a0a3c009028e1c7c078845f85fe1bf20a3c07b08be03c42638cbf0992015400488bf174e044c05584a1028e1dbc039414785fe290c34d8861152e289c381862d027b424c2b740f181e201540048057027a10540a385290a4e11be1f48838828f149c32782ff028d0f466298247953a31b209ec0f1082a002409e906283ab193c3878247185904f607885230a52149c02a813d0e1e0be46a386fb00de346484c862d0702164c67f413d81e2105409e8e9b03aa0ace1b190b1108d075607f834101e201540048057082a148c29485270a0e291c34f885b10c221644318b6b152e2bbc41282b31c1a07541e8845b00be0dbc1f482410d2217c44708c6d21e90f461a0835f0fe6211c41385991bad04f607880550012015c291813d08fa11d425b80a911c90ace3278c971172163403741d59456232450389e5146626f41c085931aa622847688f7c827b148c00480f100aa015c20a85290a4e141c23e8475096e02a407380e503aa04f211ec6bd136d07560ea845b00be08f4662824b1f8607b211ec1d508b6291c34f8861152e325c06481ed84960764105869083ab01740ea8b11019104f651588c9129e281c4f28a331442274c4d2858d18a60e046a9828910b23ed46a48aef0c623b443ae40f180aa148c29383a901e204f425f8e150019073e57983be827b03c460e80f103da33ac23e8523001211d425b80e50152039c02a8527075214a417f8073027a0cfc1f589050e3e017c2e986fb02fa08f444581ce83db03c46f085230012307423e8475096e02a43b7832281e303c40ddc4f112d903c6004805503da290c0dd86f101e20d0415982cb99761b7a078c1ed01e225b20ddc00900aa290c37d81bb06820b2c159cdd305650b2e37d81bb1d3603fc1a0800900aa290c1918f270be20ace51b869b10b62dac86241bb99d60024078871f0a46015429383a9027b01cc19f84c507d63e240f088ad00bd03c602a85230a4e0ea400488bf174e12dc19180a907d20cfc26283eb0fce017a02ac05501e21944291899b05962a4c02940f180aa148c07881bb0c8e168c6b58ba1027a013a0ddc0f100aa0acc32d865d0a46346c016849b06c60f441f5800b018a287c72f85a90ab213c40dd42b380aa148c00487e309e21562078c0f100aa191c291899b15263a1402941359442269409b898a81e3015423785230012266c159857b0cb6204c63084ef09e228dc0788dd90602040438f8cdd1f12346c0fd849b0b0e02bc09a8185064e09bc34f885914ce09ac4dc40f18cb60b4c55c80f08af7148c4cd800915261f8c63984f11a4111be004857d09e20154291846f1ba613bc2c587e30c5a196c2bd8a37093625046ec830102021a6c38f84cf10b63e241f1884303b61774517457d80aa156629184c9098e266c0808a7500590d0e62a8cbf0abe0d0c4824295852a1a7a09ec079027909261248327036e083a2a5c559001d11be32e8b8b0df20bec38f44158e0e0dca04fc65d1f51015604f805484af149c294805281931d1420a405580aa191c12b80c904320c044cd85af00a611bc21e889288df015412b80c918020862169c54b0015095e06480550a4e14a41698c6109e212fc12b80731071095e323825707d22cec0f082410cfa08cc007857d067d0b4e294852700aa191c169807300a50b4e02a8cd1019216bc2d186470012095c1f48b3b0e1e1a1c33e800f0b1611f404a81c5098a0cf42c4822712020af44a282bf1bfe42ac4408d02838b0cfc266857d057608ca02ac0c900120b4c4cd81c50b52015463084ef09e21f8c32d800d037700241b1800b1bb20c04080871f03763e24100c2010acd01564cd80092026131c264847d08ea29dc554810101fe0adc055800b07f6014c37e80e701c20c8c02e871f00aa0c9a0e2c2d3019207140078ed9185618820e2c0c90012175400682d3133600242a583d100160fac6ec8301020213240e284f10e3e3374124846e85a733ac5258009019216a46f082ff19be01cc065836308fa11d425b80e7015203843b7871f047e05fc2b387fd146d08fe169823f064d1ff628387fd098a0fac5578f888ffb162c71f885915de0cfc1bb82968edf2d04370876f0ff9292e675800901921754283858b20961ab61bb8a370d36216457782968197318427784f1098207847c4871e8193032415480cb0567266c5258ed90d59032e15980c98192266c06586470e060c04639816500ea31ca3a2c6bd0e89287e2af83a718923f8c52b40cb8192266c06584f10deb) (q (ReplayFast.packedGroup 6 0x299c190905911c216345b48dd7169d00fe0f080cb019215f401f40c98012032c02a832f03fe2e1201fc40703c2032c20a80c9078a13cc1ca803f0c9a328c49e403f8012015406581e1078a0324203841501de0a94630832f127a115c01f81d11ba900fe01f83db071e00c20e8c457049607b434883c9041611240e88a75005d03260f0800900aa032c19784ab0192040418080ef099e1bf41a1867907ad03260f080cb00aa002419784070956104c27984d1082a0322077c3010e0503262558161127a115c1f083d7007a0ddc1cb80c90f4a0a8c04a80cd01dd03261f28a470d3e216c5b688d3198a03244d28a2b10ba262c56389bc8827131c264810114ea104c1fd8031178a116457c441388ae2ee21cac055093a0e52120c16109560902203c0cb03c215ea1f2c9a3147a25144e88a490aed0f160f08406865f16b402b421f8c8e16b42c241e18a52149c065841500aa00240f0834106d2087c6268919205a22e42c5858d0af201ba10fc0550c5e078629485270196105423780cb00aa07842dc8be50aca0e9c2558c6108fa3e540bf8245043e1c3c17d832e843f318423e80cb048a3a9c04a8009082a148c02a82ff057a0a94113841320c50786065864f03c21c3c7d041e1843e13cc79281e084833dec15180ee83c3032c10f8c61048212fc260864f0a46105402a800905fe07840398915057a08cc2a6833f0036061402b83770d220f0c1e28dd501e609bc1f2856120c50f961f28a1a8ac335242d042db923e3bac48d421f8a4e148c02a8f7f05b611f402c8113099a0fec19e818308fa025402a84750956032c3278009082a0bfc2b086fb043e089c3878de7054a015c0e8891120c60a544318b6510d21af453741d583aa017a123c2470d35032e5bf80ca880f06ec02a43cb9492291c4d143c788ea12ac63f8f98868710f419e886e854f159c2c58169173906ee26480ff1efd032e0dd80cb0403132407f805520263dfa070c15504f63d82065c0e1054e13042778c6100aa032c1b4834305f23e240fe820086870a9c02a80cb06d214a4293834320da375425f8c6100aa0da403983a7078e38521a1c2a7019614a4293906d00aa12ac25f85290a4600240398be51c2a17041e582a317810a9e065805506d211f474784ab1d4e133433e85230c420d0c203800905fe19ec1b48561043e078423e8e8f09563dfc7ca807302320c9c1538d8e8cf7002438f867a8cfb149c02a83e905b60fea33dc05506d20bfc2b0822b0df50d0e2d383428c4301540658369206e11f404a8e8f0956148c50189a112d6273c67a828f02aa218c5b28f611371104e14a886316ca216c5b68a470b8207440eb81690066104c130899712b202e406940cb819603860048a36819733ac00480cb0cba08ac02a86f10dee18b4310862f148603846e984bf098213bc2688f89057a291c03982bf0d3a0cfc42d886106ee2cd454b86d10ade28aa310c0550c4218be1ad80728c43032c11580550dee158623a847d09560ace7538c6e81c313c436d86df0566083431240cb99d6038400482ff01961bea203c33d1bbd100620384010a7515361c9833e85b7016c7c040e199d60b6c02a807306b6002452180e10a46141c23a84ab0d362164577854d140237d4519454d94061af481845498e3e1bea16dc0e105fe015400486fb0e3e01cc1ad83930b120cfc113887881c3038402a86e119b60b6416d83651fad03863108d5901c1104e4ad8b8f1351038617f805501c201ca159c3650826394426640e186b63f5c72887e680ab0154070800921b2311403fd0ef189d015602a80e100fe07263208aa7115101560e4807f01c2015400488a903aa06846228c5900de002c7cf909904ee1f8c69a810710da1a7c3168afc83ab13c430890ae83934364070407f801201fc2a480e080ff01fc004852300aa14a429385070566015c0ea909900de072468c407f8012038415985f701c2015429485270a46141c86c909900de34640368e9700fe2ea22a4d0d918990ace07090d919d507262c9807f0d35041e2c989e081e32eac51b40e181c2002483180e101e200246408707146d038608380e109e203c42be896c820f002407084f1020e318426880f100aa0acc02b81c90a9200b41b183a68a93291c34f885914ce218454b87e910b62cd402a800900ae03c447086f50d7a277c50d899f139a26dc0648f6b0a92092c2f8854d0c5e05a42b0462f8c5a35ac34882e308963e442b683b88ac315bc2b88377030a15820e4c0f101c2318402a84f1020e0acc00484d11456279451989d3134a164c14486a110b6218442c8b6d168e2a5c53389bd0c5e19ec0b48a21063605f40e4898b060e1b3a33dc9d3134a0a244f280551456164c3508863104a21645338861152e216c5b68b6b121e253c464847f03d61b9425d89bd0c5e05a418d855318d60b0c1a787270e8e20642ec856f06fe38d4787812f0a3d18be4de8055145627942c989a513a6002402b862f05c607247c881ad049606140578feb20fd18be4de8055145600246b586fd0c5a19ec2b7857119520ddc0c2898b0ac3126c249907f01be0742159c0090e3e1f8c3df86fd12422acc39d844109361284317410781e20384083857d037509b638786fc820f038408384f100aa1b94159826c820f03842788c61020e015400480570dca0e9c136ca470d3e) (ReplayFast.packedGroup 6 0x436418281250012084452180ed145e0c14523869b10c22a5c42d8b6b160a2cbc42c8aef1dd208045b68515128e26e450e82031341080649f8a25143217d41004203a0ba4122100ca251432267428a85110cc241743aa40ed88fe03b20ffc9351c6504f6004803f05fe04f44f941ed8b82312a0b0c38707122a64243413d8c9e1c1c37f4125933600fe0048109007d04662d28b00807f14a4293803f07d2148c68c80090a0e313408c8125123233647cf806f001211b4018802b027a01b400680570e1e058445c81ed10c6209429d844b1be6190478a41ed89d61a7a0b0c58d18a6323468a886321320d044128e3107b504f603780310056371c42d885910c62c1457788251e522fd429d83412132112c1ed80570019049601f85270a5204640378c4d0d920024293852908da148c68c83e90f8a221401085071f3e003474b82770d3e216c430885916d62c145b68a9715de41742438483017a02fc1c48387024a01b481b88b90b1a3814824825b191638ea092c00908da3e7c74b82770d3e21645338efb017e216c582905d10ca1ce4431882515de218454b8b6d16d61b2437284bb05ca1f0c09290491171046601f83e9001a191c12b403fa1b200fa066c5b30ca9010e1a088e8807f00fc17d80430c9e42e2021c96d007e1c2417d82d7019a1b7a01fc527001200fc3278043016642b438585ab045a088c5b78585185a0f0c5e94043807e0464831803f0232148c021808f811e2802021c1c90012141c01f8119163a05841d6821110b621644318b0515de209424184871dd2383402184e31e5214ec29f8401084e114c0948a608087010c01f81190012141c58e885b160a2cbc42c8aef09063ba443188251c1a121c5338211146626944e98a2b16aa0e241c389bd017a02fc54c813c83c31bd44ee81df8b3228620b0c03f0232418c0b081c9948e1a7a0b0c03f0232141c291804310b22bbc80185230a0e1af4814411985fe03346684043807e010c2d18b4b0a4e148c294803f0086168c580900b0116389a04fc9d304fa26f2021c03f00860cbc5a540438012148c01f8529013e0bfc6f482a300862dc435e90cc8087010c2588fbf02c2046448a8d0a813f16bc04f403f8012042451b8523007e0024108850713e6251c48388c1140628bc4e789a1144e2d545d4885b10c221644318b05152e299c57788250906121c1c481c90ad626e45fe80bd027b07143b38a5103be04f20e4c52314060e1c1c480091182241c4a389f30422141c4dc8a99038a176c2b841c587122c145aa8bfd017a1d9c528875102de04f672187270267007c29d412596da1e1c3af8069209e04b42708c3681db1a6c43188251c1a21645778a6710c22a5c42d8b0516d608444f989071182280c51789cf13422874513905d1c0a2b6433087470ea62ff44dc403f807e04940768a36824b169c5a540ed807e03b42c58b4a81db002432e803f075a148c10885070d36216c42c886316d62c145b68aef104a38344f98907118228bc4e789a1143a0a5c702905d051219841bb820301da032c4c340ed82ee20d42328fd4819716d4099405597f2287201fc5230a0e0bfc01f862d0de2197402a80cd0c3a28dc521869b144e218454b813c80ab28dc4e789b91472371c42c8aef0d7a400a01fc2ff0df61c7c0668055007e032a066ca7b09821f9a065c71f0196133484082ff0fce148c108850700e60fac66d805f1ebe18940828565146e273c0b48a4713721a7c42d885910c62db45338aef104a2b944d08e0d04ba09841608095140604945fe81491d52352c77487548197148c29383a90e3e002426280ff056201cc370833f16820f3202ac5270a4614a401f809f0086002425880730b021e0c80584cd019a03b47138c56807f0bfc2a48de1007e003c7af8b8d00e500fe17f86fb0daa00240398055168200fc2e5805d0fce081c1ba84c50389015619985f10b160bfc00485230422141c07f84cd057a0f8c19e81db044e162451b89cf0d3626e4523885b10c221644318b0516da210c3f48a6715de209457281891342400c2ee8a0317fa27cc2438e891dd2294402a80bd1c861c94160816f1d1a1d4202ac469012a3cc4092403f8b16148c2838b4100be404420e86ad067d002601f80090392032a004c00900aa032c197803f0c82141c29185270a52078438781ed189a34640ff84f318c21f04126868e83ff032c0f686411d2e032c7cf800900aa0cbc639806f0e1e09dc34f885b10b22dac57781ff06820da445c858d18da154c2f881771ce630a20ffc3c700a907b6065870f21ad078602a81e106b60da41a085290a4e148c283800901960cbc01f86410bae105425d85f721b243cc40e8f9f18e6246468c806f00da221401087c519f23d9c52282c510b2218c1238acb1a9e2bbc41285f90bf63b3c3c081710e8e1fbc391838707cd078629485270a0e002402a80cb065e00fc2fb90d907d23e7c0368bc50062291434f83db07ba218c22584ab104a30247cc41d181aa245a064cf71065900fe0f0803f0afa032a01fc055007e0d6c0f080cb082a0324819864f0c9a133c08088388193015401f836906820024065841503c20cbc0e884f308e603bc0f68241072a1c0c17182ff03fe032483141ff80d601520f6c05503da0bfc4a087a5019907b66b580cc83a3078410040c9948e0a5442d885916d6)))) (q (q (ReplayFast.packedGroup 6 0x195c1fa8a5b099e252407f83568127024c001803f01f2195c2e887e281f303e418080090126038c48c8f9f0016336418089190012173417c90ed1b8e216c13e8c9f00161f1401090251d2d03e601f80030342038c76a87030016190400640938006038c01f80bb01263464077c30101dd02ee32b80f90df1024e01f80030176024c46886f301df04546204093800602ec32b862d007e07cc071809314861a6c0b0886110b22a5c577803f0d92038c04985d70dca12ec07781a11f3e002c0c381a70f8a15c40cb86c714a103be0d0806e817700fc00180bb0e06182426585e90aae3a7a05dc03f01de000c05d81f301c6024c521869b10b62c14597885915de299c431816118261b242eb86e509761c0c37c82e302ae03e403690f11f3e002c70281870f8a1d7c5f687d5070e04920abc0ef012601bc07cc3f514b641843698ade8177038c01f80090176195c0d0846c817700fc071800901de1c0c37c846d07ea296c26786d31925024e5d2865106021be405d8052800700fc049800305f203e4136868881f30be401f826d147102963a587470e5208b40f6408f820213244a48a8e803b1c0c37e86470e3d000e001809320c5000e049808f012608ac04980f9038a089c4b6827d0d3e216c42c886315de20940ff800309c6327c83c86bd204a267a001c27d0d3e216457781ff007e253c515823d02ae0b8c100827d0d3e21645338c9f0006065c133400384fa1a7c42d8b0510ca1ce400e885915de069c0c38b2f14ce2db4528876317da2a2c0018005014a395473b423d81c600241f88918845708f44de42279e2e274a0abc64d0e0503e6049808f007e03e4323870305c6024c0e2815704562ddc0c28a470d3e216453382270d7a099c4db4227844e274a115c0e30c8e00fc38183010b1631cc171822b0d7a27344db8a1b1b8e30ec2cd859910b625a44c289df160a00f41cb845707b60d04794422d817a3c22115c58b007e191c38182e3001226f45108cc1187616644b789e5007a0e5c22b893107b5055e004809301f2071434d816110b62c14597815712860cdc51989cd0d96267a0abc1570d7a274a0abc69b10b2299c0e2803f0c8e1c0c171815716ee1af4113c185137a3e444d24157807e191c381830101c61af434d885b160a2cbc432873910b22bbc5338b6b05c6253c4de8a21123209f40d385f5084600740ab8d151faa153c7e681f71c861cb452887bd19620c3c12c82d082af0d440ab89e4838b002458e40f981261c7c01f8ccc812700fc609809301db18a451b4093812618a45174093812618a45014093812618a44dc4093948e00fc076822b044e1a7c42c8a6715de07fc04985930c52273c4f08a43038a234411686f3032e03e2116c22b0b261a7c42c8aef030e069c42d8b05165e219439c8a6716da251c4f081c505c60074133819504ae26820e2ca4301c600fc5ba86630e0503e638182e3047d024e34f885915de061c0d3885b160a2cbc4308a9716d618cc04989cf124e1f0c5288991045a2722049c69f10b22bbc0c381a710b62c14597886510c22a5c0e285711aea18a458284bb128e294454c8a950efa268482e80f9012507163168a9f128e268434f885915de061c0d3885b160a2cbc432873910c620945338861152e2db482e82470bb607140ca826304af395473541c5960a2cbc2ba8481038908ae3148a26844f002431489f2830f0e240c34225832e0b94133420189a229da076c03f182603b20ffc029004a122447941ed8ea61c8c05e8f68830f144424141618052009444688f281e303c403a413d86a23f32076c0e3007e03b418082b70992133c27a8a75217d03c60048ca7063a0b4a076c03f01e203b42d381ed0e6e295a076c0f1007e1c0c32d86fd062e0024071813d02021324267886f0686134436b8a7b06660af40f581db01da162c2da903513e6251c48388c1146e26e450e89871342291c34d8c9f06a60f5473480a310b61d1c39181870ea103b60768c24827b196c83640f1807e1c0c32d86fd062e038c078906d020201c426484cf04b60cec36986d70ace07f415e40f1807e038c004906d0202132426880f1020f28dc50e859913c103c681a89f31b7a2872071c0090212038c0788107007e0bfc37e87030c9e1c7a083c0e3007e058451b40ed97c624d40ff84b507ad038e01f82ff044e43644b68297027a00fc4cd816104020bfc03b8a470d3e218454b80ed1ad608ac11280e3020e01cc12b825b00ba0b6430f8f5f041e13440be85d31c4e0d0468a40e385fe35ac316807b007e266c03b8a430ade0ddc57b84931862031c4dc85cb01ba037c65480e3130d03b601f80ed02c2280a14bc03f13360584513425b94f63f8a12bc3911861091e446856d04d50906428863c81db00fc17f822701d908b62fa866120ba1c9a076c0ed111d089e327870284232af40be805e834f14540d340ed807e058407689cf04030bfc38486fc82c3193c54f412586960f9a076ca37024a00fc0768161020f289c083859503da261a0b0c0ed007e1564316813d024a084425d869b10b6218442c8865160a2a5c5778b2f1dd205845138d75128e268428a85110ae2228482e874d0ade27843bf848103da03e40498731130d0586092813d0d362164577885b160a2cbc431882510c22a5c01f85590c5a120c7068a270ae205844dc40ed827a) (q (ReplayFast.packedGroup 6 0xd476643e7866a127c35a82a107cb16ac1f3849f07ca33841f0847887cf26f416a826f12de281c1f386ab066a000c50a88bb10221ee459d82e315150f9e2d583e687cb16ac1f2849f19c2127c6f18d391baa0d8c02d43e799c20cd21f2c96f137a0f940018ce10c8e285424f85810b06281c1bb81850a1236ac4d243e5812a26f44c5826f12de0a8438b8b2d0d5e281c25480b913ca3d5401a80d311461dc40c28aef0b0e0ddc6f843e198163f7c63083d78c7e2a9a19ac335140d0f1e638869e878b27e42718a4086df30b41b78d1c828712440a18b00876f085c5808143092d0ed670b8c230b0d0ea65c48e81018a347a1d0cb370d35073600d81230ace106c19d81cd00bd0e5638b84ad053a368c44d8ff90d6e2f3450489e7145a162c2db898d07022d0c511438f95da213a1c5c9370006254a1c4c6bf137e000c4d8437b96321b721bace17073e3a842d2855d036e0db21b7c45b00ba09421b3c0590a050d0e58789cc866f391431f8bb10bcd0cd64b789d3137a3034520432fa0ee404a190c33911850c766028a4085f7282c50a85f3141d0b4648689fa857326c417489c68233037c32481188547014406b426d84aa2e4c03c80c684b72e8c0cf42358a1a26c202dc49f00b611e423d841b06de0ce41518dfa80b7127c11a85071e1a016c6ea42359d4e127c35a829b04de022415c82350f5620941368a4112de26f44d289d302aa0ba412d831084db08d43d5882516ca1ea45468089093e1ad4137829b0572025435d88cd1226254c4ea8a2313ce25c44d389bf058a05546ce8e2d0a8614fc06b82e705ca113c27483b70ea6200c3a342358112127c35a826f0536025412b826d0112127c35a826f0536025415c82571e723a9c020825f058a25bc4de815505d209841898169046a074c0c28b4d0f6e209412d42b9812a1f2c3d382571e7202543e587a704ae1f344128ea704be096c136c6bb13a5096e24f82c512de055429f8c0b1fbe134447a8eba84af27544d38fe51481022612d87050112237412b8d3904da0ae427c84f1093e0bec10b853102860b4424b42fb893e3c34168c39f06de375215cc26d0112237424f82571a723ecc69282b900b70ce402d836e8573125c151cf9d0925016e02d80aa84db127c13683631bc509b6044825b1f66326436987d884af127c04488dd1baa022446e824306b63dd2121c49f04ad022612d82430b7e17242d9826d093e022464c8fb31a4a02a402f835f1bc502263828713093e022424b8493015e031428382a314760ed444187b3054b428c4e789a10fba26e2151c05914be0a8c0078ba6854714c421f908681130174382849f01123bc47d98ba70da61ddc51d82978d821b0c507426d893e37542d985c90493092412ac49f04a9096e24f8501165a2b6c2d982579baa092412aceff157d0926063824780f2050c5c98f0c848717143888b2c847f26fc6718a2c847b184c688422d86f60dfc529422b8e2e2d820a8c4d902a1089e19a838a841736c450a84d313ed08062d986b083fb31541fd415b872600c20a0c46b13f103ae1c9835d07b500be02f8b411ab9002601e82990366093c56988cb1112056c004820b03fa082417b8248801300f4127829915a6232c100815b0366017c0c1802f07260d741ed822700120cc40a0811f01d5089e33c8e5a8403016c02e845903060d9c311851d07b507ce14c803d0fc907b629780030a65071620f84fe8133000c04c41b3833a090c0eb41a790022c143f48821077e1b642a24163853e233a0b0c47f142e37f426b887e82af269c56b89710f661f2c6ce412b834e2822094c12b025209a2092c49d1d960d6c6f140f980060f3a076c9f9196a288a071c2bf110103760be8abc811f002c423407f8512268201fc56f15f6408a00ec27719f2216c42c8b6b160a2db45778c8b20ba38140c381a70ea900260ad869280070024084801d01c600fc076800301f2023c03f400381da007400180e3001203e403f8b451daa3d4c07f82b901ba215207cc01d20c603b600e80ec81e3185c348408f8cae40843f1401d8012023c00e8003007e03c417c8d6b0882131c26780ff0a0a106c4e540f1800600fc047801d01e235ac37e864d0e3d03c601f816281bf168c2c040dd8f8229c2047c01d000600fc03c81251862000c01f801d011e04942498af7015e038c07890371542002407c80dd01be01d453b8a5509a2291c1a0854b0d3e305c42c878b14ce34548384125888a10f46008d6a81e30e8472e408f811e007403c8003007e03c478380f9801212e44ab40f1803a000c07884a5109903c601f801d00062a840478a4313721a6c42c8a6701e20b8c07c8af7015e06b44d040f9807e10f460040f1803a000c01f8aa1011e290c34d8861152e172c60980e31ad618b42228a270ae22bdc2498ca9030a037406f8255130d023e001803f003a0e8457b807901c6031c1d0849300f21294078401d8006038c01f846121de000c071803f0012055c6b586fd024a0074331870f07e2118200ec003007e038c0ab8d6b0012007404780f882af0c042304125807e038c0018d6b1e6a198c07c8101099e0d0c59380c5015e0024609829510c62d9454240f992822ae457b40ef960a2db4850846681771c0c69886fc8127063c0d940038006038c01f8009012602ec07c807e817702ec0778c4e81f3) (ReplayFast.packedGroup 6 0x1b416b8205001900ae0108c4f005630a4149802d10b22bfc182819b0c5a075c0f8419b822a014c03741158016219c018c021189e00ac614811500da0a4c2ca80311a5e1a9442c8a671f090456005811510ae00c4697906d178e104a08ac677006300ac6148021189e165408a86a10062216a08ac02b185200841f28c4e8063000c49c844916da2dac00580310fe60084627802b1852165474b828d0d4205dc6e4825d10c221642f882bf168e299c36e87091f3e01b40c78f91060e06ba018c00b006221ac0018939005630a40108c4f0b2a134c68a8341082a215c362808f0c12015c2b383f900ba05fa02bc6091d6900c60188415123100c60058322805700ac69780031272002c35f86c510ae023c00687070c82000c30186fb17b631941558c66805b008434f8c4e8057008462783d510b2299c19786e9005601b40108c4f1f3e09f413386c1011e002c36187d708c240ac3648aef15fe00c4444906d06e6015c03781150ada066c241802c88c31b9c197c02b03ae0084627806d03e2220c5ac8dc71f3d07c6036800b1eee1bba0ebc5070a2607c2015c00b03ae1f5c0158d2f0d76002c42b8bc7001907c62308d1883af11bc015c021189e002c018802b1112000c49c8f9f03e2162c836824f065e075c0e9806f04de0a640b485930b1a3a5c7cc909911721264435836907ba0f5424e88591a322bbc45d449989a62c2a0f8cf9f0042313c0f884eb0d4107c6444800b006207c4037800d065f093c10f870f0b5e191c61641f183e2426424c8f99001607c484c832f0b8e003224cc85915de216c5828f9f000624e40058031128222ec68c8e97159e37e4435432f8ad2002c7a481f283e32164577885b16da2c140018939001600c44a08c5f1a3207c47cc8baf10d6134c2338351117241b412785bb065d07c642c8aef000624e462f8d19075a008400580cf03e212e46f141f180160034001893900161afc0f8402d805a3462236cec901422e6a1f8c5a90b0d0dce2d78f64865f002c015888903ae074c137829902d23a5c6558f9883ab05dc64340218016003400580211eea0dca010c00b006200ac01090990b8607b41f884a919ce0f74697836508da1f5c24c81d5065d1266278902a83ab132423c811303aa40aa236c3f100424264673846e87e33e7c68c800b004242641f8806d10d612642578f99181a34bc001893909a611b224cc00b006200ac01090990b8623b408c80b319c224e4237c6c31a5d0dce01090990b86002c018894111122b2425180b309323384298402188de34bc010800b096a215c3888373082512d633b846f80420eb41f8806d1f3e002c60c870b1eea01bc68c8381082a215c5ef82bf1d2e09c423787f30b1e12d47cc8adb18522f440bb8ac4896b0eb461380b9101a204454b87b9192e3324134446f8e1616dc3098ce10d621b6c2568c9909f20a841258ff088db142443f4415800621f2010c46d0b5602cc49c86bf001610543f9846d0b5601bc2e28c2910d60d447cf87c500421eec74b446d801611b43858d2f0d8602b43eb446d801611bc0848939096a34bc23683ad08fe1afc42b8f3709661aba25ac109082511be005846f02121f5a237c00b082a1fcc614859d10d60d441d683f11f3e0dbc269862d08ce1fec56186c31a5e3064654806e882b0eb40058031023202cc49c841510ae1c4430986c50db6023c5ec8774882b002c0188119016621f21f8c3f1000624e420a846d88da346220ac3f11d2e000c49c8f9f0016105484c8ce7113621ac7cc84d30a123cca20ac3f108de3e7c60c806f1112002c015841518521c5c1d590dd1f3111be444800b005610546148f9f07e23064037818f000624e42c585c3213211bc68c84b1870215d4248c83d0f12317a237c3f1000624e4236caa508931afc48c43f19112002c015841507e23a5a20ac5c516450fc669783f1015a104e3618938880f16ac72243f187d2426438b8e0b1f32002c7ba8d1918523e7c0188513113e01bc2d588c287d312a411543e785c63e421f2c00b0502219a1eac69f07aa3ef403643d58d36162c137800b005622241ea806f0b2a41b459087f087ab09bc005802b11120f543f88ad300190f567148e968607184c63142ad80b2079461942058e2a364a0f8cbe110ad066e0f68003001600c40cd82ad0159066e00587f300da3e7c62781f110d6000c697850704fa1a7c42c8aff0d82023c5338b4d10b62c1470282e90dde36e443188251f1e219439c8b6d16d6002c3e28885004241b47b38e971caa1d1c3938e3b0f1a1e742a78c6b149a04dc0cd823907aa18d460a8e6c83e3002c3f98c4f1f3e01b413e81ed000634bc17484bb0f8a22142838463040a1274250829521323e6443188650b3205541d288250e720c4c1888ea9021e13b40f88b9e840b07b400580311282125a08ac0031a5e01b47cf82e90606002c36086ef011e1aec3168857022a20ec66d8e9e80b7016c063c0ad0639016e02d8205147216ac1f3405b80b60cd452088ab0e3616dc35a82a107ca1b0c3608a15018e28ca02dc05b064b0a7c62e86b50b8a1c6a063c0c70a4a0682063cdd5064a031c12a405b866a29043618a39142a171402d83e90722215a1f4c493092e1494063420594560cd424f896f137a274c520898b031e2694150820514721ad43da858b0b8616dc5a389e51442))) (q (ReplayFast.packedGroup 6 0xa5c4c68a2313f22f2c6f74559931e26cc4788974863f1c4436d86dd19b61c44358805d1d3213e420b831f00761a120cdc6130b6e1c440cd4221845e08843474143894616c41cc8a59088e050a2abc70d161914f637e82fd00190d362dc834c838b1b7c0e286dc88e3265c70185130006269a0e6c471039914ce3828e608a5f05140f6452d817233cc45d45298c26157a293c19f09d50db671386b1054239641da836d073a402a291c44703d908263008e1c839b182456e86db0246017c10481cd1d8514762f688d919b600ec74f45158b4a414c3048cdb0abe1b8480b803b1d6511c630786db1556106c02b42939446141451185d708c611c414d8971137e275403983630526157c5de90e10c1a29040b084f307ee3c62282ce2709fb0d8c03944eb988e161c8058e268997190c322800c88ab16443a58e751e790f4e2d2845515c10d2639283490e4d0f266e48aa3150d074e14f81d300820f241e9833e897b17a422085ec88b31be437d8d4708930514006442589061224284890c881f336c3888b3887b727e4195c4ad053a1ad20a3c29d1625042e66b840f028e3b6207bc7050e2201c6084806a8077042427e803b0e0a1c44035c40d142100ee01d810909a213f4195844900d6042c2e280f707b601c426883db084a265c7ab8960884b042427e845912b2266460689a719c212cc212845d8d8a267a22cc10909fa134479989630d860f5435784b3084a1b144b444258c06190436e868d08b2336a1edc9c5132226a4799895c81ef042427e8f3700d500ee08484d109fa0cac224806b021617140d28995138627ac4d68f3713d209c449788ef12be365463f81551012204440586af0fa21de43dc88230966038406a814f17fa3c2429e83ad012e00ec39e877b0ea603dc21284bc82172a9408589eb0d8627e2085caa51c82132a038c98f1eae256a035c9b913e61124268806b00e24134720829f021627820e0cb0502ca0704234410b9ac628741a884670ff62bbc5018bf5144d01c603589f30656042427e84d100e2182c4b589a117f620143d6810b057e1b742f889e1144e11bc5f38add143901c64f984490656042427e84d100e225aa0e0c5f11a0e03ba0b2cb6b160a4232066ca831a2d01c628a89971eae2712035c9f308920cac08484d10b660804357829f09d612cc282806b019a1bec37e865b03da13f403883930b0e381c0e084ff19b611740758d590db9033618082ff001a196c6418b79088610e40b28e5b03822f541ed406b8b66194463e80cd1e9a051403545158d7221fc4c845058212132a275c10904020a7c4f984490656134425a84cba07e1b0c4cc89c71eae258a25acb7b096a131618082ff001912d65bd86fd19be1256296800c8893042427e844913d6143428489f913d22a944f944498a0e042427e84490df21bf41188301001a2a8432b846f942211863628a2e8893141c195810909fa37f42248a17134e39044b88df9100a1eb43bc89d50c1613444b88041125a02bc51d89bf15d2062c0b482bf0dba17c430589e70b8a184c3588a2317ce28b45d08461037a3b4c616446183a619c42c14449821213f4195850d1332271c15c8a111e6e258c3e482bf0dba180c3608a0e8657042427e829b05ae370c389841f09fe0474198824f1422042427e87131b86107c16b832b05f20a6c27f811d0662093c206c6c314750f9e4c98bf5132d0e8e7ee807286e706141f34143892e050c2494337a1760032197c21716010a0e28689e6848b288c2868a0a82db0bdc00640fd893612541cc84b880eb25c44df8a09050602e41e3407380e201d4039800c811b091407e8a3f065e02348068336811b16bc31f824f0d2a112c3028cdd0c0629043e0885910c6299c41286bf142e03fc0468bb30bc62b3400482bd1d020b8c56b408d94821afc50b808d14821afc50b816d099d0cbe12287c10c0629042f889bf147e275413e833710b62cd435f8a170b5e0dcc63b832e86e7290435f8a1701fe2754420808d0da10cbe301833710b62cd452087c10c0a17c419783f507ee03fc00689a71ed6134426485251b950cde34f8a3e865f2ec4722424581fa16bc31f868d081a18fc2d780fd0d1e091434685e7086a003431f85e721d60cda07ec5af0c7e03f430185e70ca6160207eca410e32112430086070f8216bc31f8a3f011616041b986bf142e03f41978a0481fb288c4f382ab10b61afc50b8b05001a346c1d1833d01fa31840768f1a86e716bc31f8f01030a26fc51f837308dd11262d7824f08c226fc31f8a3f0d2211240c28581086e116c237c0091d0225c45048283017229a2230c63f0c0a1a44206c40d0bcd03f607e84cc889316bc780441d93f226344b889a7051632aa20ac17704e632ac581889688270a7425386b687cb171425680410fc90f565048ab714fe433a1cbc64b0c9200321b9c3971bcd0cbe03d90a9042e16bc0cf432394220c1e35f8a388557166434d40319cf214b4295803085270d8c6ea4253804a009c13588e283f316fc7d541f18b822e120ebc2f904a506be304819b8db6157c20d8b98822b27844b5904d130d042e5f4818b1351023e20e847480df05544b540538d862842015c47508f2107432f400d801600340158d2f022a01bc323805280db166c7e7402b805640aa016c26104ba042c0fc888680571b04047800b0056) (q (ReplayFast.packedGroup 6 0x25344dc818f0d8628ec35785330b16287412285d70f76134c1a981c10f521eac5468b47162a372411b82c68357014c03580b302c72844056c705081901ae257806b07b20914038c07105b229e464c86da80e31b7c27d87ae80d712bc3828a3b0d8628445d384b506ca336a029c9a100a60cc4389832d17fd014e1968053143a01c4035832d015901c60b185a50a09014e03889b9065a27cc19b8a39139e058c4c384ad1476310c0d582bf00a612d6256831f09e23b140548b8683570a140bb831b10be1ea43d18a8d14ce1b0c7c88a11035635f45d3433786620cb4364871a80e3118c196807086630cb451d833714721b0c1988a10866f2fcc196c46f04020c7c3288f4d18fa0cb417f833686db2b8484d85a5095a0db2248c4af0b621ada237c003060f28443828306876b000c35f8a10828b0e7c1da404f828a013a22ac0b300a51076173879b047110562e2829b179a1c5c12784a907ca01ec6164287955a060c02e8ff08287050c4ad898f050e26a20b1c4ad02c5103e25380c51e8106f62c181bd0d290f0e1cf8580863f0c7c0018fdf023a0f3a1b0c9cd0d8227521acc99f0d82269a198c10907b212b4617431f848a07fa100c29f04010c2e180800c85fb150c6728c7e83ff37740ff8a3284a3335464c861f1f5d091608e846e84871abc0e685ce846b27e450b849912e108662958b1683ff1b1450a41d78cae1964006403b811216fc039803b0c12414c2af83610676147201dc11d00760224059846e82873d8c76f8990807701cc10c80890b7e00ec46e811d073e16040a18587194a07fc0eb42198e0a12d20ffc5150c120d845ee88b50841075e0eb866500f234b20ebce1121a1066e1c0830b17e9047618f81ff0432075c3fa811d0b8617142c5819b13da275c4f5897b135a270c11a89e9154a27e44ca83e716a107fe10c81ff03ae1fd408e85c30b8a40745f089d713d625ec4d689e9046b0e042488bd08433075c08e85ab063e27ba0ffc1d70fea04742e185ab0b8a162c0ff831f13ae27ac4bd89ef135a257c4ca8ffd06b20a2c01a81b10e6a1e4c6ca8b6d154a1b0c20e41ff83ae04742e185ab0b8a066c4c089db143227b44d9896504860eac4fe41d7823a07fc38881d7053a08646e141d7833604742e181d70b8a118c63d87f50d86094210cc6190cfe2c64403833083af04742e281d703ff08d4552811d03fe141c10c8aa106020bf211ac11d0b8608d42d5819b0b8a1c441e14235823a16ac207811d0b8a066c36482351392239c4938977135226441a887ba846b066c08e858b0b8a16ac3fa841503fe09143fa8455046a26fa22ac4550a1a269a22ac11d0b8a0d442c5819b0d921154286898c88ab20ac0c783e7169a3aba20aca0b12fe26c45068a17138e26640c7827907ce2d3216ec05d00b213fc16e43c99f3a125a0ffc7f5033607fc55283c914161b0c51143c9823a16ac0ff8aa50792103e516811d0b561fd43618a0c87931c440cd811d0b8a16ac2e181ff154a0f0c36483c9081e1054473892712ee26a43dd831f20e910560ff8aa50792103c388819b023a17142d585c3078610544df811d0b8a25d40bb858b0e2232f418f84d118f22d4220ac11d0b8a25340ff8aa50b86066c3648415063e03b4757441585d22a1c3fa811d0b8a1b0c4bf440f823a17144d38973131e2644174882b150d0f260ff8aa50fea0f244d386c313310f26388819b023a162c2e285ab0b8607fc55283c3081e1ed454b8b470f622dac4bb89a9031e2f440bb8273079206c2207c7b116da2dac388819b023a17142d585c303fe2a941e1894d081e25d42ac8ccb1b91103e55287f5023a17142c583e712fe1b0c4c643e78f6a2a5c5a387b116d6063c5e881771d9a0f261d88e928787276c4c98979138226ac4ee89e702ee09cc0c782e9169a0f243d885f116da2fc436e41ff863e04742d585c30b8a162c0ff89e913ae25ec4f789ad20e6063c1c0830a83ff1c4465e84d1023a170c1e180cf0b5617142c5819b0d9207fc47588a513b6264c4bc892b138226ac4ee8273031e1eec1a981c10f521eac5468b47152e2c546e482370ae21764163d05d1c7507061a9817705922cac13081c101361e4c22a41ff823a170c2d585c5033607fc3ed880d152e0b1a0ffc711197a134408e85c30b5617142c586c906a2119c3fd880115de1fa40ff89af0312103c5fa83e70f7625f2207c11d06a216ac2e2858b133a3d2c4c143c3823a171415087110d6604742e1831f0965094612889b0863f1c442078bde84a3282c4ec897f1332258c20a89ea823b1c4408e8cbc844701e403b8668823b0c7c30d87111932047433883c30df61ac418c8223007609421e1c31f0c06186c53d8297852e285c1cec6c51469047618f861b193200ec08e432d8df6051437c411d8e221ac418f839d154a0f0c2ae908f023a0bf600681ed0c9e2ac208ecb81023a006c15082fd06591576388839d07860c7c30d8603170230b4327800d0e22360c0a28cc6878735bc550439d863e180c0cd839d0c36326453d84d10aba180c0cd87110d5e186c64c8a7b09a217c42578297134e26345118a2d0cea2ada1cec7110d621abc18f8b81023a186c64c8a7b0336180c00d84d1073a0a8419683c3094615845d08c2c878712cc2b086950786379a2b0c2f7072d0e7672c8c2500e60e7461686470abb) (ReplayFast.packedGroup 6 0x165c6a7417d80060f6c25d838b02fa187451f8a3b0b460e9c12b83e113f1095e4d38a4113aa244c34f885b16da409412b43a794f6101c1d3461d800600cc2df80530212037663084f301b917de00185f682ff0b54019417d800628ec0be8003178e00cc179854b129205fc72585f784523f7a2a5cc6109fa0e9a0bec0030b52152c63084f302fa2af451d454b8212000c2d4875b00a602347ef43db8006269c2a589bf201a09d41388a3f12e227542df83db08c604222d8c5bf0131152e019898d051a28fa203c54b00061d6c019898d134e28fc146869f10b62c1400184f1068227e4268846685e7168c04c42cd8b5e026211bc2370abd0a4e582905c84570b3436d41e389e21b820d8c11f00bd02de32285e903c63b9a019ca3b023a00cc05b86170b7a0da475c831e806702dc4d381b1077612a411589d5147604742e18a41058a288c516898d0b2205dc4df857315a21ea41a08b47152e04546e8803306ee0f72115c0b7077612a41158a3a836302dc2d8815b184902de4d3831f147606c44c6829312e202dc4f38601041223642f4863f05e506c64f3898d17960a4c4b880b7144628ec179898d02ee0a4c4b8828b13ce00d405b85ab1e0206140d885f70f210e561bb8381080e28b2149c0b713ce26344df83bb095a269c1398a3b023a2904149859d02ee0e544ea82c50ae61ea454b8ad1068211d41f08a2d031e3142149c293063d0a8627e855e85270eec51d8a230b6e14544ea89bf134e263405b811d148212b450489e7052618041048a2d02d223642cb818f07020a842b943c980e60ec623c84750152297c793438f867601ca198cfb9071d0a862f48d5f0f5102de05b826d8542290205bc0b704da129c51d85ab17ae378a05bc26d079227e44d3898d137e09cc25389e7145a165c05b8a23066205dc0d583950f2620dc4ea81151ba20b141d88ad0816f1b2418f8c0b05e201cc7c180b68793118c1ddc2a10c2d09b613682a1823a28ea136c617093e375427e849f07920a844c68bcb12e226fc13f89e7006a173c1bb849f13ce25c41a0841b077634943f6809504da1de406b815513aa34ec51d42a1854217ce24f83c987923c32150ca3b06ee26345e58a23137e127c4d385f3054234ec5168dd1035620da2f9c49f16663bc46ea42f38be628b2149ca230b4a0a4c179461995da01ca2f9ca09137e0e040c78c2710221ee42f946178212302a307c07b00ee07b44cd460b9502013c53245fb895238222fcc443150117de53385f3941230fc4df437586ea160a2f1c3071422280c4d089b921b622ea2eec43f0bdd176e31f85e88bb3151c34c8ded0b1a023451645d19b8e26fa2e7c49f1ba9113628584d5089a14ea0a2c5a5028a01ca2e6c6f90df60bfc24a45cb8e0e09422e4c6c3134d06de2d28647190a385c0db900b0ac917066ed895904fe263a2d6c3391c4d0c2e326830b0df916862ba821b0add161e3858371043200c224ac52b092916162568b6e8afb191c549457b872e15e61e180728aef000c78e41df8dea077a2b6c5250a4200322b5c68f1ada19a2151c0a10545116e38b8e12865f125c24980c5065d105e20b845a82771c3c3238b0c820704ec08145638c2e34422b0c53b0a7e1014390455d88d2119c7458f3e8a5f10fc29743d38e2e0f4a2acc4a91c1d14ce28c882c8a3b11ac02880d28a2b12b40a544b589ae14244398c5e896327fc1a98d1488df0fb403944558b320aac54e854e881b12745f243af875e119a151c2a308d10e3e001838e87cf16741f341618d7605821d0c4e307410576001815c87b319442f343b58a1e134c3ac435d9a1a01ca19bca150a12281a183c00f12d506a60d48a4085e308a4304860106450bbe64e84928467079c11940318062360c01042458b7a090e713823786ba01ca114c60100062fcc0e6c6090c0228e20b1c4cd07ee01ca085cd130d3d02b623f850905e23c8a035c2ef1b721bba029c0031475003e00789f300d6278405684a71406014c0598a1109a6289c2848c8d143a1b0c51d8307213627cc5018a1109a614246468a1d0646073418f40ad815a28ec007805308a902b6196800f00a602cc035870518ba090c122400f895a02b40b18a110006051c51d810b001e0c7c52f82288217058c5088003147608a425681631422051c00180ad00d6014c18f84f114be042a0b1c163095a1b0c51d846f0d5d058e25686c31476058c2378c5c82c7162c11b89cf015a26844dc84ad00d627840298a27130e173c1b183370f6e1e2462f8162866f289c0c7827113c209ac05782550962280a11bc2370659058e6f18a02828f02a42798478815b12b41988a39028e12b41988a39174e28440b180ad0d65058e1988a3902c62684256806b00a60ed43d88b6d066d0ed64e789b9130e289c0c78f9118861c141288954866f0cc451c89a11372058c4c38273095a242423d809504c205a40bb8a1d04a22d04354856282c712b462e84ad066228e45d3816286631b24196ca390d7e2ffc178c00314210b1e25686b483833b640e04237853a12b458941c191fa3e4c2f341ab84e616440ea406b80d606ac50880530166000c1788bff063e297c6e141ab80d60a742578d3f081904560c782730b223bb2035c06b076a2fcc035ca39139e12bc1d68053144e033c4a389071182268403589f3016628440d5904d022a))))) (q (q (q (ReplayFast.packedGroup 6 0x2164283857f14ce34ca0e7c051123616ec3098f9b17ba0dea0c0cdbb0ddd02661408933030224ac0498081010e1a7c43087e901320ddc1de85931a3624fa04cc18112560a8c28380930d3e21843f4886316ca073c49d8087010620942a284d10d32014448d806500c601840248045008e0fc424785931df20d04179892f09a6138c49b894f013214a44a342f39266024c04080830926128423e8bef122d073e49981811256024c0408083010e16640e783bd125e0ddc24984a103a2126a0c0c181127e014448d8ad505b724cc140c287054506061ca82db124e0cc41c5895300a2246c4a385c701260214032806300c201240418045008e218c43288250e720c4c1718181125e0bcc10e858d1c1a0a042838f35129d0606041808703010bce5f2849d05e624ca1cac0930d3d0cc6491809305d2225469b87ca85b7251c0498051123602040418329122e0b6c4a78be1125e1a7c4318b6501ae028448f42db81261a7c028891b0652245c04980810106218c5b28825205e014448d8329122e020c04385430a8a0b6c28384e312663a8c4974329849e0ca2192c92301260c92194c299116d0c968118b5711290bce2848e0c85b7248c049808101060c92151c0930106021c1ca41d1815e0742143c5090a260e2a0e7c0930102021c1a88599039e1a82140c4d700da1a6a049c91f04ee248a036c863104a41e2028c05112960184031804700ca0114024806d091e165404982810d39024e48f8861168e0184031804700ca0114024806d091e01444a5859501250146028894f04b704744a342438102020c49784d30545062638280708303134c2a2405180a2251a029c2c520b501460c089270e2e0184031804700ca0114024806d091e020c48f80531256165c1218ef903120d046d185cf122e24bc05980a1126e2efc02884dc84870184031804700ca0114024806d091e0604493891f00a624ac2cb87ed0f32024e491806100c6011c0328045009201b42478085010209cc049405380c2018c0238065008a0124036848f0102020c44d8ce9122e376c49989230172063c0294181923e0184031804700ca0114024806d091e069414282c520b61f2c3ca8181043a164416d41818d7a250c162828520b61f2c3d38d77041101b648f804700ca0124031804500c2096c31381a50652252c4a38243043a01b44a781810661090e4a38329129606942d182870b3e090c4954287928e168c194894b050e0694179816900e60c842b243a186b611d21cac5431a6e208a036c28d02ee166c0368b7d1ce10cc6146804700ca0124031804500c23ac410e81770b360bca194c25b063d0c9605c80d485e70bcc34e426d8d7e0e2a12dc947064a09b40d2825b1e010c961368e450ca62ad2179caf11ce10a4e58c820484db09b4143c91f04e6248a140c281124509b6136894b0b56251a136c26d0b1606941438861168e0b6a143c047009201840318065008a09b4782821c84db168c4a342359a3624ca0fac5ad1849076673d853e83431f0451d41678bb228ea03ec3051e3a1b2460581a113f200cc51d83c500fa28fc0b385d91446001c30c4167860a3c743648c0b034227e40198a3b078a01f451f8d150682059c179855e82cf068436483c513f200cc51f869b10b62c1423489bf1226254c51189a70d36216c5b585fd0aa21b346a7407d806628fc466891312a617c411487c1144604142ec8c6b1a2a0e841a981f500fa05c40b341a18d92302c78e81a114761f0427980ff02c5068603983f7066105fe019900d147d00ce0198a3a81c30bc4150403381c200cc08e8bcd02fe27e40d0892482ff04747ef811d02fe302a0d0c11d006603845e6832482ff03840198bcd023a05fc192897082ff007c0708479019e007c14940e180660eec23184ad09522ef44b889e701c216cc0bf89d5134e28ec08e8a41137e058400f831f07463c041ca8507030a36aa070c3bb095a03844d3415785361c5c12785c5050e0762070ca2d12e226fc231849f09522ef44f38381103e1f1c3d1877101c208d44ea857304d903864df897104ea00cc0d2891312a605a40d089d502aa038460f88af04b2055c18a82e50839068601981a114750a4e7538162846b26fc11a846309522ef414989e6846b26fc4b88275016608d2149c47f145a25c413a803305360eb425983810f46097415f8a3b0e2e093c20a829306510e061c08d3c874f13f423e417f82fe28ea149c23107c9085e2dd8e72809f085c02742578536367a0d0cbcd0b8a0a6c12784ad095225420bec5af1ce505be00188f682cf1a6c42d8b051d16345482e8f3c81bb3b94039401f800628ec00f810880eb01cc1ad80ab08f5014e61a826a803f000c630811d1fbe181c0f28a7100e5001e001817d003e001c1d38a40803f000c04c85b10065001e0298003134e000c0be801f000e28fa00fc0030066037405940078006001c2a589f8800f000c12b8305137e1b240be8a2d07b6151c26888cd122612ec1c584630d3e39a442d886110b2218c582829315de20942fb857714fa408400681270342141c25f856d0a7614fc03a85ed14123c6c00f80cf03b6061c5fa8f47000e1e1454a816f02cd0f860018fde84af000c364817d07b612ec1c589d5058a0f844fc80b304ae28fa1f0c00302fa28b44df8c6109e6158c06e8abd13ce00cc4c68169147e) (q (ReplayFast.packedGroup 6 0x21a041c08311ae020447f808511ce0a7422d8906810b020c46b803b010223fc182808506d9021e0b789128107021c04188de810f23bc04088ff010e23ec2d288df0046009405080d30a3a1dcc1a08b6d195a1592043c8ef004600941a880870a3900ee08a88e70286236c04088ff010a399c475803b11f61674013802311be3b343c98b6b112e23bc24f8b6f120d050e08a81cf11ae020447f8085004e008c01285b311be2cb447181430f2e23ba08ac08111fe021459e88db11be238c01d808111fe021473388eb11f616740e788d705163bbc3c88a670229073e04088ff010a399c475803b11f6009c0118025094e238c46f81dd11b609cc0e741dd8b663e1a0e7c59d02ee1cd2042c1cf121e241c38586bb122500ee01d88f7010a1b0c4894085810a020447f85a5120e1c2c3238b2d06e900ee04088ff0b4a000c4898073007607d2043c0a111bd021604088ff0b4a2ccc042810911ed021604088ff0b4a2e5446b8b3311de008c012825b100a1de446f80a101a6020e13a88e28103020c4798087010202142c58b2d11de009c01180250d621abc13784a711ae238c3cb88de83a31bec37c8fdb0929021683e883f0f32074446f808520fa074447d883f0f7220f43f580870102020c47982351b1623ac04188f3010e0204011802916623a0c47741d191be20fc3dc80870102238c129826f04e6358c46d40879216238c043802711c600945344157810e0456012802704d5021e13b88de8103237c043890b02ae04540408858822b021c34f890a810f241c46f8115010e23ec08e871711ce243c4898027005207442ba883f0f720a4447141d1804a163c2c888eb11b6077446b88e302aa0ba40494087810e244c08ac70b120d021e08a8087004e00a448385b703a22d7c48182f11d72082446c838f0bd9074646d88df11ce0a1441f87b904a5045604188f3022a00ec48940878e2e241a01dc03b010d045604188f30076243c001821c8107045447b81d11226080404187050d7e243a041c11511ee009401482010a12123440887b90106090a12dcdf911bd090e358823584de094a100c90b0402243c08a821d8d7e23da100c9670b1a23ec2c988eb120e0744489870717d5074608a86c311ed073e08e8906822b04544858003122600a4012851309161e2443181a791be1a7c0abc27711c50456001809992260226483811d010f1aec48740838106021c46f40838106242c2db8906810f020c485858b004e00a42ba883f0f32021c483408591f6008c042408791f6008c2e2808591b6045447140838b16298c774408194ce094a036c6bf0ade2832032c58b0abe290a031c1e500e603ec1f6805e80c31c5460d40538b8e39ca028ca11023a284a023c047019e0a7c43d83068093159419c8aba808f16cc3288b3f0b020ddc2c18185008e0144001804912c61afc4b7404980a61afc02489c704f626c2029ca0713a60cdc4de80b904f63642028c5810bf2182a024c6bf13f60b444d88cf30849011e32885788023011400880230ea9011602280891266020c0438098808b245c040894f011224cc0308063008e0194022804900da123c029894b00a2246c041808503ba12d44954085810a0e2a04cc28705fa248a044c06d00a6252c028891b013209bc14f891f122e055c4a780890166090c49b41578d7609b204cc0531296014448d8099166617144a340998132249c03680531296014448d892f016624dc0d3892b02ae24ec01d86bf129d069e029894b00a2359c48d415786a20184031804700ca0114024806d091e163c028808709a6069c544409980a2246c029894b128e17145e687170826128c6bf804102ad024e138883280db01b4042c2350103014c12d894a80db014448d8053129616cc041808712a60e2c136894f0e0a08043588917123e09bc1218923165a24cc14382fc80a7011c024806100c60194022806d043a014c2c6893f0b3224ac049808101060a0449983990d3e0a8c431850716ca124c24d84a503a1014e023804900c2018c0328045039e189c36080930d3a251c432873912a60b6c493832505c6014c323808480a7026404981a31bd2014a16dc953008e0124030806300ca0114036821d01320614049870f02760be42478cc30d45073e0e78927128e1f3c4a98221046b1aec4a7422185ae08120e7c047009201840318065008a01b410e8093013206140e7848f0d4618b477b89470d3a219439c85e90c06014e48f8053129d073e4a38051123616bc72282810469021604c80511236067404980850106073c171831305f2249a0e7c0990e06384416d406d928e01b449383310716254c04981cf05c61a7c15188630a0e209479a907909ae253a0e7c099030a248c049808501062ca4189406d80a2246c2dd81cf0e1e1c544a9894f00da0a044978933044210344954221850224cc028891b0b7602640c289230126019403180610092020c0228087008e1a7c151886110b2218c283850d152e299c41289370a8a134426481010af6099c24786ed0b2615c20e7c06500c601840248045008e073c4a782210c021af4313406d8126138c036869e8443014448d824f039e253c1798281126616ec04c8d6d1ce6088434b8ff111160e5470886bb12a50e565db8cdd17690bce140893300a2246c2dd8099030a248c04986151b5e088434f82a30346) (ReplayFast.packedGroup 6 0x28e4385819b00ee01245108047145640a461c858f0d622044693829f0f7218b46649058808f01dc023831e80ef066c51c870b00ee07e46598b3b10f61d2418c8d6e83f3046451c870b14560706358829d008b01144de4077833604640018337147201dc5159029101a2a5c08c89e51316165c61c8c3d137901de3238cb300ee0dba0cdc9e50232281c00183371472162c2e285ab131628ac84f819a823328e438581190c9a193c0dbc00d092a360a08cca390e161732070c0e10382091c0eb40e180060bc47d9805d082235342f390670cae125400680c5157d01264d285bf036e23744b781f913a609d44de827b0006004407089f7093205a451c80490afa046213ac1b71456161c51c41b7800603841058337036e40a44048b0514721c2c84d813e836f16fc0db8a3881c3000c00880e10d8a28ca124c33b0abd08d604d80a30469074615482d300e501fe03f89ce82c30dac44040d587363582018c28d0061024e1d0807280a3366434e40318b3605dc5ce401194220c7c008897f133201444e382850062282c0bb811d142a0f94385864116c6351c22c8439136234742b985ab0f46283453383c480a30f9402887cf141d01464cc801112fe00c4505811d142a0f940288fcf10522b0c09d8557141a18b465489b080a32664018801114220f944bf8a0b0b3a27642c88a0d211e258c43d826f19ce1a64028820b11aa27aa008c69900a200441058160802300444b1837105c100464cc8a1103a228344d882750062282c1a3850113b2163c0678161023a171416a8a15165a271c27384e913f60b440aa8381012620a440f87c70ee20b941738803115e004406a41d1868e033c2d98b3d13322cb44e389b113f60b440aa8c0d0066284408e8a1501260b8c59d418b84923eca0b0ca11031627ac1a38adb12c604742e282d5142a2cb44e389b113f605840e8850710fd0bc624f8fb31212140a0c5c99905f6271c18580330062282c0c58963068e41344ec835105e2285420a89fb08ce1fec57786bd141e0c9467e44158316258c1a3841485f7062c4b1834705f6105625390df14210bee1788a15061600cc0188a0b0316258c1a3904d13b20d444fd84670ff61ffc57788771ed6284417d81d1064b011c2838324880f1aec019418b831626621b8c5c51421062e34c818b00a228520c5c0a108d220143d68a1105aa271c162818b136100c60188347861600cc3858a1081c316fc070403180620f92185c2f10d762852178c69900a107461b8830b0df100c618f840705e228341a381d11252196401844078b4a101c63e4347882a1be437e865706020d1a20ac2f1081a104e3208a10881b1bec29785e6880f013c7a643e58d3201446054255933209dc4d8407b867e01ca03bc07b00ee07b2013c23d0c26009a0fcc29b03f1091e123825487b7106c77885f286df1c2c558836f087234721e2c18f150e2d3417190b300650ef60f28c988777345c29843958a561e921b3c05d06cd0e3e03d807712390e2e369908914bd0e26370820f193102b60568a02811302244c84375866601ca044c98f0112265a1a3c1ed08be00320decce100b506de43d870b0c8e06dc06f8437037906c61b48e2680af0da40f8805681f30d9476540f581ea01cc080834709e23aac2648e9b07d603e40d88cdb0c361b821a4cfad00650d1e1f080f580e603d41fb8eab18c207943bb820d1a2d0bde518899f04ee26da0fdc10103f60d2426441fb868e0bdc039810102720d247558e9b07d611f423a81b119ba3e2402c81fb0156039c193434980060d1c2788fde868f0bdc039810107ee3aac6108c61066307947c441e994e23e3457641b180ee31840f48eab08fa345c1f581b0865f37fc4c48c69137505860b089c6835706ac3d84325941a2fd44ec417b858605ea11ac23502290c1e0fa811485fb402404340459316281c4f283ab12dd008e01180450ac10bce02280230ab90596011804502c90b6e0228023069105ce022802302e508b6011804504590a8e01180451e7900b6022802c814b008c02280a48517008c0228e7681df011401180ee803b008c022801c850f011471d4203804601141014281808a39f2139c023008a17f2138c04500461b2a136c023008a1e7a132c04500463c3a12dc0450ecd094e0228e42849b008c0228e6a8487008c0228346846b008c391421d804601145284201804601143ab41f5808a008c3a941dd8046011439741cf804601143a640698046011403441a7808a1cb20b7c0450e9d012e022804a82af01143a54143808a1c9a08ac0450e8d040e0228a9881a7011454a409989963282044cc0d12b1021e4c589bd1456279461c8597179d02163538e37130100a638782190051020e081849681031aec1c4403b89a6327a014c7010019009e38a82650b462c647f886e3049a3262011c02710b2299c471802302ae242a013c023034e242a012c5b5073212941974023804a00a401d88f3010a009c47387fb010223fc01188eb0132000c38688f711be15644778df911ae0a742484027807623cc013802511c6237c138826b0f6e1e247744023810600ec479808111fe008c0128029120e022448980030e1621ec47b858504de142446b848510221de406a81550276239a041c8ef010623ec1a8803b11e600940148907023a243c79487fb010b2bbc2428e7f0a12))) (q (ReplayFast.packedGroup 6 0x2cd416286c918161af46ee86bb1ed617c410c8209009227641238255127206cc28389b1016e073c5068ba507b20b8c21e8f91030a3dba0e7c593044a073c034881b10a2147c31e88a0836708640db89c70022284c0d4869f10b62cd47b585f1041201244ec8247058a35440fb8b6d04be218c412885914ce1af435d88b11c5a3b3c0118273036608944d84255843206dc4e38011142606a434f885b166a3dac2f882090092276412382c516da097c431882510b22bbc58286c918161af435d8a9313f609542838e2d1d9e14ec2418bf5075e06ca12ac6c918162a4c4fd8301024e21645338861152e1af46ee86bb035206dc4e3801114262e944d88a0d044a164c03482411141091e0088a1303521a7c43188250d92302c211844f001a14ec549851113f508663648c0b08263772024c1b7138e0b140d480111426354434f885b166a3dac0fb85f116da097c432873910b2299c58286c9181622c4104821905c60c046db817b061e36744d88939029a32c47c8804908463a3412181f51c3508660db89c70022284c0d4869f10b62cd47b585f104121b246058ddd043227ec24a80ba843337740db89c70022284c0d4869f10b62cd47b583ad058a35440fb8b6d04be218c412885915de1b2410c8c0a848b14ec24184270045086605d85070a76120c20290e88413229c6ee42058b1a0a2400c8171149a322c7678fd508120a1a0dac011142606dc5d489c6825b0534096831080732a240ec8039061a06d20fdc05d19320dac071c0e30dc107e650a8a11009f0c5c02781b083e31c1c66941d18dc20ef42f441c59422031e38380c68367004450981b7138e0a2434f885b16da17c45ac8a0f058a1b2450b88b1141a0f647ae89b107c615cc05980b703ee0b8c172816f028602ec10e88510a0e125422789fb06fa18e421941ab8022284c0d5858d036625fa0e0cfa5092906ee3848fa516f214f20dbc1b7142a06ec17c8a170d82283c1108a10837728440db8a1503760b7438a82d7038a2d24102880715d6331a0dec71505ae0be479a86fb0a462a443388c1a819b0b5c38482f919fa1bec0668522837706dc50a8be1142106e628f81cf103506de3648c0b14220be438786bd1b7e283a0d9c1f1141500a6387802906aa1252014c70f1f4e00a20d8c707167504c61a08fcc825b04b40988486835b111c118844880c7079c0f28063001a2eb4039416d85ea05b20d5c0111426167c2ca859b13b2283406f8a0a8353004412a8a1283371c1c3098c65197a106c66d418b816a07d20afc2e704390576526826682b70094506414586120762075c0bf04d204c41e340df80e6169c1b4814501be15941c980eb03720fc206fc15b028a169c1b48565170a037c1f8866f1b4d052e2838dfd18c206ea075c3690b4e2e14075854d086a10620a2c5a7036104fe383804682530d142a740819372047404089bc809f168c02740c7808e180c320840d0df102de432873910b2299c1738129062102ce13e885b16da097c432873910b2299c72a81ad1b3a055c0488eb6810f196424a40778a1214fa02dc2991af501362c68ccf03de31aa024c09104d1011e6a38219036d011600880418d8600ca01ac04d006a28e402284a907d2170c0de4035808227940248045147200d40c58047093e1c5c2e783db0d5d011e02289e50092127c023805a809326f401a8a2b008a25bc50380490756262a024ca39008a011c16a8334806b28e40228041144216ac024898b006a16744f284a907d206f2024ca3905aa012201ac9bd009200d44d24049947216ac0228047037a127c19a4035808228840bb804512de09fc51c85ab0e2e0fa459689e5140e00d405c8735030a3c0418f4045808a0b842e28a38808b0114705871714710116024804513a6262c4de8a2b031e011c52080411442269451c82910b860f9c4f24049808a16ac51c4045937a0b1c4d28041095a09bc023832b0352262c5108045145606ac5434045895a011c5208a390d8628540a383491e021f047ae819e8083010403b8047066a26f402380b3008a262c1708616808b01040d280b300ee0124023804514560db438d8e2706420e3c29340458082274c13c81a5008e29041748077009215a451c808705fa18b40e6823b0411010603b8049008228ac0598a3905aa1c5c0e04041808a262c4de85a5008e01041f28077140e012451c83d30a2a13ac2e0896f030a14b2022c2d5147101060848045145602cc1958049008202dc14d81b303f6074205bc10901661412022c10901660cac03b804914720b5402240b38b6e28e203bc0b300ee0512059c077131628e42db804913ca011c5208a2b0b2e02cc253814b134a274c4de8c950d8628cc50a8601204205740a3840f016e0032059c047147216dc0598717165a185a059ca390b6e011c0de849f01660c7203bc047147216dc16a815f037a127c0634049809216f42518be5009b011c30b4049808e01244de8a07048a3bd44b780b9009a20245828109041604fa024c5fb008e290402484af081628e43618a1502ba051c3118d10809326f4503804712de066c7aa81f9095202cc4fb8077009107e612b82448337011c19a407789a23af41054047808e000c51c870b211e339c694807712dd046610e80af029e050a03bc337140e082c4fb89bd00933ccc4d2404793ca04645038003066e) (q (ReplayFast.packedGroup 6 0xaa047c41f011d037606e8033033600440d58a65008106ae06e817b0337079c0f280f518c2003415d8f2e81bb0374828807281bb066c06e803300e617bc19d8475095a0aca0cdc0331eb206ac2f48a5f0a0503760cd80dd0357107c20885ea81bb00cc0cd8f5901b9066e23c847d095213f45ad40dd80be01cc6198aa711fa140c23e4033856e03740198073056a066c6aa816b0bde0cf41f98f0d004214c20cdc0dd05c6066c0d4c11d0bc5066e06e817b802205e635f803480430c0417f802080670be40198cb90d7600d20b5c1d7181d037606e816182da10ec1fa8c61099e06b440740dd81ea000c607816301ba3182096c47508ee11f2071cc430bc5024e0198a3e80a30b640f2816080933264049401181220a5c0248a15133206d442d8b6d036e271c0088a1305120144505860901c61c747818add057e336c12e841b02d23a72071c091052e06dc4e38011142626640288a0b0092285430481b510b62db414480e3057e336c12e834d03f605a48298e9d0836405c6d28cd481c7024414b899900a2282c07181e50092285430481b510b62c1456e8e9f09a232644f5873308ce23641a085bb0abd038e0248a1501220a5c3048999036a216c5b68011142606dc4e382890bda17a42208f791d3a157c0b4825d057e2b74339871c80a328440088a13036e271c4cc8049142a06d442d8b6d02b6038c4ec8091052e2c14301812d07fe381466d89eb0dc2134464c81e502d6014404881b7138e0044509849d095637f4644896280a326640248a150022284c0db89c70512024414b860300a2176c0d58a0c82d7024414b899903ca012450a860302d205dc0b5415b85122e42096c0e3036e271c0088a1313320a2402481b510b62db4431882510ca1ce40488a17021a1b045b28b0511620a1c02581370ff2205c4bf815b12c60ae4096415b82aa0a0427681d8825b06dc4e380111426266414481b510b62db4431882510ca1ce40488a17021a22c408a89d9025a056c036853303e9056e0488a17133206d442c8aef15fe145c3778e890c6a056c4fd412d9362024450b8999036a21645338aff0022284c0db89c7051201ac112815b1bf90436161817b04be1bac76740e38122285c3608297009228544cc81b510ca1ce4431882510b62c145b581b7138e00445098289116202ec4f580710e3a180c0968341069e038c64c817903d604320bcc091052e06dc4e38011142626640248a15116206d442d8b6b160a285c36080bb13d60a24038871d0c0604b41a080e31932079436b859918d604dc0b4816b92fe0586125820e825b06dc0488011009222c450989c7133206d442d8b6b160a21843f48a170d8202ec4f5859910ca1ce443188250512154c2a78179021a27fc2288b1f1eda14ec1dc896313f60ddc2508d72821b0a1c2ff817b02a6212417682eb1d2201a205dd05d1c0a2fe47ec81f7050d02460248a15133206d442d8b0516d6004450988b10122282c50881f10e0e031c4f58047141e27ec702810d017627642cc83511fb20de4330846b02e208d2086c1b7138e004450989991422012450a8707008e27ec0f889eb018e283c0488a0b036a21645778861152e216c5b68b0516d60a244588489090604bc28383171362080c50640bb836e271c0088a13133228440248a150e0e011c4fd81f113d6031c5078091141606d442c8aef14ce218454b885b16da2c145b5828911620ddc4d88bfd040628340d88373043d029e754853f022a0434161825e8123012450a81c5009228544cc81b510ca1ce442c8aef10c22a5c42d8b6d160a06dc4e3801114260a244588a0f01222834053897f059216547608a1103e21c1c67d830313d6011c15f84d120ba27ec12e8e8b030e04b40b58242814f029c0248a15133206d442d8b6d036e271c0088a130512284405bccfb033616ec15f8db481671b8415f816119b5029e0248a150c262842048c1f9009301244cc406d82863f22024c6c9181637740d48011142606dc4e388b1058a1a7c6a8885b10b205a45b68aef04be025402484d10416138c27484e70122108c10c806d136202cc17180bb1e9a141c38f820902ae1d9405b8a9313f61e0463f80a6816f00340f681e7179211f47278b5a80db02443648049041613440db89c7058a06a40088a130d3e216c5b6825f012a218c412885915de218454b8a0d016e2b6403689fb085610c42a181551d8e258a05bc0111426164c2c689d90e56282a036ca0d01221b24024820b09a206dc4e382c503520044509869f10b62db412f809510b22bbc4308a9715b201b44fd837f13b2127423c40918022284c0d481b7138e1a7c4328739058a06cc0e78091062a36dc10a81f5016e26c2048c8b10092139c27481b30412055c3b281cf09c606dc4e382c503520044509869f10b62db412f88650e722164533814d02aa07d40538213012209ac4d842098d92012410584d1036e271c16281a90022284c34f885b16da097c04a8f51074e282a0e7c04909ce13a427186c9041613440db89c7058a06a40088a130d3e216c5b6825f012a219439c885915de35444588761022a307c0aa8963014e3b1c3c089fa8367012427384e90022284c0d481b7138e1a7c432873910b2299c1628d51116214dc18a8db7183e26c465882e7060d01260088a13035206dc4e3869f10b2299c4308a9710b6) (ReplayFast.packedGroup 6 0x67c0e185af037e0c9c0054047801e010c0038003181601cc2f481e7092a141c00886bf147a281c42c8aef090e3d145338861152e216c2f3843f03da049c0ed8333004228844648ad9137a02f40818571134a09dc6dc825b02e21d4201ac00f0006302c00886bf147a00d451c87cf013d01162f480630bcd010e00180430e06302a021c007203d00d600780110d7e1a7c51e4021800e17a415a800318161c0c0108003000e17a40f385e7181610fc24a81ed1ef20c042b3855f001616ec46c40218006001c2f481e7181600d424a8020806b000c4638c0a8043003c00180110d7e281c51e8c0b000e17a42f389a5137a09dc17c843f03da3de434f885915de22ec4b782af0ace157c46c81c70235001e00180110d7e0734003832c8017003c2a44007801e181c302800300221afc51e8c0b137a001c09d89d304fa002c4c58c851096022c72283770042216434f4021830a000c00886bf1816299c57782671e8a0b8c5038e111749002e007800300221afc2f88a3d034a04d2003c00300221afc4de8a211456001c007800300221afc51e858d1816301c2eb868113a609f481182e505ce2164577800b1a921a8c217801b8c7a0774429400b8006302c17180110d7e061413180351e56281a003c00f0006004435f8a3d145616344de87c1020a17c44648c0b00161a044e9827d2046001c42d886110b221940cb819516d62a5c5338aef0e7215442a7826903de02bc00d82ff06020034211835d140e02fc05e80208037000c605801b006b011c38186830466125200dc0110d7e281c19b8f471192281c56c81028017003c00180110d7e26f451e8c0b030a1f3c4e9800784fa29ac811400380e6000c003810101fe0fdc005801b098e00d42658a3a806b3b941ab401b8006002c00380ff09820684576400b800e03fc35d803515da1f04196400780e6001c59283f70015001e001807300361aec04983f7099a001c5118167201a1a8442d89a7119a134463089f900fa09c44ea401b87ee006c266400b9dca111c0f28777041a0af468b8231001500d607f84c300a1006e1fb805d0036281c268803501ea010c4fb4035964a148c47c803503d9006e1fb8079008a2c94292856d03ce419c2f7801b02d60af203cc3f700bb03fc028c101013228e2022c163008a31840b084ef06610116039816309a227dc1fb8b25006a05b4022856d0086281a022c1e720ce107c7c44043801e28f403989a5137a2c9413b85071c42042c1bb8042806b2c9400180351e2208a45734035801e302c5208fb1147a2324211864320420fd421d80351442133c2688cc11316141c34d885b10c62dac412853b031a33c447c81050be227dc6358bf9096205d40364035801e29047d88c0b059a0fd426784432042288467885f1001e28f403d8e4506820f445154023937e290451d8be113aa25c4049827d006a288c4d3804110b62db40118095015200c4130825f170226340b482bf03c61b8464c8051052d008e5208a3b17c22754049827d0046010634f8092804729044b88ec7193207ac62d834109a212847628a3b006a288c5f089d5012609f4466885910c6299c41280731bf60d6c19c80af018a279c2498f0908aa141c2988423004500d60498be113aa09f44d3869f10b62db402080951d7e00d2020c4fd18b500d604a80a916821b8423982a70abd00ce0e081ba803f000c048400f863e007c0848011001e05e2010c2db0439003e00f81090022003c0108040805701cc0cf8d5680431c142e68021010e1bf2007c01f021200ac08e89a1008a1c1436e82bf023a02b400790c88057297c015822b022e182453c811d006a178415e8231004201740198079088e111407440338bc2177c039801f0212199c1dd803280bb007c084803514be00ac115811714f2178415e82e30351008632b8020806b00ac00f8109008a1bec54082b50bba0082019c39f14b20f3419f402b81ee007e039805d00660aec00f85ed067600ac7ac8ea48057017415d801f0bda0cec1f681e9025a004428181890081007e019805d057600ac7ac8a5f083e00d428186bb003d00ae02e802b08fa11d4089847680570d7c1b1808114be00ac06e817b01ea148c1d1408181ba177c02e802b0102016478c80fb03ae132c3158cb901c5017606e803300e601742f085df057a083400d8a79011e0d7c1b1805f1f1218ac0c1811f156a191433686710cd611e40d186b103a6064a047c47d08ea047c23b405d806601cc02e80ab011e11f406d80d900e1023e1af808f00bd036e0f4817a815701cc0f4805d015600cc256817b00e20ec406cc6d71b0e326202ec05d023e048430c86e102f5017601980dd00e6017419d85e51eb211f202ec0dd0bda066c06c818900b903662f6819b00890176320832280570374015805d00e6127c484833b067217cc83384970926051c17780c5088e14c202ec0730056017402f80d906be0fb47d98c21193205ea06cc07307da429a02ec02b093e017423a808f949e01ca02ec033093e00ac04182d903ca01740398a710a05020e0f282bd00e61ddc538833d010500ae24f80dd0066023c2f085df19de01cc15e802b00be297c3e0860d040e00d406c80db00f611ec1c8839f1d4e038420340db893e0ce424984c106cd036624f84751a4a0ce475384970926036c06c80871a821aca015c0591eb2)))) (q (q (ReplayFast.packedGroup 6 0x1da03dcbfd014901d601581f1015900ae01586c9011201ec24e8023019e021427d8074810b01ec092802a80f7022407a8a230082218c4128b6510b22bbc42d8b6d16d627544d3802b00f61b140428a348153218c4128155020205440368542810b03ec0d98a0901263d1446683ad219e12ac0e3815b09a201dc06b8153084e01b420084050a9d01ee504809313aa23344d384630d92048403d80a912e226fc0aa80b902b6053c04240898112039e36180d2811305e4361802b0242034c0548089093a3b2c0e18478811300ac069807b01ce0222054c4ab02c211e466d80a902fd039e06e869f10b22bbc5338aff06c21b0450089b7216a120c5fe806b0dde060421780db80d218ea044c1210111034e0908071013e180c06986e08113022425581c706b1034e0088cda80f70484283813901fe05fc16c8cdb06ca052a015c07b0d92036c07389a701ea008c51d8109146a180c015409d8a0e143c24d83770ade168400d402b946a024c4f389d502aa33d44318825037e2164533885b16da28ec51188cd137e056c0158a2d044a040404e80a7814e062c132409d99ea216c5b580cf0a1e08743e981430bfe027426c80fd01a500ae31f808d1eba00aa084c6c501b5040626a8cb681fb03f409440e78d86036e03d84630d92048409d85070236045c07380db146a269c04988cd13aa03d40118a2313ce33d464481550b32216c4318b6b104a19840428ecf021e2b2a06dc07b024204ec08d811701ce036c0bc40e7824201c40f3809f034e180c0848f5e81b7037403d81210276141c23186c906c20d6436088bd13be286c2cc82ab10b6218c4328b6d104a1ce40ad810d010a0d0c76380a9012a05fc15f81cc810b14fc75480da80f7073c03d81211932021408089a7012627544f38a09175221645778c5f07ae28b2042c07b02420e74080807b839e01ec30186e119b6004404280e58d86024a042c01101ba1a7c42c8aef010a279c5048c5f145a18fc0e040858d8600460848045002101ee0bd8085146a1b1403d40858d8601ee0e8817f00f611f415881b480f707440bf8cdb05b20afc0e78b81197a01ec793807280f701ec23a80e701ca02540e6858b010a3fbc3458421023e01ca03dc07b1d4e06d423a41d181fe06d423e8475015201ea0e7ca3b011e040404f86df057e031c165847d012a01c40e6c36106b20a2456541c780e205841c58f5e838b3b642f641c39d4e06d20e0c46f0bcd06fe227850b0a8506de4b580ad074906d60088e47027105fe36f817f0dc1035e0d9853a81a71a7c4318b6511222094286850f0a160a0c4ea8a2312e226fc5168155163e034406b80b10766034c6a441b38a12143450441a78996319a0bfcb81013d057e172815e82db118400f413b827204ec76c90c281b713b40d3881481030edc249400f8102007c0074081836e037406d81b30d7e06d4040400f81ba06cc00782210005003e007817e825b12f40f2877702da04b47c441bd89ca138416781a70f79065e69185710ade065c1164113822601ca0ddc1bb0bcd06d613781b4801f1b0400741bb8212017a080c6c30241011608084cb008900260048052836f150406d80dd04de000c0dac24f1165016e1278b810e2a016a0d9c541011d06c607f80730226004202dc2df00b500be16f802e80130ca42e3824f045e07cc3248008835b35b471241ab8b460c842af41a981c204e420881fc824f049c3b5807281e316ec07880ff00e609242af8107083604ea078c5bb0272038409a811d04920fec5b3805f086a092c07841a599aa1b7408e8cda834716a43a141a1813e09420cdc5bb0541064e09a8192832b114c29d4193823a017a0c4c71505ae062467b86e30c92105a08bc11b022e00320c6c6dd0db6047458c41898e2a05f20b0c4ab16b9001e0b080730722001a0c1c153029a0c1a0bac17502f7024c0bcc6c1013105d600f81738d8a0262043c0f9093a336c249808703a1012607c849d19b6012430881d082d718c457a41679342007c010845c827b166409e4029805206f202cc05913e9058e25d84fe82c312ec1fe414789760fe2008c4cd002104ee263801082731324008413589ee0042096c4c30021049e260801081ff03fc008410182020042090c4f10021047e1f58010823b13d4008411b8a4a004208bc5210021044e1fb801082130fbc00840e381c6080a077c0ef160d041e2dd82108027004c11a4015802a05ca004c5b50011005e00b82a28207134c54440bf913a02fa03fc07f011d03e627c80f881fb0eb40ef40fb82ce024a046c021011903de52e809881eb421404940e99bda024a071c875017d03862678010801f003c17b40dd801e0f2a06dc00f065d036600780fc80cb003c032408d801e0232063c00f020d03160078988817f003c46240ab801e274204fc00f0e3902660078a308123003c4dd408f801e28da040c00f147901f600789e280f7003c25b4079801e12e2031c00f1345017600785d280a3003c5144047801e1752021c00f148500d66e389b318a626d2010c0c70005002e2cc8ff6800f0d6c19f400380060f840ff40038006302c00386410659001e007800300221afc51e80070042288403985e7067a002c2c5858d0b0228aa005c0350086000c605800700e617a40f384950bce10fc0f6813906020cf400886bf008e28ac2c08f6f055e) (q (ReplayFast.packedGroup 6 0x9641098f908073219439c8861152e216c5b68b6b000e008c4fc8a23146a27544668047145a16342fa80dd06b22cac330805502de00c43d089bf0c6608e460a81f50c6210b401f403190b62c147028863104a21845a38b6d165600c40bb804b02ae02847ea8d510ff21d0401c4047800e008c4fc8a2310b62c147028863104a21845a38b6d13aa233402189bf04fa011c1ac8b2b02b6012c0ab87f90e8201342cd803102ee02847ea8d510073119401c404d90c62d9442d8b6d160a2334026805993ce0a041d48970809b21843f4885b160a16641a88a8920de14d477e4047804627544df827d000e27e4511885b160a3814432873910b22bbc5338b6d119a2824095851108e22cac0ad8115028607d40af8cb11f220c4c0c8853705e500d6431882510b62c1426981030329008e80a802300ba001c584803510b621644318865160a2bfc53388250e721b047c788bd143603dc85a89b7144a3814377804d00d618d4820816f00b1008e1b08fe1008e0174021802300d20aac6e38295075226aa034c0230d92216c42c886316d62c145b68aff14ce20947c786c1117a03dc85a89b70dde18b44cf8e0502b62d3405d8287030a277c09b8d0f1309008e2b481c910b22bfc5338aef0d82280407b90b5136e120c377842f004501761b0805d000e2c2428c85170dce1bac7f0806f10b621644328b0514ce1ce436088bd01ee26dc512804d1fe60894702806900b3060c3d0805880df314c03e405d9fc2156c2838043000e1b2406e80470d3e216c42c8b6b160a299c03b86c1133e42d44db8269017602bc4ef83a901b101562fa806e808f001c5844043811e027c021807b1475010e4e78055079e175c51d80070d92037402380430d3a216c5b58ae310ca1ce4431882510b22bfc5b689f3143a289c4d086a300ba11fc0428f8f0c6e1bbc10284b105d2322c0b782870f1e04dc0cc408599fe2db45828b6b0a2e12c405d810d1916050c14387e1044e31b202ec9f30d3a216457f8861152e02b45018637108a0172023ca3b0c5a0f3c04f86c3008d017634e8863104a2164577885b16da2c145b580ad14062fd47c78e05191601b402e4055813e28ec03d8054810718242f485e711b2405c74e405580aa273a03fc11301c1011e1568047026a08aa03bc0bf113101760c1854280ab01544418b591b8e26e202ac00713e628741e785d714761b2402a811100ee216c42c8b6b160a299c4d088c121460a9437780af0176141c6e089e080ab020c00389f300ee219439c8863104a216453388610fd2216c3168a1d11820f3c2b485d714761b24851807f010a061410d858900ba0ddc4f08b731b8a015422880db199e14647c78286810b26e451d8291134101565b5805481070f3c2b485d7015a280c4dc807f1b8e388442c842f14ce008a03ecdc7136901ee361807480ef01fc34f407599aa069409a8b4080e3001c4f9406f8cc20452031c4df211501761cc858880b30c4c7fa831080af109c2148e2080a31da40fa82e5018101261a984da808f297c0dd402381d636e406d4007808e008c00385cb011d011e003804704a208f404f4047808e008c0738092808f008c049809900fa001c128809f008e015c011805100c601240554057800e094404f8613033501260628597192a0242011c049004607c44e7404980460374003804900ba07c406f860906d2019474e816902ce1a7442d8b6d00ae016403984d1067a098404380951d2a12ac0db4049800e008c0b380dd00ba01bc328804880df0ab464c805880bb01ec011404983e2059c02c804900ba141202cc60901650126304801f193213e40f2805910e212f41b181468057341411d40238046020c4ea4023800e00ac3098d1100e201bc015804901ba001c364807500ee218442c8863152e299c5b28825010623344f38a2d0046164c0aa81bf010a26fc1128089012e0b9c05a87dc812f01a412081968113025c05880d0810b1b1403840838d8601c203bc6130d3a162c15040758d3e216457780750d86279c62f8a0880eb1b0c516407180de001c015861301ba0484059406f8b92034c1ac40498056011e00385a30c260a82015c1a1000f01dc0158075008e1274003807100921bc4418400781f20e54003801e808f011c01581f11439011e01581f1139e01d401581f1003e011c23084a100e20e2c1e48c9909f61b5c0f28083038a131406a8072808f00ac0f880dd008e01d40b380850bae2784063869d10b62dac571801f0dca1a74431882516ca21645338861152e216c5b68b6b137201bc4b58a27044a06fc0808c8b014e143c08c809c808f01d401581f1010a19440398a93073e0f0c6ab8047033a125417784a11a590216015807b83e205b203ac07500ef00ac0f8808e80eb00ac0f88a0301ba1a7c42c8aef0056007c03a848306ee059c03d8f2b015e218c412885b16da0eb40f888c1143a273c362815b145e01c40428043144e146c054896b0956071c1c581d5190e134464c86d7130e05a403b853b03ca00f40a4844b071203cc0e583de810b183c3288f6f1806067a03dc02b03e2023c01581f1139e00ac0f88a1d00ea037401581f1018e1a7442d8b6d15ca007c362816714061a7442d8b6d02b6218c412885915de299c5b581f1003e1b247a2808513c23b44717837d02860a1c4dc815f02ba01ea042c15309b2) (ReplayFast.packedGroup 6 0x1438a824f027e001c30985bb035e3e6c006800900160052006c0010e2a184c0d6400b800a001c2dd861300023e6c38a824f1ada085c0138397034638940178010800f00140008be100020014003805b00c20002003c00b000a04fc00083050d92001c00680150be22e040828017146a024c46689a7144627e44b88a2d051e02842c6906910b62dac5b681650cc206f412f4017800a04fc0058007001a005430d8001049e171c38a8b8316321b0c0c986de802b000412785c70e2a2e0c58c80530ad61b8c111823101910036000824f0b8e1c545c18292800f002c002813f000e024c4d389e713f203b44b8846d1459001e000800d0d8605d40ac800b03c2003c350885b16d600040028715031a17c43608006801b00141108000801700040028be1000a16bc000824f0e2a002c012839917062c6400883970d2a032c22b800c80232ed454880d88017000400280150002002c019807900221b0c1ce40118016004200ac05b0311004e0c6861b1702064c5e140118b5e022c0408117073e036478581a88017000438a863f0c0605f2002c005003e118400280010e12033449490d7092a14f2002ca3b07821b0c002400794362fe44ef4005800a000409a811d14be017c0f2812c800b000416b81b1170d0006000801f000a005c04780058002007c0028021000e1b144e64007800a002c0008cfb0606048c26882bf0c26008400d816701ba007c00381630d3e0ffc42d8859027e2db45778011165639a400e86c504ba02dc50089851e8a0e1c00a4005939e00040b380dd0d3e216c5b6800b160a007c03884d308ce0d0400d8ae508c23a740b4825d0582182403285d70076026c4318825076a2cac42c8a6710c22a5c37289b9144e08940028d23051611341ba8012800b0064002853f0a7610ac0c1401d8d8a289200dc00b0002013c000801f01ba1a7c42d8b0500e2134c233834108c2002c00086090ca200ac74e400b8016023c000801f0016005e01081728017000400386c9001603740108017139e007c0b38021143a1a7c4318825076a216c58284d31cd237e40318b6d16d6216403b85d7009202ec077815b022a050c3b487f7003611fc06189b914ce0514134401b8d3e216c582804909a6218c41280ad140600d402b853a802f00844f9400b8002059c00f8007002e037434f885914ce216c5828011165e1b1400589cd136e286c50082250039005e362813f145d002e36284d3117a273450d8a010016327c0858e690d3e14240518353069609b44318e211aa22094160882f02ae015c20140118d8a27c2000c01101ca003c000801b0022010c003802313aa27e44df89a70d3e134c42d8b0516da119c1a08e9d1d7205a42dc85bb0636020c15f801680471b0c008401b8022000400386c901ca003c2eb86c3119a27544fc8a23134e010401d84d301f6216c051809b01de345413682c106a60a1c63540178ce62b72008c0430002180c00880010086180c022801b002e3f6c5a9401799b60af40f280170dc1006e301804500fd0066218801a802304740084017826a017a002c4e1026500060bd8001000a1b0c51a40058d8a00060008043146a42d44db89cd1b8e216c5b68005002e28944cf80372082261200bc9b70c2601cc4cf80370355000600b800500861b044ea89bf04fa371c42d8b6d0032269c595803108fe28b44df8dc710b2299c13e822510c22a5c42d8b6d119a008c01b898d0b2a08fc82082c919520b9c318821d04020934129876d19120004061403780ea184c07885bb024e00dc3708135023a041a01bc2bf0dae0c6c0da8e2a804728b44df8507004626342ca823f195204bc21881b8806328b44df8dc710b2299c13e8aef10c22a5c3098a0900622fd44f385b9046d00c651689bf0a0e008c4c6818f0b2a08fc24085748047184c078401993aa26fc6e3885b16da09f402180050c263ac464d81690682269c18d82bf0dc213440854017800e40e2002c17b004627542e88863104a216c5b58007004627e45118a3513aa233402180391f1e03744d38005145a16342fa866102de050c3d08017006200644b889bf131a219439c8861152e18cc11c8c15043a18c40b58cff1a46279c1bb83850b8e129401e801302620f7200cc86316ca216c5b68b05014204f4140401793f2216c5b588cd10c620947c7858d0bea198442c8aef10c22a5c5b68b0514122fd40c3806d0a86053407189be800b008c4d380dd000e27e44ea8863104a00e47c78b6510b62db45828a23119a010c00280170b32166c02c401793f2288c42d8b051c0a23345b6815b02861cfc0b787a110ca1ce443087e9006226344df801712e200dc01289e701da2a247ec813d077e096429c8b1a802f218c5b2885b16da05540448cab04da41ba002c5690046269c06e800713f22754431882500723e3c42c8aef10b62db45828b6b144623345048e051c42056c08a87df002e16644df812b007e00140b88019071a354402b82bf0a7613442328db30aa900fe42d8b6d02b6216406e8aef14ce0dd4052401793f2288c42d8b051c0a218c4128f8f119a2db4504815b022a1f7c71083c70ad221645778b6b137e04ac63f8017000a05c400c8fd5158231ac232838d00ce091200bca09017a233442d8b6d02b6050c08a88650e7221645778a67160a27e40528017070605047ea821d00a2))) (q (ReplayFast.packedGroup 2 0x2a6c5b58b6d06a600b42a8400998360002003c001000a001c30985bb1f361c54127800d17060dea003c01300020014003800900522822004c005000200a4002801300220e740008715000e2f84010808d0c0627e44d38a23145a134c0d983d5191a00244f340138d860046002800b80021c5400940078002) (q (ReplayFast.packedGroup 1 0x1600080050e2a001c3098008800f00140008be1000a002c0028001005200040078007060a1b243618a23119a269c4c680e913f23c140bb84d310b6) (ReplayFast.packedGroup 0 0xc0038005000200a40474007800a00040038221011d001e002809302f2)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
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
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2715 := (m.upC 52 0 [54, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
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
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h44 h48 h56 h58 h59 h61 h64 h89 h93
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u25 := (R u89 Z1216 89)
  have u29 := (R u93 Z1428 93)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u122 := (R u121 (R u89 Z2934 89) 121)
  have u123 := (R u121 (R u89 Z2938 89) 121)
  have u125 := (R u121 (R u89 Z2941 89) 121)
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u90 := (R u121 (R u93 (R u89 Z1249 89) 93) 121)
  have u91 := (R u121 (R u93 (R u89 Z1255 89) 93) 121)
  have u81 := (R u121 (R u93 (R u89 Z1260 89) 93) 121)
  have u73 := (R u121 (R u93 (R u89 Z1261 89) 93) 121)
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3712,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u70 Z1093 70),Z4127,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u6 Z1918 6),Z2780⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3881,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1384,Z2188,Z2899⟩,⟨⟨(R u93 Z622 93),Z3968,(R u93 Z622 93),(R u93 Z622 93)⟩,(R u93 Z1576 93),(R Z2378 u112 112),(R Z3262 u123 123)⟩,⟨⟨(R (R Z895 u81 81) u90 90),Z4041,(R (R Z895 u81 81) u90 90),(R (R Z895 u81 81) u90 90)⟩,Z1754,(R (R Z2641 u113 113) u123 123),Z3470⟩⟩,⟨⟨⟨Z88,Z3759,Z88,Z88⟩,⟨(R u71 Z1142 71),Z4151,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1952,Z2800⟩,⟨⟨Z437,Z3913,Z437,Z437⟩,(R (R Z1422 u90 90) u91 91),Z2253,(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨⟨(R u70 Z677 70),(R Z3984 u90 90),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1628,Z2419,Z3317⟩,⟨⟨(R (R Z948 u81 81) u91 91),(R (R Z4059 u56 56) u90 90),(R (R Z948 u81 81) u91 91),(R (R Z948 u81 81) u91 91)⟩,Z1789,(R Z2673 u56 56),Z3550⟩⟩,⟨⟨⟨Z189,Z3799,Z189,Z189⟩,⟨Z1193,Z4167,Z1193,Z1193⟩,(R u71 Z2000 71),Z2834⟩,⟨⟨Z495,(R Z3931 u56 56),Z495,Z495⟩,Z1492,Z2306,(R u61 (R u57 Z3116 57) 61)⟩,⟨⟨(R u71 Z729 71),Z4004,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1693,(R (R u48 Z2459 48) u64 64),Z3353⟩,⟨⟨Z985,Z4090,Z985,Z985⟩,Z1828,Z2689,Z3610⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3862,(R u7 Z285 7),(R u7 Z285 7)⟩,(R (R Z1293 u25 25) u58 58),(R Z2063 u112 112),Z2854⟩,⟨⟨Z566,(R Z3948 u90 90),Z566,Z566⟩,(R Z1533 u90 90),(R u48 Z2340 48),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R Z789 u112 112),Z4022,(R Z789 u112 112),(R Z789 u112 112)⟩,Z1725,(R (R Z2589 u113 113) u122 122),Z3412⟩,⟨⟨(R u93 Z1032 93),(R Z4109 u56 56),(R u93 Z1032 93),(R u93 Z1032 93)⟩,Z1851,Z2730,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3718,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u70 Z1100 70),Z4131,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u6 Z1924 6),Z2784⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3898,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1388,(R (R (R Z2194 u41 41) u44 44) u59 59),Z2904⟩,⟨⟨(R u6 Z648 6),(R Z3972 u56 56),(R u6 Z648 6),(R u6 Z648 6)⟩,Z1590,(R u48 Z2383 48),Z3294⟩,⟨⟨Z902,Z4045,Z902,Z902⟩,Z1763,(R (R Z2646 u113 113) u123 123),Z3483⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3775,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1150 71),Z4155,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u7 Z1967 7),Z2804⟩,⟨⟨Z460,Z3917,Z460,Z460⟩,(R u93 (R u89 Z1455 89) 93),Z2263,Z3096⟩,⟨⟨(R u7 Z691 7),Z3990,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1635,Z2424,Z3321⟩,⟨⟨Z957,(R Z4064 u91 91),Z957,Z957⟩,Z1797,Z2677,Z3568⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3816,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1200,Z2005,Z2838⟩,⟨⟨(R (R Z524 u73 73) u91 91),Z3935,(R (R Z524 u73 73) u91 91),(R (R Z524 u73 73) u91 91)⟩,Z1499,(R (R Z2325 u105 105) u125 125),Z3158⟩,⟨⟨Z739,(R Z4008 u56 56),Z739,Z739⟩,Z1699,Z2554,Z3373⟩,⟨⟨Z993,Z4095,Z993,Z993⟩,Z1834,Z2693,Z3615⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3866,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R (R Z1345 u25 25) u59 59),(R (R (R Z2140 u41 41) u44 44) u58 58),Z2858⟩,⟨⟨Z572,Z3954,Z572,Z572⟩,Z1541,(R u48 Z2345 48),(R u61 Z3226 61)⟩,⟨⟨Z845,Z4027,Z845,Z845⟩,Z1733,Z2594,Z3422⟩,⟨⟨(R (R Z1053 u69 69) u81 81),Z4113,(R (R Z1053 u69 69) u81 81),(R (R Z1053 u69 69) u81 81)⟩,Z1879,(R (R Z2748 u113 113) u125 125),Z3656⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3724,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1110,(R Z4136 u56 56),Z1110,Z1110⟩,(R u70 Z1940 70),Z2788⟩,⟨⟨(R u1 Z370 1),Z3903,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1392,Z2214,Z2908⟩,⟨⟨(R u70 Z661 70),Z3976,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1610 u64 64),(R u48 Z2387 48),Z3301⟩,⟨⟨Z909,(R Z4050 u90 90),Z909,Z909⟩,Z1774,Z2651,Z3508⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3782,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1156 71),Z4159,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u7 Z1978 7),Z2818⟩,⟨⟨Z477,Z3921,Z477,Z477⟩,(R u93 (R u89 Z1460 89) 93),(R Z2270 u112 112),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u7 Z706 7),Z3994,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1639,(R Z2432 u112 112),Z3331⟩,⟨⟨Z975,(R Z4068 u91 91),Z975,Z975⟩,Z1803,Z2681,Z3574⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3824,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1210,(R u48 Z2022 48),Z2843⟩,⟨⟨(R Z550 u44 44),Z3940,(R Z550 u44 44),(R Z550 u44 44)⟩,(R Z1506 u29 29),Z2329,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u48 Z752 48),Z4012,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1707,(R (R Z2563 u49 49) u58 58),Z3380⟩,⟨⟨Z999,Z4099,Z999,Z999⟩,Z1839,Z2697,Z3620⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3873,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1376,Z2156,Z2889⟩,⟨⟨Z577,Z3958,Z577,Z577⟩,Z1553,Z2361,Z3245⟩,⟨⟨Z854,Z4031,Z854,Z854⟩,Z1743,(R (R Z2616 u49 49) u59 59),Z3432⟩,⟨⟨(R u6 Z1071 6),Z4118,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1889,Z2753,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3752,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u7 Z1127 7),Z4147,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u70 Z1947 70),Z2793⟩,⟨⟨Z428,(R Z3907 u90 90),Z428,Z428⟩,Z1418,(R Z2221 u123 123),Z3052⟩,⟨⟨(R u70 Z670 70),Z3980,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1618,(R u48 Z2392 48),(R Z3313 u112 112)⟩,⟨⟨Z919,(R Z4054 u90 90),Z919,Z919⟩,Z1780,Z2661,Z3515⟩⟩,⟨⟨⟨Z163,Z3787,Z163,Z163⟩,⟨(R Z1186 u56 56),(R Z4163 u56 56),(R Z1186 u56 56),(R Z1186 u56 56)⟩,(R u71 Z1993 71),(R Z2828 u56 56)⟩,⟨⟨Z484,Z3927,Z484,Z484⟩,(R u93 Z1468 93),(R Z2275 u112 112),(R Z3104 u122 122)⟩,⟨⟨(R u71 Z721 71),Z3998,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u65 Z1670 65),(R u48 Z2450 48),Z3339⟩,⟨⟨Z980,(R (R Z4073 u56 56) u91 91),Z980,Z980⟩,(R Z1820 u44 44),Z2685,Z3579⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3858,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1286,Z2049,Z2847⟩,⟨⟨Z554,Z3944,Z554,Z554⟩,(R u93 Z1516 93),(R u48 Z2333 48),Z3204⟩,⟨⟨Z768,(R Z4016 u90 90),Z768,Z768⟩,Z1720,Z2579,Z3386⟩,⟨⟨Z1003,Z4104,Z1003,Z1003⟩,Z1847,(R u61 Z2702 61),Z3632⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3877,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1380,(R (R Z2166 u105 105) u122 122),Z2893⟩,⟨⟨(R (R Z604 u5 5) u29 29),Z3962,(R (R Z604 u5 5) u29 29),(R (R Z604 u5 5) u29 29)⟩,(R u93 Z1564 93),Z2372,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z863,Z4036,Z863,Z863⟩,Z1748,(R (R Z2620 u49 49) u59 59),Z3439⟩,⟨⟨(R u6 Z1077 6),Z4122,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1900 u69 69),Z2770,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3713,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u70 Z1095 70),(R Z4128 u56 56),(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u6 Z1920 6),Z2781⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3883,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1385,(R (R (R Z2191 u41 41) u44 44) u59 59),Z2900⟩,⟨⟨(R (R Z628 u69 69) u73 73),Z3969,(R (R Z628 u69 69) u73 73),(R (R Z628 u69 69) u73 73)⟩,(R Z1585 u91 91),(R Z2379 u112 112),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R (R Z896 u81 81) u90 90),Z4042,(R (R Z896 u81 81) u90 90),(R (R Z896 u81 81) u90 90)⟩,Z1757,(R (R Z2642 u113 113) u123 123),Z3471⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3760,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1144 71),Z4152,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1958,Z2801⟩,⟨⟨Z440,Z3914,Z440,Z440⟩,(R (R Z1423 u90 90) u91 91),Z2257,(R (R (R Z3077 u44 44) u59 59) u64 64)⟩,⟨⟨(R u70 Z679 70),(R Z3985 u91 91),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1631,Z2420,Z3318⟩,⟨⟨(R (R Z950 u81 81) u91 91),(R Z4060 u90 90),(R (R Z950 u81 81) u91 91),(R (R Z950 u81 81) u91 91)⟩,Z1794,Z2674,Z3563⟩⟩,⟨⟨⟨Z190,Z3803,Z190,Z190⟩,Z1194,(R u71 Z2002 71),Z2835⟩,⟨⟨Z496,(R Z3932 u56 56),Z496,Z496⟩,Z1493,Z2311,(R u61 (R u57 Z3117 57) 61)⟩,⟨⟨(R u71 Z730 71),Z4005,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1695,(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3357⟩,⟨⟨Z986,Z4091,Z986,Z986⟩,Z1830,Z2690,Z3611⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3863,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1339,Z2117,Z2855⟩,⟨⟨Z567,(R Z3949 u91 91),Z567,Z567⟩,Z1534,(R u48 Z2341 48),(R Z3210 u122 122)⟩,⟨⟨(R Z791 u112 112),Z4023,(R Z791 u112 112),(R Z791 u112 112)⟩,Z1727,(R Z2590 u113 113),Z3413⟩,⟨⟨Z1034,Z4110,Z1034,Z1034⟩,Z1852,Z2736,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3719,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u70 Z1102 70),Z4133,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u6 Z1925 6),Z2785⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3900,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1389,(R (R Z2195 u44 44) u59 59),Z2905⟩,⟨⟨(R u6 Z650 6),Z3973,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1595,(R u48 Z2384 48),Z3295⟩,⟨⟨Z903,Z4046,Z903,Z903⟩,Z1768,Z2647,Z3496⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3776,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1152 71),Z4156,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u7 Z1968 7),Z2805⟩,⟨⟨(R (R Z468 u73 73) u90 90),Z3918,(R (R Z468 u73 73) u90 90),(R (R Z468 u73 73) u90 90)⟩,(R u93 Z1456 93),Z2264,Z3097⟩,⟨⟨(R u7 Z694 7),Z3991,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1636,Z2425,Z3325⟩,⟨⟨Z958,(R Z4065 u91 91),Z958,Z958⟩,Z1798,Z2678,Z3569⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3817,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1202,Z2011,Z2839⟩,⟨⟨(R Z525 u91 91),Z3936,(R Z525 u91 91),(R Z525 u91 91)⟩,Z1500,(R Z2326 u125 125),(R u61 Z3166 61)⟩,⟨⟨(R u48 Z746 48),Z4009,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1701,Z2557,Z3375⟩,⟨⟨Z995,Z4096,Z995,Z995⟩,Z1835,Z2694,Z3616⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3867,(R u71 Z301 71),(R u71 Z301 71)⟩,(R (R Z1346 u25 25) u59 59),(R (R (R Z2141 u41 41) u44 44) u58 58),Z2886⟩,⟨⟨Z574,Z3955,Z574,Z574⟩,Z1543,Z2346,(R u61 Z3227 61)⟩,⟨⟨Z847,(R Z4028 u56 56),Z847,Z847⟩,Z1736,Z2604,Z3424⟩,⟨⟨Z1057,Z4114,Z1057,Z1057⟩,Z1883,(R Z2750 u125 125),Z3658⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3735,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u7 Z1116 7),Z4137,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u70 Z1941 70),Z2790⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3904,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,Z1393,(R (R Z2217 u105 105) u123 123),Z2909⟩,⟨⟨(R u70 Z664 70),Z3977,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1612 u64 64),(R u48 Z2388 48),Z3303⟩,⟨⟨Z911,(R Z4051 u90 90),Z911,Z911⟩,Z1775,Z2655,Z3509⟩⟩,⟨⟨⟨Z141,Z3783,Z141,Z141⟩,⟨Z1158,Z4160,Z1158,Z1158⟩,Z1979,Z2819⟩,⟨⟨Z478,Z3922,Z478,Z478⟩,(R u93 Z1462 93),(R Z2271 u112 112),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u71 Z714 71),Z3995,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1640,(R Z2433 u112 112),Z3333⟩,⟨⟨Z976,(R Z4070 u91 91),Z976,Z976⟩,Z1806,Z2682,Z3575⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3825,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1212,(R Z2034 u56 56),Z2844⟩,⟨⟨(R Z551 u44 44),Z3941,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u93 Z1509 93),(R u48 Z2330 48),Z3198⟩,⟨⟨(R u48 Z755 48),Z4013,(R u48 Z755 48),(R u48 Z755 48)⟩,Z1710,(R (R Z2565 u49 49) u58 58),Z3382⟩,⟨⟨Z1000,Z4100,Z1000,Z1000⟩,Z1840,Z2698,Z3623⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3874,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1377,Z2161,Z2890⟩,⟨⟨Z578,Z3959,Z578,Z578⟩,(R Z1558 u29 29),Z2362,Z3246⟩,⟨⟨Z856,(R Z4032 u90 90),Z856,Z856⟩,Z1744,(R Z2617 u49 49),Z3433⟩,⟨⟨(R u6 Z1073 6),(R Z4119 u56 56),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1890,Z2758,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3754,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u7 Z1129 7),Z4148,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u70 Z1949 70),Z2794⟩,⟨⟨Z431,(R Z3908 u90 90),Z431,Z431⟩,Z1419,(R (R Z2222 u105 105) u123 123),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u70 Z673 70),Z3981,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1620,Z2393,(R Z3314 u112 112)⟩,⟨⟨Z921,(R Z4056 u90 90),Z921,Z921⟩,Z1783,Z2662,Z3545⟩⟩,⟨⟨⟨Z164,Z3789,Z164,Z164⟩,⟨(R Z1187 u56 56),(R Z4164 u56 56),(R Z1187 u56 56),(R Z1187 u56 56)⟩,(R u71 Z1994 71),(R Z2829 u56 56)⟩,⟨⟨Z487,Z3928,Z487,Z487⟩,(R u93 (R u89 Z1471 89) 93),Z2276,(R u61 (R u57 Z3106 57) 61)⟩,⟨⟨(R u71 Z723 71),Z4001,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u65 Z1673 65),(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3341⟩,⟨⟨Z981,(R Z4074 u91 91),Z981,Z981⟩,(R Z1823 u44 44),Z2686,Z3598⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3859,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1290 u25 25),(R Z2059 u112 112),Z2849⟩,⟨⟨Z556,Z3945,Z556,Z556⟩,(R u93 Z1517 93),Z2334,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z771,(R Z4017 u91 91),Z771,Z771⟩,Z1721,Z2583,Z3388⟩,⟨⟨Z1004,Z4106,Z1004,Z1004⟩,Z1848,(R u61 Z2715 61),Z3635⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3878,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1381,(R (R Z2167 u105 105) u122 122),Z2894⟩,⟨⟨(R u93 Z609 93),Z3965,(R u93 Z609 93),(R u93 Z609 93)⟩,Z1569,Z2374,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z868,Z4037,Z868,Z868⟩,Z1749,Z2626,Z3441⟩,⟨⟨(R u70 Z1086 70),Z4123,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1901 u69 69),Z2771,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3715,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u70 Z1097 70),Z4129,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u6 Z1921 6),Z2782⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3896,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1386,(R (R Z2192 u41 41) u44 44),Z2902⟩,⟨⟨Z633,Z3970,Z633,Z633⟩,Z1587,(R Z2381 u112 112),Z3291⟩,⟨⟨Z898,Z4043,Z898,Z898⟩,Z1758,(R Z2643 u113 113),Z3472⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3762,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1146 71),Z4153,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u7 Z1962 7),Z2802⟩,⟨⟨Z442,Z3915,Z442,Z442⟩,(R (R Z1424 u90 90) u91 91),Z2258,(R (R (R Z3078 u44 44) u58 58) u64 64)⟩,⟨⟨Z682,(R Z3986 u91 91),Z682,Z682⟩,Z1633,Z2421,Z3319⟩,⟨⟨Z951,(R Z4061 u90 90),Z951,Z951⟩,Z1795,Z2675,Z3564⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3810,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1196,(R u71 Z2003 71),Z2836⟩,⟨⟨Z507,Z3933,Z507,Z507⟩,Z1494,Z2317,(R u61 (R u57 Z3122 57) 61)⟩,⟨⟨(R u71 Z732 71),Z4006,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1696,(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3359⟩,⟨⟨Z987,Z4092,Z987,Z987⟩,Z1832,Z2691,Z3613⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3864,(R u7 Z287 7),(R u7 Z287 7)⟩,(R Z1343 u25 25),Z2135,Z2856⟩,⟨⟨Z568,(R Z3950 u91 91),Z568,Z568⟩,Z1539,(R u48 Z2342 48),Z3211⟩,⟨⟨(R u1 Z795 1),Z4025,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1730,(R (R Z2591 u113 113) u122 122),Z3415⟩,⟨⟨(R u93 Z1039 93),Z4111,(R u93 Z1039 93),(R u93 Z1039 93)⟩,Z1858,Z2742,Z3652⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),Z3721,(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81)⟩,⟨(R u70 Z1103 70),Z4134,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u70 Z1935 70),Z2786⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3901,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1390,(R (R Z2196 u41 41) u59 59),Z2906⟩,⟨⟨(R u6 Z651 6),Z3974,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1601,(R u48 Z2385 48),Z3297⟩,⟨⟨Z905,Z4047,Z905,Z905⟩,Z1769,Z2649,Z3498⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3778,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1153 71),Z4157,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u7 Z1976 7),Z2806⟩,⟨⟨(R (R Z472 u73 73) u90 90),Z3919,(R (R Z472 u73 73) u90 90),(R (R Z472 u73 73) u90 90)⟩,(R u93 Z1457 93),Z2265,Z3098⟩,⟨⟨(R u7 Z703 7),Z3992,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1637,Z2427,Z3327⟩,⟨⟨Z963,(R Z4066 u91 91),Z963,Z963⟩,Z1799,Z2679,Z3570⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3820,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1204,(R u48 Z2013 48),Z2840⟩,⟨⟨(R (R Z526 u73 73) u91 91),Z3937,(R (R Z526 u73 73) u91 91),(R (R Z526 u73 73) u91 91)⟩,(R Z1502 u29 29),(R (R Z2327 u105 105) u125 125),(R u61 Z3167 61)⟩,⟨⟨(R u48 Z749 48),Z4010,(R u48 Z749 48),(R u48 Z749 48)⟩,Z1704,Z2560,Z3376⟩,⟨⟨Z997,Z4097,Z997,Z997⟩,Z1836,Z2695,Z3618⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3868,(R u71 Z302 71),(R u71 Z302 71)⟩,(R Z1347 u59 59),(R (R Z2143 u44 44) u58 58),Z2887⟩,⟨⟨Z575,Z3956,Z575,Z575⟩,Z1544,Z2354,Z3231⟩,⟨⟨Z849,Z4029,Z849,Z849⟩,Z1741,Z2613,Z3425⟩,⟨⟨(R u6 Z1067 6),Z4116,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1884,(R (R Z2751 u113 113) u125 125),Z3660⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3746,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u7 Z1118 7),Z4138,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u70 Z1944 70),Z2791⟩,⟨⟨Z421,Z3905,Z421,Z421⟩,Z1394,(R (R Z2219 u105 105) u123 123),Z2910⟩,⟨⟨(R u70 Z667 70),Z3978,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1613 u64 64),(R u48 Z2389 48),Z3305⟩,⟨⟨Z913,(R Z4052 u90 90),Z913,Z913⟩,Z1777,Z2656,Z3510⟩⟩,⟨⟨⟨Z161,Z3784,Z161,Z161⟩,⟨Z1163,Z4161,Z1163,Z1163⟩,(R u71 Z1988 71),Z2823⟩,⟨⟨Z480,Z3925,Z480,Z480⟩,(R u93 (R u89 Z1465 89) 93),(R Z2272 u112 112),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u71 Z717 71),Z3996,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u1 Z1644 1),(R u48 Z2437 48),Z3335⟩,⟨⟨Z977,(R Z4071 u91 91),Z977,Z977⟩,Z1811,Z2683,Z3577⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3830,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1213,Z2038,Z2845⟩,⟨⟨(R Z552 u44 44),Z3942,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u93 Z1510 93),(R u48 Z2331 48),Z3199⟩,⟨⟨(R u48 Z758 48),Z4014,(R u48 Z758 48),(R u48 Z758 48)⟩,Z1715,(R (R Z2566 u49 49) u58 58),Z3384⟩,⟨⟨Z1001,Z4101,Z1001,Z1001⟩,Z1841,Z2699,Z3627⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3875,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1378,(R (R Z2164 u105 105) u122 122),Z2891⟩,⟨⟨Z579,Z3960,Z579,Z579⟩,(R u93 Z1562 93),Z2363,Z3247⟩,⟨⟨Z858,(R Z4033 u91 91),Z858,Z858⟩,Z1745,(R (R Z2618 u49 49) u59 59),Z3434⟩,⟨⟨(R u6 Z1074 6),Z4120,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1892,Z2759,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3756,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u7 Z1130 7),(R Z4149 u56 56),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u70 Z1950 70),Z2796⟩,⟨⟨Z433,(R Z3909 u91 91),Z433,Z433⟩,Z1420,Z2251,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨(R u70 Z674 70),Z3982,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1622,Z2401,(R Z3315 u112 112)⟩,⟨⟨Z931,(R Z4057 u90 90),Z931,Z931⟩,Z1784,Z2663,Z3546⟩⟩,⟨⟨⟨Z187,Z3791,Z187,Z187⟩,⟨Z1190,Z4165,Z1190,Z1190⟩,(R u71 Z1997 71),(R Z2830 u56 56)⟩,⟨⟨Z490,Z3929,Z490,Z490⟩,(R (R u93 Z1478 93) u125 125),(R Z2298 u41 41),(R u61 (R u57 Z3110 57) 61)⟩,⟨⟨(R u71 Z726 71),Z4002,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u65 Z1679 65),(R u48 (R Z2457 u44 44) 48),Z3351⟩,⟨⟨Z982,(R Z4075 u91 91),Z982,Z982⟩,(R Z1824 u44 44),Z2687,Z3602⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3860,(R u70 Z279 70),(R u70 Z279 70)⟩,(R (R Z1291 u25 25) u58 58),(R Z2061 u112 112),Z2850⟩,⟨⟨Z562,Z3946,Z562,Z562⟩,Z1522,Z2335,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z777,Z4019,Z777,Z777⟩,Z1722,Z2586,Z3390⟩,⟨⟨Z1005,Z4107,Z1005,Z1005⟩,Z1849,(R Z2723 u49 49),Z3641⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3879,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1382,(R (R Z2168 u105 105) u122 122),Z2896⟩,⟨⟨Z610,Z3966,Z610,Z610⟩,Z1570,(R Z2376 u112 112),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z884,Z4038,Z884,Z884⟩,Z1751,Z2630,Z3443⟩,⟨⟨(R u70 Z1089 70),Z4125,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1902 u69 69),(R Z2776 u56 56),Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3716,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u70 Z1099 70),Z4130,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u6 Z1923 6),Z2783⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3897,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1387,(R (R (R Z2193 u41 41) u44 44) u59 59),Z2903⟩,⟨⟨(R u6 Z644 6),(R Z3971 u56 56),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1589,Z2382,Z3292⟩,⟨⟨Z900,(R Z4044 u56 56),Z900,Z900⟩,Z1760,(R (R Z2644 u113 113) u123 123),Z3479⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3763,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1148 71),(R Z4154 u56 56),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u7 Z1965 7),Z2803⟩,⟨⟨Z443,Z3916,Z443,Z443⟩,(R (R Z1425 u90 90) u91 91),Z2259,Z3095⟩,⟨⟨Z686,Z3989,Z686,Z686⟩,Z1634,Z2422,Z3320⟩,⟨⟨Z952,(R Z4062 u90 90),Z952,Z952⟩,Z1796,Z2676,Z3566⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3811,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1198,(R u71 Z2004 71),Z2837⟩,⟨⟨(R (R Z521 u73 73) u91 91),Z3934,(R (R Z521 u73 73) u91 91),(R (R Z521 u73 73) u91 91)⟩,Z1496,(R (R Z2323 u105 105) u125 125),(R u61 (R Z3129 u29 29) 61)⟩,⟨⟨Z735,(R Z4007 u56 56),Z735,Z735⟩,Z1698,Z2541,Z3372⟩,⟨⟨Z990,Z4093,Z990,Z990⟩,Z1833,Z2692,Z3614⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3865,(R u7 Z297 7),(R u7 Z297 7)⟩,(R (R Z1344 u25 25) u59 59),(R (R (R Z2138 u41 41) u44 44) u58 58),Z2857⟩,⟨⟨Z569,Z3953,Z569,Z569⟩,Z1540,(R u48 Z2343 48),(R u61 Z3225 61)⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z4026,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1731,(R (R Z2592 u113 113) u122 122),Z3417⟩,⟨⟨(R u93 Z1045 93),Z4112,(R u93 Z1045 93),(R u93 Z1045 93)⟩,(R Z1876 u5 5),(R (R Z2747 u113 113) u125 125),Z3653⟩⟩⟩,⟨⟨⟨⟨Z35,Z3722,Z35,Z35⟩,⟨Z1105,Z4135,Z1105,Z1105⟩,(R u70 Z1938 70),Z2787⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3902,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1391,Z2203,Z2907⟩,⟨⟨(R u6 Z653 6),Z3975,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1609 u64 64),(R u48 Z2386 48),Z3299⟩,⟨⟨Z907,(R (R Z4048 u90 90) u91 91),Z907,Z907⟩,Z1773,Z2650,Z3505⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3780,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1155 71),(R Z4158 u56 56),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u7 Z1977 7),Z2817⟩,⟨⟨Z474,Z3920,Z474,Z474⟩,(R u93 (R u89 Z1459 89) 93),Z2269,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u7 Z704 7),Z3993,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1638,(R Z2430 u112 112),Z3328⟩,⟨⟨Z973,(R Z4067 u91 91),Z973,Z973⟩,Z1800,Z2680,Z3572⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3823,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1207,(R u48 Z2016 48),Z2841⟩,⟨⟨Z527,Z3938,Z527,Z527⟩,(R Z1505 u29 29),(R (R Z2328 u105 105) u125 125),Z3178⟩,⟨⟨Z751,Z4011,Z751,Z751⟩,Z1705,(R (R Z2562 u49 49) u58 58),Z3378⟩,⟨⟨Z998,(R Z4098 u56 56),Z998,Z998⟩,Z1837,Z2696,Z3619⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3871,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1375,Z2154,Z2888⟩,⟨⟨Z576,Z3957,Z576,Z576⟩,Z1552,Z2360,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z850,Z4030,Z850,Z850⟩,Z1742,(R (R Z2615 u49 49) u59 59),Z3427⟩,⟨⟨(R u6 Z1069 6),Z4117,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1886,(R (R Z2752 u113 113) u125 125),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3749,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u7 Z1120 7),Z4139,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u70 Z1946 70),Z2792⟩,⟨⟨Z424,Z3906,Z424,Z424⟩,Z1395,(R (R Z2220 u105 105) u123 123),Z2911⟩,⟨⟨(R u70 Z668 70),Z3979,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1614,(R u48 Z2390 48),Z3308⟩,⟨⟨Z916,(R Z4053 u90 90),Z916,Z916⟩,Z1778,Z2657,Z3512⟩⟩,⟨⟨⟨Z162,Z3786,Z162,Z162⟩,⟨Z1174,(R Z4162 u56 56),Z1174,Z1174⟩,(R u71 Z1991 71),Z2824⟩,⟨⟨Z481,Z3926,Z481,Z481⟩,(R u93 (R u89 Z1466 89) 93),(R Z2274 u112 112),(R Z3103 u123 123)⟩,⟨⟨(R u71 Z720 71),Z3997,(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R Z1661 u41 41) u49 49),(R u48 Z2439 48),Z3337⟩,⟨⟨Z979,(R Z4072 u91 91),Z979,Z979⟩,Z1818,Z2684,Z3578⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3854,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1214,Z2043,Z2846⟩,⟨⟨(R Z553 u44 44),Z3943,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u93 Z1511 93),(R u48 Z2332 48),Z3200⟩,⟨⟨Z760,Z4015,Z760,Z760⟩,Z1716,(R Z2567 u58 58),Z3385⟩,⟨⟨Z1002,Z4102,Z1002,Z1002⟩,Z1846,Z2700,Z3629⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3876,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1379,(R Z2165 u105 105),Z2892⟩,⟨⟨(R (R Z601 u5 5) u29 29),Z3961,(R (R Z601 u5 5) u29 29),(R (R Z601 u5 5) u29 29)⟩,(R u93 Z1563 93),Z2365,Z3257⟩,⟨⟨Z860,Z4035,Z860,Z860⟩,Z1746,(R Z2619 u59 59),Z3437⟩,⟨⟨(R u6 Z1076 6),Z4121,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1895,Z2760,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3758,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u71 Z1139 71),Z4150,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u70 Z1951 70),Z2797⟩,⟨⟨Z434,(R Z3910 u91 91),Z434,Z434⟩,Z1421,Z2252,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u70 Z676 70),(R Z3983 u90 90),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1624,Z2408,(R Z3316 u112 112)⟩,⟨⟨(R (R Z945 u81 81) u91 91),(R Z4058 u90 90),(R (R Z945 u81 81) u91 91),(R (R Z945 u81 81) u91 91)⟩,Z1786,Z2667,Z3547⟩⟩,⟨⟨⟨Z188,Z3792,Z188,Z188⟩,⟨Z1191,Z4166,Z1191,Z1191⟩,(R u71 Z1999 71),Z2833⟩,⟨⟨Z493,Z3930,Z493,Z493⟩,Z1481,Z2304,(R u61 (R u57 Z3111 57) 61)⟩,⟨⟨(R u71 Z727 71),Z4003,(R u71 Z727 71),(R u71 Z727 71)⟩,(R (R Z1687 u105 105) u113 113),(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3352⟩,⟨⟨Z984,(R Z4076 u91 91),Z984,Z984⟩,(R Z1825 u44 44),Z2688,Z3603⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3861,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R (R Z1292 u25 25) u58 58),(R Z2062 u112 112),Z2853⟩,⟨⟨Z563,(R Z3947 u90 90),Z563,Z563⟩,Z1523,Z2336,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R Z787 u112 112),Z4021,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1724,(R (R Z2588 u113 113) u122 122),Z3410⟩,⟨⟨Z1011,Z4108,Z1011,Z1011⟩,Z1850,Z2729,Z3642⟩⟩,⟨⟨⟨Z315,Z3880,Z315,Z315⟩,Z1383,Z2170,Z2898⟩,⟨⟨(R u93 Z616 93),Z3967,(R u93 Z616 93),(R u93 Z616 93)⟩,(R u93 Z1575 93),(R Z2377 u112 112),(R Z3261 u125 125)⟩,⟨⟨(R (R Z892 u81 81) u90 90),Z4039,(R (R Z892 u81 81) u90 90),(R (R Z892 u81 81) u90 90)⟩,Z1752,Z2639,Z3446⟩,⟨⟨(R u70 Z1091 70),Z4126,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1905,(R Z2777 u56 56),Z3710⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
