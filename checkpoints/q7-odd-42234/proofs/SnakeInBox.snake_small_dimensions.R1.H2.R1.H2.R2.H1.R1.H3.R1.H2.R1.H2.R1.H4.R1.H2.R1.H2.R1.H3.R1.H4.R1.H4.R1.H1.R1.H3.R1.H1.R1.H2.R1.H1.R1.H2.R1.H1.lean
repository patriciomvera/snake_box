import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2458786 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3227927) (lf 286739) (lf 286739)) (node (lf 101716168335525) (lf 136352327729216) (lf 101716168335525) (lf 101716168335525)) (lf 117111747289283) (lf 140202833862863)) (node (node (lf 270353) (lf 3178857) (lf 270353) (lf 270353)) (lf 106114751783081) (lf 7315529805) (lf 15235342503)) (node (node (lf 88520954912905) (lf 442375) (lf 88520954912905) (lf 88520954912905)) (lf 136901614182553) (lf 121510330785941) (lf 17114734831)) (node (node (lf 53328528793625) (lf 136349643374616) (lf 53328528793625) (lf 53328528793625)) (lf 69823350956087) (lf 1794139) (lf 140754603065566))) (node (node (node (lf 565253) (lf 3375413) (lf 565253) (lf 565253)) (node (lf 58827831861283) (lf 125358553464916) (lf 58827831861283) (lf 58827831861283)) (lf 13490512067) (lf 70925010329681)) (node (node (lf 12013723795) (lf 3219847) (lf 12013723795) (lf 12013723795)) (lf 1482805) (lf 7449731143) (lf 1630362445917274154)) (node (node (lf 50031738707987) (lf 15301927012) (lf 50031738707987) (lf 50031738707987)) (lf 102816351084699) (lf 122609976533143) (lf 141303419363537)) (node (node (lf 8265006124671624741008) (lf 139649252048936) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 1581121) (lf 53332555817045) (lf 141304359002361))) (node (node (node (lf 110512261243017) (lf 3473729) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879686315) (lf 128657491050586) (lf 11879686315) (lf 11879686315)) (lf 99135754527527676485861384) (lf 123709622460577)) (node (node (lf 99516339626131) (lf 11275378728) (lf 99516339626131) (lf 99516339626131)) (lf 846777897163456660) (lf 12396576851988690042896) (lf 68726792429645)) (node (node (lf 1286173) (lf 1187894) (lf 1286173) (lf 1286173)) (lf 68723839311917) (lf 66526963769429) (lf 712759)) (node (node (lf 29140078370853) (lf 12885426230) (lf 29140078370853) (lf 29140078370853)) (lf 7121298999747529801888) (lf 121510733455565) (lf 141303956250849))) (node (node (node (lf 1679533) (lf 3473749) (lf 1679533) (lf 1679533)) (node (lf 11879702695) (lf 136355146301546) (lf 11879702695) (lf 11879702695)) (lf 58829979639883) (lf 1876069)) (node (node (lf 87421443301523) (lf 15704342533) (lf 87421443301523) (lf 87421443301523)) (lf 31339638497305) (lf 14295916739) (lf 139104396091565)) (node (node (lf 8117414157133615939732) (lf 16912449553) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 139101174472877) (lf 136903762043081) (lf 1711436585126035516)) (node (node (lf 8412526037914533249156) (lf 119859250413626) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 14161633475) (lf 9298154428528259072156) (lf 3514795)))) (node (node (node (node (lf 1597573) (lf 3490073) (lf 1597573) (lf 1597573)) (node (lf 101716168335497) (lf 117661166649416) (lf 101716168335497) (lf 101716168335497)) (lf 125907840344261) (lf 122610245099679)) (node (node (lf 1319057) (lf 3457387) (lf 1319057) (lf 1319057)) (lf 132503030833321) (lf 13758980293) (lf 15168225446)) (node (node (lf 119307280490633) (lf 12886007872) (lf 119307280490633) (lf 119307280490633)) (lf 1116998273120665752) (lf 990910679573217476) (lf 140203907735727)) (node (node (lf 53330676293661) (lf 11274731560) (lf 53330676293661) (lf 53330676293661)) (lf 106115691405487) (lf 122610379350219) (lf 140203706269886))) (node (node (node (lf 1613957) (lf 3506485) (lf 1613957) (lf 1613957)) (node (lf 102815948431523) (lf 138552693194836) (lf 102815948431523) (lf 102815948431523)) (lf 13893165251) (lf 106390194929471084095537232)) (node (node (lf 1220629) (lf 3441021) (lf 1220629) (lf 1220629)) (lf 1387139475112755220) (lf 16040730831) (lf 130307900137643)) (node (node (lf 120407194837147) (lf 16643981319) (lf 120407194837147) (lf 120407194837147)) (lf 846779546229620890) (lf 999917878962077846) (lf 9445818464107209818288)) (node (node (lf 11476967587) (lf 109963242962996) (lf 11476967587) (lf 11476967587)) (lf 96718788228421268019740704) (lf 51133398294605) (lf 141304358969585))) (node (node (node (lf 237585) (lf 3457347) (lf 237585) (lf 237585)) (node (lf 11879686309) (lf 139652607492186) (lf 11879686309) (lf 11879686309)) (lf 119311039013063) (lf 9445746397716005126304)) (node (node (lf 117110136316053) (lf 1089590) (lf 117110136316053) (lf 117110136316053)) (lf 31339772813353) (lf 132506252353743) (lf 139104396091627)) (node (node (lf 4093911069) (lf 14227767313) (lf 4093911069) (lf 4093911069)) (lf 106115557187765) (lf 66526426865689) (lf 13872528070709319761976)) (node (node (lf 95119098552483) (lf 14630469686) (lf 95119098552483) (lf 95119098552483)) (lf 9445602264933327044768) (lf 139103053766813) (lf 9482770506747171700960))) (node (node (node (lf 647185) (lf 3391835) (lf 647185) (lf 647185)) (node (lf 12819226795) (lf 16913399932) (lf 12819226795) (lf 12819226795)) (lf 129206375243971) (lf 1603338648727093284)) (node (node (lf 711652314142883974) (lf 16643981317) (lf 711652314142883974) (lf 711652314142883974)) (lf 66524816023593) (lf 14430134419) (lf 9298240007368016167084)) (node (node (lf 10805829787) (lf 98966247473176) (lf 10805829787) (lf 10805829787)) (lf 7084401006900703232156) (lf 136904298930389) (lf 141304224522429)) (node (node (lf 11342766243) (lf 16107651130) (lf 11342766243) (lf 11342766243)) (lf 42336097181763) (lf 53332690034767) (lf 3227913)))) (node (node (node (node (lf 1335443) (lf 3408169) (lf 1335443) (lf 1335443)) (node (lf 828759099802173604) (lf 128656283091016) (lf 828759099802173604) (lf 828759099802173604)) (lf 8412634141899923931268) (lf 140202699579551)) (node (node (lf 1543675923) (lf 3482023) (lf 1543675923) (lf 1543675923)) (lf 8855234388183685070992) (lf 14832771277) (lf 66527500738601)) (node (node (lf 7969714099905612644488) (lf 14228185172) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1414163272302936090) (lf 990910679573102740) (lf 140203773485263)) (node (node (lf 106113677910169) (lf 117659019165736) (lf 106113677910169) (lf 106113677910169)) (lf 140200686117023) (lf 122610245066907) (lf 70927023841345))) (node (node (node (lf 581639) (lf 3424567) (lf 581639) (lf 581639)) (node (lf 129205167055019) (lf 125358687682646) (lf 129205167055019) (lf 129205167055019)) (lf 1646665) (lf 106390194929471083827036192)) (node (node (lf 29139004497941) (lf 3359103) (lf 29139004497941) (lf 29139004497941)) (lf 101716973740181) (lf 14966972615) (lf 1071986469458493610)) (node (node (lf 102815008776339) (lf 17046683655) (lf 102815008776339) (lf 102815008776339)) (lf 35738222026797) (lf 48934106603593) (lf 1859763)) (node (node (lf 12013854883) (lf 123157382692916) (lf 12013854883) (lf 12013854883)) (lf 106115691421857) (lf 68725987057741) (lf 141304358904001))) (node (node (node (lf 9887797121271134814212) (lf 3539273) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 15906218149) (lf 136354475212896) (lf 15906218149) (lf 15906218149)) (lf 972891882211819716) (lf 15772459235)) (node (node (lf 7822230218758660702340) (lf 14228168788) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 35737953558553) (lf 132506252353737) (lf 130307900350669)) (node (node (lf 12684861595) (lf 15033171985) (lf 12684861595) (lf 12684861595)) (lf 103916399665325) (lf 66526426767385) (lf 140754200232120)) (node (node (lf 125905692565667) (lf 1966134) (lf 125905692565667) (lf 125905692565667)) (lf 1450199766641705027) (lf 139103322218701) (lf 3162371))) (node (node (node (lf 1302663) (lf 3440993) (lf 1302663) (lf 1302663)) (node (lf 16040583343) (lf 139654889193596) (lf 16040583343) (lf 16040583343)) (lf 129207314800843) (lf 125909316706469)) (node (node (lf 1253401) (lf 17046741118) (lf 1253401) (lf 1253401)) (lf 106115288703129) (lf 1744981) (lf 9298240007367613317292)) (node (node (lf 10671579287) (lf 109961363914776) (lf 10671579287) (lf 10671579287)) (lf 9298010295745849426076) (lf 136903762026649) (lf 140754468700348)) (node (node (lf 1384489) (lf 109964048269376) (lf 1384489) (lf 1384489)) (lf 55531042021443) (lf 69825364451415) (lf 3260685)))) (node (node (node (node (lf 1089541) (lf 3162411) (lf 1089541) (lf 1089541)) (node (lf 828759099802157192) (lf 139651399532616) (lf 828759099802157192) (lf 828759099802157192)) (lf 1630279) (lf 9371954918371161129118)) (node (node (lf 10403094675) (lf 3449251) (lf 10403094675) (lf 10403094675)) (lf 12148170899) (lf 15906611405) (lf 1925227)) (node (node (lf 7969822190145161560200) (lf 14630838362) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 103916399648923) (lf 122610110881991) (lf 9372026984762365821102)) (node (node (lf 123708011454617) (lf 128654135607336) (lf 123708011454617) (lf 123708011454617)) (lf 1144019871287689390) (lf 999920078253801626) (lf 70926889590881))) (node (node (node (lf 1630343) (lf 3522875) (lf 1630343) (lf 1630343)) (node (lf 7315234859) (lf 138552827412566) (lf 7315234859) (lf 7315234859)) (lf 57730333810761) (lf 123710025179345)) (node (node (lf 83418980732527781374738436) (lf 1106053) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 846777897163571364) (lf 1712209) (lf 68726792478821)) (node (node (lf 837756402579759250) (lf 11274616849) (lf 837756402579759250) (lf 837756402579759250)) (lf 68723570860085) (lf 66526963769431) (lf 991319)) (node (node (lf 1351717) (lf 136351522422836) (lf 1351717) (lf 1351717)) (lf 106115691323553) (lf 123709890978005) (lf 141304224751809))) (node (node (node (lf 1417349) (lf 3244369) (lf 1417349) (lf 1417349)) (node (lf 4228259887) (lf 136354743648356) (lf 4228259887) (lf 4228259887)) (lf 972891882211819656) (lf 1859779)) (node (node (lf 30238247673875) (lf 15033171973) (lf 30238247673875) (lf 30238247673875)) (lf 66524279136281) (lf 8855446076609906933904) (lf 139104396091621)) (node (node (lf 14832378013) (lf 1966097) (lf 14832378013) (lf 14832378013)) (lf 139100906021021) (lf 119311441764505) (lf 1711438235534458972)) (node (node (lf 125906229469349) (lf 105565599039546) (lf 125906229469349) (lf 125906229469349)) (lf 15235326147) (lf 9298167940976811344076) (lf 3227907))) (node (node (node (lf 1695903) (lf 3424613) (lf 1695903) (lf 1695903)) (lf 35737416605737) (lf 1053962173398221003) (lf 125909249589412)) (node (node (lf 84628054252200188107194376) (lf 11274616839) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 136901614280857) (lf 1531274456545656852) (lf 16175194347)) (node (node (lf 14966579351) (lf 123155503644696) (lf 14966579351) (lf 14966579351)) (lf 35738356244527) (lf 136903761928345) (lf 14093889002892771967038)) (node (node (lf 89464347790445215167578120) (lf 123158187999296) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 55531042086981) (lf 123710025195679) (lf 3211535))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3408153) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 92919941079177) (lf 138551351017536) (lf 92919941079177) (lf 92919941079177)) (lf 125907840311491) (lf 140202833862815)) (node (node (lf 401425) (lf 3228009) (lf 401425) (lf 401425)) (lf 132503030849705) (lf 7315628109) (lf 16040648871)) (node (node (lf 101715631349909) (lf 1105974) (lf 101715631349909) (lf 101715631349909)) (lf 864792845361676440) (lf 121510599237829) (lf 16175194319)) (node (node (lf 53330676293663) (lf 138548666662936) (lf 53330676293663) (lf 53330676293663)) (lf 69823350956079) (lf 1558297154291458122) (lf 140754603065534))) (node (node (node (lf 1122437) (lf 3391797) (lf 1122437) (lf 1122437)) (node (lf 10994520702001000833058) (lf 128657088397396) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 118211393167559) (lf 53332689952801)) (node (node (lf 14161207443) (lf 3375485) (lf 14161207443) (lf 14161207443)) (lf 31339638464533) (lf 14027448523) (lf 131407546245323)) (node (node (lf 10404224882845128286226) (lf 15704342535) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 855787295844221098) (lf 999917878962176198) (lf 1153054011731837136)) (node (node (lf 8265006124671490523280) (lf 12080037940) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 96716463925156082222497824) (lf 53332555817037) (lf 141304359002353))) (node (node (node (lf 6198790635083801870468) (lf 3522881) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11611234469) (lf 16107913306) (lf 11611234469) (lf 11611234469)) (lf 114912455614661) (lf 9445746397716005191888)) (node (node (lf 117110136283283) (lf 12080021509) (lf 117110136283283) (lf 117110136283283)) (lf 11437260579666835849238) (lf 114912858317001) (lf 68726792429613)) (node (node (lf 2214830107) (lf 12482723857) (lf 2214830107) (lf 2214830107)) (lf 68723839311901) (lf 53332287332377) (lf 2039929)) (node (node (lf 55528357437477) (lf 13422362678) (lf 55528357437477) (lf 55528357437477)) (lf 9445602264933595545776) (lf 139103053766869) (lf 141303956250817))) (node (node (node (lf 918828892453732484) (lf 3490133) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 12819243183) (lf 138554169589866) (lf 12819243183) (lf 12819243183)) (lf 58829979607107) (lf 57731139018789)) (node (node (lf 118207768879251) (lf 15704563818) (lf 118207768879251) (lf 118207768879251)) (lf 66524279119913) (lf 14295916691) (lf 139104127590605)) (node (node (lf 2214846487) (lf 17046683665) (lf 2214846487) (lf 2214846487)) (lf 139101174472861) (lf 119311441666201) (lf 14020102025498287898684)) (node (node (lf 8412526040113556504708) (lf 123157785346106) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 15235375299) (lf 9298167940976408625308) (lf 3547567)))) (node (node (node (node (lf 1204359) (lf 3522841) (lf 1204359) (lf 1204359)) (node (lf 101716705222821) (lf 119860189937736) (lf 101716705222821) (lf 101716705222821)) (lf 125908377215173) (lf 140202699612367)) (node (node (lf 1450129) (lf 3309933) (lf 1450129) (lf 1450129)) (lf 132504104607917) (lf 14832738507) (lf 15973531814)) (node (node (lf 119309428007061) (lf 13422362631) (lf 119309428007061) (lf 119309428007061)) (lf 1531963) (lf 990910679573217428) (lf 17114718443)) (node (node (lf 53330676293657) (lf 102265856147496) (lf 53330676293657) (lf 53330676293657)) (lf 106115691405471) (lf 122610379350171) (lf 2105473))) (node (node (node (lf 73735) (lf 3522869) (lf 73735) (lf 73735)) (node (lf 129204227498147) (lf 139652204838996) (lf 129204227498147) (lf 129204227498147)) (lf 14430036163) (lf 106389051217826615441096736)) (node (node (lf 29138736029715) (lf 3473789) (lf 29138736029715) (lf 29138736029715)) (lf 1387141674136010772) (lf 13893198023) (lf 129207851638955)) (node (node (lf 102814874558611) (lf 16644104312) (lf 102814874558611) (lf 102814874558611)) (lf 855786745484361882) (lf 999917328870719638) (lf 1153054011731607728)) (node (node (lf 12013838499) (lf 116560312827956) (lf 12013838499) (lf 12013838499)) (lf 96718788228420168508112928) (lf 68725718605909) (lf 141304358969569))) (node (node (node (lf 368657) (lf 3490115) (lf 368657) (lf 368657)) (node (lf 12685025453) (lf 125359358771296) (lf 12685025453) (lf 12685025453)) (lf 119311039013061) (lf 9445746397715736690848)) (node (node (lf 117110136348821) (lf 12483338298) (lf 117110136348821) (lf 117110136348821)) (lf 31339772813337) (lf 123709085556937) (lf 132507057873101)) (node (node (lf 6241361941) (lf 14362001425) (lf 6241361941) (lf 6241361941)) (lf 106115557187757) (lf 66526963769417) (lf 141303956054201)) (node (node (lf 99517145063587) (lf 15033172022) (lf 99517145063587) (lf 99517145063587)) (lf 9445602263833815416992) (lf 123709890928845) (lf 9482770506746634698944))) (node (node (node (lf 9961593105864873607174) (lf 3440987) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 16040452267) (lf 17047617662) (lf 16040452267) (lf 16040452267)) (lf 129207314784459) (lf 1603340847750348836)) (node (node (lf 963853893275631750) (lf 16644087928) (lf 963853893275631750) (lf 963853893275631750)) (lf 66524816023577) (lf 14698569923) (lf 8855504637150434525356)) (node (node (lf 10805829783) (lf 10200989720) (lf 10805829783) (lf 10805829783)) (lf 9298023808194401697964) (lf 123709622493337) (lf 139104127525053)) (node (node (lf 11745435815) (lf 136351925076026) (lf 11745435815) (lf 11745435815)) (lf 46734143692867) (lf 69825498701915) (lf 3178765)))) (node (node (node (node (lf 1597587) (lf 3424553) (lf 1597587) (lf 1597587)) (node (lf 792726454291169416) (lf 16107765832) (lf 792726454291169416) (lf 792726454291169416)) (lf 8412670170696942895236) (lf 9371954918371161194702)) (node (node (lf 1812111379) (lf 3252619) (lf 1812111379) (lf 1812111379)) (lf 8855301943827497320592) (lf 15906513101) (lf 57731139051561)) (node (node (lf 7969822190145161576596) (lf 14362001415) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 105016045559979) (lf 1761367) (lf 140203773485231)) (node (node (lf 123705863954585) (lf 119858042454056) (lf 123705863954585) (lf 123705863954585)) (lf 140200551866543) (lf 122610245001371) (lf 70927023808609))) (node (node (node (lf 1122439) (lf 3359035) (lf 1122439) (lf 1122439)) (node (lf 129205167022243) (lf 128657222615126) (lf 129205167022243) (lf 129205167022243)) (lf 57729796874311) (lf 106390194929469984315408416)) (node (node (lf 46731190542357) (lf 3383707) (lf 46731190542357) (lf 46731190542357)) (lf 99517816152213) (lf 16040714439) (lf 1062978719843958954)) (node (node (lf 120407194820755) (lf 17046757502) (lf 120407194820755) (lf 120407194820755)) (lf 35738222026781) (lf 66526426882133) (lf 1728691)) (node (node (lf 12013887651) (lf 125356405981236) (lf 12013887651) (lf 12013887651)) (lf 141300197744829) (lf 68725987057693) (lf 141304358772929))) (node (node (node (lf 1286289) (lf 3457357) (lf 1286289) (lf 1286289)) (node (lf 15906349229) (lf 138553498501216) (lf 15906349229) (lf 15906349229)) (lf 7969930299079227113608) (lf 15369789635)) (node (node (lf 7822230220957683957892) (lf 14362386518) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 66524816023607) (lf 8265082710607389065360) (lf 130307900350637)) (node (node (lf 14832345243) (lf 15033573472) (lf 14832345243) (lf 14832345243)) (lf 103916399665309) (lf 123709622509781) (lf 16711876792)) (node (node (lf 125906229436579) (lf 16643981366) (lf 125906229436579) (lf 125906229436579)) (lf 13356277955) (lf 139103322218653) (lf 3187075))) (node (node (node (lf 1433735) (lf 3490145) (lf 1433735) (lf 1433735)) (lf 8781505959783715651750) (lf 129207314768067) (lf 130307497435301)) (node (node (lf 84628054252200188107210772) (lf 1187975) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 136902151184565) (lf 1531274456747122756) (lf 1957999)) (node (node (lf 12819095707) (lf 116558433779736) (lf 12819095707) (lf 12819095707)) (lf 9298023808193998979228) (lf 136904298930377) (lf 139104060407996)) (node (node (lf 26940786663461) (lf 116561118134336) (lf 26940786663461) (lf 26940786663461)) (lf 46734412161093) (lf 123710025195735) (lf 3293453)))) (node (node (node (node (lf 73733) (lf 3309867) (lf 73733) (lf 73733)) (node (lf 1400875) (lf 117661971955796) (lf 1400875) (lf 1400875)) (lf 43435608825923) (lf 9371954918370892693662)) (node (node (lf 12013707411) (lf 3506553) (lf 12013707411) (lf 12013707411)) (lf 12550824099) (lf 8707854109071898132676) (lf 61030211084363)) (node (node (lf 1269787) (lf 15033171975) (lf 1269787) (lf 1269787)) (lf 105015911276715) (lf 122610110881943) (lf 141303419363565)) (node (node (lf 7084274890716363292816) (lf 16107503656) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 1144019871287689374) (lf 990912328639266970) (lf 70926889590849))) (node (node (node (lf 1122313) (lf 3350935) (lf 1122313) (lf 1122313)) (node (lf 3288703013) (lf 139652339056726) (lf 3288703013) (lf 3288703013)) (lf 57729796874249) (lf 141302345490641)) (node (node (lf 86321931657363) (lf 1089553) (lf 86321931657363) (lf 86321931657363)) (lf 846777897163571348) (lf 53331750412365) (lf 59930565189677)) (node (node (lf 981871590655615122) (lf 12080021521) (lf 981871590655615122) (lf 981871590655615122)) (lf 68723570860077) (lf 53332287348761) (lf 991287)) (node (node (lf 29139809902627) (lf 138550545711156) (lf 29139809902627) (lf 29139809902627)) (lf 106115557171377) (lf 123709890977997) (lf 141304224686305))) (node (node (node (lf 1679493) (lf 3375445) (lf 1679493) (lf 1679493)) (node (lf 4228243499) (lf 138553766936676) (lf 4228243499) (lf 4228243499)) (lf 972891882211803272) (lf 1859747)) (node (node (lf 30238650343447) (lf 15033475168) (lf 30238650343447) (lf 30238650343447)) (lf 35737953542185) (lf 8855446076609772716176) (lf 132507057823949)) (node (node (lf 12684861589) (lf 1966225) (lf 12684861589) (lf 12684861589)) (lf 106115557138605) (lf 123709622509769) (lf 1711438235534458940)) (node (node (lf 125906229502117) (lf 109963645616186) (lf 125906229502117) (lf 125906229502117)) (lf 13624729795) (lf 8265136760400524181660) (lf 3260675))) (node (node (node (lf 1695919) (lf 3457381) (lf 1695919) (lf 1695919)) (lf 11215841098488869093392) (lf 1053962173398212802) (lf 1062975421309026468)) (node (node (lf 101715094462613) (lf 11275395112) (lf 101715094462613) (lf 101715094462613)) (lf 106115288604825) (lf 12544200349672429617172) (lf 140203907735787)) (node (node (lf 14966841503) (lf 125354526933016) (lf 14966841503) (lf 14966841503)) (lf 69823350956091) (lf 8265118743802991411352) (lf 141304358887647)) (node (node (lf 89464347826474012186542088) (lf 125357211287616) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 112713432342723) (lf 123710025162959) (lf 3244303))))) (node (node (node (node (node (lf 1204357) (lf 3424537) (lf 1204357) (lf 1204357)) (node (lf 101716705222823) (lf 139650862661696) (lf 101716705222823) (lf 101716705222823)) (lf 125908377182403) (lf 122610245099727)) (node (node (lf 663569) (lf 3359083) (lf 663569) (lf 663569)) (lf 132504104607919) (lf 100344827939109294114947140) (lf 15973761222)) (node (node (lf 119307817394325) (lf 12483354682) (lf 119307817394325) (lf 119307817394325)) (lf 1116998273120764072) (lf 119311307415701) (lf 16175194287)) (node (node (lf 35736342732825) (lf 139648178307096) (lf 35736342732825) (lf 35736342732825)) (lf 69823350956063) (lf 1558297154291458074) (lf 140754602934462))) (node (node (node (lf 1220741) (lf 3424565) (lf 1220741) (lf 1220741)) (node (lf 10994736874783114616866) (lf 16107864148) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 13893181639) (lf 70925010329633)) (node (node (lf 12013756563) (lf 3391869) (lf 12013756563) (lf 12013756563)) (lf 1387141674337476644) (lf 14027448519) (lf 131407546245291)) (node (node (lf 87421711769747) (lf 1966087) (lf 87421711769747) (lf 87421711769747)) (lf 855787295844221082) (lf 999917878962176150) (lf 1153054011731837104)) (node (node (lf 1335331) (lf 102266661453876) (lf 1335331) (lf 1335331)) (lf 96718788228421268288241712) (lf 68725987057755) (lf 141304359002337))) (node (node (node (lf 7379382255801213173892) (lf 3547567) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12684992683) (lf 136354072559706) (lf 12684992683) (lf 12684992683)) (lf 119310502125765) (lf 8302034753247350751392)) (node (node (lf 99516339658901) (lf 12080685108) (lf 99516339658901) (lf 99516339658901)) (lf 1515577) (lf 123709085573321) (lf 13429720636300764741676)) (node (node (lf 4093878299) (lf 12885426193) (lf 4093878299) (lf 4093878299)) (lf 68723570810925) (lf 66526426865737) (lf 8121032793)) (node (node (lf 55528894308389) (lf 14227767350) (lf 55528894308389) (lf 55528894308389)) (lf 9445602264933595545760) (lf 121510733455517) (lf 141303956119745))) (node (node (node (lf 253969) (lf 3539285) (lf 253969) (lf 253969)) (node (lf 16040468655) (lf 139653681234026) (lf 16040468655) (lf 16040468655)) (lf 120410416455883) (lf 1603340847951945796)) (node (node (lf 118208171548823) (lf 1966085) (lf 118208171548823) (lf 118208171548823)) (lf 66524279119897) (lf 14698602707) (lf 139104127590573)) (node (node (lf 6375596059) (lf 17046839422) (lf 6375596059) (lf 6375596059)) (lf 139100905971885) (lf 136903762043033) (lf 141304224653533)) (node (node (lf 1368103) (lf 125356808634426) (lf 1368103) (lf 1368103)) (lf 8338874188302428700867) (lf 1826911) (lf 3383707)))) (node (node (node (node (lf 1335431) (lf 3162395) (lf 1335431) (lf 1335431)) (node (lf 97318121808009) (lf 123158724870216) (lf 97318121808009) (lf 97318121808009)) (lf 125908377247941) (lf 140202699612319)) (node (node (lf 1712273) (lf 3342701) (lf 1712273) (lf 1712273)) (lf 132504104607913) (lf 15906480331) (lf 130857051930790)) (node (node (lf 119307817394313) (lf 13422878792) (lf 119307817394313) (lf 119307817394313)) (lf 1414164371881812010) (lf 972894631594852500) (lf 16040943823)) (node (node (lf 88521357631641) (lf 105564391079976) (lf 88521357631641) (lf 88521357631641)) (lf 140200686117051) (lf 121510733439131) (lf 70927023841401))) (node (node (node (lf 188423) (lf 3359031) (lf 188423) (lf 188423)) (node (lf 129205167038635) (lf 119861129461846) (lf 129205167038635) (lf 129205167038635)) (lf 14430101703) (lf 106390194929471084095537184)) (node (node (lf 46730922074131) (lf 3506557) (lf 46730922074131) (lf 46730922074131)) (lf 11363464596172608667668) (lf 14966972619) (lf 1071986469458690250)) (node (node (lf 120407060603027) (lf 16912449543) (lf 120407060603027) (lf 120407060603027)) (lf 1548349) (lf 1777753) (lf 1153054011597390000)) (node (node (lf 15235063971) (lf 117659824472116) (lf 15235063971) (lf 15235063971)) (lf 106115691421881) (lf 68725987057749) (lf 141304358969537))) (node (node (node (lf 630801) (lf 3408201) (lf 630801) (lf 630801)) (node (lf 15906250925) (lf 128657893703776) (lf 15906250925) (lf 15906250925)) (lf 114912455598217) (lf 9445746396616225063072)) (node (node (lf 6641530511650192507012) (lf 12885991488) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 66524279136309) (lf 132505178579145) (lf 132507057873069)) (node (node (lf 10805813403) (lf 14362484822) (lf 10805813403) (lf 10805813403)) (lf 106115557187741) (lf 53332287234073) (lf 17181909208)) (node (node (lf 125905424130211) (lf 15301640246) (lf 125905424130211) (lf 125905424130211)) (lf 5033730115) (lf 139103322218709) (lf 9482770504547611443392))) (node (node (node (lf 1302673) (lf 3318163) (lf 1302673) (lf 1302673)) (node (lf 12819226791) (lf 138555109113976) (lf 12819226791) (lf 12819226791)) (lf 120410416439491) (lf 130307497681093)) (node (node (lf 963857191877664902) (lf 16912523388) (lf 963857191877664902) (lf 963857191877664902)) (lf 66524279021593) (lf 14698569875) (lf 9298240007368015970476)) (node (node (lf 12819112095) (lf 102264782405656) (lf 12819112095) (lf 12819112095)) (lf 9298023808194401697948) (lf 136903762026697) (lf 140754468831452)) (node (node (lf 11745419427) (lf 138550948364346) (lf 11745419427) (lf 11745419427)) (lf 55530236715075) (lf 53332690034719) (lf 3195149)))) (node (node (node (node (lf 1597603) (lf 3457321) (lf 1597603) (lf 1597603)) (node (lf 828755251310133384) (lf 136352864600136) (lf 828755251310133384) (lf 828755251310133384)) (lf 8412670172895966150788) (lf 8265145767599913156766)) (node (node (lf 1812127763) (lf 3408249) (lf 1812127763) (lf 1812127763)) (lf 12550840499) (lf 14832738501) (lf 66527500509225)) (node (node (lf 7969822186296669536392) (lf 14362402902) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 105016045559963) (lf 122610110882003) (lf 17114718415)) (node (node (lf 106113677893785) (lf 123156577386536) (lf 106113677893785) (lf 106113677893785)) (lf 140200551866527) (lf 999920078253867210) (lf 70927023808577))) (node (node (node (lf 1237127) (lf 3391803) (lf 1237127) (lf 1237127)) (node (lf 837765199746654370) (lf 16107880534) (lf 837765199746654370) (lf 837765199746654370)) (lf 57730333745223) (lf 123710025212121)) (node (node (lf 46732801155093) (lf 3441023) (lf 46732801155093) (lf 46732801155093)) (lf 103916265447573) (lf 16040845519) (lf 1071985919098699946)) (node (node (lf 120409073901723) (lf 10200743953) (lf 120409073901723) (lf 120409073901723)) (lf 68723839311931) (lf 48934106603545) (lf 15168323762)) (node (node (lf 15235113123) (lf 128654940913716) (lf 15235113123) (lf 15235113123)) (lf 106115691389105) (lf 68725718556749) (lf 141304224751857))) (node (node (node (lf 1679505) (lf 3490125) (lf 1679505) (lf 1679505)) (node (lf 8707709976289488486564) (lf 139653010145376) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 936859236700815496) (lf 15369789603)) (node (node (lf 7822230220957885309060) (lf 14630469637) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 31339772715033) (lf 8855378520966094717072) (lf 139104127639757)) (node (node (lf 10805813397) (lf 15301640209) (lf 10805813397) (lf 10805813397)) (lf 139100906021045) (lf 119311441764553) (lf 140754200232120)) (node (node (lf 99517413531813) (lf 16912449590) (lf 99517413531813) (lf 99517413531813)) (lf 13624713411) (lf 139103053717709) (lf 3195139))) (node (node (node (lf 1695879) (lf 3514795) (lf 1695879) (lf 1695879)) (lf 1450033) (lf 981897982156300482) (lf 129757741859012)) (node (node (lf 84628054252196339615170568) (lf 10200743943) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 101716973658265) (lf 1531274456747122708) (lf 69826438324303)) (node (node (lf 14966579355) (lf 117657945423896) (lf 14966579355) (lf 14966579355)) (lf 1564735) (lf 123709622395033) (lf 1153060608667254972)) (node (node (lf 57728185999399) (lf 117660629778496) (lf 57728185999399) (lf 57728185999399)) (lf 55530505183301) (lf 123710025195727) (lf 3326221)))) (node (node (node (node (lf 172037) (lf 3178801) (lf 172037) (lf 172037)) (node (lf 58827831877675) (lf 119860995244116) (lf 58827831877675) (lf 58827831877675)) (lf 113812943986883) (lf 9371950412022486253726)) (node (node (lf 14161191059) (lf 3539321) (lf 14161191059) (lf 14161191059)) (lf 12550824083) (lf 1695823) (lf 59930564976683)) (node (node (lf 50031738724379) (lf 15033491552) (lf 50031738724379) (lf 50031738724379)) (lf 105015911276699) (lf 122609976631495) (lf 132507192107217)) (node (node (lf 8264866511433774596240) (lf 136350717116456) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 1144019871287591070) (lf 999919527894007962) (lf 70926889394241))) (node (node (node (lf 40134926082057) (lf 3408193) (lf 40134926082057) (lf 40134926082057)) (node (lf 4094009381) (lf 123159932829786) (lf 4094009381) (lf 4094009381)) (lf 99135754527523827993837576) (lf 123710025113761)) (node (node (lf 99516071190675) (lf 1187973) (lf 99516071190675) (lf 99516071190675)) (lf 828761849185206420) (lf 53331750412361) (lf 68726792478797)) (node (node (lf 981886983818403986) (lf 12080783412) (lf 981886983818403986) (lf 981886983818403986)) (lf 35738221977629) (lf 66526426882073) (lf 1040471)) (node (node (lf 55528088969251) (lf 139650057355316) (lf 55528088969251) (lf 55528088969251)) (lf 141300197728441) (lf 139103322218715) (lf 141304224686273))) (node (node (node (lf 1417373) (lf 3391829) (lf 1417373) (lf 1417373)) (node (lf 7449468971) (lf 139653278580836) (lf 7449468971) (lf 7449468971)) (lf 1663051) (lf 15772442819)) (node (node (lf 47832447000599) (lf 15301640197) (lf 47832447000599) (lf 47832447000599)) (lf 35737953542169) (lf 14430150867) (lf 132507057823917)) (node (node (lf 14832345237) (lf 16643981329) (lf 14832345237) (lf 14832345237)) (lf 106115557138589) (lf 136904298930391) (lf 1711438235534327868)) (node (node (lf 6641602578041397330052) (lf 116560715481146) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 14161600707) (lf 9298167940976811344028) (lf 3449251))) (node (node (node (lf 927837191354318982) (lf 3506533) (lf 927837191354318982) (lf 927837191354318982)) (lf 106114751783085) (lf 5436448843) (lf 129757741613220)) (node (node (lf 101715094462601) (lf 12080021511) (lf 101715094462601) (lf 101715094462601)) (lf 136902151184553) (lf 119311307530437) (lf 132507192090831)) (node (node (lf 8191210140627843104918) (lf 128653061865496) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 35738356211759) (lf 9150593986187843240088) (lf 141304358887615)) (node (node (lf 89464347826477860678565896) (lf 128655746220096) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 117111478853827) (lf 140202833862871) (lf 3227925))))) (node (node (node (node (node (lf 1335429) (lf 3473689) (lf 1335429) (lf 1335429)) (node (lf 97318121824393) (lf 116561655005256) (lf 97318121824393) (lf 97318121824393)) (lf 117111747322053) (lf 140202699612375)) (node (node (lf 1187977) (lf 3391851) (lf 1187977) (lf 1187977)) (lf 106114751766697) (lf 14027432139) (lf 15973761190)) (node (node (lf 101715094446217) (lf 12885426183) (lf 101715094446217) (lf 101715094446217)) (lf 1116998273120764056) (lf 121510330671253) (lf 140203907735759)) (node (node (lf 53328528777241) (lf 98967321215016) (lf 53328528777241) (lf 53328528777241)) (lf 69823216705591) (lf 1558296054712582170) (lf 1153061708313116862))) (node (node (node (lf 1351813) (lf 3473717) (lf 1351813) (lf 1351813)) (node (lf 102816082665643) (lf 136353669906516) (lf 102816082665643) (lf 102816082665643)) (lf 14430052551) (lf 53332555735073)) (node (node (lf 7748434236364146507923) (lf 3416479) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1387141674337476628) (lf 14966989007) (lf 130307900334251)) (node (node (lf 102815008792731) (lf 1966215) (lf 102815008792731) (lf 102815008792731)) (lf 855787295844155546) (lf 972895731106496662) (lf 1085498367919390896)) (node (node (lf 11208532131) (lf 105565196386356) (lf 11208532131) (lf 11208532131)) (lf 96718788228421268288241696) (lf 53332555816989) (lf 141304359002305))) (node (node (node (lf 7379454313395251101828) (lf 3424579) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 15906218155) (lf 138553095848026) (lf 15906218155) (lf 15906218155)) (lf 110514274869385) (lf 9445746397716005191840)) (node (node (lf 117108525703317) (lf 442373) (lf 117108525703317) (lf 117108525703317)) (lf 35737953558581) (lf 132505178595529) (lf 132507057873125)) (node (node (lf 6241361947) (lf 13422362641) (lf 6241361947) (lf 6241361947)) (lf 68723570810909) (lf 48933972287513) (lf 8120901689)) (node (node (lf 55528894341157) (lf 14362001462) (lf 55528894341157) (lf 55528894341157)) (lf 9445602264933595480224) (lf 139103053766861) (lf 141303419248833))) (node (node (node (lf 385041) (lf 3359067) (lf 385041) (lf 385041)) (node (lf 11745452199) (lf 16644964472) (lf 11745452199) (lf 11745452199)) (lf 120410282221763) (lf 1603340847951945764)) (node (node (lf 118208171532435) (lf 1966213) (lf 118208171532435) (lf 118208171532435)) (lf 35737953443865) (lf 14430134467) (lf 9298240007368016167116)) (node (node (lf 6375596055) (lf 92369177608216) (lf 6375596055) (lf 6375596055)) (lf 139100905971869) (lf 123709622493385) (lf 141304224653501)) (node (node (lf 96218610196643) (lf 128655343566906) (lf 96218610196643) (lf 96218610196643)) (lf 1613893) (lf 53332690034775) (lf 3178761)))) (node (node (node (node (lf 1597575) (lf 3244315) (lf 1597575) (lf 1597575)) (node (lf 6789194545579406164104) (lf 125357748158536) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 7822338331541218279556) (lf 140202699579599)) (node (node (lf 1204243) (lf 3285391) (lf 1204243) (lf 1204243)) (lf 7084346957107568115856) (lf 14027432133) (lf 66527500738633)) (node (node (lf 6789122479188201341064) (lf 14227767303) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1414164371881811994) (lf 990909030104334484) (lf 16040943791)) (node (node (lf 106113677910173) (lf 116559507521576) (lf 106113677910173) (lf 106113677910173)) (lf 140200686117039) (lf 121510733373595) (lf 70927023841377))) (node (node (node (lf 319495) (lf 3408183) (lf 319495) (lf 319495)) (node (lf 102816082649251) (lf 123159664394326) (lf 102816082649251) (lf 102816082649251)) (lf 7896134315035445444742) (lf 106390194929471084095471648)) (node (node (lf 46732801122323) (lf 3539325) (lf 46732801122323) (lf 46732801122323)) (lf 101716973740197) (lf 16040714443) (lf 1071986469458690218)) (node (node (lf 120409073885339) (lf 16912539772) (lf 120409073885339) (lf 120409073885339)) (lf 35738222026805) (lf 53332287348821) (lf 1859795)) (node (node (lf 11476983971) (lf 119858847760436) (lf 11476983971) (lf 11476983971)) (lf 106115691421873) (lf 53332555767837) (lf 141304358904033))) (node (node (node (lf 630813) (lf 3457353) (lf 630813) (lf 630813)) (node (lf 12684992677) (lf 16107962464) (lf 12684992677) (lf 12684992677)) (lf 119310502109321) (lf 1876195)) (node (node (lf 7822122132367603810436) (lf 13422862408) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 35737953558569) (lf 132506252353741) (lf 139104127639781)) (node (node (lf 10537361557) (lf 14630469649) (lf 10537361557) (lf 10537361557)) (lf 139101174472891) (lf 66526963769369) (lf 17181909176)) (node (node (lf 99517413499043) (lf 15704342582) (lf 99517413499043) (lf 99517413499043)) (lf 5033746499) (lf 123709890928797) (lf 9482761497348356702400))) (node (node (node (lf 1695889) (lf 3408225) (lf 1695889) (lf 1695889)) (node (lf 16040452263) (lf 139654620758136) (lf 16040452263) (lf 16040452263)) (lf 129206509461699) (lf 130307497681061)) (node (node (lf 963857191810515078) (lf 17046683653) (lf 963857191810515078) (lf 963857191810515078)) (lf 106115288703145) (lf 8043744303020015894674) (lf 9298226494919463764140)) (node (node (lf 14966595743) (lf 105563317338136) (lf 14966595743) (lf 14966595743)) (lf 9298023808194401632412) (lf 119311307448473) (lf 140754468831420)) (node (node (lf 783718705347707014) (lf 139650460008506) (lf 783718705347707014) (lf 783718705347707014)) (lf 55530505150531) (lf 69825498701911) (lf 3244301)))) (node (node (node (node (lf 873787397950718084) (lf 3506473) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 828759099802173576) (lf 138551887888456) (lf 828759099802173576) (lf 828759099802173576)) (lf 8412670172896167501956) (lf 9371954918371161194654)) (node (node (lf 10134659219) (lf 3424633) (lf 10134659219) (lf 10134659219)) (lf 12148170915) (lf 15906480325) (lf 1621361843598065704)) (node (node (lf 7969822190145161576584) (lf 14630469639) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 103916399648939) (lf 119311441748167) (lf 17114718383)) (node (node (lf 123705863938201) (lf 125355600674856) (lf 123705863938201) (lf 123705863938201)) (lf 864796144299262110) (lf 999920078253867162) (lf 70927023611969))) (node (node (node (lf 1368199) (lf 3440955) (lf 1368199) (lf 1368199)) (node (lf 1053937981860438178) (lf 136353804124246) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 44535120437257) (lf 141302345490653)) (node (node (lf 46732801187861) (lf 1089543) (lf 46732801187861) (lf 46732801187861)) (lf 103915996881045) (lf 8781650092566125297862) (lf 1941613)) (node (node (lf 120409073868947) (lf 10201735192) (lf 120409073868947) (lf 120409073868947)) (lf 33539064504349) (lf 53332287348809) (lf 1040505)) (node (node (lf 8338730055520019054755) (lf 16107601972) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 141300197744825) (lf 68725718556701) (lf 141304224751841))) (node (node (node (lf 1286277) (lf 3211601) (lf 1286277) (lf 1286277)) (node (lf 1433647) (lf 16107995236) (lf 1433647) (lf 1433647)) (lf 972888033719779464) (lf 1925347)) (node (node (lf 1237015) (lf 14630821978) (lf 1237015) (lf 1237015)) (lf 66524279136297) (lf 8855446076609906966672) (lf 139104127639725)) (node (node (lf 12684894365) (lf 15704342545) (lf 12684894365) (lf 12684894365)) (lf 139100906021037) (lf 136903762043093) (lf 2072701)) (node (node (lf 125905692598437) (lf 17046683702) (lf 125905692598437) (lf 125905692598437)) (lf 14161584323) (lf 139103053717661) (lf 3219847))) (node (node (node (lf 1433759) (lf 3391845) (lf 1433759) (lf 1433759)) (lf 35737416622121) (lf 1053955576194228418) (lf 129757741858980)) (node (node (lf 84628054252200188107210760) (lf 10201653272) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 136901614280873) (lf 1531272257522401300) (lf 69826438324271)) (node (node (lf 12819095703) (lf 119856968712216) (lf 12819095703) (lf 12819095703)) (lf 35738356244535) (lf 136904298930329) (lf 2089087)) (node (node (lf 89462576903014139050622984) (lf 119859653066816) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 55531042054213) (lf 140202833862875) (lf 3162383)))) (node (node (node (node (lf 303109) (lf 3211569) (lf 303109) (lf 303109)) (node (lf 58827831894059) (lf 123159530176596) (lf 58827831894059) (lf 58827831894059)) (lf 118210990497987) (lf 1843297)) (node (node (lf 10403111059) (lf 3187075) (lf 10403111059) (lf 10403111059)) (lf 837768498751226002) (lf 6376005711) (lf 1630363545496281162)) (node (node (lf 50031738740763) (lf 15301640199) (lf 50031738740763) (lf 50031738740763)) (lf 105015911211163) (lf 122609976631447) (lf 132507192107185)) (node (node (lf 8265006124671624773776) (lf 138549740404776) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 1144019321196232862) (lf 1810525) (lf 70926620958785))) (node (node (node (lf 79791760605864921497911300) (lf 3440961) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7315365933) (lf 125358956118106) (lf 7315365933) (lf 7315365933)) (lf 99135754527527676485877768) (lf 123709890961617)) (node (node (lf 117108257235091) (lf 10201636888) (lf 117108257235091) (lf 117108257235091)) (lf 846776247694688404) (lf 53331750395977) (lf 68726792478765)) (node (node (lf 981886983952621714) (lf 442385) (lf 981886983952621714) (lf 981886983952621714)) (lf 68723839311925) (lf 53332287332425) (lf 1040439)) (node (node (lf 55528894275619) (lf 12482723894) (lf 55528894275619) (lf 55528894275619)) (lf 141300197728417) (lf 123709890977949) (lf 141304224555201))) (node (node (node (lf 1679517) (lf 3424597) (lf 1679517) (lf 1679517)) (node (lf 11879702699) (lf 16108044394) (lf 11879702699) (lf 11879702699)) (lf 58829979623499) (lf 15772442787)) (node (node (lf 84023517546408279781031942) (lf 15301910628) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 66524816023605) (lf 14698586323) (lf 139104396091597)) (node (node (lf 14832607389) (lf 16644186232) (lf 14832607389) (lf 14832607389)) (lf 139101174472885) (lf 123709622509721) (lf 14020102025498287898684)) (node (node (lf 8412490009117514285188) (lf 117660227125306) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 15235342531) (lf 9298167940976811278492) (lf 3482023))) (node (node (node (lf 139273) (lf 3539301) (lf 139273) (lf 139273)) (lf 132503030849709) (lf 7315497035) (lf 16040878279)) (node (node (lf 119309428007063) (lf 12080701492) (lf 119309428007063) (lf 119309428007063)) (lf 136902151184537) (lf 119311307530389) (lf 132507192090799)) (node (node (lf 1318945) (lf 16107372568) (lf 1318945) (lf 1318945)) (lf 35738356211743) (lf 9150593986187843141784) (lf 141304358756543)) (node (node (lf 97318121824421) (lf 16107700288) (lf 97318121824421) (lf 97318121824421)) (lf 125907571876035) (lf 123710025162911) (lf 3277077))))))
set_option maxRecDepth 524288 in
private def p2458786 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2cd43a44c1983d21a1a590cb210e91305e2a88748982b0cfc3ae4c1389ba148a576c64f03b219e2431c86315da0a9a608c011002a13ba607c32f054d1fee3fd806a981b1b645ed4af98f462be244bc18b0f3e18b444b874890e721d44394c0b89ba2a2a604c013026e2f725dcc73308e62a64190859c95a7101433a494d8e021f3a029c05312b501b619c875c80a701b4029894d15a61ea45dc4ad380da2286046808b15a501be3c5874c80db014c450806f00da186c2dc861c97af22bc41582a480a7014c5eb4c078316301619f8c038c5a30063ae8bff914a21ba029c05312b52f160548bfa9027204c438405581860afa029c05300aa17f43038bc50bbd2ff618280c906112fee1f3850c9143015402988a117ae17f430385da96df15945b74bf9811a022c3da872a97ef109c2b0845897eb15843a94bf38a862fc60c5862c97df02d41544831913220c25f6c1c5054a2b9c5644b418cae1ab2450c8a1129903fe08580ff014d225e5a0889697d71e843a64be98c6e1d325f3c535016a13d457782c5054d2f961fb84f297c713b409c4be185ee1d3a5efc5bd0ee12f7623b859c97b71e8c3b748438f461db23f1c7e310852f662d684f516a61d8253fca7f10f12f5e4b28bd58e7e25020f9c1f307490fd61fa866497a716bc27a4bd18cca167c1f3850e97831ae43ad495f9782257a5e7c7b50e9d22863a089408fab22843ea47f98ff201aa5e6c23d04760eaa5e5c0b1054d2f2605a84f6978f0cbc1d34bc5811a022c3d18ad28fd71fac0284bc38eba1f7645487dd104a0a9a5e0c73b12812efe05a84f4977b1a3c1fb866497770cfc1534bb98e72257a3e9caf30cc91f463e987d0976f02d41534bb58cca21ec2794b2d89ca2cb25d9c21d044216142c1811d0242118c22f8a9697632b9c333436d87aa122420a436b86da01741b54baf89be165a591c7bd175a2bdc36f8b22975b1dc43b785d716ad2eae05080e895ef0d8c57b4ba98926123c33a4ba78e0a07b43434ba5956211d25d1c7810f0a0e4455b4b79885a2de25d0c49900c6174c3774b9f892a103a5cec01508561a14344870503dd2e6e5cc8a0d0aba28225ccc5610ae628ba5cbc49508292e56382872a972728643498a5c97132e2452b4b91804e00a4467869311be2e3e3278678971b0b8401e80f8971728ec2ab8a2a9713284c349899a953f172454f4b87871e1c243c34b858e0e131c3954b838aea192a5c0c35f05752dfe212868496fb1cbc2864b0d8ab22c3259cc15909322ce25bdc2870431213e448884e96f31c0c3424b778d6e19d25bac7010d0d2dce17c874e96e31bec55a4b6f85f21d425b6c2f916d715943a94b278ca21cd2582c2ef16090086010801d164d2da614a834905712d9e19c830e96cb1cc43574b3b89ca2cea5a1cb4309f52d8e42e88a710dd2d8609b832a96bf1b6c0314b5d86be1dc2409c89910252d6e5aa875c96b3102c33a4b578dbe2ce25aaca7f10492d4e53f885e96a312cc3954b4f8c1e2d3638a87809697193c5a4c4270d092d1e19c8832968b09b403e4b4390be18cc5a0c7dd10e11f86431875d0fc222b259fc82310792cf617987509047229c4114b3b8be6149243bc8a710ed2ce63708062901321d44044b37884e14a259ac7dd112d203644f880c96670a541924b31851a0f22597c40d00c5205619a875c8fbf1f7c40a4b2d8c0a11c42ce4b2b8dca018a594c2fd0e9d2c9e2d684fa964b1c043c14b238baa1db2590c895114b229c4524b1f8aba2c763e2874c9637155c3a84b198aae1d3258bc55d162b1eac3a64b138aae1d4a588c7ad161f0bcc3a74b0d89ba149a585c5610e992a3e1c68a8e961313742a985fd0a492c1e304852a960b0a341e54aff89be2bfa581c4730b392c063dc874e95ff16e42cb482b8fc620aa57ec2fd15f70a3410b4af98e021e0257bc36100c52bd63f0886295e713dc43dc87b11222182578c2a915df218c576c87510512bae453885c95d30bdc3a94ae79546209a458c8b311612b96303852a906716943ae47e58fca20ca571c7010d152b8600f801d05512b562138ad495bf1b3c3b74add8ada1d3256dc2f315b31f0c3a74ad7884e1a2256ac4dd0aaa149a569c7010e552b462ae8acf8f821d32566c4270ac21a24397852695970ce41524ac987ee19a2563c0c30a152ac62458ab0958b13742ab8524958719e433b84970dba018a560c6790cee125c2074ab789662ada55fc717096601f255ec2330d692aee37c86b495731ae434f48858d722acc34f88a31166221255bc27100f92ad63d4878095670cfc3c8875a956312343b64aaf8caa1cd2556c70715571e8c3c04aa992f202d44d84a839506000a553c3950c221e22552c1370b2d2a8e3ef887a9543195c39a4a958006071c54a4a9f8b8e018a54ec35915252a6e35786b504a6123403147f98ff21fb602887d78fae1fb23e8c7d100052a6632e84730d652a5e0018a9580a21f4444f87ea905b22cc4164a938dae1b540314a9188e2182c2ca4a8f852a0d241924a8d867e1d6a545c4270a452a261fb8a0c950f1074542c46d07c92a0e03587d511421fe2540c7f900d529fe3ee88a894fb0f641ea86ac94f707a43444a798192143253bc2df138129d653989c105be268a539c2cd05a6269a29cca7314ea286c29c8a1e94eb15042998a2e94e7289c51b852f14a1) (ReplayFast.packedGroup 6 0x330e52f86b914ad31660138c58998301dc30d4cbf804e009415e4cbd8cbe185e14b87348c27185c03c8612997701d4038861a9973138432e8734996f32dc65c854b0aa225e265cca0d0a9e25c265bca511302153450a4453880e114a644c6590d09021e15d82c1052e077a023c087008d308e611898905a2259a611c2e7059e25aa5ecca4b0b4a28fa0d9c015036611d435a4b399266177c28449338a1a057428445898532138c39a405380a617042c4492f84821aba495c8530b4a2262493c3d508022462490c027004a0b0248ec039006e1a3248cc6ad11fe1bc247dc1a911f524560e28aca8b1316242e288ff00c5244615e82bb049e077a486c2db12130714152490588e60f92481c56d0ea523fe35682470d6923ee12181dc91ef14bc5ec48f38cb22ce2476c4e71845005e473801691af234c47b48bd91a223ca459c8cd1165229e46488a6913f23b444f489991b62262449c8eb112522464788890911f233c4474883918a220a43ac8bf10e921a646f886890cf2304433485591962152429c8d710a501f645e807c907722f441d4033804600ca45cc0271911022e12f808a808f008c02340438046010a022c0230089006e03f802b003501f645c807c801f003c03e400d801a01f2005c00b00f9005e493801691ef245400b48f39222005a459c909002d229e4818016913f24bc00b4899923a005a449c92b002d22464998016911f243400b488391fe005a43ac8f7002d21a6490801690cf23ec00b4855920a005a429c919002d20ee479801680e701cc00b407180e2005a01cc039002d00de01b8016806700cc00b407580ea005a01ac035002d014641d80508fb7223c3ed4003911e000a3ecc8930fb1212e44988829003224c40047fd91261ff23f4c8930fd1206644f88188feb22643fa4849914e21a241ac8a71069211645988669073211441c480b908a202a423c875108d1fc643a87f0890b224424243d191220f42242c8530909211e42a848487a321241e847f5908e0f423f8c84b07a101463fa80508fdf1fbc02847db8fe20142001c7db00051f663ec8002957b197c55e4bed8d262fb2569c65915a52e7632c86749673003c5ce408981122ce2634c03918d1308e0078c22981313b46044ba380722e8a64dc6511935322e1808c8a970f1ec45c34ba78cb62e9a55fc039157d2aee32b8aba84f7020c13d40b9803a02e206fc02d01bd130632d8a7a807f0214260401b803600fa644c243191132363dc8c8c98af0bcc5b4408b811632da046c08d18ad2e7e0148b9e972f00a45cb4bab806a2eaa26cc08d09b110be01c842e882700a420940478066011a26dc08d09b5134e04684d289af023426b44d5811a1352066c0250199034601280d0819f0094067429181160a42147c08b051d066e044819a834302240d040438066010a0d1c089034501160198044956f00e455b40e9806a03a2076c03501d903ae01a80ea83df00dc0f740ef806a03ba207c029081d035601280d48527022c149419f8112067a20ac029082910460148410882f00a420b41e3804e078a0efc02703bd078601381e083bb009c0ee414d81120532069c02501a531062448c4086db00a41b64cb784820a4a65ac18b05ba0e9a659c15f0bc632c60308372995f010408b4cad88e21652655c195079532a625a84a70e55329e39284a90e59329623886570e1a1ab2444c8911111328e213855b08a132860208118993f1aa42cd4c9d854a209644c8824910f229c4434c9b8da21ab4244867496731dbc59c877099331b2c36680628fef08b4191406b8fee01aa64bc247046d32562fe8784868f16cc1a3875c90db02c41a382a68297052c15347f380a221b43f94c938b4a2872648c74114351906320872c8fab1f5400147d780a21f5c40f4b6596ca0c8a647c0a9054d32361a7876e991715e43aa40d38132053c0694c898352078a643c041021d32160d881af0645320e2d2875899031d044e24c7f8996191263ec233064531ee20f8526983f0a7460f4c798c0e1e220cec4e50e6905360b4814d033931de63b874e96bf0cac191815115351ba636e8b5e8dcf1b9c03086e898ef1f0c5124c7598ea1cfc3a08a3a98eb271c639c73d13ad31c64df874113bd31be39c873b138d31b602f805d0dd531ae32784250d110e6e0bb817b15890e661cd8077073131a621784a509661c9a633c5d70baa018a632c5d10ba6018a631c05f00c20da2630c7a90e99317e29784f298bb0af415c815b019d316e4f3833513f92b065608c59805219e262bc49309a531463ce8c14976b14fc5da485d914e21742794bf998a22fe43d4870115f21d343c186110a321a2c5a2c037168931563848c5387261e0a628c60f1559313e14187090e55313601280290a19312e29f8be4989307141fb887a988f092c1b44c4589ba155c2854bf98e022fe2621c92b00f93076009801518390f862cb859907c211da3fbc89f0fed31061ea8476987f00940ad8b56987b0094014850e98771e243c0838d0f9d21ee279887b0cd130e63d08780986f22a43b04c358d721d62619cb5309e5217e44c885e90f3226443c480591322012618c3970f1130be3d68750985b1f0c3a64c2b86061d4a614c7c31679302e2aa8c0a984f1aac1954c25814a04e2611c013085603a42954c218e161e0260fc09f0649307614f87349837)) (q (ReplayFast.packedGroup 6 0x31666fa874c97231cfc4784b438012001c00280168883015c012802302320454072819e8553071422082a8919f085410c8261052523060048007000a37cc44f8dfd000a001c0048df3113e234c6f488d10e6231643a6874f11be14b42b085650aba0b14467887511b60fdc05a8d4b1722230417e88cd1192062c66288e717f223c41c087971a620cb43b8859f09f62d0c432843b101603e2662c009000a001c00b874f11a637a4468873118b2237c3a6852d0ac20b140048005000e159443a80b51be6227c46783f71a962e4446088c905fa23342ae88db17f223c41c087971a620cb43b786b71989352e43e887f15ea20ac1538d4b09f5380e2b28e0186021d426f9c8d30012001c0028e01058a1d4c3a7856510ea0b746f988b29c03234c01480231c02158421384569c031cc462c88df11a637a446888cf07ee3804413882915462bd47018e051182381c3a9852d0aba13ec2d688da9c0f234c6f488d10e6600240038005060221d42a384fb0b3e16ac2d6885311b617cc2cb855d1b7a1492702c73118b2237c4698de911a22e4646783f7038a2e443344e03919e1cc462c88df11a637a44688009000e001405a88bf0aca1d4c17f8301119a219c19f8bec9c031cc462c88df11a637a44688009000e001470080b5117e15943a982ff06022334433833f121138063988c5911be008c0048007000a009c15382a9067e071445988c105fa086414680168fa70fdc3e94dff823204540b5819e9bfb1ed400b4b6383162efc5b1862c9bf701ec1cb4df984da1a1a6fbc38d0f5a1e126fac005000e0024464873f11e21ea400b4df38f86005a6f8c70d19a937be256859a91a7234c6f6c741119137ae0b983969bd31ccc2ab8c4c9bcf2fe400b4de582de067a6f1c74111a5366e2a98d9a9bc3071c3334ddf8da61b440314ddd81920aea6edc05f00ba1bba6ecc36506ce018a6ebc35706b2319c03184970ed937562d08d129ba714d45df4dd1864a09141954dcf96660ca41348c969b9b076433b4dcb838a36726e4c73501360a6c01c4dc782de066a6e2c1d90da61b4415c82bd02b6018a4a9c953001a002c44c4a95837e2a5268ec6571a390d161a286c30eb5370e19c85ab1a79370630787150f1136fe3d68d1a9b7b05c40744dbb81560a9a597c50b0a1a057c5974cd58e6233526dcc00d001e00d26dbc199023136d637c86869b6706e45654db1881a19d26d7c4cf0c9936b614587289b571eec3b84da98f8a1ff241cc839115d369e16e8bb69b4b1edc3a64da384a60da26d0c4df0b72142a6cfc5ff0bf634a2017c02b005e247c0e281fa971b02d45c64b2b8dc62caa6cec8790ccd366e26e850a9b3316a42794a8b8ab62a2a5ffcbff0eb10ea6173818b0751365e1ea8489082136565ff86329b271f0c5354b7d8ada102c5be86789b231ed45354d8f8ab2142a6c6c7b5149d362e5aa806c9b130b845db4d8780da2ffc3144d8585ba35026c1c5790ea536062b08a8a9aff129426b4d7d8bd6290a6bdc56d1aa935e66228d69175d35b66b685949aef23ec3594d758c9e1b6433b4d7386f635c61978cb49adf197c39a4d6d82ea166a6b5c45d0d5935a60a780990199359e41a883c866f1b3c3b9414b866e052a5e5c33717950cee10d86ae84730cec3ad8239061935961bd8d609ac7121c2694d61866a062c1d3493d927a002c007800d1105324e2d68c929abf193c5ac4d5d82b204626adc00d10cd356600688928fdf1fbc05c4d0f915a21cc31645b18b62343a6abc40b0cf935562058508837706ec54b4d53880a14226a8c80d0fd5353e05784f49a9b02cc07c4d4b8b3e0cb43b846278ee21dbc3728a9e888320a44048af5104e213c05a8543007a0fdc5f28b8d0c4e11026a4c3e70cf1351e32886769a8b193c681842b1581350e0d782349a830cbc6984d3f940a0ddc4eb4d3d90c613d269dc563084e149a69cc07f010607f269bc2ff12d534d61fb84fa9a370bfc68d4d338af21d32698c0b5196a34be59f82a69a5b197c11586ae9a5702dc1534d29801e002c01b4d278c9e1b1c33b4d25807a1102691c64f0ced3486549876e9a3f12b46204d1d8df21a1268dc5650ea134661f384f69a2f0fdc42f84f295e302d45788d129a2b1a4c5644d138a862efa688c0b512cd2f1643b88230cd22f141544d0f897e18a25d9c6790cea09440ee486b9752134a41bc83710d62ecc1864d0d82be176a685c1ef1a1300540d38ac08a6f14dc50f8531141914de2978537140d341e25e87f89a0b12cc2174d038c9e1a12680c4e1080a0f9267fc64f0ce9000e05c80030ffd33f60908a968ffb15c40a147ef8ffa1fba0b1c085010218c20a1c2ff0ea102560b180950286048a67dcab107ca125c24a876c99f333e416b82e3134533e64c382cd131133de197890c8be333dc67c8a3d0be228ba67cc5eb0bde28b267bca551476179c5244cf58a1a0f4c2934cf394a216945224cf18c1e18440074cef894e12c422c4ced99a60f7c2934ceb84662d7a674c8930e76229a673c0cb06ba0aea672c9cf0d722732671c1750275338652a85a51491337e206867a99bb09ac13781b699b707b43464cd9846632643574cd799321ab266ac6b511fe08d2669c039006a149a668c37b070e2702667ca650d722972666c73f13a1332e3328a5c99931ae43324cc78e7e26fa662c66510d1) (ReplayFast.packedGroup 6 0x16c4314862d097a05243fc4de38c22377e1c887849bb31e9c6ebc7171b930e3c3c14dc58f5a2ca26dcc941001a002c00788a69b3f302c56a817901d1239e14b829911cd33563c6879b1409223614c8657052e247414a8cd507b61a12028c051111a1b126c5c0c3019604ea694c4df1bde2eba49bc937001a003c005887481a302740684005800a375a690c0051bb133b60028d9e99d700146dc4b2b800a2caa671c0051bbd33660028d2099af00146e24b2f800a2cba669c0051b91189e0028626997f00146944cbb800a336264cc00519d501ce002807298cf001465d4c65800a335a029c00500a501c60028070806b001401a4075800a01d201bc005006d31760028cd28073001401c491d800a247262cc00519d931360028c668dd300143744c3d800a31925afc00516bd2efe0028c98975b001462e4ba1800a2eb25c8c00517412d5e0028b56964700145914af7800a2bda54fc005153d2b0e0028ac280c700140314a9b800a2a6a549c00515252a760028a9c95e7057c0a98326952b0014398803700721a22495c497082123c62b7811091cf001439988e691d7122423a48e78aae334a471c73f1121237e2e687bb0ed9021e04380169077090c11a4087810e229c1798e048113054c09d408790761ef41af8089051a0a2c3b7800516ae1b64043815d0ee1022600287bd06be02241e548db85760afc17b81de91a3195c34648cd8f4a1db21f8c33f0ec5070e1fc83f1152906f60e181bd152d232e3c5874e90ab02d442a48c99b162b2a462c6570e1e316245fc70b0f0522ee3d187828d871b0c1a0875a916f1c74324485587ee2bcc68a48538ae61d32418c6090a49147e26487228a2b062c079449f870a1fe211dc7ad0e9d016e2ca84b50d590166388860b0f110066341852a80131d6c003c8a5107900160048007000a232400c8e04804f18cc24f803e804b0fac54b40198012001c002801711922e444648de3001200140038019118a016c0128027057a0be443a82bf065a14543a5823b1bfa23342ae8bf911b6227c0c5879d00b22c941ba83a68a2b232439d873f11d623c463088e688830d5415f423b8032231402d82c5197d07ce2d5875c80fb1ed43a64059907a2294495875c80af16ac27a4019919200646f1402984760e92011c79d0b5a01b200ccbbf117e23240048007000a20c46fe8bbf117e37b400c80e500ee23344648057004a008c0048007000a04440bf8de502da05a470a88f10f0a1e243c58029178e016442a402980322efc45f80e500460094088816d00ae37f46f68de51c2a23c43c2878b0f1200a446888db000a0024003852509ca214c2d0816900ee232441e88a500b2232c036889f0f42381202cc05b00b2002400380051c260caa014c057004a008c2ac84dd02223794292401991922e445df88bf000a002400388c91062016c5df88bf1bfa37b402b819f03e6145439a860f00fa001400480070c0e214c67185e511b6232415088cd117622dc01480250032110428688d10b421cec47583011bea2a84327886711c6237c28f88cb06ee0cbc41b882519ed147e02d805900ae0e4c3c183250f420dca28ac0250046145428f811083e707cc464873b11d637d461c41f39bfa37b402b819f177e22fc46482a100b200240038005113e0dcc61e81f31063159470241f39bfa37b45df88bf119200940118009000e0014220811101ae38146fe88cd067e37b446d879d177e22fc4648009000e0014626830111a2219c2d68c51058e22a4457882510621f8c15281f3058537b670a88f1000a00240038ded11ae17f45df88bf1c3e232439d88eb0f5637d43c04c3d9bfa2334464805b00b20024003800506ea0ddc42a8323187a1e2270fc55f004a008c0c980e502213876138839c9c3708c41c9832a837707040dd4d2b867a34aa70cc7af0f01379e0bf8110978f0b1c1bb8bc6987b09ac03e8711046d2efe4648009000e001470288c91bfa23341638009000e00145df88db1bce227c70b8c3d1179385e19f80b50b5a150c69e4c3d9c2e2322495c8db0012001c0028c3d1255385e6268de29bcf002400380051bda235c70a8de711e1385639f88c8989b155c6264e13846e1bec00b4bbf9192384c6f14863816a14d44318bbe9c271574464874d0f562e4269ac5471a6938462ae8da49bfb23246fe8b90855302d41544e0f8f861d5268ac1c51a2938363ee875a9c1707bc34646f58dea01aa704c0930245381e26f850e989b13746264db78aee36da61ec009000e00142d68c3d09be22f26fec8c91bfa381c1c7839100fa183c6f14e07800a001c00488c91c0e38143d687829bfb381c6fe87809c0f23240048007000a37d47038e049bfb002400380051bf9381e1c887ad0f0a18446f14dc3816a370a702c73b112537f63d880169beb37d40048005000e1c2400b4df580fa001c00480050e0e005a6f9c3750bca1e226f4c7a50f01352e2fb878498b308c43574c3d8012001c002859f0b5a30f445e4b438df22d22490c17b02ea0c9a469c177021d016e0048007000a016c449873b11912306146821880b72304462829500b624845a188d300b2015c3da87c306dd234e3a7805b8012001c002801711a631642b087311182231417b855d0e962324179805900b62de42698d4b0e561a1c130828e9a971c045c84d318d0a3316344870503dd))) (q (q (ReplayFast.packedGroup 6 0x174e45085d29bfb22846fe4e1f9142387a002c8a1000934864508d2099db22846764b2b91422caa671c8a119c533664508cd899af228466b4b2f91422cba313c8a10c4d32ee4508cba9933228464c4c6591423192006c8a10019002e450800a801f22840074cf1914233c2626c8a118991ba645086e8987b228461e4b5f91422d7a5dfc8a1177d30fe4508c3e974322845d04b9191422e425abc8a116ad2c8e4508b22974722845d14af791422bda54fc8a1153d2afe4508abe9587228456140439142010a022c8a100892ade4508ab680c722840314a9b91422a6a549c8a115252a764508a9c81130ca4191817301113c963818f23884a1a2a790c8a1197e002c007800d00721a2a78fc70116ea1a142128b449e3b1b243584f1b914217142e080629e3313742ac850c9e2f1ccc27084e3057a072c01a4f15849e078a789c2dd1b753c463d78c949e1f2284690876f1e1b094415f4d599142003c6ac4c439142182c3068c429e17228462686ec9e131cbc783c4970932143a70ac8a103b2373433c84971c293c16535838113fd191e323864b09221352781c4e901d138864508e209e03093c0af836e9dff094c12882c09dfb16b461a4efb9142115422885790085049609280a69df3228454986ae916f1c6c45b4d5b9142003c6ad4ef7895e13942ce8ae50b2a3bd60a98eb69de7299c3cc8a4e9de31e6c4ff4eef812e03a2776c7310d123224775c26f03dd3ba645085cb0b9e018a773c5c10b353b9635986ad04d608d2771c6ad0d62197c770c269046937d64508df50ed93b7e450840b1aaa19d433c8933093209440314edd85fa383a76dc4ab07b611d266ec1cd19b93b6638b87889d6f05c475b4ed7825e0ca276ac4230a45382616c89a282cb161c2c181651c113b4e38387809da3039c0384ecf82ee029a6b1c4a31ac53b3639f89bc9d971cfc4d1485d90ba21ba764c73d13593b1e0f482149d8b15742914ec3849e0c8a760c74113453afe24584769d7b05dc1cb4ebb8b3a16540a981389d7301742f14eb7813e04e274fc8a10f0a3a7c3c04eb5934e268c4b489a51d670b441bb8d6099d722840058cea9d63324c50f85ab14793abe251848709ad3ab61b6859d0b2a054c24a85e296c7150c5b14515816a0b7428a4eab82b60dca754c32f14053a9e30787110f013a9638987829d472284006800f0016227a20ac45708b2123c20a4ea184c6085a74fc177156d3a760e28af09d37010410c4e998082085a74bc26f197d378670b896a997f228465f41bd85c206f244bc54f112d177635d8de08bb322840a780628553176402f85dc837b1a4c154401f803e06f20e1c01f038535963ce8d649ac31e746b04d45969635122dbc3d90b6d06ce39881b299eb138467a489785d6225a6d8c6db1b6135ce3cb8d7298b31cbc62c4e958e0a37b271ac7911829336e32d8cda9c4b197c71248d18e162342680c6531a01350e1338d428cdb19b471a483b835220ea6dec09f1b7922ce450800d0016003c4594e9396fe3a46450800b001e003448e4b4591422d1265fc00d197d3a3e4058864869f0d3c3b84e8d8b5a2bc262fc5ad18bd3a2e2d6885c9d130cfc743c2c705493a1614d87349d07137439a4e818a2e1d3273fc011019939f63c787589cf7304439a4e7987ce06e433c4d49837235242794e778672383273ac0b505960a9a5ebc33f17ad39ce19c875a9ce315c4737c3010ea539b60d881ee9cd71f0c0a14e698f5a1ff2733c1a903bd39961aa87729cc715bc2854e6184661aba572c4e515c9372e19f8dcb1cbf22a43ad4bd583160cfc4b2c3a70756096413d495f871a1e0a4adc7a716b922864ad8bd512ca257c3d488a09cbb144428584e10821396e00980cc9cb315c43a94e1785ba385a72bc219042e069c0f14e5589d21cd2493c6c90ed916de20289268b6b004409c4343868616dc3ae43f38b6a0fcc2794e5389d61cd2552c4ed154939460e982be96ef0f9c5bb4e4f96a6015a726c3350eb5392e23985949c9308d435a4e4787ae1cd2722c7a50ee1390e1ba8cb49c8304dc1944e3f8d72199a085c10b01a9215e42b803e9c7b16ac3ac4e3b800e0e9a71cc1370b3538de1ec84109c6b0f644954e33990a07ba051c0a301421cd208cc119022e025c0774a97837e2a5a718c0c90a1538be19a89be9c5b0a343924e2b86c62a4a5d8c693038a2ec467b4e2986aa0a541914b9f82ba2e7c713c013019d389611986b29c2b0af415c815b1c29388e14a82b91c430d441a980629c3f0a5c32a82bd057219dc33c815b092e385612980629c270bdc17c80429bbb13742ab8508994712640af806292830a546ee45fb884e2b545a4868b1912038c32d803682d713444a084270ab6328c70a8e1f1c26388420a836d092e388c2fd8db90bfe19140b585288bf71c0c2fd84b69c471c1434582610e4d38864a084270ab613446518e131c3e137456a8c0b02f217ec6dc8ba7114e025c2854e1f9c2a2504213855b09a2328c7098495172e173c56a8c0b00c605e431b85fb1b7209fc5ca4e159282109c2ad84d11946384c22c864f16962de434487051b7217fc29480e501ce010c0f480329c27005427383d91912148c344870519d9174e6fe85d3187a2d5c702c3570edd37f63b8876d06b22d5a6faca9306ce1dc26f7c4d10ace190a6f6c1eb0d0d0fd636083f48293) (ReplayFast.packedGroup 6 0x31bc5e887370e76275c38082df024a05a45fe8e8b939638662fe8e1897fb1cec6198bfd0d1930ce32d8659114d2ff639d89cd18de109c7c689c30cb60a5c347854b0e9222545758be51ebe271230bc65b0c2d2cbe3808b2f1392181c57c89d50b5a27145fe8f8d0cb60a5c7414bfd8d1a3dac5724bd18e761cdc4eb87010d2a1a2a597c5a10b4a27144ea8ac78f463d3a44bc29918de13a439d88970b0a25ac08d80bd01c6029a34ac29918de13a416f873b024a273439b89d702d2109c4e1868f0d2a17942fe86070a4214644e589c90a961d2444a8849158e225c2c2896b023602f40534ac78b3e168456389c48d2b1cec09289cd0d1e0b7c637873713ae05a457c89d506de25ac2a88c17112a21dc57588a50d2a27141fb8bbd09e6339461085ad0f5e272a34ac29918de13a439d89cd01862a844e78ce517a230d21b7c68f18de13a439d80e30a4a14b42ac855f0e9227144e5889507ee3a2a16fc3a10e6e1cec4eb870118de0b1416f82e905a6268c4c486950d0e1a2c39787310cb63e3405e80e3014e0af415d81d502a22cbc57c8789062a0dba597c5fd0c2214640cf81128d2b1cec174898905be268c1d082d30e6e275c63781eb03d21a5439787310cb21a0445380bd01c6029c29581750e8f183c65f46958e760ba44c481e903d60b7c4d183a105a61d1c09289cd18de1cdc4eb81690e022d2434289c31ef63e343088aa701ca13a405e829915f226fc29280a713aa0cd42ac855f026627147588f6d04af0fdc61941258e7631bc39b89d702d21c0432786870d0a10ac09282c505be0ba44d189891c2a07a414c88a682d31e6c3cf89d5139605262fe8af8824b31bc3278b790e6e1cec4eb87010d0e2d2c4e18901127e231c34a81250bca17f4308860713963a445a289c90a96095c45d874913aa225444d85a5114a21cc31687590eba060c11f8148824b31bc3278b790e6e1cec4eb87010d0e04945a28788824b31bc39b873b13ae1c04327868508561a1c5a583a10e86049445381e90362069c0b489a31c3e2b0433b830917fa3c9c36e8559165e0afa0b4cc6f0e6e1cec4eb87011696193c34386850856049445381e9008e069c55389bf15f2275434a89c307421d0c15083050cee2b0c35b8a8d1cee22a40548b35182e25ac072818d021d049639d873713ae2be44ea870118de2a9c4df833500ee1a54327868508561a1c5a5801109d2039c0f785250a5a04943a489a3112a3e8441189cb02d20a9c2af89c5016a25aa34acc6f0e6e1cec4eb87010c9e1a142158b790d0e2d2c4e1869513123a540f48db9114e184427480e70a4a04944d18fa11c32272a092c64f15da076414c8ac1158614140924fa18e761cdc4eb870118de193c5bc8e951b722a9c4df861115f2275419a868508561a1c0f488a71f422094454875d168e008c2cf89c9138a04cc5d74fa18e761cdc4eb870118de193c5bc8e951b722a9c4df861115f2275419a868508561a1c0f488a709d2039c2928b4b054a06e43c48fa1107a229433b86b715193e861ba8cb512d615645604f9f8c9e3a4a7cec64f1dbd3e6e52785a514853e6600580169f2f0ce47398f9590720c3a76ac5551dbd22ee38488ba9b77155476a4a9786721a3c1728c17112a21dc452882307ea0d145e58acb1b762a5a7c9c50d126603326f4c6011bd12fee79387490cca14b45fd4f918502083a7c7c1b5192d3c8e38a8f229f1b10ac01c4f8b801e005a2a2c5490a8a25c27c4ce970d11332e35b86d919953e1e61f876c9a9b07345604ab784c61ca213cc00b001e22420fecab70d0d00a6014827903f906160c28d4c9f0b13a427388909f071c0c3828cea9f031cac391824d051d3dfe38088ba9efb1c043d887869ef710ac216800b00713de60ab819a9eef003c005800d11ad3dd600580df801a005a048c09101bd3dce41985a51a1d3d2619a8d611e9220f27b8c15d019d3dbe10b821504920a4a7b6ceb10eb93dae32d865900693da640588ae9ecf22943ae832d05753d96252842e9ec706e415e4f618e2a1c5c6754f5d88523d727afcf270e693d7638a86849eb7196439a46f799e2139c295429188521c5464441699396154c637414d89321ee414883c70786056417f8063048e0c9c191814d02d20a742de813a85231264126806302a62bcc192825f05360a4436482368deb1bdc37a4f5987221e0a7abc0c505750d6e1ae835b00c53d4e7a985969eab137c5d78f538b2a04bc2358062874b0e9459fcb3f054939163e18b0a8fef155c60942eb86ae1fda16cc5cd1c890b4e16c896f05a625aa16cc2eb05b227026e3c64d1b8e190a7a7cba11e863d3a7a8c56d18c12d1e3ce8b469e9f1dbc3b685d51a413d360e686789e971b4468186871db606bc35a4f49914a20ca7a3c1cb05713d163b8876d1e871b7c6904d058d0e34143444f418b9a233279ec7170f05337e79e836506ce337a79ec733057e3cf42808b2b0ee53cfe194817302753cf639980cb057d3cee37480631e7307446914f37869a0d2c0314f3586b23cce1ab80629e631dc43b6835916553cbe22f87f899bf1cbc0318b2b19bd3cb63d18f2917423cae1ab8c4c9e531e8c6fe45d38f76174a793c4dd18dd08f639e8a32805308f40144ee18276018c0b9835704520c8a715c31f1dc122864508e2a994722846514e139142384a711c8a11c45)) (q (ReplayFast.packedGroup 6 0x40c611686b2a01305ec804502f8e6a0a7414d8c5ca05b40b45298a6d0f3e280a816d02d14021e74528502d8f321e6c4fc5001852a4002815c17719d540a64f5806d1371400e2759002a04f1cd465e829900e1400e0098473200540965358a4f0f2e27fa811c9a1137a36244c2502194aa28ac4de8a0516c62612803d00714d5407e2df8062a03b05740af82bea0370d6c0c0501984e21e02299c5490a6625d280bc9b700da27a2778ca671de229a280aca390e7229b2809c339066a269a808c9e5102a27ea806c495201a105a807c35b05752ade1388ab6a01b137c6cb84110026400a805d00b14a61e5c501500b8f221e3c4fc4dad8f8636b2801d0030b39402603c817318821672803c9ff0f2a299a802c75914d1400e0a981730271400671082be91af235c39e8890995b13b4656800a9fff2a947f385949ffb002c2568e3989da38e27fdc60718dd3fe66228557012e149a02ac29900a93fde29585230aca36f27fac4db096d3fce38c8e909fe312241ea840e9fdf00ec5364fed861e27aa7f5c9bb1b0a260a7f4c32f061d36e613c873f1b7129de53b8db89fcf31041ea80749fcb3e342934fe3976226827f0c3d3085d3f362b485531f993f7e4ff879d149d3f7662e8c669fb714fc5174fd9801e3e627ebc03b1ab129de3a08f7694e729cc4e982c7140129ce5398a769fab17cc63a4fd38c163f462ca8fcf89d613b403a4fcd80763f345374fa981323ea27e6c73d146d3f2e27584ed00e53f26661875a9f8f0a6c7b64fc58aae3f0e4e8874114693f065338a690f1a29aa7dfc519085d3ef66668a6a9f773e947dcc03b0e7e274a7dbc22f036d3ed61c9839500193d5e7ab8a689f67330c5344fb19ebe29a27d7c27104d21aba7d4c14f02713e9e7d38a6f1f5229c27d6ca251f5727a44ff89b7149e36144bf4fa98f32295274ace9514413e9e7d48fa714d93ea63c6879314a53e9e3c78a509f4b00ec5374f4785ee3d1a7d1c2f705713e865388a390bde294a7b6c65b0e693d7e535878f149d3d5e535879113fd3c9e7938a3a9e9f137c39a4f2794aa317c5154ed79c2e25ea763c5ad149d3a562d68a4a9d1729ac39e8a349c97392c74589730a76287a745c52f0a6a25e2725ca2f1436150c4ba4daf93aa35363a08a3899fb3bcc5344cd5951a1d644f985ad13f131be01d89d30e8228da60dc03b14cd305e247840e97fb388476b4bfb82ee05c41954bd184da0e725dec171013e03ba5c1c05f00c20dc259ac4eb1c9506060ec82ef0581059e0c0862d02ce03da13cc00d04f12cbe3e38dae96430d94370876e88830a542204a9789be34a445dcc410b35227666a8a010f2229ba44dc3fb08aa121c1f2489780c60d6c7ab489583963b1a3f7c4d117051d2638587888e771cd414b829900711cde39882bc8d2b193c53d40e789d2039c29546818c9e35322a5c5591c610dbe0ea82c085bf148c292842d01ca33aa01dc73b007627420b5c0c91e3105a632786868297047467e4125884e1a2a01dc7370e76275c6378701007627043d88b4f0f063d641c78db880771cdc39d89d70e0231bc0b4812505be052c01d816b0bca17f4308860f0c0e17ec4e58b45139207ac13388bb131227543408b4906de270c2a58c828d03169439d89cd0cae30cc4e78ce5186a372c45189a3108a225a0b5c14b0e6e1cec4eb870102d61a0432d86948e8b09b40f7468182d61cec39b89d702961c04340869583de09b43c4454b8a962c82340c73b18de1cdc4eb87011692270c3408af913aa00ec0a582df024a27340b481ed036206bc006836f085a1a5445487590f021ebc4e585ad1d06271234acc6f0e7621e459a8bbd0e9227142968c128d031cec0b589890e6e275c57c89d50076052c16f8125139a31bc0b4870100ee2a9c0f789bf0cb606bc5a489c306de372c72689a3115221e459a8bbd182e27144b580c917f50dbe35b86af19c905ae39d873713ae2be44ea803b02960b7c09289cd18de05a43808901127e231c0f4816b154e26fc19a874509d2039c29585250832109c34086950a5a270c4d1874906de225444d896b114a2a5c3ad83ed0d6e33946b587f08e8b30cc7c6868482d7052c0f481eb0e761cdc4eb8af913aa00ec16f8125139a31bc0b48cbf1ef62de468e872f0e6230cc4e78ce50a56148c04b852d0e92225443b88a51c7e1d6c54681b9065a0afc4d1403b82960b7c39d8125139a31bc39b89d702d21c043a286910d1e26244e181eb084e2d240b58d1d0e5e30cc4e589cf0b4627142fd8af90a56275406b80e301ce3bf44b58cbf1152062c263880501ee12dc01d874786da11522fdc6110e8d168e6058ad50c22183c675414b8e7604944e6873713ae1c04637814b0d1e1a2c21389c282971cec59789a30e6e275c5e8870117fa27543d18783186631bc57c860f0c22002c1c989bf065e0dd430389c90bfa272c2f2808f0cae273c16f8125139a05a460d89c502961d242a5854f138617ec4b5414b865e306c39d8901127e231c44a889d166a21dc41187e3106e1774153814b1ae2168c3f74c1b8e76240449f88c70b42150460d883697fb2f4432b873b165e268c16f8125139a31bc39b89d702d21c04672833f151a383445480a910f22cd4345842713861a3c5de8bfb13892f4639d873716ea275a597c7370e76275c3808c6f17a22ff45978e8a97fb) (ReplayFast.packedGroup 6 0xe446ac4f95866a39341bb8f9483a31b940e8867aa29b27cc4d38bef12dd452e2578476a29329340c5897ca28f293c51289ff136e14544bf4dfb80f237ea8a2c9cb138a268c689896aa28712cc25783e500e945063d98dde81bf003c06f4ef789663bda89fc47111fd44b6671912c822f05b40bb8116a27b0bbc0e582c0a01f0bbc8074ea3871e0e44751513b850e0f0289cc00f1ee94016454900497c7017c24c8be2a26f1e8c87f5135872a01c4879c4ed21e544ce36e86e9025e436a866c651219944c6245859ca25f1bec363912c975f2ebc70381731f5144a68948baea25b19447d786af107619ea895c29d2121437e238912b21be2a427c8c4711f2144ae5df90cc86770cd445288351c9a0c3435b833aa2533ea47035127943628bc77e8a38a19300340078868a123162c8644a63a122298a892c07900f61c1c1cb878697bb40ec0078bdca24727ec72689e4a24340e431e8e9521221ae472689f31dfa27e288fc2fb0791435e1c98c9900e5016e32e847300b53b3e50b90d71d9d44763038780920b13ac4825085947242144fa881513bd446e0718034a23327e440a89e2838702bc0e151179526172488aca9d0ee1444e28590fd222335a454b454f8a9e152450f510f845a3902886c13700e9442e2b785089cc711cc0394c9f89be398a5fec12f193e2ff27c8c8ff1ea9079e0f38f90a21325b44b788151305441e3de8775079606545ab4e318ade38c2882c29b0651440e3348ae71d0d4406134832497c716545f18598a1ff170c5d089270eda2d5c61f8151152e381a4a9c00f12a543f626f8508a1d70214040863294ff3cdc87545dd8bba29fc1a250fb8eb239cc31e422b839208ac12a50f985f606641e550f78cba11cc47f4ecf93b620544f84a87853a2a1c767800a97fb0a545fe8062a1eb139409b829d150e2cb419586090462002a64cc65f05363262879c29d150d0d0e1c183429eab3c6c7aa50f1852a388487550ef8d9611ac26684070b82126a6adc00b1ab543b66908772a1d70c94191812f21d5241632e8904a1d708b40314e6788d6126a24fc2431ccd0d0e1a1849ea1d313442ad8642a1cf16e46f74551838a38fa2a2c54512e6154450350e58186381a871c0790bf20f8253cc56f14f1438606282c094f3137c53c50df82a6167286ec3390619436e78d8baea1af435c50b50d988ee38e286bca070b5a2832863d0c71fa543563058ed2a1a70c74236859ca1a31c1c3c3435786ae2a7a720c29d1c81433e73281db153d430e14a813721862a92233c4eb0b2e1654097846700c52a1e09b8aa51ba20c942ce8f1b203e057c24585e2912f2a1c03a42f185e2225a6acc00b1ab1407e2dd901e9d873b0c0ee50cd88e21bf4356457f8a12143c064857ea197170480050c99ba23c6a863c46d00e94316236800e9d73018475c50c38b3a122c71090c196660ca41348236a17f13ac00781350b3942f6500833f137133466688d3ea0e7011c839458d8e6616346e850bb9c420a5484150b994ca26d471a89fca16f00e401a8528a16b3cdc19350b38ec629a2855c60b0c1a42aa3cfca67149e1e7c4ff50b1a15a26ea857c4b50e3142b650b8a29133e296c52981bd130542ae79e800ea153272c2d689c4a123424452650a78646097c1e1500ba01629c452a879d14091e4e3c98a6f14021e5c5284793a14e1e543c989f8a14f29543cf8a04a14b08dc799c26704d61a321a5c9ab038a263a13ec77308023cca113c34b044e09f2394c4a7096a1ca202dc4eb1ada016c830800e984f1ea462a41b5836a1cd22c9c7310b26309a63ec29b18f9426614d9098a14706244b250a1826a0caa84fc29d0e69427614d909aa07b40f44cf509b80e601d40388ff29f6f1ccc3978fb6a13308cc195509793f61ae44fe5095881a4002849c2950e693ede00681e71f6d42462d68a22a11f1cfc4e24f059e0a2742846c1350bf216627dbcfb70019422e26f904d0a15330603d8cc0a113137c8268a97188201e47d44fdb9fbe29a229bc53714123f6c50d5087915241fc5345085a0de28e2763cec714d1420e15f82b905f2033a840c7330b3635b46124d4b8f56352a809c75d202627bc4d28e3513b141fe3ae901313c6269462889d8a0fb404c83a89a4a0f7276c1bd89f0a0f30b344db5077813e00d269fcd3f13dd2c1e2728b068c7b27b44f185ad13b914f60b8852a8a6718f41e3431186723b2a02dc47100b509f613e8254860f0544612420f808a0c1c107425b84b628dc51385351301096e2998a1b0a7a25ca112c311061e096c1125075867e2762839c305021d41c63cc8ea282c7058c4a8506f945e16b450d506d93fe0ddc4e85067a0ce2712835ce9119b62472834c0970069419e1bb89f2a0cb0c24488506385de0af2830c6ad04d61aca172c2cd05ca25aa82fc1c9036d4176478811505f6067a82dc78920aa165282cc1d50571415e2f98c12a0ab12bc620505393b20e044df50518a4e025c62e504f825204cc8278062a09b1654826859aa09f34b4038504d82ea3ea2825ca511302150c51350498e7e2752823c73f139941164f58a5914c228544ce8a6d140226e435c8bb0a087154c59d50419b2e104424a8594a07f27b41bd8a02a07b07144dd503b801604e281cd0110eba30d462d4eb59d6a26c281bc2f3057540d61c9860b001d40ce4e682cd1365)))) (q (q (q (ReplayFast.packedGroup 6 0x4732491c3391ce9238605a82aa917b017c02e86f0877b0ef4880410b853a04dc00580a72202056c085489991c2248c4ab87f8911f237448f89550ff121d624c86ec90d300e401a852a90cf3f742b288bd10ce223c434889910ea06f4441521385962fba908c2fd15b1483e24c8674a16b01e403b813500e242fc11b848b216905363dc814d069d3afe2d68ebea41b19547425101a2020ca21f1c72d0e46099414743df87c60f7c85c520b8e7e270a8f8c7b506ae37f42e48b569d2b1ae44da4c7b98ba03a463d4de19bc2268a531c75d0eb6298c35c8e94a17313947fb859c9d7f42e477e8ebf13f535be14d8d6e9d7f1d6471a90b90d7226ca211c4e50a4614948f884231d7d48269048a070a8625c2904c53f0a9a25ca903c30116d5481622c8457091e135a901c9ef1a7e28ac8d08a54a403278c50f89f912f226c41978da6a3ff27cc4b982d1138936166c289daa3fb32fc7b7516f945645bc52a51fb846e0c9a75fcdbd09b7167475f8596896f165425b85c709b50f6622b83d9082947e6255859ca3ef19d43b984031e6947d62e48a9f165647ce0eb8676a3e31394291852507b636f42ce5179a2f228128f7c265042d47b61298372a3d7125c20b5117a22e0d5a8f4d1db2061479e17f857aa3cb0bfc6c14fa383b23e8a8f1c7a917c123de47b8a68a21f41245384bfd893e077c1278e4085d70a541aa8bfd221e0bac039807107392ff654f8e650daa2ff289ac60d2269478602f91e0a17719dc33c84972176478602e86eca3bf01740ed8ac2a11f423c51551dd85ee3852867c6510d9e433c33b51db8b1e0c9a8eccdd1046d45e68bc8a70a3af18348aac3950f0936566ca83f08c4f1e8431391551e690d5e3b683570edd435e1ca91d69c37435c14e81371c35475e09a909900ee18348ea913491670e4c1ca88b2a3ab11cc85f50d78e2608c486b865d23a711cc35a4fd38c1601642388711157a3f3c7e9859d1d72459c18f86b0a3a33ae48b34e538cba394a8e7c1c30549473603b81350b2e16742458cb31d72178c194815d150e473423b8015046d4736239823300e1472e53391b98f62472c86a8c43229e46e28e5c7b10f0a43548a74f439e86210a8e4c7411399343e0c58d0ea38f0bf43aa464185fa190476e51c5940a369c4c251c38e5602360468724a383343c3ac4ea5871e3a92707c2ff0af2383a6e9cdd3130946fe3a089d6a37b0e3c8dd51b38016003c8d951bb8f5246e63848782a36f002c007800d111d46d616e896aa367003445e4003858e3a1c15381bf0005466e8cd8a3aa36325e43cb8984a35f1ed48c651ad8af231828d5c013002a0a7a8d4c49309ad469e4bc879d12dd42764f9879d143d2f4e05b8bd286871e441a14bd58f3a2f527a5c0411e9504f6008813ca0bb0a7484e414d829a3232134c70b223a195c45f8b4f0f0218441344faf8f762c8461e8f4484d32d143468e9104d21ad47d7848d1db52f5616e8bd48c831f1c3204bfd97fa018a543c137150d3d2e2b7905c9e931e747a44ee18cb63d2a09ecee1027943062b48da4a13b1cc484e50a78712429a3b5c295218105363b5814c9e1f01847874dcf852a373a86fc60b21bd225e7e78896a113141c84448558a8e21528c8c0150d0114562a185149ddb005477650d78e26435a8a0c60322813fe62718ff8a0af154c82b4ffd9ffa2a92801d003166940d60bd90349e8f0a5c7a34f0b89323c2a66ec65519b93b9e26f8ee69977197c65d4cd18616334287ec3a123213c562f98f1483a319540e84fbf8b8643f2539c2a114e536c62588fbe973f141c5cf43198c9e36c2183c319060d23ae1ea88ea9947094c6514e9b85f63a6a866c08101060eaa6a3c6cf1a8d41ee36390cc844b024c1124d85a0f628344f889a91b0a25c2830c6510d9e19d48308676a34b0cbc74351a38e5e13ac56051a1930a26f46c28a0490c7218c4de516fa2de29728cfc79716c546763968ca709a5466e4fa8797145d46664d889a70f2e26f26a0c9c51346272c6a0896aa32f287c3c78a2a9acb20540038d64a32b139429286510d8e1cd433b80a1035642da8bdca2b140a26f48bd8a709cf3123433a4e1f83a6387a5e4c4950ce914d62bb8e00855b02d429a885f104a2f2473c82aca3273fc46bb5191a3060b444b4518f83a62b02830cff120c220ec359518d86021d3a8c5c2f91b054626454907ea30f37ec3c451858602360a640cc8114353c56272855d0a4a3b143d58e9e82871f142bb81428c830a3410b8219034e3c540f183cb04a219028c1c2c7059625ba8c0c8af0fc63aca8bbc9f320ce45dc4e2517f9c2e25b276bced7136545f650291791379053e04c814f019d45ee52a91799c2e26128bbc2d11ac145d624c84910e5945ce069810ea2e3004c276914b0b393eae8128f05944a3c147d5516f937a28644d081bd130945b63da8b21153e3d127a1cf430ee12eb60e58baca2d70b24170896a82331f142bb819905fe191c03c8118a2d30fdc509503f93da28a45388a531306280c4dd903f1b09459e24c86f090c728ac51d88631309459626f85b90ad214228b1c1531849458624384d4a2bf03b4053515d87ee286247bca35144a23dc52750c9801643228adc1a7006d45660bb9157802603a28aac6e30b8e1db28a9caad1ab1454616489b89deb165477a859c838702dc0e1514f871e) (ReplayFast.packedGroup 6 0x32363418726977329dc0e6819d23e20a6c0fe838b194a2ee21f0ccb307c22c1e02f8cb094ef067453f8a770e06464c342859d0852443253bc19d23e207340fe838b02ee04d45dc859d053a01c41ed8b0718e906760ce807b14ee1cbc32c865b0cae01d409b8aa50b3a122c646909f9d7241762f1823702be3902646c19d14ee1cbc32d865900ea04dc2ce8aa50916195c03d8079039a3cd47208c97191a0e727eecfdd14ad29de6528a769ccf11c47334a779f8e29da7eed16909e5399e3868abc99bb01ec03c839c981308a41944a77839a06747e785c90e6a434c03a419d833a1cbc32b8a7719ba04dc44bd131181106760e68897053606740fe838b177213947e14ca589ca31d25dcd0932399225e0e68897071607f24aacf8d18e9225e0ce81cd03fa225c7db895514ff13ac276841692ab04d484989550b3a0f6c82e4897826a0d6403884ed112d07f63b48b4503f9225e84985970b3a32cc24584730bc6105c0ae829d22022a1a0cece67033912de1388718833b073425b829b033a3a2a25bc4b70b9313b484f44b7882e13ac39a8bb9063a17242ce8897194907360e691f121e631d4272858d16f23f1c53f84b69f97196432d88d694ff1f0c8f890f314fe105c2758bb91d7242d43b4800f08420a1438291c2983f03ac0d1817c896f47c48798a7f082e13ac5dc84b707b642fc2ce8705025e1a1c2f18261093212443934bb98b2a165c09a876916070f6c01c4a7fa1e63f747c486f9177e3a4448e812f1f962c0a25bd1f11d721a2434280370e0a3a5c2758237026a424c6598326839b073485090f31f86139425b8079085a148c295856501d112de7e184e51f8e07348508fc321e629dc53f8bb909ca3ab460f84b70b2d2ee627290f3177247442ca8b350d4632644344a7f89ca4284879920d096e3e342cb8a7f1f6d3bee2128efa950b10a45424a7fa1423e243688ce314fe04bc57987330d521672850c14d1fef1ee45944e859cea25e2652c3db1f6d105e01b80390d110d3e3dc834e839b07347e184e51fee105c87991d11d5a16348508ca51d0942867e184e5082e43cc2c681cd1d5a3fdc8e88bb91d0b3a1460fceb921363e341f2848b0bc642945794bb9a1e613947ee88c50b8f003c0068868882f3f0c7fb84e5039a171c79a8bb9085a148c2958561183e163420b4bb98b8e13945dc8657181216325dcc5c717720674604829b1f1a3eda7fbc4e5154a165c25b858d8cb2196c43444b78e6a0a6c7c68ff6882f428403d80790b8e2a7c20b858d0e6a0a6c14e905d228610a486284b6a14332945dc91d09fa328ac50c89bd1342261442a8a5c9f1343cc7ee88c5001e003401c8f889f6f1a24342826f0e313e7e0f586889f133e248354e678cae33742e38c0914ed33765528a76990b1a1c0f681af21423c825dcc5c71e6a2a7c2e48a93045a47a253bc65b120b196400b489795262ee23b4c6891d2e1a1219bc42f098248b20e6c64f039a13949068735053a21a47c686890d0a42e477681eb095e11cc38c41cd8c9e0cdc3e590f30e9e073403c807b1fce464c3b484251a66225c74984c1034e1c3485d83028ed31d3c3a6857b219e0be48c68cb31c65073619b87cb0e9e43cc32787691a66073418182950e6a13ac53b90f1120a10249074a778c9e42ec0e9909a920b43c420486d11752399a0e6c3370f9643cc3b4864f17c2321475c8cb3120a21d433b8675039a0ffc84d4905a1e63f7463e8a7700e610841ff8904990b43cc3278c85246204d453b8fb703d648342ca868907b601ca642d0f31fba2cd453b8cdd00e51da63a7874d0c9e15ec17c918d0ed200542758bb30e6a100c91a47698c9e10bc9198ac0866f193c19b807900f63f9c8c98769084a3e7c2548fd1222e3bec5528409112e3cd46424fd18c9e47d40f48fd08ed301ec3b49117219d464e25784ab0d09445e2e38f351c65433e552859509d6456c8d14fe78d0e12cc34447698c9e46448fa8fcf154a165c2ca812f08e23f9c90c43378c9e464c9178769219e0cda3b4c64f0ed22a7c90a858d07fe417439a4769a46204bc595867523ee1dca19bd1170d9e351c19b876911f6476c359522f8c9e47d419b9231026a04bc7f98b2b1f6e19d49068ffe866f1b3c19b867523ef102479a51938c9e48bc91b91f7219e464a91bc64f0b8e2a7c2c68735242a48d62078fe11dd947de3278aa5246204bc59586770cea47dc7f09233a2b61a22918c59907c2122473c51938d9e351c8c98674a45f193c8c891f5154a48b423386e523ed48b621780370d1146d687e91b4a193167409b831d21921cd27ecc3931f6a3f6229ac7c10a6948ae25584509ea701842dd8f52a453091c7204fb780ee01ec7e581cd1f6d46de4fa91b38e82270266ec29b19ba3262864c6530caa01d26add1e123d9225e44b83ff00e917e62fc8fdc96c30a745b0493d899217d4395828b0772407c32446418f82190429a8044926f24dc6ad90c9236e46cc42a893ca44f0a3c120824b0645489612881e2a447407c23350e3899e18fc8715221848e47b4194521f802a2eca90ec7b7222d486e0228218a433485433a848d00c5485e80f8f52a42b19e41288674a11b0b1c5e14fdd86b204d4879909900e10d6603b807923a90d5e3db85bd17be0d5c1a783591e6a124c55886490c8642342bb819a92af0e343c2495580f2)) (q (ReplayFast.packedGroup 6 0x3ad2471cd970d6219b66cb866d0d69219e19f82a48ec720f475940df8f5a037c387c60b1699037e06f870f0cfe1eb43b1800a81bf19fc3d684df01be182c6fb886681bf1eb433f870f0ec6037a433c781095e3aea3b1c38f02161e12387c67f0f5a43548de83148cff1eb43068dde8c6b0a6439a45f58e1e37b22ddc42f0ed1146e5608bb303ba01842074465a3260f6c3b443e18d6e19d47d943bd8e1e1ad2069c0d501a601e43068395026a475c6fb87491a961e8487983b3002a196c14d8f6d064a0cac27283e1035e0d4c60f918b085e1a221d9c135072a183403b8079226a24dc27582950b2e0f8475c91fa81a7035406987a9184e435418ac7011e41034e06980d50f5a0e346fb8f3d2156182c7ba426b802a0034217871719b506761c98f3c81a70354069810b8c0e3f0a069c10b01aa046406980d5023200442768137154a002c2ce871508e2119461c909e82330e4c76c40d38232196c06a800d0e2a3f9c8c987891d26069c06991a32191034e0858119001a196c06a87150d0a10b474985370f123f9c0d781a7169a1e2c61c8e6723260a6c069819d0b320ca42cf832d04d50ad67d988f684d73ecc53487631152217c7ee8a24833b04bc18a908281a70464006865b01aa1c54342842d01de3f9c0f48e93008e06bc61c9193169a0a6c085819d056a04bc069826b033e1d2c08742b58b3232cc194426b825e034c0cf8110833b15ec615411981aa241420b8f5d03fa3b64007410b81aa1eac2fb8d4b169a3f6206ac119045e196432d865701aa04d40bd85c881ab0354117865b0e5e046431a819d0f86484456d874f0e9a0bfc13582b50c0a146c08542b58c3633042bd81ef1e4909ae327865b0cb21cbc7b58c67006e2b34433419d8c6a03548f8822f0cae196c32c87310e5e04640ce8137096e01ec3828cc1220209ac15a868b168a16ea15ac5210a32029c15a875284d72c1c65990d881fb193c39784270ac20f64293875301fa010a0cec65b0cb2238c61940d581aa08bc32b865b0cb21cc408c819d0c0a09ac01c85191ef604dc3a683bd0ea506762fa80d5045e195c32d86590e62046430d8cc118ce12c425a81371ffa1a2c49b81ef05fa2ca458083b31d7206722fac22f023217d406a87c50be6195c32d86590e5e050c135874f0e9a2c3c076810b00710db654f8cb281ab08bc327865b0cb21cc4397811906da24f433f84b100723c8430d8137084e148428c9101014e1d4c19682b502b60b1406a8301199a28ac4de8a1913422fb452e493d845e195c32d86590e620464135807b00ea04dc25bc39d126d0db611786570cb6196408c85f30bea0db4217826b84d62d1425b868a84d709ac790868b00e616ee1338b6084d742bc1358b6100e50db608c822f0c7216ec2fa864f0cae196c32c87310ae61d343a987b706da19fc01c8f21026e38e48808d1f08ee116c7098b0686db1164228803306da38e22e4c07700e20a7449b45bda3ce1d3a2c8cba700190c1e24f8328845f046411781cd060e2e9c49e800c86af1adc6914307823208bc49e81cd03fa0c1c20b800b11ae2d82183c1cd0026003c5f4870504ca1f0431c872a845f04641ab830705363db42c8822f00ee05ec84c871919090c1e5dc85c902320c1c27584e521364874633430797720d5c08c893d0e6a172408c841717d21da43db85bd07b62f7c183859a97730d5c08c8c570e6616445dc822f00ee05ec1959099035e1c64343422f801a08bc0fe832a98af3f1c5dc4be98c363e343b44bb98c6a0d5c08c8bb917d2186c3b481fd21ea3e325f4c93d02312ee631a835702323edc5dc80771982235c0fe8b611f192ee61ab81191fe624f63048c74926f4764195426584ca098434346398c7218ec3a648d784ce09ac34346359faa04622ddc63517d10d5e08c81cd896212d4342419d846e390208cc19d06ae073439786590cb6195c32781190f821d342b985770b76484456d88d7075e01cc038893691af01d4381893d21e516ee3e0874d0aba195c32d86590e5e16ec1d788d68b770d5c5dc4119833a073432b864f0cb61964398872f194a1f145948cb100f217e403a8137154a2ff42df8b9718ae16ec023811901aa457a652c1cd0cae196c32c872f194a32c61d78016994b06741ab81cd0cb619645dcc07900f601d41ce90f2950f47245184a77a37e28ea369c6d3136d07366528fc703991b4e5128a5712fe266c42a8a128bf310b476245bb898a3bea0e6c19d039a3f3c8c9859d026e17e21d6ca2b1ba628ea0e6c19d039a1f043698a770022005414d8ba7001a04d426d84e50e9e1d342b9857721c60cdc2178689035e0ca419583ad02da0c0c32485bb1c4129de0e68a7f033a1b4c1d785f98bf231d2369c7c10df2347444b9217244613943694897845a1b3435746d38e9a15cc21741cd994a3f1c0e645f99f1a3b120e6c1cd14fe3edc1d78954839b07346528fc6839b06741ab8a7f1ea6485c849805d039a01dc1ac85f900e22a1c0bb80d518ea159459d41cd83fa43cc7c484170da611cc007870f123106760ce91f1039a1cbc32d8657077204dc55283af0b3a3ae403d846520b90ee6397858d1f950ebe09b8897154907360ce81cd14ee004400a829b174e2ee403c870316f23f9c749868503d2069c0d78f65008e0e740778c570f861cac1dc83b5075e1d5419491730af5) (ReplayFast.packedGroup 6 0x359e32c865b00e533a686b8d58994b2cd42ca859708d604a45df904e990b1c442388abd1909316e26f85971ad2381a621cd9708221ac42478c4288cf119c3584c4384be1c9a5d7c9b91fda359c65a4aff8512075410c44a3826e0ebc8b8859d09461c9c120824b1c812ae63d88956952f00346744953975e1e22459cb2b00c61dcc12786768a7b1c241c9878886a31c246e4420f988606ae8388952814b0bd470a409f98da368a002c0050ee101561a8860700aa1d2404f90030356083c052912f0a064652107c35100aa09a40d5865709be437c3d786070e92027c801870b2082083c2e28f1b0b822efc26986af08cf0904393420f975e1d220d5c35100aa181c05285b91c3502963a4865709be2a442cb817303f9027e38586570c0e04647c88aa71e4101561a8860709be0154327809f0e0231e45bc8d0703f9027e02a864f06a2181c26f809f041e029478d85c31c16485477a85030a49029632784df0e6a16542cb9055035602948948f8d0a79083e32784df0e6a181c906829d10d21014233409f80aa193c26f873506a2027c30380df18f2447410788b30b8a17042e18c5b15721f3c0b481e907223dec34248b398f2193c26f87350c0e16542cb8ca502e602943138f20841f027c57f405586a2181c26f82af0e02341c1a8860711660abc3808c791b7a40342e08f1b223a1ec489b809f01be137c7338f21168a134c73182630cb2163439384db013209441298f1900aa083c54b4e678c0e3e22731cc79168a171430384df0d1a10ac26d8c251d0536f615788b306a21c0463c860709be16546cb8bae91670abc1a887010c0e137c08c8aa71e4210b429585230ab223b46de80e921b6004445941338266136a57fc6070232037c26f8aa718763c842e18904813f181c26f904315fe415c04f8171085a10ac55f8039053e3ed463c4e1b8e161e043a4865701be3c6c2e1913f15721f3c1c88e909c17193c8c98c410cea478490c4df78f5e306a6e9ca011f2a274a683c0791f6d095614383c104020952659caf91835316e06f8ab909be1e2462d8e6d17ba30948fc868a835700540d5914b091a19ea652c4df0b2a01ec03b8c412251316e03c817309b6167400a865907b6382a55cc7171db21e041c787ce910f3ecc452888714d23f2462d8ab92245314e25f8d06952f00ec8dc9044950b1964542800e923b0a6c54a489f8c9e1014906889f0e6924162ca8aa50c4d22ce03a81370b3a128c255868b03de0a2439382532451119e26f864f241a19d490a87351e16119c44fc29d082d189e8c9865b218d0d4606f8c6e866f298452c86b914d90ac60f58168855f037c60d426b8076294206fc0df04d6181c605426b81be3d447e140df89be037c3038ac50fee10b4215826b053e195c3a4839b03f90a7e77a847709b6017c75b426b8c0e1fdc215842d0aae137c7e382af075e317206fc0df053e195c38582af0562182c306826b1d223f847998d030cda1aba158c70b0cae1d247c490031f1509ae14f82af09be2a8438586570c161834029826b1d22143c826809b1cc50abe26f8aa10e16195c6b78e1b053a321448e8cdb23a90a7e06f84df1f320ac4327873506a20a7c20282af1f12136c7f085bb014a1a2403b83371cd90abe305860d0b750a7e26f92150cf23c6c15781ab0a1e026c14f435189be193c39a8fc70c4e424c14e8417080a485433c867517663c6c1008e710a1e2dd48f080cc8563227c1588f9909be0d4465290410026005432c87351dda0bdc14f43519f320ac444f8d9701be182c3068fe10ed222cc71b8a972116017c3a5903b0e2e0d4244fc2b11b2e137c44f8119208219647ae90be913f0ac444f84df1f8e365c305860d1fc222cc71c874d0ed21dec32c80370d1522ce2e08e370ed1227e26f8fc70562365c7cc874b0a061c3c8eb8e391ffe314c38b87011ea50ac606f82b11f861ea4380835118c1162e0f5868a86a31c3c3c087830c1a0e5c1368efb03f90ac615887a921aa1c048eb8c528563137c8b280df05620d447df85090a1a3f6c2cf80a90b162d846fb458b89be459415883510a121434054859f01be3efc7ed8f990b160bdc6598dae910706241d3458b9f8e0c0c84980c312090d4608c84df1f8e3e643a5870f23ae399a158c4df1f8e45947cc82c501be374c7df85090a1a3ecc7ed859f01520ac45b080bf06a2220c81a858b113d220e85580168b17182c81a88b30fba220a1a8c58b0b3e037c7ed8fb30c1a182c7cc82c50efe1dec8488f210e62235c193832d216622a441282a7136d0ac626f85090b163c6c2868fc701be0ac417b874d1f261dfc89542b186060ac4061835122023d4a6e9c60d0c16137c7e3874b18a61c5c6e94c5398a63c827e5c29520020d4412183289f6f1e240b984db0b3a0f6c6444f999eea3f0a7c5c42f0d093e2638a91869eeb1ea43a74f5399b6005a77dc68b0cb236c2750c7011569399e1d78f8a8fbb0cfc3ee4df7996629a26f6c315002d374e66d8f989a970b6c4b34cdb8c1618340074cb393fe27444db8cb1867e4232652c3d320811f763ee83f0990b137c305871108e23e442ce865d2219319e005800f0065315e0cf815502b2142a60fc7a91f852fa6281921497bf47f474b91ee977337ec1cb8b451d412d862b882f90ea524f65178741139523de80b8867915222bc41287e310ce))) (q (q (ReplayFast.packedGroup 6 0x42c1458c6f007600cc2e08c1b23720ecc03c84e51d5a2a141b6865b16f10ece01d8c6f09ca0a2c0858033076635622e0c03b0516042c2e0494d826a136a482c6dd0e4d23c6388907b187511b6272810b21924834236836c8a9f2efc54c436d8516042c0198075154a3ae411b90c306da39022a0c54f12e615044bc486983d22dd23eec4e502ee05cc23b8ae48b8f002c2e343b3826a0ecc00a84da8e8f2bac41191cf09e51ce60d781ee8d231a34533468fa0f22742346c70118cd189e3c4894d0f09182e12182368b83299c3d191d722a514f60858cb289471c5489c44678cb607a47f3445194ce1a4452b437194ce295c3478a12861328541fb8a58853f287c5448a4a8517042c0d5830902160dc427280331b0201dc38b80d31db209b41458781156a0e3c1ba807b053e136c2928fa90aca1d2c0fe80450e62193c32d8bb912223eb21b8c30902160dc2226ca691f2a2742211c74113e90dc638b8ab51f850c2601d91cb007628040198371144e294453685ad02160c24211839313d6205445187e5066a28dc1ba830f023606ac272839304da09c403b807b0516136a211c7850f121c243e743718076042c1b88a668787278c4e5837713f10dc63848aaa86633abc3a343098a2631ba157c3310fd90a2e00986590d1a13ac1ed8eba8217182c306810b19b6002c0068dec84ff193c3b4420f8cae17d20e7c6570c1a182c0fe419f87860f2479b835b04a6055c1b8410b8c16042c3848ffb23761ea4136826302731d3434591c308922e5206fc5ad20fd027e01d89ea80ab1dc404f876c8067015415780330bee1ebc8734033855e00cc37d80df0f16073c09c878081bf0abc01986fb04fe171478d8bbf01be1ec40cf40df84fe3c6c15780330df617145df8d2d21ee3ccc02a90ef09be037c1078071209e0a6406180a702ee1e2206fc27f1e360abc01986fb0b8a2efc69690f70b3e073c79980df00aa44dc145820f00e200ec3c4837502da3af4618856f017e3c32107c03301be01541578f33039e09fc37d8f1b0b8a2efc1848d2d21ee137c6ac800b10d2083a184c4c708e2119a182c6571d250a2e15786fb226e321486b8f2084ff137c0198a9101be073c79982af0df632946ac8cad166a0034675803915ca083e39c8f76839f00cc79981ab80ee01ec3a4865703f9067e14587248273183430582af226e037c1074033855e04e43808033055e44dc06f8d71205904e6157913701be00cc816860b0c1a46e409c8709035504e6306860b055e44dc06f902d0f1646e43c1838f035500ce79982af00661c046b840339e66037c21182af0e023ccc09c83050b8a3c6c2e0805508a20ff42838033230e3ccc09c83050b8a3c6c2e0805508a20ff42838033055e137c0cf90090f11067e26f83fd053e136c28385c11e3617140cf8c2517ba23c477a827f089a1c9a019c05501be0a5471090011f96386c15d81d5039e04dc0cf8309006600d4478445181be015409c8a79175d101e1248726860b037c26f80551e6616541828c411b7631ba182c2af0e023ccc4a98f3309be241426f8597026a1e241c98f2082733ccc02a82af226e137c09c840b080e0c145c387b108a2128c2ca859d0b8a3c6c1458b85207640243c244a38f62415462084c7170a1c8c14586ee88a32ae41574305855e1c0418280df055e44dc79984510b3e128c62d8788894704e422885c5060a422402a83fd1e66037c26f87892012137c6fd829f14e5114609c8305055e44dc02a80df1e66137c2ca85971882046c6dd84a320b60dd480a803b08a22942251c05502720c148448c9e860b015409c83fd1e660abc06f84df060a415438487070b3a0ebc09a8a96860b015409c840701be3ccc18285c51e36141c3ee84a314e6108a251c2af226e015426f853d072633ac6dd8bbd01de0a7491084a28a7b43cc63c80ee860b3ccc09c84df0b2a2a943138c4082733ccc15784df02720c1429e87b11ae21c1c6e985c50b82377c5ee4dd3855e137c2cb8f7d02e644a26b8c2af18cf1ec43c04c5b86ea00ec618ca51137227ac5368a01130240a40038d70975f3ccc211453d855e1c0418281391e66137c6838c3088ef398c2ce4451940242f45d78980860b3ccc157845115720c12228c2af00aa44cc6af430581be3ccc1828423884631ba182cf3300aa0abc26f856f08ee0c1409a83950fba16743c28e630e42114223bc3af026e14f42ce43059e660abc02a80df027215bc23b85c50b3e44dc26f83048fbb0e543c443058ade067c7eb84c708b601043ee8dbb060a02a407781128fbb00ec3ee447789be16542cb8aa5026a431429e800d08ee00e463384cd08a514f6263922a8273037c15791371e66137c03d8b8718b63c6c29e81390026136c08d8e911ba5108e02a8555084529ce0cf856f1df504e6157870900f6316c2e080771e66137c29e8ebb08ee171409c8e63191114f61578f330a791f764dc8a6d066e280453987dc98b73ccc62d80549e67037c7fd4dd3807627ac53683371ba53c3608988f100820c1277dcf4b060a044a348c69113353bd66518f0c9c1301e42388eba94eb29cc53a89b885cb0b9470489688137026c54a4eb785320aea748c64f2429398e25583db09b532be17d8cae98b7137c8858c5a9c370e5409a8dd09c0f193c39a4dc9852a42426ded0ed1a423c326d1c42107c9) (ReplayFast.packedGroup 6 0xbec05d83a8810f017c03084cd03c610243748c8d08a900de17d804101c2123c387889503aa018c043828d15f63a6c0828cbf0322043c05e80370842456a082c4cd0d221c0c24b8726810f038417d8087017a321c15a83b1077e079c3c1810483cf010417d870f010e02f41d481e700150ad617d8087017a3ada0f3c715020b33343034087891e075403182fb0082225408280870842005a082c3fb002d021e24781d500c60bec02088950e1e038400b841d06f2079c08280a9091e0754031804108aa124c2b7857515da0cc404382fb0e1e15e432c841d0c8a1a2415a82b703fe0f041e583910f910ad60f3856f010e15d40ea82fb008222542b18b6905723b9419682b4810f123c0ea806305f6010444a870f0c36189c05e808708420fec22a46458e621ccc1f2462786be038417d80411702321c89e829903221074043461b86be12442498772898702f4043441d87f6003c20e867e891f038417d80c5032a321a01bc2fb00822bfc03182fb00820a342668e9908aa0fec01b41e783ce123c0708caf0322010417d8115019209fc387800f0829079e070804105f6045405e8caf0322123c0f384210071123e2478041084a1164261806303ab07541438e9a83cf072c0f3800c8c2b1854019861a8c1b12642ed448f85f603140ca8ca081df189c27a40e18c8a0bec02088950e1e038467584250c1a116422b80c9017a41a425483ff07b22d2407740e185f6010444a864501c205dc0c8807119421084062845908ae123c1ad913b00c51c3e0f58281042d1a46212867f89861152322c5630af231ba313ceb10b42291a306c2fb0082328422c8457032a123c1b7c35b06de018a303c2fb0082225430388910cb21084342868904de183417d80410e660a5444d835b058207540ff8063032a043c1e08177073d183617d8041112a181c4488421201e0fec22a84cd14d5181e8c582fb00820a641d48b810576403c538832d0c0e07ac13c84c3084a116422a85750ade158c1f38a551f4e28ac79385ad0fc1181e57d8a6a875303841bcc191190d09de13b8379075117e63b684930c99097e147825f04c60c8a2fbc1c510f516663e08a6a8a7b1d4c079c30105fa0bdc2fb80d50c0e0bf42fb80d51a7e281417b89bd13ae28ac180898513de0cbc6d388210fca1d0451d8fe902361394414880915ea20b405a82c50be62cec2fc8a8b01ae286429e854703ca13d427b80f30b3e0f9c09c817f0b321d340b4864f0c8a19d438d91608bef0bdc4de8a2b13ae0c044c280b505fa281452485f714aa3694538833f0b5601bc84645f78bee1d32303d20322f601f481245f7937a28144c28a2b1c2e171e6c88a708b832f3c535459d852a0aec71180cb04a2018a26dc79d067e0e8415088332026128e01989e088e31eec6f7422384461a82226c0331f75103e0198fbc827328ac8ae8a5c825b0c245134033806617dc0968ea11e2a3f0a096c03b025a00cc2fb81390b821e021d9c2d113010db6366892f0e4904e60968139007643545334139807604e401985f71ab204b463787dd19290b0e2df901f0517075c5614139806617dc0968138839f406464a41398e2e1e02096cdf700650166327873a806701643c58033117e1c2c0e78780806701643c58033025a139430387810f0a09c43ee85c71dee4354069838d0f3d04b602c878b025a31bc387813908e2183433f8ea11fb504e63c58dd71e7a1c5c136826302723f6a085c191223d0166019810b05160164069836d05861d24385865706ea400c3c087ad0766340c64d8deb1d7a128c2728d811a8a1cec2cb8525081e06e42cf85650cea1adc2268a0313b227044d391831191113622684db0b3a393419d8867107a46d475a459d93c645fc4d244db93ba47fc46489aa889b28a45298feb13d90ece02c810b00660b0c38587810f5a195c3a48ea106da034c1458deb094613942cb86871d7247446a186ae8587042c02c80331d420db406982c30c9e382c25184e50e6a16542ce83b322c50f7e7508fc2876700cc1b682c31c16193c08585950b3a3ae443a81291792018a161c03300b2042c1d984a309ca341c380836d0de6274433f807901a627a44ff844d06ee046c26d84770b3a0f7c572845d01ae03944438689105e079416182d112fd128e08584a30f021c047e145e3a03a420a2a7c3db085d113622689fe8a7b0ddc16382c2889b3ecc22644a3983e01621d9c3b30516042c5a68471862a44e21d9c3b300b200cc069828b0f5a0e5a1d9c0590516042c3c287890f52128a1b6c05902161e8461c87850e160db43ee812d821604b21b6c05902161e845a68af9051644e2096caf91f850166637810b0a7a0ecc145803b06da01646ac854f15ca05dc313405989ca00cc03c80590e2211c45968a911c1204b475c85e317c63b8a313cc790b831bec533454f876600ec5288033144e14f453685ad06da27ac637810b0e921c2c32b8269085a109c1ba914f142a28043e7853f102a0cd445488a310be1f94186821b0d5e1b1c5f28a5887670ecc637836d021600ec3488e6688db460440a43b398de042c145803b1ab21f7429e86910c4d0db601d828b021617041b683b311e233a21d9c36d007617046378c1b23720ecc383846d18f10db62e0803b18de0a2c019836d19d21c442388b2d00b23f4c55e812f026e0c7c2a7889286db)) (q (ReplayFast.packedGroup 6 0x7e63a833b00fa15842968bcf058a1f5c183916d16da09b456d8a9115562a14847818b00521e5c4988963134229745248b93143204e401e84f310b6218443288451546213c4058d25087a03e40c28621097e02b42c183cf003e2b22014c029177b2924236c73f139100a60c58a79005217ac316887110be13cc39f904707ee270a014c8ef1262258c4d089ef1726286409c803d09e621844328aeb0fbe213c40587e310de34940c282770052059c629433b98ea2db4021826d0fae2b6c8058afb06760384887846d140a28ac4c2854303162ee440a875913de1adc4a986570df2424c35782331f092ee651588a9115a217c43984f30c6604e425c8bf688db2b6c39d8b6d08da2ae639f896a88db09b407087d703161cfc4e286271392150c316886f114a21243ac85830d6e2ae4539433b95f62b6c1368c7516da034c19d910f08da2ebe4df882d8e7e27ba01ccd1d0cae32f431a803888db402c4168a0513ae11b44c2482d8e76402c611873f10592da64f98973145647fc6b289dc86772b6c0698a7915f609b480587d718ea2db431e910f0b5a2cb44f9883d066a229453186570df20cea59dc73f14e12cb62d6917712e52bee1368aaa95cb287c14f80bb09e52af688c8759186a1adc52686570df2231434387390d5d2ae632b86f91ad52aae52a8a998e7e272a54bca21186a288a548c9c10e7e2812183c2950f6a37f41aa876f16ae40740a9830695131d046394a8592d61cfc4c245378a6e28e4518906f1436282412b9084905f402c09c8a0513de3c9c5a9881484db1f045688be1105e005432c8c750f821c0434381ef04da224c31c878690eb270471789d4905f1f045f08adb15a21d342b98875105d2246194832302e6387243ac42f1eca01ec43a482f8f822f845688891105e31d43808c2703de1a2a417c7c115b620bc3808ab50f061a2c301826d072d224632d88910d0929e669f8cd120a529ce67289d492a7333c538492f947e291c35c8a40923b285c1fb8a5a91231c04417cad118e90e064e4838113ed1f5e4178d030e021f5c327801503a6348c38d8c75110f2c645858ac0905f20bc32787d703a619e414b91dd174e005456d874d088a2b0458c8f65085e21d63818f80905f1f5c0e98d230c9e2b0c14b901d0f521c6c63a8d45019631123ebc82f0fae10ac43a47d78c9e340c3eb889090eb21d444348f18aae31d2443c82f0c9e2b6c5f0874d11e622442108429110e15a4435889311363e0244ac975145e2fc44fa48878c9e20bc5f088f3110e225244dc70118e9221e4178be1112210845b9874d11e615ec32781ef0d0609b444986390f0e31d2417c64f082e0a648ee882f110e1d3444888f10ada15cc44d48f19eca10bc44981ef1fcd226e32784170532477444388910e9a2dcc417857b0892224c0f7889596ea31d2449c265172922463278cc51a05221e41788758f5231d242ec85d0c59219e681870304fd20be327841709d218d23afc3350ebd20b64e589c113ae27544b58d65137d202639f8a548fc33a3c07c47dd8e7a28ba3ebcbe10e3637323e7c741145d1f266308c748e1f39dc83a8e0c8d8737447558324800b173400246c18e7e189e4e585eb1391186e2ab84dd0c3602a4285859f20fe16ce31388ae819b155c26e80cd0a16143424a841100260f4c67a80e90b6305e429140cd8aae13742d885e50fee2b1404b8f93019a0f4c02f84108b632c643c585570ea60bf4162867f0f9216c45388a53130627544dd8a0303160e0438783a68b631f3c41288a9105221cc33f85570ea60b1417e8b190f161f2436088ef1262258c5028a5514ba28644c289bd13ae0cfc2a6818b196a16c4318862d06fe0df425e85b300d61b0c3f546c196321e2c2ab875305fa07c476590470e760d1439f8ab3182a231c49f896b13961b042d987d717a91f3e33f85570ea60b1417e80a90d221cec33f85570ea60b1417e80a90d223b2c38782a68f9302a441f88250d223b2c054883f104a1a44153870f0e771cfc4e0470f867e4122348ca05137a2eec538461b8c3620fc39f88251346270460789be8cff2c643d083b11f79189e3f1861b8e7e171a1dfc4dd0a4e148c0bc83be8c0f0cbc6978bc68b8f272c4d1896b138235cc4df448f8b3e377220ec29b18110fee82c8062877f3bbc074850b0026175420843b18f6a2c621d4cfa50752396415a43a9856a2974412830105fe268450289d7038a3a1c196833f14e20ea45d08a6a8753209452e830113420bfc50281c513ae3a1c19f85c6866310ac20842b59f4a10c409c8a2b14ba217c1988a6b056a29541d881c507510ec642f8a5d145610c409c833114d60ad452a887915922e4c1d4c9a106f313dc27980b50b5a26148d78a70856b29ac21882a1056a281432081431fa10cc65358a2b0a8e261429f8a55056a050c50242b5856a10c45158a5d074221e41988535134207145c98ac8866320948e242b5867e0cbc53885d313dd09569088a6a83cf36443a641d5834e341208bc29d123904164128da7145503867588a4714a6168451440bba41228342a38978810f10841ff8454806f010417d870f051a2bec74d8cbf032200dc1288243049e095408b83910ac631d201bc041006e0a3417d8afb1d3607a4043819100c6078c05d915b08420ffc22a80e102160f2c0bb815b021d03863908d028177) (ReplayFast.packedGroup 6 0x95c1a18c610a5a1c043d482f719061adc3928723097218a443788490eba0cb42c1858508ba046c5a09039052a0ca4120825e8687318429687a9115222b442f88730c5a22540c58b0b163227ec4f88be513e5095e01c80ef05f200a43eb898512f625d412b87a918c222a45858b190a5a217c4b88be512e5061607782f9030a0cce3a0896a84af03bc17c8039130a00cc4bb870118c21ea43eb897b0eae00a456d8c35190644244be86b7052a2dc468e8aa10e4611241ee8db0830b2b6c8d9853b0a2600e407782f7005209b456d818b0c5a21bc45288150e82275c4df87a90e02309c542878280731ddc63a825701de0bdc3ab8777067606142b6874d1c260be4162826d15b613745fb8c0b084e2b546cf84c70e421a2c0bc8ff9168a18646e4803884af09b454c418584da2a6456d87d7005203bc17b87570eee0cec12b818505f209b41a183330cb61ddc84984dd18e90d0e27183430903195c849434395721cfc4e08627138633940c5854d23810cce07782f70eee0ccc4aa8d3086671cfc61941858e7e137c8498659052a3db4453818501862ff4865425781de0bdc3ab877706760be4162826d15b6095c26f8a99007300e41998cc6807300a43eb8adb0eb240e435b8d1d0cae1be401c83db0d590cce45787e315721ddc53c8d610e75095e0778adb05f20b14014826d15322ae4199854d04ae17ac4fb8d6513c10cce4f88d6513b5095e12b88ad10e618b439f818b1381095e3ab875d0e7e21d2077c02904da1f5c56d87530e9e3dd45e7852d0f162ef4077825706860ccc2f883b916da158402284810bd625dc4fb882f13c11206502898513de062c5dc881486672b6c3eb826d00521d4c7ba8bcf177a095c1a1874f0f1612045b68a970666254c5028a71130a27bc3af88af0fc63acc4eb4333979e14dc82442af86660aba29bcbcf04ae120454b8adb00523dd43a7878b177a1f5c136875306862db42b085370a5a40e4454885f10ba27ec5f289f090bb1f5c5e78bbd15b600a43a7878b04ae120454b90391152217c7ba826d0ea60d0c5b685610a6e14b442e89db17ca279254bc4e5167521765e7825715b61f5c13680290ea63dd45de83430e9e1e2c2408b6d0ac214dc29688151152217c417897b17ca25c2417c7d7179e2ef43a7878b0052205445787e31152217c56d8f7504ae09b43a9834316da158429b852d1d6627345f289c28a6f2da451444819eea095c5e7826d01de3e8456d87d700521d4c5de83430e9e1e2c240918b105e17bc29b4481890209b43a98bbd179e3dd40778fa115b61f5c014825706861d3c3c58a3b13ea277c4ba8d6505a2271a240cadb0fae09b401487531eea2f3c5de80ef04ae0d0c2f791be86871d3c3c58a5514a6446445487dd10be2db42b08ae484af03bc5de874f0f162f3c7ba8753005209b43eb829501a617c42898b6d0ac22f7412b834314a5095e296825707721d64454887910be12042f58b8b027213ca240ca1d141628fc4bb8d3507ee02a47b1866a877329c42f58a4684af254c2f5892e81df1f5c5e78bbd0e9e1e2c3a9852d005209b456d8bc701de287c4f98a2914362db44b9818b0c5a21bc4528815152e2f744ee40ef978e1f5c5e7874f0f161d4c296802904da2b6c5ea80ef149628bc5cd8b990686095c88c434396da09b43eb8a4b177a1d3c3c5875300522f745268c3516a62b92077cadb0fae00a43a98f750e9e1e2c5de8bc70a5a03bc5028a3b16da15844c2813903162172077cadb0fae09b40148753179e1d3c3c58bbd178e2f5429680ef15d6217c43788a90c5a18a473e84b90d6e12041a190852072347432b86f9085610b428b87270d0e09948138cbe86872b6c3eb826d00521d4c7ba8bcf0e9e1e2c5de8bc717aa217c454875d047e0cb42968aeb10de058c42d884511620a5406982bb07722db45ee892f1606160c2308c350d36247c46e89fb06861de25eecd1d0cae145c8494b03a29227f21dcc85f11522bac4378a31112a449c30980c5017a28cc1dc8b0281df2b6c3eb826d00521d4c5e7874f0f162ef45e38bd50a5a2f745188be3052a034c27980ef07ee02a450482bb23160cb4600889497c7421445688730a6e462c44a4bdd95b61f5c13680290ea62f3c3a7878b177a2f1c5ea852d16da15842798bdd052a034c60483f713f625ec5f18a3e981327c44b88a0b17c7062c02b862d01523d9c4374bdd97ba0fdc4f889711a1e3b3a5eec9fb12f6343c8084bd58a5a294c5018a5b14722db42b08983142e062c3168bc99a2e21c2581cd1d0df232ec5818c64978f3dd45444bbd9eea2cb6478875295f7338453848e7945e28e42d28a2c805309b43eb8adb00520bdc5f091e315d22f3c3c588e7240e155c070830709ca034c31e8afb165a448459dcd1d085600e2596c8af0fc61cfc5968a5495f709b401482f7179e2ba44738557060e478c59d48e78052478c63a4307a15227520c2c4df052a1cd461990e51b2e38e2014c59f04da00a40c288e70f522c646d7830712792a1655a8f81072a129c30a430780660c1a473c8e718e90f3e32c83ce91cf167c0148a8511e6239c62284dd01863db462e4a8591e200a21e7c3d31a610c1e2d2807c830b1ed47a2407d93921d04516402984da00a403e833b22da423c2d08bbc80fb167c01987a91e860382014c26d15f600cc0708bf91279))))) (q (q (q (q (ReplayFast.packedGroup 6 0x125c287466d8e66138c27090630396105a2cec2ef1dfe406c80786f10df222320c7c2ef1dfe195c3678a9311421b546268b81058244f42ce873305322a5441d850f07fa0f4c33686890e1a07fc74b818f02c205cc1e04acd8eb229c2365c1391e4d178e37c805f0d961c9c24385e2825304a42cd4aaf9172084a544c1c505922fbc5738d1492e30b245f6487589e21d5c52a8ae51e4e219442f882b115201b43c58fa706720a8443a8b29204521d617f874e8f6f15dc567476b944e16ac52246e38e0a1c0c005466f8cae36d22f1c65718c917665218a35136e25fc5278a690a76179c0c585a5180914063078611084e162c00544ef8e022d2224fc7af0bfa1e1a220c1a703dd0bae0af85de848f350c35a42378c22183c005422985f62cc210bc55d18e9077e6d38e751381022e6fd8783096a1e12044c4970a1101d61fb897080e7022414a81df09d21cd432781df052a022427487350116004403a87b700e60d5433f8217029e030419482290cae1daa114c061048e176c73242178116022400880750f6e0a541aa88db00c201742ed8dbc83bf01d43da8a3500ea1e84544408b8112004c00880750f421ee406a84df17fa2a9471c90e505d6347a044c0750f6a1e84039829506aa0224732808b042e077c15d80cf029e31b419486a7046601c439a84e71d15077e03a82170116034c0448e650f6a1e843dc8073052a0d5417b81df057e420c0a7805f00ba31b4194910110ea1a9411981ef0d0d077e14a835504a2127c0ef8e29065222445f18015035a05cc02f8c6d073a1ad403d8474842f085c0448e650dca1b3c1aa82950116034c03a87a10f7201cc0a7832922022ccc3b580150caa074c0d7839d15822abc0bb8acd09dd085e1aa82951f460224732844103a619bc038873507ba2902045c0891cca01d41aa808b16561b8c065859d08821d2c3398510811708a40448e6500ea1ed414a83550a02022c10b82370bb2018c37580cb0466236a2ecc073092e124c7df8bdd10b908de03a8e650f6a08dc37584971bba142439784e11a0908de54986d50196397210bc29506aa099c0d78c9711b6032c549408b80ea1ed43dc808b00e60a541aa874b0ada0ae42ce80450352127c36a823704ce085a280c0750452022473287a10f721edc14a83551c520ca40b98501057616746c5848d092e137c2ca8ddd19820e72280c295065205cc3a5889117a2140439786868a03142428584970bb108a60448e6500ea1e843dc829506aa01741238e2906522f8c09a84df073a359c39a408980ea1e84039829506aa1d945fe80890bc631341218229057e01c42808f5a8bc7178c0d4824300e22b7c4a086531c8e19d256fc071019e018c46d8495173901d61aa877115be01d40198bfd8b86035256fc3550ede1dc424c8adf052a00444a08cd900c6373c04c8f0e928301740ae88da80eb0d543b7877109322b7c14a8089048e313403185e302ba06a446d4073852a0d5417c894105720aec06980c5017a2f8c121806300e61dbc24c877080e70a541aa82f9057602f415c894101a603145f181a904861edc3d08bfd18e901c603a807300e2002a5fec29505f20aec05e80c51282034c2b28bfd00ea01c430c90b697fb0a54273873518b21974072813b0ed52f8e14a83551e7e38a25eec29506aa0bdc7a390590576167406180cb0daa373c09d807702e608dc7144bd58aae109c6058bcf99de481256fc29506aa1dbc3b88adf16561b940a9901d03a61daa5e3cd0507ba1a22578c7ad1d4a3a9c18acde3001509060c5854d0c65073e2fe81ce802f0904109400f8b422bc2006c7012385002e006800b001e005c18a8db8977315b46164b9b8b9a249a5ccc2d90b9a094c46644538996114a5b4c5cd0a152cee36c884286770cec59bc2f701dd2c0e286849518892a2e2ad8b3687b3172c63f43d7884e10541ec801507ae32243448a8b04de33b2572ca2b0b5a29c212fd1c304be3e0201ac0e501c6164401a408d91260994382808c8a4314840bc8768957b28644d489f109e2187c4b88d8501aa282c2d085eb16c52ae6636860c952f02cc27a40298052007a2d8c29717563e342d84a8585ee03bc5214a418c9e340c453ceeb0d1121d63988e212002176419491010d4e3e3a42ec04308b520be69d8b4901ca3e0a0cdc6430c9605640cd48158f8a15cc8e3480789c210142878ca30cf51c8617f8e588c5f253c01989628a6f17bc2f389d70a2700cc4e4448189ba3114286840d0bbd0d0e6ce8e5e84af340c2158b4b0c9e35140d382010a3506162b48da0807303bc17c82f7005209b43eb8adb007206145258a551396265455e87a918c23a8445488ad0a5a179443c88730e8222545cc8b9b04d22c643498a4d053e33220c2c039030a179475089d70e82095a12fc4d300c20a3a12bc257030a179401c875701de0bdc16280290fae2b6c19d8a0514ba268451d84dd031623cc2ab8c0b18262b1450c8b930832035c2a6803d01ee200c40388a5109e205461a843d13de29941f3865719a614320c2c0390eae03bc70982f700521f5c56d818504ae097c19d8a0514ba28ec26e818b068621bc4528815186a27bc2408a64868718b4317854d09722fdc50c425f830a095c07782f9005209b43eb8adb00661ea41a1825f145a28fc1348c351481097e56d87d704da00a407782f9030a) (ReplayFast.packedGroup 6 0x10c42a080f90c56006c01f89ce81b3167c06982a900e646dc725830b21fa1d0451689ad12ea375405a818b16c6216c432919b108a202c4158c610a2a03e4695857b01b2036c218801b0fce20340918584807f1fa442c858308fa118401f45418d921bec3b78723099a3cd2290c0d3055246bc04344eb81a6167c1548073073e0f140438c8109872fe4847874d0a5a1d3c1628bf91c062c2c5558a910522130c8cc91b10f2e02d40c58a4914323754430886515d62a8c405882b10de03e473a862b086e10ec1968ccb0edd0a464d1896b233e275a043c9d1078a0e7c06982a900e6167c3a7874d060214842bd84eb0a820a443c187851e7a1c5430a8175010e0a6c2a2cc111ed9021e15485c9126e196421087330d1233ec10485db1e6a135c0438c6d0edd0a461ca839300161c547918b4d0962129c1488d0304122e5c22a45418e1630841078657117e05ec749452181a60aa43a78301078a0e7c039859f082e13ae81284c38e7e4082232c9af13ee28f45b18976882f2d3c1fd8415872a0e4c00543fb969e1e1479e861100150f1606982a9078a287c50e85eb0bce28ac50d8bf914490f162f283c507e71e043c28271072a1c5400543c58bca0e7c06982a900e617c41e28a4914aa26f470189851baa0066432882b101629545028b0b130a011428a80d714d6275c9098e7503720cb43b78b5702ba054c585874f07e62de41fd820503d2470c7c2801887f7084c38f868687e71cbc39880a70b190f1606986c0878313d405a918d12f10e7e0698ff705510e2e6ea89b681672cd45528070815b393c71e40258a8e015c27983f3016602b4012436f84664412178cf6f00ee2f7a0e4c4e309c201c4397840b1e99005e0e4801720bd0aee29385210a45091e33b867503b6103403141b78c9e381c2c48246812f14b412d81b7032a025c39784e709d201c41b782f103a61a545a586770086116438e82ba85e3065429681b704b60bc404b42bb857625fa1b7c4e909ce01c439782f103a61a545a586770086116438e8a6685e313a427380710e5e105434481e90085025e12d81b70a5a149c2918179012e3dac14042038a82412a04bc1950a5a06dc12d85230a4e05e400980970406306a15dc5491449080e15d86e30502105434580430412080c39b42bb8c9e0a060e68768848f16c41fd420d8cae1c2c12388d0836f096c21381958a8a260451385471429060632b807b0e1a3922067c181032a3d1c0db80cf031f195c2468edb0d05033e0c081951e8e06dc17787530a5a2c3c3c587c50f5a195c060818f019e125c1068733053201c41f28da3085615ea106c6d100c23d1c35b88db0152423c07084f510be22a456687592091033e0c081951e8e06dc587878b0f8a1eb410780c1031e0bbc2ce80cf0572335c12886f0819f02a407087530a5a1adc14c80cf00ba1bc457683e7144a13ec42f88a9199a2b320dbcb0f0f5a083c32b80c1031e035453f86350e6a01c40db84731ada12647b8859c832b060432b80c1031e0bbc35b835d06b6328c1a48ce3091a0654840873509da2eb453f4195961e0cb417787530a5a1e2c3e287ad18ea15840ca41cb8bd6287a0caca6b01c229a43ad88a910be1cfc4e689c317ca28920c0cc1b161e481c3d68c74827f0e2c191410f8716002a060c2ef06be03040e582bb03021b5454986d7032a031417882c1227a0a5414c807106de1e9c3b28161021e0f047158173073e04fc23983bc821f0a0410681b702e2043a1b7c3cb078a0a0410688d3036d0aee1af82ef051a1ef45ab8b0502b2441a0c0c2b703021e9c7dd41818182063c20b835f0066256c24c82bb02ba060463642bb80c6176c14390f883971cc432c865b09862e02060c2b718de03040e5835f031e0bbc5ae84991ee20b0415d913d06de1cc47c681590d1207fc1e540c186be0bbc14c8b810572030412880630932256c20bc2b71f750fee39982971fc9085627684eb00e1072e3de87a71f7906de32b800b08ca37c20c7c2ef031e085424b848d09320fec0db895b06be0ae40e580710cb213844aa83e4856f1ee458741b7831e085424b849907f62bb417782b703d2072c32d81b7082e1b9c3528686882f0a3410843fb8186138c28742b7882e063c10a849715da123417780710cb213846d1883b01920adc02288c107f5105e0c782ef05760ae406181cb00e21964270873487f72a84373421585de339c1ad83fa831f0bbc39882970532105c0c7857f042a101424b8ddb06de0324159866c842b15fc0c78299052e1cc420b873305de2bb4373828d042a123424c8da30a1e0324159921a842b15fc0c78aed0dce0a346ed8299052e1cc420b873305de0d6c1b7806301922bfc02284211b461a14232871b042915fe0c78299052e1cc420b873305de2c8c58087bf15da31b42bf86eb06de0944064888c8aff1ccc398848d0932368c2bf488d8dd60a1c10c8211008a07ac2108da30d0a464c38c803308f11efe1778405092e31b4375836f04a20324336457f85320a5c3998731152a2d741f287bf1f1a15fa10ac3cb02da067a0c7c18f05660a5c39980cb0192030c32b82ef082e19b410a8063050e086402284211b461a0e35186848cdb125c1fe8063008a2dea10ac6570bea1ccc246888d07ca368c34180450429063e32b866d0bea063c783859c90770bbc15d900f1946)) (q (ReplayFast.packedGroup 6 0xcbc3f28af5061a0c3c10e82211012283448d895111b200cc3d08a3d078213dc2d483eb02950bc600c867f1c22481c213864f08562b040dc81d9089210b4343804505e20b14512844b076245342338bef136d119e4b58969234a25b2225c0190cfe384490384270c9e10ac56081b903b211242168687008a0bc41628a25204a26dc0198a43001e25fa1d8c01913d2006451283b1157e1e84308878506ea3eb21d8c823107a29e48d0873f07611126213867f0c9e10ac56081d9232201c49038e1104021d3c58087a10f16006406c8f04885317ec857429985323e3445340df940627cc4fc900b01bd0efe2308f2e87771dbc631880c8397072c50e426f8a46149c1df81791dde1432105cba10b9a3e1c5b440ff9d8226b2039c26f0605006607f87b500323d143a783bb16ae1dc41b1874d00e615e418140738f6a1d343a780ff07762d5c00c877106c63d146fe86b7041610a418185770aca01cc4de8a5d13de28147f18a1888531ed43a7874d01fe0eec5ab80190ee20d8c7a283790aca0c0a1bcc77718e90a3e4128908814f029c03840ff8f6a03fc3a682170f6a03fc3a6839d07762d5c3da80190ee20d8c6fe80ff14f21d34296874f058a46bc7a2832d04160a3c1bc873f1382272c4df87971a810de64de8a55145604e48e28aef06f10ec62e389d6851f0eec5ab87b500321dc41b18dfd01fe0e648d78f4502ae054461f86df041643fc1d884290c261cbc27084e300e203ac0be84670b7503fe3da80191bfa0eec5ab877102ae0d8c14780fe8853143c4958e3718390ed63a089ac851f0a3c45b8ab4851f180431c8c4e81ff2fe4039c7b5011610a200cc3bb0dc21b2410587b51722313407f871f00322fe43c18781078e1d3c1da82630c2a0a3c00d808a803331d41dd86e1189a082c3648b910f6a2c2c3a7874d00e6159400c921104dd00663da874d0aca01cc1dd86e1189a2a7c10586c91722167c00c84490d82130a224c7b50e9a159403981ad86061d3a00cc7b51616167c10589bd14aa28ac52489851fa2375426185e5003103fe1dd86e1189a2a7c10586c91722167c3da874d0a5a01cc07f91af242206b463a85610986179436089bd14aa28ac09c801906f106b61dd86c90dc2082c5c887b517f206b4214c29d0e020f1e3c1817b0f010a7600586150e122ad20d6cca9155903fe03987b50e9e1d341dd8b5702b2054c3708c4d153e082c3648b91194603fc18183c7035a15845fc826f84de1cfc7e8426f934627344c489cb1a6e270c0de89c4835b15ec44d872b08921a14345865b0e8903fe3a6874f0aca34cc07f87310e6606b47e3829d114e01c4214889b238503fe07f80150cb21cd41ee88a681ff1a0c137872f0cb603fc038426f8e6a304445341ad8e6246ac3418d050d0a09bc73640738f6a1d341dd86e1189a2a7c10586c91722328c5ab86df15b601cc5f08b7300522fe4045857b035a11e43988733052e0a6403883cf1b4506b680e8941035a39ea1ddc7b50eda1dbc0af874d0776018c125872d0c7e46742b0856d101a0f8e0198c7487771ed43a7815f00c245d42e885d509220eec1f1801b17c20da2105c7b50db2112c3a7876d0ede057c12583bb00c61254248867d04160f8a225c6d90f6a1cb43a6876d0ede18fc8ba815f233a018c225824f0cf92a5613782610e492a464d889a723322fc253fc561084e360425a82ba9333158458584270f961dec3a985291ec2039418149978f5a257a4aacdd7169e0c5249bc78511a70e4400548d183321f1c1e548cf93321ae44cb48cd833215d4326407580ea25ca453c8a70d09183617a90e08a8b1dc4306876e836306c42a248c18c9e0bdc0ec8dcd0432093446040c5818a3572460c1d9119d22865e792050a4614a403c8f02895315845fb8427169612a4902405988560162446c0150caa463a41dc64f03b23734595876721c120363b68d0d0edd1fa632a81dc8fcf0a3c39347d5852e0a6403843678faa0d941b38b2b0fcd1f563d287d48fcf30f446647d58ede1dc43728c3c8d2b110c60b46018c021a523dfc64f17661d3c1818d331482146c2148fe08ed3193c28a84e7231e15845a584270e2a48123a5c2f90e1b15dc3a946fd896a1852375c3d314811b5e2b28a1a8dab195c8308d470d9e01cc79a86750ee63fc400d8d768d2b180c0054683885e3d945a8466d896205e40054635802a196c68245db8ad22b3a2e0c89f176516f67f386891a0a3f8490f45b1802a00448ad86768b3b1bf437f800a8b1b16f43a6457f8a2a381a1f7c7d507de1fb22a4c2950651150639786af095e1aca290c72f09ce1394246c6af0d6a123423a451589d2139c03844eb8f021e0c62a817b001511f624a850c873f10b40e687f683cf0e7c515856d03cd0e7e27885c101e60e762b08c7485231d2c07940d9853a395200dc0d3055201cc00d87b5136e034c06c82a91b1a006a06cc39d01a60aa400d87a10f6a1e2c1cf859f01b229ac6be829081b3481c06c43c59426312c52b439d81a60aa400d87b514490a464ff8b6312fd036e194832302e60e7206cc0d3055200fc00d40878e7e29aa01fc7a118e9006e1cf80d3055201cc2cf83c5010e130c49e84eb01a6167c1548073073e0f1404384c303e2148472591b701b227244d1896b0522451405a91b50316318442d886515d615ec422880b10de) (ReplayFast.packedGroup 6 0xc0a3b8ccf10a451c7e11b870fa2aa002a382c7ad1d4a1e043c2871111a51766039857a81d73f6c2ec89fe8147028c0754703818e15c408846e586ee3d22370cc2312de263416a89c08dab29a4360ca4f13d225fc4ff906d1e92290a341c5151f851a065148a1d13ba25cc4f98f49143d16262c48cb900e1191e5728a548c7f16b46894639822e2c9a2f9c0c70b8a142a2e8ccb113fd171e6cb85b712561ab22d9c11f0ff106ce16781b28b531dc42eb8cd88a6f1d348c6864f1a6615c45b987bf1a1216f2240c5710ea101ce0398fc28367071426c40739f7a15945f585650e9a481c5b689b713a229a4039851d1f7a00cc52187ad13fe0b1c3d58a4f0b4a1e2c19f84ed0372423405485370aca266c02381c514ae131433b86791582125c1cf8c45090205648f0811115421c2c0d9911a8a6f2db44db8fbd0066290c2b2864f240e1d4c6df874d162a295c4cd82c513fe1e2c3d08a4f038a29a42d284d88a3b34ec20780e381c63daa28bc56505fe1d4a276cb5b054908be117839f205e10ac15d44c5802a10ac52040738aca1cbc26e84e7240e2dac16282f905fe01cc7de874d0f1627fc4db8a25098a1e843d58ac114d23b1c274c1b909b32f5c60a4073936e266c26e8a2509ca290c3978a57038a3ef42628a1300e62e241fb85a10a7e21ea262cb0b16922c543d08998898705ec0fe44598b4a111e19f8c51084b2d5448643b18b420fdc3498bb4875f03246ff43998aae2ba2104c03314d5078e91281e300c246720c2c125030a1192073c0e712d6268c16e89c0830b155c1f14133939614dc4e3412588ca39c40d2803315d21d4c3a682fd024a082409987cb030a45942dc911082671c1438181328413119410484c284e728144de895315190826232812509be29fc1f1412588ca1d4c17e81a50e9a137c01984d9024a0824099840f07c508f61cc817c84131094345820908b2131426387ca82670ec4005813307c5049626c84650e9a1e2c3a982fd058a2ba473884df034a00cc03d81eb0b1604943438731076213a488787cb19820a0c1d78399047a09cc2238aae89d3137c0c291650b7235a445d44d988ca130e1f18ae91ce200cc06685f30b7235e211ec5090a1a167c0548d690d86404c45488af104a1f8c3488a87047a3ad435c870e898313942b280e51061119606a920707c5103e53f8b4881ab103c908803301aa11941f1840f034a2b44805917b207e16cc890449b8ae62b3a248c687040a1caa23dc7c5165104ce30484ed002601e4099446580662cdc7de444b8e620a6614b829887d7006453543b99362292c506897113950ec632c865b00e10d062158c88839746fc5c541a58032103a0bfc4df2225048e7988c4d0dca3812043c0a91bcd01ce03980170f6e021a068c5fd0f01021e4e880870aca2c52039c0170aca272c010ca4f0e9a1ea440440178042005c5358021199900967588e4f18290086225801709ba034428a81a509ca139c399872f00320384039900b004a00844fc8979143e28f45298c15016a02ec7274021834a0064012900b01c2482401089f312e628ac0e58c07145100860d28019004a402c07091790042280c4c183b916c500860d28019004a00842f589f71c2e25da010c01920160ec490481a5004a0384232817f042601d46ea8d4f09e62f4c0108c150d022b0447a83eb114622b420f81b90fb2211443988c9101e16143168183024505fe00c900b0552038442d8aeb10be211443788a90b061614316907f19aa1d7422e811b02fe1adc1968e2502c20ca475f81a91585009680580e1127623f446189a712d226bc4d889ab135226f44dd85430bd62a44438886f10be229401283410eb901ce27484e70e5e1f0c616851700e648cc443447994aa28ac524800f1309119e4ee896d13b6262c42a89e480e7484426e844b002e1f0c039874e80eb482468984f300ea25ea225c01708932b447de442982da191a20fc41f12de352c4b4441f883e0b8416e898c883f269c17389868827183c76943c59fb6421a149c0bb09ea13cc05a83e700ea44b44bd421393e627e4689896e835b1c44389800a802f06b41fd8dc10526005c3d587a90f421e2c20184dd09ca13a4273872f0606084c3a98ac10a2e48ca149c4e909ce1cbc28e86110ef641aa109d0b101c21d247d98a250eb222a442f83c5149d005e0d683fb0f56137427287a1055203843d48dc109b21e2c201804509ce1454399872f232213040f480170826145c28e86870ea63b643a48abf058a0a4c23d86e70426126c0dc88b900c6107c093832a883f27fc47b8a68835b145439781ad0efa30640d6877d083e100c615441f8e5e145c34241ad8806107c0d643bb80aa2ae41dd441f8a2a3a0426044038f5a25521e1c5a107890ec655e8a0685e3139c00a80130ac2107c291852702f231ea073d0fd2306269a06cc019149d006e33f864f01ce036400d8071232207a456b401b81ce0f0433f8e110036193c903801909ce10ac6448a7f0d123e7c1d882f087831e8420b43b18c9e1b543678403175239e424d42f188521c6403c88ec81cf193c7fb92071c2219fc00c82f10d12340c7cf84c10a2a29fc0229061118210a42958c1d00e2039c7b08faa85e3193c9038427003219fc2158ac103b238448308a2505e202ec4bc89f913c648044e583c31362293405a88211052))) (q (q (ReplayFast.packedGroup 6 0x262c4d2848108ce16ac19c87b70e9e2f9c4be46058f5e3154301c6010f0117ee3808aa688cb180c4df42e9896212ac2ca42618dc608ee5a2868a81ab1824302800a80eb0bfc11d400f8c3e01d4150800f0eae277a03accc30eae0c2c13089530f1e1cf424080d5212e01d4497861b08c903563ab826112a61cf4240878f19861adc14687c31dba346c3968b190a5a12e44c580d50b5a24bc2f58d8684c3330c1309211212d09863ab8033125e0ba403ad20700ea0b744be407599861d5c185807510fa481c4be854d1b86262c58c855718c21e2c13040758b4a0ce4185856100ea425c3ce8bc30bf6262c05a8e6f12f917ee66187571ea2098630d895280eb330c7078bb912fa262c2a18dc2801f330c3d487570d6e003c38087230e4a1a143438261094a002c03a82e993b6120203ac70109de17ec4df825e801f0064174807514b6267c52989bb207a233c007863d0ae21f2231ec075003226ec467863d0f523dd45928987060518f600c898d1471003e00c8a391376296c514863d1306003c5238033131918f600c89dd0c7a280a4eec019145226ec1978bed142e46b463a48cf8032267c52d82e9119e285c4ee8a29215a2fb45b582ff1d51277600c8b190f5241244a948cf80322c2c3d4910e80eb006446789dd134a120419c80750f52277e4a9873f14e501d64b6874d16322c2c2b2898b12fa16b46c4882915ea01d24eec64f0032276e3a08a7293b302d43f0451f8e7e254a140c7c70dc6147c14049bf87223df2140c6e300160a1439240e39366149c29180e501c60a024d9c72f14f6145201ac42b085a00d24d3c6e30e4d25b64b68a4a8d731afc35c888e931b1cf44a9496d8d722932174c2e912d9120651986b914610ba617482c501de3eca174c481119e0ba41628fb3134a0b8c56c83369317288c35c8a2090fb284435c8a0e89030ba44c682c51f66296c4cf898b137640f417183371c1e1f0c0238a1709021a4c514891d159221f457a8d1b14520b1451c853109e613dc0548db701c21cf40198a7093170b147d980ef12d90ba61628fb3134e267c50182e905b6262a4d3c2c51f66233c4d989a713f526ce46782c51f661ae44fe89a785d20b6c19b80ef134926364c688cf12fa0b9c84b898d12fa233c1768337058a2b647d949a59d2a26ca4c6c2c51f66267c4c182e105da262e4dd80ef066d25f64be86b912f5261e7d986b71d461ec43808723094e1a324b6c03b066d257e3d8870112bd25563808d230f6205c60b48a950881004e00981710021004e83b81710025243624a841091ef1eec5cd436d8cde0db46a148c3816a00923f4c46713d1179e2b08b0b084e1f14450804309470bf43a9446788ce31845d7446788ce158463844678946276c23385770aca277c2f389e50fd214dc3d4890c8fd31f0c2c645e793c600644f684a313ba0fdc62f885f1152179c31ec2ff15b1179e4f1801913da18f44ec88f7007241fa26dc1b906ad119e233855d18e1119e4b689db0a5a00644f684a313c615ec26d89d915b61f0c4d285e70f1e27bc380921108ce193c3a7825784ae1a1a2f3c4db13b21fa445484a313ba2b6c4d280b50f86278c00c89ed21f61adc461886110ca2a8c41585e713ca3bf44f386f91c5a34544c545e795b6269425189dd0c9e179c33b48c38946277431e84fb1a6a0f9c67f89e48fd3128c4ee8adb134a02d431e885f104a13ec69a83e713ca2e3c2f3c7e9137d136e4f1801913da128c4ee88f70072385c4d244a39186269c4ec898d12da25544d2863d13da41f44c389e311ee062c26d88ad115e21cc3f18cb513d2278429685570c5a277c2f785e7094527866308a78935315a458e49a793d21f0c58c8c70933302a427681b916f926364df85710e7e27bc63089e892ab25544c682f313b2278c47b89e9003200e44f6498d81de27a2416ccbd00e118f631e89dd105a261e2b48acf13d120b64df89e313d200644f685a513c200cc41648ed834e077231ec4f111da187c461863c92e31394207495584da27a24a0c4f71d1e03d2476c9e311da277c58b8bae91db23b42d589e10066243639e89ee8fd306e490944d7881646a426b8b590cfa01843f449098ca601c247bc79d11d9186e2ab920715d248440738ad10c3523b646189ec813f230c04f44a3894627ba31dc7d5057d0f5e2b08ae900862c2c5fb842708ae22841eb863b09ba3b1246cccdf03a6030a469c6010f09233657c8701164a022c1e385fd0c02130c5a28c4f0cb21a2c2688f64918700644f448bb917e37ec2618c2087df199c33281bf07dd22e632c865b20d1226e44d8062907339cc41c90dc916f1ecc466489b9e7202fa443c7a10f0521ee06187348fc31f8427a48318eee3afa37fc6ff188520263ce8d948ee31e3c6b24607858e181a1e7c015079d007e59b801e89cf139c3b840cf966e033a3fcc0330a790c1638583048b9304c42e447bf8a2a41423dac2151ffd17ce26f85f288e317342384029966e00a2271c70b168104ee2708d528187138409d4071818601c2095c12b00e104c60988070817f02fc03840bd817a01c209bc13700e102860508070813b0274038413b89c601c204cc09900e1023e04780708027004c09d4011802204ea074c01101d1173e06385cf081614423cbc07312fd02ee90480bb143d084e5a9821281d701cc075477d80e6) (ReplayFast.packedGroup 6 0x346c0c3c0192049021e3598095030e28ac04387211409021e0238095030e28ac5b089bd13ae268416480dd14aa0cfc167808714ba2e4c0e284470446440a043c3a114f21d5c26e856516261d3432784c50f960e7c15d8035010e167c622810310f9021e19f89df010e1f22167c095030e28ac5b089bd09ba159450c82cf0c9e131481742cf867e159452e8a6b075222a44798bc114ca195c817418787d613c419d8a051342025406e89d7059e061c0e0864714e2193c2628b6d158213a44de433b812a364c68d41c18f16346c805418793422e4c27880dd07d6191c09c8a5d14aa286429f8a6b067617dc4de409587d6182451589a11432261401e80dd14aa1534538864713ae277415080b522de0d5c04a87e912460ce43278829104a2bd445484fb16ee1d8204aca711ebe28ac4c280b513ae0b543238a5512c623bc18580d3149211e46ea87e10372070442d8865030e18946938845101616142c18a6501ea025422f8d5086af18244ee82a101ba275c8b78a2b130a02d44d082d50c8e29c452a89df01a6292423c8dd50372217c45483570eb1277e4ef87e893bb27744de8adb14d5277e19c8bc293bb182406e8a6b003229c452a8a2b005245f24edc06d137926fe0c582e701ed267e3a987d7133d1eae26e85570fee149c0bc87aa8c1329ac2ab86091626267e61683028c13006453880dd0c12402c01c40dd94d6176c53587c10e9a26844cf8a190aee261401e855d147614b45158a6b005226f47e880b505c2193c2de897d07ce250406e89d6937702fc285401182e600424d2c2950b1208cc54d836e8d670fac53844af8d5e1acc257847491230c8c4488df901b5267e24d86f4933301ec03b861c932315e45678e0f0af231845028019201626448c589bc932331843a6833f058e295400c898d15ca13b40dc8c7516961c6c691498d931a167c57d84df1af5263619f82c7133232c226bcadd09ae47943e544d795ba240c3e582f305fa010c26b47d38a8e1f4a4c3c98702d1262e61c84c3110d261e2b68f9d0816030c0d38b8e9307193c6e6497d8cf2069c5d9496d896230e24b2c685085a14943c4817703f9254e7ed885f200908ee5f587a11872221c1e38b4f0a3208ea3e9c0b50fa50fa61f484848ed30a540ce87691c0d24262a8899a91a7196432d8070822315c462b80bf0221233e0638510910b12b435a48818aae15743ab86470e7e42a21b2c6f90d5d0af605c8ef0844b0af41b282c081731d5c7ab819d1fbd000605c80010449135e205856d08b6115c25284d690ff3d3c0694807976619e433a81a70e361a1a3b4c4dd0ed119ee08b8e0686cb1cc440387d4857f31341b282be8a0f195448442bf8bae313459581db0a0e0afc39887d5080a19ea283cc4d03b6175c59585070cf60744484487d86321c0c79d80be90ab00643cb48198f021e0c1c982368e1f180438748098606268c7668f75136d0e2e521838b0f2d1efe72d8e7f0f7d0a3e1478c368f573bbc8ab84110a191bd60ce8fbc8bbb056c1934573959e01ca214c07908510fbe2e6805484e309c481543cd8f061e041c98600833b067458a43838e8226420cec55d033a09b47e1419d8aba15dc0ce820192d61d044ba419d879a3dd41628019040206743f485690ae615dc29687ab00660e0c4e289c313460fbc42a89cc87070f3400c855d1a9a1d041c143cd8aba3f0a100c19d079a15742b485730aee1eac3a785dd1bf60c0c7e1864f0e022dd468182011fc22e3a2eec64f071e2ca41f9448fa2d625a416a89a284ff16f41f9807b00ee07b42dd827f08c30f4c5d943f39a1616f21f7c9d512d627244e289891b862f844d143cd8f560e1679e88d2870706743f485770aba25d42b48a1b006628b429687ab0e9e0b146e189ad04da28d20cec7ab07e606743004125939a273c09287c316521d3c56e8b0f1632262416289c31346271c349855110fe20ac48a87e912be31ca092c42513822ef409283030bb6272c3ce803884b31c1c387422387ce123a092cbbd058a04944e0842512d62404463893f139e273400781f105ee268c11185db1395088e19f879d0316177454688a9115622bc43c88251b3a22243f186651e2606fc65a89650756207440f825910321f441f783cd1796088a092cbbd13822734212896b001e0b1443e82f7134604944e185db030a272c4e4879d0a9a062c2d28c83101222a4456843b100a21cc07b862d01ae17945628132824b10944e6887d1ea215b44eb874d001e0bdc4d189c1156622bc3f1879108620cfc4b587c1139632d41c1838503e2240449f89cf139a1d0c34b81251102272437a806b08c2221243ec30313121a4c4e1856d0e9a1e2c01c4425801e273443e8f511c1e275c4e08e5906020be44c489a3067e1094559487d939a003c4e18e5905fe0c0417c89c11312268c3498dcb0f16119a1d7c2f5075d205624a8e368f9338ec3ae471f8f52309c31ec4130e3d03361cc9207019918262ab8c288a3f205432044818af60c568de84130629003e3ab8a731986003c380851e801f1d5c539800f0a3d119e2b8874c801f330c3ab803b066e1adc01987a9125e1c8c240896d0c3e119c00789a51eea2dcc304897c8c3f1ea41f984a709d518261628cc30eae00ec19b8a73001e269456d86e5212d1206661875700760cdc3d48033125e176c1368b170c0a)) (q (ReplayFast.packedGroup 6 0x290a1b6c34713920ce40008023055606743ab80e10aae1d044734365917e1c140e6c1cd09850d1e19c800100460aac0ce8757068a03842d2855712790d1641188a506721d8403686b70f16193c3a78677058a36ca155c8a515d61d5c0438a4904721824148cf5f2422402a11cc5690aba15dc51585ab0759037e4ff8a4f168e290a011c823114a1d343a9878b058a39cc26d8aca8003037c00089a90472008c4ff42398002176c06f42358542123c4c482cb12cd016e0dc81c505222652000cccd004600044fc87c301be1ddc58c8c74800322943c78e730d6e0004167833901be208c15282c516260de2000c8a506721e3c3ae8e7309060d1c0298835001e1a6400088dd00a208e41c389cc800322943c78e73001e1a6419c875d09060d1c4198ccd01be008c029834500b623544fb87f30fb6206c3ff8001037207141488992800313c441a882306720a9415580010596272202dc8a50f1e39cc00783390eba167c35b8ccd01be208c18584df00b60d9415580a90a1e3114285856d0822365c37f904100be01842ca8ee71ada12d42da823511c50d9606f80230372071439f89c10522262206fc823114a0ce406f836506da125423c8a4e892b16b43c7806c88f31f0c3a789cb05fe3a121b6c36501be1ddc45283390eae0c2c8cb8e730d6e11e43308a63144a195c37c87c306da1aba23cc8a5067239cc35b88231442193c33b81b9054a0b1463b436581be0a843e28365092a288423c8b290c9e2c7c13f449586ca037c41182a10cc228940a1851f060f25cc18382e1131d0d9606f882306ca1f143a7436586720b1417e82ff15960a9c18381b9016a25ec3278b8f08f20d9206fc0230eee22943ab82a10616037c4f98823067227fc3e0874f0f6e0b145db896e86cb2b0400a86ea860f0ce41538acb05422454688834a804720d44528ab306f61adc86e821b199a008c3308147001d0b0e3a9850b04130b1464741478cae0d92011c8a51c6a20d41bd8b67028e2acc24186b70f2208e4029882300462b8456587f30372222c36286991a46003a011c8a51c6a333401182dd058e0b144b58e591389008e16e82c7114a1d5c2788023041225ac29a830684130b6c1d082a1083e1edc4ca4053914a00ec4ae82c3128a014c4b1862f033a2d1c4a840538586251402989490076257404088a50f2238d42cf82090152181c49f4209988a0822167c1b91a450b0e0298949007625744ac87c305832c6415cc93f0e82252a148cedd05fa0a342b8856d24350a2e4b1819d12a108f61628ad884131cf44a541dba2821674752860282bb1e64419405380a601d601d895c80a72294029806d15d605744a8863f0f3a1e3c49a894500ea258a0aec8a500a606744b18e35128a208c0a18935124624fa029c8230b5a254401d895d00a602d449a85770ae5014e19c82a7058a014c050c70d1269014e19c82e11b4e24e423d8944803f00cc535803313ae021c0ae859f003229c40298a2b003e034c3fc89bd13de02842bb85790aca1b2c09c887510be402c8c440a1806626f400c8a7101a627bc19c80870ff228ac4c280b50596277c43192110aba402a029c033010e057426f8f1b0b8a16e40c286f9057239c43668d2d0cae23fc89f805321ee068c2fa8735112e163c00580a10479057601982cf1f76193c019808702ba0b0c535415d80662814043864f23ea29c40ed89bd067e05742cf8a552016082424a828b14561fe4148917d09da15e416081b915821c6c5c783d319110a2e78d85c50515125601981db010e193c8fa8a710e9a46348be8a2b17d23c6a0edc033010e193c8fa81db17c21f5c3e542ed857229aa0edc64f0066407c2df81db13190b3e01982091f760ae6908808682bb00cc0ae89bd057200ec5378a6b2422281416389d6858300cc5158677037226f433a80d30e9e0f9c3f4878b067213a4454885f104a3c9c470920713090ae604389a105c629ba0aec2c50066057415c81db03b22a7c0438a6f0fc2214c651849519fd0ae639b82c1194619da0aec2c5006605741678a6e82bb057401982b903a6076c0ec80631342126424a82ed130a18e433a42b982ba0b14019887d05721cc44c6c6770dd229aa43ecca31a45214e16280330fc23884651835b1e021cdc33b47e1858a0b040ec89d705ae26823dac2150f6a347c2cd40e998162b540bc80e88b2b35b430a85948e4319d490a86ec8c73194c05e45a98c4a3cac2d44625a22a1db2304cafb0eba29c2094c21502be056c0948473014d17de05f850c89d3276c4f744d7802a197c25744cb849e056c03144798f8a214a1abc38b149d0cee265840908b504166668087810e29aa06ec65109ae1b3c5ac408784e6021c3eb89bc810f021c06e8a051c8a29da06ec01914e209cc04380dd14aa0cfc19d864718a222a408289851322275a19dc01914e229543ce898d13ad09ce1ab89bd06762814535801914e2037480589a114ba071423c82731152209474489d688f3021c5358657168631d21d4c1170e690e7e26e840e8677021c19d89a114ba0d5c4de81c5010e037452a898505c229ac00c8bb914e23a345154357810e29dc8c58b0b07ae1e2c00c803914e10cee7078a6a859f03bc535427d83ca19ba043c08718e9088e2028638830f13842858509018e2a4c13e4095830e402a043c0dd012a021c0e0c78b0382) (ReplayFast.packedGroup 6 0x17bc440894a80db01d40798961025e01b401c895881bb261c38580dc81430b1417380a080db25840368945057a1e6c3ce895d04da2542036c78b161e25743cc878d00d904be4ac812f0cae07c433788d70e7104be37c893b01e6258432b806900ce01940268049009604e44478181025e072c13e817e83970cb4041808110221f7c029884112862d7c54d8375069a251416d83a28303012c026806500ce01a40248139111e03cc4b08d1d0cde2aec1ed81e5022e05fc4a18023102104be025804d00ca019c03480490272223c37c893b01e6258432b866f03ca05fc408805312860ca455d86af177e04bc0c7417f838a020c03f81f703f20b6c17182e10d2625144ae89351c1e251a09cc6c7028d03ce4ac801900e901b64b1806d12a102ce39a851507ba10bc25588ff030102c62308eec810f195c5a14027804e18b200fc01f0b32007c02d821701e6021a02dc139003f29ac02d80870a7a021c738808700b62ba402d80b3137a02c400f817e8163021c4c289d7003229c402d8edd140a0cfc16e8a55031602cc532809503e223bc498896314922bec0f981e70c121d043e484ed016222b44578a3b06fa0dfc3f184dd07562f34286827b077e0f9c40e881f00d61fb425d86bd108d02ce043805b1dba0254502801914e229540598afb03e608244c281e3031626f416e833f0f92275c53c8741147613740e5850c841339c404341f38152079e00c8afb010e016c76e8095140a29c40f189bd1962275a0f1c087073229da059c08700b63b7404a8a0514aa007c26f850b015202cc4f7908b08d611cc0f189850316079c57489bc83cf181c4eb41e39dba00645b085f3017e0dac5df8063051208aa059c05b010e02cc73789848167007c02d84df0a16275c043805b1dba281416880f10152007c04a801914e229545748d6f137a35a4059833f0b361a442398823075220f472185928397195c68e83d30751016e0e58a55010e28ac02d857903ce0bb48bc89bd00521f2c5f0405b810e095402d41db85fa1f0c1468afd17c208640d381e280b7076c04a8a0500b622a41f58a710c8e305202dca19010e0ad402d86b283b726f40148a6a80b7016c2968a550eae28ac32389d705da281419f8c51058e22a4276864f10be352202dc05b0f16085c3a6405b8eae0a42011c05b00463eea02dc05b0046306a036c7b30e1601b202dc70100b5057649488e91505016e02d87af02b901b6036878282bb03440118c6e81bf119414040b98f5e076a036c38f0c05016e011826b004600cc03680b90eae40b4779878b00b6229419c82a10f32169452c87610d6e057406f8a610ca21bec3578e2d11f5037e4528339004600cc03680b90b4a1d843cc8757205a3bcc3c586bd0d7e037c02d802314b200cc03680b91de61e2c24e870703e60dd43c384b11a0507ce01188e91252014c41a90dd16ce087c08e85b282bb229419c8023006601b405c85a50ec21adc02d87991a46296206fd14f164902e652287991479016e019802300b601be01d8a4480b700cc02d86610046229419c875700da1e2c816806f0f3216943b086b7001e1bec3c188350df6008c8a7841303e501be011826a80db00cc01188a506721d7401d8cf280b7008c45283390eae33f43ae8cf3149e057452140238046229419c805b0ec2003c35b80df0f1601bc0ce88350172016c452806f00460ce43b0800f0d6e037c3c5819d106a1bec13481f280b701bc0ce82791f36008c13c806f033a2f640368823041239a490882351596245402d85a51325082619c882300da037c3c5859f041208e4380806e8413155c62282090ea108e6037819d01be1e2c1858ab50f06086e0bd808b0c2902e610d80b881bf01bc0ce806d04f2008c41a88a5067239cc3ae86b7001e167c0ef80df0f5a01bc01188a51ce6003c13c819d106a01b435b83390eba167c0ef80df04372bc438581f385861e020efc19d0f523d445b886fb0f060dd40bd90dd04361ac447184ad1bba0a72037c06d04f2000445283390eae0aac03786090273176c535406d84f200044528339027201b40438a49145607cc3c580f381e61d52036c13904f2008c41a8823114a2bac19c875705420674070876100da1adc007878b03be0d5c5b886fb0f060dd40bd90dd04361abc358865d095a002c23a8487156d077e0ce8a25213a288476e898f138a0b2448a413984f2008c00088a515d60ce43ab830b02720674070876100da1adc007878b03be289484e8b710df62bc47ac87830c2a129c2568dad1dc5077e5758001004609e409c88a506721d5c0ce80e10ec2003c036882304722bc42b281df234d08e619c80530002008c575827902721d5c0ce80e1114a01b43b086b7001e08e43c5852d106a0a84279829f07162dc437d82c38f060dd40bd90dd0c2a086c25686b084731e2c0ce852d15d615e427a80b5234e25fc47a897b0df61d1c7168234827314b45248a2b047216ac52a8d1309e626142bc813884f3008c0008823067200cc043818505861fe45158a6b0cde09e40f4821484f300cc0438185041e007c37c8d1d13ae0ba473a8279130a35b4652857908e636c2161c0010066007c411833909be0b0c155c001039713c40e54023855600cc0008023068a220453b42ab804600044528339055606741a38a3d06da1d840368c510d6e1e2c4fb8b2912aa)))) (q (q (q (ReplayFast.packedGroup 6 0x1cfc7448cf704e624b41e087e8834f24943d481a6830347942f340f59202072c0c080f50c9e24943d487011632095a0e5c73f126103d607a89170066069e498873f120103d63a9855d12362dac47a8b13121e14b4015802d034e2194405818111fa02d407a82cb1201069e6ea88fd03031f5c492417f8c1e43420b1c349052a255c8538236828b0bbc0ec828d0432387c1ad835d0db62b0c33e86530e6e102405e8044827300ec494405180021e3c2d28c830eba160c2c2823f08fe0514028412f8caa194c2fb40f3972a098c59240db80ee036a059ca4300322912050cedb1231012632081da8013012400480f106023dd43cb407f8cf20f4c56040498cae1c2c0248dc5033a1e2c7ed88bb0e9e187c24840098cae1c2c024820f1b8a1a1c0f480091b5e1c2c6e286570d0e083c0f48009006601fc03e40838e822722040ca85135d01fe03f819d0e16371432b8687041e07a40048081026627044e589c70b4a062c29d862d10de2294424858308ba320c35b84e28103195c385820f1b8a1a1c0f48009084606743858dc50cae1a1c10781e900121f3c03f819d0e16371432b8687041e07a400485a50e82020404188950bca02167508a34810716943a0886f114a30544d68b37146902060c582d10d0e07a4342852d0a9a392c5748a0910f626b4210833f0f92045c1bb87e880ff1c2c6e286570d0e083c0f4800904010126342896d1315002632b870b0d0a0674019823b06822d2428a82371ef61d247508965154e0dd46f5816d07361594059902705520384073809b136e0f141b581610d02217c1494007846e0b7a000c0010e7e24fa000c001127200ec4ae89630c5e06744a8800712c21e848c68be10e9e24d449d82c505820122003c081128a258c03f803b12ba06744a8862f0b4a001c7ba8958800f00ec4ae800112720b1417b893b0012001c628408192c600ec4ae80011b8a24e203fc03b12ba06744a88001127201fc6e2894480ff00ec4ae879d03c501d638a8de880db172c59740698e5e2f1a033c2bf0a1e10342028d210c7501960e48f9c80a71ebc3028c550e0e1c3a026c1c91aa9012e55b800a809301fc04089490b42150c4ec4009867e4332000c06900ce01940268049009601b444c8083027224ec0008945007625744ac801912c2079c19f8009219a072c41f81b91939000603a8959027224ec041800103e200644b081e700a60ae400c89610f861d344798315022e03cc4a1802310dd020e115893b01062574162812e81070b5c49f400180ea01b4025804d00ca019c03480490002223c11a81b9113201fc0408083010a1a4c4ac8947093600644a889610d72058c401817f0e9a2c2c6998add0a5a252c49a894901f2085c05a80a082ff00644b0878b0f8600e44a280091275058e00c896115d622940b1878b0f8600e43ad8945067e24ea0b1c01912c22c2c6998add129624d44a482170c7e02860c0893a810b012c034804d00ce012403288991a72069c4084083858a012c026806500ce01a40248001111e08d40dc806d11321d3c3a9878b014214b44a880831022205c43b887302c6021471f8961034a1e844a785eb12c5021616281f10d2625644a380ef0f86360c20f4083858a012c026806500ce01a40248001111e020c0fa895902fe03bc49d4083858a000411a81b903e2020c03f81f903ca021432d865903c2244405e8208810b0b143a9852d00960134032806700d20124000888f046a06e4036889900fe0214344841903ee10fc4a38d83041324d416a893e83ef21340d3c8771c7e078a000c00112b1028605087c51289000601d895d0c9e00643eb89611276079c11e800100a61edc2ed8ad1128a24d44a4894b067e0ab441f90cc800300ec4ae823d046a06e410487d7127600644b081e7034e193c00081f6847b1f5c49d82c505b61d3c3e1894483ef08243eb893b003225840f389470c9e07c4041807f010207dc0f285bd047a14b407985570aca21c44a48935100a2e3211ec7d7127600644b08c2d128a0cfc59f90cc800325444b1801912c2204440b88a5000221cc4a180f310fe30b44a789450b4a38d2104c7d7127600644b081e70c9e020c03f8081010a1ddc0ce87011eea318431789510d0e0b1429685a503ca08f431941e78412079c4a241a7846a07c40d389590c9e219c3448077088108f640981f6834f2564213894b084208d432781f1007625743eb8239047a1a1c4be81a70ce61a5420381dc847b1c0439e896284732b744c3871b1abd08d603a823503c7078c4b0423580da04e449d804b00d20134033804900ca226403f8081039600244a28209045608d44a882b912b21f0c68d8b19161624d44a480bb016a16b407c8f690eb108d60258069009a019c024806500da22640e5822b00122514029895884570b2449f42178a5e16b45ff90ea8413256411e89590f160204042805312a21e3c4b1862f0e02257c2d289430e9a008c296886f0c5607ce2f2878080a701fc04081430936176c49a8947129202d42a380f910062bac02980571286034c4a74009867e0b6c00481e78f3a1e441454009801243320e5c06900ce019402680490d6e348c35c4139807625740e5813883c700644ac41cb92b2060600c826d15b625844a8879d128904e601d895d12b2006401c8960825f03bc4ac40f38a5a25444b1816321d6) (ReplayFast.packedGroup 6 0xa467e3864f0b810956328870b0356340c3438c9b1db61ab477081ee8057076457488c1171e0954227802a81c302bc05b820e812300f413b80e10121021604287410265042e1c8810a81830d7c060877281931d9c2e6815b04a6018c2fc84930c8605bc24b8509018603247bc895b1cfd0326321816f02b6018c45b80c902020da42298abf0799079e4f887951431077e2eb8b56827b175462685c31e6a04f420e412f88162d64397812e82c71e2c5d0902c8227133422d40c580820bd406283ae81c320040f3406f80de01f603e8a4281671dbc636854481070bcc3d6819d151e255c0b18113132d01f605982ab033a28f403e8993010628fc00c8a4701c226bc16a89f70f3a077c4978dca83bf01f44c980e1135e0b544fb8083147e006452382ab0f5202cc0ce8a3d0df62dc40ef87e918aa0a4427541df85b61e740e289151192372c410859f19261adc3f281de85ab0aac16a8a2d0e82144a16ac2af05550b0648a8ae70aa10abe3d4831481c3006452382ab033a0abc51e40b38556067451e8743148602cc52380e1135e0abe58880390f3a27da070c08300fa290c1558993147e1a4c50591ad12ee3dd41628f51033a1d0c05980e1143a3a7451e42598e7e007a0edc6570751020600f87c3199901f63a180b300fa020416a80e080fb0b0403e4081810228740ed807d963201f20edca85135e020450e878b148600643e187a90f82291c4fb801f147a0cfc71a88af0fc639c44bb83811969020616f808117c226ba040c083147e02044bb82df1916282c1fb82d7147a14fc1578a4706020a8412c801f05c627dc5218e0103b60a3408684f307920f2c42f838d065a2e0c45487610d6e4672171c2af148e0b5c51e879d04b2007c0418a3f010225dc16f8c8b14160fdc29f84f310be22a41f88009125d0966040897705be38042b2825885bf02044bb8a430f520b7c505802d18e90b7e1578a4714861f0c4fb87a9003e2cdc4d78e351152217c16b8a3d0106312c51f42d7810225dc29a8a4285531cf400f408181020aa42a18a3d05ab067415542a98e860aa405a84f510ca20ac521921113ee0cfc73a89c88593485433a845b05922ea437642c98cea116c22b86d11afd00ae460802b0089020e04182c188da007c3d48a42855b23ec761408381060aaa12cc73d1459020e15689f7033a28f41608a430032291c3a7879d058a0b244bb818b04b20cd40418a2d163203843e48377139109663f48c2704b21e02164c2ad14860b0e63085650a6d0b0632781cd164a290a15cc651056b0ad461042ad855a0aac14e868d14850a7632781cd16221d343278b291bae0fec14e83f303de39b44be84fd1ed90ad60e688be855f1d0c05942ad961601f2155c46d003d0aa60598a46853b193c2de8689046e2e8a149c07b00ee18520eac48b1dc61e0a07cc64f03aa19da048c18b05ce26fc04880f884bf1ea455a825f0523129c7c0428b92421862144c4dd1b1d0a0603d87070fcd09f6038850a836f2d8426e8557036d09ee03d80770b7509e63dc830284e70c0c58941d18a22143462681d10185045606482f50ade01047188f170229089606482f503b20892136c26d018504d6206813484db07a431a426b80ba24141248ac284af193c40340dd8c9e2d6477480dd1e1509560ec8ae905ee2bb42828224847f031c0b0423d826e1ed209ac6db0cf904a603b8135025211341f180d589be035423b87f6825304a426f835908e619746b68f1b045a40c41298920847729844da82cd139d06d60078758825300cc7dd81350252436c01981171ba20e6c63a4129836a045c26f817b02f242440948d6c836b045c09a807909be25340bd832b036a1722094c135064a374423590990252018a10ac215026e166a11ac6bf0d7a072a115ccf9133a45444e94217867a220a107c1f7039508365098019142d057603581ca800300040ae41bb80020aba00bc001002e06ea001c0170005070e00080170385052e00b8001029508260008017106d07e600b87d883ef005c3e841f5802e000454041e7802e00043fd406b8002005c03541e380021fb20e5c0010fd506f63798778834f00644e841919c7e296c514891d0cd105d6712848b09ad04e67748d9a822705d437e4109939627043ce80f593a200644ea40e58d6a12b424640a58cb2196c768404983220394089402f8f62104c01740318ac620bc21388f30a4e196c88d402f970e002a00bc017027100b6213856301c5005e00b89130e822402015c2f90ea62dcc3a587d70c9e02944608aed1306076441d829502123fc424b8eff00fe1f2c10686ec802f00ac016803101ea247c0d38b0b1216072c47a8017120e00bc47c86930092243c2a383f7087a214440589bf12362b444924049834e2c62017c017039623d40d38b0b121603d448f802b005a2f8447e8b1901ce243c2a383f7016a250200bc1a71616072c02280f5002e2f840248924802f072c47a81a71616242c07a891f11f2005c2ae85571236243c0de88fd05e603bc4924017834e2c2c0e58b3d11fa005c48080f5034e2c2c485891f0d26072c47a82e1005e20440e28a89178a243a0e5c1a71616242c07a891f0aca2dbc48088fd1c0223e40e582c90d2600bc0e2890710221ff443b8ac9121d072e0d38b6f11fa24041638b0b121603d448f88f90d2600bc0e288111046)) (q (ReplayFast.packedGroup 6 0x2a40a78045173e08642cd80c119120a348f0870b019e3f04887908f032a29ac056846c837712fc31181bb074d06ce3898236834305bc6f281a100be05540ac85711cb906c6205856709a2013422d81d7008506be59580c703a10136205856709a23ba4026885c83570bec6554111a326153a07ec6930cc90096012819d08920cf401240bb8c9e09fa042c64f163e0d12015c011065100a662a863c804b00a4019807d004a16b427880bb0222392c01580fd010a06ac40491b70f3a3b5c461896b0366259a0d5c085017613c40888e4b005200cc03e8fc31eea257c16287e90402370c07f408580522c440888025010a00e43ce84230211021607e802b09e204440428029004a16b43ab82bd035e00cc3858657055606c434340fd80560444014803309e2193c07e870b057209543bf82aa81fb00a407e8b110eae1f5c15e80bb09e204447258085004a16b40d583e709e62bac15041ab8eae0af432784f11c9616b41f08759115a21cc8db889517e60cca07ec64f0056044401484f103561eb43a6858d1f861c0434280fd02d106ae01580bb022200a41818f98805702ec27881111c9600a4019807d004a06ac6e2802b236e1e7407f88c3040100ae3eb802a835700a40048111010a00942d6875703562cdc58882bd035f0a7c0da41ab8052002405d84f10222392c04280250b5a06ac8db879d1dae06d445488ad10be209443984f509e645145f9896903863a220d5cdc5005104460d580250052084c00481af001e00cc03e87570b5a371416d811084272c2c2b084271366148c3bd8500835f06ac32781af084e26cc20741af835600a46e2864f001202ec01285ad09e21d5c904804505b646444608e0b0a2a06bc33d834108560f9438b83e70dee13cc06b88651016451a0d7c0e7005200cc36041ab8052100c01480bb00860b0c019807d004a0b6c0d582d5042506ae014870b0176010c16182db05ba13c40d783410d0a36c40d5874885ab1d5c01480bb00860b0c16d82bd0dc200942789209006601f44ff897f0daa230c3b48808835f0b54215842d005202ec02182c305b60b74019875306060a64173870b091a2a8434381af0a290b9e01480bb00860b0c16d875306061d5c370803300fa009410987690da9084e3ab85ad04250b5601480bb00860b0c16d82dd05aa1d3216ec757005200cc03e80250b5a195c327821285ab02ec3a983030eae00a416d86e100661a1434488a705321c543bd8e97035e14a45fd86d485872c2c2b084270f522282155c03305aa1a1c0f78e6d1cf502ee01480bb055506c60d88744835700cc32b81ab0d0a1a1c3a28e6d1eda30440d7842d0a410aae8c68d33005201cc630874f0aca0bfc12f42a190de095a14fc8ad10e6095e3cb8bf313fd084e007811192a60f0a05dc7a900e50146173899a80533ef463a801f0e7e13c401280510556034c3f48213017616b401489a3092a22a442f9145240e0442028c051116a217c12b4051804a084c02882578426009400f80bb0b5a13c439f8c75138614fc27983e713a200a48a292070aca095c3a64051803e17ac330878f09e216b442d885f108a22a42c185851cfa1d7408d86b7065a1cfc463864f0cee274402880290d360414188877924221fa41ba88fb064d084e012801f042602ec2d682dd053e22a442f873f1386312c4e6429f8f861e3c73e81b50d6e484437c866f0e462a546b181ef035e1ac2109c0250176007c2d690472416312c42f88a9003e13c42d6873f13a200a4082c9a318a2270205dc757017631d472282f481fb11144be40bb817603f40828c750c9e2c2c2138b4b14821a2438d85b081fb02ec012801f09e21d5c63a80fd05ea25c4014807d0e7e268c4c489cd08b2270205dcc7509e20b0c15080bb004a007c3c785ad0eae00b417a8087053e4844109883085bb333400f42c385860bf45fa8c748587007c3ab8ecb17c21f2c27880288177007c8c280bb24220b0c3eb8eca8587009400f873b053f0a8414f40bba30a1d5c00f802501761f2c5858be1236e0a7e39f8de081770e741764025949e009449e856118c20d72012ca4f053e28bc154802501760bfc7ba429f8176009452787c31a3502ee1ae8025149e1f0c278848118c10096278875713f20d5c4d8835912f202ec55482dd20160094069920110522bd4161829f09ed0096278802500f90b7616e833f09e200cc7588d3c86b30b0c1ab89b1149e0d743d489f9067e46341dc89948587293c1ac82c306bb2a6400f42c38f520b0a1acc357149e13c405d835905b615ec630435992f226c44fc84f10eae402c1ac80d3118601f21acc757201626c44fc897905ba2aa427887e9240239dc41486b715ea346467f435789e20d5c52787a91eea0b6c3a682f90af50d5e2788029149d068e0aa81a2869b067412c434780323f0a1a2c47b135209fa18ac31505bd0cf60ce8c74862b006437a42f583021f2c585413182620c9215dccdd091904462628565185a193c5bc87d7008e2b4427284c10576164401a81110a350bb661684a302090b7e16f910e84cf099c39c42e987ae2fd470984a885c7109c3d4819d0fee168c5ea877b0b16010a16fc2df1b5d097e0ce87011d420a4c12f42df94d20b6e3d487010e9a0b5c55a84130c22146413042d78f522c9216ac2930f110a5e14b8e50810b17941f180850be1) (ReplayFast.packedGroup 6 0x4e009809d002232640618731052a045c35a83d50a1215c472d8d690bb9004e04e80a90022005c2cf8af301f6018c072825315262efc6718323064e0b7c2ef8731052a004c6b4819d014236a4586801f1eae09ca072cc9916ca1abc7108f351e6e1cc432e80990d850276072809d01f7126424586b0813b00440728af3013903960088c990186142c287856d0446238a04ec0111932030c031865707523be444b85b70a1e14342b485de8023027418e82851ade1374008838d18e9004604e831f1ade137c18e8cb90cbe004402f84af02e606b424680e519ba2dc415e81da813b0aac04e80fb1ade08cc1b784dd04aa135c2a080f5068e2c1a12ac01704fe03ec1b78a9d1ade1374119865f002a027415591ed18ea3ed438880e516e2076e45e800904a903ee04e82ab01860ae40ed8cb90cba0c6c15a8557073606b435a83d507b611bc6ee89330a1a1fdc29387bf082a186431b80fb0ea10ad60ed8cb90636197415c82c3056a1ad2161c1db08de105463a42739d9232c413941db8186076a15ec7a10b510ae600b827f871a0962076c0c3020a03b42b8847d04fd04162ab8b02813b0a5465c8105069240dc1b7809d10590416082872f018613741b78353134a0ad60d6839518e9041614a8cb91ade424c082882d014e05dc15a81ad057208b418988da857315243588f091c4106b60d68e1c856b1aac2a48e210916122428742ab80660a8600f873f002d0a7e0af8372850b030c550427f818615c44dd427d99061d6c4d8833f13f109e62ed86f484e7176c4ff42638e3e2892095c65d0d4e04ac194423985be084e0128a24805700ac191420f8fd227aa104c01f14dd0746231845f041d019e2878067081a19cc87641c983c6215a0d7c65f1cc1069e28386712129066e88d8b0c827b196c434413b8c9e2be40e68f7e822b16a43b28114824b1dcc08acb65045a3132087c6fb0f4607443c141099bb208da083c7a71bb22d3449b4105852a2c9a017c7b1005e0d4411b402f8f62377c01741038bae04f2080c4d10ab6066a04dc0c300be10342878e5b1ad2026c19240f58712043a06ec7c70992133c005835b170e0e3c1428532818b15bc0628114810f00cc03740438c9e010c76f856d1daa31ba021c40b1d22010c04380f50a22037408240f589ba15b4637408789ba08e463740438392102c7488b8f01ea23b40b4864f16b213fc021840b0dd21c74063885c808713fc0e4840b01ea13743278b59008606bc0438c6e808713fc0e4840b0c9e04041648043020e360c60d410189fe03d40e4864f16b204140ce82ed120604041818107020603ec3818ce2820313fc0e4840b1d222e3c07a88ed02d231ac26e84df0186193c5ac871923c21c844cc8e7f067604041ec410589ba31ba07ac40b0186074c5c7404585de0112049c0c304f901f632b82b480cb005c01d89d2802f274404980f500fa019400b801913aa009401c82731389024e049807d13a200644ea8b19020901f609d807c810f240c13c8adc80fb021c4e8801913aa00e463a807d00ca005c3d48f750e023d6418140879396274400c89d5004a1e3c08489c513ae0494380808680fb2744032801700321b8c4ea8025138a176c0438125021200e40998303162601f44e341338cae30b43e1836511e1042632b89cb0f1604243c7836513ad021e00c89d5004a271403280170fae267c32782391a0605a44be83cf1b6200644ea8025138a019400b899f0aae3a8463a407d80ca005c1818f7518e5019600b896b0276272c04380650266271c29d89d100322cdc90889d51346270419f818b1806169403e803318e50196043806513ae0b6c4e8408782761e2c594810880cb1ddc09d89cb002e25ac4e88019166e48444ea89a31382009419f818b138a155c26e861b010e019432789c3045e15344e486271ee5021e00c89d5004a271409d80cd010e049209dc315004a27142ed89d0820b00944e240938f86274200bc0930ae2005c3a940f59382042418a819d0f22275a049c9c5004a03d200bc2ff0ae21d343c581a713aa005c01981050f96024c2cf813b139a0824131413b85f2268c2b885f309be0c0416286e902760a443f4413b859e2322082c7c113a1005e00b89d0812715c43a682ff0066137c2f9850b0a12069c4ea87cb012604ec374840d1135024e1808425177e084a00bc01913aa00944e28e71131215c44e48e6b1cb21d3463089c1058a0be43c587c113ae268c4e586270b4a0414451884509b2005c0e289cc802f06e400c89d513820cfc4638d27139e193c6918ac30d6e050470685850b06024c231845f002d098e00c89d5004a27142b88e591cd6270417c89a3067e1d343c589c31ce2262434981c506861adc3308125042719bc1338146841300944e28209138215b47378989139a272c3a982f9088e268a104cbb913a104be2b7812e83bf05c48a7878b18de104c53341d7964a313412581d703bd08063948aac83bf077c6fd8201001605ec57c42018e121c920ebcf2b1e5105c63c9879f0f1605c40148c6e83a30e541c9800b0e0e1b2455684ad0d620c4c3b741718f1640b43cf8793164a1c041e38af901160e5c5a2861504c6470c0a7c42715c5033e19682088183348c3808170815b1d6c3b0889d00661daa022c1d91b9a385433c86b7092e1ccc3ea901b07fe101471383d507a6))) (q (q (ReplayFast.packedGroup 6 0x213c40587e310de34940b3827704ae12f40fa809106ee06ea028c3470073011c010803913ea014451a403980720b7c0128021002600443f48b6d00d20bdc5f08b130f9627cc4b9906723fe00cc7a4806e80d32db401c86e100d200cc370801300221b52041c2df004a004c00887e920ce1a02034c2df004a008400980110fd2007c3e5874d163222044f9877112e500e616f801305b6025401c40678c9e236415f873500ce1f541598405171d014600c809b0f3a0b7a010c013149e004c028808305b60254034802101e20c0c04dc01900720b7a041c01300320b7c0128a1f145e0aa47a8805104bd01a60098083003e1f740098a4f003201a2041c0131eea293a034c2df004a2c4c50f40518026014406c82de80a3004c0348011004a287c2ab805118c2007c04a861a80d3004c49e40518026293a010c855002625e416f8017004a287c2b88020807f01443cb402b8352182a008c09b010600ac35b80110c9e02840218cff080a00fc08b8e82807f193c07c85bd04f607ba008c06900561adc008800f05be1dbc01f80a1002200ac00780998cfe0b7a034c011005601a400782df0d6e028479a85d5013101a601586b70106026c050864f008633fc33b840d080a132c12781dd1e6e3cd407c829f188900ae05280a10086193c041809b0522030c26e806903da25f420684fd0e9a1d4c0158f37076e38ca015c0a50142020c04d82910c9e010c26e806912fa13f43a6840d04ce138406180f90e66033405880130022034c3d091e11ab600aa069c8911e6a1f2a066c0830136028426f8290816302c415040a5802e029412c80b192be034a052cfc30026020c04d80a1014a01bc01981a505ea03343e580b0819b020c04d80a109ba3f1c0f08011034a1b9c09485570a2e04146b48eef01aa149c113842b1e3608f428440b18efa2c6a052c0a109ba029400880130106026c7de83c10162105c16f827d115221e4066851d05c503365c48a5f136e242452b40a58026026c050878b15ba3f0c26e8557082e07048128fb1029a09bc21680f48107005c052808304b1029615080a116c20a5406980cd014a3f0a066c0d301422d8402183d71f8502960db8e8311a6041204dc0a101362ba459b8fc48137028404d82fd1b8a2cb204dc0a11ce2004407580fb1632026c066839f01d2010c6058ad505e21cc40528185117241dc07684b7188a440431b82ea819b028413c80a11632155c26e87cb019a193c18c822f113e2ce204dc0a101f62c643c584dd01d60b7c73880e70022005c019806f033a034c1718fc70136003c13e88a9104a26dc08280a9022a2eec4fc41158b4a1742082c55709ba0414286841107a61eaa07dcfc301a631d204dc64f01d6028473880110f9619ec44f8f5d19fe1c8420a84991ab6026a075c019014219fc7e140a18142009416f82a107820094072c34705bd028605082a1144a034e3808ea10f52309c275861f1f023dd439584b1040a1a2a050c01701420964058c38d0f5a0fea051cb0b0f860602008c0130021027632b8231118a063c1de40118022027416f80250542098c04e82df004a0044050cc91002d027604e82a10f42206407581b30f09027604e801101a631d43d084e31562203204ec09d00322a7454980a301421a0c39a40a19526017c31281530d9e2a7439980e50d4a0c9c0758347016201e425a84b3014102c635286a3022e0044069828b016103ae388841481cb2a4c02f809d153a028c150878318720c6c442841481631ccc2158d8123d61912051c73102550286291852b0aca2eaa04ec01101a6005432f8233013a2a745498c7d06de054c0938625069e1e840d682ba813b0044069823302ea02663b6805f8f420a82023c741002d0046008870b0541004e1a680168023004464c80c3002608b411880a10e62045c023855700be0224031893307a6139c15040898932022202fc6ad14fa11a44998062808f004c0508321062e045c14a87310022326404c8231045a030c07580470d5a29f4234846f00c6002c49985690ae2028c092809d0c2605f40ac81550a1d011e00980a106420c5c08b87310022326404c8231018604dc005804707a6017c8608887022a2a4c309850f030e0554051817c80bf028408b804707a6004c1188137001603ac19082950e62004464c8099045a030c072850f0a1215a42b880a31cb6068c0be805f0c260b5c00480b10de103960508117008e0f4c0098231026e002c19082950e62004464c8099045a030c774849901ca018c2b88159014605f430982d7001202c48b34047802608c409b800b0d5203ac0508321062e045c39880111932026411680c31a0219141fe840100c60d1c2e380fb1dd2140c0ac804701461d340be87a90c25011e00b8e71008e1c0c0bc817281f703ec0c6823e81f7028c07d874d159e142c3d481550c2605f207dc5690a0a05840d080fa830f15c40c341378022005c09b84b102e71e2412c413780261aa405081170e62004464c80991a0219141fe8401026e1d5c2e38c750f521e0a09bc2df062a006444386131fe903ee3c48c7481d7265c63a40e58a122ce424c848b0d5902860088c99050902763c187a901d50266118822d02523d5478d800b095a34a410a83211ca5004e0088c990026026439891d3022d026665c81370655004e0088c99013a004c65c80990655) (ReplayFast.packedGroup 6 0x444380867503a61d140f78d03022a09943938169888621aa0b3c64f23e5058e0ec8dcd034e19f20b0cf2d003500ae2a491010055057e278809301ce14fc016806882bb16bc54b41598e7a019a0a6c18903060572005c00b01660822005c6610036034c35b87a30016011c5918ba103ae210a005c66101a6006c3d1809309e2002c028853f082601a43808783078e2d140a7400b8cc2034c00d87010f4607cc3d180930d6e1e0c3c083c7020e002c04385a10f46104c11b8b45156e053c25c8069179218a2005c7a315f23dfc380829302f6002c2538722822b1c5468184b1094a3df408a412f8f4a0e1208ac98323be0a02026c04d022a1ba4097404d8362013436e8d56828700ec01f40e18ad604ac07040c981923d0209fc5810c3904de2c085de826716042f0406f8b3601ba098c59700dd04b62e1806e8257137c03740238f3a008a064c0c905b104a63498c48811b1ebc466407b80f60232018c2d10dc900b6016803081c31eec105401d803a038206dc13f01b5049e0bd8428824b137413641158ade173a089c5a118950446380816882070a6c081410f83ce01a2084c03b012102b681980328013002405641078012077a082c00902e103fe004816281f7002411d40f9801229d207ac009045503c6004845081df0024832400180120002076c009200d03ae0048370812f002404b40e980120652073c00904050396004812c81b3002418440d580121e7a069c009066d033e004914e819b002483940bd801242f205dc0090f2502ce0048fb8816300247dd40a580123e9a051c00904b50286004902c813b0024637409b801233f204cc009196d0256004899c812700245284091801223a2042c0091401020e00487cc81030024530407d8012274a039c00914d901a60048a1480cf002451b4051801214e2023c009144d00fe00489b8807b00244c0403380122962012c00900323eea010c0c300e2024c486850c80331bec0198067008e014437d865709c601a4004805100ce231437d81af09c6195c01f83a1007a00940198b7f16ea1a141828421082a23ac76d811700321e242f18b07090e0084336816f040e08142c481130afa02f4643406982221a12033c05109c61bec32b86af0066019c6a180611db63472033c65716e9014601986cd00a2063c3378d431575017e0048a5114da27ac7a4898080b7393464189e280a3002463786fb0066011e553865716f20274790403f801200ec500802f18dd00f637d810f0f461b244938bdb007a0d840ea8af6807b1e8c493803d0d92043c37d803302be0da4125824504023be432e8ba51e3900f636487a3021e1bec590876f1bea075469040258012009201cc00905a6274c1d98a00804b1ebc37d80d118dd008e19f87c91be6300a010c95f244e1c9a00fc03b003700245334019822e04c200bc0091fdd004e24f817f00231c24005400f801223a44f58a61024204740e84009801e00440048b1118e90046008800f00120bcc58940118012003c0088025056e0b7a008c009001e0bcc0778a24801f0044007801304260c52009c2a10022003c11c80091b8a00440078013086200e405d801705fe1b4a00bc0090072004400780130862176461740118022003c009843100122b6461682ff0af60abc1504011802610c40048085001e006416f80250012050c4b98013002e263c01e89ab05c200443f48023102210c4510834b060e1a4c0fd882703ca2a8c33781911445005e23d8008801f0084023800f0066069402d82df0f1e00fc2ed893c801f0024023878b1652008400d803f0032176c56c82df058a005c00f807d001e0ed400b87cf00221fa419c801700de16941c1828f150d007e00b801905be176c0238021003e1e3c3e74047804200240238dc518e9011e0108017076a00fc00c82df00360024099800f002e2b64162802100221fa473988a9104a2b2c54381c5070500fe7e180218012008416f801704b200e608481068043006c00984310012155c61680110fd200845788dc5185e2e24162899b14ae26dc1608a5e804300242ab82ec8037002400d87ad0101006e004801308622c6463a829d07bd004e009801b140e0094106401b802e004c00d80090f5a2c2c07280251921006e63a80a30011004e009801b00122ee47de401b80121eb456e4013808e0024504855705421eb43a6400980a23f0c0288073001200e418188cb00720084008801700a2004c3f4806906ee3eb2004c05f004201440198009003601cc01f401b8066008402880390026004400d87a10775008602889ff00ce155c3a6808300de026400887e9002e0b1c02880210dca1e5a041c051002600cc0d287ca80d301444ff406780a200e44db405f9f7a014615087a900a22c64233801905be00e401080110fd2005c07f8741004625d43b189f480a30a84630803300320b7c0128017007e1d0436b403f85be020c01291fe8073014401c8019002600fc00d864f16da0a641748067111a15fa01fc05100720064039803f09ba155c00c83d70c2e0414137842b00e100fe01c803f00be2f8201fc0390032295c028807307ae284c51283f70f2e00842a688e513fe011c00980110fd22e2401f899b034a01bc2d083c300d2218442f878b012a213c1348d25016641b452f8621019d01a63cb803d0042153447289ff00221fa4430886515d6)) (q (ReplayFast.packedGroup 6 0x3dfc3808af9078e17945b1803d00aa21bc31484b901621e8c57c809d01e608da02ac0870bca024c2d08aeb1092044c27984f50b0a01a41f380a902363c7c39787310cb6196401680a70526185433684a71e4a32a422a82070e890136058803b01a600ec005802b0162001402380330f4a050c097804d011602742fe80d1039e05241388397151601a407581270fa6157c01e404d8f4a020c097402b807602c4015801b06ce0152015c03b0162034c01d804d012600cc04e8005008e02c4043800b003e1e8c2098f7f15f200ac0bd80df168a02540a783b100d1013601d804c80ab1b6408a402b9e8a0d5414a805516ae40740a9802a80c318cc0e486bb179a199a02ac3550edd00461fc8d98800b00443c5800500aa006403680d480ab001400880ed11ee02ea002c011020a015403080110f16018c2e682d91732159c0648511081600141f7836909a2055c326406180221e2c03180ed0176174c26880790b9a029414480c700c22d5c623872c80ab004408280110f160154091806300de0b645cc8c6306d2055c2e68b3b025e01d432784d5039a192202ac06f007601a400881050b9a002c019808500c6050c3c5812f0106027c02a8bb1011a0252041c4150e2a0f32037c01101da02ec03786d911bd01be0318011017603b42e9810f0f1600ec042803f0066002c1078bb1012a237c0928fcd16ae17345b4850902aa24ac32683d30e3a3222008c03b017200440b4801a802302e4021803b00de083c1048063010a02e40448c750022000404985eb0c9e00fc099801b063235d40dc8b7909a60dec19782a5074a208413a88b1037a1c9a008c03b0172004400d406f811202e4091808301721b645698d750632010c0318f35022e1dcc626810302ce0924121857f055a036c6348cdd04c1004636c8ad31aea0c643278043025a04ac3b988b3049e01bc0a88011028e1be40988db11a861a2a069c019003502e6070883d0162018c0a1803b010a02e4107832f0112024c00f87a3164a2e841ba81d7196a210c01e8c3f0512034a070c0630162050c01d80330172083c042882319ee0254044801b01bf1e8c57c870101a62d3c11b85010506470a069c7a3164a086c57c4049829a18cc31885a703c6012205cc03b02c202c2059cf7b0a5502b621d84370cc90296070856b0f76173423884d10c9a065c0c98b57027e12d405940798f7617342b38078811302c43d2806d813a13742a985fd00d901e62688dc70c9a055c6d5406f8256056c0a8806f0a1d01c6469873480df01bc68f813080c700ec031406d8a4a3a7c291406589ba152a031c01b00fa2b1c39f820880c3018407f80d480c317343c5877505b22d5c076404d9f5e006a024c5ed03e900de60585a30e2e1402008c063189a142c0ad8772800303d407c8139051a000403280b10f62042c008400d806e01e406f4001807603e407a8065027202241628001051a02b435b807300da01c404980610162021c0068047009a320c04e88a910f20122006c00100ca04e4058801901f601c404980f901ea022403987b100da0b14146804100d200fc05686b70a7e02e4083809d02fe0032024c66b0372084407181e903d610ac7bd80bf0091018607c813900c21ec405840618272009407c80f500ca04e404482c500020a340528229033e04340308e56814b000407d852d00e2024c03680f901ea019409c808900e600fc05686b7014a02e40238559013902e62d68efd115221e442f866b054613ea052c107014901c607c80f500ca04e4162800100e2157c04e4071851a234465187c7023e06640448b2f0dde02e4058406d858a03d40328001027203e4146804107ce039403887c7033223442b5811f00da328c467806280e3000416280f500ca04e407c828d008203941f38089016200646ed809d0ab2021c26e807081130a345ab87bd02390136146878b009a034c05240418082395c128821880e3022409b850880cb01941728071007d04e6347801a800300ec058800102671b6400d400181f2000406780f5058a006c14686db0f62067a090c7170561047e143825321f10006000868f0002006a08ec3630355000603280f501f20a3436c86e90db61b1c0a080fb0162127435b82c5010e050c3d88707059a067c5c2872b012201cc1ba838d00d212e4264820f0126041c2d28c8310723e5c4558221043a087c0078121023e07d400083e903c500463d8828d1c5a329c00840df851a131c4d340d38dbe2d5c57b81aa81671344391405d80c20174099401d89f20f4400e4071859600f2035c0b1009b00bc04e400b8036013400586b700d6034c05887af013a1c04327811109de340c392807f03fe0302035c00b0162052404e404d80161adc0b7801b009a193c6918ad323be074c03881390139013604086b7001601f40b780df0036237c0398085009a01a401f80bd016608240438053041e0ddc03582cf1d1101ae10786bd0d7e024435b882710421f94187830d023e047434e8221043e08d40a5806b08360f441f38cfe81bf006c00586b70166037c104416f80161adc0b7404d80161adc026816f81a6237c00d404d8016013400d41698f462cec0eb8c0c8017002c019864f0166082435b816f0036348c08887010cea340c0b884a502d105c6135872703fe23b20b7c00b006602cc10486b7003604564c1864f1a46) (ReplayFast.packedGroup 6 0x3e027405880030e02000432784ef0682012c027857e8007005c01d8001008e00342d5806b010a000c00780b10032014c005820f066a0024454885f09e6027406c8005000d003e01d80030002011c02480b10e021ebc03180690a6203440334003813a005c084803b001a0004023806b010a009400585ab020a1d64454885f001e015c0548033002222bc3f188ad10e621e403e80930e7e0824001806901020154277803d00721cc432d818b02ba2fcc03680270bd207c442c806110961a5a007c00100a200ec00080470126057c29f872f00d213bc05840038076005c0238093020a000c5a98112801b021c05840018002193c00680b10f5e0072006c001001a027426e80591c0d003600b803b0002003404281050162021c009807d012616940378029007a00bc107400d80760004021802b063200fc02f800f04120564000802b063200fc02f801a800300ec03e8001002a196c027803b0e823a0c0334001807601f40588701001a00043a080670082154c584849f22b20082000c017007600340358039010a030c03e80b10032002c043803d0066024c08285a50062062c6418741041e22a44568067005a21e440288730bf60004036803700d20264120862d015a179407b811901ae02ca006c09d001a00b40118065006a2054741400d81620034031809d0ad617f426e8065006a148c2e58330801b005c01d80b10032002c043806b006600344548879008a025404e8023006a01a41f380fc808b02c40358701027a017404e855906820082017c01723021d7a015c02f00b61ba40264029805201c409a86e9005e0112000c02b000101c60b1800080cb0194000402180420002037c225000101b6077800080bf0a5c000405d818a000202dc507000101662258000809f1f54000404d848e0002025c88d0001012604b8000808b4004000403f86b6000201ac16b000100be0658000805b0a54000402983b2000200ec7010039008e26e802c8027000435b8983022a1ebc060400f8002004c32787b1001e044200dc0010026193c28a8059114d004e000864f130601140ec81450c1a1ba2007c1ef00ee01ec06e8892801b041402d8c8313f1001e2fe87af001d00163d785fd224a17f43d78019010e134487487ef000a2e440c980128003000400f400399061d642d58a1e8003000404e80030c9e02c4380803b010e13bc5bc8007001a00ec003803d0006193c05884ef0e0201bc0a180870126026400d85a5010a062c011400781621c0470c800301621c04681803b0c9e13bc0378143010e024c2d2801b017a041427681b9000e01fa00dcb7909de1ec400d400d80a6127c00681fd02ee2c2200ec385039a1e02007c4d10202003c0b68f10800f000c05887011a0600d41a0864f09de13742ac800700ee04845d38c57017e033200dc07b019e08dc7be400d807e0034107400f8bfe156c325400d808e01bc01e80e91b85000e006800301621ebc0364003801a02c40018105001e00bc04e400f801a00ec01f80b1000601c43c5809300de021c2d28033013a0064040800b010e01bc04884dd0052083c19c804b0ec202a445488a310f2209400e8d9d108a19940df83e71e32013401e855510da02ac03481d107ea0fb40a58586800700ec049806f0162021c2d2803f00660244006801b00ba002c04081b5115222ac45188ad115e222442287e3013a00bc04280bd08b213b45e18095038e06fc331803700d203ac380813d0682023c03e800306160124231800f0d3e09743504049810e01cc0fc804f08be203c0b2400f90e6118c3f8869f094210d421988470091000e04788250016024c037809109e2083c1bb8eb31f2a085c02f800f0006066c20c87f4805f00bc078803701d5017600c80f101d600dc04e401b807601bc058803f0066003402e8085017a034c04e806f0126021c2d28c51115221e40058665115e1f8c27681bf038e116404a8091006e01a41fa83ed003601ce380813d0682023c0fb881d2146072a02ec03b01620274017801a800b001402e405f800a017a00bc005002d01c6002809a80df0014039404d8a1214342cf80a9009501062fe8c0a803b071c6ce400d803e0004002803b00e6011c00e80930b5a00fc019800d0142021405e8c151152217c70b803d0162021c0898bc309da01a40e184f300aa0142006c005007601cc023801d012616b401f8033001a01a429f80b10252013404a400d8076011c00e800d01ce014402a80b0801b001403980930b5a00fc01980b1010e00644af800b041e0ce46e18761007a22a40068825122a0252006c0410019013638087b1051a470c39584a70f01012e1538b550ec1010614682fb0081004e0258012803b0014026803b012201cc019803f008e02c4043801900a6018c2d5800b0102083c03480e506721d8445488ab10f2217c335866509f213cc0df81c7087210d405b80af03a2121400e40638f5e1c0400c857509a203cc39587230c0209345c88642809b0014058808702860064029804d007601cc023803d0016083c2d580b50672393c3b0404d8f5e1c0406880a2800b007c0358004805713740384005800a02c409d801e800b02c4002804d0076011c049802b01ce014429f806900360156016872f09dd00ae0588087009a00ec0498005008e16840828033010a00ac0a1801b0f46))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458786 : (runProg 6 (evenMask 217) (s2458786,get4 s2458786 0) p2458786).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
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
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1807 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1816 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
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
  intro h56 h58 h59 h91 h115 h116 h122 h125
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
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
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458786 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3425,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z979,Z4099,Z979,Z979⟩,Z1724,Z2416⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3793,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1194,(R u6 Z1921 6),(R u115 Z2636 115)⟩,⟨⟨Z564,(R Z3949 u91 91),Z564,Z564⟩,Z1421,Z2150,(R u115 Z2837 115)⟩,⟨⟨Z746,Z4029,Z746,Z746⟩,Z1541,Z2276,(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3563,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1022,Z4116,Z1022,Z1022⟩,(R u115 Z1775 115),Z2443⟩,⟨⟨(R u65 Z408 65),Z3868,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1269,(R u7 Z1977 7),(R (R Z2725 u49 49) u61 61)⟩,⟨⟨Z599,Z3966,Z599,Z599⟩,Z1471,Z2214,Z2893⟩,⟨⟨Z790,Z4047,Z790,Z790⟩,Z1587,Z2330,Z3291⟩⟩,⟨⟨⟨Z187,Z3617,Z187,Z187⟩,⟨(R u70 Z1086 70),Z4135,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1825,Z2479⟩,⟨⟨Z453,Z3906,Z453,Z453⟩,(R Z1321 u122 122),(R Z2034 u56 56),Z2770⟩,⟨⟨Z633,(R Z3986 u91 91),Z633,Z633⟩,Z1496,Z2235,(R u59 (R u57 Z3015 57) 59)⟩,⟨⟨Z856,(R Z4064 u91 91),Z856,Z856⟩,Z1634,Z2360,Z3307⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3712,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u71 Z1142 71),Z4159,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1866,Z2541⟩,⟨⟨Z501,Z3929,Z501,Z501⟩,Z1389,(R u121 Z2098 121),Z2794⟩,⟨⟨Z682,Z4011,Z682,Z682⟩,Z1522,Z2257,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z895,Z4081,Z895,Z895⟩,(R u65 Z1684 65),Z2380,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3437,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z985,Z4103,Z985,Z985⟩,Z1731,Z2421⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3806,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1202,(R u70 Z1938 70),(R (R (R u115 Z2644 115) u116 116) u123 123)⟩,⟨⟨Z568,Z3954,Z568,Z568⟩,(R Z1426 u91 91),(R Z2164 u122 122),Z2841⟩,⟨⟨Z755,(R Z4033 u91 91),Z755,Z755⟩,Z1562,Z2304,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3569,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1035,Z4121,Z1035,Z1035⟩,(R u115 Z1784 115),Z2456⟩,⟨⟨Z421,Z3876,Z421,Z421⟩,(R (R Z1293 u25 25) u58 58),(R u71 Z1994 71),Z2736⟩,⟨⟨Z610,Z3973,Z610,Z610⟩,(R Z1479 u125 125),(R Z2221 u123 123),Z2909⟩,⟨⟨(R u65 Z824 65),Z4051,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1612,Z2334,Z3295⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3627,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u70 Z1095 70),Z4139,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1830,Z2485⟩,⟨⟨Z463,(R Z3910 u91 91),Z463,Z463⟩,Z1377,Z2045,Z2781⟩,⟨⟨(R u6 Z647 6),Z3993,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1508,Z2239,(R Z3078 u58 58)⟩,⟨⟨Z872,(R Z4068 u91 91),Z872,Z872⟩,Z1638,Z2365,Z3311⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3735,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u71 Z1150 71),(R Z4163 u56 56),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1884,(R (R Z2565 u49 49) u58 58)⟩,⟨⟨(R Z521 u91 91),Z3933,(R Z521 u91 91),(R Z521 u91 91)⟩,Z1393,(R u121 Z2106 121),Z2801⟩,⟨⟨(R u71 Z714 71),Z4016,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1528,Z2261,Z3200⟩,⟨⟨(R u115 Z928 115),(R Z4086 u56 56),(R u115 Z928 115),(R u115 Z928 115)⟩,Z1694,Z2384,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3509,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z999 u116 116),Z4108,(R Z999 u116 116),(R Z999 u116 116)⟩,Z1742,Z2427⟩,⟨⟨(R u1 Z370 1),Z3830,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1212,(R u70 Z1946 70),Z2662⟩,⟨⟨Z575,Z3958,Z575,Z575⟩,(R (R Z1453 u25 25) u61 61),(R Z2169 u122 122),Z2846⟩,⟨⟨Z771,Z4038,Z771,Z771⟩,Z1570,Z2315,Z3268⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3575,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1045,Z4125,Z1045,Z1045⟩,Z1799,Z2460⟩,⟨⟨Z433,Z3880,Z433,Z433⟩,Z1298,(R u71 Z2002 71),(R Z2750 u125 125)⟩,⟨⟨Z618,Z3977,Z618,Z618⟩,Z1483,Z2225,(R u121 Z2943 121)⟩,⟨⟨(R u65 Z832 65),Z4055,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1616,Z2343,Z3299⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3660,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u70 Z1102 70),Z4144,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1846 u116 116),(R u121 Z2519 121)⟩,⟨⟨Z471,Z3918,Z471,Z471⟩,Z1381,Z2054,Z2785⟩,⟨⟨(R u70 Z667 70),Z3999,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1512,Z2243,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z878,(R (R Z4073 u56 56) u91 91),Z878,Z878⟩,(R (R Z1661 u41 41) u49 49),Z2369,Z3317⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3760,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u71 Z1156 71),Z4167,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1892,Z2577⟩,⟨⟨Z527,Z3938,Z527,Z527⟩,Z1413,Z2117,Z2805⟩,⟨⟨(R u71 Z723 71),Z4020,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1532,Z2265,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z951,Z4090,Z951,Z951⟩,Z1701,Z2394,Z3376⟩⟩⟩,⟨⟨⟨⟨Z35,Z3517,Z35,Z35⟩,⟨(R Z1003 u116 116),Z4112,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1746,Z2432⟩,⟨⟨(R u65 Z399 65),Z3861,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u121 Z1252 121),(R u70 Z1951 70),Z2700⟩,⟨⟨Z579,Z3962,Z579,Z579⟩,Z1460,Z2201,Z2856⟩,⟨⟨Z784,Z4043,Z784,Z784⟩,(R Z1582 u91 91),(R Z2326 u125 125),Z3276⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3596,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u6 Z1067 6),Z4130,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1816,Z2466⟩,⟨⟨Z443,Z3898,Z443,Z443⟩,(R Z1317 u122 122),Z2011,Z2758⟩,⟨⟨(R Z627 u69 69),Z3981,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1488,Z2229,(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨Z845,Z4060,Z845,Z845⟩,Z1621,Z2356,Z3303⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3691,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u7 Z1118 7),Z4150,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1850 u116 116),(R u121 (R u115 Z2528 115) 121)⟩,⟨⟨Z477,Z3923,Z477,Z477⟩,Z1385,Z2062,Z2790⟩,⟨⟨(R u70 Z674 70),(R Z4007 u56 56),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1517,Z2253,(R (R Z3179 u58 58) u61 61)⟩,⟨⟨Z886,Z4077,Z886,Z886⟩,(R u65 Z1676 65),Z2376,Z3321⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3778,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1174,(R Z1902 u69 69),(R (R Z2591 u116 116) u122 122)⟩,⟨⟨Z553,Z3945,Z553,Z553⟩,Z1417,(R (R Z2142 u41 41) u58 58),(R u115 Z2833 115)⟩,⟨⟨(R u71 Z730 71),Z4024,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1536,Z2269,(R Z3235 u61 61)⟩,⟨⟨Z974,Z4094,Z974,Z974⟩,Z1710,Z2412,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3433,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z980,Z4100,Z980,Z980⟩,Z1725,Z2418⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3795,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1196,(R u6 Z1925 6),(R u115 Z2639 115)⟩,⟨⟨Z565,(R Z3950 u91 91),Z565,Z565⟩,(R Z1422 u91 91),Z2154,(R u115 Z2838 115)⟩,⟨⟨Z749,Z4030,Z749,Z749⟩,Z1543,(R (R Z2297 u41 41) u61 61),(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3564,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z1025 u5 5),Z4118,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1777,Z2444⟩,⟨⟨(R u65 Z409 65),Z3873,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1283,(R u71 Z1988 71),Z2729⟩,⟨⟨(R Z601 u5 5),Z3969,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1476 u125 125),(R Z2217 u123 123),(R Z2906 u116 116)⟩,⟨⟨Z791,(R Z4048 u91 91),Z791,Z791⟩,Z1608,Z2331,Z3292⟩⟩,⟨⟨⟨Z188,Z3619,Z188,Z188⟩,⟨(R u70 Z1089 70),(R Z4136 u56 56),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1826,Z2482⟩,⟨⟨Z457,Z3907,Z457,Z457⟩,(R Z1343 u25 25),Z2038,Z2771⟩,⟨⟨(R u6 Z635 6),Z3987,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1497,Z2236,Z3052⟩,⟨⟨Z858,(R Z4065 u91 91),Z858,Z858⟩,Z1635,Z2361,Z3308⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3713,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u71 Z1144 71),Z4160,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1869,Z2557⟩,⟨⟨Z504,Z3930,Z504,Z504⟩,Z1390,(R u121 Z2100 121),Z2796⟩,⟨⟨(R u7 Z691 7),Z4013,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1523,Z2258,(R Z3184 u58 58)⟩,⟨⟨Z896,Z4082,Z896,Z896⟩,(R u65 Z1685 65),Z2381,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3439,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z988,Z4104,Z988,Z988⟩,Z1733,Z2422⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3816,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1204,(R u70 Z1940 70),(R (R (R u115 Z2645 115) u116 116) u123 123)⟩,⟨⟨Z569,Z3955,Z569,Z569⟩,Z1428,(R Z2166 u122 122),(R u115 Z2843 115)⟩,⟨⟨Z758,Z4034,Z758,Z758⟩,Z1563,Z2306,Z3264⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3570,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1037,Z4122,Z1037,Z1037⟩,(R u115 Z1786 115),Z2457⟩,⟨⟨Z424,Z3877,Z424,Z424⟩,(R (R Z1294 u25 25) u58 58),(R u71 Z1997 71),Z2745⟩,⟨⟨Z612,Z3974,Z612,Z612⟩,(R Z1480 u125 125),(R Z2222 u123 123),(R Z2910 u116 116)⟩,⟨⟨(R u65 Z826 65),Z4052,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1613,Z2335,Z3296⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3629,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u70 Z1097 70),Z4140,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1836,Z2486⟩,⟨⟨Z466,Z3912,Z466,Z466⟩,Z1378,Z2048,Z2782⟩,⟨⟨(R u6 Z651 6),Z3995,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1509,Z2240,Z3097⟩,⟨⟨Z873,(R Z4069 u91 91),Z873,Z873⟩,Z1639,Z2366,Z3314⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3737,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u71 Z1152 71),(R Z4164 u56 56),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1886,(R (R Z2566 u49 49) u58 58)⟩,⟨⟨(R Z524 u91 91),Z3934,(R Z524 u91 91),(R Z524 u91 91)⟩,Z1394,(R u121 Z2107 121),Z2802⟩,⟨⟨(R u71 Z717 71),(R Z4017 u91 91),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1529,Z2262,Z3204⟩,⟨⟨(R u115 Z931 115),Z4087,(R u115 Z931 115),(R u115 Z931 115)⟩,Z1695,Z2385,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3510,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1000 u116 116),(R Z4109 u56 56),(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1743,Z2429⟩,⟨⟨(R u1 Z373 1),Z3854,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1213,(R u70 Z1947 70),Z2663⟩,⟨⟨Z576,Z3959,Z576,Z576⟩,Z1456,Z2170,Z2847⟩,⟨⟨Z772,Z4039,Z772,Z772⟩,Z1575,Z2317,Z3270⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3589,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1048,Z4127,Z1048,Z1048⟩,Z1805,Z2461⟩,⟨⟨Z434,Z3881,Z434,Z434⟩,Z1303,(R u71 Z2003 71),(R Z2751 u125 125)⟩,⟨⟨Z619,Z3978,Z619,Z619⟩,Z1484,Z2226,(R u121 Z2944 121)⟩,⟨⟨(R u65 Z835 65),Z4056,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1617,Z2345,Z3300⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3675,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u70 Z1103 70),Z4145,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1847,(R u121 Z2522 121)⟩,⟨⟨Z472,Z3920,Z472,Z472⟩,Z1382,Z2059,Z2786⟩,⟨⟨(R u70 Z668 70),Z4000,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1513,Z2250,(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨⟨Z880,(R Z4074 u91 91),Z880,Z880⟩,(R u65 Z1670 65),Z2371,Z3318⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3762,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1158,Z1895,Z2586⟩,⟨⟨Z550,Z3942,Z550,Z550⟩,Z1414,(R (R Z2138 u41 41) u58 58),Z2806⟩,⟨⟨(R u71 Z726 71),Z4021,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1533,Z2266,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z952,Z4091,Z952,Z952⟩,Z1704,Z2409,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3524,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1004,Z4113,Z1004,Z1004⟩,Z1747,Z2433⟩,⟨⟨(R u65 Z402 65),Z3863,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u121 Z1260 121),Z1952,Z2703⟩,⟨⟨Z580,Z3963,Z580,Z580⟩,Z1465,Z2203,Z2887⟩,⟨⟨Z786,(R Z4044 u56 56),Z786,Z786⟩,(R Z1583 u91 91),(R Z2327 u125 125),Z3277⟩⟩,⟨⟨⟨Z141,Z3613,Z141,Z141⟩,⟨(R u6 Z1069 6),Z4131,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1818,Z2469⟩,⟨⟨Z448,Z3901,Z448,Z448⟩,(R Z1318 u122 122),Z2013,Z2760⟩,⟨⟨(R Z628 u69 69),Z3983,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1490,Z2230,(R u59 (R u57 Z3003 57) 59)⟩,⟨⟨Z847,Z4061,Z847,Z847⟩,Z1624,Z2357,Z3304⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3707,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u7 Z1124 7),Z4151,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1851 u116 116),(R u121 (R u115 Z2529 115) 121)⟩,⟨⟨Z480,Z3924,Z480,Z480⟩,Z1386,Z2063,Z2791⟩,⟨⟨(R u70 Z676 70),(R Z4008 u56 56),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1518,Z2254,(R (R Z3180 u58 58) u61 61)⟩,⟨⟨Z889,Z4078,Z889,Z889⟩,(R u65 Z1679 65),Z2377,Z3323⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3780,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1186 u56 56),(R Z1904 u69 69),(R Z2592 u122 122)⟩,⟨⟨Z556,Z3946,Z556,Z556⟩,Z1418,(R Z2143 u58 58),Z2834⟩,⟨⟨(R u71 Z732 71),Z4025,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1538,Z2271,Z3245⟩,⟨⟨Z975,Z4095,Z975,Z975⟩,Z1720,Z2413,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3434,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z982,Z4101,Z982,Z982⟩,Z1727,Z2419⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3801,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1198,Z1926,(R (R (R u115 Z2641 115) u116 116) u123 123)⟩,⟨⟨Z566,Z3952,Z566,Z566⟩,(R Z1423 u91 91),Z2158,(R u115 Z2839 115)⟩,⟨⟨Z751,Z4031,Z751,Z751⟩,Z1544,(R (R Z2299 u41 41) u61 61),(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3566,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z1027 u5 5),(R Z4119 u56 56),(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u115 Z1778 115),Z2445⟩,⟨⟨(R u65 Z411 65),Z3874,(R u65 Z411 65),(R u65 Z411 65)⟩,(R (R Z1291 u25 25) u58 58),(R u71 Z1991 71),Z2730⟩,⟨⟨Z607,(R Z3971 u56 56),Z607,Z607⟩,(R Z1477 u125 125),(R Z2219 u123 123),(R Z2907 u116 116)⟩,⟨⟨Z792,Z4049,Z792,Z792⟩,Z1609,Z2332,Z3293⟩⟩,⟨⟨⟨Z189,Z3620,Z189,Z189⟩,⟨(R u70 Z1091 70),Z4137,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1827,Z2483⟩,⟨⟨Z459,Z3908,Z459,Z459⟩,Z1375,Z2042,(R Z2776 u56 56)⟩,⟨⟨(R u6 Z641 6),Z3989,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1499,Z2237,(R u59 Z3060 59)⟩,⟨⟨Z860,(R Z4066 u91 91),Z860,Z860⟩,Z1636,Z2362,Z3309⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3715,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u71 Z1146 71),Z4161,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1880,(R (R Z2562 u49 49) u58 58)⟩,⟨⟨Z507,(R Z3931 u56 56),Z507,Z507⟩,Z1391,(R u121 Z2102 121),Z2797⟩,⟨⟨(R u7 Z701 7),Z4014,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1525,Z2259,Z3198⟩,⟨⟨Z898,Z4083,Z898,Z898⟩,Z1687,Z2382,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3441,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z989,Z4105,Z989,Z989⟩,Z1736,Z2424⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3817,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1207,(R u70 Z1941 70),(R (R u115 Z2646 115) u123 123)⟩,⟨⟨Z571,Z3956,Z571,Z571⟩,(R (R Z1450 u25 25) u61 61),(R Z2167 u122 122),(R u115 Z2844 115)⟩,⟨⟨Z766,Z4035,Z766,Z766⟩,Z1564,Z2309,Z3265⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3572,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1039,Z4123,Z1039,Z1039⟩,(R u115 Z1789 115),Z2458⟩,⟨⟨Z425,Z3878,Z425,Z425⟩,(R Z1295 u58 58),(R u71 Z1999 71),(R Z2747 u125 125)⟩,⟨⟨Z613,Z3975,Z613,Z613⟩,Z1481,Z2223,(R Z2911 u116 116)⟩,⟨⟨(R u65 Z828 65),Z4053,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1614,Z2341,Z3297⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3653,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u70 Z1099 70),Z4142,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1838,Z2487⟩,⟨⟨Z468,Z3914,Z468,Z468⟩,Z1379,Z2049,Z2783⟩,⟨⟨(R u70 Z661 70),Z3996,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1510,Z2241,(R (R (R Z3099 u116 116) u122 122) u123 123)⟩,⟨⟨Z875,(R Z4070 u91 91),Z875,Z875⟩,(R u1 Z1647 1),Z2367,Z3315⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3756,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u71 Z1153 71),Z4165,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1889,Z2573⟩,⟨⟨(R Z525 u91 91),Z3936,(R Z525 u91 91),(R Z525 u91 91)⟩,Z1395,(R u121 Z2109 121),Z2803⟩,⟨⟨(R u71 Z720 71),Z4018,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1530,Z2263,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u115 Z937 115),Z4088,(R u115 Z937 115),(R u115 Z937 115)⟩,Z1696,Z2386,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3512,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1001 u116 116),Z4110,(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1744,Z2430⟩,⟨⟨(R u1 Z379 1),Z3859,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u121 Z1249 121),(R u70 Z1949 70),Z2667⟩,⟨⟨Z577,Z3960,Z577,Z577⟩,Z1457,Z2197,(R u115 Z2849 115)⟩,⟨⟨Z777,Z4040,Z777,Z777⟩,Z1576,(R Z2323 u125 125),Z3271⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3591,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1051 u69 69),(R Z4128 u56 56),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1807,Z2462⟩,⟨⟨Z437,Z3883,Z437,Z437⟩,Z1307,(R u71 Z2004 71),(R Z2752 u125 125)⟩,⟨⟨Z622,Z3979,Z622,Z622⟩,Z1485,Z2227,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u65 Z837 65),Z4058,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1618,Z2346,Z3301⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3677,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1105,Z4146,Z1105,Z1105⟩,(R Z1848 u116 116),(R u121 Z2523 121)⟩,⟨⟨Z473,Z3921,Z473,Z473⟩,Z1383,Z2060,Z2787⟩,⟨⟨(R u70 Z670 70),Z4001,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1514,Z2251,(R (R Z3103 u116 116) u123 123)⟩,⟨⟨Z882,(R Z4075 u91 91),Z882,Z882⟩,(R u65 Z1673 65),Z2372,Z3319⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3763,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1163,(R Z1900 u69 69),(R (R Z2588 u116 116) u122 122)⟩,⟨⟨Z551,Z3943,Z551,Z551⟩,Z1415,(R (R Z2140 u41 41) u58 58),Z2820⟩,⟨⟨(R u71 Z727 71),Z4022,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1534,Z2267,(R Z3210 u122 122)⟩,⟨⟨Z960,Z4092,Z960,Z960⟩,Z1705,Z2410,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3545,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1013,Z4114,Z1013,Z1013⟩,Z1773,Z2434⟩,⟨⟨(R u65 Z403 65),Z3864,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u121 Z1261 121),Z1958,Z2710⟩,⟨⟨Z590,Z3964,Z590,Z590⟩,Z1466,Z2207,Z2888⟩,⟨⟨Z787,Z4045,Z787,Z787⟩,(R Z1585 u91 91),(R Z2328 u125 125),Z3280⟩⟩,⟨⟨⟨Z161,Z3615,Z161,Z161⟩,⟨(R u6 Z1074 6),Z4132,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1823,Z2470⟩,⟨⟨Z450,Z3902,Z450,Z450⟩,(R Z1319 u122 122),Z2016,Z2761⟩,⟨⟨(R Z631 u69 69),Z3984,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1493,Z2233,(R u59 (R u57 Z3011 57) 59)⟩,⟨⟨Z849,Z4062,Z849,Z849⟩,Z1626,Z2358,Z3305⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3708,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u7 Z1126 7),Z4152,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1852,(R u121 Z2531 121)⟩,⟨⟨Z484,Z3925,Z484,Z484⟩,Z1387,(R u121 Z2093 121),Z2792⟩,⟨⟨(R u70 Z677 70),Z4009,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1519,Z2255,(R (R Z3181 u58 58) u61 61)⟩,⟨⟨Z892,Z4079,Z892,Z892⟩,(R u65 Z1681 65),Z2378,Z3333⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3782,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1191,(R u6 Z1909 6),(R (R Z2593 u116 116) u122 122)⟩,⟨⟨Z561,Z3947,Z561,Z561⟩,Z1419,Z2145,Z2835⟩,⟨⟨Z735,Z4027,Z735,Z735⟩,Z1539,Z2272,Z3246⟩,⟨⟨Z977,Z4097,Z977,Z977⟩,Z1721,Z2414,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3436,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z983,Z4102,Z983,Z983⟩,Z1730,Z2420⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3803,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1200,(R u70 Z1935 70),(R (R (R u115 Z2642 115) u116 116) u123 123)⟩,⟨⟨Z567,Z3953,Z567,Z567⟩,(R Z1424 u91 91),Z2161,Z2840⟩,⟨⟨Z752,Z4032,Z752,Z752⟩,Z1547,(R (R Z2301 u41 41) u61 61),(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3568,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1032,Z4120,Z1032,Z1032⟩,(R u115 Z1780 115),Z2450⟩,⟨⟨Z417,Z3875,Z417,Z417⟩,(R (R Z1292 u25 25) u58 58),(R u71 Z1993 71),Z2733⟩,⟨⟨Z609,(R Z3972 u56 56),Z609,Z609⟩,(R Z1478 u125 125),(R Z2220 u123 123),(R Z2908 u116 116)⟩,⟨⟨(R u65 Z821 65),Z4050,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1610,Z2333,Z3294⟩⟩,⟨⟨⟨Z190,Z3625,Z190,Z190⟩,⟨(R u70 Z1093 70),Z4138,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1829,Z2484⟩,⟨⟨Z460,(R Z3909 u91 91),Z460,Z460⟩,Z1376,Z2043,Z2780⟩,⟨⟨(R u6 Z642 6),Z3991,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1500,Z2238,(R u59 Z3062 59)⟩,⟨⟨Z863,(R Z4067 u91 91),Z863,Z863⟩,Z1637,Z2363,Z3310⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3733,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u71 Z1148 71),(R Z4162 u56 56),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1883,(R (R Z2563 u49 49) u58 58)⟩,⟨⟨Z513,(R Z3932 u56 56),Z513,Z513⟩,Z1392,(R u121 Z2104 121),Z2800⟩,⟨⟨(R u7 Z704 7),Z4015,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1526,Z2260,Z3199⟩,⟨⟨Z925,Z4085,Z925,Z925⟩,Z1693,Z2383,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3445,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z998,Z4106,Z998,Z998⟩,Z1741,Z2425⟩,⟨⟨Z368,Z3823,Z368,Z368⟩,Z1210,(R u70 Z1944 70),Z2661⟩,⟨⟨Z574,Z3957,Z574,Z574⟩,(R (R Z1451 u25 25) u61 61),(R Z2168 u122 122),(R u115 Z2845 115)⟩,⟨⟨Z768,Z4037,Z768,Z768⟩,Z1569,Z2311,Z3267⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3574,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1041,Z4124,Z1041,Z1041⟩,Z1794,Z2459⟩,⟨⟨Z431,Z3879,Z431,Z431⟩,Z1297,(R u71 Z2000 71),(R Z2748 u125 125)⟩,⟨⟨Z616,Z3976,Z616,Z616⟩,Z1482,Z2224,(R u121 Z2942 121)⟩,⟨⟨(R u65 Z830 65),Z4054,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1615,Z2342,Z3298⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3656,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u70 Z1100 70),(R Z4143 u56 56),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1840,(R u121 (R u115 Z2516 115) 121)⟩,⟨⟨Z469,Z3916,Z469,Z469⟩,Z1380,Z2051,Z2784⟩,⟨⟨(R u70 Z664 70),Z3997,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1511,Z2242,(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨⟨Z876,(R Z4072 u91 91),Z876,Z876⟩,(R u1 Z1653 1),Z2368,Z3316⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3759,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u71 Z1155 71),Z4166,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1890,Z2574⟩,⟨⟨(R Z526 u91 91),Z3937,(R Z526 u91 91),(R Z526 u91 91)⟩,Z1412,Z2112,Z2804⟩,⟨⟨(R u71 Z721 71),Z4019,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1531,Z2264,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R Z945 u91 91),Z4089,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1699,Z2388,Z3375⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3514,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z1002 u116 116),Z4111,(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1745,Z2431⟩,⟨⟨(R u65 Z396 65),Z3860,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u121 Z1251 121),(R u70 Z1950 70),(R (R Z2672 u51 51) u56 56)⟩,⟨⟨Z578,Z3961,Z578,Z578⟩,Z1459,Z2198,(R u115 Z2850 115)⟩,⟨⟨Z778,Z4041,Z778,Z778⟩,(R Z1581 u91 91),(R Z2325 u125 125),Z3274⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3593,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1053 u69 69),Z4129,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1812,Z2464⟩,⟨⟨Z440,Z3897,Z440,Z440⟩,Z1312,Z2005,Z2753⟩,⟨⟨Z625,Z3980,Z625,Z625⟩,Z1487,Z2228,(R u59 (R u57 Z3000 57) 59)⟩,⟨⟨Z840,(R Z4059 u56 56),Z840,Z840⟩,Z1620,Z2348,Z3302⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3690,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1110,(R Z4149 u56 56),Z1110,Z1110⟩,(R Z1849 u116 116),(R u121 (R u115 Z2525 115) 121)⟩,⟨⟨Z474,Z3922,Z474,Z474⟩,Z1384,Z2061,Z2788⟩,⟨⟨(R u70 Z673 70),Z4005,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1516,Z2252,Z3158⟩,⟨⟨Z884,(R Z4076 u91 91),Z884,Z884⟩,(R u65 Z1675 65),Z2374,Z3320⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3776,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1168,(R Z1901 u69 69),(R (R Z2589 u116 116) u122 122)⟩,⟨⟨Z552,Z3944,Z552,Z552⟩,Z1416,(R (R Z2141 u41 41) u58 58),Z2821⟩,⟨⟨(R u71 Z729 71),Z4023,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1535,Z2268,Z3211⟩,⟨⟨Z972,Z4093,Z972,Z972⟩,Z1707,Z2411,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3546,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1019,Z4115,Z1019,Z1019⟩,Z1774,Z2435⟩,⟨⟨(R u65 Z405 65),Z3866,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1263 u91 91),(R u7 Z1967 7),(R (R Z2721 u49 49) u61 61)⟩,⟨⟨Z596,Z3965,Z596,Z596⟩,Z1468,Z2209,Z2889⟩,⟨⟨Z789,Z4046,Z789,Z789⟩,(R Z1586 u91 91),Z2329,Z3283⟩⟩,⟨⟨⟨Z164,Z3616,Z164,Z164⟩,⟨(R u6 Z1077 6),Z4133,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1824,Z2472⟩,⟨⟨Z451,Z3904,Z451,Z451⟩,(R Z1320 u122 122),Z2022,Z2762⟩,⟨⟨(R Z632 u69 69),(R Z3985 u91 91),(R Z632 u69 69),(R Z632 u69 69)⟩,Z1494,Z2234,(R u59 (R u57 Z3012 57) 59)⟩,⟨⟨Z854,(R Z4063 u91 91),Z854,Z854⟩,Z1629,Z2359,Z3306⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3710,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u71 Z1139 71),(R Z4158 u56 56),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1860,(R u121 Z2532 121)⟩,⟨⟨Z500,Z3926,Z500,Z500⟩,Z1388,(R u121 Z2096 121),Z2793⟩,⟨⟨(R u70 Z679 70),Z4010,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1520,Z2256,(R Z3182 u61 61)⟩,⟨⟨Z894,Z4080,Z894,Z894⟩,(R u65 Z1682 65),Z2379,Z3335⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3783,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1193,(R u6 Z1915 6),(R u115 Z2632 115)⟩,⟨⟨Z563,Z3948,Z563,Z563⟩,Z1420,Z2147,Z2836⟩,⟨⟨Z739,(R Z4028 u56 56),Z739,Z739⟩,Z1540,Z2274,Z3247⟩,⟨⟨Z978,(R Z4098 u56 56),Z978,Z978⟩,Z1722,Z2415,Z3417⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458786 ok2458786)
