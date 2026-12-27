import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2457780 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 132507057660081) (lf 548869) (lf 548869)) (node (lf 89462576903014139050622984) (lf 3195235) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 35738222010417) (lf 15436906598) (lf 35738222010417) (lf 35738222010417)) (lf 8265118743802991411352)) (node (node (lf 3422740499) (lf 1720444884832075870) (lf 3422740499) (lf 3422740499)) (node (lf 3288719399) (lf 12885991488) (lf 3288719399) (lf 3288719399)) (lf 56630687948871) (lf 53332555800657)) (node (node (lf 101715631349897) (lf 3326223) (lf 101715631349897) (lf 101715631349897)) (node (lf 104465954168998) (lf 105563317338136) (lf 104465954168998) (lf 104465954168998)) (lf 7315628109) (lf 66528037642281)) (node (node (lf 12953329817) (lf 3277113) (lf 12953329817) (lf 12953329817)) (node (lf 103366643761306) (lf 15302344762) (lf 103366643761306) (lf 103366643761306)) (lf 121510330671253) (lf 139104127639781))) (node (node (node (lf 172037) (lf 1666398938913718322) (lf 172037) (lf 172037)) (node (lf 128105521160357) (lf 3309933) (lf 128105521160357) (lf 128105521160357)) (node (lf 106115557105825) (lf 138554572243056) (lf 106115557105825) (lf 106115557105825)) (lf 68725987057749)) (node (node (lf 83417800140907063963435012) (lf 141304358969585) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 91882494582086001678942224) (lf 16107044869) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 40136939708425) (lf 8302034753247350751392)) (node (node (lf 12550627475) (lf 3162395) (lf 12550627475) (lf 12550627475)) (node (lf 35737953542185) (lf 105564391079976) (lf 35737953542185) (lf 35737953542185)) (lf 5302214727) (lf 136905372803301)) (node (node (lf 87650737709102135901454371) (lf 3547567) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 68723570810909) (lf 136352327729216) (lf 68723570810909) (lf 68723570810909)) (lf 119311441649815) (lf 1957999))) (node (node (node (lf 110512261243017) (lf 8120893496) (lf 110512261243017) (lf 110512261243017)) (node (lf 10994520702001000833058) (lf 3539315) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 6644359235) (lf 139103053766813)) (node (node (lf 10256632912558071889926) (lf 9482770506746634698944) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 3691405347) (lf 14227767303) (lf 3691405347) (lf 3691405347)) (lf 128107668906183) (lf 15906676901)) (node (node (lf 10805813403) (lf 3211559) (lf 10805813403) (lf 10805813403)) (node (lf 106115288719513) (lf 109963242962996) (lf 106115288719513) (lf 106115288719513)) (lf 101553310987325458780586000) (lf 61030211084387)) (node (node (lf 6641602578041397330052) (lf 3342667) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 9298023808194401697964) (lf 123159530176596) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 48934106505241) (lf 140203907735787))) (node (node (node (lf 385041) (lf 8523833403) (lf 385041) (lf 385041)) (node (lf 3288703013) (lf 3473791) (lf 3288703013) (lf 3288703013)) (lf 125907571876035) (lf 123710025195735)) (node (node (lf 48929945346069) (lf 3547567) (lf 48929945346069) (lf 48929945346069)) (node (lf 103915996881045) (lf 12885426193) (lf 103915996881045) (lf 103915996881045)) (lf 1486230763086635074) (lf 131407277777063)) (node (node (lf 1564827) (lf 3326257) (lf 1564827) (lf 1564827)) (node (lf 9150449853405433594008) (lf 117659958689846) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 1744981) (lf 130857723322538)) (node (node (lf 127004935774371) (lf 3424599) (lf 127004935774371) (lf 127004935774371)) (node (lf 106115691405495) (lf 139652339056726) (lf 106115691405495) (lf 106115691405495)) (lf 123709622509769) (lf 13577312605488510992432)))) (node (node (node (node (lf 286739) (lf 9445818464107210014928) (lf 286739) (lf 286739)) (node (lf 89464347826477860678565896) (lf 3359079) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 11806208975238779568160) (lf 16913301628) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 9150593986187708924056)) (node (node (lf 10134659219) (lf 14093884496544365527102) (lf 10134659219) (lf 10134659219)) (node (lf 4228243499) (lf 14228168788) (lf 4228243499) (lf 4228243499)) (lf 118210990497987) (lf 12986944728738600452128)) (node (node (lf 7969822186296669536392) (lf 3195157) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 104465886920854) (lf 14630977560) (lf 104465886920854) (lf 104465886920854)) (lf 14832738507) (lf 13282196222757367775272)) (node (node (lf 123705863938201) (lf 3440955) (lf 123705863938201) (lf 123705863938201)) (node (lf 68723839311931) (lf 136351925076026) (lf 68723839311931) (lf 68723839311931)) (lf 1761367) (lf 139104127639725))) (node (node (node (lf 1220741) (lf 2039989) (lf 1220741) (lf 1220741)) (node (lf 8560118009301034123428) (lf 3375473) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7121298999747529801888) (lf 139654889193596) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 68725718556749)) (node (node (lf 117108257235091) (lf 141304358904001) (lf 117108257235091) (lf 117108257235091)) (node (lf 132503030833321) (lf 16912449541) (lf 132503030833321) (lf 132503030833321)) (lf 57730333810761) (lf 9445746396616225063072)) (node (node (lf 1286173) (lf 3391773) (lf 1286173) (lf 1286173)) (node (lf 66524279119913) (lf 14631108648) (lf 66524279119913) (lf 66524279119913)) (lf 7449862223) (lf 136904835899561)) (node (node (lf 93469629776035) (lf 3342661) (lf 93469629776035) (lf 93469629776035)) (node (lf 106115557187741) (lf 117661166649416) (lf 106115557187741) (lf 106115557187741)) (lf 118761685827734) (lf 62129856897103))) (node (node (node (lf 237585) (lf 17249018041) (lf 237585) (lf 237585)) (node (lf 129204227498147) (lf 3219847) (lf 129204227498147) (lf 129204227498147)) (lf 13624729795) (lf 139103322218701)) (node (node (lf 100615582834835) (lf 3195139) (lf 100615582834835) (lf 100615582834835)) (node (lf 1482805) (lf 1867783) (lf 1482805) (lf 1482805)) (lf 114912455598217) (lf 61029942616163)) (node (node (lf 10805813397) (lf 3408169) (lf 10805813397) (lf 10805813397)) (node (lf 136901614297241) (lf 123157382692916) (lf 136901614297241) (lf 136901614297241)) (lf 132505178579145) (lf 61030076801067)) (node (node (lf 8412526040113757855876) (lf 3211601) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 9298023808193998979228) (lf 131955623329876) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 53332287332377) (lf 139654084813034))) (node (node (node (lf 647215) (lf 1711436586065690716) (lf 647215) (lf 647215)) (node (lf 11879686315) (lf 139269) (lf 11879686315) (lf 11879686315)) (lf 7822338331541218279556) (lf 15101321431)) (node (node (lf 84628054252200188107210772) (lf 3293449) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 31339772796951) (lf 1785873) (lf 31339772796951) (lf 31339772796951)) (lf 129207314768067) (lf 130857454854310)) (node (node (lf 1827007) (lf 3473717) (lf 1827007) (lf 1827007)) (node (lf 34638710399019) (lf 126456051843126) (lf 34638710399019) (lf 34638710399019)) (lf 51133264076821) (lf 68727060930667)) (node (node (lf 126455112851618) (lf 3277149) (lf 126455112851618) (lf 126455112851618)) (node (lf 140200686117047) (lf 15705260138) (lf 140200686117047) (lf 140200686117047)) (lf 119311441666201) (lf 132507192107241)))) (node (node (node (node (lf 1204357) (lf 9445818464106941382832) (lf 1204357) (lf 1204357)) (node (lf 101716705222823) (lf 3506535) (lf 101716705222823) (lf 101716705222823)) (node (lf 106115691421873) (lf 136354877866086) (lf 106115691421873) (lf 106115691421873)) (lf 122610245001371)) (node (node (lf 1220629) (lf 140754603065566) (lf 1220629) (lf 1220629)) (node (lf 7449600047) (lf 1785989) (lf 7449600047) (lf 7449600047)) (lf 117661167575234) (lf 141302345490641)) (node (node (lf 155033018785810) (lf 3211543) (lf 155033018785810) (lf 155033018785810)) (node (lf 31339772813337) (lf 128653061865496) (lf 31339772813337) (lf 31339772813337)) (lf 15906513101) (lf 128108608659657)) (node (node (lf 2617548835) (lf 3211583) (lf 2617548835) (lf 2617548835)) (node (lf 68723570860077) (lf 116561118134336) (lf 68723570860077) (lf 68723570860077)) (lf 52232641470487) (lf 139104396091597))) (node (node (node (lf 188423) (lf 1876181) (lf 188423) (lf 188423)) (node (lf 8560118009301034107016) (lf 3482023) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 9445602264933327044768) (lf 123709890978005)) (node (node (lf 117110136316053) (lf 141304224555201) (lf 117110136316053) (lf 117110136316053)) (node (lf 131953275011240) (lf 139271) (lf 131953275011240) (lf 131953275011240)) (lf 99135754527523827993837576) (lf 7181459523)) (node (node (lf 6241361947) (lf 3277089) (lf 6241361947) (lf 6241361947)) (node (lf 66524279021593) (lf 128654135607336) (lf 66524279021593) (lf 66524279021593)) (lf 62127843434573) (lf 132506789159081)) (node (node (lf 10773096719422698307588) (lf 3342663) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 139100906021037) (lf 126457259802696) (lf 139100906021037) (lf 139100906021037)) (lf 53332287348821) (lf 61030076833871))) (node (node (node (lf 630813) (lf 141303956185305) (lf 630813) (lf 630813)) (node (lf 128654404575394) (lf 3441021) (lf 128654404575394) (lf 128654404575394)) (lf 46734143692867) (lf 9298167940976408625308)) (node (node (lf 118209782161559) (lf 3285391) (lf 118209782161559) (lf 118209782161559)) (node (lf 33538930286629) (lf 16643981319) (lf 33538930286629) (lf 33538930286629)) (lf 8560262142083443769540) (lf 61029808365639)) (node (node (lf 14832345237) (lf 3162411) (lf 14832345237) (lf 14832345237)) (node (lf 101716973658265) (lf 131953475846196) (lf 101716973658265) (lf 101716973658265)) (lf 131955422757064) (lf 109411845445267746617638954)) (node (node (lf 56628003282983) (lf 3375445) (lf 56628003282983) (lf 56628003282983)) (node (lf 69823350956091) (lf 14631485526) (lf 69823350956091) (lf 69823350956091)) (lf 66526963769417) (lf 62129856946281))) (node (node (node (lf 401425) (lf 1711436585126035516) (lf 401425) (lf 401425)) (node (lf 11879686309) (lf 11275378728) (lf 11879686309) (lf 11879686309)) (lf 8412670172896167501956) (lf 17114587355)) (node (node (lf 101715094462613) (lf 3260685) (lf 101715094462613) (lf 101715094462613)) (node (lf 11437260579666835947558) (lf 16107044881) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 5167996997) (lf 1908841)) (node (node (lf 53328528777241) (lf 3408183) (lf 53328528777241) (lf 53328528777241)) (node (lf 94905178124558541550600218) (lf 138550679928886) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 12544182333624451366932) (lf 68727060930637)) (node (node (lf 26940786663461) (lf 3342687) (lf 26940786663461) (lf 26940786663461)) (node (lf 17114325179) (lf 17047437438) (lf 17114325179) (lf 17114325179)) (lf 123709622493337) (lf 141303419363561)))) (node (node (node (node (lf 1597587) (lf 1007667) (lf 1597587) (lf 1597587)) (node (lf 128105521160359) (lf 3359083) (lf 128105521160359) (lf 128105521160359)) (node (lf 141300197744801) (lf 136355146301546) (lf 141300197744801) (lf 141300197744801)) (lf 120960977551514)) (node (node (lf 29139004497941) (lf 140203706269886) (lf 29139004497941) (lf 29139004497941)) (node (lf 62125695672361) (lf 1867909) (lf 62125695672361) (lf 62125695672361)) (lf 1646665) (lf 141302345474257)) (node (node (lf 12550643867) (lf 3408153) (lf 12550643867) (lf 12550643867)) (node (lf 66524816023607) (lf 139648178307096) (lf 66524816023607) (lf 66524816023607)) (lf 8707854109071898132676) (lf 132506789404841)) (node (node (lf 3422871587) (lf 3375425) (lf 3422871587) (lf 3422871587)) (node (lf 68723839311925) (lf 15302393920) (lf 68723839311925) (lf 68723839311925)) (lf 12617969311018801217558) (lf 8855504637150434525356))) (node (node (node (lf 40134926082057) (lf 2039929) (lf 40134926082057) (lf 40134926082057)) (node (lf 32438747488291) (lf 3391859) (lf 32438747488291) (lf 32438747488291)) (lf 5033730115) (lf 121510733455565)) (node (node (lf 1237015) (lf 141303419248833) (lf 1237015) (lf 1237015)) (node (lf 3959857203) (lf 12214255623) (lf 3959857203) (lf 3959857203)) (lf 119310502125765) (lf 130307766132933)) (node (node (lf 4093878293) (lf 3195173) (lf 4093878293) (lf 4093878293)) (node (lf 101717107974313) (lf 139649252048936) (lf 101717107974313) (lf 101717107974313)) (lf 53331750395977) (lf 9150634525732254580904)) (node (node (lf 125905692565667) (lf 3457353) (lf 125905692565667) (lf 125905692565667)) (node (lf 139101174472885) (lf 138551887888456) (lf 139101174472885) (lf 139101174472885)) (lf 53332287348809) (lf 69826438291535))) (node (node (node (lf 1417373) (lf 8523849851) (lf 1417373) (lf 1417373)) (node (lf 3288703019) (lf 3359103) (lf 3288703019) (lf 3288703019)) (lf 11953868501719538221060) (lf 69825498701903)) (node (node (lf 14429905047) (lf 3416479) (lf 14429905047) (lf 14429905047)) (node (lf 11363464596172608782356) (lf 11274616849) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 8560262142083443769480) (lf 13208337187768711561254)) (node (node (lf 1319063) (lf 3309867) (lf 1319063) (lf 1319063)) (node (lf 136902151184553) (lf 102266795671606) (lf 136902151184553) (lf 136902151184553)) (lf 5704933395) (lf 131407546245291)) (node (node (lf 88858040197222780681601030) (lf 3490133) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 69823216705591) (lf 128657222615126) (lf 69823216705591) (lf 69823216705591)) (lf 123709622509781) (lf 62129856913457))) (node (node (node (lf 1812111379) (lf 1153060608667254972) (lf 1812111379) (lf 1812111379)) (node (lf 15906218149) (lf 12214902838) (lf 15906218149) (lf 15906218149)) (lf 47834058006599) (lf 53332690051153)) (node (node (lf 88520954912905) (lf 3211535) (lf 88520954912905) (lf 88520954912905)) (node (lf 11437260579116744491030) (lf 92369177608216) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 6241787981) (lf 66527500755017)) (node (node (lf 10625756950164750401552) (lf 3522871) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 103916399583387) (lf 116560715481146) (lf 103916399583387) (lf 103916399583387)) (lf 121510599237781) (lf 132507057873125)) (node (node (lf 57727649128485) (lf 3473761) (lf 57727649128485) (lf 57727649128485)) (node (lf 35738356260921) (lf 131956428636256) (lf 35738356260921) (lf 35738356260921)) (lf 123709622395033) (lf 132507191877809))))) (node (node (node (node (node (lf 155655) (lf 141303419314385) (lf 155655) (lf 155655)) (node (lf 89464347826477860678582308) (lf 3228003) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 35738222010401) (lf 15705342058) (lf 35738222010401) (lf 35738222010401)) (lf 9150593986187843240088)) (node (node (lf 5570224147) (lf 1720444884832075838) (lf 5570224147) (lf 5570224147)) (node (lf 4228259887) (lf 13422362629) (lf 4228259887) (lf 4228259887)) (lf 98530627489893313900199942) (lf 53332555800609)) (node (node (lf 6789122479188201341064) (lf 3391763) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 104465954168982) (lf 109961363914776) (lf 104465954168982) (lf 104465954168982)) (lf 100344827939109294114947140) (lf 62129453998121)) (node (node (lf 15100813465) (lf 3309881) (lf 15100813465) (lf 15100813465)) (node (lf 104466155389082) (lf 126456320278586) (lf 104466155389082) (lf 104466155389082)) (lf 14832803989) (lf 130307900350669))) (node (node (node (lf 303109) (lf 2072825) (lf 303109) (lf 303109)) (node (lf 101716705222793) (lf 3342701) (lf 101716705222793) (lf 101716705222793)) (node (lf 141300197728433) (lf 139654083887216) (lf 141300197728433) (lf 141300197728433)) (lf 53332555767837)) (node (node (lf 83418980732527781374738436) (lf 141304358969569) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 91882494649641645491191824) (lf 16107217008) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 48933703852103) (lf 9445746397716005191840)) (node (node (lf 14698111123) (lf 3195163) (lf 14698111123) (lf 14698111123)) (node (lf 35737953542169) (lf 109962437656616) (lf 35737953542169) (lf 35737953542169)) (lf 6375989323) (lf 132506789388489)) (node (node (lf 11208532131) (lf 3178821) (lf 11208532131) (lf 11208532131)) (node (lf 95507501207548606221221916) (lf 138551351017536) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 122609976533143) (lf 62129856929895))) (node (node (node (lf 92369178402948) (lf 66527433523256) (lf 92369178402948) (lf 92369178402948)) (node (lf 10994736874783114616866) (lf 3252619) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 5570650179) (lf 123709890928845)) (node (node (lf 10256777027746147745798) (lf 9482761497348356702400) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 3691405331) (lf 14362001415) (lf 3691405331) (lf 3691405331)) (lf 119310502125705) (lf 15369543845)) (node (node (lf 10537361557) (lf 3227943) (lf 10537361557) (lf 10537361557)) (node (lf 136902151184567) (lf 116560312827956) (lf 136902151184567) (lf 136902151184567)) (lf 101553901283135817486237712) (lf 61030211084331)) (node (node (lf 8412490009117514285188) (lf 3457357) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 9298023808194401697948) (lf 15302557780) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 66526426882073) (lf 140203907735783))) (node (node (node (lf 647185) (lf 8255266875) (lf 647185) (lf 647185)) (node (lf 7315267629) (lf 3506559) (lf 7315267629) (lf 7315267629)) (lf 117111747322053) (lf 140202833862875)) (node (node (lf 31338296188951) (lf 3383707) (lf 31338296188951) (lf 31338296188951)) (node (lf 846777897163456660) (lf 13422362641) (lf 846777897163456660) (lf 846777897163456660)) (lf 120410282221763) (lf 128108608413863)) (node (node (lf 1826971) (lf 3375413) (lf 1826971) (lf 1826971)) (node (lf 9150418326558640242840) (lf 14631223350) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 48933972369429) (lf 129758144315562)) (node (node (lf 127005875314855) (lf 3473751) (lf 127005875314855) (lf 127005875314855)) (node (lf 12953575611) (lf 15034171488) (lf 12953575611) (lf 12953575611)) (lf 136904298930391) (lf 13577312605488510795824)))) (node (node (node (node (lf 548883) (lf 9445818464107210014896) (lf 548883) (lf 548883)) (node (lf 97318121824421) (lf 3408231) (lf 97318121824421) (lf 97318121824421)) (node (lf 11806208975238779502624) (lf 17047519358) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 122610379350219)) (node (node (lf 10403094675) (lf 141304358887647) (lf 10403094675) (lf 10403094675)) (node (lf 7449468971) (lf 14362001413) (lf 7449468971) (lf 7449468971)) (lf 127007083520195) (lf 12986944728738332016672)) (node (node (lf 7969822190145161576584) (lf 3227925) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1515577) (lf 123155503644696) (lf 1515577) (lf 1515577)) (lf 15906480331) (lf 13282196226605859799080)) (node (node (lf 123708011454621) (lf 3522875) (lf 123708011454621) (lf 123708011454621)) (node (lf 33539064504365) (lf 138550948364346) (lf 33539064504365) (lf 33539064504365)) (lf 52232775721031) (lf 139104396091621))) (node (node (node (lf 1351813) (lf 2072805) (lf 1351813) (lf 1351813)) (node (lf 8560081976655523119240) (lf 3408241) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 9445602264933595545776) (lf 68725718556701)) (node (node (lf 117108525670547) (lf 141304358772929) (lf 117108525670547) (lf 117108525670547)) (node (lf 132504104607917) (lf 16912523388) (lf 132504104607917) (lf 132504104607917)) (lf 57730333745161) (lf 7181492323)) (node (node (lf 2214830107) (lf 3178785) (lf 2214830107) (lf 2214830107)) (node (lf 66524279119897) (lf 123156577386536) (lf 66524279119897) (lf 66524279119897)) (lf 100949364644900102929465414) (lf 128108474212521)) (node (node (lf 1351717) (lf 3162439) (lf 1351717) (lf 1351717)) (node (lf 139101174472891) (lf 14631370824) (lf 139101174472891) (lf 139101174472891)) (lf 999917878962077846) (lf 69826572574799))) (node (node (node (lf 368657) (lf 16712016089) (lf 368657) (lf 368657)) (node (lf 129205167038635) (lf 3375485) (lf 129205167038635) (lf 129205167038635)) (lf 111063963566275) (lf 139103322218653)) (node (node (lf 118207768879251) (lf 3219847) (lf 118207768879251) (lf 118207768879251)) (node (lf 33538930286643) (lf 15435874311) (lf 33538930286643) (lf 33538930286643)) (lf 128107668906181) (lf 57731273482311)) (node (node (lf 12684894365) (lf 3424553) (lf 12684894365) (lf 12684894365)) (node (lf 106115288703145) (lf 15302295604) (lf 106115288703145) (lf 106115288703145)) (lf 132506252353741) (lf 58830516477995)) (node (node (lf 1368103) (lf 3342673) (lf 1368103) (lf 1368103)) (node (lf 1564735) (lf 136353669906516) (lf 1564735) (lf 1564735)) (lf 66526426865737) (lf 139654084813030))) (node (node (node (lf 1216014783430656006) (lf 1711436586065690684) (lf 1216014783430656006) (lf 1216014783430656006)) (node (lf 11611234469) (lf 10200743941) (lf 11611234469) (lf 11611234469)) (lf 8412634141899923931268) (lf 17114603743)) (node (node (lf 84628054252196339615170568) (lf 3178765) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 34638441930791) (lf 15033171985) (lf 34638441930791) (lf 34638441930791)) (lf 119860459299010) (lf 1071984270166769830)) (node (node (lf 999903581619568790) (lf 3506485) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 33539064487979) (lf 128655075131446) (lf 33539064487979) (lf 33539064487979)) (lf 51132995510293) (lf 62129722712141)) (node (node (lf 126456052383911) (lf 3211615) (lf 126456052383911) (lf 126456052383911)) (node (lf 17114341567) (lf 16107913328) (lf 17114341567) (lf 17114341567)) (lf 136903762043033) (lf 141303419363565)))) (node (node (node (node (lf 1335429) (lf 9445818463007429755056) (lf 1335429) (lf 1335429)) (node (lf 97318121824393) (lf 3539303) (lf 97318121824393) (lf 97318121824393)) (node (lf 141300197744829) (lf 138553901154406) (lf 141300197744829) (lf 141300197744829)) (lf 122060556427466)) (node (node (lf 29138736029715) (lf 140754603065534) (lf 29138736029715) (lf 29138736029715)) (node (lf 1450033) (lf 15033171973) (lf 1450033) (lf 1450033)) (lf 126457260597442) (lf 123709890961617)) (node (node (lf 155035032059931) (lf 3227927) (lf 155035032059931) (lf 155035032059931)) (node (lf 66524279136309) (lf 131951596797976) (lf 66524279136309) (lf 66524279136309)) (lf 14832738501) (lf 128108608659625)) (node (node (lf 2885984291) (lf 3277119) (lf 2885984291) (lf 2885984291)) (node (lf 68723570860061) (lf 117660629778496) (lf 68723570860061) (lf 68723570860061)) (lf 52232641372183) (lf 139104396091565))) (node (node (node (lf 319495) (lf 1876149) (lf 319495) (lf 319495)) (node (lf 1400875) (lf 3506545) (lf 1400875) (lf 1400875)) (lf 9445602263833815416992) (lf 123709890977997)) (node (node (lf 6641530511650192507012) (lf 141303956250849) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 131954281685164) (lf 10200743943) (lf 131954281685164) (lf 131954281685164)) (lf 99135754527527676485877768) (lf 7181459491)) (node (node (lf 2214830101) (lf 3359011) (lf 2214830101) (lf 2214830101)) (node (lf 94298575369917379513745432) (lf 131952670539816) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (lf 53331750412361) (lf 136904835670185)) (node (node (lf 95119098552483) (lf 3375433) (lf 95119098552483) (lf 95119098552483)) (node (lf 139100906021021) (lf 128656283091016) (lf 139100906021021) (lf 139100906021021)) (lf 48934106603593) (lf 61030076833839))) (node (node (node (lf 630829) (lf 141303956185273) (lf 630829) (lf 630829)) (node (lf 128655344107691) (lf 3473789) (lf 128655344107691) (lf 128655344107691)) (lf 46734412128323) (lf 1826911)) (node (node (lf 12282159251) (lf 3293443) (lf 12282159251) (lf 12282159251)) (node (lf 33538930286613) (lf 16912449543) (lf 33538930286613) (lf 33538930286613)) (lf 7969930299079227113608) (lf 61029808365607)) (node (node (lf 14832607389) (lf 3195179) (lf 14832607389) (lf 14832607389)) (node (lf 136901614280873) (lf 136351522422836) (lf 136901614280873) (lf 136901614280873)) (lf 131956429430988) (lf 109412288176133265261412394)) (node (node (lf 56628540153895) (lf 3391829) (lf 56628540153895) (lf 56628540153895)) (node (lf 69823350956087) (lf 123159664394326) (lf 69823350956087) (lf 69823350956087)) (lf 53332287234073) (lf 62129856946257))) (node (node (node (lf 663569) (lf 17249050845) (lf 663569) (lf 663569)) (node (lf 12685025453) (lf 12080021509) (lf 12685025453) (lf 12685025453)) (lf 1630279) (lf 17114587351)) (node (node (lf 119307280507029) (lf 3293453) (lf 119307280507029) (lf 119307280507029)) (node (lf 11437260579666835947542) (lf 16643981329) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 6241755211) (lf 66528037642343)) (node (node (lf 53330676293661) (lf 3424567) (lf 53330676293661) (lf 53330676293661)) (node (lf 94905178115550791936065562) (lf 139650191573046) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 12544200348022960848916) (lf 68727060930605)) (node (node (lf 31339370061863) (lf 3375457) (lf 31339370061863) (lf 31339370061863)) (node (lf 17114325175) (lf 15302656096) (lf 17114325175) (lf 17114325175)) (lf 136903762026697) (lf 132507192074449)))) (node (node (node (node (lf 1597603) (lf 811091) (lf 1597603) (lf 1597603)) (node (lf 128104447402121) (lf 3391851) (lf 128104447402121) (lf 128104447402121)) (node (lf 106115557171377) (lf 138554169589866) (lf 106115557171377) (lf 106115557171377)) (lf 122060489179290)) (node (node (lf 46731190542357) (lf 141304359002353) (lf 46731190542357) (lf 46731190542357)) (node (lf 62126769446957) (lf 15435874309) (lf 62126769446957) (lf 62126769446957)) (lf 44535120453701) (lf 123709890896033)) (node (node (lf 14698127515) (lf 3424537) (lf 14698127515) (lf 14698127515)) (node (lf 31339772715033) (lf 98967321215016) (lf 31339772715033) (lf 31339772715033)) (lf 5436465223) (lf 136904835915977)) (node (node (lf 6644097059) (lf 3408193) (lf 6644097059) (lf 6644097059)) (node (lf 68723839311917) (lf 126456722931776) (lf 68723839311917) (lf 68723839311917)) (lf 12617996333166656798742) (lf 9298240007368015970476))) (node (node (node (lf 79790579942186610048679940) (lf 66527500640313) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 58827026554915) (lf 3424627) (lf 58827026554915) (lf 58827026554915)) (lf 6644342851) (lf 139103053766869)) (node (node (lf 47830433718291) (lf 9482770506747171700960) (lf 47830433718291) (lf 47830433718291)) (node (lf 3557187619) (lf 12482723847) (lf 3557187619) (lf 3557187619)) (lf 128106595147973) (lf 15638241477)) (node (node (lf 6241361941) (lf 3227941) (lf 6241361941) (lf 6241361941)) (node (lf 101717107974297) (lf 100067638165556) (lf 101717107974297) (lf 101717107974297)) (lf 62127843418185) (lf 9150666052579047833768)) (node (node (lf 99517413531813) (lf 3490121) (lf 99517413531813) (lf 99517413531813)) (node (lf 139101174472877) (lf 139651399532616) (lf 139101174472877) (lf 139101174472877)) (lf 66526963769431) (lf 69826438291503))) (node (node (node (lf 1679517) (lf 8389615723) (lf 1679517) (lf 1679517)) (node (lf 3020251173) (lf 3383707) (lf 3020251173) (lf 3020251173)) (lf 11953868503918561476612) (lf 69825364418639)) (node (node (lf 1253401) (lf 3449251) (lf 1253401) (lf 1253401)) (node (lf 11363446580124630417428) (lf 12080021521) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 8560262142083443753096) (lf 13208364209916567142438)) (node (node (lf 1564833) (lf 3178801) (lf 1564833) (lf 1564833)) (node (lf 136902151184537) (lf 105565330604086) (lf 136902151184537) (lf 136902151184537)) (lf 5839151171) (lf 130307900137643)) (node (node (lf 88859811084653856798556166) (lf 3539285) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 69823216705583) (lf 131955757547606) (lf 69823216705583) (lf 69823216705583)) (lf 119311441764553) (lf 62129722695761))) (node (node (node (lf 3422724115) (lf 2089087) (lf 3422724115) (lf 3422724115)) (node (lf 15906349229) (lf 12482723845) (lf 15906349229) (lf 15906349229)) (lf 56630151028807) (lf 53332690051105)) (node (node (lf 101715094446217) (lf 3244303) (lf 101715094446217) (lf 101715094446217)) (node (lf 105015777091751) (lf 98966247473176) (lf 105015777091751) (lf 105015777091751)) (lf 7315529805) (lf 66527500754985)) (node (node (lf 10625756967207516209168) (lf 3178809) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 104466222637226) (lf 117660227125306) (lf 104466222637226) (lf 104466222637226)) (lf 14564368581) (lf 139104396091627)) (node (node (lf 31338833158153) (lf 3490145) (lf 31338833158153) (lf 31338833158153)) (node (lf 35738356228145) (lf 136354475212896) (lf 35738356228145) (lf 35738356228145)) (lf 136904298930329) (lf 141303419347177))))) (node (node (node (node (node (lf 286727) (lf 132506789224625) (lf 286727) (lf 286727)) (node (lf 89464347790445215167578120) (lf 3309923) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 35738221944865) (lf 16107995248) (lf 35738221944865) (lf 35738221944865)) (lf 9150562459341049888920)) (node (node (lf 5570256915) (lf 1720444884831944766) (lf 5570256915) (lf 5570256915)) (node (lf 7449485359) (lf 13422862408) (lf 7449485359) (lf 7449485359)) (lf 98531217785703672605851654) (lf 12986944728738600517712)) (node (node (lf 7969714099905612644488) (lf 3522835) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 101167352037526) (lf 116558433779736) (lf 101167352037526) (lf 101167352037526)) (lf 14027432139) (lf 66527500509225)) (node (node (lf 15101075617) (lf 3359035) (lf 15101075617) (lf 15101075617)) (node (lf 1548349) (lf 128655343566906) (lf 1548349) (lf 1548349)) (lf 14295802005) (lf 130307900350637))) (node (node (node (lf 565253) (lf 2040037) (lf 565253) (lf 565253)) (node (lf 128105521225897) (lf 3285391) (lf 128105521225897) (lf 128105521225897)) (node (lf 141300197728417) (lf 138555109113976) (lf 141300197728417) (lf 141300197728417)) (lf 68725987057741)) (node (node (lf 86321931657363) (lf 141304358969537) (lf 86321931657363) (lf 86321931657363)) (node (lf 91882494649641645356941328) (lf 16643981317) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 57729796874311) (lf 9445746397716005126304)) (node (node (lf 14698373275) (lf 3244315) (lf 14698373275) (lf 14698373275)) (node (lf 66524816023605) (lf 116559507521576) (lf 66524816023605) (lf 66524816023605)) (lf 6375989319) (lf 132506789388457)) (node (node (lf 11476967587) (lf 3195205) (lf 11476967587) (lf 11476967587)) (node (lf 106115557187765) (lf 139650862661696) (lf 106115557187765) (lf 106115557187765)) (lf 122060287959238) (lf 69826572574827))) (node (node (node (lf 109961364447364) (lf 17249018089) (lf 109961364447364) (lf 109961364447364)) (node (lf 10994736881380318609451) (lf 3449251) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 13356277955) (lf 139103322218709)) (node (node (lf 10256777044238822162438) (lf 3162371) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 3959840803) (lf 1785863) (lf 3959840803) (lf 3959840803)) (lf 128106595147913) (lf 1062977070777794724)) (node (node (lf 12684861595) (lf 3309863) (lf 12684861595) (lf 12684861595)) (node (lf 101717107875993) (lf 117659824472116) (lf 101717107875993) (lf 101717107875993)) (lf 101553901350691461298487312) (lf 59930565173323)) (node (node (lf 8412526037914533249156) (lf 3490127) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 9298023808194401632412) (lf 126458065109076) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 53332287332425) (lf 140203773485287))) (node (node (node (lf 385031) (lf 2072701) (lf 385031) (lf 385031)) (node (lf 7315234853) (lf 3539327) (lf 7315234853) (lf 7315234853)) (lf 125907840344261) (lf 15101321435)) (node (node (lf 48930482233367) (lf 3211529) (lf 48930482233367) (lf 48930482233367)) (node (lf 1499191) (lf 14227767313) (lf 1499191) (lf 1499191)) (lf 129206375243971) (lf 131407143297191)) (node (node (lf 1564823) (lf 3391797) (lf 1564823) (lf 1564823)) (node (lf 9150449853405299277976) (lf 123157516910646) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 51132995624981) (lf 130857655943338)) (node (node (lf 127005875298467) (lf 3490135) (lf 127005875298467) (lf 127005875298467)) (node (lf 140200686117051) (lf 1867994) (lf 140200686117051) (lf 140200686117051)) (lf 123709622509721) (lf 13577312605488242360368)))) (node (node (node (node (lf 548899) (lf 8892402629997261095088) (lf 548899) (lf 548899)) (node (lf 101716168335525) (lf 3424615) (lf 101716168335525) (lf 101716168335525)) (node (lf 11806208975238511067168) (lf 128658296356966) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 122610379350171)) (node (node (lf 10403111059) (lf 141304358887615) (lf 10403111059) (lf 10403111059)) (node (lf 4228243495) (lf 14362386518) (lf 4228243495) (lf 4228243495)) (lf 127008023060679) (lf 12986944727638820388896)) (node (node (lf 7969822190145161560200) (lf 3277077) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 35737953558581) (lf 15302066200) (lf 35737953558581) (lf 35737953558581)) (lf 14027432133) (lf 132506789404901)) (node (node (lf 123708011454617) (lf 3277117) (lf 123708011454617) (lf 123708011454617)) (node (lf 33539064504349) (lf 139650460008506) (lf 33539064504349) (lf 33539064504349)) (lf 52232775720983) (lf 132507057823949))) (node (node (node (lf 1613957) (lf 2072789) (lf 1613957) (lf 1613957)) (node (lf 8560118005452542083208) (lf 3441009) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 9445602264933595545760) (lf 12839366271999003951132)) (node (node (lf 99516339658901) (lf 141304224686305) (lf 99516339658901) (lf 99516339658901)) (node (lf 132504104607913) (lf 17046683653) (lf 132504104607913) (lf 132504104607913)) (lf 99135754527527676485877828) (lf 6913024067)) (node (node (lf 1946378261) (lf 3211553) (lf 1946378261) (lf 1946378261)) (node (lf 66524816023593) (lf 15302197288) (lf 66524816023593) (lf 66524816023593)) (lf 1712209) (lf 136905372803273)) (node (node (lf 29139809902627) (lf 3211591) (lf 29139809902627) (lf 29139809902627)) (node (lf 103916399665325) (lf 123158724870216) (lf 103916399665325) (lf 103916399665325)) (lf 122060220711062) (lf 69826572574767))) (node (node (node (lf 630801) (lf 16712016057) (lf 630801) (lf 630801)) (node (lf 129205167022243) (lf 3391869) (lf 129205167022243) (lf 129205167022243)) (lf 1613893) (lf 8265136760400524181660)) (node (node (lf 12282175639) (lf 3227907) (lf 12282175639) (lf 12282175639)) (node (lf 31339638579221) (lf 15704342535) (lf 31339638579221) (lf 31339638579221)) (lf 128106595131529) (lf 61029942616135)) (node (node (lf 14832378013) (lf 3457321) (lf 14832378013) (lf 14832378013)) (node (lf 106115288703129) (lf 126455917625396) (lf 106115288703129) (lf 106115288703129)) (lf 132506252353737) (lf 109412288176133265261609034)) (node (node (lf 56627600613411) (lf 3227987) (lf 56627600613411) (lf 56627600613411)) (node (lf 35738356244535) (lf 138552693194836) (lf 35738356244535) (lf 35738356244535)) (lf 48933972287513) (lf 139654017663206))) (node (node (node (lf 139273) (lf 1711436586065559612) (lf 139273) (lf 139273)) (node (lf 12684992683) (lf 10201636888) (lf 12684992683) (lf 12684992683)) (lf 8412670170696942895236) (lf 140202699612375)) (node (node (lf 84628054252200188107210760) (lf 3195149) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 34638441930775) (lf 1867793) (lf 34638441930775) (lf 34638441930775)) (lf 128656552321218) (lf 127558852591782)) (node (node (lf 1318945) (lf 3522869) (lf 1318945) (lf 1318945)) (node (lf 94905178124558541550665770) (lf 131953610063926) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 12544200349672429731908) (lf 68726792478797)) (node (node (lf 126456052375714) (lf 3277151) (lf 126456052375714) (lf 126456052375714)) (node (lf 12819325111) (lf 16644784248) (lf 12819325111) (lf 12819325111)) (lf 123709622493385) (lf 132507192107217)))) (node (node (node (node (lf 1597573) (lf 1007715) (lf 1597573) (lf 1597573)) (node (lf 128104984289447) (lf 3178857) (lf 128104984289447) (lf 128104984289447)) (node (lf 106115691323553) (lf 139653412798566) (lf 106115691323553) (lf 106115691323553)) (lf 999920078253801626)) (node (node (lf 29139004465171) (lf 140754602934462) (lf 29139004465171) (lf 29139004465171)) (node (lf 35737416622121) (lf 15033475168) (lf 35737416622121) (lf 35737416622121)) (lf 126458200129735) (lf 141302345474265)) (node (node (lf 155035032051730) (lf 3277079) (lf 155035032051730) (lf 155035032051730)) (node (lf 35737953558569) (lf 136349643374616) (lf 35737953558569) (lf 35737953558569)) (lf 15906480325) (lf 136905372803303)) (node (node (lf 6644080675) (lf 3309887) (lf 6644080675) (lf 6644080675)) (node (lf 35738221977645) (lf 14631305280) (lf 35738221977645) (lf 35738221977645)) (lf 12617996333166656897094) (lf 9298240007368016167116))) (node (node (node (lf 581639) (lf 1745077) (lf 581639) (lf 581639)) (node (lf 32438613270563) (lf 3539313) (lf 32438613270563) (lf 32438613270563)) (lf 1597507) (lf 139103322218715)) (node (node (lf 7822230220957683957892) (lf 141303956250817) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 131954281685160) (lf 11274616839) (lf 131954281685160) (lf 131954281685160)) (lf 99135754527527676485861384) (lf 13060772241828601151522)) (node (node (lf 4093911069) (lf 3391779) (lf 4093911069) (lf 4093911069)) (node (lf 94300641436780481776779288) (lf 136350717116456) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (lf 62127843434569) (lf 9150666052579048063176)) (node (node (lf 99517145063587) (lf 3408201) (lf 99517145063587) (lf 99517145063587)) (node (lf 106115557138605) (lf 131954818023496) (lf 106115557138605) (lf 106115557138605)) (lf 66526426882133) (lf 69826438324303))) (node (node (node (lf 9887797121271134814212) (lf 141303956054201) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128655344099490) (lf 3506557) (lf 128655344099490) (lf 128655344099490)) (lf 46734412161093) (lf 53332690001999)) (node (node (lf 14429642899) (lf 3326211) (lf 14429642899) (lf 14429642899)) (node (lf 31339638464533) (lf 17046683655) (lf 31339638464533) (lf 31339638464533)) (lf 8560226109437932765320) (lf 13208364209916567371846)) (node (node (lf 8117414157133615939732) (lf 3244331) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 136901614280857) (lf 138550545711156) (lf 136901614280857) (lf 136901614280857)) (lf 5839167571) (lf 109412288176132714901618730)) (node (node (lf 56628540137507) (lf 3424597) (lf 56628540137507) (lf 56628540137507)) (node (lf 69823350956079) (lf 15302574166) (lf 69823350956079) (lf 69823350956079)) (lf 66526963769369) (lf 62129856946225))) (node (node (node (lf 1204243) (lf 141304224522429) (lf 1204243) (lf 1204243)) (node (lf 15906250925) (lf 12080685108) (lf 15906250925) (lf 15906250925)) (lf 47833655337027) (lf 1843297)) (node (node (lf 119307817394327) (lf 3326221) (lf 119307817394327) (lf 119307817394327)) (node (lf 11437233557518980268054) (lf 16912449553) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 7315497035) (lf 62129454243913)) (node (node (lf 53330676293657) (lf 3473719) (lf 53330676293657) (lf 53330676293657)) (node (lf 94905178124557991190806554) (lf 105565599039546) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 12544200349672429617172) (lf 13429734148749316948012)) (node (node (lf 57727649128487) (lf 3408225) (lf 57727649128487) (lf 57727649128487)) (node (lf 1144019871287689398) (lf 126458870415456) (lf 1144019871287689398) (lf 1144019871287689398)) (lf 119311307448473) (lf 141303419363537)))) (node (node (node (node (lf 106663500726404) (lf 811059) (lf 106663500726404) (lf 106663500726404)) (node (lf 101716705222821) (lf 3441003) (lf 101716705222821) (lf 101716705222821)) (node (lf 106115557171361) (lf 139653681234026) (lf 106115557171361) (lf 106115557171361)) (lf 1810525)) (node (node (lf 46732801155093) (lf 141304359002337) (lf 46732801155093) (lf 46732801155093)) (node (lf 62126769446953) (lf 15436128358) (lf 62126769446953) (lf 62126769446953)) (lf 48933166964805) (lf 123709622460577)) (node (node (lf 120407060603027) (lf 3490073) (lf 120407060603027) (lf 120407060603027)) (node (lf 66524279136297) (lf 100066832859176) (lf 66524279136297) (lf 66524279136297)) (lf 6376005711) (lf 136904835915945)) (node (node (lf 3422904355) (lf 3440961) (lf 3422904355) (lf 3422904355)) (node (lf 68723839311901) (lf 128655746220096) (lf 68723839311901) (lf 68723839311901)) (lf 12617996332616565440534) (lf 9298226494919463764140))) (node (node (node (lf 79791760533807327459983364) (lf 8121024600) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 58827831894059) (lf 3473779) (lf 58827831894059) (lf 58827831894059)) (lf 5033746499) (lf 121510733455517)) (node (node (lf 47832447000599) (lf 9482770506747171700928) (lf 47832447000599) (lf 47832447000599)) (node (lf 3557187603) (lf 12885426183) (lf 3557187603) (lf 3557187603)) (lf 119311039013063) (lf 15638241445)) (node (node (lf 6241624093) (lf 3309861) (lf 6241624093) (lf 6241624093)) (node (lf 136901614297269) (lf 102266661453876) (lf 136901614297269) (lf 136901614297269)) (lf 62128917192781) (lf 9150666052578913616040)) (node (node (lf 125905692598437) (lf 3162443) (lf 125905692598437) (lf 125905692598437)) (node (lf 139101174472861) (lf 117661971955796) (lf 139101174472861) (lf 139101174472861)) (lf 53332287348761) (lf 110620845065368920025317422))) (node (node (node (lf 1679533) (lf 8389615675) (lf 1679533) (lf 1679533)) (node (lf 4094009387) (lf 3408255) (lf 4094009387) (lf 4094009387)) (lf 112713432342723) (lf 1576312652513853518)) (node (node (lf 18143619768341) (lf 3482023) (lf 18143619768341) (lf 18143619768341)) (node (lf 11363464594523139899412) (lf 12214255633) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 1663051) (lf 13208364209366475784230)) (node (node (lf 1826977) (lf 3211569) (lf 1826977) (lf 1826977)) (node (lf 136901614182553) (lf 109963377180726) (lf 136901614182553) (lf 136901614182553)) (lf 5839151123) (lf 131407411765419)) (node (node (lf 88859811120685952352403462) (lf 3359063) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 69823216672815) (lf 136353804124246) (lf 69823216672815) (lf 69823216672815)) (lf 136903762043093) (lf 62129722695729))) (node (node (node (lf 5570207763) (lf 69827243532351) (lf 5570207763) (lf 5570207763)) (node (lf 8707709976289488486564) (lf 12483338298) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 56630687899719) (lf 53332690018385)) (node (node (lf 119307280490633) (lf 3260687) (lf 119307280490633) (lf 119307280490633)) (node (lf 101717107859607) (lf 100065759117336) (lf 101717107859607) (lf 101717107859607)) (lf 6241755205) (lf 57731273269289)) (node (node (lf 10805813401) (lf 3211577) (lf 10805813401) (lf 10805813401)) (node (lf 104466222637210) (lf 14631256122) (lf 104466222637210) (lf 104466222637210)) (lf 14564368533) (lf 132507057873101)) (node (node (lf 57728185999397) (lf 3514795) (lf 57728185999397) (lf 57728185999397)) (node (lf 35738356228129) (lf 138553498501216) (lf 35738356228129) (lf 35738356228129)) (lf 136903761928345) (lf 141303419347153))))) (node (node (node (node (node (lf 548871) (lf 141303419117745) (lf 548871) (lf 548871)) (node (lf 89464347826477860678582280) (lf 3342691) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 11806208975238779568176) (lf 16644866168) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 9150593986187843141784)) (node (node (lf 82814444134824463330082835) (lf 1720444884026638398) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3154468903) (lf 14227767301) (lf 3154468903) (lf 3154468903)) (lf 98531217821732469624815622) (lf 12986944728738600517664)) (node (node (lf 7969822190145161576596) (lf 3178773) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 855785096552431766) (lf 117657945423896) (lf 855785096552431766) (lf 855785096552431766)) (lf 13758980293) (lf 13282160193960348811304)) (node (node (lf 106113677893785) (lf 3391803) (lf 106113677893785) (lf 106113677893785)) (node (lf 35738222026805) (lf 131953878499386) (lf 35738222026805) (lf 35738222026805)) (lf 990910679573102740) (lf 139104127639757))) (node (node (node (lf 1122437) (lf 2040021) (lf 1122437) (lf 1122437)) (node (lf 6789194545579406164104) (lf 3309935) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 141300197695649) (lf 139654620758136) (lf 141300197695649) (lf 141300197695649)) (lf 68725987057693)) (node (node (lf 99516071190675) (lf 141304358904033) (lf 99516071190675) (lf 99516071190675)) (node (lf 106114751766697) (lf 16644087928) (lf 106114751766697) (lf 106114751766697)) (lf 57730333745223) (lf 9445746397715736690848)) (node (node (lf 120409073868947) (lf 3277083) (lf 120409073868947) (lf 120409073868947)) (node (lf 31339638497305) (lf 117659019165736) (lf 31339638497305) (lf 31339638497305)) (lf 7449731143) (lf 136904835899593)) (node (node (lf 11476983971) (lf 3227973) (lf 11476983971) (lf 11476983971)) (node (lf 106115557187757) (lf 116561655005256) (lf 106115557187757) (lf 106115557187757)) (lf 122060287959190) (lf 69826572574823))) (node (node (node (lf 109962438189188) (lf 17249018073) (lf 109962438189188) (lf 109962438189188)) (node (lf 102815948431523) (lf 3187075) (lf 102815948431523) (lf 102815948431523)) (lf 13624713411) (lf 123709890928797)) (node (node (lf 10268893331) (lf 3187075) (lf 10268893331) (lf 10268893331)) (node (lf 3959840787) (lf 15033171975) (lf 3959840787) (lf 3959840787)) (lf 128107132035269) (lf 1892455)) (node (node (lf 14832345243) (lf 3326247) (lf 14832345243) (lf 14832345243)) (node (lf 136901614297257) (lf 14631206964) (lf 136901614297257) (lf 136901614297257)) (lf 123709085556937) (lf 59930565173291)) (node (node (lf 8412526040113556504708) (lf 3178833) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 9298010295745849426076) (lf 128657088397396) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 66526963769429) (lf 131957436268774))) (node (node (node (lf 647175) (lf 68726792364093) (lf 647175) (lf 647175)) (node (lf 7315365933) (lf 57349) (lf 7315365933) (lf 7315365933)) (lf 125908377215173) (lf 140202833862871)) (node (node (lf 48930482233365) (lf 3227913) (lf 48930482233365) (lf 48930482233365)) (node (lf 31339772796967) (lf 14362001425) (lf 31339772796967) (lf 31339772796967)) (lf 129207314784459) (lf 130857454854342)) (node (node (lf 1826967) (lf 3424565) (lf 1826967) (lf 1826967)) (node (lf 1531963) (lf 15302311990) (lf 1531963) (lf 1531963)) (lf 51133264076869) (lf 1941613)) (node (node (lf 100066833784994) (lf 3539287) (lf 100066833784994) (lf 100066833784994)) (node (lf 12953575607) (lf 15436824678) (lf 12953575607) (lf 12953575607)) (lf 136903762043081) (lf 13577312604388730732592)))) (node (node (node (node (lf 9518817198302440767492) (lf 9445818464107209818288) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 92919941079177) (lf 3457383) (lf 92919941079177) (lf 92919941079177)) (node (lf 11806208974138999439392) (lf 131956831289446) (lf 11806208974138999439392) (lf 11806208974138999439392)) (lf 121510733373595)) (node (node (lf 84672462880915) (lf 140203773386943) (lf 84672462880915) (lf 84672462880915)) (node (lf 7449468967) (lf 1785861) (lf 7449468967) (lf 7449468967)) (lf 127008023044291) (lf 141302345490649)) (node (node (lf 1269787) (lf 3162391) (lf 1269787) (lf 1269787)) (node (lf 31339772813353) (lf 126454038577176) (lf 31339772813353) (lf 31339772813353)) (lf 14832771277) (lf 136904835916005)) (node (node (lf 1335331) (lf 3162431) (lf 1335331) (lf 1335331)) (node (lf 68723570860085) (lf 109964048269376) (lf 68723570860085) (lf 68723570860085)) (lf 52232641470535) (lf 132507057823917))) (node (node (node (lf 73735) (lf 2072757) (lf 73735) (lf 73735)) (node (lf 8560118009301034123400) (lf 3457393) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 9445602264933595480224) (lf 12839492374438441746460)) (node (node (lf 117108525703317) (lf 141304224686273) (lf 117108525703317) (lf 117108525703317)) (node (lf 105564995944616) (lf 17046741118) (lf 105564995944616) (lf 105564995944616)) (lf 99135754491495030974873608) (lf 6913024035)) (node (node (lf 4093878299) (lf 3244321) (lf 4093878299) (lf 4093878299)) (node (lf 66524816023577) (lf 126455112319016) (lf 66524816023577) (lf 66524816023577)) (lf 53331750412365) (lf 136905372803241)) (node (node (lf 29140078370853) (lf 3227975) (lf 29140078370853) (lf 29140078370853)) (node (lf 103916399665309) (lf 15302459464) (lf 103916399665309) (lf 103916399665309)) (lf 1777753) (lf 69826438324327))) (node (node (node (lf 368669) (lf 16711884985) (lf 368669) (lf 368669)) (node (lf 102266125508770) (lf 3416479) (lf 102266125508770) (lf 102266125508770)) (lf 42336097181763) (lf 9298154428528259072156)) (node (node (lf 14429659287) (lf 3260675) (lf 14429659287) (lf 14429659287)) (node (lf 33538661834789) (lf 16107044871) (lf 33538661834789) (lf 33538661834789)) (lf 128107668971721) (lf 61029942616103)) (node (node (lf 12684861589) (lf 3522857) (lf 12684861589) (lf 12684861589)) (node (lf 136902151184565) (lf 128654940913716) (lf 136902151184565) (lf 136902151184565)) (lf 123159329734856) (lf 109412288176133265261609002)) (node (node (lf 30239724216359) (lf 3277139) (lf 30239724216359) (lf 30239724216359)) (node (lf 35738356244527) (lf 139652204838996) (lf 35738356244527) (lf 35738356244527)) (lf 66526426865689) (lf 1974385))) (node (node (node (lf 270353) (lf 14020088513050138345532) (lf 270353) (lf 270353)) (node (lf 15906218155) (lf 11274616837) (lf 15906218155) (lf 15906218155)) (lf 8412670172895966150788) (lf 14967070935)) (node (node (lf 84628054252200188107194376) (lf 3244301) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 31339772698647) (lf 15435874321) (lf 31339772698647) (lf 31339772698647)) (lf 1679437) (lf 130857387475110)) (node (node (lf 35736342732825) (lf 3359031) (lf 35736342732825) (lf 35736342732825)) (node (lf 94905178124558541550665754) (lf 136351656640566) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 12544200349672429731860) (lf 68726792478765)) (node (node (lf 1384489) (lf 3318163) (lf 1384489) (lf 1384489)) (node (lf 140200551866551) (lf 16913219708) (lf 140200551866551) (lf 140200551866551)) (lf 136904298930389) (lf 132507192107185)))) (node (node (node (node (lf 1335443) (lf 1007699) (lf 1335443) (lf 1335443)) (node (lf 101716168335497) (lf 3228009) (lf 101716168335497) (lf 101716168335497)) (node (lf 141300197744817) (lf 131957099724906) (lf 141300197744817) (lf 141300197744817)) (lf 122060556427418)) (node (node (lf 46732801122323) (lf 1153061708313116862) (lf 46732801122323) (lf 46732801122323)) (node (lf 62125695688745) (lf 1867781) (lf 62125695688745) (lf 62125695688745)) (lf 126458200121538) (lf 123709890961569)) (node (node (lf 10537361555) (lf 3293463) (lf 10537361555) (lf 10537361555)) (node (lf 35737953558553) (lf 138548666662936) (lf 35737953558553) (lf 35737953558553)) (lf 15906611405) (lf 132506789404873)) (node (node (lf 2886000675) (lf 3350935) (lf 2886000675) (lf 2886000675)) (node (lf 35738221977629) (lf 123158187999296) (lf 35738221977629) (lf 35738221977629)) (lf 12617996333166656897046) (lf 9298240007368016167084))) (node (node (node (lf 1122313) (lf 1135043460841767092) (lf 1122313) (lf 1122313)) (node (lf 58827831877675) (lf 3359091) (lf 58827831877675) (lf 58827831877675)) (lf 4765294659) (lf 123709890977949)) (node (node (lf 7822230220957885309060) (lf 141303956119745) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3691421747) (lf 12080021511) (lf 3691421747) (lf 3691421747)) (lf 114912455614661) (lf 15906709733)) (node (node (lf 6241394717) (lf 3178789) (lf 6241394717) (lf 6241394717)) (node (lf 106115288719541) (lf 138549740404776) (lf 106115288719541) (lf 106115288719541)) (lf 62128917192783) (lf 9150666052579048063144)) (node (node (lf 125905424130211) (lf 3424585) (lf 125905424130211) (lf 125905424130211)) (node (lf 106115557138589) (lf 136352864600136) (lf 106115557138589) (lf 106115557138589)) (lf 48934106603545) (lf 69826438324271))) (node (node (node (lf 1417349) (lf 1153058409375531192) (lf 1417349) (lf 1417349)) (node (lf 1417261) (lf 3539325) (lf 1417261) (lf 1417261)) (lf 11953832472922519257092) (lf 69825498701911)) (node (node (lf 118209782145171) (lf 3350935) (lf 118209782145171) (lf 118209782145171)) (node (lf 11363464596172608782372) (lf 10200743953) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 8560262138234951729288) (lf 13208364209916567371814)) (node (node (lf 1319067) (lf 3260715) (lf 1319067) (lf 1319067)) (node (lf 106115288604825) (lf 139650057355316) (lf 106115288604825) (lf 106115288604825)) (lf 5704933443) (lf 131407546245323)) (node (node (lf 56628540203047) (lf 3473749) (lf 56628540203047) (lf 56628540203047)) (node (lf 34638576148527) (lf 126458199326806) (lf 34638576148527) (lf 34638576148527)) (lf 66526426767385) (lf 62129856913489))) (node (node (node (lf 1543675923) (lf 16980484317) (lf 1543675923) (lf 1543675923)) (node (lf 12684992677) (lf 12214255621) (lf 12684992677) (lf 12684992677)) (lf 56629748359235) (lf 53332690051161)) (node (node (lf 101715094462601) (lf 3162383) (lf 101715094462601) (lf 101715094462601)) (node (lf 11437260579666835849238) (lf 17046683665) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 5436448837) (lf 62129454243881)) (node (node (lf 10625612834976674545680) (lf 3506487) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 105016045559979) (lf 109963645616186) (lf 105016045559979) (lf 105016045559979)) (lf 14832836821) (lf 13429788193594314162220)) (node (node (lf 31339370061861) (lf 3440993) (lf 31339370061861) (lf 31339370061861)) (node (lf 1581121) (lf 128657893703776) (lf 1581121) (lf 1581121)) (lf 136904298930377) (lf 141303419363505)))) (node (node (node (node (lf 73733) (lf 679987) (lf 73733) (lf 73733)) (node (lf 101716168319113) (lf 3457387) (lf 101716168319113) (lf 101716168319113)) (node (lf 141300197728441) (lf 136355548954736) (lf 141300197728441) (lf 141300197728441)) (lf 53332555767885)) (node (node (lf 46732801187861) (lf 141304359002305) (lf 46732801187861) (lf 46732801187861)) (node (lf 91880723694654925561987088) (lf 15704342533) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 57729259987013) (lf 9445746397716005191888)) (node (node (lf 120409073885339) (lf 3522841) (lf 120409073885339) (lf 120409073885339)) (node (lf 66524279136281) (lf 102265856147496) (lf 66524279136281) (lf 66524279136281)) (lf 7449747535) (lf 128108608430249)) (node (node (lf 6644129827) (lf 3522881) (lf 6644129827) (lf 6644129827)) (node (lf 68723570810925) (lf 131954281152576) (lf 68723570810925) (lf 68723570810925)) (lf 122610110881991) (lf 9298240007367613317292))) (node (node (node (lf 79791760605864921497911300) (lf 8121024568) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 58827831861283) (lf 3506547) (lf 58827831861283) (lf 58827831861283)) (lf 5570617411) (lf 139103053766861)) (node (node (lf 47832446984211) (lf 9482770506747171569856) (lf 47832446984211) (lf 47832446984211)) (node (lf 3959873587) (lf 13422362631) (lf 3959873587) (lf 3959873587)) (lf 128107132035271) (lf 15906676933)) (node (node (lf 85837127663781805736280084) (lf 3162407) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 106115288719529) (lf 105565196386356) (lf 106115288719529) (lf 106115288719529)) (lf 62128917192777) (lf 1925227)) (node (node (lf 125906229469349) (lf 3195211) (lf 125906229469349) (lf 125906229469349)) (node (lf 7084401006900703232156) (lf 14631469140) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 66526426882121) (lf 132507192090855))) (node (node (node (lf 112161730035844) (lf 8523833451) (lf 112161730035844) (lf 112161730035844)) (node (lf 7315234859) (lf 3441023) (lf 7315234859) (lf 7315234859)) (lf 117111478853827) (lf 1576329145255452750)) (node (node (lf 31337759301653) (lf 3514795) (lf 31337759301653) (lf 31337759301653)) (node (lf 11363464596172608667668) (lf 12482723857) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 58829040083011) (lf 131407277777095)) (node (node (lf 1269911) (lf 3309873) (lf 1269911) (lf 1269911)) (node (lf 9150449853405433594024) (lf 116560447045686) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 12470386349580669698066) (lf 130857723322570)) (node (node (lf 100616656707747) (lf 3408215) (lf 100616656707747) (lf 100616656707747)) (node (lf 11732417495893935570990) (lf 138552827412566) (lf 11732417495893935570990) (lf 11732417495893935570990)) (lf 119311441764505) (lf 13577312605488510992464))) (node (node (node (lf 1812127763) (lf 69826438225983) (lf 1812127763) (lf 1812127763)) (node (lf 3288719403) (lf 12885426181) (lf 3288719403) (lf 3288719403)) (lf 56630687883331) (lf 53332690018337)) (node (node (lf 119309428007061) (lf 3293455) (lf 119309428007061) (lf 119309428007061)) (node (lf 105015642742935) (lf 102264782405656) (lf 105015642742935) (lf 105015642742935)) (lf 7315497029) (lf 66528037642313)) (node (node (lf 15100813469) (lf 3227961) (lf 15100813469) (lf 15100813469)) (node (lf 855787295844155546) (lf 123157785346106) (lf 855787295844155546) (lf 855787295844155546)) (lf 14832804037) (lf 132507057873069)) (node (node (lf 57728186064937) (lf 3162467) (lf 57728186064937) (lf 57728186064937)) (node (lf 35738356162593) (lf 139653010145376) (lf 35738356162593) (lf 35738356162593)) (lf 9150593986187843240136) (lf 141303419347121))))))
set_option maxRecDepth 524288 in
private def p2457780 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x111c283846e87830f0c02c83c091c721644368a4b11c6296462e4d538a96354a6e4c33f1b8f078c1174ce9877a33a26e2c33f0601370e1f588949b83144c2344dbd891e36f46dfc0d90b5936f600d848f1b77079c3764db997e6178c5ea4db79b6e2eb42f18ba89b6f179c2fb8bd29b6b144c2374db3980a2ebc3818b2c9b630c9c01c80ee9b5f169c25e85ac9b5b05640b2842e990719046414dab87d222526d4c357031a042a6b9c5f90d4d25966b982da929325244b24da78bbe16a267bc18d19ed36962df883c9b4716fc4204da1861621026cfc2ad0855367619288409b3716ec41e4d998b7621026cbc5c7108136562da8c429b27171c41e4d918e0a20f26c7c1df060926e651889b89b1b1be441e4d8b8de220fa6c4c6ff107d361e37c883e9b0b11cc3774d838b5e21026c0c3d3110535fe0e586e89afb21a46bdccd7149535e63d38cea9aef1f046524949949e25226bac6571ae135ce15b8a769ae30f4c4424d6f9a8e35b666085949ad729144f04d69990a16524eeca5b13b9264e03583df11fa28944c94d678a5a1a9266ac47d0da9331e2a68cc6999f333c66a4d658656210269cc51d1a71358e24684d89a1b0d2c67b4901804a008468648d780d6235c48048d191fa23444f6865c9ac30e3c1b749d393a6293c4fa4cdb888a124a66cc8490605333e66780b91516336466d8aa499b302e454585af104e169c54385c919b22a4a6afc127070535763c6805e99b717542d78cdb1525253e470894e9ab71ee4440494b948a252a6acc8db10d9355e24685a899ab32ec5528841065633545394d558f22204a6a9c78d102534ce3c88d329aa30fa467f4d4f865e210246dc8db12cd353646d89d49a970f841814d4983c61ba26a3c6571109333e2e185b7199e2a926a2c48d0dcd339e0f18ce69a8722046a0ccd713e534fe0118021003e03bc16f8d3d9a6e246246fc9d910da237c52a4d3b9a6e266a69cc51f110134de52789649a6b19842d34d338f26017a698c31f108134be4fe891c997f32fc4414d2d8cce2252695c48d0b5534a61c2837c9a4f1ebc36e496f92de296c4cc4d258d9e20fa691c95b1243291c4904d21910a14a44414d1f8c3a185a491ca49124534762ca85271101346e3d588809a330ab42184d17868e0c0a68ac0250042344e2aa85709a230cf4181494d871221b246ec8dd1299343e1d5837c9a1b18842ba4d0b92c6238c52c88809a13293c5264d0799ae258a682c1e30609340e631896291b323645054d018ca6169a67fc337060533f62a686a699f7176433385a699f319bc2d64cf7855a10ca67ac4e90c3533ce318861699e323844b64cef86b20ab41174ced92c633ae4718a59110533a61dd805e99cf0ce41824ce591be2762671c9d919c327f44b54cdf949e274a66eccd71365336e2d38cd98cc22a3a66bca5b14b133564198a9699a719b42d64cd188f61b52667c827150d250e5218942999b0db44c2c8e31309332e011802105b532d62468cb499931c8c663c46709b5331603588cb11f126ee46f89ba998712042ca85290da9232e4658923022133064f08cbf948a297a65ecaa51977209454b4cb9891a1bb265bc8fb135f290c4d74cb58bb616a24abca2512ad32ce15c838f05ad32c652d8a08995f09fc12044f1887213c42708457137a291c4d14cad849a1d92655c1e10e3a1bb2654c7bf0ec9329e5258a1994b62862652c8a11121328e2858618994331e45a44c7798ee2fdc42d8c7f98fe2ff264fc0bf192d327617886d7193725d4507ca31141d325e0ea81d718af315c0074c8182320df263fc82b17e531de63b8c8118fe325c64d8bfc992f31fc640824d04962a5442c8bff17c613a4273801d00be325c09383f102a60df264dc24b152a142402f864117c531de6408c7f049a2a5463b8be309d200740938c9986fa05a430b4c9798fe32041268a9510b22ffc5f184e90ce2007464ac1270c2d324e1f1837c98ef320463f875d06ee31dc5ff88990ce22f8a648c0bd05e5321e0e982f0990b321c4ee4c7f98fe3212647c5170ebd3216642861b17c532362d785a518553216640824b17c62a5430c867117fe21645fe8c850c82017a645c8d912ca0b62644c8cb012e23240074c8791c62742642c63f0c31320e31f805e990332045ff8c7f07e20e0a640cc7f152a21645fe8c81070231de42c8bfd076631da640c7630f0e0ecc1c04c7f824a2f8a63ec7610eca09ec285805e98f705841bd4c79864a312263bca9510b22ff45f183b109ce017a63ac8f918e70154638c8cb11d931be3d186d698db23140074c6b89d21d8a634c09f18cf003c02a88c5148e23aa632c00f138e291c4624c6394b625ba3c4c78911ed3186137837a8f13291c4e347878f121e1c02f4c5f874a0df262ec3d91105316e1cc886a98b312342d24c5780d6232452488f898ab23e403548db91b62942629c4470ebd314641e88410de60c645cf4c4f868a042a626c1e10dd9312e06885a898931bcc41f4c4783c61bb2622cc2b1081310e18c884098831bcc41e4c3f969a1bcc5a84c3d864a2d6a61dcb5b18730cb458e4c37978a1bcc5e44c35986a2f4c2e88ba8986b16ec2df8bac986730c45ad8325167530c61898319167d30be6038c010de63012616cbd50b762fca615cc2b185a2ef42dd8bc0985b171c2da8bd298572f2c5ee85b117f5) (q (ReplayFast.packedGroup 6 0x1544f788f29ed3048400e4f678ba220f27b2c85b1ec71da44354f618c12169a34ec69d10253d7e405851110213d764198b429cb314fc72c8eb0945f28bc51889f89c4f0adc05e831105ea389c2cd4f5b9a12277a778cef10fbd3d667088f079af639aa776c62510d138963d08893179e0d6454487a70f4a2f145e3871d10ae20a437386e90bd61684776848f03c23c1c1bc801d075238927abc18b085d3d5642c886a9ea7175441e48c99192003a792cf25085d31c614f805518e225724d3ca43134d3d46141828105e13d3e4128bca9e63207c70d4f0d9392269652489a49e0f3c942164f0380823c0c78649e1948a27842cb491d9dee2d7c582842b074a2d0c18882b7086205b41d38385017a2a243998f071a0600dc0ab80ed070624747a489fd045225dc7984f038bf206340868f0308593d3639985fd10ad3d2e045814301693d260d281c69e8f01040814f4582da10a27a1c1a706f53d0641e8bca9e7f11cc3734e579cae1f8279ec0410bfa042a79dc671177d340e15b8231045e06ac0e582d71a060bd2526ca4f149a21aa781c0891e053ce60ac84289e0f2a247838829160a0104118822f0346071c13b826b06f53cde3e288989e6b30ac41e4f3382ba10c2798c1cb05e93cbe24685e91e5b033c2d44f199dee2d7c78c8bc29e57075435786d69e5311943624f278a8e1a82792c15706f93c8e39985e710ad3c863d788808f13150c3c4806a9e3f0df40ab84289e3b06ac16b4f1b8baa03b278cc833168620947898bca9e2b0e142118f149e2f0a4c0e5822e9e2b0b5c0d582289e270c4c41f4f118cda2262787c185024a05aa786c041031a17e40854f0b97962ef42d78c2b0b862c140208da89dfb3bf436a4ef79dee3c2677c8bca94531f7c504ca2914113c1e2d785bd0b822f045d388b71e0b1ccc42b4ef9904a2f0a77bc33f1a963be406c8bbd0b863bda781c3a5075202d2780c16711293bfe6b28b049dfb206c2cc4efb917215344084ef9867e2f0c4198b431aca3bde7688b049deb1e5c4094ef38fc23bc64358eef9a1228aa776c38306f6051463e4d5d86160c4c5a183a508511e5e3c78d5c8f2b1e5402e87969357291c4d54eeb83c60c02774c1e31b893b9e15f83d906dd3b9662e88831dc70f445ad4ee183ca0c2273ace751db93b7e52889f70c4e21b409a86869dbb02f42e085989d37206440e8e9b11053b6e324864b00bd3b6628d85949daf107c2098300877f016c02e83be9dab14fc3d186f50ed21f7a769c5b11c293b461f38ecf819a0c0a766cb8507122e72765c5110a9d3b2618a8ec7857e3b161e682f0947328e4410449d893a126c3424c9d8d563272761c3f311293b0615c82b716b13afe1f8867311293af60b285ac91ef291c47b4ebb888e13b2711c8211c46165275cc5b510793ade44c889107ca230a48ac06b018223f451289149d6b0ae416b4eb381ba383a758c8591c053abe42c88689d5b18744a64eab90d23aa66a6856c93ab29144ea45938b2612ca48dca4512353a6e74d8a609d3b0adc6e8830d1d393a9e52889b7948a26da752c5db18b13a8e6c186a69d43172c4204e9f8d561ebc71b4e9d94a225cc1794979934225e274dca0f0da93a6600c808d1c153a5e42f88829d2b1f144484e938b9e20f2748c7a10ec13a3e1ab84289d1b165436a8e8b941e278a719c5b91c653a2671788809d0f07843744e8594c21f94741ca31145d3a0637f8e7f8b9620f2670c8ad0d4d27664ec8ce105b139f61e888829cf71e9c23e8e799ada220273bc0bd062e386c1e98e759c4e0bca739c7231025327e1798c9f05e123ee47d806a9ce31e844074e6f879610a2736cd410d0d27ee4fe89fa9cd7216c3b488689cd300640938e0a994f329c3a74e6790ba0e3c436494d90ba2532732c5bf1b19398e4ee89f29cc3170c4204e5f9962292a72eca571cb733c416b4e598fbe395e52c8a2994b628a272ac7cb0ebd394e6bd886c9ca321a4727cd7b110139363438e4b90da392668489f49c8f1e8c722c6ab0da9390e2e88e418dfe20f271fc2b705ad353e2ea8d4e9c23217c7084cb7996e01aa71ec5c7188138ee0d58e39813a0b6a71bc1d30dad38d62e28e338a7e1a1246cc1d310421b5c46c8a389c630bc452f8973948a25ca717ca5f141b29145064e2d81a20d040854e2b81a2042a714c5cf1a9d389e4f289fd12ed389605b808e9c47277c5278a389c4316cc7074d699ad2383a70fc3311c3b1c144214e1b817a165a709ce1305b1386614e87e09c2f1e844064e158aaa15b2709c9dd12c538463d288809c1f15542b74e0d83ca1bb2705c4ed0c353826532899f88122386470899e9c0f13b430c4e058f5e1b52701c6571101380615f82f29bff14fc3f34dfd88fa1b626fdc6f1107937e63d786d69bef0cdc2194df58ab6231a6f9c0bd1be30f341794def8aae15646334ded85e232fe65f89728943166425080ea919329244644c7598ea01aa6f5c2b705e513d63aa874f09ea13826f4c85f0f5e36026f3c09905b1344e04e8d129bcb0e1c2044de3864a0ae41c382d69bc31c7c37348eb91d601526efc313108137762aa8ddb813a15ba6ecc3cb06f531b6239844d09a9231e4638c6c9baf16bc41e4dd588fa16526e9ca5519ca15ba6e8c39910d9373e04e82d89b9b01ac3de88ff13de289a6e5c085022126f652389bc8787) (ReplayFast.packedGroup 6 0x2d7c15b83a715120ea402f83851dea23e47128f190de22f0c4128465179625b41898bcf143e12343e48f6f0f06151c36289670356396a50fc4650dda084c1058f0a923b28c450f488b9786222c77a891d0eb20e9c54483a900be0e945a18f190de23bdc6ae841d16be2f2c1898f15091a3dbc794854702ce1a943198bbe9e2b1194376820d042e3c2e362851109a935764458431030a3572780c48d0bc213426aec88b08623bd448e8759074a2d0c77b8b5f17960c4c7b7848d1e6605642d6496d8eb20e945a18ef716be2f2c189888b1e023afc78547599e321bc447c8ef5111625b43ac8f8f1129323624685ac92db222c7924759855a2f0c544875891173bd447c8f190de23bdc5af8a891e460e941d583a9084a0e9c2118b4300be3be45e58d5d178611944b6888b0fea1fac3628f6f091a1bb410784d492db3c8c1d48a89074e017c78c8e2511f23bd41c2841f08460eac5e68ef91dee2d7c5e584251aba2f0c23283a516860adc37888ab0a8e2f3c4b389a112da3c543728d8309a1259e42c8a5714ca21b442088810c3a16bc32986a091172f245e582b7179a107c1c288bb0f8a222c5e3885b0ed221ac5288a4512ce3c5442086e519191d6678f837d06f61f243ac824d0d8a11847b44f2997963c2e78588409e470df40928bbe9e3f06dc1058f390dd93c0e020810c9deb3c643788a891e063c7c1d483a700be3be45e58c37055a152477a8bc29e3f3c0c78c8f1f179630dc1568f249e3f0d647ca842a9e073bdc5af88f91c4a3c643788a891df22f2c61b88a9115e22e43f58bc3179e2f345e08f3b10b23c0c1c283a507520e9c5a1805f056e119436281ab05ae25b44d08a5714ca21b4420867711013c0e78c8ef9179630dc45c8bc3055a3bdc5af8f3b17823e5c78f4e27837a08c247ccf190de22a2447c8e27174e3be45e586ff17922f0c156880b10221e5c1d4842f03163b2a713c8f91e321bc477b8b5f15123ca41d28b431ebe0ab420d8f7f11262f3c7138bcb062635145de8f6f1e0639845824e279e46215c7a68bbd0b5e17dc58286e90dce2f040e584731c4d3d7e79483a516863bdc5af83a715120ea402f88f91e321bc47af8f7f123a2f2c1898bc31a8a3dbc23286e90dce0784245801d030a04842188383041a09443c186c49edf31145e5491d86b23c8c48e4f299e321bc45448f29055a3dbc7bf4f2991f23c643788a8908560d645e58f6f08560c2c21786f1186e3bec4058bc31e522f0247ccf1911f20ab45e48f9b15123c643788f9911f2108c7b74f9991f23e561568f7f9e323dae61b8f0891f33c6477b8b5f1df22f2c47c8ba70dfe2f245e188b9178217447cf4f3b86263d7252cc12506f923e677b8b5f1df22f2c7128f190de22a2479d8f6b074a0eac1d4841f084a0e9c5a18d5d00be3dfc47c8a589a0729144b348f9979622e42a4880d0a2a21042d788f9185529665e58f7f179e2f3442c82b7070a1bc45448bc91176151c5e184651a062f1c3b4886b14a2292c5228a5b12ce296416b8841110206ac2d786530d8a145c3504d0388ca151c1c28c7d0f060de436286e9041e340c26d80b90d1e05aa7bfc6f1151230dc2a48bc30f2e20327b5cf6b1e322a243788f6e9ed73be45e58f19186e22e47cc8bc09e532a243cb81871f29286e5278a1a9c4b3c643788a890f423ca471282ad054e2f2477c8bcb186e1bfc4498ba717862f3c3d28bc71ed60ea402f84650f061b1410586e8828305042164e278cae389a712cf290f423c643788a891efe0ea41d3805f1ebe2f247128f9b974e3c7637f8f089c4b3c6479487a10de23dfc1d48a89074e017c7af8bc90fa20e945a183ab179a3bdc5af82b7070a38945e58313178611944498bcf10b21e944358bc714a21e0c52286c512ce3c72712c3591c4a24765de88251e9a24727bfcf251e533c643788ef716be2a247948bc9055a22a445a88b9179e2f2c5e08f9b075210941d38d5d00be3dfc5d38f9d8ba221027bfcbcb0f422a242a4880d1f1614545e388410f5e16bc6158bc511f3123426848ed90b23e043da806b11f229244768f9d1efd3e7e4198ddf16853e763b7876d00a93e6e7948bc911722f0445a8bcb055a3e6678f830b1f2f0d5c7cacb051f2317544204f298f423c643788a891e52108c7c88bcf0f4e1e945e28bc71df22f2c37f8f6b174d3e4e230844a9edf1ba43738f431e713dae1bd824d0dce3ce62458f6a9e533c643e887a10de23bdc5af8a891e720e141d283ab075210941d38b43179a017c15b8f3b179e1e9442c8bc710d6294452289671e121bfc6ae82d7174e2f0c0d587831e513cee79d88989e731e8478c86f11f222f3c7c98f6f116e2ef45e58f3906ae0d2c5828b430b86359279ccf190f423e445e78f93116e2f2c5e186ff174e1bc47b7842910663ce40c68b431e163bfa7c9cf910f9e3be47b688ba9f2322647c7c16306f93e362a586a49f171df43bf805e9f13092c1bd4f878bae20f247bc8f700d53e1633188949f0711f477e4e4588fa391222dc4b3096a10dc22d4f818c4e0e844364f7f90d621a41d0839f0c4a01527bec291051e0bc27bdc5d71ac93de604c83a105b13dde1ee8c749eeb04ec16c48d191a201aa7b9cb431ee320cc5e14f6f95121e843d38bc50dce1ba424781e1003a19a40c2812101aa05aa7b6c82b17853dae7b4837c91e7))) (q (q (ReplayFast.packedGroup 6 0x40be7e4883ea05b2bbc5658c74a0571c145d750298bbe409e06885a6a04b05dc346502383a2073462b5021907a2fb229cc5390d09407e6f181f9080d407675281671969406e1948840a0330a742035017865220fa80ac3412027034418150118716403e0d782d6a01b0824103819103b9402e60b853f176540264158bee9fcf16c42aa8a5f14c627546b58fe71389401e3d38d431c6940168028bc10b662eb2802c5b10b722e9a801c8e114c940064b98fc29fff11f47464ffd853a0c842034ffb8e1e1c9c5d84ff98222028c48589249fef0f641794ff58d561ebc4e18ff394ba22027f8c7a110113fbe1ed8c749fdb02e41814feb919224440604cb7806a0f6c4408527196e12127f4c07300de1a2a7f3c9fb0b2a3f743424a45853a29127f2c457001e26a27eec4410a3615bc2b68097093613dc7ee4fe38572270a7f0c8cd12493f7e4308bf09fbb115c4d189ab118e1abc2424fdb87b624527ecc91311f53f5e4e18a5c9fab05dc7e9c8d512613f4601a8521090a003c4d84fcf925a05da7e6c92b02ed3f2e7e5832d064a2c6a7e5cb2106522cfa7e4cfc9063a0ca459d4fc996360c4c58e4fc790c22df27e2cbf117c6195c5e84fc3857e0bc27e0c3cd0712101a29bc53d0a6e31d27dfcfbf163a0cc457e4fbf863e0c7457c4fbd965617445914fbb849a3e2c3b04fb99f161d7a7dbc7170dcd3ed642e885b17093eae42d8be89bf31aac6fc4ee39dc63eaa7d9c3d107b22d6a771c8851f523b8a7d8cfa916da38445b54faf983a308c60a8fad8f461d327d5cb751ae22d627cdcf9b18093ea61ec88849f4f1fc43fd875e9f4b217442c8b8c8ba7174c7d1cfa30ba2175c5854fa3975a175458145d397f62c542e98bb69f43117c2694f4d9ec23d327cfc701180d3e6e3b48c029f332a9c02f4f9797e617545864f619ec22f4c2e18b0a9f2b035c1814f7f90ba2df27b4c2690ec13d862dd85d5160d28de51b85bb147d3d7e7338b4a9e9b2fec5ee85bd16293d2e014802d0b0d3d265a48b450b762d4a79ec75f14921e7a78ccb6f1462069c1804a47834a291a687c701107d2aae5b383491619296e1e68315080d293e274844a94931d7c1378764948f09ac0e04a45857e0f3418a81d305e2290e4b78406945f1a2451787e694832a8c00e4a3f951a007251eca89003928ee540801c94732aac00e4a37952a0072518caa700392896557801c942f2a1400e4a0794ea0072502ca6d0039280e54e801c94032a6400e49ff94e200724feca91003927be1f08d0e932f00ac78c4047804e011a021c027008501160138044807b01b401e403b80da00ea01fc06d007d00f6017803c807700bc01d403f805e00fa02ac99700a9003e4cb800e92c3265c4b04947932e251a035c9ef00d5234e4f788d2922f27bc48b48e993de23a2478ca2511e1235651288d4919f289446749059486241247fca4311fd233652188cc93cb290c50b497f948625fa49dca431275244e52189129217290c48548e79486239a35aca490d6926fe52489be92a729244a94939949224e2484ca49121124ce5238932931f291c4c74951948e254249fca47127d243e523890e938b29144e249c3949e28e20d0ca4f034104fe527813e810f293c0434987949e261a4d0ca5b138523f652d88fc91eb268447a498b9342262a48fc9a1123d14ae4fe852a939f27f44f245039462140a410ca411041273651f8820938b28ec41049c3946e208249aca3d10411ad650086b4926727fc35a4929940e1ad2482ca030d69240e50286b48abf273c2af48ff939a157a295c9c50a55140e4e18502834324d40d048fd9266068209fc929027d021e481808691eb2414043406b91fe01aa478c8fd00d5015647a805491df23bc02a48d591e20152007c8d5001d234e469800e919f233c00748cd919a003a79dc31f1cc1325e0198c969e7331145fd48c580462312693c6ab1a4d3ca61ae8f4c9e4b0d7479e4ed186823b42791c5bb1b39030e01880c2854701c415142a180e20a82152c071054905de037817682f701bc0bd417980de05e2051c021014531764308c5c853f01c414f41b1804606c2062c0310189030601880c083b700cc0ed41d9806607620eec03303b9120e01a8482890f00d42434485806a121222bc02508ad13c601284f088b3009422c454180e6150201ec01f007900ee00f803a8a8b01cc2a2454380e6150a01fc01f007d028601080a09e3f216462d4f1d90b2220a78cc26b1e9137060168dc09b6b00b46da446d805a11b2059c029016502d601480b4995f09646574469805a11a205bc029016d072601581c888df00b4237446b805a11aa238c02d08e1071e01581c6838700ac0e141c5805607120e0c02b03813c560148f4a9d77141c75d43c3805a0f0a785c5e30b49231635686af001e06c44628a47126d3bde0ba832308113bd60a986511cb701741e44e258082042a3acc3e30eb1361e352869f031a18126aecf6d1799287e0c3843292db361c5d3496780821362445c31119211d6678c8759174e222c1568f1d1791222e3ac8ba71dee2d7c77c8bcb17863cec4458357160a23e62eb884091171d6477c8bcb1dee2d7c5e18f3b111610c40c2815d02b206047b08f6e91171d645d38f191dee2d7c5e18ef917961bfc79d8bc911723e745e047598eb2222c21082ad074a2d0c1d58bcd1dee) (ReplayFast.packedGroup 6 0x356c255819b03b9443663988f318aa28843d58774a2170ae480882d92213235403c89270221441e4209105979644064188c068abf399c312838f10d63e041ec855f22022d7c881c83116cd157e52f89891cce18941c7886b1f020f6c15c8677110223b4881837304be23cc46a895904860036004800d0abd440e1ed83d9010a0444492892711ce250c47f88f111aa00346ad81af2022098c0ee896911ba12ae1018201095600f2880c98907a20f6c15c90ff220243e4639825f1b960dca87cca5f13ee24b487c8c54a203194c8148841179543fe52f89f7124e2484478892b0cb243e669c81770d15424e8498bff167243e41878321064e2dcc5d290fd9da22c6287dc925022143e66cb90e5984e430e4128c0aa127421c1b38fa52126430c86c90e4a1ef0ae45288a4b1a0627144c2836f06da067c3a48243009e06bc088809705b943a615c838f21ea348452f8a5d1a0634244c390692022399c1b7862921d2248447550f585720e3c47888f7124e43d4733886b0c5218ac4758ccda022097c6668962a1eb0ae45288a4b1a062614874836ea1cb2cac5fd832921932fec5958561107e210479c86fb0e0a173c5fa8bad1e5e2c2a861c2b9071e18847338a511496340c4c28cd706de0db444188851a8e0a2c329865921da430c2d785c50b92432456c8ab5164e2c8c47889270b4a43a4246830b165e215c3d3872d16654326528838f21ca0c3c19090cb21922d6c878d0ef172543961458d0305723ad480882d921d206b42b18927138a255c3a48242a18718847338a4b19ae221432c8883071e0ae44c2836d05160dbc52a89fb14a2340c4ea8d09120243448618ad9156a23c462a89270222027c16e856f032642a2861c9d521a2221432c865311060a2c6a38d030572430c1878321064e43c456b8ab321c943c687890c916b543ce04f82dca1e3434486290ef15ce43964788c55124e4392877c5eb204d43167688abca187275486888850ca6220c1458d471a060ae475a906920220b6487481ad013a249449390c3218a255c2f582431a02169c83a80d115722332876c6590ca618847338a511a06275415c838f21062b6455a8b3511ee31542e3893712464344088804f013e43ae16e90bb832606c2841c6211cce29446818561071e42ec2d78c2b0b8e17245688af3162a315449190e9061e420a874c2b920d20b64873c097022142ee3108e6714a2340c4ea82b9071e240485d832915a22bcc62a892321a24396088809f21c70b742b790e1835a42a2868c559012e15ba85dc6211cce29444ea890114aa27ec5258cd71a060ae41c78d971d6a41a480882d915a22bcc0d680972175424e1b390871f4a424c86890d8a1bf283c49a50dd8bfa1c6c42b50db8e5a215a86cc82517e5347632d8d1ca1af196c6b68d5aa1a3434486ac825165943461e890d12199434e86490caa1a3434419390cb07b24322868c6211cce294468183d107b20ae41c782d9013a433e86590c9219b20945cc50cb904a2c32864c825218f3b445b350c595862b9c85d50c395ae2acc85d509387a20f6c1ec83cb10ca0d9c8498b2b15b22ad459a8b1d164218842e38e671496295466b89fb108235941858af90a3e195c860d013164d424e1ec856121262d945fd8329108220fc79c85cf0b961bec5858bad212a2fd2849c3d107b60f641e5886506ce18847338a4b14aa335c4fd90bf06160ca41938ad115e62e845b78b152126424428fc68711021a140b6851f085a10c447b827312560f1c0948176a1230f2c84850bf8c42399c52a89fb1496335c5288d0313aa0f441ed83d907960ae41c78eb520d2404466582d9035a025c04e8d9715a22bcc5b78b1521762e8485ec341212542ee22990818cb24202229c8f708a63152843d087216942e65a887a7169942de5a787a516a1026e04d80eea16b42c45aa50b38e2e3512858c82b1695114e4758453119142be12f8372a15b0d0418180b901a22d14855c65720dd421e8438c7ea1432fe43d28bf6a10f419484390a0a153155c2ac88c8a14f23dc62a88fb119a23ac8228452a14b17246b250a3834e093a850cb3721420ca484f50a19b2e427e612909d904a3022680c97114ba0bcc44280b91a01421e8439064a0e70e1c839509b8aaa2f8284ccba5079a2dca84bc9d91c1d421e843906ca12b03446ab5087a10e208c19490889aaf17a46ab50938ac2404c61550918cae404c5ee508f86de42360878616a11720ac57650899056301a229c55708a615b2843c823105642166cb8c069fb30bcc7be8fd90185420e8138b6ea10334e4342507f90562e6283ec7a7173541ee5ce87a5173d41e61ad834315f941de3ef81f90fc541d62ab86b1138941ce04e8ef71a760b62838c2490ec141be2aa8596a0db20ac596506b8aaa2712834c2b9071a419e04f82d8a0cb4154831cbcd20c320c4604505f82ba10ba82ec2d9025a0dba82dc92312a6090c82cc37320af01e408844b5807212d282ac82d1ed9414e0bb8688998b0a2c662504da09a0dba828c7bf0dcd413e3d28c5ca09b262c532504b97ea1e9c5fc5049889a15c2823c82b17c94116311861f18e5410e194901185724042820c3291b2d40fe3d38c5ca07b10ec22b4def835a06bc6f7503b90462fb281cc5570ab2231a81bc61f0a7140d606881069bb717246ed5033865a20fa818c0d11969)) (q (ReplayFast.packedGroup 6 0x3442d385e916821c146c9451f8a0a153a22ccafb0b8e188456d8ab710ca0d9c1e583db08b2292c52a8cd713f620f428f86fb0e0a195c5a68b41212a2d1222cc3db07962bec2e3862115b62adc539886d10d20e441c990ad13ee297c22c50ad8b8e35ac8565137871205d4204512da25a44d68978b52a2673b4c34384ff1fa944c64988176a25f20945a5512d9b2e2d2222cd08111ee116449584fb2049037606e8686a25716ec5f051298c422efa7e6cfe921021a1c47b81331f99449e4188be4a24b2f143d38bc8a12720945f2407f80fe04423a2d0930e8a4482891c65518a944865e7905d9062302a3a2d0930e8a4172886d0d917f5333615c838f1cce21ac2808ccd129204c409d836f05b243ae6818988a1830ae41c78e6710d614041048949026e04ec7bc8d3d01dd252631688d513d108260d7901104c62524104505d978234fe4188bf28e8b424c15c9087071e0d9c7d287451a7e2c9456c8a6f20ba43044428a5f14ba340c68489871cce3e04435836f06da189412f88ef121624ec886832b04be447c05190eaa23f002403c81b105b943068868fc90656430457c505d94de2b6415c838f11fe41744428a5f14ba340c68489871d6a399c1b6825b0326189488ec8ef222724ec0d8505d91fe2ad456c82b9071e196482e8a511496340c4c28cd705b20dbc1b6888300f2331282ece670cee21048864d3f86ce3e9488e8d3f06523c6e41391009a7f447447f8827000d23fe15c838f20b9001e15c838f1a7e3c6c5288a4b1a06261466b8ccb1d6a404416c836f06da351c4418885035a01e41458111124a249c48589570146090c3a489c511fe001c88a8af3222317546b24f1b85720e3c733862511d2444c73391110cee2a946ef8a769a7f0ae41c782e51a7e2944525891b1a06261466b8ccb1d6a404416c836f06da351c4418885035a01e41458111124a249c485891312ae028c06282430e92271447f8007222a01bc0368f1b15e534fe15c838f1cce18944748d3f2227221452f8a5d1a06261c66591129a7f399c1c786530cae19dc33d91111a7e2a2c8148a6aa223399c33b911110822b4288ecef9221d41767c08a511496340c4c2905ca2332b9454382b9071e44644428a5f14ba340c68489872237399c1b78625221544665608ae5150e0ae432b9111222a2ef46848b050bd6340288bcf8111b63de288ac65905720e3c8888a511496340c4c28cd705b20dbc1b6888301263312888c65905720e3c733886b0c4a333463988f318aa2884888888314be297468189872227442c1b751118f6e1eb43ba4ccd85723332887cbcb0652210441f85d50ba230ac37d8b05174e3cbc5e24745a1261d14881510d904e2cd2883ca5513f61a1a29cc6250a71440e59290ff90622cb287cc59b0b2a020c06050c18ca6195c8148b26a0630f6458e83d107963e445908af9068221042dd90c08e8b424c28187449f9f01dc2ae859688b331cc22c8c54890f23c4243890d0012028a7d1c2ab10253dbe3d78c108e8b421c1b38fa521261d2c3a24903835e0b723c4c5330d151d2e19491048e8b140c00144df87b60ae41c7865910fe23ec62a88cd18e6416c26f876d0d621d32281c8271df1116632c90811a7218947ea868a88871d1c121401f8042007c66780ea812b2d7c58290ef1779000e1ec800315e62b74420883f0b7617542e886fb15ce2b5c571909515dd000e1c782b90006294468182d91d6a06b40d59011199629544fd8a4b19ae2614529891d07b60f648839105107e16ec2ea85d108b21bec38080510c4e0254099812d06e6110c5598ab915862afc84a8aca8887174422186891a721e22221c83f0de217542dd85af0ca6196443f806b11f6256446682430d622714221874d0ece140c881874520523e8c7528b0e8e8b30d45ea852f88ce1b12281cb5f1ede409c58244ab81a2042222cc3d9107e16ec2ea85d10df611645608ab315722b0c55f9031159511661c78a511a063ad40d682b905b240446658a5513f6292c66b898514a60f6c22c86250cee442c63988eb11020dcc62a89510f6a090a22cc5d507a20f6c22c8c73125a31540bb86591a721a2222cc5d507a20f6c15c838f08b22204243852f0f6a1a2482d8fce890f23c462a890d20b6028c03e8079138a1d241b944598ba217541ed82b9071e196433e88f111ae315448689a920b6028c3b6800b00fa01e422c89c506e61d2c281400387b60ae41c78e671f0221ac31288e90956340c6658eb520220b640d68c7311e623544d6890d220e19dc34091050baa028c005807d138a000c62a883f0b76174437d8487120623b43a288810a56298a474cae510622bb2255c4ab220e175488244ab91d212ac5828831161923a687c88e91b322a9287ccd9915a123a62c48e670c4a0e3c4358f8111d230ac2dd9100928f3ad48088929835a319a474c65713120f441ed82b921fe43e4639901104be258c1b989dd0222157e2ae807f0b2d12ae2558bbd10622f52255c3d107b20f2c2af84ab157a405455c455f94fe405453b44ab94be26247338625071e21ac7c083db0572157c8838677110223b4255837304be4432255c88107b60f6415c838f221625a44b188dd134244340d78263221e0444004800b2222356c481892911d2251c0ee84aaa22301ac47d890311ce1b4c255510f924a249c473894311e2) (ReplayFast.packedGroup 6 0x404c5c941f7864e373a0eec3d9116a0774329865703f6121c04a823503ee2acc55c90ef158508d656b8add21de2b9a0fbc3d90ca6195c33c82b9071e399c5288d03229a292c4c28a53123a3a0c4ea887f0cb20f6c4308ff711f6248c29381f7012e027c088837309be1dcc14c82350fc642a4466867d138a10ec2b644df8572399c525898510c20e3c04f86591fee248c04b811106e60f6c478893114a2340c8a68a5513f6294c48e83d109be45040cf8563138919e65b68b1321de2f6a0fbd14d05ba07f40fb81ad215215bc33e87e522e5149e15c838f229a218465982d9202241a40d6809709bd121e310809483f70e3c15c832700da07ec5608621013a399c102c8db05b101b65728621013a172403641fb90c20ae41939117071e07ec7338a5114a6292c681891d130a453465982d9202243b20fdc86105720c9c88b887f0cb218943108679150e443c5e441dd87b245ac83c848722e245b452a89fb21c221845258cd7110226145288d6b1a06252c1e883db07b20e3c15c81fb009e014c0d7874b0a4e3f3448480970b62171481e8ff711ae23ec8ad89231396239c4a18689022200f42a183730f4e0a643eb823503ba081281ec7ab0f722db45898bb517b64254607490987a20f6c1ec83cb16be2f2458287ab0f4e3fdc46b915b121226c43449013014614fc5de855d22bd149e1ed83d9079618845af8bc9160a1eac3d38ff711ae24244d8901301462ef42ae915f0b723f3a0fdd16d14aa27ec87088611496335c44082b9071e2944681914d136e27548b78ef920a6014404f82dd03fa07ec0d68527207a45d47fb503d93aa269485489c5207a15ca293c8610b8a149c2b790a91fed414e430888105720e3c681914d07a20f6c8ba905322e545be313916e890f45b452a89fb21c2292c66b8a511a0626146599011035a121c8b8c82515914386572862121c1121e1c782b91a060b648b8886111020ae41c78d03229a0f6c243809722ea45de7fb905b20ea23228bac7ab22e72094602448787b621842435171813e3be2243cbc90f56121a8b7c6250c423fbc3d58bc8a2db399c3108ef8a2d70f6c1c7886105720c9c88b916b14a2292c681898519ae32cc16c9011110206b404e8ae515822f2470887ab20b63fda8b5c86105720c9c88b83db071e399c43586250c422a1c5728ac117921da43b98fef11e61eac4ac888114be29746818987217f32cc88590bea2d3156c2ca5167801201e43a58242a2c707dc3f2515185321dcc3f0514d8042008c16e5143a0522b9a887cff71fde40c414c877312d23a0c3f150ed812606b426f50e180e601bc3444cb790c222147d48cb71fb61672864ce671c921a1229bc0730a6d42fe1b981ad048542f61919150a177000c848c8232139420e2aa8594a0a7315447890451262414a820c5e718b140c61938de7202231ca800c3d11ffb0e1c7fe4f6d87a22212481c82700051d2e15c838b1205001e8ae8612800711647b68865117e0fdc8008b3500060c2c193830f16de001c5e58bfb0c42399c52a89fb1496335c4c28a511a0627541c7886105721d2c442888306de0db469086530516420a3a5cb1515e62b445528bfb10c20ae41e583db212242f47e6908105ba15bc8708ff6800f40047b68b35000615843a5400397f62cd41c788610572001c0018bcb0c42399c525898519ae0dbc1b6888321762212003cbfb000e2cd2800d00116560ca469f90c91781400622c8f6d10ca22fc1fb838f10c20ae4800832906562b6455a8af920822c9431085c71cce29445258a551a06261466b89fb20624534441836f06da42ee14590eca083400419490fea063218444283db057242043438fcd1fee23dc16e8939125605dc027812b21760dca800cf6d071e21846cb900114be29746818d091966210441f886b03561bc43b39041164a3ef42978b2ca0033db48208d97164a21848188d471106221459386531082444441f85af1f7a19dc57c90271d4a399c58e8b2f14a21b3c80050419b2e4104887400390c242fc00150419eda001e2b08861000623fc2b088610006001a7b6cc7f22c6450c7b68b3720822f327b6d06d2036171c7b65165870e3bda80fc387203d458e4169060a2c316e429f8e33026e1a2a3b5c53b0ed61f7a8afc0a3001601dc242859ca2bb058c30c50538a6e414a8adc177028723c4498408b8286022c0595159930e266a062c90f01893dd615c8f74a2af1c446a24cc585720b641b7836d012e33127bac38d1ee945361ec914d163945562808c72a2a7406c5e54de785720e346f35151857241ca036c07300de01b434680ef123627da8a7cfcb1081453632b8b2707960f4480a8b20a297343c5e4514986e6451e1198760a28b16bc2e3913f1855450e8448c24a17b171c5d090bd1629450629b9024a27f169c0688b14a10f0e44435825f06d93fde1ed8c549fa71a1c342817709f63f4a293cd390a4e12ca3a2c2bf1fed11663a2908706ce3e945ab8459227b44b45a1513b910a0f6c43688690d0a42041c884fb18e90dc61b68371058e044289ccfc9108144ce8098f48a25b20c45a550ad8df620fa22cd135225a0c2c5a4862115b629cc58d8fcb1f920cb42e3833115f611648568a5f14ba298c4ea8d0913f620f443688690df61c141c88393169a2d0484a8b450cae44ca856cafb1692351c4428b450ca6)))) (q (q (q (ReplayFast.packedGroup 6 0x32de80d8c1e8883445c1c78861057211648d48441110a297c52e8d031ad634244c3914d1cce21ac1c8836d06de18743b387710ed208cc0878131234e0ca45798c07183223ac418876112422f2c5f6807f0c2e19845ee8555138a46942ce4441871e218415c83cb07b246b41858329064e2a945688af316de2c54181818d017203445ee9101179608d42aa8cb714be29746b589c51a1241bc2ce8e6710d60e443a58441090218ac31485690ed223ac16e81ad126546b61ec838f0572452416c80911a1e301c5b78831179619e40fb8bdd162a46ae0c69034a3530e3c43082b9183e0ca46028831179246a44428a5f14ba340c68482d9203615a473351a987960f645b6901b0b6a173c5ed90151625469e09882b9071e45346878af32215467e3b8919ea01b250c017900ca34b11040cf89330d8e1f2a88cc555012e15a488c4cb78aaa218415c88811c221e9c3d586b50122025c0868fdb008e12643a58a511ad627142ce8441196d1d2e4308e670722468235acff7071e218415c874b05ba06b48d08e6714a227544e2857308761ad28d0c62b0c523fba33cc3db20220ae4665838f10c219e452e8d09130e343c733886b15e62f2c3158629233f1da42934679a342467c33c51a19a1e2b4233cc86111021eac70883db196606b480882b9071e0b646658ff72342277c6878bcb20d219e482d8e672347262c52b51a185720e3c16c8d09130e399c7ba905aa2930e3c43082b912c633c44c28cd714ae22144408e111cce21ac1c88d0f0f421eac60c87670ee22a945688af31fde04c48a4519f9a1e2bca81ac3412069273667289cca33b06343514dcf8646373a80cc3d12031466e25d844508d53a164308c551fee3a128ccc4490921379e1908de6a22f424488b51978dfe369288bd11720db41b459b436986d2220a8cac86107b6464e3d68882a3232c148c7c18d068210b28c6c9bb12d5462e496817aa31311542565187865245e28c2c18d0bca38b280fd175203e307c6f38ba0a03f45d4687917510c22e7c1e89033110a297c5328d03203d460e4168bc2a3031aac4e15117a2be445c8769088a1e70ae41c690f2a2bf457c610517f8b9e21028bed02716b545ee2f29026a2f31c1441f50038b7e43e26f3c86107a2406480188848b27149425940ed9bce00e480888610cb645e444187ad11e23154498903102f614ec2c980eca2f321fc7f7853b0fbe13fc25a517586520c845d0516fa04e2e4a80cc387203145b62da88311791457e4158c04a03f238480f5141813a15c2899c5e118b1407e60f901f173d445e6128c2121db0ca468750798daa206c2ca445988b241e48974e858f5a0a5c7424fd38c4e0e4c436439187223d163b9886a9d6735ac4ea8eb320dd037652f8a6313aa35ac4fd8e0f01ba41ba22cd11710ca41e45ab8b49163611645a988bf11763d143298657168a3f4c8a08b409fa72d4c5a490ed16361bec8af8b4d1f923a9488a4f459e8a21844428a5d14c634244fd8fd2a1db2d4c58d883f107a0c2c7e4833121d93f4e1fb8b5315b629cc5a48b1b225a2d0c31085c71b2e21b4434833107220e4c7e94f4596a62d2458d83cb07b22cec7a286530cae2d148af9132a2d70994435515f96361bc438286fb16822d342468dbd1c1a16b406b8a069e8b2d4c5a48b1b1e8a45062e88d909e8b0f6459d83cb16362d047a2913396a620fc41e830b066244cc57d4f4587962d4c4308b4922821e843fb8881225a29745318b431a1227ec31085c71b2e21b4343830b070a3d128a0c3d916762c6c5a986fb169a1bc41e58a751a8a1ba47db8f4903ca122c00e80d3223736841815117a0f22d5441191169d0b3a1444151198182165a88bd07916a62d245aa882d16862c6c22c91171f9622bc5a887011b25445e83c8b5316922d5441691159b2e2d0a887c5e9204d441e0e98fc2a1ef1abc0e686d6a1e3111c283846aa1db2bec1f39132a0f3000c83c50e19c921a2283ccc0b167241e485fc825184d42ee8838e66a0f32ffc1948d972241414e23e84aca07b14f427f87de9f9b1ac4466490988ea45a2481c283040d050e0a181788887067c22148ff9a060b6246dcd09130e399c435908706de1dc409889488ed7027c22a8fee80db0f6c47b89c70c5218ac7f791510ee60a6438185410fc5000e03690d9000519e615c838f03ee0f64314862b1fde1d2c2b480971fb641ba293c8f312b20e3c15c90be846b0e3c430896319e2335c52b88811cce21ac3d586290c561dcc7f741fb8ee21f7a0eec3db10c23fdc7f7876b20b501b6001806d21a90256684897080db42ec001845912060774430838f057201b40fd86530cb2195c04a86211cce29445258d0912e6335c441852709be2b5c57382350bd60c3c6804527806200cc5598ac305f243bc55c44df8572292c4c2836d05160dbc5288d03229a01ac4788c5512b2249c87b8559215204440d690f2812b01b40fd86570ca6218404a830f11fe44620fdc861110a2974684916c80db21841c782b903f62214036862103ee121e46d8e6680db0c9c03688610572445c5438ac1222907ee193806d0572445c1c78a5f14ba340c6848987229a446a0eec38f10c20ae41e583db07a207745c88fb314fe2b8455e86211cce29445258a5513aa340c66b89fb03ee2c040fd90811fee438c7e686530cae43c20fdc3490b62) (ReplayFast.packedGroup 6 0x36dc5838703007207dc8c684b281db0ae41c7867910c22c145608bbd174e1c0c01c90c114a2294c525891b1a0626dc7418cd701d91f560ee91730a0619d448287d514a2294c7418a4b130a335c8b8844103fe1dcc3b882b9071e340c8a6832710fe194c4f0865b123e3e624f0c3d907a2432c869916f1f6507fe43f886103fe34e448fc3db11ae27c447d82b9071e340c8a6887f00da3fdc4ea88610cba15544e289e109ee247c2b990750d66025c46649e187b623dc4e382b9071e453403685410e06454489f491f80a640c2482c87f07b60e3c43082b9197645c422087d514a2294c5258d031d06261466b906919660b6480881ad012e24148cf9076920b0f6c4308d3922ed1f563298e670c3a1f541e890cc8fab22dc0c286a28ed7025c4a346b590c2262452f89e08cf301bc56b8ae51a7a2b8a293c91f13cd07761c78861057219d48b981dd110a297c52e89d51a0628346848987229a399c435839106da0dbc3b887690262110446a88f318e623ac4938959139245c42938679033e090c81c87ad050e2714088800b012e24cc37b86db1d0a150424d84a30ae1067e68181ad033e0b742b289c48cf301a48b381108a4f04c4220844f8cea25220eed1731bce0f640ee8327219d07761ed838f10c20ae48b8844103ba29445258d03130a335c65982d92022220470881ad0f5631544a9824306e604b482d4441904a2bb20eec861071e21ac3b487711cce0e4465d917107b607747f787ab1102297c52e8d03130e149a0eec3db07b2218415c8f75026225a44b188dd130a335c1b988810f4e1eac3ea87d103ba090c4ac8955201a01aa0eec1ad032e080a0c7d117071e218422c84410d6a43b45528ad115e6063c2d781dd089e0c9c58a85f90bca17c45db8bdd1796196c11cc2391496137c67542398aaa0e3c43082b91cce21ac1c8862b0c521da446a88ef18e6249c62a919514be29746b589c5130e0db41b78239022201fc005859908fa2412227d0ed03ba2bcc5688aa5071e218415c867914a2292c6818cd7191232cc16c91951a422f2c0d6844f18a919e68768ccd03bb16bc5798ad1154a19d443f81dd064e2c542fc85e50be22edc5ee8bcb0e06196c3a58a5114a62754741915100da38543b58e0e83fb027c7f741dd90fe2bcc5688aa5071e0ae40fe8a5114a6292c6818e83130a32cc16c9011035a19e45e581f720d22c542fc85e5176e2f74381865b03b919e62ec86790cb62f720fec3d10b5e2bcc5688aa5071e218415c86751cce21ac1c8877103fa1d2c315865b11aa2f7449885e10bca05ec5db8b151a7b02740fb8d3d1b6107f62d78af3154a19d45e585ed0be22edc58a8703007243020c7c18f203e1ad4876830f16de0c9c58a8af315a2194c1c7886105722fb48138bdd0cb607f4525898519ae0dbc441810f09be33cc5e541fda2ea0c9c58a818d15e62b44552838f10c20ae4733886b072218743b886a10a5a441431588d518e6249c62a8e85232a07f452f8a5d1a06261c16e90e706dd407e0c786b521da301c35a90ed15e62b44552901f14963224753501f8d6a43b4666caf315a22a941c788610cea399c4358ccd0ee218ac644896319bb0e3c43082b921d2442c82691949913218466b91951a4243d20c7c6b521da063c1938b1519ba294468186b521da0c9c58a8cdd149626145298e8314a20f445d0818d07b22dbc43f8af315a22a94329838f10c20ae48138bdd0cb6407c8828555134232240ff87710ee63e667f790f303fa458a644c55515a22bcc7fb8bed13aa0f6c5528861057219d429686a10c6e18cc7cc8257227e13dc818857320ea1acc644513f87b623dc4e38ff705723fbc2a0809f0b66438a818c9230572014427b8573012e416c088819f06e507fe3ef81ff0fc5407e5798ad1154a19d403691049d4f20c45e54cdd90c2399c1c883d916de2bcc5688aa50ca644148d0865b204e2f720c7c6b521da0e3c43082b9180e33744b18cf1130a295c733886b07221dc43b48bed0c3a0f645b783db15e62b445538aa50ca62184882862b234223ac32d895117ba34d42d286130c2e035c224810f003a0dcc0c7824299bb43b41c78675196606b466e8a4b130a0ae416c809120220f445d083d916de0f6c5798ad1154a21844188bcb03ee41a404b8b15031a40d45ee865b0aaa3fdc4d0905b0d62232266ed01107b22dbc5798ad1154a194c1c788610572399c4358f750ee223547f789e90cb618b45ee81f7227d1ad660f86b5196f16bc80d49e186da1d0c44146b5983e0ca46028653203620fc38286fb176a303c8b68c5917b512d64188c048883445c1c788610572116480f84410b5e32dc8768aa515e612d44428a5f14ba340c6b58d09130e399c435839106de1dc409888eb1242469c1938b150bca17c45ee8bcb00fe41ba25ad0ed15e62b4455285af096a0c9c58a85f90bca17c45db8bdd1796155435a8a5f14ba35ac684859508f21d2a35ac2350aaa0f6443088811c221e9c3d586b50e96025c5288fdb13c112d687685af071e218415c914919660b640d684b50bda17642f88bb717ba2c5438180390cf21eac29a847911023374259467987b62bcc56888611fee113e22788fa896b0e3c15c8bcb0cf207dc5ee85e51629113e5798ad1154a16bc1c785ed0be22edc58a8703012640c446687710a76113c4358ea70969)) (q (ReplayFast.packedGroup 6 0x379c0c6918f085a29e45b48b6119d603dc6ab4e7988b201b445c854d1cce1874354818d1bcf29b40218cea9b6f03140ff838f07a201b415c845901b6137c04e81f7154e2e844b58cf1008622e46978a571cce18745f68ceb176e17346d8816d0cca1a8a685c4690d89031622c80c51a1636dc58685f1178536de2d783271a7b21046034d0b8b5e20c48a94cdd8f7e1ba2062c3d1018a2e444188b98818b07fc1e883d9079601b422c88b9018a247c65dc0db064e010c66e854d1975031645c83d9079620c45448b5f018a463c021893319d722e4430854d0e46136c35f84651012204c3d082ab00be062c35486a70c3a194c7278e6699bb301c666d179175d33265288e6699770c9c603883f10821bc437d85c309b230042468bd499132dbc8c78b1484132d748c78b02818b46445af401fa0362bcc193896b1a5e007c01c85011b62031409b817b182224b437e820918e5031601c896b1a5e0c9c80d8db101d62dbc0b680b9085e3b8415581c0810700e41938db101d604dc0bd8083018a24aa548c5d70b822f72499c327179623e45d341ffa12224cc0ff48db8c6a236a499c5af1266406c6124933996e422246dca911db507fe1e883cb00da218415c845920ca236c5538c25174222b40ff838519d219242a587910d3e1aa43298421031a203c58a87a11a1607da0ffcaa703fe18d45f648db87a20f641e5836711b6137c4998b7117462c5c45c8a6f831a0d042188273078e054c0a786a9021a1534023493389be0f441ec882b115a2e6454c8b0d077624cc0c68edb13c3152c354493399d2009c0148a7914da06341a0810c91b70f441ec83cb09be236c456882b123f2e645b3918f161907fe45688791a66062c0ff4905855610ba46dcb7117462c5c45c918e8fab0aac40742358a9a33220ffc42f10021aa2036c459222e0014599806d046a08e42d78d6510822be47e581ff1f9108d611a8239a1aa2cd211ad103156a2b641c78861057208d411c8a511496340c4c28cd706da0dbc8ca88831a421e9462a892312a617bc16e90f321cd08e63298ab514de2b641c788610572399c1c886290c5623544798c73124e24f411c8d030faa3f241958af9204e2c9c32d8c55232a29744c3836f223e04423eac2d90ad2210211cc86114be46546908c54846b440c5378ad9071e218415c888514be29746818d6b1a12261c733839106da0dbc314862b165223544798927127a01fc11a8fc906562be411c874b8b6a41ba2f7c19304b6090a11ac2d70326096c0d8406da1aa01b20cfc7ab08f239e2036c3d116420f6458e8b33166a01b411a887f0ca60f4459083d9163a0f6c5998ab514de2b6443082b90cea17bc1958af9204e2c9c32d88d7136243fc59285b50aaa1d2c52889d51ad627140cf883d09321bcc3ea90d11c2a3f6c21d84850b311f563a58a4b130a294c7418a511a060f6c46b89cb1fee248c1c78861057218a431591a10a821dcc3f1826104b219e616e90e706e517be32983d9163a0e3c15c91030bde294468182d9108202742da8af9204e2c9a2f7c65307b22c7455a8a6f15b21d2c32d8b27204e2be426fc5cf1ac901b659a83d116420f6458e8b3300da08d62d7884106562be40ffc5f9033d01b659a83d116420f6458e8b3310c201b41958af9220607fc5288a4b1ad6335c0cf88810f421e9c5978b2d0e22455c3738b2708e616d484141ff956a2b64537823515f20f6458e838f10c20ae473383910e9618a431587ab165231cc4798881122224f452f81ff04732c9c330902683ff35ac2aa9119138a0b740eec1950361067e0238b23230a1bfc6d28b26831f20c4592406d87a22c841ec8b1d156a29bc56c838f057243fc592823505b2024404e8af9031a40d459380678b6a2102002d11708b219d40c7883903ba45cc03680670bf617bc2f185f7197a0ae41c785af0cf22184002832715662c145838b03120a08e2076cceb1495001615c838f0b5e19e443080ed120a00145288a4b1a06335c0fb88831566137a002c38f0572399c00286290c56258c0fb8ab319b903b615c838f0cf203b40ff87d480cf32ec2208503071e21848b880671496335c4418d2109bd019e0338321061e45c419385030ca60e3c43082b90cea399c43583910c5218ac3b488d500aa31cc47589271396236c32d855518aa1eb414b919514be29745308a0d138a261c741836d06de067c1438111001624cc37b87e50db611f42a048dba196434c8be8b9283ff0e3c43082b911b5019e220850319760e3c43082b900ce07fc2818cbb000a258c48f40059cce18ac43083910c5223cc4ac838f10d61da415c898519ae32241b69195000a090a48fc5031cce18ac4308391197618a446a89ed071e019c15c867505b215942b4910b19ba19741b78035006226246b5859880cf2184033806921d11f564cd901883ff29445258d03130a335c659901106da465444181ad0f4a090c4ac917100d501b68b981dd071e0ae433a887f0faa16bc2fd85ef0bc617dc33c891f064e2c145598a6b160624143a58ff70e0629445298a4b13aa340c741898519ae01b48a881ff21c61dc40fe491f85720e3c2d7867907a220e465e80ed120a247c4b58cf11a5e295c3a58031005e2acc04e80ea923f0f6c1c782b903ee41a465982d920222acc0d6809723421d2c6a68452920b16bc32d85250a3a) (ReplayFast.packedGroup 6 0x3d2e3d28e969a5f00540098011146234bc54485b51bbb29e453a8a81061a2102317c8d513d218ba697c9fd14da005400980110be2447c7a54ce5a2a622124fec0110026005453a8a81237628c44fe8e29151127f66728a95002a004c00891bb146200b401489fd0c62161c2d78d6499cb0054009801123764444518496b8732027431085c905b225ac6818ce514a215bc40b8dd0894315542db809d1fe20b644b1896b13ba34bc25049d9813a16dc4ec8ddca1b7178c2d34a75953229d48d34f13916a436a551c20510d529d653a898c953b079c3774a7594f200b4013801500260044015831314ea27fc54c8f130de21c0438286fb0d8a2a8c50b8a9d238a1fb46c184daa38b004c8e1c1e70dd13c4e7898a788ad715ac25651bf8c3a21b2885c7b511ed3d161cf8f449b133124501423586ae08d2542c02d004e15342f084da94eb29e40168027002a004c008802b150a0ab46c48a9514ea285c398854d04563bec26a86e503d936265428015002600446ef85d10baa285c5368731237d2a16189801500260044520910b1b122a12885c015002600445208a99005a009c39588311082312454485af0b6a442a53ac313002a004c0088ea114e9470639286c49b3f22bc6cf51bf86ae43fa8dec62910d146ee4128a98846b00a40138234a3730a1c47b51b7887213828d7c3131b2d3b7676e897694eb46bc51e498d94ea20cc54c43a391aa26341d151b1824a46c430d51b58ce2184a8d9c1250c2d46c63ae8382a35f20c454c51918dee4642502c5cf140946b6415879aa3530eac1bd51a7904a2a9a8d2c7df107a128c36a51a187ca22528cfc3a506f546463d186ab11b13d467a887e4a31f16d4707518d881a04d4203517d89ee13e470a5177a2de102409b81331c1d45be09e81391c1d45b62f485a6a2cf1eac32c8880833f196c0cf516387ba3df444151539a4223428a6c3d305e139f64308e7ca293172c54251418f7e42ca89fc8411461447e31889fca22f21646e850ff804e00ac87f510b947e135c2468a9ca20705a40b1837ea1ff0ab411850f580ae009c01582b3046143a642c87a71de536c623e80390de202742db855512d2258c4b589b913ba339469784b31baa15bc6d8852d0ca618740b686a510a21a8252dc29d14b53b764e78edca1c711f47234e138aaa16dc04e8e131c3543562db8e769cc715546ea8e631c69434e38d8490a19f0f944528894a183058430d50af9342292a83bc5b10aaa386c6428ddaa0cb057c30b505b86622102826c7850f06017a81ac1d30d5a0bd405f88cca063016c02c879c9d17166474586d8a03f1cb426d501988fe120462b50118aaa16dc8a0500d823e18627f8c5550b6e02744ec85709fb7153426c4f99888a125a76dc54d0d513a162db8ddc9cf30bcc645cc8b12e1379e1be826d070536de1c48a449ac7055c3504ceb850e065c1204cbb903a0b5a644c6170c36054c284805e98df0cf4180491f806a31cc48f4a6f85b2338c2b74933915634b248fc52518a911d6179828d05e908262ad84750b3107fe0f183470459024e04982bd05b103de39580c58082135a041c6ab18dd007e0ff806d08b2007c04180c5196e301a062c36710ca0f0445c83d9079632dc5b780c5162a17e40c68341008e10c413983c7029e033408140c595e62a942d7838f07a2218415c8675064e3a9c04e81f712c625ac678898519ca34bc52b8e6710d618a43158767123e2edc01c8db101d605ec495892d124231cc03f90ae8107020c036845906ce07fc432801f078222e41ec83cb16ce03145378b0c818b020c0368cbb08b1020e036845906ce07fc432801f078222e41ec83cb010603145b78a6f16290316041806d08b20d9c0ff8865003e0f0445c83d9079603141048047230e2d7407b8b0284130ca4036845906ce21941e088b910c215343918e791496335c41f88410df616d4104818d0d521a9c0a98653078e22043c78ff08413010c5878d63160d0316041806d08b20d9c0ff8865003e0f0445c83d9079603140238831041108d60c6810c84130f045af8b0501ef0d040c68431021a09cc0a783c6818b01b422c836710ca0f0445c854d10622d7c5828341031a10c4354827302a60f1a041c06d08b20d9c0ff8865003e0f0445c838f07a20f6c15c867501b6010c06284df013a07dc5538ad115e6258c4b58cf113ba34bc52b8e67010618743158bb717da17346d8816d02f61a8c49586530cc223dc5ee8479210503161b381ff10ca007c1e080c5106224ca062c06d08b2036c02182351512020e0368ceb08b1007e0ff806d08b2031407b808309be007c603408387a20f641e58cb70411007e2d78561071e0f441ec83cb10c20ae433a80db09be02740fb8ba112c625ac67888b919ca34bc52b8e6710d61874314876717da247c3028bb70b1219846d8801f010605b42b8842f0d4a113440286c4923f335c1e88ba111722bcc56885af10c212642a685e10e462f7440485550f4215c44d088810876115c32d89a51fed03de06283d107b20f2c036845901ee32245cc88b9123d322626f8c0681ef03141e883d9079601b422c8db701ee08265d088b9191103de1e883d9079601b422c80f7230e2e3c45c820881ef0f4407b8fb316020ca441f88410df616d45cd9095172503de19481ff07b20f2c0368459117220fc42086fb0b6a))) (q (q (ReplayFast.packedGroup 6 0x4a2e3e286ee8887097c22150f5834a43d2944cb3503c63042943c5c71b394a1640a8880a50706ac22686c4a5031ac44a3527f910a0f2c67f527d87b23f0a93dc6211da549e60e58fc2942f285c2cc5277873238fe1868e3e945314fc37a87a31452438a93ac6571c2149ce068833b060902ce00b80b2a4e317a426d4d7590b235d2937c85d071e2a8a936c09d06220b6252dc38914b549ae32c8d5a989b12446265269871e21aa933c24d0ec149960ef8300a4c7005c05a4e01879a3802930c3510bea02c4781525f8c220df292ec73309b5496e15b82f4a4b30fa4774525780361242445c2b71115495600c80b2a4a7394c44152518c423aba927ce491d5d493632b85550c4216547ad8eae9f33407c7cc84d88f1319643c44029864600a2855c5b12155492e52f8d6b20dd4926118822f0346071a923c449092549166b58a5f1ae9490e1cc82b705b1490642c89d113aa335c5288881107a1f44757523f873a48f6315886ca47718a422a856ca4731dcc14d87e0a46f0c5c04e8399056e322c915523591ae27c432f5233813a0b7a68ec9dd19ae3472918ca5f110148be42e838910d548b628e85290fbd48ae1e98c90a45313a4309403f807e03ba623c713188d489e1938ff0a44b13743095223925605e2910c263080d086618482190605487e0938380939327242a14eab8ed23aaa90eca0f14c23ac27ffc5551ffd486e8e28408a43318847355217824e186290aced50c4228ac6848e6aa42738bc4415211857e437a907c9dd19ae11e43d5920d902e2202905c7671019482626c8f9909b5481e1c48b58a40b0ab440551e78e26479a901cb59171a3a7c5c2520191c2101a8ffd15906d947f61268762a3f70eb41d7805ea3f30a0c8c9439390d221b43b8839311d541e665889dd20f147de1d4811f02a947d633791f38246185a8f8c51702a6017a8f7c54d0bda1a7a4c7c38f073e0f7c4c788eaa3db22bc1568812a3d747ac43686778cee21028f5ca5711c2210433f8408a3d3220c690828518a9479e38c879ea3cb153445c86a8a3c71ba4373848b03ca00728f0c05514461dd28efc2b7061a0bc28eec53d0c3e2a628edc1730c461a1a8b4cb1b169a2cec5a88b3f148a2cf2644c43722d100460088c88a09b00448264fbb80223eea7dcc0111f710076008801c8f2f00443cb4f8b80223e2a699c0111a6533a60088ce899070044641405f8022017a63ec01118f91e1e0088786a3b3054c0a3837ea29317d4082513f84aa09f287ac26b049d362628e8c54955f065c0ed4a998cae1a12546c39910e12a262cc85250b2d2a1619f83e11dd52a0619f830694fb17dc7894a7181b20c0a536c72f10ad121e2438cb28023004454c4a418f7e1d7a51fc7191a9128ee33785a69473072c50bc0b90611281606890270b5a17a42494a038d2a185a02bc03900ad27fe06c8308900f196c6ad42fb830a10c211ac7af1d2d07fe403823081d305d4074405788ee12c2015c16d1e8d00a6310896b103e376a013c89b1129005638e81fe802715542cc4011805200540098011106620945038a31150a2904013802b00ae0c2c192832906560c0c51d8a7114da03440f182351882280a02bc015002600444128a31150a29044188a890052015c2e585cf0b6a285c5368a3f212a362202bc01500260044412913e805b1ab435788cc8057009c00a8013002220945188831151200a4180830b151a00440098015004e00a4180830b061220945188831151203445024027802a004c008882514622a145208833140e45240168a81064a009c68789fe804f015c1598029004e00ac87a82fb045500b6015802d22921b143b383cb002a004c008882b14722a145208833140e00a401383e907c22abc53e8fa5071e01b4435833f149608b466b81e311061e9c5015149802a004c008882514622a144188a891066281c01486f123b228ec1f483e1155e29f4036872b229220f28ecc6f1002a004c0088825146220cc50390ff864a20fa542c831151200540098011104a28c487f8a85151b019c54651d791321fc444a4a85950a43fe00a8013002220945188833140e0c941948a3b21fe29c28eac34123a703446a54a85802a004c008882514622a1442051d181a2179469a51cf87de2262542c831151200540098011104a2a145184a05940a21028e6c29d07323bca8e2cd0913352a5642e886a950b172c2e38a17152a1c8c54251bb90b621b28c0c301061203441b2500f9152403a87fc029067e1c9487f500f87d2224a51bc7a30fc108d62d78015002600445468a370b8608d45364ddd851a377270dc19903220b5a6eec281080d34be03b8c66954f216c8c0498d8b6e386a014c029131929e629f87e494eb0e548074a3d872a0b5c130840691eb025c47a4029802200540098a75147a00a45468d2f152a209c51885bb1bb929d60148a8d1a5e2a542d88ddd23762a9a4fec6211ccd00a64fe8a6d14ea2a0453c830d002a004c00891c50051472e3e088c2805327f453680cf004e00a4082815d0b4d472638c86e8a38f149436a51c58b5e17ac89f4d2f802200540098d2f147e27f453685e50052009c0c180cf020934be8dd8d2ea34f1874351515387320f4c15b830d14be2994681897311c20b5c17881f1223f0e642034929835e24a2833c39720cd11e632d84790b29379618683cd1bc9) (ReplayFast.packedGroup 6 0x1bc442082ff169a30fc37c86fb1a822d0458d86c315f63166197831f167e0f9c59d46c3861617a402086c318622cec503c169204d1b0e90284190d7f059408542ff886a02845a2912f16a620f437888411a8a44f40b486e90dce2d041f3848f1c822cec7e48b5116960c7c0f0816502c22bec503808f014a1e5c17f854f0a1e4b9a21ac0a1168a44bc5a9883d0de221043618435169a44f40b483e71676059418f85a70bca2bea21ad12f16a620f442080a1168a1b0c21a8b510de21be437d8b4b16822c6c2a685e105fe1afc26d804115f60cbc59f82ad1df51b0e8978b530cd21b0c5a686f91682178494946c38cd20c2c8978b5302ca169c2d685e50dca2bec1828437863e2cea21ad12f16a61f3c37f8c3f168204e62f0866918b102868978b5325ee2d5c41e86f110820f2c56d8a730d861e8421b90b116aa216478e8a5f14ba275468480a10e021bfc5a58b1b106240345a188691c1e385443687670ee21dcc048844d027223bc36289a7036e115c0b28161086a1c1e0478a06814344bc5a992f716ae0f2c3d08b4d21622d5478e8a5d1a12297c6b589d510b22b6c5398b510f7e2d3c5a58831201a2d0c4348e0f1c2a21b42aa876f0eda04e4477890b134e2794383849f0b3201dc06f80a08e0f115c383800b0662028221bc6c30f4244bc5a992f716ae20f41e58adb14e61bcc37c8b4b106220ac5a18b550aaa216478e8a5f14ba342450d900d141a2754434856f0ada21b427f8267027223ac477805512a2269c51184570eea1ac483a843708721d5436e836b19d5403630e8b471adf05a496546c3a25e2d4c97b8b57108220f41e593050d861d9c6b78b49249a2d345a5883110561de43cb8b4316aa2d3c2aa8859046a1ebc3558a5f14ba27146848a1b1d5e21ac3a6874f0c3a13741b58b47201a2cf2926c5890de244bc5a981690dce44f41f38fc9055a3bec248844902c24af289ecc31258a3f2a6b7c6c30ece44bc5a992f716ae20f442093050de20f2c32b8d41169a1b9c239913d16aa20b43bd8b43169e155442f8d6ea27b11cc97b8b57249a44f26a0c76725ee2d5c1e58b4b106220ac3bc8b4316aa2d3c31088591afa08d2361d12f16a64bdc5ab883d10824c141e582ff0a5a1b0c5a48657169620c44158b4316aa188442c86851a82351a361c6f10a9a2d0437c8705169a2c6c6a48b3b186222e490242ffa25e2d4c97b8841061620f43788809101a105c59f8c311f960cbc59d82a915f635245a686f916962d044158041117e17e426d84650d86017c116818905fe042a982c30b0de24bdc5ab912f16a62d4461f87010dfe1ba43738b4b16362d040f08831105635242458a0702ca05840ad8b4316aa2cec0478555063e024457d8041021617e45a486570c4249042b752f782d24bda981c93f126d4c0618c8c48a5ff0c6441f52f787e64bda97ecb450b6a44f297bcb3b07d64bda97dc18d0d4d4bde8978b5325ee2d4459f8c311892310c41f8b4b169a16bc37f883116822d0c62c92f980ce2d1297bd12f16a64be43e1888d169a0fac0ad83f3167e2cec61892f71692310c41f85af0df21a9c2a68b40a5ef44bc5a9867525ee210297cd12f16a6224445388a925ee0fcc59d8c3110814bde5a4912f16a616bc2ea8f490b4e033c57d52f58e62204a979c2ab08654bc606a801ca5df16cc52889d51c294bb60b2808ea5d7060c353524f9022202c2968767249e1a127cccf990446010a974c25905414b9e30b8b46a5cb147c40452e394ba3172970c3d9057e0be296fc0c700394b7642588450d3d4b6e0918ee10039394642c8e50a5b30d0c96bc16702d20c0a96ac269055d4b4e119874ea5a339f46bd922ea59f078411652cd81aa048c04752cb82c2185a951c5e725454b262d8924ca58f20a45a552c59a922cea961d22f258335ec7b652bf8e5a15342fb8f130d3e0d6c1ac8043203e13642228db4a25f20a489752bd8c362d1a95dcb3d057e2cea95cc50909d94a8e62c92a2a56f0c346f852b58aaa4ace8578868a2d32cfc59e838922d14ac626892af8892125a951c5a72546059444c52a780b21942951c8250b4e4ab484992a3114a4244414888d019e057c3e386170eba18741c18b4b104a2e047338a5113aa4a9a956c16511294aae59f8b3b15f62cf4954c317079a44da953c82510522fcc5a58b99161a00a42815129a2522f8a952c0cb016a0432951c5a72543057c30d529fa53a186c30981470a1e194294ec5050aa54a6e1e1861b0c26051c2898650a533033c2d34e47a1be391a074c09d064603a294bc14f0791322e6458c90a52b4854601529382ca169a948c04104614a3e020822ea51b03642d3522b96b625ac57e4fdd90363f724c7c399131d007e164801e800b07bc002406d90f601b2001c2c9000545162b09144a2b70c5c9154e13856e384a4c7c3a1131d446604e9118803f07bc00f400590f60012755c85b1d55406601a90189d6716dc759406d859201b2843c85d210d37be0118dee800721ec00151458b9245127fac85f1fe9408e01990229f6321847d84e138622384a82dc06f22b540b654d902c9dcb21847724f6d90c23db24b5c32312d529d61908a749fa721747e9439190ba0e4281bc5c320b53f462e29036887b10f47e84e058d563812934c85d24d1438e37a90e29b1301cc6c44fa990c23ea2773c8611dcd)) (q (ReplayFast.packedGroup 6 0x2f0c5ea93cb0b6a301aa0fc0031701507622c8b80a41b1bc4390872908b22ddc5c68b7b17062e145bf8b8708fa48347024c35986a2edc5ee85b917f5506e66b82349bfb2f8460a8dfd1775358615c8d609413282476a5419969a2d145a790e31681505e6088b3517122e8460c8c2510c60a743d187691de55056084810b029202d2a09c6ab0dad50465e4855517b54d3e1f4934ea81f2dec2aa8b78a81b132c25d85a4a78b4f145e1540b94be2212a04cc0317aa30045d7847d1c09501e6038c35107950167a693caa807216442f8c1aa803301c9ffcfcb107d4ff68178c06a7f7309c895883c9edf3dbc60c53f998061ebc60053f7914e1a7a9facc2b27954fce41e8c10a7e320f461353ef855e22fc40753ed97ea30446c98bc4a7c32ee49f08c20a7d730a45ef865717f94fa69e38bd4a7cf2fd432b8bd6a7cb308c5ed865717f14f8e23e8bd8a7c330a45ef8c1b17fa304c90690e2a7bf308c6078e89182d4f76607847d17694f6e42f8e88a7b3300c3558c00a7af2ffc5e785b117c14f4e9e98be0a7ab216442d8c1ca77f4efc60f53d397fe49ec5e753bf98322f2c9df8bfaa7a32f7432b8bfaa79f4f2c9e6cc2d180d44ae5ff912b184d4f2e41e8c06a7931e9472c53c78cae2fca9e2c62117e54f0e2aa8bd4a7834f049e18b050b7a2f029e1c5b10b6e2c2a9e0cbd3177a172458353bf8c423aaa9dece6516814eee5a48b5316a2390c5a053b9864a42b29dbcc5b10d22e443108b96a76b1aec23753b38a1a11a29d8c05f09ce3ee2383d1fb0e0d4ebe0b2815f07054eb602d805d078d4eae45c92faa753171c2da8bff0cc22f821ebc3d718a94e9e0e887b30dad278645c89e0a74b143428986a89c8f1aac72353a3855a1c6411753a19d7618629cfc80f101209a439282aea73b117426a850508954e6e0da92ce9ae715346b9537583c24dd29ccc6e70dde1c4c0f3539783760b8a9cac7130dd14e4e1e184d4a7230fcc3358898a71f1da48e6538d96561c045fc536d8ce64e341f9936d11321b946a0538d87e60364770937b0b594e2e1c792692713468c1b7538787e634b29c2c0d127070d041835381868a4dfe1f9937d819a0c1a8e4c7c323914dee247801ca6f3173c2e58b0293ff0fcc4ff5377873210229bac7130dd94dce06c83e706114dc61f0837c82df078c19f816ea6df33a443c416fa6263ba204dc16f01354db606b85aca6d720444048275055d4da649d88eea6cf19cc06c86e50b594d963cb880ca6c71f0c4548896a6c313a492652d3a5a60dea900d20114ad4d7e19c8eeaa6bb0a74779535b918622529acc94d06de18748465357845e4d56116827105654d4e2a886a0a6a309c4158534f918622429a6cb57269720cc6054efb8cca3bea6a1cd430d114d262aa8e22a2171edc8855189a2fa4622736c5bb10b218849a4886d00ce195c1fc84031cda351a9a4c62110b2195c5258a5519ae27ec0338d4707fa1a1a981c83f107a3ae46c985af0b962f545f98baf26062cb418e832d16ce3b445cc530380824c0c5cc831916ce060c71553038082033c6d451a7876e0ed402f4d2f8c2e184c08f84e700bd07c61cc8ddd080e0b5c51e81f103b64c0c0d846d390b20f4c36986ad1a5d45561cc8859133a294452f911f08123c7c6e8826323d204dc8aa4f898732267452884091ba205b48d34c9f92e627143568c9e9a77101c69d82d687630ec47c45347a68e2c0418c8afca68f0cbc18f8b5aa68b2c441978b9ca6871aa40ae869ea683218c5be4d2f87320c3415b888314be29745328d0312e6342447082f105e6374462d8a3d05b2386c09d85011a5d4cfe1368252a67b060c1f980cd02d53a263d78e891bf14cee24886eca4c305b493053398dde1ba43888490a66f07940ef873a9007200c351533587520e9c02f43b387660ec402f5333964e0cb45c94dcd910634846e6522184ce4882998cb2d0df630021d1c26707454cbe9968c091046301a996c82b104a3092995d12f26532d4c993c833180d325e2ab8559192d4c961bd837d0496047c02f4e2b868a38aa991c63d0c72017a990c277038d4c7e1a29012a63b308c1e98b9ea6371a8c353850f0aa14c668e2922ea62f1c6c26a84d10bfa010a98ac7870ec14c4e0b28304a62316bc62087cf10722e6c4208325107a30fc987c833185d4c3677787dea617186c984c15f19a54c1e5b48b6516de38f45b64f8f82d23e3a982c019002e11bc02e81c68c8f190c323805ea5fb16e46ea52e78c721862962c3d3110d39de40c88170cae39da95ecbf110b22fba949cc2110b2308a926c24f0ec548365078a611422273c3d385b90cae48346ea513d83a61bf436c4a6d86b222d453644eb889213aa806c6370c2d3bee273805f0c6e046c30b4d458e3a1ba265cc71f1971350606b83088ffb1a8c3fe86a098b31c343744707823e0e02361c24b0ec102868978b53014216bc3618b4b10622d0c2e38b490cd24a4a361d12f16a64bf405044358f5e2d3a17fc731251d02868978b53107a210437880a1168a0bfc5a88c3f0e021bfc58d8b41091a1bb40f18b3b063e2bec0b28d5685ff0bfc0508b45225e2d4c41e884106161bc48978b5302d205940b085a70b5a316457d85e916821be43828b4d16962c6c24786e5060a2cec61882ad045e08a407e81b70e0d0bfe21a8b4901422d148978b53107a) (ReplayFast.packedGroup 6 0x2d546898b16a5cf1ce4a9b90ed08d61cd494d846325ce541ca9e8616aa7f06cc0d4553d8f9654d2973d29b0afe4b9aa9dc86d2a7321745c054fd970e399c5a8540582460072973d0ed08d61ce439a84cb097653dc94d84cd0de2185c2c2815702be4524a02446b8e3e53f4878846b2a32058c97350ed8e7253f4a9c8671106a43b2a9cd5370e721cdca7e94b5106a3cdc876c459292e2c7c59e90ed170d53f66da94fcaa6f541ca99d3a102c652a2a98c6712951513e9348b48a80f513c5e14739a80e1ce2a7ec3c3000d369e5ba83d316b11ce6a8387392a62369c378800709ce0f0c87894fd0996547c41a93eeaa3f06148f253ef88b22e248aecb1f202e2cf2701c38f06e51ce6a8387388fe309243b147398e7253f4398850722ba546239cd5311b4e1bc439c84c7000e0f0c41a858527de1fc4a8f86651c05547e378951f1c054fbe00384e72a6a185c0b38665011e54cc9f755358236048ca99805e9c0711649ff8b8894832e945c98b97285a380a39cd0f114821ce2a99d071003954c6a5a952f8ce2475a95dcec1257554b65ec8bf72a2a351a6d3cda7280f544c9fd882d280d54ae1ec8b5eaa53057c2d453fb8c2620b41e14da7a7f619946d3541f907e20d47e553cf960e16fc5814da7a7f64f3c3788da70e6251d4605866f283d549e0af8618a8eb36d4a03c3c322b9369e37890f108d611b4973815f28ea1c64a038493180e20f46d385d2a8eb1bc441a9474aa4b2fec58a85c9179530c66188c3d167551d6a3a845917122ddc2e88b7eaa472e2c1ec8b70aa432d9c1ec8b80aa3f132c263869eaa3b2e2c6098c1b16e21ebc62e53fba7f65434a54551b8bb234d2a5dcb8107a22e629fdd51925361cc425d84cb279e1bc42d293fb283f507c41a94baaa3343c423585130c25545e5c583d1174554565c283d11739544e31d8db4aa1b18c46da53cfa96a1bc4a8684cb097653dc8eb8663279d544641a9420aa1f2f0c75c8bd4aa1b1bc4878846b08da144c2b086130cc619b461a883d2209542e1e68b98a5574aac5a45509aa121e9c3d28c0caa13303c3d78c16aa0f144c2bf846eaa0b20fca81cb6706262d2aa80c24b0ec553fe5ff8d93179d53f6392873108d553ee5ec865717ed52de0b494b69cbf397c87154f997be2d545b8888b162d53de33685a4a9eb092ca79c7cb0ec147368e68c24a9e30d8c21954ad984e306459a8c11183e52b45b754ef96d61da45b651cd98322cd46088c1f17422d4c42d87690f464732a5ac6bb296953b6a6794971d72523c5f054eb8c163952a74ceb116f5530e42e94c12986399a8b4d16916a9539e5c48e6716a5539627490c0a9c72ce45ab81f71631538631b805ea9bf2f342aa8bdea9bb399ca6dcb511cd62d3aa6cca4b19ae20f44418c26a9af39ac5c24eef983230945fd8bb71822307ca1b8eef1da95356a0c8b50a9a7306c5dc8bdf1826438c61054d1985620f4a4b54cf96f22f3c0368b42a99b173c2da8b06a9970e245d052fb91564bea8c8c2bf2321532659a8c1f16a64e3c5d054c782ca0584a62c08f003952e61c394b8a987468c1b654c1871e0e2459f54bf970225345cc510792e620fc5c48b351822441c5b754b59ade15fca5a54bd8376469c17154bb9e9251d2a5ccb8b16e22e8c6098c21148a2cdaa5bc1611d76186aa5ac16907864302a59cbcd17be3ae461254b1982a312461154af96ce0c7c58654ada8c652ae7178234a9533aec30954a79c3607c2a1bcb891832309460f943716a552966139477107d528e60d8b7118263a7c59b54a190da18845e38f631791485660e8c29179e2eec6118c15242a2ffa9c5c2b92715527e0af85aca9172f2c60c948b1849480e5c19203163d5276a2e8ba70b7e2ef2a4dc5bf0b6a2e9a85bd0b716ad5266283844708d1525e5c48c2700da2d4aa4acbf917ea2fdc5b294631655524e5c48b5305720dbaa48cb8b185201b45aa548f96f652360368b44a9172edc5fd8c11242a307aa44cc2718322edc5ee8c11046a11f47178e04a90f30743b48c22a90b0ae41c3836e9faf2f2c5c48c1917ba30445a982b90aaa1aac7eb8234a9072f3c5d28be116ae309ca40c32500cd51fe22c8b8ca8fb2f3c5ab8b1928f7137c6135479969630f4a2d4c2d985a20f221ac435169951de5b9831316ad51d622c883d171151ce7328b9aa8e3306c3d78c12838b071413e546f8aaa3a32a36ccd713ba221440b8c7710be2ecc60692fd17b151ae6138be1182a39945dd54698e3a2a72a33ca5d110951962e28bd2a8c7074c04154618de2516a61ecc3d16de0c345d04c3d986230f2a2fcbcf17fe364c613545d9d72172c5d4545b907e301aa2cc8292839515e6cb8b7ea8ab11f49a454539d72309aa28d45110c2217c5c25451971a218c60e544fa886301a7dacfb51716218c60d53bf985620f46158bcb184a2f742aa93bea89b3e6c435544b979a364c5fe5449979a3ae45ef54479766172c5e35445898e143423854439b262fcaa20c4bb088a11b2a1fcb9907322d2aa1ec59f092150ee5dc8c131cca2f7aa1cc29d173150de3b49268a86b3e6c6045433a68e20faa18cb2d1802300c5b382351c5e3a7aa17c6f12841509e9ea9426a85b3e944308b8aa857221444193e50f4e4f9aa14cb39184e2d5c1948b39182a42b46135427a80630a2a12c8b9101d508e9d48bcea843))))) (q (q (q (q (ReplayFast.packedGroup 6 0xde2235c379296a11ac28993b5279318346f39322a42b2294906c2b1085d3b3641384708e533ed4a508bf71f6a3b347b195848e4f1bc4394801b0e4e483438d81e918de5072906cc0910524852394c01b0e521c3c0f484610e4e31bc9065215a86a51fc22c948f2996556c5bb93c916fd402e5b2862116bd3fee3d28c048e4f111400d94691ff648543938c0a9ff7509c378959514be29745318a0d1a1227eca518ffb286a4f147574ffb8de22834a4a844d08c240148058c0f1ff62f142638e34ab8b30146018b4b2a922e62ae1c88114ba3424a9955c1975e2f0c2e68b0ca8ab2ebc5e18bd528aa3002a26c8810f5e5132adfc2ad067e10a2401c8030d4151be60c8c11176e2f2c5ee86ab0f5e51baadecbcb0aaa2f72addc31d16bd56a641e95a92b732e9c2e88bc0ab6f301c61a8dfaaa17542c5c055b58b5e4f2aa37c47d0b6651ba3a5c0b90e9556ce3789542ab6302f492d437986f2111c00355af910a5134708931cab5b2dbc1e98ba0ab572e646b88b66ab5320f46c995a78b962eb2ad2c5c51079568e2aa8dd4ab4320fc61dcc3b2b3f0c6418e8b20ab3309a41bd5533a78a21b2a26cb9d1ae22daa92fd3ff110230645db8c1117ba297c3558a0d19a9184652e8d09289a3022283cb57169a3a245a74379aa6611aca5a95990c220de4283959a8c231aeca5a846b2a665664308925f242e280292fd4b508d6497cacc4611a3fa1844a20559b86f21844a2083830496017c0a7959b0039567692f8e5486f318641bc8762ab37059c0475599a36611aaacbc5551fe908860ef8301044206a2acad5091101564e90b801cab2304941c14e579c221e9472b558f87a62e62123c2470351329e42d8769194e3d8a98ed31d16d9563645c8d86ab172e6c1e98b68ab132ec45c78de916b95616abc8bc8ab03286c3a7554987323d8aa93c24700bd51061268382a8632d9c5cc83d328614fde09287c90706069c3775033984a2cdc8198ba2a7bb2ec42df8bd6a71f198c9fb446daa922dba235c46b104611b2901d0ab17ad11b6235882708d929160368b4a88db1aeca20846b08da1ccc901941d240611ac35d846d0e361ccc39684cb078651146da9441296a291445b86a9031a4e3c718cc0b257638c45c0538f86864e3a522d20308d61aec236871b0e661cb426583c3288a36d4a2094b51caa3ed437893dd1816291471753ddab0a4e3ea938302a40720a4235505394a2292c5068cd716ce3174901500b936e2834a4a900b1c0a37e482993dd17b5414e50689b720a656040e9847d164d38c60368b51169a2c6c57d8b3b03a61e9c18d83d91c6231726dbc7a70db536068a98d80948b36dc9c7806d29822d445a68b1b167e291459d538f963e2e0c5c68b87167a2dd45c287a7271d36de5c68c1518462ce45d28db716e5561e1c781f6ab0b214c9a15441a882208c235544188d6209ca205583965a2e646db8b66ab032ecca318b22a8cb0ad413e5441a96a11ac22686bb08da510426594f728ca22943388894a8cb3e14a32957f90522e045e18bf318122174ab58a5113aa3b4c5ea54659f0a2f0c5f98621181140168028ba928ca2ef2abec4c7178955eea1c8bdea97352e45d15579984218845fc44c7898e304a7c2c8a31f0911ae35d846aaaef2fec5db8c27186a2f749e88d4719823752960d2c1129955d67d2886caae725346bd8e7caae33e9443694c1171a2cf488b8b74aadf2de475c8b7aaadb20fc19695649d93074c764556b90da530459e8dd116e955a624994f6aacf5304aa58b3c9d9b21b44348ecd0ed22e1c4a68b9eaacb2c9c75c8b24aa3b19843094e2fa94638bca8e4dfd971a307460a8b3916e6426c15f81d30d5637f449a53cf900a10c2078c30101e20c22548d3cf1522170c5d44fff8f5e1aac7ff55638ed21f82aaac30b05c53ec67d895551709558641f83252abf2e4c75c8b90aabb0c2c183555b970e01b45a854cb970a01b45a75417a82e2e24a658c24a13342645c64dfd941e37f2aaccb8b16fe18845bc555797060f445cd53d1a7a2309a84dd09b179d55567088b86a9d3290473e8b8b29d22dfaaa9c62110d947ae1e991eaaaa32d5c1928ba4a0fb41f45cf553d84e60f1a9f1d53d0cde185a805cc0d1766402c9f184ac99432fd45fc8ca1172d251e356894684c71f9413187deaa9f53345ee8bcb0b6e2c52a66d4cd177a170c582424386e60dbc14482429c072174701554d96f650e4733554b87322dd2aa4cb5d16d239945b055298f82225a829cb5d16ca2d8429f9052828305140a0505396ba414c5b45519978a2ef45e092fd174d544e7f48aeaa8eb2e2459a8c11183e2e846db8b6ea8732f4c3108bbca7f72e7c1e68b6c897712ec5af50d5a8722cb26b1c2bf16dd1ce6a198b89184e2f745e58b6f17422c542aa82bf21a90226044801c89770f345c8446b88d6544c37893fb097619844169420897711aca8987390de2358c39a84cb097620b41e186192a5250826b1c46b105a358c235846d0e3e20bca0e4d6388d6544c9fd866d105a1bc49fa44c78c422fd2235c46b2a1a1994a8c86170996131c6b152e786260cac57e50ed970231745b3446b8e721bc4876846b0e6a133497394750cde059c0ae8c070b0a4524aa3cf4d107955165c18fa916d1550e618883eaa6f2d9ca9b8b4aaa832db45a8953786260b62689cbdf179a) (ReplayFast.packedGroup 6 0x1984a0c956128ba1d628c0c6170c26047c271805ea28b3a045dc5033824a379a7e8c61d2449141e0938c951bce0df430d93231eee054c284865088d71bc402b8fd10ca6509caca8a5d1436342423595090a0e304460f8c2518321aac7b18769070a4b4a283d59514be283441f902f06160c040e593df0a0e0ca4597808316613f46378805708d63af609289bb9bce26ea235c46b239a0f2c1f094ac9d131a7c21286a0937700441be44cf8d4a133c351446ba7fe0f8481740578e4a015c419942880af1c8c02b846b18222edc61288590cca19bc5fd8bdd184a194c4188f8f17960e14310855510da3d6c97e446b80ae1c8c39286f1106620c433789ba80af015c39187250de23f446128859106611aa523c165228911ae6128bb718222d4c2358bdd148e20c45e585b30aaa049430d84e70c2e187474480111df64c941e595769d1304941258fa71bce1d845d083cb0f4240ca523c125148e1d8c8c084e7233634ba235c1250c36491c4188e891d7a11aa8cdca472302017c0a98380a30309dc1c04fd190663f428a2c151011d3f4602b87230e4a1bc47e89053906226ea806cf771a5d3f463918dfb0b5e3f441258d2f26463ddc7444fd198d6124c2d24f778c665382766c5e527553a26092861b248e16946c0c5ad019e182234bd2470b5911ae09291b1201a379c9d840578d2e015c418846a98cf0f849c1446b984e1bc4235469790661a5c02b86530e461c94378883128de26ee41e9565107e51741948b428d2f1bc43928723284e015c3298661106620c4ad48aa515a22bcc6088bcb166a2edc6128c1916a62fec31087af1d12171444081cd14be297453189d5141a34244fd90d10d7649447c08fd108ee1dbc633405790621c8c378869700ae30ac9f88c2b27da20f4766405790661a5c378805728bd23f60d682bb039a23f202bcd810d2e509c39187250de2414c5528ad115e630445e58b35176e309460c8b5317f61aac3d785c50c423ddc5b783e1228a282c5088a0f1a12286c4dd89fb14c23e04928886d046a42043b6876f131e015414489c1202a1d548db8b1500ae13828a2cc1918221aec6fc8473039616949c286089eef0c3c15b81d31d3e3a245058a130cb234244bc8f8124a20bc43b6876f1eed414e37886970e4656a27ffc05d254d3d0eadc85c72b4d3b365e58bb718322f749e88ffe9b031bc439287230d2e36044198c2b27e2509c9f693ff18324f443d7925e9b031a5c39187250de23b3430992471066509c2d685a50c120344a5293ff18222cd46128c1917422d4c5b787af1b013b3634b87230e4a1bc44198ecd179e309c5ff95a517753b3630e94271d9a3d0c1e593ff18222f2c6128c1917422d4c5fd91450f5e40cea6c8dd09e873bd41be837b028e194402e82511e864602766c61d27fe304459a8c2518322dbc9f78e9e9c5f527c30b46978d2e46ca629cc13166e30945d193b916a9214e13b83c88d2f18cc31b805f0e461c9437888530d2e20cc62983cb07c240bca444c53855622e499a8185085d1a5e41987230e4a1a5c71785a48d2f18cc31b805f055622e499a948f0d2e17941f094f090a71c9437890330de21c94391861d10a620cc90a8c5314a23b34a298bce9d9b4ffc9df932a98a7314c9ff8c1108fa2eda429c72310a638be92394a298a728349ff86bb184d214e319863700be16b40b2815f1bcd1aee6088e0518310de61bc8513038652542bf8ecc89973ae45e141c390a6208c9da86bb06f2144c0e188530c6a11c4265919b0de216949fa4853a76a1aec0e194b5292a214c7c2929a90a752cc9da83790a261aec23894950e66314c237801b099651141e181c30c3a52d4378929b0c36057c0ab8e5503d21a9c42988b718160c1c717950920a652faa59d3b50d760f0c0e194a3824a186aa4ad3b50d761bc4a4a9420a9432e841cc8b52a92b0de428993b50d76070c23884cb233616927d9cfb32131523e31b86970d2a241402f52ef97962edc5c48ba117ba4bbc4a6547f984e2e24ab98ba0a8b734b434a94f68d371a6c21753ef941634249ff94a516a64efe88b8ba0a42b2f747e5883f17b94766a0986db08fa2eca7d3c2ab266a09f2766c70f0e3611c2629c7210e5a11c2393c26d0ec5070e33781c28c1b4cd41bf41c38386208c39394b503863e1462983790c1a144c30e844d1d9a194402c814d02a61aec2388733242a0df4abf47278386208c62981c306f2194c28994b50d761994766846f08e2194400d87330e3601643e594eb04a247643934ecd904e070a629c1c306f2144c390872d1d991ce65bb8b2317622d747648b8e83870de40e18635276a1bc435d9406899b2ed473f8bc888d7508c41e41c3a76a13341bc86530c3a1134378866503864efc33694270d762f0ca1a8c071812302c4348a4b19ae364c850888083870de428993b50cca19440a9815100b211ac00d860d296a1bc439c866d0d7611c439881c306fa4fbcaaa945a8e734ed433286f10d764fd2266c46b003600641bc860b0ca6144ca5a844d0de2314c63587a10cca19bc338816702ba4ed4a3f924d00b209b41348651099a395435d84710e3e20bca6844cda49a01643788fa70f7e20ac417842f08e202d426584cd0e6204140f483090e7151fe61586710ca618741258c8327e252cc42c888114be275441e8bfb17963b4c5ee53b58afe)) (q (ReplayFast.packedGroup 6 0x57365c785cb1721572ea8e92470b49572643492692ab14d8600d9360ab8f18a48f0508da11a20f2adcc1b3049209f2ad6c357031a10ca524c4e91491569e00e80cb0b4d569645c81851a1956767b38bf2ab371cc45d786f11cfe2f0aabfc4e723f955de273815100bd4bb69768506aac313a4a5155558f423c72383c70700bd510e02b9443180d54be5538a0aa9f704946f391cca9e719bc283549587aa5252a78c7b909021b52a2ec1cb0601510e02b8b2d0de2510ca2e54efa64634baa21c8352885133627484cca9db475459e54eba66a4c92a4ec06f00e21032a21c0570de22f0ca218b2d0de25274a70ceb90cc22f52a6cc06717a9534e4e38542a9a3544c57285c715d552d65b2910f161552ce8fd9324a337466c5ad54ad990634baa4ec83d107e3ae42d785cf063a2f54586902716cd48f61d0923ca92b48fc63a458f937e26b221fc5250b1e10fc241548f917252260c68d72a90f0eac43c546f872e1022a36c54d0bc21a7aa2fc63123dd517680b8b4aa8a70f841bd5445a6f22c142eb8ba6a7df0f9c181538596ee172c5bc5383865a0cbc57c533797061ebc5c240579056015a846d3ef18693ef618f8afa9e33199430b4efd923a2982110c5bf1881063e8468d6080af063c02b8c2704421cac5dd8c231d021aee4188bce8443015c37888332709037e315862911d5015e4198fbd288a1cac5db945d1822063c60f87a700ae2e24612942d0de22d4c78c822117ba11f406f8a5f14ba35ac5068d09130e1b6c0e5945307960c1c05c93831f05037e7de94450e562edc608818f184a015c5c48c1f0f4e517435d8b531e3208845ee847d03de0b945798ad1285a1bc44418e7d232a201c1e588f100d64e0c4c0895f01be1d9c7e8830104324cdc069c0d30039037e1c782b90f4e3d548748a51053e340c6b58a0d04c232cc16e8efd01be0cd278cc38f05722bcc5688aa506160cfc1a28ba1162a0f448aa8d0305b2027475342219f7a2d4c35d8057171230940c7822114ba342493494e70ece18747e88e5509ce4f8a110d45d288a1aec1728fbd1822063c60f87a700ae50b444188810796194c7ca945f1e32088400e545f89d23f449148eef8c36051c82646bb9f7a063c02b942d0de251143958833176e30646088c1f17122bcc56894371dde29445258675141a335c35d90e32b2a465423d88d0a6bb0e249ae545d9f7a30440c78c1f0f4e015c5c4942d16de0f6462e8a5d1a12261c419945397123094a1b8b5324d245743b3823329e551167de818f00ae2e24036883316a50326064801c9f7b20cc7de54298d5a1b52a0dd4ef063a2ccc3b48b30a83348b42928a2d141a38129f8c5ad0982169a7dec057031e1bc47de872b10624fc49fad49d10794fc6378883d27de19847a153ef8b5e4fb62d285a727bf491c95053bf96820c4c5ae53b996860c4c5af4fbd8de2556c8178fbd00da11645a68b1b106253b48e8890318913ef6aad8b83163e2cf41948c48831f063c41987230e4a309c3788b3916ae0ca45dd8831179e251e2e58842831f20cc02b942d1f7a1de439187250de2063c6128bb71712251c22c53838b663a9a883c8d7139615124f6c8cf13d9251e5a98b8905720e3c59a8c11003e4b4c681910727062f744a3832722ea4ed67688b14928f11f44db8d0313aa0ae41c78af315a22a9416c8831179641a42d985552312025c4a389c4a707474458a81f71d4d441e59a8b6f061e441a969c98914be0db44418e9184663a420c7c0570e461c94378818f20a545761c782b906d940d63579034831f40bc8ae845923a24b4c58d8af909be063a969c83f12070ca41988afa83a307444814545896212cc27b85449f7b20cc7de46b9963e0c745ac41c38d72070a7dec6f100ae1c94391938527064b4c7da8fbd1822306459a8b531712007c22c838f291208d43308a5d0c2e261c08794929f7b40bc7de8b3d16822c6c22c883f107a0cc42df8afb23a22d127ded02f107e20f4194832b16463ef457c85bf23a22c9a969d2d3270b309c59c901716ad4b4e9699383984a2cdc80b8b54a5a718749698c111832539c59a8b531712292c00f941aa5a720fc41e92d306522c8c7de85cb0c622c92969cb3d168211642e5863116854a9e1c788e280af1adc02b525fa66a4dc2912d509110531861d38c60a42b56b461351cda646185a8dbc05707e254ba523cbb908fa2f7a02bc82b00ad11ae66b946d27ce08d4a7d405788d6015c52381691caa13a430584e72b365672523c05708d63f445238aad0039291e0938507192a186ca7a84e7148e017a7e8c4e91ca92ab612694f288d7015c1b3942708d6309c6148aad1f5f20cc5ab4aad983a305461187a30d56521c5568af70de23f446848a1b1cd63d8caa48f451f5e1d3c09e84f311e625644af8ceb01062834516883f0fc20ca413f829e9fa31bc45058a2b0daa1f7c41f883d09460ca45dd872b167135f66be888288d720cc23544cd8912112a235c46b0e56015ca8494270de2133475e83cb1106297c52e8a0d1a12286c8db8c11183e309460c86ab0ed239ac7e8874ca36f20f42d78831288e049430b861b0c3a491c2d294d328ba39ac5e4519ba3a22c02266d4270ca6565452f8a61141a3a0c8cd88310999466e6088bb7183e309460c90e31daa2f743308bfa899b509c329959514be20f450695a9099a) (ReplayFast.packedGroup 6 0x20c410d4fad8d563eb29c5d4dd29ae53f29a7d34f1131086e02b87e90e6a086c9c5956d0e6e1bc4a58883d107e16bcaa7830b00821afc44a556d8c6233cc0ab84cea963510c44a538b8436015c378961d00ae086c44a86f107d60fcc41f88351861086e02b938b1156086c3f487370de252c4446883d0b5e55b4aa795b92abe4bfcaf8cb5f1d722d82adcc0cd043155b62d380d92a77033ca1943c598fa09b41e254b180ae086c3f487370e6a1bc444c94b1107a20fc2d7954f061654be02086bf82b61afaa58d44300ad4e2e3f4821b0e6a1bc441e94b11856033c9f84c8f89ce323a10dc7e900ae086c9c58cf3281b05843e38898a7171fa410d87c70fd2230c8dac05718d70fac44c421b8fd21cdc02b821b115631ac3188613245233cc3ab875d1df6048c41a801d07823d860d981a9042a56e2635ccf306f3058444c421b80ae1fa439b87351186476410d4227854e10a210dc2270de2226463592290c2e46d424b812302364a7427387570eba007402f83792a7e086c6eb84d298d74c8c31c82a70aa637ec2d78f6106ae01040c0810d0852160413d826d09a631ac24b51d987d6230a113c6f10bb64fc4a0694f7099a11cc26294431e221e8406780d502be007430b861b239a09240d9861d0eae0a9c13e8385083e089c0e591d914a254ec60451d9941a1b6caf851b79bae1692829c85d2715200e5e68bdf1d0a2d523f4c0570ce2015c40190532c461fa2829c0570ce2200c41590532ada2f2c5c488030e462edc3928b351822015c3788c252c4a58645ee847d0aaa46dc5b782bf03a6589c5d095f30f421f048ec952f1831589e5b782bf1822326ca0f83cd0d5625c460c87c1228d5896ab69053184a2f2c5c488030e4a2cd402b88a711522fec5d08621129a29444b991b7283f507c60851d788fa326a8dbc3f323ad326e7648c9b22791fa68db87e91121588e3fd91b6ac430fc4283801cac3f185c0ab86a4a0a7015c40188332c321c8c39286f120a5583e284861aabb320cc5aa515d90ba4572ab6c8311005226e44d960c9007200c603541f9d922dba8a3c38910ba34244c3922f06da1d9c8a352fb90c65762401c057100655b4331941f2c321bc4b07854d107a16bc97d954eaadb507c3788057100622a4b0e541f80ae200c45496190de22f54a0f866328be36945d7541f8de24f3441e50f1979a16d45ef508d975e30045e195a317a9200e84680570de2507c40190f12c3e1cc4ab68b98ac3f015c846941f21e2200cb0750f1a88634b2401c057283e198c846863128be184c8788802a83f423402b86f1283e587641e85af185619b495685a6a83f015cb0c941eac372e649178b80ac3319b48eb94438cda05940b096130c35423602b86f1114e42343368f3500ae423433688a7283f1bc441e8c350e62507a846c057211a229c378883d107e52c42d794431e85585e9e294beac2b2cb45cc8ec916cd510eb048c2b0e62510c813959f16bd423641a8057114e4232b09d3f10d2d423637893ff0e624232b08c35708612a56a608a949a47044469182a0ac1f1bc49fa560d8f822242b03c4e9000d58063368890abe70fac3388896a96b2f7cabd8b93129a2deaa58d6071079032e065801ca88720f441f8d931856567c33694b4a82b01041ab85e9282902c6aa894b080af015ca2187350162301caf98bf30de2364c8c155f38de220bc5a595f3180a30044178b4b2c0231e45cc4e099c1208d2b03d6092c0d582e5a68b0f09be2f12b04c5d50b9e2f02b03cb051b262c2ab02cb490baa2beab01cb3d06562bfa90fc24b243d3fce589911117f13f8e4308ff310c23f8ab00c6351162063433284ce844f09dc1398226a58b195c96255ffabfe31e4aaf55ff96863ae45a255fd97360c945a655f990c20f441c382b925a530b61809542899719bc81340b180ae301c37884cb185a132c02b80b12886301c39a87370de257e441e883f0b5e3e5ca8195fb8082060471655f98996015c5f98c070de2364cafbc835178557d65fe85d5162d57c65fa8f53161d57be066810a8997015ca2187370e6a301c05886f109962d2caf98357008217e40c6810b0de220fc06695028997015c60395ef17aa1bc441a84caabdf1bc4af78b4b2be257ce586832b107d57c68e89504abdf1bc441a8bc3260620f42e78b0caa1f033c0855311862637aa255c24d035102c6a218057180e1cd439b86f12a1e57bc6028b99107e0c2c1978319064a2c345b38b4b107a4c44058804109564f32af7c0572886301ca8795eb980230145f98e3d1785543ea218057180e543c37888352bde30145cc8c791695543e02b8c070de257ac330950eabdf2d3487f8b9aabdb0c9457d55eba88622f402b8c070e6a1bc42658bd50bc2169425f93f12bd3056435355e78c66151c34f55e580fa028aaf1cbcf09be2c62af0c77d2afd577e00482c52bbb064caedc11106e5417e0b4905eabb30ae44d0536f800e1dec273936eabaf15545af4f2190be3c82aeac33f24cb49947ca801caba70e1c1928406ab972dfc15c8b48ab3b01cc037868ca887015ca218c06ab3705c47f75443ab36015ca2187310de22ebcace8baf1802572c7328bd4ab9718c433085d92b9557461f094eaab37015cacd8c06ab9f0ab41a588b9234e10aa401c6f1107a20d42d78587211a185c40181830115566e02b959b2885))) (q (q (ReplayFast.packedGroup 6 0x1cb43788ed5175e2f0c9ec8fb518162f5461694092976155423e8a0b1d36270a10ac73903721cbc390872d0de23b546c0882717aa300410a8baf06864f6423e8dfd19aa28444e78bc30aaa16cc7f685989bfb11f49ec8a310aaa16cc7f6945d1d1508567da82152a4237f27b0d52b16f1360637881b90e5a1c8439787391daa209c6c08bd49dab178c69a93df0b4936061e583e7180208562c493d91f6a37f410a8d8116462ecc5d38b7716ba15549088e9e9b03484c66a42159462360499b87af0aaa11f4598821516d5391615c912e9b0f10d45ab4d8197661ebc5dd4c2da7f2302a518cbc70f5e2f3a39cc1b9104e06e44508891112a586439787210e5a1bc41f583f30f422f5460093d91f6a1ce45c082bf16cd1ce639c85551462503a39cc9351042283c4bc8cd50e7128c65c88ba716be475c592493384e209dc217473b8b6a2f22266c54b0c66361a1b5c54b234d0c6e3e395f284330c3c5a94215857e437c89e41b980ae1bc43f482152abe06e460f8b891832086418d872b176e0dac4188c1f183230943b48c110f461aaca4584cd0d7b1f1c44844cd9712218c4558ba1245e294c48e874d09ba589a1b5cc250ed230443d188630d562f74722847d141628346848a1b145a1d343a78ed509ba2fec1b586310c250dae6128863179615547b1836b1c8d0c6e3f48215183e06e460c8219184a1da45c488632abe304402b86f10e760c6c9f892a109ba3eb448e8a53106650da18dcc1f10622f7459a8c19184a1da460887a31712218c3558bcb282e155435e8bcb17ba30445c48bfb1856188495a8869099a0afc5288b6f141a0fa419b945d0dad0bd605e831b05e91af6616919116dd0866415955e838706f413e41b9aabe20ac10a8c252abe1fa460f80570de206e435e873b166a08643d081c3106220cc3f88bcb17f630ac31084cc8d7b015c35e86130c2e48a40dc8215184a557c3f48c1f18221bc43958831176e2f2c6c087a107d620cc4998bdd0fe22fec310853f1461360627389edaa6a046c82646bd83720854aaf87e900ae1bc410c89ed0e76070c3f88c25166a20c45e587a10c3a307c5fd8c2b106613365ee8b8910ba30445798ad1154a2d4ca7382b914a2294c4ea8a0d20d63a0c76990d11c1e43dc3569151207a31a20e1c1c30d7a13324f6c1b900ae085410c83eb0f4218745c48c2510ba557c3f48c1f18222b44552887b0de21cac4188bb7179624cc5ee855508fa16cc4198b5329ce28c415c8a51149614d429f89d5138a41e432f90d10d5e1ab44f64a318b6615545c4885d15e62b445528b5329ce0ae45288a5313aa27147418e0f2476434435786ad04c631a2499c05710621cac4998d80843346d40dcd55f042a1fa410c92ef2452185c30981230236139c3ab875d1462017c0dc883307823d84a3252ef8fd20854aaf8c25043220c45e587a117122e841c4885d183e30445798ad1154a1bc430e886d14a2294c5258d03141a3a0c91c944317ba15549778b3510664d7487b8b530ee20c8415c906905b2268447780970d5a2332a21c215184a557c3f4805728862254461945b0d2a34d406c815f28ea186c3959246843308545d08c2517121fa402b82192452185c3099543021e139c5b793890ece54d210cd55f2c5220c410a8c250fd2307c608821925dd58a610a8c250fd2015caa19474a5df2f2c5ee85550c3a2e245d0838910ba21b45288d6b13aa2bcc5688aa50e562edc977847d0b66114422a85991c1e4cacb12c0770aaa0e2442e886d14a2275452582b91d0a027c4d086af119a232449288ef122204443b993890181086610c8056ac47227c44a561d879a42f273cc0bf012e39e2ad9d5431ac62712aafc215180d4ad631092b4a7130afc42e8389245e0f349c45543a7224d3a835d06b17b95376053801ca5ef2fe45e48b9f16a203a4589473797ae1e8c5ed473580ce2e4a10cd4431e21085610a87e9043220ac39b44cf828a017a10cc215105608543f480570e6a086444e8635099e055c30b4219842a015c3788219113e20b4b0e4219842a20bc97b8617043256ca7b0c11b0246017c7b0801c843335bc0af8218a5ef085441680570de221ccb0e4f3596ca2d7c59d8ddb15f9086e4398d6e842b086c79a821500ae1bc441993ff0de230b481742158de2015c3f48f35042a086c395883110661f1c448889911564bdc41e883f0b5e51146188325204e557a616c8ab1b55085679a821b00ae1bc410a883327fe1fc64558dc28d6f41343ab863729b912567bb8612844b2ee47408bcc842b588c02b821b0d6e1bc479a872b106655b40e19625092a293c3f8875d0d7a550c44a88ab078209f4112821518591fc630d87f12809550e1f583f32a855896a218d2d2c4a491cb13c61b0c26057c34a8d34ac4b16b4a2d9064ac47086c4198f3500ae224445586f12722550aab6cf771df6184aa6ec11b0c29535e0c486a09e6b1fa4ab68f350f8d3a663568456811b023474c861b0a12185a79ad56d0436070c37894dd0e56535c35e84cd1e69584e1f98ed126b5133626693f102be035406c801d0c3607ac3ae81a8ab733ffc7775569906256a26c0cd811ffe184c30b815f2c25360602b8eef09263604ab44eef89d248a47779360a2471ab435788c92032448c2ca556d80ae1fa49a7821b0de253743958833205d537637895a929af) (ReplayFast.packedGroup 6 0x17dc022867510521a74600912f071e0ae442e85af0f9e2a5c5648bc31b722c345d78c0b165a155423e86fd007207dc913832721ae25a44b18451094226e44d080bb0a8a1abc632469d855a08bc11881a32642071c21982790d393d7e1f58f849ceb037473a81b91166215c2fd9417225e0ae441494c1152e2b24576850317322c3460583d120c939d606e81b91166215c2fd85f70cea2f0c6008b991b722d9c5868baf079a0c5c2aa80bd057e11f473a4e45861a0c44580476b92c638e206ec0dd1d161dac8484d8194ae2384954476b9052360406e876b25464fb42f58bc317e62e045cc8b4b28ea2c326c0cbf3180254e43b581b917861884ab58a5114ae27546b588e11b02206c40e8b4b17322a5c5648c0515da2e045ea896b0b622c348688e4522462cb2722cc052886462437a8bae9b032f0c6c08e4517013606310956b14a24f0c4e2476b81ba35dc9ec8fb511422254414909102c205941f583f30c36185c95d850909da1124669961714a227149e18bc281bb2fcc6008c091b0220a4a0e81b901ba43bc6058d8117022f0c310876b28b21e9c7af8d7b2369516695d8b5116da2c4ca7e838f0622027410250ef837217aca2193ec8ed736045e1862117023e94877876b180a1e9c7af8a5114a6292c52a8a9715922bb45d78b0d2b822d2c4ea8e8319ae27ec29f86f5013a220c2ba90810d1a098c22a959a8ed7179c94640dd98161daca218bc327820372a21c5fd00824a6c94f84da81bb18849868bd5161a4fa406e8eb0a11f27148aa50658646027447fc8ff22a936065f9908f10523604a2194b120ca169a9f8d57d27e1423e60488291b02510ca2c8c0b1f4a2de45de8b9116860ae41c483d11a8e29744c3908ea8b31884a2e4d81905251646c054d58f423ac2a2dd2471b7d3606a2188390c2e36049e2932e9b0320e49978157021e2e047d2912f116a360415c838f1cce0ab45258431130a0f2c1b75443a88622d4a2d8829108e21249f685a7254214243288151029a2e0422c8f03232152e659c87451639516ea21861d170222d4a2d5475857225aaa07cb4516aa503c59f5443a88620a4a3a81b910ae2e0422c835d232151d64149475296317ac8c8548b9a9a00a2a3ac61d28b951962aa90aea8bb2e04a2dcc0b1fda3022a21c8290372510ca2cc3592839510e96e82ad28b1503e32b92c0a7e32e0c6098c1527ce4b045cd52dda4224b7432852118a2e484296ec153029a10ca908c50f1025382e37e8b2c842b006470541b98372208c10a519197322e045a58c0b17862fcc58683d1217945a622c8b82a1bf27342b642158372209460081b9104a0852504cb5116922d04a6a8a09169d290e52191de9bfb437c66a42158372209c6fe82150372484496e940f23221ccc9f892ad114a45a4a2191b91809510ea5c8b8aa32346440dc540fa5ba484410a940f181206e43998c051d1646e2a07cc09042a4b746fe92bb242206e43788bc317022ebc5b38b4b17aa0e3c7458b99061a46247c288a302b64c6c2fd8b0d017a128296ed211037237f410a8e63281e4b74a0bc3f31f09503ea0780d927e1503e0dc93ed10a23b0a96ed2dd18121ccc54b8ac9180a2bb45e18b81165a2d2c5f98bd5278a2e64a5f94c110ba0ae42d885550642294452b89c5212e35ac470809722473ff41e79122a5bb1bc46049189a00a2a5c5648c0515da2f0c5c08baf16962f549e28b99297e155442e847d057229444ea89b71ad6271470791890b321ab4b1252118372503c39982150de2484476a836920f24b7460481fda25e3e945c08a97159230145768bc3175e302c5ea930d0aaa11f42d9819f03f94b762a892dc83fb16cc30e8f771cce095c5288a4b13aa26dc66b8e0f231207f4441436998123ed45c09435181654246018c05175e0da45ea52118372503c39982152422212c9f6540f842a37f49ae4c9f97023e945e18baf16ce302c5ea930d0aaa0f642d9847d16ce2bb45648a9721da297c0cf8c9ea813185c30993dfa48e527a74dcfa5180a2f0c5d78c0b17aa15542d9847d033e3a6a9e7d0790aa2587a9aecb81148a302a99bd55b18454c3660287a718154bbe5c58bcd18522ff458b8ba316aa545c85e480390062c5a909c5170f3d4846604876b1815475e1588430a373560c5c051b5a1da302a7b1c5050aa10da635590e31416283c6848a1b14c23d8c1b4874ea3234fb442894b0993f35ac5068c9f0b320bbc36d4e9b8f4e2e0442e8aed15922a5c5cc94bb07124b4473e95731d361dcc3b88a5f14ba18ac506898711d61b6c8dc836ca0f3139c31986129e0f4c344344e8b914a370a731c8a51b551dae8028baf180a2f0c5f993c527d2398c5ea4721980a300c5f993c517aa3c1c93a4215842a06e43908c00842b06e439082151aee302c3b581b90e4230223b5c1b9104e1daa6d8c2b92b0d1dae0dc872d042a3a2c76a87211aee50b43978a9715922ebc5768bc317022cb45ea85550b6620a45a582b9071e36c45869079173252ec190915513aa340c4e2923b05b241a4356876a9b6336c40fb507991661cb4397804706b606342fd810b0d4e05949e7503d834600727f6cb9927d24b02745c1b90e4208546bb872f170211646fec82903711ce6a9687af29d108560dc8721042a1ce439794589b0320a422c42158372209c0dc8721180206e439082150e72)) (q (ReplayFast.packedGroup 6 0xb2461e4a9190722a42632c835014126a613d91f08e730ae4310885d215e399a25dc357252110ee2aa8ddb20490b1604f8623231d003e24c82c514fe03748dc80dd09761cfc007907323120374615843b173631045cf443b81ba41cc6159287169a0d566208b50801f30ac5528ad118222f2c5fd8bdd16a63094a508555057227f4310885d14a2292c1aa89d520d6261421d90d10ade1abc46988cf001e027c4ac89271352115c02987298222090a25dcfb509763e64394873919411ca67da8ba317362cfc5ce8b9329821ca415c86ab28c91ce68528b4d16a230fcaff44bb97962fec25d8b52858b03748dc80dd0e720b1444d8c2b14823e6483f8c651b3a2d22632d287216129066158aa515a230445e58bfb17ba2d4c5d08c2727a2155415c838710c20f447b68a5f14ba298c6b589c5130e27ec85586ad0d5e524c8ed807f0abe3f82162c0dd058a46e23d9c7b303ae504a163c6571e410b1639c80dd148246d483f80dd185629fc6328b4d14e62adc5a78b450aaa3b241728ed516ae361c32b8e7d1fea297c16282c71ad642ac2ca8e2908fe3faa76ac3f3004d319653f80dd1856367253fc0dd2111290606e90728e7303749548739186221ec9f89073254621eca168c6517422e8c53f8abd167e2e4c6c986210572155432b95711fce294452086c9138931966328c2517be3c8c5aa4c6590f61884a0792c1250e4f4239cc0dd25523ed476a8eff22464fc4839873914ba3424a5a8555261a2ff4ae58c64a61b3ed49868ba32982554a986cfb507a242947eb8e6d16a94aa66158b8916ea367459e4c3181ba30ac8398c3125472fec5cb8b49064a3ce2618d2a3174230c45d252a3a5462d4c5ab8c318f82365c61883f311314a8e6ce81b917ba309461385550c4221743e08355089a301c3bc86c521ea1d82913c07904853bfe77f80dd2906448c8dccb8916fe2dec5ba8f231679448e06e9073224646d65fd918997a62e5ca408b48a2473ed48918ba317362cfc5ce8b930c420ae43558555215e55aa891cfb5214a2d345a98b55169e2d1431086ab0aaa55ac52889c51b2e4aec18590ef87e63b3a852d28709770ae46088bdd184a30642aa84bb13f941ce5e58f9997822ef45c88f2316853bfe06e8ed51dfd3e265aa8f6189be2c5a77fcc2b1712580c4204ed59dfe3b545fd8b491ebf137c5854ed59ebe3b545d090a5167d3b5676a8e2916a53bfe6158bcb1dfe2d0a76ac2b91da93d7e58a8b01250e2bea76ec73517413b564b584df18493b265a98b451862019a06ec82301b93aa65de8b91160a15145af4e9b8a9e204a4b7d16512de222a745c2d925f6258a73acb5f16762d948398afc81bb209406e4df59bea2f3a731c23f09e937d65d28b5718522e345ff9475163115762ae8df49c6355f45878d4d9cce35347424df39a2613f43174cbf9f4a2f145e78b4316be2f247b08b050f4e32fc4454c8b813a0c4464543538f4e0f644418a5d130e342452f838f11c618ac31483529b7331745b24c9f8bf6327a6bbc7a725a10d4e7a2926911d624844a88352993f0d7442b497787a225da64dce45062e2bea648cb59246e2bfa2b5cd03136e15ac16e4c6597fe3e9439c8bf7154e2972555c47d0aaa340c6b589c505ba166435686af012e3faa228c47d0aaa2174ab5835514a2115422889d51ad6383cb128598946b253c51a44bb8d5642ba1b4d0f50ec50d56754956a869f05340b541fd89762d7c5c88b05062e2f045de8b9116be2c1489b896f0a89037606e8c08831f22cc2fb88571b72319206ec0dd03720d540c785e303fa0d3c45b833d1052215c1a183591c610d3e06e818f03fa0d545c08c011732302c986957325a218743b38f9b245241e49f141fd8bc6169c45192ac831f0d5406e81b9031e22dc6008c0517020d3c5d786f51556398c1b481fd279d2aae5d78c050dea2e045b382bf1d16327a1a7c8b70bee1fc442b8c0b069e0d64522433d916e17ec1ad8856831f0d5406e8bc3180230145ea8555031e17dc5d786f5067a326c5b3433d8bf62c345cc8b81057e542c18b8e74831f30045c08b9906aa217406e833d1146302c98694bb110655cc52e861d130e063c897435392e60afc77389c506da01fc22181d725c10cf65c08b9907120d54602885d180203740dc885706160d4c1728829068e0cf45558b4b165a3e1415c81f70796340c7c4435386162e645c0885d16ce46e415f950b06ba0d4c5868b4b192225cc7c44c9b86aa3a6ca0b80dc92ef0e2415c90648a8b0afc18b8df2867b0d1c19e935c894311cc29684d086ab0374459854506162f0c1aa8343257e0d3c1ad8ed525762e045b38bd516962c345d780bd071e12821aac0dd11660d542f185a71daa1534af44355970215141aa833d298221741a382e517862a5c5648aed17322aac5ea8b4b165a155415c81f712c626849ec8d77181652ec83243559702300442e80dd0a8a2f0c18581b9152e2b245768b9916ce2f541e682bf0aaa39d44bb835506ba36e45a58b2d175e3b2423e8973193645549ec8d77181525de1858bd50aaa39d458685b7017a32444b889771386273c9ec85991aee11f46328bae9ceb17dc2fd8baf161a11f476e8c909b7322cc2a68d730d3e040480f84d9088a5432632c8b30a9a1a7c7bb8f99102620443bf87cc8a8b2e0406e81b91166215c73a8f5f0bf6) (ReplayFast.packedGroup 6 0xa9c0de84ba92830b24a1b445181ba2f2c5c482b917ba155442e8821131626844b18a4b138a301c0078c1108a21de44888679184d1b4604e901125060b7233cca5f17120e3c42e82b915a22bcc55282c910d6539c91e880723d218a47f78ff704ca097c491867888a303745e58b8905722f742aa885d138a297c4d08a4b18222b445798aa5183211443688c268fcf09dc36246d1871e2174435923d046a201c3b7876d1fdd11460078243117203745e58b8905722f742aa885d126a283c4d0896314960e3c6088ec316de49b458a91bf031a22e47618b6f17ba11443528bb72be61fe423e83eb086244f41ab8b348cbf247449a42438486157e432932e8a67297473e424381ba304429986ab1832301c35786ad1712309442e8ba1001e2f745e585550372157c2d785b32a9e2edc32f8c1f0da2090c094809f0c5648fc8268a5113aa340c2b9928321e51b4660382b904ae1dcc14d83911eee29445298d031d0629d459a80410da214b435084db03121b66232805e8da31f9c36487e28487307c612838705722b445798aa50486309c3d392d11cfa1dc452f8d031345090e612885d070e0ae45688aa50db218a46e88a511496340c4b98985128225544f882431f66043c36849419276250446649f1924a255403f82428db3309442e838705722b445798aa5134623544758963124e254463189850486043c03f8fb30da33b245b7465f81ba304429986ab1832301c35786ad184a2e245d08387001e0ae45e58ad115e62a943bc89111482309cafc8d030cbe18a431589a28cbf0f44ab98e912355157e06e8c110d56306435786ad17122174007867517ba2f2c2aa8ad115e62a9453f8c1f0abe027c3158dd3247d157e35786ad0d5621742aa855f0ee60a6c1c88a5114a6292c6b58e83130a1b442cc85950a3a35dc32f451d8a5214743f1465f8cbe27ac4f8892311ae01fc1e794848da31b2c36892388abf21741c382b90db218a44d1855f12c60f446bc46d990ba0e1c15c8dd114a2292c4ea898521a2233449289550e51157e42e8387057215544d188d511d6258c681892712a2231c4c289dd14a2090c03f855f15121b6253fc0dd180e2e2442e800f17ba2f2c2aa8c1115a22bcc55287791222309c86b95f913aa340c5208a7f013e18ac2b74a7f870e0ae44d186292ae643443dd84529483003c12b956c92cf17e42a68966934723ac47788c71276250604b82d905ba0c840d84911914e5832299c0dd1712309442e8ba1070e0ae45ee8bcb0aaa2bcc55289a11042292c4b1898b10d6253491f85330a0215a416c82dd0642099446a88ef124e24ecaef81b08a6703745e58b89184a217415c8bdd0aaa270c4ef8935141e20844c589a1149627141c3800f0cea30445688af3154a0b24435894d247e1d9c28085330f9e448c7a2943718e6235447588ef1222249c4a889a72bf2250436c84810a522a2436e807f1c06065c1214941857215544e189df1baa250236cc38710ba21ac4a6850105721b624a0c2b90aaa270c4ef8821131626844e88e2320de11fc03f8457290a15c41e691188a6703745c4838710ba2f2c5ee855505722684525886b0ece27140078c11059214cc61383d123d23f5a299cc1f070e21742aa82b91342292c435894d0a02187491f89631b9e2c544e189df126a283c410898b133219d45688af3154a21ec2288bb708fa3bfc2cc80b90a661bf436c80690a521b740e5894104ca421c71f8eb5079655745b7494198e6235402a892d1282249c511817900fe1dd46f28e03047e076236cc65f13d627c463988d7079e421a299c9c313be11f449a8a0f198637f436c828f246911462a685f9271d003e06e8bcb171230445ee81b9185629fc603800f07ee14cc4158c1f0d56306460386af0d5a20545fd8ad115e62a94612838f0c4221b42288a5114aa41344ea89fb025249ec86888c71256268c21d84f70a7e115a299c3f7180e20ac60386ab18321de45fd8ad115e62a9461284518c420e3c35786ad102a0ae42aa886d1a9a29445258a5513aa35ac4c289fb24f64adc868844d118e233446486c51256268c49281ab087613dc7ee84570b322aac299807f07ae3582007c0dd182229fc3558c1918562fec5c48ad115e62a945ee8bcb0592003c5d08a41176e4cbc43d88650c4230c42288c1e9aab15246aa52b7813e188c2b752a9830210c253fc0dd17f62f745e5855517121ce406e8a7f18492aae2d98aaaa0cb0e6483248ed8f6e23b21c9c39107254a8e43d942aa3570b248d55291865a343a645c2b71915387e2eb8e1ea50f19d4001526f8dee518a47ac2bd11e9483e3e28673112144ee3e288a3112205a44494fe99fd244ea662c529198947c642c9494a3d32184969439390ba0e4a34ec8b90d39477643d95aea3b7049c97651b990f653a2369c0330da546d603891e89fbb00d47ee4a098d8e2822521c30d148546ae15c94c2a313196c907401f90f6007a86bc48121ad448e42d9548a15f22d495f50a58b624772002c2c900091ade33286b69b8b0f9c6e24fa780ba3e9a839c5cb1c39409635593a681d317240744feb8cda4c2a7f0c2b924dd39de2de8e769f670adc95b48f58ab223d27ccc8af26dd3bfe2d995a29dab19ac3f848fd8d5e23f2701c2b91c05358642e8d609d9319ac99e4d878bca46aa650c3671f65326e1fb8c9a987b)))) (q (q (q (ReplayFast.packedGroup 6 0x48d4a048fd11fd948d618d89cd0bce169c0af83e313753f4618d89cd10460d64a049235155b20945568fd0a4972d545b882b716aa2dc458b9239862238e27f6cfed246b22d4156872f25b9485e09294a304a214243064fd186362734a048edb1fa228048f4c3e329e5352e4e6831b068603646a5514d8c4245328dfc2af102546ae31091aa9c9f208c4148e4e899b0adc1cc83d3061a34046848d3713861334436514da29a2e628d5d48b222d453688b8b4aa27b5134ac58884a24706ac1154d8f8b4e363c846511989b2135c2868552a1e7158c16c50c9905220949ae49cd8636273484ec66f01b9423e5cb8bf917fa2fdc8918b48a11b057c81ac61b2572185a7f6cfed17853fbea558e049bd70c346f54e3f837a1b126c7c5a50b4e112495049cd90522732556caad1db646ca4f3c5a5248e184a4e6d09110ca0c6c3378e4e928309ec1e4487581a2363a1d9c8750766139c90b431b86362502102c20510d9263e4e68dda863720a471f831b116a20e46618527104a300471f831b104620944c78bc313ce2fca4c7c825178620945f98839198638fc1f08343060602e44c788250b62300c60586571fdd263e4128bc3104a2fcc71f831b104a208c4c78c0113cf44bc60486210b6222d454b8ac916ce302c4f382b710b2195c156872f1fce535492749e78c4216c42aa8a9715922bb45a58b6718162cb415b88590cae0c3c86b8fe720ee3ac458687bb11f61fc4846945513ce25e481a498f9c7e20e466183e106860c04a75805b00ba1df4abf93b103d231a48d8431b905238fc4c7908f114a0c6a847c825131e208ca1a8bf317864274a13862110d2292c66b908f1815263e41c8cc310463be471f8823104a20e46618bc3213a302c5f983f706ce432417283e10686352ca7580b909de263a864cc0116ce301432b88590c421e9c7588a9715922d2c15b8fe6931f18842d888590cae42ac4ef8d6b19be34244fb8a5f1dbe3454928886d2a263ac46a383a30522263a847c6572b2941e63d092049fdf492c7904e3f905238fa7f6cc0518022fcc6049295175d3f5e1268125070257848fd4d698aaa35a27d9c0a7018e023a7adcc8f00bd328e3cf92131945289690b8a2494f31bd453c4f3385763f92782cde704a130c623f94288c470adc1868c311d91149e3388dd482e3188c0b8868681d316c4074852720dd3be61f88125288219c4ab096209db73ffc9094ecb9f1e379c94b808e9d93216415b83d3061a423a71fc8231072330c7648f8f02c6059c0b48ef50706379c30c83c900b6053c0478e3e9d93208c41c8e4f19853a4615b8b669c9f049430b861b0a123bd47ff8651070205448ed8e3f9c6213b400d82509c6313a4126801c9aeb2ef45e08b91179a2d7c5e78d751af6445a6eac3f11129374e42e8861185135e600793289aef19c468bc8a91b85330e007932a94ff297c6b590aa801f003c332803717ba2f2c0078c2b1986301c5fd855517122a9432982c91056309431094e7219229fc5284cc3806e2fec5e58bdd0aaa2e2439c932d006e301a65fc3591e0930c6369914c955717dc76d4037801e199401b49ed8086482234ec3590d3a29b201bc00f006e208c4f68bd7178a2fd42d88b831036194c16484c7182619c48b48e312192399c2b58a51176227546b5927b093616524f6c823048619c45558cc3102a194c4f68be117b62f7c3d38e4f2a9927b640a881b0ce22aac66182c908b227b43298c310ad6209465f4c31904a30c24f6c653177a2f3c5e487a71102297c6b589ed2a31330e1648c6908b132fe8028c09278a42341c78f5b2ae931a645a8359055a05a47994c3198124f146a68b0c9557090c3388823104a302460593c51fd929fe4ea8d6b1fba1652520c8111d96202a4f6c56b02d2059c41182c9179a533c68b8cbe928320945ea47f186b617f4789456b82ce057479244cd8aca0b62258c32315f900de8488037048511462888552848720945c040379df220949e1873917e5003e06e81b91822003c1218451099a307c5c48c070d5620ac612838f18321abc356881507ee0ae45ee8bcb0aaa2b445798aa505921fc461394970f4e00141a9856b01b600dc3b3926914a2292c6818cd7100e46544418ff711f623244bf8097066a0b6201bc38f01b615545798aa506a62dbc19f87a705722b4433c8bb70b661bd40cf803714a247a4435923d1e8a1dc47f740378b6611f44db8a0d15561b6c0d581cb0d8a08b42268037096119e62fc8041019a36a22b5cb8917ba2c546a690790c3a48a430b87cb13d9133660386ab18322444613877911722e244158c25071e205415c8bcb15a22bcc5528bdd059213344b18d0319ae29448f4880729ce48f41e583d9003e3fdc3148b6f166a31cc19f82ad04ae10ac6a984310296017a266cc070d5630644888c270ef222e45c4882b184a0e3c35786ad102a0ae45ee8bcb0aaa2b445798aa5059219e43688b15031a52245db84cd08fa16cc91d90d7128248a4352861708d214b408786c50356290416e94e7012e23247fb8d6123d2261c555856b14ba1b2462e4a418572294452589851dce2aaa4a0c61d1eee15bc868825718d119e64e889d5130a294433c445181ba301c41580dd0486003c5c482b917ba2f2c2aa8c11184a21741c789a1104227145258963131611444a087f1184e21ac3b3867893e3) (ReplayFast.packedGroup 6 0x21ba504ca091699229645286711b85357e0f1834726263baa648cb3d16f232445ba4ca3811e11c633883f11d790e5609283f11e09023e1ca8037011e1c547038c6902d2049496c84710f7e51048e14471806e381c04783950cca19bc09281690e2a31a496c84711052208c32994271e0a35b47c783830f4220941c281a70dda12443f892352b8621367098bcc88e31c5400d81e70dd21efc782408f872a05a409280371c0e0574047871d1bce211442691d6811f20941ca866f1fda208c33286531946023c23984910892001c7ff92130ebe1e849e1408f872a19943378ca3200a381c96c8169024a3fb4a2080371046059c32986e70dda1e840f3875908e200746af808f1f1e1d740488385000e187499e8e5317c22ffc61190d317754cf66108bdf17722ff4869ce0f13a638ca238c4e9089611c40034ca3872a19bc7038169024a3fb4a2080371046317c33281670ca6434c00e808f1f1e53ac6f38091029e0e142738ca3016e001c3af856b0c3a36d428787a1262e11cc99e8e53179e2f849eb8d68a67b2f345ef933d1ad1394e42c8e5311014f0e8028c0b18122164440924594be487e6b580dc88e3144c23850d39fda13a41ca80371c0e05a4003848b0896144ca754fed872a05a4092866f1c0e00dc78287c90036487c8698d6c9cd314fc7834e07872a208c734801b0cca04940b48f8f2882381a765d33d2489381e4148ef51cb6381a734c037072a39a441188291fda1efc9d393b1023e199476552d397460f4c5b84f0f96c2485c2ca4e6990460e54329803710523c3c41292d3109a04940b492d7288239a2969c12502d251043e48d6c9cd33024a138e692b893c3e7f68f0f10520e540928ecb82d23b2c00e84e9000e460677a837c9d97059c0b48eca9fdb0e5409281691e0b3c141c14f0f8cca0e52734ca4b19ae4774605488b97c22d5c5b9888b1631393e7f68bc890970cf445b85f709b232fc02143959c9e00dc42593c3072a37ce00d938e872b00dc727884b278622cc734801d236646043198395266a0aac1f18dad1e1d0e56727803710964f0c734801d294611241ca803710961c5472793c31cd246cc30e92c5104620a437386ed0f420494412867506fa0f2c1f681e726164b4c6f9943f24a50e5601b884b0e2a393c9e18e692366187400e9181258a208c41488b30cea0e1413989a910161e84a518125089226ec37683cb07da079c985839524a637ca9e1c7bf201a4e9e125877f0ec1487e1f193f69097212c00d921f271f049481a52c5a6f63c2a425d2c5006e1c6c727884510964c6c0ad8ebca1ab43543f052c5a43e00dc7fd8e69258a0072969cc2916e22e8c1e98394a43f487c1268e4f104620e48068059104a141c1e581250c2e0e0430e8385271e31f290fce4f1046403402c824b10725584969801d1ade0f2c90f861d070a31f4412938f8f424cbc9b7d253181539a60938e6919294d76372880ca67b4cf45e64e5b80b6396a99ecbfd0b622f7a994cb9716ca477c5a44e69ac1e39a2727cebd07c6393a8edc15123b60072986c15123b53bf642f874d1dfa3a5a922d3eb17fa2f7c5d18b71248a1652962c449294542868058f349c274fac5ef8b71162e384c5aa4e919d222d2a390cc0b0e4230226bacd7516853fee3e486e69fdb1e945e34e0ba1422ffa6b6c6e9034e5642258cc031ff6302a0f5c6571ada4b1206ecbc317aa302c9f49082806f00dc0f5866301ba0fc47c2418f993612c201bc1eb107244bc0c780370cc203720c7c1eb031e19842f185a7063704940b289ba831f07ac332818f07c63af20c7c1eb0cca3fb441281eb261a063c18d93291c1650c46055329863607ac4128fed261a20a441c930b265e3af41e58df323661874a1f8c2d24a5063e396818ea61b3fb4412882303d64034125877f0ec21e846048c0b024a141c30b8381079618741c29252a61722cc3978c9ea44b1e849294fed904620945e1912f1fda0c6c5b382b718162d9c9ec942717aa15544e2958f14be48927f6cfed03d50c6e18d81ea93db22dc2fb8cbf067a27b2976c6ab0e9d493e37b8e189fdb199409291b31fda55b26f9cbcf17c22e945b98b5716320e64645439597be2f345548c2915ea2e8c5b88b55162e493c44585b7072e0e544b88cdf1be6200a927cba307a6493a969c6650a0d382e7058bae9eaf3d5c3cb469d91661cbc34e8c9f0089382e7058c00a57f21644428d7b1ea94a56ac78b66a4a721649295283855e09a4139837aa4db09e40e351819eee4602927cbdf179a2d546458b16a46b2f3c5f08b7316ae384c58c4e578ed2395a90bd5d716c147a63d08c0b219f21646be509d856e49b27f6d4f5049626a41c04fd1856e0c341024507aac20494283944100390c6e09283ed1bce3ddc78c41eb863607ac33680dd219e393a0f5c31b03d642726a5c09d05b927361888dec83d70c6c337831b139a179c0f58d8e939b0c6c33789cc946328c45e249cd939a0f8c6a5801b063626ec249949e98eb2a5c5648aed18e9352e4e683e303d6208c4e6831b28123ffc90b4aad8a2e1e6a0f5c31b03d6208c33785e70b4a169c2448aad049a4eba556c01d0112476a0f5c8231fa2352c4e6831b104a2ab4337831b28123ffc8f48fed049a3f5c0e481eb03513fb6ab0801c955b0c6c337882315593f4618d866f104a0c6c4e6882306b2)) (q (ReplayFast.packedGroup 6 0x79a488c1c90cc64cf20e4c8350391083e10781e6839307242bf9531039320c44138c07104e07248d9867106f23ba461781b912224a743078fa11bae13427d0c4492069244677481c90ce2209c95085770b4e2442774c1c90aee19c489c861b253a0de475288270c7618e4276848b1f42134438f8ee92c26010a89cc12306f2072430794310aee057c3388ea50c76209c0b0801d02ae225477088c31dd2520ca314ee9a79a44e20e4c827180e19c430b940d0ce2185c0e4815f00ba0de4413882d0c264a740b0815709da225444c848b1186516477483091da2010c37084d4a8b3185c0af8613253a522c2be808b09a2520ca2c41c98ce2185c0918379236619c43098617104e20b4a3a8253253a057c0ab8161112a226477088c30392522e2c385af0bea4fda0e4c57d0116520c0e481a90dc21b94268548386ae3892a3ad4690236017aa34c4e3003946de1208750a36746dc3a9c67123651cf639e8b828ea31d443a9546589fa13dc34254639e9a4fdaa2ed3cd10815166378902e8983130437454318916112a9fbcb4b25ce2102488d3cd25550de6418837908db209c60343798ce211b49fb8911106219c49fb846d0c62184c273855119e6055c35085af06f2209c95553f7a7ee0de423687c10ce250c478894e5092605946695455a452184c30b84e702363e2ca9a544f8f824e9ca7751d99e22476444853f78ce211b41bc93f727da15dc984d2290c2e124c9844c4d989a2da2a1dd5fd10814fc619d8302a33b17c48ce5159907a3bde37986f9176911b6338846d19e63bdc45393f09def11b43388cf306f25032713cb532926456477b446d88da3c6a6c6c2a71c4d279e2e88d8c88db279c236867106f215dc9f6503387de40caa07cf110fd62252236c83508d94b2e15481bb046128262968e1688db279c96583790ce206e44138c350c724c8c31e846d141222a41558dab1d361e5ca074a09907a2104afe86f9171e0c945a0446d904e279c31d83790ce230d4a1d8a0908da1f1c9a752cb904e0de4338944f23424b2aa27c827186a279c991903307de20d454e49e78ce20de4a1889e70b5e20c4a16544d91522252a21d3cf16a950c61bc8827106230d4a16cc01282e20f28d0c8a92341505e37c8baea7ef0de441392cb906230d4955cc2f10793ade154823104f22032504cddf141131366218b9a953b30cc420473d969a0e3c609466d885a54f42184579a66a0df21bcc8310e7a0de49078579114e19b479b87c5104e313431e93230c723e2c2a7876104d220340b286f12b6a169a2bcc3790e7a19b479b8f6302ca546a1bcc8310e7a19b41bc87c31e22434c38c8a9c86f31cf433692cb0c7215e41bc4db3824640d22bcc16102ca085481a8cf900364dea1bcd2ab259618ec7da88270e7a3adca1a83790cda18e4991861d0f42225446193f70b5a169406c85af0af239a4a0b8db3069652f29fbc48f211a15dc2d352cb8e7a19b44138617259647d40af8cf90b4e123c00e85af1dc220d4a0b43798e7a3adc1bc866d21a54aae39e866d236646de99183f120653ade336951b02be33ca1bcc6f10e7a19b441383790c3a18eca1a8eb71f6a46dc3d086df0b4a16bc73451b78c76209c39e8f1123b2580275bc82706f218ec39e866d0de23adc36f91b7180d1d4640a875086f31cf4336861706f21b7ca4f43798cda0de239ec73d2556198c67981611e6d4aae39e87c50ce23cdc44894e51ec6124494586e70e321fec0b083f30ec2473412481e69ec7313470cc7c511223cdc413863b23b131369658f368e7b20c439e86712556209c9fb863119e620b4309810f2596225444c88a711561e84a1a940102ae28ac0918c4d0b5e3d8c3504c4d989a36cc41e8c1f166a38645d04c4d8c62313422484e30dda15440f186a10be250a46128b8917424e245b75429a68e21029fbc82727ee18ec955861d186a50a43d087c3104e50d46038fb51cd23014a15c6ff175d50a6338873d21a54fde4138c350ce24aac41a882d259622643d087c327ee36cc3388827186a20d441692cb112a230c7749417980e503ea818840989b313400e5409854e10a4106827c8e7b20c439e4e69907a2edc5fd8c1f1cd230929e1cc21166e38645d14c6b8a8a2dc239ec6f10ce21cf43e18719112222a46354a9d82c20fcc81a861b0036112454e4c6b904e4f0a39ec8270e7a18c4adb473d904e1cf437886710c2e31ac9f888ab06f21b84603883d107e2a4441a938118655006a1a8d092c3630221bcc3790c2d31ae3388617104e1bc49558c35106a20b49f888c327ee1e8463553f7a86a3ed441e8bb717f6307c6128b8916a614fc1c78ef0a7e3058444a53e39a1252fc60453d7a89e2dfa9e7cb8b290a2e8a9e1c83528014aae413867127864aac3e188911132229c4548831186a20d40508c3d1a794aae338933d25554f0e1f794faa67b049467952ab905a4aac96cc3e50ce23af2747c1811d1d4aae41392359186149a8ebcc09287e54da8e1c48b09a1434e44c8161206a186c847c4490dcd3fb644c8161206a186c00d844928d13f466d994bf14a63a0c70c8b2c994b1f0c6524a8d9fa228ac6848a8d29b5071612a81c49fa336cc86a4e1387323f42703cb71079a25ba04acbd316ca2dfc585908f012a15124b7cb8b17462ff45b88b1716aa25bc5ef4d6d933a29449558b990732) (ReplayFast.packedGroup 6 0x48d43e191cf11322dbc61e83cb056e477c1bc8a3d1c36377432a90a69b0b309460c885b01162f2c3108d091ba24caa1f7c08b185636148a783ef1bf63af4a96808b1b8615546158fb521de20cc42095fd1c4e18845cb83251691389eab58a4b1c4e0fccaa64e27973a1aac713554d861638a41928ecf15f543be6158841061655348778d8eaa9b2e647148b0d2a930fcc9f85547973638a41f993f1161d453e6e18bdf17fa2e8c7918f73abb230226fdcdc32a5a022c61586711bf63dcc3e195472a3620cc8a755478f8621046a4953997320cb45964f7391863b0a75ec08b18562e446ce8f7287df54b433883ef1d7906fe22681bf0d8954de3a98bccaa6304941f8837c9be754c46f9553590662d3a6f9cb991b2a2d9a1cacdf3072954c641991feaa5b022c6159495a92a51d291acdc3246954ae3e792aaaa4357f4033550d84d609428ffcc3300cd3ff64198b4c9b8719c47fe889f1b853ff6a869088879f0e1c15c8863079e08f48ff8ffcaa1b41fc415950caa37078c9ca550daa1a0c944178b4aaa330c2ca8c935f0606033457c55199f96542c57d550d811631129f8c0cd27e1542e0f19380802700d4018801315852a2647b88c7017e2a22a7eceb9158553ee38f90d2a9ef1bfc3808b22a9eb30147cfcf9f165953ce602942ba856301aa77cbc30b8e2fca9acc2bf26b153a65bc85c716fd536e684898726b30e249ac54c396f245245bf54c1811616bc7a194f70b4e122484654bd980a50ac41e54b190662d12a55cc2b294731045ed549f862630faa4ac841106630caa45c3132bb151e66208c20a8eb2104a31cb6728bf0c645cc545990662d42a27cbf50de62fe29ffc1bd00bd30e618c8c38a7274a749c953fd9e8e2cd29f1cb6727970c646cb533d8626019a958c031122946865fa8c4117f145964198c3ea2932e1c71e8b82a27f2e044198b3ca0e32e446218b5e829710ac2189335234e09ec0a583c69f43022c7484f719d022ec2748cbc918822f12713cb7525f62cfa6c2cb931b3a18e45a24cf397ea1be45d64911906650b23f4d417180107f65bc81fd17991d4e0338ba306322dc21bcc9731ad60de4178463d811615fa31cc83317a9176e4198c048b0b022c7b8457f98564aaa1bcc1cb0aaa36142ca40f1907a035677b8bb10dfe303a045c37901e2022c33188a728bd022e078808b0f820de441387e90ea618f49918f8b01aa22a42bf40d5906a1d4c99180f101161f0431e8f8b20e2292430e8671104e0de44168639003a24442c285db01aa169a488c8990796056c1f98165122233ca2c2c89902b60fcc0b28585122317d405489108ea7022c33880f10f82515231cd44f01e115fe155880a811720d4338808b1d7615fc309408b8ce203c468b808a818b22a4448408b90620314045861d0ea619c41bc88270c72389c2ed928c9c4f3d346038d8fa0662d2a679cbfb16a62e246128ba1162a539c8e291648c7320b441386711b1e18e2062c83106f217d40458671104e03c43f480c50f8633cc02084db0fea2254956815b0b064522062c3790ce2209c07887e921a633cc06287eb02c238667d0861a8fd719c444c408b8ea603c441683c10ce2209c1bc87e90c26185c70c815f1d22022c0918161112a0c2418187eb0fee0d940ef820d227e51d2045c6710c2e0de407888270fd21d4c3098e190116161c2d78831021e20b47da8899079602848198bfb184a2e84a508e27162940ce6b28b0c9d230de4338861701e2209c3f486131c32022c2c385af1d2138662fa815f02c2169c44a88990fea1f0c95847538ce203c441891a1104e19c43a9932320664cf46c78e18a67b19c4413837901e21fa42fa812507e2475c30d88951f421fd426851d787e22262748c8311d21363e1bc85db1b1d03162fa80c4a273010411547e98e2e1fa27b1d331107d18e67a693e312e250a45c48bdd174218e45b74e91a852301a70cc585180d33ce2648c069223041c8a4804106bd18e62a28b148b0b3d34a1444c9a6624ffa233ce9123ad03c6233866319e6048c0784249ac2a2e02078c83501e2119c3318cf306f220c43189229104e17b431c956d003a35bc0ab815f04923cdc35086a3185e301c26488ab0b0a45249ff953f03be50ca31cc0f108ce198c6798379106220b43189229104e17b42c3808b1df23b540b0815f1e6e33ec61781b9092e135c07d830328f1119e41a84668af70104904446786f218e423388270ce22444617882d0afe15ec30b8d6f02ae057c60388950b4e230caa38ed1290640ba488cf6301e118e641a882701e219c44888e19106230bc2bb86390b4e03640678ee9180e20fc97396048c7324442bb80f10ce2386431c863b227206e41bc855309a2136c4138831185e125ca72889511863ba47a680411da24ff28d9cbdf162e2d545b8832b2b6144e677c80f086c30d841144911906a19c430b89110116161c2d7882701e220c47b18ee9985e4f2a488c3790c2e20b4309929d01e248a42fa8ef902be3d8c2d381b9092e134221bcc3d18662d4a0e4d2e7086e2bea078c1c90c62198c3098ebb0392198c3188613104e0de4418882d286a33cc2f68587106a024404589111f6a057c0c18ed5281a058435088990a8e13b400d848b01e24aec7748b53184a528461e8aa281e303c418186e101f6135a774cc33107e1bc437684d70082))) (q (q (ReplayFast.packedGroup 6 0x6fcb1183ef286615fe067916c87df086c01381bf0ce222544399308843719c40df80271e6e086c90743e58116336c249860910661b1400d931f03810e5606c8cd323ea52a400386c50892083e81e89fe804f06fc338802701b20de4a60911a804f19c40df8379112a3c4401387c711525304a4a4027837e4db40df867101160de40138ddd26c64a7c1ca83e51fd633e42d28ebb019e057c84686090c2e006c3888fff155a1bb426a820f0d890f961ca8671037e53041bc80271bba0fbc9b1848d10664eec7a083e5235e2db21f2d1af1c862d721cac671037e53041bc8027011637749b18395091a3fac67c8159019e057c846861709c619440a9815110824fdc1858fbf05c610a41058cb8872b3014a15883c86f305940b08e1919a5009e33881bf1e22009c3e38379072703649b38cd31dc235049bd4379837e19c444a889f298220bc54e43158ce20e520dfc1bf06f219c4045839319863cdca7283cb0f8a22445c48bdd17962fec615843b0c7a05940ad8b6f17420afc2af8c251186451c31085db12e2253437486e70a8a29440e58491162a27547628e0f06160c5404893fc8727022c1f28379037e30ac338857f072610ec48083e90fd61cf4a518bd68e7b30ac748873d28f246848a488330c4230ac41e8c41187e353458983411d9d1cf62aa8c132afa2e0c607885d108220f4740830b0e022ec459788330e7a2d344368d4d14a22c3c4ea80cd030215bc0488f46920319c40df8901072754b41f5808b185606fc2bf952d0ce218f461c87eb23424c1c3f591af22ca20f206fc39101be0e4a61cc3eb0fd63a4231ec3eb1e6d15fe0df808b0ce218f421d8c3907d21fac2bf4c398ce206fc31e890187ca0fcc370c8992396225231ec08b0dc20fac04581bf0c7a1b8461586710ff74aac3f5c8a92a511b8661594748c7b022c1f281bf185619c479b87c511220faca72816502b6230c2ed90510dd212445cc8a9d108250a41858c3903c253747a345db8f8a1c5c38c87fb09221d8494581a703cd161679b87c529ca4ce221dc3f31e6d0f9641581bf07ca1f14338889b0c790f963f58671043622421bcc1bf0ce20fc48d891d6837f022c61586711b860de41fb81bf17f62f2c5ee8c250c423b5c6618b89018a307c1f286e116a635349da43e5984a18845ee8c19183e48645288a5513f6292c4c2876910b62b445528b6f057e4ad499589d50aaa4adc21d41bf86f219c42c281bf07d236ac44c88a90f8d06fe2c28379011630ac0df8bbd17a62d845eb94ab235e2d144198900837f161433883e50372370c1bc808b185606fc1f785db120237ec5fb8b6b235e54d26fdc555108220f46fd86ab0df23aac5b28b5910661ce459d4eab90660c7c189830b1f924efc57d82ad05fe39a625d8e27834607b26fdcbf516d246bc7fe49019152210441e830b26620ab45b3831f161a0fac95445db96e2019c1898f72837f3ed46158e91298615542ed8901181e2db49559579182e1aac15f8dfb10824acc86f8767037e506a480cc2b1201176ea3c8c1287cb022c3388c2b06f216141f285db289a37ec41992aa9bf72db46ef8b508bb7022c61583790b0a176c480d52b10661f3c31cc841107a527c98345db96be1d64592831d108116161bc8dc30ce203142c28dfb0bb60fa46d58e270c722f6cabc8bf9170e24045a8935f27e22ccc81b8b129203365c6a683291626542c59946399b860de42ed86711b56389c7da8dfb0b0a022c61586390c421b844808b452036496459346e19f6a03149a787a107d2022c615833726be4fc4180860300861b843728833223250d47cf8e689203155431080c507ee4e2c5288a4b14aa27546b5898513f624048c78013108220f43809259163e2c6c1668739058a2cc421dc9d521a2567483a86b31b0a231c29e892b087518e68538b491082137c1948b0b2a162caa2edcdfb0b0a19c41bc80c50116370c6158ed71e6a176c0458c2b1b860de42c28dfb1dae3cd431c808b1856370c1bc85851bf63b5c79a90a7106615547da86210ce20314045943516ce300c4348e4310823aac5288baf06160c7418f844d13aa2cb4586918f0e3e0104048939b253e060426a8f4709164b7a853c83317e53cd633880c51e8218849c58a5113aa35ac420883d0de23ef475e86711d023cd49df4fbd96c20c4c5a24f359f920c2c310808b0aaa49ec8c7844d0122429c79a92e71f79429e062808b030201047a380b90b3211cc94f84d49e832d946ef8b489daf4b641bc4ebd96da0c4c5a84dfb8116370c6158dfb1ee621041958329162e542c59b4e2787d20494a988f0503ca3b5a6fdc08b1856370c6fd883318112a2647788eb119a2a2405f84749bf72dc46ef8b549b0b231c46688eb124a08dc1c595da8b0b19c41bc80c5011630ac5e483ef07d216145a1935f164a1c047a04585811621041958329160a542c59243ef811616149dc8840818b1f0c062437981160fbc1bc847119850de61bc83ef264d0de63388dc31bba1b1c04583ef17ba2fec5d08bcb184a18846c2899b12e2306442d855516a637445288a4b1a060de45c483f30ca9377644c88950f86230a32ac2b917422dbc61e92fb1d8a0f3435981f086f3022c61583ef1796370c6128bfb0c422d4c5d08c1910b6374452889d521a22f742aa92b71a0652843388d85133625c45798ad1154a) (ReplayFast.packedGroup 6 0x176e0138663114e22742ed8899281a1faa44ccc2118261bcc04594488bb7009c453889d1842022c5e686630bb6009c44e88a701162f344558ba317be1d4c44c888d01162f345ef889b166e0cb404580671799226ea85935f1f1122660458bcd17be1d4c6108ba31812546c9488b3690a354dc5ef48458a820a7c4b089ca8ff71bc436247eb804e198c30b8e190d2a169239ecc4118251b8615d81b105bd19c60138b87173e2db415f83190ce225c46f88c4301721b7e2d78d348ce32e1c9fd8d09130e19c218ac31516bd19c60138663170e2e7c9ac8b6c8c73312460945dba26645121cac3950de657fa1cacbc52a422f5a1c9c395072616d462683e518822db21f2c5b518a10e565ed8b9316c24c045eb439396be2e4418acc3725fd0ad6a3a820f978616d45ea41fda8be21020dfc1812c21031611f836c812b19c47614027804e20940138671011600dc04a87c511223cdc65280c5194605840b281bf0c2e169c0fe88510dd106fe0458027194619c401b80951e6e1f140628ca502c206fc38d86e90c2e07f67ff8edb21461d820dfc08b004e19c401b80950f8a224479b94e5092221143734095804e20940458027006e19c404a8379041e0e4c0458027006e19c404a820f0f8603145b38379112a22946518b8117320f941e682bf021e386466985a501722144a0086ed12e2072c17c4095804e022c01b82b50e36328c06288a50ce206fc44a83f311221f0c5cc8161079652dc94f8e1909aa4c5c37680411052072ca0081fd012a25bc95d8971225e477c91542b58ce206fc44a81611a3e022c01380370ce206fc44887c3018a22541f987a116ce328c5c082bf114a2e640b083cb1c3250044b8912f061a0bc40e586ed0de21c7418a41bf856a22340df80c5004e2284452808b194600dc338929b253e176c5cc83950c3a185c0af815717e650044b886390bfa20a4424863d9e2a041a31cd5592af607f43108c6b162d176e2ed908d25b640d22edc48b1abe4c5a1cac027114219c404580c5253e4a6c0df9435114a328c01b8395211a40d40878157173220a442488471e2a041c7da8b811c0e35b49c489d5242e42821cac71b0916211c26841bf856a223401388a1114a03140458ca3006e19c494d83950bb6187430b8007233206fa2edc08b018a19c494d87a1200a009c4528ca3006e2e6431c81bf206a186c30b84e32802194448c814d02d602e406685db10524bda2edd401145650d431e86ed1052078c2ed463da86a1bc438e8fd1278506fe3ca815f0246046c6888ee107820074225946900be357c0df4639804e22943d0808b018a50d45cc80370ce21b9470c8c6f02be0c1c1a38c050bb72a3460443e587ca2e621cac08b004e228406282b516ce22344528ca3006e19c41ca8b8117320f940878e190c36185ca008971206a138c15f83cd0ca21bb40a681cb02d602e417c43e5a86a2d9c9c48c08872b21140134315973250d4a008a2b27863f4460242b5804e19c4107c89907e6022c01b8fed21a506fe15a81c4818b208c013c20f018a009c5fd808b1796176c6128621062a2e2442e81bf0ce20e5406c83f30dc235445a9838f057218e43fd8b15013a08141858302872b009c5b78639004e0c545c482bf041e03145fd808b1796176c612862110ba06fc33887fb162a20cc5a9838f06220274102420f818a009c5fd808b1796176c6128621062a2e2442e81bf0ce23cdc3e2920f07960fac21d8ba111862dbc4a68389057e292c4c2836d04661d843bc8c06818b009c2ed8315011606fc33883791e2203145b780d919a6169c31e81b90f8e503c60383951ffe0f9424484b9206a1b14091820e818b06fc338802706f23c443d08bfb01162f2c2ed8c250c420c545c4885d0dbe334c7f580cf162a03143e38d77174236044a640c589ba30645fd8c250c4237740628c1f24321da45288a5313aa24743a6881b1bb64caa36fc027062a2e2415f81bf0ce20de47888bfb01162f2c2ed8c250c42217431e87c71aee2e844a68389079a292c4c2836f021e386231ec1bf0ce2009c1bc8f110f4230645fd808b1796176c6128621062a2e2442e8ddd018a1b9436f848d091e307c5db8c07211a40d490c87690a7e169c0918a531e0e18249bd8e830e061f8c59a829306ae06dc11443158bb63be418a4639804e301a2edc0272111109e3c7880c87df34244c396172885086e38686e6804f06fc338802704363be41f781b90bb60fcc06c88950dc2354466985a70c721fec39e84b906060c2419f842703d205ac0d1811b209a1b1231cc08b106d176e1f7821b004e19c40df808b0c7a1fec4398671004e0fbc31e85db07d61fac7d088330c711fee77c808b019e15fc66993092b72124a31ec3ef0436009c33881bf0116176c1f587eb0c7a1fec439d609160a171c58547fb804e19c41f785db07d61fea39ec08b0c124fb231ecef90116033c2bf8cd32612124c7ff921326c1176e1f780270ce206fc10d86e129ca059466985a7092616bc2bf942887df009c33881bf0436022c79b87c502ca056c0b091d92166334c2d3861b0c2e1824273865102a24b349bd83ef1e86011c6d0810287df07848e4421b8ce206fc01383ef29ca086c0b28cd3092615fc2d385af07e60faca1443ef905606fc33880270436226c61783ef01b2375c2d343ef8436009c338889b185e)) (q (ReplayFast.packedGroup 6 0x48c112808b004e198c3e78e9508e2025476a831488e3009c3318d2d02ca058469a8cd30c36178492343cf90ba2a32112c08b004e22ac4538123044a176c1e78bdb17922e7c1f98067064a0cbc5a893f116250f3e09182250bb6009c331843b011622ac1e784708bb7009c331843b01b216121e7c0270246089445583cf0bb63124192832f12022d14aa48b068c7320cc56d45db81160fcc6248325065e2d0c9f88b04879f009c331843b01162f145eb80672a8e57f2112c08b004e227445588a702463be411283cf004e229c455808b062a16142ed863916d1176e0458027114e22ac18a85850bb62e6c31cc6f32a75176e0458027114e22ac44e83150b0a02e418c85db0c72217415f83cd1be22a344b84639804e227477c831918922e0a2edc3190c71161601386631a6a334c2f086952452124a18ac31516c22da44808b5e862b0c54238cb930e6e2e4218ac31506320e52112c123004e229c455889d01163be411283cf970e30845e48b6d173e217418c86710727019c5ed42258246009c0458663079e44cc1128b5f1d022d72112c0271156227477c8663011644cc11283931721089601386632266022c11282bf0b09089618c8225004e198c79b83cb0f8a11c404580270cc644cc2c2d385188508960138663226622740458224879f009c455808b079e2d845ad8b5f115627fa1e7c08b004e048c455889d1df2198c42883cf17262e4476e830b268e567c75c8f370dfe2e3c298c16502b617e471243cf81160c641e782bf0a4f2de40338b7a879f0c6401386631e6e0f2c3e283cf1b2a2dec238d14725fe25c43788d7f1f850f3e18c80270cc63cdc1e587c501162de45e191470b0a25c493c4379856e4caa10ac9590481050e095814283731c4c6034123804e198c091889b0372048c293808b1986022c0dc8bcb17ba155409180950a4e2e2444c8fb5184a306401386630d8e224476a87c31742307c1c4876910d629445258a571a0625cc4708214824706e460c80270cc6229c455889d183e2e846128769079e1fac1bc810f281a057c091812519a62e249bd93891dc22dba1e7c1b91832009c44e8c2510b6229c60f8769011622ac5d08bcb0cc62f742aa8471171248bc52883cf18221f1c35595b2879f06e401388ab174222746128c19114e307c3b4808b08e22e249178a531d0629446818a4b07122f2c5ee855510b62bcc5688aa50cc6176caa187a10caa2cd414e87e30a620ae468192fb20ea1acc1e7453183724caa1e7d17520ce2ab416c83cf0a62025c62b465587e6078c9c0935f162a2d4c15c8dce8bb71b1c0dc802711562e8444e8c251832229c60f8769011648bc52b88e1149629444b98d0317962f742aa82158caa4caa0dcc1b9004e198c44d81b9004e08545ec80951daa2dac0458bc70b6a228210ac1b9042a025401385db1daa2e4a2edc08b004e176c76a8df28bb73b545c842158bb622940dc8215012a022c013866310ca1af47da896f177a2dec5b08389057e0f345468319133610247148c4302da2c1c2e58d7317512a36013866329b525be04580270cc60fdc35e896f13ff365444f91fe92df41c4a6685bf030635cc5d342158bb622940dc808b004e198c44888950f860f2c10a8b7b17b602540ad838916c23d9418c8c4325fe294452b85af299a1bc4380897311c24c6c3518b2717aa3f0c7e08f7703960a4c0de9138842b06e410a80950b6a0fdc5468840842b009c33188910f8622541fb808b1d862f245af907102c205940ad92ff0b5e5334380931b2bce1a8c5928041042a18dc085810506a202d2452c1b90a4d22363b6876f11dd1cde4808b9a872b019c0fecc4917ad06e60fe81b887273a045c741fd8fd6009c4538663281a1fac01388ab0cc60de40af81231a6a334c2d785e526f63b84a1441b9804e229c04581b9178e305c5ec85b503fa310460641fd804e022c5e388ab173a16d46218b6b03fa4d14196950b166107f60458067178d06e623880271156229c04585db0cc607f45de8b7b17262f6c1c487691eca29445298973141a3a0c7148e81160e2ea444681b907260e545eb873706761bcc041924f2ac655940e58293251d223601388ab172622341928319065a2d145b08b2707e64d7a446c027114e2f6c0458bbd1d022ea44558b931c522c1c5bd86631a1e2c9ca8594fb16c2223415f9389030625ba0fec0271156229c04589ff173e2e442da88a5011627fc61b802711562e442da81fd06160fcc61c8b3f1f960cac0f1937f160130e69af93f118672c841988b0083fb009c4558c3316b620cc0fe4c378116009c455806717212a7614b88f693ff009c453808b13fe2f2461b8325065e0c641968b5116262db4599950b153930de01388a70116019c5e44aad85724bec16c8097250127fe23889ff0bb52a769878eb893ff009c04589ff153a22ac45387c727220e4a54ec32d065e0c944558a8d07e65462546c319113e30ca4ffc769004e198c0458841299a16d42df8b79174e48bc0c18a5112e631246878bc5164a53eca85888d16be0afc9c4896f9be2043c05c816a92c348b476c87de920316d462048c38ee246f2452cc41173522866218b9c913f20cc5b34753978e16d45ec45db804e198c2ed875311370de469647538bb622640458bdf179a009c33188951d860fac3a94899804e198c44a86351add) (ReplayFast.packedGroup 6 0x206c73d4c9fa43a3352637c54f00ba0aba635cba518a3009c5ca4c4d8fd6302a61cc23d06d930de82887bf09d61d7a606cb17174630345b84c17a0162dc2606cc2927d639dc6b88a5f12e635ac798915a966311146dd4aad8cae351c6609082951b426c01380f494b72d6c9038b7094070f2c1bd8a01a13232846d340f581ea2efa36cc6d917bd27fe33490da92df3f84aa58aa29203379c94b837c91ff3b946d38882914b220c5ca83d316c5228e0f18cb8914311dc23d8c56913b19a481348998d621dd23e2c6b313851c3e1cc88fe8db32d845bd938917251b0622484ec890b34247aa400b91ae26c42aa906f0b2a24540058484883327c436c426b80820d5c35f85af0bea17a42fc826b06ae060420c82a7097609dc2194419814e1b040e384bb082201041ab888707c6093c0b28181020602440b0816907d609ac79481e3018e1c3c3e2815109161b9c9c984d50f4218542268fc5079602845f6841919be210418993b9242e15c2387c09102c205a41e5805f016a006438786e708e620dc98a88991f8a320c6b74899a8a2302c90f940a8e1f1e84372939309aa14546da88790c2a3f143878418910f08bc11682a7038d1b061f589f107ce0104338826b1e520f2c0638357014e06040b283e302d2058400e810325761b040dd8091045a017c41581cb08ca1b1426a904d08e640d47e2870f12e2277c52e8f0f1f620bc4a3b8c268f8b06ec00e46c1835609ac79480410ce20f2c0638357014e4aec0c081650206024400e80a500be20ac1e3843304161b0405093950f421f2492684e71f8a106466f8d3717da0b6c28693b8883329744438c2728ee2102135c0c700820d5c05384170832372411784bb0d7e05941f183eb02d205842d785fd0bf217d42f4810321ea22ec135882b038d19c6245846109a909ae04881ab00ba01640de80b500324c1426a84730dca4c5427692bb0c360284135845d93be0372135cd3705b6540c5f640c780820d5c05382ad274612ec0c080c700b209e41358277037a502421986bf02ca17d408180b5260a117437284bd1d6d117626a87f51f6d031e02080a7055a0d5c9d184bb03c2031c0c08dc900be071c0dd903d0916118426a845d037e10cc0b2814f020511763fa939883770d5c0528670818f016c02e8549038e11943cb935d09a9029e1ab8041018e22743e3871f273606ec15693a30976060408180a71132122c81e41bb86ae06ec0538670837722740dd805f0f8e0d5c020871f2736117441987c5091628023e2c7c706ae010438f939b106628043e280410f8e1c7c2fa85f910664e4ca1841bb8f8e1c7c0dd489d818e0d5c05681871e8d1f1e41980c700820d5c0c081030f8a17d42fc85fd0b5e1f1c44e84bb11360b841f38e8e913b0ab4617940691370d5c0208e69045d1f1e39880570f8d22661ab80412596017c020854909aa117622e801c8f8b031c0c09482837706ec15384ba8e67061c78140c7819e031a041cc1f1822020c60c40c7906a031a02bc02700ad031e06387330e5650ba387ccdf177e143607a877f0add03d62aa8bd081e736d435040c78e1e1c7c1ab8041273603cc063816503020074781848b015a136426b850d234e089c02f40f386ae01043e2871f273603cc8d380c7003a122c9ce40f381e61f1438f835700824e6c07a82e3018e059400e84290916082c376485190662f923f5c02717c91f1e61790208f8b20cc2f485f50bfa1f14398870e8f8b30bca10477fa2522fba39bd1a7272e017a387c0cf06ae0104387822f0976068c76881ec8e1f20a41568833185e544235ec1b503be08b2338c0c703023d1a331ceeb0bb7078c9894585804e2df2238c32307a6456c21dc97322a90fc65ac926916750f965c48fe116a50f3e4138036837306e49974225804e167c7fd41b983720894330883110562dc487883e4844b06e411283cf16e22ff45e685c707cb522c42043cf905606e2112c8310373301c60483cf044a20b461781b8879f20b44178661062b2f0c5ea950300cd08964168c050ca6009c0dc86f128563e7c6058c0316ce2fcc5e18e110b8e297c420831f161a0104112848d0bd24462112cd6b17862fcc2e380dd0f923cfa0dccbf31b262f0a091cb930b6a2e4204acbf317322d9c9e58bc2811720b46044027862a048c01388a3012a048c41280270116048c6518663006e44ec41181b91f0a228c0b083cb194a40d470c801b0dda50040e581e712e220a464f92bb225e2d9c72282f08373009c091808b0cc600dc652870f180a022c0138123006e44ec65186631046329445188910f421bc438e870f286a500451590d4824708940dc80270cc6048c74a8471011622541f88d7883730894013889d07ca022c0918663037210ec2ed8d7883730894013889d184a0f945c4885d11562e840918b6f079a0afc0dc83cf0b0a2a3405c80cf12e237c418bc31716290f3e0138225113a0f940dc808b1af106e601381230cc63cdc0b081650372280c69a41b9844a009c44e83e5171222ac5d08c25114e307c5b78123057e0f343e283cf1336296c59a89710cc63cdc0b094e517ba151458a81b90dd2072c0f091df003a3ecc5a941b9844a06e21f2cef90245089611283159daa009a112c123044a0c5404a80270cc63a54238808b2c1a0f9232ac77f1ed2202a1f2cbc917b6303c1f28b6c862b)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x114308c66f2081125600b8829038e016405b92cc84ab0d6438e88b7197e011412a8230844b089445b820d004e208c390827d8cde1b62112c359041a00dc38e8027011e208c8f188571abe09f41128611070a125436c4225844a1b6600c8db2892b05a40ae842c84fb0d6438e88570032009c65f827d287a3fea13ec2a71eee47ca12ad3211f6508368f18027011e00dc907921d181635140e588292576208c1068c1b162e30845b8952316aa1e944e6420d804e023c7d0801b006e48746a28255240e423c33291e3241e1c746058db910461e54a1a8829041a09f436c88b7030a125486084308db3280454a8e0a84fb20a441194350f2a00dc38e8fa11b72009c903908f0036483c90e8d4523c6023c373848b1816199412a820d008a42dc13e823105261254500907b18b6063c8e2911e892b0a9c24a427da16e4aec38e91e303564c8413e907b116e3eca13ecc5b0732063c72e420d804e023c41191e306b2083410883c1140209f47bb8615021e1b646488a9520a642da90ec0270f91483e01b871d004e1f246a452078e3a1f24900508f9046009c3904fa1806e1c74013801d03c23e82705cc9116f536e601384e3211d184660594350c2236e49f246118c223ec26dcd3eb10d6292c66b92070cae382c6dc8b7ea40f2d845ec8b7b2af61e94471508f8f92423c2765201891e1b9a514cbbb145230528f1d1e3004e208ca1351ff973a217c5d251f5969e217c5ab51e390463eae7d58beea3b30aac136905ea3af266c80051cf8ee60e6c87451cb97462c5c5b88b5517fa2f34b0e8b8a9c8b04641c14c9b9936391459f51c983c232e28dec64919d146c61558e9aa2db2e541e88b7ca2cb2fcc6a38bd49ceb4aec5ad8e7516b1456e0a3837ca29f2e3415c8b56a28f4d045f44249849230028a2c5e7227712346b6512997322e04a5d94bf0712480288dc18d117210ca883c80d08462022630c51713523182877cb1b1f963f241958ed115f10ac621495990561436e0368b1ea1ab236c1dd92f2a1a706342fc86a8a14f22c443c50a1968a2d1c32b802716ad29fe53f9274a1372e5c5ff8e7d16fd426625b93b2a1130d149be507180364cea81ecefb000d40de00b87c923c540860ad815906112a564418d7b152932161cc923298f731ec1c0498d96922f4c5858e85190a2632630c37d18c2051c02f40ab81560072807c2b7247132569148c9500393ff678a89009fdb09341c04e318ef24e9c3af8761276238c464a94ad2619369e3dd83db110506ce0d98da72a7d3fae245845f09a13f6ea3f8c249523123c6b645c195222f7458a85c1176d3f460ac86a09f872c4c2e78bc89f6f553c7db8fc18b5e35b2439c8732a493edeaa7848d0b9b511458a8bcb0b9a2eda1d9c50b09d60eca127c3e3049d3ed69bd8ffa8c9b017c32682a72b593ece7da815b1f6610aa7dac4331f67082c7d0c7c90dd13e167cb8f3a9e8316b42d3848d0c113ceea578840986f1e9460f47578e320ab411443b38eae1b9a0bfcf850f7e1c641d98f3716e6309c9028ba5101205fc3af851f216644ac62143b38e321efc61b877b0ec21d7c66e86e703c20ecc79d805d1e813cee38c8c370ef61efc3b0875f19ba1b9c0f083b31e6e2dcc61388af174a0c640bf805f0552203428f90b3225621021d9c449003a016c02c811709d6428c32083b3193130de0bf88bf1f0a1c64156880102fe3cdc5b987bf184e20342a780c721662c6479d8be090031efc3be880d0a0a1d7a0bfc7190f7e05fc4008c370efa152c4064c3782fe200438c8f85186d3e2608d8618986f1efc40686990d22515461b48018ffe0aa43df88011e834ec45f8480185521c643df805b1e821d7a0bfc7bf0e3205fc37442138efa152c404417f9e6e3e2415682a90e3208441098c2716e62e9462187bf02fe1d7c40485051e8105fe2d78f8b100205fc35386a90cd2059c3238151020653327a0cf4120a13e2638c87bf10163e163bc8c0a9ee74cd47b4c3e3085d32a67a08ca921464cd41f18c809e833bec2754f3f831a17e4a414f3783c61c6466e4cc98ac221945ff8d6f27a627546644f358d4a1a8c2a686049e6322c4674842c9e4f30947298c269e2310b421881412a793be60138bea9dcb009c5f64361a2720d8276ec26905613b6e19d90129db31f0c8594d818bf201046c04ed783061a82767cb0110660cac59f4e2b8082409c0ae8e2a8bb7176c6964ec5819e32d2755c0310066496c55c429191020a444424e958e2a1c740364d1986ae3462748c5bb0d0d09264b982489cef0f2c8094e6980824972712c76f073e3d52703c76d1d5d37eea32856c9be700e48834df187c20c226eec5ed1fb5370e19291549b571e8474b4da784d208aa6d0d0811b2b416c3434d818a9a1cc426c4d7f856e11c2677c72f19dd35e62fb8d788e1f0f4c18682b70e1d35e63968fda8dd71c4437546c38f0a1b0a2adc55b0d62270a606c67517be2c5c2de8c0c9a5717846954d7782a6193a6b9c6431e4d35be5e78621185131be5208c6f26d535b62d281670b5135460138baa9a834c647e04d2d988e123c0f18d41003a03647704d1f94be222265fc8b70bee32fa393c9a902a6144c223872700bd2896b038a249a23009c5b18b9517d62fa43e0900e99a72ba40138af69983195c652cb73004e2d8a650c8590f4e1bd42dc8c9f0cae) (ReplayFast.packedGroup 6 0x2c35b884f00ce330a4e6cbc90726307a08ec11d003921c66e98fa51715213e3c28f771df654723fbc5a70b5a178424946b78d6e1e1477d46b78fee1e147bb800b2a3a1adc3b290a300364ce23fbc7851eee1fdc00e866524511fde3c28f77209a047478c400b904a1fdc332800a8eb7019c35d400b804e1fdc329904d0f061d9c427883100162fec6138bcb24a221645258cd70eb6009c6138885079653ac90a400b9062213c01387810ef222ec41987f70ca61e1482687830ece27340058871257e308ca118bff1b261bcc3808841182a2ce4a3b8a852aa121c608f81691a51002e826811f079634a43bc8783209a1e1441987f70ca61e0401388bb109e20c44e6876710e2292c52a8cd713f6002c5a88b571692216431085c71b262774440487190d63d544388d6f18ed002e3bc8783209a1e1441987f70ca61e0401388bb109e20c44e681290ece002c5038c2317fe38f460a4a0790b23d545258cd71102281c41f8d97289d281e192831320fa5744983400b8796194c50388591eaa29445258a551ad6335c4fd88810f42002a503c0272846210480d830b28ee3bac59c400b89be2164440829100162b3c5fc95850b8e36746d0400ba9a23a043d5800b0c42171c6c989dd8fae1a12005c6c709be2b1c5d6915718563ce45e9831300152736013876717922d0c5e78859139a0f2c4ee8f551496335c44087a7178a2f041e58027179e44445828a0717220c941e98f2310822d7c5de90951e85281e99a8759030e48324eec11f1a5127360138bcf16864afc1cc8b912ba21d648178701164925be0b49440909f20cc3c087f7209a2ff46129063109e2d5242acddf16e1213e8d78b710eb7047c7c783ed02a60e0c3ad8f888fef413408f87850fee00447f647f7a09a047c67a878123b63252171c5f90bd22fe41718bda8e4311848e146d9831a17e4350463d903e171c2b7461187c227bc1d581570859053628b842d0856053413a805e8b473be49f244b1a6ea4e62171cef90cea168c2fa9585096230842c49411179212648b98c1f0b76036c5788acf18464f9445d8d9310820c2c3088b6d0c7a274452589f30ade21b4748809105a60e140b68b511bee0b8c05393508c7b335c4ee8d1d1d620a4484186cd001518468b98c1f063a0c4c59980a716a1168e2d18bb522e6307c59987051b351806430927e8b47168c300816f16d904d609a813d1d2118068b98c1f0b76307c41e884129e60c4ca2c45a3976a45cc60f8c0f0df2366a258cef9252510ee21d91de892b3be461144718cae274466f89d519ae34744fa8edf0522365216bcd5905ad11761a485eb204e312c2388f9508b911c62f58a06876f0edc214445da6f6168c77043ef8d8e0f3a12ad43527b20954a848baf193e39646074255983a28a46114253a0e2221a10ed26d038e017474d420b981a2ff20c7cc9b15fa2cec1918b5a811f2d946608b60811b209c00bc037002e082c04687a10439023601b8017004e430c6af808d011e208c8f182552616063a10ec71d0dd21b9c0f0848b003a15ac36c420b806e1c741058d49002e0d7401b871d004e08742fd930b030619944148ffb1c32057c31e421d804e00dc00b827d0416023438e808f1046478c4148c0b043a194c1298ee2843b009c605900514021ba437381cb08e61244224821d021e185430e8d7507de297c52e89731a124ca455694b487df302c5009164843b28041f7845c8417023400b8037004e023c41191e30f42082c985821d04a909f62f580cf1475095660588ff04a729746849617181108761ae8211819a3412105c0371abe0234013808f2186063e41191e311fe500452e40ed8cc22a448468d34811b005c01b871d004e023c411833d011a17ac861912f14da357ca1a8c0901da1e840c786530b4a169c247908c831f3ec47288a5d2ab2342493440ed806e1c7404680170bd629b401386e903c209f47da408d9046005c04680370e3a0cf4847408d806e1c7419e835d116a0ab496e8c690c2e055c0b08d18802f00dc38e88231052005c0468359116a0ab4076818f197e31a496e861702ae0584218418f94da1a7430040ed806e0ab445a835914da1c742f185e725ba01145208cef0cde1b94717408d806e063c3088829031e082c046804501da087400b8027011e0aa41298211035102360228211105200dc0c78d5f002e1c74117822b011a006c3378225909e42342d3408d806e071c936805d044a178c3308d35011a4b12112c30b004e023c50092bb1046478c6fa92ef2c2e3a6c73a8d0910aa3402108c037105208440c740ed806e20a40c7871d01da08b4108c1e1041700dc013808f04fa4dec6b685e3232103b600b8027011e00dc414818f1abe280438e882323c6082c6a287a10fee215c2f18df525de03b4b0b418f905200dc38e8027011e208c8f18211008a063c1a381e3002a371c8388271038d063e5a58a0118164aec604818f17222a1c5728ac1177a2c142388b5e831f4aec5cc818f161a2d9c1cc809d1b9e48dc4b78d0317b21ad45bd4211904620a41068017006e1c74013808f23c646442fb88b30a9a215c6af82110f4223fc3328c0914ba1a7c684861d2ae1084637482111021083601390c2802f005c4119435004e023c6048c0b173212c49688b80802f083400b8829006e1c740138359044a095484784950462)) (q (ReplayFast.packedGroup 6 0x10c26cdc9cf20dd327e64f8d9a9937326c8a34d9b971621c40138f7e9b2b16d45bd4d858a520a1447b4b85908231245c28b82995319a48bd454388ae3c342a143e987d20cfc2154b85a9d22de42e78aff042719a40678d2a802321ec4388243171216d42aa8cc519862d641e580110cb6435c4408b830f421eac3da8841107a2e1c5c2830b0de219548288213060232a402f4011998a0fdc56f8abb13260f2c43d887104862e246628cc30522194c5be8d8506162e044199603031a10b42188f1104e600426c2c24300ce2e226bec8311af935be3dd8d6e998b090c5ba8b89198a0c9489f4cc5998a35f60338b789aeb1eb46b7c3d51105330e6618d5984862e22661ccc31a532de4662c8311701330e5bf8b59198a330c2e38d651679331689f8aff0b8e21041928ed116e9330e4198b8099832e2c64fc82b1701326e01394509923365c5bc4c858bd238aa44ac66b112931de9348c39a34645721ebc2bf119a232447d83d7187131a64318d84989f21647f44c4ba0d2331221dc30d0875303643d8eca8a1b15842864b31a80654ca556c5b1155928960138a24952b006c5984a3b856e39e2514c8611b4d281e1918c8493bb048478241718b9205c24e6c7bf1f710c6e0139422824f009c9d4411782ce0c6a00ec11700390486090801c81af035c00e40a5814a0072054c0a9003902d6093801c80eb01d400e4019803202d24bdc16d0d4125ae624883f0df62cca1dbc34b076d21560208c4e8667492c5e641bba5a630a20a5c01b092d002e41988310296009c3c081fd001621c43b381bb066620946128b8917f62d4c5e58b15071e0ae44b58621013a35345518ba117ba0c9c1888b3516de1f5e1f38d2c8aff18846ed4333866606ec013877900162094a4b43338376052c89a932d004e42fc0fe8333104a2fea199cf4f0ece1e04005802710e207f43bc95c914aa27ec525898519ae294c7418a5113aa1e0c3c291e703de036c363904d0252209460f8ad115e62e241998bb7008215fc7d48b6f068a4a246e293568aff009c329857f27a10cce31085c50a7e38d4868868d0cb20ccc3d683db0fc609fc8ae433398aa416c49183d1022252120ddc14b004e1e043bc81fd001621c482681290f0a1e0c3b381bb16a22d5c5aa8b49167a2adc5a18adb08b2494431085c71b2e479c5258a5519ae27ec6c98e81232a459c5a088f712f6215457d804106662cec6218c5d20b61f5c3464333861607bc17281e306660fdc9ab48559c520c7c59f816f167506ee01381fd0f021de40a5800b10e206ec6148bfd179a52442e388551ec2311c23981e3068a176c5ef8aad079642220ddc1fd0296002c0dd8b7916fe53a46ce8d9720362dd41858313163e27745ac41bb804e07f441c814b08b206ec439884125ce0c940f18dc51d9d06ee3c187850f02052c41c802703fa11648f38779037616bc7a18c2b0082123488c41bb8296009c3c081fd08b227343c1878523ce1d9c00588710ef2572452a89fb1496335c8268841107a0c2c18983250dfe281c4ee8b7306260c2c4ee8b652016465484081ba940f2d6c5c781e300824d5a0ddc32506260c2c06d812913ba4efc55c905b2176023c0dd80cf282927761f38eea939b07f43bc8bf9179244448d785c71b3a2c4c5b68b9f122b0f9c35bc1e32111052e01387810ef207f40058871209a1e0c3b386b71062052c5678af11842308c5fc8c0f170e2d445e49585266e49a48d785c71b3a364c5288a4b14aa137c5b68b9f1dee27546b58cd713f62c4c0c382e3008243446d390811c5a24548558bda829720e40a5887318822c3c6b28b4c829721c43b380db02962e0c5e28c13182a2b2c57784c717ea2d348b492510b8e46bc6c98a51149650ec5b486ff13aa35ac66b8187176243448ca9167008224548558bd70bd238b20a5c6f329fe27343798839117621c43b389dd140e0f2c0a5830b06ae1164a2b94ce940f1e9c4418d7d14ba55646848c4124d24f5c2e38b4293bb1e9c379956710d63bc45258cd71882220433e909a82971d9c0c3814b085a0a4c1c290e8939b1bcca2546b78ef21adc4128c1e8d6f009c3c0877903fa002c35b8831006e330c5e58c25184e2e246088bfb292e2d4c3d38621071e3f6c92988e306ae0f2c8098b6e8d6f20c435b484faa4653e235bc0270f021de40fe800b0f0a1d9c01b8cc3179630946138b8918222feca4b8b53162a1e9c310809d071e394c92988e307ca194c1e58b6f06163bbc93241fd906207f21c8cf77207907f64278825004e1adc3c08779001621c4826876703fa0e446108bc9183e303c5c38bdb282216d4419933716a249a4192832b057229445cf8b131ad627140c5883d0d963bdc2cc85f90172520a1c8c84f0d6e002c66181fd0616213c41286b70f021de4005904d0f0a1d9c1c88b83178a304c5eb85550b6a4fcc740870117622cbc4198c3f287649a4195818b14a22c3c4ea8d6b0bf2520c78180b9012216642b88473089a03da1c8c0271eee21c43798391004e2f3c75c8be087231bcc33a8767139a0e44a2449cd8f4e1bcc5298a4b1d06335c62087df110216bcaa7852d0ca6535a1c8c6f32ade1d9c434839124d227343148f5c939b1bcc09494b113ba273475c8ae493bb3ae454349cd9d7225220fec84f104a1adc3bc89cd140e27740fe8bdc940f2f2c6248bc493bb) (ReplayFast.packedGroup 6 0x39742f38bd5068e0c3c5f98e7510520d245a583031ba60fb41214e7597e636646034e2f975e179c5ea8347061e2c3473a8e2e9d9f2fcc4148b4b104e374c35a4e75868e010c5868f9b0a9a39d473c8c070bee22cc413901f02ba4e942374e759f360d1c0218b0d0bce2f541878e751d9739846034e798bce2f541a3830f1cc139d62a685f71166209c73c4e5d9cba122c0af8e749cf3407c6da869e9ceb059c81a8be49cbb179c1a3830f019a010c5868bd51f361c5c7178d791bba301c72cc067178538be5f985bd10822f9460388271b65179e06c8347091a0c3c65a85a9178617842f3908517e50d1e1a388a317a90d1e3318347180e0d14586830b1cc1387651f8f9a86d71264420830f03c60dac066908919ce0f9c709cb4b064a2e621b5c30f06163e6c5868045065e4e8c5cc40e38e0a2cb45b38f9b0ece210462195031732038c15695a511720daa705c1510ca137de19f93ee9beb1f344054dd397ca374c1648675004e11626e9c08d17c937161878f6294fb370c7cd8cc30e2a29f26e1cbe51b67009c4148ca3002e11641214d918ece3e6c0c288b91b22204c35482ab0c8d36467cd8b2d061e15346664b85844a2f543b38f9b14fa301c2a68baf0b7e22e4902830f1c3a2cb253ec2251f3622e43b38829067a209c5a58b0d17862e145d78cbf215e29f42a685a11026090c20d8f8e970b2f0c7cd88291696126434e885b8b421ad61218ca317c91686596830f17aa15542db8c030eda1dbc42d8aed152e2b241c782b917ca07dc4ec802712c6340c3158c0b18e634747fb86b4844b3e6c45c8669170a123c6c885a11b66301c42b822517c936ce5c28669091a2ebc6c880d916ce033c58685d71a61364643285a713fe16bc2f285d9180e2c346c883e719fe20da6c8cd3116cd2e163348f0b180e16b489985a5175e17942ec80d9161a2d9c18f8ea117851f1616087c494db2c34796813516ce29b45c2830b180e35f418c950303c22e640dac1b50ead04d61a2813494db2c34601885b16ce3644603930b104e0d74536912f278a2e642d38e13012205740834d91961a3cb42468baf0b4e21042e8866917e535f67cd8b0d019e123c185813516ce2e14603950329ba5314a028be4970b17ac8978a6d061a2e623c4cb0d019e100a1b5c36b1025100e67c8be4826b034468240e398061db43b78aed152e2b245f98859278e038c09a86271102442c475413597e6038c3108bc31b4604d41fcc325047720d45a5413597e6297c54b80e30c4e16fc9e38a6313f6544c6018d6b09323694a0b8c0115921bc452e8a1b0a02368c187830b1f362e64156813501b61dbc46a893100aa2704475890910b2442c0bb868b0f12129458f85951036157411d84f4826b01146e38f8481c7368c2df93c717e621641fc8a5f14ba298c6b58d0913f6369443695130a721a1474884a5152e099c20181350b362354071913087f3368c18785bf278e2fcc42c8f9b0ece221444087a107f21a14748852d07fa36943788b99055a20321fcc85917e616fc9e38881170a22141488da3061e27dc4fa89d51a1221b460183f9173235f47e98f8122de2e045a588350eb135f63b68b1e970b1ed46014b1f98061dbc63a430f963e2e14596830f180e0c748634d5b9b4a2f52694cb2d1b222eba680d331107933162da95f6970f17e48f2430f970e2cb45c28b1f16960c3c8634cc3904e327e01b8be4992320a46034b87859244ba5c2cb2d17320cb4190932a963f2c345968327066244bc6034aff9172469c216842b03160aac02f48978cd6225a53dc84117d91ee66ad87b9238d0c06989830091271c4c02b4011a27e090c5c4801116ee224c37c870517062c7c1218b8900222ddc69485cb108236741898b7502de2d62449c243171200445bb8e7f1a511f0645487c107d6224a369c7bf0d73337432a90a28b0b1c641569205101a22e428f44cd87a6370a008c011099a2e0c38f8b1f0de2090c5c4883f06521ae41988b3d15fe20d484a956e899b090c00886c700ae2df2008d13f19822e046628b83099a327c369858514f621941648b8d16f6090c5c4883116f22e145ba88b9170e292c00880670ca65224b014b87998a2e0c2668b7b0da616145c28b7504862e244188b790b6a0b245c68067107a580c2fc8d008023335c1218b89110a4cf40084b8584862e241928d7c94f72dec1218b89170e2e0437988311d722de2369c4cd16f6330c6e28243171236645bf44cd899a330c6e28b8104862e245bf8831192113366628b830b0a327c2f08dd3170a2e045c68b7505ca29ec56f8831106620ac5bc8b3d171636cc36984cc970b374c6e282e50bc233145c18585171a090c5c48b81106220cc4158b3d25762e2c5c28d09107e34061218b890de61bec5c38b1f1172153415688130ece1e5c757818b0c3a47925c2cb791b8a178464f8585171a090c5c48d01107e137c5c283cb0df62bfc5c38b1f1bbf063445c8d189ba72d645be85e101b234d26e2c24317120c646e28b74998b331409c8cc316fe090c5c48f2f15fe17546984dc585ca090c5c48313063e1ae459e80a715fd33166628b7b1702090c5c4883110662de499e8b3c998b34a45bd8cc516b2090c5c48b7b0b6a05bc58f82431712406c89f4db98346070268dc65b1a3536ce5c68b5914f62b7c55d8b75140210ea6d3c18d0682))) (q (q (ReplayFast.packedGroup 6 0x6340798bc301f65224076805d05561fa40e28d192b5a0f9c8d39504838b01943f4834681f71d9c7cd8065117206340e283471f3622e40c681691a3103ce0c68f9b117201943b380f301f6071637893311a32481444787cc81f703cca708be481e73e6c45c806529122ebc3f48e7e81db191c8ce406580ca301c0768b99047629f2076c1c500ca301c5f2808d165a3e6c07687c3181603ec5b380f322a62d2a11dc06508d907165f280fb16ce3e6c07687c318161e840328c0718ba117412140f380ca3242076c065180e209c0328c071f3603b44598dc281db019460385e71f36019460387150ece202c14980fb16ce1fac60583d901e62fcc4148b4b071e03b4586833d17321ba40e58a4281db0194603882916960e3c4138bc301f62d9c6458bd50bc603b45f240f380ca301c6e992c680cb019462640e38cd62242032c1c517e6038c5cc80fb16ce0c647cd876710b24a540328c4325fe0a3c2d786f1175e15340798bd50b6a2f0c11287a1101a0a4c8c6899d133225cc66b8d710b1a37ac11d4225873a3c749298a65026e267a032c0e301f64a540e28bf317322d9c18c8f9b00ca29944708c4325fe16bc378828f175e089414a8e6101e62f5214ac1c517e63e6c2a68a9701c62e6407d8b67063252741a1922118e624b43b38b0d02f210349bb8293052a2d2c4068b2d06a2259c37282fe851f038c5cc80fb16ce310c2d783191f3616fc2eb917917aa2c3459680cf14d9089654b80e3173203ec94a8b670632019453288e1293a0d0c9108c7312ba24b497f86f1188616bc0e28bf31f361f3c1128baf01e62f542da85c3178605e49bb823a81e715345488f010cd215346958ea502b203ca112c5d722f205e4150840c80cb038c07d929510b20d0c690806500c22c7a032c0e301f62e645b38c4301c603ec94a88591a420d0c58f80e301f64a5478e87a117322d9c54b8f9b00ca0a3c21d8b4b044a2ebc8598cc517a908960e287f917e507160718b9901f62d9c0e28c4281c708945f980e3038b17542dd85c70ba22c345ea8bc31d8a2eba071cf9b038a03ec5b3884101c60c3c18f8baf018e2c32071cf9b08061f0c60581c501f62d9c420883d2a06038c185830f063e2f543c48d7d0dca06d2112cf9b038a03ec5b387671172061411282ad102615342a58baf0ff2210418583130866469c5a547f98b5e16fc2eb8bd5161a1b8e3349298844b071418788410b5e08946c8820e8b7b061445c87f90a963dca201c1c51f361d9c2018bf311722e14404440397ca100c33a85bd108117ce1f18a588b7b071407d8b671f361d9c187831f055a2c3440680c70a3e153c287800688073e6c2dd85d117aa42cc5d74347861e20fa0e2cf9b0e320c3c6c540fb9f3603ec2018a3f165a0c3c2de836b01f60d1c596830f038a16f21a1c76d180507161a387eb068603ec4148b4b0be6090c22c8827038917ce7cd840301f612641a183470be6006c3b383ed0e2a4a0c782880b02be33622f9c71509221b9a2f3c2430bbb2f9422ec82719450d1e2018e1c86870d1c22e80d906121b8c0f18303080603ec24c8f9b0bba0d0c4ff884918dd177622e80d90612078c5968303061603ec2ded179180d117622e83e710ca0fcc1f68169080603ec24c8f9b0bba078c18785e717e631bc2de88be8bcf03642d385af13fe34f22eec4030dd111767cd871908ba1c5460345bd9052090c6e98b4a88bb03ec596830f22f1100e22e8347868e2f5406c840288bb3e6c22e8c07068e2f5406c80fb0dca0c14185884122f216bc2eb8a6d165911767cd834717aa03643e18c0b08ba20a45868b4b13fe2fcc6e9824307da0c0c18483430dca2e642d491ab0bba2f0a1a3c5bd1d9e0d1a2dec34710522d2c2c480fb104e357c0e2c499008e071406685fb069216860c1810a86d7209c53e434781f6301c2df836a838b2f0c42d8b0c81f72ebc72e85e717aa0d1c7cd871701f6122c37387a10f86302c0e288290b422fcc9e384591d62090c52e8a6307da34244fd830306920d0c5868b99229a16f40ba8bc30d1617cc2968fea8b4335e47718042838b179c5ea8347061e301c0e28b0d1b322fcc7cd87170bce2f541a3830f0a9a17e47f58e58838b39e460340fb975e34ec1a380fb00862c342f38f9b0e2e07145a58e2f1cea301c7658ddd178616845c04ecba2222fca73acf9b1af2090c6e98bf29c5f38bc7cd41c581f62c342f38bd5068e0c3c4148eca81f73e6c38b8e0d1cba03eca6e833b298e0c0a07dcf9b1cba38bc38b8e0d0bce2f544328347061e1d9c5a58e7506060d041a483c1180e3bbc2a685f90306134426c80fb00ce2f0c23194c502c6007435386a100be229c30e81c518160a4c8944eef97323c8c5f94e75868e0f9c77b83f3283938be38b8e0d07da277269dcbaf1cba179c5ea8347061e2cb47cd87170ece38bc73a854d1dde0cec1a08b4b1dee3b8418480750dca202440688a705260abc60593d504d209cc69d812106fd34ee5cc839918062b2454b8aed170252ec894876d22aa0ae488f8d031a76266c7ba855b12513bde7cd85f90a9a0fb41e58b9916960e640c1816907e61a84605861d2ae2494c525898518062e043a1915c9ddf3e6c73a85f90a9a39741a3830f0e2e1d9c181830507ce1b941f9880d02d2060c1f68c0b05261a8430e91289dc722cc1a490dc9ceb) (ReplayFast.packedGroup 6 0x18c45e78833024e2ce48398bbb0f1209be0338be0824f009c3188bcf104a309c4198b5709be2c643198f7719761c4c0de81270d8a019c5f081390bca2a442344127804e20cc5ab8631179e05fc5b988250c6a30a47bb8c27174a187400589a904de509c5018d9d1d3a172c09385b501722eec6958be082ff20cc013817f16322d5c3c7c831104a51ec5e7417f804e32ec0bf90c31672309c4188bcf1a2a324466c802719763ddc45c82ab0f1e204c2a69073177534560138c271976343c611417f90621c4c0138bcf104a309c0bf8c23189a3ddc4f88e81177505fe412871306ae32ec013817f055a33647bb88b9031a06f43c78431296e1b1266cc027184e33165e78d9717fd330e05b801901920c0a65dc02710662d5c4128c272aa251dc19590fc9933430c59c8329184d3246386805698df0f8c7c7850698d71c6402b4c4d981631346118bff20ba2f3c6138d931b2e38f43808c15167220cc0b79476989b2e946268c2710820c949a64c4d984e2ffc2e39120987324f40d84b8583c608a2555c153029e3e2427494c4952b18c40928f188bcf09dc0a7805e8a8b1fc45d18b1703762dc45ef888314be25cc5f785450bcd212e3bf80f514be27542b78bbe8fe34af465188708e37151c23284da89433b4c2d8844d0d0a1284841464f94c627ec52f8d6b13aa3b4c2d88d15214a32248688f331fcd14561218871071e0812237c0cf13fd0dae38d85f7020215343f888251096010c24584db2a0e547a124c3ed06f5040639688b30a9a11bc080805d0a2a46fa080c36b116604040c18aaa820311bc41385f70e5a22cc42b836b0692153441185a1104a541c54a8445006e35e495e8d7702020924353446f904e0dac2fb872d1166215c2a68823203e040435486a7104a11bc5c2936b0f7e19943278059206246fa5c2c72d116615342fb885706d6407c08086a908de209435388270692208c2d08037257a35dc124c6531f1e4dac60587a1049111be02e8517237d092650082491a3d0dae2a688b30e5a17dc0218d7909b611141b58825104e11ba05dc0bb18ad2c7ea6e94c48f4b35445dd408d811a1684861408da2e62e143d28561011a44bc1648b1f299502363d28825011a2fa258fcca3163d1f4e32b8a990d0e1f4c7598a5124a12e164138e4e963f2fac3d28be894fb0e3c84e4a6d8f7e19bca2a4a59904a4f12521c7bf0ec1267e0928c98925b0e7c8b58cba912316fc8ac488f8e3e371a42dc4990b9652f241dc65718d51fae0518009244d1f1e96a880c8f13123438891450dda36ec0d38789226616b40af81650f8e3b64415935a8f8f11641c180108f131c443768dbb034e19cc33781690cd2058c22c838316f91af63358dd48bcf328c12145a1904a1faa265c387191511b6584809d177d0fe606891851aae011a079cc391ccd031652888ec815303145e180a908d903160548c0700ca158464f40a9989a01946e280a917860fe40628b991c522c3403293d9152e2b2457680f3068a0d445b38b4b1d92158c38740f3815203cc5d78bc307f2171c5f980c5173238a458685b517aa118e02085af019e16821fcc0c5173202a45e18e29161a03cc5d780651f3620f44208c430de24cc4185832516ce2d2c07d8bf31cda32145ea40fb80821af42a685f912ce136c22294dd01920422054c0c5173202a41fc88408153132c41d85af00ca300c99886f110f620e40798baf018a219405488bf1f2e4f34715887b018a2e640798baf01f601947cd876716ce4a546f48a6511c237d4149911f081a49845a540a9907616bc07d8c0300ca4cc4378887b018a2e640798baf1f361d9c2a680a9161a170c5ea846316ce4a546f48a6511c21f34334880d05260aa4206864712f5118e2d7834288bf0aec0d843438cd24a32054c0f3175e3e6c2a686750ac2010426d845f08c620d41a183450bce02bc054805f03be0aa417f4343818a50fc601876f00ca4fe45768b99152e0d0c94a9253044a25222f3cf9b01e62ebc020854d10f60194781818900be1f3475b44cb8f1220fa079c06501e6301c24c87e90bce375c26545e7893201940798c070fd2356a265c5e716ce132c5f2478981e6301c06283f91731132e24c806501e6301c3f480c5173220fc19784cb1619179e24c806501e6301c3f480c525fe2e622c7d21b10d90dae2a58513268503ce0328cc2818b03141b58c06818b03ec062941701e615765f98f67175d08ee27a858f09050316032823b1f364cc415686f101e6031444d8f84818b019411d9331018a2f54201c33f068f03649f742958bd257ea11dc0c517aa03cc5f9883f107a364c18785af0baa2f0c586883500822d2c1898b672052057471640c581e62fcc2dd883d01e61fac60593c717e603ec0328f9b26620ab46018f211b32298c18589fb047603141c288671d2205b41f38428818b019499887eb1f360ab43788767018a0a3e3e6880c818b2a5c07d8c030ede0d0c57680f317e61fac9ea8c0b278e3c8452e8d0910da189c63988eb00ca4cc46cc8a5f0476298c4fd89871ad62b242dd8f9b0a5a1524345816d1bee0f9cadf80b9266a165c2cd8b81103e15742408ff7018908ee7c287c72a05071645c82ad038903ce07980651b8903ce7cd88b901f61d9c15681c5175e505c07941c58a9a4bd2079c0f31f0e2c3207dc065180103ce7cd88b900ca)) (q (ReplayFast.packedGroup 6 0x1f40118d09071e21b49348501041a270c13286751a6e354416c425f80fa3424934826510ba0e3c4368501004600b44ab8d3705720ca416c8f7523c2354412f45f79922301a263cb090887137c5df4373804218a42b285f711dd0bee08181070bf2011a171c2ad04af0f9c17d407d9a6e0ae41c782dd004200b44ab89871a122174934886d0a0204ec03e825711aa478449389c30e8e416212fcd0924d200544c3885d0572270c00f874722b9095e69b82b9071e0b74684885d10da04ec9348eb5032a00544c3825f210e0dcc03c84431a960444492897f04ae309c1ec83d10fd5095e69b82b9071e0b74684885d10da04ec4c3926904be0dcc03c90870886044449185691a9618841e5876f04ae01f41718eb5032a255c16483291bc60c4c87788cf098e2c2c58883911611131e1e5885d06ce131c44b8ba5172a545455e919b1e6e3fdc5c990d72aad131e3108561079621744328bff17ee2b1c79b8ff7098e4c7c86b9438919f0b2419490ef0626233a221cd3705720e3c16e885d130e3424934825f06e601e4436813b1d6a110c1958ff8919f2d945ad8ddf25cd225e15688919172369a221c01508862f2a3f5c01f0669110e418844280fb110c69b82b9071e0b74684885d10da04ec9348eb5002a255c4c3856500fa224412f83730222249448587ea912301f42b2813b0a02008446a890d0fd7028c1958ea6888734dc15c838f05ba342442e886d0276008475a80150886159403e88910fd6028a448cd0910ba0e3c43692690a02255c4c382b9120e243449088d504be576a3f5c32b180d110e42e82b91386342493480a90e7e34dc1c782dd10da04ec28082e300423ad40168195002a255c4c382c9180e2b2460591e10652540c12f908721de3cdc1b98c0100f21abc35688cf11a6249c4ac844285c700b4602802d071e34dc75a8015183e0cac589831316da378c5cf82b905ba342442e819510ca21b41b382c9266e024418588312b0a06346c38bdb05c62ed40b78891181d0b8e1718f02805b1fac2b08d0910ba0e3c0ca886d24d214047a289571a6e0b2444b802d004624f40f7832908b23dd4227493d912e00b4684885d071e21b47a28f65130e255244bc01522021fae6848957002a225c55281950f9e2f2c06f89511242217491e8c27071e21b493489871a6e0ae4002893d05ba159404b87eb1386110c1b748979a1206543e7885d1e8a0e3c7b2886d130e00b444b8bcf000a255649e81311c0631440c9911312a924f60118d0924d221741c7886d0a023d147b28957130e0ae446a88f3041a249c4ac89c31b96314244bc02d00463424934885d071e21b42808f451eca255c4c38d37057248f406f88f31242254449e8c510fd60b6419481b1001204423f5cd0910ba48f4873402d9a1221741c7819510da49a42808f451eca255c4c38d3705720b2475a82dd06160ca41958021027643bc46a88f311de249c48689590fd6159404b89c3112e0f2c2218ad528ee3bac0168c1488870f6c22195da912f04446b0419592ae261c69b8d0910ba0e3c15c8027032a34d4934886d0a0234ec44b8ccb19660b647ba826511aa23cc493895917d63d9482b8c5190ba0e3c15c836f1c060a242f74897864a2e522fbcfcd1385065669a8027002a2fb46288d571a1221741c7886d24d214042fb88a70f9e255c4c38d3705720c946f189c319960b647ba892d032a23bc8f08aa70d621d1c1b68373079601e44668acb0f86225a6abc027172a342442e838f10da49a428085f70cea009c00a89571a6e0ae45f683251bc6332c16c8f7504ca35462b289489a7700547724c5795a22a9462b41e7a4ae079a69aced50bed291639292048d731c94156833f046117de0138d0910ba0e3c432886d224e1dfa106c26526d2077200ac20d002a16845f8420d841a00564138d09002a140c4fe90d886431efc35c8760802b140c1909093006e34dc69a88250592005438a871d1489005645b8825071e0ae419e8857161a17dc53e8d4b03ee01145b381ab002a2cb269ac38f05720c2c1ad82d9013a432a190c3212199347e6849117130e0f446b081311e3e140400186750c590c866849117130e0f446b081311e3e14048ae82b9210e255c69b838f06420084884432185b20b741908023032644724abc04d00920184031804b12ae31d268ac7192409255e4ab8ab190622b924abcd091cce255c534c44115e5255e574862115d634dc1c782b909be2b5c4ab85550aca2b9c16c91d106262b724abc95715b20ae41c784df15ae3424934876710722ba43108aeb1a6e337c534809705b20b7418981ab15ba2bb48e8889315ce1b142da904894d3217415c89c31a1249a40308049130e29a449289550222110c7014a6990ba0ae44e18ad9156229a40258d37071e24ec0ee8eb51bc60c4c5708add1a2a23343578cd89a2b1ab466cc16f15dd255e6848cd324d220e40308049130e34dc42e838f05720ca400f82d922ba358404b85650222270c4938957088532ee0138ac4940707a493947899816049e4128789004e18c45e78c27024e32ec0338be123a245fc58c4789804e309c65d8bff1062009c6cb8bce82ff24cc3624127804e3ebc0138127197620c45e78037184e137c6cb8b1917fe019c5f085e5019e34d2093c02719762094613812717fe365c35d4127804e05fc4128cbb184e) (ReplayFast.packedGroup 6 0x18402580630092013410990ad205910661098827006e2ba20e0c9330381084e1b48adb08822bcc576883115ca0ca4109907315c5084e6cb8aeb09be019c56b821315cd047641a811c86e7171c098436990662bb2157c87b19a508763bc8a42838f1efc3bd87610ebe202c40486550a0a0abc674805f10f2051c64986d2826320d4572411d95ce16d457240c9a3f20a7a055c52f06de1e249a58b570156302c8618c27036e224c3628831179e137c0038b19293212ec4f882ad07223132055d34b16ae430c61380ab1632137c89040ab98161e24b0380ab17c2032c9a58b570a5e430c6138831179e37dc5b99477235e210436f8bfe8157071c10e8b8d26962d5c01689df0a5e0dbc3c496072186162405580c90de2302c41886c5179e113420c8cc902622eea064c5892186309c41e94a51b4a44ac0648f3f177502aeb03811d0156185c3298c0b2186309c4188bcf0e9653120e3c7892c0e430c0e385f71899071e1b7821d06d2139c9a5852f038e06f460541c7a1862d5c3c49607184e071c02f811d01561e3c58c883106e62104a3b80c9298902ae8618c2701560294af1452fa186309c59c852f18461c0480b934c8c5b1f844b08a9c8bef501478c452f96720dbc10e8b8d2186309c29787bf0ec24d2c5ab8459202e22e437886d28a5f430c6138b39182a1bec80b8b57106a0dcc41e444f869a446a1b9cbcf2186309c18d85c70b96173c5ff8bbb291e2c6210ec21d06df002c605421d9816049c10e84e707c653aa12fc2a700bd08768fe8a24832b0d6445a82ad0e5e33bc414823103460872098cc2717c216fc5e782c910823594740955128ee2c64611807d87ce225a016cd37032a08340988c99181600b483486ba805b097c69b838f057206541068131002a302c1648459005a308c03e81ab1a1221745f88c9106de0dcc43786290d750dce277812711721d9c3b686c5183a20c4b038bcf08d21994a4494e286df06541068d37002a309c0988b39181600b41c782b919320b6403e904315aa255c684885d06de21bc35d802311e6288447581ad2072025c4e1889912510dbe03e80231a6e065400a820d184e04c459c904312ae235449388f312b20b2422c8675071e0ae464c82d9035a2b544c3885d1292025c1b9872884bf00541648195041a309c09884590cea34dc1c782b919320b6403e8b39035a410c56a8023005a255c684885d174a49a44368501027623548f089e9089e18b435889a2826304c40f785f682630654016820d1846005461389871a6e342442e838f05720b244368fd302623dd45ff836f06565544a3b83cb112e2c62106cd0910ba08340f7866d247a17da106c52f1a1221741c7820d10da34dc16492871f96000c12f89248cdb14bc684885d071e083443689871a6e0ae41b381ef0bee04c47ba836f064a2e4441894ba8bef3424934885d071e21b4280807d04ca008c4ab89870572235449385f68a5f342400a820d24d221741c7886d0a0201f41328023005a255c4c382b915a22e841e8915d1ac2064c09888f311aa23ac51089e90cda270c81c852f03de347a336c2650e8e1dd225ac5f10bca56f2106c015005a0b54568809300fa008c4ab89871a1221741c7926910da099428084b5041a45740c9852f03de47843a3844f80fa008c684926910ba0e3c436850104ca255c475819505720b244e184592072113a106c07d00463424934885d071e21b4280826512ae024c16a84b511aa2604486801501b60fdc69b82b907b2007c106833505b2270c2b295e4896b00540168c1f130e34dc42e838f10ca0ae416483670252189c0988f7517f60dbc18588b9031a0f2c33642d581260fdc03e81ab002a261c69b8d0910ba0e3c15c82c910da0b5425a862702623dd412f836f061643bc1e582ad119e22445f18c6b202612ec4bf8bd3175a33cc6d244b59a1249a442e838f10da140403e82650046255c4c382b911aa249c25a800303de17de29780092bb914be03e8d0924d2099442e838f10da14044ab8023223912d603e80231a1249a442e838f10da1404132895711aa249c16a8093130e0ae416486751172063412f820d0fd6270c8778d190796372c6b042d59a1249a442e838f10da1404049807d004600b44ab8d3705720b240028beb0a5e2fe425a8561247a1fac10682d5138655048e89410896b00b425a8bc88a5f00b44328d0910ba0e3c4368675096a5612049c02d002a024c60f8b1309be17da049c0930a5e342442e838f10da242c5fb88311709242e2978d0910ba0e3c049886d12162e145fbc6211ebd2e162fb8b04921715842978b0d0bef3424934885d071e21b4280807d04ca008c4ab8d3705720cac7bc9111129114be6848015012649a442e838f10da140403e8767004606ac0ca895705722fb45fd85f713fa3e045e5890b166a083415689c3170a2dbc19f8231008a14bc6034b8580fa008c684926910ba0e3c436850104ca255c46a8927130e372c773497f867e2e12485c2c903de1162049c01512162c540498015071e34dc15c81f72209024e00a890b162a2cd44aa8b6f0622024a4aac8b9127b0cfc1714093871e0ae400a807d121634dc58a8f790126261c5b78ee707b245740c9825b222643ea485c6751a6e342442e838f10da097c48589259eea1faa485c8b905920c2c97382e321dd1fae42e82b912ae)))) (q (q (q (ReplayFast.packedGroup 6 0x428c22e875902421dfc1be8385109a21b452889d508da14320cac149003a0d6438e87bf1e2622d482882ad097a20420a4c71d003a0d640a488b7067a01140308829104a2f9412981e1030a0e441538433264208c20a4c061104a168486193e90e3a16848618d5f003a01840a487a10dce11cc4139005104a06540d989df1e1e3ea4121875921062f520d9c8230b42430c41387f11abe018438e81490f421b9c2398195110a44bc41285dd04860054a914195904e018480285a1104a49120a4c823104e1fc4897882510722f94651824300de297400a932e80df3174047888080c32094030827d17c9018638e9145003a357c4138829104620942d090c3008a018424781492126328c337806f032a06cc3d086e903c2501430d8617298a139c70541b390724cbc121912f104a005452e90ec832b1684414801d0e3a451402280612186357c849866f104644bc4138ca31d82090c24783590fe2057c978861703c218746a2822d0f4206ac281818f071e05644718afc831f548c676833282b3399c1c78a511a06352a037c18500dd052634e819480df178c45b931a80c7108c117823103c24c82030c82519562f9467c866f02be33d4978401d8e3a007437681cb1abe1684037401d904616844138d5f105244bc412871d00c200740c790c300c61e8437481cb0bba090c5008ec102922e8c5b88b17179a132c5ef4149809200544b88ea924fa3aac5ad8a7720ca2bf2031c7f10a8a01cc52e80150d690076030871d091e4514022801d00c619a42f189ff25e205640f0931b10924d5a031cd5f0b42208c41488270e3a4514022818f0fe244bc4128be51946018c76091cb2ace07840d98a5905ae0acc8914063a5e2063c3f88ca3280a3b048e59567298a29640488204803b357c41388230b421c743df8cdd03c24bc44ff801d194619bc536940507ea323c1a78650803b208c97889ff0f7e4514414818f104e1fc4897877f17de018c2d38847029200747dc8f8b25c905265208293298a02dc02d81490a9e05ac40483cb0ece4edc52b88e1223e2e52031c827105244bc411816902c653140488ffd1d821452030cd5f0b421c741ae806100c61ba40e5806e8263023c787406f904e44bc412883917ca328c1218a01265e00544b88b9923be2d9a031c4731046209c3f8912f104a430c3d087bf00c612440398a5d130e2f9465182431402005403793cf0cca043c67a4073914a328c47f406fa9be3032031c8230bd6033c42b89ff118101861ae871d0082122c03087bf0dca4d5a030c04106ba17f438e86bf1e52209c4148823104a168437481e125be3c94084817d03063ff44608fb91f160f0c3b08e6921ea07fa026c99724da1d82025c67325310126534804b009a0184031804918ea01cc420806f15e204c437f8ae3055e2bbc1098ad71e5e0ee457342af80de0ce2109c5cf156101be0378ab0823b360c354406f855e084c56c8725023a01cc0318061009a0124025806710822b9c2e585cf15c62b5c4b3848d205a01bc156889a855f2bac1578ab0826301cc41f4071817234aa037c37315c21534098807300de26744cd899912e6342466b8841107e16bc1f58af7114e01c43358adf1d5a1a7a1f5caed023a2b741e98f1d0d9e477c31c4071914e1af2037c11d15ba01cc038806f081a0f2c1e98af7114e22521b9caf10de60dca17fc2ad05fd0ce619c8af086e70dcc57040ed9e7e059c0b280ed054e06fa1b9c11d25fe2b7217fc35705fd0ce60398c48823b01cc420821315b20fac57385c315ae0d14039883f023a198c577411d8de2084c56c83eb15ce170c56b85bf15c601042da8ae50b5e0ce41b98ae1023a2b6c63c8aed198e2bc21f5c06300c20134024804b07d62b5c2e7841915c90fae19c91d115d10ce61098ad915d60ce42d785d50ba216ec56b8ae31c562b9a1b9c33906e6195457343b98b6a2ac21b9c21308062b621b4c3e7263d047608e833980e6210216ac33903c64c4c9af42af80e6365a08ec11d0a5e2b5a08ec11d19520dcc575407380e62b8419285f680e701cc098d08b15e901ce1b48adb06262b741958ad702622bac18582af15ee2164039865707d62b9c57291d30c422b7c1c783b880e704c4575836915b60cac56b831315ba0abc57b844100de01cc345885902622bac1898add06562b5c1fb830b04262b640318061009a012402589f713ea27cc6b582d519ae2b7c4428881150a474c1ef902d15ce26542dd8917107a1b3487c444184262b642dd85d115ce0a5457143eb8ca6195c8a143b980de01cc4368a5513f61a3434485bb0b8e194c220413184262b64098866d15ba0c4c18f831915b62b5c570818d0dbe0ab445c8ddf089e0f2c1c291a70772152c57a83eb15ee1ca4397c1690d491ca630e85171ce2494a36fc21315b2029c5718e4115e119b63368ad7065617da35dc7251aa519b6098836915b60c94570866d15e220f41098ad90de63362336c36915b60c94570821300fa2b62098c13115c20cbc18c832515ae2b7456d8ca9023904c62d7865515ce04c457185cb15ca0d0c56e8313106a2b6a098c21315b204c456e8313063e2b6c0538ad682631954573821315b204c456b8041230904c619585cf02622b6a32ac5b511d110664188c74842710645798213065217de1b48ada8a5f173c0984441a2862b92109c41915e6) (ReplayFast.packedGroup 6 0x4e94353805d04fa441c2688167020e0acc3df849700364932159c2e1267e1f3424586e50352537213ec0351b15094e1a6818d074a093e1f1842c8427362c40441fda34e20d401a80a7069a06cc2a6804a80ff0db41ba812f00fd06ce0d98b271a1e2f6a0d9c067107e2c943808bc8806b00d418e889e832b22ac3359488809717e40c688b9275605a42164035814e20cc5964033831a2e1a018d05f0d4d004e564883115922b048b88ad100262acc26f82b2802700c455a8ac122e22b440098acb00662b3c7408abf1e5e2b0c0338ac900962af40b780351571012e8b8819515a100ce0188ab5158245c45688033157e172c4208ac90096094a0cac3250565012e0098acb22e22b4448a835c806b45c41ac8ad08067004c5658031156a1c64560917115a23cbc0208ac300ce00cc55e80a7055a2adc6e4827c8067004c565917115a20c9418c8ab715720334673403180622acc560917115a2173c5648033108100c6018917115a21c1455f8ac90066004c5658ac11e5e019c5614033a2e22b4419482b2806345c45688031063a0cc41968ab9218a2aca018d171107e2b42017c5e50095004e00986c70365004e56881fd00262ae40178acf18920c4c18c831d063e2adc55e8ab51566029c55f88351d022b02017c33300262ae40178ac700620c4c19c403195920654420402f80262ae41278033006200d4109802f0de21bec55a8ac906ba0dcc17b897512e6283c52f8d27159a1de441588092aaa2b4a1b9c3cb07a6377c55e435d95720d6618982b2805f093c0198031005e25d49708abb107e0c2c1898319063a2adc55e8ab5074a33da017c24f006600bc01a88dd141e349c36d8acd15921e843bc880f10120a4c3928ab5063a081a109c013049e14b42a5854d157e1be41098ab9006600c44ba92e115764bfc41f8abd06260c740c69335156e343455a42138df200bc01a89b90966172c109401380262afc37c835910790d3e1a2887480270ccc0098ac30bd20d3c7158ab4869f0d64199801315860d3c185832d20260f9c55e435995920d6456381958b8e06521acc33300262b0c8e88ac4869f1bec421433395660ccc55b8d651592173c0ca424f849e0ce655b833390662b22159c833156d093e0fe917115a2004c561824f06650abe1f39012849f093c509897910f645c4568801315861bcc37c86fb055e2b3a127c87b22e22b440098ac30066299c01a8d27049e2b3456782b31a1234dc564882b10622b4c560802d15760d3c55e88bf06721b7456287a10cc238c21a7cad310b22b3c56688b9158e1884436838518de2b1219cc049102a48f4192911718b624b4ae342b3a2e22b440098ac305660cce41f883d064a0cac18983290b5e2b2455e8ab315722ad4418889d052a3d0a159c97122e22b441278acf10f6004c56186f90df60abe55f8ab5159220ac4188ac109be2acc2f482af11722af419283431d550abe56884df15662b1c45f8d97052a09f61898ab8849f00cc01a86f31b6d07fe63e824d078907f665d8ad483670f3c5624013958a0fbc5688013158e16ec41e83ef15a2004c56385bb004e2b5401a80310cae166c56489e3141e35ac52f81b3159e1be437d8abf156a20c44198ab710824444791830b06262acc55e8ab900820ab417f83e70d72068c0c080cd1d1e3d1c0a78cc280270fbc568802715aa16240198035049e2b3c7328abf03fe2b042da8eb90026210437d89e3156a2b245078d27159a07f40e2825390662af41928ab6849f0fbc56885890de653f4109c195159107fe4188ac8836700cc01a87a7250a1b720cac831158105265af85b516c1024e2d78cfd0b990186a4d8ba90b962ef202cd0a116910136126824b02420464272805e801f22bc3bd8823105e2d4c026809300b221e441681490ec640ec64180610be6476400792a11b5d052681d88af0ef6208c4178b53009a024c02c8879105a320c030860b055636b42f98daf001d0136457877b009a1efc3af805910f2142481d8c830c6a153c3ea4093904622bc3bd805910f240ec02b863f190618d48d84061915e208c02b8fa3190501363df804c80b333a481d863f1f31013645787170ef648140e3401d8b42430c38e8825104644bc41488271abe00740308149197e0654026884701261e8437386e908e6122c0f0818f00b202dc10980f51f8a1dfc129805d03661d9c1d98765049e07fc851425389d63cf2109d405298a059c950861709ce194202cc01d02921c7402688470b422094411912f1052209c6af8061032a024c3d086e709161ba40f0818f00b601643cf81b2831f060496f9482812732fc3f890c317ca328c049856b25364a7c734404d904600740a48cbf0b42357c03088270fe220a489790c30e3a3ca49e0804d0dce1e84049845d0425024e121806f14be29744b98015109d013638e801d06b2215c0a48f29104632fc2d08d5f00c2209c3f88829225e430c261804d0f421b9411681ab04a6328c121818f00de024c52e4253a782084e7e2888108da212a026c149091611cc4138061003a32fc41185a1032a1c746af83591052209486186e903c2013411882a703661d9c909879f0a161d94003824f214603d47e2877f03ff1d64090837d070a21345b18bd1259226320d9c71d0dd207840a4848b104e018400e8cbf2782208c2d08d5f0fe220a48978761049e)) (q (ReplayFast.packedGroup 6 0x21d652e801510e920a653189fb1c6a2ea43278b408ddf209437741118222248c21146ef8ac2424c6518243006e20a43778db290eb20e412147a38ac21e8a1b5ccbf06d5130652f84c114c52156090837c908f211c0bc41cf8f5a073c6f64017803a005a413c8270f45212669c840d29a5211e1fa8930908b150402a89ca9073328c84947a3806e424a399cc251832307c60886ab0f46329a377c01d08b11a0604b809f0c5919f67ef8fc7171918ee05783570e65181e41c8c2b0c0e16ec69f460797aa20e44188c2a8b07033442a457d845a09c41174577865214864198b4681f71cc407d44d1a7e22d8a262c7ab084513064ea8d6b108d128e1ee91928893112472a4491835e0f12235c06710622efa200c419128607621b0c18325be04121afcce9214d0bf63c88878850326bc20c427d8926006c0f6425d937a0f12111cba90dfa2f5a105c2fd298906e605c8744827b1bec59140018de6065c35587a7027a000450e8a1b141a28ac8d241978d56217c3d394191102297c52e8a0d14361b542908fac827b217c37987a704460a047088001123a286c5298a2b107a21a43ef867d04f9000637981b9041610644a184031382108c42f87a71f5a4bb40008a5114a628347418df9107e1f84175819703e60762000cf5510d204f412e84f3079e000427042818de629745308d0914363a0c41e88691f5a1f7c27986810a81088e37981b9081a271a105c6f303721aac42f87a71106433c7f78c491dfa297c52e8a6109e614845068d0914363a0c6fc883d1eaa4bb43f087df0d02097420081f3094621120dcc6ab10be1e9c0dc8a611e9647e414488492ac506e63d38e83141e1f841408df8822f023443a40b3961e170c5eb408b961a170c5ea406598322d3c1898b6a80af02cc00d8125022e015c1f189bb03723c1202bc027105a2a544138117106a02cc00d8831024a06a41e5816902b60fb4632861719ea386461e861d0b0615dca1380650b4a082c02b82230116095605488688447292c12a8107020a0d7c111821f06c211aca3542559496335c52889731e9a222c6c7884b2279082ea3086ec80cb0494059801b106a20b408b81a902d2185c2bb8cf51c320fb42d28064835304946f3837d1e0a2aac1e440658166006c0f68827004e072c4168a95022e20d44188125079605a40ad861719ea18742c18577284e085c7a6820b00ca21a45288a4b12e6335c44593292852351c5ee40b390622a5409280270166095430b91cd0c3a18ec6f3824b0796056c0b283ed07c631ec1c283ad135209dc41385830aee1d84a6285a70f4206a410b936f0415085e0838105042e0d7a12ac0b302d2059c0dcd3c910ba001a059c827271e05a49e48007024a0e0c4ee81a5034e4e847c781670cde20c454a8309279a02cc1858d3c816720d4276882d1cb6009c33785050a16016c0dc80b30b0e181c12a80570f9a441c7744255898a130437741b9906a13b44168e5b0a0a142c0b3815d0cde009c2688587020617d402381b909221d5c3e441b9804e19bc02b87cd220e09540dc44d1906a13b44168e5b004e1414285816702ba19bc2be810b111a015c95787cd09a2441c9f08255985e2fcc12a8bd4911b1244262c7c9180e1d5c10c884089231bbc37484c5092121d661b8c1890bb04941be8de709ce5104555805e909f0ee4442484d8ede1db41e2484b9dca4f42424d581145508667e48b3504322dba423c9fb094107f64fb81fc90770c342fe89730c4518b622083c4809310341e240138026012431648238092315a3f5c04923c11e7e0248fd4899b004c02484cc8c9f004c32740bb8026012405d478f8026012467240c58026012406243d7802601241eb47758092004c6c24765802601244c9443b8026012421d4471802611c23a5c049002624a23a3c01300922282387c01300921c3a39dc013009237ca394c049002635fa38ec049002631a20a1c0130092050a36fc01300922a2206fc04901bd1af6024888c8d73012495846b5802601244d1469d80263f92336c04918e10d4e02483528c47004c02486228cab004c02489768c5f012431746438092004c4684639802601248f8460b8092004c6e645fd8092004c8aa45f78026012488543a380920e8a2f9c049192d17ae00991b48bc7004c6c445dd809240622eac049123d15ae00990a88a8b004c81c453780924112297c0490026312a28ac01300923fda286c013009237ba27cc049129113ae009905a88a7004c024845289cb004c29b44cb8026313a261c01300923f6225ec01311a511b600988c888bb004c46644418026231a211c0130092315220cc013009223ea206c049002623da201c0130092235a1fac013009223c2035c013009201aa1f7c04911e50156024805487d7012447743cf809231ca1e2c04911d50ee60098fe6876701248114391802623121b9c049002623b21aecb9710762e4a1acc6fd19a90ce68158b2c8667358c5c4431daa8a305217bc73109a1012e38086fb181d00d602585e9006a029c419913b1ec506560c080cf020d012e01a804b106a20e46228835014e06540d942e18e762f6a159c83928b909f627c85408097012c01a883504a720e462241fd80260a4476f8da0809700d4053804b117220d40d9404b83fa151c01a80a721a6190c0d9834d03fa151c129804b21a6142428b85f9031a) (ReplayFast.packedGroup 6 0x10ac0c5825e81c7424c5f68851168e038c18983e716c50eee45886450c96236c32483bb0c99038e1e58851168e19d48498bed01c62fc48238bef257a105444a8beb0a9a0f9c1f18bab16c62df4760802d12e229748b188410b7e1e3a44ad09317da20463e78894882b20448498bed082a2272408d09317da22e444e4415a1262fb420a8d8b1021105e45888790d4a062c3c340e39156038a20ad09317da105420b889d97d622565f28851168e31245f3889d2a362d8c41f86ff1756455c4188bd1267a2efa33ec7710091105e4288b4721262fb4156854d1652461c5d5441597ca402420a841721262fb433e866b1d4519f644a8beb10ca105420b83cb10a22d1c5f892bd113a424c5f68c4917ce546c5b1889f14be25cc98888410cfa02e42d788a18cd2169a44fd09317da22143298ea2913b424c5f68beb1133343c5944897805a519a44ac8950cd22f44156846b17c922561568b29082a105c8498bed10a22d1c65b86a691273b545f84891a1262fb4446c0f5107d215e8498bed01ea21023bfc54721a5037e8ca840d01bd03d6428909317da2d1c192832906260cac5948b0901ea1dfc5b18b9510ae160e2fa81810b05215e5b18b9510ae24545f3485797c6424c5f689e717551dfe07a909317da0cac584831316c60ca459483250efe2e523e0c28d08011dfe2bb8bd121262fb448a8be71cca19e45d545778be20d0a07ad09317da0cac584831316c60ca45948325172a2efc07a8ca921262fb45f18d93026a2f9c37c8295175503d65df909317da0c4c5b1832916520c945ca8bd10b6a15dc5f180f517ce2a145be802d14ba20f437892591a9253545f84577a1262fb45e885b506562c241898b6306522ca41928b9500fa2fac620816f17cd0fa6156911a81eb03d45e88bbf21262fb41898b6306522ca41928b9510ca2f8c3bf87c117d23eac355857714a2297c735886d058e2fac1c28bf1055a22a41f447c1a1262fb45e885b506260c94432873f0f824af46208d108f83424c5f18bed17a216d41928b9510ae35ac2bb883d18821b2c5f585950f823f1242bc73f21262fb42da8313064a294452f886d05a60b2c8c789d1134220f462086c91a223ac45f8457793aa2714166918e88d7424c5f68b290aee424c2358bec8a4319f48498bed064a148233ed09317da199e2358bd089a3424c5f68bd10cce204c40481690cfa19ac3e18be30c0e2f9c41e86fb16520ab45ca8f231a9e310c5a384d1161119f6333880902ba05a432987a117e2394c1c2867d172a0e64290467da1262fb4216830b08d5199e8498bed0de21c8c6d28baa8bbb2fc44538ebe8b8702fc2ee412d9da200d2017c02f21262fb41928c79108220fc5f28be70dfe2eac4188bbf0b6a137c5e88f2f161100be8498bed005e2fc41b3867d07ee45b40fc8e7d070e0c946908079080e0a1442b878f0223019c41c4079870e0ae44ce899b1a06261c16c836d290a0a2c03c812d022107e61c382b9064a297c52e8a651a06261c4708de305b220fc1b69485081228f420381f9026609fc03c8d22805f00bc42b866b17c500be5f585c302da424c5f68325108216bc42b8be3114e1a9c2a68bab0b7e175c5e8802f1611170e8498bed064a22342e18bd10cce2efc6cb8be3114e4e1a446cb631bca266c0168875a08e2fba333cbd10cce215c5f14667914e199c9568cfa8b87424c5f683251e4621045f185af0b7e170c4538bab1612153433592ea90af424c5f683251b2e20e68938bbe8c47133468189732486158c3114827a2662eaa412c357014a040a402c1b70e264b3a3ffc7bf10191fc60b38fd08f471d9c3cb8eaf07e202bc0c3861d23ee2d8a396cedd06fd132e4198f84874721644fb8a5114be3b7c342886910da132c27d83a28e2b30945b88d31162d1bbe9c18c3284cf21a4436923f04ce13fc3f546778a9617ee45c95cf234e056c68645a18bc216822d4c18d06760e941f0842d11720ac22d0c48d0e2e383454880d70b5111d618c83d308de19dc6b8446f94ca23844208683081110c64138c1086d707146ef860486b70adc23a434980d6257a19ecfd719290c861ab8a1e83cf0cdc2a583e715fd040615695ac811b10a43ff842c80ef22e439282ad1eae4812039c6251c0d00de1e9843a803b0a6c8e7401780ee0bca00ac0150dde00742fd8017006e22cc04687a30e2a215c1a481e70dde168400e8037116617ec3d1871510ae0d242b08015002e011c080912f10ca1fc486187a110ea01ca0f3c6e903ce1b9a121c1832bdd040645985fb067a06341ad810b0d7e059c218880527550236377846f003900de00b912f0b4220e40464017904a158400b401d904a158400b912f104a15845868b2d003a340c8498ca31b62090a00ec825165a1bbc00e88b721262094596912f161a0c9c04e85a12186158401b8ca304863a547f0806d0ece0c84054401d90ca15842d087f1225e294491e899d1312209454b90c31732445c78f90930c5202a4651873f048652ec15c9001210e1faa00ac8250dde158400a801d0202005e8498017006d0076857866906d5005689788650ac2168441c872d04861fc400a808d14ba007464f488b8572195419180251fe22a2a396c6ef0b4220e465f90c8811b090c03690c2803b430c6af801d011a01ca1b5c72d0a9a0dac4f646ef8b421bba41cc5611071))) (q (q (ReplayFast.packedGroup 6 0x47ec1d784e703fe323cac9400b802a009c4388c2501ce2e8c005832f064a0c6458b8b5516e202dc0728b1e8017005401380e7184a015c438800b075a47ec1d784e703fe564c0d4884081cf015c0138871074e4cd42738cad2b2606a407e400b804e21c400580b701ca53141f6890081cb009c43880d3016f0fb4a20400b97462d541c28057004e21c40dd8b71016e0394005926681cb00540728c25298a02e46f58973133a102442080e7162e032c83090f081cb0054612802710e2206441f82d912c634dc631899b05e24c4420384091082072c05c81f502da03942d78b37162e041c082821f0956531205bc14f120225041bb876080af009c438815d09ce1d741c1838107c605940b491fb00ae056c1f6861702a63bd42378853024e531405b81eb10b20fcc10bc5e50b4d07ae0138788824f0054013887124c6091c0f58859024e20da0f5c015086e30945aa8bcd09be2c5c6c1821682bb186c00a802710e205743d0865312de564c30e8f77264605a41be83850cde3c9c3038167298a0fcc42c80ab1dea2e9442094dd065e2c620aec24b070209ec3b14007804e21c42748cf50c32001c0ae81a9802a30947bb932317fa171c5e6415d8496540413d91028017002c6044007804e21c409280150c462f7c274801b0c3a009c4388c29102e205461280fd19ea2e8c329805702d219940ae8167179a2ff46a7837d03522c5c4d487270ebe112c3d084731ad2019c0f5809106160cb45b88103166e001c41980412979188e311866f19e9188e013812510e103f600a802710e2309442083e318be03f441e43f3802a309487888711082512407e94dd162e1c541978ba307c2317a07ec01510e230945aa832520360c4c5d190ef16e22a1407e8c130de63082183c607107903f640a8871257a001e00a8f37182630941f68057024a141c5e6837d2882379c329866502ce19bc303885d15562f7c0038f8b00be144c28780fd00ce420c18589e3060e283c0e5875f0f421b7207ec01518d611cc5238a4f05ee1354a6280fd0c0505f62f48b930bea2e442aa85f9172e0d741a28663173620cc59f817d07960fcc1f68ba516ea218455686cd0d963f8a0bec345060504260208831106654bc84481df019a042c084817d1985140e0168a5d1d61005684880150a05031652f80c51d6106960d2950c8bd71244872422384462c9a2eec959195d1246013802e88df054c1e4440597ea480c5e240a381460b721ffc3cf1391082e441846f24a503fe1ea868721020ffc2068491040501ee06890270b5a123c1f6901306123b8407f81210415005e03d801686e30f442f5840512460f3c12c83708a430af422e407f955e01fa268c6d70db61ab4241402f97ca00bc80444c7850210fa017c02f107111ae1468764882b1d7c28f880c81eb06440d8402fa12600bc07a8bed1b2e2f8a0fdc53d03f50eee2fb8c5c822319cc68b40778c0e2102017d09317da01dc5ca802f022243fc5a34111905e00bc20a40718a6a1ea43ef402f822200bc263909317da1bcc37f882717cd00be849802f16c620e42638bed00e216d42e78bd122f62c22038c85710e900be1dd909317da01dc5ca831917d620e40178bef00e23a845d5407180ee2e548498bed063221042a68839098e424c5f685af0b9e33840c18b08805f01dc5ca802f16fa424c5f6831917d620e42638a8f08d616d42e58bd1175617741e984cd0c4625cc5f380711bd5131e03b8669172a14845f2446b80ee2e548498bed0632424c53d443b90161a44406441591222fba1ddc851168d04465f280770a422e52049c39908760adca534077877605a4049909317da105403b8851168e11ac5e887cb0222424c5f6831306520cac5b18b290d6e2c22235c6690775105633583bb91260eec2358bee8777424c5f68851168e0eec0c684148777024c5f5909317da134444c909317da21445a3864b0c8a0eec263464b89a222c48498bed1b061a8a268c87b012601dc4288b4721262fb4189832906562d8c5948b0907ce1adc3e5446b81262fac8498bed01ea224437f86f317ca2eac5f391330ccd110ea668840812701dc049846b08862fba235c7ed0fde22e43c88d3319d2192c0c5872f085d110e07a807701261fb43f788b921262fb442085af08861aa435389a920bd110e049818b0f2e2f92049c8b910a22d1c8498bed08d62eac0e28b290652449c0c284432912024c4204443a08e2fbc2358bab17ca110c30e854d117219a4268444388d62eac2a688b921a62c244288b4721262fb4893844288d711ac5f245bd91723e341af446b917201dc3d0909317da21445a3846b0de21c1437c8b2917ce0ab43e1882b10262fc45f781850b7a03d45be802d14ba210478e85d707963464584446b91224022109c2ad0d750476109837a81c71534391880880ef038c3268beb023a2f9403b8b2921262fb440887050df62eac5f390b308d62f42408d09317da411c4468bee842720443af404d809a1d7a08ed04717de22444288b470c9a2fac08e854d1756038c8498bed0e0a2ca46ef8f7b161104768238bef01ea19345f588b921262fb410989a917ca1e5c0c5811c842719345f5904717de03d445c909304262fb2408c04d06f909763a787510d6213cc291825d09c119368238bef21262fb407a8810882b2c2426f882d177d097e4588ce91e62) (ReplayFast.packedGroup 6 0x22767e18316913333cc8864897a89e443244acfbd03fd048e0918376912753a46ac4891ac063562447d0f1213d2236b02913490eb4efc10f4873aa06035a438d3b91e1121769c28d5890af51dc8724851a88e0d8a425d3dd086120e69c6910c906f3e5c06b4817987e44d2408c44521310eb6877823881ef118407b435d861610dc7e58b3f0656084458041099f9610dc18583ad064a0cac5cb8b0102122e6c1ae8b9f0c2a390c5c7461580821c7c40b435d886e3f2c1d6832502122e6c0f1832b16023cdc51f81350f860d74aa891ff2112204441b87bc82130eb41928b970212279c5c746138c2600ba0bec615005d042621b83ad064a0cac58080cd1f9610dc1d6832506562c041858c850c0e20f45cc817d021120de1e583ed112e2dd21d6cb3f106e0eb45a248379f9610dc59f832f15f6028498f48278b5a19be337802e875b209cafe8325277a0c9419783ad15f5209e21b8325065e2bec0668fcb0616341230dc61b005d2046192907e875b10dc7e580410616204441b8243167e10dc7e58811190a0eb44134837967e16bc413c82b035120462489551167e1ef421b8fcb10222d24642860703522d144188e6d1685208e806802e902f078c9aa888e902310dc7e58b3f065e2bec6548b452bfa0c2c7328b410fdf01042fc824281cf01042a680e68f97279c5a047bd96aa427c1928ba28f530c5c886843114f2087a3c4c6f30dad020e18b843104721bdc041473d90c22212399cc210e7a427a397cf432979032e0038b71201621a205bc0cb016d08367d4820d14b9005600a8f6e86d700541b54715802a1c52032c01500c910de00a84368433005410c4727802a53d2383c01510951b2e00a87328d7700546264333802a0cca35bc0151e811a5e00a8822896b005425a4691802a3f6a339c0151e6919ae00a8f268ccf0054a7945c1802a1702326c0151f6d173600a85cc8c9700544394083802a020a1f2c01507c9191600a942a8c4700549554609802a3e7a302c01520d5180e00a8c528bff005490a45d3802a52822b6c0152b1914be00a93cc8a53005461e4507802a50da255c0152a9d11be00a947c88930054a73440b802a525a1ffc01528d50ff600a8c3487e7005494443af802a45d200fc015003d0eb600a8f48873b00542e9439b802a3d321c4c0150bfd0d9600a83648703005445e4377802a2e821b7c0150c050d8e00a8c18867b00541b1431b802a2dba18bc015183d099e00a88ba849b005445f4247802a20da10fc015176d07fe00a8bdc83d70054615415d802a181208ec0150c1103fe00a8b1481af005460340b5802a30ba02bc22b06ae0112014c01507ee124400387cf17f630945e590e50c4207ac01485af10e617145db91411822015c5c48fdb25820f441c4894d0a521eec329867f14a2292c52b840d204e25cc4c288e112b60ccca0f840b25d20db202bc01503d600a443985af07ee00bc00a8bfb184a2f2c310849121ca02d4a50866f204e015c90a9224816b19bc7eb833d1ffe0472014c01503d62fec6128bcb0c42124487283f7000e03fc329802f00521e847ed8507024a0f2c30d861724a6139c3ae8fff0e0e5282014c015000e12441fb8bfb184a2f2c0f580ff005e194c310815d14a2292c4ea8d03130a015c7ed8029015700549934029802a30945c48389092243941e88bfb005e194c1fb800716a61164a4980290a5e043c58a84370c3633d41a78f3701ae321434b4057816a07fc64a80ab00ae46020ffd2671f7609349d3811f070226a46974057992a02ac7ff8056816b0cf47eb8fff0156186c2738057296502ae08f80ab0169015e67a805682bb00545fd802f0ca630945e58621129a35647188c06823b141c092956100ad03fe00a8bcb0c421244872873f0f9e4b046ac821f1ae22204442829116de1e841e5811d00d607fc2118959144e1ef407f805309de09140ae8385264a00ba0aec0150c422a944368e4d14a2292c52a817513aa27ec58a9465263e3b6c2b68b3516a623f42b540ff802a35c45b7888507960a440ae8aa5078a0e6c4368e4d14a229540ba83fd129627ec58a868501a24c7c76d884906122cd45a986fd039603fa08ed08113ea3424434886d0ece0e1408e421f802a2f2c310815d154a1cfc3e78a5d14c634244fd886910da1a141cd84fb0fd507ae00a8bfb184a2f2c310849121ca2a94003873f0f9e30ac5ee884b0aaa05749608d59005e07d41cd81eb00b613bc27383c5139a304486b81ff14be29744ea8d0904ce49ea0ffc291081907d62aa862110da39345288a4b02ea27546b58cd71a3a15bc2cb8fcf1ae20a4435c41eb802a188455283f729420e6ca5983cb110a2ab452f8a6313aa27ec93d94650d0a126c28d83fe835321041928b4a82bb0e740b98e4c82b700544398c851e85049e8cc86e681fb1cc42bd40e78bf24822072c015268e2dbc18b8ba0804f0054a648c18800f001c7d58027284d01360268760816f0294a624007805e009c4388125000d02ae5248f5a8017123c2244007804e002c003885909d21e2430c400b804e21c4005837d07023fb4125899f00af05a40b2861b2aee5312005c02710e2015c005885901560dbc93340ab804e21c400580ab016e3254013885921ca210482e831a816f002c42c81ea8157009c005885921ca02dc0559550816f009c02b8871074a)) (q (ReplayFast.packedGroup 6 0x5c66ac80d71e360d8c21886ab002a3c2442f910d1056427c3108833226a112439c838f14a615642ab8e5324a6247432c83db0107100c34b89c11cc500f678d8f0906c6217c08a910d047200f406b8833265e4cac2e9876f0eda18848dd83af05ae294410281ad20ea1a0201ec3f705ea356411c836308621aac00a8f1b1e12217c08a80d7221a00f417283e1040216248ea80ff0c960a8c2ab81d11e42297c52e8a63141a286c4fd8171039a4f6c69386fd010601a4286823a839b32f40e68545109a4cba041c36308623c8453189fb14be28343b380831a4e0a0428d86850c3a1884468909e85030a0424141d19e12155c2ac82e507ee35648868cbd0cb20ecc0e88765083208d44d78a5f141a37e469386fd087d07467848559197a443432c85570766194c10091d501fe0f8428684f109321bf401c811d1bf216945098473129e20cc7f79135119e0742286c233051246a41bd909f070a188492944f18ca61aac42f84f11a4e282c50d875509ba13ee092861a89e3155c2ac8cbd087e26b4419846d226a23f446781ad0ed50a8e355885f1fea27144e186530cb2287452f8a0b046a1d9481282890dfa1d5426e84f10c26187486f420183fe1c1cacb403d85ea356411c836308621aac00a8f1b1e12217c08a80d7221a0c6c0e984ff07960f7401e88d927b637e42ac85570aaa19645058a130846106434b8d37143625e44df891309ea08cc0c9919f226a086492d900f018500f618d80d7022a13fc1ee82390862074c1fb8f1b1e120d8c42f910d197a1bf437b84fb265e4cac3108641007a027c1d08204807b1db43b7885f109a1af41f7840d11ce257c32c926b007a0a8c7fa8a5f0a1a252c1004641813a1aac42f876d0c4208144c783a10ab2155c426874b081a38e4683926a8b1f047c02f44ff847210c418d81d3002a0d8c42f8ded09f720cc10c42f590f6035c419845882eb2974016932a827f074c17a409986ee05d465e91350ba60c8c726858f040a19641ea80990091045624890e5022a03fc09f8377221a4cbc78d8f0923564caa229c639046907f632088ee822b035c1cb849101ae04542b081eb221a171410f8f2f027e439400a8833265e4cac31085d3056e394c18d865311d50456997849121ca04fc1bb881f103244341b18cbd117e1dbc3b6862103fa0d9c99582bb057a1f4c5288a4b14aa275466b89fb256e045484083d508a50de627d850109fe2a644e98ed2860701545118776827f04fc0fecd5905724caa09fc3791e363c2409f80db07ee206488691d506820f8438381eb092243942af909f0c420c0c4638d6b14be07f209fc13f06f30de418d413f81ae20cc2af909f01ae443409f85378c420e5a167c8310c9504fe09f855f226a0ae46ac849121ca0f8484f80ff103e035c8868363059e376c1cbc8311e110b3e15c8d59103a20648868cbd13a2275466b8a1914a246ec1b9838511020dec32982838466080e3aa817389ba184a09fc55f226a0ae46ac849121ca0f8484f88bf01fe207c40c80d7221a0d8c65e87670c3a20c4784864b0afe27444eb8cdf13aa335c46e89f514a242048dd923d06e60e1416582cf109a3a5c9b8837b081a051c0ab828d05061944adf81a50a2608e436286f104050456164837710be32f411a8e971a42235447684310f6e05cc1e289230a6e235c04f8397022a04fc4cd48ed90be3a5c3db88ec91df18fc02f48ed9a42108a475c5af204e07aa474c1a518f501ee337807a91af0ddc89a885f197a220c69088d50f421edc0b983c50a5251ba46ac85f0bee220a469c12506f923464579486919f0c2c193901301fd23364578d1491930c9c07f48c78172034485581fe918b184c0b1802e82e705cc0244529a26a14a41d78a3f04712306a7b8b330e0a2ed245fc3630ed20c5a3d8c6ab0f62334245ec1c91bbe086245dc663163522d6164832b112200b458b461985723a2a0f2c1e506010d763f084fb0fc9088659f8109086e0cac580861902123f2c1ae8b3f06562c041108589116a2e3c073c73101cd22de0c486370d4122d61ae947284432cfc1958b01086e042430c835d173622d45c78221173d22d659f832b16023f2c21b810906161fba30ccca917250d4e3188612854b21641a940c981920a92037c86100dd0ac61f082b088cf119c06b40018ed20002017c619005d185e30b802e9117501401746418c8200ba307c60f005d046e08d802e823f047c0174125824a00ba271c4e3005d18fe31f802e8ccb199401746618cc200ba31bc637005d18d631a802e8c6718cc01746318c6200ba274c4e9005d139e273802e90c721940038f8090772194003886c8fa721940038dd08b9317243e9471d85721c721ebc86307ad082e42c820a8a5f0f4c41d446386a2118a20fc3871115073e1ee81ce80c7107c03142b186820ac2135c71f04d5037629780dc91672194598415985720562455c15322b5150e8d9909e82b7056c0f544f789ee150a038c6f500e11a06010868091530c9446740bb999e02ea07dc33b01f512c6a8d84b08e97008c3a5469d91624352063c71f018d18ee8a48d58804b009434e45f58bea18ea186c30d24850cde19b93ee829b26a40a647218e221c82452c5ed1ae51cde39589f086970d2c39b46718e2219c244fd5f5213d022e04580d6816702cc218414982920c6a0eec26503b9) (ReplayFast.packedGroup 6 0x22e404c85610106054c0d386a50a960f9c217842d05560d0402f867301b2070608d816a834f061400141538106000c45c809907ce06142178141855602ae319863700bd020e2b08213000622e404c8767028202ac06b81c10106153439185e110261084353408382a607dc11c8431237a001c1c2821f008e1bf48c280ff034e0e9c1da8d59010644d20d3c153034d07de8bd833f0e4a071409780451b1a017a0e0c00301ae084c04c87670b420f9c696870d1b7a3704362883304ee36e49b940ab813205042b08213000622e43b380d7015607dc2d083e7030a036469686a519fe3b846de854b0382342a0fbc0ab000622e43b38ed503ee10446fa41f7815602640a0800311721d9c0fb880b083629c20fbc0031daa1f32055c0d702820e1400180990de21c343928723008e461407f80ab19363564995808384720ae40fb8969123a283c1b184310d56087c17985590aae04443d8902521ca005404142f3813a0c9c30c41a78c66017a0a0c3850ac2084c04c800306c6050440e80d70d561ac4359843105e61874995932f02de08e40ff876f0eda069c768868101fe0c9c84b42f3917206147688672828307fc12885550281094678d8f0882831584109809900061d9c0a0913503ce469c06b863311721a942b684211ce5050600181411ab24cd431980aa82830b240ff838501320f9c109800311720d8c3b3836705724bec4e8896304a2035c17980ff031a0d046d382ab078e03340a0816a85e71b440fb8725047109462b08385117233a42a586490d4a1a7c0c6836b01fe07dc11c42138cca000a0d3c8311da212aa055c00301320f8446983e1015604941c1412f9172084a055d3350a960e9c1f088b904a2069c1808309083a059c352409981ae20cc0558003025e035c415909f117e22e424890e505e60c6c1b18767226a0adc181834f0c6618dc99a805f05560dd4378870d0e4a10c411c81d3013232721bac8b910260f8c34d434f800604bc199c1250cca185a181d1350636086418880ff07c6377a055c0d7063602ac21b84910bfe0d8c8728f1b1e124cb489a82b706ee217c65e876f0eda174c2fe80370e1e340c83a8e1b013e1ad2134c26918f50bd62a68e7285e722fc00188b901520d8c65e87670f420054386880b10120aac2a585f700be04a442641638796377a097c49121ca157c84f83331ab2326c18d836302c604bc3a0817518b904be65e8821138a262c52f82f307b20dd41b6812f07762132179c9c514be1d0c62e42818b5e4a642e64201a34e152c766416380063c6c784831b21ca157c84f80d701d2058c19982810aaa07fc33088b90402186c30b86330c6e017c36082ab1b5a16b2100c55503fe198418d8d5907b2080499542819e1235641ec828085470c4407f42818aaa07fc330909f1ab220cc99593ad005a25c4100861b0d8208ee2d285ad0bca02e407f831105e508066ac810f02be35842d389890bca340c53e80fe82c702ac21b9135063635641bb83cd06c6157c84f802d13362974248909f06ee0c6c65e90e50bfa08d46818092822b05840be4099879610bc215818d0679000e2f58003265500f6784910d0c9617140f58f2f043d000e074803d01ae1c341b181151e36026411c80031ab2058c0b881250cde064e30d92b90c2d05c63378dbc82c71f3c784885f221a32f40ff870703d615541bc816313a227cc4b192b702e23b4c1dc868511020a44424849b0e82388a0b8c7cf197a1d9c30e8621213e0c0c4688a7506ed058e42f8cd713421d0444040038006026604c80e9917e4cba062c1871049026606b803d013220cc89a8f1b1e1204548868363197a03a40b181ff0e0e4cbc2aa885f0c4203141dc89c50e823ac20b1c3cb1a5a0c6c1ec8d5902e207844ee8f05091e057c0b185ac82e31c4c65c86ed091e015c0db89dc80af0ab402b875681d3035c41991351e12217c886932f0c4203d4074831b07ce078c06c8a8081eb443465e81ff0e0e213a074d10d0c420ab406b8767106644d438980e90f4220348ab92010dd2153c0f0850f111619bc30b40e98ede07bc42f8cbd1d2e494c52f8385071e0e846818d590d7a0f8c49d8e8f01fe0c4480780f51bd9026601e80d7106644d43898f1b06c632f41bb8099147e0c6c37481cb006e4cb204cc37701ae20cc89a86c71e12217c43d8cbd0f42026418d85ff086e3a5c52f8a651a062384049932e81330ddc88681e3188e11cc04c8d5907da34b4844830903fe1c1c07f80b901d102661e890bd155a03fc09a81fe807b3c6c08a80d706c61d9c01e8171032620ac84f88bf0ede1db48868f0910f600541b184310402035c415909f05021c94310824d10be37d4154825104760e1492983cb0bfe4c7c07f864b10660262140c0d70c420ddc43d88332656174c8d5925301fe0d3c2ff423b84763764929423b86ee0e6499541d18e4a37d20c9c0d71056035c08a8f1b007a0d8c7848431040205c4419913507ee07bc00a910d213e064c0e6c31b035b0f8419f8a7083271aac42f8cbd035a297411a926b07ba100c20684231382213491e83a1013e29445298d0320ea271448e82dd0ad6064c27a41ad8c421db43b7876910be32f466f8d09154e48f442686bd079e15144f281ad046a49ac1ee8422835b075465e8a5f14c628344fd8f2b1a4e1c2c25384a5093e15d4346809d0f3d))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10dc18d81c90302068c18d81c9043210dc0ec81ed8bd2033ca4141d98636067475e8b69039202bc0d2c6071881068e0ce8491063607240578b650432010421b830b1e5e22544398805106220ac0a9826704d610b2062c67125be03120cec31b0392086418584370e620bfc02082ad0462068c06381ec831f1cc40a5c2ad018e226a057c219008210dc2fc8da9019e052c10c8437061617e4020818d021a36a40578b670e5603dc11681b7011102be10c80410bf20c2c21b818d112a0c6c0ce8ebd034a151c08684bf0afa08b402f80af10e23ae45b386f3036e07645b4414b843210dc02085f91b52033c0c781f7029607b20c7c219008210dc2fc82030e3e078426b818f08c22d9a101c219008210dc2fc8da9063606740678ebd16d22d9c37988312be106960e48219086e0c2c0d280410bf236a40b385f90082063408680190db205440fb81ed16ce20c493141f78bf207840ecc48b031d06962fc8041031a04340d282a716ce1cac38d84d9045a136c02f81b7088a02920d3c8b111b61aa20d2c22f0e562d9a00cc5f900821b6426c84d302a2160439580191b6906760e48437117a05a4a474199915e0ab48f687911a6633a419041539d7a054c721887482a721c433a929d0a5a08640e481090616054c2dd85890cea02e40af819d0626023c0cc419d8b12057c05c90a1033341bc6b589f70d0a187401741538082054a0bac041089a20cc8379083017211cc26a81538cea4a742a981810a1e040c78a802e81d31bdc379823881c70b2419483ac813720f440b8d6501362c3a060c1ff06562c1a04dc32b18822c4a001c00301d1026631a86128103087c2b080ff0b9a00e404d40038132000c06b80810cc220c478480c1114e3b0a060c1a521ca005400180990106054c06b882b01020d8c84f876f0cc245ec07f876d000e10c41bb8675197a03046818a0d01c605d4693941308e616940fb85e110ce18ac10f86bd0dfa24ec4199135140e117c6e74175997a067448e8175033106765298a610c72220a0ccc61309ba1aac0cc875512b20a1c03540e386c60264041837702a6069421880d70ece000c4158007213e02043b7866122f603fc87280150182283468186ab197a038c52e8d09143648fc4268951033a349c0ba8198833b11cc23d85a50bc2087a0cccceb0405038e1b186ab0f721bc43098ebb0d8a06ac503932a81831db43b786ab197a28745288a5f034e48fc73e888100d2148c4268d590baa1d544a8823319d609041248d27033a0e145058d371b9e4caa040c0d7072e124487281ff0aaa1d9c00180990106069406b882b213e084c32983630eda1dbc003843106ee0b9465e887b002a3fd41ba8f2114be29746b58d0914363bfc91f821f109a1af449f89bd0182020434780e2818327940ff86ab0f9e1c2c6fc94f1186206640ec828709e902060ff84311e42297c6b58eff043e1c8c2a6837705ca32f40608473210616dc04040c183de3c8452f8d6b1dfe087c1bb8a5d1a1248fc68185551fea1db43b782e5197a136402180db010211fc41991350ba60ebc15d8681057a1d2c16f40819e422974684923f109a243c52f8d6b0aaa3fd42ce80810181084e0d280030106054c06b882b0426229c872801506110dd65078a0d14c2201c0d34309a1ca427c1bb828302ea3562141c1250c2d084e0d283630ece000c041815301ae20ac84f876d0ede084c6ac85eb06ee00540bac1751cf9084e10981ff1056001c218849121ca005407183631062185c08f8613043e11f4a4c82830de21bf43628239037a06dc02f84e304e10a0e35586d51fde282c1e58a1b05060dea109c1ff105610c424890e5002a084c23e821f01c71f34071421383fe427c003837706c6084c37886130c2e0514179830910660f22184c05d09d90bce27184470fce017a138c1210c2d084e3558cbd0daa283c5068a61100e069c1cb41a58106157c06b830905e609c402e8767000602640d2821302a60eec36086130e1a427c1bb837508750eee04c80830abe035c184821b06ee427c10981a506e90bce04c80830abe035c1848377213e084c0d282f306eb1f0c87287a1265609241ba43798cca19ca184c55f01ae1d9c418909f010620cc2e991350e1a1b1404c837700063aec1bc9391043614a48728811061220346ac829307a200b44cd8406876b194c30943798abe020c3e190e50f421d9c06b870d0d8a3aec4199135213e0ddc18483759ab20d3e01685328613084c0a98f8f0c25084e2af80d70e1a054c041809900061d9c418821310661b141e08e5b07da0d3c1848e0d06d704947824309888a20443728469061212e43f8434f8e1a28fc10d928310222032179ca3f18b220cc6dc42138132020c2af80d704ee069441983c107920fb472241f78b12427c87283771066174c335925307aa190a0d3ca5114be114a0a9c0030132020c1bb81530ca61874248863501560bcc87241538bd6054c0d381f7213e07fc784861d01060ddc00180ab0426445c99542138132020c1b1887b0aaa292c1098d590d221d0497d932a85e7427c9608d5904270fb40928de6834f035c0d381f78c6a000a0d3c09902a6020c00187670156187406c83430b5a1a5434985e1034e1c3424788131b8209c436241a7892243943e68015273e203c348827318f5054e31880028107035c1cb82130006) (ReplayFast.packedGroup 6 0x8640478313086e0ab40e4830b085222f41c28b49071218841b986531c99028e051883110e1028e0478085062608642488b5703921d9c21b80a30ef21e0c3c08ebd16aa3a0443a814507960f6459e933511a505162488b57219e18743108b491e7e057c0b386168147023c042831314e608642488b5703921d9c21b830b00ca47d40a580a3028a3af440e881f05d20b0416182e71e963bf452f8d6b141a1e247408b4d10ea10f47978b450b6a16620a5c219029a21d4395814a829b0214047831309222d5c185843703920f2c1ec8b3d029a07663cb8187075202320a6ce811d79052e0478085062608640e4843702963af40a6889503da3cbc0c68b4d03b22d220a6c085086e08640e487370082023c189849116ae0bb40328ebd14fe2d242fc871b2359051610c808f010a0c4c24891f500ca2d5c0e48767086e0c2c0518ebd1e96297c53089d512e635ac7418e8110ea01040a2881b0d562d347978805168a1f242da8181029a02e496f82f90916072c375414d9e5e2d1439585611e7e3d1c5a48059012205d42b8414584323af404783131d0221d439581c90082283418589c50aaa22547978b4d102e1e2478b87e0814712445ab8767055a1e2c5aa8f1d219e29743108d09169221ac1c2911a810b023c10c8437061644d415b831101fe124442b8145055a1e2c3cb878d0ef2001c84f8187015e019409480ff197a1d9c0f7814d07c63564016838f24d2414c63b8a5d14a208dc11f823d1d2e3484681840d08461d244838937138a06c42b58085014505360c382ad0ece10a46ef8385257e194c1b98706828b023c89a831101fe10dc0c0882b09220514133909f000e44d43b384370616053452e8d09005a21ac6ac8385049d05364158491028a099c84f8007062e215c0479135056e10dc18583b5029a10b41dd83d91ab20ea499a904d0a160194708865304350eee7a5888506c6194c1e0904c876b1d9c1e583e31e96220c6908d5906c61eb41fa8423071e49a48298c77209a249c4a98a510bde04a468183ba828b023c89a831101fe10dc0c6882b213e1244003831710ae0adc3b3821903de0ef41e383851eaa2944525897319ae0ed43c1904d266a05146ac83d918ee1cf48ca903f1a42194c20c816b128602e455782f8876b124441588570ece427c1e383851eaa292c66b827b13520c5c032879b1c22142c1da43c7886e023c89a849110ae0c5c4158007213e0ef41e3904d00ca0fc452e8d0911a6141a1f8d04f07910f1e21b808f226a124442b83171056001c84f83bd078d0f361e69134878f0f1c52e83cd805a0f264698d58878f0f1c1ec8c811ab10f1e44286530c6e0f0608d8616877b0adc3b383cb07c63564016838f24d2414c63b8a5d14a23d2c69091951a060d8c1fa8423209a249c4a981290bde0eee82b82dc86eb17a4a41437383023a3c067827b099e05aa190c0410e5649c2184c2a704f656b210dc3cb029a184a101ce8110e9070630e81728263155415b80bf05da220c52f8a5d20ea34243e284411e8a0f12097c555056e38447ac8a5f14ba18ac6b590751a121f148378f45017e18b2065c3bd064102be1e583d908524cd46ac408f994a0864439830916da1c9421b82ad015e21d418d8a7716760d245b8812f0cea1744065808f0f42203428f81c116d2153c400850f1062019410d837308e629446b582030261023e06580af10ea0c6c097834916e20864439830916da10dc59d81c906160dd404783cb1e3a297401683e316b10dd618d81c9030210da0e0c0af10ea0c6c4f3812e811f2dc41568429011e0e1433a81c11ca5023e33a831b0ca6023c0ce89e716d10706418900a833b1c94067816b0b4e16b4092811b0bbe123c9d6805f08d238fa065c12f06360d245b8887306122db40e484370f2e061c0658a4b19ae0eec44a80cf033a3c741e5866f038106761848b6d10e60c6c1a48b71086e072410c877900ca1e5c0c381290ece001c156830b033a10a41e583e306e90eee21b831b039221cc1848b6d069204bc0658a4b19ae1e5c0c38b71000e0864156830b1d62351c0ce8e6e81971d9c33a8b710f46032a1bac7b70f6a2cec95d8b5907e231dc8298a4b0e922684211808511950676185843704320c6c0e480af06122db44398725069204bc33a87970f4206743bc80650f5e2da43db87b5030e04a43b388750ba22dc40038b3b06560fdc1c28413029e05144358a5114aa35ac4fd883d09d6106448983750962033c083859f02d50dd60578875063604bc2e8867516760cac44a808f0d161294801419d855a2902097c31b06922dc4003821910e60c245b68725086e0ab459d81c906162d94454818d1172446c09783cb266a067495d8b59005a297439e8f1d0ca61e84351919d148a17943b38779242e0fc463b806514a21d244e24349905621ca184c31b015e21d44398e8110622d7a164c5e515210b1632c887d10fe1f9413191f904d70d24064424989ce184a109c3bd1a6646f40b485bc8347390c75e419d870a187434e89a916e24894405410b8216059c35140af90e60c6c0e480af04262da4797808f112a181c0d18385033a3af45b2849110ae2cec195843707ee20c4438882b000e2dc460b92411ca6393416282418f5a08be3d584ea84270c6c0ce8ebd039202bc5b281d910e5080e337861283b320c471e88708347)) (q (ReplayFast.packedGroup 6 0xbcc13841a3836e07841144191a13e4a9c0bac0a51ab1059e2f286690592569a0a8d2a71ab23c1c09bc0a5000504ae15383a70496070a052c18d07c602941d38226814b063405580a109ce4cd4052805e81431994309404d80d21972004c8570032427c0038317011e44d40428145086e0fdc10c830b221a02840ff80090256194c32c804d0846128c52e802d026d013621b8085003244d484f8857221a0864047814507ee001c050830b001204ac0268317043e14fc65e81510c4e188431283cf1e120e7c3b98ef11062199a0a8c437010a006489a909f10ae443410c808f028a0fdc00380a103fe0c2c004812b009a194c95381379ab20f8c0c080cf026704940b540f3a4ce1d7c27484e707c64cd442a404d8ca60c5c3d0811710fe030c3af876109ce08cc09980f31ab201341f18578826732f430e86270c4a185c1e7810f009a1dcc8298d5882570c5c10f910d0a7e427c0038cbd007a188412840c38f5a1312051c4a3098a220201ec03d0d12350c4fa87ad0f5634247a2867d1d5d00f6431862721c10026133910d213e001c15b80db03de0fdc0b6803d009e0e844318137025604cc5288a531496275468189731d06335c4c282dd1dce3564004866b110a1e8408b83cb085a1d7c2739334801306ac18b8cd70946087c29f86590cfe01ac4af80c9001237fc3f186f10cce1e8408b86c50ebe003641894988013335c2518659083224ec48983f50356077406b81b1134200240c8800d018615d417c844d0ff60b1201ed10d213e0c5c65e80db07ee00f433d865909d61eb41ee90cf0ee21dcc3cf403d84ce443484f8007062e036c1fb815102a6297c52e8a63136e34247a289fb062e087c886853f197a036c0f7803d01461a120a9c4a3045e22020a8c16d213e036c1fb868302a209043354151870a0e3c21683e31ab100f618b821f221a14fc37a866708620544418803c82a314dc34240a1862e087c65e80db03de195c050866702a214dc71941518cae05442dc89f513e6342466b91891e8a128c75884230fa23bb41e740a18cae05442dc853f01421a2c4fa89f31a12335c8c48f45094601ac211895f079e03243b88625145d05468b08e4910c5028632b85b90a7e028452589f313663d1471980a38a720f3c1f5862111ca269c01d845a814316e466b9189094613aa00cc08f0626006443a81c9169202840d14059a32e2d1200cc08f0626028c59e821902a201641c28145086e0c2c020871f02a62d240c685f91e7e0224781853102be10b40b3837f132e08b40fb80190d32185a0a9c153033a21c20a9c08f0626051410c81511e5e2d142dd90a1086e031c38f849116ae05345aa800714e6036c1fb830b0ac215543108471074621cc70a8d6b02e9028e10c808f062612445ab814d16aa001c0a8814501b610dc1fb83d903b221c405080a310ea010438f8f2f168a15542da81c9169218840a98aad08e231b476941c9814207640e44089831a17e404440a381423af40ec80a2814310dc04781450626086402c8385055a02847474203916256b443c82a711b50546439808f0626054475e8b4d106221c471e81c9169105460478313169a051410c8437055a054437886f9113621d2076c75f274e139c02f406382ce0594452805f01da018c11341d9811e0c4c896405980b20676418887282a3023c189883d086e054410c8437055a023c18981451692181c2e888750e62067202cc08f062601645aa814d811e0c4c8584059811e0c4c02c8b49029a07260a28437031a086404783131d7a21c41858e8110ea17e40aa8b451d72205c0448b4a82ab06340f640598432023c189849116ae21640a68ebd10e2051421b830b0cea171c310886d10e629444ea8d6b1d0220f443a86f1102e3cbc5a2805902ea49ea0a6c8710432023c189849116ae02140a280db086e0fdc18582ad029a446c5a485c702aa001c5aa862110da292c52a8cd713f620f484086f103922cf474783e3086d07264368a4b14aa27ec4c283d9057e238c773836d0f420a2c406840d0a5a24ac346812b02ed05560508d9e829b023c189814d06922d520a6c871011e0c4c0aa8b490b8e08642488b57086e0ab4042814510b218844368a4b14aa335c4fd883d0de2069c02c814d10ea0676797889a829b0864047831309222d5c4328085028a10dc24c89e710e62d340a68425082606720d3c88114121a120cec65303390536156814d079606fa0aac08f062610dc0a8c0a1117905365258cd7107a3c743789078810b021443940cb855a34cc45780ca82970104398924904f208c20a2c08f03920a8c89a4129817e1a5a085c8f508d903de0c688b110ee042a062c18d0f2a22c418487990a22069a052c11f1fda055405284e9005d028e7408870810b20c410c808f010a0c4c2488b57014604a43bc90b91d7a10dc0e4904d061621c407b8203008217e44028451018903de10c84370392061c1858145011301047819483100a022424580f6828b080c75e4129814608640478085062612445ab81c90ece10dc18590b7055a1e2c3cb8b55030e04a40a28429117a07641c2814f167a041c1ec92bf019e01620a2c18702ca05840b4810702a2185a094c4370432023c04281c90626124405190b723ea2d5c21a878b16aa20c43cb81870252031c3c680650f6e1ed418f83f709d6028443a88710b96) (ReplayFast.packedGroup 6 0x8a20d8c019086e08640a28085001205cc09b8857226a023c0d8805b80b61c9443941bf89d21d7a02dc2ad00b620320dbc3e31d1d06c6007909f0f4204ce0b38181019e04cc6ac405b801e427c15691350a3e06c402d81b71ab2059c3d08fb8836f0ab41f18fb90fea06fa0d8c51f1d361fd43af4175855a1c640ba88010a9e1ffa09bc145086e04dc0d0c181019e04ce1f1866f026504de21b8219028a0214004813702ea0064041885702e6023c6ac81b1030206820d8c3d90e320ab489a88af213e059c1c79053257e1e840878653101a16140be850f0a9d068621b8219028a0214004813702ea1c640b982ad10263a6c68c851f02ef143c08ac169022905d66ef81650cd2085a09bc8570032023c89a801502ea35640b3813682eb00649978857003200542188009086e020c0328173043e051406d808f07ee05d4181910c82eb035c0ba8a5d1a1214dc75741758d56217c935888305d60f74211840d137e24ac29b8eaf14a624743a68d0910be49ac4fa8a0b2826349c25384a508ee1a340bb805109c105ce10c843700d205120b3c02d25c5002600c80090bd501a60c081ec8013002443940638bea1c7c020818d00c63cfa004c01900d2045c00180650692427c18b8007028a08640048041011e10dc185872b106221c40b38f591c22188452e910d1a1217e438d8507266a0f8c1e641678e561cdc0209135197a059c0ff87070aaa06342fc871b01123c0c02f84310d7e053c15283c882cf126489a82b7197a3cbc218816702aa44320b3c6ab2432188432c8a51219e4acc2f98a0d07ba131c693406980320d2484f81450432002421b80690ca6059c30e8873106221c4310910d1e7e057c30b416790e601a41a48009003202140a2808f043210dc185883110e2059c79780890e0d059e4188737213e0c5c43d8007093244d465e830b08621e9c9538d5902e6220c1e580a504ce1c1c0b3818700be139c72a4167885a0ea40b34173856e297c52e8a0d1a123d1491e88c310da0f141f582d31356269c0d1843f103615140ea86dc80d31cfc00c8349213e0c5c43d8007001212640479135056e32f40a28219086e0c2c0b985891e5e035c21888310f4e21c44408a5f14ba2834684802d1e8a48f446183c507d625444d589a702ea4434310866b05a60b440d1881b0aae15140ea81a10dba09140348482834727544e28e990ae505ce00c81ff02e6035c004814500320d2484f8317226a32f40478219086e0c2c0448831086221c42aa82a502e905ce0ce8019221a07fc1a4909f062e001c89a814501b6023c21b83f710e207ac2aa862108e215bc95b82d31c9a21b46bd815282cf17a402092a506e905464588203237a434c2a38ce8826f00649974131849654041f1860f0c1902be1f188d28077171429f87a70dea28b451989d5141a00344fd90d1013e1a3401d892f02ed003650689d50b8a1e9c37a90d10ade206c00640098032157c248800880773cac00686ad08b9003679586d70daa075c3a3400980320c5c04281450432215c004803b0f42045c3d38431001a21ca02ac5e50dc50036389875f001a1b140db8167024d00ee00488570032427c003821f062e44d465e8085028a023c10c84370616054430e803b0cce015441888710c5618a41e78131032202bc44141318432051441888710032427c003821f226a32f4047843706162974531802d1ab2029414180650ca619840ff85b30262366a057d09f0c56001c18b8cbd03de0fdc1ec83dd1ab202bc329888114ba29846848e83118619b405280030fc502be30e828280ab1bd421886f1031a427c003830b1e8a1dcc5288a53149635ac7418cd71102220c62e865307960bb46ac80550fc60a4c0d180af0852016c0d840558a5a12a425286a1096a17942cc81fe8077054430e8145086e00240c688570032427c003821f062e023c89a82b7197a0864185887300760e7c7a287731de629445258ef104c2340c6b58cd70a5a064416e88811106317432982ed1ab21a842d785f1096a179443889c503fe025c10480a508da1acc032403b828a10dc42b8019213e44d410c830b00762974530802d1d06356402a81370fbd015600c909f226a215c01d8a5d005a35645308e831436297c0a28437000e023c10c830b0a6a14ec0b98019197a01544e08675213e001c0479135056e051410c81ef086e0fdc18580a509f2019400190752ac61384336827f0ea105ce0f783f7074204dc0b9403b8c3a051421b818d0032427c0039135197a023c10c830b0946220462e86531ab2072401d852d03221a841e785f10c5621c201dc1c90cea32f406d81ef07ee070c01d41c98c520e5a0e1c3a1026e3bc201dc66d0baa0f3c3f288e5145a00ec4db84b3095e159c27c41918946178c440417390d63bcc5258cd7094609aa0a8c0090032087c0a8801910ae0c5c29d85350032023c89a909f254e35640a28437031a19d4003821903de0fdc18580a500ca000c7358f59219e2944529865305da0f746b58e83123a100c03586431382257c0c8956305260a7c05782590c6605cc3a8419189521294104859909c2206c3a641518032023c89a909f10ae4a9c6ac8145086e00240c68007043e0c5c04282190616054437886f50cce10c40c88065000639ac7ac90cf14a6194c1e58e830fc60a4c21480af0752068c31981b18c26))) (q (q (ReplayFast.packedGroup 6 0x3de2d285a7248e03160af861a80db20ac605882b00d902665e485cb176901b607b8249013220bc41680c505a632a408c801100da533a062c14d105a16bc062818d195201840a8887704bd03162d783430955026612485af01ee20b4062809905a501b62e7806d15f50b4e124814d116212ac1a0882f0c220b4a062c0c504910ba648183ac84bf053419f88b10d52151c1f3825e81ef03dc05a82e881ef03dc39382e9905e002441f42d3a99e00442da948c81ef092417482d301ed04660a688b107c60ec446d811881ef053441685af00c212ac020815106ae03da174c249105a031606285af0133053445886350132198410b869f0a0a1b02062c5af029a018406284aa85cf0b845e4889d0b963cbc5da42499056092216ece41188221045d88679013502261ab808883b700140ed927c8427084c33342d3829a18d404c866109ce44cc2a88ce9082d09261248622818b03140a842d18012210a124c22f105e18d4420830b04922d2c071832b03c62c3416894bc849318d412442d1829a22c438f877f008205442be879885932d0c2aa8b44849309240a64119829a0eac1f1887906fa04643c342498cca092430b835f02361e1a161c65f0e9d0b060018a3706c50a9e77f8c8900490a9687a821c85470fb41be428b96be171c5b2427f8c3e37ea13ecb9717260b1c5cd418fa26a439488683d108b242f40c7414d90560532124c63f049105360a680d684b3042441f414d90560532128c1530d0d05360a68251230620bc0848d9684a320ac0a68bf2838f2e5c5fc8bf5112e4bfc6208271038e2d9211ecb910b8e2e5a0e3c15b165505362af814d04a209f42d790550b96071c415882f105a2d2c042834304b1071e0a6823d105609444568f37038e1c5c5d7427d90562e64415882f035109e6aab8b83169a182c44182852ba509de69b90f3138508f6415823c84e30cb4856423d847a09440a688ad0c6a09c4330809928da516a138c14d105e08f44168e1304b108f6128814d047a22b4417863504e209dc33080990d8236fa13bc82f115a08f431a827104ee3f2ca6c918284ef18d438c81e30dda1b040504211861605cc1088fca84a320ac06b814d04a209b44178251105a00241354271877e0bf2136c8ad0c6a198404c861728da4f7a135c8410b5e44ec130c6e30b9909664208f63107e16bc25580610de215342bd4251905620b44178314848b53645e1424182ae185a11ec635066508be417822d801221020a6c82b0299089e8be88448407151c23282028443019c5eb41f789da05f20e1c377064632a407f414d81ae070c0fb814d105e086e6548172829b070c417814c842f19842d241c3838607dc41f82138bc244ec05a41f781ae070c5cc882d17862f5475c8e2900ce02d40fb872683b7066c0ed4209a0ce338c8bb41d986ba0762101c4e70a3107de18c8b0d028a2d9a0eec0851081076642287e4838720ac0e180d68133198404c41c3905620b40e1882f0cce076474081c9168107665a181c9810a20fa0e1c82d105e2d440428bb51d422f220cec66727e9065615d8520831f04d407f418189ce049401741759682175c57d417384420cbcaf64145868a185209bc727068a0792063c08b1081023e1f6816a810b0c941104065974a0cb459c405b83be0c0200cccbd08321a5c1d989af21ee1b7437e8482801f465c5bb4009826e05cc004819d03d5002610c843700120ab40a2800f018e1cc444d400f831e006409b81730e0e124442b81ff086e0024047821f00b61e84032800f0f7e001c0ba843080cb016c3d0818f003204dc0b987070922215c10c843700120ab489a8085028a023c032808310be06542188719110229746848a1b0e9a13740bb88af213e059c4358d59070a06da0bbc181055a204c74d81771a310656248885700ca217c00c805b0f42087c0c7813702e61c1c0ff8175011d016e00c821f031e04dc0b987070922215c0ff8009010a023c10c843700b6019442f8195086200540bac47d246235ac50681750b35065642f8083221a07fc89a82b7119a427c95a825080b705cc2488019086e002442b8085028a023c02d8218831f04dc0b98009028a086421b818f07fa002410c887303861c940ca41c382e6124400c821f1036205409b8707221a215c0ff8009226a32f404787a11102297c52e8d6b1a124bf42cb8909086202fc3df8065265e1acc712807310c618b20cac009086e021410c8173055a203428f8873032a23120d8c5850ebd065630e808502e6124421b881b102a006409b8707221a215c0ff821900120ab40479135056e32f40a280db07ee4cbc418847110e2383c1dc82d31c96069a0b9c137003207fc0048085028a086421b830b031a07141f48ddf043e0e141098007213e05cc30e80ab0c6209dc13688710b6606c470a89d514a221bc0018763293206520d8c44d032b470406b4173886e002410c8085117205cc522887282e7006421b8009061608640a283e9031a12446ef8213213e44d40b993351ab200b452e80070796215c3d088890ca6058430b417585de1b720b9c3e3275904de2488173043210dc00482ad011e006489a82b7010a05141858137001e427c0ba81b107d2377c1e58195284a152c99a8d59005a25c40df8661092608ea0cac5e51bbe0fa415681650cd20f8c0ca85ab1d9a4eb42f3827d0fe6) (ReplayFast.packedGroup 6 0x391a21ac007269110ce0038d42884b001c8b34421800e4aca20ec007247d106e0038e7a882f001c8fc4413800e2a8a208c0071e89067e003819e87fb001c62d43f180da40c21e6c00720e90f2600390d6878f001c69043c1800e42021dcc00707710efe0038934877b001c4e243bb800e26821dac0071de50ece0368ef48763001c69c43ab80da2aa21c0c00711010dfe003888286fb01b41c0437580da306a133c06d04cd0936036824c86e701b45b8437180da2e8a1b6c06d162d0d7e0368c12869301b4614432580da2ee218fc06d17bd0c5603686508613001c1b6426580da1e720d4c00710d10666003874e8297001c3a640fd800e21aa063c00710dd022e0318c0101163124602408b8922031c0a581a900c6300441f84c91082505c2d7808b0a9a03f2063c06d000e30240a58b99035219d4605806318022d2c2c480c7185a4f6460180a90332294c525891d19ae1d346b78f210427148c32140c7800e08b40a58b990352302c0318c01018e29746b780070b1219d431886610f1e185c09294ba818f01b439f822d02962e640d48c0b0f9e2d2c6048a971a1234dc3e98f1f0a02031c5b3846724ee04ec13287ea829706a40318c01045a084c5ea883f2662505c0a58e611619084e31888b90bb2084c33086a3233a47bc0c58cdb092649542c341a980da3024184943f1732018c5a583150c0e06a218acb991816300441f9331282e0c54036800717322fcc6048a5d108220dc6428b6723d656aa18ac06d1812342401687d317020c4630e82488613018c600822d107e1bc49989417061220dc4204309855a160c44d43038ca6186a180c66f0c350ace0038a4c84f71874019427588fe0652109c5d9042d031e2ec8342806317b42a683010612191c13d8275030a00c2031c4911816031c116806317e6390c6cc8baf203a2f52031c2b3045e031c5a5822d107e0a145c0802d00c629741814063818e1f3c41f82130c8a2a5c159822f16961b1c016884124d2266c0458a5100c605146818b9905e22d9a181c0070c621f444418333297605bc87642b3818e182441f422f80da3022029c1e300a5031e5a5822d018e30141178bf305662fcc5cc8f2317a908be1178baf0ff22102117c22f04590a8666b800707a635c44418d210b1a130a142c22d0c620cca117c5ed0a9a1994318822e80a7049406c866f07da40840b5404f80da001c5d18aa91716545c15c838703f239f47b68d2100f2574c20482850eea256c150804f00a628f4875837085e30f4c04941f78f7e0c0c3b040c7845a0c5460280c717e607dc159d01d1f3a2eba0fbcc050566031e1168631117207dc116863106022ebc6d18bd480c720fc06380630ccd07de33085d906222a44450869f02be152c0fb416380da2dc42a1816305e10c561168c05062a20fc19c901d05650c56596863106023332189c727107d018e116835700c50c4638c8a910f7e3a1c33492f10b4d0c2645c8717060215347d186468607153438b87c6860317b4a8f42fd911605aa0fac1eb03e909460368007213e3c2488686210e0e07ac179825085f305bc07141f580da001c872910d213e1c1c0fa81fe85e701b484f910d0c421c1c83b81fe85db2c2c8ea8b7e8197032c48a8044852b192c14a81ea859b001c31082cd0596237c31e42d19e5e192a15fc2b9056e35648ea831a82970714156835702950a0e00383a10c56027c102426d874218ac04f8a6e848f158c38742418cc217842a6822f84821a82116c06d048d07f61d48f68833301b40038b99181202a462d4177824a03de1998de70155032e15687191b91001e003806d905601b407b882f0195053632580351e85032e41580d7105620b4a77822d105e032a088c64b11d605a480a40cb819612440888459002104460a6812513dd032e41582bf019603de33282f28197035c0658607045e0afc0bb82bf01ae032c303814d02de50b40a6833f055a22bc3988d5519d20f9c6cf40cb905e20ac4168199029a03dc03480d701963b443f48f4305a103de15f81110196066407b826d05061e4c0a682ad0e6222bc6aa8ce903fa0bb47c280d685db0cfc219866f04810a0e0a682ad0e6222bc6fa426d829a0ab439888af1aaa33a43bd91ed1b5a417c6d740f783320474065866f01ed0446088814c84af0a0c5a74199857e032c1364177829a0ab4457833f04ad032e41682f9057e1c640a682ad115e032c7978d5519d236b482f86b68197053415f871905f222bc17680cb0332147c0bb42ed857e0bb408e8d6d0cde123c35b815f03250be615f866905e50bbe38c89d113b6318c678927d201e072c17742f3829a061431a86170b7a046c69942ef8356015a176c14d115e1efc3bd8d1485a717841a142bf905601b606b849100d90466337811880db20ac03641518d661c7209bd0810d0a1a1c424805109d501b6602882f02a201b40a682bf05da2e0422c813718020da40d241378682078c16986f10cce010409b888685db47543038c4118022a14175c72710790b4e09a8306857f20b45868b4b09be2f0a141c32b1621097e582832b16850546417806d04be20bc0368151001231246008077105a3cbc397425f97f200244168d9717910926337828280ff218481f927d0e8a0afc1ec807e82a320bc036882d0c9608b208cd1c9191a057c97884e90c35002e274800b0895)) (q (ReplayFast.packedGroup 6 0x3160828531018a2d0c11e8b3e8503382430e897a847b00642f08e290dc62bea062c23d018a006213cc02d14ba25c415c8a0103fa2da41e384d90c8503162f086610482085c2d386330d82031211ec1050e7e00642c486750f9e0044016899b14ba0b4c50081fd04f22e6a0fec02d14ba28a426941058a6200642908141020a2d0c5a681fd168104162908019028214c4082835f1aba0c940e8c6f9128d041629080190282074445c86610a6208f4023883f10821bc42d785cd10ba2144813818d057200b41c786a312e2297430e8637015608141558091020a02e4a5c801f0f2e36ac405423d8032148411e87970c6e062c6c187fc847b0ab42908725003222e46fa42298b9a21020a0c8b90cc251b40a086370f2d088e330945b0c25074629881d083fb1be473f41d18a4200643bc81410cc207420fac02d002107461408840828322e4330946d02820bd20c7c6fb0df22c8a09ec83f1082088c42585bf027903ce15688b903a21e5c0c581fc80330b5c88690e5226a32f499780190d8e14c4784862101e60ddc2e987d314a2295c68188e105e20c6c09b818f047a356209bc1f51e1103ce16b932f221a14c4784862121ca44d429080190f9e0fdc09b84591ab203cc152808303fe07ac3839251259229445258a5513aa335c4fd927b1d0a0a4424e8006826f4cbc8868f090c4244d465e85210452020c9288a5114aa27544b989fb026e2a14152831b03fe07ac15b847725923f7454c4137855a44d499785210e1a35641f28487013a06ac07f84bb12fe04da152c66f054903ce3df877901e50b5e00c82d18a620a9e14a8840854b0f8c092861b0c2e22ac284831484530ab438687bf0ef21ffc11480f3054a1b1425b8de0852b07ac1688f4284531c343df841480331484298822908b20a54997913521ca44342188f091ab2188400c83770ba600a43e983630006005452986ab219e394c48e83cb0ca612a40a5823309ba0dec1d9861280333c24886932f0c42356411c843107ee0a9c16b8363010600543559251219e29445298a4b13aa283448e8cd721a212a426482c705121d9400c82b707990b5e886932f0c42356416b8a5d1a1220ec176c385015d0b5e6ac8779221a4cbc310851b06360adc17681ff01ea0b5c75842ed824a02bc99a84e706010a9e784910d265e07ac2e2864b0b620afc10f91d50e460bb452e8d09054e020c92842ed8636087c391932f0c4208e421884c9054e0d8c041801509fe1aac92883dd084229442ab8559141a0062153c621054d08f6092823c852b08a414a8bf5215a2caa14ac5310452365c5e290ad164908a629882ed265e44d4872910d1e12188411483770ba600a48d58003002a03fc8678e53079617fc98f870684533c24886932f0c4210c489a852107ee0a54114836705fe0d8c04180150d5649448678a5114a6292c48e8cd70332052c2648f210512137432987650846186c30982b7137e047c22d83cd00be13bc27042ffa21a4cbc31084310e4a09fc18d82b7054d0b5e1e587a107510a9e3bc80af070a4cd416b81810356144c362427f8ef244349978621197a06b40ff87070aaa0c0c52f8a63077227546b589fb05760af493d827f054d08a6156910d265e188489a85210e4a356415c838f005a121c10289710356027407f83570452072c93e8ed106350a561568f09221a1c942e2864b043e0bfc25d82951c4d0bb62988cc50a620bb429a8bf5169221045cb8a9318fe2f040ad8b65048f091c29745358a620bb4105c20b108108f612483b30545082e2e3823d02b62d0c6ae8a87178a0e645af83d3006e349410545339aba00b45bc42ed8a620bb4129451b8ef20c0e1f083a9024a1e8492f838109ce0c0a176c5310a361d642908d9710821d641b382ad0e4a173c7a1864b05da226a1d4c125288203b40df83a910a9146e298853317ea2d2463f8b7f107e210444c851b052a2d92299c531222a00442998d971ab914ce6cb8bc5107e210428d8f43052a2d7a13ec27d173914c64188520882b1de420a4523846a11ac6fc4137826e015a290c08b01ad10be1f0937106f6055c76e842e8a3f17dc20683dd06fd146e016897102ce1b3c93e41378636072c93e4007800e04da161c007058509e6003827884ef001c13b41a3800e068a0c8c0070321128e00384a282a7001c0a940a3800e028a097c007025d00f6003803c834f001c0d340f5800e03d2036c06d1169146603687bc8a2301b4399402980da00a2286c06d113d009e003802680f3001c03c450780da1c5223ac00708e9141600388288a03001c3e241f9800e07e20e7c007039d0976003825c89eb001c46c44f1800e346a275c06d0d95138e0038e4c84ab001c12a40c9800e032226cc00722c5135e003864e89a7001c3c744cf800e1ee2264c00724d50b5e00382d6898f001c6ba41bb80da06ea262c007200d130e0368ffc897f01b434844b980da19aa148c007052112d603694de896701b452d44b1800e156a257c0071185081600382048953001c97644a7800e3bc2252c0071bd9127e03688028937001c6fe4493800e3c1a241c06d111d11fe003860488ef001c95a447180da214a236c06d0c0511a600384f488cf001c91e445f800e477222dc06d1ffd114e036947088a301b4a91444b800e4a8a223c06d1a25110603691b8887b01b4a8b443b800e) (ReplayFast.packedGroup 6 0x2104091875307a2574c2048e7d0f6e0f1c14981430f42482c82940c5803203ac00840578cea148407580c507560c7c66085311aba120c08f832500ae0db470f906d01960dcc22882ef1916127c223838d071611543174057818a148407585311aba047c1928483096a015c839906c80af0c9466082b90a42007c1ba831f075622e438681ef019604041b98451070a28ec090897113be058c23c81cb00ae06ac75a8963130a4bec35886b307ad048615c8d37130e12c42808eb5061212f412d8c38823f22e4386854d030a1994352863701561e5c7d140c581d6148429881f5018a0662081c70d0cc225541f38171030a036477082fc81d71484418826a806716bc130401f91721c34369821c80230064298801100664cbc65e913521ca10c4784801f06ee03ac0ff85550a5e03de18d80f3824a0fb407b40eb80664cbc00f83770862439489a8011003219d42c48661027a0d8c00180150d560ff40278a5314ba24741bf838102960f54109401f8a6200cc784843121ca44d400880190a42088c1b18083002a03cc3558239003e07fc2aa80eb043e011c23e85b306b21bf47468a0b1422126c3298a1b139e0adc2548599063608cc05c945302060e9c99a815d0156152c74440eb9e1208e400f81ff0aaa088c1b186ab01064cbc24c854d0e4608dc07f8043004a25c44ef8a0b01d60c6c08f84d508e604fa08fc46508c24cd492f9453023e549c090413f87c208dc255859914721b72075c2b7027d00962aa86ab19be286c55390111d0a052c15d82bd09fa10e4012401f8446020c1b18f090cc2050400f821f0b9a03fc37e809d0072053c48c8a0b01d63a7c6fc80b90636072c6f8414f813a1aac66f8d37143612a40a5823309ba184c30e8637015615bc3cb8fa7103e38ea027cd09143606a40e0814a806714c40198bcf04de2d5c00c84df00aa2c62019c53100662d0c97c8033169a14c45a1801100321484330804f167e04f40e88e2904e22d0457d8b1b0a9a0b0a027cb4d003214840a081d1168100ce2988019009e00cc0a78221178900ce0278531003200cc5e281bb1d422ec20ddcb9b06be2a6c330884109be2c3c887958b16d217f43878d030ad20bc48e287d2806707a402785310482357422980331d420c92019c37100321984290854d0e46178426f827106da41b488788b7008206ec1b9871b056e017c01984a48483006433081e9009e14c4143824103a221045c78bb30b9a0e64355917b2b122d7452e82b704ed090629080190a62004402781e9050e1534391883f1082137c37d82d7048e090457c863701561e5c154828e848f0e642f0854d0cc2443c12387af05020f4c1618b1c848f2a7c1238b6a85af15343308b0116420b0e1908ebb09f50a1e5c88a31178e0e644b686610a9a178414083d306862d7a140c28124a507a602780110a62006409e81e917ae2e6ca408bc483d30064008804f027a14c40a7c199050e053c0f4428797222ef442082710956526c0738b2483d320fc03386fb164d023e3328183019a023a0a7c0e7088504f609286610c2e186c05584e904964ebc3fb404f8a420064008822301e6013c143813c82070f8445c818d0682319c081842d03d2053c9314287803208dc298804f088508de332948e84471de41998633026202aa027c0110a62006429081410452007e33088b9031a3b342f286a30a9602ac99a83e31209004629880190a42004460a8bcf069243945ab8b8d229e00b44b881d117761534391801f08de2e9403382710bf22f8459c8661221e010445b8b730e36017c7638033837a0aa40e59138803f2f3c872834903a22eec391838f0282013c5f08a8d183a16d435588430776186437d8963013a2ce46598b19055a06ac25d40118a62006433a852100224cbc65e913508623c246ac82b9005a277c505823d0066087c11181ff0aaa16cc23e847904da007c1b18083002a1aac69382c307760a1c11b89d1084648ec1e7401f9e1207fc2aa932f226a00b44ef85210066087c2d9843108fa11e400f42a591720b8a00fc5210ef244d47848033043e22e4997802d14ba26d44b882b9086219d43e7801f06fe1e843dd8a4504721bf4643873b063609ee76880fe803f22e41ec801f063624f411c42239e1219842c48521226a3564019932f071e0ae433a8279063645ec07f809d040a18741114279805a29744b882b907b2059c7be84d2847b4cbc0168a5d13360e3c15c8cbd06ee0a0c32a83d11cfa10241e387bb108d00ce997838f057210c40a0804f03fe0d8c04185550d5611fc30c8a51013a031c13d80fe802314c40088033033301844204033802214c400c85210a9a1c8c01981991aba07f6033831e83330414ab385210a4e00b44cd8a5d108216bc255812307a23db473e84070ca61e8414988b726c900ce33a852103fa0eac85a835f1aba12d466084830572013c22983750d564bec1df89d112c6247483488430df641b40e287670f2e06640a58637046e00cc24f84f30c5d013e45c854d0ef20bd40c286650556013a0fec521018a07d4082d2f91685031645c854d14ba2104255948f0066194c31b80ab07021e5c3d087d4809f02ac35240118a621f3c082804f018a00445a18ea1168100463e780190a62041402780c50b1219d4008802d14ba21042e68ca9140207f413c831c809f42d402781ef08d9)))) (q (q (q (ReplayFast.packedGroup 6 0xa941bb4015805201f40ff843121ca44d4997800700220024172830b01b600541d7837704720244073821f08fa20c478485b30aaa0f24015836300061aac78f8a511496283423f8cd71a4e0aec3e0823480573c242aa821f0b660f2423e82e50ef200ac4ef8a5d0b3203cc05c8d591cfa1e843dd8305037e1ae40ef807480574cbc01680f31ab10056014807d03fe00441858009000e02440158103008e046c784855508620eb410f86fd08fa439489a932f023a0d8c00180150d56381424d8a0b05960aca08ecf090aaa16cc23e801100120c2c015818d226a04744ef90830b32194c05c82fb1e2a0f9c0b5411da65e00b41118d58823717c41214103846e001a048c0d700fb001c03e8011061600240b982a505d101f603e8029168a2d34003801101223f2c07393bc812301f40148b45169a001c008802b075a1bec048883101ef3ae45a14091969601f6003801101c60214004830b054900ae008807d0011001e01480110012001c997913521ca10c488681ff005603fc1cd8327064608e41bb80d710623c2404e86211c1e35344e88d5919ae09fc1638362805700a4003932f005602441bb85d3106204da048c01100e73b44004402b81ae001e0038b49169a1f2c0088029000e2d340158b5716960ba43928831168a2d2485090b514e604241fb860705920dbc12f8621107a0e8c2608d6b1d621b342ca402b968a4ef45ab8b4b1692004408483f70c0e20c424c8b45214242d4539801106161f3c1648b430792188441e83a30df627546b58b1b24f6463c2cb8595191213dc04880b90d9a00ac21940078052181c0088109065603dc0818b0716162c6458780071cca2c0a003c65700220cac535836d000e095c1638a5f14ba35ac68488631c4a01cc1f5811b1062155412f411b9fea09d42ca40078932195c008832b14d60db41fb80090f9e1de4418825f059a18841dc82910606001c448410380220024768810881ef004407180290c0e0424004822d01ee160c81940f78c0e50b2014c011001200a407b9135038644d40088009061622e465480ff064e0b8c11c40f780220c2c01480ed1172002465482e305d103b610d8008805303dc081802900220c2c004913501fe0c9c11c832306ee0ab4392910d265e06b444888311e1218840ac81ab04620364022402981ee0044004910d21ca4cbc18580ed1e12188415783770052000c00a8e77219d040e06b80f78022002407b81031062046c08e866f2519046e008800902120ba406cc10501b2209a087c7af0d560f34234823f08b9041624483e72ba9040e008800902120c2c1574007805a29744fa800681ef2d2c11680f700220cac58640f780220024076c66f20510046248801081972d6c1458d9c818f12247c940c5868a0fb477540838032439203cc5331685015e68182db108244d2021c1af05bd007e0c288b90a9a19a42f086a6803309bc5e74011803214840088043265e32f489a90e5003e01e406280cb03fe0ddc07f872901ed007e02190e5226a4cbc29080110e1a006433a8d59057200b41c7899b14ba015c10f81030c3a18c431b8f090f2e04140ff85b313b2425c2aa8097013e007c1bb84bf07a2447c0768f6c803f4cbc6ac838f057232f400f808306c6031c5288a4b13aa0f341de898524760542082c6311e1202ac997802d12e232f402a812101fe1a54349865510260aac1bb4103803219940218d5921ca44d49978011023603fc0818531020a3c22081c665265e44d46ac802d12e20e3c15c8cbd0a4204842ec8f09013a195416c837712c622e400f8103030a2614352831b1dce152c1ec810f04761b040be4121868622840dc831a8237010c2908019002244d402b821f265e35640168a5d13360ae4872867501b6015441881ff1e1216cc2aa826d02360ddc1e8911f1eda03b473e411b8a421c3402a81831062199499791351ab200b44b888b91da215b418d854b24fa072c62c87ed0c2e184c08d8161293205fc02f4057a65e3564016899b071e0ae4872870d0272153441881ff1e12015c30e80ab13b203fc11b8377097e0f4488f87a10526109a02bc8311e1204e433290e5265e015c07f8105883e0ddc45c81850ce503b69bb87752445015e2a6932f005a29744cd90e5046e17e41bb83d11eda4ddc329897a80871484008801900ae01e406580430b822102021c1250cca1484062854d066618cc31b80ab0f2e186c076804303ee19c427640ed8e1a0aa40de87ff1d761b12065c0c500f21c344188665024a032c199861b0c6e4664a4c87970d8a11c482888e88197060c09286650e1a15342fc8721116e1a843cb86330156032c3ff84ed0c35032e1398268818b0f8c0bb40798e1a198403c8171024a0ccc0c986370f7e1de407640798e1a20c43308139024a0ccc30d8637015652643cb8e3e80af148402b80790eb62f8203cc0570022006409c8055177623e458c405780220064290805700f220c40824079827201540ba884080af004400c85210f9e015c06280cb06e20c7c660843d070e07e47b68e7d05720f1c03c95d308121dd449581211cc20db2090c31f0cea036c41881791aba120c10440cb818a006400880570a42559c0658521023f20c422140cb8196040641881988197036c38686750a9a20c42fc80cb0ef207dc3ff82a9015603ae3328ed68197149c016899b14ba) (ReplayFast.packedGroup 6 0x294450684d0800f00048728003062e10c43d38521221a44d49978007001f07fc3838ca11d620e5c006c62109ad001e0f78001221a44d499785311e12188400780ff0c9602740338d59039a000489a809d221a4cbc31090e500060c5c21887a7197a0fdc15b828300ae126437a800d002228b4528800680af4cbc89a910d0c42000c04e82b7040a0e7c14190e5062e10c43d38cbd01321dc42578e51219e294432c83dd13aa283402b84030afe43441c889b1087e17cc36e4099879e0fac03189a714be27540d185750aae115a039c6210f4e01cc3b8853d092501ce3d383c5079e0fac03189a714be28340d18f2b0a89019e15c838f0409003e000910d265e14c4784862103de4394001831708621e9c89a8cbd07ee036c15f828300d2087c29f86f50b8a124c3b887730f3e0f3c346895d13f227cc7418cd7001d018e25184c9084500462188317043e1bd4886853f197a4cbc52f8a5d14c225cc6848e8300ce218c20887a903f619b2000c0110012000403982e8800305bc0004043873e010a008c0110002018c04c8831000606ca008c0110132000408f806280b301645a040118132000403180110112040204cc09906160d1c0044099813200040318011027220c411440078946001a04cc055002101e65ae85cb16bd01de3eb83f880cf3df47a840238a1a141a008c4910006019c5a8802300120c2c0088607000220f438088ba80cf008c00482f90001008e03b801180221164011800901c653b417440238002018c01182cf1081008e0008011000620fc79788c08023000c00080110616002409a88a30bb60e74a5e401185a20002003c411024212bc06181028003000485a800706da0cac00a4007800600048af90b5000e038c07840078002008c18f800322be0d7c00380110cf2465c1924023800e000c000915f06be32a4008c009189100060008007004600245a680e306562c3c65480110006019a000c001002201e48968b450de603da03cc00700020044011800919520ba40368175188101b62f08105042d003e13180c90fc90006011832b01c60024003849100022c64654867907fd00060118009001e0cac07180110de6001c000806d00f2026475c80e6813303040528bd880f30a14003406d87c247540488b10801f1244011832b00221bcc0048007001e2c646548be11d724482007c02306520044379800905ca001c00087a7013202cc09880790cb620f42c5800f1416297436d86d51e3a0a3404d400f81c60024016806d0cf2003a03cc7a718820e042da8a5d106201e2098c0e30012000c0608b7b17b2063433c802d17522974740883d07022ef42d786530c620d4c35084e70aa102ce3d386f317022f540168a0b14ba20f41c08a2909e2162c36d86d50137066c200409981c6002400380030cc245ec04d85af042e041492383530b99024612480ab0c6631840984023813204fc0118bd680cf02cc16e40238116019c04840218042008c4b2414188460a5c0ec413f802203c404c808b027e20c4b05413f8132022c008800710622f140aa8f70827b0a5c3b24121882212bc23383ce809b26444f5804d07bd04761d885928167212c33c80b281e3343c6248b2e81333124008c003181e2d4404c801100062d44003811d00120cac589867901e104760088840807f0fd420c893111ce05ec01f40a586ae0292008c003181e2d44008809981c625aa008c0990012000c5a8832b162600440034099800e000c045809910620b8204cc831000604740c681ed01310476418889c802319e404c8bb50aee16fc5ed4007800e000c0088b4d111a0d52048c83117890046001800700220cac5898b0d161e0b3c6204011802202446248bf4812300440038c491f222c3a008c00700063fca003c00700220864048811d1a1e2cba08ec219000625aa048c219000625ac60740118922001c00184590022038c5a68b51167a47540d240118122000c35d80072ab631248b440078922001c001800900222fd46248bf882070f3c33681910fc9004600380110012040c420411b9062022a081c08b0b8e039e41887588023000c004810301ce0042081c00901e7000c5a68c4916a1039e00186bb01ce412c5bf816716c9039e004884100061aec004808b0b8e20c41458893224a059a003c4910006001c5a48b4d16a206940018b5100d22d042e88c40800f040c00180f323aa181c8d0810301e64754073800700061aec172860706ce000c1fb88310eb21884166883d02362a6c6078bd727ce0ee4225842505221d9208dc6210c0e000c6208aa10b462f6c1dc8eb10d9a1b2421a41038006040c19280690c0e1442081c00322be390c63f40f381ce000c35d82e501b603cc30388312342181c41e8f6b0c76188401689fd13be27d452e8a510782112c4ea83db21a21ae420290ab294503ce073806900060354ab440e7800602d441e83690c0d02468ea807680fb163c92f4015800600461af8c4922bd001e001800701aa20fa003c58300d2094a001c0110012001c36380150a3201f489a83770a520ebc19187a10f7e1f0c11c83f301fe000c872908907da4b446ac407d802200540048211000d01d648188c92269005600a8011000e0024015c16f00530eb489a832704f500560088007001205bc76882e8800f124400880090616001c03e9135002a03fc19383230472)) (q (ReplayFast.packedGroup 6 0x67c03384a307ba297c52e90cf12e635ac1e68d090a0218a420886de80cf155415b8cbd265e108c49181210226294452b83cd077a1acc094810a807f4cbc15b8f09050607bc0ff86c70cea32f41fb8499011203fc255809d017a104c1cf804f0cb6019c52f891b12e60d6c01f4067997a4cbc251851f00ce2854384404f9eb218a4097404d800e00f429080010006439402b811700c60d9c1b1932f117e19d418b9135197a162409c8661043e01f411c8703009a0adc0e788311e120a0c03b807f14ba29846848a1b009e3a0c20884af1cd6097435987e107de177203fc643076248b4253849314560e7c3148a1b009e0fbc12e86b3042901de7088f591cae297430e86290532286c027861307de1acc26e8959236d013609c821f0e0616241b38675197a4cbc1fb831b00ee20c407f85cd1e12027401c807f009a297c52e891b1a1203bc2338121231501363818f4b009a04845288a53136e3a0c08e813d0fc101fe7088f591cae297c31586290532246c1e7918b01dd01f633087131ff6123c092819280c7000c00090e5226a4cbc2058d5902ce05bc18d4057800e015c02f9335015d015e000805703fe00f4363800321ca0c5c89a932f081635640f782b9005a25c452e919509e201ac1fa8945124e05bc18d820d0e8a076c03f8591077a262202bc521007a001c33a80030002439489a932f0b12018c2058d590fae09e418d403d800244d4001831721ca0044784803d00ae35640ff855508621e9c06b8007265e0fdc04d821f0dea16cc23e819f00fa22fc1b190e301663fbc505876514360a24254407d83fe087c18b8f090aaa16cc0cf847d0dea1e9c65e932f007608e402f807d06360adc0e981cf0db6108c5058d090241017e31980a08077087c18b8f0903fe15542d9841b0ca6029401d815d0156028402f818b26a5028627380a08137000489a8003062e43940088f09007a015c0ff84310f4e001c99783f70932028c45f836301660c6c012809b047203a4278837f0a461d945068297145a0b02059c4310d5607fc2aa8cbd265e0adc1418aa708fe10847fa8a5d14a218a432d851f08220f12012c00106c6000c99788bf09323c240ff8555062e10c43d38675226a32f41fb831b0cf203fc2558025079228ac52e837f0eca105c14487e309d612a41d0839f143a275411340a38932000489a8003062e43940088f09007a015c6ac81ff0aaa10c43d380d7000e19d465e932f013208e4074807300fa0c6c15b81d3039e0a0c27a86af014628b45288a5f22a204842788140814725cc506925b0b861b6a03ed33500fa092ca2940738c6601ca04dc00300020c5c21880e9047244d487280111e1200f402b8d5903fe1e9c0038cbd265e297c52e89d51a06283468490f71862104423384af0d020fac4d3819508ae0b64808838501fe0634158409980760246055833280e71e0c101405783fe10c465e932f057200b41c78a5d232a13c406f8a511a0611fc16c86ad0d5e025c34b403d8006000418b843100ae03a411c803d21ca001c1b3800300020c5c3d3932f07ee198403188bf06c61aac0cb804f14162974937852280c70f8c0484057807a00040088f0900060c5c21880d7000e44d4997805701fe018c45f83630d5602740f7858921ca1e9c33a8cbd265e0fdc0d6831b0cc20adc027828300e6104c5058a2b14ba0e7c1c086430a3a1494064866d1a4e256c31481d50a8a1082031c03b00c501ce0eb83dd0949019e035842312be048414f8a531d060762031c6611045015e01e858900024394001831708621e9c0038675265e32a40aa831b043e1bd433080a5117e0d8c3558197009e282c52e87b30c860e0201ec00100223c248728003062e10c43d38007226a4cbc2058d59005a059c52e831b07020dfc654833f0ca60f2c07f9265013a019c1f2861d117e13a4309403b8f0a04aa008c0011e35001e0018001221a439418b9135197a4cbc1fb85311e12001c0ff8707001a3ac4008831b056e028c14181211c920942006c1ff265e188400190e5062e44d400684990a090046000932f0c42000c18b91351da203fc74289d30b91001e0018001000e102c886932f0a623c2489a81a101fe0bb404e862110760814528881f13aa15fa003c001221a4cbc2988f090c42001c290800321ca0c5c89a8cbd07ee00440ff870703d6003c18d82b705e603d414183b907ba054c01e84e3073e1392008c0070a420004886932f0a623c2431090e5226a1f5c18d82b70022059c6ac803b01fe0274176820480770004997913502664392008c71300061e8408b8e8724024bc4337888b0d6e185c30d80b709ce0c52007d32f150a546c6ac87a10a05001e2908001221a000c8728317226a4cbc21887a7001e000c00080070816116411c90e5062e10c43d38267221a44d4997801101fe14c47848621013a00ec17282b703a60cf410284a5070a0f2c216842b02ae1cb201dc09d221a4cbc310831701d243943d3826707ee0c6c01d842f070a081201dc81d103e15fc4e88cd7196213241bf846b0dad00462c480030002001c2058317086203a411c90e50f4e14848869135197a4cbc1fb80db057e475418d81cf10623c2431082830022131401d865922a207ec024401183a61e9c0088a5f14ba283468490f71c6e104425786ad0d0201ca008c7a70992018c20c8121135e) (ReplayFast.packedGroup 6 0x1e9c0008377226a32f499780050cea00740158a5114a6292c4ea8e8319ae131c1bf84f107f610341ae87e5138e0f142a0862b013e388201cc00d226a00041bb8015064603fc6548004802b00348728003062e10c43d3932f01ae00042e98377226a32f40028675001e3c2411e8d59002a07fc01c86f10dea1bdc074821f007629445298a4b14ae27546818e8319ae2384263837f09e200941e5840d098624ac4e3803d09de01443148e8501fe05e402083450bf2103c086829303124ffc118403d8a8200f43b9829b0fc500f649c83cf20ce027c370403b801a4394218913500023c2400183170f4e4cbc1bb85d3197a03f420884af02421d9c45f87dd0fb6009472a8a6314ca1374470911f0c72120432d852a807300340ff90e500060c5c21887a7265e00042e98377226a32f40158a511496340c5068cd71862131c2788419032a11fc16c86af012e1172015c00d265e00041bb843100060c5c872801d03fe1e9c2e99135197a1074257812107d6009452f8d03141a30c40ca847f0d5e1ad2012c4c709e2108a00acf0900060c5c0098a511496340c5068cd7002a1bd4169821e802b000c00083170f4e0e041bb84c7265e174c89a85890cea32a432180ff099e20746e74013a65e00041bb913506221f4a007cf1b001b000c00080b1001e004c0128013001a003c0008437002a03cc63c8a9b178a2da4ac582b70053133438784df1a0625cc04b82f11bd621041508998804b000421b8c491735004e006800f000210dc00a80f30006303c5508b9f17922db4297870f0ac62102007c00d000a000c000800f01da02145a2881701ed003e0068003001e004441f83951ed5004600183931791003e007800d000a000c000883f18923dac5cd8ca91c522c3a007c00d000a000c4208ca91139003689680078002021408d40058006000435d8005265e32f489a83770ba60c5c21880d70f4e001c005c31b0bfe14bc38792530aca0e5a003c0030d76001418b84310f4e443406b932f0002174c1bb913510623c2409b91ab0c4203fc3e992530972294c1e586531d064c7c88787a9053a08e2002c0030002001c0e380030d760004084800704160012003c0010212046a002c0010212046c00180050096000412c400580062cbc5998b2b1c7a2c92000c005000e0024000802a800b12440098001086200140038003062e44d499790e5001a03fc03a8239001607fc0088f0909561554007821f0dea11f40128d59007622fc1b190e30876282c1658484804b1bd41e487a7057200b424d89df1416297435686af1f06465405d400f8002003407f9135000a001c03a82390016004478484ab00060c5c872801300120b9424c800f1ab20264012400f886207fc2aa83c90f4e32f499782b9005a353452e862906fe037c28a8a51134a275423f8e992021002e0008007001a01d411c8009035a00042188003062e43943d38007001a01d411c800f043e001433a8009061644d49978d59002200b42e689b5145629741bf91950796499418b90e50f4e0e0437a8589265e190c1d8847b00e212b43b388bf089a002a007c007001201b4002400d800600048728431000a001c0048317265e0634006821f001e07fc014840b05620e1499a805f117e0d8c72f8f5480530004218800d043e003c0ff847d00060c5c37a80db21ca1e9c003800905ca44d465e932f07ee07bc00883351e1225f44c185550b6604841e48a511496283466b806b0db60a341bf400f800a001c6548008801b00140c680010862000c18b8007001217e433c823901d2102c1588385266a00142a380010862000c18b90e50f4e004c003932f0c6601cc35088bf06c6194c1da81f327b500162488013000e00240028001221a44d4872800d03fe003c014400d8002004c0028003000e00243eb8239001a01d2009c00101ad00368ea840a800b12440008431221a000c18b932f21ca035c3d388311e1200140ff8707001a3ac2002c001221a4cbc4188f090c42000c18b90e50f4e44d41fb80130072356410f802d071e001429f86f5098a28ac52e82c524a500e6000910d265e20c4784862100060c5c87287a7000e00241859135197a004c6ac840b08920ae4016838f00d229445298a5d24a6192c4ea891d232a13241e5851521a2106493289bf018e043c27483628027001c004800123aa01d40d68238800f124401e80030002439418b9135265e015c1b1811700c60d9c02681ff000e08e42988f090aaa00fc10f85b3033e019c00090e5007e087c02681ff000614c47848555062e16cc0cf800704721c0c01e8057022e018c1b38363265e22fc89a8cbd07ee0c6c76880ff013a00e40278a5f14ba29844ea8d031ad63424741923b0086004c23383c4809f3d2c3b28417051a1f8451a8206807f00042988f09000e08e402681ff007a148400190e500ae045c031836706c60c5c89a932f007e196c027831b00cf0adc0e7828300cd013e1f08711206e0daa01fc001009a07fc2988f090aaa00f400190e500ae045c031836706c60c5c89a8cbd265e38447ac8a5f14ba18ac3148d0908223d941e283eb070a248401f831b056e013c28083cd0ad2117405f8113010d00fe1f088d2800f000402681ff000e00f4290800321ca015c08b806306ce0d8c99788bf062e44d465e8a8506360adc4188f090aaa0a0c01f821f0b66))) (q (q (ReplayFast.packedGroup 6 0x32d432980b908be4afc52f84b312e61d145c0401d80060914002801302320c4a008c00500060044002801d0006004c00a814503650076009800511460c4a00ac015003a001200ac00b0002004c05383128027124400280030022000400a8023000600140098f2f0ece20cc4208123029200a4013922f14a225cc700858d17a9009e09180292586302a009c005000600440028013002a009c0fb80030046153438b8f2f0bf2002c50080a91082048c0a480eb005218746a08c0b0526385c86740299b2a2de2013c00300260014008802580021c5c2fc8351008236049cd848b29ba0d82011c0050006004400080050026153438b85f9067607940c193f1019a0f2c0b481070d42537430e848b0e42414437380a923d1008616a8000802b00040028015006a00760018010803322e40c28378802f569400040158026001445c80311da21684221401380060a9c00240118c9a2102007c0d3066d00360c78bb10e0a2cba002c005001720cc0004005800a00265ea80031cb10016002800300122e645e1883f26621fa40058bf300022f0c4208e2908c62c32005d3e317310026002800317860004420883f0b9e1fa401a8b0c800b00140018bc3195245fc5864007816a007c3f440059ec6000c0ad8840800720d4000c001000a001c89a8377000600241d78323047203fc09a849121ca003c06b4003800e17ac0018007062e4cbc00085d306ee44d4002887b00161484008800f001a08e4205829d0e0620c410f8137002a29745328d0911c20ff488f840f117e0f2c0b6866500250056000800706ee4cbc2e9800b10f6000c008800d0a42003c41881371e120c5c11c8703053a102c0ff9135197a13c426384230242295c470911f081e0f2c0b680030002001c18b9135197a4cbc1bb84c709e2108c0908a531d0629444ea8403139619d410f887b06fa001400a83810ca6004c45f87e30a5a150435385af22f9004e009812502d651041c180d30eba1184a184015800e000c3d08013022d0046003800b03fe21ec001831700020ddc89a8cbd265e0014363831b0bfe1c3c2fe8d030126266c4cc8d0919ae0ff43e9841109e2131c008400d8a4221ec005800300020df40038317265e174c1bb9135197a003c11c829d10623c2409b800d14ba29845328d091d0623843e98121081e1874061816d0fca19946b3400d8002001c1bb932f0ba6002c43d8521001e0034001840b106204dc7848317047244d40ff8cbd09e2131c201840d0846272c0908a5114a6246c74186750002001c1bb8003062e0a7465e932f00261e848a8835d0fca04941e28541011e126404040138d860242007c005000e07fc001831700020ddc89a8cbd265e1c4c6a487a10026356406288311e1212ac2aa800f13be35ac6848a5f02420092009c001000e0ddc89a834f265d002e43d8003000e0c5c0008377226a32f499780050d8e002c18d85ff0e1e17f468182f1133626646848cd707fa1f4c20884c7078e00463b8813b0091002e0018007062e4cbc0008377226a14840098239053a00546ac800b1336447c1e58010802b000c003831700020ddc89a932f005a475a009c0050002001c1bb9135265e078c09a87131a5a005445180ff079605a46ac804502c200b44cd9137223e4434149822b037a02ac30b40118002001403d836514e10036003932f0002000c08b80268017001c6848012800f00140018001000e2d4400580091f9605cc0a2813500b1002e0038b4b10622d0c97c8007000a000c0008b4b16a220fc37f8b4110622d0c59f8f2f1c522bea003c00d000e35740008085001607f2007c1e3188e0fb42398a168017003c001800d22be001400586ff064a3cbc09c8022801f0034001915f000a002c38086ff20da228c192400d800202140038017001a124400c400d802e001c006800f00020214008800b003a266c52e884102920f4c78e87d9223d00760058017000e0044006800f000202146848d370fa60ff420887710fa2007400081dc803b00841cc814907a60c3423a82250ad213e200bc017003a00a400586ff0f4900a60028001010a12347e08840803b005c003800d001e000404280050d8e007400586ff174e2d7454182b707a600a200ec005000e00340078001010a022c3889157091a1e8437681cb003a04e4065401d856e0f4c25240178006125443d800d001e0e640008085000a1b1c0018aa1263a2db42fe82b70e1e00dc68189731c3607c46f580171082266407082a0802b0fb4696400d800202140018007001a06cc00a8007001a001400780c509563672008c001010a004200ac00b000e00342488001010a00140018083002a1c0401c801d028a066200ec001010a110a006c491001e001400180070016007438086ff005600344608b39164a01ec09c8af9235620e2015c001010a00ac01d8039167100ee002813511464de442040398006436a015c0050006533c4518ba6803b001c00ac001010a001400182e71081003e0008085011620c45c8873500020214045800500062e7c00586ff171e20c45c88f2f09be2c02006c0530009002e00081c8800b12440018001001a4cbc65e913506ee174c18b843121ca035c3d3800b001a000c18b843100020ddc89a8005002a0c2c1d78323047203fc00786f50fde087a007c00d007207fc0078f09002a439400183170862) (ReplayFast.packedGroup 6 0x441a800f107a001c41f401b8002004c41a835100821cc401285f90a9a360496584db088a02ac1e184970cc2184a00cc001002620d465480fb002b018400a4013801e004c00c80031e8651d200cc01300063d0c00ac83d00020d4433187e880270004009800f106a0252009c001001e20d43988c8500422f0c5ea93c51816093400982551496335c5f98e6d04f9004e002812505460004002838523f6152400281250efa139c0c088090c3618743d086531ca5003e00088330922000400c8005003616a401a8013106a003ca5e8001000a00642d480350029003e592800f2295006e00080130032001441a8267003600d4397401b80020d341d283e108563b74a2940198002004c05394bd0002001441a8759014e00562e58bae802700040028015069a20d41d280190672004cad44019825a000200ac001000a0e9415681b68027063445c824e801b00041d280ae800b1244002400780360072002c00b000a00340039538802300545c84007800220cc002800d002600044198005001a518c000800d000e004409a8833028a199c00bc00327e9004600088330006001c5e1801119522f542da86228023000c00395ea801b0004419800c801f56ec592400d801a001401180010006001c5e1812d00210036007801700060034326800b1e7500360008003000e029c005819d000220cc0008007014e199c41e8001014e00340018032802f05bc007c00b0002000c0078007000a52bc5e180a70023216c5d7400f800220cc0068007016a003c58680031d262f0a007c001014e32a441a819c801b00044198007001a000c397400d8002003401a8003029a3cea006c16f000220cc0068007016a2fcc7a98b0c801b00044198001000e029c06a855c800f0004002800d000e20cca314007800220cc000800f001a00140038fbf006a20d40308d28800f00040078007000a0c2c38c82ad002222e401380170cee204c00f88350a2e06140ae89e0802f000400b81c50006469c28b8018804f000445c82ad0e32029c41a8ddf07d2469c2a5921102d215b2008c00b000a0034a57800d001e001c0058027045e0ab4002830b00060e2400880a9181600a43d0802b07963a3c1c288b31496335c0378b8080574f148674029805200ac2858517118900ae01482ad000e1c64406850f004e161446240298002001c005800f004e001418580030712004438c91a700520fc4132834b062a4b2c07c808d024e0452014c2ad0a9e2032008c001055a00447c580ad030e0edc0b28106804f0004005800d006a001400694ae801f000400680050616003c7df8035008e009c0c685e52a1d009e000883300020014006800f1f7e00d419c8003029a20f2007c00d001e001400594ae801f001c06780050616003c00081e10369003e007848f104d003e00094dd11165312006c0011066001418580070cc60c3a003c007001a003a00ec1490632048a00dc0e51876006cae6831900f1006e2318000801f002ca318004801b001c002800d001e1bbc654800300360074000401ba66616d40918015865a2c92007c001000e001400788330025003e000800f0006003407d800b0fd24fd2007c00110660014003800d1952004a006c007000a00340078371065a41b2007c005000e0034032800f2666000c1838015065a1bec5cd401596422cac7368b24801f000400286ef14063b6c00d816914090036000800d0002001c001815b001e20f4419961714a2292c6b58cd71816110400a8bf5178a2f5c7368b9a802b1b3406e400f800e0014007800b00272e641978b0c801f00046428edb01a219bc2d68161248e186a003c001000e0036419822e800f00040098007000a003c7df8035106a00349fa400f8026003c00a80070016000c2558d0080472cb41988b0c802b00040f388b9031a199435286330156469c155844e802700040098833000a0054a57401f8bf6000200ac0010026001c0078005061600d441a83e9234e18cc2a586650ad9004e4aa800e800f000400780050616004c0038fbf006a17940c680472a1d004e0078005061619840098003003e00042e689108027000410083e8800f003c00080031066001c65482d30b9a20f2007c001001e004c30388330046009a007c0011066003c00986071a01003e000883317e600044198c0b000220cc0098607285a00040098833002a0014185800306de1cc40078bd50056139c014402b8cae00b45288a4b14aa27546b58cd713f63ac45188621094100a602e877d00b64932007c0010e62004c4198015000a0c2c0018b8106de0ab430391a7001e00b45258a5519ae27ec01586c107860bdc29683e7005210a2015c003055a00ac30e845b062a051c132861b0ca6069a016d3c504a900ae000802f0c26057c3298600801f000c01584e90002016c007402b800200ac017815f066d00ae18a814725ae186a014c16d0d161a3432b9438802b000430380a72859004e00a8013004f132c0004013800220cc00a8013004700d4a16401580020054009801d9066340200ac001002620cc06c942c8027004c00080030299004e0008835022100160058005045d00260098060800b000c0048199000a000c0048841002716bc130829480231efc0d84009800220cc24880090026001409c86bb00222f0c6cb8bf28023007405480150022280400980051d4a)) (q (ReplayFast.packedGroup 3 0x1c000800900161c9a004c00b260600040018013001e001c00881b28003000c009800f00160ad4000800b0012000c00987ef0029004e02a80098016000c0098009001e001c3978f2f0569004e00580090026000c00b80070c0e0baa00bc007212a2304ad440138006002400780070016051439740098016000c00395ea80030d4400040078922002c003800f00120ce4ad0800700120ce400c8ca9002d0026003800f0026002461d88408027001c004800f0006004c797820e8033003c0038003001230ec153801398763d8a004c001000a0fb49f84007845e004c00c801b000220d4007800728c61fa40048840800f) (ReplayFast.packedGroup 0 0xb01ae002c002800317322f0c71480011619001600680048003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2457780 : (runProg 6 (evenMask 217) (s2457780,get4 s2457780 0) p2457780).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1807 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1816 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1819 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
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
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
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
  intro h45 h50 h58 h59 h64 h79 h122 h188
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u72 := (R u79 (R u71 Z301 71) 79)
  have u67 := (R u79 (R u71 Z308 71) 79)
  have u87 := (R u79 (R u71 Z311 71) 79)
  have u103 := (R u79 (R u71 Z312 71) 79)
  have u15 := (R u79 Z686 79)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2457780 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z2901,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z972,Z3767,Z972,Z972⟩,⟨Z1598,(R Z4147 u50 50),Z1598,Z1598⟩,Z2271⟩,⟨⟨(R u1 Z382 1),(R (R Z3232 u59 59) u64 64),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u7 Z1116 7),Z3914,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1763,Z2446⟩,⟨⟨Z570,Z3390,Z570,Z570⟩,⟨(R (R Z1370 u89 89) u123 123),Z4019,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u6 Z1925 6),Z2665⟩,⟨⟨(R u79 Z771 79),Z3585,(R u79 Z771 79),(R u79 Z771 79)⟩,⟨(R (R Z1479 u89 89) u125 125),(R Z4083 u50 50),(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,Z2161,Z2784⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z992,Z3816,Z992,Z992⟩,⟨Z1627,Z4163,Z1627,Z1627⟩,Z2341⟩,⟨⟨Z442,Z3295,Z442,Z442⟩,⟨Z1186,Z3931,Z1186,Z1186⟩,Z1803,Z2483⟩,⟨⟨(R u79 Z618 79),Z3441,(R u79 Z618 79),(R u79 Z618 79)⟩,⟨Z1386,Z4035,Z1386,Z1386⟩,(R u7 Z1971 7),Z2684⟩,⟨⟨Z814,Z3620,Z814,Z814⟩,⟨Z1500,Z4099,Z1500,Z1500⟩,Z2205,Z2806⟩⟩,⟨⟨⟨Z187,(R (R (R (R Z3075 u58 58) u59 59) u64 64) u188 188),Z187,Z187⟩,⟨(R Z1025 u5 5),Z3841,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u1 Z1656 1),Z2365⟩,⟨⟨(R Z495 u15 15),Z3314,(R Z495 u15 15),(R Z495 u15 15)⟩,⟨(R u57 Z1231 57),Z3957,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1833,(R u122 Z2585 122)⟩,⟨⟨(R u70 Z661 70),Z3500,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1407,Z4051,Z1407,Z1407⟩,Z2033,Z2701⟩,⟨⟨Z892,Z3670,Z892,Z892⟩,⟨Z1529,Z4115,Z1529,Z1529⟩,Z2232,Z2834⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u57 Z3118 57),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1069 6),Z3884,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1722,Z2409⟩,⟨⟨Z531,Z3339,Z531,Z531⟩,⟨Z1312,Z3989,Z1312,Z1312⟩,(R (R Z1874 u5 5) u45 45),Z2627⟩,⟨⟨(R u79 (R u71 Z726 71) 79),Z3551,(R u79 (R u71 Z726 71) 79),(R u79 (R u71 Z726 71) 79)⟩,⟨Z1424,Z4067,Z1424,Z1424⟩,Z2117,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z928,Z3719,Z928,Z928⟩,⟨Z1561,Z4131,Z1561,Z1561⟩,Z2254,(R Z2881 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2906,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z977,Z3784,Z977,Z977⟩,⟨(R Z1610 u64 64),(R Z4151 u50 50),(R Z1610 u64 64),(R Z1610 u64 64)⟩,Z2275⟩,⟨⟨(R u65 Z396 65),(R Z3237 u59 59),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1124 7),Z3918,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1774,(R Z2459 u64 64)⟩,⟨⟨Z577,Z3413,Z577,Z577⟩,⟨(R (R Z1374 u89 89) u123 123),(R Z4023 u45 45),(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u70 Z1940 70),(R Z2671 u50 50)⟩,⟨⟨Z778,Z3593,Z778,Z778⟩,⟨Z1485,Z4087,Z1485,Z1485⟩,Z2170,Z2788⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u122 (R u121 Z2976 121) 122),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z999,Z3826,Z999,Z999⟩,⟨Z1634,Z4167,Z1634,Z1634⟩,Z2346⟩,⟨⟨Z451,Z3299,Z451,Z451⟩,⟨Z1202,Z3935,Z1202,Z1202⟩,Z1816,Z2487⟩,⟨⟨Z633,Z3452,Z633,Z633⟩,⟨Z1390,(R Z4039 u45 45),Z1390,Z1390⟩,(R u7 Z1978 7),Z2688⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3641,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1510,Z4103,Z1510,Z1510⟩,(R (R Z2220 u105 105) u123 123),Z2812⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u122 Z3091 122),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1037,Z3868,Z1037,Z1037⟩,(R u65 Z1679 65),Z2369⟩,⟨⟨Z503,Z3319,Z503,Z503⟩,⟨Z1269,(R Z3965 u50 50),Z1269,Z1269⟩,Z1838,Z2595⟩,⟨⟨(R u70 Z670 70),Z3509,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1411,Z4055,Z1411,Z1411⟩,Z2049,Z2713⟩,⟨⟨Z897,Z3690,Z897,Z897⟩,⟨Z1533,Z4119,Z1533,Z1533⟩,Z2236,(R (R Z2856 u87 87) u103 103)⟩⟩,⟨⟨⟨(R u7 Z297 7),(R (R Z3179 u58 58) u64 64),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u70 Z1086 70),Z3899,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1741,(R u79 Z2415 79)⟩,⟨⟨Z550,Z3357,Z550,Z550⟩,⟨Z1325,(R Z3997 u45 45),Z1325,Z1325⟩,Z1895,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u79 (R u71 Z732 71) 79),Z3568,(R u79 (R u71 Z732 71) 79),(R u79 (R u71 Z732 71) 79)⟩,⟨Z1430,Z4071,Z1430,Z1430⟩,Z2130,Z2755⟩,⟨⟨(R (R Z947 u67 67) u87 87),Z3746,(R (R Z947 u67 67) u87 87),(R (R Z947 u67 67) u87 87)⟩,⟨Z1567,(R Z4135 u45 45),Z1567,Z1567⟩,Z2258,Z2886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2910,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z982,Z3791,Z982,Z982⟩,⟨Z1615,Z4155,Z1615,Z1615⟩,Z2317⟩,⟨⟨Z421,(R (R Z3258 u123 123) u125 125),Z421,Z421⟩,⟨(R u7 Z1130 7),(R Z3922 u45 45),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R (R Z1794 u67 67) u103 103),Z2469⟩,⟨⟨(R (R (R Z602 u5 5) u15 15) u45 45),Z3424,(R (R (R Z602 u5 5) u15 15) u45 45),(R (R (R Z602 u5 5) u15 15) u45 45)⟩,⟨Z1378,Z4027,Z1378,Z1378⟩,(R u70 Z1947 70),Z2676⟩,⟨⟨(R u1 Z795 1),Z3608,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1490,Z4091,Z1490,Z1490⟩,Z2183,Z2793⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u122 (R u121 Z2980 121) 122),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1003,Z3830,Z1003,Z1003⟩,Z1638,Z2356⟩,⟨⟨Z463,Z3306,Z463,Z463⟩,⟨(R (R Z1212 u72 72) u87 87),Z3939,(R (R Z1212 u72 72) u87 87),(R (R Z1212 u72 72) u87 87)⟩,Z1823,(R u57 Z2505 57)⟩,⟨⟨(R u6 Z642 6),Z3472,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1395,Z4043,Z1395,Z1395⟩,Z2014,Z2692⟩,⟨⟨(R Z868 u50 50),Z3651,(R Z868 u50 50),(R Z868 u50 50)⟩,⟨Z1516,Z4107,Z1516,Z1516⟩,Z2224,Z2818⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3095,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R (R Z1053 u69 69) u87 87),Z3876,(R (R Z1053 u69 69) u87 87),(R (R Z1053 u69 69) u87 87)⟩,Z1695,Z2381⟩,⟨⟨Z510,Z3324,Z510,Z510⟩,⟨Z1280,Z3973,Z1280,Z1280⟩,Z1846,Z2606⟩,⟨⟨(R u70 Z677 70),Z3517,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1415,Z4059,Z1415,Z1415⟩,(R (R Z2060 u72 72) u103 103),Z2723⟩,⟨⟨Z905,Z3707,Z905,Z905⟩,⟨Z1538,(R Z4123 u45 45),Z1538,Z1538⟩,Z2240,Z2860⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),(R (R Z3184 u58 58) u64 64),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1095 70),Z3906,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1745,(R u79 Z2424 79)⟩,⟨⟨Z556,Z3376,Z556,Z556⟩,⟨(R Z1344 u59 59),Z4007,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u6 Z1912 6),Z2647⟩,⟨⟨Z752,Z3574,Z752,Z752⟩,⟨Z1452,Z4075,Z1452,Z1452⟩,(R Z2141 u58 58),Z2767⟩,⟨⟨Z952,Z3757,Z952,Z952⟩,⟨(R u79 Z1576 79),(R Z4139 u45 45),(R u79 Z1576 79),(R u79 Z1576 79)⟩,Z2262,Z2890⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u57 Z2925 57),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z986,Z3801,Z986,Z986⟩,⟨Z1623,Z4159,Z1623,Z1623⟩,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z433,(R (R Z3263 u123 123) u125 125),Z433,Z433⟩,⟨Z1176,(R Z3926 u50 50),Z1176,Z1176⟩,Z1799,Z2475⟩,⟨⟨(R u79 Z609 79),Z3433,(R u79 Z609 79),(R u79 Z609 79)⟩,⟨Z1382,Z4031,Z1382,Z1382⟩,Z1952,Z2680⟩,⟨⟨(R u1 Z806 1),Z3614,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1494,(R Z4095 u50 50),Z1494,Z1494⟩,(R Z2194 u59 59),Z2802⟩⟩,⟨⟨⟨Z161,Z3052,Z161,Z161⟩,⟨Z1015,Z3835,Z1015,Z1015⟩,(R u1 Z1647 1),Z2360⟩,⟨⟨Z474,Z3310,Z474,Z474⟩,⟨(R u57 Z1223 57),Z3949,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1827,Z2579⟩,⟨⟨(R u6 Z650 6),Z3489,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1403,Z4047,Z1403,Z1403⟩,Z2022,Z2697⟩,⟨⟨Z878,Z3656,Z878,Z878⟩,⟨Z1520,Z4111,Z1520,Z1520⟩,Z2228,Z2823⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u57 Z3106 57),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1060 6),Z3880,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1717 u50 50),Z2390⟩,⟨⟨(R u79 Z519 79),Z3331,(R u79 Z519 79),(R u79 Z519 79)⟩,⟨(R Z1292 u58 58),Z3981,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1850,(R Z2618 u59 59)⟩,⟨⟨(R u79 (R u71 Z717 71) 79),Z3524,(R u79 (R u71 Z717 71) 79),(R u79 (R u71 Z717 71) 79)⟩,⟨Z1419,Z4063,Z1419,Z1419⟩,(R u57 Z2074 57),Z2730⟩,⟨⟨Z919,Z3713,Z919,Z919⟩,⟨Z1547,Z4127,Z1547,Z1547⟩,Z2250,Z2866⟩⟩,⟨⟨⟨(R u1 Z373 1),(R Z3208 u125 125),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1102 70),Z3910,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1751,Z2437⟩,⟨⟨Z564,Z3384,Z564,Z564⟩,⟨(R Z1348 u59 59),Z4015,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u6 Z1920 6),Z2655⟩,⟨⟨(R Z761 u15 15),Z3579,(R Z761 u15 15),(R Z761 u15 15)⟩,⟨Z1462,Z4079,Z1462,Z1462⟩,Z2156,Z2780⟩,⟨⟨Z964,Z3761,Z964,Z964⟩,⟨Z1588,Z4143,Z1588,Z1588⟩,Z2267,Z2895⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2902,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z973,Z3769,Z973,Z973⟩,⟨Z1599,(R Z4148 u50 50),Z1599,Z1599⟩,Z2272⟩,⟨⟨(R u1 Z383 1),(R (R Z3233 u59 59) u64 64),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u7 Z1118 7),Z3915,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1768,Z2448⟩,⟨⟨Z574,Z3403,Z574,Z574⟩,⟨(R (R Z1371 u89 89) u123 123),Z4020,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,Z1926,Z2666⟩,⟨⟨(R u79 Z772 79),Z3586,(R u79 Z772 79),(R u79 Z772 79)⟩,⟨(R (R Z1480 u89 89) u125 125),Z4084,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,(R u122 Z2162 122),Z2785⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u122 (R u121 Z2973 121) 122),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z994,Z3817,Z994,Z994⟩,⟨Z1628,Z4164,Z1628,Z1628⟩,Z2342⟩,⟨⟨Z443,Z3296,Z443,Z443⟩,⟨Z1187,Z3932,Z1187,Z1187⟩,Z1804,Z2484⟩,⟨⟨(R u79 Z619 79),Z3443,(R u79 Z619 79),(R u79 Z619 79)⟩,⟨Z1387,Z4036,Z1387,Z1387⟩,(R u7 Z1973 7),Z2685⟩,⟨⟨(R u65 Z821 65),Z3632,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1502,Z4100,Z1502,Z1502⟩,Z2214,Z2807⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u72 72),(R (R (R Z3076 u58 58) u59 59) u188 188),(R (R Z188 u67 67) u72 72),(R (R Z188 u67 67) u72 72)⟩,⟨(R Z1027 u5 5),Z3854,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u1 Z1658 1),Z2366⟩,⟨⟨(R Z496 u15 15),Z3316,(R Z496 u15 15),(R Z496 u15 15)⟩,⟨(R u57 Z1232 57),Z3959,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1834,(R u122 Z2587 122)⟩,⟨⟨(R u70 Z664 70),Z3501,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1408,Z4052,Z1408,Z1408⟩,Z2034,Z2704⟩,⟨⟨Z894,Z3675,Z894,Z894⟩,⟨Z1530,(R Z4116 u50 50),Z1530,Z1530⟩,Z2233,Z2837⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u57 Z3123 57),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1073 6),Z3885,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1730,Z2411⟩,⟨⟨Z533,Z3341,Z533,Z533⟩,⟨(R Z1316 u89 89),Z3991,(R Z1316 u89 89),(R Z1316 u89 89)⟩,Z1883,Z2630⟩,⟨⟨(R u79 (R u71 Z727 71) 79),Z3563,(R u79 (R u71 Z727 71) 79),(R u79 (R u71 Z727 71) 79)⟩,⟨Z1425,(R Z4068 u45 45),Z1425,Z1425⟩,Z2121,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z933,Z3721,Z933,Z933⟩,⟨(R u79 Z1563 79),(R Z4132 u45 45),(R u79 Z1563 79),(R u79 Z1563 79)⟩,Z2255,(R Z2883 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2907,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z978,Z3786,Z978,Z978⟩,⟨(R Z1611 u64 64),(R Z4152 u50 50),(R Z1611 u64 64),(R Z1611 u64 64)⟩,Z2304⟩,⟨⟨(R u65 Z399 65),Z3245,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1126 7),Z3919,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1775,(R Z2460 u64 64)⟩,⟨⟨Z578,Z3415,Z578,Z578⟩,⟨Z1375,Z4024,Z1375,Z1375⟩,(R u70 Z1941 70),(R Z2673 u50 50)⟩,⟨⟨Z781,Z3596,Z781,Z781⟩,⟨Z1486,Z4088,Z1486,Z1486⟩,Z2175,Z2790⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u122 (R u121 Z2977 121) 122),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1000,Z3827,Z1000,Z1000⟩,Z1635,Z2348⟩,⟨⟨Z454,Z3300,Z454,Z454⟩,⟨Z1204,Z3936,Z1204,Z1204⟩,Z1819,(R u57 Z2499 57)⟩,⟨⟨(R u6 Z635 6),Z3469,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1391,Z4040,Z1391,Z1391⟩,Z1979,Z2689⟩,⟨⟨Z845,Z3642,Z845,Z845⟩,⟨Z1511,(R Z4104 u45 45),Z1511,Z1511⟩,(R Z2221 u123 123),Z2814⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u122 Z3092 122),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1039,Z3873,Z1039,Z1039⟩,(R (R Z1687 u105 105) u113 113),Z2371⟩,⟨⟨Z504,Z3320,Z504,Z504⟩,⟨Z1270,Z3967,Z1270,Z1270⟩,Z1839,Z2597⟩,⟨⟨(R u70 Z673 70),Z3510,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1412,(R Z4056 u50 50),Z1412,Z1412⟩,Z2051,Z2719⟩,⟨⟨Z898,Z3696,Z898,Z898⟩,⟨Z1534,Z4120,Z1534,Z1534⟩,Z2237,(R (R Z2857 u87 87) u103 103)⟩⟩,⟨⟨⟨(R (R u7 (R Z298 u5 5) 7) u15 15),(R (R Z3180 u58 58) u64 64),(R (R u7 (R Z298 u5 5) 7) u15 15),(R (R u7 (R Z298 u5 5) 7) u15 15)⟩,⟨(R u70 Z1089 70),Z3903,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1742,(R u79 Z2418 79)⟩,⟨⟨Z551,Z3372,Z551,Z551⟩,⟨Z1327,Z3999,Z1327,Z1327⟩,(R (R Z1900 u69 69) u103 103),(R Z2643 u113 113)⟩,⟨⟨(R u79 Z735 79),Z3569,(R u79 Z735 79),(R u79 Z735 79)⟩,⟨Z1433,Z4072,Z1433,Z1433⟩,Z2135,Z2756⟩,⟨⟨(R (R Z949 u67 67) u87 87),Z3752,(R (R Z949 u67 67) u87 87),(R (R Z949 u67 67) u87 87)⟩,⟨(R u79 Z1570 79),(R Z4136 u45 45),(R u79 Z1570 79),(R u79 Z1570 79)⟩,Z2259,Z2887⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2911,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z983,Z3792,Z983,Z983⟩,⟨Z1617,Z4156,Z1617,Z1617⟩,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z424,(R (R Z3259 u123 123) u125 125),Z424,Z424⟩,⟨Z1163,Z3923,Z1163,Z1163⟩,(R (R Z1795 u67 67) u103 103),Z2472⟩,⟨⟨(R (R (R Z604 u5 5) u15 15) u45 45),Z3425,(R (R (R Z604 u5 5) u15 15) u45 45),(R (R (R Z604 u5 5) u15 15) u45 45)⟩,⟨Z1379,Z4028,Z1379,Z1379⟩,(R u70 Z1949 70),Z2677⟩,⟨⟨(R u1 Z798 1),Z3610,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1491,Z4092,Z1491,Z1491⟩,Z2188,Z2794⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u122 (R u121 Z2981 121) 122),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1004,Z3831,Z1004,Z1004⟩,Z1639,Z2357⟩,⟨⟨Z468,Z3307,Z468,Z468⟩,⟨(R (R Z1213 u72 72) u87 87),Z3943,(R (R Z1213 u72 72) u87 87),(R (R Z1213 u72 72) u87 87)⟩,Z1824,(R u57 Z2506 57)⟩,⟨⟨(R u6 Z644 6),Z3477,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1396,Z4044,Z1396,Z1396⟩,Z2016,Z2693⟩,⟨⟨Z872,Z3652,Z872,Z872⟩,⟨Z1517,Z4108,Z1517,Z1517⟩,Z2225,Z2819⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3096,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R (R Z1054 u69 69) u87 87),Z3877,(R (R Z1054 u69 69) u87 87),(R (R Z1054 u69 69) u87 87)⟩,Z1698,Z2382⟩,⟨⟨(R u79 Z512 79),Z3325,(R u79 Z512 79),(R u79 Z512 79)⟩,⟨Z1281,Z3975,Z1281,Z1281⟩,Z1847,Z2607⟩,⟨⟨(R u70 Z679 70),Z3519,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1416,Z4060,Z1416,Z1416⟩,(R (R Z2061 u72 72) u103 103),Z2724⟩,⟨⟨Z907,Z3708,Z907,Z907⟩,⟨Z1541,Z4124,Z1541,Z1541⟩,Z2241,Z2862⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),(R u122 Z3196 122),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1097 70),Z3907,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1746,(R u79 Z2427 79)⟩,⟨⟨Z557,Z3378,Z557,Z557⟩,⟨(R Z1345 u59 59),Z4009,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u6 Z1914 6),Z2652⟩,⟨⟨Z755,Z3575,Z755,Z755⟩,⟨Z1453,Z4076,Z1453,Z1453⟩,(R Z2142 u58 58),Z2768⟩,⟨⟨Z956,Z3758,Z956,Z956⟩,⟨(R u79 Z1579 79),(R Z4140 u50 50),(R u79 Z1579 79),(R u79 Z1579 79)⟩,Z2263,Z2891⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u57 Z2926 57),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z987,Z3803,Z987,Z987⟩,⟨Z1624,Z4160,Z1624,Z1624⟩,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z434,Z3292,Z434,Z434⟩,⟨Z1178,Z3927,Z1178,Z1178⟩,Z1800,Z2476⟩,⟨⟨(R u79 Z610 79),Z3434,(R u79 Z610 79),(R u79 Z610 79)⟩,⟨Z1383,Z4032,Z1383,Z1383⟩,(R u7 Z1965 7),Z2681⟩,⟨⟨(R u1 Z808 1),Z3615,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1496,Z4096,Z1496,Z1496⟩,(R Z2195 u59 59),Z2803⟩⟩,⟨⟨⟨Z162,Z3072,Z162,Z162⟩,⟨Z1017,Z3837,Z1017,Z1017⟩,(R u1 Z1650 1),Z2361⟩,⟨⟨Z478,Z3311,Z478,Z478⟩,⟨(R u57 Z1225 57),Z3951,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1828,(R u122 Z2581 122)⟩,⟨⟨(R u6 Z651 6),Z3491,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1404,Z4048,Z1404,Z1404⟩,Z2023,Z2698⟩,⟨⟨Z882,Z3658,Z882,Z882⟩,⟨Z1522,Z4112,Z1522,Z1522⟩,Z2229,Z2824⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u57 Z3110 57),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1063 6),Z3881,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1718 u50 50),Z2399⟩,⟨⟨Z527,Z3333,Z527,Z527⟩,⟨(R Z1293 u58 58),Z3983,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1851,(R Z2619 u59 59)⟩,⟨⟨(R u79 (R u71 Z720 71) 79),Z3545,(R u79 (R u71 Z720 71) 79),(R u79 (R u71 Z720 71) 79)⟩,⟨Z1420,Z4064,Z1420,Z1420⟩,(R u57 Z2078 57),Z2736⟩,⟨⟨Z921,Z3715,Z921,Z921⟩,⟨Z1549,Z4128,Z1549,Z1549⟩,Z2251,Z2871⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3211,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1103 70),Z3911,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1752,Z2439⟩,⟨⟨Z567,Z3385,Z567,Z567⟩,⟨Z1353,Z4016,Z1353,Z1353⟩,(R u6 Z1921 6),Z2656⟩,⟨⟨(R Z763 u15 15),Z3581,(R Z763 u15 15),(R Z763 u15 15)⟩,⟨(R (R Z1476 u89 89) u125 125),Z4080,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,(R u122 Z2157 122),Z2781⟩,⟨⟨Z965,Z3762,Z965,Z965⟩,⟨Z1592,Z4144,Z1592,Z1592⟩,Z2268,Z2896⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2904,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z974,Z3773,Z974,Z974⟩,⟨Z1601,(R Z4149 u50 50),Z1601,Z1601⟩,Z2273⟩,⟨⟨(R u1 Z386 1),(R (R Z3234 u59 59) u64 64),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u7 Z1120 7),Z3916,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1769,(R Z2456 u64 64)⟩,⟨⟨Z575,Z3410,Z575,Z575⟩,⟨(R (R Z1372 u89 89) u123 123),Z4021,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u70 Z1935 70),Z2667⟩,⟨⟨(R u79 Z775 79),Z3589,(R u79 Z775 79),(R u79 Z775 79)⟩,⟨Z1481,Z4085,Z1481,Z1481⟩,(R u122 Z2163 122),Z2786⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u122 (R u121 Z2974 121) 122),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z995,Z3823,Z995,Z995⟩,⟨Z1629,Z4165,Z1629,Z1629⟩,Z2343⟩,⟨⟨Z448,Z3297,Z448,Z448⟩,⟨Z1189,Z3933,Z1189,Z1189⟩,Z1805,Z2485⟩,⟨⟨(R u79 Z622 79),Z3445,(R u79 Z622 79),(R u79 Z622 79)⟩,⟨Z1388,Z4037,Z1388,Z1388⟩,(R u7 Z1976 7),Z2686⟩,⟨⟨(R u65 Z824 65),Z3633,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1508,Z4101,Z1508,Z1508⟩,(R (R Z2217 u105 105) u123 123),Z2808⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),(R u122 Z3089 122),(R (R Z189 u67 67) u72 72),(R (R Z189 u67 67) u72 72)⟩,⟨(R Z1028 u5 5),Z3861,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u65 Z1670 65),Z2367⟩,⟨⟨(R Z500 u15 15),Z3317,(R Z500 u15 15),(R Z500 u15 15)⟩,⟨(R u57 Z1234 57),(R Z3961 u45 45),(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1835,(R Z2590 u113 113)⟩,⟨⟨(R u70 Z667 70),Z3505,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1409,Z4053,Z1409,Z1409⟩,Z2035,Z2706⟩,⟨⟨Z895,Z3686,Z895,Z895⟩,⟨Z1531,Z4117,Z1531,Z1531⟩,Z2234,Z2843⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3158,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R u6 Z1076 6),Z3886,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1731,(R u79 Z2412 79)⟩,⟨⟨Z534,Z3352,Z534,Z534⟩,⟨Z1322,Z3993,Z1322,Z1322⟩,Z1884,Z2639⟩,⟨⟨(R u79 (R u71 Z729 71) 79),Z3564,(R u79 (R u71 Z729 71) 79),(R u79 (R u71 Z729 71) 79)⟩,⟨Z1427,Z4069,Z1427,Z1427⟩,Z2124,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z939,Z3722,Z939,Z939⟩,⟨Z1564,(R (R Z4133 u45 45) u50 50),Z1564,Z1564⟩,Z2256,(R Z2884 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2908,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z979,Z3787,Z979,Z979⟩,⟨(R Z1612 u64 64),Z4153,(R Z1612 u64 64),(R Z1612 u64 64)⟩,Z2306⟩,⟨⟨(R u65 Z405 65),Z3246,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1127 7),Z3920,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1780,(R Z2461 u64 64)⟩,⟨⟨Z579,Z3417,Z579,Z579⟩,⟨Z1376,(R Z4025 u50 50),Z1376,Z1376⟩,(R u70 Z1944 70),Z2674⟩,⟨⟨Z784,Z3602,Z784,Z784⟩,⟨Z1487,Z4089,Z1487,Z1487⟩,Z2177,Z2791⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u122 (R u121 Z2978 121) 122),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1001,Z3828,Z1001,Z1001⟩,Z1636,(R Z2351 u45 45)⟩,⟨⟨Z459,Z3304,Z459,Z459⟩,⟨Z1207,Z3937,Z1207,Z1207⟩,Z1820,(R u57 Z2502 57)⟩,⟨⟨(R u6 Z638 6),Z3470,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1393,(R Z4041 u50 50),Z1393,Z1393⟩,Z2011,Z2690⟩,⟨⟨Z847,Z3644,Z847,Z847⟩,⟨Z1512,Z4105,Z1512,Z1512⟩,(R (R Z2222 u105 105) u123 123),Z2815⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u122 Z3093 122),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1048,Z3874,Z1048,Z1048⟩,Z1693,Z2377⟩,⟨⟨(R u79 Z506 79),Z3321,(R u79 Z506 79),(R u79 Z506 79)⟩,⟨Z1272,Z3969,Z1272,Z1272⟩,Z1841,Z2600⟩,⟨⟨(R u70 Z674 70),Z3512,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1413,Z4057,Z1413,Z1413⟩,Z2054,Z2721⟩,⟨⟨Z902,Z3701,Z902,Z902⟩,⟨Z1535,Z4121,Z1535,Z1535⟩,Z2238,(R (R Z2858 u87 87) u103 103)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),(R (R Z3181 u58 58) u64 64),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1091 70),Z3904,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1743,Z2420⟩,⟨⟨Z552,Z3373,Z552,Z552⟩,⟨Z1328,(R Z4001 u50 50),Z1328,Z1328⟩,(R (R Z1901 u69 69) u103 103),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z739,Z3570,Z739,Z739⟩,⟨Z1450,Z4073,Z1450,Z1450⟩,(R Z2138 u58 58),Z2761⟩,⟨⟨(R (R Z950 u67 67) u87 87),Z3754,(R (R Z950 u67 67) u87 87),(R (R Z950 u67 67) u87 87)⟩,⟨(R u79 Z1572 79),(R Z4137 u45 45),(R u79 Z1572 79),(R u79 Z1572 79)⟩,Z2260,Z2888⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u57 Z2923 57),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z984,Z3793,Z984,Z984⟩,⟨Z1621,Z4157,Z1621,Z1621⟩,(R Z2324 u105 105)⟩,⟨⟨Z427,(R (R Z3260 u123 123) u125 125),Z427,Z427⟩,⟨Z1168,Z3924,Z1168,Z1168⟩,(R (R Z1797 u67 67) u103 103),Z2473⟩,⟨⟨(R (R (R Z606 u5 5) u15 15) u45 45),Z3427,(R (R (R Z606 u5 5) u15 15) u45 45),(R (R (R Z606 u5 5) u15 15) u45 45)⟩,⟨Z1380,Z4029,Z1380,Z1380⟩,(R u70 Z1950 70),Z2678⟩,⟨⟨(R u1 Z802 1),Z3611,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1492,(R Z4093 u45 45),Z1492,Z1492⟩,(R Z2191 u59 59),Z2800⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u122 (R u121 Z2982 121) 122),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1009,Z3832,Z1009,Z1009⟩,Z1640,Z2358⟩,⟨⟨Z472,Z3308,Z472,Z472⟩,⟨(R (R Z1214 u72 72) u87 87),Z3945,(R (R Z1214 u72 72) u87 87),(R (R Z1214 u72 72) u87 87)⟩,Z1825,(R Z2511 u50 50)⟩,⟨⟨(R u6 Z647 6),Z3479,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1400,Z4045,Z1400,Z1400⟩,Z2017,Z2694⟩,⟨⟨Z873,Z3653,Z873,Z873⟩,⟨Z1518,Z4109,Z1518,Z1518⟩,Z2226,Z2820⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3097,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R (R Z1056 u69 69) u87 87),Z3878,(R (R Z1056 u69 69) u87 87),(R (R Z1056 u69 69) u87 87)⟩,Z1704,Z2387⟩,⟨⟨(R u79 Z513 79),Z3327,(R u79 Z513 79),(R u79 Z513 79)⟩,⟨Z1283,Z3977,Z1283,Z1283⟩,Z1848,(R Z2615 u59 59)⟩,⟨⟨Z682,Z3521,Z682,Z682⟩,⟨Z1417,Z4061,Z1417,Z1417⟩,(R u57 Z2067 57),Z2726⟩,⟨⟨Z913,Z3710,Z913,Z913⟩,⟨Z1543,(R Z4125 u50 50),Z1543,Z1543⟩,Z2242,Z2863⟩⟩,⟨⟨⟨Z368,Z3200,Z368,Z368⟩,⟨(R u70 Z1099 70),Z3908,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1748,Z2435⟩,⟨⟨Z560,Z3380,Z560,Z560⟩,⟨(R Z1346 u59 59),Z4011,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u6 Z1915 6),Z2653⟩,⟨⟨Z758,Z3577,Z758,Z758⟩,⟨Z1454,Z4077,Z1454,Z1454⟩,(R Z2143 u58 58),(R Z2776 u50 50)⟩,⟨⟨Z958,Z3759,Z958,Z958⟩,⟨(R Z1582 u87 87),Z4141,(R Z1582 u87 87),(R Z1582 u87 87)⟩,Z2264,Z2893⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R u57 Z2927 57),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z988,Z3805,Z988,Z988⟩,⟨Z1625,Z4161,Z1625,Z1625⟩,Z2329⟩,⟨⟨Z437,Z3293,Z437,Z437⟩,⟨Z1181,Z3928,Z1181,Z1181⟩,Z1801,Z2479⟩,⟨⟨Z613,Z3437,Z613,Z613⟩,⟨Z1384,Z4033,Z1384,Z1384⟩,(R u7 Z1967 7),Z2682⟩,⟨⟨(R u1 Z809 1),Z3616,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨Z1497,Z4097,Z1497,Z1497⟩,(R Z2196 u59 59),Z2804⟩⟩,⟨⟨⟨Z163,(R (R (R (R Z3073 u58 58) u59 59) u64 64) u188 188),Z163,Z163⟩,⟨Z1019,Z3839,Z1019,Z1019⟩,(R u1 Z1653 1),Z2362⟩,⟨⟨Z484,Z3312,Z484,Z484⟩,⟨(R u57 Z1226 57),Z3953,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1830,(R u122 Z2582 122)⟩,⟨⟨(R u6 Z653 6),Z3495,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1405,Z4049,Z1405,Z1405⟩,Z2025,Z2699⟩,⟨⟨Z884,Z3661,Z884,Z884⟩,⟨Z1523,Z4113,Z1523,Z1523⟩,Z2230,Z2829⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u57 Z3112 57),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1065 6),Z3882,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1720,(R (R Z2404 u15 15) u45 45)⟩,⟨⟨Z528,Z3335,Z528,Z528⟩,⟨(R Z1294 u58 58),Z3985,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1852,(R Z2620 u59 59)⟩,⟨⟨(R u79 (R u71 Z721 71) 79),Z3546,(R u79 (R u71 Z721 71) 79),(R u79 (R u71 Z721 71) 79)⟩,⟨Z1421,Z4065,Z1421,Z1421⟩,(R u57 Z2080 57),Z2742⟩,⟨⟨Z924,Z3716,Z924,Z924⟩,⟨Z1552,Z4129,Z1552,Z1552⟩,Z2252,Z2872⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3227,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1105,Z3912,Z1105,Z1105⟩,Z1754,Z2440⟩,⟨⟨Z568,Z3386,Z568,Z568⟩,⟨Z1356,Z4017,Z1356,Z1356⟩,(R u6 Z1923 6),Z2657⟩,⟨⟨(R u79 Z766 79),Z3582,(R u79 Z766 79),(R u79 Z766 79)⟩,⟨(R (R Z1477 u89 89) u125 125),(R Z4081 u45 45),(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,(R u122 Z2159 122),Z2782⟩,⟨⟨Z966,Z3763,Z966,Z966⟩,⟨Z1593,Z4145,Z1593,Z1593⟩,Z2269,Z2899⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z2905,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z976,Z3774,Z976,Z976⟩,⟨(R Z1609 u64 64),(R Z4150 u50 50),(R Z1609 u64 64),(R Z1609 u64 64)⟩,Z2274⟩,⟨⟨Z391,(R (R Z3236 u59 59) u64 64),Z391,Z391⟩,⟨(R u7 Z1122 7),Z3917,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1770,(R Z2458 u64 64)⟩,⟨⟨Z576,Z3412,Z576,Z576⟩,⟨(R Z1373 u123 123),Z4022,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u70 Z1938 70),(R Z2670 u50 50)⟩,⟨⟨Z777,Z3591,Z777,Z777⟩,⟨Z1482,Z4086,Z1482,Z1482⟩,(R Z2165 u105 105),Z2787⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u122 (R u121 Z2975 121) 122),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z998,Z3824,Z998,Z998⟩,⟨Z1632,Z4166,Z1632,Z1632⟩,Z2345⟩,⟨⟨Z450,Z3298,Z450,Z450⟩,⟨Z1200,Z3934,Z1200,Z1200⟩,Z1807,Z2486⟩,⟨⟨Z625,Z3446,Z625,Z625⟩,⟨Z1389,Z4038,Z1389,Z1389⟩,(R u7 Z1977 7),Z2687⟩,⟨⟨(R u65 Z830 65),Z3635,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1509,Z4102,Z1509,Z1509⟩,(R (R Z2219 u105 105) u123 123),Z2811⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u72 72),(R u122 Z3090 122),(R (R Z190 u67 67) u72 72),(R (R Z190 u67 67) u72 72)⟩,⟨Z1035,Z3866,Z1035,Z1035⟩,(R u65 Z1673 65),Z2368⟩,⟨⟨(R u79 Z501 79),Z3318,(R u79 Z501 79),(R u79 Z501 79)⟩,⟨(R u57 Z1235 57),Z3963,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1837,Z2594⟩,⟨⟨(R u70 Z668 70),Z3506,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1410,(R Z4054 u45 45),Z1410,Z1410⟩,Z2048,Z2707⟩,⟨⟨Z896,Z3689,Z896,Z896⟩,⟨Z1532,Z4118,Z1532,Z1532⟩,Z2235,(R (R Z2855 u87 87) u103 103)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3178,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u6 Z1077 6),Z3895,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1733,Z2414⟩,⟨⟨Z540,Z3353,Z540,Z540⟩,⟨Z1324,Z3995,Z1324,Z1324⟩,Z1886,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u79 (R u71 Z730 71) 79),Z3566,(R u79 (R u71 Z730 71) 79),(R u79 (R u71 Z730 71) 79)⟩,⟨Z1428,(R Z4070 u50 50),Z1428,Z1428⟩,Z2128,Z2753⟩,⟨⟨(R (R Z945 u67 67) u87 87),Z3724,(R (R Z945 u67 67) u87 87),(R (R Z945 u67 67) u87 87)⟩,⟨(R u79 Z1566 79),(R Z4134 u45 45),(R u79 Z1566 79),(R u79 Z1566 79)⟩,Z2257,(R Z2885 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2909,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z980,Z3789,Z980,Z980⟩,⟨(R Z1613 u64 64),Z4154,(R Z1613 u64 64),(R Z1613 u64 64)⟩,Z2311⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3257,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u7 Z1129 7),(R Z3921 u45 45),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1786,Z2467⟩,⟨⟨Z580,Z3422,Z580,Z580⟩,⟨Z1377,Z4026,Z1377,Z1377⟩,(R u70 Z1946 70),Z2675⟩,⟨⟨Z792,Z3606,Z792,Z792⟩,⟨Z1488,Z4090,Z1488,Z1488⟩,Z2181,Z2792⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u122 (R u121 Z2979 121) 122),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1002,Z3829,Z1002,Z1002⟩,Z1637,(R Z2353 u45 45)⟩,⟨⟨Z460,Z3305,Z460,Z460⟩,⟨(R (R Z1210 u72 72) u87 87),Z3938,(R (R Z1210 u72 72) u87 87),(R (R Z1210 u72 72) u87 87)⟩,Z1822,(R u57 Z2503 57)⟩,⟨⟨(R u6 Z641 6),Z3471,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1394,Z4042,Z1394,Z1394⟩,Z2013,Z2691⟩,⟨⟨Z856,Z3645,Z856,Z856⟩,⟨Z1513,(R Z4106 u50 50),Z1513,Z1513⟩,Z2223,Z2817⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u122 Z3094 122),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R (R Z1051 u69 69) u87 87),Z3875,(R (R Z1051 u69 69) u87 87),(R (R Z1051 u69 69) u87 87)⟩,Z1694,Z2380⟩,⟨⟨(R u79 Z507 79),Z3323,(R u79 Z507 79),(R u79 Z507 79)⟩,⟨Z1274,Z3971,Z1274,Z1274⟩,Z1842,Z2601⟩,⟨⟨(R u70 Z676 70),Z3515,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1414,Z4058,Z1414,Z1414⟩,(R (R Z2059 u72 72) u103 103),Z2722⟩,⟨⟨Z903,Z3703,Z903,Z903⟩,⟨Z1536,Z4122,Z1536,Z1536⟩,Z2239,Z2859⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),(R Z3183 u58 58),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1093 70),Z3905,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1744,(R u79 Z2421 79)⟩,⟨⟨Z553,Z3375,Z553,Z553⟩,⟨Z1330,Z4003,Z1330,Z1330⟩,Z1905,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z751,Z3572,Z751,Z751⟩,⟨Z1451,Z4074,Z1451,Z1451⟩,(R Z2140 u58 58),Z2762⟩,⟨⟨Z951,Z3756,Z951,Z951⟩,⟨Z1573,(R Z4138 u45 45),Z1573,Z1573⟩,Z2261,Z2889⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u57 Z2924 57),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z985,Z3795,Z985,Z985⟩,⟨Z1622,Z4158,Z1622,Z1622⟩,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z431,(R Z3261 u125 125),Z431,Z431⟩,⟨Z1170,(R Z3925 u50 50),Z1170,Z1170⟩,(R (R Z1798 u67 67) u103 103),Z2474⟩,⟨⟨(R u79 Z607 79),Z3428,(R u79 Z607 79),(R u79 Z607 79)⟩,⟨Z1381,Z4030,Z1381,Z1381⟩,(R u70 Z1951 70),Z2679⟩,⟨⟨(R u1 Z804 1),Z3613,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1493,Z4094,Z1493,Z1493⟩,(R Z2193 u59 59),Z2801⟩⟩,⟨⟨⟨Z141,(R u122 Z2998 122),Z141,Z141⟩,⟨Z1013,Z3833,Z1013,Z1013⟩,(R u1 Z1644 1),Z2359⟩,⟨⟨Z473,Z3309,Z473,Z473⟩,⟨(R u57 Z1220 57),Z3947,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1826,(R u122 Z2578 122)⟩,⟨⟨(R u6 Z648 6),Z3488,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1402,Z4046,Z1402,Z1402⟩,Z2019,Z2695⟩,⟨⟨Z875,Z3654,Z875,Z875⟩,⟨Z1519,Z4110,Z1519,Z1519⟩,Z2227,Z2821⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z3103 u123 123),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1057,Z3879,Z1057,Z1057⟩,(R Z1716 u50 50),Z2388⟩,⟨⟨Z516,Z3328,Z516,Z516⟩,⟨(R Z1291 u58 58),Z3979,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1849,(R Z2616 u59 59)⟩,⟨⟨(R u79 (R u71 Z714 71) 79),Z3522,(R u79 (R u71 Z714 71) 79),(R u79 (R u71 Z714 71) 79)⟩,⟨Z1418,Z4062,Z1418,Z1418⟩,(R u57 Z2072 57),Z2729⟩,⟨⟨Z916,Z3712,Z916,Z916⟩,⟨Z1545,Z4126,Z1545,Z1545⟩,Z2243,Z2865⟩⟩,⟨⟨⟨(R u1 Z370 1),(R u122 Z3201 122),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1100 70),Z3909,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1749,Z2436⟩,⟨⟨Z561,Z3382,Z561,Z561⟩,⟨(R Z1347 u59 59),Z4013,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u6 Z1918 6),Z2654⟩,⟨⟨(R Z760 u15 15),Z3578,(R Z760 u15 15),(R Z760 u15 15)⟩,⟨Z1456,Z4078,Z1456,Z1456⟩,(R u122 Z2155 122),(R Z2779 u50 50)⟩,⟨⟨Z962,Z3760,Z962,Z962⟩,⟨Z1587,Z4142,Z1587,Z1587⟩,Z2266,Z2894⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u57 Z2928 57),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z991,Z3806,Z991,Z991⟩,⟨Z1626,Z4162,Z1626,Z1626⟩,Z2340⟩,⟨⟨Z440,Z3294,Z440,Z440⟩,⟨Z1184,Z3929,Z1184,Z1184⟩,Z1802,Z2482⟩,⟨⟨Z616,Z3439,Z616,Z616⟩,⟨Z1385,Z4034,Z1385,Z1385⟩,(R u7 Z1968 7),Z2683⟩,⟨⟨(R u1 Z811 1),Z3619,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1499,Z4098,Z1499,Z1499⟩,Z2201,Z2805⟩⟩,⟨⟨⟨Z164,(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188),Z164,Z164⟩,⟨Z1022,Z3840,Z1022,Z1022⟩,(R u1 Z1655 1),Z2363⟩,⟨⟨Z490,Z3313,Z490,Z490⟩,⟨(R u57 Z1229 57),Z3955,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1831,(R u122 Z2584 122)⟩,⟨⟨Z656,Z3498,Z656,Z656⟩,⟨Z1406,Z4050,Z1406,Z1406⟩,Z2028,Z2700⟩,⟨⟨Z886,Z3663,Z886,Z886⟩,⟨Z1528,(R Z4114 u45 45),Z1528,Z1528⟩,Z2231,Z2833⟩⟩,⟨⟨⟨(R (R u70 (R Z280 u69 69) 70) u72 72),(R u57 Z3116 57),(R (R u70 (R Z280 u69 69) 70) u72 72),(R (R u70 (R Z280 u69 69) 70) u72 72)⟩,⟨(R u6 Z1067 6),Z3883,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1721,(R (R Z2406 u15 15) u45 45)⟩,⟨⟨Z530,Z3337,Z530,Z530⟩,⟨(R Z1295 u58 58),Z3987,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1858,Z2626⟩,⟨⟨(R u79 (R u71 Z723 71) 79),Z3550,(R u79 (R u71 Z723 71) 79),(R u79 (R u71 Z723 71) 79)⟩,⟨Z1423,Z4066,Z1423,Z1423⟩,(R Z2086 u45 45),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z926,Z3718,Z926,Z926⟩,⟨(R Z1555 u15 15),Z4130,(R Z1555 u15 15),(R Z1555 u15 15)⟩,Z2253,(R Z2880 u64 64)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3231,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1113 7),Z3913,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1760,Z2442⟩,⟨⟨Z569,Z3388,Z569,Z569⟩,⟨Z1365,Z4018,Z1365,Z1365⟩,(R u6 Z1924 6),Z2664⟩,⟨⟨(R u79 Z769 79),Z3583,(R u79 Z769 79),(R u79 Z769 79)⟩,⟨(R Z1478 u125 125),Z4082,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R u122 Z2160 122),Z2783⟩,⟨⟨Z969,Z3765,Z969,Z969⟩,⟨Z1595,Z4146,Z1595,Z1595⟩,Z2270,Z2900⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2457780 ok2457780)
