import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2459143 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3227943) (lf 286739) (lf 286739)) (node (lf 8486322021408760414342) (lf 12483280954) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 55531042054213) (lf 123709622460577)) (node (node (lf 1712273) (lf 3375461) (lf 1712273) (lf 1712273)) (node (lf 16040468655) (lf 136354877866086) (lf 16040468655) (lf 16040468655)) (lf 113813212455107) (lf 136905372803303)) (node (node (lf 119309428007061) (lf 16643981317) (lf 119309428007061) (lf 119309428007061)) (lf 31339772715033) (lf 48933972254741) (lf 1080995317645164718)) (node (node (lf 106113677910169) (lf 109961363914776) (lf 106113677910169) (lf 106113677910169)) (lf 139100906021037) (lf 122060556427418) (lf 8523817025))) (node (node (node (lf 303109) (lf 3424565) (lf 303109) (lf 303109)) (node (lf 8560118009301034107016) (lf 125357748158536) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 8412670172896167501956) (lf 1876069)) (node (node (lf 29139004465171) (lf 3285391) (lf 29139004465171) (lf 29139004465171)) (lf 132504104607917) (lf 761933) (lf 9150666052579048063144)) (node (node (lf 102815008792731) (lf 13422878792) (lf 102815008792731) (lf 102815008792731)) (lf 106115288719529) (lf 14564384919) (lf 811059)) (node (node (lf 87650737709102135901454371) (lf 116559507521576) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 69823350956087) (lf 123709890978005) (lf 3195139))) (node (node (node (lf 79790579942186610048679940) (lf 3178813) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 129205167022243) (lf 14631485530) (lf 129205167022243) (lf 129205167022243)) (lf 8486466157489772093574) (lf 13208364209916567371814)) (node (node (lf 117110136348821) (lf 3539321) (lf 117110136348821) (lf 117110136348821)) (lf 29140480991253) (lf 14966989007) (lf 130857655943338)) (node (node (lf 6241624093) (lf 16644104312) (lf 6241624093) (lf 6241624093)) (lf 9150418326558640242840) (lf 119311441764505) (lf 136904835801273)) (node (node (lf 125905424130211) (lf 14362771508) (lf 125905424130211) (lf 125905424130211)) (lf 864796144030826654) (lf 9298167940976811344076) (lf 3244301))) (node (node (node (lf 1302673) (lf 3375445) (lf 1302673) (lf 1302673)) (node (lf 11879686309) (lf 14630764634) (lf 11879686309) (lf 11879686309)) (lf 128107132035269) (lf 57731273498665)) (node (node (lf 7895918115861830975622) (lf 12483338298) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 11437260579666835947542) (lf 123709085556937) (lf 69826438324327)) (node (node (lf 6375596059) (lf 14630920282) (lf 6375596059) (lf 6375596059)) (lf 1548349) (lf 9150593986187843240136) (lf 2072796)) (node (node (lf 56628003282983) (lf 125356540198966) (lf 56628003282983) (lf 56628003282983)) (lf 869299194036617376) (lf 122610245099727) (lf 3408153)))) (node (node (node (node (lf 1335429) (lf 3506473) (lf 1335429) (lf 1335429)) (node (lf 89464347826477860678582308) (lf 119859653066816) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 125907571876035) (lf 1013431976714698912)) (node (node (lf 3422724115) (lf 3539301) (lf 3422724115) (lf 3422724115)) (node (lf 12819226791) (lf 136355146301546) (lf 12819226791) (lf 12819226791)) (lf 129206375243971) (lf 128108608430249)) (node (node (lf 7969822190145161576596) (lf 1032197) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 35737953542169) (lf 12544200348022960848916) (lf 132507192074417)) (node (node (lf 123708011454621) (lf 123155503644696) (lf 123708011454621) (lf 123708011454621)) (lf 139101174472885) (lf 1810525) (lf 8389599345))) (node (node (node (lf 1351813) (lf 3359031) (lf 1351813) (lf 1351813)) (node (lf 58827831861283) (lf 138551887888456) (lf 58827831861283) (lf 58827831861283)) (lf 56630151012419) (lf 57731139018789)) (node (node (lf 46732801155093) (lf 3391859) (lf 46732801155093) (lf 46732801155093)) (lf 8855301943827497287824) (lf 14027432133) (lf 1925227)) (node (node (lf 120409073885339) (lf 1753223) (lf 120409073885339) (lf 120409073885339)) (lf 136901614297241) (lf 1777753) (lf 2040023)) (node (node (lf 93469629776035) (lf 125355600674856) (lf 93469629776035) (lf 93469629776035)) (lf 69823216705583) (lf 121510733455565) (lf 3293443))) (node (node (node (lf 6198790635083801870468) (lf 3359043) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1053944579064422562) (lf 15705227370) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 40136939708425) (lf 16040927463)) (node (node (lf 1237015) (lf 3359103) (lf 1237015) (lf 1237015)) (lf 11363446580124630417428) (lf 16040714443) (lf 7181475917)) (node (node (lf 14832345243) (lf 1106046) (lf 14832345243) (lf 14832345243)) (lf 94905178124558541550665754) (lf 136903762043081) (lf 8389615707)) (node (node (lf 99517413531813) (lf 128654940913716) (lf 99517413531813) (lf 99517413531813)) (lf 106115691421873) (lf 9298154428528259072156) (lf 3162383))) (node (node (node (lf 1695879) (lf 3490133) (lf 1695879) (lf 1695879)) (node (lf 1433647) (lf 131956428636256) (lf 1433647) (lf 1433647)) (lf 128107668971721) (lf 66527500754985)) (node (node (lf 48929945346057) (lf 14228168788) (lf 48929945346057) (lf 48929945346057)) (lf 12416639127) (lf 8265082710607389065360) (lf 69826438324271)) (node (node (lf 12819112095) (lf 15436226662) (lf 12819112095) (lf 12819112095)) (lf 68723570860085) (lf 1794139) (lf 16980345020)) (node (node (lf 88858040197222780681601030) (lf 12214845494) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 6644342851) (lf 1004422578034032798) (lf 3244315)))) (node (node (node (node (lf 1597575) (lf 3244331) (lf 1597575) (lf 1597575)) (node (lf 97318121824421) (lf 128655746220096) (lf 97318121824421) (lf 97318121824421)) (lf 117111747322053) (lf 7181475939)) (node (node (lf 5570256915) (lf 3457383) (lf 5570256915) (lf 5570256915)) (node (lf 1450033) (lf 138554572243056) (lf 1450033) (lf 1450033)) (lf 129207314768067) (lf 136904835899593)) (node (node (lf 1269787) (lf 11275395112) (lf 1269787) (lf 1269787)) (lf 66524279119897) (lf 121510330671253) (lf 132507124957360)) (node (node (lf 8265006124671624773776) (lf 131951596797976) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 139100905971869) (lf 68725718605909) (lf 8389533761))) (node (node (node (lf 319495) (lf 3522871) (lf 319495) (lf 319495)) (node (lf 102816082665643) (lf 123159530176596) (lf 102816082665643) (lf 102816082665643)) (lf 127007083520195) (lf 15571132612)) (node (node (lf 99516071190675) (lf 3539315) (lf 99516071190675) (lf 99516071190675)) (lf 3557187603) (lf 1695823) (lf 7181459499)) (node (node (lf 120409073868947) (lf 15301640199) (lf 120409073868947) (lf 120409073868947)) (lf 101716973658265) (lf 66526426865737) (lf 1761463)) (node (node (lf 55528894275619) (lf 136350717116456) (lf 55528894275619) (lf 55528894275619)) (lf 106115691405495) (lf 139103053766813) (lf 3482023))) (node (node (node (lf 1286289) (lf 3375433) (lf 1286289) (lf 1286289)) (node (lf 3288703013) (lf 1753214) (lf 3288703013) (lf 3288703013)) (lf 99135754527527676485877828) (lf 16040911015)) (node (node (lf 10256632915856606773254) (lf 3473791) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 103915996881045) (lf 8781650092566125297862) (lf 8389533797)) (node (node (lf 14832345237) (lf 12215001142) (lf 14832345237) (lf 14832345237)) (lf 105016045559963) (lf 123709622493337) (lf 8523833403)) (node (node (lf 6641602578041397330052) (lf 12080627764) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 106115557171377) (lf 69825364451407) (lf 3326223))) (node (node (node (lf 927837191354318982) (lf 3440987) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7449485359) (lf 126459138850916) (lf 7449485359) (lf 7449485359)) (lf 8560262138234951729288) (lf 66527500738601)) (node (node (lf 84628054252200188107194376) (lf 15033171973) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 855785096552431766) (lf 5704933443) (lf 132507192090855)) (node (node (lf 14966579355) (lf 16644186232) (lf 14966579355) (lf 14966579355)) (lf 95509714830349899919622172) (lf 104576584825608357357895706) (lf 8523604031)) (node (node (lf 127004935774371) (lf 119859250413626) (lf 127004935774371) (lf 127004935774371)) (lf 13624713411) (lf 123710025212113) (lf 3457315)))) (node (node (node (node (lf 873787397950718084) (lf 3211569) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8560118009301034123428) (lf 12885934144) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 7822338331541218279556) (lf 6913024067)) (node (node (lf 84672462880915) (lf 3457387) (lf 84672462880915) (lf 84672462880915)) (node (lf 132503030849705) (lf 16912466044) (lf 132503030849705) (lf 132503030849705)) (lf 630859) (lf 136905372803241)) (node (node (lf 50031738740763) (lf 12482723847) (lf 50031738740763) (lf 50031738740763)) (lf 94300641436780481776779288) (lf 118761551593620) (lf 132506722107568)) (node (node (lf 6644080675) (lf 98967321215016) (lf 6644080675) (lf 6644080675)) (lf 1564735) (lf 53332555767837) (lf 8120967233))) (node (node (node (lf 1368199) (lf 3391803) (lf 1368199) (lf 1368199)) (node (lf 129205167038635) (lf 131955623329876) (lf 129205167038635) (lf 129205167038635)) (lf 118211393151171) (lf 127558718357668)) (node (node (lf 117110136283283) (lf 3424633) (lf 117110136283283) (lf 117110136283283)) (lf 3959840787) (lf 7449731143) (lf 15973834954)) (node (node (lf 2214830107) (lf 15704580202) (lf 2214830107) (lf 2214830107)) (lf 136902151184553) (lf 66526963769369) (lf 1693419987324829752)) (node (node (lf 88253503491431971867082756) (lf 102266661453876) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 106115691372703) (lf 139103322218701) (lf 3178761))) (node (node (node (lf 1679533) (lf 3359055) (lf 1679533) (lf 1679533)) (node (lf 499757) (lf 128657491050586) (lf 499757) (lf 499757)) (lf 99135754527527676485861384) (lf 1908841)) (node (node (lf 100615985504407) (lf 10201636888) (lf 100615985504407) (lf 100615985504407)) (lf 103366241058964) (lf 132505178595533) (lf 13429788193594112835628)) (node (node (lf 2214846487) (lf 13422960712) (lf 2214846487) (lf 2214846487)) (lf 104466222637210) (lf 136904298930377) (lf 2072701)) (node (node (lf 8412526040113757855876) (lf 116560447045686) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 7121298999747529801888) (lf 123710025195727) (lf 3162391))) (node (node (node (lf 663569) (lf 3318163) (lf 663569) (lf 663569)) (node (lf 7449600047) (lf 138553766936676) (lf 7449600047) (lf 7449600047)) (lf 58829979623499) (lf 132506789404901)) (node (node (lf 119307817394327) (lf 15435874309) (lf 119307817394327) (lf 119307817394327)) (lf 31339772813337) (lf 1744981) (lf 132507192058031)) (node (node (lf 8191210140627843104918) (lf 1187966) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139101174472891) (lf 121510733373595) (lf 8523849825)) (node (node (lf 100617059360931) (lf 128655343566906) (lf 100617059360931) (lf 100617059360931)) (lf 46734143692867) (lf 123710025113761) (lf 3227941))))) (node (node (node (node (node (lf 548899) (lf 3375401) (lf 548899) (lf 548899)) (node (lf 8486322024707362447494) (lf 109964048269376) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 55531042086981) (lf 1013431976714764496)) (node (node (lf 1204243) (lf 3391845) (lf 1204243) (lf 1204243)) (node (lf 11745452199) (lf 138553901154406) (lf 11745452199) (lf 11745452199)) (lf 120410416455883) (lf 132506789404873)) (node (node (lf 101715631349897) (lf 16644087928) (lf 101715631349897) (lf 101715631349897)) (lf 66524279136297) (lf 12544200349672429731908) (lf 1076488969238724782)) (node (node (lf 123705863954585) (lf 116558433779736) (lf 123705863954585) (lf 123705863954585)) (lf 139100906021021) (lf 999920078253801626) (lf 8523751521))) (node (node (node (lf 565253) (lf 3473717) (lf 565253) (lf 565253)) (node (lf 1400875) (lf 126457259802696) (lf 1400875) (lf 1400875)) (lf 1630279) (lf 6778806341)) (node (node (lf 46732801122323) (lf 3309935) (lf 46732801122323) (lf 46732801122323)) (lf 132504104607913) (lf 14027432139) (lf 9150634525732254580904)) (node (node (lf 120407194837147) (lf 14227767303) (lf 120407194837147) (lf 120407194837147)) (lf 106115288719513) (lf 122609976533143) (lf 679987)) (node (node (lf 11208532131) (lf 14362673192) (lf 11208532131) (lf 11208532131)) (lf 34638576148527) (lf 123709890977997) (lf 3219847))) (node (node (node (lf 79791760533807327459983364) (lf 3277117) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 837765199746654370) (lf 15034138720) (lf 837765199746654370) (lf 837765199746654370)) (lf 8486466157489704943750) (lf 13208337187768711561254)) (node (node (lf 6641530511650192507012) (lf 3187075) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 31339638464533) (lf 16040730831) (lf 7584178277)) (node (node (lf 10805813403) (lf 16912449543) (lf 10805813403) (lf 10805813403)) (lf 9150449853405433495704) (lf 123709622509769) (lf 136904768684216)) (node (node (lf 99517413499043) (lf 123157382692916) (lf 99517413499043) (lf 99517413499043)) (lf 860289795624386718) (lf 8265136760400524181660) (lf 3260685))) (node (node (node (lf 1695889) (lf 3391829) (lf 1695889) (lf 1695889)) (node (lf 12685025453) (lf 125359358771296) (lf 12685025453) (lf 12685025453)) (lf 114912455598217) (lf 66528037642343)) (node (node (lf 7896026202252887867526) (lf 12885426181) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 11437233557518980268054) (lf 132505178579145) (lf 61030076833871)) (node (node (lf 4228112407) (lf 15033171985) (lf 4228112407) (lf 4228112407)) (lf 35738222026805) (lf 8265118743802991411352) (lf 2072764)) (node (node (lf 56628540153895) (lf 131953610063926) (lf 56628540153895) (lf 56628540153895)) (lf 869298094524989600) (lf 122610245099679) (lf 3490073)))) (node (node (node (node (lf 1597573) (lf 3522857) (lf 1597573) (lf 1597573)) (node (lf 89464347826474012186542088) (lf 123158187999296) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 117111747289283) (lf 1013431976446263456)) (node (node (lf 1812127763) (lf 3359079) (lf 1812127763) (lf 1812127763)) (node (lf 16040452263) (lf 138554169589866) (lf 16040452263) (lf 16040452263)) (lf 129207314784459) (lf 136905372803301)) (node (node (lf 7969822186296669536392) (lf 1089662) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 66524816023605) (lf 12544200349672429617172) (lf 132507191877809)) (node (node (lf 123708011454617) (lf 125354526933016) (lf 123708011454617) (lf 123708011454617)) (lf 139101174472877) (lf 53332555817045) (lf 8389599329))) (node (node (node (lf 1613957) (lf 3408183) (lf 1613957) (lf 1613957)) (node (lf 10994520702001000833058) (lf 13422805064) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 12027628456416746422278) (lf 6778560549)) (node (node (lf 46732801187861) (lf 3424627) (lf 46732801187861) (lf 46732801187861)) (lf 3691421747) (lf 14832771277) (lf 7449960523)) (node (node (lf 102815008776339) (lf 14630838362) (lf 102815008776339) (lf 102815008776339)) (lf 106115288703145) (lf 53332287332425) (lf 2039991)) (node (node (lf 1351717) (lf 126455112319016) (lf 1351717) (lf 1351717)) (lf 69823216705567) (lf 139103053766869) (lf 3350935))) (node (node (node (lf 7379382255801213173892) (lf 3457347) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1417261) (lf 16107880560) (lf 1417261) (lf 1417261)) (lf 48933166964745) (lf 131407277777063)) (node (node (lf 30238247673875) (lf 3383707) (lf 30238247673875) (lf 30238247673875)) (lf 11363464594523139899412) (lf 14966972615) (lf 7181475885)) (node (node (lf 10805813397) (lf 10201735192) (lf 10805813397) (lf 10805813397)) (lf 94905178115550791936065562) (lf 119311441666201) (lf 8389615675)) (node (node (lf 125905692598437) (lf 131953475846196) (lf 125905692598437) (lf 125905692598437)) (lf 106115691389105) (lf 9298167940976408625308) (lf 3211535))) (node (node (node (lf 1433759) (lf 3539285) (lf 1433759) (lf 1433759)) (node (lf 3288719403) (lf 136354475212896) (lf 3288719403) (lf 3288719403)) (lf 8560262142083443769540) (lf 57731273269289)) (node (node (lf 84628054252200188107210772) (lf 1753093) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 105015642742935) (lf 8855378520966094717072) (lf 69826438291535)) (node (node (lf 14966595743) (lf 15704662122) (lf 14966595743) (lf 14966595743)) (lf 68723570860077) (lf 52232909905947) (lf 16980345020)) (node (node (lf 88859811084653856798556166) (lf 105565599039546) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 6644392003) (lf 1843297) (lf 3277083)))) (node (node (node (node (lf 1335443) (lf 3260715) (lf 1335443) (lf 1335443)) (node (lf 128104447402149) (lf 131954281152576) (lf 128104447402149) (lf 128104447402149)) (lf 125907840344261) (lf 6778806339)) (node (node (lf 10134659219) (lf 3506535) (lf 10134659219) (lf 10134659219)) (node (lf 91882494649641645491191824) (lf 16107159664) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 981897982156300482) (lf 136904835899561)) (node (node (lf 32437673631771) (lf 12080021511) (lf 32437673631771) (lf 32437673631771)) (lf 66524816023593) (lf 120960776315076) (lf 1085498367650955440)) (node (node (lf 1335331) (lf 136349643374616) (lf 1335331) (lf 1335331)) (lf 7084401006900703232156) (lf 51133398294557) (lf 8389402689))) (node (node (node (lf 581639) (lf 3178809) (lf 581639) (lf 581639)) (node (lf 129204361732267) (lf 125358553464916) (lf 129204361732267) (lf 129204361732267)) (lf 118211393167559) (lf 15571132580)) (node (node (lf 117108257235091) (lf 3252619) (lf 117108257235091) (lf 117108257235091)) (lf 3959873587) (lf 5436465223) (lf 7181262891)) (node (node (lf 837756402579759250) (lf 15301927012) (lf 837756402579759250) (lf 837756402579759250)) (lf 136901614280873) (lf 48933972287513) (lf 136354878636214)) (node (node (lf 29140078370853) (lf 138549740404776) (lf 29140078370853) (lf 29140078370853)) (lf 106115691405487) (lf 123709890928845) (lf 3514795))) (node (node (node (lf 1679505) (lf 3408201) (lf 1679505) (lf 1679505)) (node (lf 4094042157) (lf 123159932829786) (lf 4094042157) (lf 4094042157)) (lf 99135754491495030974873608) (lf 131407143297191)) (node (node (lf 87421443301523) (lf 3539327) (lf 87421443301523) (lf 87421443301523)) (lf 103366442524836) (lf 1712209) (lf 8389435469)) (node (node (lf 14832607389) (lf 12483436602) (lf 14832607389) (lf 14832607389)) (lf 103916399583387) (lf 136903762026697) (lf 8255266907)) (node (node (lf 8412490009117514285188) (lf 102266795671606) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115557171361) (lf 69825364451359) (lf 3195157))) (node (node (node (lf 139273) (lf 3490139) (lf 139273) (lf 139273)) (node (lf 3154468903) (lf 128658162139236) (lf 3154468903) (lf 3154468903)) (lf 8560262142083443769480) (lf 57731139051561)) (node (node (lf 88520954929301) (lf 15033475168) (lf 88520954929301) (lf 88520954929301)) (lf 1515577) (lf 5704933395) (lf 132507192090831)) (node (node (lf 12819095703) (lf 16912449553) (lf 12819095703) (lf 12819095703)) (lf 106115557187765) (lf 104576584816600607743361050) (lf 14093884496544365527102)) (node (node (lf 100617059377319) (lf 123157785346106) (lf 100617059377319) (lf 100617059377319)) (lf 13624729795) (lf 123710025212065) (lf 3522851)))) (node (node (node (node (lf 1089541) (lf 3244337) (lf 1089541) (lf 1089541)) (node (lf 8560081976655523119240) (lf 116561655005256) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 8412634141899923931268) (lf 6913024035)) (node (node (lf 1220629) (lf 3539307) (lf 1220629) (lf 1220629)) (lf 132504104607919) (lf 5436448837) (lf 132506789159081)) (node (node (lf 50031738707987) (lf 12885426183) (lf 50031738707987) (lf 50031738707987)) (lf 106115288719541) (lf 120960574849172) (lf 1007699)) (node (node (lf 2886000675) (lf 100066832859176) (lf 2886000675) (lf 2886000675)) (lf 35738356244535) (lf 68725718556749) (lf 7584096321))) (node (node (node (lf 1630343) (lf 3440955) (lf 1630343) (lf 1630343)) (node (lf 102816082649251) (lf 136353669906516) (lf 102816082649251) (lf 102816082649251)) (lf 7896134315035445444742) (lf 1892455)) (node (node (lf 99516339658901) (lf 3449251) (lf 99516339658901) (lf 99516339658901)) (lf 1482805) (lf 100949364644900102929465414) (lf 15973834922)) (node (node (lf 1946378261) (lf 16107044871) (lf 1946378261) (lf 1946378261)) (lf 136902151184537) (lf 66526426767385) (lf 16712016089)) (node (node (lf 88255274378863047984037892) (lf 105565196386356) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 864796144299327662) (lf 139103322218653) (lf 3211529))) (node (node (node (lf 918828892453732484) (lf 3178833) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 11879686315) (lf 131956025983066) (lf 11879686315) (lf 11879686315)) (lf 114912455614661) (lf 62129454243941)) (node (node (lf 118208171548823) (lf 11275378728) (lf 118208171548823) (lf 118208171548823)) (lf 846777897163456660) (lf 123709085573321) (lf 1957999)) (node (node (lf 4228128799) (lf 14228267092) (lf 4228128799) (lf 4228128799)) (lf 855787295844155546) (lf 123709622395033) (lf 1024093)) (node (node (lf 1368103) (lf 14362787894) (lf 1368103) (lf 1368103)) (lf 869299194305118384) (lf 123710025195679) (lf 3211543))) (node (node (node (lf 1187977) (lf 3342687) (lf 1187977) (lf 1187977)) (node (lf 11879702699) (lf 15301853284) (lf 11879702699) (lf 11879702699)) (lf 50033081278531) (lf 136904835916005)) (node (node (lf 101715631349909) (lf 15436128358) (lf 101715631349909) (lf 101715631349909)) (lf 66524279136309) (lf 48933972369477) (lf 131407411994831)) (node (node (lf 1318945) (lf 92369177608216) (lf 1318945) (lf 1318945)) (lf 103916399665325) (lf 122610245001371) (lf 8523849793)) (node (node (lf 127005338427555) (lf 131953878499386) (lf 127005338427555) (lf 127005338427555)) (lf 55530236715075) (lf 123709890961617) (lf 3309861))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3408169) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8486322024707295297670) (lf 116561118134336) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 112713432342723) (lf 8302034753247350751392)) (node (node (lf 1543675923) (lf 3424613) (lf 1543675923) (lf 1543675923)) (node (lf 12819226795) (lf 15436071014) (lf 12819226795) (lf 12819226795)) (lf 129206509478091) (lf 132506789404841)) (node (node (lf 6789122479188201341064) (lf 16912449541) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 66524279136281) (lf 12544200349672429731860) (lf 1974385)) (node (node (lf 123708011454623) (lf 14362542104) (lf 123708011454623) (lf 123708011454623)) (lf 106115557138605) (lf 120960977551514) (lf 8523751489))) (node (node (node (lf 1122437) (lf 3506485) (lf 1122437) (lf 1122437)) (node (lf 58827831877675) (lf 128656283091016) (lf 58827831877675) (lf 58827831877675)) (lf 56629748359235) (lf 6778806309)) (node (node (lf 29139004497941) (lf 3482023) (lf 29139004497941) (lf 29139004497941)) (lf 7084346957107568115856) (lf 13758980293) (lf 9150666052579047833768)) (node (node (lf 102814874558611) (lf 14228185172) (lf 102814874558611) (lf 102814874558611)) (lf 136902151184567) (lf 14430036119) (lf 1666398938913718322)) (node (node (lf 11476967587) (lf 119858042454056) (lf 11476967587) (lf 11476967587)) (lf 34638576148511) (lf 139103322218715) (lf 3227907))) (node (node (node (lf 79791760605864921497911300) (lf 3350935) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1053937981860438178) (lf 15302574180) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1646665) (lf 13208364209916567142438)) (node (node (lf 7822122132367603810436) (lf 3219847) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11363464596172608782372) (lf 13893198023) (lf 8389533803)) (node (node (lf 10537361557) (lf 16912539772) (lf 10537361557) (lf 10537361557)) (lf 1531963) (lf 136904298930391) (lf 8523849851)) (node (node (lf 125905692565667) (lf 125356405981236) (lf 125905692565667) (lf 125905692565667)) (lf 1581121) (lf 9298167940976811344028) (lf 3293453))) (node (node (node (lf 1302663) (lf 3424597) (lf 1302663) (lf 1302663)) (node (lf 12684992677) (lf 126458870415456) (lf 12684992677) (lf 12684992677)) (lf 128107668906181) (lf 62129454243881)) (node (node (lf 7896026205551422750854) (lf 12885991488) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 11437260579666835849238) (lf 132506252353741) (lf 61030076833839)) (node (node (lf 10805829787) (lf 15033573472) (lf 10805829787) (lf 10805829787)) (lf 33539064504365) (lf 9150562459341049888920) (lf 16980345020)) (node (node (lf 56628540137507) (lf 136351656640566) (lf 56628540137507) (lf 56628540137507)) (lf 1597507) (lf 1008928926708908190) (lf 3522841)))) (node (node (node (node (lf 1204359) (lf 3162411) (lf 1204359) (lf 1204359)) (node (lf 89464347826477860678582280) (lf 125357211287616) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 125907840311491) (lf 1013430876934635680)) (node (node (lf 5570224147) (lf 3408231) (lf 5570224147) (lf 5570224147)) (node (lf 16040583343) (lf 15704506474) (lf 16040583343) (lf 16040583343)) (lf 129206509461699) (lf 132506789388489)) (node (node (lf 7969822190145161576584) (lf 10200743943) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 31339638497305) (lf 121510599237829) (lf 132506789224625)) (node (node (lf 7084274890716363292816) (lf 126454038577176) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 139101174472861) (lf 53332555816989) (lf 8389599297))) (node (node (node (lf 73735) (lf 3424567) (lf 73735) (lf 73735)) (node (lf 10994736874783114616866) (lf 14363033684) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 113812943986883) (lf 13134550210374361710628)) (node (node (lf 83418980732527781374738436) (lf 3473779) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3959857203) (lf 14832738501) (lf 7449960491)) (node (node (lf 120407194820755) (lf 15033171975) (lf 120407194820755) (lf 120407194820755)) (lf 106115288703129) (lf 66526963769429) (lf 1892567)) (node (node (lf 29139809902627) (lf 128654135607336) (lf 29139809902627) (lf 29139809902627)) (lf 69823216672815) (lf 121510733455517) (lf 3416479))) (node (node (node (lf 7379454313395251101828) (lf 3211591) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3020251173) (lf 16644751480) (lf 3020251173) (lf 3020251173)) (lf 57730333745221) (lf 15638257831)) (node (node (lf 30238650343447) (lf 3408255) (lf 30238650343447) (lf 30238650343447)) (lf 11363464596172608667668) (lf 16040714439) (lf 8389484621)) (node (node (lf 14832378013) (lf 11275477032) (lf 14832378013) (lf 14832378013)) (lf 94905178124557991190806554) (lf 123709622493385) (lf 8523833451)) (node (node (lf 125906229469349) (lf 136351522422836) (lf 125906229469349) (lf 125906229469349)) (lf 106115691389089) (lf 1826911) (lf 3244303))) (node (node (node (lf 1695903) (lf 3359067) (lf 1695903) (lf 1695903)) (node (lf 3288719399) (lf 138553498501216) (lf 3288719399) (lf 3288719399)) (lf 7969930299079227113608) (lf 66528037642341)) (node (node (lf 84628054252196339615170568) (lf 1753221) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 12819292327) (lf 8855446076609906966672) (lf 69826438291503)) (node (node (lf 10671579287) (lf 16107315312) (lf 10671579287) (lf 10671579287)) (lf 35738221977645) (lf 104576584825608357357961290) (lf 8523735135)) (node (node (lf 96218610196643) (lf 116560715481146) (lf 96218610196643) (lf 96218610196643)) (lf 97322144410151951708749891) (lf 106389051217826615441096736) (lf 3211553)))) (node (node (node (node (lf 1597587) (lf 3309867) (lf 1597587) (lf 1597587)) (node (lf 128104447402121) (lf 136352327729216) (lf 128104447402121) (lf 128104447402121)) (lf 125908377215173) (lf 6778806307)) (node (node (lf 10403094675) (lf 3539303) (lf 10403094675) (lf 10403094675)) (node (lf 106114751783085) (lf 138555109113976) (lf 106114751783085) (lf 106114751783085)) (lf 1053955576194228418) (lf 128108474212521)) (node (node (lf 32437539397651) (lf 12080701492) (lf 32437539397651) (lf 32437539397651)) (lf 66524816023577) (lf 990910679573102740) (lf 132507124760752)) (node (node (lf 2617548835) (lf 138548666662936) (lf 2617548835) (lf 2617548835)) (lf 9298010295745849426076) (lf 68725718605901) (lf 8121098337))) (node (node (node (lf 1122439) (lf 3211577) (lf 1122439) (lf 1122439)) (node (lf 102815948431523) (lf 126458065109076) (lf 102815948431523) (lf 102815948431523)) (lf 127007486189767) (lf 127558718357668)) (node (node (lf 99516339626131) (lf 3375481) (lf 99516339626131) (lf 99516339626131)) (lf 3691405347) (lf 7449747535) (lf 109412288176132714901618730)) (node (node (lf 981871590655615122) (lf 15435874311) (lf 981871590655615122) (lf 981871590655615122)) (lf 136901614280857) (lf 66526426865689) (lf 2039929)) (node (node (lf 55528894308389) (lf 11275321384) (lf 55528894308389) (lf 55528894308389)) (lf 106115691405471) (lf 139103322218709) (lf 3547567))) (node (node (node (lf 1417373) (lf 3457353) (lf 1417373) (lf 1417373)) (node (lf 4094009381) (lf 125358956118106) (lf 4094009381) (lf 4094009381)) (lf 99135754527523827993837576) (lf 15503777959)) (node (node (lf 100615582834835) (lf 1089543) (lf 100615582834835) (lf 100615582834835)) (lf 103366442524820) (lf 101553901350691461298487312) (lf 8389435437)) (node (node (lf 1302559) (lf 12885426193) (lf 1302559) (lf 1302559)) (lf 105015911211163) (lf 119311307448473) (lf 8255266875)) (node (node (lf 8412526037914533249156) (lf 105565330604086) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 106115557105825) (lf 12913153249393756454942) (lf 3227925))) (node (node (node (lf 270353) (lf 3342685) (lf 270353) (lf 270353)) (node (lf 4228243499) (lf 131956697071716) (lf 4228243499) (lf 4228243499)) (lf 8560262142083443753096) (lf 66528037642281)) (node (node (lf 101715094462613) (lf 15301640197) (lf 101715094462613) (lf 101715094462613)) (lf 35737953558581) (lf 6107586627) (lf 132507192090799)) (node (node (lf 14966579351) (lf 16912621692) (lf 14966579351) (lf 14966579351)) (lf 106115557187757) (lf 122610379350219) (lf 8523849849)) (node (node (lf 127005338443943) (lf 125356808634426) (lf 127005338443943) (lf 127005338443943)) (lf 111063963566275) (lf 123710025179345) (lf 3178789)))) (node (node (node (node (lf 73733) (lf 3375413) (lf 73733) (lf 73733)) (node (lf 8560118005452542083208) (lf 14362935368) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 8412670170696942895236) (lf 7181459523)) (node (node (lf 29138736029715) (lf 3178861) (lf 29138736029715) (lf 29138736029715)) (lf 106114751766697) (lf 663629) (lf 136904835670185)) (node (node (lf 10404224882845128286226) (lf 12886007872) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 101717107974313) (lf 990910679573102740) (lf 1007667)) (node (node (lf 3422871587) (lf 105564391079976) (lf 3422871587) (lf 3422871587)) (lf 35738356244511) (lf 68725718556701) (lf 3162371))) (node (node (node (lf 1122313) (lf 3506491) (lf 1122313) (lf 1122313)) (node (lf 129204361715875) (lf 138552693194836) (lf 129204361715875) (lf 129204361715875)) (lf 8486430125394151096454) (lf 61029808136231)) (node (node (lf 117108525703317) (lf 3473785) (lf 117108525703317) (lf 117108525703317)) (lf 31339638579237) (lf 14027448523) (lf 130857655943338)) (node (node (lf 4093911069) (lf 16107233392) (lf 4093911069) (lf 4093911069)) (lf 136901614182553) (lf 123709622509781) (lf 16712016057)) (node (node (lf 95119098552483) (lf 109963242962996) (lf 95119098552483) (lf 95119098552483)) (lf 864796144299327646) (lf 139103053717709) (lf 3178765))) (node (node (node (lf 385055) (lf 3244369) (lf 385055) (lf 385055)) (node (lf 11611234469) (lf 136354072559706) (lf 11611234469) (lf 11611234469)) (lf 128106595147973) (lf 66527500755045)) (node (node (lf 118209782161559) (lf 12080685108) (lf 118209782161559) (lf 118209782161559)) (lf 1499191) (lf 132505178595529) (lf 62129856929895)) (node (node (lf 6375612447) (lf 1753105) (lf 6375612447) (lf 6375612447)) (lf 103366643761306) (lf 136904298930329) (lf 1024061)) (node (node (lf 30239321546787) (lf 119858981978166) (lf 30239321546787) (lf 30239321546787)) (lf 869299194305118368) (lf 123710025162959) (lf 3227927))) (node (node (node (lf 1319057) (lf 3490145) (lf 1319057) (lf 1319057)) (node (lf 11879702695) (lf 128658296356966) (lf 11879702695) (lf 11879702695)) (lf 58829979639883) (lf 128108608659657)) (node (node (lf 119307817394325) (lf 15704563818) (lf 119307817394325) (lf 119307817394325)) (lf 35737953558569) (lf 48933972369429) (lf 1080995317913796814)) (node (node (lf 53328528777241) (lf 98966247473176) (lf 53328528777241) (lf 53328528777241)) (lf 103916399665309) (lf 122060556427466) (lf 8523817073)) (node (node (lf 127005875298467) (lf 136351925076026) (lf 127005875298467) (lf 127005875298467)) (lf 55531042021443) (lf 123709890961569) (lf 3162407))))) (node (node (node (node (node (lf 1204357) (lf 3457321) (lf 1204357) (lf 1204357)) (node (lf 1384489) (lf 14362869824) (lf 1384489) (lf 1384489)) (lf 117111478853827) (lf 1013431976714764448)) (node (node (lf 1812111379) (lf 3457381) (lf 1812111379) (lf 1812111379)) (node (lf 16040452267) (lf 131957099724906) (lf 16040452267) (lf 16040452267)) (lf 120410282221763) (lf 136904835915977)) (node (node (lf 7969714099905612644488) (lf 16912523388) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 35737953542185) (lf 12544182333624451366932) (lf 132507192074449)) (node (node (lf 106113677893785) (lf 119856968712216) (lf 106113677893785) (lf 106113677893785)) (lf 106115557138589) (lf 122060489179290) (lf 8523620417))) (node (node (node (lf 1220741) (lf 3522869) (lf 1220741) (lf 1220741)) (node (lf 58827831894059) (lf 136352864600136) (lf 58827831894059) (lf 58827831894059)) (lf 56630151028807) (lf 7047258149)) (node (node (lf 46731190542357) (lf 3359091) (lf 46731190542357) (lf 46731190542357)) (lf 8855234388183685070992) (lf 14832738507) (lf 9150666052578913616040)) (node (node (lf 120407060603027) (lf 1753095) (lf 120407060603027) (lf 120407060603027)) (lf 136901614297257) (lf 999917878962077846) (lf 2040039)) (node (node (lf 11476983971) (lf 123156577386536) (lf 11476983971) (lf 11476983971)) (lf 69823216705591) (lf 123709890977949) (lf 3260675))) (node (node (node (lf 110512261243017) (lf 3547567) (lf 110512261243017) (lf 110512261243017)) (node (lf 1053944579064430763) (lf 15436791910) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 48933166964805) (lf 13208364209366475784230)) (node (node (lf 7822230220957683957892) (lf 3416479) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11363464596172608782356) (lf 14966972619) (lf 8389484645)) (node (node (lf 12684861595) (lf 1032199) (lf 12684861595) (lf 12684861595)) (lf 94905178124558541550665770) (lf 123709622509721) (lf 8389615723)) (node (node (lf 125906229436579) (lf 126455917625396) (lf 125906229436579) (lf 125906229436579)) (lf 35738356260913) (lf 9298167940976811278492) (lf 3326221))) (node (node (node (lf 1433735) (lf 3473749) (lf 1433735) (lf 1433735)) (node (lf 846773498580123812) (lf 128657893703776) (lf 846773498580123812) (lf 846773498580123812)) (lf 128106595131529) (lf 66527500755017)) (node (node (lf 1253401) (lf 13422862408) (lf 1253401) (lf 1253401)) (lf 11437260579116744491030) (lf 132506252353737) (lf 69826438324303)) (node (node (lf 10805829783) (lf 15302008932) (lf 10805829783) (lf 10805829783)) (lf 33539064504349) (lf 9150593986187843141784) (lf 16980345020)) (node (node (lf 56628540203047) (lf 138550679928886) (lf 56628540203047) (lf 56628540203047)) (lf 5033730115) (lf 1008928926440472734) (lf 3162395)))) (node (node (node (node (lf 1335431) (lf 3195179) (lf 1335431) (lf 1335431)) (node (lf 89464347826477860678565896) (lf 126456722931776) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 125908377182403) (lf 6913040483)) (node (node (lf 3422773267) (lf 3424615) (lf 3422773267) (lf 3422773267)) (node (lf 8781505959783715651750) (lf 136355548954736) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 129207314800843) (lf 132506789388457)) (node (node (lf 7969822190145161560200) (lf 11274616839) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 66524279119913) (lf 119311307415701) (lf 132507124957392)) (node (node (lf 8264866511433774596240) (lf 128653061865496) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 139100905971885) (lf 51133398294605) (lf 8389533793))) (node (node (node (lf 188423) (lf 3473719) (lf 188423) (lf 188423)) (node (lf 96218878664867) (lf 119860995244116) (lf 96218878664867) (lf 96218878664867)) (lf 118210990497987) (lf 128108474179749)) (node (node (lf 86321931657363) (lf 3506547) (lf 86321931657363) (lf 86321931657363)) (lf 3557187619) (lf 990906280989769924) (lf 7181459531)) (node (node (lf 120409073901723) (lf 15033491552) (lf 120409073901723) (lf 120409073901723)) (lf 136902151184565) (lf 53332287332377) (lf 1892535)) (node (node (lf 55528088969251) (lf 131952670539816) (lf 55528088969251) (lf 55528088969251)) (lf 69823216672799) (lf 139103053766861) (lf 3449251))) (node (node (node (lf 9887797121271134814212) (lf 3227975) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 368683) (lf 16913186940) (lf 368683) (lf 368683)) (lf 57729259970569) (lf 128108608413863)) (node (node (lf 10256524826167014998022) (lf 3441023) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 103916265447573) (lf 16040845519) (lf 8389484589)) (node (node (lf 12684861589) (lf 12080783412) (lf 12684861589) (lf 12684861589)) (lf 105016045559979) (lf 136904298930389) (lf 8523833435)) (node (node (lf 125906229502117) (lf 138550545711156) (lf 125906229502117) (lf 125906229502117)) (lf 106115691323553) (lf 69825498701915) (lf 3293455))) (node (node (node (lf 1695919) (lf 3391835) (lf 1695919) (lf 1695919)) (node (lf 4228259887) (lf 15033417824) (lf 4228259887) (lf 4228259887)) (lf 8560226109437932765320) (lf 66527500738633)) (node (node (lf 84628054252200188107210760) (lf 14630821978) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 12282290327) (lf 6107603027) (lf 110621361578709332567638062)) (node (node (lf 12819095707) (lf 16643981329) (lf 12819095707) (lf 12819095707)) (lf 68723570810909) (lf 104576584825608357357961242) (lf 8523735103)) (node (node (lf 100616656707747) (lf 14362820666) (lf 100616656707747) (lf 100616656707747)) (lf 13356277955) (lf 123710025212121) (lf 3244321)))) (node (node (node (node (lf 1597603) (lf 3178801) (lf 1597603) (lf 1597603)) (node (lf 6789194545579406164104) (lf 138551351017536) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 125908377247941) (lf 7181492323)) (node (node (lf 10403111059) (lf 3391851) (lf 10403111059) (lf 10403111059)) (node (lf 106114751783081) (lf 16644030584) (lf 106114751783081) (lf 106114751783081)) (lf 1679437) (lf 136905372803273)) (node (node (lf 50031738724379) (lf 12214255623) (lf 50031738724379) (lf 50031738724379)) (lf 66524279021593) (lf 120960776315028) (lf 1085498367650955440)) (node (node (lf 2885984291) (lf 10201579544) (lf 2885984291) (lf 2885984291)) (lf 9298023808193998979228) (lf 53332555767885) (lf 8121098305))) (node (node (node (lf 1237127) (lf 3359035) (lf 1237127) (lf 1237127)) (node (lf 129204227498147) (lf 128657088397396) (lf 129204227498147) (lf 129204227498147)) (lf 127008023060679) (lf 15369535652)) (node (node (lf 117108525670547) (lf 3408249) (lf 117108525670547) (lf 117108525670547)) (lf 3691405331) (lf 6375989319) (lf 131407411765419)) (node (node (lf 1286173) (lf 15436144742) (lf 1286173) (lf 1286173)) (lf 106115288604825) (lf 66526963769417) (lf 8121032793)) (node (node (lf 55528894341157) (lf 100067638165556) (lf 55528894341157) (lf 55528894341157)) (lf 106115691372719) (lf 123709890928797) (lf 3383707))) (node (node (node (lf 1679517) (lf 3490121) (lf 1679517) (lf 1679517)) (node (lf 368677) (lf 126458467762266) (lf 368677) (lf 368677)) (lf 99135754527527676485877768) (lf 1071984270166769830)) (node (node (lf 118207768879251) (lf 1089553) (lf 118207768879251) (lf 118207768879251)) (lf 101167217803412) (lf 114912858317001) (lf 13429734147099646853164)) (node (node (lf 2214846491) (lf 12886089792) (lf 2214846491) (lf 2214846491)) (lf 104466222637226) (lf 136903762026649) (lf 8255135803)) (node (node (lf 8412526040113556504708) (lf 109963377180726) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 106115288670369) (lf 123710025195735) (lf 3277077))) (node (node (node (lf 401425) (lf 3277151) (lf 401425) (lf 401425)) (node (lf 7449468967) (lf 136354743648356) (lf 7449468967) (lf 7449468967)) (lf 1663051) (lf 66527500509225)) (node (node (lf 119307280507029) (lf 15301910628) (lf 119307280507029) (lf 119307280507029)) (lf 31339772813353) (lf 6107586579) (lf 132507192058063)) (node (node (lf 14966841503) (lf 1032209) (lf 14966841503) (lf 14966841503)) (lf 106115557187741) (lf 122610379350171) (lf 8523849841)) (node (node (lf 127005875314855) (lf 126456320278586) (lf 127005875314855) (lf 127005875314855)) (lf 1613893) (lf 123710025179297) (lf 3195173)))) (node (node (node (node (lf 172037) (lf 3391797) (lf 172037) (lf 172037)) (node (lf 8560118009301034123400) (lf 123158724870216) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 8412670172895966150788) (lf 7181459491)) (node (node (lf 46730922074131) (lf 3342701) (lf 46730922074131) (lf 46730922074131)) (lf 132503030833321) (lf 630853) (lf 9150666052579048063176)) (node (node (lf 10404368998033204142098) (lf 13422362631) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 101717107974297) (lf 14967054551) (lf 811091)) (node (node (lf 6644129827) (lf 109962437656616) (lf 6644129827) (lf 6644129827)) (lf 69823350956091) (lf 105181121531399715726917660) (lf 3187075))) (node (node (node (lf 40134926082057) (lf 3522875) (lf 40134926082057) (lf 40134926082057)) (node (lf 129205167055019) (lf 14228111444) (lf 129205167055019) (lf 129205167055019)) (lf 8486466154191170060422) (lf 13208364209916567371846)) (node (node (lf 117110136316053) (lf 3506553) (lf 117110136316053) (lf 117110136316053)) (lf 31339638579221) (lf 14027448519) (lf 15772237994)) (node (node (lf 4093878293) (lf 16643981319) (lf 4093878293) (lf 4093878293)) (lf 7084382990303170461848) (lf 136903762043093) (lf 16711884985)) (node (node (lf 99517145063587) (lf 116560312827956) (lf 99517145063587) (lf 99517145063587)) (lf 864796144299262110) (lf 139103053717661) (lf 3195149))) (node (node (node (lf 9961593105864873607174) (lf 3342673) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 12684992683) (lf 138553095848026) (lf 12684992683) (lf 12684992683)) (lf 119311039013061) (lf 57731273498697)) (node (node (lf 6715326495144419672198) (lf 12214902838) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 11437260579666835947558) (lf 132506252353743) (lf 69826572574823)) (node (node (lf 2080595991) (lf 1753233) (lf 2080595991) (lf 2080595991)) (lf 104466155389082) (lf 136903761928345) (lf 8389369917)) (node (node (lf 56627600613411) (lf 123157516910646) (lf 56627600613411) (lf 56627600613411)) (lf 869299194305052832) (lf 123710025162911) (lf 3277079))) (node (node (node (lf 1450129) (lf 3514795) (lf 1450129) (lf 1450129)) (node (lf 12819243183) (lf 131956831289446) (lf 12819243183) (lf 12819243183)) (lf 58829979607107) (lf 128108608659625)) (node (node (lf 101715094446217) (lf 16107217008) (lf 101715094446217) (lf 101715094446217)) (lf 66524816023607) (lf 46734814781461) (lf 1080995317913796782)) (node (node (lf 87046201075363972919820304) (lf 100065759117336) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 139100906021045) (lf 999920078253801626) (lf 8523817057)) (node (node (lf 6715398561535624495238) (lf 138550948364346) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 46734412161093) (lf 123709890896033) (lf 3211559))))))
set_option maxRecDepth 524288 in
private def p2459143 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x259e05482c892b3078c320443792be10dc4a6c72912e11eb60f187250c821eb445448c9919e20b645d882c911f233c3dbc8bb111d17be0da82c516022b1221bc97912be175c4b0874f12b613bc2f78bbd0b9a1624040807f1786253c3c08957177e25441558437116a1edc43688a7119215b43928477129a25a44b6896b0c22259c3be8959172125b635c877d0de225b24acc67912a71df44b6494d8c2e25ac3b186b906f21b6c4a983a70ee510de2c4895b12f2257c2eb896109de1d3c5e1894f0bde1e044ab8bbf12a20bec1558bc712962f242988959086e1df44b68b970d061a6c3468969129a259c30781b50e4a229c3db881d11020b24280862c886f020403d865908e610dc291896916de19a44a64bc9810201fc5e48738978f020403f8bca977f1624040807f177e2f1c4a58bcb97262f2632c877d17212f1e03e807b178b0374191810c972714d40548b930e712efe03e807b05e60c445df4bc3977a25e43c08ae312ad2f063c08956977f252c06e810c95cb01fc03e8ae4977b257c02980510b96175c2e44bbb8eea25d25dcc1b505992ede211846c976b0c5c5d9c6770e712ec62008502975f1b6c31f4bad8cba2a9e3928aa70e712eae370863e97530acc1704ba78dc219025d2c1e30c852e8e27884f315692e862d587608f4323143d047bf8f7e017a5cfc2ab05c12e7605282c697371dd44bc4b9986160ab41b182c48f7b1ef40274b97810201fc38c4b958b9a1dca55dc0a90a091e7e3cf8aba972722fc3d9850497231c644b64b8f81520b1a5c6c225045215bc2b68117023611fc23c8ab497170fc4252841e963f1d8c58f838c9713183c3088a810de22a22586c4e50e310e361c68b0c970b2e145c3c5b90ec12e163b087630b762c325c1c4ad08312e065318545148915262a48a1f0a8a28722a4c5490ab2290a5bfc4ad083d2df603e808112be25942a2860a96f71964014802b11ce19cc31a88f696f31d843b1838b15812dde1868b75807e03c25b9cb71144619cc4d54b718cbe19844cf416782ce05cc1ef4ac18b622b025b7c337031604325b6c55b0c152dae1c482d496d317743014b1583162c525b3c2a307b52d9638c82810e1d2d8e0e0863296c307b410e4855914a21525afc863116d2d76132805a96b7218c2854b4d969a240257bc6590d021a2c47ac8f915ee23d25acc38f0ec51d9e1bc85a50ecd2d5e0e68b1096ab0cac58c4b5386562c5243dc37305a51f4643d87ab80be1eac3e84b5186d20d225a7c3ef08790dfe1bf8768901704c41af476586f21d923dac7b510152d3639488ea9697016c20b863695ef008c0108af696930ec41ac4b478c1e18fa5a2c60f0c852d0e441880496830a24038484190820dc240fc8c7103d2cfe3338738967b139c34d82a30e2d2cee2738b398d361c62441c8c711052cde1c4876a966b2ac44014b33917e1f8e43f87e296631b8432348b98822144a3d7c7af11711f9e46187e6965f0a8c26f8718965b0d843b14b2b882e016a403c82304161ec63d8880696531c9440e88cb114d2c9e2f0848f0b0d2c961bc835896470de43b14b218816144a58fc5bd0ec12c761b983dc96371dcc57e881c8f5b1eb44464b1985460f82574cae904152c5e1bf8762962b0a8c1f14b138b421602413c7b5104d2c463478632961f0ce4151821e961b0e2c02d4b0b8a0e1ece3d98868961318b4583c507110f221c4528866960b21a4581c87f1049218e463886296032b344114aff839a18ca57ec8cb11912bee44588b495f3109c31f4af78c1e18b257ac855114a22f2400c8b310012bce1a388378f6e20da578c5b50ecd2bbe010801f05912ba6574880690af1ecc42b4aed8b6a1d82427c8b3109d2bae30b872495cb0c6c5724ae98f6222f439c4ae78f6e22d439c4adb95b6207a572c38907c52b8e1c48762902722844094ae1855a0da41624adf903a222e465888a95bb12b402d4ac5880218b2360c2410d812af62c183510ec91f2e56287cb14ce1d1c55e4adb918e22da56cc9890152270a56bc2df0c822b4e4178891914a2242562c7cb14ce1d1c536875314a616bc4b288f30b62016c561c3810ec51f2e5698a6d0f962b1411c896511e62b0c1c1805b15ab129c3b04ac395862b4e3a28a6e95a30d640bb8580959f04c42c04acd8f62221a564c1b5134d2b1e0f182de958b1f2c11f823912ca24bc4798ac514de1d143a78a6d14a604bc094807100b61ae42d784cf0af92b1656487cb04722b144b288f30b0a29bc3a28a6d158e16c402d4ac9959229ba565c7ad103e0b1a559c005036e2aca564c7cb06a608e44b288f30e8a1d3c5368a530706016c563c5af0b092b062d7805a8f9729bc56086bf06ba1d1453683830f952b06560814714de1f2c35f4ac594a61d24561c76314d92b061ab86bb02de2594497828d00e22afe26486be957b1d8453647cb92ca23cc3a2874f14da294c1c0848b00b51efe3e587a3809e1e8c3df4abb8f3a001255cc4910d7d2ade0558ab5800a2ace027879d11861ef2558c8cb10512abe1b98358955b07940f38aab800a017c3d088c50f952aa63e5805e954f229c46588b4954b0fc435c4aa3881e18da550c4150c612a7e18589d4953b29fc4ea830b136d29fe17d82ff1375196e53f8a771502196c5474a7f94fe29c43318a7494ff19743368a7e95372934516852d1485) (ReplayFast.packedGroup 6 0xa431a492194f626d45428ba513d1247603585e6922b01a403285e680f71d2c3a28a00809b01ec02641a1834220ba488c6c50da229ca483c51902a2144a47fc07f11fb096c35d48fb80ae04ca45dc1a5117523be0da8ae091bb0b5c16a826503a5232e248848b0aea106c28948c7855a0c1c462c1b50589230e24883f4917709740e8401991fe0062459c8ed117522c647488b2915f239445848ad920e22ba455c8f31159229e48188aa914b242c45348a191fa229243fc8e7114121e646e887e90e723ec43c486f91ee21ca422c8db10dd01ce477884480e30ec45924035804a00d2026c02500990126012804880970094025401d80e60072020c073008101160398044803b00b400e4041805a0102022c02d008900460088070801f003c038400d801a01c200cc93d003122ee49480189167249400c48b1923a0062457c945003122b649780189157250400c48a792920062452c93900312286490801890ff245400c4879926e0062439c933003121be4888018908b24ac00c406780ce0062032c065003100ee01d8018807300e400c4035806a0062034c069003100de01b8018809f2114027405f90f2017a002c87900091ea645087a88f4f22843d347a591661e923fcc8b30ff11f7645987dc8fab22cc3ea480f918a203a3fbc8c50fed1f4e46287d2901b230c40647fd91861ff23ecc8c30fb11fce45d87f290db231c5de4859918e21ba41cc8c710711fc646587f08977232c25d47c791961f1a423c8cb10d91f0e42387c2907f211c41f47e5908e1f92425c87f10e50fb645283ec834322940d0472591621c92424c8af0e491fce45587248fe3229c39247cf915a1c9225dc85909750fb642583ec8f8f21241f641a18fe206823e1c7f30341017e3e7805e809f1f1c02747c18f82013a3d4c7c3009d00163d480048f4f1e9c00247a58f4a0012598c755171917be33985ee955b00c4556479d86222e4a26ac0210f3910ae30b8b3085270cf45f540cf805e033a0bfc077052501d603a817e815b007c05641b9804206e20ddc0210375034601780d083d700c40f541e9806207a2021c0330855007600e804280830074020407980f21352022c01d00892f5e197887a97070cac5eb4b4f80762d3a5bfc02b170513b60158b7e888700ec221443b807610ea21fc03b087d110601d8440887b00ec21e441d80561072026c035009913a604084e889d7020427642a7810213aa061c0270185031601380c4818f009c063407f80fe0a9a152c07f05490aa603f82a8831b01f40c64049806a0122025c0350095063e03e818e81bf00dc06f40e1806e0382071c03701c5080e01c820283ff00e40ff40e5806e039220cc02b0831076601481d8832301f40c8420180720802102c0390409107e015841e883700ac20d4421805610820ebc02903ad074e01481d283ab00a40ea41d1805207425eac07d17a92f9e0138be6960712945814b8b80562e2a3cec60f0c32186c00281bb0f3a230c3fa4c15808e0432609c48f0af9304624786be981f062c3064aeb8c12180c0c585649153231c4548aea981b1c4426187188df7123c37d86b89817123c2684899914a2262604c047021d208645d8820912f231c44b4c0782860f72602c231051d300e0b8835897bb2fdc51d8bdd147d3006272860897ff08e41ab47c98f92017a5fec4850d712fee052836f058d2fe60d283568f8b013c43c87c497ef1ca45164bf58c021c625eec77517b92fce0c483de97e30a8c34d87108f431e840024bef847e0d5a5f6c36101360b1a5f5c69d17d3157c3a14be7812a05140634be5808e04125f1c25d06ad2f860f2861b0c812f7e271871897bb2c8c51e4bdb84820d5a5ecc4090c612f5e0e6887a97ab05940a1818e97a70614097817897a30a8c3884bcf891a0fd25e6c4e70e2d2f2e2098630877b0acc1d3834887770ef403583ba8b7f16fc2de805a8b7716e42dd805a9793015c02c8392978f0b5c169814f018918d6015863497830bf4159839b05bd2ef645487249777078c56bc61715ad2d0601c8b40976314ac2778bb0975f10044b64b7d855a0aac4e94a7d8c1e184453e4b439686082a3e4c8c30f912c0e1f8849495cf009c015851a95cb0ab4162496d8a06221e443862c92c32b4c16f494d84821afa432c8bb10c9221645d88849053257c414894c92b7183c330896c905325e44148bba8b8f108c2e349538c2e1b844ac482992f201442d288289063211c41845c7975e1ae218ac6db0d75014e200850a80a30184040807d00a2014c18a895312b625c42e385b515cd256e394895e8b8f0c54030808100fa0144029860b0b8d254e30585c2929f124c35f494b8d1a2a8218ac96100c201440298589177a17ac4af8b7d0a7a151c4b8895b0b920c544a5486990d22c0c163431589de25e44a98315010201fc38c87630cb22e4c4a783891781255e45b87388f9b1f3402f49518cf218c218ac315060a0c444ab895115ca253a5dec05100a6170c57389710a7e257a573c82912f121f6346871890531dfc4b2443795ce20a2031c87f10f901865de843700c601842f385a10bd12ef64bc8bbd12ea1dd44a64bc38db61c525d2c60f17492efe38086b8977b10dc03180610b5616d42f24b9785560b125c8c09b07ee146221bc95f12f210dc4b2877f129925b60da862c92d719ec38049698356)) (q (ReplayFast.packedGroup 6 0x210a00dc8df11c2351463b801b11b2242c0058009000e229c4568d3d10f20bec3bf88f30316009c0128029106223044598547021e041c19b884511aa00ac012800b0012001c039873900fa21fc273852308d901ce01580250cb234cc5bd402983160024003800b1a7a21e417d83a70566009c01282e10192041c2a388ec8037002c0048007114e22b400d88b11a9623cc2da8ae68037242c0038009001622b445383051a7a21e41d382b3005600a429a80a900e60b7c46b801b11ee318c31c88730d1e349a46bc00b0012001c453890b11ab1df400c40739056218c40f82c706c21dfc47980730ed5006e012802903b6006c164881f116e1ce432c86711a7d006e0ed88d711aa009400d8029032a06dc0da88db0546086c32c869b0e72239c45b840110c6207c283850b18da314c6124d4b8efe242a6a4c7291165351e3ba890a9a8b242c0058009000e31dc6a1c775114d35063bb80189a0313bc6804d3f91b60a8c10d4d018152340269ec02700520e2416c407d8a5214c429b807d11e534ee1b983568dbb1b7430b87ac80e7002c00480070b12169403984ef0a0934e6277879c9a6f07cc1db82f09a6b08fc35d45238a46182a311c86310da188c2814d3389ce11d2698c781114d34be30781e317d620bc3d888551122083422c86410522134c5e146158c2618543cf4b01836a2c02696cb5b111933462008ac505921c7c668486990d2142a695c6130c2a2ad2694c6c30031349e0f188449a4b1b4400c4d2388060ff455a4d21898e161268fc53d0a2d347619a8d1b817e0b521c8c69708e90e3e1c7839100b52b763b18761071e0e4456e4d198e5229425aec7630ec218cc0a98b5c987b0e0461e4d1790621c9268ac4e708e5344e1f784429a23139c306439786b20d7c12f83969a1f0d6412f835e845709cc0cd822a919733542d08ca50b02232c2c24d0d82d60632685c7cb0eae27ca684c7cb13e5341e4b2800f001a22aa559c1b11565341630a82af10d9340e55887f105c20b7c30c80cb019a2ab2680c3690b2233fe1638b050a0933f6196887a99f705b406f4cf9813a0ac41634b2b8a2e14640a98b2a99ef003c008803696d3137c5b44cf58a762932679c68b0c612c061648b01193d33c620b895099df13943064ced83160c8c0874ceb85420f7a674c4ef0add339e150871495b72b6c1634ce5832e09341164199833206ea671c0a901d933863628a8899bf062c6284cdd8236045c0564c518646314266dc50719b31ecc4244b8f8316181a184c309171d335e22e83ef083533562d085168fa31f442ea4cd384be1aea668cb050a0d332e3f680748c6b156403086910c6a2e12474c1b5041502060a5860c80c30184665407d804e00ac47485b50a39018603e808100c21832667c18b0a8e2f12666c5a50ec1332e03e80810c1509b6107820b04da05fa664c5a50bae181a646c2ad06ce32322c7c18507bd09de2c7850284e309c413b820c998f0834105825102fd33160f18bea9987186c0ef864099830fc4252841a954319f45504cbf89de140a65ec085019d09be137820c992b067c64a4cbb894a161265cc6330c6e1a4420c4cb7861a2e3a620c30d173a31043d14cb58c1e1fca659c4c50929329e653857c9963318c5404caf8c6e32a645d86be8b1b16346544cad9512184453b4cab8d862a22654c1170add329e0b88584994b051404a80c2994706b41644b9d855a0d9c5ce4ca187560ea45544c2f856630ba0adc4a309d103be0b1815b01dd327e30786610c593276410883a9937003c4534c9985421c6264bc6e115013256358822c99272b946208c91835a2ad2647c40f0a252bce579881c991b02ac1654c8b89e6028c2824c898da62ad2643ca650dc2299a068c4f109e61e82045c08b01a132160d38242990728641cd89e89903100433985030e3e2b1263fc27104ee082263ec50307ee18da63dc6df141d31e63088a4898ef1ca44764c758e522912639c15f05c120a6414876098e313c430e87f298df08dc35d4c6d855a0d9c05582c698d705ac1ef4c698022003401c4c67807e0832632c03f08b1318e33c863298c30e2c3b14c5f898e2c0a62ec6190c362aaa62dc30f18830ab46204c59859213fe38f84ff0c59315e0d681b31745315658082c898a713c4279879e98a303740844abb8a5e2aea627c4f70f49313636c804f113d2e46441881f0c5a2e441644c4b8c3a312627a886c988f07840ef8aaa988b15042894c4387ee18c2620c365187f06cc1624c3d8b7e1d8261dc4f709ea04645554c3982a6170a61bc1ab0c6530d6345863298670e9c5634c3186761d0a617c3a705c130b620a86910c6130ae33e863098530eac1d487be984f046c55a4c2589421ef2611c83105bd3086156886c983f1b0c5484c1d8ea21d5c53045978b2e100c2814313983a0c4c1858998983b267418789ba9837306c181830f136d306e4cc82fb1335231e1b188c698331d443a789f0982f294452185cf14812fae15982de899713042658472977b21bc36388a0974f03041c382d4974b14441f88584972729ec33889b4971b05ac0c74b25850e0a2c0d4494994ee25163638a889283090435d493d8d1a18c249cc4c70d7124de3a5874713f124ce3a4874714b124be30b8ba692570e7c1d389d4925305c40994925951a1b1c53d491192222a1c3638a748c6b) (ReplayFast.packedGroup 6 0x1834686860293e31d543a989f09bbb1d8c3b085bd071d1b163628a4a9bb706fc1694dd9918e183c5944dd78d8e291211ec23d001d07f60fe81ef0d4937561bb837500b5374e3b48dd187060e0402d4dcf88f21efa6e6c6d1149d16fe3b08763070216fa6e5c6c71491372637986f50019371e6e389a90cd229c26e3c65d0ce226aa6e2ca790ce226ca6a2ca6b0b162972028c0511a89351e0288d469a9301446a44d3f80a234fa003c051000d30f60288c3c871f01441c74b5d80a22d72595c05116552d2e0288b4a801f0144007400d80a20032008c051002116fe02885be8b7701442dd4b1f80a22c7a583c051160d0e36028838c95830144560404980a20122025c0510095016e028805a9b8706dc12c82c48b5301442d685a900b5370613281d6993701440088c9a9b7f277c0f18a649807181c30584ab054d0df6028837c96872d0c3c4878b14d12d0e535878f151d2b9e3c4878d142521060bb8c02878f2d0c64f425385ee078c330860f036a18b4440888911162ac43da88271aca190c16f82e315ce082416282c90972058c12983c7027e1f244204dbd8a2e146c2a6841a9b7701442d985b700b536e66dc8a990e9229826dcc7450e9e297a6dbc6bf0d720a1c1214db5850a090a6d9c0510b5e0e3c3b14db182a20b5267bccf7152936be028877f0eea270c58389ce96f301445bc4dad80a22f2c5ae4dab8d3a1d0a6d4c1e30cd6190a47bc33911ed369e00b848d04893696028848b00b6169c0918580812f05b404b4da38a6219bc20084509b4308e435d4c698d3631a26cfc4fb0c59367618289b69b37196438847fd8ffa1fd2311c623116d06e60f181e5037136660c5860a901b20343de40738ae615b40b08072954f18445534d9785420f8a6cac33d1811056e25e815a9b270e9c15982e69b23034c0324d858dea361208ec5f90e29023e047811c9b1f07c410e4d8d90da23343b94d8b84ca0d5a6c4c8630eb6140a6c3c0510d2e139c2ac85230c060cec19c8049072211cc1f784ec937326e415989b6812f025c0994d858da2272a63bc051001a31da55bc4f103622ada6c1cb8b0b0e15f40a484ad0b95360614286ba9aff01440078011001a22b26bec4431ac311c423984a9083d353e023822098d3011c10f4c1f85161bfe0288c688dbb307c53c46658cca1b7237ec051028a016a2e2c6fd00de1bfa2e0c5c100ae1712559c0211565315e0108c56988f00c462344818902353a680c2ad1a010db6183836c8b1b1d5c2c64c4b8ea6312a49cc4cf12712eae30b8baa877b1d441de4d37864234da045c15f011532561278c94990b0a0c64244c5898a35825c2c1a5170933ee04b8cfa9af70144007800d002222ba60fcc1f151523b604b88ec83ef26c40fb8a80968301445a04c69801e31a26bcc7e510d535de15982e29aeb0e9c5f54d738026071c5e34b9785ea2e5a6b8c8bb06ad201e01f880712cd35be2a584749adb02a417c82c69ad70cc416b4d69834a074a5d4c013018d2cd61cd8ba892f30cc42aa80bf18110146028897892eb18ac166496585560b8a414c2e3166a082a028c051105225d2028c0510ef225926b3c81f0599359630786409ac707640d44d6187e610f2621c2ab058d25c62cd83ff0a05257e45d8cb880c3071c16c405192be014403089709737310c281405180a22e6c4ba4d5f8356082a6aec0c505b1356e248857c80a31d842d280509ab304c41ae4d5782621612030c54500c1328e1578ca29aab043c086809301c9354e05f85169aa311cc68984749a9f103435c84cd07e9353618d82d49a9700540624d4985a60df61bd837d00b5351e1ac835f02a6097c02d4d4586660cd40244c4f89ea313a69fc761158616ea69ec4ef0a622a9a699c4e70a9a180a698c2a107b5349e1518718913720fc44d4d218b42347a67bccd1142e1e0454c4cd18eea1e3450c4cc5809e227c36b4c919a42160263fca47198a27ba56ec46516fd001e0038adc987b001c61e438f800e0e3a63bc00719ed2d760038b5c9657001c5954c69800e31a25a5c0071695019e0038066922b001c48a4065800e019201bc007006d01a600380688073001c01c403b800e00ea2dfc0070b7d16ee00385ba978f001c5e34b1f800e2c7a1c6c00707192de60038b789583001c560405b800e016a61fc555020d309625284929847051c0994b8584ba090a5bdc14b07bd2d7e0a6818e960f001c5c24ab388060ff45594ae783c231fc320490b83620abc164490386420bc200dcb5f0a0d002e0548370801315642914007800e002c004801b116523de34c874291e700fc63288d908a923b60b680e086e319cc2008b0706e1239601f88e480371cc400d40a586de02941664371836a0dc43908ac491cf137c38748e5884a1152470c57d099e1ae246fc1850c0906760ce81950589236e15b84f310d92366259807891af0fe455a48d58e8e22a2458c4ef0b2214121b6c36d187d15062a0851890f3078c611401b8036239448580070016002445987291a6121ce14683c0908b06cc648484395b61ce2029c53300a518a634b8d2480370024003800b0036352448145238d2e1d0a1b8c1b50ce6334203ec6e70f9101ce043811c80570ebc06682e08037351c00d800b0012001c59188ac80532124392886d0f66209c45b8507059218a439c402782220d62012c3710f52))) (q (q (ReplayFast.packedGroup 6 0x4ca123c06d038601bc1df81fd190e18bc20b8e01048e17643c78e54848f304c036806f07861cbc0098c9102661cac3988055048e0bb2643c06d0386005c009841b00ae04cc6484ac98ef2321c5648a449cc324944e4877914c5397e4e1877913a1396623285169caf0ab45a843c7950e29d43638a9083fb005c1e3862f03fa120c25e84c719721064232868d0c0639326e9c6170c8136fe6df89a683fb0f1c31781c300da005c00981fd1972015c09985830bb21d843c7c68b05531e3c15441fd83860f1c036806f07860efc3178dd31cae176426786b903fa104c7008b429c8b377c18d82d283fb005c20c81fd1c89395e03680170026160c0998057028e050c20c846508c218143b48b429c8b06a402c82469ba701b40e1806f077e0f1c00b80130d1a2de420c80570266160c68ec5d91ca90f1e0e1806f00da0f0c39581c300da004c00b841f00ae04cc5c5806f00da0efc2c185d916f23952101c5d91cad070e03781c319220d54101862f0d1e19e47224203840632441a887690386005c1cc83f70cb2374c34b86990d02106c02c84a5095225342be85cd0bc2176472c81ab03b234743958e5b1ca2321c5148a791366279c4ca8a8303c60c0401f83c6990f321c442ca73110a18b45224e598afa178434084cf0bb217344a6869919220d443b483450732196472c83b117ae393c3268e5b1cbe321e46787730ef2321a72fc8851392291272cc69900de10fa4e4ca73135b18b436389c9036a26b26e9cc9106a21da46e984c70bb2253472bce491cb539463a2874d1515346e1968d1a9ba7070c64883510252005c2be8483099212f420d868300b6374c3b48e5119ed394e5448a770d8e2a526e9c06f00da1cc467383c0992f325c54442038386005c10186970d161072101c1c3002e395c346868f0cf2106402c84a91ca6070c72b80170d1a106425286790d1e18bc0378dd30b060d540d48203076233de6688cf69caf070c00b841f1716107402c84a90d061a6c72c4e559caa39267248e569cbb2a545368799142d396e4928a989cb315f4729c5e1099e394a72bca950efe29b272aca6f152e1e2c54c4e5380de10fc728c3b10e6539263ba877914d510fe152871485db06a41768732838701bc21f8c9106aa1c9c0e189118c5e1a4c53e41c399220d443b481c3098e17644a6846792220aa67288a90838710fc724872719220d443b4812906aa0d1400b801307ee15f4241848f0836016c394846508ce1a7428b82a903861cac4888e4f94f2250c4b98a831366279c4e782538556094a154c06f00da099c15483cb079e0ec45eb8d550185392621f806f002e3924348862f0cf61a4c20c84a51c9d394654c878314d9393e2c2835514fb1cac10181a894e729f4539861714e11e3e3c78a930ef229a23c7c7770f1d39160d482ed04051e3e3c78a6e9c632a4c3bd8a128c9b1d143a38a8c887f01b4722862f087e324420a841706aa0d4409481a900b619340fe8e3104ce0a74352443f887e1764726c761168533866708a8e887f39146e9843f08ca1184325c603168510fe726862f002e106421f84a5129a160c2e283550c9606a2726c62f00de005c398857d0b021cb42418355083206a434a82029c8b32441a88e4d091e3912726cc9106a21da471f4e4b8c9a06a2724cb8b129a391e3b08e3c9c8b1da471e4e4385a60b6419880c49c831e443c78a0a9ba72af42418dd28c9f0aac16f443f8c5e005c20c84a50952160c2688355087e193c0d44e3f929a38f25a1cb4315222a543ca8a6c9c7b244436e4e3b8bb605a43024e398952106271bc06700ca01a43be8c9a9a0704a40a7835c98bb340c3f883ad18b938d609487290b02175c2f18df7001a341c3bf8c9a9a4b34944374e3382e605b41af4e3185120f02717c05700b20e52716c6cd192538ae0da8307041538a61d183a515512cfe1888b3e9c4f078437286409bf3062c2a3832d1bf20f8c5a9829b05423894303860b16da1394026805b02a2043a712c5df0bba37da6fcc32d0a8e062c6ef84e50c16177c2ee8df705360f846fc87149bef003c6fb4e23895212b43064e21852e387e1db83e0956f0a8c342821e831f100444188630d922b14645850b156e140a038cac1071616c42d28071076204bc1ed83df0646063a70ecc911606161270dc6f30dea31da668ccd11c3328543bd8a969c2f140c70ac4ef1481384e202846f09460fd26f1c05b1bbe378a6c7c1bf1b1d384611b86be96db139c5b642b985721fc2707c1cd0cfe18ca706c1c905b5382e05f8540984f045c6134dd79bae2922704c0dd06460bc2703c40f0c61381614b82169b9b292c6e68a449a5321bc69488a09c0714d429889809bf337d46fc4e01871a1daa6ffc789152537f61c687629bf717d438a4df982ee133c1468df7801a00444524df5899e05dc146800e9be728643cb8a928ff31fe43e04df18022003400788b29bdf281c3cc8a4291b3115446c84589bdb01242394b3380b6105c28944bf966603b203fc26100fd10ee25f843a9bd715446dd85168d8b1b145244de9839e18da6d2c5db1b490ca637a82990e2509ce0ca8273049a0ca26f3c337031604226f2c65d05f61ce203ec6e900f9378e05d82d49bc316442b94ddf870e0e1402d47fd8b0215f4094848b00b50ca60f587fd03750c9e194832700912ffe1c08bfe9a1b) (ReplayFast.packedGroup 6 0x3a44203886f115a18a473e4e91998216141aa86be9b6b39ac47d864b0386356c56785810afa019c437806906a233043b48d7f114a1b4400c86971d21091e47d864b03862e2c1238d570afa36d435c84cf00223b0435f834f0ed13b0620e80691cfa399e34b86870e0136d61468aa500cd23ee3b088fb1cce103c0e18e6b0c9636047608d810b0215f46098133091e01540a38db50ed21aec45688a50eea229c4b5c68b12d5399e32588fb1b02070c7338177127200440068e3b0d221a3400c8ec30ec235fa761c177001a1e2464d4e678c9623ec6c081c31ab638ec348868d1cce304c3b08ec29827304c0064ec3915a229c3c480189c773a1471d841891f71d8432588fb1cd6396472881c31cd63b061e1872b1cf939662be858119820bb472c4e519b02192a56dc2ad15b523ee5c58247110a23845c588fb0b0938ee02c8db6910b0a3435c464b8ec2070c442862f0c9638ec7288ec1081e387474a81311cfa1a2c6a04ec183862214317864b1c763944760868b0d223a146ab8d4100223a542ec82a89a8322b46a088a49d83070c442862f0c9638ec7288ea19cfa3a565678e9f0af938ee037828504fe2c0c6ab858500ce0d44094840d1c7538c600684c71aad192e3b08e51110a192c718872b078601bc5818e950e52179c2a78ea09d330bb470e4e959d2a153c3c74e319cda38c47578e989d4b3a945284e999ca23a641e14e319c6239440e183b71cfa070c71888850c96105c2be8e1d1606132425e8e9f024e3afe673805a8c9722143258ebd8d163aee3948eb9949e3ade5288eb58eee292a759ca8b13ce2a0c4a989b28c97394432583c300de2c0c758c57d1d5f39542eb8ead94a23aae7528a4c8c9738c4728888503860edc3958e7d0c953a9e3468e6c9cfb39542ec8e7c9d3b175c72a4e9b8cf239b2742c4a507e21062736cdff153239b454a464b8afa2c0c25283f1097a1064232868d0c9531fe4ed8c7f13453a0e6ef82d89c631d847184e7393fa273415683489c77099c02d4e31910a33dc34587919ce638c471d8791143139460368b03048d2ef61568363069122160e18bbd1cd63a1470e813106a204a43b48e9f0afa22141d98e511d4e119e2f38915099e1304205805b19ce119a728c5e11d0522165de8e85038638740988e9f0afa17341a8876902520d54735839907ee3a741e0887300de09fc03384070816016c1338e5119ee1c9c0d5864d0cb2396c52788850ef6233c74d4ea98dc21dca728c5d70e5a3a4c3948e509d4f1764741c0111d053a7e58183f100d13a163b08e851c793a5674f857e974b145c1768ba49d0b2ef47358e8507860a3474c8e9504fe37ec7504ea58eea293a464c8c90ee53a8e4f482fb13a13a8670e8e9f85da145a742ce951d3e39ac0e183b71d4217647424ea1977a3a546998cc10af93a567358ea10786397e037828d04fe3a52564ce611cbe22244138ac914f628044cb89b5061a23ba750c72b1ca93a7e1dd8e9d8e5633da74dc77314221b845074e9980de2c0c2be49498eea252274bca8b0dc22a0a74ace930e2939067208a130f2629a2749c461095213a25dec761177a38f2743c52b148539be69288ac977b070c7438e6f177a0d145c582470dba0fdc34b86990d021074210801100b215f42f085d9099e074c38a82a507622f5c7278e7f1cb52ef65c58247177a080c6fb800d1afe3a463ba8c9a9a8722b46a188a4977b2e2c2be4a9f977a22b253fca7f13ca0bd450a4a7f94fe2a7a743ce6f0ec23a1a747cb79077d3a363bf8a688f2b2a4c5378795152d3a1e5c582471d0e358c47d857d1d1717641018e898d2e0aa2743cb8b0b093a16008800d1d072ef46bf4e818d8e21ba47dc011001a23ec20f4e7f8ef2290a73ec011001a39ee6fb8d431afd39e661187689cdf1d847374e779cee1d443a689f89cef28043aa8a8c9cdf39bc71e43c78eee0f1a6ffcdff152e1ddc54742ed812a0bb273aca91142e1e6c5364b5196a220fc3924937926e27fc3aa8a8a9cdf0a3413f86dd0e29358e20e8421002a23ea36ec461095210820fec4a90e29070e0e18e6b001e07f46b18d810db9358e3178d628dbb07f40e18e6b001e38741a88769076609fc14680171cde39c436e4e7395322a443c28a169ce31a5c38a84a9083539be0fe8e1d06a21da40e18e6b001e0ecc67b41fd838639ac0078285168207f431781a89bff1dd46ff4e6d8efa2a42735c1771ccf05bc2c04e518e2a1a7a726ce3d157b09fc146871483fb360403581fd002e004c70e813305da015c72c841a83fb070c00b81fd157a18bc6b1800f025e05dc2bf8b030916090420c86bb0cfa1a343804d638512321e11d81a8957b07f40e18017083e2e2c20e8059095225342328abd02ee003c5a0823b0766321c34e86970dba0dfc6b146dd9cb61b7471dc7771c61321e0bb800f076633dc3b483510b092af64a68abd0afe04bc00783b319ee1a5c30184668c9b193472841fd8386321c23084651cce18bc348868d03fa2c0c6c0800f1c763932734c07b0ea227fa6c0c28d1b0107f60fe8e6b02ee39a2735c57f024639a60078b41050a06a2733c017083e2e2c02b81fc9ccb2a64731ce6314f539467288a989cc71b445494c87802e106402b84a503fb07f4123c17702de15fa0fec013026616120e1c1c303fa091c232806d0026324428b82ed828a)) (q (ReplayFast.packedGroup 6 0xa1c35f4ee585f60c444bf4d85939e36144e24ee3987e042c19b81909dc308cc35d4edf825a019218ec1c905a5070e0e18e1d063a145a72fc4c916050bc61e082f093a727ac1d089d285e3397c67b82f1194e33042328e551da706146884e598bb63952178ccf705e23964769869b0546015c252841d1822161474789290a2e37246fd8e549db70da41a54e5985e2396437a8dc90de639ee0078e7a9cb30bc463784651db6104472c86bb0a2e3a3c2478edd1db208cc73e4edd847a1aea76dcb8b0d712df6091812d16fa016a76cc05b048602dc0334e8f8afa0c742c24c6f99821a8c37886b896fb31bc03249b996fa26e265dc3a713b10c760b882ec85e30f0474742138e5e1a8c18e8cbb04260bc2747ce8f129339542eb8e5b1292293a447c88f0ee53b5e0078e7c87031be41c04ecd94d6264c2978a3a9d9727fc1d389e69d1f304472a82031ca1397e1018e549ca3119423086029823330420d84ad0af921be0da89ce87831d842d584ec87030a6c38a4351801a04ca101c5a109d9070e2be8e5900da2c0a040c081095a070c1018e51182221bc1a8862f0d161cac747838107822c8c75d438187660d541c0879086a3070c7288c1101023b2c2d58e3d0386080c72880811d961cac2d485110b42304443780170d32397c1e0837506a20754233c32f05a90d460408ecb0b52070c1018e510e56304443783f107de168472f83c10e5216ac2d68017002a119c1a84ecb838639446088203010212b421086971d1e2b0c71e4e8f9582016c2d382a89ca3080c0e18081095a13447478e510c5e19ec65c8ecf0b51394604084ad04061344728841e9d1f0204256820309a23a3c3178ecc9d1f0204256820309a23b5c20f44d18d161a5c20d4203838602041dd82031cd90d56142827f04cd080e101862f03863a3c608886f07de0fc404084ad1caa169c02d8ecb06a3161c1aa835104ce1c34268420383863a3c60882029daf16ac71e4c1187e21afc6c08aa506aa161c0bb8c10840702040e183bb040638f276ac9e105f62712101c0811c6a080a726c2390d7d080e10181c307760202101c081095a108434181c31d1e0fc41f786dd08ca080c6c18e4d0b0d13461338abd0e1213440084e4d99ee0ec46cc8ed10e65080e74786dd02ee080c6c08aa50de60042101c177040639340084e8f810238d47474ed38d1e1a6c20d486f82ee21ba63ccc7914893b4667d85269cbb39747688a150f2629aa768c78b0f1a282a747c0811d1e13b2767cd8104721aec35f848f0e01285e0b98c7692730d041f143bb95862b020e1c081095a070c31783bb1b0224e450b868b1d9b394465c4939848e24e40bb80109d1f2dfc34687970b4a39b256ec5750d72133c38048fb8a1a2b723cbcb7f0d1a39541dfcb7914d1091e00a8491048d0eee0e1808111f61e5c747868b07760efc2d28eb88f1f292c3bb8a4e877f05dc2f3806f077e2de43c743bb8d1605dc2f085d700221e3c1dd83b714d33b347678a690f0a282a767c7830f0e284a766ca6f15261e6c50c4ec3936a274465b89969d1f1e5c47d817701023b0c76685a50bce01bc7474ecd9cda05dc72a8ecb8bb217c455e80109d871e5c47d81770bc2175c0088e931d860eec1db8abd1d931e547628ec7951e1e0c5354ec58f021df45094ec39d3a23ea753c5a700b51e5e04081c30f2e16842d5878f142f020471a87978102070c31784ad16fe32e43468e6d0b4a0eec398879691f7020447d8a16863f0b64169831f01893a263ba8a5095b71dd45008a85132e27445158a3f01520c4456d8b3e95cf05440a982d8942f020450b8ae71ca316ac2d082a89b6b01b46da4cbb863a0b5a573c081142e16ac0e185a10d16395250bc1c30c5e02042568b7f15ba32e422e868d1cda16942d88cbb0f2d0f361e6860a910b14d44c2479796f2192e6f78a6b151e1e6c50a434f95ce285c3cb8a90838702040e1834f02ee15d4442864b154a304626780108c97070c040834f0aea22140bb864b0b5216ac2d084ad08360aa40bb8c110d2e39f2325c4ed127200421a7c081069e192c2d085ab1ca20aa2608c2371822003a728c5ab0b421a5c72a496b801e35fc0068d24838702040e185a11d1205dc7288ea712d53b066ef82d49d4f1ca47284e898102070c2d585a11ca23a24040834f895a33041a7841a9d23396c745ce8b14da1e1c50b4e8b8ef61de45054e518102070c71ac5ab1c63168472a4cbb99761cc42938b0302e636d603783c29977149c04b858691f700541f8824690df01b40b78b030b0d070e0408b8b09da00540e1886f11f6161a4b5c5e700de1cac1e148fb82ee3a3c0bb85a500de179c39883bb96f20eea437c081095a108427686dd10de05dc7268e8b002121be040864b971613b41a7c015048f161c0e1c14902de04ca040c1c30c9623ec123862f1b020d3c437840f1cd6105420b896b1c6201a473e868b0cf60a9c38086bb0472016c71a873b0bce020428b496b9b022b3c3fe858100d208e41a886bb04ce1c243248700869f1da41c08383069e016c25286be90df192c1238d81038621bc0bb896b0d2239f24b5c86f02ee192c1238d8103863a1435c84cf12d639f2437c64b048e18bc6ad857d09163a1465c8ea68c530df416c424791f6091c3b4838107060d4465d805a848f091c73588fb1b6a3944718864b0386) (ReplayFast.packedGroup 6 0x19e41a1c7611cd90b3e54989b513d20aac332423d90de26ca109c24106bd03860618081047a038425685110b520df45f1862881c3038439d823d0a2e02e41a180c301c2084c1bf8081059e3044394891501c2030c11e837f04260d0c6a980810a2e0b3c6088cc1129a38f40608b8d0836016465385e700de133c34c873d1ce22c7415242cf8172030410982ce868708f4070854f19aa02e406080811c76030c109837f059e330420d8c11194e016425485d9068639bc34c81d317ae34321a1c00f04760d5c1b98d0c859f104434b8560842718bc20b873d1a910386061837f047a0b3c232850f069e330420d8c111aae016425480e104260d0c54f8ca70a3e159c32485e700de0e0421f81bf1ad510fe21f86a687030dcc68d4343994e1bec28f85e684271a8c10981bf1ab9084e3518ee91cb9038611e82cf08ca030c287834f1822106c25480591982329c6ab837f010238ec29e80e10426117473686850702074c46e82d906e60d0a1c0c5d9001e0e0467b4577941a1b1c508445d847a030c16784650a1e0d3c6608d571822329c1bf86a30c9606fc7748cf6869f18bc20b8628859f030c1bf8e55047a145c05c80c11aa6030c1bf808108ba0b3c1a786831982106c6088ca70952192c2ec8e3f001e0a6c686434f8102030c11e837f059e145c22e80b9069e33043538c11194e17642bb80191c6e22922bbc1bf03e22b221a7c51708ba02e4060841106fa016c1ab8239046a34a2167c51708ba02e46a98577069e3304351804b1822329c2ec82cf0c97019c73e42cf837e003c11d81ed05320d5c1678216869f145c0608411069d15de22e80b901821a7c208856186fa016c1ab82351cdd11760608417069f0df402d835706b208e41188235025e3a8211ec0c3010208f425688fb09da2dfc1be862f08ba1a44346835905b20b4c57381310aee031407a891d069e149c2d2864a847b030c040823d0d4a119420e851f1aae106402b862f123a0dfc5e387970ac1147e28f857c978f1a94232841d0c5e030c040823d1aae33f43a0855d178d33f604080c3047a355c3528465083a106402b862f123a0dfc67b4c878bb23612352c0c3010208f46ab837f0d4a107467e8697190d33f6352841d0186020411e8d5706fe33f43418c869c7f003c0fd823b0c920a3a67ec0c306fe33f472a4d85801e2b24592827d0e2907e600781f91591357645388ad0f1622aa67ec6a5083e0164061837f083a020467e869b1aba074c0d2835706e633da6aec0c3010208f41bf8d570d4a107c67e841d0dba357402b8cf71a220dcc0c58e5106ae03142ec82db07ae1c5414387029abb25346a14cfd8186020411e86a506fe355c643ce3f1cdd1a96061862f0d4a1a2c5eb837f0f211a9631780c306fe1a946318e6c9593321c00746a58186020411e837f0d4a18bc346841900ae355c67b891d86e633f46ae46a581860dfc040823d1aae0d3c3528b8319ed0f1e4a6806907831ae47738700869f18bc209837d0c520d5c1ac81290dfa031411a8cfd069e229a11ec4a517160df4317835706b218a409886fd047208d474f40c39c820f04061416d8d020aa2070c16d01c1030e11e8eb11c820f1c0614605949e27bc3bc8ac9074e277a230c06f12390f1e34b8cc109a212b439d8e8f0a2d080e39e8e8704ca0b52061c2a9047a3ac472082030a9e33540618687078d030e11e8eb10a9e3354720820301861a5c1e340c3847a3ac42a78cd51c82080c06183c799823a3a061c23d1d62153c66a8e410406020432c84610d3a104475e87910c0a1cac7788e510c1a17342ec8189031625ac02d80c3052a004c1008e651cd20f1c4dc8233051e1b6c6c28eb5150629e44d989e71d96183c0da82f70ee62e444664ebd9d62104411e854f19aa0204060805b1d7a0cbc6ef83db04c20b4a75ec23d1d62153c66a80c11c82080c6a984611a190f1e1e38a4e9d6308f4720841d0d0e1a5c2768b8b177e38f2720ce411742390411e869116fe1d8236fc6df0c893a1e39e82d69ceb0aa42eb8eb8977f3b9c4708bbe9c833af411e4dfb94e226ac50788c7138d320e40e8ab117811e5e3458e411ce90bc650e8e87145908f6178823d190616ac2d28796990708f41788e551cda16843468b7e9783078c5e0423d8ec208f46418eb11bf63ab2758c2f11cda1a347428eb09df7175c2be4ef98e7222f44488eed8eea3aca76cc7311d5937ee6fd8e549d331c341f04cf5930a33d450e4e3b8aa2354a57acaf518c937ee74c8d208c0b118422e84650bae18142938189012e1602641c23d00da2c0c6534b7d990628020b6c17502d9090e1d089ea82db05b42bf423d85e208f420b8e6d0c5e02045be8e5511c233dc73d86bb1dba38ec2c0824319ce097c15085f907bd090e1218ed9053637ec28b4e7b8dea372473d4e3b9dda2d2c119835096fb0bc411e84171cda39542c1c5db0b022df40b287070c1108f61788e6d0d1a3a1420c8e3b0d721afc25486f3047a39542ed858302ca182277bc29d07bd238624788e09deb08cc63dc29504cd284e63d8a129de7123c2ec857c9de3176c46f4885949a2214516422d86960d2413a822c9db71d2c76d4c07828e301a777c9ef13b6281c1cd8c7e96f7053c5bd4eed80aa049c03382429dd70acc4f24093812600da178c3c105e13ba619582d685e30bc47364ee78d72)))) (q (q (q (ReplayFast.packedGroup 6 0x1c2412f83df19ed0c7e2c38149026601ac03687031d5a12b40a485cb00b6025c29385fb19ce33da07ac0f501c20c7c75d86298b4a15d218fc0f501c2199407a8e6c820317fc1ef40f58d16070c0b580e1095a1a347428419002a0fbc2c3814900b603d4561879681eb18bc1be8629063e3524062810101ea149c399479783860384256868d1d0a05ac2c381490b96016c347808119ee3b642d6c2a11baa0f7c1ed818b0681134611c8ab8838703842d08575038605ac07084ad0d16134400a8697198216842d585a90b5a02042c387970f3204cc036806b1d261c0c67385768f3315dc1508dd507be0f6c19d8bd48f2f070c3458697198205ac2c380e1095a13442d085ab0b5202045528ab91dce1bcc384825f002205941ef85768d0f185c321440d807600dc29341d59baa08e45ed81d504030a846ea826682d70384256840d02d6080433dc67b0d0e10822e2ca670f362842100c0e1095a10340b58793010215d42e28421083e1a7410045c5881a0384256816b0f2615d4040862f0d26080465c4575877e0aa2100c0170aea16942d385d90be614fc3c8805b0782171410047938d161a5c210416b881a03842d585a102da1ca407085a10b5616a42ba80810aee0aa423082a10a3e3a4c2f38ce702d61c0c1ef876984be1afa39ecdd506b51a9e7268e3c84030a5439583df0402097c14746a58efa3a32332c5a516f23b22206c0e11d5e0e062d28b790835070e71a80e181c20fc43b081c30af90d4e2a7860683870d4c0e180e107e207e41c08081055238f4352806f07e20054204840d054e1e442c289290cca050c3a0860c8d4b0aa429fc5d90bb600421a9c1c3055203841f885850252329c0e181f90bb200441a9879088bb0dcc197845c86a70d4c71e445d86ae09ec1ed43538c5e10340fdcdd506a6016a0e1c76108ba07ec1c086970d1603841f881f9002a02040e1853f0841181614d83de8a7f015c4948584838715dc00b840b0d321a2c29f872b0d16070c72d453f9bbe0cbc69881d305a5070e34086990d1617341fb86590386155c29f860483871a2c0e14605926e1812332cc07125111763b081fb08ba15de7458a9914de1e4c50c445d87021a2c07083f103f2396c1c086990d16038400b869708ba108402c81d317ae07ec34083f70e520d1473f872b1c9d117607083f10b0a04a4205838103f207ec34580811d22016c6ea82a10e7a0f6a0fdc76101c20fc42ed83810d2e1a2c0fd845d1ac6161222ec54f174907ee07083f10bb617640088ee70bae02041c086810d321a5c345801707ee19642c2812908ba07ec210805903a615dc325ca510c9315ec5274577868a2f5c72d872b1c9e29cc52289ad1102222c52489a3148e254c4ed41fb83f60d141fb840b0e560e0c0c68e3b1c9e396c3bd857688bb0fc42c281290bb61764008868b08ba1b7439d860c8af71dec503445d8d021a6400b854f08161cac306805b04021c343838c04870303841f8857d01c20fc400a838108ba16146538e7888bb39b41c080e107e200540408585194e24a461181431caa117467b456781363a0a2b0ca1b0a6e28c222ec5d907be0a6c00843818ec20e0221fc41d152e2a3c3c28a14883b3b146f9441b87422a5c50a878714d50e861d087810efe282a1d0ca6f0f3228621cbc9bf036a26821c0c0e107e207e42c28129194e0e044a443839baa0d5a1c0c0170c5e103402d8cf71cfa37541a9c23118f50d3e4f283a114290d0e2988a1e83fb06d44d841fb84f608c414381fd00b507e665388e103b33b9c00840e1818607e43b080e1159e15f41c184a509a20aa40ec8e511d2a2c0c6608727046a01bc48841d9818608e425284d101021e441a7837517b503863b08e75018607e41fb80e10ec207ec62f8d5706861c9c65386590d161a642688059095207641a98d8500de29f21a9c3450476003c39585e10bb2393c7308881111629443bc8a671b7e24bc5324343914222b44528777070200620fdc08101860d0c0fc80e1072e07ec1a98d571a810e5e345869709a2330420e84a91aae22b4452877b0ef222bc455854f181e232a1c0c68b1d010d3e25284d1091e019c1c086ba83f70204061834303f60d3c0fd808101860384252857b171633046ea84650a2e053c1cb41fb8102030c0fc80e10d2207ec74284a50af60d7c6ea82390e760e5c0a78b2a87031c04733867b198107e604080c303f20e043b081fb19ee12946ea438197b61dac1c08acf1a850e065ed83531aae329c32543538af60d621a7cd571cdd0d0e4a6857b042507ee2c283530d7d07e63b081fb03f225220fdc1f9018630442be8e5117160e0472a41f98ec207ec317834f0686030c040843f18be1614653845d046a0d5c131841b0e6607e428fc4c1099e1c5220dcefb0bc2106a22ec12900b612a46438e54887f15f41c18b031cbe08d425e835704c61c5220dce931b090e0e2be8581094a0dfe094805a869f030c74a8c5f1aae329c03387611cf907ee0fd834f06fe1a0c3428c6e86ff07ec06180811cda19243b48bff0d720e0c252805a83f7030c070834f06fe1a0c342841d1982106c6088e1d1aae329c02c81d9087e07ec3b483531c9507ee1a780c306fe1a0c6088cc1194e0384342841d1aae10fc20d805903b234740fd443f80ce39f41c0cc3d0ed50dfe1a78e4683f72b240fd800e869f) (ReplayFast.packedGroup 6 0x124402d89111362289c4fe88a7024e02d404c891d05d30ba416a838719ed24760648a8113ca1ccc15981e301ae264c01f83011051244604085d5093618dc0e780df038e36dc245805b0922244467b87750636377c45680b505a924463998db70922122c02d88779caa1dd433d85d7115a049c2c045d581be126c346868f0cb2247451389110ba911563d5885f08a917564fe8e550bd627341568a9506d226c4540893f120239a42ba856913ca078c1d382f717d620ac417882d103e20e444888cf15c20b1c7398347035a021c1118ab90d761b6c73d86450ee6055421384250baa1e9c43b491d81be1a3434786591caa33dc6d78775150627fc4d98a29055a0c3c48a8739116a2ac448e89e71d962b1a48ac53b0a6226545278a3d0bae1684232487986d20ab41a3426f83c209ba24dc68d0d1e037c32c88791caa33dc48a8a01125624a222ac45508ae126c03c4929950a2a3430b8a2b136a2a5c4a38977078a1c1452889e91bf20c0c0f189970a7600fc39c88bd116a1ec44488ab1041608347138da91ba62fac12884b9074a158248ac68f0cb2245454a891d136627fc5418eed13ce3b2c44a830303c620c45f549158d1a1a3c02686590eea24544fe89b115122a044f282b312a6078c1d3889510620b7c17382f3060203244c9818b021a23ee2a38a4c90f3196406f868f0d1a21e44958a9913a228041b48a2b152e196467b8e5511f629442eb8efb08ca1604262899719f614ec293853d15b521e6494887891f73b6447d492b8e622942494c915123b1cc452749158eea24463988a4c91f724dc4dc8e550b4221e44bb8909128e2a1454b8a0115322a344da8a2b13a227a47518a3f0c2e0da42988bb3116e207c46a88db18da13c47164879937223ec60d8eed0eea225454189b313ce3b2c43c48fb93722a0454489b1139a27944fe82f712a6078c1d38960915f37545a4434f869e2a5a3a0c00f04890eee1dd876081bf037c5bc8d3f083516a61be835881bf037c73644bf8b5219ec1a144878b0215f4094848700b511a60988acf1a1e0d642c385a90cf6054c25385ca83a319ec070c60908d2181a06fc0c30d1e037c2ba86dd097e37dc72c85750dba37dc09780e10c6e073c0e385810b0e122c248805b1a8e1d0445240e18aea1b746fb812f03a2084c07041d1876a33da070c637117603840e844bf897e22bc06f48dd865a378a457c6dd0aea396476b44bf81be1b742ba868f018612fc40b812f115e18dc0e781c70b02161c6d285a9091612446a385cb114e1d060b98740915f15d436e88170c6e04bc45d86bf115e122c3fe88bb115e016c0a9835c915f09941ae4817801a326a25fc0df018612fc31b81cf038e39543ba867b159e1e4e6ad88ac8e83054404c44bf81be1b742ba868d0d1e395467b87751b5e28a46bf812f076a06145898179147a032429884bf01b6293a36ec6f51a691a9e6c08bee8cf7168c75346298a8e3662302cd8b03a115d624786f30d71037e06f85751caa16c62eb8a508b5b0ecc30245758aea3aaa2d5c5a10a2515d674e80df81be39522b0c7c9102e05fa06fc0df018616845898acf0afa144c28d85510a7a32947528637039e071c37e8487114d0d0e2b0852d0685070e4d38a6712a6277a06fc0df1ca905ae1ac835d050a091206fc68d0d1e030c0b58cf701be2bac27281c281bf33dc0b58acf0d1a1a3c06186591df611942c08129025e037a25fc775147a2a0c4d98a29132a0c3c01f8b3f015212fa06fc4c50e6218dc06f81ab0a4e14a42ba81cf038e016c2438d428aeb16ac60d8739117a22447768a85147e26d451589e913a215d44cb41c39baa070c1bfc37f0b0116ae5408a3b1362289c4e689e513260bdc2bac2ab03c6201a232c547171d05ae34780c30b46169c02d8cf71baa05ac0e1416d8eea273a0b5c68f0186168c6ea85a700b61cc431b81c5039e22ec0b685ad06ba0ecc098857902d6103218fc4df0799070e39986370762073c6b8416d8b46169c02d82a11baa1e5c2fe8547076224e20b5c3f5087203d2070c26506b5030e04080c301c212b433d85a10b5605b207ac011025e161a061c0e1070205ac07080f50386030c25683f10b0e052400a813302ca38c436e84211b06119430541c3838638c407041c381ea0384256808102d62e2c21086830d4d03d674d8081863e02040e180e1095a1e4c3144081838603d45c580e1095a107c0b5831f0b0e16942d88ac1002a02042ba813302ca1d04350841b071a3bda3a0c1c301ea2e2c07084ad083e05ac18f8587002a16c42ba813300d601b42d28ac10e8221bc55c47418dba1c0c673841a8aeb03841dd831f863e070c07084ad01ea108420f801508ca1b745c5816b1b06161c2d38574863f070c07084ad01ea0c7c3c98b8b02d61a9e6c185a70d4e016a2bac13302ca182a18fcead01c212b40e180f5171605ac6c1842108ca1b7466b87310a4e161c67d8d9919ed03d607080f50b4a070c18f84ad0f2615d207ac0e1095a05ac0e180f51c820fc4204831f0f2600540408587029204cc02d85cb00da05943c88c030e820f7413183e091431cec601431f81c20e0418f486f84be1d8a3ccc92b16f91e5e2d385fd19d6016a332c9a3148e29244ed81e31ba50c7e73680f51c820fc40b58587002a03840a4813302ca070c256805b07de020418f8aa51572)) (q (ReplayFast.packedGroup 6 0x1394575860908ca061402589950656139434d8a290546196406184af0e2a120c60f821703562b145668731117a279c1828738849325cc4a189051bbe273c1c0879283a31a6c25f8a2905462a2c4ff8a3d013229e454189731286241432c8c03132a07440c4805b0492273c1c0c6cb07010926151832b07b6139406184af0e2a2af4241870283a30a8c601899513fe25cc4a1890507c62d4c1798321139e1ce44dc8381015222dc1b28aca828704b43ba809919ee39540388ac31ab6074402d86a30312050c30387070492051c2c0424999ee0a8c72a8c030aca1ae443b8da5181d04b63ba81c313fe39a404c8a79150628f44b98943120a33dc72a8071049601640968a8b06fe1a6c51489150492377c4e783810f2726542328a4e849328a454582a1049627fc7348a3d150625cc4a189051806012c4ca8381139e2fbc12443818c1e0ab40548b3f062200a445b881f0d9231b44858ba284930a8402c8c6f03921e5c1aa83c304ce07bc124437f8eea026451e8cf71caa22ac351412d80b227fc04c8a79150628f432c81d10d4628a46058915139e0ab4096825f06fe06145db860886ff356c60788ad0403372435d412d8542183c6018381132a2cfc1888581116e04b45608c1303563bd20e8c0e103a2061437986f51afd070e3ba8a3d150633dc72a8071159e070c34d82a314522454100837f09ca2bac3048efb030a121c24188ad0e2a35fc11d828d183e0d5c232836106e60f4c0258995139e085c0548b3f062206ac6b388b6840333dc3ba8e5503861a6c5148915054601c4567809914f22a0c32c837518060e043268e97159e0a8c1ba83811516265402c8a3d0c1e308c4e78b3f116e220c44b8ac5149e06ac77d820108ee088c35a4381837a1e4a0e1c7750132395403886a309ce070c3014071870201c25adc0111a0d01c603881d58eea39542eb8a4e831f37541d983de80e30e0404c81d50d4601c42c487750cb2395467b8905128625cc5418a79145228f42d1867b05462454307840104962d6c5458cb91bbe273c0c788b71bca34265278cfd8e62279a65cca291806012c4ca8a7d139e0cac0e4879705b6076c04d8d2d125d2d6e5148915054619ec541858916b6273c53e89951806097c5278c598a8e36645dbc7070d752d6e151867b0b4631bc6ef8b53048e06f460288ac83ab0e040ea4ac19106207c62c886c83ab1dd472a8cf7147a075454588ab838622aa0eac5a309ce1dd40e886f30dea35fc0c2860b0387150c52740718b1202643bf87750cb2075453981c30d462d6c56085a504960a7c5ac841b0686298c5338a651462287c4788963125a270c03889df1bca063c45b4b5b81321a8c2c48e5519ee2a0c53c8a29147a169c2d1867b054624546ea84011806012c4ca8a7d139e31bc19581c90f2e0ec41d982db040a2cae00980c494fb2cfc0548b5b116d1e5e19581c9042d070e04c87750efe075453983450cb21a6c3cb8ac10b4a2d6420d89a714c629945188b2b12c624b44e182a100e20c3c0e189df111a224412982ab117a21b427d87388f2f1a6c3ba877f03aa19644d98e5519ee28f454585a31baa22ac294855b0f2e26541d883171df122ae2738a830d3626cc32c8d990092265418b85350e7222f44488081176e2eaa0eac09903aa1a8c53e85af158216946e8829f04722f1c0de8d59115529f672a8cf7158619ec1518dd5047206f45e38d591159075634d8cb90b5e2b042d28dd116b208e420d8bc703aa356453e88aa9973395467b84e71586169c33d8ebf04721bcc37a8d7f025e0ed40c28e3302f10e7e1cc839f074e285465c89e499af27cc15689c299730e341908b668db318b424f86d8959337545644c9b897212d46d14c878582141a63dcac318df0a8c1958ddf07b52b0e2728ac298bf142c28180ab174530f611c8d59037a229a611cacf00aa0dec0e48e42828719ec30481430b01303e2ba800f0dea3b722e3c4910b8e0fd22c1c0590b422c4c6ad858305da36f20dec1bd046e099a605c1c9053e015402c832b1bbe2fbc6018ef505b6304c0624c05830a17fc6e4871498070cdc5ffc18b07c52fbe0c28b5297c7122c4a64bc7892215d436e80f4974b0dec14f82390392099a49bc4e70bae150c49b8ba50c161bd40c28816976725345ed848b1ba92e9637984dd0866302a107c1af041d2e366ea8bee96db1bd414d83b3023a0f7a564c35906ae04a45644b2b8ea23422561c0c315852c760f086ed1ac907462738ce700b606240e84ac98472016a561c48b0b4612ba54fcbdb14fb15d436e835d02de003a505c48b095d16ae2a685aa935b09746b4496183162db24a4c4e70a86180a49cc5a11a6524de27385430bae339c33d8602925314f4289491d885e00ea414ce03130614ec50d44bf8a5212fc30386030312139402d45d58172146a04cc09916f2126e666841a85d3122c6db40df8bb6160204cce6d01be020432c868f0d1a126c2ea8a01136a28ac48e86370356073c0e38db70916124402d88a5024e02d404c82e901922a5c54289e90e660acc0f1830301ae20a401f8996923b2a64500868d14561a3c04089d11caa0ab41b48637152e26d44e8830f0aea19640d588bb058a1aec40f87070dea22dc6fb87390bb614a429d8cf7122336644cb45d589361a3434780df010219642ea86370356073c0e38db70916) (ReplayFast.packedGroup 6 0x282e527877914a127ee73f8d18877f0e1c6d843078cd626a20b2c165174205946668165000a0c1c5bc868b14d10c1e0b28ccd000a1ca40b28005060e1a641df430782ca00141838697077d0c1e0b2830716f22a144e4ca650f0e283a4c8ccd90a050c1e0b28ccd02ca26445bc89c90ec60d8418349c994f628343c38a62860f272452889ef060e287c3c38a02860f183c18349c9947e28c43c38a049323091c0b2487985ee0c344bf416590f2059452749458512081249cceb51cc524de2d0854f0a2524a60e3863682cb059475b4915880228aa43cc72900090596002816510eb1ca45234165800a34640b288750009059600288790e52059473f4879800a21e4394877b140e0014394868b148a001439489ef0e562452453c60f114d245634c86970cb222ac4888a1c860f268c50389c1060e0ab42f74911934628b44ed8985080214cc43748ab8d2e1a64026833b03161574086860b1aaa05cc74c48a7934628b44c289c1055a0da418685ee914b062c2ae810d1aaa05cc1ee4897834600e243cc00510ef1de43948a4290eb1ca4527486f807e0e9c1808d2e908728c43bc8a3e902b16842a780c30a250d4e20089c882cb1684589854f06a6059428b47fd997627b23cbca510dc229223c9c6370f17098413283de8e8b293c3c58a428d430bdc4e6469f90760d2224ac4c9092917f64e2860f138d175626684c907ea01a22e3c67b0b0116c633d8da50af916ae0e586368b3f0cac7604539853a0f620b2c16505d914563a5887880a71d5402944bf861e23ba24dc9a9141a2f044f04465831218221a8c33707c107e624881f8840321bc35d409981ae00da002c00504020264666879481c30d841bc82c7055a280204cc0050132038453a877d14ed038600280990d421a7c10080e1151e1e1450a878314d60d4465540e18efa107435280e11322169459b89cb06221964061876b0b560d841bc8a3913f602a429a82ad10850d462d280c306a238021c0c5390a6a28c2141c2391ab1069e14181a704090dfe3a88c2081c30cdc02385a50316156c5b780e1199217642ed8d551c4231da1a8c4e11415091e6d987608467072402d4201800a39b20f6cbb31cdd07460f68e048267013c43a859e825b0bec5cf40818b4613843014005800a2de424d80059caa00142d8823316f23954096800503a2280454c823301322a5c2d089390d4628ac09989d1010209244cb4081855a0da42d08659062214ec39c88b7103e0204163809b0a2a075629e8a5082672a6409981d5124904ce5f78b530312168404085d502662c4a096ce55025a00140e88a990466026454b82010d36091c1a8846514a10d4650089d106d228fc515853115b5091e0028099046604b41008e5b1586302c6ef805b03122d4a100c6a309ce0804301412d800a28fc0e88a01153201ec119809914f62a143078a970cb2162412389d106d20ab409689b50d3628ac298840114fa265c5288e55054619ec601825f18b2396a123c2471ca90ae662982b90f3d091e00281d1046602642d1867b1bbe0a841a8869b1806012c1238e5a86a308cc33d82a1000a28fc04c8a7b150a183c54b86590d4626d4273835106fe062c2fe899700920c5c39c88bd112202042368423178618fa1bfc60b0403150c52841d1800a2a64119809903a239540028a9904660264100867a83a3249456781d11ab637545f188a4840324941ba8239178e08041ae43518a5214d44884233893633da100c5790262384445241d1959e356c4528241153d00160028b79093600120dec17718d5050e155874d0c1e06d417b895315822232038c28506b100160388e5504660012029c2ad0fe100160388a95013229dc4a28cf700e239540a18ac3000a06240c2805b181e097c55c8201114d001672a81431586001430485810e0e051c669805a800b01c4540809914ee395467b8143037a289c54a81d5147629345618dd513fa377c4e682ad0d521a8c15183610e8a183c49f89010cb2162433d824b04be099462c804b132602a4029886110ce21ac41b87f1159a209c27984f1158a0b1c0d882f305f200141f0821713ca20541dc8b41045a044459341bd952a07444a241439caa01c41198142823b0a6c37a811c828739540de8071152a33dc04c8a7712721a8c4a289390546300c02585a11de6356c1c085811822050a0dec071152a026453b894500e239540de82338bae29320dece55158601c451d8a950e8a33dc04c8a771502183c0e886a3144e10841518c030802012c4c9853306fe27f40de8ef30b0204441c089cd015212fc0c4818500b60d4411985838dea1aea25fc2ad06d20f8c1ef82f307320b1c64e8e5687030a8c5618c7b16a62fbc5a081890f2e016a0dec2a306fe27f460189930cb2162433d81bd048e27341b480a9055a142c430886b1116209c2e382c7114e0bcc60283e2848f19ec15181bd18f62d4c3cb8247180a00e21bfc37f1ab630f43fe437f8cf62f1c61e41d1926e2932038c07117420742124c551171d07565618b131baa377c0a38583072907463ba8e5500e216840408929149d070e24184ae8287329428d412d836a0c3c1628ac11046207445b8acd0fe2367c39c407180e20754096807180e21d82096c07101321dd472a8cf7150629e451e860f038639a44ff812d02862a2c1bf869b145212fc0e882491c5e))) (q (q (ReplayFast.packedGroup 6 0x50c4cf41c389be339c061867b0c1206240e1805a8be715842ed85d4890f091c69f85630e56229423480e317a6239c6f843538d322c9c19e804a860f091c395868b0ac6012c174870f09ca37546b88c3485d30ce430088f6854f0c1c538427d84fa1c4214ac3531102222c332423b80da03d438141ed848e34fc3248d18839b2b3c11d8231090e019a07ec2470e6a07b406a864b13821cac56182470e6a035432589c1065e03f42ed85d916f21b140258d73039a0a9c14a82e91b020f6c140827b0d750ba61e1870111fe0f6a14acddf070a0ba20f6c24703da17642ed8d0717b617cc2d1867b1be20a540c74bdb9a0e1d9475c48a58bb617646f846c58ac60cec0c5855d1aaa1a4c02645d58676062c6544441867622921ddc785140d0b3e40e8b9683db07b41dd82a78d8a293a141ca4f1d6a2a1454682cf13a107b6683824707760a9c0f685a30cf63754767867b05062f6c22041ed87760a9c6838acf1ab607b41da83b31a5225aa0f6cacf1ab607b21e3c2ab1ad90a9e1238d07078217546ad8419078e123c15386030e7618c21e3cd5b159e0f1a2eac3c10cf608e47678e4d0af21cf2220ce6f0922356c2d184210d72230c2ea84409a53123c1e34d1d9d9e38f2683c3bb0f2103d607a812f08d2084c03240f580d601b407a4cdf85361c4266cc2f912cd2ae655c8e6e99930a6465dc1f3043d31ee5418a790c1e31ea123c729048d01c6038835c99731c643878281054932ae3358952990728f453c8a290802393a63dc65f15892fa60ed81ab043513ae2398471095213aa121c2e1185e090a5dfc4fd058d0bf63fa81ba839b1a4c19981cc85eb0bd417e89988d4f09943534247948629441238b7919052aee66c8aba95bb0adc3d24481839e18ca1e0c48b1dce0f045df8add0902161c09883c6966f1a445f440f5892203d2453c6d50f81091e39a8247077615da2fbc5590d221d0a2fac0fd0bb20cbc3458c7b0e862cdc2fb85f5114e0a6c1f0828d0e2d229e38188a695872b0c5bc8dcc958703f42ec8b79065e176c5278a451be2372c14d86f5023a0f8c6ef8ac30e2132a62ae8d5498f71a5c2ac84e70e8601446a84ba38d262bfa325cccd0c952e3e3a5875115312c6e35d8a88839b07342e58a758442087413e8204848f29d412348a78d161c3a123c8a70aee091c5d148a781aa29323cbc29b0dea1c422f7c3391b55035652389ef171e333406a45498e861cac19f445f8ab2344206acc7b171e293c2ed85d90b9a3adc15d864b145a035422f868b0d321a5c52282bb114e287222fc74b06d20ab415d8ca30a9229444c28a450e56117c4ed8797074e2c6c6b6454980960ab42f582bb0c422c9c2a4874305e617ba651c55909ce23dc5bdc0491aa103562b1818b0676157464e8699009a3554087810d01aa31dc063829b076e2dea593c339164e23da5b2c69709ce2d922e2c5c5150d2e3e53a8b8e993b0cec2af852294eb2de453a4c838ef2293a463cc83118d21fe0068011001e21fa63dc0fd14992ef6209805a873b0e745de4c6b815616642824c59815614122aac0470aa929f62988a7c987b1a346d64c2389de308a5accb59115716ec3b045558aaa3b8a403c30d100d1586455856280ef01dc2b0496b802225aa472c66b11c911761d9845c963b198458e400b8a66002a612c6171c4d2cfe29d8b3e98471d246f04c21855a3b6a609c74b1cad304632e8738981f151c66f4c0b861e328a3ccc3450f3129fe15d8a7e980b01bc6d34bf587e230925f7c3371a9d1b9637281e71ba52f1e3b085a5176f1ca45db40fd81fa33343948bc689d31c6460684e8978f03f45dbcb79171d2e8e4e189bb0f0e27425c7ca070b8f29443c38a428aeb0b1c029881c864b1f9c08f40fd8e5203f20b2c5cb039a088410e8297040903f619281650c9615d419780fd0ac61d0c2ac85c71bbe168c5c745c785a60b540e780c50b8d03f607e82a88b97071c31940fd82ca0c943258575065e03f41df85cb16e312b431845758e56192c1928a75149e15d475b4aeb8eee28e22bac1650ac626e403d8a2d13de276c4e08a51130a0e9c1b480a905f20b1c40e8ab1106e31fc72b88f702222dc222fc56315d615d4318855909ce344c22f8dec96e315645b84b9f8abe365222fc8f70546117c38c4b8f927215f2575caeb17010cf62ae833c866b157419a8742970318c43198e8519510cf619e874296e324e42c34b378c6218cc74281cf038e36da575c6310c663a140e581c11b6d24e67428630922318cc3188e850af73b9c5c286be864b1ca452787290649158e2ae8c30864b24e42b1891105e62fdc2bd83251b0e0cbc19c8729148a26e452389ef0bdf183c50e89c10bde268a2bdc7290af524462b181650e8615144f7856302ca2bac395891080170c340054549914e1522488c7430a8a15742ac804b0bd618045238b8116e229444888548964f0a8c10f8221034637045fa83e28c030a8c10f82210346081414582890e2e18041f04aeb8ac605943a185450af715ec5284a0b8566345c5e045638e52282c52140fd82ca0cbc39487430b0215f42b180fd1bbe122c2518aea8ac7158c06282d51bbe122c2718aeb89061c3c38c82810e05031604a8145018903f616a80fd05da05bc1ee4adb8c1e10044c84a0b8e52282a565c66102852a7e25587188bdf0da42f74a759486) (ReplayFast.packedGroup 6 0xa8c55b8bef0dfe0604057826507c502be023803905460cdc55b8bef03e2034c02d81d7015e225c2048c2a815f0cdc057871681a7016427181d708260734237403995c600e42ad855f1ca9024e19b80470ca6087a01cc093066e011c0858b6f01ca0f34058818115c603cc01c80f901ee059406981650072024c1e68181008e0cdc08580bf0d12383c22180111ac1034e0698d5108e213ac254830700b50596049804715c62dbc0698093079a011c19b810b016200e40c080f9007610c40088d37052e29d410f82d1168203ea07bc527085e103201cc29315c6024c0238337021602c45b7838716860cdc02382a309ba087c5f78473034610b401c40f395c6024c0238b6f01e6034c26540f381260f340c08047066e042c0588b6f0bce03e448e8047066e024c1e6818101f22dbc2f380e501e603da07cc1bf03a2003a07bcae3008e0cdc049810b016202fc456872d0e6203dc34a869b1a4903de0b28d6081e7179c00b80111a6e1cb439485e5000a29d4709823281272b8c04940e5866e02ec0c38c088127024c34e869b1cd9034e34e83868127034c07b8337008e024c03680db01b206040b2897901ca005c6be40e5812603dc19b81811812011c06980d914ea05cc16883dc812703e406980f7066e011c05f80b1017603cc01b8093043a11c4216842f18ee039414b8cba806f005c0df85cb16c2003c01b84331ac1087604984051bbe016c14e82d681a703dc19b80470d12110c0698c77086a0874058872f0e5a0392069c689066e011c6c780f701a605cc0c08065181210c405d847308e212a46ef853900b5110e0fa8297043d0e1e34d8b4285df0e2472a40f781ee156c2af833716d6395216bc2d7043e0f64175820485af01bc0358297043e2d041ec421d866e011c604847308e2061c25481ef9bbe383402d4037806e03940df81ef043903e6023833701f21fa410f40f9866e0b5c0df82d506e6167c023821101f20414177852103ea195470987670e2e0f0c1f040f9866e0b5c10881bf05aa0e1c1c283730b3e2dac57f80470316060414980f9021615542a58525088607cc3994443990a1bfc26b865108de13342214651971636dc38c8e3c8a4b0cdc16b821105aa2dac57f838506e6321432884438d761c4471e40f9808e03e422181f50caa1bfc26b847288870bbc102806f05161c442758525088600540724521866e011c5cf81051812148417787328fd30cdc16a8b6b05460f541498c090ab62d0a3b3c337008e00dc44b8be507aa087a3a0c17307851c5e069818117c9130e26184cf0c151c062778a608ddf06d44b68371014602ac69543518732062c1a846a58d4a1e52370ca3f122a29ea325c64b14751b1647e87108cdb1ac41a3466590422e5a1c0c381130614b44c4465397de068c102436593c60bec4e5425d8f3e1e943de87e9044a0d9408f834a848b0974122464b944e100453b460193da14b44f945f991461bba2fac6330be7072c02d453f93d6014c4dd42a7854e288c3378a708a47197410d822103b60bcc3208afb182103ee1ef80fb07b5126e24d89f4890f29e464f89b288d329e45a38a8288bb29fc54e89cc88833b946ce897c8843072c10c43cd866e30521e0ca8b0c2229e21c1c04908dd0cf617b89e4860f0a7c0e4822085d3012c10d42a78cba199c51041c5838a18ca14aca910cda29e2123cdfb13ed08ee256842083db040c02441cd8ca61c4a0e1c72701c5050e4e282ab13c103f634c833c81c71ca404040d59c361af2040c2470e6a038c04080d50c96270419785f71585020612380e30ab207b40408523193a1a5c273832f194617646c383cd0285020612381ed01c615642f7808117ae0dcc197845d00fe17dc1f182d5135a062c062835c8103091c0f6876701c6156404083b5076603f44b585d909b6180c68e867a81fb0ecc1da855916f217dc0e185d90a7e03f20e1c3b3076a0f3426d801101fb003c0068d4081eb15642f7856316f502060f68b2301fa38f40f68247164603f407a80810bb225ac11f880b17662ae2040c24701c607b42ac8081159103f612381ed01c615642f786910ac6012407e81430bb2176c6a884e10bf237541ef835704f6096c3a041438ab21a442f780811baa18c41ab840912bd03f61e08ac881eb176c07a40e3848e1cd407e80e301aa192c4e085f51585038e12380fd03da038c5eb8373065e0b540a183b10386073402580c506ba26b434c82e8839b158c22086990099070e197814307620ed45eb86c5039e031433d85851d0a33ca0a1c373155e0f740c580c481c707b407e82471a7e0d1407183b507620ecc11d8353190637c44528a2d02861bcc0e181cc82870a545288143060e292211dc2470d1637c42ec8469039b137c2ec871705420f3c33d860881c703f41238d3f03da038c11d8353149e1cac51681cd0db61bd414a814314a10a565b982a71441050e0a182951489073607e81ed01c6073412343078dc2291a0e6c29b0e2a13946ea818f0bf217fc0e6835684770a6c123868b060e2c34143838281c703f41238d3f03da0d14071848706a61cac64188a5047637c43798dd68287050c4de4487848e1cac345856300960ba45c087030bb211a62648c0d054219ec2be40e381fa091c69f81ed060e0d4c02684870e5617cc452846901c62f4c0e18df08287288c4eb8a251442)) (q (ReplayFast.packedGroup 6 0x276c4d18a4713de2f0417a8ddd13810e4e1298b1f000e1a041298b2309360e4c34c8462893729441d389ee88c7268c17b8c7e88930f540c083e991421c521c9c25316460db4003882b11062bdc40f886304a61a5c34c8b070ec21d8c1788a2d148616241b0895d13de268c645892718d6165c2818a5106fe0bdc1f48c9286db0fac63a42538e52094a17ac82f11221ec441588830c1e078c6d481b51c56112464f425387d6291412985bf000e1a0434c89ef1382281c4ed89a3118e291a129ca2d000e1a5c50e83eb148a0e4c3b08589000e1a5c69f82f1068a0cfc14986990eb2100470b886710d62b34413892713b6257417a89c104a6268a17ac00715ee100419f86810d3219644e38a0f13560aac1b682f50dde125c459439387d6001c34c8681067e0a4c1c98c19071d0e4e4e88a7b140228644da8a85183a00ea1c7ca4513de270450389a30076291a19fc0070d021032174cacd158909f6036806b0e05098e50082ad13a1090e4f889f90eae296211dc701147d06461d38ea8800f0fac3b0876306c2054c393872b0e520ba400384ad00b60e346e8825f04ca098c4dc82330e321c4460686db04762e8428685b50a22305c5fa827d0e8613a435f82f31a32118c73b87030ee6086c03588cf067e0644410882d187e23140648242847712b411d808109ce170a174c7610ec60ba402c8497153e16e42d785bd09561c3c1c78d190e562b8c3b087290b721c9c4e48b170ec216bc60c85b9182e2b8c11986db0ee6233c2de829307d6158465a8a44871f1c3c36d87290526305c1b0858907d60e3c59183d105461d0c5288c190e521c9c523872b072627144d489f513c20bdc0f183a711922faa1c9c5290e5626e4394860f10921fc443687b3103a23343b987fd1322249c01183fd1382268c4ae89ef13b60bdc6368c8b19250e3e0a985c107250ba6394872b0e4e1d843b1815306c20fac02d838f071a374412f826504c626e438c8711181a23f42da85a50bf6139c149874305e6346460c827d05d22914523860f0e4a20c477742479372208424d824685d303f4174427d84fa08143818017129d23f638886db0e5626e4119872909d22edc2e18c170aa61d0c28c82f31a32026c60c8773119e208416389c0918b26dc4f088c513350fae345853884fb0a2c13e43c98d1a2f2a189c31311f90e2e1c585ba86272664188897b0626062c60d82f3136a1dd43be89b3135e23fc48a825909be0fac1c585bb079218221c5c38b1b2d0f2626f84cf19ce16ec3b583c90a3d0fae179831313320c444bd89b50efa26bc0c5877513660fac2dc8cef0a8e268a48ac18b07722e1c1f548ff8536387a47ec9a70efe26d246fc18b0ab6183246bc34d114615ca459c76118721d8a05ac0b500c9116e22d8e38915b031416a48ab899e179a454cad5114b12b465748a3909620f2450c6f30dea096244bc2b31a2e2faa43fca530ef22982439cabf0d7520a60bb82588f0f155c61845c18e52290c2e08729140e1e1c52845c183862c8c2e048178a9e1d9c28b8c8f016f02dc032480f8556336204fc4ef0a6622c42818971014e027c46b480b84820d723f4c61918911e6670c8a948ed3177c46f47679b762cca3a4c6330c62073c20b805a8e2f03042db85168dff1cb4442438187023b3234ec829132628ec2998a268cab0ed41ab41d1876a0962033c997060a27a2032c06500cd01a61958ba71bbe0742033c06900ce09621d0c3a11cda33dc329c6f10ca31a145e8441d9baa0ed41ef43a1952e107437886850d8a2f4445583a0883b2a5c20e8b070f2917be51d859114b9179637c86f704b1167e304860709ce15921f5c38d07b9067e3a4883b10e20d241a3856d033e0fac24c824f184d002e4c289a3143a28b40058a448ac327bc15989da88e3156c02384708abf2f243b541ff834607fa01bc42f006d15564a98ad30a410cd619b8b188407203c3d0811b045902fe19a8e3b017e080c6dd45398ec218c42568b5c893720b43f9860f093509662168df6804b0b24162813f04b20092292c03f08a9148618181e31ae913ae3a988a889b7218c63e44d78c1e2eb200dcb3f0152006a238c4e70d3611ca236c5bb0ed5110e1518b3a885b110c2168816881b2e84071403b855a376201ac0591971006634c8b0e801f156400740118a020b22007c6971a290036007800d002200d400c88170efa37da01ac0350e5a37c201ac035102e14a4008800f001a001401d88b30bca1032202c4e708d900ee6f88529001e0044006803b081900d640b8529001e0044006803510fe37c429b840d16b600ee2168e24806b14a40078011001a00ec01a847309ce1012221c7291be110c61978742885b1dfc5ad800f002200343ba88ad0f022c1c6bd440596b637dc3bf881681af12a42568608806f152c023833101b6035c01b803a87e31c8c18882c6879b1ca43958563031615842ea806d11410e1e4678772831b354403684cb0c06182c0a6818c863b15642f7430782a618dc25683f10ed2016a16bc17502190a5e2a78cd482df0d741ab816f10e50a4e70a8a2c84672df43cc89d2843b28a42008a7883e335e407841d78bb2136c30141d1863a016a0e6c9e9150a078c4b24165839e016a07cc425084e2aaa07bc2fb055619bc69e40f38c3e21b2072cc4f0f99034e218840908dd02be02383370886) (ReplayFast.packedGroup 6 0x2b84163809b19aa027447781ab186a31d204ec81f06d20ab405882c715c22bbc2f388390e96266c4bd890f135626941de83a7013a1fa428a824d032e309c3cf87f50da606ea058c2bb0162266c17c897a8387070c393877b103e0e5c24d8a2f14aa282443f84ff130e267c39589dc89ff158c345877714b5126e1cb877b103e126c5028a3315d61a2c39589d90ef228c42b1898305f2091c570449b8eee0fac277859118ea0da440f88630d1618c431983f70356140c572852905e61d0a1cbc39711f228d449a8a570936118e36386d30daa179c41c881f0e960da4156837f1a0a184c3128c27045a323440643978ef61d2c1b482ad0da2183c43682930baa0e5c5178a5b09fe118c47b854510fd13fe40f8883036a198427f82ca872f0a4c40f8369055a0aec2778a391086151447b839713422b9416582f7061a026c4ec8c0f1305179e2fb85e712dd17de394895c833318940cc45e78eea25da2e5c4150a9a14622dcc03f18ca127446c45778536062c55e83e08ab319a433b8a2b15422a12274c535132d132e33d8e5488cf19a44da44119a3226d41878a96881b346454b440993d20c0c4da43e78cf200121c7c68500090e1e1b3822c8507329c2f3857c80e71ea43e087eb0f4a0f9c039413d827a04fc078424384ca053c02d40b58f2201443948ae31b990146028838f016a0cbc2fb82a8816b070c05a824300a21cac394872705260a0a05ac38f0d2202d40e18386816b1a442e586330c62073c20984091bbe02d402d43878c660e1c318439189c2104c23a438f80a21e421c3c8bb0826102407f405180a234643948a4b064f1e0c52140518d2218d4028425b84c213a2123c1ab186902d605a846683db15dc534418d8da6229a081c185083903fe35d86bf0992124a028c05109c21c9c394825b1a7e2d642068b5d0ec21bbc68c85b50ea20a4c1c740518ab21d0c01a818d00a2180c30581ed08ea11cc1f787910b6a2d742764051831a15643a180ff00920144081860d064e1c9c01a83eb0b9a096c3948d3f0b4a16d468c8c1905262d7412387851425096e01a879081ff156407f418d8ab21d0c01a818d08ea0124081860d0b721e420c6c0570ab21d0c2568e230c06343408180ff8996156439387291aa100d634b84e7006a06342ac86970e86139c07f845f0c06040c0c184cb16ca096207fc0ff0d2e139c003872701c6172402a8cb8848f08cc123838681ff06342ac86970e86139c12d851901fe0e4212dc6970e521c9c0c685590e86139c20384111266003c07f8103052e37ac305825b00de01ac2f4425b8e1e130c24987190e06096c35f49339266344a0c6c4e70d2e156402487270e5206322bbc0070aed267e1b483c692af0e8454244c792ae01c42c08585098e09624abc12f15a10e2633484eb12ad01fe1c4807f05a525f618b853b007e2ba2254c05b1b76180c254851290f30a3450b4253830a0962085c60f08022c2c12940b190f225f418089b6813f164404f40378a9e1d0a006c42f0866011c2948037021604340588183037e2d84006495f99ce36ea474c75912be23a24cccdbb0491262633082ab036a0b14411881d11222ac44ac876f158d25e61558b29078d25b60c2870b09ca10724b5c711181a1c0a4afc7291bad253e34b84e7001e03d4499c4cd0e1d07c601f81f0923b0a846dd48e78bca239c47e49158bba177c47ec5e519be0962079c2b501e523a672987751cb523262ad8d10918f157416b43b7876e0ee412c48c59bbe0f741ed818911670a8402d429f853e2ce2437c4a10a1521263758af8902f062c19a47fd993236ea3e5c6330e92073c0e385c68f7f2b1c39089588f37153c47b8c9d009a0b5a3aac1b10bf634123a3c18b06460f8238dc68d0e1d1c0603d8a01199a3062100c761040216ea377c72913dd1a9625085028d030ac405182c88bf71c6c38f8723158116c62a88517191e02ca0f8c1f10a0909763aa825c8b2f007c2cb45558cbe21ba291c60f0a45006e29a801a83231d340c8439f800e0e7a09ac6690aa904c62ed85b081731cd4352406581720192092c12500c904ae0958064816702cc03240b181620192063c13100c9025604a80648107020c0324015802a031a009c0130269175650484ef14090a3e11f828e8b8f16dc40b41a9838e06a203fc3e300fe0f72093c12700c917162e580b505a901ee5c7807b13fd17061098df50d810f363388aa680ff09fc03f42d78e520cec0c585d505ae0f322dfc1e305ee198447445bd82321efa2cbc56f0ada04ec1f38ab487d71ca452542cf855606d43f882ce8727179432b433f87c60f6c0b48b5e8487090c5e3864c8487090c49983931515090e1218d3f07d6090c591833e87d7090c59187531412001c1f587530e8e297c69f879b0f950fae52d8753150d0e4e3a98a5e86db1a4c5b1433f800e171217ac1730a4d0bc623e8dce800f1cac0034253855a2122003c00705ea094a003c0070e522c7c516425397ee001e1298b070b2e001c340872b04a613e41f5833f0d2e0db439482f116461d844dc858914a2276c60c8393138e2b6c4de459795c6094a286c5b9071912ae1cd889684a7094c3948a0716b2171a129c72b04a50fae19f83eb0e520a4a24dca5709de28d2231c9a509de26821f5c72b163e0bd62df80070d2e1a0434c865907d61ca45038a45143a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x45c3cf8a5d0c720f9420c85a11cd505d641c809d09fe2a3c0c589b1066a0e646098111066e0a8c05681ab0eb20aec310818d02ea04dc08b8a5d1ca6070c60682190e2223ec1db8b4110f21bc46f38177128a2c4c5d4418d90720e6428a82231826027427f8a8f0e960ab4048886d0c222e2458d4175815a20e404e84ff151e062c4d88335073214541268197182624fc2f3874b055a0d140ba818d02aa02c20c6c18b13620cd41448337054624fc5a083c3181a07dc17581c3042a13540868ccf10da15441494105815a20e404e84ff151e062c4d88335073214541268197182606ac1a2809b0276021c0828a7702ea0a240c682eb0e8105d604e89b1066e02b40d584ff151e0a8c49f85e70e960ab410c81c314ba0464058c6d30161041604d818b066a0cdc151868f08c630345a0821881cb1d6404e8e550eea001447d820706d221642f3809d09fe02b401080050eea1d6472a81b50366207c15680e505e60b1c04d8839064627941de813b074e1454082804d0446021c547818b0e96041c0ba8a89149a036c2de417581362a3c49f86cd0d6209ac62b886c820b29dc0c58a8f127e1d2c27389610ab61a343488d110b9617342c4871905360a84216867b0bbe2974149856d1662126466240e5813a02b400284ff0eea2a3c3ac8e55040e06d453b818b103e0da415680e513ca0bdc163809b020a07f427389610d1a1a442bb8175085907f6103804d11f6043a072c09d015a001427f8775151e1d6472a8207036a29dc0c588ff149a333c02689610d1a1a442ef842c800b02743ac8e6d013a1d6472480ad013a03943ba8005035606d40fe426b947606d453b893f004206ac422822d14ba3484526422d8fd232c2002c09d0eea264c0728005136209ac4f282f9045909ae19086d0845b1dd404e8993103e0da41568cf917f6039400280ad0bce20e43a589e5077a0e9c28a8197049a26c4151893f03562f44221804b0436307c0aa80b10da607f63198a76816300843d487c101621fac3d2886d09ea047a072c775000a02b4010809d0bce20e43a58369055a24fc4c981c314ba03944d8868f0d0a29dc54081b703621fa4307886d0da6313c61388110d8e08b2072c09d015a070c52e86590bce207c3a58369055a06d41868a7717f633e4346867901ca289c540849f007e127424c81fd084e174437584bb10a2114a0fec09d015a070c40f82ad06d206d453b874b14ba179c1868bfb19f203940d586cd151218dc5fa81b3004224fc0d6867915021fa43d28811107208b408c879f10b61e843468a27007e127c32c85eb09fe3284623849b0a2a09a413586ed0446096410686bd030a200c404870715fa215c3b985b90b9a14a430541c387ce0e3c0fe8a7681cb24fc01081b5108a29dc33c87e91501001626f84650eea02744c9893f096201b440f8369055a1d6c0028a5d01ca045c0e186cd0da62a2453b88a10d1e339c4d8830d196e0b1c51d809b1b76347c52640e5815a00842f3885910721d2c1b482ad069230843b883ab0752065c072856e838702b412b809d127e008427f85e71852070c5448cc5114206d438a82a3136100161f380050df623a2232c77509be027440f8369055a264c2328a3b196e1512232c09d08ca02b22a2cd271361119626f81ab165e26c40da8a770c2a137c60686390542105c6dd846500b502b604e881f06d21d641568ae505960bcc04d854519a2395431a8a97015a17bc4c982f9061a27944d882a30d1e1dda2f7c09d055a0da440f8ae50596026c31a87591caa33442f789b105ee27946078a4c8d23137c4b08615899e1c3a2f7c759013a3954668818b015a0ab41b4881f15ca0b2c04d85450c6a2a5c151868f066a3034231842d051a1c42231c18b08c60cd206cc6f10d7502b604e82ad06d2207c57282cb0136151431a8a970eb2395466882f30bce20e4441834501b227941de82f705f204ec04389b113260a8c0c583e11b6a02b4231c173031b23ec6f340ad9326062c15183e114ee10b45a0828d08c6264c6348a77003e17bc27c80ad0faa06322f7ca2714ee28ec6cd8ac488c7183c540868511f90366156809d06d2207c57282cb0136151431a8a77152e24fc3ac8e5519a2007c17988630c2a26c418689930316303c47f810501b210b426f85ef0d8e2a244508ce708c5041608281090ab60132231c67b1b76297451d829308c517be0c588df0c1a182429485510bb228ec32582930bde140a30ac09d055a0da440f8ae50596026c2a28635152e1d6472a8cd105e60a8c30a8993015228ec3488777981a1b4615183b707c20614221842d00963322348c8830cb21a14540860f0c5a0fdc526853d0a31185604e8cd10a8a0a8c10382dd055a0da440f8ae50596026c31a893f078a1d6472a801f1072220c07385d506320e641db8833106a304c60687d30276021c32c869b015a18545628a268c6b1d6472a8cd105760c443ba8ea3132e303c528462585760c3c18982fb13be275440b8ee48bab0a8c3a345bd91421aea2a2c09d1bfd13fe04e87590e0a39b20ccc74b0c3e1b3c0cc449b927e240455543978d1e2f420e1c09d120224fc2f388390a2a304c11381170b79066641c8c4b0d62309c1a540b184ae1fe40cc409d9a3202743bb83ea813b1dec04e8729140d027643b81c30e4e153c40f8369055a1cac47b879b0162) (ReplayFast.packedGroup 6 0x245c13a823b005900be498853903ad00b6018802f005a20bc6c98919054a0bcc17d82ff0606244c48d890f06e62c52152c02f00621dd44b2894316b2244a016c031005a00cc3d88891168a191449886db0e2a1c3c148868f121e0c0c1064275924e151c12f8917006200b401984d309ce247c33382a50f622154448827508ae114c5a2853107ee24c44918e0b1b7618dc48985ab03560bec105890e854b245c018802f105e364c48c87751a7e250a13ac667005a00cc42a845708a614c41fb8513124509ae273871a84bf1cc4493424d8cd200c401680330e7222f43d88855112208341268b450c8a0a4449d89310db61c4438a868d123e134c22b424d806200cc33186de8477198c333865d1276247c4988775187a250a11bccf30e1e137c5fa86b8845b1dfc49641d78eea250a07ac77d1275038e07185a1052e153c273845f03ae052c07a8d0c84070ad456e4195848208e409581210912016a0bac00715c62734101822d032a05d43b1422d8ec61bc435c8ad50719080e571800714ee1d843b18539071a1a3c25388a4832b001c5138763000e2c7c51d84011502183c57189cd0e0a0de44fe8b79055a08b427787570406065415187f1136222044ad4203800e0de44fe8705071a2de41168757163e28ec2778ae3139a0ab42008a810c1e13945358d450a5626420cac13b000e0de44fe8705071a2de41168757163e28ec2778ae3139a0ab424b83611502197c200860f0d52240449f8715152e1b6c1bf87f10e4a2234440883f109218fc320862d084a06540db8c27040632841a44175871a001c2718c3d14ee05d44d8869b1a4d05d60038a97036a05d40038b1f14761c145bc822d09de0de44fe82ad06c21d4452687f1103a0b1419e838d09c6001c1bc89fd055a0d8458f8a3b196e0b2c4c9809b0a9611246284175800e2e24307861115022a243418bd102e908b652d800714b90856210899883fb137c12c41f78b6633ba0eac2a3066e31a20e5c12500b5070e337873883831a3c58641978716344209dc9770bee25bc09d85f712de25dc3c0877f032d06ce054853316ed06662da8e00832f25545838962831b19c439c41758de21aec35c87110e1e1b1413d84a31bfa0a920b9c25f0b7504ee3ba8972823f2a6474b846881bf3b7c06f41159986077c5a284b9008503960c285ff07d103561968bfe816329bc2968a3e815b08e41ae40a1865621ea048c05b1b7622e2043c6310c66105c0e081cb0b8e016a002c74b06d21d64156881f1072179c04e84ff015a06ac0108005152e251c5498087136a104472a84bf035a0b1c53d809b012202c45ce8c6d027602844cb8a3f069230842ac818b0aa2172c13a8cd5145601346318a61020e33b454280c913d21fa40e681e3074a1e9441780f91022224464a86428163024440f8369055a0014043809d152e26d425f8a7b015a06b462d87591caa13fc5498947004206ac2f3885910c61d2c05880d50f82313c4368199198903562b48411058e026c15d849f0b2a12743668499151a035451f823b1d8615b428185cd0a62258451540d5936a172c2ac8a2b009a18dc20780e5132e062c2a8810714a2026406d8deb046e228415080d50e2a12f45fa40e58a762bd45da40b1800a207c04e8a97010e26d425f8a7b09fe2a4c53083e7186e02b2048c09d19a1021e04e8091010e3342048c09d0eb23952043c4ff000a2a4c1518091013a2a5c05685e710721d2c15682bb010e0c4475189970baa0edc1cc8c0d0a2a304c1c78197049a298408d8114810f13fc0028a93015a06ac0438b1114f5021e00283690e9602b40d5809d152e13fc549881f055a0b1c2218a2b01ca021c04d82a30122179c0db81b10cde0454058899703160cdc40b8c0d04320e645a083b703b605cc4f4810905be14a421b40b1855a1d2c2f3809d015a001427f8a93012206c440f8369058e039404381b7022a06ac54b8443145619bc1518207128e039c29d804b0e72088410d88b50642076c55889e912ca033405840e5903e0da415682c7012213fc0028a93013a2a5c05685e710721d2c1a48c210732088c0cb8275049a205c4cb8cf9015228fc0728115088606241cc8817132e0a8c01081ab1456012c29d822104360c841e989e9074a294429e811f14f6099c3b3411f83b6251c3378739117a224408f872d1509047e07c8b44822b251c010838f0d1e1a1408f8a6081cb207c1638817132e02a451f8cf9128e00840728a61022a1a3c342811f94f62a143f48c88822b06ac22182a3132e2a5c515804b0a762f4436d81150c6629ea08aca970c42148c4ab88e881cb0a8c1c78c0d01c904162a68d1081cb168415181ab08862f44025821b183e176c0ea8606812313fc0028a93013a20e440f874b06d21d641568cd11caa0a8c04882c7173a04ec4cb83510691024627f80051526027466882a30eb2395454b883905760c4475189970baa0e641db8c13181a045c1c78a60800b027466880ad004206ac27f809d0bce20e4431874b0eb20ab415d8345000a1dd45478e55031603944d882a3066e0cd45ff83991c5e14546098197049a04140ba8a7703761a3c3fa87fb181a08645f78b4102ee04543e2849f023e024408d8a5d031a28ec2cd8508831b1684124411f83160cd415183370d1e08646068b4102aa1f9c49f879f045a047a08ac93f022a)) (q (ReplayFast.packedGroup 6 0x640288207009a03f401b80b51d72261419e81e3040e1ca40078293143a002c123880680a3020439480510676327459b8dcc80a300641038081006e1ca43938049129e01446e640198e5200dc5168729001e2904040872900320c744d1401980121ca44e0800901020cf4394872b0e4e293c4d1833900320db434987430ac614a4025898514ea02a40d588b1160a203a00cc3531b99002675d80370102002400c804d01fa02d40078db90e520a4c19e87271482291c50e8985149e268c2c88533060200fc33581e3034606ac10588051106218c2818c8107ee03fa101c88b15621efa0d1c0810e52003c01b82930e5630d45eb8a450ac22b6a07fccf3148903f6040872b118d00665d180810e52006447b8dcc80332e8c01b808100121ca439587270e7615740258dcd065e0a8c00c8221034608141458710816b00dc5fb4009865e0c7400480b4817f07b4061409d8da6030a043c14b0185020639482cb07d60eec68c40378e56153c04080bf185a080c01b808701fa0bba043c0370406020405f868b0a9e021c2a4403784061ca44e08729067a02fc61682d30102153c47b8007149e08dc4d1868b006e0bcc68c82ab158e20ac417809d11221bbc07f82ea846f1ca468c833d017e30b416980810a9e23dc1d386ef01fe08dc44a82eb943a268c6558a48846f1ed405f8c2d0e5228742a7808111ee0cf4395879b05a602fc345803705e61ca44c289a3007e078c3358247041503fe1018081017e1a2c0078237186a22ec07f42d38e521c9c5234203817e02042a7871706a102fe39388750102080c2a7872905d610c434b8a1d0102080c19982eb065e118c16989ad03560cf423081e30a9e10c432c80bf000e1ca45228a4f130a183c01f83010416200c44586c70c820c5452444638a9e1c5c040800f0e52377c1c281f7095206141ea851f0bd11186040820306661ca44d143338d320ccc01b42eb85960202101c081000e3464394872b04061e6c32442038e521c9c52380810a9e001c68c8729148a27044c28649067a0be43078729000e293c68c88f713461d744c4408195da3aea01ac88f1ac9003e01a8203001e1ca4393808117421e3c68c42038e52346473f87290e4e02045d08a4e806b1ca45e38a4f0e4e1ca401a82eb13f500d65e387291a3200d4324402d805a080a09dc13b0935117e09d8cc480e700b409d807285e304ec01682f088ab00b409d859688a704ec016884481f300b409d80f8833f00b409d819e813f00b409d809e889300b409d8d22804b04ec0124437805a04ec292425d827600b412e442d8276313215cc02d057104ce09d813280ef00b403b4427827600b43e843e7827600b422a43d9827600b462f43d3827600b471443c1805a04ec613407d805a04ec03e438f805a04ec62e438b805a313a1c1c02d02762aca068c02d01a10cd60168c5285af04ec62042a9805a04ec6504297827600b46144283805a1e9a13fc02d0f410986016813b1875096e01687a483db00b43cf416f805a04ec554415b805a04ec3e6414b827600b43e44145805a04ec3d5405f805a04ec02f413182761f12027c13b009d038e09d87c081bf04ec3d140c382761ef204ac13b188d01fe09d8aac806b1ca43938081006a144c28b8e1d01861d0c197833b194900d65e387290e4e02042a7873b0aa60aa401a8c910b021614230815b0e061c3a01ac7290e4e02045e380350a9e1cec2a982a9012a146c2ab873f0e562f540718ca501be04bc1b9807f04b20f8c150805b0906136425740df8e521c9c0408bc7006a153c39d85530552025428d8e8f05da056c13e870e812b33041418ca70afa1304455870e806b2f1c394872701021cac6168035055207b43458787012a1cfc06f851b1c3a105c5ea80e30c66096c02d40e3828e04a40918c0707c609fc1e140df812a2f1c01a82a90d161ca439380810a1e18c204acbc7006a0aa434587290e4e02040f687870a26145c3a18e1d065e329201ac7290e4e020414b89370a9e205470e8145191e1d9c0e28094801f1ca439380810a9e24dc175800f102a323c20b8c35010e1f2c45d80de801f1ca439380810a9e003c07e8699006e038c19988ca801f003c01a82d6801f1ca43938081126e0bac7798d130092003c6608ca711421ae207fc631082e103c06f86330a9e1ca4393827d01fe36ec3b385171a06052c19a40ff8e561c9c132826102de0d5c1d9896a81bf1ca439380ff0d760bac45080df038a04c216bc72b05ad0d463458748806b03f464e8034867b1cac39489da866b130c2f4860685df1a2c2a482d78aba013416b82ca85d7168404042cb800e34643948648854b0dcc32a427b8d8e29e451e83c1043a18b213ac51f0c05097e2ad8382849b36ec68f423b9dd627f20ebc69b08d503d607a803183ae1cd401840398a9600e2018c0310a960cb401c8e6c8303060406d8108845b026408440f581ea075e39a81d70ec639520ebc73505dd065e00b8db681eb00c4752407f87660d5c13d83d88063156c018403989ce36642bb80338bba177c12c4031831600e4196819700fd00be0c588c8805b249c016872d126900b64938729127e251c07a825f122e00b448683050efe24b401889310066243c126802f0a761a3448f4033860a00c4498868f005f00bc018c031006619745a2889510620a92016c22d04be) (ReplayFast.packedGroup 6 0x106c021872500a61f3c6c68827110222441cc84ff03be0e7c2a28661036a327c6b28c8d03b6008c7048681061a1342021c3c505ba2d3429986110d96003c3a686c909e2077c19380d1066a20d442680c30b32010c2a2839f0ee6233c4328821191a31b431583190a5e142a021c59909fe13c433081b5191a208c40e8825159a224457e8063193e2b146b28b470ee613ec0ed8043073212cc70485ed02fa13420efc611045206c42f385450cc2077c66187c31129179e114874d073e1dcc46688390bcd0e7e1cf85af0ec1179e5968346801f1d34277858b0fe6363443883a90756003c2b645e3855a163c26a40dd81ba13fa2f0c62103b2136414bcb1f0835021e3a686e70d5a021c45182968bbb19442a2429786960d1c08b829683471d343b98d8d119a13d441c834903460d1a2edc4d50a46117462145d98716038a043c74d0dce1ba435585710232045c043458f95c6106a079c5250a3a1b0c26040bf8c2e1b8c57c408f90b21d4c07984eb056e02fc04745379386135429685370b1d175e22088170015042619b83e3029e04222bac2ad0ae917562e1845c8b93168c3b045c38e62281a0cfc721033d0456330811484f71aa413d408f8e46023a0b4c68502d101ee4a0807a8ad315a42e445858ad2170a009c5690025124e2b48492839716140e5457d8afa072a2c0c5810395031e06381ca824f049c0e545798af2072a091c123039504be09781ca8b5f16bc0e545cb8bc6072a2e3c5db039517062ec81ca8b4f175c0e545a58b4e072a2d1c5a5039516862d181ca892316840e5448f891e072a245c5e10395120e24181ca866312440e540738916072a00fc01f00e50976156825c822b000c08a427b8c4209ea006c3310019023e38e808e82d30cac0b4445b88b62482048c54d0121126634785f487d719dc1f5446b862e1262193c01f064d114e185862484bf097c23544498cee25f2010c02108a502be34480ae8047008c22442ef8d060bba2dec53b176907be19581ee81a719f406945b98b162ec22d5c60108f10a5614a851a8b3f3b5426045979d4610322cacdc50a35116e5c9840c87df0fbc22d4313862615122bfc57f0395161e2c381ca8b1f26fc4a589bc800f001c64b4431800e10c222ec00708b9002e003800a806f001c01b423b800e08ea09dc0070275163600388fa887f001c21f4583800e32b2006c007001915be00387988acb001c2cf43a1800e0e822b1c00719e9158600386fe8abb001c34e4381800e0e022acc0070c950d3e003834e8837001c20d4557800e39b22a9c0071ce502e600380b88a9f001c442454b800e39222a4c00719ed151600389b08a67001c535452b800e2852292c00715110d0600383408a47001c4f2451d800e2a3a28dc0071529143e0038a2689ff001c52644e1800e2a6a26ec0070ac913660038a3a89ab001c4e644d1800e264a265c0070e65131e0038a808983001c53b44bf800e1a8a237c0070cb50d760038e54811f15b42b98161011d07e60a586d5022e030a0ecc0071ca50656270846e8253001c67040518c9a01446dc407b832a1aea028c07b00a207e406382410d76014403d81f9018e04bc09481d917c6238402d82590d4e2c920fcc05103b207e2028c07b00a2134400380510922132c2c24051800e01ec028835d0472132c2634051800e01ec25f8cf7000e37542458e550d82168c02844bf800e01ec25f848f0d6e0d7c0e88cf6897f161c003807b1c9a1704265805083b315e435c807b0982031c2bc812f03b201ec26080c70af204a426684be898315e44a6807a897f230c2568e4d00b50cfe1598d171669091619f876a834b069412244bd83a2163a244c6b9154a1224483805a89772ff402d44af855a04643f9869e88f31bbc4fe40bf88fe11e405f408581120212254c2b104b5072e0038a5d0396294c3bf8a60894f1d8c5ef838c89470dcc16c82d50656074a0cac1950d7112765c28c6285a71b2c36480c28397001c52e81cb05a5126e3fb81ba893314ec5ba4469980238020e0c2a3038110d6617802b019601fa0e5cb07086a297a0cac23f0472065412c8485180a072a0e8c3b303a11196151832b07b5118e36980de88c303145a4422196420882168c2d10a2d10e60c5855103ee377c68d4435800e29743ba8a6082d30a8c1ed8b5317a205a42f24431947613bc27543eb862e319a1ddc2a108390df618d84e509be0edc462436d8546300a042c08505c105460a8860c86a7096426f85dd0c510d4600a809885070a0c3eb433d937a02a44c0433b84b6204219cc12b06b10cce6dd851c865f174c3b94327814602ac05f432585221c4218ec1b105890c5621c8bce85e31b6c5a34205840a069c2c142ef886a137423942eb8e6a2a6c3a28b1f1bdd0b4e504878114c10b2e17b898882071c5426f84e502060962149c8bb0c0902e63ca80b91d8d060e0c18d91020d091e1808ac6846f01b4035843d002e0812110c0650a2d068e11483c082cb059472240ff818237a402d40fd949e14f453640b5837e0282040c37d00e101460638584806f08ec3f840198d9e1b34061400f8b1a0bc2005cc1b13621a844f24009864a030a003c729000e293c68c80091cfd001e00383eb0e5200241938d1880130204004800b18c216ea005c76100131ca419e800905a6006402889c105562874335872905a6))) (q (q (ReplayFast.packedGroup 6 0x12020a3c4ff08f20e9c73b852506c2054c0888147069220ec3db84ff0b4e07fc2d08e2f07922d5c2be8e850a8a00d431841ff80b6126413281fe82a7169c23c851b0a4a16042d081531bbe0e5426a8265000a223424c81ff8c6607ae01a854483bf0be426841dd87e632ca0c1c001160e00da043c037010e000209dc4ef18e21fcc30f86b10d5e0f0446b41179076233c08b4037887e152400085c908f214ac09d84d506c61174291839b047639dc00784d90a4a2d34277818303ba131c30b8431006e12bc2ba87f3112e223440e80ab1076079c0f28b97068e06ac12b86ad03be1b243138327018618fc214814a83bf2c44260419184ae064408b85d10d92052c17e41dd8306081c00784d909de11e4295813b09aa0d8c22e8523073608ec73b8525169a18ec20681dd06fe014c3f98897119a207441d8b97068e095c13986c9022d077623c852b027613541b18523073608ec73b85250b061ac463183470356199441d4183801e136427784790a5604ec26a83630a460e6c11d8e770a4a15140c181a1098e318c0d58b97103a20dc33680528343185c50541838a8a136427784790a560d8c73b85230982160c167411786920d1c08c81170d5a089c06187730ba2052a09dc00116b21522007c001001e2bb42b7400f8002003c043c129160e146a007c13b0002021c007805700b21d9a007c0870276003c00081830c6e099412183328307254426385230306134421c836d0c6e13542a2800b09fe066615581ab031631142a08dbb01361e2c1648399103a2ac4563418392a2131c2928519120e026c07f84d505560be420686370c6212640d586590a8a0b2456f8952810f021c000400f8002003c043c53d09fd003e09d8001001e021c20684170332060c26380510a1e148c2928007034206f42a2866b03c6254c44a88911062234431981dd03d6016c13381df0a223a0c26a800b05562b1c0fac39907be0f6c0c5834083bf077c0c2818b09a20c046ba84790462040c12c870704e907ae0c485b703bf0f7c303839917290776150870d1b762d2c0c4860c837b0db434782a3072e012c4b5828b0435068620b862f03420a8c1cb849912d60a345f941a18c5e06ac2638417081e148c29285450cd6078c4a988950f6a0684388896b051a0f7c1ed818903161d241a041a185220a84104805b05e617140054183882e103c33c8c6311ce06140d085b71b76144424c87490542071402683e303060d020d0c8e7030a01ac303860d037a245438582a3087607fc32b40878a4a000409d84170332146c36686cf00a2003c2918b4d06c2375423c823b0342021c38f861d0c3e1ac435783c1069620f4425875b0ae5068620b81990a36377c26a8dd508f2001446685250922103428b824318c6131c0c885cd0c06092426f8ca5160615fa043c40d082e066428d8ddf09aa375423c8005111a20ac11d83610a1e148c5a680870b9a13fc0d080c90a4e1cb421184c7169e36a426683970a89068626a85231b2630bc0ed82f300160be434782a3042a1342043c3a70d9a1b3c0d1875b010d04ee09d8000801f0004007813b95da0762007c0010a9a252c20a81290a3616d42894001881a0004260800f01720d74079c6790a71037633f86f903ea0a6432b871307de18c2021c68f16c5009e347896b0e220a341438356801f106c00084c101e6068400780430a4a131c30b800709b21d3429984ef0b9e162c6c680b906ba106c5ab82a30d1e009c26a896b08f22aec1d384d10a46037469b400f8836003c23c8525098e185c00381a109b203cc1ae80270011010e004854a801f149429980f30342136426380070a8a003c021854a801f185c3a68b4d09de173c2c587f30e4a3634007887107560ea412b824f19d215b408d847f08fa02543e1813a83430a5c2a5417d874e2eea089caa119e219e4703872f1baa318c08983b5076617940ff839308761c3a089c67918c62fe4703829306b204943a440f381e6106a01ac6590cf200d2079c35d1646178c23c40018c42076400084791646106a01ac953098d009e3a685330b9e13bc2c58d8d0fe60e6420d887106f2009c67440018c4207640008533081a173c02140018a4a18840ec80f30bc2178c01a872f0001018e2e5848b04b1010e20d80098ec61d842d7838c800318ec206874d0d961b243088b4d0a460e9c2c784d50002002411386ad1b1a1dcc27980d1066a233c46687db0ffe030c410882d10720d9c63683bd078e0bdc08981eb019e0b9a004c00109aa148c1d3874d0c222d3420d80090ee61b6c37386e90ca2151400581b500860d9c5798c8c8087037c061816f066a1fcc392883b106231cc1a64009919e2334638883911b607b41a383670185000626a8523074e1d343088b4d000208a40d8804309de002403186510835018e2918545001607740d08bea80131b6c2f2877302aa233c466882110723234004834c80870e9c3928d8d0f86106c36d81dd0bb900d6292862103b203cc2f085e3081a131c00380430b1e148c3a686110322233446d8839119e31c43db8821074e363446986cb0d922d3426a8acb0a8a018c19a832701860d9c64683bd078e0d1c313811309a2089c01a8b4703b603e428781d50bb5018e3088229036207943e140438c4207645a685250a661844365840d0bc203cc2f18007001e131c3a6858f09aa) (ReplayFast.packedGroup 6 0xbec4e8816d0efa0d920b6c00b022e0bec4e881a508ba0bcc151816d17fe06a20b6c11705f627440b681a98efe270a0b6c11705f627440d2845d0bae062c0a5816c834b045c22081df09a904de02386951add045e4f48523026e002c08b89e308ba0a8c29189b708820bcc0d289df08a6062c0a58bfe834b1dfc291419b8032065624785c10af902f63b380bd0499063e1ba83770ecd05f6601829d08d905ae3bf89de82a701cc2be414b871a0de428684e51b6a2af44148468822f045c29141378eea279a094cb0708b9045e3be8596815f2ea41a8409383aa1a6c151828b01261bdc057410185760c3c189408f83a20d6203ec0650e2e06a41178766806f096c42e403580b201542b440198b42169402d40018002003e39884fe80030004291800f006e00d4206808f022e2c1c28d812900fa00641b98137020205f40a541018b42169445981008297134409b818311ce052c273826b0e320a0412c85c1099215f20a5cb830a8a131c0f185250a1e19ac6e98893112a1f8c3da816105222c340a54137970615141b9840d0a4a196433c868d031e131c287889503c61ed409b815300ae01640be84d1007e0c0410581ab05b20314595816a82fb0dcc0c5832d01ba07441ee4161807e0c0410641538cf204dc292840d031e224c3f1868d02960a8414d805b0306062406e82588297143c5c1854506e603540a984d10aba05ec0c4803f0602016c07881cf0acd04de1b985a10b4a016c15081cf01aa3a0c0fd80c51a96040c24a87030a3e161a00cc08f000200dc01a8117160e146c094840d00fa148c29284d5055605f400c85a10b4a375402d82a10202196433c868f098e15140f181f515ad0406606871903a2040200cc52309aa00d4206808f000200dc08b8b070a3601f429286cf02521d341a2800f09b22d340b083990032052c26883c71046224444c8183031e239c263861712f213fc2d385810afa04dc67d842b0846149c2a18938831f1a3c0f54183825e171c2c0414b831603740a582590b8e060c30484e51ba9052e0c5829b031e163467740dd89be17043044019806a10342918161075e0eb41cc84d5011e000401b8117160e146c094800f0a4a2d341b0836f0032052c25880dd031616b412c8183825e0d6206ec0dd04b204ec0c2834107b9037614d83db068203740134161800200dc0478117006a2c1c28d812902fa148c26a840d00fa149400784d90eba05820bec4d50a46002c17c868f0546134460681d1102d05861558b070a361b3c0b083c709a2062c2c684ff0b4e181a0b0c40d0e9a0d145a68823103a226457e8ab10ee60b7c17085cd019204dc3f88617098e19e4473812f030a0ed40bc41378e3e13cc278857d08ee1ad4115819b0675045e0478035006e00040ec85a30ec9023e20680370002023c04bc77b0a55023e69f851a806b00dc01a851b1a7e0002035c5ad04b100d600784d909de00dc1a28523000214945a688e902521b3c2c8840d022e151404b806b00321f9c01a81370312061447384c703c6023c446892f085619ac211850f09ce1c6412f82a1177904de000806b012e14945a686cf0252003c01b84d911d2103408b80190fce01f404385250a460d142778591081a151401a8b4d098e060c0f1808f1baa22342d6892f0cd6143c13587030986150c27f4035969a19e401a84c7011e2232035c40d012e01f40948001022e151400784d90b22149436788e90eb213bc3a980370a462d3409b806b098e185c0be805b09ca05840c186590d1a00d43d6850f111a0aac15a886309aa13fc04f837309a216b401986288307139429284c70c2e151420684ef0ea62d3438c870f053609f412c84cf099a035c12f850f0cd61eb44a984ff056a22343148863013e13420b0c4e50a8a13640bd8185031613440248301014e0584346841304d61c640ca829b099a09620bec13709b213bc02c82a10ad2054c0bd818b09a20c04053816102e3139c43e416189a21364287855d03e1054e0c7841d12d6040c12c87070a3e1822035c1370252000404b88e9006e19e4473818500d60eec02d406b812e000409488e9006e19e447383b5030a01ac6318951034a035c0b8835e80fb04a400088e90a4a2d3436d80070cf2239c388870f02aa0a84272807d00b604dc00c411789fe1cb408b413b8d1e0a8c0c28b0d0839045e09488e90d1e00dc00080970546110c586896b1baa16b40de81890be5025e3ac8548806f14940c1851b0d9a1b3c11d84791cee003c26c8523169a10341d380370b2204ec3ae8116806f00dc043c72d09fd00de04b84790a4610341d385250306146c36686cf03b2021c01b823b1cee003c26c80010bd6131c003861711aa36343f887cf0e4a1d743ad888d10c220fc1de834702c21acc1148227084e12dc3238bab03c615142218b570a1e13540a983f9089a0c9c28241538a120fb419341479bbe139431440978002003c26c84ff0b4e1c7c23c8523081a0e9c0c1851b03b2021c01b823b1cee14945a681470e5a131c00381ff0afa160423b811102fa025c09b8019066a08a41a6889b0d69025e23c809702a505f627284a50c5218c426886590d1e1514180817c82a70e9c292805b03ba126429385450a8e054c12384d083ff0e9c2d085a500b61264150854502a62b1c12382f317fe13420a9c82b105e001444884d5006a)) (q (ReplayFast.packedGroup 6 0x97a085c2a3001a1d8c1c68a9f0ec100260878201001a042c0044201801a0c841bc83b116cd042e3a7816b01260884175872f001a2b8c1008245088a1dfc0858a30848b1d3c0b58093021e0884175872f001a2b8c1008321054609146068d27076e0f6c1c684e30216286a122c69b0efe287a11cc77f14c908b63bf8a4282d7043c006814382ea0002049c10f0456024c34785388127003458f809281c300341b0838d058a125c0d885d881270884396810f001a03840a18a73012605ac537840d14f628ac51f86e106860a9c3988a8d13a22424206800d001627a439c82ab116e220c43186cb158a1b240d883d90b1216643b282d31cee0cd4436416b844205ac1168221001a043c070809302d61cb4398823882170a9c0854239801a03dc004416b82860002049c7310125050e110872d021e00340ba814306860a9c0f5816b14de29ec5158a3f0b72218c45b81a98e72061e398800a82d7043c396822103d6050c0068175045a1cc407b410b8efe298c27789c314ca287c66b89f30c1e042c69e87cf05860ba207bc74f0efe298c4e18a65143e277c30780f681c3043c0708143801a0a8c34d84a681c31cb40068143081a27445158a3f0dc2265c5428b3f14fa0c4405488b70b1203820a1c1eb02d6088439680010e62050a0b5c00d00121cb4087800d02ea08841518143064209141bc822d035213bc3a782a7070208e40c3877f13e6287c56c810a828708b4153838100161ce445b88630e9e13bc139886d028605ac4e185b9137909ce2fe82390c1e061a070c81f01c109960c283b907c1097e3bf8a6282d71d3c005816b09de0aac07b833d0051093e0068379048707441ef42418ca600320c3ca631466061c4c5423994ca28d44c681878b161e720b9c52d02e5043e11080b881770cb40c380bb021d08ce1888ce283eb07d42478e4c846306c45c8422f8afa16042628ed0845b1dfc518422b95c600320a0c15905ae332a070c0e10ed504ce0a08132844b13bc5164221960e0032100cb1f001907ae004800d801a106a0e1c9d90a5a277a0d0ca370a5a299a08ccdc308590036006800f001a04644954191903e2efc4364173836a1d4c27786110e720f3445b82af0562220c43186cb0c5a00ec0114119801a1e042e1403b89de164c62c400d887e0034206834f007604643b081730b4504662918b5909aa0aac00586a903d6136429584c10322131c3078d3f08f208841b185c909de1fcc39284ab067e25e4257883b104e079c2a9834715ca046c0678ce510261f7a01dc001001b07ac115811916b2002c11885c902e6068450c8a3f13d22a144e88a7b09de0aac3078d3f14021d5c01d886d136a22dc006417396b234fc3b1876102e62f2411785ba834310fc11582310b921d3c08c8b59001607ac3c08a05141a275450789bb09de183c15580f710da280c41584e71a7e08cc563899d0d360a7c19485bb006625220c8c6f1040105ce3b081730ec5046611581eb1a7e08cc73b82310b92064450c8a3f13d22a345008a8505fe13bc15981a10c2e13ac3f88725136a225c19f88b7103a20fc0f2800d0c422d644e88363173204641848575068e32f4112849b0fb500360f58a3f087e29ec0e18c11145614a429a84e70d36265c2388047085e003423a841f09da157a0c8c239045a08c42e48d3f1cee08cc0f5878111c6281450889eb141e13bc5ac8763056604d430b84eb0a7e26ec1b08725112e233440e84af058a067441f81e7032108e63c089d484631cb411541c38a62070a117c26510e61afc1838492845b2d64005422b94a21e0450342299106218c4368c871589089e2e3825884431d44380421989de100c13b421784820ce20f5caed0835017e0ad805f0bf207aa10ac2af09510826262852682331d5c08c839c83ff0ab41c583c110220e1c07141fb88460bc200ac015025e22820fcc30b0ba907c61c5815a83b3088402d41a5831615440fb41818762062c3a3855119da07dc15086fd115d054602d88dd05aa13740a8416d8b4200646ef82a101ca0f8a094c21704321a6c02541179bb60192063c07b155d00560be8941018d002e0b684ff03e2002c22e81290546045c0b681a505e6165c0ec817500a2146c39684c703f6062c58a88170a8e0d8400a859f01661c5427284df1baa01742d3860719a6006202ec50f0cbe183c26a8479000a2234424882b07320aac5a680e7030207fc41d883d0fe6212c36984ef09b207e402e86ed03bd07e627a80e703f208240aa85d304b20a1435e8477198215c42c48c44841301fc0ad8d930fba033a0fcc11903f107fe26a8479000a2234424882b169a154c28a81190446077c35e86ed0926056c1f287dd00fe033c6c9418189ee046c5a840b38a8e205c58a82a311421bcc43c85df076a060429386291c5e090c11b8707043100562a3881703161cb4151868f072e02cc3cb8c0d114221e401981810a4e042400a843c83f705b422e812903b205d41ae417d86621ae2059c68f0165052e0c5817d0296205a0f8c00b08ba04a404981a4825305b42ab81f1025214ca0fac2391c9a07442bc873c83e3165c0b687830a3907ae5f081df0c32096a0efcbe10c8218fc0f380f883bb2f8407c864483b305b4000419b891e39340cd40b39c0e2d8c059822c83ab1ae46d0807300b506f60d489d08127024c5f8416d822e) (ReplayFast.packedGroup 6 0x11c27f84f109e6197c398852300a202a405586d50da6037c19387db0eaa0794415896505be058c067404780a2197c307804715b604f43f8817310a622342cd88810daa028c4248ac50362013a099c65f0c1e13640a681330819053639182bd057e2c22099c0090cbe183c26c8723008e223442488530556148c15684790a361c1409983711612151400081ab0ef614ac1d88817038504ce00482b1055e1c8c32f860f09b2146c5a685eb01560b045d7859b0daa013a022c029008a003e007800a8187002406184c6808b002401481a1098e130426c80450187198403cc54508861522022c009098e1354260851b09fe01e42a480c30daa0112061c0090a86139c28d813d09de169c4a4860b0032000415080e4808b0024028854309ce111428d8b4d008a04ca04ec3350139011627784f309e2169c4b0860b09a205ec36980a901be038c3dd884d04b61d543f0888d01e2045402240798012130426a84ff098e183c28d872305560abc15885230a92023426880a900f2030c36a802281870dbc2ce80c30a0901062c48591008101e603c8506827b0dbc2ce80ab19fd04ce028860f0fe2218440e813d02661d7418e413d8146322c3af82c68267014430780230eb62642061c86b104e25d203cc867159a110c31681b50a89013e02780c310be07b403c83fb084a1142014c029147e00240a64029801200a40a540418b4e2522014c12f034200a41538175008202c4307877514561b842988133116e061c60841338a62220c43180470da62b1427886d50eb606c4193850a808300241538a29043a14c42a481a900122a0c3078531120a17ac45b88bd1106207c023885518f613bc27984f1036a06c40db85a703da1ee40998995008218a42698458826700242778905015229f41f884a10265011e0288228805304bc0d0802902ea07cc09e865d0ce2011c542413d801201440d0812f005205d40f984e70eea2a14307854912c200e404685a700660cdc4f484ef053604f44da40478ab6139c4d5869b008e11c423a842f09da1dec0178a0e83e7002402884e715061974307854912c200e404685a700660cdc4f384ef053626cc09ec2ab17861eb2058c775150900a6222812f034205d4398800b016200a46e3865d150a1dec2218a0e8053014422280b10eea2424542899713d2183c29a80a90556304401488b709e613c42fd881f0eaa096c0db86d317f6038a058c00900a224144ca8a8313ce14d4054865d0c1e379415588b7117e02c45608863103e1d5446d87e309e20fc419a81b5036e096c3dc8045027a038c1c1886e83d7150c27389490c1a047401941c385460c841328129114207cc0fe871483431cb40d041bd801215ba0d0c4ff031b1cb40bace89021d05ce0288cda82d70ddc121414d8eea28f20a5ca790eea29ea0a1c775021d04be00489cf02331dd44e8410f8012293a085c0090a9103de09781831a1e0062028c00900a100362b0800d146e14d44c7400d801a14d44cb897f026a2632006ca3f13b204d451a4009801a2c1c00440f389be0eda05cc0e507bd02c629a80a90051024e0e88259030a0f72046c323007100461d283a307a601dc107827e801300345718009001a00440ba80b880230004004c00d163e043c008809303d6042c046800901e613840e18537034216ac39680b101ee269c09a8a6481e704640a18119021e0044085809303d6002407980f68233043c008810b012602344dc81eb001600244d38a3114ce13bc0a54011801a2c7c0f5801114a21dfc52180118e5a004408c877f01610466046800b021e00440a686a90012371c38287590e7222dc4418863103e23d40b58a7b13d2274451f82ab0076086408c416b8efe00420a6c0091b8e1dfc53d8a8d13a226d40b98a3e802300443968a64802328c427789c3011a277c1558a630012269c0da86711a1623c4005800d078a1d6430787f10022220440e83450c5a100c012408d845602340a6810b000105363988a430286003458f80b9011a1cc40798a430216024c0f5800901ed052e1c480f314c9050e3bf89d08217003400487630ec222a41c640f782021dfc54689b504c628fc54280b109de0e22070c6170cd20e2439c84f709ea22f445a889115fa330c31f8c25017e09fc07c82a9065d024e591800c811b0034591800d163e024c046800903d606f4008c101002229ec53789b51402098c51f80b10eae162c277862303190046080874f0efe298c4d389f319ae28c40da84ef01c21cb4532860f0fe2220440e8011193d038615681010efe1d4453189a7146219c40da818d116e218c40f85fb1a0a21b41648c5b18da1a0430980230d4a0c9a049c08d001a2c7c0f58b23044a0bac004822d14f629bc4e88411147e26d450082630b1606343ab8622811b00340a180b88013003408780090d1e042a004c00901262942004c14d1a7e0024087814d001a110c0a58b590016024c2b180f702d639dc4dc88eb148a276c52489ef18f2270450e89850cde1ce445b88b5103e21b455886cb173a30bc015808d044a0384578408d811a20e40068b1f145a1b243aa84f104b9052e0a5800c829b05ac049822c81ef05ac07b8221021e090411c40f7801a2c1c006810f163e0904571800902d60a8c04982eb03d608941008bdd0eca03dc34d8bdf181a16140a6824e84031d3c00589b909ae)))) (q (q (q (ReplayFast.packedGroup 6 0x1cc41b6818b034a205c03f89e913720d841cc8a01025a0b7c06481e51bce042404d805b058e092c40e88370fe21b4c27a81fe809f242432e881f000a280403f899714a214f42218a2b167e1b4c29d88bd116a215404286d5009d02164cb8bfb014a0aac0d581c313d1013e028860f0e0a17ac07180851a0a21b41588215009e0fec212847b0f8d02163918084823f1dd4001411d8e2a040c2728b8c8163000c0c680b0810b08c41c5407f86da06946ea402591d2000e004801f031a003c4e78a831532155c2a48025021e14f42218a290006223444a8891103e20c445e8b3f132a1cc41b6881713ce0d841cc82ab025a0b1c064809b1bcd000e004800f031a043c0b58a830cba000c3768d6503ce33f2001c009001e043c2218a29031a2a0c32e860f10921aa43be89cf040e047441c8085119e20b43d7807f167e35944ca80030e620db40d2881713ce0d846ea8399025a27fc0af83bc823b0024028853d0c1e241441588b7167e2654398836d034a205c4f383611baa0e64155812d13fe0b7c06481e51bce026c163881d106e04743f8408580120144007810f088628a40c68a830cba183c42486a90efa273c482881f1072021403f883111822cfc4ca873106da06944f383611baa0aac16289ff10da06c408ec2610779021632e82071aca0474001407f8012207c007810f088628a40c68a830cba183c424853d0d521df44e782070ede02145a280030e62279c155802b025a2654064836d17da379a001c05102b601fc40080030fd20aac0f44085801218f4398864f13cd01fe0048051103e220c307865d120a05140ad889f042a21b46e1838b03621b62012c0090a92155c0c68a83139e007c0078025111a224445e88d1149e01fc00484910b4e34cc1248163145101fe004805110722a6474b8a830c1e110c5148b3f132a1cc41b681a5102e279c1b08dd507320aac4ff8773069215ac436402580122a2c0c68a991d2e15242ab8a830c1e19744e78905003e003c08f8d65021e05ac042813d00fe233c46687af004a1b2c2e9844314522cfc4ca873106da069440b86c913ce0d846ea83990556068c4ff413d80121b9467e407f8cba0474042813f105622dc03f40858012197409e407f801219746b2860f120a056c2218a29167e10944ca873106da069440b89e706c237541cc8be100fe27fc1c580850ae905ae29e84910b4e09246998731045d04fe0048d65023a009409ec0bf088628a208ec0510012174c3b983af19f9009600480510d96207c307890502b605bc2218a29084a0854436838b12160674364813f01bd007e004818d001e371c012813d023a155c2a48775150a26d4307801f100a223445b8c1114a204140a7804d14562cfc4cb8ccf13d2116c22585be820b1b6c4ac873113d1007e00480510eea26d40da8a850a92155c441881f10b2001436a8c9f14021d6c3ae86d3020a0b145dc872305560abc15889e9003e115405285cd132e25840268180820b12440828183029b12fc01ec8a10e1e1c4426f803c823b046401241058922060c69981050b82047412c413d91d20096004818d001e273c54189b3047a2a6430785570a921e043be813d029a27fc0878025111a22dc6088173145205ac4f38e4f088e36a20b9c1eb1b7616cc150814f01ca10744504025801226cc54189051106207c64f849f0049053600486a91366053441585211a1105ae004804d1452333c0b1cb3f1329053e273895f03d5053600489051106207c64f8c5b15ca127c1b3842c827b002454c8781047a06344e78dc7021e04f444687311d6504f6004813d021e2a2c482881f0d92009601282ab19f904f60048a8b15322a0c4d981351a1104ce398810e819f206c0bf40c38eea1cb452840af80121cb452740ab86720962051cb6d00650116341804509ce1ff204ec18902d50116341854d005e3b4c02485e505de2f3401ec29b04b100a60048556801f00242ab8009001e0d7200ec00906b9003e014800f0012011401484c1034200742ac854900a2136427f84c70aba14a430784d500f200f42a2881706da0e641b081911056027404d8be7029e0b1c057881d0fe213bc2d382090b0d02766f38c0f01920b8429140798556011e3988522803b068401484c1098e007433080418a8a110c085401d8012014400e84e7005210340d080450a521304263860f09b2135428d804107ee13ec280886d0fe2223440e877b059214ac0da8545167a07ec0eb4041801200740d080450052130426384d909aa01e401ec0510c1e06d464f8b01110213f43f8401d80520684260804501861354206803d00120abc1588b4d09b20ff40f687b9042a206c28082ab0a46111428d87050daa18ac011836f059a208c3d8877b0a56110c2a2826d003a039c398854e807b135426c84c70c1e00f4391840d008206f401784430b12151428481b5110d010600482ab0a461c8c26c851b0a9e01042848867159a18b43bd80cf0a5500f600482ab0a461034294851b169a1c1404d80ab01520b04268862d11121ed43bd86d50da6152406f844319da20642a2803d04d9011601484c10342131c26c84d5008a143c2ac8133001e0024263865f0c1e146c5a685eb0e0a103402380a3027a06c40a681b7013905361b7859d10d104f662a8ac4819f00040d581b503861512051c0090e0a17ac5a6851b081a) (ReplayFast.packedGroup 6 0x3a24013c01d0006252c00f8043150a27445008a3f09de042c08f8369129628fc346803d151a185c2ba80a9132e009c4b04043803a000c0178589003e1dd40af80710216252c0a284ef055a04f434684e7007a060430b84eb00a6223443080430e6e19a40f68505010a0fdc05481370295010e0c0813d0f3a2eac0a58423011a11c40de402f82ea042c097801d005e007c0018097150a047c4848a0104c628ac00283690cce20ac44688b70e722cfc0438529132e28fc6478b690e62069468f849304b227a402185b1013601ac13489b503262a3456386170aea02fc1d281f0812f0f14017801f003a17ac0018775031a04f403880b1055a199c04b814509de021c29881a9116e22d445f861710c6207c55887e3030200ec01e868f009a0214290817b199e052c054801b007e11ac1ff81410465025e09e80b10cce0ab40c6853d1a3e144c6478b690136105c249825900d60a6c0eb8181012e012c0a58b3f0a7622dc45e8035103e224404282c9125e1a3c5f44097827a1cc4021817b026a0212035cee704b100be085806b003a000c4a5801f005e04bc2a78143023e28044cb8d01147d022e3ba807080d70074001810b0083150c2738603004f00cc14d8170803f0074001801f0082058c2068027008e025a013c0410006007c08580270001011e02383b501ed011e33c85e5008e062403540478cf21794023806b8e1e1c4427288b2808f16941bb80dd00d501160e08dd506d901060208a510e5a007a020c01f0e5a050a013c67901b21e5c24e401f8216007c023801d0082000200fc047008a0074001801f13a2042c5428041004e26d4528866900822a34484811f147e17ac3828051011628ac2ae8997010e02a401f88b7117a22fc40f885511221f8c6058c25017e06cc076815907ce05bc0ad842501a2085446a401f8156042c00f87750279007e00f81428083066c0e880411142060c2d081f50031007e023801d0006014400f808b004e1dd40a5808501622cfc3348095917a224439881bc8117169c0c586290a8e181c27284df003237540e88cea803f169c00a801f115e16842c04047808a00740018047150a2744500810b147e103408f8005116e021c515805114a1021e33385310e71011e022801d010e042c27f800109b2169c00184d508f202542878163000a223441587e106d20ab42638b4d0c421c1435480b9008e02cc26880a9058e207441288370f66070c28a81110446160435d858900321b6c67f850b04961c7c27883ff08be1b5c09c889d01e203ac3ec81e9089e2f8404540b38006131c39880b30a45011e1d380468173000c0b184d5000a20ac15684c70aba1cc429183a701672b1c2a2868f17a20cdc0594095812a0002043c0870285025634684e7007a05c40c285c7054200643044087821602ac001801d00a2021c0228775031a04f40a280b100e2075c0c086170cce14c41568739116e22f445a88bf103e0dfc4488afd0fc613c427986411092076c05c804d010a06f404a8ccf0756052c0bf815d036502e602885a70d1e0a8c05c818b0a8e0cdc3038421003102e6025814b12d2086a055c77502bd021e001801d00a201143ba813d028a02c403886670a621ce445a8ab1010e0214047c5210e6205ea043c68f122101462d3894902e20a8400c40458056042a021c0430b6100ae00e816b09fe00740b5810f003a05ac7444027854607046ea8026803f005401583771baa075403986f5003d00ae022802b0536018a022c0150056202c2458063040a074437a828e8083005410986bb0d7207540be823f091e0ddc055402b802a161c247808e800700ac001801d0982058c0078041021601143298050808b151402286730a1d01060158003003a1304263865f0cc20104287402b8056042a02ecda1097500ae001808700060004001840d0052007426a800f005613fc29e805d08f205cc25f803d030a177c1da80b90c0d01762a284c1098e183c0b183690596011a015c00309fe00a4151801d001e14f4015804f03a20474450896d01721da2027c06f0de6040a015c003001e007401484430a1e131c20680e109aa13040b18b4d08f20da43988523005613440d28337102e02cc6da805c805700144158d7503ce183c4468849055a00ac21a816f09ea067440e8bfb009d0386007801d01c2000c27f421987620d5a05ccdbb05420dd405c40e18e5a05aa028c6c70a4900d602880e08013002401a405d80a20172059c0090165083e004856881fb002407e4209801209ea103c0510fd10806028889683ff014456d41fd8012121a0fdc00918f507ce004829483db01444c841e980a20ae20ebc0091d2d070e0288552837b002475941b780a20e3a0dac0090a9506c600485948353014469e41a380a2236a0d0c05119d1067602887f083230144436418d801224120c0c009151505fe028877282f700244f341638012146a0afc009139d052e0048994828b002451e413f80122a4209ec009150504b60048a6c823f002454c40b1801228a2052c00914f1021600489b280e300244ff404f8daa118a001c00902960024001835c804b00541ac807103a2018c2478586803f018c2c340038012155c0048549031a003c08f800302d62942001c051023e274448480b10c1e0094354801f0546000c007804f105622dc608852914a2110c5158b3f132e)) (q (ReplayFast.packedGroup 6 0xcc017823705e9008600181c9037e36ec0ec401f80060a8c21c832b0a7a31bc2328b5509ca16cc168818516d21c5460f81288037042c0b58028801f0aec001400b846a0d6a001c003005100160c1819504b1000e00d84ff025e00740018311020207e4005899700060c4408081f9000a002e15180030016205c0c583b7181a137c347800f0aa2130c38a401b830e000a002c7750295000e00184ff02ea000e396810b003613fc00e801b098e103426a8163000a007c2f580030e0a009c287802109b2164402084d10aba02a4458886110ce21ac44588470f6221543f280010dba010c0198155030a04ec1da808d0c121514004866b007e03b40648179022204840d08c2300b6174423b80d70076253421183f50255010e42384ef169a058c01e808b11421a3c258805d128201ec35c854506ee2d2423b848d0366148c611808302ae0aac0db404180f2010421885250dba0d4c1da806e8083223441580270a1e01e439880450a461514563866b12a60e64292806f0dba0d4a010c003003a001400d80530042000200dc01b0215008629e88a1004225041268767091202da010c8a11b41006e00d802114a100ee21b803f03c209c432240218036274408f8a85000a007c00e8003004e28ac3338021076a014c0378a3f132e164469c402180362a14001801d003e00140138a2b0cce274408f8041147e164427780870a621e7445b899710c6207c398818b008a0d4c01d89711916140c4f489b50b5a0fe4155836100420b12020ca851456199c4e8853d008601540c789b51b7601ac1508a8d00da185c4cb807f167e17fc45e8ce71122041200dc0ab028601041e28005003e00742f580030c42012c0aa813b076a014c03787750296063409e80b1010a051459f80a90cce13bc45b88bf0f3a006c40f87e30b260fe46058075036502361da818509ca25b46ea807b07ba22bc1a0406f8bbe06142a380db0c52181c0bc84e50292083a029c5df030a14f40fb8607123a1072025c041078a001400f801d0bd6000c3108775031a04f4058866700a6051427780870a6222dc45e88bf10c6207c44887e3007601bc025814b0152006c1fc808f010a06cc01f8c0b0466056403ac075011a08543f7408f8d1e0a8c01e818109d624bc15581db02f60c8410f406f8e6201141a981bd00de022a029c13d0162199c2f580fd0086063c02a80531b760a84036814b012a2cfa045c8a104b2074414d811c80ff0f8c1ef83b1068101b60c58bff0b5a0f7c12c8033063d015629e818f16d2145c12c81d1053603ec1ed87310681014e29e80a3007a01ac45086dd0c061c3408140438a7a063c347807f00862da428b81d1194a0d62020c01d000a007c0018775021e009e017868d0082009c0298049007200d46ea83d1153d014e020854312961a342738473072210cc10782590536027201ac961031616b401940278082150c4a581c105462cf4107818909860272002c10b006a11e426a8027003e0074001805309fe06140b1800510560ab4263840d0bbe015404785470c52036c04b860709ca0a8c084820e80ab177c0c284c7081a14f439881f70c0e148c2db8c3309321512029c02f09fd00d6085802700da00740018035150a047c4e88a01000a22dc0298a2b0cce021c59f8739147e265c29481a514a2177c06d8731017a149c4f48055087a2d3c24c8aa3033226d2029c02f14a100d601a80aa805f0614273802e806b009c00e8185078a0554036801f0bd6000c310808b055a00d43ba818d027a051427780530162199c04385310352043c45b861b0c2e177c4318181007602340a5854701b6181c2938009098a065c21e408d810e22fc3f188b7103e02a400d8967058e0ffc12a80df02621fb43fd8075036606ea029c775030a139c017810e806b061403685eb09f2252c3ba813d021e03f42ef81f70e62181c0bd85b71b760a8424c8085006a04d41b0818102ce149c262843d0af62a8a01ac0b1021e0134042808d0a42052c41888c1167d00be2ef85430c15009e01384790216000c00e801f09aa00d40b1800510560ab4263840d00a613fc04780970d1e00ba04bc545009a30cc6678522811f13640b184d10aba3402029c4ff003a000c00f8053000201ae6dd88a119ce137c770825880a714f42898c8f16d2105c249806b000100d6346810b005f00f40004027803e000c0178589004e014c0af813d00e202c415686670216043c01a814509de021c29881a9116e186430d861710c6207c0c085030a0a22841ff8397064e316c04240358006007400f802f004e014c08f815f021636ec1508071055a02c409e818d00861a3c0268085011e0d8404b814b167e14ec45a8ab10a4205ec04c81d7006a060204cc2a11142039467380f307bd025e0c58ccf07be05ec1e183550c5e0662047c68f010a13e4038811f011a052c59f88b51562023a046c2ad031a039c667817b0a4220ac40f8839040e2b9416383bd035a046c1418cdc808714f46dd82a1007a1c643888c0d12d6010c2ff8c1f051a012c39883e10f16086c1a040538232009c017801d00061dd45428a0104c628ac0028667105622dc3c68739167e021c50c8529132e28fc0c58a511b760a84021868f009a26d45e281cd13d203245638107073214443c940439b7618c40e28e070e32303404c85f1169e149a013c027021e) (ReplayFast.packedGroup 6 0x82034c0130efe04b200dc013023e06d400d810e8047004c057810b0026047c0068023036a039c087402380d202d426540138eea2494006810b011e00740148775002601cc37883a11b42019c002894103a6008c2b08a3f0e7222dc43188b101360272044c073001a2d2410c80b3018a26b404c4053801a023c06f40239b42031c4a081d101c202ac02e4013804623a2005c0cb0122014c04784050a3210bc219806503a2004c005404180e60102011c0291d12008c085404189d228fa011c0ed01ae01cc00680250eea28fc4da8a7b12122a144cb806709de183c29a8739116e22f44318d890322224436a86d31162100405380890046010407140ed8216003406b8775003a039c52840cf811e033c1da821681cf014c0b9814c81af042c474808b001a023c05d8029003a02fe151804f012502ee1d9823f01ad02d6006808b0142023c03983b1169223b4481821107b501a600680bf011e022c05a806901c2039c205831503a20392001c0bb000503ae0a8800281d305b400140c7818e000a073c11700050396232800281c3128c00140df82d2000a06ec37d0005036621c8002816b02d400140d79a76000a06acd4d000503462e280028143028400140cf854a000a032c0650005032e38b800280d301a400140c1877e000a05fcba5000502f66ef800281732e9c00140b79706000a059c31b000502ae060800281532abc001409d85b2000a04cc2db0005025e16a8002812b0dec001408f86e6000a046c1c70005022e195800281030cb4001407d8b52000a002c01900060054002407380fa042a002c1cb000a01cc04040878b4e15f2041c025099501f60148003001a0cb41b9807d003a062c2d683dd076a0d4c087407d800600341968373003a062c2d683dd076a0d4c744402580060dcc012400d801a00a2021c17b060a052a006c10b001a010c03e814b060a04cc0bd407d80860034179807d02f60c0c042801d00f6043a03ec0430265015e001807f00ae0a6c150807d0032016c2b2806107aa096424188ad0afd01fe001837d031623fc03e86090b4200646ef82a101a901f62e0822680873a2400680430e621dd42044067936a0c5c4cb4043803a0034179804300f61dd4033401f800601ec151853d0e2e008400f81291b6a2d040c281f700d101ee0018817162a01ec0bb83c31bbe13942bb407b8006051c58a404380062d5c1518043003901b63468bd8801b01b4006810e80f313bc3ad8b9a801b1cb400640759c1e000a038c0030b0215f4062812300e607ba037c481000501b6061800c80c306142e3856480632bfc001400f96ae000a006c10b0052000c006811f00e204f40078b57010a01840a2801d006205ec2908135106206044608087016200f40874061801a003c00e805f8022043a018c133001b00a400180610eea2804542800f16ae01b451f859100be007452889b513d2078c51f84ef001a28ac02680870a6222dc45a88631562140c6bb83f70c6e03240d5806b0892265a006c00313d20acc51f84ef006200f4546800d071101b63ba800f14a2018e008801c80c300a4001877514022a140078b5700be27a40308a3f003a29444da81e3056619a43828909078a0144515804d010e14c445e88b50f6221544488ab1158e35dc1d183a5019201ac4cb8063089101ae001818b065a151c086406387d6032c01f825100ee077425c84b508ad018600e80110995017e3ba892a80af000c18d80570312169446280dd076d0166001803d00b6073c6f484191a963a0a01ec68d005e00f201dc5810662049a019c003038e018457380c50b01005e001805900e63b9c6db8063002e24a45bf857c8023000c29e87170ece01640b28385039e0a845518267034e3a0c03e80ff006614445b482530c0d003e007810f1d12003e0088731003a042c014803b027a01c40528145001e01560018c11010e14d405880f50295003e007817b0566029409e860f028a047c0c688b7116a220c0c88ab11aea14840f28085066a1fd422180b103f6095c0dc403b82161cc40088775150a28fc5008a7b13d2183c1598055116e00ec277819080ab000c60880870a6a28ac07a89968077003c3ba8a010e6227a41598a7b150a19743078909002228fc014810b003a22dc45a888303222ac402a8beb03ca0cd43fa803b14562b1436a81b880ab22f4448885514f62a143078a3f116e068c32e89090e0a0e941d1803b1456077c3638c9b00bd00de0d788e5006e23ca025c0030b4e062c196854702da181a01dc0030b4e23a42a184e7005e07ac305803b07ae05b2022c2a30087000c1be831b04ca00ee1f488e88023000c00e803b1b8e004409e8071023e0294042860f0e6205ec29081350efa20bc4188181027e042c44888c108722564608814b0db614ec0a780b08023000c01d8dc7003a14f438b810b00521e343ba8789003610e45428909140229ec4da89970e6227a41598011182216f451580910496010c0f1860f111a22540c887b510620b8c074820d041606bc1c58ac704de033a021c9e9150a29ec30789b512b21b6c0a78924802327a41598a8514f6183c4da8909116e22f445a820703221ec44488ab10daa13dc22d8959158e09e425c83a5002205bc0ad803f04fe010642781148077000c00e853d0e2e0084398810b00520cac21c82a3003e36d409482891682))) (q (q (ReplayFast.packedGroup 5 0x4c2a2866103c6091c41787b11122254c4ac85250db6053c28784bf064a0582009c7310116007a002c00b003a0014005802b003a103423c80130a4608ec00a854509fe002c26380010016130433083a70c1e012c2688247105e22444ac86db0032143c2ac855d0aa9006627381eb19ce006200ac00b0002002c009802b003a13fc04580e900f6169c2c0815300e20bb405e80968027002c015801d000202cc03f80dd01d21cc4030805707d1001600280008023002c5a6400d82c6002e0058659002a003409f81f30cea00c4042400d8216004c0058659002201bc00a800d016e021433b80b10792016c04780730092047c3bf812d09ce034c0688c6302e202341e5812500f9004e00a800b002606c200ac0c30021004e02980118022002c0068013027a19a404280b70215004e08580110016003405b877508ce2a12008c10b002223a40058dc708de0034011801c8023002c052865d0279002e00880af0052042c0398011029600540a285350026010c39c88bd11221ec40bd813d023e002c006808f016e02140de81e30176020c00e810f004e02c41f582910206013c25e88a080270054009810a802b042c005801b002a00a200dc10b0022047c00581b500be00a2008c00b00e600343ba810b0052007405b8067002228fc0208739116e218c00d8a850cf201e4023800c80371dd4039800b001a042c05b80670052007400880410e7222dc4318a3f136a023c4cb801b0b2213bc458892b0a06026c4f483f7013a078c0d58449127a28aa00dc77500e6002c006810b016e019c014801d0022010439c88bf0fc622d455888bd11221ec44da899712121e343c4800500262a344f48617184a078c4ac86870dc629440288a2b007e11240b08425198e094440d8077005a03bc1234011802a00445284015801a01d4396811280270034047807308c20352005c00b0215001600280950029002e00d800b00520084009813d005201940c0811f03ae00740058145014a01cc0218055116e22f444188911aca06f40ed808b054604a40d58443041101960068013014a183c047811f00160514039814b031a007400a84ef004205ec0218055116e22f445a81910346224455882b5021e028c0118085163a078c4ac8b450ede108c17280c9019a149c07c85430161008e05d808f011602fa010c00d011e02241d880e4802b005405680048017002c014401b802602ba005c013015e042c006808f0036004c09e802300e6052c08f80690bd600840428049026606f44468891110622f42de810f01fa02c4065809100160a841fb840703fa06ac04e8267046a0192010c5eb001a022c05080b901fa) (ReplayFast.packedGroup 4 0xf4291823b0a1e01341d381e30eda004c2688301048e0804415882d0c36067c431836b013d004e0068011074e02040c5806b0192036c6c98353105620b414d819107c60d840cf40098216002c27f80630009001e00584ff0216002c009800b098e00140078545081a06d4028850f0cd6013400484790e62148c11d81e3074e0054292800712a62b5c44a8301106213446c980c900d5005602885a70096005c05e80590b4a00cc01d808680270094000400982d60072002c10b001613fc0058005003e0074009801500120004005800d0022156428784d909de164426384c10a8a19842f5860f0e0a1cc4291802109a2157400c8baf197e1b4c15b801b10cd008604780a30176020431484df01250026005808f006a01240008543005e139c04780bb014607ac12c860b001210cc0c4805b095a101200fc00b003a004c00a84ff0016039c00040158016008c0004013801613fc00580150a8a001400984d909de11e400e84c70982183c20687310a4608ec1d381e30322080441582f30602364c26880c900720134035401b90aa00da00ac00b000a004c00e84c709fe0034005808b09b213bc2c884c1002a08ec03d84430033002c26c850f0aba07fa00ac0450019004e00584ff0016007406c84d108f2131c260860f081a1cc4291823b074e)) (q (ReplayFast.packedGroup 3 0x1bcc067818512da2104049806d0c16020426e400d8176023c35c8da1018e040c13581d1079e0f2c26f848501d5001e00280070006002400e808f0146003445083b5030a25b405483df0c1204843848b71041d003605d80c7020607441e783cb09be017406086088007042c00584ff00160004006800b000a003c2a28007001213642c884ef08f210342638011003a1cc401e85230476143c02683a703c619ac00184d10aba00fc1808247040620ac4018d5f09b5000e005800d09b21644277818b0a8e000c00985cd0c0e18a4272820e8023002c008800d000a003c2a28007001213642c884ef08f21034263801d0e62) (ReplayFast.packedGroup 0 0xa400584ff0e5a042c00580010006023c004800501760074003800d1142))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2459143 : (runProg 6 (evenMask 217) (s2459143,get4 s2459143 0) p2459143).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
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
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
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
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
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
  intro h43 h54 h58 h59 h64 h122 h123 h127
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2459143 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3501,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z948,(R Z4089 u127 127),Z948,Z948⟩,Z1707,Z2479⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3775,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1146 71),Z4155,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1879,Z2678⟩,⟨⟨Z569,Z3933,Z569,Z569⟩,Z1383,Z2132,(R Z2857 u127 127)⟩,⟨⟨Z771,Z4020,Z771,Z771⟩,Z1516,(R (R Z2325 u105 105) u125 125),(R u64 Z3271 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3566,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1003,Z4106,Z1003,Z1003⟩,Z1745,Z2541⟩,⟨⟨Z427,Z3823,Z427,Z427⟩,Z1204,(R u54 (R u6 Z1925 6) 54),Z2695⟩,⟨⟨Z609,Z3956,Z609,Z609⟩,Z1406,(R u123 Z2206 123),(R u57 Z2927 57)⟩,⟨⟨Z814,Z4037,Z814,Z814⟩,Z1541,Z2356,Z3319⟩⟩,⟨⟨⟨Z162,Z3598,Z162,Z162⟩,⟨Z1048,(R Z4123 u43 43),Z1048,Z1048⟩,Z1797,(R Z2616 u59 59)⟩,⟨⟨Z466,Z3864,Z466,Z466⟩,Z1277,(R u71 Z1993 71),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u6 Z653 6),Z3974,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1425,Z2253,Z3098⟩,⟨⟨Z875,(R Z4053 u43 43),Z875,Z875⟩,(R Z1585 u127 127),Z2376,Z3375⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3707,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1095 70),(R Z4139 u127 127),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1837,Z2651⟩,⟨⟨Z522,Z3912,Z522,Z522⟩,(R Z1345 u59 59),Z2048,Z2817⟩,⟨⟨(R u7 Z701 7),Z3998,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1481,Z2270,(R (R (R (R Z3205 u118 118) u122 122) u125 125) u128 128)⟩,⟨⟨Z905,Z4070,Z905,Z905⟩,(R Z1638 u128 128),Z2419,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3514,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z973,Z4093,Z973,Z973⟩,Z1722,(R Z2485 u128 128)⟩,⟨⟨(R u1 Z376 1),Z3783,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u71 Z1153 71),Z4159,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1884,Z2683⟩,⟨⟨Z576,(R Z3937 u127 127),Z576,Z576⟩,Z1387,(R Z2142 u58 58),Z2892⟩,⟨⟨Z781,Z4024,Z781,Z781⟩,Z1520,Z2329,(R u64 Z3275 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3572,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1022,Z4111,Z1022,Z1022⟩,Z1758,Z2557⟩,⟨⟨Z437,Z3835,Z437,Z437⟩,Z1214,(R u70 Z1944 70),Z2700⟩,⟨⟨Z616,(R Z3960 u43 43),Z616,Z616⟩,Z1411,Z2223,(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4041,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1549,Z2360,Z3325⟩⟩,⟨⟨⟨Z188,Z3621,Z188,Z188⟩,⟨(R Z1056 u69 69),(R Z4127 u43 43),(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1803,(R u123 Z2625 123)⟩,⟨⟨Z474,Z3880,Z474,Z474⟩,(R Z1293 u58 58),(R u71 Z2000 71),(R u54 Z2759 54)⟩,⟨⟨(R u70 Z668 70),(R Z3978 u127 127),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1451,Z2257,(R u57 Z3111 57)⟩,⟨⟨Z882,Z4058,Z882,Z882⟩,Z1615,Z2380,Z3382⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3713,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1110,Z4143,Z1110,Z1110⟩,Z1842,Z2656⟩,⟨⟨Z536,Z3918,Z536,Z536⟩,(R u123 Z1358 123),Z2059,Z2821⟩,⟨⟨(R u71 Z720 71),Z4004,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1488,Z2276,(R (R (R Z3209 u118 118) u122 122) u125 125)⟩,⟨⟨Z919,(R Z4076 u127 127),Z919,Z919⟩,(R u1 Z1650 1),(R Z2434 u127 127),Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3521,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z978,Z4097,Z978,Z978⟩,Z1730,(R u57 Z2493 57)⟩,⟨⟨(R u1 Z386 1),Z3789,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1163,Z4163,Z1163,Z1163⟩,Z1895,Z2687⟩,⟨⟨Z580,Z3946,Z580,Z580⟩,Z1391,Z2161,(R (R Z2907 u118 118) u128 128)⟩,⟨⟨Z789,Z4028,Z789,Z789⟩,Z1526,Z2335,(R u64 Z3279 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3579,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1032,Z4115,Z1032,Z1032⟩,Z1775,(R (R (R Z2588 u113 113) u118 118) u122 122)⟩,⟨⟨Z450,Z3841,Z450,Z450⟩,(R u57 Z1226 57),Z1958,(R u54 Z2707 54)⟩,⟨⟨Z625,Z3965,Z625,Z625⟩,Z1415,Z2237,(R u123 (R u121 Z3041 121) 123)⟩,⟨⟨Z854,Z4045,Z854,Z854⟩,Z1561,Z2365,Z3335⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3652,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u6 Z1069 6),(R (R Z4131 u43 43) u127 127),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1820,(R u123 Z2638 123)⟩,⟨⟨(R Z500 u43 43),Z3884,(R Z500 u43 43),(R Z500 u43 43)⟩,Z1312,Z2005,(R u54 Z2764 54)⟩,⟨⟨(R u70 Z677 70),Z3986,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1457,Z2262,(R u57 Z3118 57)⟩,⟨⟨Z892,(R Z4062 u127 127),Z892,Z892⟩,Z1624,Z2396,Z3390⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3737,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1120 7),Z4147,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1849,Z2662⟩,⟨⟨Z553,Z3923,Z553,Z553⟩,(R Z1369 u89 89),(R u57 Z2072 57),Z2833⟩,⟨⟨(R u71 Z727 71),Z4010,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1505,Z2300,(R u64 Z3221 64)⟩,⟨⟨Z928,Z4081,Z928,Z928⟩,(R u65 Z1673 65),Z2463,Z3483⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3546,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z999,(R Z4101 u127 127),Z999,Z999⟩,Z1741,(R u57 Z2502 57)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3806,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1196,(R Z4167 u127 127),Z1196,Z1196⟩,(R u54 (R u6 Z1915 6) 54),Z2691⟩,⟨⟨Z596,Z3951,Z596,Z596⟩,Z1400,(R (R Z2167 u105 105) u122 122),(R (R Z2911 u118 118) u128 128)⟩,⟨⟨(R u1 Z802 1),Z4032,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1534,Z2342,(R u64 Z3283 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3591,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1039,Z4119,Z1039,Z1039⟩,Z1783,(R (R Z2593 u118 118) u122 122)⟩,⟨⟨Z457,Z3860,Z457,Z457⟩,(R u57 Z1235 57),(R u7 Z1977 7),(R (R (R Z2747 u113 113) u118 118) u125 125)⟩,⟨⟨(R u6 Z635 6),Z3970,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1419,Z2242,(R (R Z3076 u58 58) u59 59)⟩,⟨⟨Z866,Z4049,Z866,Z866⟩,Z1566,Z2369,Z3351⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3680,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u54 (R u6 Z1077 6) 54),Z4135,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,Z1825,Z2647⟩,⟨⟨Z506,Z3904,Z506,Z506⟩,(R (R Z1320 u89 89) u122 122),Z2040,(R u54 Z2777 54)⟩,⟨⟨(R u7 Z691 7),Z3992,(R u7 Z691 7),(R u7 Z691 7)⟩,(R (R Z1477 u89 89) u125 125),Z2266,Z3158⟩,⟨⟨Z897,Z4066,Z897,Z897⟩,Z1634,Z2410,Z3422⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3756,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1130 7),Z4151,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1860,Z2674⟩,⟨⟨Z560,Z3927,Z560,Z560⟩,Z1378,Z2117,Z2839⟩,⟨⟨Z735,(R Z4014 u127 127),Z735,Z735⟩,Z1511,Z2311,(R u64 Z3267 64)⟩,⟨⟨Z935,Z4085,Z935,Z935⟩,Z1695,Z2470,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3508,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z949,Z4090,Z949,Z949⟩,Z1710,(R Z2482 u128 128)⟩,⟨⟨Z368,Z3776,Z368,Z368⟩,⟨(R u71 Z1148 71),Z4156,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1880,Z2679⟩,⟨⟨Z570,Z3934,Z570,Z570⟩,Z1384,(R Z2138 u58 58),(R Z2858 u127 127)⟩,⟨⟨Z772,Z4021,Z772,Z772⟩,Z1517,(R Z2326 u125 125),(R u64 Z3272 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3568,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1004,Z4107,Z1004,Z1004⟩,Z1746,(R u54 Z2547 54)⟩,⟨⟨Z431,Z3824,Z431,Z431⟩,Z1207,(R u70 Z1935 70),Z2697⟩,⟨⟨Z610,Z3957,Z610,Z610⟩,Z1407,Z2214,(R u57 Z2928 57)⟩,⟨⟨(R u65 Z821 65),(R Z4038 u43 43),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1545,Z2357,Z3320⟩⟩,⟨⟨⟨Z163,Z3602,Z163,Z163⟩,⟨(R Z1051 u69 69),(R Z4124 u43 43),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1798,(R Z2618 u59 59)⟩,⟨⟨Z468,Z3866,Z468,Z468⟩,Z1283,(R u71 Z1994 71),(R u54 Z2754 54)⟩,⟨⟨(R u70 Z661 70),Z3975,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1426,Z2254,(R (R Z3104 u122 122) u128 128)⟩,⟨⟨Z876,Z4055,Z876,Z876⟩,(R Z1586 u127 127),Z2377,Z3376⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3708,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1097 70),Z4140,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1838,Z2652⟩,⟨⟨Z524,Z3913,Z524,Z524⟩,(R Z1346 u59 59),Z2049,Z2818⟩,⟨⟨(R u7 Z703 7),Z3999,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1482,Z2271,(R (R (R (R Z3206 u118 118) u122 122) u125 125) u128 128)⟩,⟨⟨Z907,Z4073,Z907,Z907⟩,(R Z1639 u128 128),Z2421,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3515,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z975,Z4094,Z975,Z975⟩,Z1724,(R Z2486 u128 128)⟩,⟨⟨(R u1 Z379 1),Z3784,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1155 71),Z4160,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1886,Z2684⟩,⟨⟨Z577,(R Z3938 u127 127),Z577,Z577⟩,Z1388,(R Z2143 u58 58),Z2895⟩,⟨⟨Z784,Z4025,Z784,Z784⟩,Z1522,Z2330,(R u64 Z3276 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3574,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z1025 u5 5),(R Z4112 u127 127),(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1768 u43 43),(R u54 Z2560 54)⟩,⟨⟨Z440,Z3837,Z440,Z440⟩,(R u57 Z1220 57),(R u70 Z1946 70),(R u54 Z2703 54)⟩,⟨⟨Z618,Z3962,Z618,Z618⟩,Z1412,Z2234,(R u123 (R u121 Z3029 121) 123)⟩,⟨⟨Z845,Z4042,Z845,Z845⟩,Z1550,Z2361,Z3328⟩⟩,⟨⟨⟨Z189,Z3627,Z189,Z189⟩,⟨Z1057,(R Z4128 u43 43),Z1057,Z1057⟩,Z1808,Z2627⟩,⟨⟨Z477,Z3881,Z477,Z477⟩,(R Z1294 u58 58),(R u71 Z2002 71),(R u54 Z2760 54)⟩,⟨⟨(R u70 Z670 70),Z3980,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1453,Z2258,(R u57 Z3112 57)⟩,⟨⟨Z884,Z4059,Z884,Z884⟩,Z1618,Z2381,Z3384⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3715,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1113 7),Z4144,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1846,Z2657⟩,⟨⟨Z550,(R Z3919 u43 43),Z550,Z550⟩,Z1365,Z2060,Z2823⟩,⟨⟨(R u71 Z721 71),Z4006,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1490,Z2289,(R (R (R Z3210 u118 118) u122 122) u128 128)⟩,⟨⟨Z921,Z4077,Z921,Z921⟩,(R u1 Z1659 1),Z2435,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3522,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z981,Z4098,Z981,Z981⟩,Z1731,(R u57 Z2496 57)⟩,⟨⟨(R u65 Z396 65),Z3791,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1187,(R Z4164 u127 127),Z1187,Z1187⟩,(R Z1900 u69 69),Z2688⟩,⟨⟨Z583,Z3947,Z583,Z583⟩,Z1393,(R (R Z2164 u105 105) u122 122),(R Z2908 u118 118)⟩,⟨⟨Z792,Z4029,Z792,Z792⟩,Z1528,Z2336,(R u64 Z3280 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3581,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1034,Z4116,Z1034,Z1034⟩,Z1777,(R (R (R Z2589 u113 113) u118 118) u122 122)⟩,⟨⟨Z451,Z3854,Z451,Z451⟩,(R u57 Z1229 57),(R u7 Z1965 7),(R u54 Z2710 54)⟩,⟨⟨(R Z627 u69 69),Z3966,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1416,Z2238,(R (R u123 Z3050 123) u127 127)⟩,⟨⟨Z856,Z4046,Z856,Z856⟩,Z1562,Z2366,Z3337⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3653,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u6 Z1071 6),Z4132,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1822,Z2639⟩,⟨⟨Z501,Z3886,Z501,Z501⟩,(R (R Z1317 u89 89) u122 122),Z2011,(R u54 Z2770 54)⟩,⟨⟨(R u70 Z679 70),Z3988,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1462,Z2263,(R u57 Z3122 57)⟩,⟨⟨Z894,Z4063,Z894,Z894⟩,Z1625,Z2398,Z3413⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3739,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1122 7),Z4148,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1850,Z2663⟩,⟨⟨Z554,Z3924,Z554,Z554⟩,Z1375,(R u57 Z2074 57),Z2835⟩,⟨⟨(R u71 Z729 71),Z4011,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1508,Z2301,(R Z3237 u59 59)⟩,⟨⟨Z929,Z4082,Z929,Z929⟩,(R u65 Z1679 65),Z2465,Z3486⟩⟩⟩,⟨⟨⟨⟨Z35,Z3547,Z35,Z35⟩,⟨Z1000,Z4102,Z1000,Z1000⟩,Z1742,(R u57 Z2503 57)⟩,⟨⟨Z421,Z3809,Z421,Z421⟩,Z1198,(R u6 Z1918 6),Z2692⟩,⟨⟨Z599,Z3953,Z599,Z599⟩,Z1402,(R (R Z2168 u105 105) u122 122),(R u57 Z2924 57)⟩,⟨⟨(R u1 Z804 1),Z4033,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1535,Z2346,(R u64 Z3284 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3593,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1041,Z4120,Z1041,Z1041⟩,Z1794,Z2594⟩,⟨⟨Z459,Z3861,Z459,Z459⟩,Z1269,Z1979,(R (R (R Z2748 u113 113) u118 118) u125 125)⟩,⟨⟨(R u6 Z638 6),Z3971,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1420,Z2243,(R u123 Z3086 123)⟩,⟨⟨Z868,Z4050,Z868,Z868⟩,(R Z1582 u127 127),Z2371,Z3352⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3689,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u70 Z1086 70),Z4136,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1826,Z2648⟩,⟨⟨Z507,Z3906,Z507,Z507⟩,(R Z1321 u122 122),Z2042,Z2806⟩,⟨⟨(R u7 Z694 7),Z3994,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1478 u125 125),Z2267,(R u64 (R u54 Z3172 54) 64)⟩,⟨⟨Z898,(R Z4067 u43 43),Z898,Z898⟩,(R Z1635 u128 128),Z2412,Z3424⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3757,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1139 71),(R Z4152 u127 127),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1863,Z2675⟩,⟨⟨Z565,Z3928,Z565,Z565⟩,Z1379,Z2119,Z2844⟩,⟨⟨Z739,Z4015,Z739,Z739⟩,Z1512,Z2317,(R u64 Z3268 64)⟩,⟨⟨Z937,Z4086,Z937,Z937⟩,Z1696,Z2472,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3509,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z950,Z4091,Z950,Z950⟩,Z1720,Z2483⟩,⟨⟨(R u1 Z370 1),Z3778,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1150 71),(R Z4157 u127 127),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1881,Z2680⟩,⟨⟨Z574,Z3935,Z574,Z574⟩,Z1385,(R Z2140 u58 58),Z2859⟩,⟨⟨Z775,(R Z4022 u43 43),Z775,Z775⟩,Z1518,(R (R Z2327 u105 105) u125 125),(R u64 Z3273 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3569,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1013,Z4108,Z1013,Z1013⟩,Z1749,(R u54 Z2548 54)⟩,⟨⟨Z433,Z3830,Z433,Z433⟩,Z1210,(R u70 Z1938 70),Z2698⟩,⟨⟨Z612,Z3958,Z612,Z612⟩,Z1408,(R u123 Z2216 123),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u65 Z824 65),Z4039,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1546,Z2358,Z3321⟩⟩,⟨⟨⟨Z164,Z3613,Z164,Z164⟩,⟨(R Z1053 u69 69),(R Z4125 u43 43),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1799,(R Z2619 u59 59)⟩,⟨⟨Z469,Z3868,Z469,Z469⟩,(R Z1291 u58 58),(R u71 Z1997 71),(R u54 Z2755 54)⟩,⟨⟨(R u70 Z664 70),Z3976,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1428,Z2255,(R u57 Z3106 57)⟩,⟨⟨Z878,Z4056,Z878,Z878⟩,Z1587,Z2378,Z3378⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3710,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1100 70),Z4141,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1839,Z2654⟩,⟨⟨Z526,Z3914,Z526,Z526⟩,(R Z1347 u59 59),Z2051,Z2819⟩,⟨⟨(R u71 Z714 71),Z4000,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1486,Z2273,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨Z913,Z4074,Z913,Z913⟩,Z1640,(R Z2432 u127 127),Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3517,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z976,Z4095,Z976,Z976⟩,Z1725,(R Z2487 u128 128)⟩,⟨⟨(R u1 Z383 1),Z3786,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u71 Z1156 71),(R Z4161 u127 127),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1890,Z2685⟩,⟨⟨Z578,Z3943,Z578,Z578⟩,Z1389,Z2154,Z2904⟩,⟨⟨Z786,Z4026,Z786,Z786⟩,Z1523,Z2333,(R u64 Z3277 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3575,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1027 u5 5),(R Z4113 u43 43),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1773,(R Z2565 u58 58)⟩,⟨⟨Z443,Z3839,Z443,Z443⟩,(R u57 Z1223 57),(R u70 Z1949 70),(R u54 Z2704 54)⟩,⟨⟨Z619,Z3963,Z619,Z619⟩,Z1413,Z2235,(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨Z847,Z4043,Z847,Z847⟩,Z1552,Z2362,Z3331⟩⟩,⟨⟨⟨Z190,Z3644,Z190,Z190⟩,⟨(R u6 Z1063 6),(R Z4129 u43 43),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1813,(R u123 Z2629 123)⟩,⟨⟨Z480,Z3882,Z480,Z480⟩,(R Z1295 u58 58),(R u71 Z2003 71),(R u54 Z2761 54)⟩,⟨⟨(R u70 Z674 70),Z3982,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1454,Z2260,(R u57 Z3116 57)⟩,⟨⟨Z886,Z4060,Z886,Z886⟩,Z1619,Z2382,Z3385⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3733,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1116 7),Z4145,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1847,Z2658⟩,⟨⟨Z551,(R Z3920 u43 43),Z551,Z551⟩,(R u123 Z1366 123),Z2061,Z2824⟩,⟨⟨(R u71 Z723 71),Z4008,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1492,Z2297,(R u64 Z3219 64)⟩,⟨⟨Z925,Z4079,Z925,Z925⟩,Z1661,Z2457,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3524,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z987,Z4099,Z987,Z987⟩,Z1733,(R u57 Z2497 57)⟩,⟨⟨(R u65 Z399 65),Z3792,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1191,Z4165,Z1191,Z1191⟩,(R Z1901 u69 69),Z2689⟩,⟨⟨Z586,Z3948,Z586,Z586⟩,Z1394,(R Z2165 u105 105),(R (R Z2909 u118 118) u128 128)⟩,⟨⟨(R u1 Z795 1),Z4030,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1532,Z2337,(R u64 Z3281 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3582,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1035,Z4117,Z1035,Z1035⟩,Z1778,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z453,Z3858,Z453,Z453⟩,(R u57 Z1231 57),(R u7 Z1968 7),Z2726⟩,⟨⟨(R Z628 u69 69),Z3967,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1417,Z2239,Z3052⟩,⟨⟨Z860,(R Z4047 u127 127),Z860,Z860⟩,Z1563,Z2367,Z3339⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3656,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1074 6),Z4133,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1823,(R u123 Z2640 123)⟩,⟨⟨Z503,Z3897,Z503,Z503⟩,(R (R Z1318 u89 89) u122 122),Z2035,(R u54 Z2771 54)⟩,⟨⟨Z686,Z3989,Z686,Z686⟩,Z1468,Z2264,(R u57 Z3123 57)⟩,⟨⟨Z895,Z4064,Z895,Z895⟩,Z1627,(R Z2404 u43 43),Z3415⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3749,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1124 7),Z4149,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1851,Z2665⟩,⟨⟨Z556,Z3925,Z556,Z556⟩,Z1376,(R u57 Z2081 57),Z2836⟩,⟨⟨(R u71 Z730 71),Z4012,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1509,Z2304,(R u64 Z3265 64)⟩,⟨⟨Z931,Z4083,Z931,Z931⟩,(R (R Z1687 u105 105) u113 113),Z2466,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3563,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1001,(R Z4103 u43 43),Z1001,Z1001⟩,Z1743,(R u57 Z2505 57)⟩,⟨⟨Z424,Z3810,Z424,Z424⟩,Z1200,(R u54 (R u6 Z1921 6) 54),Z2693⟩,⟨⟨(R Z601 u5 5),Z3954,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1403,(R Z2169 u122 122),(R u57 Z2925 57)⟩,⟨⟨(R u1 Z806 1),Z4035,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1537,Z2348,Z3317⟩⟩,⟨⟨⟨Z141,Z3595,Z141,Z141⟩,⟨Z1043,Z4121,Z1043,Z1043⟩,Z1795,Z2613⟩,⟨⟨Z460,Z3862,Z460,Z460⟩,Z1271,(R u71 Z1988 71),(R (R Z2750 u118 118) u125 125)⟩,⟨⟨(R u6 Z647 6),Z3972,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1421,Z2250,(R u123 Z3087 123)⟩,⟨⟨Z872,Z4051,Z872,Z872⟩,(R Z1583 u127 127),Z2372,Z3372⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3691,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u70 Z1089 70),Z4137,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1828,Z2649⟩,⟨⟨Z510,Z3908,Z510,Z510⟩,Z1322,Z2043,Z2807⟩,⟨⟨(R u7 Z695 7),(R Z3995 u43 43),(R u7 Z695 7),(R u7 Z695 7)⟩,(R (R Z1479 u89 89) u125 125),Z2268,(R u64 (R u54 Z3173 54) 64)⟩,⟨⟨Z900,Z4068,Z900,Z900⟩,(R Z1636 u128 128),Z2413,Z3425⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3762,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1142 71),Z4153,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1866,Z2676⟩,⟨⟨Z566,Z3930,Z566,Z566⟩,Z1380,Z2121,(R Z2853 u127 127)⟩,⟨⟨Z752,Z4016,Z752,Z752⟩,Z1513,(R (R Z2323 u105 105) u125 125),(R u64 Z3269 64)⟩,⟨⟨Z939,Z4087,Z939,Z939⟩,Z1701,Z2474,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3512,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z951,(R Z4092 u43 43),Z951,Z951⟩,Z1721,(R Z2484 u128 128)⟩,⟨⟨(R u1 Z373 1),Z3780,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1152 71),Z4158,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1883,Z2681⟩,⟨⟨Z575,Z3936,Z575,Z575⟩,Z1386,(R Z2141 u58 58),Z2891⟩,⟨⟨Z777,Z4023,Z777,Z777⟩,Z1519,(R (R Z2328 u105 105) u125 125),(R u64 Z3274 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3570,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1019,Z4110,Z1019,Z1019⟩,Z1752,(R u54 Z2554 54)⟩,⟨⟨Z434,Z3833,Z434,Z434⟩,Z1212,(R u70 Z1940 70),Z2699⟩,⟨⟨Z613,(R Z3959 u43 43),Z613,Z613⟩,Z1410,(R Z2218 u105 105),(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨(R u65 Z830 65),Z4040,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1547,Z2359,Z3323⟩⟩,⟨⟨⟨Z187,Z3620,Z187,Z187⟩,⟨(R Z1054 u69 69),(R Z4126 u43 43),(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1801,(R Z2620 u59 59)⟩,⟨⟨Z472,Z3875,Z472,Z472⟩,(R Z1292 u58 58),(R u71 Z1999 71),(R u54 Z2758 54)⟩,⟨⟨(R u70 Z667 70),(R Z3977 u127 127),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1450,Z2256,(R u57 Z3110 57)⟩,⟨⟨Z880,Z4057,Z880,Z880⟩,Z1589,Z2379,Z3380⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3712,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1105 u118 118),Z4142,(R Z1105 u118 118),(R Z1105 u118 118)⟩,Z1841,Z2655⟩,⟨⟨Z527,Z3916,Z527,Z527⟩,(R Z1348 u59 59),Z2054,Z2820⟩,⟨⟨(R u71 Z717 71),Z4002,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1487,Z2274,(R (R (R Z3208 u118 118) u125 125) u128 128)⟩,⟨⟨Z916,Z4075,Z916,Z916⟩,(R u1 Z1647 1),(R Z2433 u127 127),Z3441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3519,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z977,Z4096,Z977,Z977⟩,Z1727,(R u57 Z2490 57)⟩,⟨⟨(R u1 Z385 1),Z3787,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1158,Z4162,Z1158,Z1158⟩,Z1892,Z2686⟩,⟨⟨Z579,Z3945,Z579,Z579⟩,Z1390,Z2158,(R (R Z2906 u118 118) u128 128)⟩,⟨⟨Z787,Z4027,Z787,Z787⟩,Z1525,Z2334,(R u64 Z3278 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3577,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1031,Z4114,Z1031,Z1031⟩,Z1774,Z2583⟩,⟨⟨Z448,Z3840,Z448,Z448⟩,(R u57 Z1225 57),(R Z1952 u118 118),(R u54 Z2706 54)⟩,⟨⟨Z622,Z3964,Z622,Z622⟩,Z1414,Z2236,(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨Z849,Z4044,Z849,Z849⟩,Z1553,Z2363,Z3333⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3645,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u54 (R u6 Z1067 6) 54),(R Z4130 u43 43),(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,Z1815,Z2630⟩,⟨⟨(R Z496 u43 43),Z3883,(R Z496 u43 43),(R Z496 u43 43)⟩,Z1307,(R u71 Z2004 71),(R u54 Z2762 54)⟩,⟨⟨(R u70 Z676 70),Z3984,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1456,Z2261,(R u57 Z3117 57)⟩,⟨⟨Z889,Z4061,Z889,Z889⟩,Z1621,Z2385,Z3388⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3735,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1118 7),(R Z4146 u127 127),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1848,Z2661⟩,⟨⟨Z552,Z3922,Z552,Z552⟩,(R u123 Z1368 123),(R u57 Z2070 57),Z2830⟩,⟨⟨(R u71 Z726 71),Z4009,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1500,Z2299,(R u64 Z3220 64)⟩,⟨⟨Z926,(R Z4080 u43 43),Z926,Z926⟩,(R u65 Z1670 65),Z2462,Z3471⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3545,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z998,Z4100,Z998,Z998⟩,Z1736,(R u57 Z2499 57)⟩,⟨⟨(R u65 Z405 65),Z3803,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1194,(R Z4166 u127 127),Z1194,Z1194⟩,Z1905,Z2690⟩,⟨⟨Z590,Z3949,Z590,Z590⟩,Z1395,(R (R Z2166 u105 105) u122 122),(R Z2910 u128 128)⟩,⟨⟨(R u1 Z798 1),(R Z4031 u127 127),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1533,Z2340,(R u64 Z3282 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3589,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1037,Z4118,Z1037,Z1037⟩,Z1780,(R (R (R Z2592 u113 113) u118 118) u122 122)⟩,⟨⟨Z454,Z3859,Z454,Z454⟩,(R u57 Z1232 57),(R u7 Z1976 7),Z2742⟩,⟨⟨Z633,Z3968,Z633,Z633⟩,Z1418,Z2240,(R u64 Z3069 64)⟩,⟨⟨Z863,Z4048,Z863,Z863⟩,Z1565,Z2368,Z3341⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3658,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u54 (R u6 Z1076 6) 54),Z4134,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,Z1824,(R Z2643 u113 113)⟩,⟨⟨Z504,Z3901,Z504,Z504⟩,(R (R Z1319 u89 89) u122 122),Z2038,(R u54 Z2776 54)⟩,⟨⟨(R u7 Z688 7),Z3990,(R u7 Z688 7),(R u7 Z688 7)⟩,(R (R Z1476 u89 89) u125 125),Z2265,(R u57 Z3124 57)⟩,⟨⟨Z896,Z4065,Z896,Z896⟩,Z1630,Z2409,Z3417⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3754,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1129 7),Z4150,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1852,Z2667⟩,⟨⟨Z557,Z3926,Z557,Z557⟩,Z1377,(R u57 Z2083 57),Z2838⟩,⟨⟨(R u71 Z732 71),(R Z4013 u127 127),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1510,Z2306,(R u64 Z3266 64)⟩,⟨⟨Z933,Z4084,Z933,Z933⟩,Z1693,Z2468,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3564,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1002,Z4105,Z1002,Z1002⟩,Z1744,(R u57 Z2506 57)⟩,⟨⟨Z425,Z3817,Z425,Z425⟩,Z1202,(R u54 (R u6 Z1924 6) 54),Z2694⟩,⟨⟨(R Z602 u5 5),Z3955,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1404,(R u123 Z2202 123),(R u57 Z2926 57)⟩,⟨⟨(R u1 Z811 1),Z4036,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1538,Z2353,Z3318⟩⟩,⟨⟨⟨Z161,Z3596,Z161,Z161⟩,⟨Z1045,(R Z4122 u127 127),Z1045,Z1045⟩,Z1796,(R Z2615 u59 59)⟩,⟨⟨Z463,Z3863,Z463,Z463⟩,Z1272,(R u71 Z1991 71),(R (R (R Z2751 u113 113) u118 118) u125 125)⟩,⟨⟨(R u6 Z650 6),Z3973,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1422,Z2252,(R u123 Z3088 123)⟩,⟨⟨Z873,Z4052,Z873,Z873⟩,(R Z1584 u127 127),Z2374,Z3373⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3696,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1091 70),Z4138,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1836,Z2650⟩,⟨⟨Z521,Z3910,Z521,Z521⟩,(R Z1344 u59 59),Z2045,Z2811⟩,⟨⟨(R u7 Z697 7),(R Z3996 u43 43),(R u7 Z697 7),(R u7 Z697 7)⟩,(R (R Z1480 u89 89) u125 125),Z2269,(R u64 Z3174 64)⟩,⟨⟨Z902,Z4069,Z902,Z902⟩,(R Z1637 u128 128),Z2415,Z3427⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3763,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1144 71),Z4154,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1869,Z2677⟩,⟨⟨Z567,Z3932,Z567,Z567⟩,Z1382,Z2126,(R Z2854 u127 127)⟩,⟨⟨Z763,Z4017,Z763,Z763⟩,Z1514,(R Z2324 u105 105),(R u64 Z3270 64)⟩,⟨⟨Z945,Z4088,Z945,Z945⟩,Z1704,Z2476,Z3500⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2459143 ok2459143)
