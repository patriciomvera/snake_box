import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2474027 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 7852564565) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 26940786663461) (lf 138548666662936) (lf 26940786663461) (lf 26940786663461)) (lf 13624729795) (lf 14967038159)) (node (node (lf 927837191354318982) (lf 576527830432464958) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 62126769446959) (lf 125357748158536) (lf 62126769446959) (lf 62126769446959)) (lf 128107668971721) (lf 1062975421309026468)) (node (node (lf 101715094462601) (lf 3277151) (lf 101715094462601) (lf 101715094462601)) (lf 66524816023607) (lf 12396716465226540220432) (lf 61030076604459)) (node (node (lf 10671579287) (lf 688135) (lf 10671579287) (lf 10671579287)) (lf 103916399665325) (lf 66526426882073) (lf 132507192090831))) (node (node (node (lf 1122437) (lf 16577781975) (lf 1122437) (lf 1122437)) (node (lf 102816082665643) (lf 102266661453876) (lf 102816082665643) (lf 102816082665643)) (lf 125907840344261) (lf 999920078052524192)) (node (node (lf 14161191059) (lf 3187075) (lf 14161191059) (lf 14161191059)) (node (lf 3557187603) (lf 126458199326806) (lf 3557187603) (lf 3557187603)) (lf 129206375243971) (lf 128108608413863)) (node (node (lf 50031738707987) (lf 1089553) (lf 50031738707987) (lf 50031738707987)) (lf 136901614280857) (lf 6107619411) (lf 68726792478821)) (node (node (lf 10805813401) (lf 16912449543) (lf 10805813401) (lf 10805813401)) (lf 9298010295745849426076) (lf 1117012018962432152) (lf 4722875450107926216784))) (node (node (node (lf 684626317392527492) (lf 136904768684216) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 7315365933) (lf 14362001462) (lf 7315365933) (lf 7315365933)) (lf 118210990497987) (lf 15504023779)) (node (node (lf 99516071190675) (lf 3211535) (lf 99516071190675) (lf 99516071190675)) (node (lf 4279914871868140961828) (lf 128658296356966) (lf 4279914871868140961828) (lf 4279914871868140961828)) (lf 14027432139) (lf 62129454243881)) (node (node (lf 4093878299) (lf 14362001413) (lf 4093878299) (lf 4093878299)) (lf 103916399583387) (lf 4280040988602572242964) (lf 132507057873069)) (node (node (lf 1351717) (lf 688145) (lf 1351717) (lf 1351717)) (lf 106115691405471) (lf 999920078253867210) (lf 1085498367919587536))) (node (node (node (lf 1679533) (lf 68726792364093) (lf 1679533) (lf 1679533)) (node (lf 7449468967) (lf 131953878499386) (lf 7449468967) (lf 7449468967)) (lf 57729259987013) (lf 4280131071041755430948)) (node (node (lf 118208171548823) (lf 3162407) (lf 118208171548823) (lf 118208171548823)) (lf 828761849185206420) (lf 6375989319) (lf 136904835916005)) (node (node (lf 14832345237) (lf 1105937) (lf 14832345237) (lf 14832345237)) (lf 33539064504349) (lf 119311441649815) (lf 9298240007368015970476)) (node (node (lf 1026919682161262724) (lf 16912449553) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 106115557171377) (lf 14832853149) (lf 679987)))) (node (node (node (node (lf 1204359) (lf 991351) (lf 1204359) (lf 1204359)) (node (lf 2066251531580122365960) (lf 12885426216) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 15235375299) (lf 1004422578034032798)) (node (node (lf 663569) (lf 549504033107984446) (lf 663569) (lf 663569)) (node (lf 91882494649641645491191824) (lf 136352864600136) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 8560226109437932765320) (lf 61029808365607)) (node (node (lf 119309428007061) (lf 3228009) (lf 119309428007061) (lf 119309428007061)) (lf 35737953542185) (lf 132505178595529) (lf 131407411962059)) (node (node (lf 14966579351) (lf 14630469639) (lf 14966579351) (lf 14966579351)) (lf 139100906021021) (lf 66526426767385) (lf 131407411994831))) (node (node (node (lf 1105927) (lf 4722911483303528562744) (lf 1105927) (lf 1105927)) (node (lf 129205167038635) (lf 117659824472116) (lf 129205167038635) (lf 129205167038635)) (lf 1026932878448541828) (lf 120960776274080)) (node (node (lf 12013756563) (lf 3293443) (lf 12013756563) (lf 12013756563)) (node (lf 12550840499) (lf 138552827412566) (lf 12550840499) (lf 12550840499)) (lf 129207314800843) (lf 9076870068535266394278)) (node (node (lf 102814874558611) (lf 1089576) (lf 102814874558611) (lf 102814874558611)) (lf 136351858458776) (lf 14430134419) (lf 68726792478765)) (node (node (lf 2617548835) (lf 327697) (lf 2617548835) (lf 2617548835)) (lf 4362592315) (lf 4501428942933745877018) (lf 4722875450107657584688))) (node (node (node (lf 630801) (lf 8389615675) (lf 630801) (lf 630801)) (node (lf 15906218155) (lf 15704342582) (lf 15906218155) (lf 15906218155)) (lf 127008023060679) (lf 15772475619)) (node (node (lf 810731505810817156) (lf 3326223) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4279914871868140847124) (lf 131957099724906) (lf 4279914871868140847124) (lf 4279914871868140847124)) (lf 14027432133) (lf 66528037642341)) (node (node (lf 6241394717) (lf 15301640197) (lf 6241394717) (lf 6241394717)) (lf 102816351084699) (lf 52232775720983) (lf 139104127639757)) (node (node (lf 29140078370853) (lf 14630469649) (lf 29140078370853) (lf 29140078370853)) (lf 105015844126878) (lf 999919527894007962) (lf 1085498367650955440))) (node (node (node (lf 647185) (lf 4612235521360850026556) (lf 647185) (lf 647185)) (node (lf 12819243183) (lf 12885590080) (lf 12819243183) (lf 12819243183)) (lf 3837319128084159954952) (lf 4280131071041755185188)) (node (node (lf 963857191877664902) (lf 3178801) (lf 963857191877664902) (lf 963857191877664902)) (lf 4353710855362368127014) (lf 14966989007) (lf 136904835915977)) (node (node (lf 4228128799) (lf 327687) (lf 4228128799) (lf 4228128799)) (lf 35738221977645) (lf 9076798002144061571270) (lf 62129856929895)) (node (node (lf 30239321546787) (lf 10200989720) (lf 30239321546787) (lf 30239321546787)) (lf 7121298999747529801888) (lf 16980353181) (lf 2023603)))) (node (node (node (node (lf 1597587) (lf 974951) (lf 1597587) (lf 1597587)) (node (lf 3837174995301750325256) (lf 14630469672) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 55530236715075) (lf 14967054545)) (node (node (lf 1712273) (lf 8658034801) (lf 1712273) (lf 1712273)) (node (lf 132504104607917) (lf 15301640276) (lf 132504104607917) (lf 132504104607917)) (lf 1663051) (lf 4353900032388126785574)) (node (node (lf 7969714099905612644488) (lf 3309935) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 66524279119913) (lf 16174948557) (lf 1071986469458690218)) (node (node (lf 35736342749209) (lf 15435874311) (lf 35736342749209) (lf 35736342749209)) (lf 139101174472877) (lf 14564384921) (lf 1080995317913600174))) (node (node (node (lf 581639) (lf 4722911482203211497528) (lf 581639) (lf 581639)) (node (lf 129205167022243) (lf 128654940913716) (lf 129205167022243) (lf 129205167022243)) (lf 56629748359235) (lf 6778806339)) (node (node (lf 29138736029715) (lf 3227913) (lf 29138736029715) (lf 29138736029715)) (node (lf 12550824083) (lf 131956025983066) (lf 12550824083) (lf 12550824083)) (lf 1053962173398221003) (lf 9076870067985174806694)) (node (node (lf 120407194820755) (lf 1089590) (lf 120407194820755) (lf 120407194820755)) (lf 4501284810151336230938) (lf 48933972369429) (lf 68727060930637)) (node (node (lf 12013838499) (lf 442385) (lf 12013838499) (lf 12013838499)) (lf 4362592287) (lf 122610379350171) (lf 132507192107185))) (node (node (node (lf 1286289) (lf 8255266907) (lf 1286289) (lf 1286289)) (node (lf 12684992677) (lf 105565599039546) (lf 12684992677) (lf 12684992677)) (lf 127008023109831) (lf 15772442787)) (node (node (lf 47830433718291) (lf 3195163) (lf 47830433718291) (lf 47830433718291)) (node (lf 103915996995733) (lf 138554572243056) (lf 103915996995733) (lf 103915996995733)) (lf 15906480325) (lf 66527500738601)) (node (node (lf 10805813403) (lf 15704342533) (lf 10805813403) (lf 10805813403)) (lf 846779546229620890) (lf 4353854988144777773078) (lf 132507057823917)) (node (node (lf 88253503491431971867082756) (lf 15435874321) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 4722659250934043246624) (lf 51133398294557) (lf 958563))) (node (node (node (lf 1433745) (lf 16980345020) (lf 1433745) (lf 1433745)) (node (lf 16040452267) (lf 126456722931776) (lf 16040452267) (lf 16040452267)) (lf 119311039013063) (lf 130307497681093)) (node (node (lf 48930482233367) (lf 3350935) (lf 48930482233367) (lf 48930482233367)) (lf 4353710854812276670486) (lf 16040714443) (lf 136905372803273)) (node (node (lf 6375596059) (lf 442375) (lf 6375596059) (lf 6375596059)) (lf 68723839311901) (lf 9076798002144061472918) (lf 7584210991)) (node (node (lf 56628540137507) (lf 10201235480) (lf 56628540137507) (lf 56628540137507)) (lf 869299194036617376) (lf 6376087631) (lf 135255098540210)))) (node (node (node (node (lf 73733) (lf 7986798647) (lf 73733) (lf 73733)) (node (lf 58827831894059) (lf 16107044904) (lf 58827831894059) (lf 58827831894059)) (lf 55531042086981) (lf 14832836769)) (node (node (lf 1812127763) (lf 70926889590849) (lf 1812127763) (lf 1812127763)) (node (lf 1466419) (lf 16643981396) (lf 1466419) (lf 1466419)) (lf 113813212455107) (lf 135805726957799)) (node (node (lf 7969822190145161560200) (lf 3219847) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 66524816023577) (lf 5839167571) (lf 1941613)) (node (node (lf 10805829789) (lf 16107044871) (lf 10805829789) (lf 10805829789)) (lf 7084401006900703232156) (lf 16711885001) (lf 62129856946257))) (node (node (node (lf 1630343) (lf 136905708339416) (lf 1630343) (lf 1630343)) (node (lf 1053944579064422562) (lf 12482723894) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 56630687883331) (lf 6913024035)) (node (node (lf 46731190542357) (lf 3260685) (lf 46731190542357) (lf 46731190542357)) (node (lf 33538661834789) (lf 128658162139236) (lf 33538661834789) (lf 33538661834789)) (lf 6241787981) (lf 57731273498697)) (node (node (lf 981871590655615122) (lf 12885991488) (lf 981871590655615122) (lf 981871590655615122)) (lf 105016045559979) (lf 51132995510293) (lf 110016382146554406048989228)) (node (node (lf 15235080355) (lf 12885426193) (lf 15235080355) (lf 15235080355)) (lf 4228309039) (lf 122610245066955) (lf 132507057856721))) (node (node (node (lf 1417349) (lf 70926889558125) (lf 1417349) (lf 1417349)) (node (lf 3288719399) (lf 119859250413626) (lf 3288719399) (lf 3288719399)) (lf 8486466157489772093574) (lf 59930430971973)) (node (node (lf 47832447049751) (lf 3211553) (lf 47832447049751) (lf 47832447049751)) (lf 101716973625493) (lf 5436465223) (lf 62129453998121)) (node (node (lf 10805813397) (lf 16643981317) (lf 10805813397) (lf 10805813397)) (lf 35738222026797) (lf 119311441748167) (lf 139104127590573)) (node (node (lf 125906229436579) (lf 16107044881) (lf 125906229436579) (lf 125906229436579)) (lf 106115691421857) (lf 68725718556701) (lf 1007715))) (node (node (node (lf 1695879) (lf 8657952863) (lf 1695879) (lf 1695879)) (node (lf 8781505959783715651750) (lf 138551351017536) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 119311039013061) (lf 130307497435301)) (node (node (lf 3246879176145877762056) (lf 3342673) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 31339772813337) (lf 8781650092566125297862) (lf 1117024664621465800)) (node (node (lf 10805829787) (lf 12885426183) (lf 10805829787) (lf 10805829787)) (lf 106115557187765) (lf 66526426882133) (lf 7449927759)) (node (node (lf 95668720124038) (lf 126454038577176) (lf 95668720124038) (lf 95668720124038)) (lf 13356277955) (lf 12913148743045081579550) (lf 8121131061))))) (node (node (node (node (node (lf 1204357) (lf 7852564533) (lf 1204357) (lf 1204357)) (node (lf 31338833174565) (lf 12080021544) (lf 31338833174565) (lf 31338833174565)) (lf 14161600707) (lf 14967038111)) (node (node (lf 139273) (lf 576527830432333886) (lf 139273) (lf 139273)) (node (lf 62125695672361) (lf 126457259802696) (lf 62125695672361) (lf 62125695672361)) (lf 128107132035209) (lf 1062977070777794724)) (node (node (lf 101715631349909) (lf 3318163) (lf 101715631349909) (lf 101715631349909)) (lf 31339772715033) (lf 114912858317001) (lf 131407546245323)) (node (node (lf 12819095707) (lf 1106004) (lf 12819095707) (lf 12819095707)) (lf 103916399665309) (lf 66526426865737) (lf 132507192090799))) (node (node (node (lf 1220741) (lf 136356019618006) (lf 1220741) (lf 1220741)) (node (lf 129204361732267) (lf 105565196386356) (lf 129204361732267) (lf 129204361732267)) (lf 918844288368394372) (lf 122060556402848)) (node (node (lf 10403111059) (lf 3195139) (lf 10403111059) (lf 10403111059)) (node (lf 3959873587) (lf 128657222615126) (lf 3959873587) (lf 3959873587)) (lf 129207314784459) (lf 131407143526599)) (node (node (lf 10404368998033204142098) (lf 1187973) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 136902151184537) (lf 5839151171) (lf 59930565189709)) (node (node (lf 12953329821) (lf 16912539772) (lf 12953329821) (lf 12953329821)) (lf 9298023808193998979228) (lf 1794139) (lf 4722875450107926216752))) (node (node (node (lf 900799099506311300) (lf 1024123) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11879686315) (lf 14630469686) (lf 11879686315) (lf 11879686315)) (lf 127007083520195) (lf 15772459235)) (node (node (lf 99516339626131) (lf 3244303) (lf 99516339626131) (lf 99516339626131)) (node (lf 4279914871868140961812) (lf 131956831289446) (lf 4279914871868140961812) (lf 4279914871868140961812)) (lf 13758980293) (lf 66527500755017)) (node (node (lf 6241361947) (lf 14362386518) (lf 6241361947) (lf 6241361947)) (lf 105015911276715) (lf 4280059003001081724948) (lf 139104127639781)) (node (node (lf 29139809902627) (lf 1187924) (lf 29139809902627) (lf 29139809902627)) (lf 105565935583406) (lf 999920078253867162) (lf 1085498367919587504))) (node (node (node (lf 918828892453732484) (lf 4722929499901061333084) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 7449600047) (lf 136351925076026) (lf 7449600047) (lf 7449600047)) (lf 3837319128084159971396) (lf 3984965149814424109092)) (node (node (lf 118208171532435) (lf 3227943) (lf 118208171532435) (lf 118208171532435)) (lf 846776247694688404) (lf 7449862223) (lf 128108608659657)) (node (node (lf 14832607389) (lf 1187975) (lf 14832607389) (lf 14832607389)) (lf 68723570860085) (lf 122609976631495) (lf 9298226494919463764140)) (node (node (lf 8412526040113556504708) (lf 16912621692) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 106115557171361) (lf 139103053766861) (lf 4501537042519412064306)))) (node (node (node (node (lf 1335431) (lf 8121147495) (lf 1335431) (lf 1335431)) (node (lf 3837174995301750325284) (lf 13422362664) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 8338874188302428700867) (lf 14967087321)) (node (node (lf 1187977) (lf 8658067577) (lf 1187977) (lf 1187977)) (node (lf 106114751783085) (lf 138551887888456) (lf 106114751783085) (lf 106114751783085)) (lf 8560262138234951729288) (lf 56631493189671)) (node (node (lf 101715631349897) (lf 3309933) (lf 101715631349897) (lf 101715631349897)) (lf 35737953542169) (lf 16174948559) (lf 131407411765419)) (node (node (lf 14966841503) (lf 14630838362) (lf 14966841503) (lf 14966841503)) (lf 106115557138605) (lf 12691760790363645214744) (lf 131407411994799))) (node (node (node (lf 73735) (lf 4722911483303528431672) (lf 73735) (lf 73735)) (node (lf 102816082649251) (lf 119858847760436) (lf 102816082649251) (lf 102816082649251)) (lf 1026932878649892996) (lf 1859683)) (node (node (lf 14161240211) (lf 3326211) (lf 14161240211) (lf 14161240211)) (node (lf 12148170915) (lf 125358956118106) (lf 12148170915) (lf 12148170915)) (lf 129207314768067) (lf 8781695141208057757862)) (node (node (lf 120407060603027) (lf 12080021509) (lf 120407060603027) (lf 120407060603027)) (lf 136352328261784) (lf 14698569923) (lf 68727060930661)) (node (node (lf 3422871587) (lf 1187880) (lf 3422871587) (lf 3422871587)) (lf 35738356211743) (lf 4501428942383386017818) (lf 4722875449008145956912))) (node (node (node (lf 368669) (lf 1007723) (lf 368669) (lf 368669)) (node (lf 11879686309) (lf 16107044918) (lf 11879686309) (lf 11879686309)) (lf 118211393151171) (lf 15504007363)) (node (node (lf 810733704834072708) (lf 3211543) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 103916265447603) (lf 136355146301546) (lf 103916265447603) (lf 103916265447603)) (lf 14832771277) (lf 62129454227529)) (node (node (lf 4093878293) (lf 15301910628) (lf 4093878293) (lf 4093878293)) (lf 855787295844221098) (lf 48934106488855) (lf 139104127639725)) (node (node (lf 55528357437477) (lf 14630920282) (lf 55528357437477) (lf 55528357437477)) (lf 1581121) (lf 1810525) (lf 1085497268139327664))) (node (node (node (lf 647215) (lf 139104127525053) (lf 647215) (lf 647215)) (node (lf 16040468655) (lf 117660629778496) (lf 16040468655) (lf 16040468655)) (lf 114912455614661) (lf 130307766132963)) (node (node (lf 963857191810515078) (lf 3277117) (lf 963857191810515078) (lf 963857191810515078)) (lf 4353710855362368126998) (lf 16040730831) (lf 136905372803301)) (node (node (lf 6375612447) (lf 1105960) (lf 6375612447) (lf 6375612447)) (lf 35738221977629) (lf 8191327264458147414166) (lf 7584211051)) (node (node (lf 30239724216359) (lf 102264782405656) (lf 30239724216359) (lf 30239724216359)) (lf 869299194305118384) (lf 1135028616763637916) (lf 1859795)))) (node (node (node (node (lf 1597603) (lf 974935) (lf 1597603) (lf 1597603)) (node (lf 3837174995301750308872) (lf 15301640232) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 55531042021443) (lf 14967054497)) (node (node (lf 1543675923) (lf 8658034753) (lf 1543675923) (lf 1543675923)) (node (lf 864788446912544912) (lf 15435874388) (lf 864788446912544912) (lf 864788446912544912)) (lf 58829979623499) (lf 4353927054535982366758)) (node (node (lf 7969822190145161576596) (lf 3342703) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 66524279119897) (lf 16174948553) (lf 1071986469458493610)) (node (node (lf 35736342732825) (lf 15436144742) (lf 35736342732825) (lf 35736342732825)) (lf 139101174472861) (lf 136903762043081) (lf 1080995317645164718))) (node (node (node (lf 1122439) (lf 136905775456473) (lf 1122439) (lf 1122439)) (node (lf 837765199746654370) (lf 131953475846196) (lf 837765199746654370) (lf 837765199746654370)) (lf 47834058006599) (lf 6778806307)) (node (node (lf 46730922074131) (lf 3178765) (lf 46730922074131) (lf 46730922074131)) (node (lf 837768498751226002) (lf 136354072559706) (lf 837768498751226002) (lf 837768498751226002)) (lf 1053962173398212802) (lf 1908841)) (node (node (lf 120409073901723) (lf 12482723845) (lf 120409073901723) (lf 120409073901723)) (lf 4501275802401721630746) (lf 51133264076869) (lf 68727060930605)) (node (node (lf 15235063971) (lf 1187894) (lf 15235063971) (lf 15235063971)) (lf 4228341815) (lf 121510733439179) (lf 132507192074449))) (node (node (node (lf 1417361) (lf 8255266875) (lf 1417361) (lf 1417361)) (node (lf 15906218149) (lf 109963645616186) (lf 15906218149) (lf 15906218149)) (lf 7896134315035445444742) (lf 8634112179769926238370)) (node (node (lf 30238650343447) (lf 3244315) (lf 30238650343447) (lf 30238650343447)) (node (lf 99517816152213) (lf 138555109113976) (lf 99517816152213) (lf 99517816152213)) (lf 15906611405) (lf 57731139051561)) (node (node (lf 10537361557) (lf 15704563818) (lf 10537361557) (lf 10537361557)) (lf 855786745484361882) (lf 4353827965996922093590) (lf 139104396091597)) (node (node (lf 88255274378863047984037892) (lf 15436226662) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 4722659249834531618848) (lf 68725718605901) (lf 958547))) (node (node (node (lf 1695889) (lf 139104060407996) (lf 1695889) (lf 1695889)) (node (lf 12819226791) (lf 128655746220096) (lf 12819226791) (lf 12819226791)) (lf 128107132035271) (lf 130307766132933)) (node (node (lf 48930482233365) (lf 3227975) (lf 48930482233365) (lf 48930482233365)) (lf 1515577) (lf 14966972615) (lf 1117024664621465828)) (node (node (lf 4228112407) (lf 1105974) (lf 4228112407) (lf 4228112407)) (lf 68723570810925) (lf 9076798001593970114710) (lf 7449960551)) (node (node (lf 56628540203047) (lf 117657945423896) (lf 56628540203047) (lf 56628540203047)) (lf 869298094524989600) (lf 6376087583) (lf 8389599349)))) (node (node (node (node (lf 172037) (lf 7986667575) (lf 172037) (lf 172037)) (node (lf 58827831861283) (lf 16643981352) (lf 58827831861283) (lf 58827831861283)) (lf 112713432342723) (lf 14832771233)) (node (node (lf 10134659219) (lf 70926889525313) (lf 10134659219) (lf 10134659219)) (node (lf 3691421747) (lf 16912449620) (lf 3691421747) (lf 3691421747)) (lf 120410416455883) (lf 131407277777095)) (node (node (lf 1269787) (lf 1105925) (lf 1269787) (lf 1269787)) (lf 66524279021593) (lf 6107603027) (lf 62129722712165)) (node (node (lf 10805829785) (lf 16107233392) (lf 10805829785) (lf 10805829785)) (lf 9298023808194401697964) (lf 14564270233) (lf 62129856913457))) (node (node (node (lf 40134926082057) (lf 136905708339384) (lf 40134926082057) (lf 40134926082057)) (node (lf 3288703013) (lf 12885426230) (lf 3288703013) (lf 3288703013)) (lf 56630687948871) (lf 7181459523)) (node (node (lf 46732801155093) (lf 3293453) (lf 46732801155093) (lf 46732801155093)) (node (lf 33538661834773) (lf 131956697071716) (lf 33538661834773) (lf 33538661834773)) (lf 7315497029) (lf 57731273498665)) (node (node (lf 981886983818403986) (lf 13422862408) (lf 981886983818403986) (lf 981886983818403986)) (lf 105016045559963) (lf 4280059004650550607940) (lf 132507057873125)) (node (node (lf 12013887651) (lf 12886089792) (lf 12013887651) (lf 12013887651)) (lf 4228309023) (lf 122610245066907) (lf 132507057856689))) (node (node (node (lf 1679493) (lf 70926889492573) (lf 1679493) (lf 1679493)) (node (lf 4228259887) (lf 125356808634426) (lf 4228259887) (lf 4228259887)) (lf 8486466157489704943750) (lf 57731139018789)) (node (node (lf 84022336846697872777953286) (lf 3178789) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 103915996881045) (lf 6376005711) (lf 66527500509225)) (node (node (lf 12684894365) (lf 16644087928) (lf 12684894365) (lf 12684894365)) (lf 35738222026781) (lf 119311441748119) (lf 9298240007368016167116)) (node (node (lf 125906229502117) (lf 16107315312) (lf 125906229502117) (lf 125906229502117)) (lf 106115691389105) (lf 12839352759550854397980) (lf 1007667))) (node (node (node (lf 1433759) (lf 8657952831) (lf 1433759) (lf 1433759)) (node (lf 1450033) (lf 13422461000) (lf 1450033) (lf 1450033)) (lf 128107132035269) (lf 1062977070778040516)) (node (node (lf 88520954929301) (lf 3277145) (lf 88520954929301) (lf 88520954929301)) (lf 66524279136309) (lf 1712209) (lf 1117024664621449416)) (node (node (lf 10805829783) (lf 12886007872) (lf 10805829783) (lf 10805829783)) (lf 106115557187757) (lf 48934106603545) (lf 7449927727)) (node (node (lf 1035923583015338118) (lf 128653061865496) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 13624713411) (lf 14967070935) (lf 8389566565))))) (node (node (node (node (node (lf 1335429) (lf 7852433461) (lf 1335429) (lf 1335429)) (node (lf 57727649128487) (lf 442408) (lf 57727649128487) (lf 57727649128487)) (lf 15235342531) (lf 122610245099727)) (node (node (lf 270353) (lf 576527829895462974) (lf 270353) (lf 270353)) (node (lf 62126769446957) (lf 128656283091016) (lf 62126769446957) (lf 62126769446957)) (lf 8560262142083443769540) (lf 1892455)) (node (node (lf 119307817394325) (lf 3342687) (lf 119307817394325) (lf 119307817394325)) (lf 66524279136297) (lf 14027448525) (lf 131407546245291)) (node (node (lf 14966579355) (lf 14362001415) (lf 14966579355) (lf 14966579355)) (lf 139100906021045) (lf 48933972287513) (lf 132507192058063))) (node (node (node (lf 1351813) (lf 2039929) (lf 1351813) (lf 1351813)) (node (lf 102815948431523) (lf 109963242962996) (lf 102815948431523) (lf 102815948431523)) (lf 8412634141899923931268) (lf 122060556337312)) (node (node (lf 12013723795) (lf 3219847) (lf 12013723795) (lf 12013723795)) (node (lf 3691405347) (lf 131955757547606) (lf 3691405347) (lf 3691405347)) (lf 120410416439491) (lf 131407143297191)) (node (node (lf 102815008792731) (lf 10200743941) (lf 102815008792731) (lf 102815008792731)) (lf 105565532881048) (lf 14698602707) (lf 59930565189677)) (node (node (lf 12953329817) (lf 10200743953) (lf 12953329817) (lf 12953329817)) (lf 1564735) (lf 52233044189211) (lf 4169459615997977296944))) (node (node (node (lf 237585) (lf 8389615723) (lf 237585) (lf 237585)) (node (lf 11611234469) (lf 15301640246) (lf 11611234469) (lf 11611234469)) (lf 118211393167559) (lf 15369789635)) (node (node (lf 99516339658901) (lf 3260687) (lf 99516339658901) (lf 99516339658901)) (node (lf 4279896855820162596884) (lf 136354877866086) (lf 4279896855820162596884) (lf 4279896855820162596884)) (lf 14832738507) (lf 66527500754985)) (node (node (lf 2214830101) (lf 14630469637) (lf 2214830101) (lf 2214830101)) (lf 105015911276699) (lf 4280059004650550493204) (lf 130307900350669)) (node (node (lf 55528088969251) (lf 14362001425) (lf 55528088969251) (lf 55528088969251)) (lf 105565935583390) (lf 999920078253801626) (lf 8892402629997261095088))) (node (node (node (lf 253969) (lf 4722929499901061333052) (lf 253969) (lf 253969)) (node (lf 11879702699) (lf 138550948364346) (lf 11879702699) (lf 11879702699)) (lf 3837319124235667931144) (lf 4280113054993776934948)) (node (node (lf 711652314142883974) (lf 3195179) (lf 711652314142883974) (lf 711652314142883974)) (lf 846777897163456660) (lf 14027448523) (lf 136905372803303)) (node (node (lf 8117414157133615939732) (lf 10200743943) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 68723570860077) (lf 118211661586583) (lf 9298240007367613317292)) (node (node (lf 1026919682631049348) (lf 10200875032) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 106115557105825) (lf 139103053766813) (lf 2023651)))) (node (node (node (node (lf 1597575) (lf 8121147479) (lf 1597575) (lf 1597575)) (node (lf 3837138962656239321096) (lf 688168) (lf 3837138962656239321096) (lf 3837138962656239321096)) (lf 1613893) (lf 14967087313)) (node (node (lf 1319057) (lf 8658067569) (lf 1319057) (lf 1319057)) (node (lf 132503030849709) (lf 14362001492) (lf 132503030849709) (lf 132503030849709)) (lf 8560262142083443769480) (lf 4353927054535982596166)) (node (node (lf 119309428072601) (lf 3342701) (lf 119309428072601) (lf 119309428072601)) (lf 66524816023605) (lf 14027432137) (lf 129207851638955)) (node (node (lf 8191210140627843104918) (lf 15301640199) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115557138589) (lf 14564384969) (lf 1080995317913796814))) (node (node (node (lf 188423) (lf 4464643554372395663416) (lf 188423) (lf 188423)) (node (lf 129204361715875) (lf 125356405981236) (lf 129204361715875) (lf 129204361715875)) (lf 1630279) (lf 6913040483)) (node (node (lf 7748434236364146507923) (lf 3350935) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12148170899) (lf 126458467762266) (lf 12148170899) (lf 12148170899)) (lf 981897982156300482) (lf 9076843046387410583718)) (node (node (lf 120409073885339) (lf 12080685108) (lf 120409073885339) (lf 120409073885339)) (lf 1531963) (lf 14698569875) (lf 62129722662989)) (node (node (lf 11208532131) (lf 12080021521) (lf 11208532131) (lf 11208532131)) (lf 4362592311) (lf 122610379350227) (lf 132507192107241))) (node (node (node (lf 630829) (lf 1007707) (lf 630829) (lf 630829)) (node (lf 12685025453) (lf 16643981366) (lf 12685025453) (lf 12685025453)) (lf 127007486173379) (lf 15504007331)) (node (node (lf 810733705035423876) (lf 3227927) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 101716973740197) (lf 138554169589866) (lf 101716973740197) (lf 101716973740197)) (lf 15906513101) (lf 62129454227497)) (node (node (lf 6241361941) (lf 15435874309) (lf 6241361941) (lf 6241361941)) (lf 855787295844221082) (lf 47834326425623) (lf 139104396091621)) (node (node (lf 55528894308389) (lf 15301640209) (lf 55528894308389) (lf 55528894308389)) (lf 4722659250934311747632) (lf 51133398294605) (lf 974965))) (node (node (node (lf 9961593105864873607174) (lf 16980476124) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 11745452199) (lf 119859653066816) (lf 11745452199) (lf 11745452199)) (lf 119310502125765) (lf 128108474425541)) (node (node (lf 1253401) (lf 3211583) (lf 1253401) (lf 1253401)) (lf 4353683833214512447510) (lf 13893198023) (lf 132506789388489)) (node (node (lf 2080595991) (lf 12080021511) (lf 2080595991) (lf 2080595991)) (lf 68723839311925) (lf 9076798002144061571222) (lf 7584211047)) (node (node (lf 56628003282983) (lf 105563317338136) (lf 56628003282983) (lf 56628003282983)) (lf 869299194305118368) (lf 1826911) (lf 1859763)))) (node (node (node (node (lf 873787397950718084) (lf 974903) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1400875) (lf 15435874344) (lf 1400875) (lf 1400875)) (lf 46734412161093) (lf 14966988961)) (node (node (lf 1812111379) (lf 8657969217) (lf 1812111379) (lf 1812111379)) (node (lf 1080961229026328720) (lf 15704342612) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 58829979639883) (lf 4353927053985891008550)) (node (node (lf 7969822186296669536392) (lf 3252619) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 35737953443865) (lf 8855378520966094717072) (lf 1062978719843958954)) (node (node (lf 10625473221738958618640) (lf 15704342535) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 139100905971885) (lf 119311441666201) (lf 1076488969238724782))) (node (node (node (lf 1237127) (lf 136905775456441) (lf 1237127) (lf 1237127)) (node (lf 1053937981860438178) (lf 136351522422836) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 56630151028807) (lf 7181492323)) (node (node (lf 46732801122323) (lf 3195149) (lf 46732801122323) (lf 46732801122323)) (node (lf 1482805) (lf 138553095848026) (lf 1482805) (lf 1482805)) (lf 1679437) (lf 62129454243941)) (node (node (lf 120409073868947) (lf 12483338298) (lf 120409073868947) (lf 120409073868947)) (lf 4501284809600976371738) (lf 51133264076821) (lf 68726792429645)) (node (node (lf 11476983971) (lf 12482723857) (lf 11476983971) (lf 11476983971)) (lf 4228341807) (lf 121510733439131) (lf 132507192074417))) (node (node (node (lf 1679505) (lf 8255135803) (lf 1679505) (lf 1679505)) (node (lf 15906349229) (lf 12482936890) (lf 15906349229) (lf 15906349229)) (lf 8486430125394151096454) (lf 1876069)) (node (node (lf 47832447000599) (lf 3277083) (lf 47832447000599) (lf 47832447000599)) (lf 103916265447589) (lf 8707854109071898132676) (lf 66528037642313)) (node (node (lf 12684861595) (lf 16107044869) (lf 12684861595) (lf 12684861595)) (lf 1548349) (lf 4353854988144777674774) (lf 139104396091565)) (node (node (lf 99517413499043) (lf 15704342545) (lf 99517413499043) (lf 99517413499043)) (lf 106115691421881) (lf 68725718605853) (lf 958515))) (node (node (node (lf 1302663) (lf 139104060407996) (lf 1302663) (lf 1302663)) (node (lf 16040452263) (lf 131954281152576) (lf 16040452263) (lf 16040452263)) (lf 128107668906183) (lf 130307766132901)) (node (node (lf 3246879172297385738248) (lf 3342663) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 35737953558581) (lf 16040714439) (lf 1080992019110461640)) (node (node (lf 6375596055) (lf 12482723847) (lf 6375596055) (lf 6375596055)) (lf 68723570810909) (lf 1777753) (lf 7449960527)) (node (node (lf 88859811084653856798556166) (lf 119856968712216) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 6644342851) (lf 6376054863) (lf 8121131109)))) (node (node (node (node (lf 303109) (lf 16712130791) (lf 303109) (lf 303109)) (node (lf 10994736874783114616866) (lf 16912449576) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 125907571876035) (lf 14564335777)) (node (node (lf 10403094675) (lf 70926621089857) (lf 10403094675) (lf 10403094675)) (node (lf 3959857203) (lf 119861129461846) (lf 3959857203) (lf 3959857203)) (lf 129206509478091) (lf 131407277777063)) (node (node (lf 50031738724379) (lf 1089543) (lf 50031738724379) (lf 50031738724379)) (lf 106115288703129) (lf 5704933443) (lf 68727060930667)) (node (node (lf 12953329823) (lf 16643981319) (lf 12953329823) (lf 12953329823)) (lf 9298023808194401697948) (lf 16711884953) (lf 62129856716849))) (node (node (node (lf 79791760533807327459983364) (lf 136905708208312) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 4094042157) (lf 13422362678) (lf 4094042157) (lf 4094042157)) (lf 98531217785703672605851654) (lf 7181459491)) (node (node (lf 46732801187861) (lf 3326221) (lf 46732801187861) (lf 46732801187861)) (node (lf 29140480991253) (lf 136354743648356) (lf 29140480991253) (lf 29140480991253)) (lf 7315628109) (lf 66528037642343)) (node (node (lf 981886983952621714) (lf 688133) (lf 981886983952621714) (lf 981886983952621714)) (lf 103916399648939) (lf 3394597273064513765396) (lf 139104396091627)) (node (node (lf 15235113123) (lf 13422362641) (lf 15235113123) (lf 15235113123)) (lf 96111964126363120197550110) (lf 122610245001371) (lf 132507057660081))) (node (node (node (lf 1417373) (lf 70926889492541) (lf 1417373) (lf 1417373)) (node (lf 7449485359) (lf 126456320278586) (lf 7449485359) (lf 7449485359)) (lf 1646665) (lf 59930162274341)) (node (node (lf 84023517438318590189256710) (lf 3195173) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 846777897163571364) (lf 7449747535) (lf 108807751488355205487820872)) (node (node (lf 14832378013) (lf 16912449541) (lf 14832378013) (lf 14832378013)) (lf 68723839311931) (lf 122610110881991) (lf 9298240007368016167084)) (node (node (lf 810742502000967812) (lf 16643981329) (lf 810742502000967812) (lf 810742502000967812)) (lf 106115691389089) (lf 14832853197) (lf 811091))) (node (node (node (lf 1695903) (lf 8657821759) (lf 1695903) (lf 1695903)) (node (lf 35737416622121) (lf 117661166649416) (lf 35737416622121) (lf 35737416622121)) (lf 128107668906181) (lf 1062977070778040484)) (node (node (lf 101715094462613) (lf 3277149) (lf 101715094462613) (lf 101715094462613)) (lf 35737953558569) (lf 62127843418185) (lf 1925227)) (node (node (lf 12819112095) (lf 13422362631) (lf 12819112095) (lf 12819112095)) (lf 106115557187741) (lf 66526426882121) (lf 110620845065368920025317422)) (node (node (lf 126455045701766) (lf 131951596797976) (lf 126455045701766) (lf 126455045701766)) (lf 14161584323) (lf 14967070927) (lf 8389566549))))) (node (node (node (node (node (lf 1597573) (lf 2023543) (lf 1597573) (lf 1597573)) (node (lf 57728185999399) (lf 12482723880) (lf 57728185999399) (lf 57728185999399)) (lf 14161633475) (lf 122610245099679)) (node (node (lf 401425) (lf 576525630872207422) (lf 401425) (lf 401425)) (node (lf 62126769446953) (lf 131954818023496) (lf 62126769446953) (lf 62126769446953)) (lf 7969930299079227113608) (lf 61029942616103)) (node (node (lf 119307280490633) (lf 3309923) (lf 119307280490633) (lf 119307280490633)) (lf 66524279136281) (lf 14027448521) (lf 130307900137643)) (node (node (lf 12819095703) (lf 14362402902) (lf 12819095703) (lf 12819095703)) (lf 139100906021037) (lf 66526426865689) (lf 132507192058031))) (node (node (node (lf 1613957) (lf 4722911483303528562776) (lf 1613957) (lf 1613957)) (node (lf 129204227498147) (lf 12080283700) (lf 129204227498147) (lf 129204227498147)) (lf 1026930679425286276) (lf 122060287901856)) (node (node (lf 14161207443) (lf 3227907) (lf 14161207443) (lf 14161207443)) (node (lf 3691405331) (lf 136353804124246) (lf 3691405331) (lf 3691405331)) (lf 129206509461699) (lf 9076870068535266394310)) (node (node (lf 120407194837147) (lf 10201636888) (lf 120407194837147) (lf 120407194837147)) (lf 136352328261812) (lf 14430134467) (lf 68726792478797)) (node (node (lf 7084274890716363292816) (lf 10201735192) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 35738356244535) (lf 4501428942933745877066) (lf 4722875450107926020144))) (node (node (node (lf 368657) (lf 8389615707) (lf 368657) (lf 368657)) (node (lf 12684992683) (lf 15435874358) (lf 12684992683) (lf 12684992683)) (lf 127007486189767) (lf 15369789603)) (node (node (lf 702645114753925252) (lf 3293455) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 4279914870218672078868) (lf 138553901154406) (lf 4279914870218672078868) (lf 4279914870218672078868)) (lf 15906480331) (lf 57731273269289)) (node (node (lf 4093911069) (lf 14630821978) (lf 4093911069) (lf 4093911069)) (lf 105015911211163) (lf 1761367) (lf 130307900350637)) (node (node (lf 55528894275619) (lf 14362484822) (lf 55528894275619) (lf 55528894275619)) (lf 105565935485086) (lf 990912328639266970) (lf 1085498367919390896))) (node (node (node (lf 385041) (lf 4722929499901061201980) (lf 385041) (lf 385041)) (node (lf 11879702695) (lf 109964048269376) (lf 11879702695) (lf 11879702695)) (lf 3837319128084159971336) (lf 4280131069392286416932)) (node (node (lf 963853893275631750) (lf 3309867) (lf 963853893275631750) (lf 963853893275631750)) (lf 34638441930791) (lf 14027448519) (lf 132506789404873)) (node (node (lf 1302559) (lf 10201653272) (lf 1302559) (lf 1302559)) (lf 68723570860061) (lf 122609976533143) (lf 1957999)) (node (node (lf 1368103) (lf 98966247473176) (lf 1368103) (lf 1368103)) (lf 106115288670369) (lf 16980353229) (lf 2023635)))) (node (node (node (node (lf 1335443) (lf 8121147447) (lf 1335443) (lf 1335443)) (node (lf 3837174991453258285064) (lf 14362001448) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 46734143692867) (lf 14967087265)) (node (node (lf 1450129) (lf 8658067521) (lf 1450129) (lf 1450129)) (node (lf 132504104607919) (lf 14630469716) (lf 132504104607919) (lf 132504104607919)) (lf 8560262142083443753096) (lf 4353927054535982596134)) (node (node (lf 6789122479188201341064) (lf 3285391) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 31339638497305) (lf 132505178579145) (lf 1071986469458690250)) (node (node (lf 1318945) (lf 15301927012) (lf 1318945) (lf 1318945)) (lf 139101174472885) (lf 16711885015) (lf 1080995317913796782))) (node (node (node (lf 319495) (lf 4722911483302723125304) (lf 319495) (lf 319495)) (node (lf 129205167055019) (lf 126455917625396) (lf 129205167055019) (lf 129205167055019)) (lf 47833655337027) (lf 7181475939)) (node (node (lf 1220629) (lf 3178761) (lf 1220629) (lf 1220629)) (node (lf 12550824099) (lf 128657491050586) (lf 12550824099) (lf 12550824099)) (lf 1053955576194228418) (lf 9076870068535266164902)) (node (node (lf 102815008776339) (lf 442373) (lf 102815008776339) (lf 102815008776339)) (lf 4501284810151336230954) (lf 981902380672499858) (lf 62129722662957)) (node (node (lf 11476967587) (lf 12080783412) (lf 11476967587) (lf 11476967587)) (lf 4362592303) (lf 122610379350219) (lf 132507192107217))) (node (node (node (lf 9887797121271134814212) (lf 1007675) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 15906250925) (lf 16912449590) (lf 15906250925) (lf 15906250925)) (lf 127008023044291) (lf 15772442819)) (node (node (lf 1237015) (lf 3277079) (lf 1237015) (lf 1237015)) (node (lf 103915996995749) (lf 136355548954736) (lf 103915996995749) (lf 103915996995749)) (lf 14832738501) (lf 66527500738633)) (node (node (lf 6241624093) (lf 15436128358) (lf 6241624093) (lf 6241624093)) (lf 855787295844155546) (lf 4353854988144777773126) (lf 132507057823949)) (node (node (lf 55528894341157) (lf 15302008932) (lf 55528894341157) (lf 55528894341157)) (lf 4722659250934311747616) (lf 68725718605909) (lf 1007733))) (node (node (node (lf 1302673) (lf 16980476092) (lf 1302673) (lf 1302673)) (node (lf 12819226795) (lf 125357211287616) (lf 12819226795) (lf 12819226795)) (lf 128106595147973) (lf 128108474425509)) (node (node (lf 18143619768341) (lf 3277119) (lf 18143619768341) (lf 18143619768341)) (lf 4353710855362368028694) (lf 14966972619) (lf 136904835899593)) (node (node (lf 4228112411) (lf 12080701492) (lf 4228112411) (lf 4228112411)) (lf 68723839311917) (lf 9076770979996205891734) (lf 7584211023)) (node (node (lf 56628540153895) (lf 109961363914776) (lf 56628540153895) (lf 56628540153895)) (lf 869299194305052832) (lf 6376087639) (lf 1728691)))) (node (node (node (node (lf 1089541) (lf 7986798679) (lf 1089541) (lf 1089541)) (node (lf 58827831877675) (lf 15704342568) (lf 58827831877675) (lf 58827831877675)) (lf 55531042054213) (lf 14832836817)) (node (node (lf 3422724115) (lf 70926889590897) (lf 3422724115) (lf 3422724115)) (node (lf 1080969475564863632) (lf 16107044948) (lf 1080969475564863632) (lf 1080969475564863632)) (lf 58829979607107) (lf 128108608643271)) (node (node (lf 7969822190145161576584) (lf 3187075) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 66524816023593) (lf 1728595) (lf 1071985919098699946)) (node (node (lf 10625612834976808796176) (lf 15704580202) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 139100905971869) (lf 136903762043033) (lf 1974385))) (node (node (node (lf 1368199) (lf 136904835801273) (lf 1368199) (lf 1368199)) (node (lf 1053944579064430763) (lf 138550545711156) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 56630687899719) (lf 6913024067)) (node (node (lf 29139004497941) (lf 3244301) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339638579237) (lf 126459138850916) (lf 31339638579237) (lf 31339638579237)) (lf 5436448837) (lf 66527500755045)) (node (node (lf 837756402579759250) (lf 12885426181) (lf 837756402579759250) (lf 837756402579759250)) (lf 105016045559987) (lf 48933972254741) (lf 68726792429613)) (node (node (lf 12013854883) (lf 12483436602) (lf 12013854883) (lf 12013854883)) (lf 4228341791) (lf 121510733373595) (lf 132507191877809))) (node (node (node (lf 1286277) (lf 2072701) (lf 1286277) (lf 1286277)) (node (lf 8707709976289488486564) (lf 117660227125306) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8486466154191170060422) (lf 59930162520133)) (node (node (lf 47832446984211) (lf 3178785) (lf 47832446984211) (lf 47832446984211)) (lf 103916265447573) (lf 1695823) (lf 66528037642281)) (node (node (lf 14832345243) (lf 16107217008) (lf 14832345243) (lf 14832345243)) (lf 35738222026805) (lf 4353854987594686316566) (lf 139104127590605)) (node (node (lf 125905692565667) (lf 15704662122) (lf 125905692565667) (lf 125905692565667)) (lf 106115691421873) (lf 68725718556749) (lf 1007735))) (node (node (node (lf 1433735) (lf 139104060407996) (lf 1433735) (lf 1433735)) (node (lf 16040583343) (lf 136352327729216) (lf 16040583343) (lf 16040583343)) (lf 128106595147913) (lf 128108474179749)) (node (node (lf 3246879176145877778440) (lf 3178833) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 31339772813353) (lf 16040845519) (lf 1117020816129425608)) (node (node (lf 6375858207) (lf 12483354682) (lf 6375858207) (lf 6375858207)) (lf 95507501207548606221221916) (lf 48934106603593) (lf 7449960495)) (node (node (lf 127005338427555) (lf 125354526933016) (lf 127005338427555) (lf 127005338427555)) (lf 6644359235) (lf 6376054815) (lf 8121131093)))) (node (node (node (node (lf 565253) (lf 16712130775) (lf 565253) (lf 565253)) (node (lf 96218878664867) (lf 12080037940) (lf 96218878664867) (lf 96218878664867)) (lf 125907840311491) (lf 122060556402896)) (node (node (lf 12013707411) (lf 3162371) (lf 12013707411) (lf 12013707411)) (node (lf 3557187619) (lf 125358687682646) (lf 3557187619) (lf 3557187619)) (lf 120410282221763) (lf 135805324288167)) (node (node (lf 50031738740763) (lf 1106053) (lf 50031738740763) (lf 50031738740763)) (lf 136902151184565) (lf 5704933395) (lf 62129722712141)) (node (node (lf 106113677893785) (lf 16644104312) (lf 106113677893785) (lf 106113677893785)) (lf 9298023808194401632412) (lf 136903761928345) (lf 70926084186161))) (node (node (node (lf 79791760605864921497911300) (lf 1121531562716496056) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7315234853) (lf 688182) (lf 7315234853) (lf 7315234853)) (lf 113812943986883) (lf 106993846205060452603936802)) (node (node (lf 86321931657363) (lf 3162383) (lf 86321931657363) (lf 86321931657363)) (node (lf 2213861519564692815892) (lf 138553766936676) (lf 2213861519564692815892) (lf 2213861519564692815892)) (lf 3984911095072614334532) (lf 62129454243913)) (node (node (lf 1286173) (lf 1089620) (lf 1286173) (lf 1286173)) (lf 103916399648923) (lf 4280059004650550607892) (lf 132507057873101)) (node (node (lf 8338730055520019054755) (lf 13422960712) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 106115691405487) (lf 120410684874907) (lf 132506789224625))) (node (node (node (lf 1679517) (lf 70926889361469) (lf 1679517) (lf 1679517)) (node (lf 4228243495) (lf 128655343566906) (lf 4228243495) (lf 4228243495)) (lf 44535120453701) (lf 4280131071041755430980)) (node (node (lf 118207768879251) (lf 3227941) (lf 118207768879251) (lf 118207768879251)) (lf 846777897163571348) (lf 5302214727) (lf 132506789404901)) (node (node (lf 12684861589) (lf 16912523388) (lf 12684861589) (lf 12684861589)) (lf 33539064504365) (lf 135804653084887) (lf 8855504637150434525356)) (node (node (lf 1026915284114751620) (lf 16644186232) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 106115691323553) (lf 16980353243) (lf 811059))) (node (node (node (lf 1695919) (lf 576527830432464990) (lf 1695919) (lf 1695919)) (node (lf 62125695688745) (lf 119860189937736) (lf 62125695688745) (lf 62125695688745)) (lf 128106595131529) (lf 1044961022799544484)) (node (node (lf 101715631349911) (lf 3211615) (lf 101715631349911) (lf 101715631349911)) (lf 35737953558553) (lf 12396576851988690042896) (lf 59930565173291)) (node (node (lf 14966595743) (lf 13422878792) (lf 14966595743) (lf 14966595743)) (lf 139101174472891) (lf 48934106505241) (lf 132507192090855)) (node (node (lf 126455515504774) (lf 136349643374616) (lf 126455515504774) (lf 126455515504774)) (lf 15235326147) (lf 14967070879) (lf 8389566517))))))
set_option maxRecDepth 524288 in
private def p2474027 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b2657c42d0aa532b606a8552995703541764ca985360baa653c84b0ee632961d68b4c99470bec4d94ca1816e0b0a64fc0bb174d3276405882c9937079c34748b39166013a64cc091011e1acc3648c86992f07345b24c958f8a276a649c35510cd32461b18866991f146405d853e991b0c6441548a1874a0d2a44fc8a1113d322e21b854e99130c1c4d94c878f96276a642c0bb0585320e3908ba299031c744314c6d891226fa5d1c4170cbd24462928ba2918f01b43be88c7120624422d4c7f1080e31b42d9886c892f085c10d85a90b4e0474090849709262c4263fc8950752221263ec0bb039a0c3c1624c7b8e42197a1cec3fb098610a21cdc39d00ba0e6a5ebc51117ad31e605280e497230e4c5c84c77899a132433d4c758a4a17aa639c78703ee1aa2637cc6f0bce1d5c4364c6f974231ba638c1a30bd2188a637c86d10de17a45c84c6d967a12b2617c451185d31ae26980630bd21d8a634c4cf0845319e4108013089e1a9c356878703f131962c78a9e98c716642c78a7c98c3133c2144c47988e318450586cd1501318636c86cb1425317e3c387c898bb023404889c70b1e189a62dc05300aa02443b187ca988f311c55d4c4f98961d5c3ac8c4e98b3315c3598c51011e02444df87cb0da61d344e74c578d660094013893b0d8e1b4c62ac94f1296314e320867e98a3312c3aa8753189f2c740318c4d872621c2625c86d10de0e4458e4c49861e00ec07c4c47950e1b4c50c4c4598862a0c3698a1498871ae435d8a0a988305ec0c383ee963b179458e4c3f834a045a61ec59b0c4d30ee1c782de9873111c3534c37862e20a261ac7cb186709ac3e04ba9927a15e43fb8ba89863213c4414c2f8f0a1a9a616c6b3105130ae3b3887e9853203c4144c27901a20a2612c9510e422522611c25100c530863688828983f0eb44404c1d8dae20a260dc32110793066190883a982f165c41f4c1583de304e1d682e8982320546064c0f83de10dc3484c0d875a220a5c2c6b30dca1bac5c248ef80da0ef4462890f11dd302e28284d498130ea44414c078eaa30161ca886e980710dc3464c018c861fc2439c5df10e52ffe1898bb297fb202441544dd89b613725fdc2a906f20b72482c80f1055232648288ad80da22b44644bf986c60cc25fbc29d171d2db63ff8b6c97eb1fb43884bf3874a220a5f8c1350b912f062928bc0970b25345c2894897df0bcc40f883c97db0fe422a4be190222f825f5c38510e92fa609a835297cf1d3c0314be58d8a20a25f1c38f10e12f863bc887e97bf1db443f4bdd911e220a5edc36d079d2f6614383d0970b007c00e8b8497af1d3c3e54bbf8ea62efa5eac76d17a718b43464bd1886e19a631686908cc7198c3e88668979f0a1c1094bcd89ea1f225e5c4490d4d2f261398080978f17c43ba888889bb137443f4bc5863e20f25e1c5ed10fd2f062fd856c977f1d540314bbd8eda22025ddc6f110711a563b9869497730a8c1744bb5901e22645da4bb783160f1a2a2c88309c6220229ec53d0fa615125dac7f31055234648c88d097671fe44154bb18ede21fa5d7c38506992eb6406882a975717bc4414ba9803e006c5d3c5190a812e961ae88669747181425485c897431d640314b9f903e2df25cec5ed0ad92e6e28986269733181c2b94b978ece1aa25cac4ab0b912e4e2f6888897230e440314b8f803a006c1624b8d885a11925c5c891105d2e263fa882c970f1fd43324435886a1a325c2c62d0cc9238e48a88e28593201416242bf857e1f541644b838dc220e25c0c74310dd2dfe18f883a96fb163c41c48f3922a23ca5bdc7f710592de628d854096ef0e3c1f94b758dca20e25b9c38f10dd2dc641084490dd2164c35687eb0add2dbe3fc882c96db0a741b182c096d7222c4144b6985360bdc1624b67899e018a5b2c801082e19925b1c62d0cc12d862ce883c96bf21445aec51b0fc52cf62628b3c96b719fc33e84d10ea2018a5acc67f0cfa13442114b4989ea2d225abc2310e2d2d563fb882696a71dfc38b4b51903a1fc25a7c88b169b20244404b4b8e422d1a5a4c27701012d1e3ff836d111e21925a2c4c70492018a5a1c22b06a52d0626385c6967f07bc3474b3d898e21b259dc7ef067e170a59cc64d0fe12cde38d865e95e72bcc0004b35860220a2599c0a50fe12cc61a6818b0b852cbe09a85c2965b03541754b2b85e62ca60f782e8964f03542a84b258c921fc2591c4170aee14ea590c1dd0d012c3e00081cf161d2c7e296852b00292c762f1806296370e245844b198e221c5c12a84c700c5230613981be916b2304452c04f114a22d258bc7690d1d227e44f8000962b193c2558714962702f4588c001161f013c44f891711652c363648660961701b427f88bf122e23da584c74b0e92018a583c2a906f20d32582c6bd104d2c0e40a8b018766220257fc72b15fb0db44324afb889215a257cc8170d192bde21f8af5894a102a579c06d114624644604af1918201b2577c2a30fc520c61ff83fb0e1d20be41887cd105d2bb6293852900292bae35e880b10512ba63fa86c910512b9e3fb882a95cb0c3451d4ae395be28ec570c31714092b7e182830114112b7617982dd15b72b6451d830d143d2b6617d830114452b5e56b8abd158a1ad45674ad795ae2adc35e8aba95af1adc3648ac295ab209c3fa87f71521) (ReplayFast.packedGroup 6 0xdb46b4c7ff10cd359e3b48d658c6a1a326b1c29b058135860f7820a9abf1adc4144d5d900607345b14d5b839a200c1604d59839a19926abc59718353556048808f0f91354e048808f0dca1f2267bc84b19ed353e37087929a931c6432f4d2d88921ba42c9848c999f164c41f4c1581760b12442c62d167d16a66968c15138617b42e5860b0bf6272c28d884d199e277c40f883d107216a44e98885135e35246a74d51882e14f26a7c9d3139e18b440288111a9b26cc6a5c29b0fc5352637786eb137e276c4d98805109a146c68a89bb0646269c6a3c0bb1a83161429f4d15912a3042442c2f318362f144d989a7137626ac44289cf0dde26fc01d8d14910b0eb4426851b100222144ed86f1137e34e620b8aed8b0a14ea442c76d112a22122d4c81f10721acc41e884d00e6258c49186e90dca1b844df89db1356273c69c87190e36275c3248d4105321fc42d48aed0e2a08c44db82a313653506426883d10721acc37489bf0dca276c4d586e1139e34e438c886f06aa0bcc6a28d41135d35164008d43839a0b026a0cbc5136626ec1d688951a7f0a1c1e64d399a7226ec44a8c11136534ee20b86629a73105c18f89af1a5f07343314ccf938634b460a85fb1396146c4268d2f135e182c4d982fb053620243fb8ccf0b0626fc69c88291122276c69d86e70dda274c4e78d3d8c5a1f8a69dc091011e022c0398071091a1f2c3e484490e7a1e5269cc09101161acc246844913a61b144d54ccf90120244047882d10561acc44889db0f961d3466789ce9a6f1fdc6994d358c921c3a697cc150bf6272c4e1860b1a5a172c40487f70a36023c04689b31a6a34bc44988911376276c1c7886f07e626ac3a6831d139e269c3688d338b0e20b2697cd3510121fdc6998d2e9a6b023c04682f306022ddc4dd4d338fee0244046808b105220ac3598583137e12342478567081a0444698c0af0a8532363fb8587191934be4158587134d34b660a805500a217ec2f54d2b9a1626ea645c817191534a628c8d009a4f014c49181b103b9194e00780110ca534963598c869a47103429d4d21902e347e28c8c8a9a1b0244045807312c60154491845b0852122260ac60b1829342e4498bac982b270c4e38c1513be342c2e58d0d134e271c2bc880d0fee01cc03786090bbe278c4458c891055346e66889ce9a1b15e43fb808d0116343260ac9c30116342c0468c15022e269c4e38d178af614642f68cdb964e26ca60acd0b138e270c2f685cb011a022c1798cdb135e345c4d38111064602bc4d989ab1376206c14d8d1b1072207460a89d29a37270c40289c71a36273c68ec1cd0589346e37789bf1a3315dc6774d1799b6341c4d74b2790362c9a66dc51919b60c844d989a701aa15ec2a84d158d661b8437589d313b6344e0f78d0f850e0842685c0cf1386271c28c85ed1a16270c2e585ed1a1e26bc40289c71a26269c2bd8c8e9a2726bc06789c7011a022c0378963136603ac40d829b013604641798323137634461d682ea9a1f0234045806f12c6344468789df01d20c8408c4d0f819e343c4e34d1180de258c04d80ea9a1f15e428c880d0aa1343668481109a0f15ec6834d0b93be20342bc85509a1302bc6774d07900a323a682c73d0f8d340e14387a29a03105c29d4cff8ece1f1267ec355058133ee3908660990f316c4eb862f0cc21c6c64389da99f3146429d4cf78ed621fa67ac52d026d33ce3178cf18e361982643cc5b13ae18bc33089d70122023c03980710e32321c37287950f8d33be28c853e99db14643f14ceb8d661b9466389d298db024404586b30da631b2673c5df10e1337e304862499af146c29f4b0d8fea2c3266ac4af0b91331e21b8cbb8ee61a32659c4170ccd316e0e08cc713be335c66f89bb18b626ac0e689af19660aa417082dd015e0e142c789e3138e335465d89a699ab1fec2ba859f138633944df4cb3935607344d789bb0aea26dc65980af0b1e271c66a89a70b3e270c4df880119cb146466ec4170a8133564dd89ab136e32cc057858f138e32ee18a8ce7196f03544d94cb38382023404582e1053226cc17e83a705d6033c08789a71976335262dccdf1376335c66389df05e633744d783211366269c62d89b7074e0a8c17580d519a9316e66389df19ba26bc19089a7136626ac41b82f303820aa467289c701aa339c05782e318b6103465b8cb299cf15d407a803b19b1316e4eb8c870c5e1954047838513c6316c3fd89db0d9a197a672ccc70b1e277a66fccc713be339418f8cde99cb070466389df19ae26ac0e689af17f626dc047808d07e20e946728ce7136533a6446888099cf0a8c17483030b3a269a672c3a50406163c2ce89b3138e269c671c0d519c30a8c1754cdf935e33760e689aa99b7206c4d94cd98b3226fa66bccc713be204c66ac58f138d334e36689aa99a31fd440586b7104d331e2ba8cc6999f1b444d54ccd874a0ecc1f7837f136d332e3b9868e998f26ac663880f1365332618d882e998f1fd4368882d060a26ca662c411085e119265dc299197626ca661c3a705d533063908864997f18bc39184190cbd32f6372883a99770e9c5964cb9815e0b82643c091011e1c6438d8c86996f270c28c85750122022c41b8489136610b440d8552996b164c659c9bf082e270a658c7f50c5e1c6c364865e9147246445148b5916a)) (q (ReplayFast.packedGroup 6 0x3a961dc88b49d47053416148bb809e240c45d4ea18bde14842a74e9f8fde0d3274ec8451d371c744324e998c3a1f2a74bc7c3099a1f2273cc29b1036035473c4e95903e3a4e2c7883c9d23165c41e4e8f8e561e82730c3551cc13a360d183ee9d17210c43248a3914600025facbf506953a26117834a9d0f38ec4384e8586fe21ba741c59f10813a062c0882c9cff06941f84e7d813a054c06541e3835e078a73dc1b7036a0d2a73cc2f905d939de06a89f09ceb1db45494e73903207c431c868e9ce308c41a54e6f8fce15aa736c4cd090d333e40f8cce9cd7207c41f4e69883a19ea733c4410ad1399629287f09cc70674099818c9cc31cac4324e5f894e102a72ec521151d396e28987c89cb3108433d4e5786a60d2c0aa8b1897cf1c64388475d8ea22f9a3adc75b00c21d7272ac62d10221db43474e538d9a340a728c2a307660cc2727cb03110239361d48a3a9c9720544098a409c9328e440d8a569c8f204c5504e4580be01743af43c58b8209540aa8b3d00c50f0e1e2807b0785390e1dd8e418bee220a71fc891105138f606a857f0aa538ee2f385e900c538e602f80610731357e40587f51abd38de17082dd02be031a71ac8191c6718d43f14e3194be0d745394b5996b238be013867e9c5b18b45d14e2b8c6a1a3a714c2a31c4f0e9c1744e258382083a711c8010a7538861518e1f90322ca270ec4171c3700ec2324e1990321a3270bc6eb16f92f2601b8bc89c2b20643f14bbb903e164c5dd4e138dd61a0a708c5250b85383e05d80f89c1b0a7414d8a389c1720144018a909c13061c2b94e078022004c6dd4e058b86171420384ae9c0718b43178ac09c03073433048bf922e22fa6ffc3fb095d37f62bc8b54919f274c6de89e3163e277c4e787f518ba20342e5888b1086270c2bc88cf1b6b1fd441348cf8d661b246da89da81b701b406d88c5121e233a6fdc29d058137e640b854e9bef07bc3494df58ff61ffc4e789af1be71bac5bf4df185362cb26eec8451bb937be42188629bd70a1c3d54cb78d6a197a58fcc5d163e274c40b85a9012202344e185190c4e15d42ce8599134e26fc21b8cb70aa5379e44d8ba4991f16cc3f84b1f8b5202440468b1f137e16643134b1f98ba16a464780510bbe278c42189c30a32379c324881d0a8e01c4029896300e6172c22e85771bd61dfc4ed888d1bda273c3fe8091011a189c2ce89a71076248c4b1853f0a7602ec2068b1f135d37b63fe8d729bd7192440e86a708a6004c29584ab0e2e17241198de986921fc26f3cc5d0b961b8437489cf137e36f44f187fb138614645914c8f93ae323c35986e10dca1ba44e789db137e18bc38d89c31bcb20045d14c8f991e35b640e88389a4b1ff44314c8f80a2177c6f28d250c82273c4f187fb0b32323c4df8d6d13b537966f289c29a4b36f44f18de70dc2273c3fd8d249bcf36f4647805500a636f43b089db13c6207403880730f221a9c62e854712c601cc2cc89c3137e114c3fe83f90cf6273c6b6c6cb190d323e40e883b13c615d462e85cb0b3a270c4d387fd191e35b44d7888f063e26ea58fc67f059a076458f87f09bcb1b844e788011a49378e17c82ea9bc3213c5814ddf839a2da26eec72110c5374e38685c898bb374c4ef85a918b935ae4218d6a9bb718b435d8d589ba7271c6de8dd29bb31b6c4d54dd7911637563f98bfc9ba7278c44587f3101216a4048808d1ba620ac2ba86269ba726cc2d48091011a0c1c4d385910c4d334666889d29ba300440518cd49b9f212c4404dcd8e1a0d4a6e5c76d0ed6274c32489d69b9302a409b4dc78ed21a326e2c3571a89370e4108011089e03942b94dc18c5a1cac5d14dbf8b06270a6dec5df00a136ee15987f0999b33344d94b75903a2dd26dcc9d30ee6275a666c08f011a33326dbc28707a52f5635a881117a936d64318091011e1c6439087c50efe275a6d9c767110136c61548c009b5f1b843544dad8cde1fc26c7c091011e363a028c0510b5236ae048808d0c4d369e36a858316a9366e15687f088c31d34048808f0dd61f2a028c9cb0b52014402a8461138e31744ef85eb0b9615d44e1858d137e16444d38d990a36369c4e78c891012366c4ed88911055366e4048c890122023c3a68d9b0f9536a61d488809b4f15d46804da59002340266dc2ff05d5118623089df0b3a269c4e585210aea17bc66d4b77811e023418f8b769b47003c009852e88c3272c2f784609b431bb43e54d9f8c5e1982461c8c300d9367621b85529aab1b5441344619b32272c2ba884d08c22eb46cc880d0aea2244449888b13b626ec4f18d551b371acc4164d558122023c04687cb1aaa21ac3b383ef074a2222651c6df0cf511866cc85751396023c04685cb05e6366c4e18c89134e166c4df8461112626ec1f9838f194626ba230c521101a14ec2a7846116a9366e02880550bd536663fb89c29b2f322c4e94d95871e364e3a6886e9b231dcc43f4d8f8e9a1f1a6c6c3b31105362e3fa86609b130e941754d87802204d466a4c81908a32026c2c2f307d22b8a6c1c7ef09562c541a485c89b0319ec34d840a9aff211c4334d7d908e218a648c84919212ed61808bb4974b21245d24d7b8fe635e62c08bac9aef07341074d758076083a6b6c8430122023c6b64d738e56218a6b8c7930e1d35be154834c9adb1f2c38c88629ad7) (ReplayFast.packedGroup 6 0x3dca090c12116213dd61878dfa9ee71ba441c4f718c5e1f8a7b7c9cb001a002400589029edb0c8c41e4f6b90262a327b4c813153d3d9e436887107262c22466c8cd11853d960f382109ec72cf420584d1099e21b27b0c4190a753d7e1aa8dfa9ebb3d741828311143d3d7650182fb14093d6e188882a9b870d5c6e14f59909e213452c4f57909e3c767268f1c9eab088c3894f5389d213cc2464f519e6210142b74f4f874e0d741e64f4d8462395a2aac0d50aa93d2e7a58a05063627a27a5c307060a27927a4ca490e4229127a3c809104d3d160c281389e8709c413a81be9e8307dc3584f3f949a36345314f3d84623acc3884f3b9d661c3a79cc07f09de3cde38b8b8b04653cd637386a69e6721244228a5e9e6300e401a856e9e5f06240744f2d9b1a27a2795c4f308b5332e31a881119953ca603e84f301ca15ba793cf1d1c9a36344088a469e4b0ea41d98a3a9c9b220c6c68e4c9e4736345258cf714913c860c281369e3f380c63d4f1d94a2304451c4f1b923e243c78cc62f0cbd3c167828ac90e422aea717c0251c5d363640a8d8c9e2f009401182e09e2b1944789c2ab0fe13c460c480ea9e1f192c3534f0d8d9a1b5c55e4f0b85be0b9415581de8087022c0214f099e0e281417f89e49e0f0c5417e89e89e0b1c743958ab89e0729147778a1e9e0327d406a8a429dff193c32880149dfb0a541278efb84861c4277cc05f026d3bde012802305c93bd601c80370d6115362a682ec9de71c3c5c587649de31a044d1c1af1345309e36b8c269ddf07345b64eed85c20b7c12881de9c5b1ba441f4dc3853a0c246a14dc1874e0bf41e64cc18956102a633c6ef107d2e2e38782490e2d2d7e40c899e934709140ee499f85460e9c17e8b289337072c5b1499790022d7a4c9c8011c59263e3258c6693171af45c549878ffa37024c1c5271b8525fe2bb8d2092f7226c57f4977908a330234ac8110d2925ce3f98b6a802b255c00a496f928625da4b5c93f12e5259e49c896e92c724c44b5495f92be259a4b0c95b12c5247e4a98960923724ec48d4919925a246248bc927122d24564a78914921f252c487490992522422483c935120d240e4a389028103248c04048f1924623c2472c92111c900ce01080328053247401448e1802e23820f1c02503c5010e01080428083008402040198106006201fc083007d00660158018807f00ac01f4081923e0202006c00d0101002e0058080801300240404015933600524bbc987002925ce4c1801492df25ec00a496b92e600524b3c9a30029258e4cf801492c3265c00a491b92fe005248cc96f0029245e4b38014922b264c00a490f931e0052484c96b0029241e4bb80149207262c00a48f192c60052472c961002901de03b801480eb01d400a40398072005201bc037002900ce0198014805300a400a48e19236005203cc079002900d601a8014809f23c4027400191e20002454c903115101b6487806c9157243c45548a7922a229a46fc9151211237648a88de919b245446648b1922a22c2462c91911c922f648c88dc9173245c470463f920e18fa036c8c500d9013e45e804e916f22dc02748ab9172013a000c8ab000122a64548000914f229c0004b578ca22d5a24bc853092d3bae40c869296bf18bc5af4ceb902633aa716c6b91c5936063258d8098cf00346334dd18a5a37426e0c6bf1b813ba644b8ae89a6f0c4c69b4dc3801a370a6c3c52d1b0d2bfe3fd8afe969721145a54ea78ffe3a9a721c8151c853ae63218eb89c7f202471f4e55903638f263fc84f18fd33063fd8cc0994f224c65346958c6a1a525b5c80916d5357635a8e5499231ffc6484baf85522eba65fc6bb1ab931ce3268c7296a7200465f40dd805a0372144c087051113fe3248b52832f02140cb4195810a06520e8c01d03a1074e00e81d283eb00bc0fa443d806210f201ec08909fd006600c803c8a030224280403f803200fa5a3c843168d2d3e4218b4e999f1bbc66741e3848a078a773c31f17f52fb601c8bec98d3009c6344c61804e318263cc03518f1116e01c845a88a700e422944578072115a22cc03908b1115601c8454884f009c21340438066010a28ac0910a29032601180c8818f008c06340cb8046032a14ac08f05290a4e0478292852f023c14b41a7811a069a020c03300812d2601c8b4881cb00d407240e9806a03a2073c03501cd07fe01b81fe83f300dc0fc40eb806a03aa211c0270845033601180cc83cb00940f241fd806e07f20fdc03703f510a60138428884b009c212442b804e10aa0efc02503bd078601281e083bb00940ee4e7d804639f26ffc4c31bfd0e76013839c995f0bbc17581e70fc232bc3574ee58c861d1433e4ee380c20e8a770caeb15253b7e25485c09dbb0e944404edb8c4a187c0d285a09db310dc2f785211bf13b5e39e886e9dab13dc27487c89da71f0c27587ca9da31fe45754ecf895219243c4870e9d9b12a427c4ecb90862202764c3f90d593b1e224858d09093b16382867c985f20846174ec38bde21fa5e5c82117953b0641087f09d7f17bc5474ebd82a20fb275dc41d08153ae63a2870f098619ea75bc18506993ad62908a8c9d671cfc3a080629d6308a41a54eaf88a213e245fc8bf00d93ab624e870e9d57092411a4d65886e3592754c4c30d010986131826105d13a9e05b83750585))) (q (q (ReplayFast.packedGroup 6 0x284c3648a0d2136285c3b5871b0f42427c5a98b0aa15f16346388929135631ba854c929135628742f78a11189e284c50686c90af2209a7d9ca191f66284c3648fa4a11f3d9c2f4909aa0f7180c30088d09f67286449489ab211e3e5a7cdc40d015e15027cbccf7142d3cfe7d98f971f663e6c83d8f3f207e2a2436c9097153242a455e81cd215e2b2c3178b64a15f2a2436c89df12b63ffc55985f30be227744ce8959215b213c84890ab95e240dc83c509186be3f3c84888a4a153277c4ad908f1596429e3b590a59bc22932480c58506be3f3c48050a3805600bc6bb898ca143022404387a8a13f213c1da907897431d5c5d0509d842607344e649cb811a02444e585df0c4942667fc8aaf12a6313a84bc2f7149941c667b8aca9ff3423c3218743004a009c3404dab9b56023404885a90c513e6e5678a8706223e6a7d9cfb320e241ea7d9c29d212e17b484c903f12b6277c5698fb3154e16346388ff9157a3c340e6909b19e62b2a7eec5df1fb93fe6553858d18e2277c4ad8c6e9f6717b42f78ab30bbe3fe454c81cd213a166c7d9509d839a188c0d28fb39f6627fa84dcf671f7a0e4471d50998bda2b3c56889db12ae0c4484c8aa50b1a31c441486d118de2aea84cca970af23d6a84bd08b1e7f213c196903f1e7d42562ef85fb0c45424e02788f8a12310643968d2ea11f2e041c98c6ea11b18bc59b508b909e220c1d98a4aa07b190481e5089833a0fba480c06d15e224042fc851b114a1054843c5cd0a753e5e843907f183a29dc1d48f96a10f41fc5678f9b150d420e1d49082a10b128c28a5071a0e241fe188830914ed41c683f9085109e22043b3876b0eda307453b8acb158a370c8388abca10b0ea481f8a76a1070d5c69f508194d2370c548507f959e0c444148acf062229d41ab8fc315760ea442786b30d8a2b0c7ad864120fe2a946d98bcaa0ff15e454b507d8176150257dc58d15f53e5e53b83571f2d41ee569903f15a141e63b8888086cb0d94399c73310c941de6188a22a0eb1b8433e507383de2ee2838c6490e861b8c8278710a0df0fec2618424a0db2b6c414506b886e118a834c51b0a754176217905ca0cf190437c50659922169614e85a50661418e01e87a691cf167c633416f9176239c1b1829d02dd418633e86810dde108a82fc30f190908765d88f7882df2db40b7821ca0bb148c2a7433380360074163421d8666070c10e505b903a291a618c3a9186138b63748bca887b167c71643f787ee10f27c4c3a906ae3e2282ccf210b8d415e27684aea087410c2e050558e7619ea829c68120a3268c38a504f934619f2826c6df0c821d3433e504b959618bc55e5049819e0baa823c4fd0e3e1e82822c6510fe1410e0c285c6a0832f94538503f862230721b0c29d06c140f63718bca9d471d0c43a436186c23a8a81dc357066140e63a1868099430a741b08ca0a06f0edc1da8af093371cdc4cd4f8185463e0281ac6c512e505b64d78009001a002c48c41238b9e324204cc16d0132048a753c62d0d7619920b7c16f0129050e14e83631922219425e835f0bb6050c19848fd853a0d8c6488865097a0d7c75385db8bb622ac47e503380162422818c00b12c140be41e881f148140b63958b62a057190c340502985221f2a813c773158940962e58c90a04737ec1af88d583862c4204ac29d06be0b0c455809511aa048a0b8c171066140862a288bf1922175c2ec835f1165407e28f80b50a7d407639982830f45406e2fa8be0a0333f6c5205017903a1ac280aca330eda28ba809ca310ed628ca808c0b901f1403e438886f0eb22c72806c6410cf9402e20b8464a0131b9c5e548a38c6618c44515007881a19fa802c6430cf9400e3208f7d089e2d62800c1b504652e761758883019e2e727ffcfe31612312a7fec59f1fcd3fee2ca84490add084e041808704253fe64ad89df189e2af27fbc11b066123361758261119a037262ccc4b0e323f8c62c86610c5e24c45848a489feb2a8c7ed89fa9fe7164c7b94ff18eda29c27f7cabb0ed62ae27f6ca730ed629d27f5c62f15453fa619189e89fcf1bbc41c4fe58b2e249a7f1c5e518993f8605d8fdf92863f6c4934fdd8a4a0f127edc3231d23207c748435f86be07246fd4c598caa1b3435d8fdb18b23144493894f0b3e2dd27edcc4713fa2b0c7ecc59f1ee53f5e5228931189d3f5628e863b0fc53f4e32882270e213f4628c85509f9f0a741b08fcd817a0b0a468c00d001200da462c8d1118a0874199809502453f1e320873b1f8d3f2e32187470d013f263208fc78dbe19f27e2cab919ee2aea7e1c1cd1bf53f0667b8ace878b21c443683c50b853efe6048a689f7b2c244374fbb89de37fa7dcc77f0d4d3ede3b58de09f6b1db46f04fb3861e30527d8c51d0a3e227a7d7c6d316c93cb641e8faf06463cb27d7cd8d14753eb653786e114e13eae05d89e49f530c446104fa7981228227d2cf5d10513e8e40f88389f4327444c888b49f3f1b6c5404f9d862220a27cdc6db10513e6633f867b04a607727cbca1b1f122b3a7cac1ef19953e4e0fc8f91802606b45ac4f8f8a32153a7c6c6eb0cf93e2e1d98b289f130a1c18483cc9f0f1b843778a829f0b0c8c4204f8385ee2ca27c0c3b305d53dfe27a84529efb1904370881d0d4d3dee320867a9ef30edc1da88b49eef36345274f73903a) (ReplayFast.packedGroup 6 0x17dc7fa409586c60a7404a82f7066626c404a830905ee25c41878a3f109e32441b285d70bb222940a185f70bea31620a1c90b147502566508143192217644278bf70bae0d8c2e7829d02e202541984171909e05c20a1cbf70286328677789cd16162e0c4e84b0b8d821db485048bb86be05bc1b1829d117616742c7821d19420c3c4f88965124a31f45854ca1853a0d8c10e8b8f11fa31f46504f2d817603d2650c363053a417c4b28b0a98fb17d482f89f291fb0a741b1821d109e27c454685ef11f922ee0b7835f11761692485d01913d122ee1b1884f10ca1cac1d989b112e224bc2f68363109e32444328b0b0b96173c38e85f51e4a3e9c311819d148629045228a49103e2f04292864318f21fc22d2c3b3147d0d7e0b7899912aa27642d2859d13fa2a5c187835e8b4b27644aa89990bda2a5c1af8309061e29d44fe8361834a4094311435f86c6213c64888650bae17641af88bb12160d84777873886c3213c14e8fd5058602d4811414386c6213c64885a5028505be4278f2d0b3a31f4441829d06c608740b7830f12ca249465089f082df0a741b1821d171e05ba10ec9a520be27020b7c84f06c62194398836519220d8410e8c910b9e05ba10ec84f130224f410e4c7d86c60a7463e4f2d909e220c84583b31e7e3e244278bdf20b60c3c4278f2c9e7f0ecc4d8884f06c621943988c9106ca0ecc497897106c208720b7c3631922213c43283650e3a0d8439883b502dd23161fa8f3f11893f864278c9106ca17642eb90209e7f3cfc81f90971fc140864528c589fc33f848108363109e4192810cf3f207e27744ce895906c6213c14e814302e23fd6427909f20413f8679f903f076629327bbc5751eb53cfe5678a9719220c4414e8363058614d47ad48c587ea3cfc4278883118a0c444ee899d12b22a64650c84f10fe1dbc585c84f19220d942ec85d71ef123164278883118a30740918a98918b328458588c4994330744ce48c5909e21fc3b78cf7076a0edc5b681c306be0a741b182c3206e307454c8fcf11892c2e60e89dc96030c444a3c6db12e50fd61968b0b07ea28744d58929143232842f689470aea16742c7859913ca28345078a0b017614642f78a111fea313c66e8a12928f17b41968b011412251c7bb8a110be217cc2f78a0d06ae0ea44b489a9109e0a7416180bb016a28144668880960324a44d5884f211e285c502876b16013e9e0d28622994328644278ca11f4d3f5e1858c849eef0bd45024ca1925226ac8478f969397146450643f596163ddc1fa8ca10bda0cb44e58fe10b1e16647fa8fd71f1229aa7fac5df10da21c471c8255073205540ad85c50c4a139428a4fe1939617b419689471fae3f8417982f7205d3f867f085f10be63fd48409083053a2e3c4dc897914de1b348564ff5a1062e0c4278a710eda393a7f0d08314d93f5e2f78f8914d9272e14e8a7506ae272c2ce8c7d93fa417c54b49cb94ea370c55d8b8315862d7c52549478bbe188c436887102b6240612a839887eb240456883f5128e2afc0e689cb1552207c14e8fdb107a280417982c501762a6a638c46f07f2109262cc84f2155272e2fa85f707ea251c55f8a4f07660bdc366895d13c226844278a9b212241e457843f592ba27844d0884f0aea16742c7859914022a6c55483f51515251e4278b83149e2b1c1d98bbc92030a7463889010b3a163c2cc8fd7188e251c63289f318fa2a324a3cfd7120216642ce85750bda17bc4e58947061e0bdc4fb892713ea073462c4947928e0a745c7884f215e26344e689f715220fd45404fd79202163c7fc8fd71fc23edc5514fe18bda17bc4e590b69faf24042c78a410caa17b42f789cb1fad240648090bd05ee0a7448090bd217237843b58dab217607347fa82c5211e3f8449f48c9919217e285ecdab1262291484786cd215e292285ccdab0bda17bc85c85ef1bc21dac4a3d0bb039a3d7c4a38ce7155d251e84788710bbe251a85dc94b211e2ae285ccdab1262290c2ef8c4b10e2187c2668b90920336ac32a890105e60bdc81785ef1fad2e0e40e8b8292033fe47ee8dab213e42dc2f885f30bde42e43b58de112e228f449789b11482207c41e8a3f12023fa285cca49154637845cf876d0dc22b0285bc65521321dac6f08fd79fae290a638c29d13b6255c638859d0b1e27f454b8aa5061e17bc55885df189e21c455d83551a8931c64ab89db211e2b244278a4b07660bdc6388abb039a42dc40e8ac30ee6220285bc83d064627f414e82c501762a5a638c5ed18e2255c4ed8c6ea16b18d43b98e189eef3ddc7264ca195a23e2453c43f58076146405d830f053a1f8c2a080f5058a32841af841507ea034446a50b3880213b422950b18bd221c2854c6230c5213a428a4e4d909e39327bbd0a9109e3dda854d0a91e453fd655c8a491fea073417b82c501762a52857c1cd19e542a642788831b1a3334498908e99cb02ec6724f23909e3c8a7fccff90e862c7c436509b90fe33dc3b68ac09fbb16646d586ef10721f947178c6f0bd2313279fc84f1b1a292a585c84f053a3cfc50e8a1b14322c2c5048adb07520d5c44087670ed61db450b8a150c922ba450987431f671c4410a832e96173cfc5858a1b1432282c36a8fa496173cfc50e8a19143625a449489ab135211747d985ed2152283c2c68c711fba28442f885f3215e)) (q (ReplayFast.packedGroup 6 0x441a884cb230fd21fbc0038fdb1e533ca42b6856918f201f422a4f298fd21fbc00380031e52180c22a8c790add441e00380050006242449c9105850e440e3b687a2a1fb163c5914e199c32005287bc36d0585432e1b68d429b6f2e7c591c299000e00140018b2312be43dc49f87fd219624646db891721fa252c05d9101800e001400190dca1fb00140018007127e36dc48b89430a321fb401380250cfe1bbc370893b122a10dc72a8930a1bb34744844db7800a000c00390cb123224fc87b8b2312be1fa414c80230042016c2ce90fd064624e41b6883921fe00546db818f02223c44075862700fa14547fe86e921b943fe37590cd129536de87e80050006001c86589191646257c191893906da242487b889b1b6d43f62ce90f98fd220f2865cb230046008487c89270b3a432c1908ca0a1f70a1c6e050f98532250c49880d5103643dc154893521f20c7c6618938a1f3000c00280071646257c49889430fd220ec41e85750b3224fc49d851921f2252c370843b122943e63fe85190d66248448e8007000a005c00184170876253c3728909002a1cac32f86310c66198c0e5854119f202e405985d7162143de0018005000e2c8c3f4805900ae0bcc87a892d05523bdc498839f178a167448b8303125143d617987e921e62d8449350dd9296386622f89149647250c3f48007000a000c5918e19107a167448b90dd12c543ce1878928a1e302ec877c805058542ee21b8635217543764388299218a24e417f90ef125a0aa486e8934a1df24fc003800500060ad487682b30bda2cec2f78902a1db1464875c57b164d433e0e686cd1fe9386617980050006001c59188710596246414c8355127e20144a18e19219e252a872c5ef164d2c8e4a187e9000e00140018e1912962c8c48d859910723dcc3788915002a439448450e9909a3452873cf2b090d439649890e383de3572591c93f128638644a588010a32172c5914e198fda009c003800500b6000c01290610cfe1bbc37086eb0e861acc49d8915002a254c21b86350ed2386449850e1800e001400186b30dc21b944a580152042242286fc1ef121143761d390bea1b71aa435890d98dd2114a86bc4371c31435635c90d38c5a2be621b8af8a1a31cac00a50cf9a862422866c007000a000c6a28908a197016402b82a906420e7c77b50c98832104c58850c78e321cac340894aa18b0014001838f06fe0aca861c2ff217d43064a190bf90362cb285ec7f306362eb285dc76915f142e60e78d9ea16f1d1c3a28062a15f017c02e876295fb1ffc57e50ad902e154a848c817212142ae378848e887710dc72a4439887210ec5795097872a0e5c0314b6790de21b41ca839716cd308e437886d0cfa058c6115091886e422e3638690a10714642bd907ca103144c246506587f2116a827c5130c5141061b682c099fb33f4437503f8fd20d341a98247074540de1a6824706a540be0bc8620a04b35bc1a8826f1d55408e3668f18a043200c857501986e2064c1e94ff58cc23f863ef82c082ff05fc0d34fc38c660a7c3f14b0f838e2c3a7dcc6491f713ea63fd83730e6e219222fc62d0d6a20443b6845f0d19363e0188d8e88bf210c446876d102221fc270845f006222047d481770d6a18b439587fb21421e8445f88f70cbe138425b803c9b1f22946c7445f8eda1ad4316888d0e561fec3d0845f0cbd3ea612f8d5c9eef20141b182c29e7f0c745fd4f37830203926c9c64b0c9a247a6c7c4e102ee2bc2291c2eb04be0bb2217c523085e154a58bc635162d339633a867709a933763f68f36999b002c00680349943069408c4b8f8d6625ca580c5f117c122ee2c48a7a866322ec198836307662c045228ca114992c061d98a4d06620ecc5c78b0114792e3e792833102e236ac2898363109e324443285cb0e3218a40d28041171d32861888fc298fb1dfc3544c5989e62fb25c7cdab0a261bb424686290f961f045c784f5033a0a3c148800b03b92e3e7e487cb0f8219f414784f50c861e52198c3b302e20cc45c78a4e9893073420b8ea697ef16146244b8f87520a745fb83550b4a2e3c2ce8c5920be27b262cc59d06aa333462c905f124d31661c983911c762efc4364bf787520ecc14e8a3f171e15d42ce858f0b322fdc4f68a6b14ce02ec28c8d9319ba29ba5fbc5990b1e16742ba8ccd1b262fdc4a589271286339449d4bf7a11e31446c98a451486265c5244b8f9e4a2dd46d583b3109e0a744988a4718a2423c5218a490a3638ca198c8bb06612496044808308d226f2485c5f110fd23f603980710f2a363a45dc3b31eee29321fac5ef153d0cc61d981710b4a29341d98331149e0c441aa81431f860ea41d988bb1b5629bc4a589f707220fd40d28e3b118b144431448bb9b560c441d483b3065a1d341af85e702c60fd41cc82511f9241021fac93117210d7e3a6886c86630ecc5278fa906610cce14883ee86630ecc6c98a44843b0a443e3417187ea025450c8171109e087450d88810ece1dac3b68a17142a19241b1884f10ca1c643958a130e221b84827421d941a0d8c14e8c911eba0b0c29a882a82e30ecc502416f8d92284a0a1c58717fd02561fa829d118a05bc1af88bb012a16742c78143124a0c3c5c74143853a0d8c10e8143061e25944f889f318fa17dc7f04143853a0d8c10e88fd06c60a7482f896513e6) (q (ReplayFast.packedGroup 6 0xa8c5cf88eaa2731bac777894aa26f0d8c00380050006210489b90ff12d544de3ff82b5000e00140018015111a05c2650c0230042328289ac02300420bcc17c82fb124e256c899c59d194144c617083d505c544be48b90ed12d523ae596894291570f743114377915623ac1bb512d8d66009c01286c90d7a3152895cc53129d44a62bc896aa24f009c01286b30d6e19fc4a550218d9a40827bbc0bb1eed350e5918023004a350a892c7f31051448e2c38916a24320641828c1ca23720640f7911b05d1447e5918023004a44761c782e2a2272c8c17982fb2225446e59182f305ee444e78b892c9a870c7c1704cfd86f20d2a591c007000a000c591896119fa00544488d42a18b09ac14a4d438006001c0028d4312c53bde0d2810e9a87001c0028003164625844078d432239335e00380050006172c2ef8cd7120512de0118021034a166c088414b8fee33ba0a3c3d1028e0f320a4c4b7097233e20a2c14b079e05240a28cee8297053c0a58cee9a87350c003800500062c8c4b082f322360bec4b3892d218a3bda6a1c007000a000c6a1895e976317d45d84d43a226001c00280031646258467e8015112e350c4985113800a001c0018963000a001c001911b12ce0bcc591896119fa005444b87f32226008c010880f060e209c4938575194144760038005000633f400a8b2312c21fb4013802515d2252c33f86b3127e1fdc4144d43800e00140018b2312c21fcc4078d42a18f009c01290c69a87001c002800319fa005459189610fda38fc5748d42a237001c0028003164625841808962a22f0ee41308b4ca22308bc388510f921238be594891481e3063c0678023004215d40788111124d33f6888893919fa0bcc88b8007000a000c59189610fda20244498829221e1acc88d8e2f12961b3c289891a9b53213c6d4511b800e00140018b2312c2009c0108575091e24fc2c1893aa22f001c0028003164625843f68027004a1fcc3fa895f12961d343405111800e00140018b2312c2202488d8cfd05e6445c445895f127e1fdc88e874d12964444416511da18a21ba88dc007000a000c5918961004e008c0108575127e160c2c385791236249c4b78513090e069408891198ace189a88bc007000a000c5918961101233f4179910ea22b1dfc804510f800e00140018b2312c21fb4415882f0fea350e3598e2f129533f60038005000625ac8898007000a000c591896119fa24643fc82990fda009c012910f1116257c4848311222a1a04437894b06aa350a88ac007000a000c59189610e321cf44a991150e9a252a88ac7f91b3f07346cf510f800e00140018b2312c2202467e910f1231444e003800500062c8c4b087ed0d6638bc4a591118da224a2887c007000a000c59189610ff2009c010910f105620a42ba85830d66246c289848ea21f001c0028003164625841888928a20f1fe46104f57831606141a74cfd800e00140018b2312c2008c0108ef712620d5467e8f5712720c04449893f220e15d42c38927023244360c783cea20f001c0028003164625843fb8893060224127abc007000a000c4b58007000a000c5918961055224d44278ef7071e257c44583550fe63d5c2e588669eaf001c0028003164625841548935109e3bdc1c7895f11160d543f9886719fa001c0028003164625841548935109e3bdc1c7895f11163d5c5a687670fde1fb402c805700b6173c48185c30b8204dc03e807b033a060c257823307e218943de87109eaf0aa449a884f000e00140018b2312c224c477b85ed1eae0e3c4af888b1b193d5e003800500062c8c4b08931101e24d449c88931ead3ca6596891699fb24c415483b312692c8e67e892d055224d449883b3220e3ca467e892d12620aa449a8b230fd2001c0028003107620f437285971212245448b910b86063882883ccfd125a2c8c3f48007000a000c88389672213163c5e25107800e00140018015125233f449689311e523bdc1548935112a43f61d3835521eb0bf469f4f299646163c79450f38d4e3f7e356878703f13ca67ef8cfd125a24c41548935063e24e4003800500062424190891705960bcc49f8f29002a43cc4a78b830dd2252c49d8585082e3f944af88710b96177c481851b1c4543ce67e892d063e24e400380050006242449882a9126a0e9c17982991c3d433640c82e89e532c8c3f487ef000e2eec3728f289fcb0a1c44d8f4e9fbf1fa441c4b9d902a2e726a8c6310c66227a67ecb230fd233f45be42c9839a0b2267ec007000a000c67e894b0dd6005437089151aa2257c3f6802500b641843a189530ed218d448486b3126236de0f788190d1d33f659185471b6e3f7c8798cfc9b6f24e467e8b230fd20bcc1858fe5107933f66db893b127e1acc0018005000e35444af8909039a105c40282991a5e1c6467e4db78d66000c002800716461fa42c986ef0dd21bc441e894b1212245400a81cd05e62c8c49f88050a8e0a6416280bb1fbe24e449882871ac1354649f8805000e00140018db70d66354448d86ef0dd21bc44a58909122a00540e6902c9ae7210c6b94d51964624fc87e894b082e36dc3598547000e001400190cd06da259c7ef80bb0b0a24246a881cd10c2198a866c93f21fa252c87a8299219943f622e90fd1b6e1acc3f68007000a016c001802520c21b843758719122a005488489391136) (ReplayFast.packedGroup 6 0x1f9440f882112c2245444991271051016602d893912620eb440a829b05ea412402c40819126160c41540599246250c4938003000e0014592896f0b22008c0108111022a15c40c7819b085a2f64040845109ce111448a805b126201640038005000624241498c5703de3bac3b6877312ae341448f4bd98006001c002805b127224c41d68943124e2c944b7859105ea0ad45ec832691c7238c0fa4bd980fe001c002800312123f3400a889517b13f365dd8b7508a9248e02d893912620eb440a8943124e350c0018007000a2c944b7859105360bd401180210ece44fc0888bc10ae2248c0cd84f5010209c47e6513f80b624e449883ad102a44ae14d82f520913f365918057000e00140018903027221341a98881126a224c44a83571f9a256a87fc277078d248e2c8892300460084088857103362d227e6c95721fe20e2592c007000a000c4a189271f9a167402d82b500b2015c592895f0746250c493893100b624e444783ad06da0bd40118021225644368868110a1c3223c5ffc5cf1ad52c9602d893912620eb400380050006250c4938fcd0a8e1674484881b05360bd45ff852f1c5e2c8c00380050006207441c90e1164a247a5ffcfcd00b624e449883ad000e00140018943124e1674484893f100a206c14d82f50bbe2ffc436871905d207bc4a78b8316ea252c86780149ff30db444783cc9f9b24fc498881b1286249c02d893905ea001c002800312c215e47fc859b18aa2dba46ac1c911a90dae402836b1f99315649d8027004a1acc36786c318a908161028928886717d4219854e9ff30ad402d8943124e151c1938ff8a26b1dac6e7512b9262206c2a3829b00b624e417a8b23000e001400180cf01d606041758187074e0d344834ff9804600840018115023205ec0754e198826229a66bc8830a8a2322650c8931271250e0018005000e016c49c894312c2224c0018005000e016c49c8931128625844078c8d127d254e1b687ff1909250e498829b00b624e417a8d43100a02ec1618953128632846a1857b0176201402d893919ae2ffa650c003000a001c4af805b12720db43ff893105360bd4642893e97ff001c002800306aa0db4438895e92a7163c40f80ed00b60ad425bc3251079016e4988007000a000c0128815096e2ffc4ad8ee712320a6c02d895f06fe21c42e591351a86339c89588051206245c426851b1a0e25bc2c78ff90fc5241605d82c880b70014001800712d62ffc4ad805b0aea24144a1857b12a524160038003000a328448d8575004e00846ef894b227e122c48284491c3144fe003800500061bc489cc6e91c31377e3778b9e994315d42c289539942249a02dc0050006001c01284b717fe256c773891910ae24c46ef894b2272245c17c80bb227e24ec8a185ed12a61b84484803b01ea033c06a896f0b1e207c02b800700b615b42b88c7508aa139c30f4953a27e20540138007000a000c0128c5316b22454315864312a624243b98c57167d450e0138007000a000c01289092286314c5cf89151cf2250a8a1c007000a000c42188150dd61b8400a8915228322345ef4e7983de39e289fc027004a1bbc2cc867f227b1f9441c513b89da15ca89ccbff2256256a6efcbff12b6377c493912b8b3a3282891c6f11081377e49880050006001c01284b717fe256c77389191bbe242288cc7ff10c9377e05d87ff1bbd2ffe25b8b23004600945ff892d06f20b8a880c1f90d612ffe25b8931000e0014001890917fe252c880911912bd447e3ba88bea2330bec4b99113804e009435986c52255440617d8007000a000c4848bff12960dfc40a87f9000e0014001886f0e9a00544488c1c97ff0bec40a86d117fe1b4486fc2fb0ff230a25ffc89112ae2dbc49f8587124e06945ff4175902a0eec175817511053ca62918af08e670dcc39940d3902a0eec06982ea920b009c01085130b1a123a32dc7f90a820b1432d8b6e896f24c449a89051e5212da5ffc027004600840038005000615d42bc85830222437c4b744b797fe249c00380050006258425b895ea1bf246c2899119090d12de0d280050006001c88f891905f60ecc15188150046008417580cf096e04442ba890918ae2dba5ffc007000a000c4b58003000a001c4af8961060e447c48c83b30546205401280bb05d22ffc880894b0e9a3f2486f891497ff001c002800312c2246400a889117fd44063fc910097ff161c40a8bfe9e53000c0028007120a257c7948930a1bb0ecc15190be9e5300140018007223e246449a83b30546205489a8f29000a000c003911f1232350c4029135102a328448b80bb05d60ba416180cf01aa079c1aa896f10e2335c2c2891b12122dc40f789149ff3350c0028003000e447c48c8ca1122e02ec4029113123e3fe486e894aa22718bc31a894b1706253a650c3231941350e0038005000625aa482c9351262241449691131a86256a889c931120a24b4889888b0fe62054891882aa26f175c43151239646008c003800500060094170831d224624fa482c2a3000e001400187ff06c644d489b8961111624141618c91000e0014001853512d5241644587ff120944de89a83b3054620540038005000644dc794c58f0b3a3ca44a15137a26a1ffc15a83b3054620540038005000644dc4849139002a223404a5139800e001400189090646245c89a9139226a))))) (q (q (q (ReplayFast.packedGroup 6 0x2448b514785360bd417440a1814203227f0c7d11fc14516710881b05d20bac0f780d513f138865508e2114ad450e23e8c68a27f0b840508e3696cf0a1445a400380062d9a84bc003212d41ee001907a999b000c6664ba180062e8285bc003216d3ef60018fbc9847000c61143c580060f12807c003201d3ffe0018ffe9897000c62548d1800623427b3c0031ecd3cf60018f3c9e9b000c7a64077800601da79dc0031e7501d60018074806b000c01a4079800601e201bc003006d3cc60018f308073000c01c4ef580063bd27a8c0031ea11d76001875c9c77000c71d4e578006395a759c0031d6538de0018e3698d7000c6354bbf80062efa627c003189d31be0018c6e9723000c5c84c518006314258ec00316392d160018b4496b7000c5ad4b2180062c82031c00300c52c660018b189613000c5844b1b80062c6a896c16302ae0d3a5eac43717a9449e35f90ba9d872134761511b898612b2889c155026d443e1228232a093000c82450c1818e0b8a699c0031a6643041c7807710de093c14a4d33871e21c4001838f1a660fcc478910f1f7a43044378ba109a61d7c12982e5034a031a699c003071e23c488790c1002a0bcc18f831d12c2242448b8963101e1b5c4378ba1121e1fd4699896aa21f000c478805d1c762f8a860c38f21821d5443750c1871e4304438510d82b20fba860c00311e238ea847c157027141263b3876d1dea245281cc1df05c53a1e001874b11e23a1c5844f17922a246c4b7896b1a0a245a743c003072e3a1a717c6491c3b20843584dc38006423a587c41908262c3a6bfc1a70c49331628986e709112c462a984e10aa107160e581c5162132860e3829f0589315e378893a98ab16647b94bab8d9e2dba591c0bb0591255e324878b2221253e0c08138929717bc67b493f8f5e1892164c6d3059124ee2cc883892731aec21b8e1c926b200c6e149218076248205bc375016e0afa498c45f002924b62cc9122924f148449342c9839a0b243ef8b64925310443188664924f17bc2a849238a161f02490c43108c923ae1d888b4905f21345d544d9886e42b212cc5190aa507ee2e0816b89ee1c3a0b4c16902d6220a0d5c36310c906a62bc8bac80b70a1c36087a280af1c645a3402584ea07ea011c84910c900860ce8620800f097c0034017835606a4160400784b20f32002c6432071000e49480070006001426c894b002e258402b85751afe444c4178007000a000c00b8961004224b426c894b0046255c650805b127224c4012889912be41243a689351f920a8c71744d99262001c0028003002e258440780570aea35fc3fa84d9124e166c62a882c89b324c40018005000e005c4b084d90fea203c02b85751afe23ac49d891d8d9e20b2475c017004224b402d8931000600140038961127222644af9049126a0a8c650880f00ae35fc2c688ea89b3001c0028003002e25843fa8931101e015c2ba8d7f105503c626c8500804f103c5884023800e0014001801712c2016c49c889d00ae15d46bf912d105d005e0038003000a00844968b23004600941708321122e0b8c6bf805b127224c41d6801712be0e1449a82a301e2430200bc0070006001402b8f171246016c49c8931075a20540038003000a00844968b23004600941708321122e242402b88370aea35fc490891d004e005c06a85f50bee166449f893b18ae146401d843b129e314c4a582ef05d607a40f582a71186331445349239086016c49c888f1245431e0c283529e2f163c4b74d058a3210ea657c0d505dd256e40d8cae81e3163c02bc057102a24c202bc021125a016c49c8931000e001400180f10546241c824895f111e000c0028007004224b449880f10546241c824895f0faa1f6c5918023004a0b8c1aa8057002a3c5c4324057804224b45918023004a0b8c1aa89310006001400380f10546241c824895f0faa1f6c4338021125a2c8c011802505c2016c49c89310006001400380f10546241c824895f0fb6172c49f85cf120634144ad832116ea245402b85ed1821015e0038003000a245c49882a3120e1f8402d80570c46187c0d38513026624ec2e1843b0a4a25ba682cd7f1a0941265918023004a3f361c282e29e2f1c7439590c7123e190c4a540f181e23286498805b075a24e2078cd7f01e2001c001800500b624e46508895002938be88d8914994332844ad8d7f000e000c002890912622dd47174ca19afe03c402d8ca09aff00844968b2305e63c5a682c007000a000c6828d438fee25aa682c82912521b44889894a97b31ff4102c5cf1afd03c649882e901e22f644ad40f192620bac1748021125a016c49c8b23004600941718355079e0f340788205105d330e28d85cf0a7d2f66010892d00b624e44988b230046001c0028003004a0b8c1aa8909079a07bc143894f16ea255a1b4c43703de1db477541c986d207241604b2586d20b0411d83cc92870a6c17a8cc280b31384346402180b624e40018005000e01644af836d1286249c592896f0b2224c414d82f50046008440a83ad111e0bac067910c80b3000c0038005164a25bc4a1892700b624e449883ad102a164414d82f500b2224c44a895b12ae2dd488740598006001c0028b2512de01642fd8903109a17b402d893912473044498405980b624e449888151a8620140018007000a2c944b782f500b2) (ReplayFast.packedGroup 6 0x163c4e385190b3a269c2cc89bf23421c64048808d1b7a18942f6806f00e618246738051139e200420b80550e7a276c365865f102601c403780730fb2022c841816c81172ddc1c289bb136e22546044055939e105c400871913ae316c317866680a326fc4e3805100e201cc23087430f2201548b389d31efa2074229883b0a560fe43f8867f0596349a02ac6e122ce274a029c8d7032901466d588f113a6192402989cf18b615d402a91a318da277c3fa88fd0c560244047808b1366271c4068c5d137e014433086b30d9212244ed86a30f91014602889e31b7a1c644364c5d8d9e36d24d9c053139e15d463689df11fa16344df86cf101236d2478c9c300a6273c63689df11fa202c35b8cd91b55233e170809b1c6d20ae20284548ce3101422d45a986aa0f32029cc6d13be366463689df0c82274c405864313ae23f431580910116014c359866d104e15d467886ed090e276c2168dc680a731b44ef864113a6202c32189d711fa18ac048808f0116014c413857519e2123c2468671085a1a343b387691929014e32089d30c8601444f18c6d13be0244047807100e61af44ed874d2349014641586470c8a23c402985a900a21fac02a80730c8612bc2e4809d1b0e26dc4eb88450b9631b44ef87f311fa1fb4048808f1902219c4318c9113b60d5438c89af05c619bc3e5482b80a6233c4e98c6d13be20ac47e8d1a919f1a1432088ce935704d41a8482ba32a3172029c091011a3264310857500a631b44ef864113a6202c3f988fd105626cc18289aa80a715d463689df11fa273c029864919a1343608480cc80a7215c02989cf18da277c3f9862b13ae316c67d4053939e31b44ef8091011e022c02a86b30d921b3c35b89db137e274c02987c50d46468c2444c9998da277c3f988570c56210c6d58d0d139e3494324805313ae316c3908c990cc1349663689df108636ac2ba8d0d139e23f46684d0d98da277c40485ed11fa21fc32086431b7133c64df8c6d1b7e277a029c05300aa1924320876299b315d45aa4cd38afa322a636cdab18da3362643c71d1a4931b663689cf0c82274c6d58c87138532d62e7886298db31b465a89db0caa36ac048808b00aa270c8d18cd3137e164c3788d0c99a736ac63689d3190f15d458f8091011a163c31289c70bda3482636cc870d6619546d58091011601548d18c6d13a61ae44df85931a1931b665a89db1aa61a8c63689aa996b334c4e18c87196a278c39589d319e2264c4df4d0d9a1a10142444cf18b3236aa65ad1ab135e2c7c4388385136e2ddc4dd8cb5138e321c4e9881711fa372c6d44c879b5619244e18801190d32d66d5862b1386200465a89d30c9233c265acdab138620042c989bf196a2c7c31591a8a35736ac315880319e219248d551a98cbe261c38c91a899e3275c62d8cf0a357274c58f89ab197e1c6439591a990da278a8d3c72b0cbd3c7e3fd8f1ea34b1e543e251a387fe10a28b2c8010d9645926a6c3ad110d33ae09a85c699670a1c8b448fd9b5632cc47e89df0c92274c58f8091011a33aa659cd4d13c623f44ef8b1f10da1f94048808d00a60154659875f0c8219ac4e9883919d7270c2c785990b3a18944e389bf134e17b428c9166996735344f188fd13be11844e78b1f10da1c64315809101160154675864b16ea354c3728c5b0d46270c2148801091232cc4df4ceb91fa277c4eb862b0122023c03880730f2a1f2437889bf198a33ac4e34cc58b1e36aa47ecd4d13c622444ed8cc50c82190c47e4cc59122276c6d58d4d13c6273c6de886d0e321cf462d87f50c560244047808b0cc2199c35986b70d9e10343e489d3137e1a8c66251a19b7a21b28cfc4170b9e388a8cec80b1beb1b0c4164d978bda2c9a6a6c7e50c560244046807100de01cc421888b111a223c4ef89db137637d458f8dab0c4a15d42c785990bda270c4e389bf0a32204c6cb8d4d02d9365e28c87e5063e20ec3728d96966739ec0fc40a7814e2cca8cdc119022e026c07551998e321f12357c7e50d5d465e2e5853aa32b15e44e15193891a419424751918e8a107c38784f50815463e1ae8a38a31b0e148c5c2a906954626448887e8a9b206c3f0854ca30f28e47ca8a5ea30b20446e7518382c231a48c0c011018d45fe1188714a2ef0b8416e815f22ed45f615482dd22f70e041c18062a2f30aac32382e105ba19f433f815f09a245de12a8062a2eb1b247a348c18ca21c0c12988c11cad45ce15782b112c545c643188670e620d9c459516f8fd20d341a98163048e018a8b6c321008145ae1be812d02c9309e3fa889d184d45a644d87a2a2cf15fc64551658e362e8a8b1c6470d014586296852b12c5457e269816300c545760a88138a2b7054409b51598a261b9c4d9882108921634763915b22ba4564214839d09a2457c8b0914d0c0618840bd8570a2c31e1430084f8a2bf1e1c35782670f8945768ad89b30dce11242c685131d8e4564630515b93661b9c224858d0a2612344108641207a30bc3c3914d0c0615c40708040a2b32084009852707fe3c3c2b486ad0f0e41ea8abd1530bd238ec5df9155870e21ba8a9c87110da0e245df51518b062dba8a7cb09072e21c27f0cfe10cc9266e3fd899aa29b26cc0058009001a258a884c81f2211452e322864712c52436445889314f11ce6027890d0e7145264d3800b001a)) (q (ReplayFast.packedGroup 6 0x1b7c354523d825a0d4291dc2290e2148e635b8a2ea46f1dcc5185235860e287a59ac5130c41236e38c84da917322e446d480f901e2cd2142c36f050a0f32919c1a50c4d48c60d48a28a45f0a441f9522d8bde2222915cf5d105948a6300860302d9489e02887c30f820a442888e3b172221da912c0e300e9488e0c380ac99133224910c0510081487e2e58deea43b264c512521b87660a8c178515b8302028c8ad52198a2a187a90bc81510fd3f462bd8fd0a42b210c60852138f161e0c517921188be28ca907c7c3241b090c149520b80a218540d18eb30f8d48262c78568a40f0ecc4444bd3886e1dcc5e9520580a212ac251812d026a018c4608076a407210c5f952018ee62eb28ffc5cf1bdd47f686c86a8a3f7210c43f51f980a21664447888d144628cc378851322460c8c0208c88a3ef01442cc888f111a288c51986f12246396c191828f00823d4c0b651f581aa42b28f9c4a90956114a346c5771026146431684370d72322c43c868ca3e310dc5e951ef80a21bc428985992246187c191804123db42ac24683f918c147ae35c8bd2a3d31bc42cc8484a3cf320451851e594420a8c50f51e3898a12ba8f0ca5b039a281a781cf031409477e17a8309140947762e485c102ae04da8edca610e56296a8ecc0a3026d475e35c86b5150d261e5198a27145e261c5124ccd80a2002466651d58c5a475265bc62d196d475634686bb0d6a28628e9c993150d47460af83a2a39f2c9c50051cd8c5a33b28e5c32307d9472665f8a1ca38f214c3f151c585f242fa8e1c05100160034004895ea383122c24684c90851469e13a88d180a22342198c2b50661433e40190cea1730c3c48250238e36408a6c8c8111b211266327849880e70bfc039408190120202801c6e120053c7e37e8f1e9be30be46f8502d8d6a40b27a8c725217132ee4088cba8f1f1f947a846af80a2054c03146ab8d5e1aaa3c6c78d00fe1e3a867c309219d46463959168990f211464341c58ff6469a00ec01d03892c3e00e8b0e887300c421c5103911a440a0b8c2b502e136464258d90893312648c84c5d8b063172039c81300e524e62bd893881031fdc04051bf853a3dda7fac8031fe9420e4029082a20f0c448835003a07a400a7d0c94d1f41393e4278e4e9b33226c6cc518990124622609c815182537c640d8df092a70c2c4a94433902610ca399c7ff0e6540b63fd902c83930c240e44fc390063f0a1b2c84906c942e640190b8a17b160485e505f900a417a79cc4f71e71155640d8554997718d465d4f518fd63d424cdc6bb133537763fd8ddca2cb18bc8b251858ee646120a5c579029520be409882e99871ff466151bd9026249a0d4c7f7035132864018ca09603213458051bb911e35aa7fdc8211ff510f640e843ca03f201480f4fcf900a3f3a7a0c64d1e8136364278d8c9ca3213c728517f8ca245fa800c26d20012cb62768b2ca21f06bc8874f3781463cda6c9c6491b2546e6028800b0012003448a51b78e5646d644d84daa3670c2477751b180a2002c004800d12cd46be1848d44987330e48d6c051001200340058ef4979301445e448d1801623428d5c37f10e146a61d98bb8a34b079c5dc51a1801e076471b51958ffe0db46b1c2f51ac53d6e1d681ef228d37ee15787f09bb307bc31a90909b9706b43564dc793460d2a6dfc7f91eb530564028c149b7b004409b4db9838219fa0d5c849035536ae05d82f9058536661ae90fa9aa707045b641ab8ffe06aa695c7f310c5349e0db81f88a9b15345934b9783ce2e5a692c6e1103a20fa68dc1c11a75345e0d781de9a1702bc1724cf184621c42670c00f019533661d38ce089b3035426c4cd181aa331614d82ec9933004c2294c959fb60392644d0ab20ca1232636c1df05b9316e316868e984307940df4c09835a077a5e7c31716ed1cbe39788b2975b205431686bb167d2dde3fa8c2096cf1dac7294b2f902a36ca596c40108a9278e29487f093871cf4436405180a2270a4efc7f3104d276e3ff89d786da0a6c16149bf8bde322a046c7930e21014602889e3011a26fc4458dab0b3a277a4dfc9d7011a01444f187fd1b5616742cd89df137e20244ed4b1f910605cc2a849db9bb2209a4ebc5751b55274e3fe8371139f176443349c78ffa175c20a853a934f223c47ec84311050a061408b66811f02bc0678110811b01444f1808f011a222c4ef40918dc220ea047c05113c6023c4d3857b0ffa023447e89de811b023c4d38091011a2c7c68b862493770f1c0da8352936f14ac3f849b385fe0a6c03949af8a5a2cba48ec1d905c523f66448bac91e31b64406c03b062a2f3a047c9c7011e33144ef408f934e023c2c380511bae278a102c88b0409136e424846186ba2192165c7ef0a524302047cc89134d022e26d84e30f4101ce1d68b2c80df12ac2e040519b5615d48d0871900a2277c0378c89134e166c4df89c30fee01c44ed874d0e7a273c62d84170d9e198a038c80911223552037c05113be20246d5857500e2273c03787f5138e163448e89be80e301444ef8809234202440468dbd0c4a17b43a6874313b6275c4488cf680df36f4438805113be36ac2ba89cf0fea01bc02889df139e36f44388809234236ac3fa83550aea20b468586c91376276c1bf873d136e316c6fd406f935e0e3c695405587fa1fc2028cdab1386) (q (ReplayFast.packedGroup 6 0x7fc0df51079012441a9b5c5fd00264da6213842908fa132430f53678bfa17029b2c8230fe14d8e34f87f0a6c32b445698acd19622afa9afca91152a2a5c6588a98a6bb2a7c5528cb115454d6e3fd87fd15214d669ac881b10322a829acca41102e291a9abc6770c8e0abc0098423098613242e284f9068e115c35081bea6ab11ec9a9c47d0c3d4d464048a4d10362a9a9a7c5ff02fa188223cc479269b13242115049a0921db43b58d9312294d2e17d914ca69320842b75347911a21fa9a2c12d02be0d429a1c88b110524c6498890ea683134c387533f80c6128c79d533d85521c4439f8eb3247b45ec91e533b830e06041a953398302028c075521b902a486a99bcac70b9e2ab299ac05f00c20e82999c04302314cc640486b718b542c6158835280df14ac0374c6fa16231ba6fac809062637d2997c7eb0c824cb62b7856d09e620aa995c4c9099e18a27e6c2a91f994ca6400865e993b1fd464e53278f021e0c66653258f8e0994906532386aa4b4c43393219116223c53b531f99f214ec28d8a9ca63b018c9698e6ea6371494294815718ea04ec26984c522fd30f62898c3ca6331fc415582ad00714c5e320910082430ab41559310823b0474090531584e607e2989c64d0c96258a61cc64118714c462278038a61f161c2c189eea61b469c356530b8a2a18a2984c03b01e94c1e1c98c6ea60b09a43e353038e36394a808c4f7031609dc005419383264042980c78b0f12333297fc7850f0e333297ec7c90f82093c14952fb91ba22da97cc75d0f894bde38e8cb2a5eb113c228800900714bce0ad81a6a5e30034004800b12dd4bbe36b8a14807f22bc01f40f188ca03c423452eda4421232975c5cf19014ba60b080c6a5cf19343258034a5cb3bb471b80c700ba077a971c24b05294b862738452a5bf07641704ce585c20b7c7768ce525a54b760218116a5b7076c8bb8680a5b311142b852478bfe491a96bc51910261f8a96ac4d325aa0fbc0ae806304920d3c1a581790562177c09c52d589a6093c0318157225a0d3413282af052a1cf411a4b7b8db62dea88fc777223d39be06282de8ae339bc2b852d3871a0e2c03148b983de2912100c5c30b8204b4251806283eb0db400383cd0ffe0b04592820103ea22e40e94689911e210c1d688150d122202968c3870fde21bc1248be501560d42967c7eb0e2e2e2c80052cd8a5614b448a52cb9832306c2cf86f49d630e1c7584319863227b418089e886330c641838a3a82ff18a40bf861ea593214c4288a58a58f0c5c5074237848e08da962c38f0fd20b744378be304a6134c3af52c390e221b43a990969eff1aa47bf86aca5832bac55052bfa442121a95ec22d00154aee3f781d5072a0b8a95cc6b10d521b8c22952b786a2060c09c52b586fa0dec0314c398dc630e2959c87525630e241c38062a55f124c45a52ad8fd62d5c3888b1b04aa131c3b252ab909a2202954ca0f0da22a7a953c36d1d354a9621b85ef14fd4a8e2f78cd2918f20245a68545118d4a86112834aa53f0bcc414529d8ff61ffc516529b85e60b847ae52998f021e0c0045297a52e193c3288908a52f1c3c38a82710f0240ca8bec7eb0fca2bea460c8c114261b1455b48c18d6e1b4450a405180a223028afc05122bd45b6028916ca2df01448b7517780a245da8bcc05122f9455e0289156a2a701448a950b780a245e26e1c0511b85000e0288002a12f014484b507b80a241ea5d0c051174142660289098a11f014485b4fbd80a23ef2611c05118450f1602883c4a01f01448074c4b80a2312a7b3c0511ecd3cf60288f3c9e9b01447a64f3b80a23cea005c051001500260288008801b0144006475d80a21d7271dc0511c75395e0288e569d6701447594c6b80a231aa5dfc051177d313e0288c4e98df01446374b9180a22e42628c05118a12c760288b1c968b01445a24b5b80a22d6a5a4c0511691018e02880629633014458c4b0980a22c2258dc05116352f961a8834b0306423a405c80b17c94a563738785088e1aaa949c82f15694a4602888d10012003400580390d554a3e31686b70cbd33ee3178cfaa51b055409c528b8c8a191c4b0528980a2425c437928784a60b8a818c051001a40c2942c721132535562c18d54a5070eb453a4d118faa1f3468852818f9a1f3c5de527f8ffe05c2614c301185149f6311862709961452614c89b0fe630a28bdc05122f549ee12a825305c949e6062831d1e15010602886e9091212142cf8040a4ef01445848710a4eb15a42b9859501c940ce028800d20652c164058b04a4e7225c44c8a74a4e3026c0724eb783163ada937c3ad076629e47738a64a4db1aec3168d5990063562935c7e90fda1ab4787926984ea07e26a6c8951a99499e932852d0a56210c4af52659086213455a526390862b42930c84d1565362e0e08d8aa4bf1c54387827104654976028800b00120034483525780a2453c92b83951c75496e38787130ca249661378232a4af01448a785e91f79495602885e30bca425c7de514f80a2453c436525394e6224c5655251921a2b4a927ca511126298a926c0511116370c51b4fff80a23ffa925c0510e9a3964611508b83de422a924c4ed080212b2253c013094e08d2923c0510946018c2f081270b85491615882af1231490e31186250b1a14528ecc18123b1490638e8a30a47f) (ReplayFast.packedGroup 6 0x29ac5338a71224e29d2a23c07d1bfe4ef281dc29d2075511654d81a91551510e28a8624a8832044563543f95362b4c5008143146d50f6539918514e150ee3f885c30b8202a4a1c509183de4242a1ccdff07f601e2a17d29d285d47868f08a20a46f48dc5175437957a2b2c5448aa717a62b12a1aca4f146e2aa46f88a00a8671dcc4445431861e3bbaa17cabf100628daa16c46f284d50ae539877314e1509e1fc8452a84b136c53b538391164e0aa0bcacd0ee62b1a8fbca331136288a89cc86d282e47dc1ce93bd18420e94a12942722720f1ca08942aa2032074880542b8bda1034214842700c21ba40ef93c127a63b9c9bf85fd111a50a60048014a2730e744d785c10a56109c4af9139121d509e61091f7282e50941ce93bd27d2103435986f10dca109c215852b001a01842e0860509ee077c3e393a1052550961ce93bd074a5092658ccb112c15096a0e85ed0bfa00248e1903120b2222c9e9541d873a26bc2e0941d0a56508e4af942191162582658c91f121e32c400a541f862e40caa0ec39d0d6626bc2e0852b0a4a504c4b5896125e24d446fe541b83de2c5aa0bd1f7073a30841d28277077e09a49ff85c70b820cec43a9416a83320a49c64ae595ca293417a8a7695cb2b645725417a7d217b43e385fb1e66392c9e954159bfa160c53e51f7a3ee0e749de83c8a82714ac29680789df300340048ef9085150462fe800c87b30f64314540fa22621d28fbc86d23ed50360aa91d8a81720043fb8abca7ef213c4258a5ea7bb20244088ac4a3ef01ec1ce8c2127fe171c9dc93eb08fa17042f6827727d20e9420686b327ee0f0c9ee86e927824f4c31483d9034604dc00880a90852018481c91f728132afc5668ad1143a501e8108a36a3ef22349db91f6a7bb17b420693610bf6392c9ee94059116223456753dd90a62fca9dcc09d27713cce9b993dc90a73ccc53288531599500e15194018a3238d29ffc52b0a5a01da9fec3dd0c514fee7828864a7f3117c56753f784ee09a49f487c6a7eb2a6c6fe8aa8a7e72a149f8c58315294fbe9c693ed901241b29f5c4270856004477c53e988f6132421553e784d209dc96993e589921f1a9f1cdfd15294f8602f8061073d4f7e23783f9084d4f76568889514f14f6e537836d14594f660ea82569cf32b0c50c8a4b13fa39e455253d7a7ae1fcc3ff8a348abb157422953d795a61fe451b53d5900619929e8cf0527a22afa9a9c88320b3202440a8a4c98434d4c00990591842191c33b93cd001604cc0c585c51bfe128c11884230e221b8c3768792a79b0abc13993cb845606fa610d059055e4d4c00983a5081a10a41ce842700c213248bf847d08de187c0c5901100162f2411583bf27964f343788c210bda4d6c9e093d326e62afc5668a1d20462b429b9c88d26e54f4e9c78882a7a32b3438d8ad0a79b062c00583bf04562f2415793cd18432fac61093cf8fd621d419d85c6a79b0e948bf9251271a20249c785ed11054f2e11585ed055e1ba47a0864d100e06fc0f28beb271e494444153bf956e461455c53bb9586408c560538b952a28fc5488a97152628343b58baca69f283c5e78a6aa0b3004c007934f0fd619b4214839d00be41642e0534fa6a64efc23d847d271619dc9dd8dff27864d3c00553c99086213c53253c384ee09bc38853bba7764f0c0c5800b179209bc0df87ef0b8e054431453c7812a28d29e2c7f30ffa2a629e1c5c5024e002c5e4826f037e1fbc2e0538ba6a64efc237847d00261034214839d277a017c9dd8061001e002c09b82770e1e171c3f385251e824e2c0f28bc507854e2e4368e0303820e94359935b271e4e2a9e0c811102a291a9c5d38b0cca2afc4458abca717380c9ad866526b22a4454f938b0af24e329add35b157e200454d4b37957e2b4459b8acca77f004c21384230c8e19dc02f84c327774eec9dec18b030617129ddc00f00162f2409b826f0b8e1fbc0df53b982a604da9abd35714652fe614e8bf8a76f2b2455d8ad114321c846975357945e28a4518912714494d4e009935709361394277935308454bde3b492f6a76b1c743d153b3822a045c0ac80caa74720249d18aa6a7632a5c28c8aa4a75f2a5431a8a92a7572b4c5688a9b143a293c56387f722414d5e9ab85fd27554eb652b851914a94eae03e8013001e4ea69d285c4a74f11f42378568a74b04dc02f8151084611f423d8620a747202440b8ac4a7433b9c9cfd37f273b4e649cdce03253a4e529cccab9153e2adc5409397886e32ea9cac6651e3e28c40e68a16a727209c9c8c7f30fea2afa9c7c84310962b3267dc7fb19f549469909250a71b2b2c8c28ac4a71722049c48db5204f409c565538995721dcc55b536f8de21bac21353578bfa4d5a9b5c7f31e8d4d5e9ab936b00261bb421184c30dbe19dc32382af00fe4dbc2e25387958a2d54549538599962b129c1cacb1e3e2af29c0c07f00fa0b8c0638f3f078d4dee545937b15a14dfe55f8ac7143a49b451b537d8c9a2d429bdcaa9159a449c5635379954a2b0c9ba8df8a6ef2b0c6658ac8a2cf2a2c5548ac722ce28029bacac3086e2a1a701ce03157218d455b5373911e29d29abc5fd26d64d549ab537188f6187a9abd3710cee191c157801308464d5c261917f0b8a1e341a3869d037d4dc633b8647055e01fc29287f10b8620849b7c34726db)))) (q (q (ReplayFast.packedGroup 6 0x2a4aa66d3dd1051532e0b0816305c5529e03e94a6a993320452f54c794ae03544f554a5966e19dc3368c21099e1acc634914320c211bc23d86e30dda177ca5254c38ff21fdc51354b596aa2952a52d3dd27ee133ca0283c327564f14a5a8161294a5314a0192d305ba027ca6154c587ba189aa5ad40527564f141e193dd27ee1784a529403296a44c2a52c525294952d6a5a94c38556522aa60c1bf00ed52fe2c3857913e552f63fb8cf8a9772a6c5548dfd15a552e694d8828a96f0a8c71a54b5855a44c2a48ca9b06ba29a289cc4f700192cde59b8c21292216bc89c818b099e31848d180131e720032a59c36306ba288aa58c0ad00e952be56d8f0914ed52b65638ad310162872a55ca5b174a29baa54d07314994c1613b9304a94b52942b88dff030e529e03f83c8a94b15c48ec85c8a94729945278a79158e2d7c50e5391a7222af43fd8ad2a943353c2e4549f80fa060c6ff85c8a93b2af456981c5159d2cde61085df166d526e5488b5515792cde61084cf085631849f4840d2922062c59b9410a9334f444314b3790a64d6c2e586b31bb21bc43748e03166e380c9e8885326b6218c9ddc88d0cbe2aea9b0ca1527762ada6ecc26904ee37643e393609bb309a413b935b0b961f1c6ec549198420e7463080111a9e14ac2e4548f82fa189a9e7ca951dbf06a45514dd9a7a250144314d4f82ae060c09b4c219bb23b7c9e7866d18423a8c1c383890672018c2618714984337649e7866d27863b7c61083a52932062ca3d8d4f0dc61bbc20e93dd291d353ea4c818b1dbe37649e7866d278630841d29465292213dc8e188431a9e3be2a4ccdd9279e19b49e186771dbe3084359806f135e5234a43896b00f200d401c84a328ca418423e86e30dda40c42b893dd280a525e6fe896ea92b45ec171548f92be210ca4253cf9dbe376461083a5073a4ef4675948d291e524427b800d292a4f3c38a833910e952563b3842700f2257ca498b4f2061524e37886e90f25524638787130fd60d1c2e3548f84ee20c403b548d8b8217143f583470e293be60049031101252126a7c6eb1a9d3b7e6ec8ef90cda4f0c6108edf03163ce40068009288e1bbc3768015291a21b48e1548d83160024818880924ba17b41d28849112e220a76fcdd91df219b49e18c210d6601bca23847d08de1bbc37694871dbe00d44b08571101221b4a2f4edf8a5a3b7c0045487830601d429685c2a8bf25ac4af8961002a25bc3fe8579112e209aa23d465288e108a9fcc89716a93be66ec8c211df1496e55e8ad327f22b1277cc39d277a44e477c94130b823ce427b91a300c2496a77cc39d1df200342e384290fd6511e030925ea27309dc7aa925a9bb321b461091390cee3764a2f94470d66521c37586e10dde5194675948b0a5600342fe9480a9174f044b1891f002a2424a0d8914a90f308489c86771bb2517ca2383a50d664e3c82c948520b2521c4d794810a5652264b0895f12d625bc4458dfca90f4e3c2929481290b17b4a108882a90326bca1c85c0a8bf01fc137826927fe37fc67585c700ee0cec096841f28bd51ee00484ef19d714b4675545192d625bc48d9481122907d600b81f49bb321b46ec543b95962a245628aa7198f18d46635401950a285c5608aa328a227ea6ecc8530786511c89c86770cda308435983c900fe4ffc6ff8dd90dd61b8437794010fd2207c2e393b9226251eaa00d3c110a650eca4294790bf65004a0154858bda4f0442983a5178a15d42fd937b110622349d89378a8af4ec428c9456a8fb2b345278ac71f2a2872a1dd44707924ffca1d547ba8f251eca00d0b5111a29945668a4f15362aa45639401146d42d65648aa514962b0c9ba90b4a8030a74a00547ba8f24f044299402a8f351e454d8805146d51e63ff87fd144d500ea0193fd1451500e706817114be4eb451c8e3514b94ff65108a1f1462289ca018a2ea24b15cc2b485971e6d3766a2383c900fe37fc61093ff04d209dc1e191390cee0e9420686b31bb21fa42e085c7277244c49eb9125280a4d4e82c93529bb3511c1e4826904ee44e461083a5081a51ec6ec93d7224a50149f3d0590d664d4e7d293c6a24b17b442986b30dda1b7c2fd87c709f64d4ca418a9915122a9c2bb94789bb3308489c83c328f6511c1e4807f1bfe4ffc13982770cee51f46ec86f908fa11ec21092d327fa51fa6ecc5ed288e0f2403f8dff18424ffc1e191390cee0e9435986ed27ce51fc17985fb224a3764a41c88b15362aa45638a8b290314646694dd995962a245628a1b149a37645535125a71a4494a22547f85ca4ee42e3547d8cda1b8c35883f90aba114c2b38bc0a8f7511c1e493ff0cda50eaa3cca89158a41ac55354779f4a4e32a3aca5d230f461c50354738b223cdaa10c5fd001a0024a1091c2a8e300340049129a2524bc2a37c79123594f1e53193c7143551b6a0a8a7b0afa2a32a35d3550df151a62be857914f55016a028ad311222b42a33ca6502e228daa32c4c307f6108aa31ca6515a6287451b8809012938865208e21141d518696982e2a8bf095c031545da82a29a2a2dc89502e1516652b927f1451515e38e8aa2a8ab202441454538fee1fcc54d4fbf8bda209ca0a8fbf14a944969a891252719514621b8e1aa89f4eb452b8a3914a62974a26c43b13d5512e54a8a8d14f62a4c8938a96a893) (ReplayFast.packedGroup 6 0x4da42e34d35a0de1bdc3bf8d34a2ab3f4c03a4e81a7720b8a63dce0d23c9182e20686b30c1614942968c610852109c9f4839d08fa11fc373886d1c06017c9c8902f0bda3c447408abd159631ec5694e81a7224d44740935127ee4554a9482f32a6a045a817c5c5205e04daa9cc31d022d182e305953798c221b29b4c1852771182e3599369084e11f423d86e70c153a069288629034a3a02a9ac1a51e4d182e2fd935118c24e44206860b24a218a40d28e8127062b4a740c88b143a2aa4500831b1d01182e206860b2a672af4a97cacb1e3e2b4a305cc610bfe17f42fd93511bfe10a42e3806100be17b49fb8f212772182c00781df2a5e54c61479512aa5f4f84a9482f305ca2b6aa96c787184154ae5318d8d149954a69c88828aa2730ac3e35155a7ba4e44a89915495b32b645728a1eaa4f29941d98a4eaa4b29945698a4f1552280415183b31e9642faa91ca4514923d2478c536998c24da2a90ca5b075229baa8fd06f084a133c2e054f194ca0ea453c54eda4a252b65318a7707524e32a4fca5f075229ca8aaca63149a0ecc9c65139839a28da610c28f0f8d182e0048136868f2b4c50e8a4f060a52b219bc3a714dd040e1d28c21099e182c08194ed0a560fec1fc83ff2272527c8aa8677083a1bac370878d2782010ca748337001a0f1c742837b1dce4e3c2fe85c909f20d1c1a286170c36095c3f883db103e466ca8d94f12a3b2b0c5438aa514964ec421d89fcaa372204a8cd5190eda1dac560551995861dcc56443378b960efc134950f066e0d548bd83870fe251e49c78f33103e219c9bd5501863e0b7a8aac60b29da44e4295949f07f20fec0818c21099e10ac9f486f10dd21acca74878d0b9645549ad95011e660efc00695038bfa13e2a80d38f27a2218ca3e54ed9842133c08194ed0cda19dc83054ed98c230829c0c2a92a01376637586f10849040e61085df0206376433b860b0a5644e4a4f83fb1842133c2e594ed280a4164643945300221784031852b0d66540ca87800d0bfa17241a293811f49543e137826904ad540e8bd8fa4990f2a645658acf190e2b4aa7ec71d14e953b66ec86770c16040c2959139293e0fe41fd8c21099e178403194ed0a5617241a3833b04ae1efca814dd98c16040c6ec913987fe0fec2958715278620c41a385c9031644e26eccc210bbe182c081852b293e308426793e929fa0ffc1fc83fb0b960e9420686b327224f446ec85e100c64e3ca02949d2a1e20244319517958e54565de8ad0aa1f1acc29585c9068a0cec1a3950f077e003427c86990fe1544e7a58828aa1f41641d283c704d2095c0e0950ea93b2af4565862f2939543ea0293d12a1e198c7f75511904215a2a87d38f11015436568889d14f1542e5488a9f1bfa2af2a83c2290e2953f6a7e85df184153f661084cf08561b9c305810307f60fe49f4847d07fe14ac20686b32a0e17242f0834700c62c54a7e550991162a6c55494bf2979540e12b93050f6a13e400654fd868a0cec1a387f129fa48cca818822a9fb1fc49c892511046380c1d294fd277e09a412b81c10cc9541e08193e918420ffc206818b1bb24f0c4188781001937660c5938f0bfa3764006549f8316527aa82c8210fe20ac41578f309fd73fac54f55039e6e15c2a80c2af03c153fe3f68651296153f61e38187031615c2a4ac2a92929040e61091430c16133c3598c6118d219b433b847b0dc61bb42f08063020653ee9e182290e221c5425487928207177ca0293dd020651e4a70cfa52835040e154917b22f2538417194c5020553e66fe896aa9ef061c66654f586520fcaa0dd3dd1596286c5628acf28362932a79ca490e3a292aa77cb1d29cf0e1c8074b37a7563e945658a1b158a2b3c97b8a76866f0d0c19b825682070cac08186268c1730842678b370cda19dc30593c329de4184a7354ef802642d479c818b0019539e3058b370cda4f0c61084cf29ce16cc634870f0e2a1b8c37687932826089ca7454e79842450c3058b370cda4f0c3598c6908de1b8c37693dd29b2177ca0283c9030e15c441194a128f2536c9e3946329c737f4a2c54d98b5e1c3c27b8792a16b14ac85a54a5860a202aa50c7f11e2a0ab403a50b5802212aca50460b966e19dc61084cf0b960e9420686b3294a062ca71841d29ce1bac37080430bf617f42f0860f0bbe182c006806304de09a412b94ef29b20e6c1ea90b5233653c64469434a9df4b4c1e154e7966e538c20e94a51842539c37c818b29db17f43069305001953ae449889114e9539e59b94e3083a0fe461094a50cee19b426786b30dbe539ca7585df296953ae0c583c307924b4c137826904ae53a62f08062a9cf062c41086051792003413b86b0a9cb4f5c41354e3a94a308459b86770cda133c63490610dc61bb42ef93dd0d665014a70947929b64f1ca318dfd0bf65162a70c5ad0bf64d9415582ad2915537e54d8519155153763f482ab055a3cc2a52cc21294a004429583fb294153669ac947928ce4d64a6d94d928b215dc52981711449536e52a8171144d53669ac8cf928b1533ea678a94a9af32448f3d1e7146553465e486b0a96b51e4a31940526a24f1ca5a945902e2289ca688a24a8c75014a315131a2624b4c06394d5863a0b72a69ca9919f22a9aa1fd47910ce50faa5aca5514a652d42bb8a56a9a315dc5aa54cfa30a)) (q (ReplayFast.packedGroup 6 0x41b42fd94bd0ae2058404d80c701f6189aaddc84310ce52cc51091bb14a152f6292847b08de450c2fd93a70ae21fa4170832b01fe189a2c0d3c527ba4fd4a7195b72b6a4b4ca5e8f470b02030418e82dd0556069403a919aa97b4b4ca3082e505560ab418e896f12d652fca5e55b994aa37f452b55b790520c5cad655b594d237f453554e3a9c6536aad9d4b32b122882a86cba514ed49ce939950cab63219c4318e310e3a29845d28a74ab5f281c52e8a61224228e2ad6ca0f1bfa2832ad5cda914ed56a662894acab4f2f0c2e0455f8abe1fc2010c86d004156963b68da8aa6b4f7456c54b9909e30c47f8887ea14f530c8364fbf82e236a451140218c16429c376802128ca39fe29285fb0b81008635980210c16429c36f86ed274a108c2648e7f1f7e4f749e28fa5274b2b2c50d8ac5253f3e545264e7f8c16429c37686df0846132473f8fbfa4a2520c2f68eda9cff1acc010860b214e1bb436f93dd278a108c264953502063efc76d85ed0bfa52e4147882905e639fc7a54fbf8846519442986770d664f847df929f0b8a14b49d255a38f7e0fc2ad0c5fd0c3d54ee52983a914cd54e631a8ceca9ab298c50d938d066228d2a5cc00b00125142a3fc883293e1dccacb50a7aa6a0084853860aa53f4a7ca3f53538bf6171430f85912aad429e9a9940514c62b2c8538acea88f0bcc1725353a0b250149a985ed1e473c8ca238a5ea6a71acc33b940520b24d4c211805f28ca4f142e293b91b9252e2940c7f315a22b1ca939280a6a753549a9940d8a4a11ec237847d0bf618842b881a323b2170a9a9c6b3280a4f149a994d5280a4164429953b0a4a11bc23e8677274e1fa42e1940d1d01535635994050dc64f14a0d842120b2214c33b95a128064b4ca9c80eb01d20294a6a55398dc6501442993c527564164a01847f08fa568c0d29538ab471acca5f936aab434d5482c8853280a54eaacfca6102e228caaceca5f02e228c2acdc0a3006949069208a32973314945cc55998fce410aacbca5d075229c2a9ac02100fa37fca9a95970845558eab1887eaafb17fc2e2544799ee2982992d3250e21008630580210dda19b4a328423288e1c3c38a84c90f02521495e40218c1619b401086e31d9e5194211957d2b2f1324a425591a14a298aa42c5ff0b8a05e431240218c1619b4010956aa75305446e441fb895207ea8aac22318530a2c12b498b922a258448494a512c50086614860b278a11ec23e94050cda1acc010898b22aa17ec41187f127520ab49a953a9a78a50149a9905905564f24483807712c60ecca425155a6ce182c33685c322aa4e9441180a90fe1262e614847b08fa008430586770cda1fbc296898b298212a42fe93a8931714b4292896b122a258400a890912de45842bc83051315455621091550a4a11bc23e86770cda170c9d385710fd2028c01a94c1a57a5302614d4050c164f1433686b326aa17fc2fd85fd104630a43f8959126a530a629685b92ad230a20b5c4a902d53fc67f88a74ab2b46c4618925caad7519421194470e1e1c54ab4805f001e55ac03e8792ab2705546e455918fd20aac15694a100ee30a2a06c5250b8650342b851558a4a01f48aa86070b854d9e2549366a9831c448d394c10f2500862ff8020ab1f2a8459389f8ab1b2c9c4fd558ba6ea3952a5fc581154e2a642bd89fe8b0352fc546858113e156261b68a50985340c400591c3236245346148014ab0f277c8e14ebd82aa3af25d9c80917650c9e193810eab0b295c5208a6b074e3882ac1ca3d1916291aac0c63515dd55fe3f78f4327fd44360af910ca78b4f14a298ad2aafb5194a239569001555ee5318a1b158a29dc5af8a4ca5f74bec0e8529ba53628faabcc2a3149955de8d68f411de955d640182c2aae7026c01a55718fea2a4294dc3a714d1182ea9b860b25361fac2968c610852109c9f4839d00be018423e870f0e2a497cab7d56b2adb17fc817556b826e4af427b85c4aa9b2a44aa68a9aaad31c3c1388714aacf0bec18989e8aacb296c6f08a44aac755843b68a4b1b1a2982ab0ca5d1b1a291a56ccad9105124c600491c32372002c4985213946e484c516528f8012470c8dc800b121e0054395928eaabf2aa454d8a37193e28028aac07b0f264552aaec07b0f25556e5308c91146530ae39581aa8c17182c94d8c610852109c9f4839d27be017c23e852d0a4a1f9c3f588530de640bc2f685ff0bfa50149a8946f27fe30ac7a05559957a3c6456555578c4a05e40d35555aa5253b2aa9ca4508be292aaa8c45f14e9553ea8c887eaa9b2a5c22f8a92a537182ca0286fb08de11f437986b318c210a41ce805f00c217042e391e5208617b479091d91b92003c9a481df26a254ac94d9528a53317f4005460b8c164a6463089c2aa7b29441d68a38a533182c94c87eb18c210a4213839d00c21c3c38a925f0f0254d495e529998c254f494c904320de11f4aa5c19d209d550e1888972a5334e4430586b31a6a1b9c9ee95430f064a643c0800b238624244b0888b2a9320a4aa3c3052299550e3058d3508f6550ca9e55458ca24af4388554388520e74030870f0e2619446108232aa7b3184a9e55418ca2089c38a5155824e04c48aa8062aa7f2eb48a6533183de4cc2a9ec60b1a6a1b9c9c89251068e210c9ee839d0b8254ee2f68f1caa6b17fc9aa51e58b82) (q (ReplayFast.packedGroup 6 0x11f4213842300be19dc860866d0d664e8c74d8beb2c1558362fe95f4ac1739fc2ba925127464f149b2c82727193a6e5f593c52afa33ac860917f00f24944a284c9b8042040ca9b8beb081a1acc74d8429084e4fa49ef935b00c24d9437886e919d62fac1548e7f2afa57949ac917f1c061e34a81893104560d2c1bc82972a324d8464d8278ac0f193403e807b026656643c88353036a1ac29b2ce9b084e4d94214806100be00845f5935b020654dc67582a92afa581cb0583790696583403b8234ac1b0aa41bc834b19d606bc860560b8dce103414b93550bfa5824484891f121e408c00a56098552193400581f7045609e41a986990b761fc2b03c021020654dcabe8e7f084e1b9c6758beb0d663b3c8bf895725e250149a8896112d615e49c94c37957a284c61b8a6eabeb002c9e58f4304ce1f1aa44c5bb06a54a3e4b0807700f201d494753659d3610a4030802117d6040ca9b8ceb081a1acc73f94892bea380c9ad82a90382077c0d7834b06f219949b25603959629cc5e78a16abeb1acc01081032a6e2fac6758e9b085239fcafa842727d2522402f82a92c06413c1bc81a526aa0d2c06385fd05ca0f9c3e382710f2958063599600ac0b2584a4bd49712d5580e3598e7f2c034d9492893a3271a57f46fe95ff9542283c5519201148157f65498a0d152a480451f5365a4a24d92a44d3a322fe5222aface9b0de555f6099957caa172a4c2bc8aa0a6cb4e8ca854e9b8042040ca9b8ceb055219b433b93650dd61b84377906100be0184264860b06aa3b9c6758beb055239fcaf58f331d36171c1a095fd0d6657d274dce7f1dce3ccc74d95fdabf657e41d6926f0ffa29a2afdd519271e4d6444055f9947e1ff45274e9b9cfe115c3c6950306aa3b9c154861f0bfe16ec1a98e9b03ce4f2cafbd3ff046957d674d81e7037e522a74dc6b32a324e3c9ac8f332bea2c5c6e792831d3649ba58bca47162e292aafaca8515822a8c52495f3886e3baa9b2c6770042040ca9b8ceb17d60aa49e293650dc6108c02f84c921824d4aa16c5250cee19b4a1695eca6a719dc7e494050cda008467586b326a6187ca4293510bfa50b4a28938f2bda1fc434f93cb12ce01dc77c95ef875a258a9e5d3cb001557b63f395772afe51baa28d5692bdd4d9601082a9020654dcaf68ceb0dda108c264866d1cfe187c2f685fd0bfe5144005822b06a616ec9b25451a8a22582af8ca830afa2a829c6ca4d14ee0eb49c655efa06646c461b9030a1830aa41bc8f3f218157b60108beb020654dc67586af0df157ae8bf80792bd31c3cab487928d5f4f1433b82a9084245eca4a834b1ade04b435780c7044a3cfc4b08909122a00544b19273224154de15484c3073a45ec33b834b1ade525409a86af04520894a1c40219dee54dc01055e785465742af2c07700f201d449855d5958e2afc5688a1d21c6293aab7c7e9106a575412882dea81b117c52d53b7a5ee223455f8f1915994bde9db8a32a05f0ecc85f4021a05e008477b84270dd21bc423e93e918c2103497b940d26b24d5431485fd034a40b4ab791f9111a2a5c552908313f940b6af195e1205955bea939434a5ef40bc0108ef7084e1ba4378847d0852018402f839d27d231849ad8f3325ee4f0463d956f29b64f24af18e7f0c5633b4a2c52f78d663ccc97b947caadf512c387925f0e2a14b4ab755cf948a0ecc9df502f80423bdc21386e90de211f4214806100be0e749f48c61020633949f0902f2b9e06cc0ef4ce588fa0c7c5e293550fce1fa48f285c719ca003c790502f98c20e74214806100be4f8414b95cf03be06bc0d6800f0e2a55b4817878d0bfa09e44984ef79dee00843778c6910d9578e5328ac715a23ed452755e1a4fe28cc5178fb5143d577e21b81ef2bbb1db434955db947257663b68c1eabab1fa441a82e0aba7280c59f8a1ea5ef4f0497b927f145e280c5118b5f143d4bde5038a5d14c2294497b8a5eaba30c0c85f556b94e629245608b5f142d512eab481fb1ae13bde01086ef0dc21bac33b866d02064184634956b1ded459e1b1905e9def214c264806100be1bbca328c6900861b8437586770cda11fcaea95d928f23bdc3f891e50b82171c419881f106a17b48ec81152ba24dec8b3888d27613bde37586e10dde010c28b85250a5a574c0659485026e03ac2e285ed22ce0c8c77b5167a2ce512c4468a87154a15dc9bc55d98dde519423f86eb0cee19b418f82e123ca1f9c29680c7183604141f8829504ca099c0df93feabaf16745e255d580be11fc42986e10dd63ccc9f095cf28f2574c3f8881f2ba1574ea3c86eb0dc2214c29295d1a6b2500aae7c47f0c160b8c29691e4ab9b2adc50a8a71126a28ba816ca5b23c229748168a60ab9729d449a8a32ab93267c52755c7943229d44cf8a4aab8b284cae1ca6f16be291273cce791465570614391908c170b8c16e8321018d11fe3f785c720863722010c0210bbe0084305847f0dc631a223fc0210c1611fcae0940488ff0084305847f2b831bb463455bd933e293223fc47f158a2b3c3b6959088ff0084305847f18d152f642188668b0311542b8447fa7ba450c26785cb0cee1034359847f08de4f142c08525297a56fc2fd92d32b7a4e9c2b881610fd2026c16e80fd018d56fe9ee8fa4ab7b149426785fb28c21fa49d354bda78a11ec23791430d66) (ReplayFast.packedGroup 6 0x21b461b8425242a041420686b327064dfa61bd46b0042455c61b4ecf942a1dcc50b4c37a42a041401084d929623eec821946b084a3b3c15781030d661bdc23e847b186e0d2c73d89a3037a514261bd3dd285e1034a898c372a3e54baa89cfbb0b8e4f749c7812d06f6018c2f688c507ca544aa58c42527ba008476782af242a136408281030d6650b4112834b070e0deca17906d2961547ea17906ca96328d45658ad314ee2d2c55e546b884a4854379545f86964e161159298a42b008490a9157084a19b433b8ecf0042136415787f1020a040c35993851f7639fc4115385a7ae0abc3f88807285a08946fb834b03ce0dec928906d270a2b2a90ac02109b219b476782af0fe210940828103242a21d41c3942d0bf6208aa28c5fd279550b62e085c3098604b4031541d94920eb45395215a80a4f5c33682af0fe2201c35986f9084251ac7dd85c7025a018c112834b06f62cda767c4d90042041435994811f7633ac8218961123201dc3fc8cb1101220a469ac86d284132c617d89628d3f4f5c90a44258042040c2128ecf12ae1a7c69a8cb1055e08c400593f982660d4a69ac6e71a6932c6212864909b2008408281030d6632c49fc86490fd21a6443a8eb10e1e0e242618062a7f34dc44b08919002a24243fc83111c7d4a0e26c802125060802658d4050d3e008408286b3073a32c290ad21526e30ac43f85215a80a258448c890910123e7234fc4250c92136401081030d3e0abc7a6869918011a7e43684d9084a00844ab86df1d9e041408186b3280a1a7c65884c30b7a4dc43f4834d06a6091c031837d02be48540c494b0a42b17b48a691c3242a46c29b8d40527ae41646008d5985622d0a658d3d720b233ac5a1469f80421b7ca02810527ae416435989af1685109626c869f004232c4373951f20de410c359810519d63564212806103ca4dc29efc2f7195535662068919121e247c484862f1ab14efe27984f70d6132c634f84d9004204142068429073a018467590430b82079465893718bfa4d9615793538c9a4f2c9a5c1f700154a0e1c388749bef08940df469f8dc6008426c866d0dbe19dc082946519d6410c2e0886d1b6a17f434f4db58fd20abc64d469fa80a4f5c82c86b30fe21a7c9e58b439f4a258226cc021020a10342968b431aaa13641ce8db522fe37da6dac86d1b6942ee14d8a4b204228126fbc919121e4b3493689089b6b14b426c8b431aaa109c37895e50f1a4f7c1ce93e90fde0084081957d2a0624c411583530b764d5226ccb431aaa14b429287eb00421acc377946509b245fc387891b259a25bc4848767086e205c6fb916089b321b43f58b430cee4184264806100be14946aa86ef08ae51943758021020a040c20686b309b236d2752c29b1c692c5e4468ac289b31e349c7852526b214943f785170fd655f4a81800b279608ac0f38e7b06a60e8c2dd86250c3e06942ba8b17144a28bc51489e709b2287a58bcb17152a2a8c84189fa962f51e458b829b0fc64ebc31a8aa1210627e26dac52d0a4a246c966896f002a42ec48f4d558dc21ba42134b4390da00845a18d551d4a10a40308105084e079429293a308fa0e749f48db52afa4a0a89cd13914394a0e3f787eb2b4257d26dac52d0a4a1acc4b0896b00ee243c03a896f0af25074a108db49d4b35545a186f29aab21b45a1842900c2041421381e50dce11f49ef839d27d214b4292802102061acc9a894051aaa45fcb024d558a5a1fbc3f387eb1936581cad095ec993701dc03c807528dd2d0e2968105168611f464d86df10da4f5c752896112d6246c4af80151012225c6aa4ea5993621b436f8021168611f4a3285252afa108c25a85750a5a0414359917f285a4d44a02938f09ae4a0c4ac899d13ba2a645698aa7190e28d45678acb149a17643b587331c863a944405283a80a14949a894e4a4e71dac5684e9ba506292a64dc021168611f4a3285252afa15d429681050d664e8c64d93d71d36258448c807700f249ca74dc021020a19dc5a1847d08f251942928c9b2afa1fbc3f5917f0df2583476d92510d6615d429293d727464d9271bca71075a291a5a1c52d0a4a1acc5a186df0dc621b471b896112d6246c4af896f002a20242bb93f89c6f04145a1886d27ae1b8c21184c900be519436f852d0a4a1fbc010840d0d6645fc9a894052afa4d4ca1685fd0c420694a5f882715322a9c51a8c9f13fd2d0e33b852d0a4a041401086b327462d0ca328e3727ae55f474d896112d6246448d807700f225bc2bb9273a69620b274dc02128ca55f421184c900c2017c29287ef0fd6041408186f91d360e8cb068eda9d371fbc1a685bb0c3d38de5a180211937455c37c4b438042108495986ed0a4a4e8c29686b328be1fbc010810326e217f42ff85bb1686002a357c23106a5157e5228a6f075a4efa086ca6f0e4229ca082c021020604142678c6118d245ec37186ef0dda35bc09a85df0d5d041608180212a6e0aa43598beb19d6326c23e8479084e108c336867700be0184860855f1c6e1b8436f93c50b420a5cabe8e9b280a0414484801512be259c48f82870ed64ed2082c2a9020a18942fe9608820b041408692de9d3733ac767917f12c2202493994508abf14942af85c09c6f326c23e84270cee0084081953719d60aa474d88370b3a38da74dc103004254dc73f8ceb1936)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4d561bd8c28a6a7220c6e68cf71d3530a61108c28a51f29341d68a76a0df29bc6088a449e37073467d4dd9844250425e9c42507f60ffc26c852b0b8e04b482185ed07f2040c3598bd31bb241bc1548f1b22f60e041bc84c9251e1e1c3e382670d62201c9a98a77149a0eb49e9535395c654a2947c00d052637a278dc3ff06963c6c1328c369e37004c78d8234a0df376421283fb0a56171c82183ff09b22f4c096810320de17f40068787251e01842648c2107454a3e6ec84250a560fec82185c7025a0ffc26c8bd3020641bc2fe800d0f0e0d0419f8063049a4d8c13c506f802607841ff83f920de018c264928f0f0e1f1c132826706961fa4358528f8026003411a81f906961fa49df506f87fe3c6c1468c3704ad3c6e0068de904860d2c3f48d27277d376621283fb0a56171c82183ff09b22f4c09681031bb20aa437b841b00c645ec1a58221048600346f4c4e909ee1f1a6ecd3dd084a0fec29585c720860ffc26c8bd3025a004c20686b30bfa003437b841b00c60784110828d04ae4ad4a8f95329b9b29cc69acc11149130de110827127ca018a5e9c12d0d6619dc20e86df083e018c2fe800d04420a3412b917b06f64f749e285fb0d3f41b4a1d44d98a56410c0fd95690019109601084d9084a1a7c4368bd3135e1704a168c3726aa52046ff906f055e4df4112807f0cee4a3a61bc0210452130c6ec81031e6634d41bd8e7097a7008426c84250d3e21b46e68fbb0b8e04b46758105081a1acc5e982af26fa30dc2fd8de9285e4f4470193bb26fd37a63778ed1008620cc41a80cb2672045473c888d26f52f4e359891f12be223400a86eb0de21b942fd890f12364d6448a8bd312dd1a7e21284d900420414206869f1e360d546f485c10b865204a168b3b098637fc1a0937d070e09446ec807f251e50bc9bf92a1a71e4fea947c66d26d937a64368de8a5074f04aa74ed18cda1fc26f4c02109b2109478d869f1f76171c19f81051bd24df41a085ed081a1acc61b8ed121bf4e3ca8c887f288220445608f1f156d3b462f686b30cda19dc37081bf03ce3b427ceca49154643b44fd4ed1a7824e3c84d93769bd33eec7688de89e371a7c21284d90042041408188751e365204a1682af25413c6e7dd90431f3a37a4157945e9bd33eec675840d0d66247c48c895f002a1ffc38e8f1b19d61acc3708de89f3b3eec821840d0d661bac37886e51da20abc1a5822b001618149cf4ed18dca33ac359891f1bd324544848f9512c51a7e21284d900421a7c6f489af0b82170c1009283167604cc1a082510986376425480211a6a19449a994c09a6b130c6ec84a900ee34d4388866d1da137a64368dcd986e1a7c0818021242a13646e68de919d654bc768c6492bc937a61ce8dcd8042109426c866d0dde54da61bd36f08491a7e21284d90042040c738869f10ea30dc4d785c1040201dc03c822917ea34d63c994930dc241ba61bc69f02060084738842509b230dc69a8ceb0b8e579440e86491bd21c5269ac5bd20de0d3437482b12bc930de34f842509b219b437086ef28ca512a34fc103004239c443a84250dd60084378906f19d6243c48486e5122a1034082942f1bb62462212c425186e136401081030d3e34d4100928306f6494269ac1030042136461b8425242a37341ce8ceb208601dc69a4dcd8206008426c8c37084a1a7c336886d2a5e494426192b48d3f39c443b869f135e508a34fce710d3e33ac821807728411a7e73885bd069a0d3c158822f00ea5082212cc37084a1364010810502061acc9c192151f3a1a7c86f8dcd19d6258448c8915002a32c476850dfaa5e130c958947a8d3f109434f8f9d0206008461b9383242a041420690df19d6258448c87f910ee4a3a86fcc37084a1a7c7ce810300424e0c90a8105081a16f443a834d27ae0ac49474f9d9f3a040c0108c372706485434f84d9020a1acc86f5215a2fe16f435750dfa42a373467589611232437c4b14dcd8fda16f46e65215873a54ba7cecc370042040c7ce8e71855e39c27cec4250d3e1bdc23e9383186e1364010810502061acc43a93d727ba3e7426185bd069a0d3c1588229242a018c0d1904ea8f754bc2de86af03f6544c1a98229045e018c0af8b43296251ea5a1d3dd27ae2d0aa89c2b1067a023603b808c9ab34f5c9ee8d592bd14a5e65888288d3f19dc3369383186e109426c8021020a040c35995131d461a7c94b82af046239ec0df5297a7ae4f747ce8d598b7a35641a64f9da7ae33ac821929712c23e7448c469f986e544c75184d90cda07ec9c184250042041408186b32bd216f41a686af0fd21a7aa89c66d186e136401095130dda54dea32952f8b8e0d0438a55138cda4e0c61b842509b2041401081030d661be423e847b08424ac40fd95e90b7a544c357c2af0d5d544e34f87e906a608a4031815b0c5152c60c480aca8d71944af25383a706041461b928327ae008426c82010452170c09985c10952109408186b30de64f74a35834b17ea4e043da8256a8d726bc59d837b04a248543288f4d1e86002a9c1c021186e136410082290cda1c4433b810525064f5c4d7842502064e0c1a58257055e1ed44b09451922a24244b1912100294e0e61b802109b2170425485c302660804114866d0e22469c33b810525064f5c4d786b316760dec6008df7100e48568368960986f) (ReplayFast.packedGroup 6 0x177c2f085fd0c1e582c79980632bd21e349ae53238bf64c8aa05ca9714662014acf540795a21fec55d53bba56a0d3a9dbca0d152a4e865489021144d4e5640b8d64a64710942ef9322a6bf382c513880114594c8e9af932315b210942d785ed099e31841ff960b085655a437493b6a6bf2b64370866d264610942d785ed0bfa57a49db535d85160fbc0fe824704f14c8e56c8425099e4bde37586f108553f165298a0b150628f44cf8a6695b310942ef8ad8986f09c41368e1c96872a0c2c18a9295b33f1420686b30bf64d4461b940515b24d7ca4e8dfd26b92b6635984250b9617ec9a88c37280a133c2f080630c1e2d0cb0593c51f8a040c20e8c8715b252d4adb95b505164b4c1f74ad9884a172c61b94051f8a17ec5a18c8726a2133c2f080632c164f142d881030d6608841a7955907022b6261bc5fb084a133c2f080630c1e18345a1960b0bfe3f141ff8013002216b4081828d0f8e1d9c3c38c3725ee4944a3f8dbba5a6208c6dd52f7a71e17ec9a88bc2986f109426792f71686582c30685e100c60a343e3878704e23f142ff85b1020610343598c37069e0e0495a9394a5ef2d0cb0584250c1a133c2f08063051a1f1c3c382711f8a4e3c2fd93510c1e4f142f685cb02061acc33b825725ee5354a2394bb26460e6a97bc425099e17840318b432c160a3430687c70cee1d9c7e2938f0bf64d442ff80130bda4eec43f4fc596860ffc21285af2ad2582a672d40b2ae22a625e9c82929a52d0e2128103004204145a194ef18c12d0e26785b122de16b4359842908463b4437686e305620abca028b42974f0abc1128352884b109429583fb10da17047e28ba7084a0fec1ff84d917a6040c6724f21818e3bb2672d60b07f614ac20686b31e424fa49d0847d0dd2501c79986290346339497b54078bf6214c2f695fca74301ec9d052f7a80e4bda790d60b00fe0fec2958011083a107c28a96111e663c842e356118bf617b437088532bf9583e18f82dc9e433c8475e8151106e18a2b06c4f70f21582e2fe85ff0019582615487f0a89351245395607aab2004c0f086f5083630a29dbd38f2bf93f1621283fb0a56171c0969043174e0ffc26c8bd3020617f40068fc51e6657d49db5605952e2a94affca4b21da27f29dbd3b71e6557d61548379063e437a9dbd55926b64f4420686b3276d501e4468acd143a501c55f4fc5884a14ac1fd90430bfa00341ff84d902062f4c2fd85c7025a2e9c7e285fb2be957f69ac954eabeb4e3c2f68e4b26a557b61358267202d437e1a5826507d53f16aac801300223f14154837921820d2c12281de9f8b0ffc725955926b64f442f686b321be207437487f1067e3f1441b861307d93f16215840d265620f40d282f31f8a3c64ad0ca85142e28c454a8b2313f5437eaac840d0d66437aaacc677083e30a695a8c2900c53af675e8f20a7d70cfc9c08256974f21b42128bd3174e0fec29585ff0de21bac9d0d3eb0b8d2e9e21283fb07fe17fc2fe800d2ad217ec5e986e50de21bac2f68013081a1acc5d3842b00c2077c9d095332aab2a2c54d8ac72a6f25fc5545533911e29a45358a7112fe299aa98d52914fa54be2c289f2aa5315dc2bd89eeaa3f2a04548858513ed53b63908cbea81f223c5378a6914d629c4889c68d14cd2e9e21285ff0bfa00345e983fb0a56171c09683ff2ad21b9437585fb0de217b4009840d0d66444c30a935b281e069c9ca82a906423bb4057855f2bfa57fc5d38577150a3c7c5455395a6b6380c9bf93950abd503e9c793592a614e7e3f4834aa22714ac37285fb0de21bac1ff840d0d664fa431488330fe20aa49cf50a7a5a63a0417182dd024e0c740634bd3884a0fec2958bd30b813a068898e8097a710941fd852b00222f4c85385c72086503aa6ac41d0dbe520ea419410a14f429ca028bd3084a0fec29580110206171c8218f2122260544a3f9250a9832a6428c8aa6a8bf0c1451f5447a7ba17f42ff800d051e4f14a3f83f125a60bcc41493dd29a94dbe9ee93c5104d32ae51f8cab13e10cde19b8a5aa14f10941fd852b0b8e2f4c0088f2102a2017c1ff84d90206517c853936f08fa11ec314536f881a4e4435985fd0bf614549a886290aea209c9b750a7820610945e983fb07fe1364a2f852b0b8e0044790815100ba410c88991e500261acca3f94c10dce4f740ef94ed2aaa511c85354c1820610945e9852b07f60ffc26c85c700223c84a2f805f085552c64049528a8ff17f41f7828f0019517e1fd85ed28be39fc9a88f22a8bf00441fd852b0b8e3c840a8904322261b7c2fe800d286e4f7442985ed28fe21faa1bc28f07dd50b6a758acf112a29daa08cac515122a644bf8aa697a721b45e953e5944e0734506536f95962af4567871b2ab12f4e21283fb07fe136429585c7025a410c009810317a650149289421051e30dca9684c90c2a4ad41f74c37a7ca17ec9a880130bda1acc61b841b290650da61bd405284249441478c370206018c95a936f27754f960098677083e018c9ddd25128424ad4614536386da35126ecc33f0fe12f4e21283fb07fe136429585c7025a410c5e98dd927761acc2fe800d0206018c110936305524f4e8bd834aa777106c37d538398524dbe9c0834a9bb3040c359841f00c64d8c154917b1bb20d2a9b1d0590bda4d8c7e0cfc115954d8e82c93c51f49)) (q (ReplayFast.packedGroup 6 0x2cb42e481350cee1fc41a29610973317742f0806305224ad430c859129e9260e29285dd256a178403187e50fd21a040eb81db134658441a883bf026a16dc4c5869f9732102a336c6b300421bb42ee85e100c619b434f93c527ba45ec0ed91790d020bcc322864713060e94a0c4983a7ba35bc09a938d12de25ac2bc8ae68d3f4f149ee869e884b4f74212906d158a10dc544466d8d66008437685dd0bc2018c3368525130645ec15481db0fe20b8c32286472ae615cc5968bf10071260e35980210bba1784031866d278a260c216842497a714942e48135044a088401c8b998896040a212d3dd20da10924c1c5250bba178403180210ad215cc30b85911306061c98283c69307260c3f686811e6e268c56cc251069d260e79b90368cef191432380348cdb1f943f4868103b6268c128834b074a4f149f74425958a32ec5654021884a133c07d935d00410d1e18f8eec820714ac00681330b91008621285df15b2109408183470042133c29583fb0b92055c008813702f24fa4215847d0c4d0d1e0819391084a133c63880fb15b2172c359839d234610ac214847d0dce14aca88940526a252ec2f080632a0e04169e88dee820703ec36f94050dc619dc3368ad9084a133c2e58103081a1acc9e2946508460044009852b07f217240ab8063020a476409b807d00f605e44c1935129760d1c58a8247048636ec1f482f317320c74a5f8bd297334d44a7193c6868f4d44a028791296a321c1a393170fd2429a4c1c82117310416031852b0b9200449e294052a0e04cc82c8105190e50e48608fa4820b54442c8898281f710942ef80fb084a133c082842b085214ac008847d27d20e7456c85c90bc24cc2347c81f274d03ee21284cf020a03ec97b935b085214ac9f491a3073a31c456c8103081a1acc2e485e108de04cc03193592a0e1e3427c800d04421a3cafa96068d1f1e349e88e031e6654649b0868f03ce09e413d865f0f462aea07dc425099e0414214852b15b217841ce85c9002210ac23e93e901f64cc609b81790c4d03ee9ee8425099e04142f08063073a4d6c8d185cb0d66541c07d933124b650149e88def27e94cc607d8425099e04148d1839d15b21784031950727ba10ac23e93e90b961034359944724660a44a5f87c70ece4cc4a8493a4a6634d6ca5d952329362a9c5078aa126622a7aa4dd49b1e3e57f2a23c425099e041407d91a3073a178403195072c013bde53b836d146903ee21284cf020a468c1ce842915b21784031950726b610ac23e93e918e2040c2b886f30a56172479b93dd0d6648cc928938d187a03ecaac8fa4820b10942ef81048473207c2b94105884a133c56c81051dee14ac1fd83f9083a08e497b846f002219b42e581030d6617240ab813700c601f40bc95e9288e49f441b83ed049a0fc2a23d3f71e6651f4ad895fb0ffa3c9452a53ab906649f211cc4250bbe08e2653ca5f14ba29446538a38864f010c19351838bc218641998062a287283c5508aa3148207bc7154347a78a50e211cc1051dee107437c93dd020a3bdc1fd852b15b21724008842502ae04dc0bc84cf00c64f1420e83f9002619dc33685cb02061acc11c8831162a1ecc3da82470c4e0fbc9288347297636eea1c950d14c50d1e928815723b24f142e585730b221fa48c19143068d08e62e48157026e01ec03e84cf00c608e43ca93ab288e0a446dd8256a88f4f749e29251295a50e6adb95b4a757133c0ab806323b24f142e585710ae6185c2c887e9043a1f1c8c19251068e09348a1c2e32b752e9e3f785b5206d042612183ea820b042433b866d15b210942678103020a1bbc8309465002214ac1fc85c902ae04cc03195071da2177c0ab801101961e3402186b308de4ce45d392b51852003427c84fb0c2e186c08883ef2a3a09ec9bd888d2a321ea2768d17b0552182a5d3d4790b964dec799938f1da111be40f9208820b10942ef93dd02122b6421284cf02061acca02810500c604b40b1912d22de0d343f782af05621724a1c84ab095208bc8a18f3100ea511a082c1090cda2b64212810329fa11bc23d841d29de1e3408284f90b6616dca4e410582061094336810929fa1074a77938f020a0174a0293c527ba19dc56c84cf0b961acc6c393ab29763b44614944702662e9c03a5447a062002ca7c92f0a7574e3c20e847d280a4f1429293a729a61fa49d58225288d53f608486f8a9cf186c1f74ed190ce218c8f3961306da53f2084c6eb15b2109426786ed28ca108c008852b07f217240ab80630212539cb0b41098cee52541549179018e042476880fd0ae2208ab0bc425099e1bb4a328ad9084614ac2e4815700c6040cb0b961124a1585e21284cf0dda519456c84230a5617240ab866d00c6541c9e285cb02061accb08947d27ba585c53891bb145d585e7d28a1b253f4a7c5655615941a07bc51f5613946246ec539561185224ad41f783eb034a0ca2afed3e3159555c62859502aab35254154824527a5544e50a8e37228953bea8382290b6e12a45d390372a260d3aa6ac72114dd534e01c80350ae152762e48ba7206e0ac4a1c547fa56a08a473881e12645511e649834aa6470a4495a825695b310942678ad926464d7637086e908554c8e21284cf15b24bdc9918103288e468c9ae8428a88f2b649918425099e4bdc081866d0cee41849aec0130b5e) (ReplayFast.packedGroup 6 0x8d2a0fc43b22914e9e5458437155140ae1c38b1c864f0c9c6acc5df10d932c6157835304f204cc00549ab856226aa337cbeb03b62c72193c0210d660c9c3378643205632c46ac4fa78a5633226accfa702d657a425185bd09562584158928b1ab245ec1a6528ba786062c993502b8c860abc8bf823115ee128c254871103ae018c3c9812d27861aba7d3cfa70a5614b44b04fa799923e9c4b04cb18cde190c193940527ba00843598cb105521a040ed81d928424cc42f6816b2bd2128c2de917b1d123adc6b79203238532c63378643064e1acc658816b1ab20e949e1818b00163be68e188431df135660b595e9095616f42dc85af09465014357947b1ab132c69eb866f0c860c9ca0293dd0d6620a4815852b0a5a57ac25485bf251632c2815d3d7064e50149ee86b3105219bc321802119923e9c8158cb103ae4cc2658ccb112314a2e11886af0e224f0c3c94fa7856204d499f89af0b9253ec9e184a30952018c7d38008999312ac205870f09ea57a257bd17f046206fc254871104ea1e4a337d38f064e50149ee8af719924d141549519251619bc32386450fd6514c61682f317f645e4030898300f201d403b9121a83e259a664c327271e50149ee934515ee008434081d903b60aa49c78327280a44845678ad315961c749d387e70a5a33229d3cad3130625849d393c527194486a8c938f280a4f7476e9120a84314ac292852d292d260e1548135130626ba890c1d9280a5084295852d259a242400a93c522424582a10d45303b20aa499f81db280a48ac2e185c1025a018c24f9450a8331104205528ba5163b7499f5415a456170aa08c52b274f170c2e0812d093e018a9c6c5cb10c54dbe91585c0a68b17b4aa7533f826a26bc81b922aa52f54649c7940527ba3b7257bc6b3064e2bda796d22b06892bde9eb940527ba538256ccaf700f116b61bd8e7b1bed0d1631284810c450c9e1a28643222223a401083271e5a4c9c099818b0c0e1abc56c82a91ade40dc2d64ad983161a044d18ad903b93cb619383450c8600843598f2d05521a040ed81d9252e181c75b85ad870645ec99f84a30f66135441185ad0fe14a5e321911111d24f748e1800d001250843f995491211468e18e931c9e5b190c88888e927ba3bc458a85ff27ae002c004816d28424a5a193c3450c86444447486ed00423cb49938133064e0aa434081db03b24e3429292470b913e9e0c391a2864f190c4749111264e1a0409986430382268c58a871526de128c0ee8063055e1abc9a2933b078205f41938fa6a6df09440eb835126c30ac44b05327801240c2796c3450c861bb401086b31e5a1a040ed81d9264e222c91589af00de257a993c2a90c86444447493dd26c24e34993936ea71b4e34295852d00e94e364118c00a6df190c88888e92b0d4d862929331a45608028d1c16101593cb61a286ed27ba3cb4928888b249a2874545831115362dee2c18b7a9e5b4f5c1a286ed27ba1acc8d18f2ca64f002c006800925e215f448d53178fde0d4a8d1c6430dda00848d185751de214944748b150e2211542b485710fd24cec99351118f064442744d3c31d1148ae2ee94e8a3471acca7250d78b2248ca474c4a90f021c3a1a2c3450dda4f7435988e9287617b4a4190d6a2770efca1b50d7a7ba4f14a368826a14f4f5ca4194111e5b209cad68829282a0c4451348e98bf60d12144c8bf11d20a22643c31b105931c6252800c93071724262917b0d3f35bc1a8826f04690d1637686b313061a7c4c19251068a26bc37680210d66149473f8c870b862cb4096813318e236b679b857298e32cb43f2868101ca07042b8857518e2076c0ec8063093e508a638d3c527ba48ac7d34bf1911651f24c1c345135e4f1437686b3130631c476d85110a163814096806317e2076c8604c7193060d144d786ed00421acc2928e7f0b8604b40998c871e5a0aa46388dad21813cb673f8b2d0a4a429c2b98569019e15d49b78a9914362a2451a89ff061e00ec79650a7a78a4f743f2868103823e947d3ca99143628d452689ff1b770bdc14d8c14990f16447d34b99843a018a4c1c345135e4f1437693dd00421acc5cc8983084a0aa46438cc9a5161fc4340852b03b22582643c8272b6e5172212d3c527ba1acc6438425154d321e35993c520d9260e4d793c527ba1f943f387e90d0217042e1812d1306076c0ec8063093e259cadb896093074f144c14b99868a26bc37680210d66149473f85c3165a04b40998b99055231c42b986770fe131c63f2868103b60764031849b093e01dc4b094d3121215d42c88cc922912e661a285250b8604cc09686ed1cfe2cb44d780210d662e642b985690b2203925ccd3c50fca1fa43408983934619b41a583a527dd21e65638a1d15a629e4405c317101519b612883a2868b1bb4359866d24a20d1434fd48310f2260c4458ac7159a2a2c527869f1551260e5628a8915962a9c526869f8c6a435a1a2c5dd0bc2018c0108525068a14942ee92b50bc2018c3f287e90d02075c0ed89a3173258441a883bf026a16dc34f94d28cdb17742f08063278a1bb4359866d13062fc415481db22f23cfc86085a1026a361c81b850b29892fc69ee9611074a51da4c1c5dd0bc2018c010852513060d161a282a903b6518486081351b0e026c89d85c8868b14942ee85e100c61bb45cc85691782))) (q (q (ReplayFast.packedGroup 6 0x5432aabc32719ca4f746164b999d662e62aa7d3c9108629e48e192b52a931e0c14783bf24160fbaa9ac34d069604b4a7a4adf8e7e0084a774829864e339437b93dd105228342f686b30a2630b441385750b0e2794502923315bd548e39b836f1d1533063278cc0a99b0dc44334829a99a17b41938ce505ce1bdc9ee86b30a262f3c41388290aea0c1418d8a3b2a1a177430f550d8a2653f491986270f021e0c0ce9148aa1307b43bd8c5aa9fb144ca7c8741043953e603181a31e5953d61148062a9df1cfc25194e98bba1352348c031005e1a42a66c32719ca4f7435994cd142553962ef89c2a99b20a41828a44939f0dd44e742e7a7ba1acca6682e729ca285a68bc2451a2d53964148305149123ae4e988eaa9c7033c2b854e188321cd432f54cd864e3392a56cda914b50b9e9ee82e7142a1acca5654b58bbe4b0aa56c829060a291a173d3dd0d6652b4a5a82e6a97720a456f8a0485cf20a4665918505ce2812a5ac829062e0c14a5a8c51147552d6665820319f651f2a56c32714261acc45cc8b9199552960d28c3ca9370dfc43b549782f2520e0a881a6a8f7144c2c6861ea61f144c2c685fb043a48ac30f52db94262cfc52248bba61e22ec4f850a580c24b6a664c51100c5329e529858314a921ce52e877314bd0edea3d9482864f0edc1938c4f199250b2193c3b727ba42941938ca710e62b14567876d1b8656ac531487381f60edc65387430c861a0419386b31b8621caa41c1db163a3a8a439c74310e651dca3dc2510e86190c0ec90970946497aa3bd4c327d951b652a8da914d1329e8529519064e56448529519064e0edc6278ca6a8bb29846f08a4a994f4f747278ca6864f0edc1938ba10712403a9f1c07d0bfe3812940ca171492267c53950a5876e33263a68d588cd717642eb88b28ad714942fd858d0ad5109632184ab199201bc2e48157211d0ede1db8ac50cd62b3c3b6842514c650148524ef9a7c62a8a1dbc66b280a10949408ef9084a4f24335940527ba1acca3683b72b5d4c7633a874522ed0ede35988291e960bcc41383b728f60c14a3b876d14290ede07d85750d66168c6f08b4d10fe393c4b889b1147e0ed41db8dfd28ba290426b931d0cea1d1484792d3018a0b9298ec5250c863e9c34095e929ba076c251931ca8f7292c3b68a46a8ef2864a528ac2a8db168ca3e95af104e5464aa78b371bc20ed41db89711362292ca798a3f011651762bc88c888eb15cc23a856c9df319ac77c541b965a4fbe2e085c90bc24762853ca2705f628fa77cd3d7280a1accadf466b8cd61cec321842501f63be434081db03b2497c25184ab00c6429c50d8a6312c214b4156812b01861fc405680cf158a4f745268823054607bc06f89ff249b0c0c17650a781f63be4335873b0c861a040ed842503b21bb492f84ab27ba1acc853924d10464dac9c29073121214b46cd507387660c148395385a59a366c48a536ba2c2366c4b1524da4be12ac2518063249a4e145068a1d1416160c9b55385a4be12ac251938505e63d2c182831712c628ec156931ca70b497c2518063278a12aca66924d8a4a222c91585fb12be04ac2e150a794ca19cc4b94ef9884a3be49ee8a63146a286c5628a4d03de0ecc17b8bb89df319ac37693dd0d663be4928924d11162874545831116de160c54d466b8cd61acc8538bf115a5429e359888b274919ae359947d0dda1acc9d2936b12e6429c182866aa14f28f42c18a3e8ce7281c1828a3881f719cc07d4ef9a7ae56fa335ca0b0b062832212d3dd064e19d421294050cd61d148478747214e3be29a2c2872205487e1a887072689429e09682a922f6532c1a891310e0e17b49a24ef9864e19ac84787470e8a109477c498ba7ae4f7495a91310bda4d1438384ab06a226ac157898a9df34f5c09694050e324f7477c8ad3146a487c85392b5226217b49a2870709524eec7ab83bf264d429e5a38a769df304b4a0293dd0d66429c95a922b226217b49a2870709524eec1a88f57074a0efc1578ef8a68b171c3f78351069a08c41d29267110544c610085c50fde1c1c1a850c1946e0bec527506d95b2498c4218ac7149e29e43b68d4c95b3220c43f8e9b0eda38da335cad9084a0c9c33a86730cd61acc9c290c120da506a860d1310ec2017c26384d319d64302898c3790552018402e8249252e26ac898506da71e50149ee93450ec2017c26384d3099a41b42f69352a0db41b42e25345855250149ee806125b60bcc9e28828966f54645a64ad9884a0c9c339866b0d662cdc56c9384a52f0dec7d2c24906952b663c6938f280a4f7494b8ad90ec2131c2698fa5268a17027d2d3d70a2e3e945628acb146a3a945264ad9a7ae01841bd824f049226ac1a593bb0fde0abc0998ad903fa3e9413c9326a70b109437c5299874a2d3a59bc425166d429e9eb94052a692cde9eb940527ba1acc59b506d8c3e166caab4425864e19d439d86ed0ea21d3c3ae87b9025a109495a906d214e0aa4583869f1d6e0efc94c50a78bda4f7435985fb214d41b6096922b0b86149476d4425825a1acc212906d055245ec34f8eb7270a0d42836d3d724a24f749f7906d251d10963dc842505525254a6581590c494fbe9eb925127dd51460ad8624884b4944096922b0b861494212544795b620b2a1dc4af19d550de09683a2a847102c03b54218016) (ReplayFast.packedGroup 6 0x2902b11ca932c2a32aa4efc8090d66277ab10c711221e1a02b0fca351dee4462b0eceb311d1586e54d8579155158664e895871379585e005800d121d3be64048ef8a3e32a4c54691f114f5584e0d18624804752cc01156118452581a26cc64f095613626e9c7eb026a374c4d556078e221fb41a956018fd20b7a660c52b198157f606f8034ab7f177c8d54b0f8c5a2c3aadbcb090bca2c6c4384b0f96c62c3c32f55b5845226aaad8c84f10fd53f62f1886ca9bb0e3c67354a98936127c22d5255a4aa453aa46c231037d456e5688a792b4a2992733c15902b60b7a2b5c58d0a4a0d1430f84730ad6456c2e146f38fd2399ca6e432793d627b45d28a0085cf0b9c19386f2a8a31774286861ea88f2a5c22f8a9aa74b2a9422f8aa8a0631cfc9454df783be06cc0d7923c8def0abc6fb45af855e0d42173d3dd05ce16bc56286f7206231442f68a770bbe56ac531884f0752270ca199252a06340c437b85df1ab2482e3dc9451177d40c667386f69f8733b45534e11875222225ccc26f06991bde19385af157a2b14173925117321bdc2f685fb154e3844544897f153138465628fc31436144c2ff85fd264e0a3c56f878325a61f1c51a8cf58e3232fa37bc2e724a20c9c2d78b990dee1acc67a93a489f3126c27c84d499eb2a6456f92d329fa28d43d687810f0640c49938aa7033a0d1461e85cb1a0e27fa671c28f0f06482a5ccc5af17323f0a643c5c119ea171227cc7ad09f12e662d782e724a22b149ee8adf173217f42ff9327051e1e0c90583f307de549450d82f3074a52a45314b9985ce16bc928832727ba1bdc56f94fd0f5a1ed43c0878320624c9c553819d07e60fbc61e82f3074a52344ff8a6319c629322d7c5af18a22e625f8c613034a4afa5cccb990bf616bca5a832719ca0b9c44993dd0d6629a45358579288d16be17386b317e20b9c9288b990bfa222c2ff91c3051e2a6c2fd8aa90af20c9c2d78ce527ba1e0c90586f711161acc8278a1d0b36321c5004b999732314470855af8a3228fa708cb99296a16bc19382e7112629bc53895af2b6221b43dc8e11177d56c6359851315b6187c2ba8c9cab5f1d544364b9985ce222c1938abf158e49442d786b30dee287428983450c3e06942ba8a01063632722d7c5df173216bc173888b0d6617842fe85ff2456470c5f895ad9d661e0c7aa5525a56a0efc1f74b99864e1bdc2ef8b9905ce1acc9288bf10bba144c44594fd0f021e0c8e1819d187a189c2c69524a647003c0634b998bbe0b9c4458b990d662fc25ccc3270dee177c928851315be17849158b991d6608a43c087832646470c9c081330782067499d818c8ca7194c9b855ab8bbe454aad4c357061a0f32ac8ca57053a28a283bd0771441561e0448083138a10dc2335557a56a54d256fc51115bd53be3b38da8a87f1dec62d825f1101509603c84ae9c2348ac30f86250342054470885a09a1707046855391834a0fca9b0c64f09562e2a99fca5d174a29c2987c7411d664a7e096922b28a244c2945c4a322fd488e158933f2446002291ecf2d09461c5290fc64f095623a48888102a42b04b42e44f2d855248f40314b138fd616cca83498b8a2253ba198d09710e10b9e4c583310eaa2c7439e82e722a656a24c5c2e71f860b9c4c5832727220cc43d687190dee1cfca958ad30bda298ca7e942493170b9c7e182e706621d04759873f27ba0c9c37b8ac5157a286c9c89215025a1acc9158f2d0bf6487c4c58a35039a2b4c4cd8ef720fe2c4a90fc2a922f6487a90ac5ed1e5b04b49158f2d02b644c2198c2e706624854ad4915706614856a72833185ce0cc47e1ca1b0d664a7c5624f4d826a0ac499f891106a6181c1178008984319441578f4c866330849ee83270dee0b9ca1f8fc3146a2b4c42193911436220c90a833114c548562898adf256a21fc4418767074a1f1ca7e92152a6a0a3cb059360a063144c2fd858d261e4a2c3138783033a4c9a7e1c32705ce286c55e8a35039a2b4c9c8903096272a64569862d13ba26744ac8aa70a325384421862d1fc23f0c3f182bf08260a84589554fa2fe39c425192b4a8ff0ac499f543f8bda28d456988432722286c55e851315be553ca7e94f90f021e0ca3f932714c606741b18345187a172ca1f547fa91a51faaa7ca35039a2b4c818cef7206123ae1d788eaa06329dc6b18a4c98430b9c1938abd158a18b450d86f727ba3084818548d877e0f04993528b8f0214242228ecc9843144c94585ff0bfa4c9c3c18c20a517144c56f86b329fa1d9c59f8a4ca063286c53b948d206230c453150318a262b7c8bd9033206217fc2fe9327251608bc328864f13562582a46d48d0a1e2b7aa46c5ed206256f45315031a2f640cc154954f135e01bca46896109521944118911106a204cc818554fa45608a458a89ab06a225842db917ea7b3089c9ec54bb8c9e12aca0c498b825a262a819c2a922f654d2413c085010e0f42173c2e729ca209a616c009206520a684b8874904f20a41938ce505ce1bdc9ee8827143a210c35994bb141230b42898adf10fe1d9c5cc85e10346413c2cd8f4aa9770f2ca5d550d84ca1c4a413c829064e339417386f727ba144c56f955705e60c5c182831b104e17fc2fe954f1476144c43f88830ece0e945cc85e10346413c1f8859b051e4522413c51315be1acc4138a3b0aea)) (q (ReplayFast.packedGroup 6 0x165c98c8c7904712c0e601834705ce1bbc66a80fb1b36423c98e951d111a0b9c37793c119aa03ec6cd908f263a54743b68747245601bc421864326d6294c5818a3ca6d71bbc98e936b296f295c9d6944ca6d71db4377931d1b522c0c51d936b27730c7c8d0c2ab23414c76190859d018a06849994cd585ce190c377804301f61f9c3f4883510661094852931d0d02076492f84a909463354031807b00ee399c061812b2336475607480ac9b37190c3408fa703b6076492f84a919aa4ffc6cd807699ab1e4ca6b4347868e2afc6018ad119aa1db4a20852505ce207c37a85930ad210b48ea434799aa0b9c40f8547180650341a38abb10221db44468da914de31945e2468faae63bb21a3ccd518061acc1a3845f08eb2b2450c8f9514950d1e37a852505ce207c2c985690882111437984750d1e3c543f893ef297607f4ab987090e1a0d1c1e18279052e456e125824d05c533569ad8cd515362aa428c881714ca4f248ad94b71599456e60182e70dea59f4799915a99ab300cae1940d19aa2aec44695ce99ab300ca0693592b860b9c37a968b0b320c7c5e294510fce1fa4a7c92d300ba55bc16e824b07d60fcca5381a5033a031c9dc801119a9570eb468c0314b60b9c37a8a132cfa570aaadc05f00c2128c2ee955b190d5a361738c030dea59f4a0693592d17117cae3567d8b320c7c5e294510fca1fa4a7c92d305ba0754122825304962c54388871507d60fccaf282770952067400454b7a96e293a59fca19167e292ab0bc0092c2d5036a068a609807300c17386f12cfa59bc51782e70dd62adc3788a831526105c550908313f2568cb41d5cd14b959f617386eb18062adc3788a831526105c56387fb142a2974021966f1542291c2bb83b319060c842ce8c1b0fce33e42e585c30c464ce40cd93b90229320e52e82a313f20c0c8a24c0398062a6c17386eb26b62afc31686f11516299464188110d662b7cb37967d2a5e5722b3ed13916c9579e1d995e698070b9c37586f12cde300c447967d14de29a4889d11314d559f617386f12cde1bacb3e8a91153e146437886eb15022a7c21b8a452b4639544fb567d85ce1bc4b37967d14ae29543468a52a2cf0a748b354318d1a2834513943113e159f637895a32d06325eb40862d102210dc346967c98070b9c378966f0dd6300c52d86eb15222a7c28c86f1150210dc5098811148a39544fb95a3133e29ba601c2e70de2320cb3786eb26b64f243598c9718065a2c5038a5514a6294451091e1082e0c241b68fe0ad17204460794b30c5a3fa428c967798f61f8a7f4ca0f14d628a4184829d1a89303e5068a27126a29a2601c2e70c5a1bc4b3788110d66300c51c8a57140e303c5294c0385ce1bac64186f12cde4d6c64b88110d663f144088c03141e29ac4cf8a40980718b49ad8811086e596cb3b8c030aee1d9c7f4967b140a39544f2567b902224e44f6899f13d13fa6190859d2cf6306c3f296330bc206843114c978c5a0b9c378966f1022010c64b8a57140e29549d68a53086e15dc49c8553211627ac0678fe9034a167408b4c978c5a0b9c378966f15be1acca978c97141629ec512829d06c6073464882c70a724f5264bcc7b2b465a0431688110d665a1464b93df941a28fcb0a8a2727be27c2ad1c6f100860c8c0d2859d022e189c8cd81872b455a261878d44992f105c64b8939193e280a64bc9e7192e27927baca0d144e4f944f883631ee95a1e2f080caaa5f010c18f92d32cfe54bcb41c9ef141629f451e80d503de486aa97d6832d0a54bc54656858aee15fc4f85683acf65a065078a41221627cab3fc1a50b3a045c8cd818707d959ee3168811086e59fc4e585192cf559fe3168d0b2cfb2834b3dd08b147d342e20b8b651a161502b3cc1ad006d59de28c965a9397272c50756758c5a2d92885c3b3221559ce4478da8acb329a4b2c8a54ace359a4b38539b882e4e6aa76ca9515222834a768a26ace34f04b339142acdb004407245a58b4a2952641c6b305ce1bc4375966f26b6380cb368a7d15522a8c5468c83153d59be40f858f283714945e0941b0ad159b6b2996698a8e4d647019669180659ae5058a851f2a28f2b34c54726b259843b98437142e422c52456678ee62a8ab32c54726b2380c60156638b96341ab30c7731509597e3b98a94ab93299450e95c914f15136a268a38aca74d6c7018ac12ca62b1ab2ecc031f89596e5349659947e267c50656578e8621b2b2ac24b04a20fbaa7ec75729f9594e55b8a9319062a0ab28c51125a5593e17b8a34a49b0354926564d8fd616cc9a0d3411de53f0e9d18fc2ac9713c42575649ab8e2b0a940d2811581591e55087691549591653481a914d5590e128964182aa018ab1fc6b328a952ee23a94bb01c6333256ac80915a952eea5d803508e958f6516862d145d58ee52a96398352295aa1cc8092871588627a84f1081601e26e8d08f0e0617846e8555ba456491c2e04dd1824e1712051c0a31ba2172426285c2a9af190cb1054c9a9ae5324aad563789522e2ab1ac4a91de558ce58c8247073d58c60be8187022d56e640495b8ac5f52ac431886723b61cac1ae8a74a1a3002400590d1121d4d062519340a7eb20249fa562d80be134c643562b95362aa46838a36ab7b2b149ee95bc91d3190c4745629898a1722b13ca552c2a2ee451f5625860a) (q (ReplayFast.packedGroup 6 0x325c63189ef147a282c15183b301aa0cde18182ea85e30cdc42480a51082163c2ce82f11907285452383b319050bc605288410b3a166417891139522319452289f71887341454042f1814a21042ce85990b1e4d649ad8c432ce20bc466d8d29239a31ec5bf952f0fce556a694ca412216283a66dc9e905464a6a178c9f1147e2a342d282a301aa58541784337814a21042c793591a520cdc4478a70866f21042ce911314de319452289f701aa0a8c19b8cdaa22721042ce858f0b32430c44791129a530294420859d0b1e16649ac90c31a522adc6328a4513ee2a0428c8e3d886e38f2694c0a51082163c2ce90c326b234a453889f9148e52845504d29908216742c785990aea4d6caa0883b0fce1fa4a4985c30b962e945358d2914cd5506420859d0b1e31ecaa08a23143e279ca508a28aa8352ccaa0955d13d23f5c51d555d85ea0be44f65541a9663214424929ba39a27ca861ca6913e24a6c51f8a8d0546430aa6bceef143152ee5488a271dde2832a5bd447152152861518072a92751ac16f82e127c2590aa35c09d02a6031aa2ec29d12a5502e4bf8a8aa813134c26587caa8070d8c6a253ef871a0584b00536d8d8e284a90eca2f144e48745164b0396062b0a98ed64914c14b2e52d8a071442408452f52bf953e28a4507902115450d16129886e814b02941a285df19ce53f44368743174249ee0aa815b1c0a17142728624a41729ec4028a24a3f3403ca7e9096868b02948fc85df19ce21b490582551fc638e41cc875f02aa056c2e2862509520d1428a4fe399ce177c7f18b91167a1334a428c86a3f30294723c5df19ce21b484b84c7099a5214b164239a96a312c18f8fe3071e2f8c9628b1d2596094c93d823905b92d9e38d8b6699ab213c68a4c03913634fa11cc09f018d02960528239145e300c0528ac7162e29741738cd5156e1bbcb378e4724fd33560528ac714ba300c6158ac28473300c0528ac7162e297411c95191bc2291a11ccc03014a29741738a4705460ecc8fc80fb0dde08e450a8aa119aa4c74ae889f8a3f3029454982e71806297456387fd158e2b0c55b872b162e1bd4b3e84db14e1450e9ac91429acb0bdc18789e890a7282c5078d65142d11ce666800927650d1e9e091f9146502961a382e7014a1bbcb374347a6b20b9c05286ef00860d1c601947908e62a6c5458aa928ce10dc28c8f33149e40b472a8a0088e70d1ca3c935905ce0294377804318061acc239902d1e66502ca2c876d10a649fc5038a3914a648260f795f288e74d6423991f92412223493f5209a96e294a8fcca2123a72234af0502d8b3a0694191927d00fa466a239c4731465214e4298a2088e7298454b8a1922ce27f21ceccbf141104c61d98ce881534e9422f8a8726ea47aa052c0a905ce300c1a381310dea1664a2894f900ba0294630839d0042004429585c9049e11ca2b5c45f130e2234ab240a9868e300c35986f502624f042b58345034a02a455f8a1d149e323c44240a981523efe446902c81534f0450c8abb1466502c65f885b0151214e3b68fbe814b02942ee8852a1a722344314b03952e474c55d4853868e300c17386b30dea1664429881f0a4a48245e08445088212bc9f74853a782214ca1794032a3250244468b029a9f117c93f8a2c991f1db456849878eda2aea386c07d2ab911ce12a8d4e85672b4455f8a8b15521db48694109930e28b2071c4d30ec902962e5834718060b9c0848835106e04c4191922b014a0acc0f08253036606c46479540814b0b9c601834702620c8c41b88350dea003c29681fd014a1fc405492091782111423980e327de0024a6287090e1a3f4e1458278815340b4a179213111a2a5c50c8abb149627f451981cd01762da2052c52d205a02a405285c9178212a48fc42b398060acc327946a8567300c1a385cb205a178491581310dea0b9c95f87f105663f4c12782551a9e172425491f91782310464a51f9a3f2484eb158a00a3f322349b691f89a9f353c84481369fa71bd4aa08fd30952524c03d921301ca2f04816936d111a2a6c5008d0715514db65528a971a0e27f2816d3c120594afe3f7852b2c9a5794abf822726d93e9ea178abf22722d8a084cc030dea0d1c173922b026204240f081e304a6092c0d982510e2255041f584f104ee524a098d3c11e66502caf1845f285104262f0922b05ce300c37a8599107a1f943f387e9103e517408490b51f4e093c12a83ea82130b9c2ee922b18061bd42cc95e5021212a422d92bf0262093c12a83f2826304c414593c307e14afe0d2861b257d04c637a94931dfa24c4388819d048e0fca084c5c91de604c4084824f04aa0fac13b83c8821357a438a94a7048e0422a2ec227037e07fc133827504e62c641f54f13acba450a6cdc6471e25335607d908f19aa366aa14d5c514b5506e5af8a4ea30f146472a4425801650a21a3c3470a4a10941738c030d664f0440f951922124824799842d28ba359cab58a5e967f4b4c73383ec868f109417383470dde03ec60186b3214a59ac9ac8b3f230d429637787e50fce1fa441a8833214a48ac2e0936b8c3e13942608514967f54645819143086e449c54a956b14921464aeb8e5513f52c0e5648635167d109617383470dde03ec60186b3278208e45818ad115522a2c50e95df149d08e6321881f0a4a506c21294a10fe2) (ReplayFast.packedGroup 6 0x491619f959282f305e49d4515f855249128aec17922b9446e1fd911aa00b09548af43d3810a021c1e94e058e86401267cc40d19f100fe052803f1c0a49ec7ff85df1c8e339c43683c51c722c243f3815502b620e42e286250b3212a428a54838c861d0c33d8fbf9f7e19f2a27c7eb0a562d62a18d58f148d5056263875ea8071b047ca4c17903e305a93dc03f23a7177c7238ce710da09547f18e3924f60e62702c03f29ca00fc62894b50bbe339c4368e39177e056c0aa86250a16381223cd00f0e9a45144368645163a09441268e1308f21f2a8a2d4fd0e9a308a73bce77151900fe0528b9f007d0bc617886c70d7e2862178ca870d82282a09bca5f14ba28e41d69184807f0bc40528137007e0c7c66d8b7f10821f943f387e90b32451496985dd0b8251948e2c4c70cf5451616e82df03b651aca0a50b794aa2a4c54689f1147e585406a921a9b57076485b4b11899e19ea01fd479026e0bc4052935919b600fc5328aa9146e293c50082f901aa3e0201fc0a519b631ec588803f014a336c9ac8dab14ba288451c89eb05f20354503906583de33126d5cdab143e28cc80a888d1bc136ae0528cdb18f6474c52591c513f900fe0528cdb18f623a401f8b11951a295c5208a2913e60d8c6d548e999b6190c39d894311d219ec2cc851320ca4bb201fc0a526b2336c63d9145136a297452a8975275a288451c89eb0af602ec17c80d501ea034c2918cc50aa62c4445f81ef086e00fa8a2c0a519b631ec8a28a2f148e27e48e2c3b3238945169ac80a519b64a0428c8c7b228a287c4f383b30af60354175855305e610dc4208599144945160528cdb26b20d8c8a289e920be28128a2c0a519b60ecc8e289fb0c6a45142cc89ef086e422c4f2514590820bcc8a289e4a503289c51f85a51be227c28f6ce351599430e5508aa5141e1b048a1505193f638d44fc499f9516500c5274137826e2aa456388172b9104de1788137133e3ccc9ac884320a2297452895db14c141461788137133e3ccca1882f1026e267c799935920a2291c5618d99142941466d4876d2b8d267e05294932536327ca2793591e26267c3fe965b15253c4e53891ed14d1267e9ac88431e1256148288519133e291c1519512933f267c86194a125023f143ef8a050ee61b1c789499f93d2267c4f25051911e41445494c9f8b3a0c844204347817615ec64f8347057d04de09b8f3326b2210ca3c8c7b29ae29749d68a51144228e41d69482a9af4d64a6b8ff11c9d535e9ac94d724fe28baa6bd35929ae569451954d7a6b249faa41c7e30d12451aa18ca3b1fe23782828d65f1b51388631294830b8904dea3c813705e1331e3638cc6997710dc3638cba9287190c39d867b0cfa51948284137814a524c9ac884318f63884a188a5d152629c45178a4729663f5c28c82f5128627e43f180cf0b3a18ac1618839015e1f9c09b952e9c43295c5208a6b14520e9c17a8e20a86331eca1887e50fce5474a978e7d267204dca6b8a5114d227b451d8a23296643c617c90f0826f167402181110342066c3ae81370cf60044a328c690b8154be3f387e50b86172491594650ea219eaa8ec7e70fca1cecaad867b0cfa108c4d18b14a86320eca188838a9af31ec42194d7144228e44d989eaa9af52cca6b951d143e3f5c4f4551d8a32528471989faa9af289c51f89f101aa250aa49c5990a2620e4313861f0fca32240d0922b16b61d74a26c24b0f9550c62ce8324a80710ec5005363a39a2d6294dc6430e7619ec33e946503b6076492f51ed94d627b45338d05147547360e08d62a1871f8c31a9280a00f07645ac4fbfa8ca3ddeab4910f0e29354e6a98b5891cf0c844734c8383de08421a3c1c1200d0bc61a382f1153629949ad93c915522afc5638c3d0546293a61ec8172399303e2cc8841187a32222b5d0d515151186190883e85e30bc41a3c81f0b1e029441c42f185e20d1c55b856b15750d1e1788c0f068e11840528c8319b716747c2434788c20bc4052834719b62104191856b2a39336e2ce845f2a390d1e23082f1014a166442082f3063e0d1c7df94d688c31184a148ab688c30bc42308c0fa81a2972230c84905e24d6c6078ac308c229c2607d35905e25a2a230c72b11361182178d35b014a0bc41798c0f19b647bc18f8323173e31ec8618a5b145a3ddc4fb50c398f63fa48618a21140e27ac5918a52a187430c5149403141d430e424935923993fa694d8a2e99b702945cf8cda9f470a7482f4cdb85e2303c1798cdb14b64eb45288a391f460c845108c7b26c6281a7d1ca5714ba02944f5843b14a616646444cdb85e20bcc66d8a71148e2a841d382a3217e27e4190968299b74d6466d8a6f148a267c5094cdba6b60bc46078cdb1f4629ac1ae968106423fa27d1c84926b2303c7d1832118f6473261ec513187a187c08591ec9f4721249ac80a51f46322628986270c3e05740d3807d191134a63e587c90e821e5266dc84926b24d6c1788c0f0b3a336c694935b0b3221242ce8fa3a39a0a8c51e967b1409303e5498c0f23de0c7c1918a3f18f620649ef966f1519303e52a80a528623e8c52a90c3152229541908c0ea863163c2ce90c285e30294420858f05e229749d688410b32294c2c78a570b3a513294dc9f915062854591c30f1645444e53d94311519325e420858f26b216742cc8c832226))))) (q (q (q (ReplayFast.packedGroup 6 0x2949ac85ff0bda015c5498a5d073a12f456385df189e3ffc6258c5119ce2adc5608ac304aa2e448b2941509a213341ec8a82897b2a4c9ac8a5d053a0d8c25e911313f2417c50a44bd94ba0d8c402884f13a225344c88ac3162e06acad894bd139e1ccc44184bd0ede3de21cec2b514e230c444a888f15862b1c0e495cc80af02949ac85fd0bfe17b41ce8a5724ba015c75e85df189e3ffc6258c5119ce296c439825517224354a0a84d1099a0f645294ebd94aa201452b82b5279231ec96b4e11a282298202bca55056a294402b85df10da21c412a839902b6382c38c85992bc218a453084fb112a1db443f93f70e86296c35a87a080af015c705c97f14a5015e5288a65111e4f24ae28a5114ca015c61a439d814a4d642f6829d073a177c436887104aa38446278fff18a22e4470593f7282a134426695f507b233b453e8aa5153e459455143d98bfa166431483d907c620f43f38bf10b8e116c0088ebcabeb4fdc9ac965f254f16944444e11a6b2384495353df853a4f7a953c84f1e4a4a9cae355f3864a2102953c76d111138462ef8871056a21b412a839902b64d6439e93f7254e5784af98a6b2cce3842af9c97f14ce598470855e18b32413a953ca692cbe38421cec0a526b217f42ff85ed056a0e747ba92a71552213c4bf8a8b2b92577e64795271111572688986f125014a9e15a85ff0bfa17b41ce8f7528f24d6495395c910920a7467695cf911a2a92ae4c2b5073a3dd4a3c911310920d8c14e935919da27cc8788a40a54f17fc2fe85ed10920ad41ce8f7528f20a749538d8d14814a9e9ac8ceca5031664289913da442464a889c1a506461674ad192a69eeb2a3454d93a31eea223454b9281111a2a5c32a913d29da444a7baca9b28f24d64a6d8a8d1eea4a0654886eb19b64a027bac655227a3dd4a76c1a506461674953c043233544f614786f11cb61e0ca76439d856a51e49ac95cf073a2cae53595c915510e769ac913d1e660e745958a79157e213c1d4897f11122a2c3b394170a264a9a595c29d2bbe16744478a6f0dd621045048f25165628eaaefc88f2bb727b48768a3a873b3ccc1ce8a79126a28721cec97f2b2a223c5338c350e320e72acac88f236144f69ac82b5227a25fc01195950e32576ca5c8c358de2144c61a55db9862299aae8ca6f1fae27daae7ca69153657264478c30ab8b2f7c53055c3989e3ffc70155ad92fe2a02ad2cfd713f1568e191859f22454e8e004800d2745564e3b68d4d1471563e004800d0016246aa05c97f150d4f7e5358fd713e54e8e005896aa38f213c96b514586ae3f5a89ecc3114f13f8ea058aa888f30d5c14e8fd7126a27920e4c6eb08f244f48a240a58b46029401f8ac503923f8c3168635157a42648e39405007e02949d18ac503923f8c8e38a99100a0ad49e351c78c5a18d45658abd14c6168c84c8ad306c60a7454c82b5238e52944a151c793fe417c50d4fe3839200fc53193df11bb3f8c62541c9807e2b140e485df11ba18b431a958f157923760e485df007e298c14e8aa71532146440293a311ba2af48e3958facae2b2a8e3d1c714c5237601f8a63154e2a6446e8ac4987b166c0cd862291bb0a744278c3c8c6f108403141c9807e2b14ac7862d0c7218dc5698a6314ee0d5c14e8a99100a26744ee89590392518c2eb85d903a5072601f8a6315320a7440281c91435074e40288b3116e227c46e80b505860b1c18481d2ab1f00fc53193df95a6212414e8aa71532146440293a30fc523ae44788eaa64b205c9ef517186ca45c26a7c88d1a9d4a9e39d9324984f0c5c6134db5856236d2742c89b254d21ae4358e84a4971bb49255279871a49e2028c2af00a1547644a8f88aa13223ca8e54ff90225422983c64f29fd2dee4048b7a9beb1fe46fa4c07980e38ec9614c6fa60e31ba475c84311d541ae2bb906a868f20141a34b0f90062c3aac2d3c12bc145c642491708cb7202432d4c3d900230f26a7c7971a9d488e09a9222aadb55f4ab6515190124542abfc81317bd4a7e02e929eaabf51e4aaf53258c864c92ab7c2fd1a1d55ae1878c149763204c5d84bf18c2a2fc2aadd5a319b50a2604382889b6b1fb46da52a7908a4a9a86fc3bf21bd1a7e154869e8b5b0abc2d651838bba460a9a7c809269d518e4478ba4a5ab4f5ca314931801a24c2956c231255921ae43592d4a40b1c1c9025559911e136a944c061251149e602e9278aa83223c6f74051846201427f0c8031fc145d63fa91749367206c4d949218d8e2482812c2a92049025615a809495cf20245734da79012369a7ebc8051fad434600690d09ba317fc6e85523877e57d2a8ec7fb2a45542635d9508a9c31feca7049cf8ffe273aa89c0612ab1521e0c59486a24b207c89254ff8fd653fa9c9c80927254f2e15793ca9beb16246fa428591360a12a72c8192115535e3fe91fea4d7004c9354d4d902a353262ec80918b930764048c1c9dd320247744d37901234da379c7ef0de54ea602e95aca65f1d5410e50b5a16a01ba5fcc84917f1050e404814295f7208457d52df8fca4cba64ec6b7193937f64048dfca3d3144c8f44f81902a3e025bbc80916ed2f3e4048bce9b7f20246df4f3d8ca23cf2646c80919192dbe4048b6e905b20244164b5590122d52574c80915d12b9615a8ae48abb13cc2ae527b85564b7a253c07f094d) (ReplayFast.packedGroup 6 0x5a024a9c29b12a537366c88dccad4b0c8460b5593a78241b2ab0ca6913e20bfc51f4e4daac239345285561aac25a947269592ad4b393453056a385e22b0c50a86d915055a867ca8a3ead3f3cdc8f1c5c923c6170ab4ec48b07fe4702b4dccf71571221e9e08886ad330bd417e8a0299530bd46545697948a292438d8a4aad2b057c0664887910e38dc4438d9128395a4e1d68dceabeb0ac4157891f22e657d400a569195862864b47cf9515915a365048f9514e55a2e29285690ada1004b40cf370b9159f612881e4acf714942b48b2d0b8159c69e0885720d959be12a83a2968309545a0566989a210aab32c2511d1156deadb902aa897190ca2596590b8d59763f3883aacb7345c1a556578952504c2e34f8385363e0aa6cd65729b15966096908ea9b3190c3a284a329b2504caf456578e8a4a2a70cc7e30a760a9c1528e18aca71c84aa0533d854e229a443d519110d40c615486510462590c99e8781001604cc1a8903122f5592609a87eb1ba658742e456438f0608bc99e562b9a2e077c12889aaac3b128c8bd4b418eca038c5a056058e9e3962b00c6470c8a452c00a891f2beb2424a018914a91b017ca4655df8cfa19fc2688ed1291b01743b053858a5a14ac00a891f22c22424a0193849e5f190c15481d92919260e1548983026a3cbc34f82d70159573602e81db16b557268bd8063025a1a7a8bcc2a922f645e416f81db28d61a7aae2c3212b8553663218745094655a4af4944b29b212642e481352bd5570e154917b22f20b7c0ed80c500c53a0e3778e82ab63190c15481d904622bdc3a395ad8e8a3cb2337c6430e8619bcac6c681004219f2aa9c3af2309554681b8234aa731bac7ba54fd825a0d4a1ecc29b05ea0f649ef54b9941a0c2451f9615293f0a6c609545ba01e506ea7e92b0a05721b4815886ea817176467753fd8956040a9efc8431a954e9632789b6a68f29ac8dd8aa8a42b12a490a961ca5372a345498a912cbe29ec35c9664a49b12ac1188074992f16643778840967f00fc2ff85fd063e1bac63388412536184c3088b3f051e0fc413b87c8967f1e541e48b3e98ff00fc11c85ed192e31fc5638b172ac141de1f9826907d931fe11c8c7f19db4e9454f4c7f99aa0a8ca5b935b109e4d6463f8cec99ab554c5274c97847200fc2ff85fd063e17b46338cd523724934b2995610d66325a66ac03f0bfe17f466a803f0bfa319c18f85ff20ee2a7c9788a7d0d7259c4926c28f0f06338c1f992d315be3a5a83bc03f0bfa319c2f6907712fe0c7c01f85fd0bfe563c64b828f0d6659a46718adf23374b4c1f950779b1a25fc51e4cd598ce0c7c9d18a9114f61ae45469669216e010c67188e98b3a466a0e4c137007e4d642f6884f0392313c51b88e9146640549a348e9826e313ca3c8a27145228bc9ac88e918f654e451841c9807e213c5148a2f026e17f42ff85ed145a4d7c0e48a3308be28dc7ff93fc8393289c5148a2f22265724a948d21144904de01f93590bda072452e8a2114a233548fc8a652792223c09b95c49fc70bf46094137807e33548fc8a65111e17f43758c67253604da66ac03f14aa29742fe85ed14b63354a5a85df10da298438c876d112a394c5034cd594ba295c532940d1c16319e3788b2b8b32144c420916d2325261e2cc8c6683933f8c01f85ed039229c44c38ac7296a2b0c66a8a46930f00fc2f6888f2ac107267f1803f26b217b40e494b50bbe453c9fb95191e4a22220e4c03f26b217b4595884f007e17b40e48986a0ab554453749879e66261a0e4d055007e4d642f68f251106072428c888f147625fc53386f1193e43ac4f65055a6b259627f1d359144600fc1d4884f0bda3f8c51b85df111248dc4e190149fc7288c44790769f3b07bc9264f758c86415275ec2dd03b6468a59fc6eb063e2dfc3e087e90e9e2cfc3ae4239989e3ffc11c4e11ab1a29225d1cba315052f7650494031475261e9ac94b8897b27dc5938a44839329e4a0d8a1c814b0a3c39d87830f85015e05285ed056a17fc2fe935900ae1f6425e8a5d24ba18b431a8a5b14be0e7453281c91c2223a637588e88393296c52f839d14ca0ad452881c9111e57121cec5df2cad07260e4839d293d12f63e893590bfa17fc2f684bd2b86261c5638bdd15422a4c2f6911313f243b45234bdd962e05c24c3d5c30fa21f6415a862d0c6a3dd44c38bdd1fc6353c446940b2b9d353e9ac817098ff18b43ec8abf153e2aec446957e97bb0ad48898bdd0dd6250c7ce4bddab5a2a7a4c3d359056a57240b889870dde336caef888d2c09261e55f8d4f157512f69ac85fd0bda0ad425e85df19ce21b41aa82551c720e640ad8c7f130e2b0c53888952971261e3e887d926b218b431a8bdd130e1454314859d27be516c3a18ac91d7a29caa2dc62d0fb229bc55d8ebd912a55fa63fc1c91386380a4c3d5e1130e1d0c564945b14e5261e4c38a6f18fe2aea5eed3af0e862a4225ec7d926b217b425e8a71158e565c5ee44bd8bda4d643ec82b50c5a18d425e8ebd293f56c43758943159a527c5ee8a72ab632afca908bdd14dd12f62f693590bfa17fc25e8ebd9e6652e225ec5990c6a1f4431582b50de2210425e88730e321cec56689d1aab229ca439c6f10a2630d43e5867d0016092c0ee44bd85e618b43ef8abf14de29141ecc68918250e7639d8c3480af)) (q (ReplayFast.packedGroup 6 0xa6c878411593f227f422f89f6811b03ec32194d9020a01bc211811509521454312861f011a068c419964d00c50236082811509525364021902d011a145c3f7955707820efc978914d2b1e507c8dc411580de26bc32195eb2cb21712082d4d90c861784915908f045253eca8385b7277503ee81593591e66041407d811519aa0accb6887e90fce1f9434485dd245608a457b90ff078e53ecb6e92051de52bde3f487e52a6a45bc80285b70e291a264d785c126ce0804b10800b00a23a241288af6822b03ec3f487e70fca04148158689022a004409a947f135e17241e385dd00fe12ba08ad02b020a03ec3f287e70fd21a24b5785c128ca04549a280130fca07648528b58a68b4dec9c78f3326b2546c74d941d0e3a4d14a244115a05603ec08287e50fce1fa434496af01d60454b6f56af8b9617742f0922b2d5e57ee0ed8ed0923357eca8d41158fce1f942e185c12902504409684a52c9a4eac85288351066010c0d38e7d02291a2634483c727861d1c9984689a9b251fca9a90331ba61a24357812d211e19b48304689a8f24d6448c896b12be258c48d8015122a25bc4b386bf0eda10dc28c93df0d123baa6e9c4ab00de48ac802950681f704148158f3326b203ec1598cd51ba65b469c7899f2a35374e9ad82b31e66374c3f587ef0a5614b4af282312da243fc1e38717255a16fc5cc56d18a5a14ac3f586af1ce216fc1aa95eb0e323a2a4cfce371d360eb44cf4dd385664114b1082b1135e1fc42e596d11ba55886af2864f095601bc2ee842b1de63304b108458a0ab4154538499f88be29ba07dc0fb074a40ac4cf96d881f703ec91585cb133e40aca3f8ba71bf65b7c32287f105525abea3c8f332d5e57ecb6cd38f1e664d64a8d55fb9d363204a0e40fba056267c9c78f3326b25b6407d5345968e4d5a07dd6e50a56115c3f789af133e1e34082902b2dbe5b9c09685bf01f60d2c112822b00c6002c282950281f714ac3f5835501f60e8c336966f00c2418207dc1d9289e03ec8b187191e665abcb74934515262b0cafd8ac0add329a453a8a732bf71ff474e53459e665abcb519345075a57ea9a2ca4b268a2812b73c5c5206e0d4ca32822b035e002c8b1849b0ec15b964cf8dfb0b8604b42e089af020a5b7c252849f0a2a18940d396e38b3a187ab6fc91f1236005448a912712dd267e321899f0bc248ac8478b132a0e08a4a7d8dfb095216dc255960728fe01dc3c9499f8c8626bc037808d133e04b42df908f2bd5267e04687ef29b201bc2118643020a40ac2e284a90a2a5b7c87f83c727864ffc5cc908f02b618842ce899eadc305a41e756df8c861abc819903706a63aa63838b20811b01bc4d7864326ce170c1008dfb18020d243a3808c820b40ac799807d02663aa43f287e70fd2170c2e485cb0bba48ac8b7946502fa4eacb26935b05660414b6ed4fb045240141a8564d8cfe094c33d4ea9a05604cc79993591d524d6c159964d1e0a4e3ca8c93fb1bde0d542e585c30fde3b741a656d7aa32307ab69c1332da655f2b26cea900fa01ec3c9902b27fa5844b6b96db2c9a17742f0922b208a08a4af289ab244645ec06656dba7fa04cc4d793bd0b86521c92687ef255a0d42b6bd02b2c224ff475482b300fa01ec3c9859d210a172cb26922b208a08a4af289ab2da30d54b68508582fa01f49de90850c410ace5638abf23ae0acab68cf332da15b564218decada34d6ca5e4cd599aa291a159c2b3158d3aa68158f3326b25b5475496d1271e5b5cb6cc3a52a355b5e099947f01ce063430c957d0b864f8ca32849f0fde131c03a8353035e458ab68d02b2daa01f403d879302664ff44cf80750a5a56c61588c00933f190c79982af04624114ad8871106a2145ca3c871906aa3a2c554899f158d58469fe813328fe1abc03a53fd80f601f49fe4ea9a0565b5479993592c224e3ca8c8edd026651fcb0080e7031a0664b6887ef0a560d4c81b80752456018c0d7957d098e3aa2b68c7f1055212da8e2c1332afa170c9f194650fd64712b08c07d00f61e4c09994d92da206640be908f2c22018ab6ac59d00fa066c93e56d38c4213049f156d180fa01ec3c981330c86536428a86210bc248ac847822929f6581a815c5df19ce40ac8d583892562133459e86250c3e55f42ce81a6ad9f5464444525da4ba45346169149221646e2908ca2f146e484451656cd80be01743b256cbacbe2a4a686c2b1026a00240568b9902be3432b64c951132a275445a56c7929226344e688b4ad8b134c3b056c3807200d42b956c18b26207c29285690ada111422090450a4a534cab98f4d077e488ab5fcf95123d5af651b8a4f053628dc5278a012d770be460a486b90d646aab4fcac7157e18b4b4f56b98552182cb5bc12d173137ee3238dfa97332e641a84f5b958e28dc53c8a1d1eb6293a33bc56d0ad2037c22086771bf63cc2b5ac1ef182544963e587c104d60a4a204c409080a4492b59d6b315015876b0e8712ad1b29c4b468a3aad672a0cb308a0b175a28f2b58c7730c6a1b1c6db56af958e287454586c728f942e614d90b8ad5b2a6c5008a37157e28745918a8aaceb0734b3a56ab95362afc545841726fd5aa63908a30a24b149489285c8a08b0abc82256a7957e2a2cb4fc6b916c937366e68e3711055a2e29285690ada5a2c222969ead0314942b4856d165a) (q (ReplayFast.packedGroup 6 0x47163f4947f26d647143b391f5259a142c76993171afd15ae5548ac70ad62afa9bdd149185a585cac793a3164605b29a2c043011a455c61993590b3a20e4b5587e7268a0e941e3807d0266066c0c385c3022217742f0922b0196361cada8eb3049a1f0c3b39379a81e3b2a346ca6714de1a345344dc7948228fc51e85771b8d4d163f4934526d70a4c121824d06954d16a3f87e9238a1d9c8fa92cd0a163b4c30f9317a45640147d252cd985a585ca9f91b8a3eb01f4b088794a38b4bf474b87c30a16449c099812d185a003400596172372453475986bb2d7d45ce915941096972a8c5358a29153e2d2c5545161a1364c5c2e151278fce45bc2e14ea98a22185c9f14dc7948228fc5238a3d148a10dc20b86b908c532ee31693de986702343758cbb0bfa17fc7548d051b8e30cc87f826904de2f5c3e187511e5930ce893812d28d61d74a8980630a2230cc5eb5127855235bc1a9917b04ca2f5a6e3c5ff0dd60c94af9883b0c22371c87f8efd84d21f22754ccbb0bfe17f42f6808d0dd6167464f883912861f943f38e211b8e43fc13487c917ae1f0c306875d025a171ca3284af1d3f004c7cc4dc78fd21f948ab8e9f025a2d6c3368dc69d3f1fa43f387e5207e0d4c2f0822b0b8e51947cc4e21a5e2563c9d18577123534864478c10997702343758cbb1a4201fc28583c728fe3aa46bf85dd0bc248ac3ae95fb1da60c94121824d273e20ea6bfc625292e069c2e1815b1d3d34860468cbb1a423aa47108d051afe17742f0922b1b0e57ea6bfc9af1afe5ae40ec81db1df9426e4d7822b04423bf6a0880769aff45ec1c185111afd3416978958f274646e48a68d052291388675486eb22ae0c9471095f310761f943f387e92a5e04b43ae8b5b0cf619b44d194650696170430b93049d53010c37591570b3a327c41c87e50fce1fa4a97812d267239f43ae8b5b022219ec33689a328ca0d2c2e090ff078e09a430d87c89c4346c4978914d229226cc0b64d21aa721ceca32921f18d2108c288861f0b3a388265dc6eb00fa01ec099952f107232ec8e287950bc2185c3ae87c0997754e49fe961128ca31a49de491b92364e8a1ffc3ff0845246e978958f1a4246e20e4caa9158e2a2c5668cbb14390236412808d00ae04dc07d81c918fe08e4159ca5b14ba298422f8a648393209402b813701f60c7c01f85ff0bfa17b462794ed234242dc0e493f726f64d641598aa51546573c67b42b3a6b21464a94909b26f1072632181c90566246c13493c307e6068c847491b8c860fb41f581a304d60994847871085670f243c98efd07d5072632192d30716128c3a2925e81f70724510408d811a17f42ff80fb0566183c2ee85df0bc248ac48a89310012470c97893a32372453408294ed2bf6210c28c87fd1235245614595248567023407d85ed23563aa4aa68cd5056633b428c891521d60452754c0fb235602342ff85ed1d52449ca91938f22c24dea893c5ff0bfa582c004800b25e2563c8dc8015224e247a8b0d359008623a473c909b911a426a474c323034a23a2754c0fb29b24ad475482a91dce0c7ca9181db25c60b7c0318f1782b20fca754c0fb011a3c5ca6c92b50c8617fc2fe87e70fd2512caab94650b7a0efc1a8800b04523aa278bc0fb29b24ad4321808d008604248b085b909561fc46fd82b11e2e45ca8b0d4d9256a190c2fe8ceb289657a406485bb211e068c0b24109864659fa07dc0fb0bbe02342f681089887190c114908f0e2903ee04685ed22c203ec9c588871746310c2bb851926f2348444a8a70a2f3167437a8838a2c302342f693592b6e245a8a5cfe9156d310e552889514d52e8e543889514cd03ee04685ed26b203ec48bcf3320d90426799935920d903eea0d8870815306942ce8622811b40ac084954d0566023407d9359122a5a8c66a8e0327a24d6c0548ba3156d02a667681152a3202a462149158dea336a084c08d01f640ac084914b0bba010c81689170b9624528a5c7e70fca170c2e0812d28ca43c4419936aa1e3593433d84c700c53f4e19181a50b3a044a084c08d01f640ac02181090b9617748168915122f0c7c8d09178922b4e3ca3c937b122e4ec444693b110c63204a2b8a9487bb56bc520410981f65a8c021808d205626bc08483c1077e40b448a851707ba4ee448b4915935e37ec2e08c71291504264d780fb2d4602343c6902b1fa637ec08486452296247c48a8f9512113f4e4d78043205a039c73185170fde0f74b73946b122e0c7c93d4917a71e51e448b891b15422a4c50a8a2f150627e4a948d65160702ec06a930892375464b51935712362a349d78af914f5246e14d8e3515462a1468289fa922f29045238a4b147a449c52443dd8a56145c966916112d6246c4b78917086e15dc8fa4109935e37ec3f885c30b8252040fe82a9026604b41a4810900c650947e98c70821301842638b20811b03ec815808d02120acc2ee922b256a56d41ee83c1077e24c458187eb0ca25882581c3a526b253ecb1a87190ece2c0c852c88d1d950f7691595b51ce22e9cb104109a056023415980fb135e01bcaf282af19aa04241d283c1077e24c425485c516ae0cec3b384eb0c4a06941ee946b022a0b7c6768df1144a28b486a8a2e99db33b45504109935e01bcaf282af2a9a0accaab954f1ce213341aa83790c3e167408a81090d13) (ReplayFast.packedGroup 6 0x58449bd850b261e1f022b5c5fd0bfe4dea1ffc6eb19b6250c2b58511256a1eb43e183ff0522268c0ee8853855e0d2a3d6c511256a1d443ae87bd2456068c096910d02c90ffe3758e1307fe19f22b5c7c90f820a443a7875d24564ad40d1812d02ca189431483ed27c6032493880a10bfa34320e4c08d22ae1eb403d8853055207243c1827104ee4e3c1a5917b0a22177445c85ed1afd07260468c3310a61eb48ab81c904d209bc58986b31e2215ac28887b922f63cb4a8781c11a0a380c2af96b316ca4a6a682ce0315365a9c563456b811a455c3d6885318660724137826916263c449c79305215e15ac78f85ed1a093c7e13782a91e2626ac5cc860b04a648ac30f86250b3a525a789d17b0676401426385c48ad7505c2b54f11ac8640c456f864f22f626ac03b4b139d2e1f0c8bd8f2d135601745a541c980fe1164215917b0a222c4c2f681c913164e3c6bfd5551a0b4d646bf41c9885645ec2888c9f039110ae1548d6f069604b409a8d170c15072603f84590f921f04132828d085642bc915817f0aea0724b59929b1a0a31146e3d36d156d34162af84171e3e5002429c7ad011a455c619935b26b2214c3c18e032d565acc94d8b45188a4c5c5224853811a30cc9ac88531a0a0e948ab96ab0bda54cc47e4d0590a617b43d6807f08b2010c046915718664d6468286150a2218343088dc700fe57cc41c87e91e263c44008943a9e233c440888e7d0196057c5cc4f138fd21f941178e569a0b214c2f687ad00fe1164046915718664d646828dc793164e3cb558d7faa6637324c5c22f15be10ac97b9607026a262a682c7c90f820994146842b215e1d8cb3784c709a20d2c4d587ed0fde0abca11442b8e7e3acc215812d2162262a429c7ad011a455c619935b26b2214c3598d7f04de5aac78984fb27d21ee46e38d0509f601fc22c807b2a8a330438880770c5626bc4d585cb06aa3c845498a6920d752e45134f21a68a4c5c20b938b14e241ac5354f13a60a4c3c6824d7f90a61acc3d6807f08b202348ab8c3328fe2c4c9f4898b2d563416b59929b168b4e6c9cc4b1380f622e49158221051a1f1c13c90051625214e3d6807f08b2010c046915718664d6cb55885309f614442158b4504d209cc3e18dc71a0a5acc6bf929a9a0b3acc3a08d050bc214b41004d7f9c064d6498b8c45241d341603d807f19821d0403b81e50ca24f2a5a2c8530a2201ec8ab947f01d62d142f0861b0c2e032c08895f2968b426c8b0812d00c60a343e182792cde2c4e73d81fc93173084660807690a701ec3e48269051a48ac45c47ad98660234682898b10a60aa458987b30f5a0f1ca3f88b90bba17848bd965b1da11eb63d680210f6601f48fa84590f2a05f48188adf198218948bd80752b6a48aa589c08d1866214c8ab8d0513162c4c288850b0f722d141e38009238656548d8800d001646e48a69033075a461448f4b45a2f60aa409992cd06a217849158d170452361c3054b1385522c4c5a283c728fe4dac45c87c70bba17849158b4b84a63b425a2c2a900fa2d140be86250c4e17742f0922b0b3a20dc6c38ed103aa3c825a2c13305524dac6b7903706a61f1c1c1922b168a55f2589d03115be4c3c8bd90330f8e487c1e382932b6a01d2429c08d1a0a262c4298b4b0f661eb41e3807d02fa1e54312862727fa1784915859d106603345899045244601d25a5c853011a455c6198d052d560f1c099817d169618943138d7f24561674127824d04863c4c1a88f090fda1c44b59929b0abe56849428fe8969730cc04691571a0a262cb558853078e061c09986b326b213ec28887b9259a172c915861716965aac421935b04521c4431587e50fda4c1c41e8351015e0bcc1aa8dc7273a4de4534539da68a4c5c9c58a090592288a9c5c84326f3223c4335317953e4c5c516534594fa289498bc51927bd4b3609989af2afa4f8c2e1924d0fd61c426bfc6270f8e167438c930f2d664a6c2af89931fd1214e0469157186634144c586b310a61d9c8fa96ab259a1e045a5d6b325364e6c2af4853811a455c6198d0528fe262c35993592d562d2c6bf8293049e1efc126936b04860abc5fa834f2d66214c94d520f882e4e722afca6f111e157a8e2cf49283a0eb4a6a4b4b82662d2c149824d04860d3a6bfcd7f09f6142cb0b92f12b1e4e8c8dc841720d535feb558d0528fe4d643e3930f2d664a6c857966f1c420d2c1a782af10a7214c45cd6e31afd214e2db903f2ae210b4429937927364e22429ce37283a1dcc42991eb117140fe616800d23725afc8a64e219d562d14009800b1a53115cab84b4b986602348ab8d0528fe262c9ac81332c225acc5a5832501ce06340cc903f107a187430c94850f8e131c9f14b4ba2ae584409986b30b3a066c311818d0c4e1774915916f019e13ec81b883d05320bcc5a582eb1b8d2d2e7018e37283a1dcc57c8b4a9a0b17b42fe85ff1c41262e619808d22ae34a468283c700fa04cc8e2879527fa40c4213948700ea262c915917b2b69471615492fd0a2245ec1a8920f049248ac89887629a0b02346948c9f055230cc8ab947f26d647148fa8d050a163b4c3c08d7f215e48ac0639512a38b0aa474b87c322f640cc3b190af04a6182a694cc33011a4d14af9832510761f9c3f491c5078e01f409985c30b9248ac30b92fd1a521e54385824d06a1)))) (q (q (ReplayFast.packedGroup 6 0x1fa43f288410a26245c37894930bfa17fc43987510eba48ac09695e102b60d324c1d0ff1dfa0f1a48bcc0f0bfa464caf9810b2bc217742d8916e82134d640848983074a245c5a58f33271e546a5a5c5df070a21c248bd5b717d2245c622917b0eca0174ada8b4a988b1774251957d19d643fc1e38b5704de57943278716922f2fa415489170ca2193caf281352c9217f42ff893121fe09bcb0e8b9897d3190ca6c89170e8e48ac796822f0e0e55f41e34917a78653ec48b923d078e48ac296924d2af9260e084898308560d541c2917b1e6657549ad92a10bba57545f487191e663a2a5f4c4a319d64a2c26c95e493070424046859926b21bbca2d8f3317d24e3c4c187e51a0a34a42868421091e31149104d29855245ec7d287609a0b19f433d81d903b61084ae44c45aa32260c3f387e50dde571402f85dd084243c4ad349838dde0aa44738987188a003c2968135206e260a622d45b055258043f8938503b2577a619d38f1e6629e4b6b8a4e97d35364819499f9e662afc5688a79143a2d9c5664917a78653ec1e3922b0bfe080219dc50d093e1352084d35902120e944cf891706763ccc14b433b8bbe21c44368c33070e4ac419d84c703ca171c3f593cd27fd245e084899f26be0e949ac95b71e663354aa68f5b19da210c28c891717d23114765901515fa3fc2622c719278618ac98b872b27be28ca5f4c5ed078e01f409987932db6172c91582291bde210c38c87110fda324c1a8499f82120e949ac945b1e6651e47ad88432a36190c4cf827704de4f0c38b8719211e12ac0968af71355267ea6c8643078e01f42ff81330f26267c38c8747245644c457bc3551d1526ae5cc89ab055e01da4cfc5ff29f648ac96643ff8d8232ca14bd3d12a323b2c5638abf239228da084cc4502124d6414b8f3319aa57544cf8843122e17b4a8d822f10863ccca3f83ff1ce20d2caf287ed095636cc38b43ffa8fe08bc1ff85dd2456401457b8ba7162a2fa21ffd47f00de2cec03b83ff0ca23d0c6104297988a01fc084808d0b32177c815887110da56dc2f6838725621e34a0a82970a1a1344682827903fa004c22d84850d66221c686968d112a5a42686ca3b112a292a638c99f1d9510fe283843f18e2540a622c109011a4d646198f3319aa07fcaea899f1086546c79981c9126217f4a3f8c45055e39c4118865107fe06fa622c5070bfa210caf2843f1b663b32619d02b2b6e17f42ff91b900160024b0b8c2d0d7640fa5f4d04500ed042604685990dde0424af94b3fad2a2e6256fd5db14d51166a46966e839317fcb084109a8b60234377859926b204240e4807f08b22b7c00882b1026a2e6481b83530746017c91584af1a092b7eb008b3f055e08ac1a5835307fe04b4b37867c88b301fc321822f08b209d456f8b3f168b0ac45f44adf95be39c259fcf99083a01da22cc22f0c86395c158845895bf0abc1ff93ca88b308bc3218c210e2e3e641fd807683931664377945b1e6604240ff81c91ffa17f43f287e70fd251fc22c839d29b23ccc0e495350bfa12a49b38dd3200a51fcaf54459ac022b7c59f8853083a108433c845900f1214e33f8f991346214a59fc67b0cfa10744d195f506952b7e56f867f0cf652343364adf883a1084afa807907fe19f422cc6f70ec10ffe4d194fd0cd90726006800b2372470c004914d2362210caec8014821317fc0999611033651fcb69960124562e9ca4e964c811b2094046810900ae00fc09b80fb0bda2cfc63f8a5714ba382c52a4109811a07241ff82a91dce0de418f82df08b2042445cd46b0f5b345c1a841098086042222cc31f08b20f041bc8ee71be653b40ec81db0fce51ac915869f0b8e5194a9c445986f22c1c1f68457834a51aa1ffc1c9011a455c1ff83a507820efc22c80432d562b7c9bd856b0f5a142c45c8781261e115c27c48b9931622e491b8d0d154629246f889fa88b31baca7684590a1617f427c84f10ec63b4c3a8875d2456068c49f445988b24e8a27cc50b0bfa1f2414883df2456189222cd14925e2563c0b6914d185a03542bd80bb05f24c221ffc08d22ae072427c807b22260ffcb5687ad08b21e0c5a2498b988a371c5404459811a072427c83ff00fe01ec88991570f5a5ab422c8c3313162d12686d3890ee63fa245cc8b91c064e6c54f8af9156d341611583412bee171a619c28f1d2e1f2495a95250c3a185430d883921364e7a1ffc28f0dd60ffc5eb8271256a54941a581a30fd21d7474c88388f5b28fc513829b186513e6046915709f207243d6804315be15ac8fa937b0f025aac3b38e0326b22c4c62291f1168b380c5898c45168a22e2589ca9f15022adc52290911425250ead08ab88f5b1bac4a187950a1617f4278876317ae3b4c95a8e8d0eb91d8e148922b0c4a17041f3965c89f302348ab81c907fe010c3b186b30f5a2b7c2b5947f01ce398c9bd84570f7642bc71084f9256a0d2c1f58299055e0bcc03c8c712ae210b45898c33951a4c945494b139c064d6445c8b13153e2adc9c48af896273fa4ad0877323d522e6b358a8289f301842ee88b888af142c10e8021245650443128457034613e40314adfaab617fc47447ad80862b7c95a955702121fb43f7856b242a58449bd476387fe455c66d856b28fe1eb40738e6326f6142c3e487c1052248ac3b188b9a822126c69447ad8ad6) (ReplayFast.packedGroup 6 0x45fc33e867b0b6606b4310846b0d59361e11882af103a1ee45a4813306a205f4292801316ae1a9c35492ad0b66114c0d68c530b32360e23586208f73584432941c99a0a0236815803f103a1ee435986e10dd20234295852d0a4a499c77a801512be25bc3b3888d10263b74295852d00ea242448793ff0a4a1fbc02195c112ce555c474806126f6077c773408d807e1ee437486e10d6640ac40e808d26622fa428a805d039236240658d831b0e1e2c9808fd326f536264d795b5001240144ab4d879b061d9c3c591c32362003461690d1196600526c1cef509563bca0e4d33100ba00fc5f4807b27fa072403a922302fa03342ce86268f7340ac01f881d18ce02349988d83169251fc3dc8c0f0e8e12ac006878b1de5360e01f881d18ce4ff49b8807498ff04d463f89ae9aff017c7714d29864610f2658c4a919613416157937d007d32c63c48b56963b0abc2f18b1d25623226112835098ff58a46c34c718a5614b464d4c678a5614b46074b4984722f245a486a8988b2e649114c3384ee1e42614c52d26e1303e01b80390d592fc62e085c3026608e420080388083111c0204af5889a2bd25f4c2a916a12f4e0dc8e7b256a135427584e70d4d2da6157937c9697003400596c29233192c32696c29157507476548739a762a12429ca2d053629123dcd47f2c22255c006800b007210fa3c6c6ad0d4e09d43c8465398421e2c005443fa61a55da204c44324d510163c89100867f1dac54a433ba04229ca159c6a903ee06d49fc9290852f207480b9577036a4fe211cc6ad234e1a9a100c6e10c822074aef81d91935078e221841d19810426320845302122d620dec4f109da1a9a0dcc6a909ea1ab209bc42125610426b3c86ac820b285c6b2894281f7598454140a38aee388a046c0610bba080201fc057103e17ec2c7803f011a3f6cb4096c12d15023602b85fb007e207c292858f0ada11bc81580fb1e66023415487f1080a041422293c101463354aea96d105521fc478a96492bc9028e3f88c0101465802082c5fb007e0aa4292846f0b1e207cb3d8b2d0bba178491585c922f604d430581d5007103ee40f85fb0a4a163c2b6846f177620e441e967b165a1bac91585c917a65a0407f86270a161ee43df882b27d61fc2046c0570bf600fc8159479103e14942c7856d08de3ccc046921101f6111422081050f1a194c01c82af0fe206f40dc8109074a4f0414b4109855e32c41a58353049a50da082c0cf0a4a4114af293c119aa3d3406f955d0536362207dc0570bf600fc8159479011a3ccc292846f085a163c40f967b0b9604149c793d110c65104a0b80fa820b015c2fd803f0a4a11bc59685c9026a207c2c7967b24562f4c8159479011a3ccc21690452bca4f0466a84090e2e1d9c07d93c118e103ee5458ac723d62afa046c5250bf611bc2c7881f1bf6023433b84412d1656c401c408d8a4a207c2fd902b1e6611bc2c7967b165a172c2f0922b18864e3c9e089191865015e412808d020a015c01f813701f617f418f823918ce325c63f82b2820b02342cc8109020a448cad186f10a260c7c94085fd23de531442941058212023408282a91dce0de418f952325c6325c1f982df1a2e0694a358350820b0424adf808d0b324d640f183c1077e041449885fd0a0e187c31394c50b9648ac0d2883d10821f94359833b0e3253ec9e8433b96964842082c3bf07820e942cc8c4f192e04142fe960b001600248dc91c3002a210c4468bbc820b0efc1e094c51156141c082800d0016002461691b9002a1b04a4541e3821202342cc886b10e60cfc3ad81e30bfa17fc498833b0fd210fc4db8021106a437c95a85dd09aa18a4a548bf0936f166466d913c887f143430a92b5122a5adc031433b90e6078c2ff8109011a166443585fd12620cfc3ad93d1242220e441e86b300420c8c5a592210b9610fc15782b127020324af2833b1852068c8b5443f8bfa10fc7958671136d10fe5f884870a1a4ad4a9282650695078e084808d0b3221ac439833f0eb61e34a3f9451256a2da43f287e9224e0d2c099812d03c6018c2d693552bca10fc4984b69821202342cc9451256a21aca3f8873067e1d6c9e89211107220f435994f906462d2c07385cb1cc6187c283893121364e0a19fc10910d621ccaa68cd503922fa42f685fd126208bc5a2833f01d61fa41a98e7d1fa6245e67690ed0a730454500433f821202342cc886b10e607245f485fd126208bc6078719168a17b448b86b324225534a3c883d064648845a585cb188a1fb43f782af2bca12ac2e38717067e09ac1f78539085a2fc4206937f022a420c6764539a42233549ac8539022a33b406a85190aad14e655f937f143a44e429c8b68988b555c9d2850d09a2439a607cb452a9e2c54af24be9811a042448b86b30b3221ac439921128fe514495a95571ce21fa4af2883d00de360c19185cb0e322d2eaa694791696484c08a8d072b9d2d2e6f78fa7158d245e2cc8cdb107248843f387e92aae17742869367232521ce084808d0b321bbc66d883924421fa443988530bfa17fc8c9850d0c2a4ad41f7834b04ca090ca1048538b321bbc41c87e90fca514495a912710a60d2c096841d1346018c94b906090e75364aab4109811a166408486f10a26245c4398b2b193e17f46444917930617fca474873811a166408486f11072)) (q (ReplayFast.packedGroup 6 0x255c3c5822f0e2e16f42558b41135516d62ff960b001246c48d691c3185a00543b390d1196516b601485fb0bda392c9c78f3326a5126e1368271202d10ae433872b27b5109eaa8835282fb00fc5f48041005220742ff82391692080412d808d02fa2d1401c83d587f23e6212dc78b045e1c5c5a284ab007108062ff960b0012303a0bec03f103a010401485ff169208e45f4947928de02345a2803907f2100408281e10eb64f449c780291e6600fc40e899f10c64fec2e583550b8e095c0968063019a1352082c26b04ce1aa2066c6111071023613682710d510106014803f103a01fc9df887300fe01f43f794130b7626ea014c03f103a02343f5864b0c9a192432080290dca20e42cc859d00822dfc0668c7f00ee01d49bd40cd80f21e1427c947e8083207437288390b32163c8158649271e193432587eb008231fc229803700ee01d44af896712de1aacaca88130ece57bc44040418dca01fc3c2850b25f900a6815803f011a19249c786410c9a192c3f687eb103a04140208c7f1b26246403b8075002a257c470802911ca25ac487890925e21e44824888d10261b3494886e92b1e4ed480e888119ee37b45d8904704b605dc2ec88b4808300fc03e8bf100f204d44d7962b0bc231847738041008640b406691d4820b00fc04686490c8240ac9e8864d0c961fac40e8f33020a31fc03b8075002a259c3c8904925221acc6818c2c820b00fc046864d0c9601f403f8079078e51fa046c03f103a023408286e50f0a142c0de87c90f82093c91586250c3e17142ce8763292d041601f808d02fa01f48158af500263414292820107aa1b843748d550eb6010c21383a511d210ac24d81051dce06bc0ea8f2c820b392c9c796ad08b233a43b58105202511666558a3288570abc2ee922b0b6a4ad46444427884e126c95a8d88884f2e9c91543d5855e004c01f881d037220ec41c81ad036a1664a2784270eb610ac1ea83db04ae0d44915812d0936018a215c1b9035a06f42d6922b17a508066828af5002600fc046817d00fe01f481582010dc235543ad84591b0e126c8bd83c70855126e24d8c0a9b0f00fc046807d00fe2bd46828459205605f410086e10eb6004c6aa82af078e361c6c4967d037e0d042e284ed09e2405a6c4c2af06960d34112812d0b7e302c0314d879b0e39ea22cd22b078e2e9a100caf50026003c01f808d02fa01fc03e902b103a06e40d683c71cf6361c10084590cf9361e1aa8b3a9a4f042c9104d059a0a2bd2655ca9718e32aec4fe8a1916462a1a19fc33f152d2fc6228846e8083141c0204af5807e0234a09817d205620745f886e10eb6008457a8db50fe12fc601f808d00fe20743dcc1f9037110166558a8c82fb32c425487892c6e504c9b7408d807e207404686e5080a1ee400982af18e6002c09991e30a4a20ec41c85990b3a3aa422986ad036a0d441a983d502fa0c9431285dd22f51ee601f881d011a1b942028c6718fe303c8b98bf10f72040c2008c708f731b9440e828d0f72317a638c03f103a02343728c670d4e1ab43c388739a4e1fc23dcc61710711016372881d0efe3ee4110933122e61494638422184521d04388408d807e02341108013080a14943dc8d870dc21ba42298d8900164d94a91967d10e536261578013001e01ec1e08791052d361e40e878d18e320e42cc84528f7310142928221055e004c046803f0f721ba42298c7110e64d9403d81330f220d440da901690e70abc0d681af10e6405a638c355007e1ee4815808d0dc22cee9e8935b1e664e3c432899e8f730884157808d007e20743dc8b3b26ca01ec099879106a206d43544b3b855e06b40d786a910e730cc1a547b9880a00fc40e85250442004c046878d08a6166441f800f20561ee49ad887322f60e0c16a916d0bba14349b2956d1bfe123a439d3d106aa0bcc40e8f33055e4e3cb3e936500f61e4415983a510ca36ca3dcc5990026003c815803f0402116433e867b03ae19b4235922b02b61882202cd0504410d2667d88728443023401f881d18e240ac046803f1b0e1b843ad881d17d231fc0f08c9b069245cc9aa837b28de04cc1104349a0563ccc01f881d011a31fc64d8d870dc22fa40f0875b27a24d6c9c787b91b12267c1108133069251bc9c694110b82095c20095ec8443207463f8c9b0dc22fa40f0902b0eb617242e1840124561014110950f069d1ee68158f33007e0234370935b271e0d546c487b9167536265a8803e8f73172c3dc4d87811a40ac01f881d18ce1e3463f803917e20fe420085cb2456040c2e48d872c9a40ac3ad803f103a1aa4135922b0442319c5f48d8903c2095a6c4c03f103a01ec92287f09b0f08845f49479271e099c7cc875b03c2095c9aa83551e661ee6433899e8b672a1c3b58a8483934084505408d807e2074046800f002607243748b690a4a114c2d9800b0f1655da2d9c03f011a07245b485250dd21b8481587b904620abc007813307820d4495687670d3a36240df8f13070237da0e4c03f205602343dc8231055e20740e4852516920f04099835106aa361c3b385b31b8e3c4c945917a9b8f3ccc725803f103a2d241d2800f1b12166441f82f31d9636ce5688a1d1a7e29e26c4c17d030e0e940218d890b3a4214b4381109b133ccc7258ecb2d5916ce01f881d0f722d240be85250026003c0848dd10b32) (q (ReplayFast.packedGroup 6 0x33da922cfef2ac9488e9118a48a47f3fa454c5235959229d4525884b1821488e565880f14e5487e67b8acca42b2994530889b14a1484e51d89ed05464362907cf2d14653bee3a08efb0f8547d60ed867c884b003421251f183522a928f5ca3f1b4e28f28eec6c5140947563628a08a3931c9c39488b6923f0034004800b123d44de3989136a35b2a542bc8aa2a34b0bcc6ea51738af22ed28b8c59b0c3d45ae18b8c1ca2c75af454d51618d8a286289ecf5d17f944c632093188cef164433b512f8c5e29ba893c30522271b14416510d8c6a352a77acef51549439ea5d8a54a1bf532c30550db8802114a86cd0bf14d542c63a887c4a137190436f86a69abf28fc5498a6915220c046af4b4b80122d2a6ffc4a90fca1f9cb1b87171bfe003c119466b86ca19ac8b85085836a07e2823c64d1dd940fe0ec8c66a063091411a4259806200b412c8984a05b0e9c8d24ee39dc6297a815c6d50dae282a62ecc5d15753c360b78acf1cc62aea0b7cf0d02de286a614cabb0d9e2a1a607cc29181e2a227f4ca89082e2af27d3c0111f4d3f2e320923e98bb31745434c298d9230a27d3c44124e92b861808ae086b3209c14088a506b20f327d2c35911493d3632092b89e831b8432082389e5b0bec0d44f219bda29ba06dc02d01b53c7e6d38a829e2732cc5418f118d9e2ada77ecb2713fd3bd640d8a4a9dc7294c8b28a5a9dbb37f454b4ecd86aa358a480c871120221b2754cceb15061b545614e9991825152742c9ad213a26a2731c6d11431388650e872b1431382e80292869bff01f425491dc9bf72b9456d8a349bef559c91a89e69bb307648b14dd3908a4fea6e3cad114660d8c5304db588023caa6d9cacd0c5e2afa6c9d22109113626325864d00ed361e2ba8dd49aab2a2c5548bd1157d34160ed8fca99d71af43618a8699d31b0ca2a41d78c8e075c33e4cb38d6e1b0c5404c7f9742018c43a82510cf92406722890098531b545404c0f8d962af2605cad10d922afa5e9c64b0c9a01d25d3ca792942293a5a4cacb157a1c845694b458d9e1b445054b41959e2aec519910714312cfe2218484967710047874b1d88a61a9a57ac64b0fe12b7e18489e48ed31ffc742405b8ed2016a4ddc62d2121269e5388a7517ba29ca4c1cd69296656224b7d091086e1f7472a4967958240845174943855a2d4248cc453047123965ac8f9903ba018421148e194a6298436c8a0690e706f42008238804300fc47080208f5b4d6c92a935e8ec729545298a5b14be194e20b8f188c231ff4aac45bb95be29a214bc78b0e2d00de01c803700ee303c35586490f2109c65308bb91495096e190843c840300fc01482010c96193432482710266062c12d4271807e09c437282010c8200a440e88390b3216742dd8b7f052e15aa2ddc03f103a00a413886e5019a17f44c185bb00122d141328c5e8b7709c401f8029040217ec72595ab0c9a192c2f6931312ce257c1d689a684e316ec01f82010c8219343f687eb005217b42fd85fd04e21ba402188e901d2184409a962b001202b47738b3e8c2319343259313225e25ba2dec3c7084d16ee01485fd0bf600fc10087ed0bda392c2dd813500122e6401f82010c8219241aa8b3b0bbe4ac459e8cea8b7719343258d93002a259c44a8cf684e300fc10086490c9a192c01485fb0bfa16ec2298271179230cc355427184e24a44355807704da2d12138d60d04e22d1403b45bb807e207449d4201805217fc100425b80f601d41588426840300fc40e802904b61b9410080408b6331cc005420182fa0a5c0058200852f1e1c1478c5f1d2e1854a92425b805217fc0208029052e16c42dd85250a5a14ac3f7803f103a17f412d88730dc21ba49ff803311d24dec77383790f5916c60208297005200fc5f48fff103a17ec2fe825b0dc21ba43b18043093723a49bd425b8bfa2d2411c86530bfa096c1004297808200a401f881d052e21ac8d583bf0b6251bcb068b1d09e6440214bc029007e207414b87ef0a5614b429285bb193617f44394297807e2da401f82970dc22fa40f0875b0dd20104014881d0bf617f4a3783bf26aa16f464d845309362d122ded22b008200fc40e80290bfa51bc2fd8be9052e1b843ad80210dd2010c2f685bd0802171c096806309aa184441e88e91c960bcc22c96ad128622d64468cf68b7b0efc24d840b0b7a127c9dd4297805200fc40e817d28de2d2404682970fde522214bc03f16d200fc40e802902fa2d24a37808d168a041411c80410072100414b83ef0c2620e214bc03f103a010495a85dd1bb2171a020c029007e207402086e502fa0a5c63985ff00150ace53c83ad149d0a5e01f8041005217fc40e86e502fa2d2414b8c0f001202345a24297903a1b940be800d0f0e041406687c882fb13cc27b86a6808300a401f881d008230a40be8013055e4df473285bb10e601ec0c586af0f220acc86c829682fb00fc40e817d185222d429595b7193522d60be80290bfe56dc01f881d18521fc445a8c9a91c313449ae48b58bbe339c95892450b5b127c2e3417d808200a401f881d02fa1fbc29585250b7616b4439807b03160d4c35781b50f22436a439c81d001608ac1a98b4904ee1ba42dac4531e8116b60be8041005200fc40e93ff18ce1acc37085b482fb00fc5b4803f02fa1b843598041005220742d685b50ec7) (ReplayFast.packedGroup 6 0x1f0c38c90af1da23c948c38aef1d15109e3dc86e5193e20745be88390b320b5c009864b21e610b47258103002220ec1798b7f195a109c3b386a903ce07e40828e970f8642bc7688f2527d532b651f8a45140a28f49fc926e884f15d472e82d91c964f4c9c784272732299a213c42714d62a8c9c29692884f39547c785ef13e90b665458a01149e3954554410385ae207437280130c9643cc2268401085a327c5be801101ce20ec17988390b3215d43dc8b7f05aa0b3416c81df22b6094c3e187cb0ece1e1c3bf80cd0c2e1874725800d10ee109c0818e5d1e0228045278cad15513c0672e935b1c9615d489793d31e0231944fb8e5515013c069d28a9d1e02154a9d2c5cf233e299cb298a84a33f105c98f512f947e291451e919f1485436686c8a450c5e292286cc7df225e43648f1c88f110144bea0e83ad225d436686c89ec884f0f0c0c6811b084d2bbe8c785bd15dd109e7928e4b084e478c8c7ca3b231e293a8f1caef242616f45008c5fa9422aa2577ca57275a531c2a945bd86ba484a213ccaf0a5d0b5e372881d107216645be8b7f084e0b5c2de864d1b9516f640e86e50f722dfc5be88390b32109c16b85bd10760b6416682d51a2e3ee41798575193e077c879806122b6094c31587eb2c961f2c60380cd0c2e4d6c2e08e5d234e317c9e98aef14b6294c53284171c46173c52c51a786a20d2c0c190fe9fbf0e941a58f248b7b1a9c355864d03f2302413382530f85109e22992e100fe3f7a16bc6e5103a20e42cc857516fa327c3dc8b7f1f720b5c87987eb0fda301c9ad91a7040239748f187850f0e4e9421385bd030e01d405680af27a64f6c9f493b4a7a728fc5468e77237a2a3a9d2d46b292e0b8c9d29005127e061430451e38d5607e4133827304da3a5c9e951a7980e207437282d721e618ac7dc883b05e620e42cc8b7d193e1ee45bf935b18be469ca488aef9e4a484c1ae8a4f1552146457751a794b6294c52a8a0714ca297c390926e98bf1ee4372881d1f722dfca0787b9103a1b945be8fb91c962dfc2978c9f10760bcc8d3811b26b643cc3f5862b15de504435581f900fe099c62f80cd23c6397672e92a1151950463b387850f0e504453496731535504628c92a125e217fc8f14aefa7ee392c57751a78a5e3c9472593eb03ce1aac3b38cafa7ee392c7278e5127f914be51d8a451492293c447897685af1b9440e8fb910760bcc5be8c9f16fe003c155864d0d4e1ab43b38785234e079c65782d70a5e17fc01494111e4b3c94a9e54119c964fac51d8a4f2ce628e2a07ca5b14ca297c9fe8976a80317fc2e2861903194ff6528888f14c94fe67a48a4ea7d72ee4a6382ee8a5f1b9440e800f05562df4297937ca7d32aac55a8721155d4f8e7808a9ca7734ee444453db998615049e1ca8b082e2afa9dcc5ef270a22029dacaab151e2844557939d14fd4e96171949507024e8a16bc2d705c60e5484b93a38a22449216bc2d7018e058443b4caf8dca207441d82f316fa327c3dc8b7f180e32ba9cec62f24df105c3699328995f1c64725864d0556003c9ad938f215e182c1aa8255073e01049ce938527462804527926f195d4e8e4478a6d14d2173c434539d9c964d6c7458a01149e49bc6578aa8a737290c1d68a6c8f731b9440e86410f72004c0ec88390b322d627efc78525f939769508e5c8f7319043dc881d0dca3f7c201883b07f2314c1668b50a733223c60f538d94f2173c5345187a30e4e2e51d888f149d4e16554888f14d5461e9c2888f13da299c8c38a68a70b2a2c500918715354e0e725938313d6294c52b93ad1ca94e0e7928bb88f731904372881d26fe20e47ef859925c2114c3dc909b820a317a7efc6411fbe426a9c0c81d21361e147a0537f8dca4de640e8b7ca6e3180c9b7c58f0ad94db640a8880a6bb06acac49118a3a340dc8e8834ca6ab141c30f4e4f9c9e54f44404c8990962134557472f855e3222396c72d0e5d32de38c8cb6a68b21c43a58e3aa66302ec992c5850a814c5e0ed8062a6271fbc293967905b911de23b8042a5b3180496c530f85f64c363679150a60f21bc43683871c754bde1aa8bd89a17200468552e7837a12ba966c443083a122272cc0631742396295cc7ed0fde102a956c45f15614a8628d851915394a6e286848718c21882281c4470a061222943c01101d54a1632086e30cf54a0627584f70c4d24364868c0729d549d6437886d0bce425a933c0df25ce4c4470e4b4b8ada03845a54cbd903a32f2926c81d0c821b840dc8f4ca43f0db4601520f8b9e341a838c42d1ca9410e51c81ab143d06de0db87e90fde1fb40dc86a90f161c0c821800a9df3190c847868103b6076492f84c500c53b063208ec09cc73be4a028e6315962b3c44a8a77189e177c55e8be3146a408450d4e639df25014a758c4f0bf6177c5f18ce520e2292c55d8aa5152e28cc2bc82fb1cc620b2838c8911df13f060f386aa9df33be48388fc1189e2b427e0cef920e217b482c8c4f243d3be62f690591f8217b482c8ef9159a33dc5684ef9a0e217ec2ef8be31df2292c54b920f15493be62fd85ed20b25a6c3648cf71df141c62f6905920e24e3c9a950718bda41648388f22a46b29ac2bc8a68a0e3516c838522383522902838c5ed246a17b492690712445493682c969aa0e341643649070a447339482c92230bda))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x804081890702da31ec6e2491b801600340048c2d1236257c8ab890713ae301c0b649d7a29a0a8c01991b105fa003400580090936243c6e2896a9237002c006800912d6146c24d890f1002105c23985cf0a75126e005800d001211748a6803927021bac8dc8c2d123654e448f86352122126a48dc00b001a00244b58039270200fc7b78033123605b44eb91c30b9e1ff428d84731a45275e375874d13ae2f4621184c900c244924ebc67b0d061f9441d82d510dd246e005800d001200e49c0803f1ede25ac48d85cb0b9e0d7c4af491b80160034004896b00724e0401f8f6f0a3645343758033236211cc48d895f0e9a201429d840d0d060704766886e9237002c006800912d6201401c9381007e3dbc28d914d23722064375803323620db448d862b26c5246e40293df2299126e5cf92f0806700340058009185a4534019816d063e040c24d86f10dd6563c487891b25e2355c92e915f25c9246e8dc86b303de20545e8449b806605b408191b916fe207c9788bef007e563c2398ed91edd00ce239800b001a002401c89d704023dbc5f7908125e217bc01996172702246a019c00b001a002415a80330caa126a840cbef2b1e002c006800912d630b415a8033199a42044878b2322920c8c2cb93b2a1031bac5cf4bef801600340048039006624c24ebc00d0012002c483914d076630b417b829b102a2fbc40e89d697df002c006800912d6241c8a68c2d05ee0a6c01c8bef27021b94487883b039a0c8c60a914897df45341d98c2d05ee0a6c40a89d69263166449849d7965246e2484c7ff05ea275a468c90f0f1f408448f4473921215d4005800d001200e40198ccd12d6234497885770af6563c8a48931002a1e3c08b8473034a096c8d88bef22991e3e0058009001a00cc01c8575121225ac46892f10aee563c49880150af645243c782f306460c848d8914d02da30b414390810dde1ba448791b91ac307346b051218a6e0b12840c90900160034004896b11a24bc42bd9149229a0c8c8d88033007215d42bb958f126200548e0921317df00fc7b789618bde43a2498c6f121012346484881f001a15d4004800b17de20e43c78ccd11a22584ac786f116e21bbc00a91b9126230b444a91b11b86453461fcf95123d2586004800b0aea0034484881f17de20f441c89610b0a45241918321236256548a6816d185a22544af829b084a455c37589071b8a243a5f7c00d0aea00240058909103e2fbc2128bbb16fa2dd4ac786eb237216144878c2d2292105c41e832124da05b25f7c00d0aea00240058909103e3cc42928f6f29a617b4824884d242e45324b0c57517de24262ba800d00160024993880912c2005448487e7187e534c29285ed1ede22448248e969213002c004800d12c200549938891264e24240058009001a258400a878f0aea00e46668c3f29a64d242f691b90eda51543e79188987f4c9c00594709213002c00680092242002c006800912120bcc2ba800b001a00240198ccd063630fc8a44961a64e1e3c2ba800b001a002401c803312c225ac3fb85832b1e1bb4894842918c230b4268800d001600249d59455111621b44af51298a26121a4b0d3270016003400489612b1e160c4b549618aea002c0068009007244a23c7c78f2372002c006800912c20054360890892c32584ac785750016003400480390d6644a6019908092c31e3c8dc800d0016002436389088f1f1acc2ba800b001a00243c78d6d12c11e3e00488d10016333400680390aea1acc894878f10421ab29e9cdd5001a002c004954712114eae1828962a4ef01741149276a4771d1c91d53a591221094005800d0012222c4af8c07112646c4a618c511ede25ac28d880702da455c483829d1eb2370c48f8c6f1ee2243a9c1c58d089215c297fc1630bd54a4626484cf0c4941ee410844923825a7400983fd1e1e1ab457d827520f500d607080df0b6200d22b3c8210ace062411c5269817214fa6abc81f1aad38b697183e89a5b11246968e2d09d61e32909c81d0c823df48c3d2690d59456e7fd900901c24bfa726cf271c9a3d64a5a93c8a25f207c66d81a52ab623a403e93aaa1e7345454b50d9a32601f47a981a78c3e189c0ae81a69657207c40e85990dde144c5958c9700fe0c7c8b692fd1f4b13d42464f01a00a058c3278681099e0fec03182470e293b46368882c9d2f213443f4e8b8bde55fa73dc189022d32be9cd8880995b06d415483c71cf60d4c1c1813886b70d6c7d2421b84360cd258ecb3b17a606f458e4bd38c9a2f4c6c4807925212bbe776809b25c9182e32583f921e516f636986528a5f0a8c4cb4427953e20045464103980e040a16cca9f141e29f47f5926e85af17bc7c74103903a1b9416b80130c9643cc20081030efe1aa40fc808d0e2d040e3dc86e5103a20e416b864b002620ec179859916fa327c5bf842704020b6408194df275a3c947258aef24261d9cb3942d9a31e14ba081c6e5103a20e45bf82d70026192c879842d084e080464f8b7d0b320b6479283c302061134200801101ce20ec1798aef0ece1e1c00694010236049c65783550b7a182c4f58a5714a20a640394aefa1e610b435481e72705109e40e86e516fa392c9c787b910724d6c08182d70026192c879842d002220ec17985990aea327c5bf8e5d05b2109c7f590d90ece1aa40fc81051d2e) (ReplayFast.packedGroup 6 0x15d49d994bf104254442b7818900224fac04d82ad001e2bbca078abd15322acc306941f10ee1a3c1c7832aa83f2b3ca028ad328371caca6b540f917648842ba93b3297e2084a88856f031200449f5809b15de503ca0294eb071e21dc306cc610c1a121aa07c8bb281e52fc4108575276615bc7a586b32a2206245778ce528a94efe00481f9277d5046980870f12ae1274004540f8aea4ecca5f8821117654442b7818900222bbc73653eb95de1b9c736d2212381026ea5f88210aea4ecc2b788bb2a22062404d8aef8c821b8c9e9409b813652fc4108575276615bc156800f06562bba04dc011001e52fc4108575276615bca888189117648849f586e32802026c2688e6c8137026c1569460a803094c0ef53eba7a619048e053d382fa08e289fc7ef227d4ecea5f8449117722ec4ff8a990b0a2a22704ce0915554bc632484c724924bc29d5c81d16fd4e969d28a9928d239fc54653a5a74a51a42c18e7f14f94e9654485771cfe2a9a9c0c3c106954dee3c493638f1600229a2c3c100114c9e296852b00e938263648ab09937062c704407980f22b52614c7ed05560ab464d40778ed62b3a03ac07500ed303e06a91bc80f3303c614407780f201dc00452f18e061a9a972c4c10e1d4ade39f85110f814a2695a83c107dd49762c1882c982f0c8c60b52178b3a2dd28e1c7870f0a00228dcc6250c46144c2d051b18bde2ad2223c4471e6931f63248c7ca31b27cc5078a7d151a2c8c54f518995561b34508515f957e1b3450e514984860a5286fca3f19b22952868c7f328a9420636d9454a0e747545385065801218040d35053835a07e2824c82f14d90e7e062839e8d9f1b3c416503994f23dbea6b8a689e631c64a6b4ed1805a00bc662897084c721fc13188829d9b1b940b84e978176330a745ca4714961db47438a39109e4f046868e4e9d0f4c1c5d085e9071221c26fcc5ef1bf1371618f88409a87190c3a18d3390da19ec691c4cf1845333624d8e0d185a0d546e18fd70d1228ea616c8710bd23ef223cc2b526be0d5c1608c2d08f24f9261fc5ef12fd30b6ae88a9097df1f8c316942897cb01fc1e34b1b8ada164c415495f882e27ba45cc8b905bd246e5478a3f121f39dc8de478f903e149c2b644738f1e0804239478f870a21bc43884d302da0aa400785bb1f7a018c812809d251116ee02e8161207111ce1c2886f10e2134c0b682a917ca092403190df02c206bc81c442585520e1419082dd05be080406280c1084a0914031886f09a621c221fc2a902722e641e38d6e884b0aa41c292b7231905b6154838510de21c45c08ba10eb2055ca6581d90d3d00e618f85ba806729248b28a44801330b400a932708e6002c006800900664e94445889312be46c43c78d3302da0c4401c843f1da2243a01cc015264e00cc4488425274a246c8dc800b001a002401c86490efe55da21fc91b23721904005800d001200e421f86df28dd275e3688f1a920f175c3938dee806700549938473006630b400a932708e600340058009120e46c46998dbf02d9241e6168015264e0c5c483496b91163d1a4b1c80920e513865f0877909c21a4a48dcc2d002a4c9c3628473001a002c004891b16aa25aa48fc7430c86414a48dcc2d002a4c9c3628473001a002c004891b23621e3c9d5882c923730b400a932708e60f2c18b891b16de05b248dd1b1002a4c9c006800b0012226444e895f180e109224dc49b260d241e005800d0012005499384731a862ff2481c30710591e3e00a9327001a002c00487f30ff2257c699816c806f22445824033a7a6470a00ac00b001a00246168963001600240068033002a0da48dc86c1006e22344af88952362370c61f449b96364d121b4c00b001a002401c881d1e8200dc0198015112a22348d8895f185a00340058009121e34cc0b68033002a370c3c74037801600240068033002a00dc8d8890302da0da44af849b121e30b45b3891f1d0e49d224dc00b001a00241b4895f006e46c4481816d229a0eb424d92f123f2241a1b4c037236245341d6849b25e2204c0058009001a00cc00a80391086246c1b49213177a46e21b4c91b229a30b424d92f1001600240068033002a1acc37086ef23720da4ac7491b90ae30b401b91b1001600240068033002a243caf290d1103a41247294903801600240068963006e46c424d92f1075a240c483c82f1edd240e004800b001a00cc24d92f1102625ac100880502e2241a419c8170d2500de01b849b25e2204c4198cdb10824524179831f185a45340b680d51072207483291b89067126c9788813006e002c004800d0066005401c8833178a412441e8323185a45348a489032b1e25bc8dc8f4126f5240e359800d001600247b986ef237222144874833903a240a01bc49b25e2002c0068009007216742cc9149006e20cc41b89031e8230b49bd92e5229a0aa406a83031f02241a01bc033001a002c0048903103a00da481c49b25e2002c0068009006600548dc803f1ede23464268e8a8937163c006881f0012002c79885251ede00e466685710bda00cc00a9049093646c4884816d229a20546168e97111a257c6378dc311a1126e00680090016258c0058009001a00cc00a881f209200e466685710bda3532019c03317de563a019c00d0016002424d890f12d600cc8d8914d185a0bf448d8903007e)) (q (ReplayFast.packedGroup 6 0x1b9440e8f8516fe4d7c32086e50e9a19f440e8b7f244e2df462a878720a63a7a7c2ca99080a015454b921702063dfe1928cbc91cb19047cc881d10760c947ec921311ca1134a134e278642167469240559c4e29a444a8a9900aa2a543b587cd0f9e220473ac3ad147d389e54c8405103a015454a87cd0f9e1dac7138a8d1efe1b845bf9479189e3a1c73a4f7f9c4e2a3454c8055152a1dac3e687cf26b64d7c239838f19ce39d654785ef254d389e54c8e2722124d7a713ca99080a25863708b9e880b2a642028a97141a2a4c02a8a95280628fa48fca0d147e58547f14405952601543e687cf123e28fc202947915364d6c3758841063e597c9cc8a68880b247c7138405063e2f148919486880b247c7138a932c2a28fc4b08a0d0faa1f349af8a270dd60bdc7c284049c4f29a4549906b14d2283451f82fd152658543ea87cd08e6389c52a4961923e28345498055152a207c41c86b32d41247e2c7859914f6283454987d1290101567bf95f91efe51e448f805525a62a6c9ad89610f722a5c5068a6922f6366452a4961941a2a4c7bf9479123e01549698a6922f639d452a40559efe4d6c87c80550dde1664a3c8a3f1b8a29a486f8a5504022a3c935881f16562a344b08a96a4d73dfc9ad90f900aa1bbc49d50dfa1f201542cc8f7f28f24d6c3778dc514d20cb4ab08839147e1f3440f8e7721bd43e67bf935b28f2247c19090f929124c5c16e50f98b3a0c8487c4db985fa3d3a02aca7b1efe27c4a488a9700aa525c7bf935b0dc251e415582ad00ea1fa43218a0d24d6524c1fc8db8a92f28fc54b8a7b28f21f4454982f12c2a283401d90912ade2a348848a6880ab015440e9486901b07044064e7596be57e202ad491152e29ec7bf8a0d0db227c448f9493038239d402a8422a9274d6ca3c94930dc223c45bf8a68a9271b64549876d28de2a34884880d14d139d67bf8a9b111a51e49ad8a0d0c860b74340867f063e1c643708a691cea340a02acf7f26b6190c02a54919efe4d6ca3c891f2a72040c3758f8d0846521c41d83fd059a3002a47c81f28425822a45c2a9055a497c1fd8074a9130c84737545b860635d27c6c6430e763e320acc15920c30fb41f9826905293dfe48f89e326be425c6164ee582c20c7c78549e38c861d0c5c0886d02c6018c1288f0120c1247e4f18ee526be1d263a4886d167a133c48f4ee5a8b6278e9ad87450c86278c21086ef0cf5278e9ad89e3290e3dfc77286eb152e29ec5498a0d0d8e2a6ca3c87cd0f9e1db4446946f151a44245348881075a57e2a43ca7b141a2a4c3e8881f29013dfe9ad947903b229ec3218745141a278c54987d11efe1d9c38784a100ea0ab43f8942129032a3421b94e5147d51be3e88af89eff4d6ca3c81d913c62a4c3218745141a29ec36387d128de128403a82ad1efe1fc2a37c1d91526190c50686c70fa23ddcb048f7fa8422be454649e38c922074a37947926b61d14370867b0cfa1084261841f03b201d47bb956913c6414c7bf547f8b1e51c64178a8ca8df51bc3708d42a8df4d7ca2dc74924e926ae4d58b9903760ac61588074979b114c9708bcca8af13cc0c480089d3f06e43568f7f284e3a7aa28c013001e59e434e867ca89f1e043c18008a89750847605449905e2a925f2c07d17c950ee5158a23144e50de2e79540a85350842b6542385520d427aac7eb19371c4427887149637508c1548c9b163619245a8942104624faa64dc81f055201fc117834b04ee326c1719425208a1fc40ef94010c9e01847aa8201095950963f585270a4a1c4438b84c70959326e154946b17312c6ea11881f05524fac68b823105c650843f8864f00ea55cc04e834d284a00240c58b1b1935509603e83c6a8470aa47738379063e22e2a10c5290a4e01d2a0fd0e513dd278e15889e2a81f2a1c5458a8108be2a0a9f5c3510696060c1e353b3875a20ba979ce5d0fc54a5e1a6929702ae018a974c03f1526341c2e591ab266d35fe14d96ba935f01bc4d78074929f017c6bf894f06994a6e73e91d0a4c31904629867d09a245da013c7fd0a361614661853b138e02e40598026972b14ac5ca45af846216ba1dac77b076a2d328d0cad314ee518c5314cf38c9a07dc7a186a88acf192c2278487aa221804098d3490ace544204dc575297e4ecc45d809b0fd61fbc293852900ea04c424386e303b2468481e867d065648843b3871919e6123427d87af0c1a50143d086d713ca161c506490d8ed627ea243c09b0aea52fc9d988bb0262149c2948e6d0dce1acc3f784868c1b27f42c38a96890f33947a5848719e65014a2a44879e962434a2a41318c1a4e0c29285290a4e01d43f787eb1042498424386e303b2468481e86ad0cfa0cac9108767036a039482c8a4d19e6123499d8ad30f5e298c0988ace890f149c736860d2706033c4ff85290a4e01d43f787eb1436121c70e81b501ca293499d83031f02298a243c7ef0a521b9c9748a1b24422b3c359860d2706149c3b393eb15a633cc53b82872536121c27d87a8a53710a463084d1253621d40bd92f2a7d72af42928ab328362a62974cacf280a225453b8cf3871e2f8c43792e91c1638ea306c5290a4e01d43f787eb10421804301800904722bbcabb86b30dce339455e878b1e862b3c56581c119e5026ea5f8821276615d42b79511031217ec07288bb2442) (ReplayFast.packedGroup 6 0x29eaa97caab0a362a42a90ca110a362832a81c9f10a3627d2a7ecaa119962a8aa7dca6b1482283c5508b5f14ad42463ee852114fe28445219091155953e6a2787c6a9db0a6c17b96b4a9d70e4c372803ea9bb287c5028a3f13d22c8c51e54d5a966290a885ca1113ea2964521910b155952ce5558a11145627d485c8a8ea58728ac28d8a26a31b4634514515380fa01ec3ca4393a2a620e42ce915329aa4b0c41d94b3177e21c41c98324a72f29b41d48a58a5e7285c5059397141d454ea5994d52586454c39e949d18f6201c40e881f27ee380c02a805725e553660568074a9ab52cc3aa873d293a31aaa69c85129853f062168fc0846b055c896834d037608d2964c767111121569648a5f10aa2abaa61c0550fc552ee40e8a2f0536416aa19c3b3286552ce43685e72966207c40e880710da21bca4e909717224ac42ef80551cba3d645f754b5954217bc55643f587ea2aaa5f7cc7b17de5a0a6adca451ab62812a59c86d10de058c41c85e700c6093430b87caa93b1bac3a6949d29661f9441d886d10de058c12683e100c6132c89254b38e9a1bac6994d239a4621b2a4ec74d0dd61f2ca4e87e51072185c436549d8e9a1bac3e58c771845525e44a8d02a91728948b28a26a43349f402f815d24314c6650c9319278b223450e53199432163c7f98b83188e284c50588951412370c50b862f0e36379450652dd8dda581294bcf4b1eba4a5c5048899113a28746038a18a52f3d7417981a51116224450e8a1916e6257c3a68072a45f2f8c43783f32417093c71d4d959b2a49e45df5187942e1c845094f8b89a6401494b4f679296285a5b9cb731c753b963e38d118ece3b2a672c1a5209e4b725b9c391245d2dc64cb8a1692bf069418e838f07e649e41488bbf1c7601ca406c1a50b3618a2402c95f13e11f5650c8a07142e1daca4047d3950e2a14a9d91348f9b461c35347ad8556522a25ec44f263101ce1c7887680ab01543fb880500e628d467293c487331d9c58c42d7a4ea40148a7407380e6015440082d700e64d7c9ad8399084f0e3c7b38b731f7a1d2c772439980e60154400935f26b6109c540831f07321e5c96285991789109e039805510024d7c9ad83990f2e1f4c3ea84270aee1eb4537831f29ba2aac6e185ef258a12f23d6c399112a01cc9af935b08e60e6402a88010f9a20345558e470f5a17b4b4d480d80aa2004039935f26b611cc40695210faa20bc213480d80aa01cc3ea84270aee20049af935b07321f4ca6e8aab0bde234455b881d097b2f142ce84bc8fab01cc9af910900e6015440082d7a6be4d6c23983990f2e29bc44a9257248901ce02a880500e60b5c40f94790faa1f347438b7d0b1e280c51086e1107a28bc1798f8b143d1f46192883a85af01cca3c87491d0e01544028a290fa2015440280730fa628a416b89e70af62c9c50f47d18bda17bc8e98a2a85af01cc02a880505ae280a3a4c74913c50b5e0398055100a28a416b920b0fa228bc01f8c3f14551f462ce8b8285af01cc377859f1ada0e6402a8805145e1b0402a8805145e0e643cb87d10f9a4054ae9407385ae01cc1908e8280e701543fe9123143a0b5c0398ccf05e60c7c53c95f9101a033c688480d80aa1ff41d687d50f9a304c59481e716e22b1a039d12300aa1ff45008aa9101a01543fe912314f21f5403995f8a90f10b4a43480d85ae0c7c64b42d780aa1ff48919497103a2a2c4068aa905ae401c3e98c192bf2484c8388a00a92f01543fe9123101a2aa454587d1158e57e48488a1c901b0b5c89180550ffa2a2c8848a79101a28741cc80550ffa2b1c35f96a52939203602a91230ffa287402a87fd2246442453c82d72d4a280454583990db219048039213089e20345ac4e6b8b1e39aa16bd12300aa1ff454582d7292e442402a87fd224628743708ac70d66527453c54a998425082a4ec0550ffa280418a803b0732343c0f795f8a92f015489187fd151628743708ac70fa22aa484895f885af01543fe91230dc22b1c5458d57155215dc21b80550ffa00fc55a87cd05ad44c62279130a00f004c3239006a92719eca48c41f00c5521e3b38f7ca187591c8615481912a36a29cccaaf112a44d278bc01316b10e6602a88010ffa20141cc8a331576448c5684e1394962c9c55243998732384a785c38f177e1d543dd8f171e15384e9ad8c0726bd0e6602a87fd0fee0e6456994790f721bac7098bbb192e144c2cc8c9f063e45b486c4e1380aa1ff454594790fee2b4c3dc8ac70dd61f44afc8a1d21222e7c554439980aa1fdc4028c07146a384c9cc8398a8a7167441c53999ffa1f949254e1380aa1fdc4028a351c2631545dd92210dd63f74289859921b1384e02a88050fee28d41ccc6eb0e9a21b4437839917220e442678e130cf6191c0ee43998e9a21bc8ab874d10da058c3758e390732308c128864518d2384a9a6cf8b1405328e3208ca2a62f0a4c3e252a785560ab403a4ce5a2463392935c86f10e22e8433a94caa247448c86f50f99f2a283277cce3b224a21dc288909682db38ec436400382da1d0c8a78b810006058c77c405580aa20946729453298643e4891c395072e38ec5d0886ca1f301544128ce528a6437e43788710eb238ea835c0c300e93e163ac91f4880b11ac9a640559532101402a8a971f0a51e43dc935a9f0b2a642028055152e))) (q (q (ReplayFast.packedGroup 6 0x28ec51e8a1f149628148ef8a3f149e0db440f8b7d0d661bac5228417039a3f8244dc393149521562488685043e207c3cb8855140a226c7459178913728ec1438a1f0612087c2cb8a4f243e293c51d889b0f2e0bc43428f25220659c438c94f30bda253a42acb710f2e1244342821f0b2e01542928517103e45e43a48e8710aa31ec7a28fad9c6a29ca7a2c8951e051d2641c87490de93c0e40c95d896e3124410f8597103250843cb80550a4a14a428b8f3324ca325414d876d02e22dc45288e35110229cc1d286af1ce245740aa931b1e8a188a64ac8190d0a288c80a8c1e96e3499440c8c1e8923149440f8491192a0e4c5be8b71146628645588a971586292c40a829b0dc22aecae58a610936265c5644b71843e165c40f883d05e62df41c9805516e228fc51d8a3d140a291c14386e11a1a291420b90231492126c6168f250b512dc640f8b7d072601542928f0305363eb45068a11142a4c64370881502e2284c503849b16e13eb6781821f0b2e207c41e82f316fa1acc8738a6914ce3eb420b81cd204229cc61683551fc1439e781821f0b2e207c41e82f316fa149444a839300aa439c74386e1278254ca873c055102a0eb40b88d3f06aa30b44388e3b25a24b2a781c81f16fa01545118a27144a28bc50186e1145a105c44a90231462126c61690fd1441325610f84910a4a14a429394210fde1fac40f8c95145628bc51b921723ee28cc4238a270b9e01544338def2b760d54395930b1459325610f8525192a28245068a11142a287490b836d26322f6264ac21f0a4a14a429394210fde1fac40f90e7192a3c0c51d8a43149e291c184884712f6487c52283a51e4a1b849858b590cda06bc0aa83529e07087c8738c950a4a3c0c02a8f33102a05c429285290a4e50843f787eb103e4b6c5348a6d14f229442e78d7314de4bdc98552db9e66205417b80550a52149ca1087ef0fd6207c14392db28ce158c1aa930b133e39c41188be5234e5092985c6e116b259e40d791a71b5d4b6e1d6828705ee3fe2873c525242e3c0e5498a71158e4cdc8dd4c958a4a2b7e5588a750d372a5c8708ad08ac70eb444a83cc89233f6c10f434594aa27ac5298a071646296a115d0b913f5087e29285290a4e50843f7881f0b1e4c445cf86b3107a0bcc10f83930dca1bac93293c12d5a0d1422a83e30c0600241158c7b092207040f28061095a4ea4a3a8b6d1e064d34517449198f600249e0805528421fbc28b87eb1e86522c96d43e387262e7c2c785250a5215c464a817b0c46189c28887bf25fe31021a2c5250a5201f4300850b01ca15c4313861f09ea0f9c0d185eb09a61f1a10fd3110b1e207c41e8b9f0a52124463786f5068a087c3008ade843f47b4a1087ef0fd600240fb81bf186e087c2b18e3b24fa0f8c438434583ca59f41a244918b1e4c448f6881f107a0bcc5cf85250a52149ca1087ef0fd6124437096ad0d36158c30080092aee08ac3c590e68d375ab429480e50a4a50843f7857115be1a6c004948b0456439ea9f93d12d5a5354a6b90e6a3db01f40ce860324f9124637a93c10a4a0bcc02a85290a4e1fbc3f580e5092215c4596845509ce5314313861f07c6068c8ae85cb18d217ac1a684d30d023ddc0e0930b2992519a248c6f52782149493280550a5250843f785170fd617b43008009045647b4a458f43038236ec985946729d6173c33a85a709223dda985cc7b261654fea9e888d152d4c2e5008a37153655ac50e51ed98f6499402a8fe3261654eca9e91ed149d54f644689fd146646fc530553b962e2b1a985d3c1261628bca99c17114b94c2e6c8959ca51b4cd41f192ff261508ae11583bf06a64a341a55055a0aa29e2988c58f103e12da56fc07d2621253e29285290a4e50843f787eb046245fc3888f55165a12b43c98277129e15c2185c30b13da2b7c4f3430baa660c3c1858a08aa67288c18a8a02a9d70154549881129b552764f78de513ed522ea1092bd28494c4622880e50ae136ee4fa8a8f1456290c6dd8a10a5b7380c3f152af9466522c5164fe380aa2a545498e35147d3c2e00187489c7b0ab498887cc99cb1b942c781032be52c4e24a92ae923f204c53543939fc63394589891f07261bc4a4e8fdb152229ec5068a3f13762a32672c91f07261b945494b13923e0e4c3728a93162611cc48f8a0d147e27c452a961510320c0c2d28bb89627247c1c986f10dca1acc5898a7b141a2a4c4f88a2727ca58541878d74965338f44f24b13923e5274548491f923e53ac1c986f10dca1acca4e8fe327823c2c8ab8dc318f6380ca3a8ce522965354589881f0b1e20f41798b2927124b6a594c05529ba0ecc5948a0b14064cc64f292f3882e4cc2589d14b1c06463458992f32a5217bc7088f9529b933967f183930de2010c7ed81a5064623a42ce955b16e606246724f0b87263f8ca4e8f0aaa0718645b9545b8bce2e427f1cc07293a0e4c37294eb1fc64f0402a891f22ae21345f74fe39422290c5568a6d29da28aa48fd4eb07261b943f08e5d2a4254ec48f851b148607bca2d8fdb1fc629b2a2dc91f0a360e4ca7586e5293a5354239910a923f0e4c37294eb2a765274a97891f14d2516c9f28f0b863e0e3c785886e923f1f8448f545b87261b94a75953b2c2a28fc37895332a4239743598fdb28b6540aa9dcaad0a362a4aa99ca7f0a36) (ReplayFast.packedGroup 6 0x423c09687470e8a45ec46e85af0e0e05ac2e48b950a5a01d20b5c74711ba1c14847812d0e8a45ec2d782a917323adc0049413122205acb2b84f318024fbca659053063e19d4355882291bb190cad6923c82d7190c0b5874517ca40ca44dc9af282612a42e48157026a018c24c807485630abc158469b883a2cfa2a5c58d25b114a626983ed07d605741278062892320243688b88884b107403a439f84d24b8a06fc59d01be226c4808ac3073e21041798321064628645e98a74873f240401f8ab1152e10945438ac30d660e7c40f8c3f15490e7e06f8901084a2b0c60d8b7081bf1244480803f156210945438ac301be3b6455240df81be0e7a248c0df152e10945438577154a0e7e66d96a50a9628ca06fc0df0646240401f8ab1152e2b442e78055084a2a1c7ed8aa50aee33bc0578227808644ca06fc7d11202498c7998ad91202109402a8a97007e2ac456892630b9e29d47998e9b073e20bc552881f0a9628cc3e885ed044e15b406f8eff2c12518c53042278fd61fbc2939421044e11542b880e10012522c7a181d90de9089ea1083210a52089a1cfc7d12a35089e3f78491044e06bc11882e1073e0b72248c4910de914a603f807d0a52508429387ef1e6600fcb3c81b5195a4c4c9f0888122ee3d54a8c454b94ea240401f869b15611386021843f903e0c8c0d288e91cf644ba212c9011892109419183cb11ba167c4808ac31332292c21f829b0a96213450c8e8310820bdc55d86b3100618b40e68e010512090416042898d7607bc105817529fe1384144487b83de0bdc35d8d768a972404561842506463a0c55d843f0b3e21043598a4b14320bdc0f7829b11ba0ba443d8c5a887f10941918a33087e3a0c21394070a95109e21392c48a972404561842506463a0c55d859f10821acc21f881f154a292c5198a1903de237456881a5152e173c5fd8a612436152c3344bfb86f22feca9192e307e5152e067854b1a123f4a473c6ef19b510fe212859f178a28ca212ca1912022b0c52581ef14ea312c21288dd1d3610fc37791471466239cae287e50842015454b803f0cf62ac438c9436887f109442b9263143224045618a4b14ea312c55d9407189e28cc1548321007e2ac4a238c6706aa0b7c16e94890182345c21f8c7f80f64faa633c5cf26e6219a627c2fd0536432a625c8dd12024c72624c03f156130a62e78a96884b2b4453a8901158610945198a1923be292c5e9c1ef293e28ca212c901084a237498e4943839a200c6b149019286292c5e98a7511ca2aec61482f306422864519829b100607348208ad11fb2311c4808803260e126c38c8d9f159130a640e8b6097a720741918091152e2aec21e8a870b3a2f145198a1900860bdc59dd133015e0b22472c81d0dc219047fe8c1911ca3e4474f4091903a02424a1c597103a306c2cb881d1eda2cec4a1487390e61a5c06f9348967728cc525829b14ea0bd450c859717062aec0e6880320822b4440e8b3b1562425407f8bc096771f445198a4b053629d417a8b8315760734401904115a224045c18abb09362b244cb8a9695eb004c22792129287165c40e883c920324d453048dd9dea20245678ff31586206452547d1902a292a3c8d1c30d551d8e1d68a228b6b16645ba456b8d964ca21eec7ed078b0aac71e40398bbe0e4c01f881d040200e42ce8b83107a306c1918900818f15ac53a4033949600cc51e403987ba00fc40e80390dc247e43e84039872600fc40e80c700220f741008901185214b4436887104aa50548f28943208e0f142f68e7f1c9600e42b588951e4515ae5308aa513fa528452543dd818e14b41c9803f103a08046278c4b0e3239144388be306aa2e4459e85c708fe046c3f88e7f07b9042640a810887bb31547258c4718f601543b1862b15be530c72883dc8213537452240c7872600fc40e82010f2221cc0638c4f189639144388be308fe59f43f8852b00ea042437487f10a56399446e856b0bfa3d0c2da4109872600fc40e88730f2208040638c4f1896391423f87f10a5601d44388b91099a2f8cb3e8cf302125214004410980fa05f4b1640c7807e21cc3c8881d0402031c3708109174211fc63f88750cfa1fc481f8e38821300fc06386e110e62074100810902fa474a084c03f0f22031c57a8013007e1b8440e8e7f18aa042257ac6e110e6207463385c702aa403a063c3930402031c48048738c96193403a40c78726031c02f8e451051031e3c8803f103a080423f80c700ea14ac57a40c7818e00fc3c8820108fe4df495d8063103a1934732801315be21cc3748e470bda17f42ff84532aee392c79292c890e700fc100847f103a1934732801310da133440e8c551c8e52142fe89188f2321b41c9803f103a131c3c886e10ebe095443847918f222cec5e992e68f2313c43c8964b00f636244394adf991208049fb494f94460a6c7d6485584e607fa248c7ef0fd61242178c21f1fb60bc2248c1bf0cea3d52178c94f10aa1244342821f0b2e207c56f839305e22dc650c87492d1d2b7e248894f10aa14945b88adf14652dc640c821f0b2e015428b881f16fa1bac41e8b711406287465d8a1296e301545b88a6914ce288c6248a6e96e307bc292868505e62064293942116e228b41d68bad17721d9c91b8a211e7a30845ab805f17ca12b25b8c2f305365ad24a7c8551136)) (q (ReplayFast.packedGroup 6 0x20dc4d74ae5874a169457281a320c20fbc1798837052a01fc90c85ed163a2cfea9e9526963b4f04932956295cb4bfc0ad8ae507e220dc946862909d2188a572c29500fe01ec28a86290c4a163c3044ad9884a010c1d2852d211e067c19183ed02be44ca212c52d0dde336c2cc86ef074a14b49e080c300161d0c39d8fe7103e10942d29527036e2234ae7887d2bfd06deac281b728b228849078a58884b1fa484787450c864ad4738834d1f3204a421249af834642a21ffcf3313560ffc9e08f5b24ca3ccc4d78ad9202a1db41cf91ba95b349947998880935f3fc4440452d8e761d0c79980c300161c644d5852d07ff0acc1ff8e368ec71d8c50f43ffa7363dbc3b683ad07fe2812296c73b0e86030c9e089ab1e66002c93287190a5926ae56880df146627f45258a7512a62a5a4c3ca6d0a3629a2053c0a701cd244621d89f4920328745548a0112de2a2a2a8d3592862560c2a88c8b01aa27ba46ece1313f9226e78489ed14120c0c51d470583b206fa238ca7114d627b451d843b14cd06ee206931e818706ec32180c30e8a45ec00587430e761c64238948f0cea4e6c38287a18bde29041d68a6a8e0b4f04799926515b119d69e08f3324ca078c296cbbd00aa2b1c5388a93266e5502238c2a90c8608c40ec8e71279a4faa0ddc0c305521d148bd908f0e760c7c7738e6706c9030e0dd87430016499439d871900aa19d4799852d0d66528c431839f08e2173c061452d9e6612e4735883f130e528c2ce852c8ceb1d14969831f03761d1c847873b16fe19d40ac82e48bb74f0456395272a2914b6b51805524ca42dc43185cf08e24cda25cc05524ca0c7c79994a310c60e7c06185cf15622844360847081874f040614471956228448828a6c873f4cdc54941ed8eda52d20ddc7e90016423c3a287430e761c640f691770fd2399c0dd92d306c90da652791cf15510d961f9839f07d906ee40392651e663c94a5181bb055b207c0f141ed903e201c3a1800b24ca1cec38c831f1e663c940f194a3037701540dd8a5d2ab229c20f1d449156106ee3b68e4e82d7519c40a8a4e81d3519c4098aa8801705ac39d80e900162b3c037ca19060a292a005c05500de05ac00593dd0e861ceca028029279206ec569899d14c62a645628aa72afe427c0f641bb81d201bc0b5800b27ba1d0c39d94050052423c0dd8a93154215e49779386837750149e485a30d7a4fd435e95b90e320154431876d0d7a0d940dd84b90f4106ee3b686bd027e06ec5d490a11bfa176a0ddd625141d03a602a806f02d6002c3a1873b280a06ec0f180e925822a9a0f1c055280a3b8454c40e98e761d0c014816b001601bc074802f037601549ee9405279206a45698a63158a1db40f1887f03db27744ac85f70bea22fc33541e383da286a0ddd405152e47c456740e980aa05ac00587430e76501401493c90e8e1d1438c80e915a22b3c5618a6110ca136c6e381bb14e904ae095807483772a5c02a8bfd035225cc2ba860d154a33ac8d185fb0de503a602a80e900161d0c0b58ac50e7650140dccc1d142903a60b5800b27ba1cec3a1802900aa03a20cccdab20d60b7a074d40501d22bac8d48a4c81d350145758a628187295454b85a51526213c5de406f8e8e48ac84787450e7614942fd93670b860544921400b8e861cec0b594050052190c0378055018612a4383870301d2002c0fb81990a4a20846cd93e70d5106de4f3927f13d5066600581f700aa004ca0293511e9a1fa40df81d9036d03a60618703095201bc00987472456423c3a2873b0c8606642ff92470fce14947a681ad01d22d6462986a708d611b431040e98dc6510a061c05500de003c3a1873b02d650143a3922b0052190c73f9351018603a438b910f200206ec0dc807d0bfa17146ff8e810d5230e435993c7274a3d1a0dcc013001656647a640e980de1e246e8800a818708b414b40ad8e0a002a037c16b0e8e48ac84780ad00ea14ac03784ab2c16078c2f685c7274a05540a880290e8e190c255829724b21d0c39d94052a56099402a8d8517f902b63a3908f02d61d0c39d80290e8a190c095922b0a5a170c2ff85fb26a217b4a0281b90fd20ab406180ad01d2468c792847115c60da2238c8fd15a50da62fd85ed11fa5112156d35100aa50140db41b9a6a214b402a94050fe20ab40dbd2d5278e536ca2c8f5d035105ae3a3922b211e190c0b580110a5a04ac2e193670bf617fc01f881d0dc2315448c416b8e8e48ac321816b00ea01bc255960b007e2074370808d052d05ae0b58747245600a48478643024e00fc40e86e1036e1fc42df83690f124b3c0dc416b8e8e48ac847864308e21f9c292803f0dc2226c2e284a90e062c746d78f7d02d616640d6800b18a606646c1489b8bfe17f42dc836986d21c1695e829688e31d1c91585c70b864d9c92387030bf6002401f816b802607dc9264029840200a42ff85fd211e04b43a3922b00121c14255874513564ad42fd935102d61d0c39d94050bda11c451b8ad315ca5112382c48127fe171a240c6af20222d5a238c4ab0e0e0ac490183528053423c09687050b5e058c2e284a90e06170c3f387430e7600a43a292b502b6501402a816b0e32190c94f86230a2a11c42ba84810b361a9ca57887910863754b0f4705a11e04b45ca82b10e8e26bc44d8075200a05842968c4482d7) (q (ReplayFast.packedGroup 6 0x294c52884e1068a040c530881d140e2384143814d0dc2190471389eb00760c5447882110382079c5ac8ec90cfd05365288a5b09c20d145038a57103a35fc4f5814d01aa28e20a6c3451ba6295c9d68577082e138440e8d7f13d636140818a611b3a05344788a57136a25d400e8e49085d374e2e585d70b9a299452c914f0071367602a85409b0b015405985409aff167460d43459ab213845108b710dca1b843748a6114b6281c1a28d6d14a225ec1438a651472408452f8c2d06aa0bd26b6c59d103a3db25b8cb711afe35b42ce8a2113d602ec52985771472035451082f914a64c245034d6d9ada13826bfcc5509c1344e22485250bf65442270c4e114a2344c52e8d5910221db46c28e4e8fbf1b0470f87df1b6d2dc65cf8a5689c3367468987971afe1384377803f14aa16647ee8b9f1b8a29949e08b709b3b35fc27086ef19b636745288a07147200fc52c8a5d29da17bc6ff8a569b3b28e45288d591b0a3042689c4e1007e296453083931ba64f2468995a31b123c9a689c9eb007e296452a839314ca173c6bf84e11776315c52b8d071656288262cca571a0e2882270c4e114a200fc52c8c5914ae3c946c2882e98b313845288c591afe167440f8e6714c228e452e8d591e89316652e8a3909c229445298d7f13d60bfc62c881f0b1e399c53086bf140e00ec6894c59947227ac5298a550b0a297440c803f14b2146c52b94c71b39138662c83230b3a138441e4c59947229745298c5914ae10dc52a803f14b2146c72a89ea98b329745298a55007e296428d80551afe207c6ac91090b1e3f6c51082f1140e27ac18780bb147231ec01d85852ad603d471a81c1019e297c96f856f0ada030c62c86809ccf1bac41c4e51912a2ef265cc1c1197139065e2831f258935fe51c8e4113d6297452a8a5b1afe16142bd8a5314ae2eec50390e314c135fe52e803f14b23d647208a5b00aa29546bf88110a3618b449989b512ea399c73d83931ca2299452885cf10c6274ca848735100222da73dcd7f10222984a06876d14ca39ec7274e6794ba204428d862d2ced35fe4f58a5514b636145288d7f281a29946e18e6714bd39ee6e18a5b14c21ad452a851b0c5a442418f838f258a295c6858bc50b32507a733d201140d35fe7288a2123c235fa728d109063e295c4968c3f14a5390601f8a5514b2146c52d8e41103e165c51c8a5d102218b450390e314c20e4c5328c1b19762882720ca571472297452a803f14b217bc02a8e4114a236147ac8c109c8f167c7b642d785ae2882720ca590a360c8c7ac8e4114a630fc7488a569c83204452d862d0646568c2cf940d14ca20f421396769c7b3ddcac6468b90321f7c34582ec9c33161c5734d59a7924fdc70c8d591eb138666e18a510e86296c39e8a610e3230b492b83551442433c5034e138af2295a271c4e304ba22fa700c59324421ba4224907b091537fe6ab8a209ba72eec2f78a569ba31b447a34dcd8c0603849c148eb93a6241c45988eb223e2d326e3c3b11c81367e3b883af1101366e15080b5058936265288d8587964ff49278895072629826c1c64b0c9a55ca6bbc697105534260ed8421234520064008e1899e71ffc820474987261d22675c7ff21ed0f6640c83d899bf1bf46e94cbb8ffe4f7a156cf330559109e1c98426995b200c700487980aa50ea23cc3cb08f1158e9eb88788aa3151c2a842f585ea158a3e9cba30fa519ae3fe866a99174f04ab14c67a7823732625c05529b53126425943280f3209403c4c458612487a305c0130c151a3e953868e96cf22545b34c398b062d521f1c3e308dd0ed642783b498031b147ca494b9026252a483c7fd120d2f4e3fe91368e0b149c7d3456785561c121cec5270acd04ee4098ec2826b0e7401c41299ffe00e203ac12900e904be0978074817f02fc03a40c1818201d2064c13500e9027e04f8074815702ac03a409d813a01d2008c0110191032e00880ca8273004409c40e78022039a007c00f02752ea60078138827b003c09e40e5801e0392075c00f01d52e2650885cf14192cfe9c68a6c963b11142ca857095cb01545fe4ad9828627e24d7c18f0c41246e575916128a90ab693282ac906f0764a1045db80aa20b2296ca8d13e229ec2bf891a8a532ac44468ab4855b293c6478c1f14f108ce1588c00836f037c4fe40c38e76002c061874324ca4f0429681b7046614a43778599173e20e415685db105e2ef455045db977a2ab2294c6ef19b62e7ca1a95cf111a28cc4fe8a97241e2ac2119c1b727821d0c00580c30e761c64119953b0a5228dc5278f83143914a644680df146627f454b8ab106d313945434233a4ca08cc1b48aad29ae2a4a272c0bb084b16146614369a4ca08cc1b4876d152e535c5584369a78249944404233a782545a0dbc83715b210941d2852d0186002c84787430e762e7c0d18ae50b4a06dc11990050a520bcc59f42338e761d0c00580c315b214b441b8b9f074a109484781a315ca16943a387450c8626bc2ba8b1d06d217b4312851509ca13ac1198716836f4f0493281b70bb508ce8878f1704650da65cf8e5d278239e41b48b71911a06da58ec07f00f6145466f4ae58e8e1d1439d8643256a39c41f78f99052a431413294650e2d20de56c8425074a14b4061800b0e8e423c3a287430e762b9495a81a307de0a541329061225a) (ReplayFast.packedGroup 6 0xf8c51c855b22121c844c189391581139662c8857060e00fc9f4851b0ab61c8456083e31472371488493f90b32260c21d8bf087c7316442b885d0d124fe2183cf0510ae4fe41838b490dca0f8c42e888f021a040c66d8c5914721a244ba43e389ca215c9fc83e30ece0c1c5a48de1176b080406944e590ae4fa4272810d176a25d442b83071692207478286e516fe28e49fc82f905364a7462c855b0176173c28d8c150cba150a5dac857060e2d2478286e527d2139408683e30ece305c09d898289cb215c9fc83e3102a1d9c1838b4915be307a1f1c857060e2d241f180d31e0a1b9438c87c10206144c62c820114722fc49f48bb509ca25d25dac857060e2d2490b8f0487c73c1442b830707c62d225a7c2f9237d0c1e183810d1132215c9fc83010fe63c1438c91c5176a203c66686b317e2144c5a787670f8a09ec0a34ccd860e043442b93f9060236125dac307021a215c9fc8bb5060e47145a78767021a215c9fc8843113230442f688090a8a39b47828ccd1a1e371c4c18e811aee2fc2666c307238a2d3c3b3810d10ae4fe44218899182217b4782877727e22fc46668e81a2fa4022183c8571d02222c8c380a31baa2ddc1838ccd999a260a3dbc19d0f6e14449444e8190ae3c14373918701462fc45bd8c589cf715f44164e6d8e6a1c9c55c4dff90263a82677c5cf19dd14263c285089ba7470c5e486aa9af7222c6bd4cb399663c426cec7c31da61e524adcab70e422b021f1c103242e28e462c83e312e9156e782895b0dca156a4adcf0510ae15944ba805518b200fc9f4952f0b9e256c51c80bb1986150c2ba951f081a144c91090aa92b700fca9788570aca25d455b8f0522120c7c4c1892d17e210dc72a93f892471f8c15280268acb209455b885727f22d2470191871e0a4e242af95a3131636da2b0d1c31246374a2adc30719b625d462c8f05020628e44c1885707c6256c100920f27d10f8e8b39186860f3c1442b8719104239241f184511ba6156c18385610aca20e45a445659e0a1c641f184511ba639242248bf10ab60c1c42b93f901c23672183c857104215b49b885750b222d244ba885727f20c1c6eb455b833a059c7828ab90e4e1ca44e68949131a215c2ac85250aca2e7c3138623169214442f5813f02ae22cc0c6911f25310f8e38c8f051c92215c1f18b4927f2156c9c1857117e216446cecd9d12e9156e4108f051cf61fac61794210b62149c42b87191c920f8c5a4855b01c237fc7368bf09cf7215c38c8f051c920f8c5a48afb2a222fc42c88dfe9c9318043018dd29bff25d442b8d9d27f1374e8e18009051e1f0a6cec3071b0b31642c18dd69aef160c62c4d558c06002201ac44f08a2208401a4d0f97c22ae439b96c897c31ca439096c681472f848c380a316920c149fc4ccd8af231625b8c59b209d2c7e2fb8b1e93072a8c3908a9e8147028c5b8898327a2568c021859d087e35fa051cbe1230e0bcc9e88a3906222d2465e8be113062dc49e8918714720c445a48c592b462fc47ed803f27d239742e780a3153e2adc2bb89be81471c8420b80a31545316654a872115212fc6542872115012f865b8898327a236cc55f8a1d17c228dc89c83111692568c54586d316ca2a6a5f0ca1d16e2260c9e893f9060a2d24ad1810313162a6c6ab9359158e2a2c6aa82032d3d2dc65f08a1d16e229e25f0d18717c22dc45374be1a30e1c845398b7185fa4fe251cd6a91459260e9fc8983143a0c0c5004983a30e0c0c4bac9fb0e4227da499d2d307da0fac0d188f18522018a470c3050921142637385090f811f763ee818117511f76acd8181027101665f0877900b1138617d829b02e910d63bc84348757202488b42d78be60ec444141c58dc22df20a6ca6513062882069ca3905ae256c53084e1029a281c0e28a51050e0bf452a86e914a61b8452d841700aa3c948118a5f01a629942d48c2c81a707146ac82d712b613840a686e100aa034cb1742d79b1207160a684e10dd2294c52a81c505ae16142bb89eb1fb6295a0e2ca5509c21ba452986e114b6105c359895b14c21f7428d81c514b204a453242d794aa13840a686e914a61b8452d841700aa034c29d414d89c220740a68b7f16e229520a6c95b14c2138416b8a65279248540a68f25102a23c447083ab2079238616b897514a229949e4895b242a23c427088151e4a27ac17f8a6114a6281c470893291e3256c5308a5501a637b452d414d94aa25d44f58a570af6531c4ad82d7242a4f2452882ff1e4a053216bc97513d629544788a57298e15ec5f88c2d199a0b5a5f8c039237a29624bac4e1103a514a4adc95b16ea13824adc59d14aa034c27089eb0206163c62c49338076190440e8d0f03ce36bc1d5c76721490d161d5819107a1034e52a84e118aa034a0a6ca39102a138440e8e4f0ece256a069c3450b9605340698be314c9034e529814d09c20d1418f809114b6105c40e8a072bae27ac08188e122124eb452b8bc50aea29846ac8055126626d44ba91db102622345d88ee317e228e406a83031b0a034c324829916a1034e32f88a301a63ca25f8ca5b227e0704331414d89c205342c78bf11706296a5f8c4e1068a05342c78a5300aa172c40e841711e2367453285cf14b214942fd8bf12a22113c6bb92a71cc936762708a07020629848a7902314bd23c69bc84e0829b))))) (q (q (q (ReplayFast.packedGroup 6 0x34562e78d7299cb49cca8c86e127a2323c3598fef0ed62a1c3fd8f19082e2a5a667c8131b8d325655590211455323e374951897db323c5634bdd8ff629c46278a469663292c52493c11ace291a293c58f0a4e207c237856f0c0659b21e2c6e11ef5008640f86491cca4a9c1e284ab089e008495c4b2196422e642e185c709de0022590c13316612bfe1c78afd86ca0b7257ac3af0eee2202485c2d7117e447c48548878d5e3084658813326c5155621b857f0aa91e763b3879d1eca1ac2439c0610eae2c82258c8211ff616540708aef2a210c1e02083071469010651183250082287cb4c84b11452207474944b193ce287c51180d510361d8c258882f1456080466c80d28963225465e8a3280830c944f38a1f144e00fc51584b1008228946678a290b2703542bd91bc808312c451789e71406287c4b78a29103e163c7339015008112c65018a1f145e0c944f384b1144a25bc74a8a28896328bc1928a1f140621cc514881f0b2612c2439ca2f007e4b0c5158a27143e48844f380d50af642b421689310e93213419d44b1945a20fc37890e314650c1e511889313ce288c6468a268083280c50f804114620c1c21684b1145e07bc34a44b180822b7c3b18a23143e20543a440418ec6288c50f8815096201043a4cce51466225444040418c9221344278a2b0082034a258ca1f14461d8c5018815145e12c451b839314660cec36087d92ba512c650f8843111e4db2183c7631446287c40a8adf060e0cec1c991e3146d0cee5118a33112a3252183ca31103e0c945118a0319ca28cc5b38a2d199e1b84320921315ea372c5ac416ba2f62c6a065cd57019503fe9e0805b81fe28ec5028a47149253cc02d40ffaa3638dc1d68bdd2839032e7ed80df0b1e207c17880cb173e03fc41e917905e621cc0b580d318f63c9442783071446287c44a8b9c860f034c1838a6f141229a46a28355185a0cea183c055112a0d5c76688151ab505ae2c79307040259a424d9505089e54447b1840b0c0212c207fcfdb019650bc06f8f33060e034c9e4816b0e9250bc07f895a860f163c40f830710791d265228a3b15fe287a183c58f05e2032c5cf86f510e62bf44218f3301be1d245228a3b0e560c1a3a4c58f05e2032c5cf86f510e62bf479980df10862fb49e887491a2a183c4438a029a2b282419d8a2297db163c40f9505208a113ca8885ed0bf6180c9df89570e32345481c8a6c95fb3ccc53c8a4f2a0a113ca8885ed0bf64994608488796ce28c23a4ca2d14de2afc307c84315f9139e1ce83ff8c92541207fc81502e1032e5cf86e1103e163c02182f11fb603fc5e0856d0ade4b7c2f68601165a2fb422a801309ce032c0d0860f07fe1a04590825110ee3ccc3a4888687ff1c645d083fe8197044431481610195221e77a80d28e93541c44344e78a2a13340308b2081ff207c2c7883d05e203fc3a485ed24fa189c273846e8e933f6c37087491d0e3cccac94749a782207c2c780d31e4a3bd442787492d9d3bd69e08f3327923d6c93f8c95945e325450f4ee3a1862a8a770cf5f01a53b263f190bb05362922750c27729ed3a46b3684549d17283c7f28aa49d03279485f8a0e9cdb260c5614e298ff646da6f3d021155d36165098d9914dd35de1c98a008ad7105c317856a9acb28a4ac891449a1f173c6f349199aca279c1818a1e87ab3a7c659807f00f607dc48c83d51e8132ce7c98e9e98b306741f683f107160a52013c5cf004d309680387cc97e327d405d8a8e9473483c4f7498383de38a24bac82f1455256e9088821145a28cc3958843285e0cb4011895b12ea31ec82183b31fb63dcc41e821f05e62e724bac95b146a28cc516872b2422289ca6b8a2b1a26369c512495b945a280ca1785750b1e374451a491f8cd6197c2a080b31aa121663e8959e89cb288c48f8170860f0c8457e8a1e821b0f8c0868857111e2164408830701462d244ad897509ca2fc478286f11c06316401f93e90a363d241d68cbb14725a94417898292b703b42728bf11e0a215c0518b490de20c1c38c895b0b26144c61a87c124423e943ca495b87c6215c0518b49060e03b42728bf11e0a248e37885130b32488486c40a387c6043418388570fe62264051456589ea1e52272c85709ca2d246bb885708ba0c1c2728b4919660f8c08688992725156e1d896e089cb215c2ad93e918b2173c42c93f910322b7c61280550a3613944ba895b139a0c1c701898d15721ca449144e589ca260c40f85970aca306c51c4565860e159442b93f907c60434687865d2329343e42c83070aca1ae470193d5039a461a666c05f0a22133c0bf455b860e00fa272c85727f2216421b83071c0653948c343e390ae0f8c5a4855b063e316427288591e0a4424496898312fe2fc22adca391a1e215c1f18b490ab63164183803f27d2173c02a8f052b463332687d18710ae0f8c5a4855b18b20c1c782871912ea48845918bf10de2144c61a859923de1f047a9879489cb3c1442b83e316920c1c2f6805518b200fc9f485ef0b9e260c2ad91ef22122fc451c84e5230e2c8c4ba495b8b0a36921f1c7f307c60c1c42b80a381463a6242cc30712b50f8e42b83e311162d221f1c85b10b20c1c782885718b200fc9f483e32b461594666cbf109cb105cad183230a36010c698913287c731641838f0512ea13943788bf1230e) (ReplayFast.packedGroup 6 0x213c40f93c100aa39745f741a7a78210a406f80c300aa00fc56f817d1cba0cec74380d302e2057644a8d0d129e29c204ec719021614342cc884105e610a40ae8c55107257cc3f287e9103e0cc404e80c3007e1d8425c867504920954450409d8eb61d94676805d04a6092412a82e3034e0d2c8d393eb06a24f345c5807b013a481409c41a78a72335486e80d282bb4014910810b0a0e16642148c55107257cc3f287e9103e0574245845b034e593406190df2d89069e0099005034d05763f4815d200a004c20e81a78b7650048c082e282bb31540ae912318c105762868c61018600fca4685ea821716640859221121a069c03e859e821716647b9842901be327c0ae93c102163d6c3b480c319aa4844421905512f60eb46228a128ed305f43ad410b8b322104085861f0c52349c3b4410b8b32210464f94530fd22e7c0ae90051c76177c2f48fbd21be092472e805511ce4fac03f807b0b3e1824085862691cf2b7c9e08bee82bb1664420842911ce249c30f862702ba018c693848f091a0fe462a88390b3e1f9440f84ed09ea43645c58c9f01be2b7c5958c2318c12cae4038f3316563d6a493c8e70b322104486922122da042c3148f732782249ca298b9f260e177c3f28b4f9eb2015472e8c2317dd249e214892696574f043f2870f00b5249e9e08f330bda41b2486c5990ed1239e2cc88410852239c247922122da042c31486270bce17b47998c55278259c47ad48e780be166442084cf2656187c0bf810b0ed33d4c2cfc59918aa20e440f919288531bc4289859f0852018426891248853167c3b485990de2210428988e72bc2187c085819b03423d4c498800907f230d43ae842891cf167c2cc86f10ed2327c289839316ea2eec62b803f0fca1fa497f85eb00ba0684892862711ce1cec45592fd25021e52473c05d224a499421490af11ce004c79c807f1daa2f949b548e7a782015472e86091d6e2fba2cfd1e90a26166437888410ed242ac085862709e618a402a8c9f07262dd45dd8c5726b200fc79586710fd2499472e8609002601ec0c581851f324bf43ca8bef0b3e1cfc8b748ab80fe01ec30447698a261bc42cc92211262123c1fc8ccd08521bc42cc8e67165657ca2cfc513186a4dac3e544e5951a438454e425b944628a45158763111e20ba0bec59f121a22ac0be8ab51ee600fa0bec90d115603c42cf86ef11ce096c5218a3b007e08043208d2502fa034c725967284b7205406f888d121a015445580f10b3e1bbc56f8b4f04b61904692817d124e1da410080d32ce613923b4c71d14da1da443c4b4f9e662b7c07f490d81e21bbc66d890d1e660acc5278acd132b20546e7490d8dde336c4864927949250749b6490d81be22340788a3f152a29a440a96929157015406f88ab121a2234975490d915603c43778a4f102a336c79982b31b9d22ae06f80f10dde2b344468a4919b62054455417d903a1124696878d020205f458e479d875a4db22d9c6d91a0511a603f942688cb3a1c069446195522a346f68a9e88b319fc0d68f98850b1faca1086a70d5211449a540f1850a06dc3e8827115a200e422c8a4b01e2119455280d5124d03c6a8c881d01e215d441c4425881a420a138c33f050a06dc1389013017654645258461040211642e78d07154a3fcc21285b288c306dc5a780d284e30a143e880df2a322074078876715be1e6423486411b5e079c2308fed1d3609c410081e31cd640f4801900705aa414ca10808d04e60d3c4418f370bda4dba138c1b714960bfc74d87d104e11e665bf937288d30a140db8a4b08d22a9406a833f0af6546440e80f10f3208048de84588f33037c5bf80c688d33fbc19f828501be546470085b3082e2b24317885727a20154623865e88c3546440e80f116fd0d167c080d2850b546440e80f1068a20fc3b58469159a0a141a28461142e0c8c7f6941d18891186a8c881d01e2118480943458b3a0a163b58a1701e2546440e876b0f322dfc7f68a490ee21dbc2348acd111a243402a833f283a0c54143834520320a14b6487310bae55023ccc33f00aa1dac2348acd111a03c43cc85cf155e08045cf8e4b2b391e6602a876b08d22b34446951915be1e645c194988f331dac4869013067e163c6838aa283230ec40c88bda88d3546440e80f128a600e422c833f0a361daca8c881d01e220e42ba8465154617bc7088aa288cb546440e8b7d01e303c44ca803908b2146c19f445995621dac55740f1867e116480980f12a32285c3748a85171a27ec01d85850dc23fbc20b8ac9103a1acc23484650f3210b46f2862b0f3a0c0c52440f1867e0154a8c86e11fde1ba44ca80390d661dac317895513b206dc5588a19150e37942c2803b082e1c94391853b01e217448494b8daa3220746bf4459aa321b84374833f13aa1dac50b8fef150a2c8c4fd881d08b22d861918b6088b3546437086e9067e27543b58a171fde2a1459189fb1fda032c22c49d581be31c222cc2b52a321ba437089d501be11624eac99500722b7c3b58895155e2a8c2f78d3493a3408450f499599ca54643708d5b1fde4f4464786b315922b343fd833f0402034c4ca89fb1ada27424cac20101a62a1420b888d142e27544a889950076161448f8aa30a4a17ec5c6846e923f161420b85190ff6247a6add5190dc233945668aaf1592223455c87fb067e)) (q (ReplayFast.packedGroup 6 0x1940248045008e3f1cb6384c113c2249478281e70cdd3c160e6808701060824106830906220c3c36989b913ba2694ad189bc8cdf31f440e89dd03cb1b44aa140ff935a1924034806700ca01240228047134603fcb6381e103ca06b41298f050cde2762782c4c113c22494324808701121cac3668f1113ba207478286a88ed31cec3b440ff934626b449280ff1e463dd44ec4f23935a268c07f84c113c22494324808701123c444ee881d078a116438c86a90ece3c5e44687a681ff19e426089e10ed2276478889dd0c921c5407f94649e231ffc1888e85912e30723b4c6490cdf1dfc38843b79c0a0edc3a1867b1eee1da4a3243b78cde0eda260c9250982350c4e644c1898227647428dc31dff22544dc4e85924a3bfc4ee881d1d0a0bcc41d4e85a4ae13044ec86cd0caa3a1277fc4c113b21b3476bc7f51d7f3a54a2a44c1924a19243bf873d0e221c3c3e187c11df60994260829317223b5a752c9ad06224272492c9251d4a370c92b89b923be26b2752c9e1124a3a94023804900ca019c03480451d7e5b1c359808701121b944ec872b1cf722343d549259cf6011c024806500ce01a40228ebf2d8e1acc04380891dfe277437289d9124a15d4788925713c21cac5e28f330f553c4675f86b31d093c261238e3a924b1acc04380831eca3bfc4ee86e90dca2764023804900ca019c03480451d7e5b1c3598213137a1924043808301122494233865d085a405c782c7670f493bfe023804900ca019c03480451d7e5b1c3fa86b3105a3bfc4ec86e71cd626f277fc7f51c7d3bd62bc89c09cf7011c024806500ce01a40228ebf2d8e1acc40e882113ba26c44e287f5060a39ec4de86e71c7e276273dc305008e0124032806700d20114b6387f51cf53afe37089dd0dc626f43598ebf1cd6176c4ee4ebf8dc23a964ee8e95860a26c2735c5831381399655a8dff1551380632191f49b8f192488a461b833a186ca7c4dc5863a4e426b9c22906a135c62c68d129adb1644a604d67821e044c2cd80429ab72a442e78aaa95e726744ac8af299331f043e186a90d4e142c2898105193207e217cc2b51232281417c89e49a6b27c469a830f141934d61b187ff053a0b0c5b682b51dde3eac9f24c2b911a30aa696c1c11f19349e54b8fd7036d34963598b6e9a1f392c0b84ce5851e06949c883f1200a4c12666c06100ba17aa657c6c321a1323eb2a868298e3255c0044c458fde2474a1047618cf659343b042e78dc60b9a61aca111456025452c4c1fab0a578a5fdc25102be018a063c1e30402031a22bcc5508ad2fbe1598bb5a5262aa25c6d3b3147d249e493887e92ab0fd44fb8a4521da2a7a46ec2011c9d115e2138f33129605f402a803f2a9a115c46e895510fe20445a3944092ab553402a8bed0eda2d1a46ecf332ce22b4222bc17d2a9a109c82a803f1e66252c02a8457133225544ec8a1915762ac45688ac30d76266c31685f30be2173ca7094ff117e5334459445782fa553401f805508ae23745a3cb47156d23760be842720aa3ccc4a588110eda307c66a445782fa5752213c17d063e16648848c55178a00fc2138e5d08ae252caa68ced01a623745a8c3f5296a17bc9568ab491bb33541d98ced26b223745a88bed11112d464468d8c968f223422f872b266e37ba46ec0df036e15ec46e494ba4ca08049e4417d8dde02740be87ad8b3237120becb4718aa1eb43c980ff02fa027402a8ddf2782252c5a88a27145649048ff4b5180aa05c40698b51147e27a4521920f14812d4672e8adf00aa0a6c7f1905116a22a8471a8aa296a30a6c56f805525d203542bd91bd1c6a2aba5a7c1b7152e2ac49078aa48f5b03fc56f879300aa14a46ef8c551cba54ec29c888d2b9e06dc3d68a968a7328dc5668ea5149d03fe04e86ef0a722d1c62a80c301fd2d1e62a803e8f5b483c51945398c861bbc18f8dab168e030c33e867b03b6108420e87ad25a614e40314b478dde4eaa4a5cab515a22aa44a58acc9657173ca3140ff8c8619f407f867a924f22043d0c7a127350276377809c91cf1434210848e91433afc54640ff9346108420e80fe8f271bbc7ee809c8ed3190c70287431eee19ec88d8421083a01fc88780fe8eb700fc9938b508ceb0d8c5da45bb85621fc2204c409254d14e68359500884b109474f44fb9a1e034a212c42508b113960ce928888af16645e287e9063e3b9c1bc8bfb1a2e540422b94228973060c5d4448b839a4652085ccdb064606941f883ed266a0934031816302be18a48998483008503fe388871509e212b204ec5990216143404e8c5510721f94403881f01fe4c1c93a803f169d03fe62a803f01fd0cc67a1879281ff10a479985991072207c07f81e39d36078a07fc4291e66166441c881f18aa03fc3b68249955a38dc4178aa081ff49942148f330b3220e44038caf08523ccc62a810b09f603fc53c8a1d158e0a1c36087a881ff49942148f330b3220e440f87e90fca315404e810b0a0e1434124833b066233b4a7d867b22f603fc88d8e891ae10cc62148f330275092621485991072207c799813b09ca29aa0d3c6ad036a1f320aec34b234e4fac13986a8813b10a404e8599193e1c64085850d18aa20e49e0881f034e05747ad9211168e41520aec81f0fd24f0406f803f0662126c9588adf0ebe092402a8e5d1fbe0574a8d433181a6) (q (ReplayFast.packedGroup 6 0x84c02a809b10591ee63f9846704265152233c2070d661b6c233446d908a081c3f6804700d20124033804500ca03fcb64808701121e5c07882e10f4a1acc36c8467881226f21a3c44f0a4d0b8638c871b0e3a27344f086e11a65084e1038e9513ba0bcc3f4804700d20124033804500ca03fcb64883b012232f4b6389d901e21c6c5f04207808e01a40248067008a019407f96c905c207041a396c70c5e081c4ee821313b21c6c5864213808e0124032806700d201141a396c7040e27743688ea508ce2784023804900ca019c0348045068e5b1c10389dd0da20b840e0846d042624944dc831b12be2692236c047009201940338069008a5b1c3688ed688cf011c024806500ce01a402283472d8e081c4ee86d105c2070407f8cfb2d91081e023804900ca019c0348045068e5b1c17081c1040e084c36686d313b216d44de420d9ba226b2103c04700d20124033804500ca03fcb6483472d8e021c04482070d661b944ec80f10e361e92103c047009201940338069008a0d1cb63820d0d9a081c4ec8f05020626b2106c2f3068e0b840e08087010608340f384670c9a192c0f08eed018211b2233c2f3103a20fc2ba808301121ab42168467137a10f4236c9a5060626c21a3c2e1038211b44de8ec513ba0d1c4ec86d91e22084a1a3cec513ba1b8440e864107261ee44f089ad1e2203e490b8b7d137226944e089c506da0d1a788c2f301213b1674a846d137a1b6c17081c104253a1602a94548f4f1d3c3e0446d8c823a142da89dd08da20844d887a7138911b623682e11d0a190437186ad1e6a1e1c8294ebfacaa0772742ce8502fa2772742c9d913be26c41828055183911b623689d902fa277436b82e103823a124efc897113a277c4f04e859d2a084a3d3c3051d8a222c92589e088db11b42da89dc88db110c32082e125ba1b8c4e087a713c21d3433d840508da3a14a2680629d0b017489281a31c76413a3d3c449138a190417092dd08863a144d681db03b2018c83587a71cf7222c0d447a785e60c5c16f838d13710b8602380690092019c022806501fe5b2417089ad0f4e277473d89e113ae3afc4e64eff93823a1602380690092019c022806501fe5b244eb89cd06221fe474289d91dfe2dec4de4ebf8f4e277417089ad06221fe473d89e11d0a276475f86db137a270477fc88b028606a44d289c51deb37348e1903c9d7f1e9c4ee82e1135a0c4473d897313c139ee17089ad0f4e277472cce5913b239ae188804700d20124033804500ca4134b6381cd0da2084a72cc7f906221b5c84e8c1d113a277e63789b88f4f011c034804900ce011403280ff2d921e9c4f0839313b2396438c871b13be273272cc0ff0f4e27841c980f113b2021c0448c55137a1b643d24be1810e022435987a48cdf276407f866e8f4f0b844d6804700d20124033804500ca03fcb648be11cd637444dc8e59010e022407c89d901e21e9a735c2f71361396644689d91cb20bcc65e4e59911a276407cc6e50106021466d85b5134a26f44e080bb0b0a03e26e8c36d0612223c1e94be180d2019c0328049008a1c645f089df8c8241d2170c2e113ba277c08189d9111a278477f8ae5871e583a4efc2e113ba03fc337884582062762337c04700d20124033804500ca5b243cb80f1010e02243d390a10e321c6c359900d13990b8617089e11116011c024806500ce01a4022866f2d8e0b844f087f3108a3742337c2e113c2211444589df234a4982170c2e1015e211404180850cde2b9449289b9071e0b7418e80f913492b96337884515c927263fa8dd08cdf0bcc18b82dd071e26e2170c2e1134a0c6c4e4866f13920b844d2831b108a37524e4c9251372222c88e89e085c30b844dc8317124a0b8c1aa83d2924b226478889e085c30c7417048459d2a209402380690092019c0228065124a39ec73589bd108a27844e48b772d8d2726320809b0dc603147c28e58908b39ac4de8e7b1dea27142ba80ff0fe63afc4e08d131b9a27242e78845207a470c60e89d8908b1fcc02380690092019c02280652d9221142604ebf904a026a73dce7b1116278273dc8251e2226e41c78e7b05b924964928ebf13c20b8c1c789b91e23227460389d89d7f209444c89b905c239ee18e809a924b209404389250d661b5c36886db13b227344de86410136498433e92dd063a1d34a4a89b9136227847a789b4924b4344337c9e105c60d541c783d313711306086886281ff249426089e101fe19bc73d8f11275627743f98ebe9e2339ec07f89251e224eac4ee4f119cf6249426080ff0cde278432486d70da21b6c4ec89cd137a1cec20492dd1b8e38048d189c5217a269273dc925098203fc33789e1137239ec4ee87f3062e30744ec94550db626f46e389c51d8b06a44e04e7b903a26e44928e7b05e60c5441f859d134939ee07f89b9124a13043378827904e0eb44d8466f93c219bc4dc93731132040c4ee466fa756222c4ee40ff89822784043806900ce019402480450112011c33789d901fe5b1c39586cd1cf503fe07f866f13b213044f089ad0ffe20744ee94051e2103fe762866f13b203fc26089e1124a192404380891e4619f43b387191e2d3c8e07f89250c9219f400592f10e2d3b1649286491d8a3c8c3544ec581fe24943248ec49e471924492808d21093c461888c1c8cdf03fc4d6806900ce) (ReplayFast.packedGroup 6 0x23046e38a18833325dc509402f9b06411a016d2a7033100ae4b48981005626740168991005e1b6c36886d712fa26344cc8259124a25e4449893f03523bd44c2493f805626744928979112626046468964924f11242c6848c924b00bc359802b133a1b6c4be86d1131a1b5c4cc8259005a2644320898100aa24944b2858725ba2ff444589a10e9a2e4428988770f960a4471d4925805a264401786b30056267436d897d0da2263436b8999006225b412c88091da11a46a2886ac80631904204803084b300ac49f899c80634b74ae691a2805f260402a802b133a00bc4c28579127e20b2017c02b133a24fc01689911042260402a802b133a38fc5bd882d28aa26644be85750b0e224c22486e712ca25e40d285131d8e52946e6839d209e2bbc630402b805a26440158c5512f900ae01589851302204c492402b805a26440158031005e26347f9897d0d2225944b486d304b22602348c02d13223fcc4be802f131a355c4b8896d12d20bdc36990a284b31614805402f805a25844c8402d902200bc016898d0d7625a2016c259130a00b40178ddf12fa1b1c4b4402f84b22614016881f005e00c4348862d131a1a4c3b68926805b00b44ce493f860a25c2016c93f12e22694016830512d100b6016802f101225cc66289a1180e25b24d2c6c512d126263018c3c927f2664404893e92bf2c641189632924f385c4cc48178c86030ca9c87c10a16446c387425984b226242908817005a00c42f7855684b3249c4ce88170a8e26042bc8258927f00bc01886bd2bb9249e342803e924b151c2bb8258835b1b8c320882108922f2c356848518a606b4275942102612376152933c908b28fc2bc8a40904f15d45cd88ba901f511456947b9a8d229f42c18a8c8f5b08c4114812f024a128403147a995620e4c55947a5875a3c841594793a4923bca3afc88d169d19fe8d88aa888cf119c527466f948227a451f8a43017615ec677465b9c9611b2258c42b167e25ec6ad442b885637ba236c8dd124d11ae33f83f916b1119e6f68a4487a71fec2eb8f6085c3161c05d865a84275084106c4490961081e4048767178624fa07fc7eb284206b433e40f98b062ff2044cd232509021e0679382810b224c407408380ea018a034c7e906fe4c1c7c5887080cf222c5fe406591222baa022c045135101262698ee4808f2dcc8274045810a27740328067008e01a4022804901f23e843628087010626c41828c82810b03fc4f0839313b2081c07f89e101120194033804700d2011402480f91f420e4c4ec86c1041a084c04289ac84270194033804700d2011402480f91f42204404489bd01fe27846e191092d92331c4e2420d81fe2784044839301f226c410689ad178a0c7c1c787e9108249ac37a420d81f20194033804700d201140248fa101fe27841c989d90d820832103c9b9112a0194033804700d2011402480f91f4203fc4f0839316162762044c59901fe27843c980ff13c203e40328067008e01a402280491f425b1c316839313b21db4360808701121ea444a89b91b865b24720871b195a26b207fc0ff13b222340328067008e01a4022804901f22c2c7d041b181762fda042c0f9010602142ba96190b2e26944e0830f1c1d03fe07f89b90362081a106c06500ce011c0348045009203e47d0808701060bdc6414207935a0194033804700d2011402480f91f4226c417b881903de081cad18bbb134a33444e2420780ca019c0238069008a012407c8fa1136207bc4d682f7010e020c4de86c7042106c607f89b903c226f402181b10aea2f14884843f138a15fc4d241b181fe26e40f089bd03620194033804700d2011402480f91f421b1c6f9881f2b0d078637887ac83630194033804700d2011402480f91f425b1c35d80ff137226f4884958681ff03fc17e89b081ff223c41340f988ce26b407c89b903c2277407f83931ba2278207fc0ff03c2277407c89b908ce26b410387ed008e01a40248067008a0194b6489d9112a408410989cd03621b847cc8679041a348c4f0420d81f226e4233820c8427078433789dc83c303e44dc8467135a1fe40f089d90dae22749f641e188ce26b407c89b90426078472c82e083c3119c4d680f91372084c0f082e193c20db444c83d283c3119c10381b103c21b7c3f68f990cf2348a0f0c467135a081c02380690092019c022806501fe0784b6440f988ce26b4103804700d20124033804500ca03fcb6480f913ba0b844ec846b03c35b1c4eb89e11cd606c40f0446b85c2276423380f913ba081c3f487ed0dbe11b436d89bd0ebe06c47cc81dd0cf2092c3e6846b0f951d7e23389ad1cb23bfc4f0446d85c2276423389ad01f227743fc821308da1d345b589e088db0b844ec86df08ce26b407c89dd0ff2084c10387ed1f9206c40ee945500c2222c61189e085c3119c4d680f913ba1fe410986d7213a277c60e40f9840e1fb402380690092019c022806501fe5b2423680f913b203c4043808905c111b623680f98426119c07c89ac88db276436c8c551379119e10387e908da119c6bf89dc85c30b843d24467840e26c415489b50426021c042846713722494422446788da03fc233888b13c20e3c437831d071e2f8c6ca84d313b2277c3af824f2721119e23684670f7227840438089071e21bc38c8d950f562762422c3a707a111b623689dd08ce)))) (q (q (ReplayFast.packedGroup 6 0xb7493c81d51752345c60483511c3a141c862930109d1143e0a5831d0a1e06660d285950332413a287c8250296096402a80470a1e1a8ca2a40a38b2a1bcc05146a3a5a606942ca831d0d6623046d58113083a1914b2690608a1f20940a58259034a0154023831d0a1a515446084210b2a1acc4608dab090a1104089425984b2165418e850f03325012347c6c515850b4e95382d28ce71f742b746719cde018a089c0c12bfa044a32cc59522b611244c793490c9a57f2283c07f294e38b20d9c1b3018219140ef44e998660fa2221c38f20c2093c60242d381820b7a168c2652291099e35e9160837f495c644416f98522ac20a5c259008e2094274831d02de0964133850d0cb2141c169880d098a134c2cd81a52656189c030814b0f82121494094570c12044c0df877f0ce23cac11bc01324bd06fe16882db046e454c22186a30d4a06fc060414b863a0964133850d101a06942cd86270b96011c35986ed029602bc0898189250e03ac3474659863a0b4c12c82670a1a06942cd8627101a134c2e5804706f20fb41e0800909ee1f0435986ed0cb202bc0a5c0550ce6052c5b58a9a8ce72dac55442678b364b4c0b781a5008e0c741338513209e141c66682a92345099e41284e882df166c0d2882504ce05bca5292d319ce501413394a5008e106a32cc2a905ca044c68b933906a1099e133831d104a17b42fe85ff00120b4c32c8e631b8650146c68a6506f20efc117918a8cb30c742fe85ff00120b4c023882510ae13a6a02841b80aa106c5078c1d1549106e02a81a928aa283436b8a96881709941f442d38b3606942898ce5209d099e0238259149e1fcc1699455140a1acc36286d104cd0b4e4458a4e84b30e3c18e825884cf1b5c5228a470062292a0b7c50d0bba1882051c59b034a0c7416e82df03b6076406091a32842191420d84410a1a102c2628620808f028c182816f0b36011c5278843063a222c0d2880904ce17b41698a4b209e13a45f983ec89d3172c42187f319250b4e05186d70f2e099c2f68305063a05bc2cd8047149e222c0d28809147e0b4c96983790716143431484d3098a47ec3b3876d0ed6291c5248b550c921c4c422900108923872169c24f06ca41841f6950f0316453427485fd199a18a2133c16f0b36069418e8627294a14349698afc82df028c182816f111622445278c07149505be0518305147e05bc18e81a50b36099c82781991bfa2902133c1a5055219cc169884900aa028c182816f063a202452586590ec210243718a450e56099c3b38e610f4609ec1f483a521491e8e3d18a4a84cf102437192a70886015415587e90fda0c7435881f904da4c54133871107d229241aa8cde8ec3215c66a8659034a4a9c3f6831d083a1a0416783648cb3196496990050a1a203232cc1a50b5b0c7412742d381460c1418e8a4f071e09660d2922e82df1acc3628409148d028e94b80a3254e0aa43f7831d034a166c506816f06aa4b4c1c6838f05a2287408991d917b228442ee85ac82df281416981a505520c740b7850704b221bc127c3f3049e4182283c59b034a413c91983ed0332529c173c18b0c1109660d2831d101a3334830416fa54e0aa44128ce712d2287450c816f04b2017c2ee849f08fd05be4128a1302de0b9a12cc41d04b10b9e506859b08be28546898dfd141d0b4e1548a07254e14342898a1905a649e403182e71bc23edc3b39361142d0b9e28682d324f2018c9698507034a0c741f983ed0516093c004886f0316333461e42d3863a06942cd82d3104a14342898c6f254e107412c82e714390b4e953841d0fda1a0433d82d309060462173c2a9140e21243f987191712218a12cc7ed05ce19ec005876081470c7450680a30aea15e450781a5008e287412c904f1432196468985fb142a188422f850d14264b4c75e4659814615d494b81a504b2413c0238a1d00aa0c745088b89108e1964310850d25a624fc75e8a12927f287471088628cb328440518575252e28340238a1d25ee202494b80a30aea28340238a1d034a09648278a190af2283c50885ed0c0618040048659063a0fa413582651f2e202494b8659140a3cc45fa8d8d140d19664238bf28a1f069418e862313122034300850d00124b4c83b4259863a028c2ba8a0d0af2283c0cc8a19008e287412c8d130bba48ac50a92d308be284c0ed82dc84b3028c2ba9297141a011c50e8843063a15e450781991432172c02a8a11199a4bdc6408863142e3884509864305ba0b7c8d181d9099e1314a10941901810666289923319ca041e3008d54808f069418e804715fd028e94b8a0d0332041c4b280a3143a2d5418e82dd03aa49e40318c3b015e284c3648a190ea6314428740a3820e4a5c56a8a130d92286449f80551bde284c50680550146196412c89cb0a7525a62cd8dc50a2648cc147960a92cb041c94b8199063a0b740ef824b1b89143ea908a11141a0154661853f143a172c0394107a52e066418e82dd05be07640ed80c12346191496e8a19141a01545aa8b050d66285463b92cd020e1a6a0ccc19925a60e3c50e8379140e21241aa88250842015443288670e32172c5c4928505ce0694286859b29d2188424285fb1b6906661c78a1d25a60d545068199142e143c5aa493f8b9624960d28b708a1f284c35986c9118228643bf850f0e7e1f0212cca130d92) (ReplayFast.packedGroup 6 0x2afa0eac41716ca197c11f8980812b223c1d689b312e900ae2ce805700d2207c40e809506420b9c1c988410dd60754124805700d2207c01583ad0f4229ac533897f14d100ae40e881f00ae0e4c37581d500564124535402b80d2207c02b876103de1bac359839324ca397402a880711021dec3bc89c512822a7453e8a9f0c5a19a421882d7116e00ac3f149c580d2207c02b87610dd620bc55589bb937629fa4e0c5d70f4722cc41a42e781be5a8c173876d0f4626f61d686f28f4729ac504920914cd1bce3798a9d109a3d12379c8950de611963b681ef1dd64a946a642e795422ab45388e3701d72254417409580aa015c034881f103a201c07580df2d461d2417387a3155a2a4c5388a15112a438404a8465158d1e8e14d89bd0f46282417b8e1e937b0eb4792939b14d63a1c46ecf3311a10b9e35289bd05ce23724decaad296a43a453848dd8c5a23723a4c749145523763b687a314d62be453347a3912a53b43b0ca0f0de720bc50846a5956e29bc50994ed145903ae40f805700d22074403839301d607545f7825b05ce19bc2aac55512ea28a2337cd5b0fb9155672e862d19750b9e1d68a6b14de28242aa8a6684b71e8c55b40eb8726010c2ce8057103a201c3f286eb10820bcc0758b5916b63e3433e871905ce3c9412d8c7b0de50b9e0d083930b3a015c40f87e90cde04440b0929b0c462f94173466f8026207c3f4928700f63aac99d425b90f24994ad9866f0ec103ae2ce86eb10820bcc02b839324ca207440387e91346096c38c80c30e9e03ac5fd8e7d1fbe0d4463d86f32b661d8443c866f91ba446212dc6eb0fca19ec337824b224a07742888013084503ae4d181c10b3a1bac42082f30726010c02b881f103a1fa43ae87510342077408880eb2676034c63d8f2504b519be3758bd71346167442082f30726207440387e90fca19ec3e184230ece19bc00981dd04a21a947ef8c7b0ec21bca4dcd091086e2ca44b7908b0c6a27ea4daca250876279a176c2f905da27bc4fb89e50aab10dc316908a85db0a6c06a82ed0aaa07bc505459f8de2144c4988e5b09ea167a4d8ce37105e2ab24d6ca1508be284a4d4c5292b9e223429081b72b162a1a4d2d091134317bc9528a7f1caa27d24ceca19141e264450888d1142926665a88cec80af207c40e805693234f1450c42ef81aa0c0c17748dda82e223ca15402b80562372022c04515e51ce60228738931b00ac0228cd6923f0114015891e921700ac022890a931301140158b1289c7011401584e2851300ac14448ef8056011447748eb80560114475435b808a0d6a396c0450e592356022802b11a9009e0158045004d261601580452191260602292fa86b300ac1ac466b808a19aa4bec0452391036e02280da83a700ac02281d2900300ac4004281805601141404979808a00ac5874377808a0dda464c04500562322463c0450056231a08ec02b008a04724bbc02b1aa125c60158045223d00760158045003910e6022843892db01146c7496980563ec2451c02b11452336022802b1ef1230e0158045119922a601588a8800300ac00048a78056229a44fc02b113d22fe015804515e122de0158045118522ce022802b117d22b60158045115901b6015804500d9013e022804e914b011445b4847808a229241ac0451165125e0158045092d078660f80d2814737840694069903a00fc82d81e1149e0e4c525881f1482290c0348d0d1b8631bc51f8a49148a30fc51e85991c8227445024069903e290452185ef00d2034c0f08a4f07262074051406983c2293c82d839314961db440f8a41100e20d4686806904020e94521884d245920d60f08a4f0726292c40f905b040229044688a428d4b20743f482510496469c1a583bf1b3919be40e86a5289d078640f8a4120b6207401f8a43108e28f441a81e111a2292a0f0c81f103a211c51e81e1143e00fc02a866f12cb568c21441e1908e28f4214884703c228f241ac05510ae22349c588351496078450f4847903e290440e803f148617bc51f897f20b520d642b938b0ebe568c33747bb8d8e2be23b0c84318f63c9406987bb0ec24e2c72747bbace628223b0ce1f2ce629c212dc25b0de728745278e1f158d096e1798b6d04b51a962ce8043087e207c1c987670fca01f48a9819b0de61a9441a87610c4e1ebc02b87bb1f1a19ec4d1911b0e291eee1c986230b961f7440f893f108e1d9c3dd493fa68e28a2423ca25151646ec53347dd945a29bc8dd8abe8f7743543d1ca2f142a2f74563476190461674021843f0336201c3f485ed0bfe062c0c4818524ca04448e88f2511111a960cd859d022e1a9442046f3833616741908c9f022e1a963d981890c4d1a8e1bc93808d1b2d147cf8a128a1f2afc54d8db327861992283ca0911c228ea274c59b1b2509663dd827883ab4e140ea888f158e2ad45458c3f153507563468a70829755e453140a3909e322a023d4a92c1100be412814b0b2a143c12c84491b9a0c7402a804701464b4c286802f0c3e133cb1f8484805f208422480550c022bbc274934903aa1fb401741d580aa58fc09840a38296143c41282590892373402a8047014613a40ea963f08110756287814b0b2a11249a4831d10420752274c8210fd658fc9e941d585be360c3f840a3889237342ca8d13063a06640d286f32a224e0c8be80a32842)) (q (ReplayFast.packedGroup 6 0x36ec0f781c101ea033c2b78b2d19962abc015864301863e341198981889657a24bacab30dc202445c193ab05e60c8c2ba8a2b13ea1b845088c55173e29fc5f893e3261125b640a8a4292a32acc56f894f89363d624a6c2a919f924c63b686bf28dd248e1d9869d8606387a012d0010e261a740124917972221da488c75310ed240606780f4915700ac32180c30e1e1fc4af4870d18f213d42b74885805620f240ec7cf103a0cec40186a490a729bc4018a228d2f0aac59c44bd90421a5c25e48418c921e2438b48339426200c501481f953e29ac5078b67154520765228803143d1f7e4f786cb036d1d8653e86c715411ad602e90b104962d6a334c68120ce1a0a2b3c6c51415120e4688a2e88ef194438a443f90961db4408808b10fd01de0788076886f191432380c0873f25343b9895085df45ec5cc407780ee2b2a176d3270192171a137c7290e4e20d2127cf5d1436593c526410b80122f241378566815357f42b6406983b23cfa02bc7ff07b100ae02b881f103a201c02a8e5d0056042c6e18c6f15be380c3f1810b072600ac05484271b8603c46378069100e0a6ca5d8853140628cc35a888481532074015810b18de370c7018adf103e015c72e805500d2201c3f480a91c760e44437871904a62b946a5921c841f0c8c0d2824e81532074015810b18de370c701839301e22b7c40f805700d2201c438886d23562f8c1aa871901a60ecc44485ed296a22841fa93570152475c344949c8217207c02b8e5d00d2083c1cf8477087e042c02182ef120210dc24186c705da173c4888a9c890729f451c8a7e886f26d451442ed900e207440f806900ae083c1cf84770216010c177843f1202167c24181ef0cd227cc4f782ed086e26e437588330ece205a334c81f00ae397402a80bb1a0e350453e4483920249944d484828b3f397402a89a1153a29f451489f30b9e351a241cbdf1cf1042e1cf806908ee07bc107805724ca00ac40f8e5d00aa207440387e50b32167c076832319b60694ad18e83036e1acc908876d053638d40858483101a189c66688ab20c20a5407192ff07e24cd4262833918b61c5455c410b8056167cad181a506461664107881f0fd223a489996311cfa042c1f882d106a5167e21f80690056015c40f881d2442167c0be8999122d167e2cc86f10a2624b4498859f136e13cc1f38626887f11dc1cf820f0056207c034881d100e2a34513843f05360bdcb1183232b463a0ca5b4477941a015c508820f0056015c40f881d08ee280c5078a1d1712341c4f283232b463a0c4d68b4e88ef207c5078a0b0bde25fc1cfc20f00ae00ac40f881d145e0a0e5568a9315420e7c68389f919b60c8c563805508ee15dc5418f87125a0a0a23bca9315420e7c68389f919b60c8c1cf8ac715262ab472e8055198614ec057840d226611dc02191e9192e0a0e5a7953b04ff345455b420f8056207c02b8e5d103a03ac334804305de083c13f95290aa109fe13f802b01d6010c177866900ae207c034881d12822a745508a7d13e62aa450785cf0b0a0c0c01d86c703de0a0cb338e250ec10a0e3638282841f00ac075804305de19a402b881f1cba01a440e94b50cfe268453e89f3141e1614363881f00ae2074a5a804305de00ac18f80690fd22a7453e89f3141e0c0c01d81ef198632e41074761903e015c72e8f8d1b4a2a7a141c069047707bc01d8303041e0844739823b004d09fe01580eb00860bbc3348057103e3974034881d100e5a8c4ce8761296a19fc0f789a512822a7453e8aa513e61db42c283030076330c4e382110fbe1a4c05c828304fe25b23b0c81d103e015c01580eb00860bbc3349265100e1e84a9487608f432a84552914115511d8640e881f00ae00ac075804305de39742a842ef85de00aa334c02b01d610fe40e8a930056207c02b8e5d00d2010c12482ef8b3a10fa075c31f125a115a015c81f00ae397402a8069005603ac1778a690cd22a6c1ec8761144d19a602b82ef151e21340348a69103e22841c990f285df03ac02b806905de29b43348a2b29da2842334c05714da209433487a9112a03ac3b6880708e606fc727466980ae29b4075802b103e397402a8069156a0f643b08a2a85df03ac015805700d2207c40e884d05de0eb43d08f2514d6210433482b290830eb472e805508e6126c4a742ef909a207c40e880705de29ac2f7884107263fc44444841903e0bbc53585ef0056015c40e8a790cd32cfc3348a231a0e27b44b28f332ce119a63b0802a85df00ac17786690ec310a422b466985de03ac015881f103a19a44b289228cd3213440389ab1e662ef2232c89f10690bbe40f80571cba01a41c982ef154a06dc2f790ea85df213407588071ca103ae015881d152629c471b82ef13f2259440e881f1542015c5568a9305de27e407580de85df207c02b881d296a2a8487680688057207c02b8069103a00ac1778aa1296a2a4c87689f885df00ac40f8069100e19a40f7846514fa299c4f783ad05dd19a640f806900ae39741248a0f14222794a948c0e88cb207c03480571cba00ac12480550d8e119454e89f314d60eb43798aa507262aa42e786691a722a7a334c81f00ae2a741c9806914d60eb4426881d100e1bac9dc8767102e599a232c6c7087627b44fa83ad08ca20bc0db888f1aed09264f88a8d087629ea11fcabb0726) (q (ReplayFast.packedGroup 6 0xab4554802b007e03d445585751cce237456848ab855a00fc3d48ac7274e399229cca9b11561ea45458ac7055a14e433f953691570ab455487a9151600ac3708a4f143a2dfc66d8a9b146e2464500968516052096a43813a8a730ab455487a9151600ac54d803f0aee1b845bf8cdb143a20ec51b8a0105e62c0c52742ad8056385c4b0803f158e51042c7802b0a722f1415645398f52032c5008a8b143a00ec54d8585146e0c3c05d890100561ea454d858f019600fc07a851b043e2b1c4a580550ade2cb445585388ff735c401f47a98dde00ac49d45b584da4212294c62d1b6d139649a8abe88cb2b8c20d43fb8c8a0fec33d42ab85562472225c74f16210e6e0058e3c82f34a9c85a8b9502f20fb2163c0b5017a1192149c44b1cbd089e4498a6682a304440a894d882a719444af40f581ea054c8c485b51561054e0a980d3142203d4555882505261ea455a822714da0b1c8d98a2a858f0a4c5588103005635fc0a9910a844f209414987a91562089c07a8aab00562a3c1638a2b22122f1418f810301d639742ba8aad14fe18b468542c782a6034c41282930f522ad41b184e48527089c07a8aab00561e5c4b68293112a14a45368c2d155e18bc1639109178a0c7c2ba8599151e39746858a7e858f089c6168999155d0a4e149822701ea2aac395871b156a30b455742938f2e054c0158055186a0a4c6bf89f48527054c3cb8055186a0e6c163829287371e5c1138a1101ea2aac213845714da30b45b38aae858f03b4163429385262a72163c1530f2e30d40698a11221229b45218f07050e525c7a780f124ae2ad2149c0f515562a3c53f822702a6034c4a2891f156a30b49da422782a6034c07a8aab00562514149839b156a089c6bf8b7f221227d43598a8f01d62a7453f82c7156214a4395891e858f03d455582930056089c547839b01d629fc8848a9d1afe27d4508810312722ab2113ca2b07362ad44748ab102a6034c14e8a1101ea2aac0e687fb05260d545b682c705e60c3c057892d044e27d2474c15301a603d46158aaa87370a4c50880f5155620943d4838f1b8626a2149c35502a6034c508882514da290c14987a9112a43ea149ca1114da290c17e815301a60a8c9cb8355156a0e6c4478d3f1562040c70f8aac82a70a4c1aa8153145626b455a84e5942203d45558a43039a1fec14d82f705810a4e0a98a2b135a2ad450880f515560a4c52189a509ca1c6465f8aad0dca336ca5944e5935a2ad40a98a2b134a268427288e9077e08bc5fa44e5935a2ad40a98a2b134a0a4c4d0944f0efe0f040ce8aad07de09ec27248e99342054c14989ad156a28ac4d2802b073209ec2728aad0dca19244c08c9889cb054c5158a1114860bdc14985b501ea358455543998f8e142c28884e500110a4e4d68ab501ea2aac4a7815314562ac44bd8a6d05260e941cc815301ea53521ccc1a523950a4e4d68ab502a628ac50880f515562ac42948a4305ee0a6c22f8aad129e00ac149858f1fe60dbe1788b9c852726b455a8153145603d45558ab11486253c4bd8a6d08be2ab454e8df113ea336c0d283230dd20fb402183c111d1054e4d080f5155626b455a894f1422251445c8a6d111e054c179832114864e6c40a8a8f05262c6c54e83991562333c69f836f06e215146cf89c11bd90a4e0a98a43102a03d44d088b927360c8417989ad156a29b44478aab14220d541c0838322f634fc558810307323acc2888aad0b1e05fc5d68049098a1d9c149822f0e250e6654e8a43142203d45558103085226ec55642db87060e648b4415381ea2684154802b02a63bb478a8e931b45054e07a89a11172054c1c189ad156a2844555802b05b626d44fa9181227e16ec3248aad08be290c5588429107a29fc2c7896f153926d60158d7e82a70aa416f82dd1a2e508c63f946b02a62ea409c80c091730aa4015831f06f23b9caeb88b8934326b407a93e9136a28ac4d08a6d01d64ed24d0c9b5145603d45558aaf135a4fa455a8a11111e26845568103156203c472949b5935a03d45578ab514222aac4da8ab11e3616d650880f515561b4c35d8a7f0b6a2ab24dac0f51556408450849ad942203d455588250f5211cc24d89a99bce28aa4a7cadf129e49924d2ca6d01ea2aac3fd8a11189e290a4d0ca1101ea2aac3b98bad148526763b788be9333284407a8c94930303d43728c1729a925d68b28a7e92a30ee483c46f3880226022cbc815228d03d641280f514da290c40a83ad0de62ab42cb87a912a239422cbc6f3155a165c4fa8a4301ea25d45588a1113322a744b7842914fd266601589751c2e2ac24bac0f514da2ad444792650de62ab47818a428de7165c4fa8a4301ea29b401586410dc2258454e8c5514fe39743798ab5012a41c461246f3948603d453686e1075a205441287a91a864e622cbc0f50de6165c55646f380563ff453f8a1101ea29b452183ad102a1b1c0f79147145630646ab86eb0de62ac2472cf8901a5165e5c1859711c903d601589751562315c41280f492eb20943cb817d01eb03d44ba8aac81eb29fc559823301ea44244fa8e5d153a10ec521423380562d8207aca7f142227d407a8a9d12de290a07acab300aa25b407a8a11173e290c3758ab1186a500c84c852881eb2acc10f8a7f151e27d42c2802b142200ec515830f17e21b1c342858f1486) (ReplayFast.packedGroup 6 0xa6403980d10b1e087c41e8c7b05e631bc522810907660bac0678b930ad90dbe5c9846e825300ac37083d481a3007413180d3026a0a646378055003a098c039812901ea370c1538f69145a27dc11f8a8112922a7c1fa8ab915220a7405d8a13061e3f4406882c51f9e11d431d88d50e3e1052039c12900562f148848e5d06de0c7c0158bc50726110c30c81a3174201ca1b7c575054e29144fb8a9f07ea2c9a14cc12901ea370c0698393005619541b78bc516fe442418f838f0d66397425f829905462b9451f8a3d2d2e346a25fc6b30aea195425f8a7d1fd6342c54644bf9c9615d402a80d3109e0a9c2f78f711c210dbe1b78459944e370c54a8393152e4084506443d902a28fa1b7c0551b860a9c1c9836f13f627f440287df21190dbe1c98dc306de2a1c51281c983922a121b7c12901ea146c02a83931b86105c2c2907d0caa0d169578a30826b034c15389ed068a04d401c8ce714de49545348355144602ec14e830b2ae90d1615389ed14ce0e4c07a834524ae0dbc537898714d2161451d89a70dc22e7c8728a6a882b173420a84fd092612fa1b7d257087a29ca1a2c2a7072629d4533834514e611641b790df14dd11d614e91c688b30a9c4f6835514d2034c511829d20be282221ec39314ea299c1b7c6cb0e3618bc6f28a68868b288c4f68c2d1c7201544f1898714d24bcc53742a7872600ac2ce8d7f01be20f41798323068a0a9c21e836f10a6282451181cd204229cc616849b1dc110f6015859d107a0c8c6bf83930bbe00e41008ce710da38e458481a10c4618a42fe851486df0e4c06f8895068a0a9c01591790b3a20f419180cb1c96514c3598d7f01ea0dbc24d930701e21c6495f8d031ecd0dbe07a88951c96034c792836f105e28a21b7c8031d990d16015859d107a0c8c1c980cb1c96037c6bf8e87026a2e0c78580d31dc61d244d388951f1205c4505893114290a9e015859d107a0c8c1c980cb1c96037c6bf8a1314de28b444a88e50936080455c83f519ed098e00e8393005631542cc8839107a1bbc1538d7f0646037c13186a51489098e1c9803f0e9220741a282631476438c5384263a7820e4c44a817101a6126c9838cf504c50d169e0803f129e28245028a15112a5762153c0e90039082e38c930681d300ac2cc88390dde31541c980e9178a370c131820b074a21ac06983b32d2e287c5228cbf1409082e1c98c550b3200ac41c86ef01d22f146e182630d6611d41c98c550b3200fc4a7802b10721bbc41e82f301d22f146e1826301e21acc1538a1714922ae451881ef039a32fc9b6879f04150a9e2cc802b01d22f146e182a70056166441c86ef1426280c419839318aa00fc4a793c11c06548476442a7872631542cc802b10721bbc5e28dc304c60a9ca018a44854f16640158bc513a20e4c62a8599005620e43778bc51b86500c131cab7142a259c56140e998aa00ac2cc883d10721bbc1c9832508e6495c06980f1134e03a455b8a1515862d9c56040e9934e4f04ae393c12901007600e80e903ab00ac62b40e99536075400e87fb01ea146c4a5805501d22afc22b8a37149e205414d82631a7a2b1a131cff30039075600e80e9157e075401f86e904c63ccc9d58cdb2272458a131c1d504022aa4409801d00aa115ca3341d595a203a455f8a1d22be07542948a4e83ab007454d81d5140203a455494df0af619fc409854f085a488401586e90b324704b4e80130f99075613181d515a203a455f82a705ff357456342a79a520072131c01d03aa0c8c50e843d158e07bc52741d58cfe3ccc53c894b1822293a0c9c12f0699035616b8263117d007600e859d003a15d45278a010b1e2aa406a84591402293c50e8303003a163c55480d504020d1200eca1d03aa293c0748a8b12962afc01586d303260ad414d82f7039a0a9c100801d14f20acc27282ff1e6630441b7867e85ff00ac3728c7d03ce0bfa272c0550a1d0bfe17b949e803b293c00e819305ee0c8c0218a8b153603a459d8abe854f064c00e80d3054e29e41918884854f03a427241938056064c00e41d5803a03a454d93c3157e00ac5638a1d24da064e60d8a36803b293c0748a9b27862a2c02a8abf140216144128a7905660bfc2d48ac7007e03d428d81d5054e287401d8ea71242064c843801c83ab03a454d93c31516161446e803f01ea146c55f8ac70d7218b417f805512ba22ac6d280b90b9a304c34e81f103a9237654d80bb115516a65278a01104a29e417f82b315162a6c07493c31296015455f895d11ba28dc0818ad11e66267c50e915f050e23a407a890114ca16a44178aa88b5316a458d49018b0a00ec17f8193102a247449682d7120124b62f88d8c923b1dc49b649018a3622fc459872d1bca228c059932491d3280452780e90206267c53c82010042317c06948dd949e280454d80e9157e42e450e48ab9536015401f8b7901e920960748abf153600ac50e90b9178a28da29cc971106914a65638bed0a5111668de80f4855b03c46e740e981d22804412820101a60ab45548539174d03a641282010a721164799805511560ab471380e8904b209429c84591e660ab45da48258a72116479987a915160ab45548a9b0aee22ac40994f1040203d433f88251f1d1166455921702061ea454582ad15522a6c2bb86410dc200ac74f8459081a557a455cac70a72)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x754091885712961ff4084804124fe034c10080f5068a173c2c782f1173e1bd41a383ff098101064f38123144a28cc516872b1256311c42b894b1bda173c07a820101a6256c48f918c804f075401183cb024601040e2832d01ea173c28d879710ae252c3fe94d717b2090401381e1125628b451289e70e6a1614934837683c31ff426086fd0212273c0f08d4b29b907864a4951f0e7212ec29d4027808203d4a6b8bd904821c6442b894b03aa173c3fe84c1024618ac0f0914b0c5a18e44a48a81004e27da0f0c02b16ea1b943bf858f1931071607a85cf0a36048c3fe80d3192203365168a251a72279a020c12303aa00ac01f820116ea1b9465e80d30b1e0bcc020810d18f606ac82189e7205e28a204ac02b0dca2dd42c78041197a1a9c3548c99215e0254009840103f201ec84d8dbd019a185c2e240958b1e157422992e1179a13e41f083e723061892020c6490efe31f47dc8efb200247cc27f40238056010401184b70b1e025407a8f7f007d008e02087970046075442b894b0ffa485c01f93c104b619bc07a85cf038a219a020c1d50046215c4d5894b0082080406981e1102a49fa0f0ca450e564d72020c85712961ff4258402383aa28b442b804113561cac3fe88790402008c0694041943e20543b18a23024628940ea8a2d03c21ff401582830ece01042ce9217007e28bcb1e8a032d3203d42aa85cf13060bc406994e5208a10b4237856f245257f4aa0822f0c9e2f9a141ca1f102a1d8c42b894b110107860f0812310ae252c14180cb04e2196a141c1e103aa04340918857242e00fc70196b31316379433741e183aa048c0159311012a03d401f820101a60c1c192830b1075075609181b702460a0c178858f0056215c4a581d501ea399c06581e106ce4a0c2f6856d019e11bc21685f10be65a8c9e085cf0a361ff41448b310b9e1ff45ec8def23ce090417c89cf0536148c45f88b3108e09bc3988ac886cf00ac2c78e670c86030c2dd86f30a4d0a0e0ea80f50a36048c01581290506399c2ba859d06ce0dbe2f7855086cf0a0c0158e670b3a048c0948a291482283c55089f3053607bc3b0956b1a5a53f2141c12303aa04a41b381d5024604a4141436781ea173c0918857129600ac49f8b6114822a8472588570b3e1e82141c28301be39e2141c0f50906234442b828313610a9e53588d114e1075609181b7007d04a63208128836f19043708b9f0251048e3d48122812b168c0db8a231452279c04a8a1e836f06dc87089ec836f173c5ff8d0714d5048e0158c57024505c6378851312ca47bc910890c824705c4069885708ae06dc3fd80f506ce0a741b18123111a264406f905f13f906de42b845702e2034c3fe836703aa22344c89167036d075668780d282e3215c10082a703aa115c0b883670ebe0d121b3cc5524210d1607a8b4f283625520b8c34510ae0a9c0ea820101ea336c06f86e9111a33b44688170868b215c0ea937308ae080407a85cf12960d1451991bb14e90d163fe85cf08550a9e5dd82a684eb07f40ff885504ea3082153c857054e080407a85cf12961ff41b3810d18aa484466a90d306890d9e62a8857054e484410087fd19aa4f041a28b47111a0a6c42b82a7040203d42e7851b12961ff4015845f0eda1f749b683a51fb635a41aa8e7128421f8c31585bb0882149a1a2c0df13fa2aec85c8a18854f2eec22b42998c86523c1188f2f0e2209d40ff4289803e006c2a1427fa8d616ba131c4b906a108fe70f8a08826b00fc3208134838b0db41b98a3b14120a6c17b81cd051105c63fe827e82b32c1c1bc82a928d6540209ac20100160e6ca3283c481a30d9c46640a3a30201740ac407393e227dc316949c80730074131807301a205c401c80a3026902b699386490bfa17fc2dc80ac826b0a9c1e580408147495c1c980f101a6028c5248a0516ce2914a40802b1c9607149e040a3a4ae0e4c0788895014500e60b8807301a2034c00e839300561f44519925700722b2407a8a97026a2df42c7883d05e6292c50c852f047e1b847364135872600e407a80f10fa20ea4427813482e303440698073003a098c1c9829902e20d5c14e8d2682e3034c15a82a70726225402a8171068a520c078948110263dac6b289f2868b1b846a7417180aa22540698357053a0ad41c9802b16fa1b840b894eb1022569214cc07301a20074131829901a50c2e02a82b502123b3214cc29d056a0f2c153830b08f107269988a0a826b48b455240d1803a3a1c24d847300e6098c1c98135039203441a241c98726126c7438473276e2a5a09ac39301e20f2c5438a8515022e8c9818a0a81a300741318e8701a24c1c38c849b072603c403982a7026a08fc44a8d03142504d698387190936015420b81351e3227ea09acb231bca18bc50b40d18726311a039c01d04c601cc983871909363a1c2398393026a034414d8344826b292c5248a45147a15ac51f40d1902a080407a849b1d0e11cc14c80d11462265c51640d188e63a1c24d8299102a080407a839301a204d40e48a86826b0a9c1b740d19d0e0a9c09a80d1153d0dbe4cb89fb1646285a14cca9108b229a209aca6f13ee598c8d540d1902a0e4c24d80f115be3a1c23982a700562df42c7821f0dea20f45b4832510d647b41d283bf25ea0dba039c01d04c60a9c1c9802b01a6213c09a8dc301e2) (ReplayFast.packedGroup 6 0x4914091802100b6031c07a820101a6192401980910166043431587fd0146197c20b8a87236a299a063c0330042016c324810d29ad024605980330246311a02dc03f01ea173c01980b30046048c42b894b0ffa2f64260805b06aa0c7cb178c471636078202dc0b30066048c42b940f022a161401f80f50a36008c01087ed0ffa2f641aa832705bd00ce01980210c82048c05996a30c8609c4011805b2212450a019c0210c8200fc07a80b30c8609c409d40218046008418f80c7012200fc07a88570056575c88480b326b2252c5ec94d706aa090401981db06ca068c03184b501e22a9455089410eda2c0444083a501a2056406940f180460084884831f018e024401f8e5d01ea048c01595d72a620dba063c02b0046008488495d7018e2a7c4fb80f10402034c50995e7148903c601191090056575c4aa40c78056008c01081232212575c05980c701ea39742e795310ffa535c3958d01150d031e01080b30046028c056c03f040200ac5e295d7063e02b401983650346184c0bc950126461d6a056c38b25a60e3491584a308fe1fc40568c8700f64ef462c40a3804600ac5bf86b32bae0c7c05981230ffa04341a481c115ee00ce17282dd01464a9a010c0b30046048c01580f1018e163c065823b01ea00fc1008bc10bf614940699511188e008422792a70496043406780b30046048c1a481c1119e0bcc7c08032849704343fe8a6f236a2aea11dc5cf0046048c05980c7019603c442b894b0ffa2f64260962f06aa2c6a0fed4d701e905be0b7931e818f03c4011812310ae252c0158e4b018e07f42ce8321107e1acc11d820101a63c94125826d148a24bc51e8a050e56096a136c857129608040698f250496392c0918d850e5638a453389371412096e20b8ded1762427c2ec85d711fa198c2fb81cb0f45092e5358a41141e0d7487a409381260baa11dc0f50b9e215c4a58ded051107f60638e4b01e2215c4a581fd01ea173c23084670bde1e9444141fd8402034c06380f103fa29147148a3a83fb031c0fe89ed01e229bc0918a670d961cac53589370402247c06941fd8402034c1518f25018e366444d8e80818f02cc06f80c680b7048c059803f2d4603d402d80df01960b9c52388d1148103c6011802b1afe03c435986e100b507b64f6858514cd016e01f80f5024602cc02d8a0913da299c51d8a71126e3fc411d405b824602cc011803f01ea07849e0805b1432292c56181ef263a078c9bb405ba78200fc07a8857004602cc4a587fd00b613ec0f1c0c30531078628d953103c60a9c1b78aa1137a2902078c02b0046048c80388391076163c17981e1184a11ac16680f10eb603d2078ce4b0046048c80388570166252c015846d0ece03c46d781f904e609b472b80d31e4a20bc5358e8b1481078672580b310ae252c01f81e320da07b423640b38046215c4a5802b020600fc07a80b31cce37cc375858f26b211b43b3881718ce17bcb3394b4816700ac0118d7f0206048c14187eb03c2163c0fe80b301ca01f4301882b08dd07f63f5932c8167008c08181e101660a0c3f6803f01ea00ac6bf812310ae07f4125807b24e24bdc171424b8b1e05ec285825a83fb163c0158d7f1e6e040c0fe883d16fa1fb401f82d51a2e077c1a8805d049633341e1817f0f66142c13c825b90560024293922483c300ac0f082f9107107860918023020600ac6bf803f01ea54c4a6b87190506173c05981e10c9e096c152807f0f060d1c3e184ad2a1902ce011802b178a15d4081803f01ea44249ac8b7f1afe02ca141c023020600fc07a802b1afe0a0c5bf8bc5221215d49ac80b285070a0c185825b8046040c2c78575007e03d42e7851b005635fc09187fd10ae535c38c82a5068e0d1412d434780c24e8a1a2c2a90a3645ec9f58d17292a0c9e05793da8617008c081803f01ea0c2c28882830a1600240b3802b10720be43fe8b8529ae008c0158d7f021a05ac792802302064f0442b894b0a8a393c069802302060c9c3bd825d142a29c46dc8a46864f043437e8797116e22b4489877d0046040c9e0803f01ea173c28d802b1afe048c42b894b0ffa2f641aa8b1b064e52ac8c78fc50c5a1614400430b8506008c08193c1005620e401f80f51afe048c0bd9531016702cca6b417ba0ca01f4301862702f61e3c2c042838046040c01f80f50b9e215c4a587fd00f60a0ca2784c08507008c081803f01ea00ac141831f178a0a3c1858f310f8d0c2e30e851123350a0e03d807f0046040c01f80f50b9e00ac6bf812310ae252c3fe82830b1e0c2ca1083450bda11bc748856c868b4f04011802b2c123932185c07b00fe004c07284550ade522c260428385060be6091802b004635fca988103007e03d4a6b802302064d64015803f1afe02ca152c02302064d64015803f1afe15d4059428987ea41ba059c0f50b9e146c091885712961ff45c2853f0a7625544028657082e1cdc05980b90fc628f415289848507008c081803f01ea173c0158123107215d40f094d70e321f0c132871084b7034c5d2847083c31ff4b59919f0abd07560b08628838b1c4490687c682130024285860121ad02de3fe82890392073402080bb061e150c65082bf1b3602dc1b98984808307343fe828913de20143698d2f0a862d9449487370e6a18cc163402793ee547c05d93da804700ac0118b61004e)) (q (ReplayFast.packedGroup 6 0xb6614c80f5156609b451587f905b2144c3df87bd14221a3491382e7aa862ad216cc0f515662ac47048e3e85330f5c07a8ab305322ac416c8aab05ce3ba455a42e790e2482c43742d985b231bc55a42d985322ac442b83df074a499407a8ab3112e202444185ed1b0e189a16ac0f515662ac444b81e183c228aa166c05b0e9a21da14cc29904d2062c08386090bda0e94a5380f5156620248ab8ab524ca4d0a14cca1107be0f6c07a8ab304da28ac31386250aea540c55a888b1b7d09b607a8ab304da222c14c42a795561adc556429984da09cc07a8ab3053225ca152c735108d0a66136827301ea2acc50886db0d8a29fc556802f01363752144c27312e50a0e0578d6684f303d455986d7142109b655a8dc3155e31bc5558279151e25d4547826d01ea2acc3648a430fea00bc48189f484f32ad46038ab084e703d45598a43060a2842138d09f116619aa136c0f51566160c2c38a7f005e27d212dc5cb09a9092e51580f5156609061888a10839303d45598a11217a27d40e48317062229b45158a8f1bfa1acc36b86db0d8a2ac453f80311559072607a81c9156508ee07a8ab303922a720fed157156907b606b843883c31fe460e8a1082d303d45598809065a3d641e593971b520d5c18683cd04ba0f3c0b4898d039306a454741bd8fee276c29883d882f305e450880f5156651545e78c1d0d8a2aac5588ef5155906ee6e691c282f303d45598317142105be0d48a2682b3470c7e541358efe1f12091c6c32729045651f80f1804200e206fc6492c1103463ae821c819b1d3482686df03b63be2063c05526422192061c85724c902de2c1874d0d9e2aaa059c041007102b654186db1429028e1489288812b124c2e685a680e7144c827805ba65e38ea020c02114d252e45494027875a165a011c81105ae2c0445940218ffa048c010888f00460254086802714ce29bc53985bd1411009e013809500422234091804100b601cc28c93b114fa31945148103016501ce02d80410b3a15d40138023012a0434010888d02461ff403980f50b9e028c056919f157627dc5228a9f020610ec55b40ad93de318c2c98a3c81471ff4512919f145901ce10080d3007e0b640398103150e2aec6238653159101ce50189e7143e31ec48c902e80b701042ce8027004602540868021111a048c3fe82b5195601cc8c6805b0b9e217c07a803f040232f406982f3014627dc86e8a4480b7009c020859d012a0ad4091805b00e7167404a87e11cba19d403940a3853a030c0e481cd20be201433340738a32272c632968913e5016e8c680b71a0e27da020c023012a043409188570ffa00ac5e2805b01ea0104701898b243a08cc056404182460084446809500562f14020405b82460084446809500562f1402d4027812a008444681230b1e4424013805b807e01065ba805a804f44242c78023012a0434010888f111a048c0138a25146628b40518b751326452a013c0f50b9e146c0919109004602540868021111a215c3fe807300b61b9466d802729ba072485c8040804f146c01340c38c5e27ec50b8b23150902b628d8027195a3794505407381ea44244c582332296146c03980bb27b6547c65f81c8812b008c010888d0056215c04a858f1cce20e45c1827115922c5c3598635149636dc4c840958042223c0918857005602549b98a67270a399c375859d13da02b43208103084a288a056c5770a3200fc53889bf01e90256011812310ae252c3fe802b012a00fc9e080f5254202b47338df30aea16740618a2915422a8c8868a4081874a841b740ad807e4a84010888d0246037cae79531015902560918094815b00844468123007e2c5c9ba8df901e9008e010888d024600ac011813501ea02b40618d7f018e54c40668df3150e2c5c76c95ce819b048c0158021018635fc06395310046223c05693c1026a03d442b8a67270a29c42f78d1e818f030c01180210056163c8848e6726e5030e0918023026a03d4010888d01861bac51980df06d227f2061c023015a030c091813501ea173c32187fd005620e433d85750b1e06ea056c1230046025637081b7004200ac08187988047008444681230ffa00ac0118095178a44242ba80c7020619245438abb015a105c0b740c7812a44240158bc51afe048c01f92a1018e2a044fb8ab718ca10ec52240c7807e03d404a9109254200ac0918bc50aea35fc059836f18c502ce01f80f50b9e44240158bc50aea1ff48cf4095805600846bf888f0246215c9b98a6714de07b40818417007e261c59f8e2280470084447888d0246016c011898b012a1674051823314ce29bc504967514e1028e0158f6d144502563fe81230042223402d8023007e03d42e7851b019a048c42b87fd0042223402d8023007e03d428d914b0b9e009c04a89ef14160c3c0e680a31829025620b80951bb62792051c29b29b9025620b803f01ea146c576405b93aa28ca011c023197900ce0de90da80470084446885700460c8c0198a3313fa2aec52590b9132100ce01183230c92048c01588570efe1b94353842d006603d45cf918d2a6237fa019c77f0c92080404a402380424dcc90b83248043048c01580230166008402d859d064220fc01980a30c921bd2051c02300b60c8401087ed021a07f401f80918c9a192c060904680b70084059803300b6192406380f50402) (q (ReplayFast.packedGroup 6 0x78c28b88a10156348453440ab8072008401582331be6109c1244041807200845498015040204545138041015605f4119852d05e20d9a055c039004200ac73386eb16fa315c2ce8e5d0491005601c802115222834100816b152605ec54b86cd0e56192405587890f16005406f80e3055222e45348c7f050e0b6a071c01500720084506820102f62a5c366872b129e126c08a8a2727ca0bdc4bd8ff514d20d5416c819d1eae0fbc14a8c5500c23334a2140df807200840b58a9301561e2c3c4801515222834100817b152e1b343958649129e045416880df17d2289c9f282f712f63fd4534835505b2422206fc201007200840b58a9302f608c40558767152e2234043942102762a32055c201007200840b58a9302f61924548849b010e045401580ab046208a411785b522021aa43c986e90476037c38780e302fe50842018a8d08a613cc30f85750b3a243a0bfc20102f60b4411780390042283454b86cd0e5619244a7811500562fa451393e505ee25ec7fa8a6906aa16ec3f8844d0686422400a40df80561274250801506024894301858f285102ae01c802115222834100816b152605ec54b86cd0c9204544a7849b00561c4438b96cd098e4bc49248b190dd2405c53d81e701560bdc4bd81cd14d2083c6ba89f0815700e401082010056289c15480df2846098c20380aa82f71924015877f0dca4adc353830b0d5105ae01c8021141a2a4408a82010936021c0158685296e0c340208a690852289c44783ad175a35fc4178767151a2c6c2c7816b07061cfc288817f0f8e05ec1328288861b00e4010849b296e2a445068115117205c4513823314f627c401d887a861716d49248716852f1924117895725e20a5a180c02b23fa116a153c4f709d6188214cc22906960d3c3f682b12a0e2c5420086728513134c262871284f3058c1d14273911e04ea136cead00c5098e131834a84bf034c53141fd9d124faa0dfc65119e1025ea32870e8127025c04941bd8542229a0bcc25f11dd05a602a8f4681eb25c46f040b7a84208c47aa408781ea2acc05b8a6d010e227454787f722d62842090c2291c75030e0908568810f290c55880f515662a3c3fb80b714da0c040438a2b01862ff406180f515662a3c3fb80b714da15e42c38583153a27d40bc8a7e818702dc53680f515662264136408781ea2acc05b8a6d112602dc5368ab102d229640fe80b714da03d45598301151e030c40481bf0af2160c54e8a7f075a06f45568087195106fe05b8a6d01ea2acc1808ae7151d030e06180f51566499405b8a6d112617b46088a428187290c06180b714da03d45598893037e28ac0b4915714b106fe07a8ab3016e29b444985ed037e3042061ca431562030c07a8ab3016e29b418080551c7d09b66038ab4840f144c37687c883eb0db40f0c597053607d2061c279156102de05b81e1156102de05b828905f22ad415385cb018609cc07a8ab304da28ac3fc888b040e0a64a2a42f98f5e1ec43a98bbf172217a40d183ef0c4a0b9e13b82d5831613dc00442a781ea2acc44580c305121c6407a8ab304da28ac3fc886285330a2405b80f51566068c0ce875d23860a9a144c0b704da28ac07a8ab3051229fc508831105322ad416a86c5155a2a3c8e1819d11160b9ca52882715cd0b9e07a8ab305322ad405b888b01861d9c4048bc285ab0a6455a80f5156609b4515954314210a661368a2b051229fc5088513053221dc406835506fe27d452c8fa3151d0a6607a8ab304da28ac1448a7f14220c4428980b71c762a3c1c882910f961acc5b785870af227d454e81a5294a0a641f742cd83160f2214cc277020d0a261368a2b01ea2acc5088a8f06222dea125c29b0755072628986ed0f8102de0f08ab10496284405b8ab501ea2acc44582890db61b1453f8aad0c8240240e48a9c851303d455980b705122ad2125caab142202dc55a826d145603d40f28ab28483222c5d940b783c22ac405b824105322aac3a692270dda1b7c53f824b172214443e3828f020e2a7455685ed01ea2acc72e8cd284971d3412582cc853302dc0f08ab104820a6416a824b0c2a1ef41f742d58532078455880b701ea2acc02d8877177e068c1f6862905e615d42488a108533078455880f5156609b45158b910bce14443a987c10f8e1acc1f28a110c520c44173424184822e442f385110ea618941f287c6848309041258bbf0f7a3a32125c511244e245c3df94e68483016c43b9613177d078607a8ab303c209b41254083845e08a43d68009093a129c041423b899a4b9205bc0f5156609b45158241074a09b451580f51566202405b8ab524ca222c11d82d51562142c28982d914fe290c70684e1075637542be898c847702dc55a80f5156609b451587f905322ac40328aad156203d4559888b12e61b547048a7f207a08ea14cc0f5156602dc55a8299171e1f2205bc29904da28ac07a8ab3016e0b5455887c70f92016c5df86b3034618a4173c57516dd0b5607a8ab303c3224413681e0816f0e9452182d515622a3c1368a2b01ea2acc3fc851314fe02dc2c18d25244d0b661df934485ab03d4559889105aa1dac4ca42d581ea2acc84c8ae915550a6614c83a501ea2acc40482d905ce2ac444882d5226a426216ac29905ce09b416a8ab485cf09b451580f51566144c3df87bd142229fc91386db05cd) (ReplayFast.packedGroup 6 0x18448a4227844e04a219bc84502d50cc63a38e00865718340af4329a46a05f2193d61b02a50c96653825e86474fcc0bd4321abe2034a18fc3f908090c567ae8190861b171404340c78b92021a010d5fd0041005600a80c6861700548134309802a37ea127c015049d0c0600a8f0c85ff0054334414b802a052a022c01500890bde00a8d6c85e30054a1642ed802a412a173c01523410b6e00a91b885ab005445d409b802a026a168c015247d0abe00a8fe8855b00545a042a3802a2d2214bc0152b790a5600a8fc2851300542b1427d802a4a3a13cc0151ded098e00a8eda8493005482c4233802a501210fc01524b5083e00a94be84030054b0141fb802a4f1a0f1c01524a1070e00a9252836f005483f4193802a0caa0c8c015143505fe00a895882fb005453b417b802a2b2a0b8c015065105ae00a8a4c82bf00545674153802a2b4a094c0151511045600a8aa6820700542d040f1802a2a62077c015146903ae00a89fe81d3005441140df802a1be2069c0151589032e00a8abc8167005437d40b1802a2b5a04bcae31d31020e00a957a806700cc3534041802a293477e8aa6807f302c00a94b080731434244400ba71e002c932402b8562064a014c71101061c3a010c0bf29b10036456891280174f24006813300420ac406482310ca2002c38b8e57037e481425482d9078d002e421800d2792008406482b1026604b4005802b005245fc2df80408057003400593c90266513c931803f0042032432882b1025a1f64015803900821c6438185c1202213dc443833103822c32020c651251607ec03180092cca3d0a01cc039007f00544218ad280730054292802b27920034099944f24c65014364884327e90086421800d0016004c010402b90862afa006c00d27920ac401583510b5e08a4993922b164100ae42180150082494401593c9007e0e048bd83830946054c01c404180564f241bd92b509462d5c01c403f94f228dc1aa802b27920ac43e782b3149e010404b815302c647349e486af0ca24f345db803f0b85025e9e482b10fae4c9c89594d8808300540af91d12cde0ce438886490ac500ae00a93c905621f6c3e7802b094612a4384870b06a60d4416c8ea105ce0d548bd8dfb007e170c0b182790cda0104a6c80af10860b0c51b4041a7921bdc421801503ce37ec3ed8a791826293a01fc0151bf649442928843101d00ae9e4802b0b921714993823108ee40142d7402ba7920ac40158481007348ac176402b845240dc1a8827704aa1c543f582d50b9100369e484ab0a562e542e3922b26c213dc32782292a0e09541a78f5704ee0032005d3c9025a16dc00580c90c9e00ac01c8f3b268100e600a93c900160324015864f0b6e04cc3e78ad3289e2b446058039001a09dcab484d32066430471f4039802a4f2400580c900562b4c099944f18162afc32785b7025a1f643e784f51982103426780631a92541a005c5b7279204cc09682af046219445ab8477289e134c802800b15a2018ca9a8abf04a61bdc0f38bc919620bfa015c133025a14ac255864f0052310cab4806309320022010c015279203240968ad309b23acc005940518164e4c9e480c9095600545698e7f2c35007642685aa802b010400e801501a600ac01c91092bae00847b589f1141a04542d282a31cee0cda00ec03f002a00e4010801d01be2a5a01fc039004210f200ec03f012e11740db8393003a0084020803f0dca336c51380150166034a01fc03f016203c4549858f008203c440880e90466032a074c039002a1e5c06fc88d1895032e078801501a600e4513802b152e399c059cd35152102c60788a93010e03c4546809700823b641199684812f025c0788a7a812f1ea462a80410056025c0b88040812f025c72380e8812f0074010954c81231fb404840418072008402080df14d1010600a80d3007200845348a0d0082289c059951d152e025c90b89f0812f00e4010801501a629a45068041144e547454b842914f60ea41ae8309079a09f41e7829d016624f4424819126fe3dac546854519e633ac2bf88b7038602c4077842f114d010601c8021141a00540698a6906ba0ea44da89f1062a010401c8021141a29a44da89f1062a005406983a902062a4c9e09626808334fc54b4015819600e43ff80210082045414d809726b2005456f82011cba4ebc3f140cb819600e40108a69007200841198a270072008442b8041012e04541008e5d152603ac12440e3835e40c2065c0cb01bf223c01c40cb807204541d6802100820054a6740ab8ec2283a04ec8191a95025e0208015022a00e45cf80210d662a5487c8a92808303c401c8115008229a41d6888f102a080404b86e5173e228447e4097822a010453483ad111e205400a82ad15290106020937f0082283400a8a95152e163c8848b832741010662a8115151a206c1008015152a01042398103003a2a5c45088b4808329ec5068015152a289c0948a910c5e1b4c8108cad152e0f8c1c9801c802b00ac10080150c8601043708297012e31545bf8b9f1965025e00a8039004229a404e81150402021c05580150082025c370864301be032c1ce84e716b220dc10f40df822a080404383ad0072223c010947081570eb401c888f004251fa04bc64300561dfc39d953918ae025a020c015022a00e40108201129e00ac54980411b62)))) (q (q (ReplayFast.packedGroup 6 0x2240b58719027e05040b680630072126405cc51102f6034c0c887cb0f820a3c8a9800909ee13d4948837f2d6204a201cc51101e206740d280eb244202e410d86ed084207243e58039051e13d4004416d827e03c428d80610522116c0b681a501d602e410d82ff8a26368210dc0f100aa0b5429f416daa4a4a246ce839900121ecc6f48624828304fc23880cd021a022438c86df0ac206740a080a300c505060668471021a1c64071808882370dd405e90ee81c71b7c2b083c1033a01ec7e48ca301c6107c94882b1218d03d6238810d02f605fc38c876706161b7c2b087c30f82059c148851112e2018c09f826e819b0924078817b10ae21440bf817d03c6033407a89d304dd03d63bb83c6819b092442b827d03c63b2a044c17b05fe054c39387290296097c9fb80f100aa05ac0bf82490766033412482ff02a60a8c0b680890296097c9fb816b02f6046c10d94c30dfe1c6436f856102ce05fc1d98335065e050442e80f504dd086e08d824902f6052c9fb80551c66034a0b1c1270619046e0788519022a105428b825f02d60ecc12482ff02a60a8c0b6808902964fdc0bd817f0e32058c1d3882101a61004229844d02360e84279813f04de086c4b444f384be476427943a18a22435c1d044f387660ff42b881910b22139634e80ea88030ecc1ff840500c60a440c88e1f0d3a0bcc9c880ea874f146408a84150a2e0e9c063844d07fe101403183fd052215cc2b48c410b22185cb36964b04390e9e28c8115082a145c0a5816b074e017c0d184050c46114c2c883fd1b590e9e12f83b3074e476407785730ada0b1c2c880d30743064449180ea82c703c428c81150a2e097c1d993f706aa3fdc20a825f076605ec063844d07fe058c96983fd074203bc12884010fca2d6c269c499032110062b985690b22033c6f180ea87fb100482b43a784be046c5fc42ff8112052c9fb80f100aa1c6417f82ed04922d7424442ff98de02220b6c08908e611c46378152823b18f400d40cd8a363f543f1863d0dfe047419a408984be05ac0bd871902fa0e9c06684e508e611c40af815309a6201c9e0816d0112190486f806104a20bfc1fe842289cb033418480ef02d6097c0be83a700aa05ec27282a30caa13a60a9817d02d6078c8c281f489cf071c6b144e584be05f406680ef06ae05ac02a819109ca2d7c06991cd209913960c8825f02fa0d5c0b589430195033606682a3180e11ca066c25f0e3203342728fc909d20642272c4712246054a066c71903b60334238816d02a503360c881d903b6097c9fb817b0e3213a432086df019a328c27292a709ce1f9c3e6831f224913a614b817c89cf05f417e81d903b605ac12f93f701e201540bd8641019a054c1ae84e509ce04a496e824903c6018c8358cd9019e536443385cf0255139e0bd93f704be076c06684e50e32328c36f845d17a113960a9871919461b7c0be82fd02d60e9c0bf841f05f6018c08a8e4b027e078c1378cd901b225c49b644d99f92120a269c2f1226910ee21d80d2899b437412f44cb874a0fbc1f581a502e10ff61fe8e06898f190436f860b0cf5131641087cc8963031c22684c525cd023615880090b62023425844bf87ae114a25dc24904fa373a21bc16b03220bcc181824f01d60de415495c305be10dc96e44b9a30a05ea21ec82f022910a621e8428896f36a412f44b585be0b74a35849e896719043718821042640f42248690896303241a944ad87aa3b02255cca3090512a613e8eca894f0a6c0b544998d661b7c24c44a5a6460aaa251ccf702bd10a62148062893f508c5cc80e289333e54069449380f6038c1c544278dce19621f2c42707ca0022244c86f10da10a45c8448592d21f8a241d18501a512062299369010d11fe3269504836f06dc0c8435b865e0cd41ad811f117d11e60a587e288ef06a45494475a056286436d8a8688e705ec0af871b019511c60bd871d02bd02263718641011111be37186410892372ca25446d97b2289a235cdfd144d0bf6570816b05fa06420accbc902b10246320809088cf0684202862080631b8c018423580ba08d2014c1bf00510256428809487bb1fa41ee446180ba310a22fc5a30c11116e2d185ea801f168c00744598b462ea209ec5a3027904e62d1813888af168c25644558b4612ca043c5c7010d114e2e08086889b170c04340c98192021a095c12b010d111e2528086887b179404344358b6e021a093c127010d04b60968086826704cc043442f8b7e021a215c49f010d10a62f18086884f181c04344258bfe021a20bc5fd010d10562fd8086880b178404344038bbe021a1ffc5dd010d0fd6254808687cb181404343e38956021a1ecc4a3010d0f5e993808687ab149404342fb8c962084009844f0f990126265804884970bec12540d5909a03521e4c3b912390f1e425890a80b3204402c43c590262c7a1dbc24926a50536005814c8047213401141ed81b207b211ac16304690eae32494108737092472743939abe03c21c8c81519750e3e1248f1c8043508401042c7904244c204ac51b0129006e00d82c687174e0463f437f89d212121b7c81108690b5e42682d686d32064624401f803e26121b3d34f02290a4e32782928217191c08543658c860eda1a7c81523510d2615486a2850b1f9c14243478dc61a6a1a2c785088d0d0e37192cc8673) (ReplayFast.packedGroup 6 0x15aea24882f0ac70194550455f940628bc5188c01143d15763b3839a8ab344d40bd455790421a5a1c5c0871f761132112c2250e5e0e2c22c45518aae1544535444798623fb443f41398026409409c807b1d560e2a1f5c44707d5155e42685ef076d15465518a410aa22a922aacb67032115461d691348a9b0bf4571817c8a8703c428d94d28a7f05ac124920704bd14c661994d086d314b429483690bda51ea297c039273914b629680d31c761d542f3852f0c821b7c611452f8a5e052c124840301e2146c02a884b0dfa0bb43f1452f9c761d54983452d902218d420180f10a36015442587e31c761d548ab8e3b04be0a7460280ee8a57455c12f45298252032c35c86fd007218d424c425590da21c412a8453089a2cf4b20452787ea114a292c03902f604a4065939d01e1148e321865118d9075603191a305be040c0ea448187fe06d496982910e82186c1f942e59eee1204172451587b21c52287c08708a606146e4402980522c1a27fc3790906255c16c8009026635ba27ec12d09f63cf406444fb87c6193c38744f99bc2097a27acfb704bd10d6114950705b210d49dd44f387ea0b620dfc591037e255ca1084aa89e3164425540a98b22041ca1083e7104202a2273d56922fe00241eb842508a510ae1fa846122fe10aa035c06b0bf1136695a802a89af1dc44ce44838c921e2424144d38bda114a25fc4bf0e1d132e3878221097f0f6403144ab820e2d2a24cc2d10cbd035e06c80d70089121647983f70aad02fe09685af02ca0f5c05f83e3010d120e1fa870e88e71904617443780c604b4226442b836a0f5c200c3f507d7105c22943e78b220e721e3c3d908a50e9e096808687431b0435e819086230ad4188831486ff352c0b54351880612fa1a0c30b2ce50cd6064844c8613144c37695cd22490bde61f812884d309a413b87c2854721b40f142798c061564310426b863e328a121cd0701d508d609d81148437018402e845a842304a416a8da4836b0ffc2028062823b3a5c07740f792fe04a207ac7bb0251022636f856080731c640b580890072092407b812f18de054c23880f5023a0de4108816d036a086a0b6c3ff080a23c40b6421b8422074c2b0821b0a2607243e5826b0012105c0d884f107ce114c6d583d68437064406981ef02f604a43638e2a8423134c0bd41b586f2069418e81b105b20fb208ec0f7011200e40978c6f02a611c40b5871901de0a6c127811d07fe101495a8063052205b436f80d3032207bc26590cc82db3b4c3e582d929cd04760b580ef007203dc044812f18de054c07a817b08e203c438c811d074a05b40da868901d507aea3290f083a704cc212819d089a0f5416d41b5834a06c40da8009084a065c3128511256906d64928129034a0a3ca928511118a2f5ca9685910d66034c9ca81148363142c20b862482db00e40b5811d07760ee41d280ef01ee02240978c6f02a611c40bd817f06aa0dd413788b309ae05b40d2913b0012065e0998425069a1fbc226416d82da00240ce817107d905b6147817107d5047607b812f007231bc0a9824f02d603bc07a817b049203c402a811d10ba373a08ec29b18de054c393872910961a2416180eb034a04746a5851905ee045420a8622823b18ec08e412f81ee00e404487190546100ca4d40f782f600e4425824901e201540b5871902fa03dc0778309053604bc15180cb05da100c391872510ee0d541b5829b02fe20d42738484825f05ac07b830902f6092404480f100aa19540978e8702a504be077829b02fa212c0bf87290e4e09e401389091faa005c05e81d281ef00e413e824901121c6407182a302a6078c23880f707fe101403181db1f920c2c76540f781ee1c64044803901c6054c23882a303c609f48bd816d025e09f4124817b0986107c0cb80c903b23f241858dce832f0aa41a98087061a1fac1eb8bb703b24f320b6d17b068204bc2618087061a1fac1eb8425082e07640da93ca825f12ac0bd40f78e32022401c80e302a611c415182a901ee04bc1a5838b06a22f94085812d0192018c2158511083e1352097c0f70e32022401c80e302a611c415182a9025e3f2465181af093e05060969491019104be0f1827d090605ea07bc719011200e4071815308e2078c151827d02f6076c26c40e388062faa01cc0890072054c0718e8708e5038e044803922ae054a066c243051a4faa05cd13b001100e60b5817b0e3204342388191019a126401c81a3033a158406981ef19961a54363842d0252144c3e5837f052218da01cc039019a0f2c0bd872702fe1ca442388d908e205ac04480f1021a09240c8826f09321c6407a80b90ac2059c0cb83c110ae214407181290282045417d8e4902da03ac16a8303007606c407b80ef019e401c097818c82db0f0403d90d70b221444311823508b5050628d85ef0aee222421983b91165038e066847102f605ac04480f10a36043439485cf032200e40bf84990e3202e42b081670d0a25f446f88b10e421c74428845d0a2610dc36e87cb04f6038c0758019294a08442f681eb1312169a071c5130f960a442b080ed24420d0c15880e307824ad40318125069902e60bd816b0322126406980b903de4ad489d8ccb0d2a1b1c094843703921e5427b9281294a15d42c680eb022a17bc2a64039819a11c40c880f10b9e05ec08688570a36)) (q (ReplayFast.packedGroup 6 0xbf40af87710ede0bc40be85bb1166235c12f83a9019601c40b5803d0f360f440a394a1032900f60af87710ede0bc40be85bb1166235c12f83a9105e100c26b8c310eda034c324876701e205fc001845d00aa013414381fb041604f409f8719007a37ac1e881490af60652026c16b04be0ea40bf804d0a923e02026c8bd0a3205143968359009a106432f85410cc618cc45180b503a1003e17881811522003c54f418185e208040c08a7484030bc41008aa5258e2ba2100c30105e23b746fe820084172c2425f8061105108062d18ae882430f6426a4085893601c6001808500e2048413b41df87aa2bea090c80905e208049fb81211fda0e6a090d3f70242077c3b5839a824320245308da92a32298440493f7088e17b49c180cf0faa0c5c66c8a4a80e3392c04282f100e205f403b84b680e3392c04282f100e20484364820194de3fbca56412180aa50e2042c08505e20c04156947702fa08ec0bd40fd80360b12042c20b0006048407e93c1016209e41788225010a2ae40efc8090401021602a81df14de021452241df901244d41c282a900aa38dc5b18aeb03822b7207ec38505524c1c72281df1f9a0b742cb80fd1b9a152c7fd93652841077e9838e45070a0aa424f8253092650542d5845903bd09e61058a7502be015413c80b1010a292a13cd30706022b24425812100060bc4722827915762b243178d8b02bd09e61c282a91f9a0b742cb80fd270617b41db427782fa05ec0af823b8aaa032a01bc329006e29c2038c2f100e1048672582f10242057c112c27d0ab10486178812114ea29bc0c0c32922e904e61c282a91c76100c7058225027203042cb412185e201c4180881f1bfa2a446138a0c807b23dc01e4071952e2a94007c3011bf90016154838517d604840fe400380e2003c002815f02fa3a1c12f819100065474077413d84be167c1aa8dc102d5011e4178598801f001413e82cf000a032c07882af02be05f403882f100aa003c9e080d30eda04f46d4825f196e011a09ec76d2555011e20183d50b560cf420a844d0a4e0f8c1c382290266002406482b1069609dcaa2400f800a032c078817d008e003c12f80ef06ae0a748d78190801f011c1678071050208ec2ba82d5027a21bc84b8397072a179c0c083c3001d06063008789093a1414757400f9042003a061c8210fde030a09ec2810e962c2471d8397018a06840b2804301660bec0888181027a566a11dc047059e001407882af00e20bc417a828104be03c402a814b02d60d4443a83550b7e155a007c23b0f16041c00484ab03360384a10800f031908ee41086490e22162411d9001254e1ac43f8948b033609e22abcb2f0c923eca1a8c51b232d0bd603882cf008e001438c825f10421924623815f02fa09240b580b303221534a4b8767205a1aa2140c40307aa16ac20a85a10aae11341f1812b1611011e0388649059e001406580f1055e311c0af817d05e201542ce804701de05ac14082d506a2255c059819105f602a414382b104620bd41aa81fc86a31c646978190850303bc28d884d049205ac127829b0fc60a6c31886330a3615041408b250035011e410864905520e14b048047284208c48d342cf800a09f40028129022a032c0af857f000a0454178882f000a015417880711c96045416781fb02be0454167825f0c9205f41a88397072a12fc3b3948086a301540af80f1188e0abc0658115059e16fc2cf871904be427c5d8816b0a9a197c319863101ae3e02167c82f0c92100c1a882cf084a105c93b84bf00120e24096822f17321c5c1f182b08b43100c2d583d91051167620a8350800b0bc40028a6914ce369c53a4005800a16dc17883ad23d50cf671d841507aa16ac22683d9025a018a167c78b0f1216f4122c425001100162db880900e20bc42d0800503bb5204440884d0b323562002c6430e8620243b3876d0e1e1c44a328005048a06bc71d8ea30b3a0cf478f944b059e077219ec1af1526512c167833d189516763a186430ece1c3ca32867b0d6616722e1c6430e8613ec25f83d70b8304ac2264351880619242de927706a116f63c58789001204cc18683d90e064aca2d0c5b705e216842de8da71501011eb04804728422f9411894248b7f213c6ac45bd9b4e2f3c50545b9919216e44c6403d8e5a00f2140c51b0832421a01ec03d05021eaa2ddc5f7199e16e66188d588b43168454844bf961212fa1a8c40306a20f641f192b100c60cd409685ae8b6f2a5c5438081062e28622d9c23100550d465ab83508b33190c3a1842b0806167c27383d925610036006877c80e301542cc817b150a2b2419180708b3f100c43a45998b3e0bc43b58599101205f401c81290b6606422ccc5990b3e1dac17885b70fa61dac6d3946c8b6f12dc0be459f950e057c54b858308ea167c0af45a1979e28322ccce870b4216622d5c415080616a61ea84528b433a1c62385a105e216a42d58a671d0a0c5c50545ab85e2369a2d4ca691d0a168e18b8a0c8b430bc454b8e8718b9167e17881688adf15bc071459d8f7205a22ccc0cb02f604a40af916501e1165e991946b20490cd61eb8334837b0a7c0de4593915218fa276c4ed08ad163e52d8b77140d11fe41095110ada113c23f95fc8b13193c250870e89fb13f4099944e8b0b14849514581944a16244f3457f97aa034a2b7c12d1741) (q (ReplayFast.packedGroup 6 0x55628d8eb4827342cc229403d8bd2000c6e181390079026604c8aba8293071c1604147a4de04a208fc2a9032612d207fcd190251026652588e1143102163bf8084801f003c534409583ce02164108fca809b1b9c22486aa808f0a4c004403d870a21ba013c8932b2e297451788c7169a0974ad4401d9016281a00bc6c5140d003e44988092d9651b2002c2d517f9000e0018249000a09f4007873d002e21b40238402802f05ac60380ef053603c402a80cb002e034c31691570b7e2d740b58c0701de0a6c0a38294802f301c077873d02fa1dfc32480850e22097c2df821506ae0cba007c005000605ec296835f000a05ec0b5817d0006015400780d3061600f412f801706d2045200bc25f109614b40b594a10a7e14a407585ed0a2645c2007c00501960bb40bd884b04fa03c40be824900060154342803d0296003c08a8b5d0099003e0a5825f109605ac0078c0701de093c1ab8ca9004e3f3c49a903b065e005c04c821911c6234a007c5190296097c425817f0bde14fc04a87750eee0d6c10b8701092e00742e8811f0a710016001800f000a051c0a48047980e1cf48ab8643170221b40238e3901fe38ea0a4c0030292301c1278155147629c4511829b22ae3c9411f4155800605246038893049e029a0a4c003000a1cf43bf86490e22011e4e18f0918590016023803d1e4a05240078047028e00f49fb824900aa00145348a7314a229c428d9580800b000c002854d0e9a011c01e93f71e4a224ca67808126da1d9c0e480fa800b011c01e8f25000a052651d8a49148e224c8c24005808e003c0a3803d27ee3c941248005049e052449b8a6914e629bc5288a2314e21dcc35b8bb911123d445a981f31f9e17c42f987a2829331ec12793f71e4a151c124805511260e4ca2a8c8d0242163c60883570be217cc161839b016a230a0a3c40307aa105412a4047807a3c940078249008e000a09bc5830d9d011e0238c07049e04dc8ac8a45147e287c9868a3c826f093c4108137112636245348a6f14464c3c5dc8a6703ce1b9c22487910d5a180c8be4137849e4fdc02a945517fa1acc2ba8c7b049e20845ce82e907361fac5cb404d9042301c20183d5082a16ac226813707fa0134a8841379c722442090d23914590136a398572801f000c026873d180e003c8ab8643170221b471c8e3b0806091c07fc25119361c547808456814f015474c40858c921dfc39e8957044238ec43b92b10a220712026c085009a000c007915727ee3c943a682491126070c5358a7105461dcc44485ef080502162a68003001e455c9fb874d010a15740e4408580aa01963dc8bfc809b000c00780478e9a1b7c3208d231945003e007889314de0ca4283400f801e000c01e8f25008e20bc1b38a9e808f100c2df851310e221b45df815b0c4a17b41c7403da2ae000a01bc133084a1132007c0550f7200141278bfd0f72089c1278249112629bc5d58a22800b301c001c00502be000c069876d04fa09240be800f05e20774002827d049200f2001c037001e000c02380a7009900160028037001e000c1788055010a029c07f8859049e20242df833b00ca54ca07fc00f000a0214178805506ca1acc072c54d28a9029e32187430b1a40f43718449104206b43c48e05073a04f421084571eed02160028037001e000c0268f2505e24fdc59b404d8b1a40f437184490c82208435684870f1a508407f807d0a9603943ac8ba11c7606841534005806e003c00180a70e86190c0428005009a1c3487f85990e8616340908ea31ce238ec2f494211d621fa414c41218c864ac41c4842110e6116435740e395d606e2053c54d01c6011ca8c82f100aa2bac5608e37014d038e023951905e22b2474d80a790962d32023c003006e163400786e3035a0e7421082b125621b8c22486411042069c0ae40378a9a392c178803702be045413e8047226a05ec417800f0e86000c17880550806167c038909703f501c628684210241011e13e800f05e2011c13e803d82be0bc42ac4037806e16fc1e18f25001e00f4321874300060bc402a839b071e1d9c2f6870f0e2201c42b586e31c0a3ae41fd910f00fe115a038c6430e861c4438784030b3e0f641fa8247212e018c2e18ef102b60554aa281af089a063470287e7014e11ec23e8466809b190c3a192770e2238ec77881371d4500de01e808500aa013401b8a74809b00f40078599010a392c1788055009a01c40d48562810b003c3218743000a000c37192851c0a108420e92b10562268c0fe407185e23a6ca24404d8b3221345468a3f0bde303201ec2f12c8a00f49fb82f107363c941788e4b009a47c43b58ede809b2a5489a8a96807b01341788e4b2a3201c402a8aeb007901c65608e371b9d013672582f10aa20bc4026884b279d0136001800f0dc61904026803d05e201c40428ca5244502163ce8a3e80e30bc419f876b20262a8c7968a48809b100c15483851f0a15bc0718baf0d3e2e643ab8bb717ca004c257830c807b0bc48f88a96801f003c01e82fd02f9003e01e815f02fa000c007807105e209f40b5808504be01347da80d2809b16fc124888104be05ac1248767205a013201ecae30079051642685f109be169a09fc17702f104f61ea84150ad101362248e2e807b0c041788e84801f392c042800f02fa057c12f9481001e04540428e4b02fa) (ReplayFast.packedGroup 6 0x52206dc0b5203e217caba409d92f2007c42d853a8097000c0a9817f053e0a8404e8413037a036c025873712f1036e20c8413114a006ca0540458016045428c93c101a618b480d83c501fa0a5428c817f05360a7c1508439008a154c209908301b503f6005943e813b146484180eb124a172c711404f809e20d447c889f0a0210442188462809b013454880191526429c00186b712e62a6a04cc12d1d6613f2026c04d00320264460800303be2afa026c09900320274026888b00064d6c00c8099013a3c4c0e8404d80063c4c54585830099027600c88c100064d6c00c809901fa050c04e81df862225ca04ec00300162b1c31681df03c6529420a8a4f0a3602720efc6b703a30c44a2a414380060264188801926b6050c4b986b7154215e4033414381320c440018019158e0c9c64e40fd8132006407e888b02861adc56c41439bee25ca07ec00301fa2802090c58d0a2651ec3148ce3020d03f6001858703a22b1a04cc0030032048451b824f12e500f64458b54803300f407880ef013200640e282d1049e05ac00180cb26b607140948191039a3ebc36980030c6218cc0a9829b03be0734697873501f9006601e80f101de032c04c81150a320064127816b0286000c0b580f1022a15dc0948153032207e4245832883f3000c0c8877f0c92144c3738153124a051c72d92b70f820a3c22d900502ae3bbc12f85af03f24a5435482d922dd050e001815305da0e4200cc03d022a03bc00c824f02d60a6c0c8800305a204a407885190196054c36982c9028618cc31881df07a6006a0efc7371a5d050e001812901961b4c078851902a64d6c6d28d4510c2077200cc003028600f407780cb01324d6c1278191000605ac08a80f102a605fc00c848b02f900660e6829b0dce11743bf80ed124a051c72d85cb203e09ec0e18977115e00641048fc11bfd070e00592d68287000c01e82ed01e203bc9ad800b022a1464725837e807b00f45138003028500f60018099038600f42c181df038a2a2c540888b220e282a0efc0030af20c9c54f888b220e283a01ec1c3062200f20e9c41507aa15b201ec03d0006077a01ec1c3062200f20e1c099038615e42c18a29144a07166e686e7084e470c14241c3800628dc4458a2d1392280a04cc09901e203bc075816b019642e40c840998006071404c81439536222c54891071419026600181c501322afc4fb888b028504de22983e30669026600180990386371c16a824f26b604dc445913c826f000c6e3935b026d070e001824f26b6074c55f81c313ed074e001800b038a093c04c882126b6074c08682010aea0b54224813d111632d2100c003049e074c0efd35b00cd074e001935b149e280414d82e10a2e146c20a8afb026f04dc54541c58006093c9ad8a37144e279c0e1c88b0b0e2ff20aec41503bd02661278099019603bc07880eb02d605740c841bb86fa070a0aec29b1209051e3bf86490dce144c72d92b71df60a3c03181b50346584c0d882448133000c127820f0132051c1208a9a828f093c1078147049e375a0a3c003149e2afc50094df05360b8204cc003049e083c6eb8a36811f04cc0e99037036900f60018abf09222872005c00b000709240018c6f007901ce2638c691945016e36d8d36809b0c445b7403d80b6013492b815d02f621441768055007a03c428d847880b701346038098809b000c6e1804d0132032c0778201032101360018dc3009a032c176817b007203c40778191000614b402d830f01d624940a3405b82f60644001852d0a56073414e8faf182a04a449280ea809b07140018225049e01345098a03141a0a6c28d930f1416144c17089e5034a24942cd808f28b617a471d805b177e0a449408795260a0fba026c225049e01345168ab9152201cc8ab8a5a835f0b64004819d07d901ce1d98c01156e01cc047868d22a22a02047c59b037501ce91089f71a6e1acc34685131be2249c54f404da2ae000c9af822504320694127884d009a297c1d984910aea0c8ca5280730bda4b22026cc7b000608640d2824f009a07340d78a5518022a4c24885750376010c7c0808f058906ee00181a5124a144c37380731c760be4814404d849e289c510855f076623845dc85830af2079c5128a290376013210cc22722ae0862113ca95045628c210ccc7b2442093c11381af0b4a27c460090bf04322a4c54685130dce249a113ca2713ce161c4704225940a29148ab8a4926be093c50f8a3f18f606ba10ccdf705aa124210bc851178d0806100815e8417082c0bd41af839a1b4431781af16dd082e06986350a850806810817a83fb43b407541f385da077624c80ca83a30c4c64e41c5800612243aa8bbf085231320e1c2d907dd067e7da825e82330c740cf80c5023106e660e8a0c834f11d4a2a41818c8610d41fa846082f3149c22681330011056e79b80c68133000c637809881632a5c2c18a86813301540ad8099016205e41278e3f1576292c5648ac3240228620bcc0990162000c0bc81811e9638fa04cc05502b60c0404c81a7049e38fc12783011576292c5648a19152e28cc31781cd053606be8908b86834f000c04d8181863a06942214099800631bc04c417994962b245618c01143102660ad80550132224489e8099112200f49228099112245d201ec003007a46aa0aec00308062f8a0adcdc30005))))) (q (q (q (ReplayFast.packedGroup 6 0xe5e1078bfc86271cec04c864303c610541ea844d018e10140da83e3099608a4158876706a60e9476582888247006409181f9142a2a4c445831303522a82189c1f9064e251c54141238032002c01583970626048c157888b01550c4e0058397055e0ce410783130747444c0e3431380320e5c1894339a94a06944928417084a06d419c80088737082481a8a0c8057190c39d809908560b6401586af289e0f5c01b83ff030306040da439780160064193833305aa0d8410c83959bea07d2199c415034a435c2c886230a22142c0da92b505b20cca005c00b05eb03bc12f829d072a034c17a816a872b0ecc0b542f59c3e0642005c00b05ea1ee4157839503f246740fa43958f720d86157806685eb002c00c85130dda0bd40f18361070f08240d481f086c356cc00c82af2c762ff42ba820f06520ea46188da9079a17b43b3827b08ce4be217ac019055e0d8411281f905ea06f414e830f047e18d413c430f8dda144c39d804d05fe06742128291061d0d8600c8313855e222c10ec51317fa083ca5289250bda10140da82510eba1d9c10e430f836a1892005c3610016078c144401d9016280a005c3612b66078c2a382af0016515400e8387158229c4acb830f0625002e1b095b303c61e5c15786fd28aa00741c38a71007e002a1c3c02723b90c4e01f831286c300641938361144e08945178a2511160e1a1b0c019064e0abc1c88019064e1054157888b17fa15d416a836106490c9e20a947b064e10143ae4393944a1b0c4b9439183f208241c7c1f507131b0c92e43878d8630e21c2c73b0c863efc7ba4327882a51ec17f82910369048e0fc81f503e20b04091823e86431b143618a0a815751545fe80ab064215f42b3404d8e760132125c24b064e25c445985f104a10dfe3b489a31f8d0dd6534880b141900ae04c86af0e221c3c26584fb045e0fd41be802a803b294400e8a5c86e7009c51e42cf8b960b3a09fd1851b2204fc66543699aea03aa136c22104d90d9e01c860e86cb25c445983b9048d009e6f08687069d002e005802686bf002c4a8435b80162f7a10dc00b0a7d000e001821a86b3000c27443518006116a0a6c0030299092e005824a802b002c00a434d80160f2219fc00b1c290cf600584c08677002c695432f800624fa193c00b09c10c4e005898c80b3002c02c430f80162bd217ec00b199d0ace00182b285f3002c47542e780060b9a17ac00329bd0ba6005839a85c3002c5e942cf801635a2164c00b26d90b16001948c8587000c193429580160a52144c00305110b060019416857f000c9ad4233800608ca10fc003043d0af6001947c8577000ca9342b980164fea15bc00329e10abe001947883c7000c0f142ad8016274a0bac00b02e90a9600587328547002c5d842a1800642ba14fc00b20350a4e0058544850b002c1c742818016390a13cc00b0fc509de0018c7484bb002c5a6425580163042129c00312b90946005887e848f002c44042418016169a11fc003159908ee00588888457000c52741538006054a113c00314f108960018a368433000c500420980062a6a100c00315a107e60018ac683eb000c54541f180062aa20f2c00b065d077e00183a283a3000c3b241cf80062afa0e6c00b10d1071e0018a1c837b000c53241bb8e6e0a92079cceb01e62f6a0b9c099069a2e6416c83e507ea031a0a4c0030536293a026d44f0f821f0c285804c81fb000c5bb8a1c81bb120c63840db875a07d205ec68d21a102ee3bf801e816b0f8c38b402b8056002204ed549020d013e0d181ba809b0a3c004401f8a261b9c3e04019849e000c00c823300320c0400f403f8016156a00fc01f019600640af80f101de000c005815302fe273c026824902d60a6c0ba8951007d01360058fa917a6211a01fc00b117e135c26e8e8e803f000c00f801926b60c4401f8abb060238fa01fc01f003200fc77481e5143100fe0018233007d01161809454803f093c0018a2d146e00647748a328037006c4844019849e006200dc5351ad50066001801f009a006c06580f101de4d6c00c8537008900660018019009a032c06980ef26b6376c0c840459a3a064200fc003009a006406980cb26b6006c02580ef008a002c00180d3003e03c4299815316c60ae4434401f80060a7c15080f10a6e054c39b865d003e0dd415f404581de034c31693d5039a064200dc003009a032c00c80d301e203bc9ad804502520b4404e824f0006034c35c862d02a605fc3cb93c1009e147c28e801b16ca071c45380b5039e03f42eb88a4816b0dd4aba401b80061e5c0bf8153009e146428e851f02d6264c05d80bd0e6e1cd4423801b119607c466282e902e60372027c6b90c5a369408d865f0a82175c39b80b506de2d940e3804e813b1ae4316809d056e199204ec0f10fc2150435c82bd05763f82022c24f009a006406980cb01e20114025c6bb0321011600193c101a603bc065815326b6011406d804b03c6052404e8373039e0b020a4c0030236054a04ec00302a6027428d8415294a51ec07585cb0176328407ec51f003e14f2025c00301de054c025800302a603bc07e81438016273a07ec003001618b40a9817f00b203f4a708847117e05d40b540db894e03ba025c73706e6073c7fa40458006034c0a981150a3201140f1804b01b6046c4bc8737013b036c4bc809d10ba) (ReplayFast.packedGroup 6 0x3400382af004e03640fc8209071e03640ce851300ca0b0c0fc81c7224e08aa06cc88b00ce0d8c4b980d916861b0c5ec8a7a81b315d41b182cf2a95009e0ce82af037a222c0138a550a2658e4032c6030b1a189a006c2f5055e0194006839081a3258c11540a38d860dca04ac1e317b1019600c82af001a07e403281e3011b015ca2a406583f21bb402682bd00af1b140e3400d801a172c02b8a2f12e61b1450140579116324400b402b911603b42c3802a802f297400b8972806700cc029c1f903e216140fa40338f72019a006c03303c60034157805303f233a40fa4053801a0abc0338b43064225ca019c00d055e0e440068019055e222c033857505aa06944b986230d6617b4026825101f6160cb65402794ba29541c48a52801b00340b7803303c6003415d859b00321bb42898053004e06f2029c2af035500ce00680190dda0abc0268925006608945148d7b13cd00ce1078033053a019c0fc81f1041208fc31a81c2806706f44f58d7b14ad003600c8007055e002c00682251442289c5958a2280570a7453489f1075203ca00dc1bd14aa173c0a6400d8032002c0f1858d001a006c013c6ed0a2607e411382b706ae56a41e7827b031e18842f68d91047e1ceca2787c28037001c00c800b03c60034ad98973003617b46188bd914d1006e005858d0a2618840c781e31e4a0f3c5388027147500360de8a5d002e4342005c58d0a26413c30f81a3020e1d7414782fe800f0064005805701de001c04680a3006604540be80eb136605aa003c05701de006400582af000e172c173815304be0d8c00d80390399001e02b800701d6054c077825f06c60a741578c8501e1001e02b82af0032002c0778007001a059c0a9825f053a03b4078811b0056078c0be83a91ff230c40298da88057006432086df005601940cd842504be098c0b58511069e079c04a87af089a114c093818328ca323c03140958dbe04e4355400d84be057408a80f1001a172c68380eb01a20b9a006c0f102ba10940a980e701d651740be819d05b5001e02b80ef04be006400586df055e001c00685cb080a1d742b082e680a72f6c2718052801b002c8e1805700320034075816b21ba0d3c04a8114801b015c094800b00321b7c320802b022a019407885190aee05ac1a781e70f2210b485984d30a9d001e8e1815304be0d8c34286550f2e40f408a816b076643747c0834f01d6036406881e302fa0ba41ac8293000e0032073c51302a603442cd81e302fa0ea46188bdb0bda26ba02bc0190016015c05181e30066006404682ba819b04cc21286df0c8200dc18687e7080e4b74973807f8e7602ea032c6df0fce0f5c63981948067028c04686df0c8200cc03d8425026601940ca8037018e10140f54065833604cc212807d0dbe144c2cd834708ce1884158875d07fe06d40668135095e031c0eb83d680671b7c8e1806500fe00240738033080a06d43ae828d0f85039e3f385b107ad00ce8e186410dbe0024051808d01ce04b41d3803321661fa43558dd30b6a0d4a073c6df0c821d743e18269020a0a3413287e903be0d2a03fc08d0dbe190403f850b082e065407386b50369033612680cc832b19043f38cb281cf19042268453025a07aa032d1c30dbe1904289859b068e01943f392dd0d6a0dfc0da806308ce0e9c20b84ae80cb19041a28064814702340518159033a10941e08133011e063407382b082b31b7c8e1819503460562051c08d0dbe19040d28339032a08741ff80a3036908760998425006e098c18687e70f6e00ca0cac6df238602e40acc75d0f821f0c28888f0817310141be81b10171023636f8641104210541ea8c2f05f601940998037096210143bf873b0995019636f864102b2023202bc00b00ae01940b7ca29044a222c0b74065844a222c00c86df0c820abc0ae802b0b022ff202bc00b055e015c0f1821d00ca089c0f881bd056e0d5c6188da905fa0a74ad483cf09c6235c0ca8d7904310656076819506d60822032c21d0016015c0f18019055e019215dc2af072d019603286df0a2606aeb1d8bfd06520ea4ad48da904f61d9c8cc81aa843b002c00c86410dbe00ac0ae805703c60296157800480570f5441085910055015e10e801900ae07c410482bb014a07d215dc0d1043208ac15d8df081a3144ca528925084a10140da91c301a1087602b8019055e222c10e806480af015c0ae80f583ea0824052cb7b038d015e00c86410dbe0d841ea815d104215d416a802b890e00d40e9401b8dbe1da439d80a5221e3f22005c01b02a603bc06980f1005605f400581150a32015c0b5400b8036054c015817d03c603bc005801906260d9a015c01b01a603bc0058019005605ec185863503220f1408a80f503220f1408a833901d605ac14d8f9c878b00ac0bd832706df04a436382c19f2a05aa091c6c70c6a3e541b7813e8037006c5138225111648c400d82251116289c005801902460c4c91b87631d95048e5178019055e0c9c1c48a248037048c0f180190caa0abc00d8a7103f20ace06d8a4680370f14091801b0582078c15982c90455006e1578123078a0f340f1897317fa1b14504801b0ee63b2c1d68a048037006c52443cd83c629a4b658e751d950f1609181e30016006418983c5079311dc55043c58032002c091831303c60abc1c38375076f25cc0d486c5141d)) (q (ReplayFast.packedGroup 6 0x4008817b0466128a035c17f01da054a02dc05b0146000400880e702f6054c238823302be03bc2a3815d0252064436c806b069a33dc89a83bb01162322035c547065a05fc0a983cb01e233dc89a807300d5004600c805b01ce027c95a80110856037416c8181032d004604f92b50e8e423c0da81a3025a059405f8010813f0ffc321874507b210ac273405b81460abc077800102be08cc078805b022a1464069876d02fe06441d0816b053607bc1a6833f0c7233140f6869280e30ffc03840118b5e0284008809f17320172038c74500e103ce151827080b7028c078800102be034c10f823301de039c0c8805b025203cc19680a3079601ec091817a80f71054321801d00c211843a383e307ea0b6403d405b8002028c0af80d30742064407380f1043e08cc077858d00b603ce079816a80b70cb400080a302be054c1e5805b08e205ec21f9403027d016e00e805b09e6118202dc3d5003a0dec02d401d87aa10540da801d086d03ce0a9817f06b617c42f9835f01db01cc45f40e78146000411982af03f502961d282468147029405180010466039c5198a29062a1b5c23540e78622029605180010466106a051c24f01ce029405140e7800208cc000800d0032069406c82af034d03662c8864110420362051c0010466028c0008233001a00643208821055e06942c88bfd016203666e686e3207a112410681ad09664dec11c8421058a09dc15340a5800208cc15780a51c3206e2052cc1d13c9028e4fe8e19152d023660e81c6801b0004119824f001901ee1bd84351ce20cd2039c2a505c2050c423406b82ee23b447f806b0779003600682af01c5003600082af15860034519405d806e1004004405b80ba08a43a3939f053100761ea83c6801b0c4448d4001849e0002003c80b038d00162208eba800309240008007003a00040f1800d000e0014015c1e3070d001615780050b9e2ff42bc832e800b2a345c68a68800300340038001000a054c07780eb01e2483c08a4005857600ac445887d03e2082410c90ed04550006003800d02aa00143428019055e0dfc00080ef01e204540b5817b053617bc02d8577237a10cc82e82790c7a035c13083b90475016e0a9829b022a17bc2e782790c7618f402d823b05d6085c3bb80d680b718f431d81150bde0eec1dc805b092a090202dc0d7090a22da000c1550d0a0abc02d8253044a07c416182090456071c11f800116f607d2000c29b08ba24942e581c3203e18ec31e800111ea37fc0a283f680b70abc4458bfd1116069415785750f720cdc8d6904f0b96016c2bc89411452050c125826f1af9016e1578a8d02761d9c00f87191af900760a9801d01dd00ae015888b02920892015c88b03e2086485f822a801b0064002802b001a016c183807302d6054c0be80eb12a603c2039c019000a00ac0f1800d00b61b7c05280678a26163422492ec80b7180c03d86df038a16440cd80e10152010c0888ce102c2188a006c00d003100ce36f826b0f8900ae00c8005000e0034032802b006603c407582d5023a054a019c00700660012015c067005500ce00c800d00ca0abc0198225144a289c44580f880670064006860300ca067403d86df08e60abc01982d9011a263c1bf845502e206bc1aa837d256a1444948805b0eba096a02dc07303ea016c1044073911652f202dc21900b6071a033c74f0c06019403d86df104219041f385912466108c3d78c5320a61aa2019c019001a019415786df01ea19040338575064a0e746a9402b8c0601940ce88210b2201cc311400d8dbe11cc4108641001208e42d8909b063e3e62002c007000a054c077800d003b078c0be8bff01e1003600280d3001a001c00c801d022a17bc07880f702a603c42e7811501de090c08a852101a603bc15794a5034a00cc0c2802b07821bb439d86af1d7e1a0c210841d09b100ce37681150a42034c026802b82f618d4015816a803b001406980ef02a600340038019004e03c400e80eb05aa3a5a00ec0270252129c0b581911c3e1b1c7ca83a502f60234321873b22220422002c00503c60abc0198a2f003a288a036c6c513c9013e1048c8d043100ce00281e3000e00cc0fc8a9317fe29c2019c00503c60a241578007000a078c1ba89730d8a2ffc504402b853609e2002c00d000e00640028225145e00cc5148585144a00ac0274033844a28bc00c802707250016157800700da00cc036800d000e00141e0808d014608641ca81f881470b541b0408d8c0606742c880e121ae188c0c6851102ae0d42002c06d055e0e44036800d00320abc4458005034a0424147952517ae1acc868406d801a001c0368019004e0b0c0fc82af0745009e032802680db00640068007111601b403283c900570194015406d9116009c1e4804f804e00ae44583b70735009e376800b004e48840cc801b256a0f84a044027801616343768513091a239c222835100120a3c027401ba94a069489d8106801b0bd4006802703f2078c157808c801b009c0f180072b6611b400d802703c600340b3800700321954157802b03c601b41598a7080db028c4b9402b855e019cad9845d0056036403685470bde30c419440d9ab662f64549406d80ce0ed4580806d11f62f642c5401b804e078c00d8006804f00340138225145e222c5138e7b145201946578a2480cb06742898064804f) (q (ReplayFast.packedGroup 6 0x52600081a51266018c75080c51acd051636f81450a221e9a0a2c0010dbe36ac08e893323464c543f48fca8287000402480071e9600bc3dc812711161a340b440498002001c17988091e9600bc0218127111606942c88048827f208407080352bfa470c78740f5800e03d45714139844e0c5c0e3413584320c6c0e3412ba89e3acc3e340f581ea001c093c22b060a071a07ac001000e03d47a5802f015a02863dc80a0824700041478291021e06d405e965104c5043e20b824481eb000400382f310123d2c0178591034a222c0218049822e0384084828f07e60fc496983a500922312050c7f312d5019e063845302ae3cea01fc6ed1cd1001e01f80a103e2001c0fa857d038e1b6c2ed4007800200fc05081f100ce078c1198007058603d40188219017e303c11540f5807e02840e782c30922071a050c067007e08cc00380f5011b0714050407d8ece0b22033c055007e019c046820080cf00fc03381f5038e01548404067807e001c3738209035207c40e28066807f01f4119807d007e1fcc0d3410d8002068c1c685ac8203000441083d5082a12b41638101254e15cc1f1815a8203000441083d5058e164409e40b181621c74191407d8002001c01f807d0dbe401c445810101a1022636f86410cf65194044410180021b7c3209421058e1312044c6df0c8219ec08e8089084a0674086929100c5021636f811d0efe1da47e38f752002443c04284690d5503ee0f190d0817b000418e8dc5034a0a3c14881b107da00240c38425021e098c0628cc880fb222c01f80bc809b000495383e3009a0e34287403f807e03ec9b9841b0002049c00381230dc6190407d803f1042112481e878d09d601f427b8705254e512c6d581930b2a2c74080848c824f00fc07d93730836000400381230dc6190407d8821089240f4356878b26f6102482992611b9a064a091c03f060200fc07d937321a1046e25280008223000437192851a1219f201fc00101f6001c0f1803f01f6001c08d81c50e32078c6ea81e30fe60ca426d81108237000400380fb03c600fc00380fb0a261b9c0e2811a823b000432095cc82373c940f1880902360ca419b81111e9e09ec67f8eca8237078c6ea41119c262952086c1b5084a058a07dc88b01f502fe00086e70c82573496e8063080a02fa07dc001000e00bc01f40bf80021b9c32095cd25ba018c0d180a1017e06c48e18009051e081a071c6e72386158472d82a1051e0a44031800909a2140a05fc19d084a0b6a050c6e700cd00fe04d8dd4801f02c40074017a4be19ec26180be801f2d5454b400b805e0002003c055001e002c11381f903c6001a007c00f0fe6002c00b8a5d14e20d741028a92802f003c3f9800b03c600fc00b880b1656283201fd1d512e5003e00787f30016078c01f80e315850206549858713f100fe007826712e5003e005800f14e22a4c523803f22e62a8201fc00b001e29c452e835d15263c943f981e3082a4cfc1e7808117fa172c0c78a830aea2cd2007c00b03c600fc05083b7001d028601f80e90016078c05080f70ece0ba207bc0010e76190c27d870f254e1fc41eb81d91bb219f43769464807f002c79281e31012151c07b82e9230a0a4ca1e877b1c6200fa07bc00b1e4a078c05088090c861cec20a83d50a8e0ba414282930ece1dec27d87110e1e23241ec83f502ce002495e822301df06d42e0806281a31ee46ea40ab8002190c39d83088017002c0de81f901a2071a045c001034a0c742c88116809b00041f182e48017002c44587f30156000400587f3111600bc1cb400b8002222c3f989730116000407b89730d660284056802f244216340058513009a239c24780ef06a2107433c8161254e518207bc00112e6222c3f980f701173aa40178bfd01161af419540f98d1e286207bc97301420c9c056c321015903be376858d0a260bfc0e4848d051e1592076c001009a1cec969806303b60a44682915527b20b2ca32842307f2041c8c094610fd233742b98c41289d013637680650099039e22683e30255036e000801303b20aac95394cb28d6113205fd465046e108a053c00100c20f5432183d92ad2497c1f280131bb231a4229403f807e16e2050c2bf014e078c05081f9039e08240008c9d0712161c0fa802f0431028644580a6811700045498b430b0e00bc4fc406b800210540d2831d0b22120431140198e3253e40864011856a0006035801101de06dc000400d87ae0172000c00100d600440be80ef02a6003434282f1055e05ac00c865501b501ae0088adb01160004519806b0dae280a045c0010142080404580a38dae071a050c01115b60004178841b014602840088adb00321954006868500020bc415780e7017e022a073c0a3001a0284008801900020bc481e876701161b5c50283ad059102fe36a80db1479028e050836d00222b6c00c8655001a1a1400082f1055e3a6c0f08a4a80d70004008806a814300440008a7501161b5c504408b8022000456d806a801b000400882f1278200340af807381a61db413e824680d70bc415794548023093c12480a300220004119815f01de01ac078815302fe05ac1a682510be217cc076406b81460004119815f01de05fc0a980f102d60a6c0ba807309ad016ea6b80f08023028c078805b022a0004119815f01de00442fb85f502d60d3403540118146) (ReplayFast.packedGroup 6 0x3b541ed8b32806f028404886b300ae0474320806f000e071c36d81f525ba018c043800b2442144c1a1802d1f920bfc01b83db00ea03ea056c0570272028603780f880f323dc831406f8016015c04d888b1e963752036c2fd12e1015e048806d00ae07e2036c06f03c6002c18c8dd50122028400580790b0e01b2054c11700c6064c016406f9116002c0488135000e02b403780d9004e083c0548dd481b3001c04380910d66002c05880b9811e02e43ae811b02b205b41eb80c901b102e60d180b882b3191401f4135918202460058135043208242c38055012104d644581348273002c00380b1011e056209ad0d10153002c7a5407b8c821da436f873b0efe16d47ba819b0e1e1aac75c883109d9007632180b100f600740548229234e48ea08cc3d704ea053204cc117016204141a5812d29e9025e04b80a90131024609a882c8103192401580b10102066c02e8f8b036a024416c40f980160864104858701f2073a04cc0b1013235cc04b40f9838e04d4248408f8782023a06cc0b11732043c2264081810e0f5c11885af1ce210bc42082d880f3002c0404045810e05cc1e085b280570efc117818c801700ac022820101460114005802b00aa0bc409c9454808b002c01582f108ca00ac00380b10b22011407c88210c8201e43598475041a373481e81ad0892084c06c846f26f63d0cb0684210f1a068413b935481f300ac03c806f80de03e2022c7f3001600ac1788ae30089000608c8000823f047c00041ab83aa00020d4c5230001069e6ec8000833713fc000419789020002014c029000106566d8800080d301a4000418f9a0a0002085c10b000106364a68000830f0aac00041858ce200020c1d5c3000100b6016800083030b4c00041779b8a00020bacc450001044e0898000806300c40004173869200020b8cb07000105be198800082d310240004167926600020b2c3dd00010306060800082c74a9c000415ba00e00020aad4230001026e04d800082a34fbc000414d9e5e0002008c01106ed050e34f80008283544c000413fa4f60002098d2d30001049e8d18000822f45ec0004109a04a0002082cd6f000103f61c6800081a30b8c00040c585be0002058c2a9000102a61c08000810f0de4000403783b20002019c31d000100ae000800b000e00dc043813901521b7c01581c50086401c01940a980aa021c0e3800b044e078c40581f8810f00040438007006e010c00581e300f21acc0568ae3200e00cc068400f816206d41eb8ca3001e05041c5403380021b7c32082a9185e164441082fb0152508409f813101821e1c08281510eba00ca058c0010e761d741c1812d018a0aac8124087800e002c01b859b0a2603f40f18079010e02c207ec0010dda190408e834725ba45ec03180c5055601d407e877f0d3d03f6000864125ba45ec376811d01ca1a7a07dc00122f635ba058c00b15c602840d483b71541021e0e280868043000437682a90c860cc413a80e525ba00fc797944f00c604940104087806e001c03c800b0162021c05090730a261bb40f18809052609743b380e51d9e0e7c3628ac110120b5ca6b872905f10396000873b0c8644441989316816341cc1d691dd1c6d028650686c51525021e0058ae303c6375403c8007006e014c043800b15c6078ca8586c5076e2832029c6ed0c8204740298097836a003a043c0010a26166c376841507aa119c33b87e525ba5734031407980162b8c07d405380021bb496e95cd22f6018c09680c505561a7a01bc00b03c600dc0e7813901f900de15f800b03c600dc34680e4807b20840df40378016078c01b8ae31ba9003e00082a9001d00de00581e300162b8c01e81c512e600dc2bc92a8806f28343688a90801f02640078036807b0afc04b403787ae021c02e83d905dd00be20a85a8801f000404c82310b5e19448bd873f0a29002e02a802f038e002c10086d7024e38fa005c001005e001c007831d2b860aa41bc82df00d2030420f874f0016328c01e81a507da44ec1e0810900a500be0008079046600bc23a81690002001c0078079005e010c0d2803704660c742ba87b9022e028405881430b9e0cea0a1ca0d14f6050c4a340a180020384021831d2b86017c07a908f0756037a01bc001063a001c1548379001e0b7c03480c12b860f5c0d283ff006e0fac16c80090816253203cc001001e0c7400395c305520de416f80690182107c3a7800b194602b40d2913b07da0f0408480a0807b0004007800706f20aa418e95c305be01a4060841f0e9e328c03082dd03660f5c3f8833301d1003e02a803d060208cc007812728a9003e000803d060208cc017800f02aa01e42c1814d1dd22a020aaca9102863ba201ec15b024e056c00580430d1a055401e814282b7015400580430d1a20b40aac001000e0de43dc81a5011644ec0708108809300041ea8379055205ca003c00715c6001c0248f4a80df1af49774049800201241198007005e01bc0a18da7029b282c1828a3c8287517c50640c380022084969806303b60b743f783dd018612f43008107186e0a2c1f48257211e14c207ac001034a0cc46d586430b220464089908f292502463c483f5171501e611980788093001c571800101ea001c17980491e96024401781a502861b7c08e8dab028a1e148e181490a221d3c2258ca304c6107c0c480c11acd)))) (q (q (ReplayFast.packedGroup 6 0x2c07880190b9e01540048027011a00a61689068804f001c00580f10032173c28d8055001215d404d808d05a234c40d28009011a00cc9994019800e009c08a802901d605ac00c889b02fa078c07880cb21ba097c04b817b005e002c0169509055a241c41a4029800e002c00c81e302fa01540048029022a09f401a86490efe025c12f803f042a236c388403f8016001c0be825f06ba052c0f24035800e002c07881e302fa032c0bd803f0bae1764a84802d006900fe0058055067900d641a802f800e078c0be806d097500a60038019019601540048821038a0f542c8812905a2064409e81d30da6114422780e1006a57f427886a1005205ec01c8f18805300248e180972a8a4af41e182588033001c0138115003203ac0148191005e025c292402f800e05ac18184cc8053001c00c80eb004e04540b580090dce051c0c8922102d20c0c071808f099900660058007004e032c02a8191005204a402186d3024605dc07e81310a220ffc1318425003204ac0f940298066144ca52892519ca043a013c007001202340948191019603c4032800907aa105441086490efe019c1f181630fe1008e9d9816a8043025c042401ba7660452004c00701a64f0400d8023005e03c400481e3004204542f78027000e0bdc003800b02fa1bb4289807501c90086003800b0012078c01180f1004200e4a6b4021800e00240f1802f0036190c39d911103fe05ac13e814d004200a403e870e8053001c069819102521b1c0b581ef0a9a190c59694650d0207041b49421020e16442b880e1008e57f2010c01b005e1cec32180090dda144c96e815902de0084054402786160942004c00701e2008c0698027022a0bdc0038023004e04542f7801b01e200bc058816b00121d3c3a8812703f9002600380230052006c0b58027022a17bc07881c905fe454c147800909ee52940fe4027800e008c01480d302f6006c0c8802f004e0dba014c02f010e02c400d86430e7600ac0248029289e1e04022819d0f6e3adc0d7803f0c4e00cc081402980561cec321808701621c3c11080290732072416c83df07b6142c24e81aa8093006c011802f0e76190c0438275029a50840ca809d0092513c1e0819d0f6e05c41f78625024a1ed42258350809300ac014839905b20f7c1ed850b04da0544312402f800e002c011805501e2173c173800700464f04017814b041500be003802300de045407880d305ee001c00d802300de1cec32181150bde03c428d86ed25ba05640b7816b02c6049c075820f164d008e003802f0046025c0bd830b000e078c25d4037822e0414096946b0282018a011c007004604540788519005e006c043816b006e04a4021843b01d6048c0bb4037810e02c43768339017100be00393c104be00bc0be81e329de001c12f802f02fa013c00d873b0c86078c9e080f70e1e13ec3f383d901565194618818f034e17b4077402f800e008c08a80d3005e05ec31a805501e214640b5814b067d00be003801b0322097c01180d3005e513c1878425070a05ac0a587b30766387c13182f3032d00be00d802301d203da011c00b000e4f0401181e3005e025c18584a8805f001c0418023800e006c0698191064e04a43638023009201ea011c00701a6006c0c8832702521b1c0b58037064e10541ea873b00d6029c09880ed080a036c073802e8037001c011804b0036034c9e08007022a078c09d8007057e032c0f1805902f901d63b3827280b3002ca8487790ef601d46f794bd06e2016203ac00b005a17542e98847000e04542f780d480b3001c005802d022a06ec17e88be8097001c069801b03c6008c0be8075012e05ec08a82fd053e012caa988be8097001c00580f1057e012c19e800b005a175c2ec88468097002c003817d2a12032a011c0070036078c0be80d301960afc025819101e200b4005862d0d76173ca7094ff1336008c00583712979012e003854700ea006c0f1817d01a6032c3168097012205ec1d883af1b22232402580588123001c0698097097101d60038191003605f414b825e8047008c41a405f82fa097c1ae8094809f001c00593c10681006e00380cb01a6013c03a81910d76006c03d8007022a17bc078897f025205ac0fe80578056144c04380b100662034a5281af000613dc27781a91e76017c0c2401b800e013c07880cb00ea064400d812900ae0196297817a80af001c00580f10a36173c0658057010e0274015803321ae142c0d7401b800e034c06581910d76021c00d922100f616340328513010e00ac04e81210012189c00184450346018c267912880f70b040bd4075800e034c065862d057e03c4037814b052901be003819104be034c9e0816b076607bc5dc82f30606486c07580cf0332010c0454057800e0844078404f800e034c065804f012e05ec0b592010321013e00380f101a6032c31682bf04be05ac0a58191009e045428c833e809f001c06980cb0d7600dc00383b300d6139201bcf9502f500b6003817e8017054c003c09100de001c0518200800f01bc00381e3044e002c0274007806e0244359805701420474320806f000e071c36d81f525ba018c005807b03460234043802d05b605840ab8187021100b605080910d66015c08e864100de001c0e386db03ea4b740318087001648840568513068600b40d1913b011a02c475b845f252a) (ReplayFast.packedGroup 6 0x255c099809f021e045c9f585af04520f5c00e401380060014003800b001e0004058800d046612b4a25814d046203c40fb92f727d5003e0058005000e0004058800d0c92021c007811502d6004c2f7805501e2173c87680eb0066060c0628745015e044407f4013800a0204000400f800a000404380b1001a512c760817500d209fa000c0090016001c12f819102d600046cc817c8003001c005825f02d60ecc0a58249002a0154078851b002e04a413c800f034a00cc00081150aee46f466180cf05050006003825f02d6092400a805501e20ecc00b81290a36052c13c800f008600342c88001211e004a007c007000a002c007802d0766173c28d800d0caa064437e80eb01360c0c661853b069e024c20781e90b25004e00380050006005412f816b04920ecc00b8019008600343248591034a00cc045800101c24dec061801b0026069c63494650992187c389822d020d006e002806101c24dec08992670942009200cc009000e0014410819102521b64021800d0c92056c33d87cd081a10b400d80eb0136386a00bc003000e08cc21e8003000a002c00682331a2240f200ac005000e000c0b5825f001a06440808115002a579c0758017021a423a00bc007006604a407885770a320154006801707ae069c7cd813e802f001c0028017006604a4078857700aa0034324801902c601341f184fb0b9633e46c04019800a003432487f10d321c3c1ec9465031e049a00bc005001a056c0b78649002d00560038005001a0644371807102de05a409395e701d50036001800700160024065872b0466016c0018005000e002400580150162032c0c88233010205f400683a501e25b542e5854d18060d5400c93eb021e05e411883d6803b06d409b4019800a1e2c0028003016219244ab822f173202d438b80c907b201440e8400d8006001c004800b03220a1c18080cb001a1d9c8c8400d800a02641ff80b10c92395c610822f00190056001800700160024065872b046603c4a6b8007002a006408a8e4b00160024001800704be0c04065872b0466064484f8129054603c415f816b02960ecc0ee86310c6634ec06b921b04060baa00cc003000a02cc324882107aa05943f8401580060024003800b01e2032c395823329ae001c078825f002a0454725816b0006002c016800904660a04079401582ba0012007c685000b000c0038009000a4f041788072800b001c00480d3000a04a435f816b001e05ec7ca8190801f000c0048007001e034c3b68233278200547618114802b000c0048007043e001406993c10252037c0b5819103de010c35f876d046600540588087003202940b8401b806603d200cc019018a03d4a354019800e04a4179803301d651ac01d8e2501a1003e003800901a6001409486bf001e05ec1608190801f000c00380d3000a087c11980df02de06d40ad800f07ae00ac02e40158006001c00480d30eda08cc00a4005800608cc00c80050006001c005847100b50016001800700120064069876d046608d4004800700061634069821f032205ac3b682332782003c0158107000a03ac1818009000e06440f783a11b6e1a4c21694e30d1500160438643006601a40c18181284212840024019800e0024069801902f6006c0b540198006001c069821f003208cc074800f0232065200cc00702d600640bd8009000e006ea0181908033000c004800702d608cc00e819e802b001c27c816a801f001c004819f02d50026001800702bd000e003801b02fa078c00c81150046001c005801b0006002436f811d003e056c0108039004e003c08f83550029009e003800b004200e400d81e302fa01540134021803e00240108002804f136c12f401f8016001c00180090dbe04740da801b03c605f4320805525ba018c00f80270072005426d835504be04b401b80cd02862f940854027800601fc004401f8016001c0018009003605f4078805304be184438c80bb0071006e003816b01e2006408a800900061b7c00d85ef003e056c0fe800900061b7c08e8641006606940a28785238605243a7844b0a22328c312841f031203046b3401f800e006408a801b0bde03c40b58003001200c40fe401b800e006c0b580f10032045428c800900061b7c08e81b5003e010c044875d01fa068c05e82db1b2e03aa00fc003001200c405f401b800e006408a800301e2002404d8577006204a200cc00900061b7c046816502b6512a001c007000605f40b5801903c6006c0058007000605f407880190b9e0154aa0800b000e002400f80f10032173c02a812f1b8e00a200fc007000600640f1827d087a002c003800302fa03c400c85cf00aa5504003800303c6002404d857502fa05ac38c812f0efe09542f6801f007a02dc23f401f800e002c00180f100be0062001c00b000e00bc07880190b9e015401480070032009c08a85ef005e03c428d8041000e007c176851300120064013811501e201540198925000633940e18c6b0296142404381ae803f001c00c8027022a17bc0b580f103fa00243bf801f0e821b9c0b492b7024d00be0038027022a03c400c80090aea026c2bb8033034a04a482786e7294a000c2f6802f18d6158400f818b0ece0fb4043821a805f001c004809b0066009c08a80f10aee04a42898575034a413c67294a50dce00643bf8057256e0b340b34027800e)) (q (ReplayFast.packedGroup 3 0x24006824902d601dc11982a305020d9403c401780060004003802d0016002400780f100aa00540c8832d079601dc1198e9d19020b840a7901d0021005600180070012003c0b5823309e9004e00380010006003c03b82330976000400380030016003400982ed01960afc11983cb01e2064418094e10cc2072c003800f0002000c005802d01960afc6ee82b90bb20042009c009000e003c001816b04663eda007c001000e05ea006c0010016000c00384708003000c0038233001e05f400981150046003c00080b1001a00543a2908f022e02640968b990b5e05545db83d70e0e031a00ac005001a000400780b101ba) (q (ReplayFast.packedGroup 1 0x64400286d9002d00160018005000e002c016800f001203c402a8013002a02c42568115065a0f2c1198e9d19020b840a78011047a000c0008007001e) (ReplayFast.packedGroup 0 0x18007001a002c119805b00060004007800700ee08cc25d80070012))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474027 : (runProg 6 (evenMask 217) (s2474027,get4 s2474027 0) p2474027).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h63 h84 h91 h106 h112 h122 h125 h128 h181
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u181 := posOk (f:=f) (i:=181) ((endpointIff z 52 (by decide)).mpr h181)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u205 := (R u181 Z3801 181)
  have u207 := (R u181 Z3803 181)
  have u211 := (R u181 Z3806 181)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3877 u212 212)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u140 := (R Z3432 u206 206)
  have u148 := (R Z3508 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3594 u212 212)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u166 := (R Z3671 u206 206)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3718 u208 208)
  have u173 := (R Z3738 u212 212)
  have u178 := (R Z3775 u206 206)
  have u179 := (R Z3786 u208 208)
  have u184 := (R Z3826 u206 206)
  have good : Claims4 f s2474027 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z2954 57),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z952,Z4030,Z952,Z952⟩,(R u65 Z1679 65),(R u112 Z2413 112)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R u63 Z3233 63) u191 191),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1172,Z4106,Z1172,Z1172⟩,Z1842,(R Z2592 u122 122)⟩,⟨⟨Z561,Z3754,Z561,Z561⟩,Z1382,(R Z2035 u48 48),Z2716⟩,⟨⟨(R u71 Z723 71),(R Z3957 u106 106),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1512,Z2233,Z2835⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u121 Z3039 121),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1032,Z4049,Z1032,Z1032⟩,Z1731,(R u112 Z2483 112)⟩,⟨⟨(R u65 Z403 65),Z3318,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u57 Z1226 57),Z4126,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1884,Z2630⟩,⟨⟨Z599,Z3901,Z599,Z599⟩,Z1417,(R u57 Z2076 57),Z2758⟩,⟨⟨(R u112 Z778 112),Z3975,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1532,(R Z2273 u106 106),(R Z2880 u184 184)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z3104 u122 122) u128 128),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u6 Z1077 6),(R Z4067 u91 91),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1774,(R u121 Z2516 121)⟩,⟨⟨Z450,Z3384,Z450,Z450⟩,⟨(R Z1291 u154 154),Z4153,(R Z1291 u154 154),(R Z1291 u154 154)⟩,(R u70 Z1935 70),Z2654⟩,⟨⟨(R u6 Z641 6),Z3919,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1462,(R Z2141 u170 170),Z2783⟩,⟨⟨Z845,(R Z3993 u106 106),Z845,Z845⟩,Z1563,(R Z2323 u125 125),(R Z2906 u128 128)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3178,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u7 Z1129 7),Z4086,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1802,(R Z2563 u178 178)⟩,⟨⟨Z507,Z3498,Z507,Z507⟩,(R Z1319 u122 122),(R u7 Z1976 7),Z2675⟩,⟨⟨(R u70 Z677 70),Z3941,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1487,Z2205,Z2803⟩,⟨⟨(R Z895 u84 84),Z4011,(R Z895 u84 84),(R Z895 u84 84)⟩,Z1624,(R u112 Z2359 112),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u63 (R u57 Z3000 57) 63),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z972 u148 148),(R Z4035 u84 84),(R Z972 u148 148),(R Z972 u148 148)⟩,(R u65 Z1685 65),(R Z2434 u127 127)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R u63 Z3237 63) u191 191),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1187,Z4110,Z1187,Z1187⟩,Z1848,Z2607⟩,⟨⟨Z569,Z3795,Z569,Z569⟩,Z1386,Z2043,Z2738⟩,⟨⟨(R u71 Z730 71),Z3961,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1517,Z2243,Z2844⟩⟩,⟨⟨⟨Z88,(R Z3074 u188 188),Z88,Z88⟩,⟨Z1039,Z4053,Z1039,Z1039⟩,(R Z1744 u106 106),(R (R u112 Z2487 112) u128 128)⟩,⟨⟨(R u65 Z411 65),Z3325,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u121 Z1249 121),Z4130,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1892,Z2642⟩,⟨⟨Z612,(R Z3906 u84 84),Z612,Z612⟩,(R (R Z1425 u84 84) u91 91),(R u121 Z2106 121),Z2762⟩,⟨⟨(R u1 Z795 1),(R Z3981 u84 84),(R u1 Z795 1),(R u1 Z795 1)⟩,(R u63 Z1538 63),(R Z2299 u173 173),(R Z2884 u184 184)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u57 Z3112 57),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u70 Z1093 70),(R Z4072 u91 91),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1780,(R u121 Z2525 121)⟩,⟨⟨(R Z471 u106 106),Z3390,(R Z471 u106 106),(R Z471 u106 106)⟩,⟨(R Z1295 u154 154),Z4158,(R Z1295 u154 154),(R Z1295 u154 154)⟩,(R u70 Z1944 70),Z2658⟩,⟨⟨(R u6 Z648 6),Z3925,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1471,Z2177,Z2787⟩,⟨⟨Z856,Z3997,Z856,Z856⟩,(R (R Z1586 u91 91) u127 127),(R Z2328 u125 125),(R Z2910 u128 128)⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z3183 u190 190),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u71 Z1144 71),(R Z4091 u106 106),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1825 u164 164),(R Z2567 u178 178)⟩,⟨⟨(R Z525 u91 91),Z3545,(R Z525 u91 91),(R Z525 u91 91)⟩,(R Z1344 u155 155),(R u71 Z1993 71),Z2681⟩,⟨⟨(R u7 Z694 7),(R Z3945 u84 84),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1492,Z2217,Z2807⟩,⟨⟨Z900,(R Z4017 u91 91),Z900,Z900⟩,Z1634,(R u112 Z2371 112),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u63 (R u57 Z3010 57) 63),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z976 u148 148),(R Z4039 u84 84),(R Z976 u148 148),(R Z976 u148 148)⟩,Z1696,(R u112 Z2466 112)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u63 Z3269 63),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1204,(R Z4116 u106 106),Z1204,Z1204⟩,Z1852,(R Z2618 u179 179)⟩,⟨⟨Z575,Z3824,Z575,Z575⟩,Z1390,(R u112 Z2051 112),(R Z2748 u125 125)⟩,⟨⟨Z745,Z3967,Z745,Z745⟩,Z1522,(R u112 Z2256 112),(R Z2856 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3078 u188 188),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1048,Z4058,Z1048,Z1048⟩,Z1749,(R u57 Z2496 57)⟩,⟨⟨Z424,Z3353,Z424,Z424⟩,⟨(R u121 Z1261 121),Z4136,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R Z1902 u69 69),Z2646⟩,⟨⟨Z619,(R Z3910 u91 91),Z619,Z619⟩,(R Z1451 u157 157),Z2121,Z2767⟩,⟨⟨(R u65 Z826 65),(R Z3985 u91 91),(R u65 Z826 65),(R u65 Z826 65)⟩,(R u63 Z1544 63),Z2306,Z2889⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u57 Z3122 57),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u70 Z1100 70),Z4077,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1789,(R u121 Z2532 121)⟩,⟨⟨Z478,Z3443,Z478,Z478⟩,⟨Z1301,Z4163,Z1301,Z1301⟩,(R u70 Z1950 70),Z2662⟩,⟨⟨(R u70 Z661 70),Z3929,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1479 u125 125),(R Z2193 u171 171),Z2792⟩,⟨⟨Z866,Z4003,Z866,Z866⟩,(R Z1612 u160 160),Z2336,(R u57 Z2916 57)⟩⟩,⟨⟨⟨(R u71 Z302 71),(R (R (R Z3207 u122 122) u125 125) u128 128),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u71 Z1152 71),Z4096,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1830,Z2573⟩,⟨⟨Z534,Z3613,Z534,Z534⟩,(R Z1348 u155 155),(R u71 Z2000 71),Z2690⟩,⟨⟨(R u7 Z701 7),(R Z3949 u91 91),(R u7 Z701 7),(R u7 Z701 7)⟩,Z1497,Z2221,(R u63 Z2815 63)⟩,⟨⟨Z913,(R Z4021 u106 106),Z913,Z913⟩,(R Z1638 u128 128),(R u63 Z2396 63),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u57 Z3014 57),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1019,(R Z4044 u84 84),Z1019,Z1019⟩,Z1710,(R u112 Z2474 112)⟩,⟨⟨(R u1 Z379 1),Z3277,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1216,(R Z4120 u106 106),Z1216,Z1216⟩,Z1879,Z2625⟩,⟨⟨Z579,Z3868,Z579,Z579⟩,Z1394,(R u57 Z2067 57),Z2753⟩,⟨⟨(R u112 Z769 112),Z3971,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1528,(R u112 Z2266 112),Z2862⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3099 u122 122) u128 128),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1056 u69 69),(R Z4063 u91 91),(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1760,(R u57 Z2503 57)⟩,⟨⟨Z434,Z3376,Z434,Z434⟩,⟨Z1274,Z4148,Z1274,Z1274⟩,(R u6 Z1920 6),Z2650⟩,⟨⟨(R Z628 u69 69),Z3914,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1456,Z2135,Z2776⟩,⟨⟨(R u65 Z834 65),Z3989,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u63 Z1552 63),Z2313,Z2897⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3169,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u7 Z1116 7),Z4081,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1797,Z2553⟩,⟨⟨Z493,Z3470,Z493,Z493⟩,Z1309,(R u7 Z1965 7),Z2666⟩,⟨⟨(R u70 Z670 70),Z3933,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1483,Z2198,Z2797⟩,⟨⟨Z880,Z4007,Z880,Z880⟩,Z1616,Z2348,(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u71 Z310 71),(R u63 Z3219 63),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1158,Z4100,Z1158,Z1158⟩,Z1836,Z2586⟩,⟨⟨(R Z553 u140 140),Z3696,(R Z553 u140 140),(R Z553 u140 140)⟩,Z1378,Z2005,(R Z2698 u84 84)⟩,⟨⟨(R u71 Z714 71),Z3953,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1508,Z2226,(R u63 Z2823 63)⟩,⟨⟨(R (R Z945 u84 84) u91 91),Z4026,(R (R Z945 u84 84) u91 91),(R (R Z945 u84 84) u91 91)⟩,(R u65 Z1670 65),(R Z2404 u48 48),(R u57 Z2950 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R u57 Z2955 57),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z953,(R Z4032 u84 84),Z953,Z953⟩,(R u65 Z1681 65),(R u112 Z2415 112)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R u63 Z3234 63) u191 191),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1176,Z4107,Z1176,Z1176⟩,Z1844,(R Z2593 u122 122)⟩,⟨⟨Z565,Z3756,Z565,Z565⟩,Z1383,Z2038,Z2729⟩,⟨⟨(R u71 Z726 71),(R Z3958 u106 106),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1513,Z2237,Z2836⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z3050 u91 91) u127 127),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1034,Z4050,Z1034,Z1034⟩,(R Z1741 u106 106),(R (R u112 Z2484 112) u128 128)⟩,⟨⟨(R u65 Z405 65),Z3319,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u57 Z1229 57),Z4127,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1886,Z2632⟩,⟨⟨(R Z602 u5 5),Z3902,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1420,(R u57 Z2078 57),Z2759⟩,⟨⟨(R u112 Z781 112),Z3976,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1533,Z2276,(R Z2881 u184 184)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R u63 (R u57 Z3106 57) 63),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u70 Z1086 70),(R Z4068 u91 91),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1775,(R u121 Z2519 121)⟩,⟨⟨Z453,Z3385,Z453,Z453⟩,⟨(R Z1292 u154 154),Z4154,(R Z1292 u154 154),(R Z1292 u154 154)⟩,(R u70 Z1938 70),Z2655⟩,⟨⟨(R u6 Z642 6),Z3920,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1465,(R Z2142 u170 170),Z2784⟩,⟨⟨Z847,(R Z3994 u106 106),Z847,Z847⟩,(R (R Z1582 u91 91) u127 127),(R Z2325 u125 125),(R Z2907 u128 128)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z3179 u190 190),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u7 Z1130 7),Z4087,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1820 u164 164),(R Z2564 u178 178)⟩,⟨⟨Z513,Z3501,Z513,Z513⟩,(R Z1320 u122 122),(R u7 Z1978 7),Z2676⟩,⟨⟨(R u70 Z679 70),Z3942,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1488,Z2207,Z2804⟩,⟨⟨Z896,Z4012,Z896,Z896⟩,Z1625,Z2363,(R (R u57 Z2929 57) u185 185)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u57 Z3001 57),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z973 u148 148),(R Z4036 u84 84),(R Z973 u148 148),(R Z973 u148 148)⟩,Z1687,(R u112 Z2462 112)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u63 Z3265 63),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1191,Z4111,Z1191,Z1191⟩,Z1849,Z2610⟩,⟨⟨Z570,Z3816,Z570,Z570⟩,Z1387,(R u112 Z2045 112),Z2742⟩,⟨⟨(R u71 Z732 71),Z3962,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1518,(R Z2245 u48 48),Z2845⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3075 u188 188),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1041,Z4054,Z1041,Z1041⟩,(R Z1745 u106 106),Z2488⟩,⟨⟨(R u65 Z412 65),Z3327,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u121 Z1251 121),Z4133,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1895,Z2643⟩,⟨⟨Z613,Z3907,Z613,Z613⟩,(R (R Z1426 u84 84) u91 91),(R u121 Z2107 121),Z2764⟩,⟨⟨(R u1 Z806 1),(R Z3982 u84 84),(R u1 Z806 1),(R u1 Z806 1)⟩,Z1540,(R Z2302 u173 173),(R Z2885 u184 184)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u63 (R u57 Z3116 57) 63),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u70 Z1095 70),(R Z4073 u91 91),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1783,(R u121 Z2528 121)⟩,⟨⟨(R Z472 u106 106),Z3424,(R Z472 u106 106),(R Z472 u106 106)⟩,⟨Z1296,Z4159,Z1296,Z1296⟩,(R u70 Z1946 70),Z2659⟩,⟨⟨(R u6 Z650 6),Z3926,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1476 u125 125),Z2179,Z2788⟩,⟨⟨Z858,Z3998,Z858,Z858⟩,Z1587,Z2329,(R Z2911 u128 128)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3204,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u71 Z1146 71),Z4092,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1826,Z2568⟩,⟨⟨(R Z526 u91 91),Z3602,(R Z526 u91 91),(R Z526 u91 91)⟩,(R Z1345 u155 155),(R u71 Z1994 71),Z2684⟩,⟨⟨(R u7 Z695 7),(R Z3946 u84 84),(R u7 Z695 7),(R u7 Z695 7)⟩,Z1493,Z2218,(R u63 Z2808 63)⟩,⟨⟨Z903,Z4018,Z903,Z903⟩,(R Z1635 u128 128),(R Z2380 u106 106),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u63 (R u57 Z3011 57) 63),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z977 u148 148),(R Z4041 u84 84),(R Z977 u148 148),(R Z977 u148 148)⟩,Z1701,(R u112 Z2468 112)⟩,⟨⟨(R u1 Z370 1),(R u63 Z3271 63),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1210 u84 84),(R Z4117 u106 106),(R Z1210 u84 84),(R Z1210 u84 84)⟩,Z1860,(R Z2619 u179 179)⟩,⟨⟨Z576,Z3825,Z576,Z576⟩,Z1391,(R u112 Z2054 112),(R Z2750 u125 125)⟩,⟨⟨Z751,Z3968,Z751,Z751⟩,Z1523,Z2257,(R Z2857 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3086,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1051 u69 69),Z4059,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1751,(R u57 Z2497 57)⟩,⟨⟨Z425,Z3372,Z425,Z425⟩,⟨(R Z1263 u91 91),Z4137,(R Z1263 u91 91),(R Z1263 u91 91)⟩,(R Z1904 u69 69),Z2647⟩,⟨⟨Z622,Z3911,Z622,Z622⟩,(R Z1453 u157 157),Z2128,Z2768⟩,⟨⟨(R u65 Z828 65),(R Z3986 u91 91),(R u65 Z828 65),(R u65 Z828 65)⟩,(R u63 Z1547 63),Z2307,Z2891⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u57 Z3123 57),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u70 Z1102 70),Z4078,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1794,Z2537⟩,⟨⟨Z480,Z3445,Z480,Z480⟩,⟨Z1303,Z4165,Z1303,Z1303⟩,(R u70 Z1951 70),Z2663⟩,⟨⟨(R u70 Z664 70),Z3930,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1480 u125 125),(R Z2194 u171 171),Z2793⟩,⟨⟨Z868,Z4004,Z868,Z868⟩,(R Z1613 u160 160),Z2337,(R u57 Z2917 57)⟩⟩,⟨⟨⟨(R u71 Z303 71),(R (R Z3208 u125 125) u128 128),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u71 Z1153 71),Z4097,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1831,Z2579⟩,⟨⟨Z540,Z3645,Z540,Z540⟩,Z1375,(R u71 Z2002 71),(R Z2695 u84 84)⟩,⟨⟨(R u7 Z703 7),(R Z3950 u91 91),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1499,Z2222,(R u63 Z2817 63)⟩,⟨⟨Z916,Z4022,Z916,Z916⟩,(R Z1639 u128 128),(R u63 Z2398 63),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u57 Z3015 57),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1022,(R Z4045 u84 84),Z1022,Z1022⟩,Z1720,(R u112 Z2476 112)⟩,⟨⟨(R u65 Z396 65),Z3279,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u57 Z1220 57),(R Z4121 u106 106),(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1880,Z2626⟩,⟨⟨Z580,Z3896,Z580,Z580⟩,Z1395,(R u57 Z2070 57),Z2754⟩,⟨⟨(R u112 Z772 112),Z3972,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1529,(R u112 Z2267 112),Z2866⟩⟩,⟨⟨⟨Z161,(R (R Z3100 u122 122) u128 128),Z161,Z161⟩,⟨(R u6 Z1069 6),(R Z4064 u91 91),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1763,(R u57 Z2505 57)⟩,⟨⟨Z437,Z3378,Z437,Z437⟩,⟨Z1275,Z4149,Z1275,Z1275⟩,(R u6 Z1924 6),Z2651⟩,⟨⟨(R Z631 u69 69),Z3916,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1457,(R Z2138 u170 170),Z2780⟩,⟨⟨(R u65 Z835 65),Z3990,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u63 Z1553 63),Z2315,Z2898⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3172,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u7 Z1118 7),Z4083,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1798,Z2557⟩,⟨⟨Z495,Z3488,Z495,Z495⟩,Z1312,(R u7 Z1967 7),Z2667⟩,⟨⟨(R u70 Z673 70),Z3934,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1484,Z2200,Z2800⟩,⟨⟨Z889,Z4008,Z889,Z889⟩,Z1618,(R Z2351 u48 48),(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u63 Z3220 63),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1163,(R Z4102 u106 106),Z1163,Z1163⟩,Z1837,(R Z2588 u122 122)⟩,⟨⟨Z554,Z3729,Z554,Z554⟩,Z1379,Z2011,(R Z2699 u84 84)⟩,⟨⟨(R u71 Z717 71),Z3954,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1509,Z2227,(R u63 Z2824 63)⟩,⟨⟨(R Z947 u84 84),Z4027,(R Z947 u84 84),(R Z947 u84 84)⟩,(R u65 Z1673 65),(R u112 Z2409 112),(R u57 Z2951 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z2956 57),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z958,(R (R Z4033 u84 84) u91 91),Z958,Z958⟩,(R u65 Z1682 65),Z2419⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R u63 Z3235 63) u191 191),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1178,Z4108,Z1178,Z1178⟩,Z1846,Z2594⟩,⟨⟨Z566,Z3757,Z566,Z566⟩,Z1384,(R u112 Z2039 112),Z2730⟩,⟨⟨(R u71 Z727 71),Z3959,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1514,Z2238,Z2838⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3052,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1035,Z4051,Z1035,Z1035⟩,Z1742,(R (R u112 Z2485 112) u128 128)⟩,⟨⟨(R u65 Z408 65),Z3320,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u57 Z1231 57),Z4128,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1889,Z2639⟩,⟨⟨Z609,Z3903,Z609,Z609⟩,(R (R Z1422 u84 84) u91 91),(R u121 Z2102 121),Z2760⟩,⟨⟨(R u112 Z784 112),Z3979,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1534,Z2280,(R Z2882 u184 184)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u57 Z3110 57),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u70 Z1089 70),(R Z4070 u91 91),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1777,(R u121 Z2522 121)⟩,⟨⟨Z459,Z3386,Z459,Z459⟩,⟨(R Z1293 u154 154),Z4155,(R Z1293 u154 154),(R Z1293 u154 154)⟩,(R u70 Z1940 70),Z2656⟩,⟨⟨(R u6 Z644 6),Z3921,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1466,(R Z2143 u170 170),Z2785⟩,⟨⟨Z849,Z3995,Z849,Z849⟩,(R (R Z1583 u91 91) u127 127),(R Z2326 u125 125),Z2908⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z3180 u190 190),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u71 Z1139 71),Z4088,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1823 u164 164),(R Z2565 u178 178)⟩,⟨⟨(R Z521 u91 91),Z3519,(R Z521 u91 91),(R Z521 u91 91)⟩,(R Z1321 u122 122),(R u71 Z1988 71),Z2678⟩,⟨⟨Z682,Z3943,Z682,Z682⟩,Z1490,Z2211,Z2805⟩,⟨⟨(R Z897 u84 84),(R Z4015 u84 84),(R Z897 u84 84),(R Z897 u84 84)⟩,Z1627,Z2365,(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u57 Z3002 57),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z974 u148 148),(R (R Z4037 u84 84) u106 106),(R Z974 u148 148),(R Z974 u148 148)⟩,Z1693,(R u112 Z2463 112)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u63 Z3266 63),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1193,(R Z4113 u106 106),Z1193,Z1193⟩,Z1850,(R Z2615 u179 179)⟩,⟨⟨Z572,Z3817,Z572,Z572⟩,Z1388,(R u112 Z2048 112),Z2745⟩,⟨⟨Z735,Z3965,Z735,Z735⟩,Z1519,(R u112 Z2254 112),(R Z2853 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3076 u188 188),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1043,Z4056,Z1043,Z1043⟩,Z1746,(R u57 Z2490 57)⟩,⟨⟨Z417,Z3328,Z417,Z417⟩,⟨(R u121 Z1252 121),Z4134,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R Z1900 u69 69),Z2644⟩,⟨⟨Z616,Z3908,Z616,Z616⟩,Z1428,(R u121 Z2109 121),Z2765⟩,⟨⟨(R u65 Z821 65),Z3983,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u63 Z1541 63),Z2303,Z2886⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u63 (R u57 Z3117 57) 63),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u70 Z1097 70),(R Z4074 u91 91),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1784,(R u121 Z2529 121)⟩,⟨⟨(R Z473 u106 106),Z3425,(R Z473 u106 106),(R Z473 u106 106)⟩,⟨Z1297,Z4160,Z1297,Z1297⟩,(R u70 Z1947 70),Z2660⟩,⟨⟨(R u6 Z651 6),Z3927,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1477 u125 125),Z2185,Z2790⟩,⟨⟨Z860,Z4001,Z860,Z860⟩,(R Z1609 u160 160),Z2334,(R u57 Z2914 57)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R (R (R Z3205 u122 122) u125 125) u128 128),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u71 Z1148 71),Z4093,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1827,Z2570⟩,⟨⟨Z527,Z3608,Z527,Z527⟩,(R Z1346 u155 155),(R u71 Z1997 71),Z2685⟩,⟨⟨(R u7 Z697 7),Z3947,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1494,Z2219,(R u63 Z2811 63)⟩,⟨⟨Z905,Z4019,Z905,Z905⟩,(R Z1636 u128 128),Z2382,(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u63 (R u57 Z3012 57) 63),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1004,(R Z4042 u84 84),Z1004,Z1004⟩,Z1704,(R u112 Z2470 112)⟩,⟨⟨(R u1 Z373 1),(R u63 Z3273 63),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1212 u84 84),(R Z4118 u106 106),(R Z1212 u84 84),(R Z1212 u84 84)⟩,Z1866,(R Z2620 u179 179)⟩,⟨⟨Z577,Z3854,Z577,Z577⟩,Z1392,Z2060,(R Z2751 u125 125)⟩,⟨⟨(R Z761 u48 48),Z3969,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1525,Z2258,(R Z2858 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3087,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1053 u69 69),Z4060,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1752,(R u57 Z2499 57)⟩,⟨⟨Z431,Z3373,Z431,Z431⟩,⟨Z1269,Z4138,Z1269,Z1269⟩,Z1905,Z2648⟩,⟨⟨Z625,Z3912,Z625,Z625⟩,(R Z1454 u157 157),Z2130,Z2770⟩,⟨⟨(R u65 Z830 65),Z3987,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u63 Z1549 63),Z2309,Z2892⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u57 Z3124 57),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u70 Z1103 70),(R Z4079 u106 106),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1795,Z2541⟩,⟨⟨Z484,Z3446,Z484,Z484⟩,Z1306,Z1952,Z2664⟩,⟨⟨(R u70 Z667 70),Z3931,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1481,(R Z2195 u171 171),Z2794⟩,⟨⟨Z876,Z4005,Z876,Z876⟩,Z1614,Z2339,(R u57 Z2918 57)⟩⟩,⟨⟨⟨(R u71 Z308 71),(R (R Z3209 u122 122) u125 125),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u71 Z1155 71),Z4098,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1833,Z2580⟩,⟨⟨(R Z551 u140 140),Z3651,(R Z551 u140 140),(R Z551 u140 140)⟩,Z1376,(R u71 Z2003 71),(R Z2696 u84 84)⟩,⟨⟨(R u7 Z704 7),Z3951,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1500,Z2223,(R u63 Z2820 63)⟩,⟨⟨Z921,Z4023,Z921,Z921⟩,(R u1 Z1650 1),(R u63 Z2399 63),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u121 Z3027 121),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z1027 u5 5),(R Z4046 u84 84),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1722,(R u112 Z2479 112)⟩,⟨⟨(R u65 Z399 65),Z3282,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u57 Z1223 57),Z4123,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1881,Z2627⟩,⟨⟨Z590,Z3897,Z590,Z590⟩,Z1413,(R u57 Z2072 57),Z2755⟩,⟨⟨(R u112 Z775 112),Z3973,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1530,(R u112 Z2268 112),Z2869⟩⟩,⟨⟨⟨Z163,(R (R Z3101 u122 122) u128 128),Z163,Z163⟩,⟨(R u6 Z1071 6),(R Z4065 u91 91),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1769,(R u57 Z2506 57)⟩,⟨⟨Z440,Z3380,Z440,Z440⟩,⟨Z1277,Z4150,Z1277,Z1277⟩,(R u6 Z1925 6),Z2652⟩,⟨⟨(R Z632 u69 69),(R Z3917 u106 106),(R Z632 u69 69),(R Z632 u69 69)⟩,Z1459,(R Z2139 u170 170),Z2781⟩,⟨⟨(R u65 Z837 65),Z3991,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1555,Z2317,Z2901⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3173,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u7 Z1120 7),Z4084,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1799,Z2560⟩,⟨⟨Z496,Z3489,Z496,Z496⟩,(R Z1317 u122 122),(R u7 Z1968 7),Z2668⟩,⟨⟨(R u70 Z674 70),Z3935,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1485,Z2201,Z2801⟩,⟨⟨(R Z892 u84 84),Z4009,(R Z892 u84 84),(R Z892 u84 84)⟩,Z1619,(R u112 Z2357 112),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u71 Z312 71),(R u63 Z3221 63),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1168,Z4103,Z1168,Z1168⟩,Z1839,(R Z2589 u122 122)⟩,⟨⟨Z556,Z3746,Z556,Z556⟩,Z1380,Z2023,Z2700⟩,⟨⟨(R u71 Z720 71),Z3955,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1510,Z2231,Z2829⟩,⟨⟨(R (R Z948 u84 84) u91 91),Z4028,(R (R Z948 u84 84) u91 91),(R (R Z948 u84 84) u91 91)⟩,(R u65 Z1675 65),(R u112 Z2410 112),(R u57 Z2952 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z2999,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z960,(R Z4034 u84 84),Z960,Z960⟩,(R u65 Z1684 65),Z2421⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R u63 Z3236 63) u191 191),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1181,Z4109,Z1181,Z1181⟩,Z1847,Z2601⟩,⟨⟨Z568,Z3773,Z568,Z568⟩,Z1385,(R u112 Z2042 112),Z2736⟩,⟨⟨(R u71 Z729 71),Z3960,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1516,Z2239,Z2839⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z3073 u188 188),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1037,(R Z4052 u106 106),Z1037,Z1037⟩,(R Z1743 u106 106),(R (R u112 Z2486 112) u128 128)⟩,⟨⟨(R u65 Z409 65),Z3321,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u57 Z1232 57),Z4129,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1890,Z2641⟩,⟨⟨Z610,Z3904,Z610,Z610⟩,(R (R Z1423 u84 84) u91 91),(R u121 Z2104 121),Z2761⟩,⟨⟨Z786,Z3980,Z786,Z786⟩,Z1535,(R Z2297 u173 173),(R Z2883 u184 184)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u57 Z3111 57),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u70 Z1091 70),(R Z4071 u91 91),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1778,(R u121 Z2523 121)⟩,⟨⟨(R Z469 u106 106),Z3388,(R Z469 u106 106),(R Z469 u106 106)⟩,⟨(R Z1294 u154 154),Z4156,(R Z1294 u154 154),(R Z1294 u154 154)⟩,(R u70 Z1941 70),Z2657⟩,⟨⟨(R u6 Z647 6),Z3922,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1468,Z2170,Z2786⟩,⟨⟨Z854,Z3996,Z854,Z854⟩,(R (R Z1585 u91 91) u127 127),(R Z2327 u125 125),(R Z2909 u128 128)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z3181 u190 190),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u71 Z1142 71),Z4090,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1824 u164 164),(R Z2566 u178 178)⟩,⟨⟨(R Z524 u91 91),Z3524,(R Z524 u91 91),(R Z524 u91 91)⟩,Z1327,(R u71 Z1991 71),Z2679⟩,⟨⟨Z686,Z3944,Z686,Z686⟩,Z1491,Z2214,Z2806⟩,⟨⟨Z898,Z4016,Z898,Z898⟩,Z1630,(R u112 Z2369 112),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u57 Z3003 57),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z975 u148 148),(R Z4038 u84 84),(R Z975 u148 148),(R Z975 u148 148)⟩,Z1695,(R u112 Z2465 112)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u63 Z3268 63),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1198,(R Z4114 u106 106),Z1198,Z1198⟩,Z1851,(R Z2616 u179 179)⟩,⟨⟨Z574,Z3823,Z574,Z574⟩,Z1389,Z2049,(R Z2747 u125 125)⟩,⟨⟨Z739,Z3966,Z739,Z739⟩,Z1520,(R u112 Z2255 112),(R Z2854 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3077 u188 188),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1045,Z4057,Z1045,Z1045⟩,Z1748,(R u57 Z2493 57)⟩,⟨⟨Z421,Z3351,Z421,Z421⟩,⟨(R u121 Z1260 121),Z4135,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R Z1901 u69 69),Z2645⟩,⟨⟨Z618,(R Z3909 u91 91),Z618,Z618⟩,(R Z1450 u157 157),(R Z2112 u106 106),Z2766⟩,⟨⟨(R u65 Z824 65),Z3984,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u63 Z1543 63),Z2304,Z2888⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u63 (R u57 Z3118 57) 63),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u70 Z1099 70),(R Z4075 u91 91),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1786,(R u121 Z2531 121)⟩,⟨⟨Z474,Z3427,Z474,Z474⟩,⟨Z1300,Z4162,Z1300,Z1300⟩,(R u70 Z1949 70),Z2661⟩,⟨⟨(R u6 Z653 6),Z3928,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1478 u125 125),(R Z2191 u171 171),Z2791⟩,⟨⟨Z863,Z4002,Z863,Z863⟩,(R Z1610 u160 160),Z2335,(R u57 Z2915 57)⟩⟩,⟨⟨⟨(R u71 Z301 71),(R (R (R Z3206 u122 122) u125 125) u128 128),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u71 Z1150 71),Z4095,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1828,Z2571⟩,⟨⟨Z528,Z3610,Z528,Z528⟩,(R Z1347 u155 155),(R u71 Z1999 71),Z2687⟩,⟨⟨(R u7 Z700 7),Z3948,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1496,Z2220,(R u63 Z2814 63)⟩,⟨⟨Z907,Z4020,Z907,Z907⟩,(R Z1637 u128 128),(R u63 Z2394 63),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u57 Z3013 57),Z35,Z35⟩,⟨Z1013,(R Z4043 u84 84),Z1013,Z1013⟩,Z1707,(R u112 Z2472 112)⟩,⟨⟨(R u1 Z376 1),Z3275,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1215 u84 84),(R Z4119 u106 106),(R Z1215 u84 84),(R Z1215 u84 84)⟩,Z1869,Z2623⟩,⟨⟨Z578,Z3866,Z578,Z578⟩,Z1393,Z2064,(R Z2752 u125 125)⟩,⟨⟨(R Z763 u48 48),Z3970,(R Z763 u48 48),(R Z763 u48 48)⟩,Z1526,Z2259,Z2859⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3098,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1054 u69 69),Z4061,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1754,(R u57 Z2502 57)⟩,⟨⟨Z433,Z3375,Z433,Z433⟩,⟨Z1271,Z4147,Z1271,Z1271⟩,(R u6 Z1918 6),Z2649⟩,⟨⟨(R Z627 u69 69),Z3913,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1455,Z2132,Z2771⟩,⟨⟨(R u65 Z832 65),Z3988,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u63 Z1550 63),Z2311,Z2895⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3158,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1105,Z4080,Z1105,Z1105⟩,Z1796,Z2547⟩,⟨⟨Z490,Z3469,Z490,Z490⟩,Z1307,Z1958,Z2665⟩,⟨⟨(R u70 Z668 70),Z3932,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1482,(R Z2196 u171 171),Z2796⟩,⟨⟨Z878,Z4006,Z878,Z878⟩,Z1615,Z2346,(R u57 Z2919 57)⟩⟩,⟨⟨⟨(R u71 Z309 71),(R (R Z3210 u122 122) u128 128),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u71 Z1156 71),Z4099,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1835,Z2583⟩,⟨⟨(R Z552 u140 140),Z3689,(R Z552 u140 140),(R Z552 u140 140)⟩,Z1377,(R u71 Z2004 71),(R Z2697 u84 84)⟩,⟨⟨(R u7 Z706 7),Z3952,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1502,Z2225,(R u63 Z2821 63)⟩,⟨⟨Z937,Z4025,Z937,Z937⟩,(R u1 Z1656 1),(R u63 Z2401 63),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u121 Z3028 121),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1031,(R Z4048 u91 91),Z1031,Z1031⟩,Z1725,(R (R u112 Z2482 112) u128 128)⟩,⟨⟨(R u65 Z402 65),Z3317,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u57 Z1225 57),Z4125,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1883,Z2629⟩,⟨⟨Z596,Z3898,Z596,Z596⟩,Z1414,(R u57 Z2074 57),Z2756⟩,⟨⟨Z777,Z3974,Z777,Z777⟩,Z1531,Z2269,Z2874⟩⟩,⟨⟨⟨Z164,(R Z3102 u122 122),Z164,Z164⟩,⟨(R u6 Z1076 6),(R (R Z4066 u91 91) u106 106),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1773,Z2511⟩,⟨⟨Z448,Z3382,Z448,Z448⟩,⟨(R Z1290 u154 154),Z4151,(R Z1290 u154 154),(R Z1290 u154 154)⟩,(R Z1926 u166 166),Z2653⟩,⟨⟨Z633,(R Z3918 u106 106),Z633,Z633⟩,Z1460,(R Z2140 u170 170),Z2782⟩,⟨⟨Z840,Z3992,Z840,Z840⟩,Z1562,Z2320,Z2904⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3174,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u7 Z1127 7),Z4085,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1800,(R Z2562 u178 178)⟩,⟨⟨Z504,Z3491,Z504,Z504⟩,(R Z1318 u122 122),(R u7 Z1971 7),Z2674⟩,⟨⟨(R u70 Z676 70),Z3936,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1486,Z2202,Z2802⟩,⟨⟨(R Z894 u84 84),Z4010,(R Z894 u84 84),(R Z894 u84 84)⟩,Z1621,(R u112 Z2358 112),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u71 Z313 71),(R (R u63 Z3232 63) u191 191),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1170,Z4104,Z1170,Z1170⟩,Z1841,(R Z2591 u122 122)⟩,⟨⟨Z559,Z3752,Z559,Z559⟩,Z1381,(R Z2033 u48 48),Z2707⟩,⟨⟨(R u71 Z721 71),Z3956,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1511,Z2232,Z2833⟩,⟨⟨(R (R Z949 u84 84) u91 91),Z4029,(R (R Z949 u84 84) u91 91),(R (R Z949 u84 84) u91 91)⟩,(R u65 Z1676 65),(R u112 Z2412 112),(R u57 Z2953 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474027 ok2474027)
