import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2476952 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 1187845) (lf 155655) (lf 155655)) (lf 7315267629) (lf 16040714439) (lf 17114718383)) (node (node (lf 1433735) (lf 688145) (lf 1433735) (lf 1433735)) (lf 12148170899) (lf 999920078253801626) (lf 139104060407996)) (node (node (lf 120407194837147) (lf 138551887888456) (lf 120407194837147) (lf 120407194837147)) (lf 8523341871) (lf 59930162520101) (lf 3178773)) (node (lf 29139809902627) (lf 12101460469257547055112) (lf 1941613) (lf 3424597))) (node (node (node (lf 73733) (lf 15301910628) (lf 73733) (lf 73733)) (lf 4228259887) (lf 1728595) (lf 8892402629997261095088)) (node (node (lf 1812111379) (lf 98967321215016) (lf 1812111379) (lf 1812111379)) (lf 3691421737) (lf 68725718556749) (lf 140754603065566)) (node (node (lf 10805813403) (lf 131956697071716) (lf 10805813403) (lf 10805813403)) (lf 141300197630113) (lf 1062977070777794724) (lf 3309861)) (node (lf 125906229469349) (lf 58829979623499) (lf 68726792429613) (lf 3391845))) (node (node (node (lf 1122313) (lf 442375) (lf 1122313) (lf 1122313)) (lf 8781505959783715651750) (lf 12544200349672429731860) (lf 1728691)) (node (node (lf 10182836931262867980292) (lf 119858847760436) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 11585104751533024952346) (lf 14967070879) (lf 1157564759124410560)) (node (lf 6375596059) (lf 13624729795) (lf 15638241449) (lf 3424567)) (node (lf 3288670247) (lf 5167996997) (lf 139104396091597) (lf 3457393))) (node (node (node (lf 1417349) (lf 16643981319) (lf 1417349) (lf 1417349)) (lf 132503030833321) (lf 8120901705) (lf 1024123)) (node (node (lf 10805747849) (lf 17046683702) (lf 10805747849) (lf 10805747849)) (lf 106115557138605) (lf 7181475939) (lf 3178761)) (node (lf 12953329823) (lf 1026930679425286276) (lf 9150666052578913616040) (lf 3162439)) (node (lf 1400875) (lf 8707854109071898132676) (lf 13503521126143666798638) (lf 3375485)))) (node (node (node (node (lf 9518817198302440767492) (lf 11275378728) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 90673421238059478307651620) (lf 7583965263) (lf 1657386792662171696)) (node (node (lf 1695919) (lf 15301640209) (lf 1695919) (lf 1695919)) (lf 4094074901) (lf 6241869909) (lf 69826975227999)) (node (node (lf 119857371906203) (lf 15704342612) (lf 119857371906203) (lf 119857371906203)) (lf 96114251527134608588390430) (lf 1603336999258325028) (lf 3162395)) (node (lf 55528357437477) (lf 128106595147973) (lf 62129722712109) (lf 3359067))) (node (node (node (lf 1122437) (lf 16107217008) (lf 1122437) (lf 1122437)) (lf 7449600047) (lf 6107586627) (lf 1007735)) (node (node (lf 82814444134824463330082835) (lf 11274977320) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 8120623145) (lf 121510666272924) (lf 140203706269886)) (node (node (lf 10805813397) (lf 131957099724906) (lf 10805813397) (lf 10805813397)) (lf 1153027620231053472) (lf 15637995687) (lf 3162411)) (node (lf 8412526040113556504708) (lf 12175328513094859710530) (lf 132507057873125) (lf 3359083))) (node (node (node (lf 7379454313395251101828) (lf 13422362631) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 62126769446959) (lf 14967054535) (lf 8523800631)) (node (node (lf 99516339626131) (lf 136351522422836) (lf 99516339626131) (lf 99516339626131)) (lf 4362575925) (lf 17114587295) (lf 3162371)) (node (lf 14966595743) (lf 46734143692867) (lf 16712016073) (lf 3391803)) (node (lf 97318121824421) (lf 7315628109) (lf 8855504637150434525356) (lf 3424627))) (node (node (node (lf 1679533) (lf 17046683655) (lf 1679533) (lf 1679533)) (lf 8855234388183685070992) (lf 2040025) (lf 8255266907)) (node (node (lf 118757994446996) (lf 125357211287616) (lf 118757994446996) (lf 118757994446996)) (lf 139101174472861) (lf 7181459491) (lf 3195149)) (node (lf 2885984291) (lf 1468216364241534982) (lf 59930565173291) (lf 3457353)) (node (lf 7181033515) (lf 7449747535) (lf 132507192090799) (lf 3473789)))) (node (node (node (node (lf 1204359) (lf 1089590) (lf 1204359) (lf 1204359)) (lf 11879686309) (lf 7583965257) (lf 132507192107241)) (node (node (lf 270353) (lf 16107044881) (lf 270353) (lf 270353)) (lf 99517816152213) (lf 68725718605909) (lf 14093884496544902529086)) (node (node (lf 1946378261) (lf 17046683732) (lf 1946378261) (lf 1946378261)) (lf 139650795946142) (lf 130307766132933) (lf 3490077)) (node (lf 88255274378863047984037892) (lf 8560262142083443769540) (lf 68726792478797) (lf 3318163))) (node (node (node (lf 73735) (lf 17046683653) (lf 73735) (lf 73735)) (lf 12819243183) (lf 1728659) (lf 1007715)) (node (node (lf 10403111059) (lf 131952670539816) (lf 10403111059) (lf 10403111059)) (lf 8120705065) (lf 8523604059) (lf 141304358969585)) (node (node (lf 14832345237) (lf 136355548954736) (lf 14832345237) (lf 14832345237)) (lf 5033730115) (lf 130857454813382) (lf 3457325)) (node (lf 10846892702916925472774) (lf 129207314784459) (lf 139104127639781) (lf 3539307))) (node (node (node (lf 368669) (lf 14630469639) (lf 368669) (lf 368669)) (lf 91880723694654925561987088) (lf 122060287918230) (lf 141303956185305)) (node (node (lf 1252017190627065862) (lf 13422362678) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 4094074925) (lf 6376005665) (lf 3227907)) (node (lf 12819095703) (lf 55531042086981) (lf 132506789388457) (lf 3522875)) (node (lf 97318121808009) (lf 14832738507) (lf 1957999) (lf 3375481))) (node (node (node (lf 647185) (lf 12080021521) (lf 647185) (lf 647185)) (lf 434227) (lf 104576584825608357357961290) (lf 1711436586065690716)) (node (node (lf 1269787) (lf 138551351017536) (lf 1269787) (lf 1269787)) (lf 1135012671898615964) (lf 15369789603) (lf 3326221)) (node (lf 11208532131) (lf 13893181639) (lf 109412288176133265261609002) (lf 3244363)) (node (lf 129204227498147) (lf 14027448523) (lf 140203907735759) (lf 3383707)))) (node (node (node (node (lf 1597587) (lf 688133) (lf 1597587) (lf 1597587)) (lf 15906349229) (lf 132505178579145) (lf 141303419347177)) (node (node (lf 1319057) (lf 16912449553) (lf 1319057) (lf 1319057)) (lf 846776247694688404) (lf 8389369941) (lf 115457101795695841518534718)) (node (node (lf 6241394717) (lf 136354072559706) (lf 6241394717) (lf 6241394717)) (lf 141300197744829) (lf 1062977070778040516) (lf 3277089)) (node (lf 99517413499043) (lf 8560262142083443769480) (lf 62129722662957) (lf 3473761))) (node (node (node (lf 1122439) (lf 11274616839) (lf 1122439) (lf 1122439)) (lf 16040452267) (lf 48933972369429) (lf 679987)) (node (node (lf 1220629) (lf 12080037940) (lf 1220629) (lf 1220629)) (lf 4228276267) (lf 69825364451407) (lf 141304224751809)) (node (node (lf 2214846491) (lf 139654620758136) (lf 2214846491) (lf 2214846491)) (lf 13356277955) (lf 130857051930790) (lf 3309873)) (node (lf 11745435815) (lf 129207314768067) (lf 139104127639725) (lf 3309935))) (node (node (node (lf 1286289) (lf 15704342535) (lf 1286289) (lf 1286289)) (lf 106114751783081) (lf 1777753) (lf 16712007896)) (node (node (lf 10671546515) (lf 15704342582) (lf 10671546515) (lf 10671546515)) (lf 8389107741) (lf 1585318752055590944) (lf 3449251)) (node (lf 1318945) (lf 125907840311491) (lf 136905372803273) (lf 3547567)) (node (lf 8560081976655523119240) (lf 15906513101) (lf 69826572574799) (lf 3473785))) (node (node (node (lf 1302673) (lf 12885426193) (lf 1302673) (lf 1302673)) (lf 3691405331) (lf 122610379350227) (lf 139104127525053)) (node (node (lf 6107160603) (lf 125357748158536) (lf 6107160603) (lf 6107160603)) (lf 8523358271) (lf 15772442819) (lf 3260687)) (node (lf 12013854883) (lf 1646665) (lf 1071986469458690218) (lf 3178833)) (node (lf 3020251173) (lf 13893198023) (lf 16040943791) (lf 3506559))))) (node (node (node (node (node (lf 286727) (lf 1089553) (lf 286727) (lf 286727)) (lf 4094009381) (lf 16040845519) (lf 9372026984762365821102)) (node (node (lf 1695879) (lf 1187924) (lf 1695879) (lf 1695879)) (lf 98968060313746) (lf 990912328639266970) (lf 1153060608667254972)) (node (node (lf 120407060603027) (lf 139651399532616) (lf 120407060603027) (lf 120407060603027)) (lf 8523341855) (lf 59930162274341) (lf 3227925)) (node (lf 55528088969251) (lf 12101460473106039095304) (lf 62129722712165) (lf 3473749))) (node (node (node (lf 172037) (lf 15704342533) (lf 172037) (lf 172037)) (lf 7449485359) (lf 6107603027) (lf 9445818464107209818288)) (node (node (lf 3422724115) (lf 11274731560) (lf 3422724115) (lf 3422724115)) (lf 8120623157) (lf 68725718556701) (lf 140754603065534)) (node (node (lf 10537361557) (lf 136354743648356) (lf 10537361557) (lf 10537361557)) (lf 869299194305052832) (lf 15638225095) (lf 3211559)) (node (lf 125906229502117) (lf 58829979639883) (lf 110016382146554406048989228) (lf 3424613))) (node (node (node (lf 9740061023700435124228) (lf 1105974) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1450033) (lf 12544182333624451366932) (lf 15168323762)) (node (node (lf 10182981046450943836164) (lf 125356405981236) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 11585104750432842235930) (lf 140202699612367) (lf 1157564759124345024)) (node (lf 6375858207) (lf 15235342531) (lf 16712081641) (lf 3178809)) (node (lf 3288670245) (lf 7315497035) (lf 139104396091565) (lf 3482023))) (node (node (node (lf 1679493) (lf 16644104312) (lf 1679493) (lf 1679493)) (lf 132504104607917) (lf 1549304248486494280) (lf 8523833451)) (node (node (lf 14563942549) (lf 109964048269376) (lf 14563942549) (lf 14563942549)) (lf 106115557138589) (lf 6778806339) (lf 3211529)) (node (lf 12953329821) (lf 1026932878448541828) (lf 1925227) (lf 3227975)) (node (lf 25841543503907) (lf 1695823) (lf 16175194347) (lf 3391869)))) (node (node (node (node (lf 1204357) (lf 12080021509) (lf 1204357) (lf 1204357)) (lf 11879686315) (lf 5436448841) (lf 13577312605488510795824)) (node (node (lf 927837191354318982) (lf 15302008932) (lf 927837191354318982) (lf 927837191354318982)) (lf 3557072917) (lf 8389369947) (lf 69826975096895)) (node (node (lf 119857371898002) (lf 16107044948) (lf 119857371898002) (lf 119857371898002)) (lf 140200686117039) (lf 13134568224772871192612) (lf 3195163)) (node (lf 55528894308389) (lf 128107132035269) (lf 68726792478821) (lf 3391835))) (node (node (node (lf 1220741) (lf 16643981317) (lf 1220741) (lf 1220741)) (lf 91277957943850287122169894) (lf 6107586579) (lf 974947)) (node (node (lf 10134659219) (lf 119858042454056) (lf 10134659219) (lf 10134659219)) (lf 4362510377) (lf 138553297830044) (lf 141304359002361)) (node (node (lf 12684894365) (lf 136355146301546) (lf 12684894365) (lf 12684894365)) (lf 1153027620096835744) (lf 16040878279) (lf 3195179)) (node (lf 1368103) (lf 120410416455883) (lf 139104396091627) (lf 3391851))) (node (node (node (lf 237585) (lf 13422878792) (lf 237585) (lf 237585)) (lf 62125695672361) (lf 14161600663) (lf 2039929)) (node (node (lf 12147990677) (lf 138550545711156) (lf 12147990677) (lf 12147990677)) (lf 4362575917) (lf 1144036915530023070) (lf 3187075)) (node (lf 10671579287) (lf 55531042021443) (lf 16712016041) (lf 3440955)) (node (lf 92919941079177) (lf 100344827939109294114947140) (lf 9298240007368015970476) (lf 3473779))) (node (node (node (lf 918828892453732484) (lf 17046757502) (lf 918828892453732484) (lf 918828892453732484)) (lf 8855301943827497320592) (lf 16711885001) (lf 1007723)) (node (node (lf 118757323341960) (lf 128655746220096) (lf 118757323341960) (lf 118757323341960)) (lf 139100905971885) (lf 1876195) (lf 3244301)) (node (lf 6644080675) (lf 13490512067) (lf 61030076801099) (lf 3490121)) (node (lf 7181000739) (lf 7449731147) (lf 17114734831) (lf 3506557)))) (node (node (node (node (lf 1335431) (lf 12885426181) (lf 1335431) (lf 1335431)) (lf 15906250925) (lf 101553901283135817486237712) (lf 141303419363565)) (node (node (lf 401425) (lf 16107315312) (lf 401425) (lf 401425)) (lf 103366241173668) (lf 68725718605901) (lf 14093884496544902398014)) (node (node (lf 6241361947) (lf 125358956118106) (lf 6241361947) (lf 6241361947)) (lf 1581121) (lf 130307766132901) (lf 3178785)) (node (lf 95119098552483) (lf 7969930299079227113608) (lf 68726792478765) (lf 3375457))) (node (node (node (lf 188423) (lf 17046741118) (lf 188423) (lf 188423)) (lf 16040468655) (lf 14698569923) (lf 1007699)) (node (node (lf 12013723795) (lf 136350717116456) (lf 12013723795) (lf 12013723795)) (lf 1405189058732671016) (lf 6376087583) (lf 141304358969537)) (node (node (lf 14832607389) (lf 138554572243056) (lf 14832607389) (lf 14832607389)) (lf 5570601027) (lf 130857454813350) (lf 3522863)) (node (lf 10846928735012479320070) (lf 120410416439491) (lf 130307900350669) (lf 3309933))) (node (node (node (lf 630813) (lf 14630838362) (lf 630813) (lf 630813)) (lf 91882494582086001678942224) (lf 118761350283414) (lf 140754200363224)) (node (node (lf 10671546515) (lf 688182) (lf 10671546515) (lf 10671546515)) (lf 4094074909) (lf 6241853473) (lf 3326211)) (node (lf 14966579351) (lf 97926681079912863791333380) (lf 136904835899593) (lf 3309887)) (node (lf 128104984289445) (lf 15906480331) (lf 69826572574827) (lf 3408249))) (node (node (node (lf 253959) (lf 12080783412) (lf 253959) (lf 253959)) (lf 3557187619) (lf 104576584825608357357961242) (lf 1711436586065690684)) (node (node (lf 2080612379) (lf 139650862661696) (lf 2080612379) (lf 2080612379)) (lf 1135011022027194524) (lf 1925347) (lf 3162383)) (node (lf 11476967587) (lf 1646791) (lf 109412288176132714901618730) (lf 3293515)) (node (lf 129204361715875) (lf 14027448519) (lf 140203907735727) (lf 3408255)))) (node (node (node (node (lf 1597603) (lf 1089620) (lf 1597603) (lf 1597603)) (lf 8707709976289488486564) (lf 941365585509941392) (lf 141303419314353)) (node (node (lf 1450129) (lf 16912621692) (lf 1450129) (lf 1450129)) (lf 103366241058964) (lf 6241820701) (lf 141304358887647)) (node (node (lf 4093878293) (lf 138553095848026) (lf 4093878293) (lf 4093878293)) (lf 141300197744801) (lf 1062977070778040484) (lf 3457315)) (node (lf 125906229436579) (lf 8560262142083443753096) (lf 68727060930637) (lf 3490145))) (node (node (node (lf 1237127) (lf 11275395112) (lf 1237127) (lf 1237127)) (lf 12819226791) (lf 51132995624981) (lf 13651140118577370775602)) (node (node (lf 46731190509587) (lf 105565196386356) (lf 46731190509587) (lf 46731190509587)) (lf 4228276251) (lf 69825364451359) (lf 141304224686273)) (node (node (lf 4228128799) (lf 139654889193596) (lf 4228128799) (lf 4228128799)) (lf 13624713411) (lf 16175145189) (lf 3391797)) (node (lf 11745419427) (lf 981897982156300482) (lf 139104396091621) (lf 3375473))) (node (node (node (lf 1417361) (lf 15704580202) (lf 1417361) (lf 1417361)) (lf 132503030849705) (lf 5973385289) (lf 8523849851)) (node (node (lf 10805764245) (lf 16107044918) (lf 10805764245) (lf 10805764245)) (lf 68723839311925) (lf 1585318751787155488) (lf 3482023)) (node (lf 4362346527) (lf 125907840344261) (lf 136905372803241) (lf 3195205)) (node (lf 1044928033423917192) (lf 14832738501) (lf 69826572574767) (lf 3506553))) (node (node (node (lf 1433745) (lf 12886089792) (lf 1433745) (lf 1433745)) (lf 417827) (lf 122610379350219) (lf 140754468831452)) (node (node (lf 6107127827) (lf 128656283091016) (lf 6107127827) (lf 6107127827)) (lf 69823350956087) (lf 15772442787) (lf 3293455)) (node (lf 15235113123) (lf 48933703852101) (lf 1071986469458493610) (lf 3342673)) (node (lf 7315234859) (lf 14966972619) (lf 140203773485263) (lf 3539327))))) (node (node (node (node (node (lf 286739) (lf 1187973) (lf 286739) (lf 286739)) (lf 7315234853) (lf 1712209) (lf 1974385)) (node (node (lf 1433759) (lf 14630469649) (lf 1433759) (lf 1433759)) (lf 1482805) (lf 999919527894007962) (lf 2089087)) (node (node (lf 120407194820755) (lf 14630469716) (lf 120407194820755) (lf 120407194820755)) (lf 69823216672815) (lf 1603340847750594628) (lf 3277077)) (node (lf 55528894275619) (lf 12101460473106039078920) (lf 68727060930667) (lf 3490133))) (node (node (node (lf 303109) (lf 15704563818) (lf 303109) (lf 303109)) (lf 4228243499) (lf 5704933443) (lf 9445818464106941382832)) (node (node (lf 5570207763) (lf 105564391079976) (lf 5570207763) (lf 5570207763)) (lf 4362526761) (lf 139103053766861) (lf 140754602934462)) (node (node (lf 12684861595) (lf 138553766936676) (lf 12684861595) (lf 12684861595)) (lf 1153027620231151792) (lf 16040927431) (lf 3227943)) (node (lf 6641602578041397330052) (lf 58829979607107) (lf 110016824881924623630434348) (lf 3457381))) (node (node (node (lf 9740205138888510980100) (lf 12885426183) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 62125695688749) (lf 12544200348022960848916) (lf 8523817079)) (node (node (lf 10537312403) (lf 128654940913716) (lf 10537312403) (lf 10537312403)) (lf 11585104751532353863706) (lf 140202699612319) (lf 1157564758855909568)) (node (lf 10805829787) (lf 8338874188302428700867) (lf 16175145161) (lf 3277113)) (node (lf 2751766537) (lf 7315529805) (lf 139104127590605) (lf 3359091))) (node (node (node (lf 1417373) (lf 16912449543) (lf 1417373) (lf 1417373)) (lf 132504104607913) (lf 16711885001) (lf 8523833435)) (node (node (lf 87970997764232) (lf 12885590080) (lf 87970997764232) (lf 87970997764232)) (lf 139101174472885) (lf 6778806307) (lf 3227913)) (node (lf 864779649745649808) (lf 1026932878649892996) (lf 61030211084331) (lf 3408201)) (node (lf 3020251171) (lf 5436465227) (lf 140203907735787) (lf 3416479)))) (node (node (node (node (lf 1335429) (lf 12080685108) (lf 1335429) (lf 1335429)) (lf 11611234469) (lf 62127843418185) (lf 1657386792661942320)) (node (node (lf 1187857) (lf 15704342545) (lf 1187857) (lf 1187857)) (lf 11363464594523139899412) (lf 6241869853) (lf 69826438225983)) (node (node (lf 1286173) (lf 16643981396) (lf 1286173) (lf 1286173)) (lf 140200686117023) (lf 1603340847750348836) (lf 3244315)) (node (lf 55528894341157) (lf 128107668906181) (lf 59930565189709) (lf 3440987))) (node (node (node (lf 1351813) (lf 16644087928) (lf 1351813) (lf 1351813)) (lf 11879702699) (lf 1794259) (lf 974931)) (node (node (lf 10403094675) (lf 125355600674856) (lf 10403094675) (lf 10403094675)) (lf 8120705077) (lf 1826911) (lf 141304359002353)) (node (node (lf 14832378013) (lf 138554169589866) (lf 14832378013) (lf 14832378013)) (lf 1597507) (lf 15235342503) (lf 3244331)) (node (lf 30239321546787) (lf 129206509478091) (lf 132507057873101) (lf 3441003))) (node (node (node (lf 368657) (lf 688135) (lf 368657) (lf 368657)) (lf 62126769446957) (lf 14966907031) (lf 8121147481)) (node (node (lf 810733704834072708) (lf 139650057355316) (lf 810733704834072708) (lf 810733704834072708)) (lf 4362575901) (lf 6376103969) (lf 3195139)) (node (lf 12819095707) (lf 46734412161093) (lf 15638012073) (lf 3473723)) (node (lf 128104447402149) (lf 14027432139) (lf 9298226494919463764140) (lf 3506547))) (node (node (node (lf 253969) (lf 11274616849) (lf 253969) (lf 253969)) (lf 1466419) (lf 1794139) (lf 1007707)) (node (node (lf 118757994446984) (lf 131954281152576) (lf 118757994446984) (lf 118757994446984)) (lf 139100905971869) (lf 15772459235) (lf 3260685)) (node (lf 6644129827) (lf 13490512067) (lf 61030076801067) (lf 3162443)) (node (lf 10994736874783114616866) (lf 7449731143) (lf 16175194319) (lf 3539325)))) (node (node (node (node (lf 1597575) (lf 12885991488) (lf 1597575) (lf 1597575)) (lf 12684992677) (lf 114912858317001) (lf 141303419363561)) (node (node (lf 663569) (lf 16643981329) (lf 663569) (lf 663569)) (lf 103366241173652) (lf 68725718605853) (lf 14093884496544365527102)) (node (node (lf 2214830101) (lf 128657491050586) (lf 2214830101) (lf 2214830101)) (lf 11806208975238779502624) (lf 128108474179749) (lf 3211553)) (node (lf 99517145063587) (lf 8560226109437932765320) (lf 68727060930661) (lf 3408225))) (node (node (node (lf 319495) (lf 1187847) (lf 319495) (lf 319495)) (lf 11745452199) (lf 14698569875) (lf 811091)) (node (node (lf 12013756563) (lf 138549740404776) (lf 12013756563) (lf 12013756563)) (lf 1405189058732654632) (lf 8523604047) (lf 141304358904001)) (node (node (lf 8117414157133615939732) (lf 139654083887216) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 6644342851) (lf 127558517047462) (lf 3178801)) (node (lf 96218610196643) (lf 129206509461699) (lf 130307900350637) (lf 3342701))) (node (node (node (lf 630829) (lf 15301640199) (lf 630829) (lf 630829)) (lf 91882494649641645356941328) (lf 122060287819926) (lf 17181909224)) (node (node (lf 1237139) (lf 14630469686) (lf 1237139) (lf 1237139)) (lf 8389107765) (lf 1585318752055656528) (lf 3350935)) (node (lf 14966841503) (lf 97926681115943859833552900) (lf 136904835899561) (lf 3350935)) (node (lf 792726454291169416) (lf 14027432133) (lf 62129856929871) (lf 3424633))) (node (node (node (lf 385055) (lf 442385) (lf 385055) (lf 385055)) (lf 450611) (lf 104576584825608357357895706) (lf 1711436586065559612)) (node (node (lf 1946378259) (lf 13422461000) (lf 1946378259) (lf 1946378259)) (lf 1564735) (lf 1859779) (lf 3211535)) (node (lf 12013838499) (lf 1630403) (lf 131407546245323) (lf 3342667)) (node (lf 95669055742114) (lf 14966989007) (lf 17114718443) (lf 3441023)))) (node (node (node (node (lf 873787397950718084) (lf 14630821978) (lf 873787397950718084) (lf 873787397950718084)) (lf 1433647) (lf 1080978823360118928) (lf 9445818464107210014928)) (node (node (lf 1712273) (lf 17046683665) (lf 1712273) (lf 1712273)) (lf 93696104730988573316399126) (lf 8389369933) (lf 141304358887615)) (node (node (lf 6241361941) (lf 139652607492186) (lf 6241361941) (lf 6241361941)) (lf 106115557105825) (lf 1044961022799544484) (lf 3178789)) (node (lf 99517413531813) (lf 1663051) (lf 68727060930605) (lf 3514795))) (node (node (node (lf 1368199) (lf 12080021511) (lf 1368199) (lf 1368199)) (lf 16040452263) (lf 46734814781461) (lf 1859795)) (node (node (lf 46732801122323) (lf 109963242962996) (lf 46732801122323) (lf 46732801122323)) (lf 11585104751533025017898) (lf 14967070927) (lf 141303956250817)) (node (lf 6375612447) (lf 14161584323) (lf 16712016101) (lf 3424565)) (node (lf 783718705347707014) (lf 1053955576194228418) (lf 132507057823949) (lf 3408241))) (node (node (node (lf 1679505) (lf 16107044871) (lf 1679505) (lf 1679505)) (lf 132504104607919) (lf 8120901717) (lf 8389615723)) (node (node (lf 10134659209) (lf 16643981366) (lf 10134659209) (lf 10134659209)) (lf 68723570810925) (lf 1585317652275527712) (lf 3514795)) (node (lf 4362346525) (lf 918844288368394372) (lf 132506789159081) (lf 3227973)) (node (lf 1044931881915957384) (lf 15906480325) (lf 69826438324303) (lf 3187075))) (node (node (node (lf 1695889) (lf 13422362641) (lf 1695889) (lf 1695889)) (lf 417811) (lf 999920078253867210) (lf 140754468831420)) (node (node (lf 10404368998033204142098) (lf 131954818023496) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 69823350956063) (lf 1876069) (lf 3326223)) (node (lf 8338730055520019054755) (lf 12101460473106039095364) (lf 1062978719843958954) (lf 3375445)) (node (lf 3288703013) (lf 16040714443) (lf 140203773485231) (lf 1089543))))) (node (node (node (node (node (lf 548883) (lf 11274616837) (lf 548883) (lf 548883)) (lf 7315365933) (lf 62127843434569) (lf 1657386792662171728)) (node (node (lf 1695903) (lf 14630920282) (lf 1695903) (lf 1695903)) (lf 33538661834773) (lf 1810525) (lf 69827243532351)) (node (node (lf 86871888846994) (lf 15301640276) (lf 86871888846994) (lf 86871888846994)) (lf 69823216672799) (lf 1603340847750594596) (lf 3211543)) (node (lf 29140078370853) (lf 114912455614661) (lf 62129722712141) (lf 3277145))) (node (node (node (lf 565253) (lf 16107044869) (lf 565253) (lf 565253)) (lf 7449468971) (lf 5704933395) (lf 9445818463007429755056)) (node (node (lf 5570256915) (lf 109962437656616) (lf 5570256915) (lf 5570256915)) (lf 8120705079) (lf 139103053766813) (lf 1153061708313116862)) (node (node (lf 14832345243) (lf 139653278580836) (lf 14832345243) (lf 14832345243)) (lf 1153027620231151776) (lf 16040927399) (lf 3424553)) (node (lf 8412490009117514285188) (lf 12175256455500821782594) (lf 110016824868412175078228012) (lf 3506533))) (node (node (node (lf 13490266249) (lf 12886007872) (lf 13490266249) (lf 13490266249)) (lf 62125695688745) (lf 12544200349672429617172) (lf 8121147447)) (node (node (lf 12147925139) (lf 131953475846196) (lf 12147925139) (lf 12147925139)) (lf 1548349) (lf 17114587343) (lf 1157563659344281792)) (node (lf 12819112095) (lf 1613893) (lf 16175145129) (lf 3359035)) (node (lf 10920688686960707141640) (lf 7315497029) (lf 139104127590573) (lf 3391859))) (node (node (node (lf 1679517) (lf 16912539772) (lf 1679517) (lf 1679517)) (lf 7084346957107568115856) (lf 1777865) (lf 1040507)) (node (node (lf 972865490509791368) (lf 119859653066816) (lf 972865490509791368) (lf 972865490509791368)) (lf 139101174472877) (lf 7181459523) (lf 3178765)) (node (lf 1335331) (lf 1630279) (lf 59930565173323) (lf 3424585)) (node (lf 7181017131) (lf 6376005711) (lf 132507192090831) (lf 3441021)))) (node (node (node (node (lf 1597573) (lf 442373) (lf 1597573) (lf 1597573)) (lf 15906218155) (lf 7583965261) (lf 1657386792527724592)) (node (node (lf 139273) (lf 15704662122) (lf 139273) (lf 139273)) (lf 103915996995749) (lf 51133398294605) (lf 14093884496544902529118)) (node (node (lf 2214830107) (lf 16912449620) (lf 2214830107) (lf 2214830107)) (lf 105565935485086) (lf 128108474425541) (lf 3277083)) (node (lf 88253503491431971867082756) (lf 128106595131529) (lf 59930565189677) (lf 3490139))) (node (node (node (lf 1613957) (lf 16912523388) (lf 1613957) (lf 1613957)) (lf 11879702695) (lf 1728707) (lf 974899)) (node (node (lf 12013707411) (lf 128654135607336) (lf 12013707411) (lf 12013707411)) (lf 8120606761) (lf 6376087631) (lf 141304359002305)) (node (node (lf 12684861589) (lf 139653681234026) (lf 12684861589) (lf 12684861589)) (lf 4765294659) (lf 16040648871) (lf 3309867)) (node (lf 30239724216359) (lf 120410282221763) (lf 132507057873069) (lf 3457387))) (node (node (node (lf 630801) (lf 1106004) (lf 630801) (lf 630801)) (lf 62126769446953) (lf 122060287918278) (lf 206716307161176)) (node (node (lf 1237015) (lf 12885426230) (lf 1237015) (lf 1237015)) (lf 8389140541) (lf 6376071249) (lf 3219847)) (node (lf 14966579355) (lf 55531042054213) (lf 136905372803301) (lf 3506491)) (node (lf 128104984289447) (lf 13758980293) (lf 9298240007367613317292) (lf 3252619))) (node (node (node (lf 385041) (lf 11275477032) (lf 385041) (lf 385041)) (lf 3691421747) (lf 51133398278171) (lf 2072701)) (node (node (lf 118757994430600) (lf 136352327729216) (lf 118757994430600) (lf 118757994430600)) (lf 864795044384964764) (lf 15369789635) (lf 3293453)) (node (lf 87650737709102135901454371) (lf 13893181639) (lf 109412288176133265261609034) (lf 3195211)) (node (lf 129204361732267) (lf 7449862223) (lf 16175194287) (lf 3359103)))) (node (node (node (node (lf 1335443) (lf 13422862408) (lf 1335443) (lf 1335443)) (lf 15906218149) (lf 132505178595529) (lf 141303419363537)) (node (node (lf 1187977) (lf 16644186232) (lf 1187977) (lf 1187977)) (lf 99517749035156) (lf 6241820749) (lf 14093884494345342271550)) (node (node (lf 4093911069) (lf 131956025983066) (lf 4093911069) (lf 4093911069)) (lf 106115691421857) (lf 130307497435301) (lf 3244321)) (node (lf 125905424130211) (lf 8560262138234951729288) (lf 62129722662989) (lf 3440993))) (node (node (node (lf 581639) (lf 1187975) (lf 581639) (lf 581639)) (lf 12819226795) (lf 48933972369477) (lf 811059)) (node (node (lf 7748434236364146507923) (lf 139649252048936) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4228358187) (lf 8523603999) (lf 141304224751857)) (node (node (lf 1302559) (lf 138555109113976) (lf 1302559) (lf 1302559)) (lf 6644392003) (lf 130857454583974) (lf 3211569)) (node (lf 11342766243) (lf 129207314800843) (lf 139104127639757) (lf 3285391))) (node (node (node (lf 9887797121271134814212) (lf 15301927012) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 106114751783085) (lf 122059885166742) (lf 17181909208)) (node (node (lf 1302679) (lf 15301640246) (lf 1302679) (lf 1302679)) (lf 8389107757) (lf 1585318752055656480) (lf 3416479)) (node (lf 8191210140627843104918) (lf 125907571876035) (lf 128108474212521) (lf 3408193)) (node (lf 1044931881915957412) (lf 14832771277) (lf 62129856929839) (lf 3449251))) (node (node (node (lf 9961593105864873607174) (lf 1187894) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3691405347) (lf 104576584816600607743361050) (lf 141304224653533)) (node (node (lf 6107144219) (lf 119860189937736) (lf 6107144219) (lf 6107144219)) (lf 4362592311) (lf 1859747) (lf 3244303)) (node (lf 11476983971) (lf 1695943) (lf 1071986469458690250) (lf 3440973)) (node (lf 128654404575394) (lf 16040730831) (lf 16040943823) (lf 3473791)))) (node (node (node (node (lf 1089541) (lf 15301640197) (lf 1089541) (lf 1089541)) (lf 3288719403) (lf 1080978823360086160) (lf 9445818464107210014896)) (node (node (lf 1204243) (lf 17046839422) (lf 1204243) (lf 1204243)) (lf 4362526773) (lf 8389369885) (lf 141304358756543)) (node (node (lf 85837127663781805736280084) (lf 128658162139236) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 141300197728417) (lf 1062975421309026468) (lf 3227941)) (node (lf 125905692598437) (lf 58829040083011) (lf 68726792429645) (lf 3375461))) (node (node (node (lf 1630343) (lf 12080701492) (lf 1630343) (lf 1630343)) (lf 16040583343) (lf 12544200349672429731908) (lf 1859763)) (node (node (lf 46732801187861) (lf 12080283700) (lf 46732801187861) (lf 46732801187861)) (lf 11585104751533025017882) (lf 17114587355) (lf 1157564759124410608)) (node (lf 4228112411) (lf 15235326147) (lf 15638241481) (lf 3359031)) (node (lf 1384489) (lf 1679437) (lf 132507057823917) (lf 3441009))) (node (node (node (lf 1286277) (lf 16107233392) (lf 1286277) (lf 1286277)) (lf 106114751766697) (lf 66526426865737) (lf 8389615707)) (node (node (lf 14563860629) (lf 16912449590) (lf 14563860629) (lf 14563860629)) (lf 68723570810909) (lf 1859683) (lf 3383707)) (node (lf 10625612834976808796176) (lf 8412634141899923931268) (lf 136904835670185) (lf 3342661)) (node (lf 1044931881915941000) (lf 15906611405) (lf 69826438324271) (lf 3219847))) (node (node (node (lf 1302663) (lf 13422960712) (lf 1302663) (lf 1302663)) (lf 12148170915) (lf 999920078253867162) (lf 140754468700348)) (node (node (lf 87421711769747) (lf 136352864600136) (lf 87421711769747) (lf 87421711769747)) (lf 8523341879) (lf 59930162520133) (lf 3522835)) (node (lf 1351717) (lf 99135164195684672269221896) (lf 1071985919098699946) (lf 3391829)) (node (lf 4094042157) (lf 14966972615) (lf 17114718415) (lf 1106053))))))
set_option maxRecDepth 524288 in
private def p2476952 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1dfc3d0879709ae04ec03b86f30d961b9c3d2853b0a8a222c43f84e115020d3c4c38a69088e081408a80568f4b027404d86250cee188236fc09d01361adc2a186248ca7027404d87ef0fe61b7c36b879f0fa22b2444b86b70ca6222c2a789b48ca7150c27085630f4a194c53a8a770a152b2622e864e9587121c5618876958b199c3474aa58cc62a92561c89f110612b45618667113d2b0e3248ac5112e11743278ac30fa12b1e4f3864e958b1924560887f157a1e4c561c6df0fde1bf2560c09d012e0dcc2a4846507312afe2328658957b116c20884d48e831f5c3a04abb8ff21b7421f4ab994da21ca55bc09b01320a9c4c8887a956b026c04c899095670be43494ab180ba01642554aaf80b620140ba81a492e720dc40284f512e5279e4f387d4955b0a544394aab8b061e944494aa9849e1822553c34f087d2a962e9868e94c710d408347a58b16298c35b889a8db711a444b888f1532220c05c84e108b2119c43f834f130e1e843d286d70db61f4c3c18443154718b43274a319462141a3b6c057074e1db43734aa1946e225a54fc7ef0dbe1e7c2834a9d89c2141a54dc6ad0cf92a665488469112d281e1a78a06929b25343d14a978a9621ba54ac4110c0d2a4e208860e9523116453a86d70fa62a32547c87b054e21da546c64f1517191c43b4a898cba162c3394a7b86ea0d1253aca7510de29ec542ca85112d2a1e212842712bd2a1615488768c27184c30c8532950709fc140801c950313842c683510a0929ee3d0888f09c229dc28285810b16160c44d8a7b112529fe2a186b70ca929f605c829694c7027404d85810b06298a53dc09d01361adc2a1862694ef119443f834f110529d63d0817f111e026c04b8a7514ee077a53cc4e10b06141253bc4e10a8e14142c1889294eb29d444746cd8fbe1b3253ac5030f4205fc270809b012e077c2a6887f14d2220a37ac6f500ed0f0e2b9857107860e9a4c9c09d01361ab44c94a738b0629a2538c54d0a6129be373805694db0a8c43b4a67895a12c4533494f929e1f52535c2d50ce929a61a7850494cf11f44434a6585aa19ca4d9c9b30a091b2636586c894c7189c44942db85b619d2530c53b1115297e282894f0f45274628289b1087d1ee621689d08bc301dc2f086fb0f221ee252ec1e703d611cc23880f701f60e941d0895e94b70be434a476d8fba1db252cc33b079e0d8a52bc4e10bc624aa3c2c2e90f0929561ec83d50a31294e0dd853494a317bc0dd8532949f25c41dd4a2786ee289a526c3db06b9292e00d83750a6214d42f781bc94930f6c1b14a478bde1892522c4eb0a39290652085c30b8225940358a4385d219fa520c67b0cfa0b9c4b24a3f885a121423e84570162129c0834965894e259251ec30b0be61a9a51dc2e5052928e61b88530946f19143274a358a8a14ca4f0c12d07be2782519c265064928c64b7864e945f19945094a2d8fea28ae4ed864e94531f0c3b4436f86de1152513c5ed0a6128962a38620944726b43e94a21842a01aa50fc4f30a6128762348656943719c450cc9a90fc1285e208845b0709285623486589427192417d869293cb0f9c4f24a09804e008c50446fd85fe1a4a36ac0770daa1bf2508c2d5057d283e20884da941b09fc27b864294171dfc3f28794941312642234a0788220e12502c6db0ed20e02501c5bd00d52806172867e93ff16a431047278fae1c9a4fec9a90f3d27ee2a5865893f312d434b49f78b8227824fac94d0f0127ce26389f18bfe1a824f7c3730a6127b634789eb93521e4a4f4c23b0115279e36c879692cf259c3f749e587d21a3a39dc7e50e75278e3f287a093c3170c03549df86e6114a4eec5490ca5276e36c87d48e131f7438449d98abe19624ebc69307de1a42385c7df0e152756132832893a70b3c33a49d1897a0edc24249cf8b8e01aa4e6c6b31397152c32a49c98bd61a8a4e3c7d3138b1f943f149c389d614f42984995804e008c4ca49c18a7a19624dfc4b10d2526f626084569377099419549b98ba214ca4dbc3b9090926d62dd86268f0b0b9c03546dd8dba1e124d9c44313631e943e18782935f1d944d6c7e50efd26ae3e889a98fe21fba4d3c7d50fae1efa4d2c4bf08ad268e24586748e4b1f3c39249a18d7219523a3c6df0e8d267e357867a933b1ae432b499b8a7a194a3b5c6dd0ed526662d8867c932f0dcc29a47638f9e1d8a4cac4230885264e2f5862493230b94195498f8a8a14da4c6c6af13170b9433e498987b601aa4c3c34f0a1125c61e88970930b147428d83dd0b7e01aa4c1c51d0a360f741ae4977880225da4c0c6010802022a4bfc4e10b0615c24bec5e30afd25ee322869092f313842c5856e8f531fc43d44977847e022a4bac6b10d4125ce27b801c92e30f4c33d496f8f421f943e9495392a600224b6c7d90a0a25ae36d87a492d313cc32149678dbe1df24b2c4a500d5258e2bc857f04320f4c03546f58dea1ba602b86cf8d9e1ba2364c6c90011258627c83b90af9257e00480570d921f74373495d8fe21cfa4adc5b90b6e01aa4acc3b7098611f24abc64905fe1a424aac373089d254e03b86cd0fbe1bd24a8c6f500ed253e338894d8db21f9a4a5c33f067615da4a4c1b70a69251e15688ce928b233c4a1c2b11145250649f88cf055a22e249fc2a3054e22ea49ec02b015a048c083807900d5) (q (ReplayFast.packedGroup 6 0x1e743c742098f8608220b7c7c302dd18ee3e6863a8df71f2431d46f98f8a18ea378c7cb0c750f2e3bb83ca84571ccc11542098e6208220b7c71b02dd047e388811e81531bfc05440778df601da376c6f900ed015e37880568dd71bac02b46d38dda015a004c6d300111b46368800894bb19ac52e47a38b2a1e8a525c0151495278604c89e095eb191457a4a418d762902183c649060d2d662768b5894b7199c52d4a3d8d6a28f2528c4f714a1294e27b8a52930300fc4c040d1806603424bec4f312f9094e049825284ab024c12a415f8122057a061c0230185255e333895684a3024c128418f804a063a0c8c025032106c601a81b0836700d40d94369806e0da21a9c02706a501160108044808700840214413812a104a060c02301812dbe32d897a92f319744bc4abf8aa62afa5a0c20d16812c5604e8b1493ff14ec4ff4a4d805e2932524c02f1491107e04e841e86c300bc1b040498072012220dc09d0835107604e841c819b00ac0664269813609a2133c09b04cd25de01f8976837b00f40de435d805e0d72135c09b04d5059604c816486c700bc1b1435f805e0d7a1b2c02f06c906a601681a8834f00b40d341a5805a0692584c3cf161129660178a5896db011c0764b6b876e11f25b4c7ef0d212d9e2d5867c96cb058c1954b638c3e0fdc3134b61876e13cc2fb857696bf13cc29c4b5d885a113a3d7c7c30f5d2d6e02380ee8e7b1f5c39e47ab8fca1eaa5acc5b30aee0f3c28c47e38fc61f4a4f0c67d13c219fa379c5ad0b5e01aa1aac6f300ed0cbe1c18385065e0d525abc49f05be19d2183c30716ab12dc34946ef80ae1e443774b538c6a14125a8c65d169f16143394b4d891624125a5c61f07b21892596cb2d0c0d2d2632d86728d9b1b340044b47895a115a367c25100ae1b3c39b475d8f9e1d725a2c373143d1d6e3ef875a9687160c4844b4182e606a259fc04701c92cf63f786089677197c24586708fc71f943f1867295eb12c457a4b3986d6113a59bc4bf0d512cd62168642966710141c94b31858e19ca597c5950ce52cb63398b2b938a1ef2594c35b0a312c9e2c08578940716fc5014b258cba25fa3b0c7dd0ec12c8e13a82ff057d2c864ab8691163f0be44674b1d80ce01942e44b1b8fce1e5c24f8675022e135a53bca7712ad2c66033806905dd2c5e16788ea9307260c017851c962b0f6420d4b1385ca0c3a2adc55b0ca92746211845b13a11f1e3e3863a96230d3c47b4b0f832e146a4d7c43f135e0e024f4c03d13d12c3622d8423154d2c2e0a884568de71f743794b0986760ef255bc6af156e21da583c43f13621422582c6ab0d412c0e32e858b0ce12bee32d867095ab093c30749ff813a026c2f189fe95a316541a78ab18ce224f64fa843e8f031f5c3c047a38ce22534283473f8fae1e8a059c73f112e11a405946538d56195a059c17b15aa1cfc44b842d089e114404c809700b60164402883700ba196432980b301de033413f893d003a0d042424aaf8d66195a3b3c7d70ecd1cfe39f8ab09523027404d85810c46189c2f1853b111e162c445473f8e7e224c4c8c09b013221dc15382a310f621cc35d89908f43198c348473f95f6116443b86470e7e193c3e987e50f4213ac44584f3152128fe2e9876989e6223a39fcad5085a1da4321817b15aa21dc3238ab111062bec56487d30fa21f943f887a10e7e21dc2168457019e02cc03c8ad1003609b4323809b012e28fc14183b91522222c557829d055206ac43781a103a92b464028837003a09fc1518872955f0bfc56882f7113e1abc43d476990ee191c56a8ab111062bec22c842d02f6201403e805d06ce0dd41b9835d10fe104456487d90c861f0c3b4837d069e222c5418b01090a0ef42d885190a3e15045574b0180f2016457fc0b5020d2bee57d889b15aa10b40bd848710ee191c227837310fe2bfc327845f11052bfe216844f06ea1f4c3f287e3159a223c2798a8314d621ca541c805106e2a0c3214afb90ee2bec04d809900f601e415382a310f621cc1728afd86220c8a57dc87715f60a9c43d4afb8d5e2ada57cc5f50d412bde3568ad295eb199432789ab0d1d2bce04e809b0b02162c31085e3111d2bc60db853295df1fdc30687c18f861f02576c4eb0a312bae208837c95d307d42be4ae788be2b963278a23087d153e2a7862695c713ac0d085410a392b8629d862695bf0be43484a9d8b062a72548c88f0b062a4454e4add8a82146255bca6d156e21ca37bc6f700ed253e4a7864e95b72b3456cc9c70c9d2b5e29d851895ab016402e84a8953716ec54d4ad38bd61a824f5c9eb09ad2b4604d809905ea0bdc194887a959f1f6c26e879b8f3a1e6a566c65d0b0a19c2565c6610ce929ae3308a6a93a719844e94ac7911e17943114ac38ba216043114a778c0e1fbe3f787f10f7529d650c8674936b286434747d589ae19d43d2c9c50f291dfe2308ac70dcf104423084d48dbf13ac32146d9856221ea329c5230c8505ee02e805902f612fc254417b9562220c256805d00b212a423d8ac31126194c2d5809d013605ec2f1862282f71b642d5807b00b618542bd857702f607d236cc5e30f491b5e0d081de8ca7227c36b8653111d1b5e3228a7f112d1b2e2a186548ca7227c3318487106a200404686530d1e1a4c2e882290bba1b7c44b845d15921f4c3ea86d70db2) (ReplayFast.packedGroup 6 0x2d5c339849d09322064440884d121616742ca8b9d0da6241c2ec87190d1e1fe43cd8bf708b22702622c023004a0a323c3c0930c19118e37689e50f0e1cac2318c45185d312604a809109b1311e53587a509a92dce04a8b72988b01441388115021e0a34161818103d9118e26c84d70822118a621c0eb01da04a40b24bd997b22fd45f988b50d723106452829f114530fe2a489ee8f9f11ac3e74bcd92a21bb424b8719179930f6208860c97b32f6461dc2a111bd2f665fa8bf30d720aac15088ce85a309c41688bd898730bfc46f4b218cce2c82618cc3108f930de2d4851898671c0c061448d891a30ca61ac92b09c2248a619c0f708e530c60a78482979b2dcc5e64c2f82be1bb438c447588ea30b61ce85769857233c35d88da985313ac29f89ee984f16c43404bf782be2dcc26d4bf397e62fda612c4f30b62147a5dbcb73176d2e7e16b867303f60af25c2c5db173d2796181830112a10fb64f283ed07050f163498301060619d433884d517d60b5c1e286f485771f9c3f0871b08e611c407d82bb07d62e1437d4c23879a106a610c87300220054009878892ab11944aa4b4d89322d325c4cb9917d6135c1aa81151711307e24584b114d628643494c1d8e1603f23b9c0130ee5306e14680a101853066009879c881712742054c1785fe228a60ac6e9182625425ecc18705190e7e180830304e20b5425a868d0dee254436886e917b20e7c2c884e70add304e25a8beb13ca12745c784da982315a40f64c0f84e21f9c3f0873d0df61d1c15f82bd02da15b40f68051030e03f405e828c981b10b44aa4c0b817e0a32604c427017a11025f5c4b517d52fd65fa8b81143a2322603c8c50ba6231a2e3c67f0cfa171c4b24c058a8a27ba601c4e509c61b32600c425084e1b325ffc4ed0a352ff61ba898297f705dc0fa4bf991e60bdc4704bf5943a2fd45fbcb8111652fd650e8bf385420abc46e49df88ce277a5f8c0f108fd2fbe1a7843f0c6a261a5f6c3350e912fae4f284d4960311fc580864297d30d3c2864be79242174c48f4be591d6174c4764be38c12181c1238b7297c3062c2834bdf884a139c37d4bdd89f607c42bc4bdb802a004401e4bd98e161cac0f682c317af028407e4bd189d616a45e84bd589da16d428f4bd389d62f4629d851a979f0dd429c4bcd82be13625e5c2ab11c92f264ad867c978f0dcc2a28bc58bc614c25e1c5d312ad2f0638887fa892f126c24b86e8887b18d421e8508977f0cd41a949dd88ca27724cdc46913352ef621284270d912eee5c088c8885710ac36845a58b4a015c3da4bb98822174c3034bb782be13725dac40509a9102e20584d4976705fc28d4bb18a3a146410b81a494ab295420d4baf9252104447d4bad8f3613525d5c13309512ea62448440974f1c0c3864ba58fe61a3a5d1c24f15252e861f9841a973f091c3064b9d86060c0437a4b9b81f6257a5ccc0950122136a443c887002a0044009876e972f13842fa8908972b1c6c3d48a5d0ae12e4e333866d12392e4637e87490fe52e3e0af86d30e312e3624b8351087d2e2e3688770970b138c5c24b898e26057a5c3c4230912135426b89e50dda1c640af810f022a11cc22087810f192e16272895297071d441d44b8197020aa415788b89703228415188a296ff199c4254b7d83de15ea5bdc48b12312de626384c900292dde1fa83ff07312dd642b834308a52dce20784090de9271e4e38a8896e323642c588d6968311844534b1f8c9e191432388e09497122c48e486b847208f40be4867837614e2431c6f30aed217e04483fb10b715fc10781f490af00fc01d845290a7122c48a484f85f20bfc467484b8d261bf458f483b9076211e497858b124d210e37e88db154a236241fc14f020d20ee4978837124d1b6e36d888a906f13842824805900a24a42c589208dfb192437e482f8806132c0a9852508a500ae016802b052d20a627d882584fe190a30ac6150c3215da40ec4f50a61205e14a829b04fe069a024c097009120162c28595123d1ffe10585788fe3198453586710b2a230a3f2c067020d1f7e016802b05351f7601f803d0a711f5e14b8295042a069a3e7c5490cb11f361dc83448f97154c32c420f8aee083c2bf47c989ea292a00ec82900391f1e40d87c68f8b20543e247c390221f0a3dbc82f0f6d1e76416879c8f2320cc3c8478f904a1e3a3c5c8170f151e2640687888eef20843bb477390121dca3b7c81d0edd022e402808a8eab20143aa4039805200e2047c02d168101260148048808b023c0224043811e010a022c0310089010e018804281171ffc0454015802a022a009c01301150046008808a803b217c00e47c7909e00723e2c84700391f0e421801c8f6f219c00e479d90c600723c8c86b00391e3e42d801c8f17212c00e4789907e00723bbc85700391dce41d801c8edf214c00e4755906e0072040c081003901fe03f801c807f00fc00e403d807a007201cc0390039020e041801c807700ec00e40578eaa015a004c755001101de3c880768eb31e443b946ed8f6e1bb2369c7b70da51b463e786d08e3f1f3c38f47038f9e1c0a372c7cf0dc91d463ef876e8e571f7c39547298fba1ca237dc7d70df51d263f287c68e671f943c547318fca1d2237cc7f10df11c6e3f8878884571d6411540a98eb202a2388c7590ea1047e3ce811e8dff))) (q (q (ReplayFast.packedGroup 6 0xb943db82c71896206c3f989d70dfa25ec13686410c7e200c3fe802f003e00b462686750fc21d1c59182bd01e20504113847f12a21dbc07d84230df2300c2b688210f1e16a428f4c4d801e003400587df05ca12643db481b801e003400586670c82271439886751646121c078847f103612443b74c4b8cce003c006800b10221f7c16384ad187e0b943db86fd0fe6271433a8c498932206a61fc00f001a002c030879d15a730fc408408b801e003400580610f3a204456984c70992022c2f986a3061630fe15388149837312c4084061983620343ef8c3f00c23122625c2f505fe20cc35186a50be617c4264808a80c3018402f86b70d7a0bc2624c6cb187f003c006800b187e1f146248a9d1065312660d880d0016003400787df187e1f1417287b70cc20b1c40d84990cea1f843a389a900c6017c25588110c821bf459184ad096203c423f876e987f0c4c62488090a9630fa624c2a51021311629885350bde06f2620c4e309ca1b2261fc061005200b40ed81df045e09aa60dca1510220a842a58808982f138c272895e982716ac2bb4c118b02165428f8820981f1be43f04c0b8bee216a5fbc00d00160b941414bf5829205925f9c21705252f662da85b300d52f3603380650b9915662ac839a97970bac176806a931319f433d82eb05da2622510c67d0cf6146c0998a20978b068428d4bbf89c2174c2828aa91777278c3de4bb789e62f125c4c2dd0b4219ca5c3c4e504e61d22577c4c70bfe1aa254ec6b31439216e31f885a93fb004c00a803a939f178c29947f1884611ca3e5c16903f207b20b5c16b03211e1e249849517391dee3f0871b08e11b7638887ec8c771b7431d475b84320bba1afc38906720d7a393c18b15391c9653c871993fa2a92381c7c10c0d1b5604a878687db199c180839f8bb61a4219ac5c5139d0b4613882d318150aee5fa81e511420aec16886bd06690b4615d833703ca23343338871107a202c45088c707da12b425884b7096a23042168955117a1044168839f06aa15ac3f387e90fc21d043e089a90d2217442e988c509e611a445c844f08a209d41ba8377019e035c06a829d18421e240e081f3164e183a1cfc5db048e0e7a2b5c463099e29bc24e859b0ce1133e24f82d90ce90fb619b81e50576233426783ec8aa711a44e043ed8cce231c34987f90f360fb4208855308b622fa2a9c4d5093222fa267c1e505a22332231c2d70873167433943ed8cce22f416886930fe6271445f8499157e1fc219bc1e517ea232c15d86b9066d0e7e5778690866f228419ac8bb054a22e2168c2ff11710aee5dd81e5808a22dc0e3c2a111c106063d284d882db1b943754055884610fa028c16d182101165f9866704e22fd45ec866f05aa011443688391152126453587e70fc21e043a389a9182e307c15f82bd0d26275c3488141044e12b44a8870b00a222ac21685d101e222a42e988af09e630fc23f8485114e0f44255845b021a302407e405191621af4620404597b20b545f9866704e22fd40228c1f00a21af45e5849914d61f9c3f087410e8e26a415f869313ae1a440a0818100aa06ce43c82a510e901463338c1f05aa09c402884b7096a014c24c8a6b0fce1f843a089a90d22060402a8187854221d20c0c033006a0a74420405584e21f843a382bd044e0afc3f3873d188a01dc37689510e5e1c3c6078427180203f40c08c0a80a70a84469405185aa199c13886930fea1fcc3fc873d138a1cc43cd8c4514d62d5c33982bf057a2e7c624849d09322d342c081e10dd6242c38185850b2a242448384ed12c215f41d8805102fe306a028c51b0a3e154c1ae4045909e0bfc35e804507d2234c43a884105fe12c446d827105aa29ac3f3873d188a1f843a387e90f821e0434684b506020c0c33389e50dee1c2c02880bd017e03f416180530b3a092c0f2860b18021b4426786fb066a10fa029c27114d61f843a3866705aa0c0c05f84b513ca1c2c25880bd01fa0b0c18086ed0e321f9c39e8c450fd61e6c3f487af05f20e7c5db816d08721bea028cc45051a070c0c0818b1802110422c84cf08b618343e5404585aa199c5fb87e10fd626a43cd868f0ba23124022848b00a2213442e8aa5157a216442484f3187d014633387e113521a3c13887e70e7a31143f5879b0e361d1c17c83010606192c0288b870846116422d848d05761bec2388bcd189a0cdc2b5805517062792028c6670d1e1cf417c83010606242c55285d908c5011617f884117ee1fac3cd8c490cce1f844d4868f0e8e1f9c39e872705f20c0417f830305aa09c4029805100aa061c16883ed1712313c05e845b0eb6279436a86f7185e1c2c3bd86e50e4a136407e804508260b0c12581e50366071a3adc5d911b50fb617f83e98932234a029cbf70fd61e6c62486670fc226a4347827105aa1f9c39e8c450ece1e046258c4f07d2014c05f828d038a06040c583ed0eb627945f5845918991d6e3c0875b18021bec5df844487db199c22d83ed088230044f243e98cce1a3c13882d50e7a311417c8301060631446098459179a062c14680bd08721bec601871513ca057c1f484d89827304c61784d6979b31345e687ca98a3116c2058c14989f0bfc4694c4b893e312a624c88109323122626c5d90f9724843e588fc9897127424c8b9d0bb2242a5fbc2f906020c0c16a866714d6) (ReplayFast.packedGroup 6 0xcfc1b143438c7a01ec03c807d00ba12b422784510962299c1a18887077a11fc27d80b10ea93246275888b0b061da2533c63d14cd323e208834f0c0e2eec2824ac7813a026c2c0858b158d08ae02d84eb09e602cc163805d05aa226c33f86810b921aec164887a835f0c142ed8247035e08aa0ecc1b703b1323616788ce9917099430f4c638a82318a644c2e912b5321e2c1856e990b18cc22f8aa699030a5c149812f1901320e13f84f1052e0a4c28d851d025e0f74640c21900d50886110839e98ff19c433a859b05b229ba63ec6ff0ff131ee11f8311010e180a63cc4f10a3d31de21a84c1020a11fa215c3df026601aa214c429085531d64ad82ed0cfd31ce2a38c71837214ca637c6af13e631ac63384c918db0c343524c6b8d5e1804634c30b0d452e563348b9498cf21dc0098011002a1f0a42dc28109e609fc3ee885b07a60cec1a085310a7206f45718c638a8e173a62fc0570f6a168a5edc15d0936135a4c4c5f50a61002e00589889797002c5e549fd801627f219ac00b06692f660058bd89793002c5e44a21801628822e3c00b0b8d2dd60058bda8103002c04048638016218a03fc00b00fd00ee005803a8107002c041403d801600f242bc00b10ad00fe005803e9667002c5ba49e180162782501c00b14051bce00586f293ef002c4fb478580161e12520c00b148125960058964930b002c4c2406b801601aa4b1c00b12c5256e005895a8e071c0c3ec4613879e0eea308c125020d09ae0058b330d5e1e4435c879d0c8a184c00e807f01021f0c188826b0c222d1c631878f0ba6317a632c63d08ad1f7600587dc98c71e443ce864509e615e42e88c5f92ae26ac62f4b47841a07d2308c00b16661abc35c879d0f861e4433382e50c8a00ec01f82930c82317c3e889a9168e1bf21bdc00b007a00fc04080830c0614e2135cb330d5e1e4417286110526002c59986af0f221ae43ce861305ca02043aa826b0c22085c14a837b0eee068419a826902520c8a599c00b1666184c17280810eaa280433e826b04260f7c134806b0b9204c45f9c1a105352cce172867f00160b94195875516662f24309867d066a0f7c2e4821705260a6c32080e310ad2cce172832b05ca04b433f46138eaa1aec172861304ca098c33e800b13ee16ec40b81310cfd184e00586bb05ca2784195437b803a1e3c2e986450b0213841bd878f0cc6174c4bd82ff0f850dee005803f00721fd43fb873f13b61f04282864f0c0e0d1c1bd845916651846135863f18ca002c30882ed0cfe18fc342826b0102020c631800b007a184a308c00b04d61a1401e803f0102020c5f9863f0a7214d4308860298cb002c342808101061d544fb8c638c061f725f9c00b0cf20f7c3aa8c6317e601aa631c67902620a52630c4f30bea14e2135c00b0eaa256c176826b0edf032c14a426b801609ac3ce875512b60bb43e1876f0cfe31946308c6298cb1f0c3578c63854e1f123b7c00b0eaa16e404080830cee25943e3876f149e117442d85d115ea17d43c8426b80161d544ad82ed0b720204041826b0d5619fc4b28131149e0a542fa885a84d7002c3aa895b18c21f1400585ab0b720204189826b0eaa256c17685b10196002c01e8039102e152c0ee4c6180160bb43c8807f010231843ce86b90cfe04b4188832698c3318c63087c298c7191462f4c61801600f401f87d11352255c2e88b5e98bf2b243e3495f8312060c4af4c5d9446110a62dc5f50d45316635d867c98af13042284c5593c6261a30dc3270646186c35f4c538d5a1a92599cb330f15314635c8a1c989b11f42018576989717ec26186a8989304ec09e8692987f19843394c3d8a762912406c279084e1d22005c00b101928ce248865f0ce927e62118491088120ce1278c3c905b126453548158a8e14ca0b6c16d0085204638f81908f13174c3d0400b8016205414f88108873174c59241e5837a14e2015c5dd06a9007e16e8438801f1aec519400d894219c2005c02b10662044324800f001a002c00f878903ca27e44168c1b88d227ea608c331074d00ae408802b001a002c00786b313f21e72406c01f10192fde3e989c5005900ae4fc8a1d1059007e00f802a95bf118456d4ad385ca0a624fcc01f054600ac406401f801e0034005801f0f852086333830316a920262ec89f890071f443fec9a912ad1f7e233845080c3199c349401f803e003c006800b00c21e7440482a30f8a20345fb87de803f003c006800b003e1eda017c1b904b2090200fc661003e003c006800b00c21e744108c490ce21f9c4ed87fd0c9d00b63308670803f003c006800b003e007431f802f005a304200fc00f001a002c00f88030f6e1aec61f4809801e003400580610f3a0a9c3e148039006003c006800b00c21e74410864f18922024419865b0fa6271433a82c705aa1f7c4064821801e003400580610f3a206e22e87c69013003c006800b00c21e7400f86b515a5200e007800d001601843ce87fd8c8e1f0a27fc66715bd018e4e2867100bf26b43a484ff087d00a62f884c70d41007e007800d001601843ce8063003e1e2415788090a8e00a4016805e811705440724063801a002c007801f0f12205403082ad0f39007e61f800f001a002c00f87c680bf09940ef401f8fbe0b9402f80630956003c006800b00c21e744088647011620cc60d86670fbe)) (q (ReplayFast.packedGroup 6 0x27143e089a916ae05ec44984110b3616745638a5f14de12dc1aa8221194d05ee44b889f0c8a0a140228461113e191432787d11352253c2c080991116027404d85510c42174454b405980b2026444580e700b6017428c858114fa1efc449888f0b962a3444b8ab915c61d5443787d90f8205ea55cca8d1572225a546c059142905ee208860715aa2ee42e8887b113e3314357817b0d411efe04c888b0b0216c43df40598132222c02c853b112529f604c888b0b0216ec3df40598132222c02c853d112d016602c89db0ea91efe4a7889a8eab1184546405988c2192c208860501661efc2c08a7d00b2227c362867b11360bbe2cd859d15b101663df8a7d0b0202cc04c888b01ce016c02c8abf0d02147c57c875503360bba57cc0e700b60164321828f05dd2afe3df8a7d0f2e192c302889b0d8e16144478abf198e1b9a55fc4ad15f129f63df87f50b022afc44d8585111e16742cd846108221fd455f889b0132222c073807b00b6147c56c889f0bea29f42bc4ad98166039c03d807900fa297c25684b11602221a52fc7f50cb62b1c3228797106a02344008b1b09b61a3c3748c4914bd2b1e32284b50bb21a3a55fc0b30132222c337899f113e19144dc8c2705ca150419b49b98166267c44f807b00f2016403e805d111e2a9425884ad110e10b423f847d15b20ef23dfc7bf0822253c303860f113617444dc8abf111e174c55b889e957f026444580e700f6016c2d885790a3e29f60b981f493730264445887b049e325a1cdc4670735253e44180991116253c44b8ac7157e21fc22d89b90932039c58987e70f02190c04c888b08421d54220819b14f92c4e4dc80e700f601e403e8b3b166a221a563c07d00f601e46108ac7194526e64dc8897129f220c22e849910ee1984323894e93730264445853d1106126456386610ce21f844d48877183601ec13f81bd10de039c152887b0caa1acc44f89b912ad2b1e2348c9c8daf026444585550136025c36b41d98132222c2a0809b012e065c0ec4aa182f206f254bc95710ed1da632482ba813302643b48659152e21dc550889f01321da432b86b3054a21ea3b4c4690133026443b46d982e6069a04ccaa1113e026436c86af195621ea36cc6d91136225c3b48a8b0cc2331c5604a2b81720a6a36cc893112e2a8444f80990d6a2a3a04cc8970136026436c889b158e1da4547832b0cc20b1c33988770fce191c51549a5885a2692536c9ad13c62d4a4c9c01701991b6644b86d91542227c27e80b30cf629b4439805b00ba172433f807b00f22c4c62d46d99542227c4c9854710de02cc55c8cc50db133265368c20958f2a8444f8595158e224a663c499110533163578a008eab10c42178754995b0d3c24c8a3e95e713842c18a30946b17ac51a4aa180fa01ec03c8aa118422bcc651ca6d112d2bf61b98545176d2a86550888295b300640834aa195e6225c322845d145a017402c8afd0956226c24c8af3112e117432d8645195a21ec04d80991542174434882f515b12a8657988970c8a196c0738835011a01ec03c880100fa2a843e987db138a1e6c57d8b03099e160444783c50962221c2168ca30af12a865798aa095b30c8c1638ad90ce92bf6656887b05ca1a1404d809900f601e457e4af395e6220a661c1c315252bce661889b15e6126457d87e70e7e1e04556845b069e2d4e5a9843e998732b443d86b900f601e4342809b01320c441944cc194ea1a4265fc49915f5328e03d807900fa12b42588887194611fa579c5951126150c5794cbd82e2069a656c877195a32ee152886e997316645374b01885a2c025b4c5d316d22aa265bc48b145e286457d4cb583be07740b881a8994701e402c8ca3196701ec02d81f4945f12c45174cb18b5619ea657c49913a532b643b8c1b19570a9c44b4ca98a9a27ba653c5db0c19329614f8c2094c3027404d85810b1629843104493892a124c3744ca3802e041a650c4a30ce9327e250834d087d327604c809700b203bc0768c9b8156033264cc49113a5325e2a0886e99270e742c085769923176c1828b6e958316544a74ab1868e1462556cac110fd2a0e21680b301ce1614447847d07722a0a1f7c661059e19ca1f3c3e707de181a551c5d309fd2a661dc847c94bf176c4a849918c8a13fa1a1c7d113520182073c0e70686225c441845d09d6222c52f887f09e6223c26f858314d225ac3ec8a8c8a130d3c28440e79126039c44d83431322225a4b9c42317511426327896f0a11039e1a1889701ce1da622e888281cf220c275849901ce02e41a1889711161b6c3f38973088226b43e9864f0c521da24b9c343112e039c05c849911161b6c3f386330ed31da433846db8f02276c55184408457162c28340e7813208ac04b80e701aa25ca115c4eb09e6222c31f84df111e1b6c54c858b0a0e25ac3f48a89058e08ac55647698b161da2555c6450e49297e4b9863d01aa277a51fc59514bd15662c28ab0868711a444186570166027404b805d09d6222c5338a3f11261adc35885591136227c43f84990686116c1a7889b0cb6222c04e809b00b601742798543111e1734555862115f617443f387e10f0226a421f862d0d1d28fe275888b0cae137c6488c9310fe0d3c282896b0fd213cc4478c8f147e227c355889b192b12645664c9380ba13ac533809d012e0e6c291839294cf) (ReplayFast.packedGroup 6 0x1e1e248847685c30b8c170806a8eab065414944938c8a19b43e987d1138a26a41f684930f0e176425c87548f0f0c0c231866d0f0e0d5463f44938fa226a41f687d3138a118c336869313ae12ec1aa8951092631fa0f9c1f30025322629f807c990f0e8437a4c838e6202724d1c6611345016602c8c88885701642154c8180b2320263ac0591905002e02c800a979701645e5433580b20cd25ecc05917b12f2602c8bc89443016451045c780b2171a431c05910c5004e02c801280230164008401580b200525bcc05916f1280e02c8a028de7016437949f780b227da3c2c0590f09290602c8a4092cb01644b2498180b226024c2c059130925de02c897680d70164035496380b2258a4adc05912b531ce02c805b00220054009803f0a6d30be37580f30ded08ae270822a983f08540d44c1980b2005460c479d80b21e7426484c700211e7602c84c9098e004c5bc879c982b01640d08bc50a3a0f746404c0f88be193a5fdc219042e0a6a5dfc0cb102d2e7e24c8b0296ef01644ad857896eb119c227477380b200543b94b578b0a2b345a9cb2b0c0d2d1e1fe8b33885a12144d2847d164b049c44f4b238c7e14d440e8b13847a06f2580cb011276197c48e4b018cb6199448d4aeb9266196c49a4a318afa15dc11c81f48cf315dc518857a8abf01645748aeb1726157c33c8bcb07a22be627985f50aed28c627d8655846e07d22afc0590cda2ba45758bc9120a19f40988999122616e42c084870c6618c451889190536205c32a865702fe157c22c8b11160d28c6318862908ba28c40bf829a95d7016425284a717962f22574c05918ea19ea570c3f906820eea054c6e90d9a02ec07a80a8932f15344cb4ad98c021aa244fc14b113d2afe2a082ba956705545594ab98a7614ca55bc49115f50e060218380956b14fc2994ab3829a11fa556c54d16ed2a5e1b38c609523026c4be4a8f87e2308a546c7f312ad2a2e17f827505392a16069807e936b196c57d864913692a0e3158629147d29f62f5897494e713fc50c83ee94cb06dc0ed4a6185fe13463a487f30d31047e24c8b030fd21ebc59289790fc21c6c3e087e70e7e1fac2c584e10cba28fc54085070c0e18241a5816903f2102410f8b7312a21d4460086cd074e03ec05d848d05b2134408f4a5f94321b5a2f0c9a90e361a4c347847104520fac2f04a3984ea22e24ffc3d1077927f6607867093d30a7c4e1c2ab114526e60a8830e92bf121423e8127020d253e03284aa913f02c4083489b869e116c575489780b200444fe489387e20f3420e488f824e0f6c255488b898e17ec35048838bfa1a8a43fc0590026005400887b690f70e5c1cc83d506c521de02381de90e708f402dc05900b521be5a686708ad719842b54843837e210a433c583177d0116142804490bf196c60a48438d0a0aea2acc65d0ab120d6012895e900319845cf47dd8cc2307a3e2c6671085142622f85088f7f024461747558c8a1a3a37ec4e1190d1b5e3338ab2899f198426744638cc2118a246c66d0919153e201885e866f18f459941d98cc229920bdc4e114e505ce2f78c7281cf13dc43340b38cce1bf204ec667164501460fd8050813708d45fd409982e62d1a04bc0590026004400a87c480fb28e403dc0590022005400987dc80f301644f4405b80262dd202cc05900b6225a02cc07d00f601e46648059013a21ba02cc05910fe0264445809b012e06842ab81de813b016c542408d81720a5202dcaad00b321dc02c887b00f601e403e8ca500b221ec02d88970dae32ea02ec0b9088d016e547805980b201741bc835d011a0164073807b00b6006c19d809d02f61af435c88931136253c2c28ae9111d027602c8339013a023404c888b00f601f453e87bf016505ee04c888b13360232059c60313850276046805901ce05ec00c801b067a0cec32180b300b60174659809d14fa1efc2e58cc5050502763598099111602cc073809d0136267c2be889b111e253c2c2854f112505ee02c837900ba0d72046c1d91136253c0468a5f03b2226c4418499129e225c0bd887308c201641a3807b00f201f45458ae50efe108c2568a83110d07660468ab7112d023644b889f0eaa227c0bd887303b2224c04686bb1569023644f81d91126225c3228461106a0234400889b129e196c32787d30fa227144d48337111e16442c989b916de1a3c25a84cf173926e64a785d114c10cde44f81d9112602644ff888a85df12c424584d483b3225c322817b10e611842088a370fa2276c4d480b303b2226c177894e83b3026444582e5184e26e20bdc89708c20a140bd889b156e227c3aa83371126076451b433791360264445809d01361aec57041d98fa226a444d8ab7113e1d5432280e700f6016c4dc8a8d0ba215e40fa81d9066d2a363e889a911362adc54b889e8eab11842c08a7d0f7e224c4478411146e174c381417b912e253c0bd875514bf224c35a8a908eab253c2c0846100b20d1c07384110b0a223c545864f0fb228a41be83670eaa17442bc807b00b62fec5af47559516253c2c2888f0b3a166c20884610626193c3e987d9138a1f04514860d0eaa26263308b568eab10442308059068e0df404688010dde1ce43aa82af04a11d561b380991116039c123886f0a8226220bdc897129e118441a808d1002227c322865b0c9e1f4c3ec87d113b6)))) (q (q (ReplayFast.packedGroup 6 0x2aac4924ceb920e2444484890b155624322acc4990ab1337e46588c9118e231445f88bd1967126456f4c6f919224fc45c4b7980d60ec44314a8b8c922a2a5abc06700d20bca54cc43315311e4600987908edf09942a381dc8c8f0a8c49c40d98c8e036236dc6230c3a08b4105855104cd191603582e10edd0c260ca8a6481d317d435440d98c8a238418480e901b2234a074c4c70992319a06cc64511c20c2436d837718ce03a418680d88ea7190c13f8281007d03a636d837311a203a446d864511c21d4c46f86a90ba217d446c849908222d5a3a9c64511c231bc06c46db8c8a238406c8753089e115431e8641085e10c401d80d719561a8429c86a9036e1b6a3a9c0e911b6191447080d918de237c31586290ea6235c2338cad11a124f631f82968ea724f43a94aef89d606dc66f4a9789d614c429c8541037924f6275864511c20c2406b80df195614c429c8541037a2a846598b808ea713ac07488db0c8a238406c8c6f11be0c244d2845716f2235421887c30922119c4688cbb08221d4c633830d0d5217442fa8b5711b11d4e22b84310c8a23841848b790f86190406c85ff13e62bbc29c86db863205c41498b8081b3191c184864511c21b6c4688373152e153406c853713de2a9c31e875281b3191c36d88d106e60c2432288e10bfe319c26480d9127a191c36d88d106e60c2432288e10bfe319c26480d9152e265c0db87c301ae2de206cc43101b2115a54bc64712891b6e32388cf06f21b6c46b8a97086210bc3e18943197713ac2a08b27832e260a54bc6470db6235c1bc83090c8a238454b8375164d32961a38ae299270a0413f8ce2964f13ac46782ad056222e445181a10a82260a54bca9718ce132406b8456952f17fc26387538d5226e422b46db8c8e233c184864511c20ab41588ced1172228c36d848711a6122446a842d097e11fc23e875308ae035c44b80b119560ecc29681b70f851d4e216837706ea319c63b893d104a1f0a36dc64708c21b6c32688d28db7118432380e911b6104443a880f0c561e0c4d6896b14521e54282838509ba165c2cc816c8d3f067414d416d82ba05b2184c64701d2236c32288e10c021a7c59b88d5061206e45cd88d71976234435484ad08c2104467686db0f2e135424488d28db71cfc3b38a7906fa2a5c46c43098c8a191c470860101d2236c59388cf18de237c18485951926235a184c6470c8a2384300869f166e235459388cf18de237c24580e911b61b6c10e884110ea18b43148b3b0fd21f843f587c10e361e6c18484710dce1d4c1ce88d111b20dcc2798c61046a15fa184c14307ce0c223a9c6470c8a2384300869f166e235459388cf18de237c24586db043a210443a862d0c5211c423983a3027e0c2603b875306111b6e323864511c22c9c4678c6f11be180434f8b3711aa1b6c649c4eb18522344323864511c2180434f8b3711aa122c07488db0c5a18a435484ad0dce1e544e28733159a19c42388c9311b11b6e323864511c231bc46f80e911b6228c31588d70b2a2cec3f3873f0a0e2f840c481831172234c32388d70c5603a446d864511c231bc46f859516761f9c39f850702fe1f843a38629091628fc4208875101e18bc22e835106961b6c05c829b058e03dc15f4b278c8e250a34fc6450c8e238418588cf128608ec322864711c2180467586470c8a23843008b270d3e08ec5cd88d701d2236c11b841108c233b43238ca50f4e1dac1be83670a7218f449e8cef81aa115a652c64701d2236c315850514f2160446c84f30af12e6e27585410a6503de07b8b9a964f191c32288e1061608dc11d8601194a14cc29c864706e623441b388cf01d2236c315841108c20ac4451854111ae33b41be876513c629e42828b2711b133b61a788d2994b191c32288e106161804042863d0c7e24f435084bf194933ae4688cbb86e632ea652c8cf055a22e406a80c7052a02dc092810881d3191432388e10bd603a446786b513e61a8c652830b18cd333e11d81bc999b29641ca4aa78992333a49ec4f709ea1f0a326c62d154d14b629c8ccb134903a618986450c8e23842f582ad056222e445185470a5a14cc29b863d0c7e13dc67180c701aa02dc14b8295033a04940748af705e103a6264844902ca03a2296c6470562228c15688b90c8a23840dc81b70c9a18f431f84f50a5a1f0c06380d5016e115c0a78cce8c9b191c15888a3036e06e42a382ad1172193467588d70c8a23842f5862d180a14c44688cd119c6132406b8431018e0a0457b80b711be0b3c08288d3169a33341a7893c99d7191c32288e10bd613ac29d85330a620dd415682b11172228c60a81b705021f0a644c4eb19112f863158be099d30b540ec8ce78dba0afa4cfc99f0cfe0ba419a4ce584b2075240ac5eb1029338e1ba803e99c3332c5e7803a99bf150429a4cdd8462188a3c8c011002a1e4266dc5f90bee225a66cc5ed0bde225a66bc6250c3a084c1334cd58e3e1baa353c5eb0d6a1a9a669c3b9146133461ba8377002200fa632cc7300f6148c6324ccf898e016a5f8c9d3057e121c5f84ccd8c522d3433a4ccb89ee13d401d4cc9938a2cea663c21104d132ee2a685369967066c14b4cab8bfe180444b4b7996f210bc22b4ca781ca04840b249ed93da1362015c5df0055329618686a2994722b415488d6993b23a464bc2a711ad) (q (ReplayFast.packedGroup 6 0x188a626c433186231346ad80148a1f143c3214d69954a174c59e4d4787fe100c29c4d418376004a69eccff12153496474858b11d5345e24c890896f317945bc43899a2e192469588df071222e2286c7f50fe61fdc39f89c50f8214340bf8b310525345e3e28d6d0fea1cfc41b80451185071e45b81c7119902d668b80b50a920d8268bc53d016933fe24c893286c719042418c3115fd02d605a8d2506c5297e52f89d299fb19046a64cb393a6286427f4b4f8cc222ee45d8674816b0d8c67e80b50cf61a0429d85410d8a0b9469e46478c8e238205ac3630a7635a467f8cfd016a0d8a5a0cd03127102d629f85150a1e150469f8cb3057634ec21680b5095a1f143fa87f30fee276c4e287c1168224ac47f8d41126d2d0668f8d190c9e2d0468b8d4705520b1c5a788da816b34ec2168481016a02b414b4d719a7634fc6a382ba816b09fc05a417d82fa24e26b7c045118d35b602288c4816302c401d49bd885a26f26b5c1531ad535a667f8d689ad7052c2404d69810e2c246b247c385521f0a6b3c12115fd31361db8c4c84af095c10d4cff86c6143c29f8b611a7633fc6b2c42d1861358e15e813f01f9080630682010c0d07b616182bf044a07b26a8c6611aa1025e04b82a718cd33f62168cfc99ff34ec67f8d5b002533f625f847d19fa34ea6b0ccd5031d357e62e811d15c9357613a88dc815702ac01d4d5b8aee08e42be4d5992ae235a6abc8db0546231a6a2c10500fd31be2ca81d886c710b41b14389929a07621b1c38906c529660ce8292949324fc63743898a9a0d821b1cd450ac20e241c68a4906c629640338483113e114a6aac0d500752f064278b7f0cce2f041604d5397820af26a8c2d5058513ee27d81f30af12f76080810517ba01aa6a7c47d1a9e120a5eecbdd00fd28e61388a389a9f053c0564d458a8a0d8241dc927125e24ec41d894d1605349e17c88e896bb0be44754a679a2619d45818b16928f248c49584e114cd1f9646b82a31185153e25f8b5c81cf039c3f2850f128e341c693801b0246153c0aa80149a7b34fc15d41238866048a5b5c64310520a0403f412380320ee409149478fca34f419c8b6b0a1e251a69ec7e50a7a1f9429d8d4f01ce2dac0aa84790a1e12f403c8d3d047e14e43a98d449a9f12fc5b54d4d84fe0a0442b4b6b81ce349c00c843316d5352e4888045117d35264638acd118934de09881330531349e3f280e71a4b14fc52648bb85aa0b3c45d4d1393a623a266ec23f19b92dae19d812382461212533c923126e28fc498426384c634823f2c0e707b6299c5248d130fca251e0aa8d25047608fc29c47e581ce0f6c6898a4906ca0e34219844e8247049c0a6810681cf048c3f2850f1a0e039c5b581550a9e005467f838d02aa10b44a34b6b82461f942878d0701ce2a6467f838d0712349c5b58d31807611525b5c43516d60042693c14d00fe10d423f4cff9a7634c41ae47e581ce048c52c8cff16fa1f94693847d0a9e100c53380690cf11f9652c87e5002a120c1b1863d1a6301a45184b7d847e2df433c4d11925624dc4988d111191048e091853d1a6e048c6988d44996732cc49d4d459a7e2afa698c0e7024634dc6988311047608fc6a24d47853602b42414d458a2a143c29c8ce30502031c14b4d4393561f126a0c9310b0a2ee2659c92f122224e44818cb3126934fe06c8d0b127134f6301807a980f301c4664d3b879e0cec1ae4d39927201144644d378246039c287842d097e02d269ac8c904e20afa699c92f0b0a24d2698c087161233fa697c27105920afa2acc62d01b2156449b4d2d81120c3a05ac64308fe11f405a8b090676020a695c62b0c92141446b450d8a1a23e448f8bb91241251e25e8cd1112e114a1c5c38b07aa106a0f2c54b03c924fe49f88dd053e23ba49fc93f128d34a64728d05854e234a091c0e70246296467f8d050fca349c25e847c9a0b29646824d27886610d404147e5802a00443f283629a4b12f400a4d23924e24444978903127624d42708cac9a431aec3114d1d8cce19ac4974a79924e24bc53c89348247039c68e40ad815a048a68ecd1d010a08ec11f8a59090634541c68a590906344c22980b100760cfc29c4d1f8cc219ac4964ce984e233a268ec433086a020268dc8050ce5346606c8ac9121d345e47d845f121120ee41d893a9a2b0d841b280190fc90bc6033806905e1344e1c4833906c134462c281d89a13201468489249a1f1e7c4f189a90f7a1a4c32488d111b22ee446d4d0d91c20a8c4664d0b81b2192446e4d09925a160c4994d0391e60a9c47048679262248c459892b10ce23ba67bccf31a0505f645b82b111e5039e67b817d0a7e039a683c23f046e15e2073ccf702fa0e2452c8cff01cd341621684829a0733d449d40e7802608fc0734d0188ba24420bec01b06c20d74278851500ce0f3c0be8cff82aa0534240417d802e004c03c8107046e120c320817c99f7021c04483108247048c0834a1184e228420bcc53902f2190a67bc01b19ee33ec1d5853f06b9317662e864e819b03ac0768129019933ee044808719f60c4267ec38d0712113a67dc4c3085a11f267cc499120d33de044808714b2005c00d836300ce041c18884c3090133d632d8663125933ce32d865d125d1566498892b0ab22432678c25f043528b65168692955724cc49d8937125a) (ReplayFast.packedGroup 6 0x13b461b4dc78cc212643384dc58b622ffc04c85789b87189458acb150c3d220e18588828f8f004400a87c68f17004400a80130f151f1e00987c69abf13b42d48d0687b30f6420e4d4d84be067c43b4d2386b601aa63fc0bf09361102626c46318fd2da62c18b68804302440104bbf85c62efa4dfc0d9137d1e1e211878697c70ee46264b998bea35342798c5b13e61a8426480790a7201ec11b857f1a0e0f4c57043c597320f122f0c6650bc102a660080a88dab1b545f14ca7815a329a63fc66118fd143606c850c96d3198c5b44cf799ee348a53bc66714ed34ae06c8d2a82db03646af4021804205b20bcc4f702f1319644b8c6498bb036462e4bbf80ca2efa421c28510852b9e06c8ae695cb03645724dc197f22e0265dc01b197526fe33289be8f0f197c3c34b2380362c8a607c0d9181d2cce25f8b3295e703645794ac181b22b02284c0d90a112b7e06c8ade8eff03643bf4adb81b22b6a59cc6411671075612f81d4989b13e462642638b86098a6a8c2711aa1048e0918a9894231984508475584fe1d5255ac4eb15692b2606c8ac88c9f0364327493f850a24fa608c3c11821359e0a28d668c270cec309442b843210aa5ffc5b117fd0c560ad84d684a7094c18a4283814207b20bac175050536c627685b10a3236c428d4d6b89da16c46b5851a9b7f0f4c2e44dbd91d6238c6ddc583191d36e63138b63083536de38480fc98eb066c63a4db587b614626d9c19b130536c669d8daf9ab602642be4d2d9a5a1aa26d6ccad0c6a2b426cec6dd0139171e2e38d9d179518ee31d843e982f02f460b4c8381e2320a6d5c3df0b9d209627888249ab335644934da9824e2bfa6d3c34f12052d4e5a986708eef00443bb4da582e200f26d1c34f1b432e7c6cfc94d106d315662a87649b3b1714252867a9b370a844644b2588fa2c942424d998d5e1a923d4c7a90f75365e185830d04ad339e13a8661059e0fbc17b8ce69b2b0ff41de4d9391d60a9c46c4d2d810e34b26c8c12500d52d1e2008b4698330ee454c8c190435363e0cf8bd49b1b0edc1074147828e05440764d139a26362e33886750b2a0b3c47647598eb209426c4c195053521fe185830d10fd361e12f832299d319846744a6380ce0f7c53149478cc2251a6c2c4ed1a0e15e404c851e9b071ab42f286a08eef004c00a87769b03345c4964a679a3e299c67c8d170b160fbc5cf88e49a9b12fc35047cd88661f323acc7590e7133963ac8720836b06d46724129825204ac14a4b39967235326bfc6bb0d060cac0b189f694c711f4531848083ab06740ea4d7d812a024426e4d7b893a167c57d4a87888e10fc05f8a869aef238c22f88e499a7020c1de4a2b82fe28aa10dc01b09f2334a0c9c19303e2086a6bac0430709186e27c83b90c351dce00887729ae32f2c34047cd89f21f32650c2df19411b6610686d892f30d442cf850486bf1eac4e28b0306be25e26b6c36b007d35ae6b581a312ca309a6b5c2150b6213b40cd8bcb076228c2698c1a312ca1a02695c0e70c9d349e4948baf0c0d34564ab88da99d71ebc3fb44a1894612845374c19890a049c5ec4bf981960a6a555c8bd0546234250dc8bf0546234a4a7c10308fd251e16a82710579213e468845f11a50bee17d89388e33286c348461b86d60d121afc487073a11f212bc01118310486034894e81cf117409040b584ae039c1ed871906be02d400c84330676186a38cc53f04ae039c1ed8d3b06ba006421983390c371214093889f137a041a308c84f17f1145602480e48a1f104447a450d803a2b6c3c74479807e34c21c5c53d0a920d9212bc2570a92095c07383db0a7a0d921c4c4111201095e1c484bf01ce0e2c4b280b5162e143423c84ad07b60d1c12b850f127234fc38c450f895a33ac06c8ac90fa61f444f189a90f8a29e212bc33f0672006c00c85150a1e1564141800b1796095c3624559847208d429c438b871202d407384ad07b6121c1a384ab026204cc28684bf19ee0e2c6758d09128e2aac06c86710fce276c564438b868e14541ab838b0a820a6c15d450d81ce0f6c29d854506c90e2605a833f01ce11ec6ad8b1681cf02d400c843306760ce407385590712120429e85490c2234521c4c4bf0c3612b405a833b067e3134073801b0a7a15241a3836500ce0d8c2a58069034e347c691883f1a120e2414982c70a1920fe684883f126514362868d1b0f8a1f9c39f8d2a871334241c481c6962f12f4260801490cf100c301483f925a24044878d771249186e2a180e7816a039c19d843308f918466b589bc81cf02d419d84330032039c2acc48318621844340438b81b2156447f845b121905f615488d28243118447a40e7897e02d419d84330906006441f8067067e313461884ad01ce0d1c6b8838b02420d94675854d1556342468f817d0c360364433461b8e32117438c864f0fa61f444f189c5135219cc3498b17106e349a090c019107e0484308861a8717039c05a8433067630c419f84830032184441f81210c36019419c85470d8235b404485ef071635d26b8c019067610cc2418c310c2214541ab85411ae135e62c18d7789c2174c6474d758c4608bc29c47199256248c49885830e311db65ed876c8e3324ac49189310e3220da17dc8dd05f623ba6b9c8e91426235a4a2c945114b0a9c15488a49adb005413383f50806))) (q (q (ReplayFast.packedGroup 6 0x368c47e43899a12193c3e987d9138a1f046938607192a0e221afc8d3143609d41af4b25885a05440a683f9134914ae00c8b37097e1a94357842d15b6313459289ff134a04142958ce31282329e13f8b34989b006425f842d15b60dd45f8c0d713792b6e0088dde92fb2b6c4914615876e13cc4be8d8d0c2a026c29944a188c612846264b9782ee06f256dc5b11b0a385c6e24ad981b21384414450d802a14323e3c9011b76249232ec0fd05850d7e4878909097e299c48580190f8e0c34354835f120e13ac56d84870cba14746188c751bdd19762a082a911510d7e2e8865d01b22e5c32787d306be10843a44a678bd61ad435049758d521a942f586c6929f13dc3eb489f971a26c454048298e921e3e3e9864e8f1733344754777802202b2328c4f7036e100211dcdd51bc508de47f834f124502b63e3801500261e2c3bb878f1b76007200cc4bf015a2b64300823712ea2c14350842d003213cc7108d070afe14f43288dcb07a6173c228847f00ca227a00cc0ad097e10b4042860115b208ec00c8089164a0bde2348450847f24cc67388da815b12fc056830b15b102b605688ef05ee243449b8499097e20a44e987e10e8e0b3c330823f1c261a8417a88dd04ea0afc0788a67085a08ec11f8085011200644ff48298d4a1aa42f986c685ef12fc17b830b1b310bde5f885fd166e0bdc27685b11a0d0bde0568bf1097e23bc46e82f704ea2bdc49889230bfa2cdc11b823b0d4210b448684f3129e31845bb8d071ace0d9c1b984a70b0220a447f847f11920d3c44d80f105921d944f187310a0a18c415f4bf1815a12fc57b8e15085a02140448ad90c022fc411d801917362c944ff8049194d38564988923125610b4486808501122b643008bf1047623fc00c817b164a1e9c4d2876b06ce226a5f8c42d010a022456c860106e608ec4d28019164902b625f80ad0bfa385459b86a114cf13cc71086191a0d28f61678bf0815b12fc0568e150be62cdc11d8a3d0112145455c864f0fa627145338e2791be0a9c4784ab989d62ae270ac4bf015a38526ffc19d0531359e0428dff010102b625f8af7015a17f47138ad90d4208dc091894f010210b441489408a9f22f444d88c28a2b10b422c80e70a9e11441b58b24815b10b40428089097e2b643008c6b0476006459289ff134a1144056836706e6116428a8d671be723b415388da9acf34a432787d9145238b46f9451589d62e6c3218d670a2938b656487d313c633343ec8a291c5a0a9c4684e2d88220e0c0208ca6999b238c0bd88e892870a9c4a14893912633324a7c435129d0b2e16586e88033006427a8e2d0a71253e279857916ee19dc4a74e2d88660d044af4e2b8a7a13ac439450d8022004c302850c9c5313cc2a58c709c4f1abc4414e258b622ffc70b851e82570c9419482e1043204ac1794dcf84b206e46e748bb893222ea5ddc58302f6093c5dd8a929c0f15347034e2391fa29a4490450f8a1e242a3adc67f0eb619ea710c085011203a4279897687f30fe4242498f8bd6263a70fc087076e257a1fcc3f9068227fa708cd09138a1eac3388e10875f019c1d7807f020d31e60cd8c789c3b24b427089249b9f15340eb4bdd953211f423f83b102021bcc5ee4bd583462f522b5c3550ad51d6e58e875a8f531ea43034b09897e34b228ec4eb07fa2c2428c8dcf0a39386e3f38e1993b6193a70bc511016938563008e1395b21a8418586c69c2324cc49686fd1249383e47188d1054a229a381c5830e06193a706c1610645382e49589230b1624da704c1b917352c9659283bd13fe019c44f4e07837214da702c6a9029a27fc24283411039079604286a9029a27fc242801b09ea0d040f24d2d8bfe34b2365c6b10d9531b600880150071270e4e188b88987130c4f841658a860592262c6b3098a31b2701c2810c8531c62fc8c709763260c5d881a500d20d72700c3fd068221ca1c5c38b016937fe21983b912bd31ce2fc857e82cb17ac6394129825205926ddc4e11b7537f65958ad49bf732b446b4a5194a2004a53ac65b14ea1a3a6fcc3db06c937de2088b529beb0ffc20185309be73304484438b87ba0e2a117c233045e14ca6f8c92702f6240a11cc235047214ca6f2cde512152f9e5f389268a5f14bc3104ceb89c2174c6754def886610d46f5497790e601e44bb853299d7198c6754ded8ba6198c2c184e119d715bc67587a09bd700f401f8534998324a4660891e9bbf00540098dde9bd313d427b8dde9bcf14d4298823d0c052c8e1b68b229bcb174c4844dbd91d223ac2708dbc9bc7234c46888d911ae13846474cc1913623ea439c53510e614c21fec3fd07f214c2200c533080214d25a4c65b0d2628645a448598cb6330228ec51d0a320f4c03547198cb61c6228ec51d042e1462411c06700ca173a37ac82310b2223437a4889903e215444486f49bc30f7c2e54ddf807e00ec22b455b8d7a156a6eec0d508a5376e2c588c49b0319d45a48d810b1633e216dc7e705b5376602b875f06a5375e1cc839707aa10724ffc48513fe11fa43dc397067e21ea450c29f054a22826dec8ed1b7a23a26eac8d711b2160c46d4521833e14826e9c19f0a3537461ee83649b9f019c03285ca93b301940d1898484930924304446b88d627626e6c3b90afd372e0908daa9b931984333893a9723199c13a8b90986f) (ReplayFast.packedGroup 6 0x147c0d1819b14620f4403540dd831e03740e18937121a04e422d83508273006449c89311a7e12b44958aa50ff21e6c3fb87c10fe61cc42e988dd02720d461a888fe827324c449c889510560c4c2088abd09b6181c10084870936160424b86810e2a0b1c04e813902bd070e0e1890b08ba0d7c3e8864e86bf006449a84ad1a7e0eba0e1c4ad003234fc0e1893b125a2a943fa89db1a31070e0c780dd095a006469f81c311c223641d588d28387006469f81c306be0d44073435f895a350c32741c3895a070c00c890306a313ac29f801906a1070e00c8d3f06f2039c32787d11352070c3e282e50efe121c340833501960aa45f988b683870de4073864f0fa226a469f87c51a19037606e892b003224e449889230cc634fc2568aa50fe6138446e8861105611b4486880d0ba6198c55287f30f5625fc37e87f70f821fd439f858309c2181c392850708120d2c6088169171503760c78313095a006469f846d01ba24ec49689330386249206ec18f003234fc06e890b003224d4256835e81bb12b400c8d3f01ba0e4c48f890707570794552439381ba006418984ad1a7e11b41d581c38cc6174c552872509c2160c3fa87f30fee35a439f87ab0f82141c37e897f0c0e070c0fe83e51822087c3ac40dd803212f4260842d125e249c4888d010f222bcc564817f0fa6278c53c8347047e0ecc46682e507261a04252841d01b90e4e493892f15e605fc1ec80dd86e6119c4ef839301ba0a6a1d9c7271b9e22da1d7c9a90f890bde70c87f483cb26ac564418f83ca0bdc0c74351897a0dcc6f342f780320d4436285c705ed0d4600c89410d8a171a0c7c18f1be624c20c7c18f193a248a0c7c019095a292414283ab1a7e11b42708583031e20ac44a890d1272237417d88ef0f8a174c3928d69172233ac1268a770ff20d441a5843707ca1e6c3b6418f8b06138400c8d1d095a11b41d787c50ba61c946b487f50fe61fdc39f87ab0f82141c2b785710c0e07f40e183c1066207ac1f2818f19ca0e9a1d7c0191a050eae69f8909125e24ac1afcd4315910bde49f88c8847f24446d38926847708dc48641e59c4e24da0bcc5af0ffe187a0bac1a30a35048e07e81ec820b15045e2400d8b360032056c4eb0ea501ee0b08328803312fc00c807b015a03a42fa86a10d6626e421682f6815b12fc03d8a7d015a041429e84eb0a3a10b4321847d090a048c6d4416591a60a94454412380f602b4082853d0a3a13ac25f847d090a04846f081011b6a01aa082c0ad00f612fc091842d02ca17ac68485d112aa13140ba848708fe30c4078839d03ca04120bac07b097e048c21681650bd602b468489550ba2131468f817903ca03c41fc817483cb36f4684823f1a1208ec67387c7125905e6487890b0a1e2d4a0b2c08703ca3812091c07b003212fc09181650d661a745848c6482cb048c03d8019097e27c43508165002a004c2e881790eee18f42a4897682f300444ff895f00220ebc1de412380f6006425f86a50d521ac42e885ff13021ddc0088015002631b42a48deb1126048a056c07b097e1aac58286a50bea2c9405641059212242c483850f0cd61ea437e40ad820a01ec25f8b050bea174435589f115ee0064008805b002631b471580ad0a92224c29a81238c7a257a082c07b097e2c142fa86ab0d4a2c944c0407b897e0414091801906be05e412b807b134a05440744179885a021c62585fb076e1ee44ac8e1f020604842558a630cf101ee091835f121a041449b84990cc210b400c84bf08da03a42fa84f317320ddc1b982f51b2e01ec47f88ef0d8e04dc46e845b13a60b3c5ee82750fce1f8409087810e8e2de415f82bd021a07842bc85a9046e111c050829f01fa2e9c06041238246130c25f8b47085a00641d58179152d0eae25f842d0246130c59983ab1612299c5a383b30a59130e1bb812380320d7c12b8175097e00641af8257164a2cdc2e8892b121a041449b84990cc225d45338373126223fc2c28df6820b041456d810506be006425f88dd04ea095c6c18931121a10b407485f509e60bd46cb81511566048c4be88ef134a114424384a709fa0d9c1b9845916ee2dac11b88ff03c2232444d82c90eca26b4398843f0c660af2082c4bf09860d7c25f801904ae2c9459b8c53126217444958815124613ac59a810502eb035c4d2410589d62c9459b842d0a4a0dcc1ba89ff13061d4c0828174902b24342168dbb071223fa2dfc5bf0c410d7e25f842d17e220541af8b4700322a5c4128aef1701205625f835f168e1a8469686b5166e20542168cd3076e25640908dab0cf1334e1af84bf168e1a8469686b517e22ccc1d983ab085a14b622784670a593336487890b1582241a296c42d134a03546f4852d19a614c40db856097e30ddc1af4adf89d614ec2984adb876e0ddc5994815897e0d7c261c4c30d5e34b23efc347088d14ae0908dab043514560db88148713035c3ef435f897e00641af842d15b603a42798123061a2dac4a0435f885a12fc00c8adb17e20e2427584bf0a2a00642168adb164a14ac4ba835f0d4e03641ba83730ea6337c6268adf192b0a8c46d4c4d8546236256fc9bd09320a8c56f88d0937b0a8c46f4389897e145400c842d15b62c94295897506be1a9c68f8b370ba20e241b98b33137a0e740a5847f090e38443c743899a120e2449989291242)) (q (ReplayFast.packedGroup 6 0xcac193825903a6074404587c281c30b9413286bb13ee26ec0968d7e81b7034c17280e10d5e036c5fd8bf3052a36246df8dd10502075c071cce3066d036e06980cb066a3744063830900fe038435781b505ca0754671842f068a0f4c1fc80db01c6114a2e4c1b9039e383400841d5818e01fc0ea829318f633ec3208ce30a721f1c03c41d585222052070c0e105ca006466283df095204c45f98b1c81c30b942e48541163a28041ef83ab00d6097c195832501c2058467d807903a906d631f84f509ee06d451d45c99036085c0d085c907be280240dc2e50536032c50083df00d6097c0ef80e10655180e29984010c0520562178642886b10d4219807e8fff122446a47c782aa2c2a3e1c4f300223804605437b89d630520ebc63f04fe0a041bd40838ba624c2040c54704ca075a03fc07f0106020400846158aea14c22d6c4f30bc616b42c085ab1276198430a87d3138a1bf4338461592721dcc3e145ad8b5a23842a385e31272322c3e345ad8a8e178c27985ad0b5615e43dc861500d2026a30ac5470b5a16ac27985e30af215dc3dc83fd0c2a01ac1308621180a308a30ac065013516b649d86c10b5a16a42c085470bc613cc49c81730f7214c40db8afd12061dcc3e989c51676247430a892712061dcc3e989c5167624744d6801119c631dc2438911190a19c22d6c54704ca15ec2f184f30c4214c41f98c05083515ee2f180690b5a18841e6857a8f873014481457b8f8615ea3e3c2a711e51f0e04d87b88bdf17bc2f680108f7313cc4e747b7926e29d449c4269898e13241b98e070021082e1058268867f0cfc00d806907ba28c23dac5eb18091ea621189fc8f23026c2bf47878aae068460a877798ea291414083571bd51dce230864e8edf00643b785790aee19540348ae08edf00642d985b515c219542bf476d8d1e08a4349475f8a9601123acc41109162d4a34bc4ed0b621a5633d851907b70f6c51046298d2e18a434a450d957a11e65058b0c85d70cd42898bf884d7165459d425789621b5a04bc2eb0cf9005647c858311f5004e5a18906802300743b9803904ae005400980110f85007600e8039012e095a00ec03904ae00743c884790c9e1f444d48c6712ae02cc2e884ad18c9016e4ad8680807f2fac3df84d6803b016c6338019110e004c00a8011007e31843ac801d0a1a1edc135875e8a1b00e412b8479091614323afc03904ae0a8c610475984ca263c35a85470bd6370a01cc4690026005400880388e4f108c55d8a2e88f3005422c801100261c9c01cc857085a11e401c889709962abc6214727802a004c008881b04ad1c9635d8b668e2b336c6e646fd9222126449d46b78956015448d456f9b8615bc66b403b81ae0354528803a8d3f14c431e8cef1bd110de21b822f0bde2c52226c44d02a621ca34ecdf510e6054c2294679963a0e5a30bc4b11579181e482891b07322c046d645a3962614d21cac9df180a0d4e06b8cd8850f0b942dd8c5884e70f6c69b84a882371af450e40a3910a006444e4007938a26b432f8423146619c421f820702360f1c53786d300ae1c143af87b50b46001c060828704e60e543a44007800e028c03183528b4726b4211843f078e197c399834f0692168c13980c1014602843a485670f0d09ce4d6843f078e302413986c88b8f238400c88d48ae32eb43fc456f883601a413342cb859a0b2a297c93b0962246a296c3e911bd147627a8339188913165b888de8987211c49d44bf9226246c2c58914895724041a78924893723c424888e4886f08bc523441d8e822a2a20cc54314290f5625888d4831b24440c683d5127110562cb8cb887ab117c70c418d924e06340c58c1b116d06363c0892712220de411f83d5031a105439f8986882b18d4270843f125e121c24c893b0d6e32c20c6c3d506f208fc49389350e7e24443b38781113a21a44188411070a06345f489870b2e166431a8c7f182e110a0c6c7810e7e22744348831031606140c684150a0a18d463f8443171a305a20ac781113a21a44188597150e125c371804287ab116c48843af8c8210bc6d2829287332d3448d8489121d0e5662084e70b4509ce5c382730b4613a43a4439397ce35621b7cd4d1a450dae1b68357072908560358335165106a602383e504ca1dbc43b805b02c206a410a8d8708ce051a0d4c04701a609943b78877036e0dac0b083e500d606a41b78da506da0d5c1ca839300f60cac0a8812f01c90e4e30b8a9686df03141c9436b80ce01a420c81a906b6280c297839481a7119c06943378c7e19041a241b5818e09aa069c0d3008e03ac5b680c702c20cdc1b781b508aa0dac23c436f866e034c1b74337808e2ab40698b6d02c2011c07580c7036a35b402380d316da05840da8399066d06d60ca81b500250cde02380d301d6031c19b803d132d0e662178452872f0f7c25440db8196036c1fc4309832a09fc172829281a7119c023854d06120f94069889706e20ebc1cc839701560fdc1ab887b13dd034e2a680470612119c069815102c201fc5ad836d01960e641cb83d507f30b846c3806a87cb06e412c81dc87a30dc420a839487671ad44dd40858112021412c81dd00f20c8a1d7c04716b60e641cb816307aa0eae170869f00d50e4e0698161167d0d7e211891c86a30b9435c867c83870354670418f83b222e209cc4ed17b2) (ReplayFast.packedGroup 6 0x20142278b6109f614a40e140cd926a224c60d8d6e80a7306c458890b089a10c4320863d08d21f3c4e0865711fa24841a780cd01ae112c094853902e205dc02983af052e04bc4b18929038e26740a441c781d6236a0a4c9331a123682029c8fd12160d3c458842d122e108402988c70912116c47681c703162c343558b070f0224cc31882da8253242c4e088b1085a245c46d85d11956336c49a80eb133a24cc67f8d09077d03ae15288ec819b1f3c47e890b08d22704490834f1836012432b8659085a245c218864111b6033407580ed0196225c0a4845506ee149412088ed0252051c354845b0e4e24d2094c6410251090618f831b02c20c8414980110db209020a4c42d0c7a05245fa8d47153a132a44bc4310a520ebc22a831f17e9224e49a864911b5221e0aa89768a6f12241a789d0889311f461884490bde14da442c42d08d2035c62b4403880627ba20ec41d0fcd0a0631f827f84fe0a0243dc87b0a4637723c5c5530032314453f8c1b0f9e22843c588ed11b60a94458478b910e1e2c44248878c221e7c4f189a90f7a0e4c2c18887112e19243c4488791e622dc5d189028f1718446f8878b112e221c2e9864902f6224a450cc1b18a223ac46c82a5115d22160098884912f235c46988db1af22342449c5b71159221e47188f911f62344453864916d1221648589110a1e234c6f28a7690f713d427b807e90ef0dd440e466b8cd6006468e487391d6198c479450d918a198c46641c79382071c28688d30c92352a286c1c710e6238c47388ed11d21224258850c90e7071c439848913d22302439c873122e236c2038967145d21ce45088d111aa0f5428688d680a710b42108c51153a0e6450a8b01183614f402988571221014e43988bf00a622a2439cb010576219e315864911a2236c6fd88de90af24d449d8903124e20be22d8ad08f4b004406b84548eb70bfc3ee47598f4a28ca33cc65f0eb117f62fd85fd0021179e3ad86790bcd054e227845302a620bc26583fb0aed211e2788b268aab155450a4829954e219a140c28119c6168a40dc8f10cc222ec47248158746321a2f3c67d1632179a3f1c4b112091f0e455842311511dee62789108e4f12243934755855622a205bc0b700fd1d4e35181550d4119ae335866d12290d7e1af891087b70f6c33d440388ca15241b98955080608a23a7c287177e27da37fc8af0b1622b232aca3713ce283a221c28b088504ce2d884ed184a389409946158ba629da2d1c5a30a610cee13f833a8c270dd43a94527858a149c23b46078d5627721cbc67f072e19f22b8c5710dad17e63558b98815b0dd405645e9803613c46d9435986b2147a1fecdaf07fa184a2f3c67b175619f22e7c4eb15ad1726133862084e709fc09cc28100fd04ce1398680801716c45748999001604cc09c40c9819201fa19dc28114620cec03f45b9915216de41987ef09fd149e37f874e802f006c00b8da50a4e146a2bac5e70bd200422b5c44d0dbd10be31e842f085a13262bc857f07a60eea226c431085e01fa219c6330c6a108c48b891b11ee32b448940e38d0a12c4071891711ee116c303440791fa2c3449043f9899200421dfc4b113690ed625b856a86f710cc4db436381b220a2188c48b06131dec59d4291926e24e465988ee837700440dd81f30bf20902114c453089a113a0fec4eb0a7e07e20d3c217034d07e66fa887283af15041bd41d589e617d43c88c6083a7345449a41d189e60f4c5708614839f12c4059416d8ce224ea071c9270962244a070cc1b007a0b841e9842b058e034c045806717b21604070836301c6075c07381d481c71604071816d03a219840e786731a9e1f9c210878113b6110c327823a83a324dc49284ab03a2193c31a896c82db160407180b9039e24dc48089250c9e1f4c4f1816c839f160407186610ce61f9c39f89db0c9e248c47f816d97d205fc14b40e3921e19840e740e185c20efc16380d3050a06fc071802303a60384482890f0cbe073a070c0e10c9e1f4c3ec89e3138a1cc43e08c3f113221944998901124a246c2558a6917d2108c336816d0c6e138c2728d6103f207f415e82c30c12183c07c80fb0452101c4a940e1926e2464330842301c1074e06981d703a6075622d88fe81c70b1c06980e303aa075e073890c83ab034c07181d3126e246411d8b7b0cc219cc21189f50889074e06980e681c7074c07181cf0846246406d891a81c7038c0e880db1219074e31886330cc2249448784ab1365073e486890f01b71f8c327403d81b6031c01e875500fd00f61ba803c839b143c26a40e383a203843278c5d0fa626b44fc81d2807b036c06380d30116019c5ec8dd109e607342fb80e30a7206dc01e83b5066e0a4a0e6c08b09e6073429885390a9606e40e785c90022058418686bf0655074e588891283a324dc48784ab18b9073606d80d30116019c5ec8dd10aea17e400884f3039a0a4c320833716d5073606384f3032a0a4440a807e826b17dc085c5f90021036e045806707560f4c5ec80d31ba2036c140829481c714c40e6853881c324c44918b7b15a223fa06dcd89052a038c03f406780ce019417180cb17e6173a045c2e5036a038406d85b712b616e40b180cb0c8a0a6c6c4828100fe022c3578677026a07441918655029a0c4408583b918e5074612c81d303a21f0c0a580e48117))))) (q (q (q (ReplayFast.packedGroup 6 0x15c232ccc510471101e2448406886708e421986578d5628722c9c91511ee22ac48988e717762412219c92f126a14f45f384e10b06152448182390f16247429b8910847314f411c85930dba08e400c853d17ce24b42a488fb1a2e19ac494860b121108e629e85490cd608e4494892d123e23ec4298909086620ba11cc53d1a12152432c8239153a195a37fc7470f3d195e32b86dd8ba6014a32bc53d17ce138468485490a9619ac49a88b71206292c58187a30fd21f0466142398a7a34242a58549047224a4496891f11f622bc48a865711d508e611c8052843f087c56642398a7a15242a5866b047222d445388ad09c232b445442399a1219ac11c86599236249470e89010a6e243a11cc23911d2239c47184e10a6e239232bc26b082237f211cc86f0fd21f0415282388b27152400c878b19ed132e4a68afa898f14f4576438b89e60cde1398b3484ff13cc59a827304fe0ee41ba838b066d131607582928507030c002828281c715244f7863d01c507f64ef846701ae07f422744bf892a1baa224c59507dd0fe62658a6a800f124400342fd85fa2d52177c4c707f107e633788050cb219bc26281f9054e34920fcc4490cde20140fc85eb0986174426288030c9d07e63e688050b0219bc0fc84c30d6a322c37f41f98cde0bbc25f81f9010e1f3433788050b021bfc132862103522a3c20d83d71ac90bbe22481f9010e1f3433784c5100a0bbc37f81a90ee61d6a177c4b10916196c06c87d10fb6276c4d4879b16362fac2c941f98f9a20142c0866f03f20bbc261444988ba1e420fcc6b50cae07e2177c66f098a20143e68449097e17bc25883bf01661b743fc879b100a160433786ff04ca1884069840501ce0bba224c581100a1f342f788170eb6118438a82650ca6188417b866f0032130c6798715085a131417f88050bde036434984ad0d3e0ddc01d8011083611440dc83d70891205e2c088050f9a19bc1b986ff0bde09947038621082e00422c9c817060e164a40bc59f0b22247a3e6c8050a8e1c522c9c76d0b251c9e2308af48e2b19bc37f41f98bde004412e861e832b065404040d58b42114c22780d701aa07e22d0c63d1292113201dc37506ee00ea2c9c593123e168437a45938b26162c44446ff8e4e1c5437f47919212162c483475b91f6162c47c4727916a1c5668484c50552196236ecddb1185196620c8e0a8caf1ad42f5861d07ea299a32ac7b902f2026a329c54704ca2a3c310460b88b636b20d2c17103490f9e13986428447104454a860f07ce088c1aa424d88b60d3c2cc824d14da1ef454945fb8b3206245f445298ee625bc41b4525896e312426b4007935a001c4fc451d82ee15e2055c4f509ee02aa0a1c141028634d227dc1d909971b744a3407f80fe02da24dc41112650f1632d83c48897198451e443199ea3602201c4610ca9100600d851c87bf19245c842ed88be0bb20e1c5f503850efe324875a875f006c42340e18832038207fc461141d01fe07f807e818b031403f40c7818e01fa057c0af00fd027e04f807e871322ac24888a88643126c473431589120c52176c423091e0d3457242db8fde2a52123c0b913f108e64518ba311a100e635988830d421a942fd830d0071087e5958a9284272a5455488e282cb059447240eb865603ac193413987de371c472407d80fa16d421684ed02720ee460c8375162e1564639413989da2cd441281388377076465f88be80fb084c03e81bb0f9e006469f8d38837701f410980190b6216a46e48581037624dc49889391a72232448688ff0932116c10f41bb80fa16d4276853d110a091c4bb8039047208bc63981bb07722ec2123c3b70bee1e44200421f88222d4c3448c4680fb084c2d8824700fa306c49b407d803201f460d893880fb01f460d890c80fb16042d880191b9216a40ec87eb0f361f843a389a90fd21f043f387810b6616d4631846d17b204342768c1b1262218444a821f11fe01f405988dc80fb12b4216838918e201f210fc49908b6104455e8c0909ba12dc25a82db0bb60c04305821f128d0b6e4a887bf0e160be407e8d2e848f306c4644213803216c42c08213119a232c45f8cbf04831f9c118c9db1591084e2d889bd0b6616d42d880d900320aec63185a904261164073804718520dcc2fb8dd68427160470d81d8841f0fb41238b3c8207040c03f407d802217dc03e41d58c72117422040dd86e6119c06e844e838f0f7c1938325025a084c03541c389e6083c0ea414995de2a5a094c2e5011619f2083c1a3042903ae1188cc6819b0bb440b405380a6038c0668019122e285429e892101d624cc32f8a1d0d66122c6c587e70f02101c48540eb88d2014c07186530199038e2a489df0806035606a8cca819b24d402988db08d223f40668657142a14f443d89211216038c1a786b911da116c3938917194e2cd43c5838b1c0633f467187cc81c711a44fd88b111b603ac23480cd13f6012449a805311b6041c17f80e2820f11a44fd8a150a7a195c22980ed06ee14a41ba852519fa0902071c8fd1216033422d8cff08d227ec50a853d177e24841a78aeb12660124029887b0cae24d444980d501ae038c203843f088e245c31a80b901de041c18f881705360a54106812102fe33f438a847f130e34242568d0e81c7035c3be878113521f9c349869115f612b407185d10b02) (q (ReplayFast.packedGroup 6 0x4fe026804f00da01bc038804b023a22240498899022622542a18549112221f42ca8a930f7a271413580a3197e2202091c45d1101047629e889502270aa443a40bd84420942052ce190f2d01ce0c685ac80a313b40ba4025888e28ac21e4003883210ca000c8250002195432340018caa24fc32a8051000224c4052817f0e62271433082d503b219d42c0849f00e6251c0b48113138a076433082d50cea0f240528205004a200c375865510c22094138816b1a7e10a4001874880e7029401289c503b2198416a8675079208144018001093e1b4c3a285810caa0144498831305fe04741594001938a198416a8675093e27140ec866105aa19d41e480a5040a036401288030e6209c436986eb0dde1c3c38f872f008a06fc0b58749000202f4001800502d20af4161830301f9000e05289c503b2081433082d50cea0f2440180250dde1cbc375871f0da61c3c398827103222a240f680a701fa01d409f8846800319840008073000606444d18a89024504760bf811383162f4c49140bd814a27140ec82050cc20b5433a83c9004a200c21484be814b1cec13882d5051a008c02888030e62271433081d90cea0f2408e80bd09fa029408986d318be1c3c38281fb01b21d242b482bd058604fc050822501f907ee4018051138a198416a867503b20f2439d8271051a008c05e84fd023a044c62f80a5104a195439889391a1623743a482ff0ad2251a089c2d5138a198433a84990e7609c416a828d0cc21cc44e281d903f60b0c0508801027e19d408e80c30e021c244d180fc814b1cec13882d5051a27143308675023a076440187310876029408981fb10020b0c09f846f01fa30cc3864113814a10ec08e83c900461b4c38280c2817b1cec13882d5051a27143308675023a008c05e81130876029406189c50cc20b5433a81d907922094401873104e21c0438287090da62e240fd8801124e0b0c181846f01f902f64e281d903f2158c39d827105aa0a343308675023a0f2405e80230caa200c39889e30c56036449184f3178e2e2447f86d30dde1c1439789870505044e13889c503b207e42b1873b05aa0a3432a828502261f9449142259466030a089c9c50cc20b5433a811d03b20f2401188030e6209c45c48b870da61bbc38787050e5e0a0c0f684910cb902f60288655192a24c2028c655104a044c49c8d0b138a200c32a81131056209448684a10e521c243308ca11272125416a867503b21cc439d827110861af4146843b017a19743a48051057d044e24a89c5104a07642ca8661003e0b545a886750e62036418082af1222210c35e81131aa208940b488110e591af601289c503b2165433082d50cea0f2400f8b5110061cc413886d30dde05ac38787210e5e1d240c88225014e1af2157c301004a27140ec85950cc20b5433a83c9003e2d44401873104e2328425086ef0e121ca43908225055e064400286bd82d2358a32ec9c50cc2328416a867503b21cc4138843b017a1d2407e813f0d790c0606c89c50cc20b54412867503b20f2400f8b5110061cc439d8271050a0a34011811d0da61bbc38787050e5e0a0c21d80bd0e921af4686805186020c0c028865c8d7b251c50886bd00a112564e2866105aa1954412867503b20f2400f8b5110061cc439d827108da28cc24a8b7b1222206442686d30dde1bac06c87050e5e210c40b8429938a198416a8675092a07641e488030e6209c4214883a908f1f2c4a342258cc20b5413882bf1aa208943e5483b82d61d22418c8611056254a417c4ed0bca15e2214c46f085205a46a8482585aa27144d18019138a198416a86750caa2dec3d1c2a311a905ae1028cd502d5195641286550f4520b66fa8886902f0a0c14646bd80ea03f232ac9c5105a205c4e282d50cde07642c0881b09fa31bc218890b09e6178c35e85430caa15e240dc553120d205e40b89c50cde0a1440d4825938a19bc1cc8a6a902f306c4f4480390062202402c5471915200e4e2882c8f9b306c4364501854621d20b5c50102d50cce1998bec8f4700640c6cc1b03191e463c885188f3f05b447046dd881212bc26a423191c2034c0b6c2a9116d04f649a893b027a165411887d3138a1bf4330816c86bf1984560423192722b24488413d827a249c49d879f1a6624e448886fd04621f9c36e853f1222117427685810a320d1c1ab8ae504e62cd41af46dd92761bf436e413d926a2d043cf893b0b3a166c37e893912061dcc3ed879b0fa62714208846112760c4c44e88310efe137409e87a30cea045c5c747a38cc224ea3cfc6fd122224ec49c8bf71591183e32789a70c1d1e4627780c6862b12cc18a475189ca09ec37c47038812175438144cb9156210c46043c18b3e132c4bc43a98b2a2bec3f089a90fce1e0434786930eda176409f89510ea21e441e0834b07511e4651f84450142300a03fca8500fd1d6e2268642831b1f3c0c64715964609ca32cc7e70e7e2f820c6c9110aa6196437e823f107624ec481818d06be2c0420c8856831b09fc4668a6b031a1f9a32cc8b718a2196447946dd94d6233232cc2a511c1087e2c2821e88a314c41bb84510d5205444bb45718c7a1134298853306ee350211cc239142910ce36189ca847308e421986850c92224c2e988d8847310cc6f28239086615243c580530ba6245447d865917ca12c45d7848908b6) (ReplayFast.packedGroup 6 0x744f24225803a00c45ce421f8062007442f421b80621efa105c03116e507f601883c4801300c400441fb80621b320f6c0310da1077601886c883a700c400e8950836b00c400e86f6836700740188354834f00c400e86ec80ef00c400e8076833300743694187803a1bba02bc01d00ad05e600e86ea82e300743744153803a29ba094c031003a2972089c1f90ce1042e46987e30165041e57d81d30b2a3562075c66701b21a3c4ab83d481c709cc14940dd88ce0e541b987c908a613dc6aa40d5845a082a02dc2e500b6309c5df408d977e0e5a01fc0310eda2c6c01f406388ce0354154806301a60374075808d11aa038c3e9810714820aa400c88e10a8a27144d688d308ba237c2968cbf0b020a5405c8447068e042c63a879082172bf45b841078032234c22e864b11b6041c35f84c4820f28ec14980cb02fe042c46b86d915e6236402d895b12c225940cc80c6811b0354154806311a6117424484230c9e1f4c4d68441011a237c05c8a3a81d70354154806301ba234c22e831302c603ac46f8a3b0172041c46d8c2b13ee290434188d5090e108c2208a2301c5041e03180d5055203ac46f8a3b0172234c22e864f0fa626b4083897311a9041e06a82a900c60374469845d01d6237c149816102c6041a085c3351a61041e08980d3036a041c0bf810a822705fc069853f036a042e46b86d915e623644ad8b7716c2042a075c15901aa0aa403180dd11a611741f480e30fa61f6c4d6879b09ae12b40468c0d11a9023604689f881c703541548ac911a5037606a82a905ca237c33082c711a614b41208674816b007401884910846196c2ca83090ce21f844d4871b154a0ea423940638062035415488d304e60cb4136880f06f2036405a83e908ba2b2403187d30fa21f6c21189c513521e6c46a84671672133c00c84ad078a238205ac0d50552234c06a82a911be034c139826d0c8218fc325845d01d62384333871506da14fc2a288d7177e02d41b1842311aa119c59c80dd07722c5c4ad8d5a816b138446c895b08ce054c05a861a81ab119c06a4063803a126433080d915922b943e989c500c6133c3388675078e081c6ec40d58062007406980d504e60cb4451880706f20364454845d01c622dc00c88ab0f8619b424480eb116a2b2457287d3138a05c400384cf08c600346ec40eb80320b9435783970cfa37040b1874f01d5038e06988a903ca02cc2568b3881ab034c454845d01a6035407188ad025205e445a8a3b05262efc05c817f0332193c3e989ad02262594520805b11622bcc457411381a6044a0bcc12901c61e3c27b80d3115a27140b88019116e196c0bc8ac10ce222c45e381f882f312644544171803a00c4454880701b222ac1c4865f1582001a094c0d502520a5209fc121043504a606380b901a6038c45680d5052605fc36c81a7025225844578af3116215143e44129822626b43c74113915222ac3e18ba881c7034c06a8293052a066c06384ef0a7e0db42d140d581a60b9445a8661058e22a401ac64f0fa6271424c8674806700043e9403181aa1f444ae8033006221a401a8a8b1081035642680e310c20354607884881ab035401b8838802f005c29a40d581c6044c430403181c621840188113107100c60718861006220f41518840806300c401bc54d06e6119c06a4031909a04fc00c88510846038c4308031006e212422f8129135d04fe00c848910a104a61a3834f15c62152091c79509a9038e50e80e30d72211460d8841054a20e2071c46901c6106442e40e381c627ec41c40e381c6211442086b310d200d4019841d10ca154c42a8595197e2132071c55310aa21942ca86050626093c361801910a22cec3f487c115522a4c2e880e31091047635186a11a0e0bba089c2a91081040e2a881a118ea0b8c4c284ef018e24f2052c53f09d60dcc4f78535072229140b883f7089a08a2051c435020602da04ac6610cda246a049c5ab0d7619f404985e30b5613cc2bb8653009215e435d898b0f0a0b9c17483ad079a188c12e831d03ea00444c980d701c9024e2f186bb0a8a16ac645813e8123182c468407183ba077c0db8c1e809713cc714854b0bea14cc0db804a80df09ac47c404b89e617d422682ef08d2114200ec01d112a012c3e6406d889a013e1b981fc809b155c0d082930c7e1dda00ec04d009621b40488095003a22440c3889900da1abc44e812310ea0a8c43882e5009e174c446803d0d02121c5678b1e80db012c4368875054604a4438401d803a1404438401d809621b4091801d0d0a028c037806d113101be35a82e513c20eca036c48b014a35f200ec04b10da034c091806d05c200740bc8898803b099435d800f065633ec0b18161083600744fb8cdc80db012c436812304ca05e444c82e50d761704192832b1afe33ec0b083d719ba0072027c093012a18343fe87ba809b21e41538874809721d415288790226225420c8891023a0134038804f00de012c03686f50f9e21f44408a1d01261ae444c8499043d05a64e3864e823b05a444c811d142a22540c3c12302f3193c3ed879b1afa126444041758b5213cc2f1857882d713cc2d8851917fe35ac1fe4169823a044c44a89a1036504fe27985e30b5615e42bb861f0c3a05e411683cd04ce1e14392411d8226225409f811d030e21c443a81bf054a21e45df895b06a1))) (q (q (ReplayFast.packedGroup 6 0x1474264c6bb05ca27844dd4233922e235424a84c90466009448e82ef0d5e0c36352830d13e20042119c025122e235424a823309931a1426485008467247418582328a03023458f891884671abc28082330d45147e0cd8c3c8a3b0aa4455450185ca1abc19244ef85ca1c92265cc93089d0096012891a899326ac5e144c78b360e221dac2a711a901be046806f123100960468919004a01be45582a911a9009604684a1123219bc482839908ba009448981a1076a131c3e989ad138a2b2c01682c70b022fcc037851e898f02345648918898b386c56544bf811a246415380d311cd00960468919120a117433783990c9e1f4c4e289d311ce198404689051232117432787d3138a26b44f1866f0732128433a82c7004a0d3c06988f6804b009421f44a1918202343d18918892f06841da8786892b023448c845d1209039603188f6818b0314072449386e6113422b4197832e1504532448f8bc6188201fc9db072200fa23cc581031d0f56245877e823b1794356888b023a1a8a03eca1d11a6000c46f86ab11c2154c53f88db0f9e2344208845b08f223543ff83d509aa282c03e447991a6000c46f86b9119e1e2c60d827f138507f632d87970fce1fd458d81fc823b00642d585e50ea6047400884f9149e2df2237c46716b511961b9898e88c7068419a8bcb17f10ed61da893c88a701dc39c440781960ed44c243a18742123c23843918fb61e6c3e889a90a490e2e0f68770866f13dc27a80c7129d008e0138023088902462a589dd08ca0dcc2d0844f0d3609a2001c7cf142a000c50e86b10d660064046865f093214f42a58091066e1f9c3c0807d054a383c58688ac866f197c24c8d12827f2ac421f411b89321d6455e4091893223b4474860b11c501be1a3805c8007154c001808d0f9e01ba03ec8d1161a235a037c18d096219bc6e484990832219c0378693012201f43f5879b157a0bfc468407d84d601f2048c4b1080e236c3c0839080fb06343378dc909621a4c17f88d680df12643fa87f30ff21e044e2879b080e2af4037400380061f3c0c6866f1b92126403e83370236106407082391a2a255c04840e184fe13cc21680e10c8609cc09f8be28237000c03e838b0f9e06343378dc90236219c229438b8f9e06343378dc9093222e445e86490c160aec2ad88c6866f01f40c684990fe6271457d85950832014a03ec7cf0cde372424c88f907161fcc3fc89c50caa1e6c08988c309e610644908abd095a01f419b438b831a235c324866f0716230c229c75f14290e2e0c688d7016612b420c839300fa0e2a001c7cf0cde118c22988d711d20a9400188ac88c719bc46888e3054a000c4534453893206343e7846f08a61fac3cd87e10e8e1f9c3c0861108c619bc6e4860b08b619341a78beb1642208421f84470c72109c23c82cf057e0af4088822701fa1c2c0e94479883223b2237c463031a19bc6e48499096235cc23c8b0d0f021f9c237447991a228bc471446f831a19bc6e4849904d62c0c237841911b511be25884230c920c1c517828311c61df4586446389321fcc4e284538cde372420c8d1286b705dc264404d809a2b8c1ad82e088a312c44f580b280731f3c01c443b8ba2287c11c4213921e0e64586403988d200e44fd88b4807330ec0df8553007224ec46584190426246c13f883e842700e420c89331202243c2a9892508da0e6423c821287f700ac0a94213921e0e642978abc809708d45cb40398f9e1b2c49989010032012c47886b30732243c22d899b124a1adc3c1896b145205ec44d892d06ce00e462d83fb10fd012e4998901121e084c45a85550096249449682391b75084e480890f08b600641cc8933093606fc10984d5095a154c49286b709561e0c4b587c1145205ec56a883306fa24b42c085d106ce13cc63080e90a3a333a109c08d08461e5c3cc87810f8210fc35b8ad5068e1604263407d89e6084c1bd8a9900fa14f44478518842714ac54c407b861a01ea0a5c213152a229a075c64f135603aa0a2c2e501161a02076c145029603b2219c7d11352036436b408d8aa6306c0468419122e10cc48d86ab087611444ee859288a3023421985f912350fee1fd81c2886719bc04a8419122e154c48989050cde0e64219443b953a0232107c5db041d0ff62ec81d2811b24140c68c1b1156235421d808d18360ff2046c553054a239c35c82e5011910ee48d86610732154c4898419122e10ce30587cf11ed10a6021841d8dca06d21cfc305073d10565c287ef07d90ff646a864909950fde3578c6b13e61e746cb86a487d31e146784187830e1ecc2d343cd811217c42e443c98a46184a108c0650b7e08444c243c58bd62ae2041c23901050ed627784f1018d0ece4958c4d1189020e041892a875b12d410d43a9970222cc6cd88dc872f05740ad83959b6e054a01fc797007d0e463fa80b2871306cc0a9401d803a20c2018c01d171d001e018801d000d088e018801d04450d8e00e803110290b2e00e82ca86ab007420a4351806200741da4303803a1b3a180c01d0b4903de018801d01ed0b0e0188c40805700c400e802a856700740188492855f00740188c2e823f0074018811e815300c400e80a8850700c400e85e084e300c400e8b9484db00c400e883484cf00c4600425d80622ef2127c01d092d09060188c02845b00c436a42298062) (ReplayFast.packedGroup 6 0x129c012410182020092252c4a5004913062608024876f0edc01244bd897a00921dcc3b900490ec61d88024886b10d4012442d885a0092184c65f06110c4632f8310886f022421b44318cde10c2292c2bf17810c0632f8300842711b410940dd806e0372291c4ed0edd147666680e28a2b162c6d04509993a033226dc2bf0f8912fe15f884a812b117c04a43a188460e821f4c06907d10dbe2ab836e835315340d443cf857e2c820e3c42b038d08f611e8828867718fc19d433f879e0cfa250c5571a990dae29f836a892b1224586448589e631c2240c4f318e511de6f9816680a316d40284073803201ca082c4eb020911ae6c9818c88d32aac085444b8fca0332220ca1b01c510ee68682048833157c011440381b21dcc3bf84030fa61f443ed849f093a27144d4879b003e1db4624821e87ef120401243b5890a00921d9c4990c150b261648d528007000c1d943a9800629221d3c00307510e6600183f686f7000c5a0413d800604f21bcc0031ab90076001801c86b7000c61a41438006050a1acc0030f6d08ee001823a846f000c11b43518006382a190c0031b2d0bee00182fa857f000c6854291800634fa13fc0031a6908e60018d10846b000c52b4233800622ca113c0031055080e00188ee83a3000c362418d800624aa0bbc00311b9059e001893082cb000c35f414b80061b0208ec003126d042e00188fe81c7000c48640e180062322066c003124502be00185608147000c48680a308b62bf447f40a38006008c00c83130d8224dc48680af019a08142588025085a12dc25a84ad093220ac07087e70fc21e043a3829105f20b3c071810b01e2121423f80a3076204840b3806b021a04740e982271aba0af208ec70b04ce03f405084408217000c6ae82be814710b4242837b08fe0ec4139812100d603246aa80a281c7000c1898a4881c3000c49b8caf121903360018019040a12c4012842d095a1264317868b09e62f1c47f80cd0efa1e043a387e708950336001862d0c9a10fc49183470a7630da057c003121a126418980af09e6178c5e388ff059e19d43f387eb0f021e6c32684d5124610142d486db02e902be001890d0932006452f820480fb122c46540538ee6234200cc0af15f2179427985790032014c04d823502ee01a45708bb70a8e06f2029c00309e6047403e80530032009451a80cd126e248c5bd88ff13a61f9c3c08b0d121903360668d2b0fa6271400c8202819b0064012892512021dcc3e989ad042502be00c85af173218640e88a910f710266057864280fb000c08e807d0a0223ba04ac34f15c901f62808019064223c401280950fa627145a7807d134502563b98afd11c501f647882d709e60064190805311d2204c01180d90bca00943e987d1138a2cec2c0859f15f215e41ce8c8d04ea01f42108969141a09cc43b8375179e151c2ac81bc80fb1ccc3a884770e92138c07b40538bca01f43548d5f00a602645e8407d8bca014c17782351571014e2d4882e8047008c04a403980061b1c62d402380323722009c5f30021000e20c801318a2014c01c85530006241c2ca80cd06f2143c071801300462a740c6807d14ee08e4070886f1432042a071c01318a2306c20c80390006242c45f814b1a9622a4071881a8297004c4e6807d0cae00e400188bf054222a208bc233022d038e63785950cb1033600987cf11ea000c6288038812312d41a840238c9619b433380e28027033460d846900a6004c4e08022802701f400983588047306c0118b990d560592011c019004a0244066801300461aac2f3409182960244472800306b50246048814b04fe0d6e303803884ff004c0018755117d0246048814b802601f40c6864908d60aea071c02500320812066ca7f0731008e11c80391a12000c33c88f4802b00640124013873229fc00985d1047213cc011854b0a7a2874355801500fa18440c68025172619242588b7f0fe61cc40718b7700ca032c06640e380fa09d40f0804b0db20af45e782c701c5008e2e88a7f047213cc21d88770a660ddc1398b3506b61d6a009c553073229fc0098052802b09fc3c54013873228743e78c1b0d5601f40c6864912ae1fd43f987f70ff21e0439987c10f36052c009827f004a008c2448014804723942dc88f4802b12c43338423157a1fc41ef8023091a23e407d82c306a9004e3c58013002a00942448616873328542a581658072000c0b243378c7e0cda1c5c0010fe50d663b4818c860312c46648ba48493122447240c381860a32102c18d1271062e319863118fe2e34534834f0a123214102818b049e0c0437184111ae902362eb8248804b023448c8025076a239a147c63f04e60a3c1ac42038732274a060c9ad13c610fc2238635084e030438281990406081c285432789ee1452186c38b074d08ce63582ee8417082c01884da81ab0c9c19186bb01a9009601284a0822f1abc635830c81d71abc4cf40e5893a01be10d84dc804b00940728495011a2464119891509de245c03784f301162c7c3ed879b0fa226a43e98731028a121c46a891d0626036425f88f70dce104425b84b509ba2e4c07583ed04ea0bfc2e8857903c20af408b821a81cb12541198915011a246466286af120a121c005898b0c9e244c2c087d314da0d3c072423384660092280c6b514ce0bbc2f98c68846708cc046891911aa)) (q (ReplayFast.packedGroup 6 0x66c2a0851907b61abc1d4419b80ba0114102826b023a08cc07083990556080a02ec005019a0114102858100ba0414275853b17a60f142f585190336333c0de8adf079a08bc310815d870e295202ec045040a0014066858104d604744c682030b0204142974045800a03340c6858101c613ac0ae8233008a03840d581fd0382085463c819b068e2f4c28d826b02ce020c29f811d02161a1414881770b6e2f0c10187f515a61e0402e41c1800a0634071804501c207f42c080cd02ba09cc14780830b0209cc147816702ee0bfc34282910c8208cc3c487f50fee1fe43a087c10f3609ec25683750502115c29f80cf02162a2c20881c10c190a3e275853b0802146213dcabd050214fc0854215800a15ac06641fd8d0a03342c08487093204746b886810cf60a3c17281d117a6066c2b541ab83fa038a022c15d0d0a0a44022415d800a033427586850b02150413d826b023a14640ae81d107b505763428291031a09ec0b38581000a09ac08e815d0f121fd439e80cd09d6150428d817f0a320d1c129825d0b0e162408280e101c60de411382d102f21b940d58089044e05e437287f50ece1a140b38541037e13ac02183e5008e042c22d841106fe0d9c6f341ab837e010c071818d02ce1e243fa8685019a13ac2a081770e820d1c30181ab03960a740678215053e042a10ac357042a03160b180c4853f1fd43b38a1702cd09ee002868504f60a440ae858101c609fc24c8265019a160408280e10a8213ac513829f0ba218846148a54853f0b5442c427f819a1504275811d0d761a5213dc005019a160408283a884c713ac0b9425d89e22c3a129c4eb0a82374a07ac4a701e907f622d810b002f13ac29f806d18520dcc00b4199885a1b7a0adc41309a903f625881fc81e7198c3d085df01e503d6252806a81e70bf44eb81d2817f198c17e802b0d21015e22d810b0013151406e400589fa038c0c6827b040a198c29e83510b1e16342c184e1044e16041bc8005095a12c425b84b502b6038407980f50e7a094c05f81d303d2002414886fa8013138421384250012015c0cc87750e1e0f0c07e83890f610026212842709c20b4c16882bd030a1d3400487af0eea0f0a05fc73d049e05c405f82d1030a099a129c73d0cc613842ef86890df62f7c213825281eb0384216818d0cc6089c3a587ad01ea0af412e82d307f503d6070842d031a089c0f481eb03a605c408682d304fe03c407a847f076a0074252832d00d60ef46ca83f104c60c3a12ec2c50ae603c41ce83b484a7089c0e9801d02e20614168415b8a9202c61028203096210b425a84b7095a13f4058827306ea115c1a98375103a151c29740b182ee10b4506820305f2089c32184f50156115c06380b701e214ac668821d03a606cc0ad82cb0e6a02743988757054a094a055c42d0c8613d450680b1015611fc3eb84a7094a2f2c6ff806a800b063427e83510a7a09ec0718379000906c626084bd002103ce17c82030d76034633e867b094a1e1205fc0bf0f021cf4222850305a1001610286630b1e163427082270b020a440bb82ff055e0384002829f03d215942688699084e099c12e87f50fe61c1c39181530e821cc4169809d054203cc0d880d105390a7e00280e102ee0bfc33184e1044e0a7c16486990ba20e5c1d342c98fea1fcc5ef8731101a077415e82d302a50a7e0bb82ff04060b2425f400581c205dc17f866309c2089c00281eb030a0f7c2118395074e0e5c14f8202872f1aec40243958ba217bc34c81370fea1fcc39e873105a20e5416242af82ee198c2c7858d09c2160415781eb07be001417f82270846152405982030fe61fe4398879b054a0af41628233058e1a04243839709ae116c166c03702150abe0bb82ff0b0212a42ee85df0aca0f7c1138427084a09740f681530a920abc10182cd0a4912a6331822709a21a64210825d0ff215240a9879b04062f6c506845b0952042a2a4c6bb13150e2638882c482bb0bfc0bb415b82ba056c1c443ff857a0b1416583fe8a870f7c0bb43ff81f2074a187c0e104060a7c0bb427b81c613f41a8853d0d5a09ec22d8029021617ac351875300f2119213dc4fd031a0d4429e85eb0d5a09ec25686a084f71ab42c0827b0d461a843a9801509121ab401482ef00f23374232840502161354505864c84f7005424484230d5a163c2c684e1044e160428086a30ea60c3c13d8cdd0f2a2ed213dc6690e6609ec1d2847084f71ccc3a487f104f603da1e6c5ff15be0ffc1f986a7079914f60c681670b06033223ac6ad13910f36082853b13b20f32135c18d0b0a059a03ec07d0751081e244809480fb038403e8773117a00dc5c0407d8a02038403e845d117d01f6463811711961f4c4e280151676166c011807d0cea081c3ed879b0626202c13584b308ea00c41d384dd082200dc45e4475822e232c3e989c5099d09ae3ed879b002a231c08b807d11961f4c4e28b3b0b36008c33a82070b02352413588c309da1ccc4ed831310162c6c26b8031002a04dc07c85fd08e909ae00a87d3022e271413588ca8a5f250c0bb851d854a08ca254c545089a037219bc4eb066d095606c8a2c817b02f412a4483804614721d0c66907410526704814888db11b425443bb88da0eea084c46d02110096241802488fb11f4012447f88fe0092295cd45004911ee23d8024894f) (ReplayFast.packedGroup 6 0x22e40e08469001e00cc46d82650aa20104470801500321ad4001807b002616042dd8a030b7a04ac08682f5061600441f185f10c4a101446f817708c2122c59d87eb09f633a43cd81e901f201ba009c6b504ca322c5b1801280830e9c007803311b615441d482650382018402085d10c4213ac08c8a54808301840e081770082237c1d3800f0066236c1d488b9028e023c17a838b16dd051e1d481610066236c00783a7023204ee131801082330e9c007803311b603fe2a880ea81cb0edc2bb408f91be008c2a8826511720c8c072808f01d713ac51340e582ee036406dc38b0d1d023e25684b1085a154427581730022035c0ab845702020dd45ab806b06ba1482030c1770082237c1d3800f0066236c2a880d907521604501816301b61f844d484eb144e05cc00880d700c22dbc18082f50362066a030c03311b6003c02088df07520e9c2d480031406058c086858100460994030832305ea023a06dc47911bd023e2ef85dd02ee22e406c8a39031e0b543ee84fb19d21f845a4856d02821be40e980a7183901860bb81c100821604234846111be008c16380da80830e9c007803311b615441d48265038211a41898c2b0b76187c06885d10e4e05da019c1c108d205dc06c80330ee61f444d4808f0876018400783a9062622e40bb81c108d200cc047843b0082237c3b987d1135203643c48003137e1f6c3cd87d90f821f4c4d6841108c213f440783a7095a10b422080eb090e129c25284dd01ca01ac08a87df1b1d03ae613847d07621e12072c4b701b220243c4841108c213740af821b0e26176c111897b0402061c1e3863315cd01060bb87730fa226a406c88090fb61e6c3e989c508221184407865b0082262400f8b6f096e176c072821e811f05dc0e0846911721dcc3ed879b0fa627142088461101e0ea41898015011e008c46f848b07aa262400f8b3b09ba12cc2cd8030811f00540bb81c108d222e43b987db0f361f643e087d3135a1044230800f101e0ea418980eb0d5e121c22086e709ba0bb421184ad096631fc35080310ba20802019c00f00660704234817701b20e9c0df83a9062611843b984110fb21f443ed87c1145226a43cd808f0efe03fc24381190276057c075871708761b942a084eb154a010c00183850b622ac2047c2f502ee036418984ad017a3664470404182ee118440783d50806171a019c177038211a40a388df006622e2007c177001e355c047843b00820704234844b1172036440783a7037e0ea43b987d30fb21f444e287c1135205a40c5802311be1a4c2ca8d7b1712262425b822302a505a617a8168831719bc0bb81c108d2003c6ab88b90ee61f444d487d914521f4c4d689e308221184047843b0896036440783a7037e1e2440481db096e11041a7818b070a1a4402185db0839076e0bb80d906861dca0b4c7730fb61e6c3e889a90fb21f04208846101b20c4c05e877f01fe056408c813b0646090c307860d0b32165c2ed820a817b12dc25a86870d1a1834100822108a602f2047c177038211a422580150ee61f4c4d6849511a5003e02081c108d205dc22588b9074e0ea41328461001e238400c86b500f6000c5b28325061600442f8808f11be0b540b4408f802a35fc4fb8d2107ae11b2007c1c108d205dc02083a9074e099445c87730fa6003c6bf81da80e31f444d484b1091600fa007c44b02ee0704234804107520e9c13287730fb61e6c3e889a90fa627144d68461090e01c40ac816109ba1014047800f0046237c57d81130b0215d4512408f875205dc0b18487074e09940e0846905ea0c6c04789f71a4211042e88c8512f5023e0bb80d90046237c3488ac315f501c60bb81c108d201041d483a704ca1dcc3e988b903ea0caa020c3a7008201c42a388da80e30b1c0e0846902ee112c06c83a7037e0ea4230877308221f4c3ec87d1138a28a44d4808f147201c408b843b158e20841f681b3036a1b843b18043070a0e0c199836880e319b433385c68083112c1d383a900e208740b08163063e0c5c18e80410bde20145a589f702550876038844b074e0ea410e804113aa0bd41d383a904ca0b1c0e0846902ee03643b987d30fa227144d4822f1b721e142c080230ce6237a117c3a7075209942bd8b4b000617442f587a1087501060e0846902ee11840208d570ee610443ec8a29045d08760e0846902ee118402087730fa61f64514821d1aae1044117cced070908761d488b903eb1aec0edc00111bd051e60788d2811f008c59788de80e30b1c2258177074e0ea41f280710486099412f8d57028e0ba40fa81b709ee076c0bf808f02ee355c0e0846908c21dcc2088af30fb2000c3e0821c83eb0ea422582c702ee355c0a382e9038211a40fa84610ee6104430787d91baa1f04279821d8c1a17445bb4147838211a40bb802311be165433987e713b61dca076c0d702c2051c07684c102ad084610a855d04ca084431042158bda06a2108c417035107f60b085ee838300dc1d341a5855608ca00dc01b09ea0dd42268344833704040ab415d88462f7c37d84e90ad2159c07b852680bb03c423f4045802a12242118669095a0bbc3f88471091a087407c8362800b001406684eb008a08142c0805d033614ec5e983c50bd6146456f81a507e605720d2c2110c4207240d2419b808a0814135811d00ba001406684eb0b02)))) (q (q (q (ReplayFast.packedGroup 6 0x14c46d883670a9d01061d3800f05460ea40068033058e0e5c020821501cd01665648440806b0ec4035403388822b2400782a30066355c22083a700fa00343ec8a29006a01642e88c0709e615dc01b8a1f1a760d9c28c854e80b3003c15187d1135201f44ab88cc806b00cc2208035008f003c6ab83a7054601f446680d90fa226a41cf87d9145206fc22e8ac7060e06d43728043074e15042a6844b140e11a201ac00f054601f433388cc806711041d3800f054600341d4803308ba0104011803511950106132807d119a1aec6bf832b090e056422880d08067110400782a300fa23341d4845d0066232c3c282ff0cce193c12a87d3095a12c4398842d094a017404e40338882003c151845d00fa233432d8034801b01641d3800f054601f446683a900660104465800d04ca011c23485810ee61f4c4e281ba80b30ea41d38033008200342258581023a016404280150032000c6cf8b3a810b01641d483a70066010408e800d04ca011c08580e10896160421d844108b6126465f87e70e7e1e0421f84470c6a0a2c2854059874e003401983a904ca011c11d404184ca27dc35d8040808f011c2ae8cb5042e077a019c059038200cc085845b01c5016602c843b001a0704019810b02ce112c2c083a7037e021431a8411088208ec2128c8f0a0a17643d3876b11360e141b480430ec21b82042c0330382042c0b383a7001e003402c843b052210442c081bf0cce021404487650f7a1fcc54a83070bb206cc370823b1ae90226019800d0382042c070844b0b02110411d8088814f00440f984808113278c4d6844317d1021633385810bb60b6c1cf406f891633240914059801a0704019810b08960ea4220811702ce008c1d9811c8067070400782a300fa233433383a9074e06fc00782a31016003403e88cd0896355c23480330b0201bc603805902d21dcc3e889a90fb228a43e0846108220364183869304461b842208043069e0e12019c4690b020e9c00782a300fa23346ab8023119600341d48313037e112c405841100de11843b9860f0bb62b043e9849f093a271418181ff0ce500361d3800f01120a8c03e800d0b52355c2d883a917b2058c0198581010a150402383e5032e0f64008836b150a0312042c0ff08d100361d483a7001e00cc04482a300fa0034603850d119a16ec4658a0302c604340d485bd0006177c2ee8313010a004409b821b014e11a4220845f074e0ea41328323058e12640ab84ad0fa9029e0d48cbb09d6280c2a885d102a2055434f887717362ff40e580c4810b0e9c00685d11c110036220800f01120a8c40583a700fa23340198581037e0ea418980a70b522f642d88d57021a058c01188cb001a11a42ab8084814f029c0078089054601f417f88cc814f0e9c0078089054601f400188cd01b2029c6ab87890fea276c607808f806e11a2042c467008e023c08c80ef0022326c0978084814f01f446680d90b0216ec46584990e31022627e800f074e0384137808908760a4408085bb140616a4011811d05fe000c08682270b0206fc00082d503b233a427d87f316921f9c0a081e703d607a43d089d70e7a06cc0e9856d0e021c7437d819104ce029c0614101811210ec00783a902ce04ac080816302bd0406095811d01c20e2c095808902ca04740118167052210ec00780e104de00cc1d383a9060e049412c8011030e071c17f87890d26063425684b117b210b4080847e830f160417a87890d261a444eb818d0962176c0d381d305aa076467484fb17b21c3c39587e70f96043439e8bd705190496011832b065210ac10c82f50d260bcc25684b1024a10b423f415f97b2000c5e187f3138a08e2095c5b1011200cc09582f50876000c33183a9066a058c04182e902ce0a442c086910fee1f040af8a950215057e1d383a9008e155c0428119002104ae044843b0b62000c1d4800f066a058c04182e902ce16041918243167a2f0a08cc0d7011f119c5b6408987520e641d4803306420e9c04482650b7a1ad40954089874e022404782ee811316040b383a9074e00cc190811d002a2cec3f487c107b20464121825f02be0f740448a930215057e07485ca82330ea41d38033064204640ab808f0021055e0b08e0d01ae08646c8815682330ea41d380330642023c0088b571c19023e3008e088113011c2ab839a8067160400783a90066023c03e82a30732003c03e82a3023a059c11383a9002a0f8c18980890216038c06dc41109162cec3f5879b0fce1e043f4845b08462af463f89f9087e302464f84dd09660a2c14483490436057c0188713048a07740f182088113022404385ff1911023e1d3808f059a003c04780e10066059c21d8581075204645ec85b10046047406d84ad096210b41db83b5024e11f206dc411021a0a441f1831301b6176c0a38afb0fc21fac4d4879b060e086c26c41478932038a08cc033011e003c21d80030106198c0b382910b020bfc16d8690811f00cc2c0800f07520a8c6ab808f02c6070423480ff0b62301c03740ff8822118401188cb02ca1dcc30787d304862714598832a811f00cc6ab800f054616041d383a917b2301c2a0806f08d2011c250836f07a201aa037c773134e2a52006cc0f0fa61f643e889c50f8226a4339800d0c1232440ff830280c30ebc21a404185d22d92019c0ff074d003e1d48313074e) (ReplayFast.packedGroup 6 0xbec3d040a788ba2392012c02511ca07941bd8be5079d0096012809795921dcc47a808f806e017a012c47701b20dec3e889a91546023c33581d106f62d7406c89bf0d2610b42568025094a129c035833504a6025c15d408f9a520794047837b1a520434080837b1a5204340e880db16ba0ab44df88c50cfa19ec2528bca811f0dec694810d0cd6036441389291242023c053845d0b1a163c32787d30fa226b439889a909fe02fc079856502a60b2c12782bd058204440ea410d8cd603644098be511d623b4474845d0e06193c3e987d10f5626a44bf882107da1e8415c81eb03a6099c56c41019a52117417b8581014e0dec06c8aa308d5029e1bd8d290cd60364494808f08ba193c3e889a9137e1a4c21684ad124213843e989e3014e0dcc5ba40ff8002305402f40f1806e2512072c37316bd036e2e98990818b190426540c384e631e42b540c193b6014a01ac95b006902f60d08000814f388c485409f91a2236c46c817b11a502763568af70bd6151c4f982ef04d2096c6e1408f85f224d2044c3bb0afd0216258825480f7199c12a4053854e014a03ac2030ee6238a02fc52f128a080a02ec4b303a500ce0bb868505220de453040258cf619fc10c847d08fe25c46c8401f8d3a113a009c02508fa053c57f400d89221ea2000c3a70752007c132800d00021ad403d8547002500060e083a70752007c0068033000101661dc84f90aed00ce1328547001f2edc2bd8ba1091d000e27b8af080030ea41d3800d003e00cc0028291087607040078001100a07f4001400185fe151c13280e10d76047400082d519d20efc5a485d101e212b431086530d3e0fdc1eb8ba08007003c21d803305fe0ea41d3800d003e151c00186630522070413280e104de20143138db913aa0cac2e885ef151e2d5c1eb8155029a19bc1fb844104fe12c421184e109a100060008a8c803f0e9c01b801e808301041d88a31004a11f40a780a6803f00cc071805d087600cc0b38291003e042c006800f074e018402c84a7094a01ac02f8003010636ec12980cc80bf0e9c00780330216038403084a7094a01ac243845b04de003427982ff0cce017c0f0807504a608ec0424075801e01d44ab40858fea1fcc3c08731088e0a2415e405f8cce00cc085845b0822003c070826f001a0e9c1d483e916ee05fc0cf85d1089608ec4ab8a770fea1fcc39f878100be10f42234075801e00cc08580e100c20e9c1d484a50f0a129c035800d04be064c21a804109e6121c22d841104de089c2e885770af234ec1dc847b03de083404f8011184a199c4108a85089608ec03e824108ae18ec1b3826706fa061462a406188b61994258842309122af43cb87950f261e0439989a9087e11c4552868f00ea0d341a483eb1705016600f800d074e0ea4042801f00ba10ec01981670216003400783a70006020c6dd80cd0a8201645e1868100c234ec3f982c719060092042c4f30082107c340878505ce0ec41f08a31067e32ec1b0405d803e045c1d4405989d62b7200fc03302ce0474011801f00b203341d4808500ba167407080010f2a00540858227001a0c4c245844103561b7406d4085823a038416a89a30029017602e8033002a042c1d483130882108c24584110fc21d1c3f3873d0f020384000879505aa089c22d82d1193e046c26e8143006101761d3854109d600345d940598066007c070811d02ce16540ec87e70f02042c00a849501c5007e148843b006604740118167001e03841d483a700b2007c25b84b500ba074c1c5839e80bb0ea4006803301c2047421d83a7001e0a440118059003e12c4216805d02ce042c2088227010a127c24e817105ba167459640858752003401980e1023a10ec1d3800f05220c4c0118059003e12c4216805d02ce042c2088227037e2d4c2cd859d02e20b7c4c488590fd21f843e089a90179017625b84b1095a059c2e880830d1a01f4279857903c20fe41138487093e127423f817101e21674674401f82ce042c208811d0046089c02e801f093a02140b882dd0b3a0bfc5a4408582ce0474011838b00e901f62ed83fc80eb0e7c18383fd0d1d007e02e84d913da1e543c985db0bb227144d4801f15f60c1c263405d9312127c0c04059823a016416f8989021e367202cc11d02ce089c1898059099a12dc25a821b0bb60c1438c859b0b3a00c202cc11d0046059c189805d00ea1fd43f987f70ff21d9c4e287c1003e1e6c0b3810b0822089c0df805909a901d61cf83070d1e176410d405d823a008c18984d305aa19d41ac87e10bb617644d4830704350166205817102f2126401886e30e6e1d7403a804304a20cbc2ca8a92808313cc2fb80e4806b00d42bb4033874e023c0198d570882003c1518041119601f446682ff0046202c607845f04aa1f4c3e889c5135232440484033888200cc00782a30082232c16c83a700fa2334405800d0752117424c821108d20164225834f0ee602543e986350782030202cc3a9001e0a8c1d3807d119a010401188cb088200cc1638265001a08442a3849900b20b5c13a82ff10160364275813b1c1a20b40a685cf04ba295469d844d0c42123c3e385d100060dd44ab87190b2229343fa815d07ed01662f68621008f0fd41f9869e80830e9c01b800f054611040208d5700fa233402c87d113521f6451489570ba2301c2798667008e)) (q (ReplayFast.packedGroup 6 0x403182e500520c4c2b185b109da309c2438085002e03d45ea8d3b149a0ce44a5857d067a04d40b087c701a9005e073864f0fb61e6c3e889a90fa61ccc06c866509620e440e6876d09ae1fc408780170dba086a021c4ad096210b42274035856e1e22014c00b0052248446d866705fe000403188fd0ee611843e98255135a12c4485834f055222c40a28487094e129422380b9075500a60058029006a0e4c3fa89db0002018c69540358052235c005800100c623e4230864f01e61f444d48d590ba200d415488ac80530364005800100c6010c33580e70c9e1f4c3ec87d113c628a44d4809f158e136c01480f3060e0e7c25681b517861d8c2168cc106ce0da45068457065a3552021c00b0002018c06c80e70c9e199c3e987d90fa2278c4d68a2913522b1c061880f11a623441f68821069e10440e981b3070a1b8402185fb038a093c5f740c38002002c03180e70c9e1f444d480f312ae174401a80c281e71f444d481ce818702bc03c408b8a9a2d1201ac00b05ca13cc045814500b2129c1398a590069029e216800b09e605146fc864304e6029621683b914f5027625884da812b242c22f88fc811f0aa4470404f855222c2014c9090ef61e22012c0e308b6042c22c84eb03560dcc052804f00da14fc61485350a2e190443585ff047a1e92010c0090c7a1ed2005c001004a002c071845b011d002e02f8085004a002c07182030052008402f407989e60a0429885330c860ddc025842e804313cc2fa81bf195200640b38015091203340858237092a10441268783135a1e04514879511360e1426e83670042070c2cb839d079500a601280cd01c6002c00a800506b60254356802908ea2bdc0aa807908ca14dc0854095804a06340bb800b01c603341018167012a147202ec4af00b9025600a82cd092a26c40bd4025804a015c0538024811b13b42fa8af9020a15e40258c61156a0d0469d80c2804b009402f8085820a17142314025993a002c0128015010a34a42118095013a0234471409d801600542118095054e2344046c5f509e60dcc538805e810b002c00a824909123412012c0250016027402f4025993a002c00a866d0016005423b864f0fb61e6c3e887d90f821f4c4d680d91a52108c4ca875108d6108c2448ae506961b742c18ad904ea09f446781ed011a0c540da40178962108c33280f30fa1002e000800b002e009429d816a804b0a44012800b002e16ac33680850406081407180cd02ee12c4244825708460f7c08087f2810b18440428911124e108c244809515fa240a042c085021b015c053c2a7014d0216336808482031ccc26f8235185a11c2079c391050503862f18ab881632bf4085405788ba234a012c3a90016005c2d585e309e6304c02c8579076209cc5e58d71094e00d40f8820d018e0a6200bc00b004a16ec00b81ab002e015c101800b004a08140718423091212c40c68663044e16ec2e78347087e0be43be89a90e8e1c6c12b8629074204a431785df0bba0ffa00bc00b004a16ec00b8057001600942dd8d030c2234a42e783470157108c4df84891575005e00b80e680af00941d4800b0b7614ec08282810331009601280e300ae0d6c21182050962150a02bc02501c6002c055842d00ad02ae000802501c602c43168421019a0d6c0c6800b000a081410180ab0dae1fd439f8100815705dc17d842101c6283431c862d040a198c0668203044e002c256810d0fe602fc07985d104ce07ac15282330a8e21dc13980ab0926031c11b80e1052a05fc163850b0dfe0af2086c42101c6033400589e30203002411b883681c309cc06382968163009410282bf004a06341ad80b1040a198c10186d70fea0de437d40b1804a081415f8001004a08140c68663019a0d6c0718203044e002c30280e10fe60bec1bc80f30df21bec3be874b171a02c416581e705790386102818d0cc60a441bc8748804b009468140dd89c2163c06e40978fb61e6c3e989ad0912117424a815a804b025c472845d004a193c43987d1135212fa04bc0971592009421940dd8312141a04bc0251212198c4698a130fea276c3b982b111ea00dc4544025896212dc256809711ca1174475842d001600941e787f513b6002403a4025919e23a447285d100561b8415488a50086151c01b869f00ea00944714097992e03741e787f513b6025a06ec4b7095a11ac005842d1a0a11742e8802b0dc20a9c158805f0086151c06e869f00a62344012c3670fb20d3c502400b8202080c01281d1021a002c34b80e10a820692086c001021a040406680e3004a074406d81110fea1e0424a808f811e042a088c10106f6074401280db0962296c101410d80020094080837b09e6174406680e304060744574841901b6121c21184b1021a1fd43f987810e661254238810b073a15dc2bf895b026204b4237804b01c9043606d8a2f02ed040606c802503a204040058abf0d2d04061bd810111ca11740868af5004a074406d83a8821b0ea408088ed06f6176447288e915921f444d487d30e66117440980d9004a0744574841901b6121c2588423137e1fc42388ae504521d4407d833103f5040608087f513b62b24682410181b20ea401281d106f6095c06dcae9094e12945e58bc8804b0dec012808301b61fdc3e0800502ce080c5548a95059a08ca06dc025031a0dec04180bf8522) (ReplayFast.packedGroup 6 0x40c132808701a6113406c800f0c7e09cc0b9837510ee00445db87c708ae174470684ad09820b1c56287f50fe61e044e284310266016a01dc0d7007635542f7881c801f0004069802f089a040c0df800f014e040404e808f02521dcc055807b0fb21f4404484ad096e28a44d480d108ae255c01583670dc20e02017c001036e0652007c001020609940698547001e021c05b85ef002221dc6e184850372031c0408295033a0c640fb802e816f113406c80b706ea21dc22b85d10602130205bc001018e02dc29580ef9c362cea043c0010a8e021c2f68377144e011c328857110ee287c34f863f0c42355406380b7097a03bc084414b858e30fa04fcd77054e213a03ac09f054e029a029c9db00a601d2093c0d9169101c606c807082470ed423e812710c500fe3e889a9007e02cc091412583f2133c0898c3f024a126468b849d05ae208440c814a81c3000429d85e901c1053600085eb0a7621dc13983270ad5052e0a9822500561e8209ec13d005905160008bd905c600f2046c08d000104fe3e989ad028a26540a5410f8b0204fa070c1030a7613ac35a80e1078902b6275844d015a168a081c001020a06840818bf91405038621b81bc8053000422c8028813705d404d80e081230fb404840c98892241a03fc0010b5e1bcc2f184f30a8e05cc513800310ee03d4008844d019201fa07dc0fb0a110266000842d09e60f9a044c001085a178c279854702e6000c5db887719a209cc542852b013202da028c001002a14fc27585f500a22d6455a853101360dc41b6808881f704e42ca810e806b044c07d8cf9021e345c01a84388297276c06c80fd025d051640c89110566242a0a1c00109d6276204ac095000d05060318000827f108c09f403189ba12cc0184007904e001c48541338266023a09ec3ef049104ee25182d9159503f624580fc826f0a1400041198b36103408c406d8a7e01b4614837308ce294c2ff82ef0f4904d6504881881ab124401687e10e360352051ca270f6a1ad421b832105de1a9a00bc2650a8e003a006c017001901c600b80708017002c0514039801600e201fc017007d04ce00582128263002c4114113802e044a097c00b027904b600b83b28257002c24d40678016019a094c00b0955049600586fc8247002c29641218016130a08ec00b0905046e00583508233005c5a94117802e344a088c00b0241043e0058d3c8203002c61c40fb802e346a07cc00b05e103d6005885a81e7005c51f40ef80162f32076c01713ad037e00b830681b7005c4bd40d5802e11ca068c00b1259031600581648187002c0a540a78016237a052c00b0239027e00588f0813b002c4874093801624ca047c00b1201021600b82c480fb005c15e40618016173202dc00b1249016600588b480af0ee42bf400f8b02003c0fc40338a8e17ac35a82651b8618941fa86a0804700c426e400781b2193c00387d280370ee400d40178046002e00581170522002c06282e5010a0c4c00b81770466038c019805b040a015c04985b1184e059c243806101ea2f540d18347026609cc02c83570ba2042c4ab841108b604d43fa87f9082a04dc3c0879b088e2af426e81150759018600580c50066015c02d80170126059c10280e302ee0184085853f02d5015e00b80c50066016c102808502ee00140c68057014e059c5e187f70f822ee4085853f0e2a066202dc00b05ca2a6c0684057802e038c21184890cd60634042823302ee089c10284b100b6059c04e805707be1fcc3fd80fb01f2139c274873308e204a41d181af0039016e019800b050e031202bc663091212c43f88c7d154900ce00b80e3010a08cc0bb82270016031406680330126059c1cc820500ae10b406d8085001613cc02d86430cee09cc14080a500b202bc1c6838f01da04d202bc6670912108c25883df01661fcc3fb87330f82123423980fb01f20904161807d06aa1824125822c8067027c00b835b031a001406680e3010a08cc0bb8227040a198c02b8167010600cc1bc82ff0c2a2f0c6f68409081e1fd43f98a9f17be20340c1830c8067005c33180e3084612c401940578cc6005c0718085046605dc11380a70912108c258837900661bec37885df0bba1e341d0848d025211c423983a501f603e400e826d035a05ba00bc0170186015c062800b050e005a02bc00b018a005c27780a70c0a021402b88ad116e22bc45188a90962138421183de80af023c1548056812f018c07340578cca236402b88d711a612c4244842315922bd444f83910bba00ac3bc8096818b037c06280d481bf005c06180d5810a0aea068c017018b0e640054085810a002c08b8290810b021400084c90015030e280800a814f002c35d80d10b8627dc07a8a42810b0004042801700160004053800506b60e640b380cd040a020c0718c8f01a6042a053c00b0002034c00b800b02ee038c0008399040a059c0858061014d005e00b809f822e002a014c163019603ba00bc0170f3e00a404280008053005c470816d002e002c000809f1222340456487d3135a0514488800b090e129c25283ab017200a4223409f8002002c00b89111a02108c2448ae5005308c411f4017805200040058063002e027c073864f0fa226a404e84db095a10b400582e50dbe02b4062828108ae0bac06f86810536068c07a409f8002021401440178016))) (q (q (ReplayFast.packedGroup 6 0x33243cd85810026042c55e80e28027001c02d800f09e614fc07181ab00b100460078003085a0664020804700360ee4288803f00ca0444009400f801e002402d8007002d003e004805b000a001c00780cd0b2a0054001823302ee0a9410180e3084617d4279837301ca070c025839d0af20c4409883d3095a01ac4b180e9042e0c2c5508022801f001c030805b001208140668595000608cc2b180e30022042c11d80190846124455b800f15061f9c3f0863709c6139405a820f0e7e1e043a384b9097617ec5f48445036601dc00e80a10176054c39781190f961a3404240198022001400180af09e610b402386428023001c102800900b6001c07180cd0b2a0dcc65f87e1135205dc05984670085000e00280110bea00642a0803d0292000c0a285230071006602d8009000e03340718019025a042a00cc0110bea022a008c00500b6001c00c803d028a080c0bb8205002232dc002800700b6006401e814504060b3c1bc82fb05221504102801109e630fc53987e10ba21d1c03e81e100ae019a00cc009000e016c01b80178216033409680e28023002402d80070b02165401e80cc801f001c02d8009019a038c11d849101e5002e26e81150966086a004c005000e059a002c0050012003c0a6805e800b016c003800f0406002c00280e3093200b43f089a9031a081400880090a76003c06184eb002e10dc0758a5515722b7c312856f03922ff200bc05b000e00240078203001600140718499005a1f844d48205031a13ac60280118ba202fa007c007001214ec27580a3000e016c10280e309320024081853b008e003c0088017197e1f9c3c08055068e013c2b54017800e002429d814301360012008c007001214ec0a181ab0b7a00ca007c009020614ec02381988013016c0038009001e080c0058005019a05dc65b820500220084085400f80b6001c00b8009019a038c00c800f0215006602d8007002e05dc07180090922108c0668afd0a0206341ad820505222e7c00684b106021f8413c82770612177c2ee89a9074a037c00e4017800e046c00c8291040a038c004806301610046003805b01c6003e59d89f50929002602d8007001e080c00580e3031a0334216800904761452007c05b000e007c11d80cd01c610b400880530a2a06342f1800f0a720134299400f8bc6014c025857f0af20ec437985af006a009c65e800e8023016c00380e3003e00540bb8313040a06fc00b8089197e06343f089a912ae037c01587430021007e2a2803b00a6119c2168373003d019e02080fe80c7001c02d8061019a125422d878101f90186003822680b7001c05240598922043c016400180f20002029c3370001013e28f8000809b0f24000404785020002020c273000100fe19d8000807b0414000403b81a6000201ac2e1000100ce3228000806303d4000402f99020002013c0cb0001008e1498000802304dc15a400f85360002003c011128a004403a8001000e125c0d0802301ce000400780150922131432782c70fa60a6c4d6824680470044694400780222514008800f002a01d401b802308ee14242ca8007027a35dc06087e68047004401b8075001e00640fc801100ea003c00a8b3b00a61f9a003c0110c9e1f4c4e2800f002a001c08b824919320322008c02f00220004017803d00c600fc22f800f002a124421180310626038401a877315ce0f5420880ef098a0bb43ed80270966167416c879b004500c60178011005e003c00a8141007a00fc248845f006200d41af8ca280631404007402f8002003c00a80d3006600bc0478001013a117c2118489194a2b92017c001001e005424580d301ce00bc019831301de0254327859b0b3a1f4c3ed89ad138a1e6c56582c705b22fcc05c89f91032143c01881cc80670004069800f002a00cc02d809d011e108c10340338002034c0178313001e0054073848b1a560254077811d06be1f4c3ed859b0b3a207c47c89c50f3610441ea813b006100be00080d30066003e0178945000200bc6818075001e068424b84eb0a8204145fe8581029217441e787f3138a04e2007c02f006e003c04f8b1e801f00bc03a800f0fa6271407d8116805f00bc007803b006900fe45382a911a100f60be88a880770004008879f0626036404b864f0fa61f4401f89ad138a26a409a8090806b013c46d402f8002003c062802f09d601342a0810515c606844c1814500ce0f7419c806b05c2052412f8c7b064900be000800f028204bc0df80d9012e34ac3ec87d1145226a40178101013a023c09480930256208407683ed08520e12017c001001e050469587d113521f4c3d589c5012e04bc06c813f006a10b4017803b0b02052c01e403b876201a427987d113521f4c4e280410aee121c2e88106805f0d9400d8098801f003c68186110186000407889450a8e01d4086802f03ae041457181a118ea190413985810672101c14d803b08ae0b1c2568126805f011c2e8802e808f00042a38877000609cc063804701f20a52023c547008e189430e826100fe0182023c047083500be17b80da801f0004007802f0a7631d4056402f8002003c00883370f3e0c4c06c80970c9e1f4c3e8803f00e227144d484ad096a10b409285e302460ee41f3401180b20aa4053400f8002040c0698097001e01cc4938121125e240c11f8528801f00042a3802f0076) (ReplayFast.packedGroup 3 0x360008009000e003c008800300b6004c03080e3019a124408987e70e7e05ec0858373001a18bc1ad80f3069608ac54087e10e361fb421185d7006e119c11980dd030603dc02280d508aa017406780a8801b004c02d8001000e000c071835b001a001c1bc4013802a004602d8003000e00040028291040a020c0bb82ff028e1c62007c001000e0632001c00100b60014003826a8003000c02f8009000e003c00880510216104400180490bea005400080130b0216cc5ec85b50a2600a400b84ad01d20c2c018802e802f01bc02d4013801e0234008c05b0012001c0bb82050022122c25880b30fea1fcc3fc8781138a)) (q (ReplayFast.packedGroup 2 0xa941198541017a21dc4c14001802e0c4c0008011000a001c007800900b6004c0718acd0fd61e6c3f38781002a042c006802508222af400589f8802f016c00980070922038a00ac01100da0036000805b0026000c0078061000e03340718491022600341ad87e1084609c4007805b00c2002400984b3023d) (ReplayFast.packedGroup 1 0xc004805b0026001c00a810b0cf2003c0048007002a003427585d10baa175c0bb80010406))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2476952 : (runProg 6 (evenMask 217) (s2476952,get4 s2476952 0) p2476952).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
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
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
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
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h28 h29 h48 h52 h58 h64 h76 h91 h106 h107 h115 h122 h125
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u12 := (R u76 Z527 76)
  have u92 := (R u28 Z1375 28)
  have u93 := (R u29 Z1428 29)
  have u43 := (R u107 Z2170 107)
  have u112 := (R u48 Z2435 48)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u115 (R u107 Z3039 107) 115) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2476952 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3900,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u6 Z1073 6),(R u71 Z2003 71),(R u115 Z2850 115)⟩,⟨⟨(R u71 Z309 71),(R Z3993 u106 106),(R u71 Z309 71),(R u71 Z309 71)⟩,(R u121 Z1252 121),(R Z2326 u125 125),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z610,Z4111,Z610,Z610⟩,(R u29 Z1549 29),Z2548,Z3412⟩,⟨Z847,(R Z1823 u52 52),Z2753,Z3710⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3926,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u7 Z1118 7),Z2064,Z2908⟩,⟨⟨(R u1 Z373 1),Z4032,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u28 Z1377 28),Z2346,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u70 Z661 70),Z4149,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1633,(R Z2593 u122 122),Z3495⟩,⟨Z886,Z1860,Z2771,Z3776⟩⟩,⟨⟨⟨Z141,(R Z3949 u91 91),Z141,Z141⟩,Z1158,(R Z2140 u58 58),(R u121 Z2944 121)⟩,⟨⟨(R Z442 u12 12),Z4054,(R Z442 u12 12),(R Z442 u12 12)⟩,(R u29 Z1452 29),(R u107 Z2421 107),(R Z3313 u112 112)⟩,⟨(R u7 Z701 7),(R u65 Z1679 65),(R u115 Z2677 115),Z3575⟩,⟨(R u28 Z956 28),(R u6 Z1912 6),Z2793,Z3829⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3973,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1202,(R u48 Z2240 48),(R u57 (R u29 Z3112 29) 57)⟩,⟨⟨(R u76 Z564 76),(R Z4076 u91 91),(R u76 Z564 76),(R u76 Z564 76)⟩,Z1518,(R u57 Z2493 57),Z3351⟩,⟨(R u76 Z771 76),(R Z1743 u106 106),Z2699,Z3642⟩,⟨Z1004,Z1952,(R Z2829 u51 51),Z3873⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3906,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1079,(R u48 Z2019 48),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u71 Z313 71),Z4001,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u28 Z1281 28),(R u48 Z2330 48),Z3228⟩,⟨⟨(R (R Z630 u69 69) u93 93),(R Z4118 u106 106),(R (R Z630 u69 69) u93 93),(R (R Z630 u69 69) u93 93)⟩,Z1559,(R (R Z2565 u52 52) u58 58),Z3441⟩,⟨Z858,Z1828,Z2757,Z3733⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3932,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u7 Z1130 7),(R u57 Z2081 57),(R u57 Z2919 57)⟩,⟨⟨Z391,(R Z4037 u106 106),Z391,Z391⟩,(R u28 Z1384 28),(R (R Z2377 u106 106) u112 112),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u70 Z670 70),Z4158,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1638 u92 92),(R u115 Z2630 115),Z3517⟩,⟨Z896,(R Z1875 u5 5),Z2780,Z3801⟩⟩,⟨⟨⟨Z190,Z3955,Z190,Z190⟩,Z1172,(R u107 Z2201 107),(R u57 Z3012 57)⟩,⟨⟨Z453,Z4060,Z453,Z453⟩,(R u29 Z1482 29),(R u107 Z2427 107),Z3317⟩,⟨(R u71 Z721 71),Z1695,(R u115 Z2681 115),Z3591⟩,⟨Z978,(R u6 Z1925 6),Z2802,Z3837⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3977,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1212,(R u107 (R u76 Z2259 76) 107),(R u57 Z3122 57)⟩,⟨⟨(R (R u76 Z576 76) u92 92),Z4095,(R (R u76 Z576 76) u92 92),(R (R u76 Z576 76) u92 92)⟩,Z1523,(R u57 Z2506 57),Z3373⟩,⟨(R u1 Z798 1),(R (R Z1772 u43 43) u51 51),Z2707,Z3656⟩,⟨(R u29 Z1019 29),(R u7 Z1968 7),Z2836,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3910 u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u70 Z1095 70),(R u48 Z2028 48),Z2886⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4007,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1303,Z2335,(R Z3233 u64 64)⟩,⟨⟨(R u6 Z638 6),(R Z4122 u106 106),(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R Z1586 u91 91) u93 93),Z2579,Z3456⟩,⟨Z868,Z1846,Z2761,Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3937,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1144 71),(R u121 (R u107 Z2106 107) 121),(R u57 Z2923 57)⟩,⟨⟨(R u65 Z405 65),Z4044,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u28 Z1393 28),(R u48 Z2385 48),Z3295⟩,⟨⟨(R u70 Z677 70),Z4162,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u1 Z1647 1),(R (R u115 Z2641 115) u123 123),Z3531⟩,⟨(R Z921 u51 51),Z1886,Z2784,Z3809⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3961,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1184,(R (R u107 Z2219 107) u123 123),Z3095⟩,⟨⟨(R (R Z496 u12 12) u43 43),(R Z4065 u91 91),(R (R Z496 u12 12) u43 43),(R (R Z496 u12 12) u43 43)⟩,(R u29 Z1486 29),(R u48 Z2444 48),Z3321⟩,⟨(R u71 Z729 71),Z1710,Z2686,Z3596⟩,⟨Z989,(R u70 Z1940 70),Z2806,Z3858⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3983,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u57 (R u29 Z1223 29) 57),Z2297,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z580,Z4100,Z580,Z580⟩,(R Z1531 u93 93),(R u121 Z2523 121),Z3380⟩,⟨(R u65 Z821 65),(R u115 Z1778 115),Z2722,Z3665⟩,⟨Z1037,(R u71 Z1988 71),Z2840,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3917 u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1103 70),Z2049,Z2896⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4011,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1320 u122 122),(R u48 Z2341 48),Z3237⟩,⟨⟨(R u6 Z648 6),Z4137,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1617,(R Z2588 u122 122),Z3472⟩,⟨Z876,Z1850,Z2766,Z3761⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3945,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1152 71),Z2121,(R u57 Z2928 57)⟩,⟨⟨Z421,(R Z4048 u91 91),Z421,Z421⟩,(R u29 Z1439 29),Z2396,Z3303⟩,⟨⟨(R u7 Z688 7),Z4166,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u65 Z1670 65),(R (R u115 Z2646 115) u123 123),Z3550⟩,⟨(R u115 Z931 115),Z1895,Z2788,Z3824⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3969,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1194,Z2223,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨(R u107 Z513 107),(R Z4072 u91 91),(R u107 Z513 107),(R u107 Z513 107)⟩,(R u29 Z1491 29),(R (R u48 Z2459 48) u64 64),Z3333⟩,⟨Z739,Z1725,Z2690,Z3620⟩,⟨Z1000,(R u70 Z1947 70),Z2814,Z3862⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3989,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u57 Z1232 57),Z2303,Z3204⟩,⟨⟨(R u29 Z596 29),Z4106,(R u29 Z596 29),(R u29 Z596 29)⟩,(R u29 Z1538 29),(R u121 Z2531 121),Z3386⟩,⟨(R u65 Z832 65),Z1799,(R Z2748 u125 125),Z3689⟩,⟨(R u6 Z1063 6),(R u71 Z1997 71),(R u115 Z2845 115),Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3901,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u6 Z1074 6),(R u71 Z2004 71),Z2856⟩,⟨⟨(R u71 Z310 71),(R Z3994 u106 106),(R u71 Z310 71),(R u71 Z310 71)⟩,(R (R Z1263 u91 91) u93 93),(R Z2327 u125 125),(R Z3210 u122 122)⟩,⟨⟨Z613,Z4112,Z613,Z613⟩,(R u29 Z1550 29),Z2560,Z3415⟩,⟨Z849,(R Z1824 u52 52),Z2754,Z3712⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3929,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u7 Z1120 7),(R u57 Z2070 57),Z2909⟩,⟨⟨(R u1 Z376 1),(R Z4033 u91 91),(R u1 Z376 1),(R u1 Z376 1)⟩,(R u28 Z1379 28),Z2348,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u70 Z664 70),Z4150,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1634 u92 92),(R u115 Z2623 115),Z3500⟩,⟨Z889,Z1866,Z2776,Z3778⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z3950 u91 91),(R Z162 u12 12),(R Z162 u12 12)⟩,Z1163,(R Z2141 u58 58),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R Z443 u12 12),Z4056,(R Z443 u12 12),(R Z443 u12 12)⟩,(R u29 Z1453 29),Z2422,(R Z3314 u112 112)⟩,⟨(R u7 Z706 7),(R u65 Z1682 65),(R u115 Z2678 115),Z3581⟩,⟨(R u28 Z962 28),(R u6 Z1915 6),Z2794,Z3830⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3974,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1204,(R (R Z2247 u12 12) u43 43),(R u57 Z3116 57)⟩,⟨⟨(R u76 Z566 76),Z4090,(R u76 Z566 76),(R u76 Z566 76)⟩,Z1519,(R u57 Z2496 57),Z3352⟩,⟨(R u76 Z777 76),(R Z1744 u106 106),Z2700,Z3645⟩,⟨Z1005,Z1958,(R u115 Z2833 115),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3907,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u70 Z1086 70),(R u48 Z2022 48),(R Z2883 u64 64)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z4002,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u28 Z1283 28),(R u48 Z2332 48),Z3230⟩,⟨⟨(R (R Z632 u69 69) u93 93),(R Z4119 u106 106),(R (R Z632 u69 69) u93 93),(R (R Z632 u69 69) u93 93)⟩,Z1569,(R Z2566 u58 58),Z3443⟩,⟨Z860,Z1837,Z2758,Z3735⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3933,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1132,(R u57 Z2083 57),(R u57 Z2920 57)⟩,⟨⟨(R u65 Z396 65),Z4039,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u28 Z1386 28),(R (R Z2381 u106 106) u112 112),Z3291⟩,⟨⟨(R u70 Z673 70),Z4159,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1639 u92 92),(R u115 Z2632 115),Z3519⟩,⟨Z898,Z1880,Z2781,Z3803⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3956,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1176,(R u107 Z2211 107),Z3052⟩,⟨⟨(R u76 Z459 76),Z4061,(R u76 Z459 76),(R u76 Z459 76)⟩,(R u29 Z1483 29),(R Z2432 u112 112),Z3318⟩,⟨(R u71 Z723 71),Z1701,(R u115 Z2682 115),Z3593⟩,⟨Z980,Z1926,Z2803,Z3839⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3978,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1213,(R u76 Z2269 76),(R u57 (R u29 Z3123 29) 57)⟩,⟨⟨(R (R u76 Z577 76) u92 92),Z4097,(R (R u76 Z577 76) u92 92),(R (R u76 Z577 76) u92 92)⟩,Z1525,(R u121 (R u115 Z2516 115) 121),Z3375⟩,⟨(R u1 Z802 1),(R u107 Z1774 107),Z2712,Z3658⟩,⟨(R u29 Z1022 29),(R u7 Z1974 7),(R u115 Z2837 115),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3913,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u70 Z1099 70),Z2034,Z2887⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4008,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R (R Z1317 u92 92) u122 122),Z2337,(R Z3234 u64 64)⟩,⟨⟨(R u6 Z642 6),Z4133,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1587,Z2580,Z3469⟩,⟨Z872,Z1847,Z2762,Z3758⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3938,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1146 71),(R u121 Z2107 121),(R u57 Z2924 57)⟩,⟨⟨(R u65 Z408 65),Z4045,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u28 (R Z1400 u12 12) 28),(R u48 Z2386 48),Z3297⟩,⟨⟨(R u70 Z679 70),Z4163,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u1 Z1649 1),(R (R u115 Z2642 115) u123 123),Z3543⟩,⟨(R Z924 u51 51),Z1889,Z2785,Z3816⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3962,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1186,(R (R u107 Z2220 107) u123 123),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u76 Z501 76),(R (R Z4066 u91 91) u106 106),(R u76 Z501 76),(R u76 Z501 76)⟩,(R u29 Z1487 29),(R u48 Z2448 48),Z3327⟩,⟨(R u71 Z730 71),Z1716,Z2687,Z3611⟩,⟨Z990,(R u70 Z1941 70),Z2808,Z3859⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3984,(R u7 Z292 7),(R u7 Z292 7)⟩,(R u57 Z1225 57),Z2299,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u29 Z583 29),Z4101,(R u29 Z583 29),(R u29 Z583 29)⟩,(R Z1532 u93 93),(R u121 (R u115 Z2525 115) 121),Z3382⟩,⟨(R u65 Z824 65),(R u115 (R u107 Z1780 107) 115),Z2726,Z3668⟩,⟨Z1043,(R u71 Z1991 71),Z2841,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3918 u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1105,(R Z2059 u112 112),Z2903⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4012,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R (R Z1321 u92 92) u122 122),(R u48 Z2342 48),Z3245⟩,⟨⟨(R u6 Z650 6),Z4138,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1623,(R Z2589 u122 122),Z3483⟩,⟨Z880,Z1851,Z2767,Z3762⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3946,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1153 71),Z2124,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z428,Z4050,Z428,Z428⟩,(R u29 Z1440 29),Z2398,Z3305⟩,⟨⟨(R u7 Z694 7),Z4167,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u65 Z1673 65),(R u115 Z2674 115),Z3564⟩,⟨(R u115 Z937 115),(R Z1900 u69 69),Z2790,Z3826⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3970,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1196,(R u48 Z2234 48),(R u57 Z3106 57)⟩,⟨⟨(R u76 Z554 76),(R Z4073 u91 91),(R u76 Z554 76),(R u76 Z554 76)⟩,Z1494,(R (R u48 Z2460 48) u64 64),Z3335⟩,⟨(R u48 Z749 48),Z1731,Z2691,Z3633⟩,⟨(R Z1001 u92 92),(R u70 Z1949 70),Z2815,Z3863⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3990,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u57 (R u29 Z1234 29) 57),Z2304,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u29 Z599 29),Z4108,(R u29 Z599 29),(R u29 Z599 29)⟩,Z1541,(R u121 Z2532 121),Z3388⟩,⟨(R u65 Z837 65),Z1810,(R Z2750 u125 125),Z3696⟩,⟨(R u6 Z1067 6),(R u71 Z1999 71),Z2846,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3902,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u6 Z1076 6),Z2011,Z2859⟩,⟨⟨(R u71 Z311 71),Z3997,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1269,(R Z2328 u125 125),Z3211⟩,⟨⟨Z619,(R Z4114 u106 106),Z619,Z619⟩,Z1552,(R (R Z2562 u52 52) u58 58),Z3417⟩,⟨Z854,(R Z1825 u52 52),Z2755,Z3713⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3930,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u7 Z1124 7),(R u57 Z2072 57),Z2910⟩,⟨⟨(R u1 Z377 1),Z4035,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u28 Z1380 28),Z2363,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u70 Z667 70),Z4151,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1635 u92 92),(R u115 Z2626 115),Z3501⟩,⟨Z892,Z1869,Z2777,Z3780⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3953,(R Z163 u12 12),(R Z163 u12 12)⟩,Z1167,(R Z2142 u58 58),(R u57 Z3000 57)⟩,⟨⟨(R u76 Z448 76),Z4058,(R u76 Z448 76),(R u76 Z448 76)⟩,(R u29 Z1454 29),Z2424,(R Z3315 u112 112)⟩,⟨(R u71 Z714 71),Z1687,(R u115 Z2679 115),Z3585⟩,⟨(R u28 Z965 28),(R u6 Z1921 6),Z2796,Z3833⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3975,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1207,(R u107 Z2257 107),(R u57 Z3117 57)⟩,⟨⟨(R (R u76 Z574 76) u92 92),(R Z4091 u106 106),(R (R u76 Z574 76) u92 92),(R (R u76 Z574 76) u92 92)⟩,Z1520,(R u57 Z2497 57),Z3353⟩,⟨(R Z789 u112 112),(R Z1745 u106 106),Z2704,Z3653⟩,⟨(R u29 Z1009 29),(R u7 Z1962 7),Z2834,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3908,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u70 Z1089 70),Z2023,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z315,Z4005,Z315,Z315⟩,(R Z1294 u58 58),(R u48 Z2333 48),Z3231⟩,⟨⟨Z633,(R Z4120 u106 106),Z633,Z633⟩,Z1570,(R (R Z2567 u52 52) u58 58),Z3445⟩,⟨Z863,Z1839,Z2759,Z3737⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3934,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u71 Z1139 71),(R u121 (R u107 Z2102 107) 121),(R u57 Z2921 57)⟩,⟨⟨(R u65 Z399 65),Z4041,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u28 Z1388 28),Z2382,Z3292⟩,⟨⟨(R u70 Z674 70),Z4160,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1640,(R u115 Z2636 115),Z3521⟩,⟨Z900,Z1881,Z2782,Z3805⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z3957 u106 106),(R u6 Z256 6),(R u6 Z256 6)⟩,Z1178,(R u107 Z2214 107),(R u28 Z3062 28)⟩,⟨⟨(R Z472 u106 106),Z4062,(R Z472 u106 106),(R Z472 u106 106)⟩,(R u29 Z1484 29),(R u48 Z2439 48),Z3319⟩,⟨(R u71 Z726 71),Z1704,(R u115 Z2683 115),Z3594⟩,⟨Z981,(R u70 Z1935 70),Z2804,Z3840⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3981,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1216,Z2276,(R u57 (R u29 Z3124 29) 57)⟩,⟨⟨(R (R u76 Z578 76) u92 92),Z4098,(R (R u76 Z578 76) u92 92),(R (R u76 Z578 76) u92 92)⟩,Z1526,(R u121 Z2519 121),Z3376⟩,⟨(R u1 Z811 1),(R u115 Z1775 115),Z2713,Z3661⟩,⟨(R Z1027 u5 5),(R u7 Z1977 7),(R u115 Z2838 115),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3914,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u70 Z1100 70),Z2038,Z2890⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4009,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R (R Z1318 u92 92) u122 122),Z2339,(R Z3235 u64 64)⟩,⟨⟨(R u6 Z644 6),Z4135,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1611 u64 64),Z2583,Z3470⟩,⟨Z873,Z1848,Z2764,Z3759⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3940,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1148 71),(R u121 Z2109 121),(R u57 Z2926 57)⟩,⟨⟨(R u65 Z411 65),Z4046,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u28 (R Z1401 u12 12) 28),(R u48 Z2390 48),Z3299⟩,⟨⟨Z682,Z4164,Z682,Z682⟩,(R u1 Z1650 1),(R (R u115 Z2644 115) u123 123),Z3545⟩,⟨Z925,Z1890,Z2786,Z3817⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3965,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1189,(R (R u107 Z2221 107) u123 123),(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨(R u107 (R u76 Z504 76) 107),(R Z4068 u91 91),(R u107 (R u76 Z504 76) 107),(R u107 (R u76 Z504 76) 107)⟩,(R u29 Z1488 29),(R (R u48 Z2456 48) u64 64),Z3328⟩,⟨(R u71 Z732 71),Z1718,Z2688,Z3613⟩,⟨(R Z998 u92 92),(R u70 Z1944 70),Z2809,Z3860⟩⟩,⟨⟨⟨(R u7 Z295 7),(R Z3985 u91 91),(R u7 Z295 7),(R u7 Z295 7)⟩,(R u57 (R u29 Z1229 29) 57),Z2300,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u29 Z586 29),(R Z4102 u106 106),(R u29 Z586 29),(R u29 Z586 29)⟩,Z1534,(R u121 (R u115 Z2528 115) 121),Z3384⟩,⟨(R u65 Z826 65),(R u115 (R u107 Z1786 107) 115),Z2729,Z3670⟩,⟨(R (R Z1051 u69 69) u93 93),(R u71 Z1993 71),(R u115 Z2843 115),Z3883⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3922,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1110,(R Z2061 u112 112),Z2906⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4013,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1348,(R u48 Z2343 48),Z3246⟩,⟨⟨(R u6 Z651 6),Z4139,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1627,(R Z2591 u122 122),Z3488⟩,⟨Z882,Z1852,Z2768,Z3763⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3947,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1155 71),Z2126,(R u121 Z2942 121)⟩,⟨⟨Z431,Z4051,Z431,Z431⟩,(R u29 Z1450 29),(R u107 Z2419 107),Z3308⟩,⟨(R u7 Z695 7),(R u65 Z1675 65),(R u115 Z2675 115),Z3566⟩,⟨(R Z945 u91 91),(R Z1901 u69 69),Z2791,Z3827⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3971,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1198,(R u48 Z2235 48),(R u57 Z3110 57)⟩,⟨⟨(R u76 Z555 76),(R Z4074 u91 91),(R u76 Z555 76),(R u76 Z555 76)⟩,Z1499,(R (R u48 Z2461 48) u64 64),Z3337⟩,⟨(R u48 Z755 48),(R Z1741 u106 106),Z2692,Z3635⟩,⟨(R Z1002 u92 92),(R u70 Z1950 70),Z2820,Z3866⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3991,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u57 (R u29 Z1235 29) 57),(R Z2323 u125 125),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R Z602 u5 5),Z4109,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1544,Z2541,Z3390⟩,⟨Z840,(R Z1820 u52 52),(R Z2751 u125 125),Z3707⟩,⟨(R u6 Z1069 6),(R u71 Z2000 71),Z2847,Z3897⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3905,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u6 Z1077 6),Z2017,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u71 Z312 71),Z3998,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1275,Z2329,Z3227⟩,⟨⟨(R (R Z627 u69 69) u93 93),(R Z4116 u106 106),(R (R Z627 u69 69) u93 93),(R (R Z627 u69 69) u93 93)⟩,Z1553,(R (R Z2563 u52 52) u58 58),Z3424⟩,⟨Z856,Z1826,Z2756,Z3729⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3931,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u7 Z1126 7),(R u57 Z2074 57),Z2911⟩,⟨⟨(R u1 Z386 1),Z4036,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u28 Z1382 28),Z2365,(R Z3262 u123 123)⟩,⟨⟨(R u70 Z668 70),Z4152,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1636 u92 92),(R u115 Z2627 115),Z3510⟩,⟨Z894,(R Z1874 u5 5),Z2778,Z3782⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3954,(R u76 Z187 76),(R u76 Z187 76)⟩,Z1170,(R Z2143 u58 58),(R u57 Z3003 57)⟩,⟨⟨(R u76 Z450 76),Z4059,(R u76 Z450 76),(R u76 Z450 76)⟩,Z1481,(R u107 Z2425 107),(R Z3316 u112 112)⟩,⟨(R u71 Z720 71),Z1693,(R u115 Z2680 115),Z3589⟩,⟨(R Z974 u52 52),(R u6 Z1924 6),Z2797,Z3835⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3976,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1210,(R u107 (R u76 Z2258 76) 107),(R u57 (R u29 Z3118 29) 57)⟩,⟨⟨(R u76 Z575 76),Z4093,(R u76 Z575 76),(R u76 Z575 76)⟩,Z1522,(R u57 Z2505 57),Z3372⟩,⟨Z792,Z1746,Z2706,Z3654⟩,⟨(R u29 Z1013 29),(R u7 Z1967 7),Z2835,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3909 u91 91),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u70 Z1093 70),(R u48 Z2025 48),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4006,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1300,Z2334,(R Z3232 u64 64)⟩,⟨⟨(R u6 Z635 6),(R Z4121 u106 106),(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1581 u91 91) u93 93),Z2570,Z3446⟩,⟨Z866,Z1841,Z2760,Z3739⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3936,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u71 Z1142 71),(R u121 (R u107 Z2104 107) 121),(R u57 Z2922 57)⟩,⟨⟨(R u65 Z402 65),Z4043,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u28 Z1390 28),(R u48 Z2384 48),Z3294⟩,⟨⟨(R u70 Z676 70),Z4161,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u1 Z1644 1),(R u115 Z2639 115),Z3524⟩,⟨Z903,Z1883,Z2783,Z3806⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z3958 u106 106),(R u6 Z257 6),(R u6 Z257 6)⟩,Z1181,(R (R u107 Z2217 107) u123 123),(R (R (R Z3073 u52 52) u58 58) u64 64)⟩,⟨⟨Z474,(R Z4064 u91 91),Z474,Z474⟩,(R u29 Z1485 29),(R u48 Z2440 48),Z3320⟩,⟨(R u71 Z727 71),Z1707,Z2684,Z3595⟩,⟨Z984,(R u70 Z1938 70),Z2805,Z3854⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3982,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u57 Z1220 57),Z2283,Z3158⟩,⟨⟨(R (R u76 Z579 76) u92 92),Z4099,(R (R u76 Z579 76) u92 92),(R (R u76 Z579 76) u92 92)⟩,(R Z1528 u93 93),(R u121 Z2522 121),Z3378⟩,⟨Z814,(R u107 Z1777 107),Z2721,Z3663⟩,⟨Z1034,(R u7 Z1978 7),(R u115 Z2839 115),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3916,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1102 70),Z2043,Z2893⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4010,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R (R Z1319 u92 92) u122 122),(R u48 Z2340 48),(R Z3236 u64 64)⟩,⟨⟨(R u6 Z647 6),Z4136,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1616,Z2586,Z3471⟩,⟨Z875,Z1849,Z2765,Z3760⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3942,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1150 71),Z2119,(R u57 Z2927 57)⟩,⟨⟨Z417,Z4047,Z417,Z417⟩,(R u29 Z1430 29),(R u48 Z2392 48),Z3301⟩,⟨⟨Z686,Z4165,Z686,Z686⟩,(R u1 Z1659 1),(R (R u115 Z2645 115) u123 123),Z3546⟩,⟨(R u115 Z928 115),Z1892,Z2787,Z3823⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3966,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1191,(R (R u107 Z2222 107) u123 123),(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨(R u107 (R u76 Z507 76) 107),(R Z4070 u91 91),(R u107 (R u76 Z507 76) 107),(R u107 (R u76 Z507 76) 107)⟩,(R u29 Z1490 29),(R (R u48 Z2458 48) u64 64),Z3331⟩,⟨Z735,Z1722,Z2689,Z3615⟩,⟨(R Z999 u92 92),(R u70 Z1946 70),Z2810,Z3861⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z3986 u91 91),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u57 Z1231 57),Z2301,Z3198⟩,⟨⟨(R u29 Z590 29),Z4104,(R u29 Z590 29),(R u29 Z590 29)⟩,(R u29 Z1535 29),(R u121 (R u115 Z2529 115) 121),Z3385⟩,⟨(R u65 Z830 65),(R u115 (R u107 Z1789 107) 115),(R Z2747 u125 125),Z3674⟩,⟨(R (R Z1055 u69 69) u93 93),(R u71 Z1994 71),(R u115 Z2844 115),Z3884⟩⟩⟩,⟨⟨⟨⟨Z35,Z3925,Z35,Z35⟩,(R u7 Z1113 7),(R Z2062 u112 112),Z2907⟩,⟨⟨Z368,Z4014,Z368,Z368⟩,(R u28 Z1376 28),(R u48 Z2345 48),Z3247⟩,⟨⟨Z656,Z4148,Z656,Z656⟩,Z1629,(R Z2592 u122 122),Z3491⟩,⟨Z884,Z1858,Z2770,Z3775⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3948,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1156 71),(R Z2138 u58 58),(R u121 Z2943 121)⟩,⟨⟨Z440,(R Z4052 u106 106),Z440,Z440⟩,(R u29 Z1451 29),(R u107 Z2420 107),(R Z3311 u112 112)⟩,⟨(R u7 Z700 7),(R u65 Z1676 65),(R u115 Z2676 115),Z3572⟩,⟨Z951,Z1905,Z2792,Z3828⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3972,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1200,Z2237,(R u57 Z3111 57)⟩,⟨⟨(R u76 Z557 76),(R Z4075 u91 91),(R u76 Z557 76),(R u76 Z557 76)⟩,Z1500,Z2488,Z3341⟩,⟨(R Z760 u12 12),Z1742,Z2693,Z3641⟩,⟨(R Z1003 u92 92),(R u70 Z1951 70),Z2821,Z3868⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3992,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u121 Z1251 121),(R Z2325 u125 125),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z607,Z4110,Z607,Z607⟩,(R u29 Z1547 29),Z2547,Z3410⟩,⟨Z845,Z1821,(R Z2752 u125 125),Z3708⟩,⟨(R u6 Z1071 6),(R u71 Z2002 71),(R u115 Z2849 115),Z3898⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2476952 ok2476952)
