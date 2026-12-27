import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2477710 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 3424553) (lf 1204357) (lf 1204357)) (node (lf 132503030849705) (lf 15301640264) (lf 132503030849705) (lf 132503030849705)) (lf 120410282221763) (lf 131407143526567)) (node (node (lf 7748434236364146507923) (lf 3277151) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 66524279136281) (lf 14295916691) (lf 140203907735727)) (node (node (lf 1269787) (lf 12885991488) (lf 1269787) (lf 1269787)) (lf 139100906021021) (lf 52232909840411) (lf 141303956054201)) (node (node (lf 106113677893785) (lf 119856968712216) (lf 106113677893785) (lf 106113677893785)) (lf 141300197728441) (lf 140202699612319) (lf 1153061709118423230))) (node (node (node (lf 1188989885655154697) (lf 3473719) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 837769598330101906) (lf 136354072559706) (lf 837769598330101906) (lf 837769598330101906)) (lf 100344827939109294114947140) (lf 136904835899561)) (node (node (lf 117110136316053) (lf 3359083) (lf 117110136316053) (lf 117110136316053)) (lf 106115288719513) (lf 12544200349672429731908) (lf 1657386792527724592)) (node (node (lf 1286173) (lf 1523847) (lf 1286173) (lf 1286173)) (lf 69823216672799) (lf 9224371956933029675162) (lf 16980599003)) (node (node (lf 127005875364007) (lf 131952670539816) (lf 127005875364007) (lf 127005875364007)) (lf 14161600707) (lf 17248788689) (lf 17249050865))) (node (node (node (lf 918828892453732484) (lf 3547567) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 846777897163571364) (lf 139654620758136) (lf 846777897163571364) (lf 846777897163571364)) (lf 7449747535) (lf 8389501005)) (node (node (lf 12282175639) (lf 3252619) (lf 12282175639) (lf 12282175639)) (lf 9150449853405433594024) (lf 990910679573102740) (lf 132506789224625)) (node (node (lf 14832345237) (lf 12080783412) (lf 14832345237) (lf 14832345237)) (lf 140200551866543) (lf 16980353243) (lf 141304224768221)) (node (node (lf 128104984289445) (lf 12483739702) (lf 128104984289445) (lf 128104984289445)) (lf 1026932878448541828) (lf 1876069) (lf 3178761))) (node (node (node (lf 139273) (lf 3342673) (lf 139273) (lf 139273)) (lf 105015642742935) (lf 16040845519) (lf 1135037413527748780)) (node (node (lf 101715631349911) (lf 3539325) (lf 101715631349911) (lf 101715631349911)) (lf 1548349) (lf 66526426767385) (lf 1728691)) (node (node (lf 10671579287) (lf 15436226662) (lf 10671579287) (lf 10671579287)) (lf 11806208975238779568176) (lf 69825364451407) (lf 14093884496544902529118)) (node (node (lf 11879702695) (lf 15436562534) (lf 11879702695) (lf 11879702695)) (lf 44535120453641) (lf 1062977070778040484) (lf 3162391)))) (node (node (node (node (lf 1597587) (lf 3178801) (lf 1597587) (lf 1597587)) (node (lf 132504104607917) (lf 16912449608) (lf 132504104607917) (lf 132504104607917)) (lf 119860459299010) (lf 1071984270166999206)) (node (node (lf 46732801155093) (lf 3375461) (lf 46732801155093) (lf 46732801155093)) (lf 31339638497305) (lf 14698569923) (lf 1144046262788341934)) (node (node (lf 120407194837147) (lf 15301910628) (lf 120407194837147) (lf 120407194837147)) (lf 139101174472877) (lf 104576584816600607743361050) (lf 140754200232120)) (node (node (lf 7084274890716363292816) (lf 136349643374616) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115288670369) (lf 14967087313) (lf 141304359002353))) (node (node (node (lf 630801) (lf 3277117) (lf 630801) (lf 630801)) (node (lf 1387141674337476628) (lf 131956697071716) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 15906480331) (lf 1117020816129425576)) (node (node (lf 7822230218758660702340) (lf 3285391) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 136901614297241) (lf 12544200349672429617172) (lf 132507192107185)) (node (node (lf 6241394717) (lf 14630838362) (lf 6241394717) (lf 6241394717)) (lf 106115691405495) (lf 1810525) (lf 16846119099)) (node (node (lf 1035927981531652230) (lf 100067638165556) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 1613893) (lf 14564335777) (lf 141303956250817))) (node (node (node (lf 148439304486928) (lf 3162439) (lf 148439304486928) (lf 148439304486928)) (lf 846777897163456660) (lf 6375989319) (lf 68726792429645)) (node (node (lf 6715326495144419672198) (lf 3449251) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 9150449853405299277976) (lf 14564253847) (lf 9445818464107209818288)) (node (node (lf 2214846487) (lf 1523857) (lf 2214846487) (lf 2214846487)) (lf 7084410014100092207262) (lf 121510733455517) (lf 141304224653533)) (node (node (lf 8560118009301034123428) (lf 119858981978166) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1630279) (lf 23891583044) (lf 3244301))) (node (node (node (lf 1187977) (lf 3473749) (lf 1187977) (lf 1187977)) (lf 855785096552431766) (lf 62127843418185) (lf 7584211023)) (node (node (lf 88520954912905) (lf 3441023) (lf 88520954912905) (lf 88520954912905)) (lf 68723570810909) (lf 2040025) (lf 8121147447)) (node (node (lf 14966579351) (lf 16644186232) (lf 14966579351) (lf 14966579351)) (lf 106115691421881) (lf 14967070927) (lf 14093884494345342271550)) (node (node (lf 16040452263) (lf 17047175294) (lf 16040452263) (lf 16040452263)) (lf 12101460473106039095364) (lf 1892455) (lf 3375385)))) (node (node (node (node (lf 1351813) (lf 3391797) (lf 1351813) (lf 1351813)) (node (lf 8855301943827497320592) (lf 126458065109076) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 6241755211) (lf 132506789404901)) (node (node (lf 86321931657363) (lf 3506533) (lf 86321931657363) (lf 86321931657363)) (lf 66524816023593) (lf 48933972369429) (lf 1144045712428351662)) (node (node (lf 102815008776339) (lf 16912523388) (lf 102815008776339) (lf 102815008776339)) (lf 7084401006900703232156) (lf 121510733439131) (lf 2056315)) (node (node (lf 125906229502117) (lf 100066832859176) (lf 125906229502117) (lf 125906229502117)) (lf 9445602264933595480224) (lf 17248805081) (lf 17249067257))) (node (node (node (lf 1417361) (lf 3277119) (lf 1417361) (lf 1417361)) (node (lf 103915996995749) (lf 131956831289446) (lf 103915996995749) (lf 103915996995749)) (lf 14832738501) (lf 909421)) (node (node (lf 30238650343447) (lf 3457393) (lf 30238650343447) (lf 30238650343447)) (lf 101716973658265) (lf 121510599237781) (lf 132507191877809)) (node (node (lf 10805813403) (lf 16644104312) (lf 10805813403) (lf 10805813403)) (lf 106115691372719) (lf 68725718605901) (lf 68727731888189)) (node (node (lf 162731479343112) (lf 116560312827956) (lf 162731479343112) (lf 162731479343112)) (lf 55531042086981) (lf 1153043565163249824) (lf 3219847))) (node (node (node (lf 1302663) (lf 3424585) (lf 1302663) (lf 1302663)) (lf 1396180759429439510) (lf 14027448519) (lf 139104396091597)) (node (node (lf 84626873552489231146975240) (lf 3187075) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 105015911276699) (lf 122060287918230) (lf 974931)) (node (node (lf 6375596059) (lf 1187912) (lf 6375596059) (lf 6375596059)) (lf 9371810785588483047582) (lf 16980353237) (lf 1153060609606910172)) (node (node (lf 8560118009301034107016) (lf 136351656640566) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 13893165251) (lf 128108474425509) (lf 3162383))) (node (node (node (lf 10134659219) (lf 3391835) (lf 10134659219) (lf 10134659219)) (lf 31339772813353) (lf 16174948559) (lf 8523735143)) (node (node (lf 119309428007061) (lf 1106053) (lf 119309428007061) (lf 119309428007061)) (lf 106115557187765) (lf 14564368537) (lf 2039929)) (node (node (lf 35736342749209) (lf 17046839422) (lf 35736342749209) (lf 35736342749209)) (lf 106115691389105) (lf 2089183) (lf 141304358985919)) (node (node (lf 62126769446953) (lf 125357211287616) (lf 62126769446953) (lf 62126769446953)) (lf 12101460473106039095304) (lf 1612353545167495238) (lf 3490073)))) (node (node (node (node (lf 1368199) (lf 3522869) (lf 1368199) (lf 1368199)) (node (lf 12148170899) (lf 139652204838996) (lf 12148170899) (lf 12148170899)) (lf 7315529805) (lf 132506789404841)) (node (node (lf 117108525670547) (lf 3424615) (lf 117108525670547) (lf 117108525670547)) (lf 101717107974313) (lf 51133264076869) (lf 1657386792662171696)) (node (node (lf 837756402579759250) (lf 10201653272) (lf 837756402579759250) (lf 837756402579759250)) (lf 1564735) (lf 122610245066907) (lf 1040507)) (node (node (lf 1026919682631049348) (lf 116559507521576) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 13624713411) (lf 17248805025) (lf 17249067201))) (node (node (node (lf 1679493) (lf 3408193) (lf 1679493) (lf 1679493)) (node (lf 103916265447573) (lf 136355548954736) (lf 103916265447573) (lf 103916265447573)) (lf 1695823) (lf 8389533805)) (node (node (lf 100615582834835) (lf 3391859) (lf 100615582834835) (lf 100615582834835)) (lf 136902151184553) (lf 8117540287063797563540) (lf 141303419347121)) (node (node (lf 10805813397) (lf 10201735192) (lf 10805813397) (lf 10805813397)) (lf 140200686117023) (lf 12839352759550854397980) (lf 1711436586065559612)) (node (node (lf 101716168335525) (lf 131953475846196) (lf 101716168335525) (lf 101716168335525)) (lf 125907840311491) (lf 15504023779) (lf 3482023))) (node (node (node (lf 1695903) (lf 3162443) (lf 1695903) (lf 1695903)) (lf 105015777091735) (lf 14966972619) (lf 1135039063399366860)) (node (node (lf 84628054252200188107210760) (lf 3416479) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 9224227824150620029082) (lf 1777753) (lf 2056403)) (node (node (lf 10805829787) (lf 14630920282) (lf 10805829787) (lf 10805829787)) (lf 35738356260913) (lf 139103053717709) (lf 1139548160517701820)) (node (node (lf 12684992677) (lf 1523784) (lf 12684992677) (lf 12684992677)) (lf 1035941177349128326) (lf 130307766132901) (lf 3293455))) (node (node (node (lf 10403111059) (lf 3342685) (lf 10403111059) (lf 10403111059)) (lf 35737953558553) (lf 6107603027) (lf 140203907735783)) (node (node (lf 7969822190145161576596) (lf 11275378728) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 103916399665325) (lf 52233044189267) (lf 1693419988264353848)) (node (node (lf 10805829789) (lf 12483493912) (lf 10805829789) (lf 10805829789)) (lf 141300197744817) (lf 14967070927) (lf 140204578693311)) (node (node (lf 97318524526761) (lf 138551351017536) (lf 97318524526761) (lf 97318524526761)) (lf 6107553867) (lf 128108608643239) (lf 3211553))))) (node (node (node (node (node (lf 1597573) (lf 3457321) (lf 1597573) (lf 1597573)) (node (lf 132504104607919) (lf 15435874376) (lf 132504104607919) (lf 132504104607919)) (lf 120410416439491) (lf 127008828350631)) (node (node (lf 1220629) (lf 3318163) (lf 1220629) (lf 1220629)) (lf 35737953542185) (lf 1794259) (lf 140203773452495)) (node (node (lf 155033153011739) (lf 1089608) (lf 155033153011739) (lf 155033153011739)) (lf 106115557138605) (lf 104576584825608357357961290) (lf 136904835801273)) (node (node (lf 10805813401) (lf 125354526933016) (lf 10805813401) (lf 10805813401)) (lf 106115557105825) (lf 17114587343) (lf 1153061708313116862))) (node (node (node (lf 684626317392527492) (lf 3522871) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1482805) (lf 138553095848026) (lf 1482805) (lf 1482805)) (lf 14027432139) (lf 136905372803241)) (node (node (lf 117110136348821) (lf 3391851) (lf 117110136348821) (lf 117110136348821)) (lf 136902151184567) (lf 12544200349672429731860) (lf 132507192107241)) (node (node (lf 4093878299) (lf 12886007872) (lf 4093878299) (lf 4093878299)) (lf 1432179870104207390) (lf 9224371956933029609626) (lf 16980598971)) (node (node (lf 819750800968704134) (lf 136350717116456) (lf 819750800968704134) (lf 819750800968704134)) (lf 15235342531) (lf 14832771233) (lf 141304224686273))) (node (node (node (lf 253969) (lf 3178821) (lf 253969) (lf 253969)) (node (lf 846777897163571348) (lf 139654889193596) (lf 846777897163571348) (lf 846777897163571348)) (lf 5302214727) (lf 68727060930661)) (node (node (lf 10671546515) (lf 3375481) (lf 10671546515) (lf 10671546515)) (lf 9150449853405433594008) (lf 14564352151) (lf 9445818464107210014928)) (node (node (lf 14832607389) (lf 12214255633) (lf 14832607389) (lf 14832607389)) (lf 140200551866527) (lf 14832853149) (lf 139105067180253)) (node (node (lf 128105521160357) (lf 105565330604086) (lf 128105521160357) (lf 128105521160357)) (lf 1026937276495052932) (lf 195720318328900) (lf 3211529))) (node (node (node (lf 270353) (lf 3375445) (lf 270353) (lf 270353)) (lf 855785096552530086) (lf 8781650092566125297862) (lf 1957999)) (node (node (lf 119307817394327) (lf 3359103) (lf 119307817394327) (lf 119307817394327)) (lf 35738221977629) (lf 1777877) (lf 137454121795762)) (node (node (lf 12819095707) (lf 16107044881) (lf 12819095707) (lf 12819095707)) (lf 11806208975238779568160) (lf 69825364451359) (lf 14093884496544902529086)) (node (node (lf 12819243183) (lf 16107651184) (lf 12819243183) (lf 12819243183)) (lf 48933703852101) (lf 1044961022799544484) (lf 3211543)))) (node (node (node (node (lf 106662426886276) (lf 3211569) (lf 106662426886276) (lf 106662426886276)) (node (lf 132504104607913) (lf 17046683720) (lf 132504104607913) (lf 132504104607913)) (lf 119860593516738) (lf 1044962122311188646)) (node (node (lf 46732801187861) (lf 3391845) (lf 46732801187861) (lf 46732801187861)) (lf 66524279119913) (lf 14698569875) (lf 1080995317645164718)) (node (node (lf 102814874558611) (lf 15436128358) (lf 102814874558611) (lf 102814874558611)) (lf 139101174472861) (lf 122610379350219) (lf 136904768684216)) (node (node (lf 99517413531813) (lf 138548666662936) (lf 99517413531813) (lf 99517413531813)) (lf 7121298999747529801888) (lf 17248805085) (lf 17249067261))) (node (node (node (lf 630813) (lf 3309885) (lf 630813) (lf 630813)) (node (lf 169328549208084) (lf 136354743648356) (lf 169328549208084) (lf 169328549208084)) (lf 14027432133) (lf 1117024664621465768)) (node (node (lf 7822230220957683957892) (lf 3375473) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 106115288703145) (lf 119311307530437) (lf 141303419363561)) (node (node (lf 4093878293) (lf 15301927012) (lf 4093878293) (lf 4093878293)) (lf 106115691405487) (lf 51133398294605) (lf 1144052860663316666)) (node (node (lf 1384489) (lf 12483723316) (lf 1384489) (lf 1384489)) (lf 46734412161093) (lf 17248755873) (lf 17249018049))) (node (node (node (lf 1302673) (lf 3227975) (lf 1302673) (lf 1302673)) (lf 1499191) (lf 7449731143) (lf 139104396091621)) (node (node (lf 1253401) (lf 3473785) (lf 1253401) (lf 1253401)) (lf 105016045559987) (lf 14161600663) (lf 9445818464106941382832)) (node (node (lf 4228128799) (lf 12885426193) (lf 4228128799) (lf 4228128799)) (lf 9371810785588751548590) (lf 139103053766861) (lf 141304224653501)) (node (node (lf 8560081976655523119240) (lf 125356540198966) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 56630151028807) (lf 195720318328900) (lf 3260685))) (node (node (node (lf 1319057) (lf 3490133) (lf 1319057) (lf 1319057)) (lf 855784546461073558) (lf 12396576851988690042896) (lf 69826572574823)) (node (node (lf 101715631349909) (lf 3473791) (lf 101715631349909) (lf 101715631349909)) (lf 1423172670715232284) (lf 1777817) (lf 8523800679)) (node (node (lf 14966841503) (lf 16912449553) (lf 14966841503) (lf 14966841503)) (lf 106115691421873) (lf 17114587355) (lf 115457101795695841518534718)) (node (node (lf 16040583343) (lf 12885491776) (lf 16040583343) (lf 16040583343)) (lf 99135164195684672269221896) (lf 1612353545167495238) (lf 3408153)))) (node (node (node (node (lf 1613957) (lf 3424565) (lf 1613957) (lf 1613957)) (node (lf 8855301943827497287824) (lf 131955623329876) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 7315497035) (lf 136904835916005)) (node (node (lf 99516071190675) (lf 3539301) (lf 99516071190675) (lf 99516071190675)) (lf 66524816023577) (lf 51132995625029) (lf 1974385)) (node (node (lf 120407194820755) (lf 17046741118) (lf 120407194820755) (lf 120407194820755)) (lf 9298023808194401632412) (lf 138003542139083) (lf 8523849851)) (node (node (lf 810742502202318980) (lf 12483625000) (lf 810742502202318980) (lf 810742502202318980)) (lf 9445602264933327044768) (lf 14967054497) (lf 141304358969537))) (node (node (node (lf 1679505) (lf 3309887) (lf 1679505) (lf 1679505)) (node (lf 103915996995733) (lf 136354877866086) (lf 103915996995733) (lf 103915996995733)) (lf 15906480325) (lf 1630370142700273738)) (node (node (lf 152834129723415) (lf 3482023) (lf 152834129723415) (lf 152834129723415)) (lf 136901614280873) (lf 119311307415701) (lf 141303419347177)) (node (node (lf 10537361557) (lf 16912539772) (lf 10537361557) (lf 10537361557)) (lf 106115691372703) (lf 68725718605853) (lf 68726792364093)) (node (node (lf 1333096279248805896) (lf 119858847760436) (lf 1333096279248805896) (lf 1333096279248805896)) (lf 1459221259950293061) (lf 1153043565163184288) (lf 3350935))) (node (node (node (lf 1433735) (lf 3457353) (lf 1433735) (lf 1433735)) (lf 11437512784544570728470) (lf 14966989007) (lf 139104396091565)) (node (node (lf 84628054144109948558278664) (lf 3219847) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 138001528610971) (lf 118761350283414) (lf 1007699)) (node (node (lf 4228112407) (lf 14227767313) (lf 4228112407) (lf 4228112407)) (lf 9371806279240076607646) (lf 14832803997) (lf 1153060609606910140)) (node (node (lf 11879686309) (lf 138550679928886) (lf 11879686309) (lf 11879686309)) (lf 127007486173379) (lf 130307497681093) (lf 3211535))) (node (node (node (lf 10403094675) (lf 3440987) (lf 10403094675) (lf 10403094675)) (lf 31339772813337) (lf 16174948557) (lf 7449927759)) (node (node (lf 119309428072601) (lf 1089553) (lf 119309428072601) (lf 119309428072601)) (lf 106115557187757) (lf 136903762026649) (lf 206716307161176)) (node (node (lf 35736342732825) (lf 92369177608216) (lf 35736342732825) (lf 35736342732825)) (lf 106115691389089) (lf 1826975) (lf 141304358887615)) (node (node (lf 1369129474381381648) (lf 126456722931776) (lf 1369129474381381648) (lf 1369129474381381648)) (lf 12101460473106039078920) (lf 1612353545167495238) (lf 3522841)))) (node (node (node (node (lf 1630343) (lf 3359031) (lf 1630343) (lf 1630343)) (node (lf 12550856883) (lf 125358956118106) (lf 12550856883) (lf 12550856883)) (lf 6241755205) (lf 136904835915945)) (node (node (lf 117110136283283) (lf 3457383) (lf 117110136283283) (lf 117110136283283)) (lf 101717107974297) (lf 51133264076821) (lf 13577312605488510795824)) (node (node (lf 981871590655615122) (lf 11275395112) (lf 981871590655615122) (lf 981871590655615122)) (lf 35738356211743) (lf 138003676356811) (lf 8523833435)) (node (node (lf 100617059377319) (lf 119858042454056) (lf 100617059377319) (lf 100617059377319)) (lf 14161584323) (lf 14832836817) (lf 141304224751857))) (node (node (node (lf 1417373) (lf 3440961) (lf 1417373) (lf 1417373)) (node (lf 101716973625493) (lf 138554572243056) (lf 101716973625493) (lf 101716973625493)) (lf 5436465227) (lf 7584194637)) (node (node (lf 10268893331) (lf 3424627) (lf 10268893331) (lf 10268893331)) (lf 136902151184537) (lf 990910679573217428) (lf 132507057660081)) (node (node (lf 12684894365) (lf 11274616849) (lf 12684894365) (lf 12684894365)) (lf 105015911309487) (lf 12839492372788972978204) (lf 14020088513050138345532)) (node (node (lf 92919941079177) (lf 136351522422836) (lf 92919941079177) (lf 92919941079177)) (lf 125908377182403) (lf 15369789635) (lf 3514795))) (node (node (node (lf 1695919) (lf 3375437) (lf 1695919) (lf 1695919)) (lf 101717107859607) (lf 16040714443) (lf 1135039063399366828)) (node (node (lf 84628054252200188107194376) (lf 3441021) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 1126004373065261210) (lf 66526426865737) (lf 2056371)) (node (node (lf 10805829783) (lf 15301640209) (lf 10805829783) (lf 10805829783)) (lf 35738356260897) (lf 139103053717661) (lf 1153060608667254972)) (node (node (lf 15906218149) (lf 14228602964) (lf 15906218149) (lf 15906218149)) (lf 44535120453701) (lf 128108474179749) (lf 3326223))) (node (node (node (lf 12013723795) (lf 3162463) (lf 12013723795) (lf 12013723795)) (lf 66524816023607) (lf 1745107) (lf 132507192058063)) (node (node (lf 7969822186296669536392) (lf 12080685108) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103916399665309) (lf 52233044189259) (lf 206716306915384)) (node (node (lf 106113677910169) (lf 105563317338136) (lf 106113677910169) (lf 106113677910169)) (lf 141300197744801) (lf 17114587355) (lf 140203773386943)) (node (node (lf 106114751783085) (lf 139650862661696) (lf 106114751783085) (lf 106114751783085)) (lf 1486237360290627659) (lf 131407277777095) (lf 3277089))))) (node (node (node (node (node (lf 1204359) (lf 3506473) (lf 1204359) (lf 1204359)) (node (lf 106114751766697) (lf 16107044936) (lf 106114751766697) (lf 106114751766697)) (lf 113263389532354) (lf 131407143297191)) (node (node (lf 29139004497941) (lf 3342687) (lf 29139004497941) (lf 29139004497941)) (lf 35737953542169) (lf 1728707) (lf 140203773452463)) (node (node (lf 87421711769747) (lf 14228168788) (lf 87421711769747) (lf 87421711769747)) (lf 106115557138589) (lf 104576584825608357357961242) (lf 140754200363224)) (node (node (lf 12953329821) (lf 126454038577176) (lf 12953329821) (lf 12953329821)) (lf 141300197728433) (lf 17114587295) (lf 1148555359906676926))) (node (node (node (lf 756683911430455428) (lf 3178813) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1387141674337476628) (lf 139652607492186) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 13758980293) (lf 1117024664621465828)) (node (node (lf 6641530511650192507012) (lf 3441003) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 101717107875993) (lf 12544182333624451366932) (lf 141303419363565)) (node (node (lf 2214830101) (lf 1105992) (lf 2214830101) (lf 2214830101)) (lf 11732696719620923899934) (lf 9224362949183415074970) (lf 17114816731)) (node (node (lf 1035923583082487942) (lf 138549740404776) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 15235375299) (lf 17248788641) (lf 17249050817))) (node (node (node (lf 647185) (lf 3195205) (lf 647185) (lf 647185)) (lf 828761849185206420) (lf 6375989323) (lf 62129722662989)) (node (node (lf 12282159251) (lf 3408249) (lf 12282159251) (lf 12282159251)) (lf 9150418326558640242840) (lf 14967054535) (lf 9445818464107210014896)) (node (node (lf 8117414157133615939732) (lf 12215001142) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 140200551833775) (lf 121510733455565) (lf 139105067180221)) (node (node (lf 128104447385737) (lf 12214403126) (lf 128104447385737) (lf 128104447385737)) (lf 8412670172895966150788) (lf 23891640421) (lf 3178765))) (node (node (node (lf 401425) (lf 3391829) (lf 401425) (lf 401425)) (lf 855785096552530070) (lf 1712209) (lf 7584211047)) (node (node (lf 119307280507017) (lf 3383707) (lf 119307280507017) (lf 119307280507017)) (lf 68723839311925) (lf 16711885013) (lf 8523817079)) (node (node (lf 14966579355) (lf 16107315312) (lf 14966579355) (lf 14966579355)) (lf 11806208975238511067168) (lf 1576312102422429726) (lf 14093884496544902398014)) (node (node (lf 16040468655) (lf 16644522104) (lf 16040468655) (lf 16040468655)) (lf 44535120437257) (lf 1062975421309026468) (lf 3227927)))) (node (node (node (node (lf 1122437) (lf 3309873) (lf 1122437) (lf 1122437)) (node (lf 7084346957107568115856) (lf 119860995244116) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 1679437) (lf 1071984270166769830)) (node (node (lf 1243022086335823893) (lf 3424613) (lf 1243022086335823893) (lf 1243022086335823893)) (lf 66524279119897) (lf 1744981) (lf 1144046262788145326)) (node (node (lf 120407060603027) (lf 16107217008) (lf 120407060603027) (lf 120407060603027)) (lf 139100905971885) (lf 138003676373211) (lf 1153058409375531192)) (node (node (lf 125905692598437) (lf 139648178307096) (lf 125905692598437) (lf 125905692598437)) (lf 9445602264933595545776) (lf 14967087265) (lf 141304359002305))) (node (node (node (lf 147339658625040) (lf 3162431) (lf 147339658625040) (lf 147339658625040)) (node (lf 1387141674337476628) (lf 138553766936676) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 14832771277) (lf 1117024664621449384)) (node (node (lf 7822230220957885309060) (lf 3408241) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 106115288703129) (lf 121510330785989) (lf 132507192074449)) (node (node (lf 6241361941) (lf 15436144742) (lf 6241361941) (lf 6241361941)) (lf 106115691405471) (lf 68725718605909) (lf 2072701)) (node (node (lf 162731479400489) (lf 105565196386356) (lf 162731479400489) (lf 162731479400489)) (lf 55530505183301) (lf 1153043565163249872) (lf 17248952513))) (node (node (node (lf 1433745) (lf 3342663) (lf 1433745) (lf 1433745)) (lf 1396180759832100919) (lf 7449862223) (lf 132507057823949)) (node (node (lf 18143619768341) (lf 3506553) (lf 18143619768341) (lf 18143619768341)) (lf 105016045559963) (lf 14966907031) (lf 9445818463007429755056)) (node (node (lf 6375612447) (lf 12886089792) (lf 6375612447) (lf 6375612447)) (lf 9371810785588751548574) (lf 139103053766813) (lf 141304224522429)) (node (node (lf 8560118005452542083208) (lf 126456051843126) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 179225630408775) (lf 130307766132963) (lf 3293453))) (node (node (node (lf 1450129) (lf 3539285) (lf 1450129) (lf 1450129)) (lf 1515577) (lf 12396716465226540220432) (lf 62129856897103)) (node (node (lf 119307817394325) (lf 3506559) (lf 119307817394325) (lf 119307817394325)) (lf 1423205656265465884) (lf 16711884953) (lf 8523800631)) (node (node (lf 8191210140627843104918) (lf 16912621692) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115691421857) (lf 14967070879) (lf 141304358985967)) (node (node (lf 1071961176731410598) (lf 116561118134336) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 12101424440460528091144) (lf 196820501119079) (lf 3424537)))) (node (node (node (node (lf 1122439) (lf 3473717) (lf 1122439) (lf 1122439)) (node (lf 12282405043) (lf 136353669906516) (lf 12282405043) (lf 12282405043)) (lf 5436448837) (lf 128108608659625)) (node (node (lf 117108257235091) (lf 3359079) (lf 117108257235091) (lf 117108257235091)) (lf 66524279021593) (lf 51132995624981) (lf 62129856946225)) (node (node (lf 120409073901723) (lf 1105937) (lf 120409073901723) (lf 120409073901723)) (lf 9298010295745849426076) (lf 121510733373595) (lf 1024123)) (node (node (lf 1026915284316102788) (lf 105564391079976) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 9445602263833815416992) (lf 17248805073) (lf 17249067249))) (node (node (node (lf 1286277) (lf 3350935) (lf 1286277) (lf 1286277)) (node (lf 99517816152213) (lf 138553901154406) (lf 99517816152213) (lf 99517816152213)) (lf 15906611405) (lf 1941613)) (node (node (lf 152835740385303) (lf 3539313) (lf 152835740385303) (lf 152835740385303)) (lf 136901614280857) (lf 121510330671253) (lf 132507057856721)) (node (node (lf 12684861595) (lf 17046757502) (lf 12684861595) (lf 12684861595)) (lf 140200686117047) (lf 68725718556749) (lf 1711436586065690716)) (node (node (lf 1333096279248805896) (lf 125356405981236) (lf 1333096279248805896) (lf 1333096279248805896)) (lf 1459221260487196741) (lf 1153043564894748832) (lf 3416479))) (node (node (node (lf 1695879) (lf 3490121) (lf 1695879) (lf 1695879)) (lf 105015777091763) (lf 16040730831) (lf 139104127590605)) (node (node (lf 84628054252200188107210772) (lf 3375485) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 855787295844221082) (lf 122060287819926) (lf 203417839386706)) (node (node (lf 6375596055) (lf 14228267092) (lf 6375596055) (lf 6375596055)) (lf 1581121) (lf 16980353229) (lf 1153060609606779068)) (node (node (lf 12685025453) (lf 139650191573046) (lf 12685025453) (lf 12685025453)) (lf 15503777987) (lf 125909316706469) (lf 3244303))) (node (node (node (lf 12013707411) (lf 3490139) (lf 12013707411) (lf 12013707411)) (lf 66524279136309) (lf 1080978823360118928) (lf 8523735119)) (node (node (lf 6789122479188201341064) (lf 1187973) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 106115557187741) (lf 16711884953) (lf 206716307161144)) (node (node (lf 10625473221738958618640) (lf 98966247473176) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 141300197744825) (lf 17114587343) (lf 140204578824415)) (node (node (lf 1369155862660448272) (lf 131954281152576) (lf 1369155862660448272) (lf 1369155862660448272)) (lf 1663051) (lf 131407277777123) (lf 3195163)))) (node (node (node (node (lf 40134926082057) (lf 3408183) (lf 40134926082057) (lf 40134926082057)) (node (lf 12282388627) (lf 126458467762266) (lf 12282388627) (lf 12282388627)) (lf 7315497029) (lf 136905372803301)) (node (node (lf 99516339658901) (lf 3506535) (lf 99516339658901) (lf 99516339658901)) (lf 136901614297269) (lf 48933972254741) (lf 13577312605488510795824)) (node (node (lf 981886983952629915) (lf 12080701492) (lf 981886983952629915) (lf 981886983952629915)) (lf 69823350956087) (lf 9224371956933029675210) (lf 1007707)) (node (node (lf 127005338443943) (lf 125355600674856) (lf 127005338443943) (lf 127005338443943)) (lf 15235326147) (lf 17248788697) (lf 17249050873))) (node (node (node (lf 1679517) (lf 3473729) (lf 1679517) (lf 1679517)) (node (lf 103915996881045) (lf 139654083887216) (lf 103915996881045) (lf 103915996881045)) (lf 5436465223) (lf 8389501029)) (node (node (lf 100615985504407) (lf 3473779) (lf 100615985504407) (lf 100615985504407)) (lf 136901614182553) (lf 972894631594852500) (lf 141303419314385)) (node (node (lf 14832378013) (lf 11275477032) (lf 14832378013) (lf 14832378013)) (lf 105015911309471) (lf 14832853205) (lf 1711436585126035516)) (node (node (lf 128104447402149) (lf 138550545711156) (lf 128104447402149) (lf 128104447402149)) (lf 125908377247941) (lf 15504007363) (lf 3547567))) (node (node (node (lf 927837191354318982) (lf 3178833) (lf 927837191354318982) (lf 927837191354318982)) (lf 105015642841239) (lf 14966972615) (lf 1080994217999302828)) (node (node (lf 88520954929301) (lf 3473789) (lf 88520954929301) (lf 88520954929301)) (lf 1126003273486450842) (lf 48933972287513) (lf 1859795)) (node (node (lf 12819112095) (lf 15302008932) (lf 12819112095) (lf 12819112095)) (lf 35738356162593) (lf 9298154428528259072156) (lf 2089087)) (node (node (lf 15906349229) (lf 14631256154) (lf 15906349229) (lf 15906349229)) (lf 40136939708425) (lf 130307497435301) (lf 3178773))) (node (node (node (lf 12013756563) (lf 3211615) (lf 12013756563) (lf 12013756563)) (lf 31339772715033) (lf 14698586323) (lf 132507192058031)) (node (node (lf 7969822190145161576584) (lf 12214902838) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 139100906021045) (lf 51133398278219) (lf 141303956185305)) (node (node (lf 10805829785) (lf 10201137176) (lf 10805829785) (lf 10805829785)) (lf 106115557171377) (lf 14967070879) (lf 1153061709118554334)) (node (node (lf 132503030849709) (lf 14227767368) (lf 132503030849709) (lf 132503030849709)) (lf 113813212455107) (lf 131407277777063) (lf 3375401))))) (node (node (node (node (node (lf 1597575) (lf 3522857) (lf 1597575) (lf 1597575)) (node (lf 132503030833321) (lf 16643981384) (lf 132503030833321) (lf 132503030833321)) (lf 119860593524939) (lf 1071984270166999238)) (node (node (lf 46731190542357) (lf 3514795) (lf 46731190542357) (lf 46731190542357)) (lf 66524816023605) (lf 1728659) (lf 1144046262788341966)) (node (node (lf 102815008792731) (lf 14630821978) (lf 102815008792731) (lf 102815008792731)) (lf 139101174472885) (lf 104576584825608357357895706) (lf 140754200363192)) (node (node (lf 12953329817) (lf 131951596797976) (lf 12953329817) (lf 12953329817)) (lf 141300197728417) (lf 14967087321) (lf 141304359002361))) (node (node (node (lf 237585) (lf 3195197) (lf 237585) (lf 237585)) (node (lf 169328817668149) (lf 126459138850916) (lf 169328817668149) (lf 169328817668149)) (lf 14832738507) (lf 1080992019110461608)) (node (node (lf 7822122132367603810436) (lf 3457387) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 136901614297257) (lf 12544200348022960848916) (lf 132507192107217)) (node (node (lf 4093911069) (lf 14228185172) (lf 4093911069) (lf 4093911069)) (lf 1432213955031851038) (lf 9224371956382669815962) (lf 17114816699)) (node (node (lf 1035927981128999046) (lf 139649252048936) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 8338874188302428700867) (lf 17248755921) (lf 17249018097))) (node (node (node (lf 647199) (lf 3227973) (lf 647199) (lf 647199)) (lf 846776247694688404) (lf 7449731147) (lf 68727060930637)) (node (node (lf 12282224791) (lf 3424633) (lf 12282224791) (lf 12282224791)) (lf 9150449853405433495704) (lf 14967054487) (lf 8892402629997261095088)) (node (node (lf 1302559) (lf 1523729) (lf 1302559) (lf 1302559)) (lf 140200551833759) (lf 139103053766869) (lf 139105067049149)) (node (node (lf 6789194545579406164104) (lf 116560447045686) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1026937276964839556) (lf 195720318328900) (lf 3195149))) (node (node (node (lf 663569) (lf 3424597) (lf 663569) (lf 663569)) (lf 828762948696850582) (lf 62127843434569) (lf 8523751535)) (node (node (lf 119309428007063) (lf 3408255) (lf 119309428007063) (lf 119309428007063)) (lf 68723839311901) (lf 14564368537) (lf 8121147495)) (node (node (lf 12819095703) (lf 16643981329) (lf 12819095703) (lf 12819095703)) (lf 11806208974138999439392) (lf 1827035) (lf 14093884496544365527102)) (node (node (lf 12819226791) (lf 16912957564) (lf 12819226791) (lf 12819226791)) (lf 48933703852041) (lf 1062977070777794724) (lf 3277079)))) (node (node (node (node (lf 1220741) (lf 3375413) (lf 1220741) (lf 1220741)) (node (lf 8855234388183685070992) (lf 125358553464916) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 5167996997) (lf 1071983720075411622)) (node (node (lf 1243039680132513813) (lf 3457381) (lf 1243039680132513813) (lf 1243039680132513813)) (lf 35737953443865) (lf 48933972369477) (lf 9372026984762097385646)) (node (node (lf 120409073885339) (lf 16644087928) (lf 120409073885339) (lf 120409073885339)) (lf 139100905971869) (lf 122610379350171) (lf 1153058409375531192)) (node (node (lf 125906229469349) (lf 98967321215016) (lf 125906229469349) (lf 125906229469349)) (lf 9445602264933595545760) (lf 14967054545) (lf 141304358969585))) (node (node (node (lf 1286289) (lf 3211583) (lf 1286289) (lf 1286289)) (node (lf 103916265447603) (lf 139653278580836) (lf 103916265447603) (lf 103916265447603)) (lf 15906513101) (lf 7449976907)) (node (node (lf 1237015) (lf 3441009) (lf 1237015) (lf 1237015)) (lf 136902151184565) (lf 121510599237829) (lf 132507192074417)) (node (node (lf 6241624093) (lf 16107233392) (lf 6241624093) (lf 6241624093)) (lf 140200686117051) (lf 51133398294557) (lf 68727732019261)) (node (node (lf 162730942472200) (lf 12080185396) (lf 162730942472200) (lf 162730942472200)) (lf 55531042054213) (lf 999920078052524192) (lf 9482770506747171700928))) (node (node (node (lf 1695889) (lf 3408201) (lf 1695889) (lf 1695889)) (lf 11437512784544570728470) (lf 14027448523) (lf 132507057823917)) (node (node (lf 13745439023113) (lf 3539321) (lf 13745439023113) (lf 13745439023113)) (lf 103916399648923) (lf 122060287918278) (lf 1007735)) (node (node (lf 4228112411) (lf 589841) (lf 4228112411) (lf 4228112411)) (lf 9371810785588751483038) (lf 14832804045) (lf 139104127525053)) (node (node (lf 8560118009301034123400) (lf 131953610063926) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 179227241070663) (lf 128108474425541) (lf 3326221))) (node (node (node (lf 1712273) (lf 3359067) (lf 1712273) (lf 1712273)) (lf 35737953558581) (lf 14027448525) (lf 69826572574799)) (node (node (lf 119307280490633) (lf 3539327) (lf 119307280490633) (lf 119307280490633)) (lf 1423205656064065564) (lf 16711885013) (lf 7986798647)) (node (node (lf 1318945) (lf 17046683665) (lf 1318945) (lf 1318945)) (lf 141300197744829) (lf 1827023) (lf 141304358985951)) (node (node (lf 1450033) (lf 119859653066816) (lf 1450033) (lf 1450033)) (lf 12101460469257547055112) (lf 196820501061702) (lf 3473689)))) (node (node (node (node (lf 1237127) (lf 3506485) (lf 1237127) (lf 1237127)) (node (lf 12550840499) (lf 138552693194836) (lf 12550840499) (lf 12550840499)) (lf 6241787981) (lf 136905372803303)) (node (node (lf 99516339626131) (lf 3408231) (lf 99516339626131) (lf 99516339626131)) (lf 106115288719541) (lf 46734814781461) (lf 1657386792662171728)) (node (node (lf 120409073868947) (lf 1187975) (lf 120409073868947) (lf 120409073868947)) (lf 9298023808193998979228) (lf 138003542139035) (lf 8389615707)) (node (node (lf 1026919682362613892) (lf 11274879016) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 13356277955) (lf 14966988961) (lf 141304358904001))) (node (node (node (lf 1417349) (lf 3375425) (lf 1417349) (lf 1417349)) (node (lf 103916265447589) (lf 139653412798566) (lf 103916265447589) (lf 103916265447589)) (lf 8707854109071898132676) (lf 7584194661)) (node (node (lf 87421443301523) (lf 3359091) (lf 87421443301523) (lf 87421443301523)) (lf 106115288604825) (lf 990910679573217476) (lf 132507057856689)) (node (node (lf 14832345243) (lf 10200743953) (lf 14832345243) (lf 14832345243)) (lf 140200686117039) (lf 68725718556701) (lf 1711436586065690684)) (node (node (lf 97318121824421) (lf 126455917625396) (lf 97318121824421) (lf 97318121824421)) (lf 117111747289283) (lf 1153042465383121056) (lf 3449251))) (node (node (node (lf 1433759) (lf 3539273) (lf 1433759) (lf 1433759)) (lf 101717107957911) (lf 13893198023) (lf 139104127590573)) (node (node (lf 84628054252196339615170568) (lf 3391869) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 1126004373065261234) (lf 122059885166742) (lf 2056419)) (node (node (lf 6375858207) (lf 14630469649) (lf 6375858207) (lf 6375858207)) (lf 35738356260921) (lf 16980353181) (lf 9445872513899808129212)) (node (node (lf 15906250925) (lf 12886425664) (lf 15906250925) (lf 15906250925)) (lf 15503843527) (lf 130307766132933) (lf 3260687))) (node (node (node (lf 14161191059) (lf 3277149) (lf 14161191059) (lf 14161191059)) (lf 35737953558569) (lf 1728595) (lf 69826438291535)) (node (node (lf 7969714099905612644488) (lf 10201636888) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 139101174472891) (lf 1794139) (lf 1693419988264353848)) (node (node (lf 10625612834976808796176) (lf 100065759117336) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 106115691323553) (lf 17114587295) (lf 140204578824383)) (node (node (lf 1369155863667154960) (lf 136352327729216) (lf 1369155863667154960) (lf 1369155863667154960)) (lf 6107537483) (lf 128108608643271) (lf 3178785)))) (node (node (node (node (lf 1188972293469110281) (lf 3424567) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 12550824083) (lf 131956025983066) (lf 12550824083) (lf 12550824083)) (lf 7315628109) (lf 132506789388457)) (node (node (lf 117108525703317) (lf 3539303) (lf 117108525703317) (lf 117108525703317)) (lf 106115288719529) (lf 51132995510293) (lf 1657386792661942320)) (node (node (lf 981886983818403986) (lf 12214919222) (lf 981886983818403986) (lf 981886983818403986)) (lf 69823350956063) (lf 8191345281055680184474) (lf 17114833147)) (node (node (lf 127005875314855) (lf 126455112319016) (lf 127005875314855) (lf 127005875314855)) (lf 13624729795) (lf 14832836769) (lf 141304224751809))) (node (node (node (lf 1679533) (lf 3522881) (lf 1679533) (lf 1679533)) (node (lf 6936804533563976614036) (lf 138555109113976) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 6376005711) (lf 7315693645)) (node (node (lf 10671562903) (lf 3506547) (lf 10671562903) (lf 10671562903)) (lf 7084382990303170461848) (lf 990909030104334484) (lf 141303419314353)) (node (node (lf 12684861589) (lf 12080021521) (lf 12684861589) (lf 12684861589)) (lf 140200551866551) (lf 14832853197) (lf 141304224768237)) (node (node (lf 128105521160359) (lf 139650057355316) (lf 128105521160359) (lf 128105521160359)) (lf 954875284410613892) (lf 126459139875010) (lf 3383707))) (node (node (node (lf 1187857) (lf 3211601) (lf 1187857) (lf 1187857)) (lf 100617327796375) (lf 16040714439) (lf 1135039063399170220)) (node (node (lf 101715094462613) (lf 3506557) (lf 101715094462613) (lf 101715094462613)) (lf 1126004372998078618) (lf 66526426865689) (lf 1859763)) (node (node (lf 14966595743) (lf 15435874321) (lf 14966595743) (lf 14966595743)) (lf 35738221944865) (lf 1826911) (lf 69826438225983)) (node (node (lf 1062952877965025444) (lf 15302344804) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 48933703852103) (lf 1062977070778040516) (lf 3195157))) (node (node (node (lf 14161240211) (lf 3244383) (lf 14161240211) (lf 14161240211)) (lf 66524279136297) (lf 14295916739) (lf 140203907735759)) (node (node (lf 7969822190145161560200) (lf 1523845) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 139100906021037) (lf 52232909905995) (lf 141303956185273)) (node (node (lf 12953329823) (lf 116558433779736) (lf 12953329823) (lf 12953329823)) (lf 106115557171361) (lf 140202699612367) (lf 1153061709118554302)) (node (node (lf 106114751783081) (lf 14630469704) (lf 106114751783081) (lf 106114751783081)) (lf 120410416455883) (lf 128108608413863) (lf 3408169))))))
set_option maxRecDepth 524288 in
private def p2477710 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0xebc629c5c318a3298c4464c4f875e170c58e84a0989b0f6426b4c4b988e312658885c4988f0224144822a90b3234442c43c5873210941e24c4588fa14825acc7a318862ca43288b5898871d543a9855b176d2ee62398bb8988301ec0644c3f833e073a594c30b165130f6217842b0bbd30ee241847b0ab930e614f8262986730cc61bc5550caa1d42619cb63186530d60c285570b6130ce3a887530aae2ca2618c77d0f020ce455e4bf787ae2fda617c4350082155c3304c2d88620efa615c48507aa30a430384d70cfa19ec063805c98530f54303860b0cfa068a613c4310789309633e86ca984701ac03784e90b69308600b801b09ad306e60b86550cae306a60fc5b90bc5307660b86530ca2306e545804118330c2c3aa4c178ea21d4c1848a8a982b0a24609c01d01b530462728a18981f056c0b38390951715345454c0d87a20e9a450c73b11aa1efc45088b70c6613fc36a4c0b866e1a043c14c09866a1c7c3c04c07860e090a5a0c4e7168130162b785ac958b19f45624b93827a10d45c94c0384160e32600caa90de52ffe10281d097fb1b841324bfb91d22e243794bf99166214a5fbc67b0c0d2fd631a85de97e7166407e4bf18df62fbe58a88c497db0c743b14beb856a1c225f4c73517cf2c1c46a4be58f7e22542f74be391b21ffa5f0cb1104492f7e376831d0ec92a46548876097bb07c40da4bdb95ba22225ecc049064620c63eb88a910612f5e0c7861f0bc1209e469882697ab11dc26b4b9d887e2e725e9c2ab16f92cbe1558b2e90f7234443d4bd194b61b8a5e7c1ff07152f3610b82f104812216155820b07151f6e44287b380921ecc3ed4bcb90da20641124bc9822e149a5cbc483172d2f1e1cb83d8978b1bac33b876097870a743854bc1822e0b7a5dfc64d00812ef61838754900f1ef44034801919220025d9cb07111108b61168bb30e712eee58f8ada977319343664bb78ca22e4a5dac335166d2ece5308812976329844334baf8cd617aa5bcc32916f12eb60cf860897572e543ff4ba98b062e9e341877c96571dfc5958780974b079c02e4a919522238a5d1c6170e092e861e485ea973f0a743844b9d88821d82412c82505d92e6e1578708973323644084b978ace13425cac8d911152e4e3298040972329e43fe4b8f919a2e3644387f08be719c42f94b8b9036239441b4b898f6e231a5c3c8c7119220ea5c2c6e90ded2e0e3b2844d0ec51fd646987f49703086c17b82d896ff2c243b24b7d84160e4a5bdc2fd05b12de610d826496ef11c43644b75953e17b25b9c4b70db21d425b8c3bd00812dbe10a829d04c92db640a81b116d71ee44014b698daa203c47288b696cf159c2904b65876e12da5b1c65700812d8630d8b5f85721c1a5aec6790efd2d6e1ea84d696b315643a84b578e722d564628b5391b2235a5a8c4e9169f1eac3824b4d89ca1c2a5a5c4e50e112ace55988e2969313a43c885710b6a134426a848508a20f625a3c6130e152d161578706968713945a0c47b09a52cfe53c880e967b1c9c1978a6e96771ed444b4b398abe134259bc215052e099259ac47b09c62cce2b884d095eb2bd44014b318afa135a597c20b07292cb623e853d0a4120663de881896571614340805c96530c240204b27918a2c9646c881104552c8e25287bb8f7621aa590c79f0e112c7e2528b1d911e22cc4344b1b84562c664358887102d2c5e4278b1591b22192589c2b30e152c4654b8814961f154425b4b0d8cd61bec585c7631613230c583c8e511c52c162f58b0395ba230a580c69f15ff231c46488ae95fb15ec26b4afb91961bea57cc3cb0bd52bde4298af59166232a579c2a30e0d2bc614b826695df1e343a84aed8c261c12575c8cd07de21563dd8854909723044254ae9852e2b9a553caa710212b9e183839495cb085414e826695c71e9c3824ae1860e1d4a56fc80f15bb239444a4adb875e172256cc79115af13d43844ad58c8e00b2569c3bd0966091c182830300812b4638e84790da92ac62138ab0959f11ec27284d0959b238c47487bf0f6e203c41b881f04520d8c066824e9597178c2f084330c9e0102564c5e30bc210cc1df4abd88be2af2563c68508be0172562c67b00b92b0e3728762958318f43194abf91ca228255ec1eb00b92aee3c7877c95730a1c1134ab784de1b3c0f885ed035a2ad644a8ab391ca1ff2558c4290ea12abe37082cf0a412ab61a1834100b92aae33f87890ef92aa64458aa791b22312552c24d154717b4550c821153f22cc44d4a9d868616143c24a9b810608aa54cc1170a412a5e3dc888e952b13642674a938f6a21942514a918f7e218a547c5e50bbe18840c94a8d891612240054a8b8a960102544c7d3150f00b43d8c7b10f8d2a160ce81ec950719942f64a81918a29fe3da8811044d29f61268a7b918629e6472881a94ef230c53ac7bf112a17b2539c7870efd29c62bd851c94df085c17882d894db1b7c52a4a6b8c8629a6172873694cf100c1d34a658fa60122531c73514c31edc46d4a5f8dd21bca52ec3c90bdd296e24284870015296606084d294af1b9c37a4a55833e182a529c09b0979292e5258a48949b0a1c4e14a4b949629340c78a519386293e1488990949b292c13f827b031e2652525c26d0482292652389c3050e26a2523c27504f626b2522c00f00e604cc08c804b0081) (ReplayFast.packedGroup 6 0x236c3df87b711c622343b0866315ce25943d3806f00da1c14364861d0c6a17144ae4d6f8ae2359c4b6897115221b3c37286ed0dd625a44a2896109ca25446b589390b162e7c3848705128209b415182a70c2e184c4a6893d12ca25740f8801d14d623846b6c807036935ae0358069018235a615480fc9acf15445484d6587aa002a63bc7b50c6a31da6b1c6650bd535861c8894c9abf0c641264d5d8096245c01988f50192002403883c1097935160418d449ab718dc3504d598cca1a7a6abc3191aab198c3bf4d53842e0b5a6a8c06b00d209b413d8293128a24e406084e701f9353e0608b409a9b0a446a5ca770de9352663d86f49a8f0b0405082c69a8b0ea425e4d439a2e1b8a3dcc89b0f7220841264a918ae22a426a0c4ed17d534fe0c781d09a7b25244a2821b05b133ce4618c638f7e238c573c71919e52ace31a85c2952325c44aa855f0a52161c2c5856712b211e438d8ae712d21c243828c6312c22acc4a08a9112c225743758cfb12a12cee36a85ed167622e2548c6eb0e3611e430e895112ca19ac69e8945055224e404484dd1522128a69ec66b0dd609b438d84791a76253415d8939011213742518a7594ea218a69dc31d17be34e61268d3791d23426464881e95671bac136871b173e2fac5cd82b3128a24e44a6893d063a34dc4ae861d12a2259400e866b1a122acc3b54d3788f225441d784dd003a128443287b51a6b1ffc0d84d338ece17b4698c8e91a5b232444c4c638e0a1c2423c86170c36184c4a88965127a257431b8c629a33089c66ecb1115b5318e1368c63129a07c41d785c71116223c3da87b90ffe22b443481b507cf1a841f384a098c70ebc15782bb128224e404484dd19ba171a573c9710ace256438d895508f21b94636895512e2159c4ac847915ce25042c38d19129a34b44a282751a3e318a24ec22b093a1722697cc6b10c534b637285291a4634b469389389a5b01ac0348d2b81820a8407e4d2789be0224632cc650df1348e035806904da0a346914d1b8e3631a268cc6e50ace256438d895508f2162c68c855f0a5201bc03682871a4e1efc43788e30a0a2f7c3b0876502022514331831912921c8c10d82d90e9e1b246474ae78ace25644aa858b0b0e34642948c6712e21c6c2af8d1b15ce2512694c6f9116f230c3df88b715a12b9e57386e50abe01b40358d270f7e238c5ef8765129a0c64183839095cf01b4035826d04f62b9c4a64d279186349637b8d1f89b6254268dc6e508f201ac0348ae9129a346c3df88c31a3e3484691c939018203f2690c4df05261bda68fc26d05361bdc26f89389a371b9438d886f11c614143b281010632346a68ec02f11ea030406280a695d301b40358ae89a3708545bd89489a3300cc01785670ab9039e07880e70101345e00485be9a2b245c47a85bd0015344e035806904da0a4c07e89389a230b8439c4d0f803a2f72686c3a90b91342e18e82529a1318745ee89649a0f090c4a04d0591962a5c6424d03809600bc680c07f023533fe0f8869899fb0ebc2504cfb99d62b6a67cc2e1044d33de29485b299eb01b403482a7187d33ce333876099e3122c08c4cef97661712676c5c519d731ac4444ce18d221b22659c2a704cd12c6258893909da25a4258893909ce255404184d912a20ebc56d888b111e1ed43dc88c510d2129436886f28963136465984b119c233a6274896899cf0acc3834ce199c225c4672c6e519c730042e24ce180da01ac2e2888b0f6a231437986fb0dd209b41498945129a0cd41c54cdf98f61bea66ecb1d0951336e39085410ea9336646286f2896318f431b896d12ca1e842584cd5880a149a633c723129112c665986350c7a25b431b89651982032c037806d009e013401788f518ce1b243a9875b0d221b6425885fb014e161c03884d699831c7c3c487529967330431e896d1966335266bc71f0f121d4266ac4e912d20b8404184d912820a34669c22510221ed4668c8c50df5331e38f8750998313a44b482e1010613646608941051a31241124cc185c208f42e2888b111a1ed43db88c511b6331c660473b8e2a1cea663c307129a0a4c66386f8999f32141d78b1e907f32cc4a047bd8f7a20fa666c7270efd2986530888c99970a7410a824099931b9c3794cc78df61ba44a286e712c209b4148893d198b01b4034819f038d330e14b8394875b0eb42e14cc192da32f638a8cbc997f170c29483a9097d32f631e8736997717bc4b04cb98c7e0ec42e14cb7805e23d412082490432029a65ac81b11ca1fa2633c06f00da18d431b8c6699670bf44a44cb1842e2522657c7210ea132b62728951075e2552655c72305ad32a631b85c2994f05cc04280d495132a240244ca58e3219c418e8ac299471b9c37c4ca19186327e3df8895193b19c42f64c9b8cc617b264cca810df1325e3e2802c992b157c3b54c93811208aa648c971191f199c4b24c8d91b6322e3db88130451322631c8a6394c6231a643c089094532161d785c299070b941144c81851a1bda63fc31905ad31f6271895498f7231463cc7b518ef222c2e24c75863231ce170839098e318f42e24c6f8de631b64618c6b8f7e31a645b86d498cb31944664c678d9a2592632c7bb0945318e37286f698c313ac49c4c5f866a0e4a62ec32f1291316e172873898b329dc37c4c57811208a262ac7150c7a)) (q (ReplayFast.packedGroup 6 0x348e6ec88db1192231c37a8d7d1a4625126eccc5b129a1eb46b989649a1725b44b4806f00da23d448b8d0b0f5a25346a886f5118a231c46c88c911ae23a439a8739129218d417082170d8e198c561800b063234fe03c82d49a1725a43ae806d00d21ebc429893d055634fa429c47b11ea245c6858853018a002a429c47b00d601a44a28da31afa12f407f86f5075224e446584e1003a22cc4294d0b84da0a5c15686f51b4624e446584bd09c2007445983a910a7214c1f7481f88f601bc03585b50f4e1eac567894d099e0f244b28d73015e259438b88d511ca238c685831d103e1d8c136866b0e16184c4b04d0b8eba2514685896111b6232444c85f29a1701340278dd8903f236c464881f1a15376e30986088f6f11ec548806f00d616d4026804f09a21edc4b886e50dd61bb44b48961128a1e9c6ecc5b90c261c2c12d868d0c111ede548806f00d61edc2da4dd789c21bea6e5c9710f6f1edc4a44d3d86320c7469e4d1b9b96346c4a84dd596121bd26e5cdcb12d208c4548806f00d61b9462689709a3708c4548806f00d631346e5896912b225c42a8895508f2136c37988c311ca346a6e8c3191ba1374e1ea84ce9ba3012c017831d128a252410d82d90236340c6e7c07909a13736037806b0b69372e1188a9100de01ac6de4dc98e3e1df26dfc8b3116136f63ce85b49b771e743824cb18de631765f784a0989b1e2c2da4bd18c9601bc036879b0c3a1b32432c3c9100711ec267423192b22a44037806d009a012c0178917009e00cc29484d90b3a308c27184eb12d225542ae8951127211e45748dbb12ba2f446de8dbf0f02200c33c864b0d9a33044b086e71946349c462894111b20c1c17e8865069212842518cb10752020c11886dd0b76174462682590489200e2ce852909b2138c4aa895109d624e4548847915d236ec4ae8dbd1b7e1e04026804f12ca1a2c6e189410df6231446588d91166219440184a10752371449e8c5d1b8f00740da4c5d83e231726e2c5b9031e18542f14dc381122fc65f884a29b832f2c2514dbf88f2013402789710d1a1b94574864b0ea6349c41f4dbd80de01b4026804f0e3e1d0c34686910c221b325e8cc6715221df449c847912d22ba45488dbd0df2231446c88b912e21c6c5488dbd0da908c647a89170ea617941188bd09b7b1b943be89709b7713641d784a110ca21a446c88b3118a223c65186f912c21b944b8871f0efa19e46cf89648fab1f540244db991b222e45684db794c61bca582cb050de536d66b98db396aa1bca6d8c6110bbd2ba61498281051a25344a28ae9128136be459889b0bd5317662e894c9b5b187c49e4dab8cc61b226d4cd37049d0976025891704ba3102604c78d1811369e47288c30df136961278a7b0ded368e02589170142026c06447b78f6e0cfc4a2832f129a14a44b687910f2a25a44b286e904f6322437a47b58f6a235c6b9c7151ae5322638a8c889b43002408b8cd48f6f1e443db4d9f8c6e17123dbc7b70e4e0b5c4b487b70a52086c10b821f128a250437482750f161e644b6894d1b3e14f44aa871518b6235c3da88c51a49367e393804b005e046c16d4a8d815e093a3dbc031005e1d343db821715191ede3a68031005e1edc546c799062d1ede3a682e10b3a1e543938a91006600bc3c287b70aba3684019802f0aba245c47a8a8c8f6f25b42948033005e14f44ac87170e72236c3db888d18762594027804d0dc6367c04d84bd07521a2c65485b912b936863718bc11b3f013c0268d150d15367610d8d9b867e366639382d69b2f01ac03482b509e635c26cac6390d31364e5f288d497c71edc409822690372f8c46b47bf8f7e206c1284d778e2e34426b7c71518b5359e38a873499771c5439c4c638f6a22e436a4a919522162c65d8c63169625a2631c58b18c625146b785711ace25b44b88a910abe14a46be8d769977162c63189451ade15c46b3896d12e22a442af852904da32ec6bb89689b2318d43644d8d8dea190c5314d778e2601b40358d770f7e238c3b28bdf063225341c882e10e72357646b87b5118a1bd265dc9450e2611ec27287051aba134c1e48cbb12ba1874309896512c219ac3b08d899a6217c265dc71319762f7c6c4894d055e250265dc8e311d21efc3db88d511321cd432189650c2e32ea6aec4e50e0a09b44a2871308f602bc6c68d5d05762fac4a6894117be0b946bd4d8f95ba23526c6c61d0c2625944b0866b0ec2362e47487b7103e09426c4c26d0e2601b4035876517be0c644a6839105c21ce46c3c8e11032089a6c2c8e31b0723944554d818c7225926bfc21705b135f6035806904da09d414089411272139c6b8c0a101fd318e2b889711ace25b46b78a910abe14a46b8896918c609b46a8894d0b161c4c036806b07260e5418c82e10eca35ee5f3873898c7318c6b889691ade1bd26bacbe70ec1318e63189650ae2359c4b689710e2635bc2af852900de01b446188c50f7e1ed447188d70ec21cd433186350b161b22631c5711ace25b46b8896912e235bc548855f0a52162c6318d749af333cc37a4c6398c609b46bbc8c30de935d6389806d00d635cc46a88d70f7e1ed447188c50eca0c641c9894d1aa21bd26b9c6390e6935c654884e51ae2162c3844d71952213942b889711ace25b43898d6f0abe14a4151829d129a2504172873911aa) (q (ReplayFast.packedGroup 6 0x1e04604836906721c24383805d09ca1874492891f1236249c49582711a31335e3c78e5b19ae1a8c72e4e5f8f1e188c72ec4e90e09396e38f878f1cb315c43be4b43850634645a189269caf1bbc5f04cad88f6139425d4be1875e2b442e18a9711792f464a4878f0e3e08c43aa82e119ae18d45e8895d05ee0bf44a689411cae1a8c383870504da13942768cad12aa24e42e5808917c1395e5e8895d0e3e1e3c3bf833f128a09bc7274e5580ba2ab4729c5850f01394627287049c9f390c2e24e4d82ce135a6d3cda709ad392e09a85249c9324b4485800a9c8f2eac0d84e4591a21f42721cb11044d39061cc84049c7f17ac5ed85c29c7b003c09f8bb69c77003c00984be9c7319ac2f64e3791a21f440244b1d89422c742e44e35867e09aa719c7871b9138c646c88d71c5f1c543f84e2d8e261cd2715c1f10d4138a63da88969b27364c6b94e27843609aa712c643075e388e39a8bb10941219e46488669c43086c3714e1f91922232674cb25112d09761cf8404846308c42a0825c8fdb23243f64917849e208e411884111de384212ec91704ba33a270ec7930e11386e18e8c229bef1ca44a44df38f522e8a6b0c7a91735323e1b18b8b049d245e548825d12d2245c4a2896d00de01ac29485b50f4e1e443d5896512e2253438986ed063a323c68ec76319c31ed44734c2398b609bc70c491784ba25a41188483152214a429e84e91846255426884cf1ad61e443d580c51a3a24e44b8894d12da00c4017891712820a7410a8243048a1c2c18987290dc634541d185d10b7d245e38982e501120a146468c5a90a30e5c70143579192214212ec25d12e21b946268d611bee1bcc670826d1ac209744b8896d0e2637cc4b2806f00da01ac29488c5118e236446488d711d21cd439c863505c2245c1ca86c9129a198c1ab8ac299c335846fb825d12e21b9467086f69bef08c42418a9109b21344060893909be14f44aa4ce199c2245c6b04da58436359619482d6922f097446588b3113608c42418a9111ea245c2ce84d1099e03146b283c912e21b944b085f312e1338612e897112da1c4c3728df312ca2a44037806d009a013c2948da50dee231446c88d70e6a18d46fb8ce09b4b01bc03584d90b69358612e897112da1b946f989650a5225146d28e1b0dea1c4c037806d00d6231446388d91192235c47487350e7218d417086c90cc62b0c18c831d1ac1386e6d28945152201bc0358281127213ac2da4df780de01b431a86cd0c2238726d2c94504ba25c43728df312ca08c42418a911c3637dc4aa859d0f5a13444a680af063a254426d8da49c3b18f44ae4e1b9be6259413d87ad1299386646d8e179a12093a70ac09b04853156420882284bb08c42a0896d04621c946f9896509062a44037806b009e00cc294853d0f2a25542da87810efa136427586630cf225444b086e718aa1bcc4ae88cb1166226c2f583c909ae1edc12e86e30b76380a709c9391bf703044a24df38462120c2948df309b237ec2a384e712da24e46b98db511b61b9437486e7119225c44a28961111a231c3928d9f0df6257414685b91bf22502708c6671c1f1c643b14e0d85ee0b5a705c04b005e382603e81189bf708c42a08dfa9c0f02242544e0391ea245c0054dff809600bc10d821d023137ee4aa8df309b208c4241852912da13ac4a889391bf625846ff8e030e4a25c43728db49c07380c4a08e0518aa2572702c5b91bf1380e1468e0199121bea6ffc9450dd236d26fec00907aa032426b4dfb9be6136429486e71b6937e610a86e29beb190c6424df38462120c5488529189a25b46f984d1018224e46fa89610dce37dc4aa84df1b6937de29e82309beb37cc54882310906134406284cf11ea245c6b24df3989a25b4294894519121ba437986f51afa347c4aa4df1815e09426e8c0c9188201e416c4c4d8a8208c23dbc00900f23352118ca9100de01ac034802f0066256411887b712aa15742da87a1189a36f43d2874d0e8225944b88969129a1c6c3728dd10cce1d8c47488c9118e348437a893904da09ec68980ff1a3a25123dbc5510f6d37be46588b31136358a6f6c7890cf237226f5c6f31bd32c243b04dd59baa1d926d3c3d900120e8c11086e298d3369c6344de7918e23244748de58ce21d826f1c2fd0691378633889609bbb02bc5674d1b9a621d823dbc7b712ba08c44ac8a9100de01ac294896d0e2e16d468d8ddd1bbf1eb43d3894d1aa225a268dca9100de08c403585b512b225b438b87b712ba14a468d89690f4e37764b28dd98c86372e39a8dad91b6348e464888d0b89346e548806f046201ac2da87b712ba25b42948d1b0dca372a68dc9590e2e1bd440fc8c511b2235c3f8c63d0e691ede1188a9100de01ac68d85b51b9608c468d802f006615744ac896d0e2e1edc548806f00d616d4294881f12d21fc469189408fe314a454887b70fe1342e0c7893d10a700740d847f190a625a43ae847b00de01ac2da896d122e013c26784d1015e342c4a687af1aa20f6423d83a3072e12f44a88083014224e437a84e1118a233446c888711ae1fc439a80d70c6a00746d685de9a1711ec3d689651a160e5c25e8951014224e42708db49a17245c02783d890a725a43ae847b00de01ac2da896d099e13441e483d512a237644a08d0b0c2218543d7885312793766037806b0b6a) (ReplayFast.packedGroup 6 0xbc474b838d071e283c0f7818712fe138437988c51196236445988d71162199c34c8e950c6a285c77bc7230ea53bd63338ef394321c9c3e28ba49de315d43c147c58f8a1eb45094eed876a0fca471c2e90e711f4639482d68f8b3bb476d8a1513fa238c15b897f09c21c344e386e9055626c464088c7119223a446588b31162231446c881111ae09b41aa81ab12a61e9450b87130cce1ec656183210f623bbc56a87c50f8e234446987d1101601240f984670d3d3bbe04282e904513bb63cc8a189ba30ba439c8d5d825a08a2471c8e31ab934fe45788999192226473a4bbf91b63b9a471c63911c5296e28e8a0c91c71e6450c8edb0cce1c4c50a870d138e1ba44938955120a2efc0f781ff0d3222bc45588c911ca226446388e30dea1bcc3b0828109b2157c4bf8e751422296c26784d107ae02fc02e4bbf8e26271c37489271a7e2efc6e84d5d8f4a285a3d8c7370d2e3b8417484690f611f3601688830f9934fe31c8713138e1ba469f8bbf85c20e1c39b8bbf1ab934fe36d8927071616642d5818702fe3a9469f80c89ba30e2c2cc85ab030a061c0bf8dd109a2340437082d89dd718d42f24ee98e2a3b9e31c87369dcb1b1421786ca9dc73a5c4d84ee183e61a6276fc15f07253b7631187069db71eac15c8baf89d21c22446c8c9111a22642e183db175d39f673e86969db333845734ed78c421c2a76ac6971da7348c4574ed18cce2862767c66714253b360c283909d971c4c39b4ec983de0e42763c5ed14213b164658ec39166226c7534ec1942219c450c47b1805a1ec440548479182211a445c8c511b2222c6cf4ebf805a1f1c469880b03e53af604182289d7733e41c6484591a6211275cc6350c86285c75bc2f70ea51d5e17b8e570e461d5a75ac073026602aa759c2e105ad3ac636b86df05ad3abe6c286988f931f240164ead85c23aae46c88d70e6d3aa63218a169d4f1bbc2f64ea58db21342680cb971a021342418c66d009220c41934ea38852197a750c6430b893a7e3218c7a9d3b0b8473b4e9b8abe1d8274cc6f50f7e230a74bc18f17993a5638986430d321cdc0f782e1071937460ad83871ba1327e64f888899570bdc6554e938af61e12748c4830dc53a3e0bf811502d9328665086f29d1b31e444b4e8b8e520b7a741c6210e0d3a063898d838c861cda386c92712aa241414f8b790436098c0cf8a111d0228540cd8e831432296c063805d018a002c1e884e90e1922566c188948e1b1bac267855f0af2283438d8e8d0e1a1ea47454e8d8dd6188c745ca131a3719ac68d8e749d071c9c3c98e829d030a7c10d826303362de474084d9124e25544828a5b018e031402e800b07a23a262b784ce9d0f0f442674e81853e086c131819f14221b9c37988cb1166226c14f821b04c6067c50886e716f2031c4938955033601747408a190bda0a7c10d8263033e3a163388a109d031c9c2c18e809d071dfc3c0846102d20172740cc9b0f0939fe34c8e7d8e6e39ee5a988ac977f09b413a89b105e20e2a32dc64f177d196632c803f0cb5350e03f8d429cf30a1c13a89ed0652271a73bc7150e6d39160f980491c8a2022424c8d1109139d63758e389ce7363c2f64e71833e098a737c6370dca33bc5734e6d807a00ec32e4e6b88fa151c3aa8c451cd314740ee8135156201021a6c16702d62b3a1a5c34d00ae0d2a733c33d157939863678c989cbf156c2ac80409caf15542ab80409cab00f401f83109c4f05ac1a74de38f1e1c126d3c6390d2d335e1228241027e029a610c333017a09925e8c7250e5227a2595ca250e4e2772564c6ef0da924b656488bf8026178a351c78f0e3e2f4445f86a3125a2cac00b801900a2014c478891d15ca308466b8cc1188618d43258e571255335e1838de298431c7c3c78ba58ae21e025a4c62319cd2cae5558bd10e3e1e3c595878f0e3e2d243408e5896932f4455588bf169201725a1c6ef15492c5e15989aa955b2c5c1f747b98dde1ee42f5492d95562f4438f878f0af6120c3c08dc918421a0402e816302ce148429384d70a960972351c8bf15561e3c5e8871f04461a8c2bd84830f0237246108aad0d0201741a381671b4d1a8e45f878f0d4624b44958ad18c3a3972496caab17a21c7c3c78b2b117e1a8c5558bd1155a335c660864b13bd22fe5558bd10e3e1e3c33c8ded1746185c3bf8585098a1834447c01917491a8e555878f17a21c7c44784e50e0a397c351862305c20bdc7328b431ca9223e555878f17a21c7c44786350ea2330429482e119ae0bdc7328e55125a2494494892716860ebc23c86230e0e1c1415384d9123e1284377886b90d62b4444388be911f2aac3c78bd10e3e223c7328e551cc2005c00c833f1c4d399634083410efd398672b8e54911f1e3c38f86a319ae136427687550a52223a555c71f0b062aaa447c9db111e0ebc4ec488f8b86223c4598869094212a423c80891301395e49689251252249c72b891e8d471e3c66b8cc10e3e1c143518e589cbf11ec6218e5b801e004c25e4cfd88f233f266bccd70e9e397c3c7871f17a2396c33f86810cf20b84730803703b20c247328007168624ac30e8e630e0a12bc6164e6580ba16143c08b4982ba059c5a44b43802e006c49189251686246a730ccd70286397c72d8223062215c47304e638c3a179a730c78f0e3e2f4433f868105c2)))) (q (q (ReplayFast.packedGroup 6 0xb641a802c8093220c02447cf91521f3a3e5c8a90f951f9646087e48fbf234c3ef482d91a220b23f0c8d10fc11b5646486d490b72364438484191ca21ba3f9c8410fe51f6644388748dab22ec36a47d7917a1b52210c85b084101263ec80488f9f1f5c024402d8f9e00b23e5c7cb00593bf6377824c91431c544504ad380262b4a566c273159920c633588309a771bb469d4c2b800e30aa614c00718512c363728b0c950b01ac5424d4380fa350a3dbc48b0f6d349e1468d269bfb001c6fe4da189163682618c01b186130763d18c1c994f0a146534efb8dca1bd277cc7230ea9399e00d8e669deb18845af4c21854230825bdc21716f5302e3cb8c0a986b1e9461a4b818e462e02779c27b17092b1e00d8ac683ef01940fb41f580ca07d20bbc06302ed05d6031817483e701940f9446b80ce11aa236c06708d92abe36d8aae9d8f1c4c5344eb58e262b0a560c715158134de3cf8d369d2f0abc5e64e9585563a5a6b5c4ed1ad52f1e00d8bc6985b004c6164cf58c3633d2613c013184d310600b8c4087b3006c1ec43c380260f0a012c01500492a763938a9c88eb01bc23a40a5801e0292054c00f0151029e00780a68157003c055420f80da083a106c06d0419084e0368212831301ac0c44023802a008a55ec01b1579032600b80c8834700640d143bf80260efa056c00f015908460368210834f00640d341a9803206a20d2c01903490f0600983c0878f004c1e34199802206620cac0110329065e0088196832700440c94e41801e3ad2679c4251c812cae5e88b2a878b004c1e24ac5843639c2463c03f062d22c646388c90cce3a52446c66715851f1e67986f68e1b1c34493895506560cb402e88b1111a1f1c1058ac50c3211c436547c794261c3419489c7065e286437687c704da0ae450a86671de623244748ec69de7231c37a48a38cce3b1a3e3cef3142a284c458870d0652271c1978a190dda255418c89050f8e285c33388a3136209d469c8ec78632383a451c2f70e463a5c3a98755179a39b421a818b00811f1e50a870d0652271c1978a1906320d5476387c7141e228c4594ef3911a22c45b04e799b0a1d8a446c88d142222c47798a151cf21c3419489c7065e286437683190ce23aaa73cc70d0652271c73c8281136225fc1788187165d3bce15c8edc9dc71c8c17b8a8507293b860c083949d77118422986ca9d731b1422a86cc9d5307bc34c488d9422284c4468a150e1a0cbc50c866b11620ca44e386ed06323aa450b87231d76283c75c8d231d293aee386832f14320ca44e3831911463aea754c70d065e286433583190e262b0c44cc89911d122364fe88b105723a0c5078ea912aa24144468a170e460bdc69b87090eaa395c2cf81d707292236386832f143219ac19489c70dda0c64389888d0ec53b6e1ed86969d5318d47548d378e463ada46bc5b917ed22c63d6870d0f5628541978a190652271c18c8a131162228c33388b38dda093469b8e0e9163284c38687ab142a0cbc50c831906aa283c3d28a170f8f190c38981ab12a6199c56188e711d6236445988d711621cd43e38ed1882e1a5a763c70d065e3b423e3c6430e6a1cdc097802d0f8e234c4058ee09d7728443768a130cd63aae37a8eab118d223669f88e9111a1a5a755c8c91d2b23a47074e858906133a722c88b0de5374633c8ccc97270ae43d58e8295ab016434648a79166229a564c7150c722a063ab86f694b706340e848b990b20fea451c26d04ea3b8a409c8c91025204646287c591b2228a3d8c131071d1d5e75588c48e1b1f144aa89050f62284c1058ad515021ec45098edb142a27f43ab82b712fe138415589b10e1a271c3748c81118e232447488c511b2235c77987c512aa241438987610abe204417082f506fe0bcc39c80410a52226e23985b290231c344e389fd1db628547798757056e25fc15589b10f62284c1058a8109c21ba464088c7119223a43898761119622cc44d88c511b222e445188d70f8a249c4aa8905072206140bf8dd110222e4c50886350cb61cd452d8a0f0e522b0450684ff159137464938955158a3b1a52dc5290abe2b24319847709f20fd452d4b938d921b1423981c303be0102540c7b11426082c3e28955120a2a0456aca170e460bdc1c88a858ea62e4c3aa4a818cc61ec4509820b1db628544fe8757056e25fc27082ab13621c344e386e91902231446c88d71de61f144aa89050e262a0417082f505e61cdc020863508e61b22540c6630f62284c1058ef30f8a249c4aa839102fe3a14408c6190d9611c4542805c8f633b6c50a89fd0eae0adc4bf84e1055626c438689c70dd2320446388c911d2232c45988b104da3bcc3e283550356254c77a87b1142e1c8c17b895315ce383c0ab88110c6a1d4a408c6990d2e119c72247b189c21ba464088c7119223a446588b31162231446c881111ae1c4c3d847578f8a1c344e38edb142a1ba43ab8a1304160e3417082f1136209d43e9ca810de91d5e76d8a151de61f1438689c70dd227f44a98955120a3a544d882750dea231446588c711b222cc46488d7102222c44748ef51d7607bc102869f0d32119c31a87d30eae285a3e9c2750e262b0c19080490fa6234c3e38dd115a93aee38689c71db628543748e95136209d437a88c511b220443e28eba9d2b3b6c50a8ef30f8a1c344e386e913fa) (ReplayFast.packedGroup 6 0x11cc2db505584120e42829c4790a09414603880a4a09f0824364504d830e0e3a802c5672009412e2a8853d1445126e114849b0ded412626f808919022a9e5538228a08f0a344b950458112035a821c7ab1e8541064a58943207f1eac7d8503d8c861a5a7b4c1871ed140ee57a81b29ed30a847b4503997123bea81bcd2f094940d60c385b098af0a1462b50338f3a154426085b70b62114c818c42b08e940be09c80a49f3b13747ce502d995a12f42a7902b872e0f02814c47d0a7a12ea3edc7db0ac9409e2ab8754a04b16c4811c5b72043114c23a4b199632129280fc7f902ed407642e846aa03715cc2b78f7aa03332a480bcbb315cd405603380650d3d404e035806f046216ca5b1c65516c540460c382a1071d403e06b87f9201b05240bb4dcd827216da548ca911b99402e0078013120a15442604a9180d601bc54885b6a0131544803c47b097534ae0c384eb1a5540162a084831cd1400e2359001805a21827ffc6d909753ff63e78a651102159423c8a8707563fee29584a09eab3d543b24ff9973a3fde22483f09feb0a2c14189f69fe7185c3854ff1896e3fbe1cc842507813fb623c84a09fd7020c25f4fe98b7218aa7f3c4e709753f9623e854709753f2e7e581749fc70efc2f24fe18cee0f2c6c48bc49fbf2f1c25e4fd9959e32b40388fd89fbb13b43854d69818213b46b44fdb843a234a7ecc4e508fa32b425b8fc5014a0e5c28f803d1faf115c2024fcd9f9a14727eac48b043a1b8a7e9c6110b72192c2f04fd188d218ec34b4fcf803a0fba7e6c1650a493f2e3e787fa9f9306843074fc7815e035a7e2c13300e602927e1c01d1f830f3c1f84bfd81822ff47b14fbf883e2a1a7dec4831ec53eee4a08005000e22a27dcc47b097921de0a9814b01b114e629c87cb10ed3ede53087369f6b18745794fb38ce228ca7d8c2a30e113ebe0418cac9f5b030407d4fab877612da7d4caa70ded3e9e24184ed1ec53e964dc866b136d3e8e04380da9f4314a417087549f3f1c843aa87530cae2a2a7cec3af07dd3e6e0aa824e9f3316e47a683d512592ce640e88e7049e1d940578b389e8b13b47a24f97843a22f27cac4831f26135c2bc8f7a9f270f5c7bd4f9180c201940da4f41849e3d040594c178e42305a7c7c9451ad624e27c6c66b13e53e2e484864b0cce24327c4c66714513e1e33389f49f0b0ebc2544f8389da23da60cc7210a9a30627c0c8f71eff0aec56b4f7d811608a27bdc007000a00627bcc01d07e539ae2dc86110bc139a639087550ea239a42904e4b8e42151c3aa875103ba11f471d8e6b1c9619540208135027e149425f8f7788b233ca725c7210a8e1d543a881dd08fa38ec7358e4b027e0104558852500e63c4a725c1dd08fa151c71d8721097e10cc1e080410732392a7bac1d903253dce3318e9a9ee307bc34f4497892e17227b7cb1104553db63098c1e9ed727c430989f29ed3030407c4ddd8abe3772223c44715113d9e4af8a889a8b2e545cc85c91a8a08aa7b2c47b09ce3d8e06084d09ec3139c25b4de99bd21bd27afc28b0ded3d762f185df03b6064a7adc1f106c13d6606082649eaf11941f44f558f7a23ba7a9c2bb0e1d3d463388f4f98c6239c3b04f4d8b72184c3034f4b88fe0eec1d34f498dbe09927a3c4f31e8b0aa43844f4389e63d0a4acc959000e00144374f4385761c227a0c7e50fa93cfe63188e69e7b2ac41d3843308621d4279dcf3b05220a1c4c74f3b932a0a2c4d64f399e7209fc14589a89e73263c13a89909e6f1c6c4ee4f358b0616140034f339e3e0e8c2694f3181460c141214f2f9e5e264414a89769e5f0a0413f89729e5b18f44e54f2b8de61b9437489d49e53059408d4f27852a371a792c65b00823c8e1de85e49e43117422c83a69e3f006c00b84d29e3b1bac64e4f1b80b2117406484d29e233c4478cc63d145d3c5e51e8a371e2b19943194f1382ca0462788c5c3145d3c3e258895c9e1b18f42e14f0b93ae2f7c4e04f098b86220a783c6390c7a28a245fc011117d3c1651b89d51e071bbc2f74f018022003c1224eff8e2627a2771c5bd0c0d37f60ca8248804b01a40124da19866264413c897298670a3c13b8976985700041104c29897a050425b4c1d843212043714b81818a09925bdc221002e00641344935807a0462499c011001e0922498c01b0032183a497c975055226a2495c9cb0552260a494c2450486249e0ec8194924b0a0c113492397160d82490c7a31dc5247e2de8c2a923b1e94619491b8b7a30a248cc791175d24562428dfc92231ca46d049078e4230722f9c6eb0be5002e486800a91b3241446c48d39202234a468c8fd11a1232648888c89183243c46048bd922622f245dc903117522a647d88a8910f23dc44348839212220a43ac8f910e921c647f887090df241c43748f18e462dea472c3291701017647a805c906b23cc41a4015801a0052012c00d0049008e006802280430184010401f80c2007a02ec8f100b9001e003805c800b001402e400b925e002a46cc9270015234e491800a91a3247c00548c99266002a460c931001522f649a800a9177249400548a9923a002a443c9190015220e495800a90eb246c00548719242002a437c929001520d648a800a80a7014c005405180a2002a00dc01b0015006600c800a802b0054005405580aa002a00bc0170015)) (q (ReplayFast.packedGroup 6 0xc00083e711821b941c68319223321c410d9117849a23f2848c00d0022424212fc00300020f9c4609119000600041f388c1001e0034008828b04ea0a3447c88d111ee082c0e3825f0de6136407d50db800600041f388c121ae22a436d8901050e436c17082e5119221c43a9821b0c6a192c47e89090dd2445c88cd1010ded445e0018001118a2e5488acc851175444e0b5816505b5444602e8e65068a30aa887c00f001a05f4886c16701e9442e36d877f0f021a0433f91098aee0172883c343068e30aa86dc0010006435c4548901220a0f9c460828721b6221c0448cd2a1b7000400190d71152240486d891307ce230414384eb1202000c00083e711821b6c5d290f5063223f43748c8ea20b000c00083e722072304880c4db1175436e001800107ce230414386e5209223dc870800300020f9c46086e5001e003418e8c8f09b21bdc46188cf14f21ef41278363015e05bc07a4c8f801e003407f80fb02de02bc64750cd8dc2004c0078551097d424610581d09f431a0433f805c87cf0f9c86d4b9b89d222fe3d58b9a87cf000c00088bf11921e741f34f8396d606b266eccdd04553e0601b800d0022327e0e681d103c208421f3ce5d000600041f389090c4221d430e800b193e24043098e490dbe004401c90cd1fc6199431a90e119d307c437790910bd9327e001800107ce24243108875193e187400586131c92433433289051f02435404488fd0dde33a42f64c9f8006000414182891f02234a1f3c3e704da2eba1f3c903219a24141f38f8109ba02241d78001000622fc4648fa115b50f9e48190cd120a0ebc0008003117e23244808f8307ce24343518617122639243758c9f0b913e0e13682851f061c221f3c903219a24141d78001000622fc46486db07ce43ec443808909ba3e842e186350ea21d4c29482e1179612a27d0c6db1122224c3dd881904523e8425450fd8a521d5287dc4ed1e370af438443e79202240c8668905075e000400188bf11921b6c43a81f11b3e22444498b950f76201c40c88ad036a089c17087550ea614a431a854110de11e41f348bf8006000445d88bf12123c6c00180010f561e443d389011226002c38990eb8c8642266d68a689e37433448288bf12120ebc844800300023c6c17288d31f02022426e90eb0e66437e7b785c69e37433448288bf1212422486f48bf89d222fc86686df000600e400080111fc6184c310861d0c6a392443a800b21fa1c2487d86e100063ec47bf8f1b09a2133c620805907b13c6e370800300023c6c2b983d91882134a87fc6db0dc215c484750fb8006000443a82230db61b8447a890105ca07c487d8913174a15c412a84d1099e1df415f80bf157943f63d587911202244c17281f121f71c4c3358e7ea1df1df4876c77f0b0a160c19b805ca1d70ebc58d84a8a11343ac13688bf0006000438490ed11ee43d447e826f04e2234c47c90890f52188430d891321de002a876c28921da23e43108908a1eb003c0068faca1db000c00082850512234c47c87930f52186c48990ed001543ae001800121d522fe0018001117e09b438590eb89da43ac44348bfa1ea205454b88bea1f313a438548bf8dbe22fc48490cd120a43de56d8902a1eb4334482822b011223dc276870b057642d448050f38c3a437c48450f197c620ea877c90921db213472450eb84e64382874c8d1042a23ea873cc5504a1439602c868aa1c70cbc47f50e1a1aa234286fcd191205437631a86430bca242286dd0d711f5436663588d4a1af085c47f50d5843623fa869c4590a49434610b8870a19f000418382f70441433637090cb89ca396a864c1890b2605743c050c7861a1d543ad86db03b60902862c4e3200d430e15a90c18142090a85fc03d0076198285ec2e1048d42ee186830f008142e617f83011cbe01042198750a16f392c2a387550ea20bfc1808433008142d61728226a167225c2f650b1826e0b72857cfc505bd393e2e28e4f11120b9456e8a790bda09441268153106142b634b8aff0de942ae0c785e0a15307c434f4e19863a386476350a78cce170c852ccff172a22b2851cceb1b3d4286173817306cd427e39b873505ce105c80150338aa21d443aa81dd2066010421785ad0b6e0dfc84ec15f031140ce09d813f206542661d78479212733ac2e1484d8c861bac335884d1d1a17aa426c6431da6213276dc29d04c52136389866b0dd6424c3b084491db61d8c0ab90150f66213422483cca127190c6774edb8cd61bac389864321261d8447488eb1c3e36fc76d85c2a12719ac38990992126190c769509b950e420a84cc643202a22bc4568e1f16a6170c6fa87350752254c294909788f6425627184b6a12719ac37587130c861a5c23483db0b86222454b8b0711ba1d8c39a8737210604bc5435091912a1a62847cc31099d42361568bcca117160c3418784a1131e4c7bf50878f322e92842c1610191420e224908182ae299283fc19f054e073283ec2e5050a2f8a83dc7a91f692dc625d84bd02862dc283cca83146d17662ec85db086d41de2a885aca0eb001c00b5073830e03fa838c561178941be1df85e6a0db003c00984c0980b11c4602506b89a641a622e8bc6a0cf13bc7d85065875212da831c22b16221722830c3bd1b61417e033806107e6253a82ec5610ec1416e31a85c4a0b331ac407822aa0af) (q (ReplayFast.packedGroup 6 0x43a634b86f307be17aa76fc6ef00060004005878d11921c5476f508f8f3243a401a8001211d44561978780a223197c2f2508f8f02423c1978118a20b017400180010cfe002c3418e49007200dc32e88fd08be118487191052222445488ec72711fd445647e8eb780060004867871511923adc4385111800600043c688c90e2a433a885c2f105ad441687487990f0143a623b800300021c94437847911b2438627184cea11f11dc47a80030002149c437847911b2423c26b84e70191433e3778edf8cca2cea615c28d2091057e000800302be438253dc003000214a42a0886f126711e425146458f1a30c21f3c365024e0d82117c78b1b91057e001800107ce230437489331856230c53c824d02be244c8748a7b0db60c643c5878082bf0c64001800112660c7419088d310e2085c454815f045e23620afc00300020f9c46086e9126630ac4628b99172a43a40af800b0dbe23cc00980111dbe19bc71b864512123e2c2f24645800600040af800b11e6171432291049dbf43a412590cf0db63b7c883c7a50ea54416115808b192d3b7e001800107ce2304374893318563b7c29490e90496232c6df815f001618d43a4869903de442c2a0818710de221c23c8d269dbf43a412590cf0db62e1253dc00300020f9c46086e9126630ac4618b0702be002c2af8a7b15ce244a53dca7b1267092c874800300020f9c460826d1dbe09d446988fb219e24ca53dd105000600041f388c10dd230ac53d88c2a20b4414001800107ce23043748c2b11962a7c36d91070efd442e87490cf0721441e2308663000600042bb805d0d0a3a9c72451058f1643a2880c57b10dd43a6001800111921c54000800310e2086c47e821711520f9c4608275045e2414001800107ce23040af88c910e2085c454821b11fa09d43748c2b118a1b7c01b80130072004432f85e5220143760ce81ff03d9436e2b58780a1ab1a1402e4b858f4a1d5212ac19b066209a2117c00300020f9c46086e10026003c72d84bf0a7a1364294855110de23241178b850e2e298a117c0030002057c00586df0026004486e415fa1b6230c53c815f0f5a240476f8255122608bc86a50db82be1eb44808edf045e30aa76fc00300020f9c460828704f643a212ac79502bd08be0af800300020f9c46086e50f2a244a0afc00300020f9c46086db02be3b7c11786e50dd2244c46882550efd29ee18c8a79049908be0af8edf0db608bc489877f04aa23f418c826d049a29ec86d422f82be09b4117890121b6230c53c90d5a1aa23f4877c31d0499436e0af826d18553b7e0af826d000600041f388c121b6244c37290ef185730ac76f50ef845e2404001800107ce230486d89130dca198c4618b0710e2086c47e831d1c1d436e331815f04da000c00083e7118219e472490cd8dce352a729c4bd120a136c4814b5d8672394a117c00300020f9c460822f12262d74615815f04da1b6c37c88cb153e43bc00180010cc619e42f68e48845f30ac0af800300021b8436f801300221c641178e3b120a433446490db0bca000c00083e711821b9413686f7118a44064848b53172a000c000863d0e6a3c242498c62a1b7000c00083e711821b9413686f711962a7c36f80130022436c48485e30c22447286dc0370072170433050cd8dc208bc71d89050e32000c00083e711821b940af86db177a1d443aa88a90c6a192c8678909053e448c43a422f8e3208bc615c00300020f9c46086e10fe3004c00784d9097a4404482422f8a52000c00083e711821b940af826d1dbe23145a990cd121208bc3f888c8845f000c00083e71182057c13686e51856241436d90db0ea60b8411790cf11520a848248886a1b714a4136800300020f9c46086e51dbe23145a990cd12122e5431a9114a19b1b7c0098003000200442f286350c961cd44644edf800600041f386f7118130ae00180011dbe14a4001800107ce2304372815f04da1b7c009801121b61bda0afc00300020f9c46086e10dbe004c007801102be236472d84bf09b214a461589130dca433446487130de6436e4628b530e6a18d42f290d78c7a2422866c0030002057c86688d89dbf43344644c998e26316a615d0d70db6442c88391110db6097e33f85830ef9057e86b86db21b6097c489815f18561dfc3c086810cfe1aa476f805c98570cbc19a8c2a82bf436c12f891316ba32640af4b5d800600041f388c10db61ba437388d112160cd45ae4c999982433c19a910a82bf057c12f8913220a436c000800321ae22a41f388c1006e00d464c828b04ea23e4468820b04360cd418a838c9933000c00083e7193223020afc25f1226436c00080030db60b84438832f1cca1dfc3c0838f0cfe057c02e5123851617144448893152e31ac40c88cb0456124437c51219196447e54f8f1ca233061c1c9425f800600041f388c10dca436c86b88a904be232c54f9119051623e48488619223b3c7472451198002000c86b88a921b60f9c46086e504be23145cc8cf92231446e6498886a233436c000800321ae22a41f388c10dca097c462911b223a0e3418c88c314f2446288ecb99172a000c00083e711821b9436d86df0026004435b85e51212089c11582e1092e1d4c464871318c5446e000800321ae22a486d83e711821b9412f88c314f2232c5b588c51732424443a822705c2446c0f781aca237) (ReplayFast.packedGroup 6 0x2c8c46086e922ba24140448b271a41457e18e8b0ca2bb138c72d515b88aa01728aac26f216944ee409822a995f15ec79482de991b188c15f4b2389d2396c4828c8d0a52022406588fd0e9224041378223000600045918e9704522e64657890922661e743c888c912261bb418e8713167144ce38487050c420afa74bc00300020b8417288c910e21e7477c4caf89d2396c4828c8d0a52022406587491202000c000881510262a5c46d8caf11923a5c3d387910016244c3218ec6995f205c3dd8815152e000c000879d120613741d784a50b8611e431a8caf10dd2c8e2748e5b120a32342948089019623f43a4890104de088c001800108ee1b64241886f0a5a23243ce87090e0a1d5415f82e10c4208a44848903102e13741d78b22991b1d2448080010006323446482e509d2032c47e826f011208a440a8813152e236c74b87911932244a895c6430e793e1626e8f849d2f1d2448082e511fa09bc111800300021c2438282bf21e6188400589091bea240a646c4e9019623f43a4890104de088c00180010f3a44c4384870501120afc310890912060ebc26e84a910d221b454b88190b8608a431a82e118b31d4c39188708e9323f400180010022316448986ed11fe1d244878e971152323446482f70f3e44ac8988cdb1c7621bc443871b08f244b60449058a237022466e4c8d8002000c3a4890f191a3fa646c8cb58026003c2778fb8991b1d244878c8d0006000445d84d909ba44cc47b4c8d8002000c00888ff0e92243c74b88a918b2244c39688fd0dda32344848fe9110e09cc04487ab1206446c2af8b510c42184c43a801d196a02bc2748035000600e426884d518760f6422885ac996b035c65a8250a2371eac4818b510006000477a8875003a09cc38986ed0c3a184c0058e490cd61d8447487ed1002204c6848c15036608a4126816f03de31d2839c45709ad3fa63a48e3b121d32360008003002223fc3a4890f1d2e22a462c891311fa43dc4498819191a21d4138822b01123fa2646c00300020ae43e8800b109a242c6468fe991ee38ee27a9132991b022413987130dda000c00082b90c36424400586430456000c000880f102629e446d82510e6a02bc296886f09d22e5a40fcc8d0e6d1f4631190908e9323fc0af800f00221d2447d82f1048d1d2647e8c59122623fc00180010fa2207c48487491c7623227c5c6751c6d38ee389827511e6004c001800100223bec46288cb11862d4c6df8b0714f232247c5890b183e16e430885e51206002c31a87350e6e14a417491550cde299454385310a6a21bc71d88d89f1709d475bd1211df51d2613a881f12120bdc39186f10dda1bd446288c3160e1d2431a8eb70ea51d2648482f70e461bb483987491d6f1e8c75b47498f8a1c643a48c629d6f004c00885e71fd217923a4c477000600047c587490c661d841fa84ff0abe3ada839c72302be1d4c7c5882b98fe383a40fc81f04ea1bb437a88c5172a2e6411582271a9204ac1aa88f305db0bb441587cd209310742e44c898dda0c8412781550ec9207e40f82751df623145cc82270dda1ccc6a447d199123164489913b11fa23fc3e884e311fa3164489913b191223fc3e886ed04ea136437b88c51732000c000890509d6446a3e8c9030a521c4c13a86ed00060004839888709c21bdc4628b95209224343e8890915b644b23e8c2750dee230c53c852902be000c000914f20da18d44828a810a5a0934170886f06321f42824c2750dda138437b88c314f245644628b991dde2c1c4658dbf0a5223cc83689050a6a4124543873322aa19bc53251598dda0c848abc0b1049d455638986ed11e61d8475a91518d2e055c2338469151141ce15b9072991344ec62c891311fa454413a80030002002c6448efaa2a7197c2f351518e26004c00180010022207c484861f229e307c31a8e490e6a363e6c78f1c903f1c4c13a881f1df5125e24b8c62a29f004c008861f0bcd44ee0018001227623228a6c5510ea9452e23d84bea293004c0078547228f11f425f5145918a450e5cc8c92a283324c482513f8112137c4798d27094a04bc20d913d85da20a63e58828a27723f413a8c5912263bec47e8275118629e447f82f70e4623f462c89130dda057c63f824ca273000400188d909e2402a89bc615183d396e23d8e5aa26b318c40e824ca2670aec83951318006000446c84ef201544be29a8734a25b41b446c5073801e0034839512b801e0034136827304ea23dc48790e389ea41ca62cd0e318b10da61228369048d31663cc8c59199a23fa876c78d0e3e43b2893c7250a41449636c877ca23b1c9c3c24e3b88fa38ea880c2f111fd43963e5882905d5316662c911d21970ce4843508f8b02147275bc51d10dd383602b90e498b3198c47e8eb700b61a0419b8685223a383400180011c9223f486588c10dde00e4202912718b2423c1e485eb153e232c52b4c59a24e11dc37780030002440446c8e5b09b23162865c477000600043c987812202432c46c510598da1bd2880c003000211e48804edf8dde09fc6a54eb791fa00dc00980390022017433f846108be116c3419105211e383436b871f222138360018001001639240af803700723b7c75b865f1c1a23fa552c6ef224a2a92706c32f1c1944a626c84db2015449e0af826d04ea448a892c15f04da09c4891cf0111f5))))) (q (q (q (ReplayFast.packedGroup 6 0x1bd44658a9f0bda352c48680010006126c00980110cc63a742f285e30d6619c44898871066a333274ec66309361b5c3388913195f1e5c6574d4b8cca1b9c001800114fe21d45648d4a98ff126c0af800f00220a5c1224ac982be09b4145912294ff000c0008c7f1c921b9c56488d314fe3a7400591178de6394e4658a9f1ca5424654f8a829d3b126c14f861f2121394e3328dbd8dce17b2657c3350efd29fe24d829f0006000426c90f5110e137c53f4ac98002000c65788a918fe3924373828715921364009800f002236f430f85e30dba394a6dec001000632bc4548c7f1c921b9c1438ac91d3a2324172849b001618e452b88c512062d4c27084db1d8e1cdc47b88d9122636f47b24e9d8006000489488ba995f126c0af800f00220a641224ac98006000463f8e4902be003c00886f711962a7c56482e1048e22a417288c9195e192c8a74ac98dee232c54f8003000231fc7248ac90c6a453c6574ac98dee232c54f8003000231fc7248ac9195f2a0c0054c7f8026004489b4ac9800600048a7864b2302232247ec43d08d9126e47e8003000245fc46086e91d3a136488b86f7118629e424d824c8e9345ec47f449b82be126c1708001000623f43a4890110e20c74489872718fd126e24d890d000600043a4890111fa21c418e89130e4e1e54657449b800600048bf88c111fa3a7426c849b11f621c48bd88c90dd2445c56451818e2a2a028bfc4e91d3b3a7436888fd0dd2243c00080030dde242c3768913093623ec0af800f002209141598875056a221c72d8905000600043c8857117462bb400589031212007426e83af0c6e3c2444887bb10aa12848bf83f2a2f7057c00780111fd30bf41234e9d8e92240447e8fe9063a244c000800323021e2c3ca88c9001618e4001800122f6230488b86f5118a2d4c24d88fb02be003c0088e9d048d460600180011fd223f43a4890110e20c74489872706322e928bfc4650a5216b28bec71518c545ee000800311fa1d244808871063a244c3938791195d3fa688b8fe8a21315d48845117893623ec0af826d1e013fa624d88fb0e9224040af800f000600040089117103a20846848c55172a2a7c41d88cf0dea243c122824705660ad41708875110e0d8c1b081f102e205cc48687a7174639248bd89091fd223cc2f785ed0896299465c8a86a2f7187438251798a5a1c5c39c517788f214b425151738f4e2e8a89cc34105ad435608a82dea0db057c16f4fb989ce3ee2591cb2311b1323e38b8c5a9647139c72d4aa5889217aa53fce5b11b123d61378d86893700dc01a82230e922a9418b8a7f122615c459188f711ea41b427588fd0072323c24d86e90dde243c4858cb50f2243543be872515b2157407085b0a1ab1a0c86a506d82be000c00083191b3221c2647cb2311ee000400188f514fe244c2b88037006a088c3a48aa5062e2324275890111fa09bc0af8b971d4a3404437871722720c648b948f589d6003c006817d017e03da24dc001000629fc48985710e92240455288c9164623dc27588fd04de23d424d87110e2e21bc2418b97099e02bc05f824f18aa233c647877d157a2e92647c00300021e4437a88c0893723f43a4890104de00040018aa511920b9459188f709d6323c53f89130ae244e405780e1049e308c40e8c550a522e64467906d0b6224143c8849b118144e617284eb001e0034001800101ee2cd45cb816f120a21bc1b1852d221f20e45a98c5a94ff1d24480800100062a9446482e5164623dc27588fd04de23cc007800d0dda0c743898a7f049e02bc07b816f06c620dc5838b8319123d0253fc2e514fd2a9655289130002000c887856710de1c6c59188f7227211e43a4890111fa0c74376917184de44d2887d10f22b71c8c47f510f8e92240447e8aa512260c743768b2311ee000400184eb04de443c3ce88c10dea230c53c824f015e134423b848322b61c6c437510f8e92240447e8aa512260c743768b2311ee44e4000800309d609bc88780af049e208462a8a9f119e45c426783c922ee17bc724517782be240c8ba890f0e0a17dc371517589b61bda8b8c8fd154a244c3768749120209bc18e910f015e093c40e8001000611dc241886f0e36318a887caa512262c8c47b8001000613ac007800d01ee03ec5cb84d109aa05bc0be84770792443c02e83d722e239228b9c2d910e145c63a4890111fa0c7413786710f71443e55289130002000c437871b0e92240447e831d0dda2c8c47b84eb04de443c46086f522b71bb4636510f80b6000c00082bd10ea443c00581f122e20d92887cba307b12a9659188f70002000c27588fd0ae21e2c38f8dc90f0232bc0f58aa51182443c8b980e1017e456c2da517389d623d4007800d01ee13540be8abca21f23f437481eb164623dc000800309d61d24480826f001e003407d910f015e0174127868318aa39244678a56954b000c0008ad9057a2a9443a4caf82be00d4001800106321e0465788709b7b000c000856b0e3a21ba552c4f50f221c7c01c8dc90f02198c0f58aa512162e8c341805d08ea05f46de51718daa20ea8b7cbe311d129fe53f881ca2db0b941b04f7d85c63df28b5c7230eb145a618c916785ae21c28b2c26f16d2089a8b1c61b0e15458646c914b8026003c8a544b988f612e2593c76517061f6a591c00100061d2448088fd04de) (ReplayFast.packedGroup 6 0x400688d9196a23041368f0111520a3447b90f5093500361368003000208fc4878f01115244c444b9169122600344438289050a23e4469907f0fa2392473a800a801b08fc487849b22221464000800304da3c04454849b001e0034480828322a623e2888c26d2221454e8a98037001a00440e381cd0c463ed28b4c23f121e09b448c5167807243dc484515384c213d407d51378f262d7a780c15f1e0144c601c890922532e5487b507f89360034008907b8c3641fa11fc26d02be003c008907b047e23dc136849b0a324442891c3351ce1444624d815f1eb108fe136815f001e000c000801105260a3411f88d2a203067c7388fb5038d41ee4808287048a23ea11fc8fb220208fa836c14b029a1d92808c45b0809402e13084d69f6b078c10846ab8f0a1aac3c04f81811245da7b6c2a11cc703045bc4c7f818213ac5cb4a738e2a29a228cc32911fd047e0c485b48073004c008811f121e146401c890d0c96398a01cc0030002047c4878a731c92146400980110d26199401c85e70c6a3db4383879f12023e0463f88749edb004400980390bce18d40018001023e243c5398e490cca126c15382a310ea240463fc1f11eda1a6201cc11f121e29cc01c83190a32000c0008e490cca31fc454849b00260044310887512063ed413682a905461bfc443890103e23db434c86350bca1b5c89887510ea6022426e82e114f60d843de886c9f6b047c48785191f431e745d74f6d8002000c08f890f14e600e418c8e490cca126c4558b0710e20cfc4898ac98e321bac3b14abb83ce0692539c01300223db201ccabb12021a4c28c811f121e126c00980030002004472486650072179c2f186350dae2b2453982a71f0129ce00180011c92199443a81a503e207a434c88af1a5a3c745398912959300040018c7f1152126c0af826304d609b415482a7015e221c43a81f10d3222bc3f68dbb0006000426c8ac91d5b007445d4ac981ae022489840398a32000c0008e490cca2aec480811f121e31fc454849b02be188443a890303e20a0c01c81a504c609ac38182a90dfe221c00e80c70006000444380af006a062465a890509ba022406b87eb0fde2c546df869f08ca3ab201cc9010002000c63f88a90506240c349849b02be00d401c805b00ae11d4564826304d61c0c15486ff015e221c0c4801d196a241426e808901ae1fac58a8ead94f616da564c001000631fc454828303e2126c0f4879d175e0aa4443801d03661ff456e8f1d12261c7c3bf4abb8a32126c08f890f05461fc63cf8bae8a330004001811f121e31fc454849b02be00dc00980390022232428c89130e322aec00587f10c72188430988751c921bac3358f2910e2234c19491110dae17b416b8ead112d2aee28c89130002000c464811f121e31fc454849b02be00dc01a8013002241ec731861d12020c5c31a85e3183e3b1c36b8e4911aa1bac3388b0722d2383a28cc49b023e243c01b801300221464486878f1f6a187438385e3183e0a9c36b917f068a0d1c106805d1f423aec55d4519a26e000c000811f121e1a4c3f886131c92146443a88c90c7231fc454849b02be004c0088ac90bca1b5c33287151e52234c151879304c61dfc0f481a49e5307c41728e7e98ff126c0af800f00220a741224ac9806e00e432f47f1806e004c01c801122a5146624d82a71d0618843c98f80823f126c0018001023e1fc446485192246244a53fc737111b2d4c41c47f1823e0c6479487f1121600440098c1f1206000c0008611001629fc43a8ac9093644a437d88cf0f7a223448983351eb62402446c003000229fc43a8ac90fe2242c0088013183e240c89486fb11862c1c08f83190c22002c3abc7191119047e3ab801300221fc448585b90bca18d460f890300060004308800b093629fc43a815f006e00e408f86630bfa098c135865f015e2b2424d8003000244a437d88cb119a36fc5c6869903e2234c63f82a11152221c00e80d701122364271900a8eaf004c00887f1121616e42f28c1f0c22057c371916711fd047e36c88ff023e41b228ccf29002600443f8890b0b72179431a8003000229fc43a8ac90e321d5c77d411f802600443f8890b0b72179460f86110006000453f88751592057c08f86e30a3240443c289130dca1bd44658dbf11fe18d40018001001600dc01c865f0cce0bdc34c81f11201047e01b8035007200048b3811f0e42197a8b3c03700721c8c32f50118002000c0af86d922cd3ca63f8890b0022004c60f89030006000430885b90bca29fc80888748a3300d400085191e5142460c3838aa023000400182e10c6a002c24d8ac9006e00e432f91290df6232c4618dbf16d62c1c84888d323021e9466d886f0e3a404418c83351586244a808c2e10936000c000901110a6221a8c0c49b0cc6199c48983350e3e1e343bf50918936000c00081f10d3221c4331866712260cfc3c58ccc8fe3000c0008a7f10ea2b2437387f100161bd46a5d09111951fc66a589010dce000c0008a7f10ea2b240af8013001e00443f885e50c6a192c46487150dea23145a9873714d20b8412388fa8fe3000c00086dd0fe2000c0008a7f10ea2b2437d85e90936448448991230f2a45fe36b849b02be1dfc3c08fa10d0205a48a7c1a504d544de24d9123867e23fa74ec8cb153e36f26a5c6e70006000453f88751592)) (q (ReplayFast.packedGroup 6 0x242470189070f4601441b888710e4623c45de890b826e046a484c0011c061e8c18380510032005c02989090416082462c8001176e192c0ca8dfd0482050436d8754921300043d1830712420e341ca8909150a2edc36d81390485242666087530db6099c1a947d384ea1ba43e94905887e4202415c00b0cce1b9431a85c10cb2242448280010e32199c56183190dca006400b826d04d2234418e827510e2234c454821705ee1c8c415490991d223ac70f8b891b7e170c379869707c622ea481d0d100021d3c21a86351c06240c5b180411106076c120826d120b31ec77d49038e861d3c09b82dd10e1240612182470566065247dc6e11e3d23de3c58cc691170b9439e474991060ebc45d449b853e0ca45624497853e09a20afcbef094900e60448816806f031c1324013854e003e311870e801b0cd484340038f56419a000c00d000600040079103001e00340018001002622ec26c849b09ba43d447b4013801e003424d800300020aa444384dd1175003e0008003001a236426c8e5a801b126c0018001001a38ec00988f705520a6c46088a90df6231400789130dca1c645918b950072242401ac4971649003e0008003093638ec00988f705360a84438800f1216057c01b8035067e1d244868dd10f120c5c6cd47498002000c01c8909093638ec00988f70552230400682ed91161bea009c01311f61d2417648f38f121dfa176c2ed002623ec00080031c76126c006829d118200e466f890885db000400190d7119108fe00e8f7911fa0fba009c0010006003c485800d002620045c488f30006000483f887510a6240a009c2ed11b60004001823f0026236247fc6a70b6523ce37d88c091cb18645d642ed8002000c24d8e3b001a234c15188c10df623145cc8227001a000c0008e3b0936234c15188c10df623145cc822b010a003400180011c76126c46982a3118200e448486fb118a2e5447988e505da00e42e2890891cb003400180011c76126c15188c10072242437d88c5172a435c2e2423f801a022411f4817875e2eea11fc039121208ac40a8a9721ed003e71d800d0936000c000800f054e0a9414c88c1110e22a466488c5173245040018001093638ec00782a7118233244628b53053222a447289010027452c00180010a5214f42a8823e802341f446d400f8026003c00180010022120c40b88d90a7a12fa40bc0391212000c0008e3b0936003447280110906159c63f8817053a230466491291189205e0018001110e21d445482c9196a13a448284d1011202bc59287eb1d5a035a112c3d909ad01762ce8520802323fc000800310de00e448488e5120238ec006849b006e004418c833f00ba0cec4898439041a1bac40b88a916ee17146a4889111262a5c48787bb103223741548cb51d8e221c48288c90112089453d8e9696ef1c6c3758635189232d44828e6111ce1d8c331866b121a1e9c5bb4e6188f2318a624c00100061c6c375849b11ca38ec46082c9199223144618b95160e1d942af8f6522ce241240bc71b0dd623944808e3b0072242424d88f30006000414e917b1182232466488c511862d4c58387650ac6299471b88170c92325c17385330e71205e01c8909199223145a98b9511ca240400688f31502170c39a82e708362a1a008c001000621bc2f48e3b001a126c0af8035001e00448a7811b102e312447d829d22f6230446486e70e2e42f45404c49807224246248e60902f000401a85e9229e046c001886f1c76003424d86351ede22a4730881717321eec46286fb121e0aa465a8887120a022423c91770946232429487230f3a1d427b7c001000600e4484917b21d93986001800111ca240471d800d0936057c73082a9196a221c4828089044a0b8417282d90e462322730c00d02be456c16f48e5807224242f48e3b001a126c0af8035000600041aa82a3052e0a8414f88c11152221c66486e71a9223144658b1516a62a7c7b789131cc24524437915b10e20ca48a7811b11ca0b6446482e10e7214a42969160a29f126c0af8057018e453a8adc0391212000c00088c10dce352486b915b1191435e01c90d6a293000c0008e3b09360a8c460829711520a84443803912121b9c0068d49199223145cc863d000600044649149228144fe063826a9edf00e4484800300023dbc876c63d11913dbe24d8c09193643b2730c00d0006000436987130e363984464886f227e3dba8aec6e719394426426800aa1e70ca46554f6fa2922362780cb950b9138ee481915d120a000c0008e3b2302230271dd0f3001a00040018f011152240c24d8e3b0f56221c833890501123dbc24d87ab20ce442448251858f5613a4387518388ca07bc36350f3a1e6240a02ec49b067a0cec02e50f38006000487988c122ba24148c0c00d0072242437d9111a22223128bfc5670a3945a623886c2a2a718f45405131973a11b2884c03915b62422879c003000243cc7d088c8a1e700040018f0111522404884891321e61e9c898800aa1e70034480915d120a442448984e90002000c78088a905ca1c3c89890f3121944c6389803921d62422884c79111fe126c0af833f0e4e3334131878103d24422888cb9515b5323e40081b091f313bc3c887088fa30c7c54445198e3e1e243c0423f9192323c437400d8006000400688d9196a23041368f0111520a3447b84e70006) (q (ReplayFast.packedGroup 6 0x466c4b486e50de63bec26d89551bbe2a426fdc951233625a42b889710dca157c035806915ce23a45c486f31df6136c270826d12aa24e407e8d7d1bf546be3729018a35b140c3178760a35714b46b94c538c86314a8d4cf011189388e31c8e22a34f1d848d0c8e9233f34b478e519b89d208c436e80332336255425b839d07821b74118919b12aa12dc1ce84bb009e16e41ec8e0300e2134a446c88d06c5466e548919f1522466c4ae91a112a246944b083af0b862a5c46e879d0f561e444b6894d12e2429c763893d21a225028d2c79d0f2225b44268970a34701bc035855f0b5d46868cd863712b9466e548919b233f1e9c4b2519b8b76380c019804f080a16e44b08a9104621b7436b806f00d60134025919b12da18e42d787910abe25c43758ae711ce2d4c716852d12b225248cec1170a49466e3ce8a90a3331ed445651979a621d8a628c3af189e170c3698c50a32b0e741e043818dde0e028c9c39d124146462748a90963b14b458e518f8ae2404a68ac0310b7208c44ae8d150dae0b84019918f12da1d543ac86350cba1e6c3d1878912d225344b886e5050e35228c7c6df0dae0b84026804b009e1c54172894d12920b5c16e811706320cbc194807312b225c44a286ed231e23a436a8479218a25528c7c7650ec6157c33389650f5a404a8c6cd5f0721462e172881ea313231438c8c62a30f0a2c11551818e4200c40198759188a291417e8fc4a2f7028425d51678652458409982d4a2c30a5c121515b84161b128a7c623054e1c1a8a5c2fd1aa5452631b8632a2833c744f4512984ce2aec1325103828230b487bc009014d435e1228241027e435a87ac217048243b617c82fb0081435e0ee8040a1a7087c46850d18c362c4a476c7d911d92b560f58ad506a5431e31b8c84a17b11ec85dc4e5096d42e621a8143008142de10b90c0a103147428f872902b204c408c507f8cf615bc231507583c21b1a819d0050e46155c5928ab920370bfc3a950058e461d543a8830115713e7e23c8f9589b631a27c9c7550eb61b6436d84bf0bba091a7bdce1f0b913dbe30c819d0c110eb632483ac9e670c8c4168c9696bb1c7c3c68ba91e3e2d747344f2586721e0278fc78d0e3e3ab63428e97866e1dfa734c945000a001c4684e5f8f46082c3664e5b8a7a431272bcb8320da2992727c167019138ee37a8aa91951374604d80a30235366e23e90d31889221e49c8007000a221a66bc26f0499331e09f80a480ef091403b8b228003000485b4cc1800242e265ac001217531ee000901a98ef000483a4b6380022d8a62cc00120092dc60008b70989300048194c43800239a2617c0011f3d305e0008c16983700047c94bef80023dea5dbc0011f292dee0008f2480a7000402940518002014200bc001002d2dde0008b7a80ab000402a4019800200625afc0011e3d006e000801a926300044984b5980023cca542c00115092ca60008e5e8cb7000432d4b258002395a591c00119ad2bc60008c42959700046174ab980022eda547c00116b12a2e0008c1a923b000448e4a7b80022ca2483c001120d243e0008a8a9207000456548fb80022a3a020c001008120ae0a1813705b50e061388e4e8467240c0008381121e006400d86df0466182c724888311f6136431a8c7b199108ce47d890f0aa20e0436d86e1105613cc37e89210eaa12fc09f8232924310cc1e0482b91f623044878883070213644158c771189240e48188c0921f23ec2a890c5000215441c0890f1c062d8c36d813f0b221d52487c001002e1b8400d84d6846708cc05243818aa20e02481c0010dc224821c0c6db0ea21e74460890300161b6c3ac87510702234c47d84d9105623145cc82e11c062e543708ab9097e0ea46548883121e29ea562c1d504212ae60008017003604fc1198b41014923ee00088fa94f72ae4454492189ca3c7a1c0c001060e0dbc1c082f716f5244e09a8118921f000436d86e10eb242ec11983bd097d240e36d855110df1e843a8482b8df609b437980010dc21b7c00c801700361ba437286e711a222f472482690c1e1dec26b47498f4a00043a4830700a621bc41582ab041e075c62c482b800221bc3a4830700a6380c41589030db61d4c0eb8435041e010432e8141031e0922481c0011c0609040e98e56905700044378749060e014c3ad8755218e1b6c38f820f048222f40e08b5f031e2304415888290df000418380510032005c029886f12061d5436d8af11219240e0008019002e240c487821504cd243e000830712060e54701890f10de1d240288053121a1d4c5b184350cba076c12082490dc2244c0768f1e92271544053490380020c1c437805100a60abc14b88c1121a240a487c00110de0c1c028805312120e541578297118224345de89038ea6240c45e832f10e1243638f890e92130c1c1b9813d02721d54478c6db048521be183838d07220abc460886f026223c4438486f80021d241838e0310de2d8c441882b117a1c7c5de858d0f0121be000801700361d6c3a9858d0db2135a3a4c001060e380c3d189071212243443782af055a230444389130ca61d6c29481df0aa2064446c888308f2137c3a48b1c922700044848297055624343d1830700a2014c70189130eb61d545db864b0db61c7c391819506a6091c09c8390922700047018e56921f1c8c1a9490d8002) (ReplayFast.packedGroup 6 0x25b438a8939091a298c2268cb7006625446fb87ad12ca2544025804d009e32dc6338d0312b236cc4b884df0906342c37b8d811f7630ac3e3896d11862c1c1748ae70c7223145a987c712da017c39a8dff0a6a20fa6ffc8c3160e232c6df87c712da10fc2b281570cce3ad26c0c04b009a013c4ac8483046236026fbc939091a298c226804b009a013c0198cb718ce340c4ac84831a1608c43e3896d129a34f44a08d819bee12c46c085209b6732dc2418d0b18ce08c43e3896d09621e64392894d0a4234f44a08d818dc6085c7054d3d85ca30aa685c4df0f8e25b4258804d0096013c37486e5128a25c43cc8725129a37e47dd86fb01120b945534d0389be1f1c4b6852d1a061b944b887951c022592681c4790a5a137c25886f718ca23144658089162a2dac4a084a10752342c2f24c6789be1f1c4b6805f009a012c027855f0ae2159c4b889590dca319a65bc4df04621f1c4b6806f00d6017c026804b009e16cc8c7855f0ace25c44a889590dca1c4c633c52d08f21bdc63288c51186021c58a885b160e128482985030ec21d941d5814f088d298e49c84df04621f1c4b6806f00d60134025804f05c2319c170893909be1f1c4b6848d096201340258031005e013c6818a631a7a360437b88c516a645e44ac84831856250431c89650f5a0c4c10b8cb69b031f1c4b686e512e21e546c04d3d85c21f1c4b68cc58e6e2abe46d8b890df5298e11887c712da12c4026804b009e2aba019c93909be08c43e3896d091a12c4026804b009e298c1708cc51a0600cc557c7110e2e25644a4856709062abc37140338c6a1f1c4b6803100662a0437289710f2a197a681c93904da0a3414a82930502250449e894d128a063c1b7821517022c8a662c4df04621f1c4b6806f00d60134025804f18cf16cc8c7856712e225643728db322f1298e31a893909be08c43e3896d091a01bc035804d0096013c2268c670b66463c2b3897112b21b94389852d14c61bda633c48d089a18d449c84df0f8e25b4258804d0096013c63389650f5a1e544a689710e2a1b9454086f705ca23144a4894116a6085c716852d12b2120c65bc7290dc5319e01880330f8e1a4c32f4c618dc2121c626c0a7048d113649c826d051a0a544a0893d031e32da21fc43f089a1a5a522c565107f2a1c43e47c7896201bc0358c4d0f8e1e743d087a50f1625a44b28cc5129a25c42af86e50b5e136427584e31272255468988c3160e291441f874b0e7e199c8cd8e0f128a34f46ff8d030dc520fe41f8c670eb120fe37282e1185620fa574c63519091f1e548919112d21f1c5748c60a3031b9437947c7a32225a48c789710dca460431a8a9109b21f1c4ae84e312aa254468286f88f8f46444b4918f12e21b948c0806f00d631342d9855f1522136432587c712c9295630a8a54a34718443485181989a319c3a84a4580d631340378cc50abe16bc26c87a5129a25c437289652346255427889391a26230c583872108fa14746228031005e013c0198cf3080a1c6433384bf00121d8c0529181148a0c6410b874b05ad468e390806b189a01bc662855f0b5e13643d2894d12e21b944b28667233625148d1874b0de61c644618b070ec60c6469e89491bfe0b5a8d1c72100d6313403785af0dca0134025804f0eb20b844a482fd1f7630ac630519b8cce3aae372827b063a3aaa737c7f702e9384e037806b1a0f159c2d74cc592e2341c4ae87a5129a259470988e91a5a2e2477d826d04f60a441438945127a25040c78cc51e3a2582709c6e515cd344e14986fa9a0f39bc4b2486f84f6344c1498e128963466c4b48d0712da21bc4ae84b112aa46a48d18951075e2a443d0878b12ca46bc4b851a3a35208c48d151a990de257426c84b112aa341c4b6919b12d225441d78de10dca25c43c5918ea22344443795013848a01c45914f0f87460f62701c78b0ea906fe13581bf04c912c6019886f232a12c26f0d1a90de512c6437823112ba1b7425f84b1096d21be8d888e90b72341c4b6886f1bc225948cd89690b72258437385bb1c06341c4b686dd009e404c3c587a512e225345738ca50abe3c3a809d013231e46d26f0c06f00da0134027864b0d8e1b343c4869090df17346f089650462341c4b686d710dd445e38c87609bc316e44b0919b12d21b9c6f09116a36b157c5738970a3670f246b151b19712466c4b485b912c21b9c3798de189b208c48d84d078462341a6efc11705b9341e037806b1bbe341c2d74d159a5e45da683c04b009a013c36b86dd1bbe00cc68385bb080a14744ac85b91c06136468a89392366378463e51b38b76380c2dc919b12d21b7402782811e1f251406282249bc311e42968715233625a42dc89610dce1b7c037806d0dee319446288cb010602245a98a9f128245e439a8d7305c218d44b282470ba2326c3634d158dba02ec1124d0792ba13648cd89690dbe3c3c31e8ce30b8a1b9c54b89611196237437d8cbd04da0b8468a8d069bbf466c4b4857112e21b943898ddf09b237844ae8dfb8c7a338a6f0d19b12d225c4372855f1bc237aa6efcdfb12ca25448cd89690ae225c438986e50abe1b746ef88c511862e5458387610cc646cc25b89551bc22b6c4ae4de18b7237828d9c06f00da00cc8ca85cf0ba61b1a8d8c951233625a436e84db09c2255449c84b7097602541ce8e029bbf)))) (q (q (ReplayFast.packedGroup 6 0x2bee00e81b116d62bea7c7c0c1054246427b9c1930bc92db600e8b6d19253b6e10a901322512bbe38f8aee9cf3236c6b94e13811209cc1144d6b8c4235aa6fdcacd17bd368e2728ed69b2f02846c0c2b1048935f627380a49ad713cc15e870a9aa31c9c3714cd98cc6336268fc31d19ad341e873889e9a071e4c7a14cf5952e2374717482985fa1d62177c82905dd33660d1860895fb120c57e4cb79c021bea648cd2311b617145348a970d9e31f646586f498cb0a4437d4b9184fa214a548c6e71bf525c60fa836692db0a4c0438d250da631924b4c71f0f1a2ef24b2c3a91951258654b8afa92bb391c6cf49558e4a1df24a8c0b101b1253619a8c3892932e542e3494584a22e440d849418012029249ecfb11efe032249ccd7b0ec5214610a8eda8f8f1c8c71044b189063882118c2910de901be13b86ed0bda227c62a90ee80db199c73c8cfe80d70e7c1ec4069890e1b8a02fcd0919ad013e37690ee809b2a3426b402f805e2542025c8c5172a3c32017c02f129100ce0948362805f00bc4a68970805f01a4019802f12aa1f1c4b6804d0096013c258896909de1e9c4b2805f04da01ac49c8d971f761c2c1378283127a2512035cd8104f2251202fc06b046201bc0178955096225a427785af0abe1f1c4b6871300be01a4026804b009e32b4041895d0ec223a447388eb10262d4c6df894100da08c40178955195a11ec85e84ef0136368c42884d2928300bc4aa80330f4e259427787c712da18e47638941053a1c2c34c81f1127b24f467a8621196d25760178955096225a411890bd075200cc3d3896509de1f1c4b6871300be01a437686eb128a258467a893d0c723ca4853894112ba0a745a34a8196a618e476344b18f8e25b4389805f00d208c4017895500de01ac026804b009e1b942718d510b5e157c3b088e910262e2437b84e11272431404180a100db320c7dd405f80661f1c4b6804d0096013c33184b10e221c9c394897112b2199c338867512ca25843d3896900da1b943e3896d00d208c4017895500de01ac02f84e31aa243142d7855f152224e427086f71502231446182e716a62c1c39a87650a622a1c6814a91810600bc4aa804d0096013c0508a911f7501b6037806d0c6a18f4363861112b92a463e3896d00d20b9401789551aa2207a258c033096225a43c887a7192112c60348231005e2554037806b152216bc2af8f731aa225c437286f5005e255423d87c712da1c5425888c3160e2f7c7108944952300bc63e494d805e25542718f7280d300cc118802f12aa01bc0358069129a1e643d587ad12e225a44b286e51522136427085af1272157c69589451afa35e2548c033129a1eac4b4879912e21b943d68965046200bc4aa806f00d646044618b0709c646a2019c02f12aa138c548402f805e00cc037806b009a012c0278479046225642758d06805f00cc275802e888f198c18c8eb4805f347c6b5802f129a463c4b880330f8e25b4037806b00d20134025804f15221eac4b482311a5616bc70989450abe25642968cd90946020c22380fe99b31b9458a8cd89a3f00bc4a684d915221eac68f8968888f1b94389805f009a012c027826d055a3bec7dd88c511862d4c42d8b0714f2322439c85030ec20ba42234d6b805e25343e3896d231e25c4389806f00d614d46b5873511b623544338b0710823e3c26c8a910f561eb44b489650dca08c48d4c5af0abe2b9a7c7c7c712da14d48c789710e2600cc037806b009a012c027823109d616bc2af856712b211e4281840f094135ae3e3864112d900be01984eb005d3496173886f8a6e1ce2018c53507561282017d18f12e235ac4b486e50f8e25b41aa871300661234037806b00d201340258031005e013c1188e130b5e25642af852d08f221bc6928bdf0eca251418c80c10536252407b83170436390416a4d259ad625a44748b891a4921be43786e500d601a407f80831a3e31926b5d18f12e200cc7c7831d1ad625127c7d18f12e200cc06591a90dda3e3a8d4c06b006613d43e3896d231e25c4118806f0b5e157c389876511ce2d4c01984f515221e9c4b2806b046201bc2d787c712da0134025804f0ace46ac4ac51a585521c2a692d18f12e21b9401984eb10de34928c7d18f006546460d28268a31f13ac7b9c06f00d608c4705c5710b5d38064628dff8c7a31e26fbc3350f0136de30987069aa71ca46a94db38c723ca26c0c06d00d209b41478285127a250467a8961109a25740c7862103a1346e14f8e709a17122c08b87290a41340e02f831f14c932de4ae91a512c1319e00e828f17b9298e3218db6889b0ea42ef403392721f1c4b6806f00d60134025804f046200cc4b484e9232216bc3c887ab0f4e157c2b38971129a25944ac852d08f211344ae8a6309ba2542531c4790a5a1c4c531894118ce184c4b086eb1a35319e38984b10e160a744a28bdf17eb23a4473886716a6128439a83a917e9298e2968089193220fe5d89176889b1f1c4b691910f2225c438987a712ca254426e8e24806724e426f803312ba1134149894d14c625c4372883f19b1298e3cc918e907f2e542268293129a137c11887c712da01bc036806b0dca1c4c4a88c850de618d432188c312ca2c1c3d685b31ee61b22226c4df196e254437d88c5172a11344b886e5222111363e3896d0f2a37d44b240338f8e) (ReplayFast.packedGroup 6 0x1027dfc2e50e2620ec46d88e906c63b1c62d8e5702523efa975c4e51005380e2a8871f1c054ba638f878b17494b9e37386e913994b9614c821521ad4b8e971897b04f625da971c2930502270a84ec5b7213a16b2970c71d13b94b5e57892d70ea61d442ac8cb4a5bf1c8c37152dd868a068492d86db04c54b6e15788f8a34f19c48d352d98eaa1d4496bc65119694b562998a88a5a7154447b52d18d0a1dfa967cb630eb11af635e85b0a59b0b740b1811aa597099c1a852c985ea0bcc02052c786020bfc02052c58eaa1d441808b62a5870fdc5444f2396c63c8a6a3c2411a8e091a819c7a120654b0636c908aa57f0ca413152bd84ee013a85cc26d048a3ce2017c02f2171435e01790d6a1eb00bc87a5033805e40ca802c02f200919160178644800300bc0004cc1805e330265ac02f196931ee0178c7a98ef00bc63b4b63805e2d8a87fc02f21fd31660178c5896e300bc5b84c49805e3122621c02f188530be0178c2e9c9700bc7254c17805e305a60dc02f18352ede0178bb696f700bc5bd4005805e0012003c02f000d3cd60178f34965300bc594465b805e196a733c02f1ccd2c960178b249c7b00bc71e491f805e247a578c02f15e12b2e0178aca957300bc55c4a8f805e2a3a545c02f15152476017891c986300bc6184a7b805e29ea483c02f120d243e017890e95a700bc5694ac7805e2b1a481c02f1205008e0178022957b00bc55e4041805e0102485c2dd05ae058c4854a7d8dce29f437a52bb805e2fbc00280070036183295cc02f0a92151402052b789ce12f295ac0a1027604f486086e109754ace1438a56a5631c7c3908a24a55f07640cc52ad805e008c0e352ab88f6086c3938b350ae2138c06280c70f0a133c22f91f51c8e0b7c09a811aa5530a947ac52a78f2a2e92952c5bb11814a8e0178cb50ea64a860ed8246a53f00bc00388c0a53b00bc94e85850b06001294ec02f1e6a230294dc77f23c209aa94cc02f1652197a94bc02f031e42ac2f1843321ad4a5626d86f2a52728f418e89f497cb1bbc5f252918b6216d42168474a51f00bc2b88727174a1df41a18abd251b133c26a8487019143b601790eca51707640a183129bfb07740ed824891ff02741568dfc8d4b1a9447f5289805e001c43a51e5805e099c30591e50c11344e26c8cc913e613642758d12a50f086c4f052858e4e2782941c18f16454a066b9927f9cf61a5a689cd13130949f622d927b8906149c57e851d026e47e293cd27709a211ec24380a6a4ef01c40644e478e4e44e2412ce470b91112e13886ef0b9222244498add14f2201c40c85ed0bde093412881ad044e08ac225815306b204ac71b8824a4eb1b7c3058ee324e707a40d14b3389d22cca938c03f033149be017854f0aa60102936c21d15ca0a740388928a4d715142925269863a1da2933d26514861c5c51252658e261c6c511526394761c4c51e5261805e001400388708fbf1f7c3f1400f85721ea4007525f818a09aa92ec21f1151496e3428784a3f305848fc507f87ae11c483f52598272062212ec521084e097292bc639137149563088608a4a714b4716525189b60ebc1f4524f8e321d92926c319159149269248974a497078c363524989c226ba923c281135149163898f3f1591490e3d6915aa483231491fc71d18c548f631c8632a4771ba41265239830e16d20a8c7151cc1040e284850302a2040a91bc67f0ef948d619c83371f7548ce1048394a46305ac2d9522f8186014205bc0b700a148b623a85aca457044c02852299b7e1a626bac7131c5a1bb46ba52278e2638b45f38bdea44b21344dc5223833630e2556c01d155948863678c52a43f13a4267521d875e38fa90dc1a10c11486663188e70ed5485e38a8d751c5d4856717921391b6387c6385211a18e26ba907c9b90cce26fa906c52d2405482e338806ea4130cbc4d55207875e388a902cfbb068626aa901d0d90e6948061378283132147fe0b38348a3fb149c28e8137023147ee4f1864313bd47e603c8118a3ef00bc3c091e50ef947d6017800518ed47ce4dc8665136d47c646d8d2d1ac547be2138404a3db02fc26851eb8336098a8f4c1eb0d153bf653c8efca3cf00bc0038005119123d647a8c5aa3cb059c55e51e386822702750c88b11b6387c75051e183d22fba8efc0c709a12fbe0178bee9e670b9479943818c860e028eec2892235429e31b90a69ea31bac7a84c6188f631827ccc6e522e938663768e189703184c7cc4689843a2e02343c68700b61a22801c06720053cce1748f329f8713747e14e238e2a388a7a8c7191ea1444626d91109c3309bc70c51db851635228ecc6e50ec14186326906096b31b745ac4ac98ce22b227b7c67d1edd24160338904a0e31c6c8384e658e4e39928a5c7232295095614f8254a013138c8044f4b8b763d2a035c45700d5464e2e99192a10b01e484251d7867e27828eac02f000a001c72448d3805e001400388d2a3a700bc0028007126147460b4826aa39f268c0cf8a32911f00bc4474f839f06232a8e6c7f310d9472e17b8ef8a3930a5c19a8262a38f0854121826305c20c641b051c58e423a428e1c26f044d47063948e20a37f0e6c23d83bea37b2e248c051bb88f61b8a8dcc4ed056a1c2a8dbc01d236b0a3c0da51b184360cfc13151a9842a463e0609128a1cf0854060829b04cd)) (q (ReplayFast.packedGroup 6 0x4d3c4fd8293141613841ea83c912de085437488bd018a121c99d84d1134e007437d88cb119a2dac5fc8b8d07de0fc420a84e314320ebc5178e051f464d545c7808301020b4c4f44fa382e63e8a9aac01d036607c464b802d0fc2218405a804708d94cb63a086e50dce3a1c51b81bb131a4d5c9aa89fb052622f42de848509ae133c0b38261269a1364307860b147a07ac99691f50df628bc4b2c45b118a0e9c5ca8964a6b31bc4349862ca65b18544d3932d14154d5e062848709ad4d5674386e50e820ca44f4534f8666223c10a8297066247d4133534d818a09849a58aeba62e183a3a0c6e50dce3a1c51b81bb131a4d044d3874115d64d549a684cf09b23a1c37281bb269e26329a6c0c526994d5626b9353890e4d3624288bc95d74d044d38295042a0f241ea8a0b09c200749a6826b0c0622f42438c1d1c0a28645758a2ea69b085406284cb262e1b8a575c3af15d6375a3a0c6e503763a1c3738a37042a1b643a0934d07aa18149a8d25f11794d3626784d9131a4d049a789a6a69719ec33e91f48e831b9474381bb131a1b9c51b86d72682269c10a934b04d6098c3078609015e0a5c1e484c91416007427086d9052a1bc437d8b8f119623340418bf9171a0fc41f780d908ca0ea40b784bd143216bc2da83af0e821ebc3088a2ea69726349a686d92682269c0d08c1b2696133a9a7cafb14154d369a089a7018e3a949a5ca0b2667136457d4e87842a1b9c7438347018e2ed4135933313e64d1c54e89d6a66708547438347018e099414c826d04d6161402b81bb26664d2c3c2934703494d2e06385851d4a1364393897913c6264c0f886fb13b2232c00e934996d606ca9a3c585018e015c302895509ae121c02853339d0e0d1c2c28795254e1e0c33c9332a68b19e43cb8782a683085414c8e70a58305c45444e87a5820d1419f8e870ae24d049a1895509ae121c438534387aa0f5c002801aa6831b9c4f0533f8276062299ec95509ae121c724533b842a0a6497a5339a576474c2fb86dd09ad4cde3be91250dae135c1eb91d29de306845f786831de14b0610a8e8704ca0a64136826b176a06ec99b81a117de15d49609282a66f1b9c4c289f3133e15c459a92e9142228d426f9333254e1e14518866303e21bec99ac8cb245318e491453338dce4a12998c58317dd4a0e0d08c1b09ad3e0e33f91e09d271c947494e87818a06ec10a85711d0e1e547c1911d0f060d1419a825918ee11c49418dc92662090c0ec83130276050c2d95331a4b216d42d984e3265f05040535283a026091427180a3023d3e0e340867f18ed23f61f788fd07e53a1e0dd86e71f06261474384d914064a0c57d899ea5071b9c7c18a310376031474384d909c64a0c9748a351422280c2618571042a1b443678299264e31dc00b8b23031e289c71285290a5a287439284030a394a0e0118a031462261410a86f1068a0cd412c826113e64cb44cf821125061892996c2931bae232c994cb6b1a1d471e88e89e09d0f1b9c7c18a310376261405786cf140613848e38a271d0e47d41a292e9264e28d44cf8643052a2e3c6eb8083118a2e545a98c850e6a284429490069d0f15c40628017090a3a1a108c1cf039a074c10851c783761b9c7c18a03146215c406282152652471c4cf8299031e404c401932b87a201528e3c1bb0dce261427080af052a4cac19a825904c227cc0f88b8f1bae020c46787bd238d4cae00e829509c215c437392e9146a2e3c6eb8083118a232c4668b5317f22e3406c816f1ae614a486285af1422119424f8f78a6531b9c7c18a31140606ec4c284e10ae202bc8fa8345264e267c14a801d1bae232c4668b6b171a03640b792910f3227cc0f88f26a64f085414c91ea9f0703142d58f83264b4c5c307932387aa005a990d321028249bc0535321a636029c98fc041077a12da98dc03d02724c6a98ec313007a04ec0a1931b88ea16ba98bc5bd002d3e0e2d580c5037609840d0819f18ee306c00b908b0b063b8c39387831f064c5a98ccb23014e00ec0ca53178de21e543164b8f852a007437d8b8f01ad3e0e2c18485099e3b8c30889d9132613647c18afb130d3e0e26c879915f625ec14881f11f061bea57dc29515f54c5667984bea627074c107531189e249bc25d41bb818206ea987c1a1068a098a2d5c6830d0a47d20ddc5ab03764c3c14d821504ce09940d083470032223c1e98954a613064486b85e492ab3cd424284d68b5706ec87385ab090a00622d5c6e7261e0a6c10a8f59068e0d148ea85830182439c0dd84d707a200620ddd30f26120a6c10a80b90126099c1328347111e255489484870b06020426b845f0b5606ec1224955a61e02e410a829b04ce09941a283472622223a2d5c0fb01ea04c408e85ab12a94c462438c1b0b06135a987d309261b1b944f4530b83020472984c29b042a1b9c3729309146e3d6487380c103420cf460d930d117a1214985530da1ce0a6c10a8f59067a068460d80c1090e4c2e27584d2a6130a6c10a833f1eb1447619f911ca60f09d437c530583c2083a981c7430f3e4c0c1c8813d05b60b5c0ac821f0a82046a981c4350e86075c980c82b00814bfe1508b78a5fb186472f52fb86721dfa97cce650efe19fc8fa52f7813a090a97ac19f04cd4bce26f8c808a1314b428452f18d7e1acc0ef52ef860a0c0c02052ed813e) (q (ReplayFast.packedGroup 6 0x2240068cd313e54d2e37389e101524cce19f92e8a38f1b9c3bd80a92666002498691c726ae161457551c787b2160c22f91c6a6671b9c3bd8a0309b602a4999834726960994954829f130a27cc04492e9146a334e1728cd2a6971b9c94353338dce1dec72486e70ef602a42b88485264a13441a2819b04aa13ac974826b13e6261451a86db01124a9c8c58a30a64b001c1e88954a61b08741a2819b24bd462e367863923154c2e266826a95d30d1c1a2934315d61b7c5745023868e3e5e05e82688ef702a43bd8e89843a29b458fc3d5003529b637086df033e183c5368afb818e16aa3bdc19f0152039c3a08345268629545758ae90c16183c30c86830b561dec00384d51176220c00584d912c2431a575d3570b060012574c6dd033e039c3a0834526864c5c536c57109ad25960738741068a4d0c19f92610d06160c30793570b7a21c23a0c0e704d6497c2d59324898b137c26d897c81cf0d1c89f40a98dca4d4c37286e7146e039c26280c70152068460d8e8917dd02a63728a0b098a1b943738a37018a03044c684e1261a1b943738a37037626fc05489fb01ce13143a082870df623145ca87c526c61b943738a37098a031c06293170c1e4d2c51e8663018202a40dd86f10d9e098c1648a55145e32a48a4935911791d060629317261a2594267451385ca0d8a262c6e501ce13443738a3709a60f547cb84c504d605ac1eb88bd000a0cec4f444c58dca1b9c51b80e715d21342073c1bb0dca02a43738a370de2144c1ea84c9098a3e5c57d8aeb0342306c45e8a6d04ca0b243a080e695d70f547cb84c509922baa57dc6e50dce28dc28983d51f2e1314264819f15d709ac536c9e90c030f5c733833b067a4ce2289c4d903761b944df86e7146e144c05780c1018a263498b8a6d134e067c52a860b141628bc30c8a3d163e1802536c4d90dca282c5c780890c03138c50c45138dca282c37286e7146e13642898a2f0c02269c26b8a6d0c3228f40dd89bf015227ec14382ec94db067c3068a6d26aa09aa289c4eb0a2517e68f0860a8a271b943738a3714aa135c26c81bb137e02a44fd82870a2628f437d88cb16d617e45054a558b7229522fcc98d13f6343c4d345138b721844574860a81531b943738a370152144c57581a10bf22bec5fb8bef018e364663d84d695f71b943738a3715d6067c4d380a90a2618445058a2f0c02136427084d301822632300c1bb0dca26fc14586fb15f623144c68b9501822d0456d8a188bf306ec37289bf0dce28dc575819f134e0a2c05485130b7a16e430085f9117a28bc06284d309b21bec46288cb172a2dac2e28c71035a18d452181ef0f461b12575c0a90a261b943738a3715d61b7c307867b0cfa4cb4063857309ad2bae28986e50dce28dc8118d91265a0cc433e937715d609aa6c8c6e50dce28dc289934d05422634136867b0c1a183c50586110b7a375c5178055118a497c9ab8b9506e20dd42298d910b89408e063833304d5144e37286e7146e0f547cb936f1a36269c9a886e50dce28dc50583d51f2e06849858c1a81531b943738a370152144c062821d26ee4dd450589a720464d0c985cc2126ba2632811c6e5134e03145058b4109a64ccc4c645138dca4d8c37286e7146e02a4811898d2616144c26993751416136457d89a692cb4d543074513a61606ec37289bf0dce28dc0549023131a0a3445e8513033e4d7c4d34513a62e02bc811898d147a182c3078965134e1bc4505862d09c22e3c1dd8f4b01061b8c25f84270a26116c2034965818e4c5c307860b1a3618541988a0b145e31dc4b28dd6a6171b94373930d146d408e060930d168102a63728a3d143202a4811930b0dca4d8a985c1bb0dca26fc3738a3726c2030498b898d09be4c2c4d3819f053e346c8f28a0b0c2a2c7c51753618dca1b9c51b9375134e4c2c9b0898ca61706ec37289bf05164c2a811c6e5037626fc3738a37018a08749ba89a70516408c4c6930b89be45168a286faa047031410e937526ee020400482a125fe3084012936d01ea2edc9854e4187aa183a054c6e50dce28dc0dd90230f4a290c72080a9018213ac69584d109a600942b98255268539067208083143226fc9b8898d015a0a3426f81410df6231458a9177144a159c5958520a047408c062821d26e24dd4056803b027204fc9bb820f07220ccc00293430ade4d5a9bbc21d03420cc492f5023815202ac06084eb030e00f40a0902309a14dd614f92f4a6e70ca416c5371843a03141508d2b25ea00929b7c33306624d0a9a6c26704c6031c198934d07ae47d29b6cf9704ce031445e536b818a13429b4c7f31f8e09aa9b3c0c5262d2c7e1d786d1018226340448b1f218d4d9631b8c4aa6c7086c4f45361a5fe27a2986c3d511793a1e0f186c88e8304444f441bb8dce1b947438a370e8206ec9b0816b26860cec9865361899a08541358ae9834231ea0ddce870dca1b9c51b8ae92682269c0dd898d26bf282c9aec4e115f54d6e7a585db20254d661d483f5074d2ba63a0816b15d215bc4474ae98dca3a1c3a0935502d61b9c51b81bb131a0854307860d0dba16f42dc88bd145e031499d84d304ce09b49ac8a3d1416375c4628b950ade2ba40f1800495d3138c2c8858f14322ba4364535582d611840f5932d800a001c45e47418dca06ec743898d0e821b9c51b932d07ae) (ReplayFast.packedGroup 6 0xce426185b909b21dbc36880171d92185484389d3139e1c944e4852d1c460ea42f185df074e06347514ec98ede273c37289d525ce2d744e98777269618e433184d90d9e3cbc37d88c511962d4c6df8ee70d321e641708ec8a69716e49a553758b724dd29bcd2e70b721b944ea8777017e4dd62d5934aa6e31b944ea877709ae255424388d080bb1b944ea877726e24dd402e895511a101764e284eb25c625dc6eb88c516a61b944ea84c3019242140b392e913a64ddc4e4872500ba1e029bbc76f2356273a9bad371099e13542428016a6a302a437286e926a227529b8c0a90dca1ba44ea85710ede273c3bb92e7090e4d8426b84cf1cd216ac05d84e3187225dc97189c5138e274c6eb88c5172a4db43078607034618546fa89caa6db1ba4054876f139e4b9c2dc9363a18e272a9b0c4870186135a9afc3a91b894d4e10c8b1ea697183c303861503454cde23d84e70ef6028425d8431165232d4998c18b04914bee26784d107ae02fc8fa52b788f6478e273917a8eef1ba405491e30dca275497386850ae21dda8f1c6e50dd202a48f189d49eb716e430a86089bdb0a447ad4c91938e1dee23d80a1256d1dbe37286e90152275497386790ede270c3cb877b0dae2ea43bf92fb066e39a23bdc6e901521b944ea92e70ede270c33c877b268a302c19c8e6907ae2fdc307861903451dee37480a90dca27543b789c30f2e16142c18e691cca27023b7c6e50dd202a44ea85710edd1dd60f381a28edf1dbc37480a925ce1b944ea8c910cf2068c0f387768edf1ba405492e70dca275433c876f192202a4973819d0c321ba437289d51bda274c3bd877513962fbc9a18bf70dba133c26c8cb6997f16149984c918dd202a465f89a90ef61dd497386e513aa272c2b88ded13a63cb464852dd81ba49da65fc0a925ce32fc37286e913aa19e49a590478b7a234265fc0a90dd21b944ea89c50ae202a4374877513961dec97386e513aa37b44e9904712ee375c4628b9516a632fc4e38f2d190932fe05484870dd2272c04d8f2d197e38ba823c487017613ac268477b86aa1b9437480a913aa4b9c33c826d050e0a4497189a9132218643bd86090c1a1b5c36e86df163e024c05d8081048a090c0c581350ae237b43c282cd06251dee05486e90522264414389a906aa4b8c37289d525ce06743bd86dd0dbe16f430188d1012602ec04084d702ca4cc23bdc0a90dd20a444c892e7033a186437289d50cf2181c3b793428eeb02a437286e913aa15c405492e70b7218445fb86e50dd2275433c86090eea223c3bbc7850e4e27023bac6e901524b9c37289d50cf21dbe54e89c08dcf087411941bb9b3e18dc85240a98dce02a463b86d70db21b6c0dd876f0ee20d141a38777266e098453647718f062bec135934725051dbe36b85850b061de43ba874123a506ee05481bb0ef61b9c63b86db0de21dc43b79353208e068496e826b01821e64164535381521b9c63b87270e3e279c05486e718ee1dc43b780c71d4a136436d826504da2abc0dd80a90dce31dc39387710ede031c4d586e50d9e2cac9a98c5b1ae6275c9a289e2a6a714b459a89daa08f06ec05486e718ee1dbc39386d92686135c26780c113561dec9a9828b208d4d4e26c86fb118a2d4c054879909c61b3c37280a90dce31dc38f872713b62cac4eb89e70a5a316a3a0c5850b064c340d087410dbe4d2e58f860e8e8306843a0530d843a00140d0925ea54f1dfc19f834524c131de2b892a718ee475a953d357254e0d141a39342a54f4d5c10e87850c0a497a63bcc770f0a496c57d8b1f09ae2554942c6e1003209aa63bc345068e1dcc9a18c7700aa16f499282610c1d31de63b9338a3af2ea43c0902f867e0d14492c34724c11b9e05481bb0dce4c348eb934b146a249451892850a521c9450e852d14221e547b28b3509c64314062902f0b614a163738925146202a495386e726a5249637380a9124a4a144f94bbf81064312492c6e7037626dc9a58a350d9e0b945df81bb0dce26dc9a58a3505ca1dec492899ea3af1b9c054935f146a475c974535f83761b9c4db877b133e02a4367928513e64d66172935598b6236c492c81312494cf606084eb1d4a13545d2877d068e2af2942d28500194c362b880a895d70b946c38c5a92cb0304150826891e71c7c34088f28ef702a437389650ef62bac2c2858323aa4c347244aeb8ef61b9c4b280a915d6016402b80c707b24cf2575c6e712ca1dec57583d926ae3922575c6e712ca02a402d877b13c2447422f8aeb1c914d4e8eb80a8a38f20344b8477b92ca1b9c054877b1422471c9a8c57109c6200a9a6c19b04d5471e373896501521dec50883a308f6471c94286e2a50f0d141a38006a38f1b9c4b29286814b12f461480a4a047066c134496592ca02a2669c59119a53f6e29484b69d130a948114cd38b1612da61cc575045d2ba638f86e292cb067c744896494db039c3a083450eee334a3bdc0a9037630e437389b714da2ba4136877a95d3067c07392f51ce24c3c57d8ae919a74d0c3074a6d837630e405486e7136e087445483d514d930e605481bb19a609b4143828d238e067c61c897b0182099c53683d51fb530e60cf91b1066a30e43448a6d07aa2dda8e3ccd3051a0a1c05486e713e6261419a92a90db60032669c6e701521dec8e380c1130a137c9a58a35250a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x50960ef804080fb159c03e538d842a404c133407da79a01f41a7805b19e64f9428e851f0e424e9c72d938ca84718e44f153a98c7228f203eca710b9e1c949d483bb08fa366c371807d10e14ea62bd93a8a71b1b6c9d4834b14e20d3c02d81e719e6147c9d3938d001201e413386db0bb6135c2688703077e0f641898615048e31fc164538d869e016c679851f274e078c0f381eb0db6176c2e783a900a604641cb8135048e183c1a583191d0a135c26c82590182008c0e384e92719508652186eb14694e364f389e913ca4fa43798f3b1196230c5c48bf9160e417c9c694111f7e507656489f2a7531c949d4941d0912122c9f2805106915076290851d02c633cca06c05b06914ea63928a710b9e0d1c9c284890916506c28f9395823200f41df53858dc6148428e807d283529c618c83a9275211f49e6940d0e52366c08b82cd0eb2506c28e8a7106560ca419793b30abe15e4996800723ce39a444186ed270929c69d4847d281a1ca46cd811728361474166875905a24f349ca8a7106a2014c1ce941ca83f19c43b5541d88fa1b8a538c47d0e5229c29cac72906760cfc23e93950dc60e742728b5ea72b0ea42af83190af2223c8fa929f04ce01749ca541b99e60e6402a5419842a0912a0bc4e3280d500623e94010a3d50565c494138de62792a08c671136d503e4ea8275137d4e561369394a81b159ca0653858c7a4e12a06d3a9279a3fbc28f93a71cb5502e198857924c1454e02e9152a8131ea47d8540789a2200c8fa9405818a4caaa01c9a5214e28eaa00d3a709754ffe2c785910d914ff626c86f2a79b01649e653fb80ba27929fcc67114694fd64ef89e51c76278a9f7c2b104854f6e7f7851ca7534f6c9fa83c527524fbc39483c527ef120c28e53f5a7b61ca41e293e50a4a045c16893f500a5293652689d104de27da526ca4714994fd61ce86e2a75727b413d89c6a72b4ecc9d593dd0eca23a45c486f527294fce10a8c06a7e312242458054a7b74f6c0b18934a7b74f6c1e2851f02d64fbe2bc800707854fb63d186c8a7d71c644f44ca9945e32a451e53e980ba28cc3758a40a7c70dd49f153a780e64e9a9f3c71513cd4f96244848b00a54f8e1b985b6a7c33c1c39b53df909a28e29edc057078a24d49ed53dd9e22290a49ac3c3078e002449a53db8ace147a9ecc195048d0c4e01e803f06254f5e70f85c2a7ab27c417289b4a7a73dec47453d1a76227543778a36a79f2ecc63853cd82d6058c679851ea79707c44f853c9830a01029e1cf07278628b29e3c05d0dda27429e2ca3b214e27e29e1c63714754f0697186f4a77f289c8d08ac8a7671c549d953bd9e721bea9ddd3b713c94ee64f289db185625e29dbcf390de94ed677f93b38e32290a9d8c6eb0dda27329d7d0cf13a94eb63d686c8a757222454b8b0711961d9437a8a40a75305ac0b1851f8a3e1b6429153a7826604627eccfd925d54e964f2805d0de62f4446189e1160e2b229d1ca2d195228ea9d0cf070b8e277a9cfc15f0de54e7651f8a3b134a274c51a939b8cca3b7a9ccd2ef272f0a5c120539594563c3451f5393855a43029c8caa91e214e3e3388a26a71b1c543b14de180ba37828edc05d23b54e2e1598240a71328f48d38a30a70f2fec3b253858eca2ecc2e15383937601744d489b9136a291c71d538188560efa9bfc31926fb0174707537b8e261a5c39b8e2d08d204bc29c5379882e14e2884d10911054dde51a852d14394dd601e803f06294dc607f8ed700494db614181b0a6a31eb491c5323843e0b7a54cc48b1531409e0c782ab049124763d290271239320602e8c80a62b1b742dc92f789a6134422e8f0ea5cf15cc2b7932ca0af1eb482b508f885610c42db504783fe3fa619883929f53082c30c81ce9d930c3432987529d47085c7f44d9b88fa366c67985248dd3017425f84b7010613647d482288153151c23e8c2f0ea22d8c09a813f1b364c54292405d81521ba402e477780824bbc97b476f978e133a372c61f252d01763bb86e513aa3a8c02e89c70ede273c76489d3211e016497389c508f61b3c2718b3525f6030c0ad8977208e4a44270879913864b8c37d88c516a618e453489c1135248f610b8d509d93423c3bb86e513aa3a8c02e89c71d92059c59a4fdb87523f6a847c6e513aa4b9c3bb8ea300ba271c73483d726a13a8e2c185851cd1017637289d525ce1ddc02e83d71cd23a8c1a189c09d531b8c10c801a9d474b9c02e89c509b61dbc4e7877707ae39a437289d50d9e3b244e98ea3210e1c944e486390a5a1cd446d88dd171236fc37d826d0f3205fc3c183930cc63aa2751cea325ce017484784eb09a2121c58f508f8ede273c76489d325ce01744e284db0eee0f5c73483d50dca275436886cf12ee4b8c37d88c5172a2d4c9b6908f011226a400d848704324ddc37187251391423e3e28b15094645dc29489c909063a4c392908f0cc60fd491e4ec98dca4ba44ea4ea38eee4b9c02e83d71cd2030c991405d80ba2d7626784d5090a121c00b405d8ede273c37289d525ce01745ae89d30d9e3a8c4e5864309d63b2457e89c926c314b46e54ec989861dbc4e786e513aa4b9c02e8b5d13a63a8c4e586430d9e42147648dcaa24f1b7c1224ec98a5214b489389c89d471b944ea92e700ba1ddc9b8937526c21ddc97386e513aa2d749bc937502b6) (ReplayFast.packedGroup 6 0x515e14f868929f12ede2e7807d28de54345db943728ae09aaa60c4d92981543e31c8ee71ae6199c34b812f26f154360d08053043a09aa598c483166154260b49508aa170c744eb550982c2147aa7fc56d29fe147aa20d4410ec1541e02c8cf300a2044ca82c57d0a3d540e57389e2aa03165c1c854ff82b216caa7ec09f262153ee0fd81dea9f3005c00c8496a9ef26fc14389fa9f1b3e344fa54f5842a0a6412054f3826a3822a77d311058d536e1488992a72b4e542c080590e4a33cc28e848b00a1532e17289d68f6304d43d85395a72a01f42bd847d0e4a536a9cac07d29de15ec24587250f0a532c9ca8522a9e333cca65857f0f0553be392857b288a14729dcd3b9135552ee9cf812d19614f2e9e5899c954f2a9c37a45918e4252ec2c88750a9db17b44f054eb939627448d789cea9d30aac12254e784ea0a344bb54e5948e1bd2884c00523ce4754884932ca9c7087402854e18af6536a9d0d3a113c9537e342819d0c1d537603c8016a9b71e14a65851ca9a35164a6883c2a9b3062c12054d78ace200aa6ac071002d53461e0842b09c653429d0c6f3118a2e549d093a2a9a71ebc2d98159031153467f794aea99f272c42689cea99b21344fa54af8ace52baa65c45b19e5532602e8de8a98f275c18e89c0a98b134c0388b5ea9871474a5c8524a98352ac37954bf802e0992a5ec897228152ee3908d9b1fca52e60b293a6a7b71c849ed54b78cfa080c9d654b5834209aa523ca47149a26a29eec6db037d33d65178a4319ea4f72a59cc7113bd52c64e58f2d0b8552be28f85af02b25002a56c4e3172d52ae4658a9f1e3a2782a54c8db1a5a4502a53cfef078210c428e54a58a3e47e40df54a384061b22a50c0050231309e29e8c26a93f38bc4ef54958cce19c451854818ad2118aa33c47d25d65254269421386820cbc1099480a857085c0cb407da8ce01f4244839d073250aaa4ec1e303bd50ae39485672855526e31c89f4a85750ac2935499939609d44da4bdb97b63c72a4bc463000d5206a4086e2a92b15e48fa54938dc6087c5af54918412077aa47d08509a951560b59454a91b15eca458abd0ef9522e2bd8e84a893085ca24548982ce47d2a43c2c50729502e9f48a411466502c51c54858c72273aa41c6651e51520616581dea8ff43b416e547d895e30b2a3ac24104920864053545184fe29f2545c79f151501f62b3807ca897150c0204e4fa8461cd21b4c21916bd01f6a28807d28ce00242448399072e0eec727921f06d150d62cd8462961b51d450c4369a896149c39286db0e22176c2188369286a18ac26784d7161a059c1a5945b01920d4c44780e5056e078c0e3547b9ae626e2586d44b0a4e1c9434387210a520c6426784d709b2059c12c82610182166c0118b0d08c6071c0f1929ea86b173c26b8167286a2b54a2d9479911e183aa1ac319099e50d426b4b238cc6183a1b4d47316460da41a54b2398fe135c12c8b22a8ef091c120829b014d393ea338489073201f4004944b0a4e1c84392871128a20e5c21886110c3a51dc26784d709d6393a1b4c36925de029c1568240a8ef150c02084890a52133c26c859f0b36167474393e90632135c0b38259069e082482783950cc60b84a3b873913cd51de46d88d517122c1c3798763148151d65648a10a8e705040a18246a8cf01f429e9466a8b70164a2d547185325062a37c0c5002d51b639c82e103bd51ae9779026a8d307ac3be5467985a01f21bac37306ea16d29ccc21527312c369f493eb161a1bcc462943116a61cd4a2093a8a4731e6491c546585365062a31c16702c6014410e8080a8c3120c21883c728bf12bc267545180fa14f4a284e8783d63a1aa2ed02b099d516e02d8352a8b310c41e05457843a0152a2ac05902c633cc2935453843a21c2a28c07d289f10c41e3544d8f3e3dfa9f6c20927d9512e09b8163023151268768246a88f09ec37a544382c601442458520a7bf28ac5208a3f27be28caa1ec9cb0502260aa15c2d10dc5502e54193cd9a622b2203ec07d0906159c8cec7291532506c28e4a718e52122c8ce44b18e5212c203ec07d14e21c843a8836f0eb1373ea168a41281e1bd2538d42b14e2502c6e786130ace4f329f2cf1d14694f369e6835300b62f1c67993e5274a147a9ddd0cf13c54e9626b84cf09da42129c2d42d2775373e538942b2816159c9e6835300b633cc9f281e703d6173c18c93850a3e373c5e393a4a76f4edca1cc8cb153e45068a089e0a74b133c26c93a49b9f173c9c284f70c22183ca198b1f09b2373aa16c05d278e2902a05c07d06624f34538940b0ace184c241943909d25012a05c07d279a502ca1654378d1a474aa16d42d286d50ce9f394331656199c4f1543794e24f3403e85cf270a0cc4a158319286e50f4a1c940509b2510aa22c42507320efaa21d3e709ee510a586ca43146a28fc51d89bd13160a345865443a7d2510ca09540589a250147425443a8622caca20c9e10cd6278aa1fc5f313c150f653893cd00fa173c9c286db0662187ca1c84710f5a16cc1bb818506e64eb4894845b287747e428f5439a3ea2f1c26b5437a7ce4f342e783192686135c742943584c21364307866328674feca09943191862c1c3b189e8a85729c42e7942d285550be9778246a85b12242458870a8571c942bd9384a8532794a13cf3b0de9)) (q (ReplayFast.packedGroup 6 0x554412389e913c23c7454f88cb285155463d683910d8216caaa7c083285d553613f89c6aa97107c39b55498db6488aaa3cbb70ec155163b28ae72a59550e4e8831d13ed55064f88bdf139554fea088671146a0b944f95535aa6a077a528ca5126f709ec13f89949e13114c23086c8878b120c0df919d078a120c0df87291eee29c478487510dfa2d7a784c1bf09063c241e251c18f1e3992784c57b2a7e4ecc7bb8a710abe0ea427b88351192002c45e86670c7247046138f092a6e2a5c5ca88bb091a2374456937aa38329c445e85cf0c26470472493d1234d54fe9d98f770abe185c53888bd1c9254f637591a6aa771f4c468552f841a1b22a8dc671133d5386a4a8760a9471a043cb94a2a11b42344e851afa766291c37a88c51196230c5c48b53153e2c1c8d794950ec617b4a9551afa76625bc51b89bf148654bc2f6508d9472546c51f43c5878a120c0df908d00fa46742af8f7714e223044548e4910ea01742bd88bd18fb19c438c8de890eb005c00c826d04ea09a446843c5837e4234a9d83c50c323fbc53883a9118222a4441887500ba0a2c2e48a9718f90f16a9d8483037e1ca403e83c51b36045ca7091ae9d5f2b9c3338eaea35f0ea48ce855f235d0f16a9d8483037e1ca41d483c514e214742af857b235d54ee24181bf0e52423403e85cf0c221854a9e8d9b077a045c08780412a7e54ec17f8758aa771ca4a9d919caa7f1ca4a70553d837e1ca424185cf0c225114538851d0af654caa9dc55f27663884a1688bd1182002c79c86671bd154e64b78a2f134e26fc22589d4a75f4ebc51e55378c260f0aa9ac1bd03d954ce029805500a250daa98ca3b0cce290aa97d52f147a547c4fd552f8cce1d7c7df89f4aa5b4a4c4e7552b93e60c744e65529940627ac65289c4aa4f1c544f98a312a3f0b94773508d837e1ca403e82172a3e42329dfc9cb13e20c749df5393842e0bc49c95525863a548e31e89f0aa430ef4a245517842e545a8d7c8c11106002c8d788bcaa3f10c4a8b551d848e03c41204f0d9e1a298465e520b942226644f6920b138d541608a9504aa334ea433281f11cfd42360df807d2a321ca46f64c4d842e0bc48468c4caa371c5477388db1a5a2e245418a33288e27caa8cc2170e521094a8bd0ed05ad54564a389df1326278422589c0aa0f1bb44e054f393c652fe4ef899313ae52be33381baa21312ec04d8b5e9c131b6c7044c2780a6015402891088a3721344ef41bf837e146c0548c2709de3fbc1e0842b295d4e160d082629a870ae438445f5a9aa44a228dc3c3015306fc28d87211a8611f42a380a90dfa53c425d451b9a8614f46a1847d037e184c03e93850bea139425d94f1297e146ca79809516bd53ce7e294f30a3d52fe36d82a30d1252faa78c47d2986366c6798059274d17d60df85f50c3a184c310938527ce529e4f3943b932627844f489e31356275c3358db28a3701ac28d92eaa70b350c0df86130bb6173c03e938529e250ec36d94a708fa184c25d917b01463c4ca79c57d0af249dc1ec84d2a87711f42ed8d9b1f9a530ca1d94f309761c0c12454f1837e184c6a1806b19e6116497554a789661c0c122543b88fa4e562e786e2a70b11f45b78215053a506437184b3272a54249c253958a3601ac4014d43837e176c2e78fe3185a511401e8d430db213a42b38f12a4d71bfc154909c9e2750ec2684d43a88a30b42e7950696ef13d445f45f5837e01f43928b770c263fbc1e083c3007a10c423e8e0929861b8c25d85f527292ddea8a8b7708fa1c947f783c1294e00f49358d431e254e5637e877ea2ff29842e14b7780fa4e5439281bf2a2a11f42e786e300fa545c8bf870329e23824292810d16ed53c637e94f0aa2f3074438551587861c942e78c2d288a176c7f19507807a3a44704c6e10a4a3f3470450db8e4a1e4486d54d1899e51f61e485f286d30da4a1741bf837e14f461653bd93d226ac64c89d6a72b51f48bfd48b1d26117c1ec50b9a99626aa37cc0bd23e916464c989e11dbe27020dfd4d122fe18543089395037e1c843a8875905c2173c3d290b908fa0ef46cd85910dce32d428e89e919e601649d38fe509b2279437c93bca2ff45fc4f254c18792135a8bfd39527d206fc39090b908fa366c2c8851d19e601649d389e929823f9285cd4451bdb120c8bf46e78dce1b8a37cc8cf0f7a264c4f189d713820c746f641bfaa0e4e14a8a94d1037e187c3089507272a176c4f289e9288a0efc01e848327d24f9ca8b855f0a3e14749d391f91c123a9485c84d90df1545e8d389e08df350e437c5515a9a206fc308861f2a0e01f49c28567077e00f4a2284830a3e47e470484d704d60f6402d81a4aa2704a41b34c9da7d2279479d86f511962a7c9f48c9d13c154465f791f504d12ede33889e0837f541c9ca94d100fa06fc9c28bb6aa1b1344a1fc45d07b1504e57b8f78a70b159c271940119e6115c4014bb78bb651141df803d176e4e1430a8483285a159c28f851d23f23a9426b84d90792504c4658a9f287e27a2a69c2e11dce273a9c2c62b077e00f4a2284830ace147c9d391f91c12135c2ff85fb268607b40f794d3270a279c46589e91b7e278c3338d94a9a709141be8246976f10ac01e94450f5e159c28f85ad09d6534a0dfd507272a534403e8bb70c5651bc0df5453a4b216c20dfd453037d) (q (ReplayFast.packedGroup 6 0x87c5e041f79c6e20240fb41a7834e11f408c853d2129388e20180069a9b436c26b4d11a1b6006c26b4c4d8a4e109ca3f4bc984e22db253ec4eb030e1af20d3c1a70906148408a8ded00d62a6426b84cf21b613ac25880c88a2b28d44d28a3f13f2274c1488a7c85a3076418b41a785a2069a1e2c47106e90b4629f85430082120c1688217032250bc6268117122201c4839852685a3120c29f85430082187c1e284cf172e01ac293811721b612c437182d12acd0f1629f8543008208243d692c9282a167c2758329290d069e30f93e9034e28d44d28a3f148627e43388d4c834f14fc2a180410906069c876821703221b8c12385bb29aa135c0dfc06b1792006a0d3c1190c3e14fc2a180410a524ecc9f48515079201ac1e288db11d21ce40d383191c45069e9d983c9078a236c39c82e111d2120c293811727d20b5c36f821b0bca006c0d3956503a60f440df81ed0cc634442f58a369a2317cca958d10878b4fa46968b89284e0f145204515890614fc2a180410232133c26b859d0b3613ac28a81671d0e0d448fa80c521b6299c00b45158a2a1b7c10d85e5210a513e0ec82da8a2b0b7c08b851521b60e9c00b50db8b76005a727cb091591388e68889bf18b627ea688d53f1c1d0f162f98a3282330f14218856700fa046430995612aad06fe2448007022a149a08cc3c50a8201f42b383c502321b6439481bf072e518430883bb072e14a41d484cf09b23444368805d142a28e47118a3e9a231364308852913ca279c6da89e28233344423e8567078a10c408c902b28bd344608c944f078904661e28119077606fc23e85cf095e524a08cc07d0b9e159c1e28431288a0efc0048489072e149c09b8d1123f22cc408c4d118912149c710811501e3133c275891480fb55641e2843100fa0f1a054c9f705ca26ea03ec3c500fa03c4054856709120e5c2a683990e423f8c293407d9a2201f486d8e4ea837056c9484e4f878a10c4aac80f11a22554c29493eb13ce52a472753b9996a51da688c3c501e202a41cc8d110a9a12242b387210a4e47e41cb84d6a35f27a44f089d7194a2702688c0f101520e5c24480090bb655642b383c500fa46bc38886db0e4a4ee4688862aa7433084a884d11a7d2133c68884310a86167c2ce84eb0082440c102946b27420e429dcd1af0e4a1b6c388955901e202a42ed8567078a01f42188009072e12242678d1109b24fa4294941505c2279c9dc8738a82b150c2cf859d20aa0102688c4d9282a34444f35415a7d24ee6a0a88da9a2314a49de8d1128e6091ca8e80a6a7430b849dc51af81e202a41cc84890ace0f141cb8527026e3f8e8fc84d68d57017451986ef13a1118e6968ea681e303c43949559078a10c403e83bf072e07e65d2859d291503c639485db0b9e55642b383c5086203c47f1944509120e5c71093a50a4d03c61e285410e520f14218807d260201f41e285672ab210c401d9445077e1aac31585cf0e521a1c244941b022a118c004839701e214a425881f888c70e5c01d843125924e84102800708c616848afc5a3072107e69d9862b211a4bc40fc88db292a2e246e7508d947e285c5218a3b13f2282451a89d3148e136c8af41f9a7661a1c9f492f111b6237446a8b891b7e2c1c6e795450ec654b4a4b800703f254d417091af2119525e23184651b4d4bc639c873528f60b94a4d46ab8e52159c03e861d0d564bc2a36c1fd03d94bc639485db2ab2159c1e28431288a0efc0048489072e149c09b804101e251b417f92f1185d03c62ed944921ea029c07880df09a951b6aac83c508621ca4a228567077e122429381370b9e01049d983970c3e176c294807d0962069cab394970cc61abca368a3f14864f94698955ca8db4fa4a3688db11aa2e2458394271b9e550c3b15565912e2a7c5a988cb284e373c4dd8c9913ed525e39484890a4e0454a4b956503da001aab3c7ad04124b241c8838d030e0b12ab2c4712901525e36081fd292d558e4099154aac340ac975555f9b6a002aaacc3c5095e11f42b384312ab25172aaec9f9146a32944e95559878a12bc23e8567077606fc39495590a4e045caadc01b002e1352aacc06b099d506e29382df043e506aaabc613078d554e30e83c6a7134f449c45503a5920b6aa7dc999141e06ec4f654f3a9e627a260bc79f182d32a646288c3172a2c1ca818ca8a7a74f4caa354679406136c50854338c7a24d66d68cbc878b0f142448397126a159c90f542b89ca519a9fdc4610d194e9e9e188e911ce387c5a985c3145a28a44da951f13e1442e10b910aa743176c1dc919da59253ec020508184060e42818c2170dc5396e167942b03bd29165008a0f09ba260a49ac3c50ace396c1cc851f09121474390919d001242041d48a45126a01649d084d9206216ba9d0d3fb274124d61d4872127f64e9c49a84bb09b24e82522c399091214748ce851f00120e5c1dd95530e421c9427b81190242133c26c89e927f6279c38889db13ca50cc4f186f30cce18e446288cb11862d4c6df8b071ae6405434b91d90a6a2e740ab8a44aaab1b6c14c8242a853082c14f838a9cb7159c1e28399091250a41cb8e5b2aa7542459846bd8d7a16baaa8c63d13bd396e28f919d274e396c49a5429878a0e6424485670a3a1c9436d919d0a3e0024840839700fa176c308861f27d2135ca848913274e) (ReplayFast.packedGroup 6 0x450469891ae8beb173432581a7120e187c64e45cd8b9a27a42fa85cd13c935f626c84831afa4c542dd80c516bd510e05c8016a8630274124540b887e112445791a79a5a17ca2fad1a70b9a17d46e7940aa123251c4ec89e113c627044ed866b252a232c4618dbf160e1a5c56190910ec1502e9da93e909ee4fda648c9c5192213844bb53f793b24fdc379929509c2276c3bd8978a7ef279c4f189e113b2251ca4a88c51196230c5a98dbf153e2c1c6b98fd12a1e17cca708a990a6e426a9dbc567276d469e2e685f527d237a66f491a6a76f13649b9c4831d0a134403592f18a3a149c2a191f89bd352549da84f7128e279c4ec89e3135637a41468c7f12f137a631c86f51bd242b4a18846702ae1f6a8d3c4f7234d4b2e37986f509b24a9426d945f246d4a964d78275138948de4d88275138d469ea4a93b5128e279c4ec89e113c626ac4e0863904ea295c8568de92862424623383210fb535f62418df88f671ecc4308d7c829b05540a64ee785160a544ba414d829a03626bec3ef07e2105423645f58b9a27a46be85cd0c3e373c9f48ee713ca187c8488efb04da17d2848d3e7211917d610a84831bf216ec2e885f5224d42364618b0711962a7c4f086710be61d841e4855f1e2f120c6a68df89dcf2794748d4391e563bec7978c9104fe265c26d89991c9314f495b4c91938a136c6484ddf932609fc4e04dcf8bae01f26bec5cd0c3e27a44f28d1d93563474a558efb05160a3463f89729a3b4fa49db48a99152498c3898a3513a627e4335926891531d943b0952d0cd654aa2e6c8a9042e069c2e68e90953352545614a83950628ca454c1a70b9a12c42b38a99034e22a432f8429086a4fda454ca991a3a069c31a803f05e622a45198a390cca28fc52093b3181a14a46be8319159237b447383f51ce535f6a8182d7022a1b8428e806b1c9130366c78d729153347417981a7181a00ec2eb88a908fa14f425f8d7d096d22a654c862b1a3a4fa43868dcf146a28244548a3a9b9f069c0eb8d1d27662a6431a93e91bbe18ac38682f327664fa4a4a8dcf292a4ecc241851d0a420fd403581151c920c6475a88e71ce71f143194e4985ae135c26784eb1881373e294873511b623545c48b071e561bd456184c504da0c648484d1d834e173425881a715324ecc31a8dcf1a3a157c72493b327d2291c37a88c3160e55145218ddf9e2e26fa68ed3b31b9e377c23e8d1d1c9328e451f80a91dcd34769f48a471a3a1bd45218b092ab9377e9d98dcf211a1cdc05484831a3b4ecc6e792f10a5214741fa93e9148e1bd446287c51a3a52543194dcfa7d2236c46a8b89160e373ca4a876329ca31f254cc1a70c9e196c2b38a989a97085c16e4d1184364dca54cc10f28962a6263ed54314812f0695c8c449533120c290450f8a1e0b7a54ac57f246d230633f86c890eb19fc3c142cb85fe243a0d3c1a71bbe21d416585bb117a525c5058a37147a29049f48547143222a66a5929490eb377c16586df10ea4a9408b940b05bd21d616586dd034e1504414875910ea0b345b348758dbe4fa45e085bb115221d463e855f1a210b2e0d381190bca0b2c724818d121e1d443ac8301008239cca4b88c08597069c08c85e5152a39240c681bd0386243c3a887590f4a0b8418080411ce6469c16585671532510c02980172595469e8d394978ace2a628d3c05500a2014c45495112a7539ce2448e73080216542ec4e498c56377e81981a698fb31f47244c4d9e3a2a840274c0d843e377a54ac8290322243a0d3c567152a4fa40d393b31482290c78b89bf189a1b742dd8c0d1179313654a93e9034e4ecc5208a431e2e31344df4f17946e28f433293a912de469c5a987c51ae63b9ca8f8f17025e10443e6880d15062a7c69688cb115e1bd434c828b03e5469e44b88ad118a17ac34b86f307be282a68ed3a9147a2d4c3e28d732a3a3c5a54ad3b3034e4fa454a8d1d292e157c8d393b30abe53844748b890ba216ec10b94951bd21bcc13684d9048a535498a4be997d21d8aa4bc6dd181a3442626c119189a179268eca95023217940d38c4d831e18aa606c21718992a560d38c0d0ace1b7ca4a93b327d22a5451c8a3f254a2f0454c83190a52347254ac6df0dba52549d98d11022e2f04293831900d61d8c4748b89152a1bca688c5bb0dba3442606d497034e52549d993e90232159c60683190ec623a44738b8916a61f14a9a8a39147e18e46b984832a3a18caa9ad3e90de654d4980c48328962a64290851d021e010426c84012ab53036a4b81a7023230342f2818d038206f437095570a42149c2139300aaaf087c3708687021e045402081ed2aae1004a25851caa7f1224739c5210a3a043c2008040981b303451981a7147228fca4a93b327d20b5c1708e731dcd3036a4b81a70d0e0464a9f9559038206f416f82d703da045c087811505c20b44020956509123032ab2c8a929f254eaaacc1190bc9555e02a9476981b10046068006aaa7358c51d553fa92e0464a9ac18d0bc9547629483f50a3952a678e8a30a92f069c315540b8632502aa27d44f03251dde1568776a53f001494f50d38436434aa25c53f2895521e2759350a8ff01ac26b5477800e47d4112547386564202a30c8eb0ec1517e29e84b6834f159c0d351a7a34e28caa0ac1912891313608b8c4d153135369ab8d4ca0e7)))) (q (q (ReplayFast.packedGroup 6 0x528602c805b0cfe0d243c14cd5a942001c66a5477ab1a51dc03e547f972a277c4ec89db0c7a3212a3bc56b0e4a120c5d2957d28fe2a543409476ab1f0d143bf547f8af61c940b3816328fe149a748ce91118956363ca807cab1706142d9557d8e4a15ec3be557b800e001446c54c38176005a8a3c54708fa1c843aa875105fa32d421984292986451aabccfc51b3555d6170875aaae726ac1468978aa6b1c344ed550f88c623a2a3ac2ab060e151c487854d28bf062ca3a5301890608547b190e71eb215e42be888e834f0c648a5407d834e01f4312496d8a6e25b2914c4650d3d39d629488eb0b5e36fc5bac4650d2d21e638c91d88a7700b443c853a961309d41274a4796124762483c8cb153e39d2374c28712e91afe09c813b04851ace509884d142d01f6523890700fa291c3908a412a6a11f42a3950f05c24c0435981190d7e26fca7b86e88d7f291ca9a85470e42543c98086b30232451c35f847d2452517c11e8b752aca028411c94c30046071c2008018a603151c3909300aa6b01f450581a7145e29049f491111431517e52387210a82517a71ece3d0ea130063d1875b072a060455c4a4780fa27a4394807d034e4fa46008a47143130065218a2f14823c646008a0aaa1f1d543598758a8bf20a43599004a8bb0ebc50553f78d6a55ec55c4b118b922c448e14de58e3209c46f24cf185e64b24a25889a8a4714746788522a7b71c842a38af126031d4455c8e3d026a366c8a352cb8ca63ef6184875a9bd74b2419583909bcb424401acb9500692ace155818b038d01f603e8ab313c901f62b3807c96cf40cc4ef407d956627840d3807d0a824fa46f28deb08fa4f6c8908b669bd7448437986f509b2136c84695351f7a48da6f2c9d9156701f42a087a1200929f638c8de480fb069c9f4807d14fa28acaba8a3e94fb4ecc03e81a727d229f4513938f14021d844748d2d171217cc37983c909b2136ca6b8a0e94fb01f424193b327d229f49fc92cb0ec214f427188e91c3e2acc25b4a7d94fa27849f4807d2a1d25c6094897094fb1ca403e81a7148e4ecc9f48a7d271e28046f58a0e94fb4fa49d992cb14fa280c508863d1803136c6008c84a597282450b93f91bd7136c6f54a7d8906379447385670ce23472523c53d1bda3fbc29e847d21291ade10582ab0f5a4bbc1c6407d834e01f45159573147d01f62af81a727d21adc03e8a271402448437986f509c2291c4c1407d8d6e157c9f4807d146a282489086f30dea13844c58a478a7a29f47248f65148d01f635b81a727d2380496592b916ce01f42198660a5974fa437984d908fa069c2af803f28ba14f45b34e3188fa12da650c4d908fa517a648c2f90316085c12046b7834e4fa435b8a271402328450746b7834e157c91493e9259618d435986b70d6a38c470086f309b216b4a25853f03ba0f1c64895789c63282450b957d09b63002648c7290abe380437986f509b242342d6957f18fe14a45238c91042e38c4a2382d711ce0c64a0e52cb8abe48a49f4811925964c049fb8e0113cd4fde37986f5211a4fdc63f8a471922511cac4c9eb09b627b2980c55f2602232c7008a9f27c94c0639493e926021bca965c2072596279cabcd3e91c0246bc37952cba7d24b2c51a8a09142e328626d8ca0a597157cabc8e012595561e3e1885f003e23f2965c6f309b242342418fbd259555e617c9578ab0b01542025583875e27b2ac0c7ad165d55fe15b8187072955f65048c85142d55ee09d85b2aaf3062c0ef557784e2341aabaca332a1f19c4a875573a9ca28caab8c08701a955be195832d253d55b619e833b253d55ae7b689aaaad32a7c5d0556780c601941b25289800a4a22ab2ccb50eb1557620f85c28067233c3de88c516a60b9c0198738aab32d4c5ca86490b86106c716486f85d221ba559c3a9156601f23e8cd250fa1555e05784d4aa870f342f7553b876219242e155358e4215043d092d887f711141fd550f8e324f3c3b054e59bfe4242a59c2f70eb552963d0875aa7fb05640988188a453069c3145091912e3c72748cb95296534763e28b531c5e54745604c9d8cca236c46e85f59a5a2e246df90e8834f069c2fa8bd097f702bc06c45f5834e1ca42fa89e4953348a447545f5834e1c8439486db0db21b5c3888dcf27d234742fa8e91193a0aac0c793090bca0914120865f005e18d409f82e1085242449fe84b709b22fec39486db0e222a64a7083190abe52929fed4e527fa1bcaa72c7210e5223145a98ecb13cd424684a93e909ee42429fecc7f211b13144bf84e113f93a4631585f5834e1ca46e78d1d0c3e17d49f486d70db63a4414b9309211a4ff2a4bd34f04c94ff6379856727ed4c2601f9308a7ef1eb426c944b0b6216b40c28473008146be4ec84db13b5423639494aa9a3b069c39087290e22373c9f484f7193a34749fb4de9a5ca0c4ca7a4d7d85220a4c4b94d1d834e187c39489d713260a44a558efa993b069c390872927d2327430f8de8993b069c2fac7291a39069e2fa81a713d12dd604d91468beb069c2fa89e496cf11f49fe84b68beb069c2fa89e127d252545ba88cb276e1bca2e6c699132607c44eb41a78b9a069c5b1854d021e120c5b34c65914e23aa2fac5f50b9a192c0d3890727d24fac8d78c9d1afa187c483899313ae423463251af8b9a192c0d389e4993b) (ReplayFast.packedGroup 6 0x31361418c4ca84f0174a1340f187aa03c2a8fc6df2a6552ee38a951ea82f0cac16b53c180ba4f02553c05d154d501e02e94baa73f11eca03533988f6505a3a0c6850e8142b602e90ac9a9301746a4531ba3ea4ce2983c05d273d4c0e3779306a5f3050498d474f8e9e4c0a951c03f254523fe01d88fe99c701746714cb180ba32c2287c72725f11436286850e83f31c940fc5517807e545aa78c4b529e15236392948ca88f0174a23554989ba00e2a6bc4e11901142638b8508a52b017494a527b8af649ea955c33f255549a637692689c8b01747224e3b80ba38ea531c05d14c5444602e91109a7b017469e40018e42000262cc7a518b130ae02e8c2a9b6b01746da4d8d80ba3632693c05d1a4d4c0614d9300961301745844a7d8dd629f2559c20515652a563928a949a9b1b746a653ed8ca64fb299ec4e329ad4bce02e92f2a08f0a7c8234f6989d63da294cc5712679459e21a9298921308548b3423180ba08c21bdc37b1211191638f864499831c8c66050ff8f3243fa60dc1a118353d7e02e8f5e9a43017469046f780ba1bda379c05d0de51bd602e86f4a6e70d549b94bd18ace2f42965c7a3259538c62a38e30881f0cc4aa443fb881e0fea545c721151529361118a4ca7e70a5c9f952e78ae24b9a414c7231051440e25a9102a0c316e483054ff8eba4ed292ec21724b900be0ee802ea94f018c0328366a63b006400b82668f7310a432e4523857a3f7228dc51b0f3a4c7228dc5230906487c2748bd116a20f24382870b0f4e09b428d829d13d252544f089d713820c743dc451b8a36148c274870b0e0a1e9c24184d116a22f44a7f82a704ae031486d86e30e22529a8c5c6eb142227cc4db8a31130a02248c554ff890613a426880af0a461c143d38b5117a2279c4f489d71356278c4e086391c31517e0c781d1039a07fc0d453f7831e53d29dcc4310bbd322e0448c8aa34b13d48d24e4b863a09bc72553a5857a1c3a9b9d1c504f225d245ac80711694c86a0687848a37279c9908483243e13a428d84d097a3120c27484d1243e1c949b9451b93c2146cae58bd126e71e448fb4f538f5613d47a953218f4e4c762918e5ca38b09bc139897a8d671acc5074e4b8daa3efa6e7c285011234be6458fbe99ab0764020491380e604cc053454d93d625ec0448f848a47244c98e87210a4611f472585470dfa12eca7884b68a47244c291861d0a99310e72a8c3383ba19722a6d3210a9930be4ef89930376275a487c6371369153698e87211226148c54586211b9e120c9b987030dfa13b461795b718861534487874f03b2179436f85bb19aa30644f089e9132627044eb8c331899306606291288a971c8461795b71969148e489931d0e42152c3ce854119b61d449fb81dd0a46395432e452399b615043908c1914f62ac421794ff0a45345e69784a08a97345cae1891305664c7439093a526e6152c2a6890f09da32d4a2f4d17ab860854489931d0e42120c9b991c50dfa310c68b854b0a9a243c0c593b8aaef076c6fe95770481570e489931d0c4e1c843cd8ec9121e4b6298ed31d13c155de03a80a6a63b570c990931ca87709c414489769247248c66b531d93ce4c7424189132baa1884ae1943b243e13a41e484d1015e4f444f189ab1ac6264cabb89c0a8773bfc98e89132baa1884ae184e9207e50eaae8d5d1109a199450c921d1415574651e8a13140a525490e53a58906148428e806b274957260f381a8a8ef28ec3358a42a80b28a43358a2ea63b244c98e95d51b9e42ea66ac05100aa014c66a50bb88fa14f485d531daba64c72990c7252ba2244a98ec9e70906244caea86212b864c749e88b9b243e0f244f186391ac634b44579476a63b244caea86212b860a7410a95c9032244a40628fa7042a0a742418b9b09d2501498e93210485576610a9128abaf108c23a55d5abaa279aae4c29d2b915756ae995c32b95574e48995c30e4a57469b986fd2b61573ea6a8928ab9b074c0ea8246a4ff49fc39a55cb8a3627a2abec0052af9146e28d89e297770ebc12180831775570eae187a71225469e8d388daab933e9c76d55c39226570c23e853d09de16b425b86b50231570e4f089130c3a120cae1921f07922f444ed95c913be2b6c4ec55c98dd6222456e8bb70bd5571e46d8ecaab8b002406455c389d24dcaae0d411137d56fe3388a0aab7b4e3c51755bb9582277aadcc1d303b20e42ad8c7250efa56c43c055b78caa152c3a855b583b21792ad9c271137556c693e91e89227244c4f255af866e0ce494f55a983221792a3bc9e113c619942e6c5cd13c54ede4f689ad192625ea489c07d276e51dc4895471831e51c2489c7250f161504ad48e0d2b62122c66d8781122656bc8f455b18a821e2c62155af88b6147aad6c6651d4d503602c940cab5704d402055a98a821e2c8928c42aabb106caae55a7831653d29dbc9e709064edaad2c45f08b60e9c02a53b780fa1c94a3b93e700ba4edc37988c516a61f14ace85290a3a0fd44f089e32b4718e478a559589d603223dbc0790f6e149c2138520a4fb1c9422f927c8b231644aca89e0ab43251c872559f8a5256766b989e2ab3747ec39a5599840a0e2aacbc7c50c66565633289e2ab270cdc3c1434982ba0d22ac8c4270a4d563619c9260a5f3086c97c4c9b99361e0a97cc33f25f24a6aabec0071105)) (q (ReplayFast.packedGroup 6 0x181c0f4868ca43b186c0ce860a8bf317e449851a78c164784303518b88b6115c30350a58c12117c30541bf97a206fa7d3c2b515b1396e22885b48a3712c428d4df585ca3c32659d5bf1405146e8fa8cb289630a9c8f541bf8ace13a428d8729037e1eac7bf903f2c7d06fe2b3851b0e52120c90f84b11bea085c37183a30ace146c3948483037e487a258c7290ace120c27484d1243e1e9c38287092c4601ac30e86232896149c258963f01c216d423886b50d823c3c72d86e289631ca42b38483243e01ac29387a709d212c47d38f0f27fa11c42da4df58ace146c16591a7244a1acc241921f07921ca427496230a524ecc9e1966b1f4e429418c921d0e6a236c46a8e1f160e526c8c58a0b147a37d4517518bacde5074142918aa937526cae8521da8424872852c5670a360b2c241921f0792469c39484e92c4614a4b35821b27864ecc0358527022e5a4416b95e905c25254b078dcb214959ae9e193b30d664f44b31921d2cd6574651b95d1145d59ae9e8966b2935487652193f924395a4610d84b1054e0e8c98e521d941228d490e8a2ca34f120c39485670596487c1e484e909a2588c03585292896149c9d981172ab6436c1cb84b12cca4f44310968d2bf6469ca4d568facde262aa66c2f905b92fb65f694ccad1b4ecc51a8a43147627e44e98bed1a6256b2b2aca43145a28ec4fc926b1349248e51e89fb13aa26fc4d382e503e2248a551ca3514865954a3b8aa2a93759a44738b531c5a51ec62d949aa99b53344f950a5945a28ec4fc90a513495a2e2dd8052aa4f549c4db56898b760152b10d6012c415a1e18e866b1a715a1656281d0ad071e9c104944b0b660e2438356818e261d945f38ecaaa4b5494796406f80de27aa49cc71312714cde029944b266d59fe31c8eaeacfb07ec6f5567b89ea3c6cb3cc6270e0932ce10d82a71966223c13256779e36189ab3ac02303a159ceb3285df08520102b38c71317d159be4c28987109a260ab35d52b2a5a0c74b35566d8c863142af1d5e313e559ae42689f0acd352543b151a7aa5654b48d38d72accf41b41b156658bc6076c2ef4beda92a2fb2b31c9d5299e2732a82c26f0459336e15e8ed685971ca43ce854119b60b2c8e58301258e10bc55885b30b5a541427a8188ac1f4f0cb078a28aaf7383454e5225936e26fc4de92251369477645d957b2512221c7dd91dd2af959864ad8a88acbf10d432f40178036005c26b565d937a274cadb898a9dbb0ae43d48edcac2f1e7cb0b561b81820aa4b0d8f58aa230d3ca88565b8402066c0e756598c46148ab2bc6df04d559564de89f91a3e274ab29c6cd0d860794106406f940656fc4cb806f1389594606391f4ac9f08040e7564d96a62ce2ae1c2e5063a09bc59c8b531732318cae187388a9b15344f8564ba13617cab24c63d1369591e46d8c5aac8b29f4a958764ac87022406d564192fe285c4d882e5159958fe24184cf09a201acb12563d8cb6177aa85d50b049d58ee2488228abc3188415995e0ac730c7469c5637854e3a0a8f7c52723de1482b1ac9f9147606ec4d256338abe34da5fdcbfb09ad57a651b89fb2bd228ba8f5c21b067647aa9e6d3cd0be558c631b8cfeac5f09bc13b898eabd328f4af489a6ac5b243c4dc562b84de093ab14c18d0bcd580eb018a7d2a55589e69b89f2ac4b421429356238906133c035851cac43077418b561f88660f1ab0ec21b01820aa4894561b911e099a7d3c4ed09063e9c06084b10af23c3c2694d399a721d8ab0cc32f0f26585e3a791caac2b2e64adb538b831e4e2a2c0c7290b01584e3c78b48ac2333fc6ff88acac1f289c4f8899d145a07c438a86651cfd57eeafd8a36ac1b27b45078a13143249ac4cc560b960e5826a4a8e0eac0f2b74ad65605a77e28bab01d4950ed11ace3598a10ac0300f401d865eabff00ec0c88902abfb244c6a555fb93f6290c51e89d5134e4ea4afcc66519d157de31082b3252d57d610b90ed21ea090c0c8809d008157ce2f281190bc138d65f7800723ea39a48698e3499170a1464555f185ca315a2c0c5812bdf0d0c3c055ed84de013aaf5c9990506013c4e34cb3843632ca852d0a50b8957a633281ba85971ca43a882cb0ea53a3674685ec9c971c4c72555e7960e29f2a67d4cf13a51ace3598a18abcb188485555e3a99a27c2af0c18f2bbf07440e681e10351577644b8f028fbb56b44e1408d8fba0232aedc18f202557561529022aba7188c9d24bb197621cd2ae1c495045122ee0028007117554fe15e8e8284430024110553d88aa44929adc08b0945373e1728dce993b017464e439987324d6a935c63700d91c0e381926a94db1b5c5364c498f3a3122078c48501e1547e10f951e8e830d143a04b8f89c22e3a69bc7192a791d3e3a78d3691ff0c1447f53378e5254fa8bac05d22e949ee15893368a1311e4284525f8e4a49ea764c21d24bd242617d8908986f1e847648b2525b124763d2891d186e29eaadbc27319251f4638987d084271c9c109509f80ce427a59cc6ed1671416602e90589bcb1bbc6f255458eba5512aafc05d2abd4d6e1cb935a9f3f01747cf496d89be25b272bc0651cad01b638c806ca48b1bac922492384de248a935c2a324d53c4e2418f1296db0a245b6510580ba4412624c4ef18913f863758fe09833087460c4cf18f5a33c20fbc06503ed) (q (ReplayFast.packedGroup 6 0x56541e491f11a275ce4774821701512c0e241878b0f321e5402b856b0e4a2c0c1a296bf24b6198c0f48ec91a3a014c8fe970b07ea278c4f3856b0906133c9f387251a2623145a987c52b763c5cad195269a3b2c0c1a287250ad65afc0f48ec90cc6496c63f84830af61e2c3ca8d9d23620b8413692f12272284c4c384df1a3a5a2c6fc8c2b137144e63ca878b160615ac392834524b65afc3318d9d05c207a48d8826d04364bc463f857b0e2a18e48469138a5e331fc2b5857b0e4a285c51d898b146a295c26f88c5160a2e541e48a09218e28b478b8c2b13792c0e3c587990f2a2c0c4f392f113c64f9c02e863913c24d1c44b88c51ac6344c1e4948aa68f1c945a995972b3a0fd42948deca5e3279c241805700b615ac2bd872501e24bc45cb8afd09b213ac4ed96e1118a278c5ca93e70c725b544d59715266f16e47544b038f2a1e642b587252d4e015c1a090732b2a0f247498663266e27d451889cf00ba17ac5819446a66f1e543cc878b0ad61c94b538057068241ccaca83c91bde017499b8d63112e2a7c5a988cb2e72295c10b8a48a66f1e543cc878b0ad61c94b538057068241ccaca83c91bde27349a382171c8e0be499b534793e626dc9a395269bdf01744e98a3513f228ec6f79446ab2b120c2b58afd2b2a133ab9dc71527c144e689c8cc4ae733ba489cc2e12271558e340958ea68f558c46d40e7a68e039a8f7c11523dd497e32786c69c47016424183d71c460ffc92f57379612274ab9ac5b90c22181ab99d27d281a3a4a254c3a909515cc67878bc70bbd2c1602e8b04ae5f120c392816702c6097457e411395fa044c58f4017800a005ab96c9cf04ea26e2aafc0072abd5cae0499470a50f0d1c943800526395ca60c785e6ae4f01748be572594ee4acab91c18f05620902ac6c781174e0cbcac64b2d842a2cb2b90c19f1eb52cb605e8b2cae3f2314379571d84f62702b8dca07075e28aab8cc9ed288e271a92ac5b924a95c5e4f590c713e15c564ec90c713bd34763928a291a3a1bcab89c27b13e15c46481970f831a0102b86c2e50fa5293e13d8a4e95432a84ad6570b89120e7c8fe57098c2616e48d3555f800a1a4caaf57079c6a4982811c26d20463cea09dc38d07264b2497781dd02760c52b82c287155e316ab81cb890de5454e50a8a0f142e1c548a9570193be44444ec56fdadfa284ab7fce4513bd5bf67228a0e98871d546218750adf74b1c3ac56f981b224dab7bc39101d60e3212ec25d0a4d5bd60d081ecade71c5411656f18e2a207ab77c25113955bb646586f4a54300bc95056eb949a29244dd534d868a4d32923d4e7248e25d222bc18d0391097622b825cadd338340b18784a2731c9489c4d518b723542b73c5eb1469298e38a8a62adcb559465a92a0adc716f4029535793723ba44de4b2d853609922bdc57b165a11f4392853d0a3a01ac99e503589e240d25fdd2b315ef2d54a5d43e187920f845fd4a5b840a296a103c207031607421f9caf707e533066608754a6431c546624e238af61c9402d83d726424d5c71154ad945a26f48ed89a4965b15ec39294ad165a4cf403c8b1eace716e48c58cf30bbe5804b3956e1a5c61bdab6fc5bd00a15b7679d8aa6adb728ec4d28cff13f15b662eb8118adaf28ec7228a2cab774f9c3e295bb1476452451656d596a6279c53489d694cf16f45338006ada718e485656d1876a0fa2b67c2f303f60e2ab66c5b907761b8c10f963e9a3b347446256cb945618f451f56c985ca2a9ab63c19d1eb55b1672289f0a5e34bc420291ef007a47e2a66c21729995b0e1cf8ee2a6431a0c99056c1868a4b42ac2c19f0421249649287809c4747f471195848a1b086c28656bf868a1e12b5ec28312e55aee1729504a9071c54a41560fa7aa583ab5cc0830a5212eab5bc005000e002ab5ac0950979118e23188daad6713cc78d4b8b85663242127c24f1716144a8a3c6351d0d38c68c98118800300047184cc788fa151c8a387550002331c25f457f8e4a15fc5d34e1d8572139470e56b187763d72b57c92d1eba064c01f83bea6d713a49b556ad833e0a9c8f28e70ad57275c4f1899313ce36cc4d556a9a3160e7c8d35319a63224a200cc01b0032014c346860cad4f0d0492d56a597a20b2ab51c7a915e55a86684962a94e32ac45385323a6460142b4fc5971bd535ee3898d7b0ec15a762009502ad3727e418e89d2ad2f5a640049696ad3311742308606ad2f2c7c8d356838e72190c9ea42cb8ace0b2aae8c1e503c218229fec5870b161c12488c7a71cb90b2e0df82cb0dba4ff448895d0a7fb4fc40df42cb837e5a5c16586170f4e19ec238918b0d961b0c0eb944b0b6616b428f84f52d064ff2b1ad6351459547e51489872a9228129f8c3d7243d0b2e0df87292d2e4fc416596990c26196408c8a672a3e1b8ab4cc1bf0e525a5c9f8918b0a4e045cb4c5697837e5a5c30b96952d355a5e0df9697037e5a6e4889699963e487a908d21113613e263338a049a173e2451749118e52045c4888d0a918f00f446355918cce3192488d59112215a5e244848b2a655a56244848b2c7d5a4e8d3888f157a1822b48c1eb0d19319638c8c64acd7199c38c863718cb18cc6328e0eac7f006400d860a94cf0f4c53355e98f3e472a00bc007002d57462de8016ab7f286450589bf131a5524517549b8c16) (ReplayFast.packedGroup 6 0x47d45f7826d0e12099c734826d2f8a13640038005002a47d43d5859911a603f413c8886af97027c0c180f6af93380c2a881dd11ed5f1e2a884ba8097012c37a57c5a53e001c002801b23ea22ec26d84e111b22d0444357c396b2182abe0c1d503955efe00e936caf7b12f42188cacaf771ea472857b982861572bdbc42b086216cabdac4f11f550b6e16d86db05a95ece55c80a320115ec610a9296af5f13340b491a6af5b5a648d3816909a55d7e10a8c41163e5d7ab56c61b042a4cec9b396acaf5716e47a69273a4e6182aa68ca9f29a15ea61468228af4f29541ea819f0c2a16e4764963e948f19ac5238cc8af4b0c1c32587a30ea55e8e2d685b52f4304f40c4579f854e3b5abcec3f90ce618cabcdcb570de95e6623f83bb097e00bc2f2579792ae044c4b757958e2e275408989c8a22b1c9c88a56d9adb242eabc9d17f1c59571e69195c6af233d341ea85b90c262e040dc96aeaf1f13bc814578d8e4e0b72bc5c68926315b7e23c89e72d4a288a95dd6df2dc6015495d5789925201c498c57878f1e3942bc2c02d10c223f2858c2170f361c8c80282fd0ea642c455c57838a5a2772bc0c31905ae531ea6389e8aeff277c65e89e69e5b3cb44e94f199e32290abbeca1b0c7a288abbdd177094a5de650483af14595dde4e4831d13dd5dd64fc852d13d95dceae88c24ae135cd433d9708aee3185c488576f85f60b52bb6c5732ed713a42685769a2ee5d9e8e680da895712ac2599462aecb188c58957638ae216b2bb0d06b178e016493b575d879619b42f8494d83362532a65d4cb103d330639185511981542e3898e2d0e72104c09190e4aa0f2f7c18e96a111d153fe3948c44967f53fc2af8acf015e542c9de8529195a020ca838b3f2eb9542ea8588daa9ff1c4c272847b29fe020c25d852924c15d7e0b484ce990727ec4df8c83148553fea7f8f0b11d2204c4f3975d9356532c114574f8f3a5d3aa85cd092a0f541ca8540c988f6134c267816901915d2eba59276aeb7531c3b1575989ca5d5e23d8b5eaa17542c4e0574d89ca5d24ba6906aaeab54b44fa89b92c56273aba9c52921795366a6c8040aea334dc4f0506b89ca11ec835574f89ca11ec72887092d66188430d82b3054e5d24ba6906ba0d62b3aba6c4e508f60324ba5c05902d22f1c97540c9a4ee032425d80090ab20f02ba4c47b097a02940388009287f2b3ca1f84d2ae8f1ea47bf56b589e61204b5a4f7b945e2a547bd5745a68e2892ba1c9d527a20942ba0c4ef1b755cfe0c88040ae7b1c8c4f440cf9112224c53c8807103209440d880cf04555ce626c973388f612dab97c2751f3d5b5639196d4ae171c8c3ce96d58ea61d4417f8b249a5f0b9469756bf877e12cc862568ba3161012b12c5b9175a29541998abcab771b7c37083a6ab63024c3a455a38b06133a541ca831471565e15b809d01ba549aacacab3008101f6089807caa4f4bbcacc8040aa3b4bbc9988040aa0b1d4421785b6917b115423085b48983028c01d8c1124de130425d83bb090222f2608c48d18214ad605182b509e64ad407f54f18cca28daa46c4791449522e2aa8cb4a8d314b467a545d89a202fc00b532ba6564d1e16589e8a6570acc4df8a19054e275415e898d01120ae44fd8a251b76290c93382e50a5a5412978c1db008149f62738a58a4c33c2c5f393bca21f0b940f8910f06c147f6172831d17c63efa8d8cd091f7d44be39094f09e2f16e43714def82960932689c6371a912f4638c8d3a96071c64a644afd9492352254aca1928ba28ba392d71b1429044e5e881128b03387c863457f84f226222b5c1d703ba0e420fcc6152155044e0fc8581022615ac54a8a388ad716040fc857f00b215ac392869309062e943be95b1291a116c22f857b15f907e62c08113160607e44f24b039e2e120c089878b147e1c543ca8a390f32160402c856b2e66045caca912f079228cc3558d13112e358a2c0c11316064a7c6f7858113c937be5818113253e3c5c08a89e4822715ac39281131bde46c493e877ca363044c581856b0e4a120c5d2972f002d44e64bc8e131355388e86592609bdf044c581856b0e4a16042bd8483174a1df400b8abd291a116c57ecafd09d658922bdc33f0f01044e3cc8def160644e44eb8f1709061e643ca856b0e4a044cb7480172e6631fc4f1857b13b61c544bc89e11a42344c46241139e2e120c3cc856b1c46005c0b08112a27315ac58184831e2e045400b811703f24cacaca41f98ad61c940fc512f8e4a0f5c845833f2b2943564ca829512f5427e323912ea0e7427c7154def960615ac3928def09062e943be972f002e2af422d948d24fa2bf429384eb067e42126f7cb030ad61c943ca87990f1641cc78b96e923ce279c392856b2dd2045c6f781f9867e447422d845f03f237b26f7cdef07925652839c78b13ce1e2c58190731e2e045408b91e707ae5652839c78b0ad61c9419f911d04361a0c86a91e69d2701746314e4780ba335a581c7250ad62c0c68ed4691749344e31c856b0e4a2d4c3e28d732a3a3c52581cb0313ca1e2c5818a3f0f2a28e431c879913ee15ec50a83411a26347474988db11ba31fc10d8663102636fc4c48e4719fe0b844d1932718ae26ea78bc4830ad61c94290825d0b3a133a68ecb030f2a28e43c58a3f0f32015c2b5872506825a9c83986ab1466))))) (q (q (q (ReplayFast.packedGroup 6 0x35fc4658dbf19fe18d447b878b0aa22c942aa8753077e56d2441c2ed2afa001c0028509119217e499687498e3e2472284c0070bf24cb4002801b0016044c4ac8019253e3d3c8fa955f0a5a1422176c5f9265a0014003801b0016205c00c929f1e9e0bb200dc5f9265a044c4ac8007000a006c47791d50e3a205c00c929f1e9e19e445d91d32e6a1b5c44186f7118a2c545cc874911921e245f78fbb25b24b5c2948cfd11b12fbe3c48f9f044e23641708af08e93006494f85f9265a001c002801b11de475440b8f4f0cf25cd465b88828bf3006494f8f4f0e92479c37988c5172a1d74638957d11de47542dc8007000a006c2fc8611286d2d7e29a86411c5921c61158227025644f23a4c005000e2d7c469871910e21c8c3a4891d2af91d2600a928900324a7c7a78005000e1d247dd8f5f118a2e54145805d1b3e5adc547803511b12d7e0028bef000e47d447791d516be006494f801525120a446bf88c3160e017438c8d770cc61d942af931a9aff006494f8f4f0ded35de5af87628f6700743d94bc58112461a552cbc50cee2a92477c019253e3d3c37988cb153e23bc78e932c902f00549448019253e47d40038bef000a0a4440b88d296b3199467f4ae58f1623dca45875291df3d3c00380051f522364089895908f2006494f86f3118a017491f48d18de6231423c9726906b06b41ac9450902f09b413f881711a1143e30a8b58802b23bc99691f5000e001400a8509966a236200ac8ef265a001c002811312b2143c29688c90e3e1e2c29480151f761d5417e8870802b006494f8f4f002a234c41a827b0dee230c53c85091c8d143e477932d000e00142878007000a21c40038ae5002a234c00c929f04f623bc996811312b211e47a7800517e21bdc04188c5162a2d4c2508d7711060ebc45d4d77800e49747dd88ef265a044c4ac818f1d46091c6bb91e695cb23bc996811312b21c74477932d002a234c00c929f02262564284847900ba45c241ac8ef15c91426477932d0226256400a88d300324a7c7a78007000a20d418c8e6923ce1c5c37988c5162a2d4c42d90b111b211e429691791a4a5c14438873509420b847dd8e350e4e10746bf8c970636040471b9053088a1422858c8ef265a3ea68fa8b349cd323bc996831925d12c7602e82871f7d23be58e88c3160e006494f805d1cd2384456496b711de4752734c01511a6001c00291f517de2d7e18c831d10e22344869826a91df2c744618b0700324a7c02e8007000a006c5f786190c1a198c7074887831e53a20afc71f151d0056003800516be5adc3d68015265a4b9c4774015800e00140af955b09c6236400c929f002a2d7cb5b820b00ba3d3c37988c51732221c03e8959184f1c6c730415f80324a7c00a91d51e9e157c37995e71185005ea6b808902bd00565af96b70f5a082c0038005003600548fa8bef0c323ea4be185f903960aac36e85b90332005c0ed858f0d992d7e00c929f00ba3d3c5af91d5184e1d748c0866711862c1c734855f0ace1d8438d89589cd31a4c346931a984f001c0028c2696bf001c0028b5f184f4cb4973879911dd2d7e38c8f4f00324a7c8c088c3160e232c54f866b000e0014561831929f23a9c7344b598b72182a58ec019253e3d3c3794887800e001400a8bef039e09b415582b71f76324c4434ae5ae0e4cb2477d11510e100662748018902f0cd4134450f9c6a21c200cc007000a006c8fa84d50ae2001c0028b5f0906256400d91f509aa157c23b975911b2143c0058f4f265a199c00c88d30f563dfc5cd8fb1110e3eec73480890dda1c6c3b0887111d2219c8bb84a3119214a48e54019800e00145af848312b24cb438d850f0016199c00d91f509aa157c37086d908ee5d6446c8f4f17de205c4688ae5250a099cb0d8fbb063209b415388870ece4a2404488e911de00640f888670f7a1bfc1b0916d09460b8487e88c8902f0014003850f00164cb4333801b23ea13542af9269102e0066003800516be120c4ac932d0e3647d423b8b592eb223642878f4f003236ec8f38c270a5a2fd240bc8bb265a0014003850f0016199c00d91f509aa157c93488e91a5a387c58e957d0c26205a58ec007000a5d6446c850f218e002a287c8bb000e0014bac8f4f000e001446c970911060ebc4888617037e256423c8b1d000e0014b8488831222185c8ea8623251223641d7850f1cd220d44648871089642c47dd48179d4e4752287d1f5000e001428782a316f221c2287c007000a5d64003800511b2143c98e82a723ea2fbc5728fbb2a22221c04491dd037e001c00288d912b211e47a788bb102e55f4b84c61d12214776003800500365c248ee450f800e00143c7850f10e15446154931d0f1e3d127a7c005000e1364bab8f4ea63b001c002931d04365442697c31d04de34ba7a7c007000a236400384d9000a5f145af86e108ee556c7a796b70f4e4b9c4888ba31176187431191d509ba220c9448887075e586c73487090dd6001c002883505760ad44698fbb1c96112a7a7d7cf000e136400297c516be120c4ac84772ab6157c97386670e365f3446982a31cd21bb47a757cd800e136400297c516be120c4ac955b25ce1c6cbe686e10abe22ec26e88872c3634ec73457cf800e136400297c52ab600548fa87090b3203f444384dd11755f3600384d9000a5f145af86e12ab6) (ReplayFast.packedGroup 6 0x3b602a80a7013a2d8cb0f809300a2037439f878d055654cc183817b163e12141d384292a4e565c07684d282f7024c028817b055608d45e6824115aa516c37088d9963e183c726888e846b08d446c417b81824cea06ec2ab014e54cc183896902f608540cf933b26824fcca7a80dd23ca07041ca4969860e25a421a8ab30282409c7364ab380820814abf417b814e0c1c1558bff0c2a39b460386db042e2ef421a951d008208141ca838d01d205eca2d888f1565301e5ff86150556029ca998307180e090404981db00a219743dc8433086a2ef436c8fe2aa671b7c2de95b1180d2ffe053953303b6063c32e843517fe1b5c5de5533860e0aac1248241013a1b6c5de8435008208140e880e907292ffe18382ab03b6063ca99865d086a472a053c30700aa0aac31a87a5014e08646038241012e076c020843523962ffaa99d5332ab60e340ff81b72abf1824852868caab70574a2d9692aa670e541c781b715aa1822053c7a5060e0aac053902711e22ef421a951d027a2cbc73640a78f4a0c1c02a80a7265e04e4a998b2f0c2a39b2a99c30705562ef436b86db11e24a5c0538e6d0d7e2cba5ffcbff031e27948468ce313bd54464c6828113a953e63708b1f09a553a624480509c9b05ac72654d98b724a5a622c6df043254ca5ffc61b29b1015602a8233086610a421a8c4517fe0142a6cc79f168948c63d2817f24620e3aa3ac66714714d3e50d8e45143d311604d8481097d014e9a7934080a301440294bff8b7a11fc7f1423385563cc497794d880ab0aac36f821900aa58fc1198bff077610cc85f951d014208d4a744bff8466015437082ab1b8a19641058bff086a12fc05082352ce92ffe11980551b8a196485f82ab2a3a01040508023040d08ce02a82190dbe58fc36d82ab151e31146e28e6d04661974a8e81db01422ffa119c42904652ffe5ff865c988b0aac1dd84331cda1974a8e81db014253a202ac2150556186430a8055086640ac6228e6d2a3a028425980c8995350b46544c458c2a186432c40558c2a1864622842904661962029c05500a60012119c2190dc21b7c1198fe3963e0e9a622c6150c32086410a82170db61b8415592ef0cb239b432e82332a3a08140508023156617fc2fe95bb29f25444203856728ea3f8c6225511a8b61e941c654f98dc21b7c089878d080e3c846e454e9886601045ffc02317fd538e2968a18a9174b241968390a86f28644d3898d188e26fa996c27122354b7627a9172a3db28642968a24a3ab28542968a20a37b19f433d8004a35b46f447451718f4a29ec1c7516d882e38aa89eca3f1af62902072c0e500453ab63cc8eac94971b648f6484385363d6208fd763166a15c42a980c7023d012e4f59171009627d4525871100ba252c77d88c51196230c5a98dbf160e275c39187291f0e55144fc89ef0c723f442b0856325aa38b2025d13d0096475216ad23f11cd012e421871100ba012c86c91ac80971cb427b85292eea4314951872b0db2138c25b83a9149645b416a804b13e10b56862808309c61b6c36c86d70c222fdc96e97af0ae6134c00296931ede2c7c04d8073135a0b5417096dca5bb138c36c8fab218a535426852a389c61e5459a85710b62056c96e51ad8e2238bc65d873513e245c44f5875d1086292c388805d22da4a8c26c84e109b625ec4f6931d0abe46b477d531d8db2200c98dc4d1259b02ec58f52a38dae18d4525875d22da18442ef83a90c82210c388805d12961bdc4628b15094227b483091ad0ac2158c5328a8702420ba402095ff135946b64618b07118a216c8d6484393ae1ca44f7847913da138c4214e998ae60012421c6d91496275c39389fb0e4627e439489ef13d63a64268855f09a60f2423c869313861c4402e894b0dea532446288cb118619d45ca8b5317f22c1c53c8c891f161f3c128884310ba1f9c05984e118e24a8c3188734a54714c423696d09d33292c4e180af00ba3a6294fd6992f5d4a263ca92858ae21e0a89ed13d13dd45c68b889faa4d31b641ec8bc7001202926e6cdcd21394976bd085aca3eb08e43ad4a4b94924b8c52580a10db2270c9bd86db23cf365c0c593109497292c89ec72913ad292e4f6913d13f21b6c4f784792eea27ac26d86f3196223141d78b531495477605084f12f8d475689e89f8a3a711e490151718e4e275a525d17913e20b84525516d93e63adc4fd513d8e46275a87ed7212f4e067c52a8abd02ce099c1ea94e2a1a716142c188ee96fb0adc5be50b18aa25f1c7ddc4b701060ea48314d1d9f521c7c97485711a3a2474a06834986924a427d4c7232daa2d8c2ab83010ea93d3e5b58bdc9cd31e443824e4789d236ea71acc571c26270a6bfc347000935de3328a1299fb50343bf84610f0132de21984b697df016c1a84959875e25f2380c7012629234e3ce88d292630a74121490b83b6065246cc4850dc5234e17e87230eaa236446981131203151c16548d985fa1c8c3a98755086a22ec10b88d90082352c03992a291b300ec0a0890091a70bf43918755042e242a464c21705fa1c8c46447698ed21b3c3b348c9a59a452a45dc2fd0e461d4c3aa8b63102f04dc6a545f98ae23472176c30d0ea5006e31b8a00800f18dc5074005800a001c00a928911de47542fc932d102e006c00582ed2afa16e449886630a12232438f888311a6)) (q (ReplayFast.packedGroup 6 0x3c12064c4cf09a603240b492770979560e3cd8f431cba185cb8484e51ac25d32a5ed4bd25c2318a77bce5d0c2e188cb8486a31dee26d44ce89cb13e2289c877cc4d145d3bde72e86171dee40cc4f04ef79cba188c30b86a330661cb477b982521de252c4ca89c313ae112cbab9582a1df1a8c77b982521de40cc4e050ef9cba188c90086170d464f44b84872d21de27a4bab8a952a71609672e86230c2e4f444df89a9135a0c74b17824c9def397430b86a327a2208454f8ef7137e50442f64ef79cba188c30b86a330663bdc4108a9f16d620745ca899513863c0c138983503613bde40e8b99172a1e6c72e86230c2e1a8cc1993d1240260dcc1285c505c218d477b89c0b06f342447486a327b63974311936d1336269c18e871b283d4db64108a9f16d620745ca8f0326da60d61ee85c8b06726bc4cb89eb138a280c6268a0aa7b7397430b879b27b606fa71ecaf10aa238f4be358319352271c4bb9549138935fe6bf89c8aeaf1e6c391975715e135fe50d89ff133626cc4c0932d14192aae4d98479136100e64d589db13be00e44ec451995561464ab18d7eb05f25ec4d6954913d960b62de96a8810302040284e5d8f36397228cc8f30b0a146289cc9c12272276ac15c77f02d63722c14c3390721609e4ec8c4f13b55236a468a18b04b089c4d45823ad2a1b8a751c1e903c21b12464c21705fa1c8c75182dd00e604cc46458218752429ac0fcb330f2215c489285fb09a948b6948803d027a48b21ccc0c70182031410a82610342306c0028c4500a2607c303973507324c241d3930507fa4bbc02086bf0715607e6228051000a46f42fe95a521ae0ee4989819125de01040c2838ab03b061c3d68394b03710d40ed865b0cc1606610a833504c660642c29345034960662b88c0ab02f558cbfe581583ae2c92c09c203066e0e4ac08c71716a6216c39c850505c2040416d580f8d8e0e14361580d88020142c04c63d13394bfe4c7828d12e63cec79c826d3012602c4c940b984360e2cc06803b05b60b5c3948c2125fe02e408d580d84364c141315233a4662c92c05c21b1eb160261948992a4670c2491958078eb60dac7844fe984063fa2bfecdf721965ff247fc1870f460ab41838b2f072a23fc1048ab9164a60024acc95912fd52962a894a4a4e749cc303580581263602a18c2b12861318663087c6b00731143e35801860e5ffe3d2875aad6f0c3cb5b57fd8aea001268ec78709d25f7468e57fb9f5226aabfcc21b13555fde84296732896147a64fc5b90566063c0fc81d103ae327abfac80118cd5fce2748e68a6530a3c9944c9f831e327abf8c3d5266d23b64768502afdf0ee402057ed91a62772bf5c62119cd5fa646989deaa1b074c106532fa65e0024038950d298936c62dc8db0afcf086402857e5afce0c341878b632fc95f9e38f878b2fc15f8e04e97e2afcb2c9447b57e38536090abf0c7530eaa195c5924097812e01422c2c5750b090d2638f92e909d215c42fc967517525f741a457df856a13d45a357dd8e3e1e445d284e90ae20d1c384822f04b22af426a531993324af44e34c199832085498c57db86323332becd73f04815f5e3d58b44afab0e3c1ca81e3041d4d9e30d8522843f087c02851e588ba05a40024e71833e186473892f526ce47927cbc2a51f2d5f4e2778ae2afa31e9c3d58a3d18ce27ea047c08f01b55f3e3ce8f44af9b311478b57c582ba056c1354e818ec624e4473852d16a6287c7408a1a97df01645f757c391b65ebe5c486f4af5b0ea441257a182d60012bafc29f16f15d6604f814309755d5e963879b0ab24012b93c3d72d324baa1a7c05900b60d3ab83c8d313d12ff68b184790d2617043d587910f3a27e49338a432842262c51a866b1e7e1d843b1855f06320c745fe94ce80d3087c03456dd940a2824500884d14055b46011958486a30b7416b816306a15ade7368752aceb2ea43b392d186860d04002476797521e0496885858b0a0012280c4ef06d212ec7d58099813201420a7c5010ece053c5ec563f897a01c405255e7a7665382addc83f24a556d610a829d2252015c0b381a510a1435e2dc8c1f0bc210cc86b4c6f80ba31baac5c7ad2b1523be19c833711dd56c63ca86d904bd565e1b6933eaafb16f41ea955baf5a133aa99c3c114a7294c028531f89a65ebc267417b846a13642dc817b20c21844aff8041183a37f411a4ca18136459a0bdc23509b211ec60e817b06d349bc98f417b9942136411a817b08f625a436d86150b7200fc0c885e502320eeca99900906d25124122872b058e2cd412d8a6caa6708d404dc09b00a1549e2b98ea529f3056c2d74ca189b208d40bd847b12d21b6c2dc85d722ce12dc650809b086a014458f83a7099e536622c840682f716e411a84d91bfa25a436d8c1d1fc6459c04d817b0ae22c7c267516789764a848b34fe38bc2177c0c883bd008130760518553097505ee11a80510b720eec0bd49698b723c5c60e89689bfb120423f8050988b12142438050980f199c4c64c01a78635225ffc4df13b52ef6b4c91a695ab1854a6c4969aebe53e203bc6e100ed08d68468989142a137450340ed865a0b5a06ec32d0009029e05380dd060e0aac10587a315722cbc09e8c0081bb0aac183805501ba1e340768dfd204e090c3dc961f0432311458f95ba82f72c7c30395a52935) (q (ReplayFast.packedGroup 6 0x3f34b4b851ca25f00e43468721225e39b43ac813529d21492897c113156e0b2c01c81bf24221a3489794f2a42316f4028512f956e06fc30d8113059638243909822a1bf00f473695648d1b00e455b81bf0226437cc06868ca1bf44bc55b81bf0c26186c60b90dea25f00e455b81bf0e42044c214868d0c36184c32e81dd0eaa1e7c86fc039156e044c16594f28d1b1a34b6192bb2d153f961ea8ee28d1b116c346901100ae5b8cb544ab78a8e2adc85e4cc7827e076411e8310956f2adc2a3912f195931263769506956f1c843ce800092032adc08993eb2d4a139455b811327664fac48095e91892234c38896a508fa00e425b8fe50752366c041810f198e5d3c5388719134e28f451782830c6e437a663c3bd16c65bea624c71913f529c638c89be8003044c48096a500021d5427992c714e2331a55bd2e12fd2406c6248ab6a38b0d0c002501b8e2a471255bd2e12fd2586438e89ef0e2200e43c38079139228749088ab715e200e43c396192e1659ec73692e90f0e0d0c1a08189000a30e427488bc9cbb39745948657203501e610d833f0af61dfc2308e0d2536367416f830100f2046a55bc71d1336199438a8a2311a62adc4d957e98e321c745124d578dde00e44fa89b9143e2684b17923f189a207444b8a3d049a17b438f87871aad5d5e3ce8fa8ae9b225c75356bd890a1b64ad885710bf20f6400280bf09a95a3e01c97cf139d5a1e3779686ac731bbc2f489ad137e3e94b1c55e3a4ce1bbc12592012c71560e3ce8e4700720d2468e86269f970c7437688d511c22c1c3de8bdf17060d941f385631f9554be1d7952eaa730a0c37691fcaa5f190cbc94c0f907e316a49ec9db12f22764aa489de890f00e43d58b5109d211ec241848709aa24f40ad86bd0b6a11cc36097b9181d4b5e4c58a1725ae2822a8ac05902fe15cc94854bdabc627e2a1bcf87241e0b94ae353fba58a497645e845524b94f6e962815d2521443e296910ea7a75a3c4c64a939f4614bc54987eaa6e74dcc4bd96bd12e94dce9b98289050a26529b9c9ad051e263a96bc9bd2a9228b2962d291245a0622961c3d908a20164bd152118e3a287a646c705191a1c228e2c71d14452f264c08a0d13fe26cc4e48bc9133544d686389fea23726e490889b496771bbc59d480589461eec40250ef9d92014277bd373238a26b272ec7232589312639187872ce930663cd868d00b22452578c6211c8d01a639180688f3732fc9fd474f842a086458f92728d470fe49614257807213bc6248708807330643cd80391f621394877803918321e6c194874f200900e660c80390f36095c4698b9f09ca276a12bce5d0c2e40cc4f090330f3630647a286a30072397430b86232e12276c272847b0e125d241d4906b04ae2bc4388952f25d6277c2af89e90dd64f4a60cd1351dee44d488d8c190072397431197090f36283c4fe8999138e27b43518d41143226c49b695eaa26b513460c511b983200e472e86170f3628447a180391cba185c5088ef7983211ec77b4c199cba185c60c88d313c25c243cd8c1922364b5c38f86d911a61394ac180c9298e0f249e689e8a237306446990ef8072276a60cc03918324f6c72e86170c4643bcbab89fd141a266450889c712fe26c43778289003a06c43ff8b9918c61a8c38d9436a1df00e44ed8e5d0c2e5c24ba6403998324f6c72e86170d4600e49e890332979419eade85ec80731e6c01c84e91f6135fe2cf92328897155453d40e381c609a201cc6a3007240cc4ec40399afe00e422588d31cba188c3cd84e90e1209b44bc8825132535fe01c879b1a81112eb8497e88073123460c97090f36112c7a28d7f148a260c81980389aff1e6c2258f4518324f6c72e861720ce35fc4d995491301419e4db9549130935feb848e5d1832188c246879b08963d14adf871b075e1bac6bf898f12e6137404490369aff3064246879b08963d14c178d7f12ea0a3c412c01d075e20926bfd549206625e2225d7091cba188c30b872d089626dc51383af2235112e72e86232e121cb46bf89f1129626544e189ad075e112a6bfd7091cba188c30b93db1afe419c4da899d21de272a833ce5d0c2e188cb84872d075e419c4d4911ba0665452833d067206626aa833ce5d0c4658bc1d7861727a23064b84872d20ce269c38d831d2269419eb17936d009e54e26bfca1b1336272450e8a2513de446c4d94c19a7b6397430b86232e121e6c83386a3291a5d44c129833306a3064c1b8479139235fca268d4113de2aac88dc27726da013a6bfd83708f2306472e93db20ce188cb8497ed1afd306672e861727b6419cb8486230f363d1488d8aab053a306288dd3db20ce1e6c7a2973d1cba60ccb8498250c465d44144911b306f419c81989dab06b287423c8a10b06727fc23c89fcb04b286c23c8a0eaea3266c23c8998ae7b25fc23c8980a0cf5cf4c12879b20cd5cf6c1284e508ee1e6cb848e5d0c46185c7a38b9f2e925d5c384906b04ae2bc4a9784cf0abe5cf2a97d2692056016c22f8451007e1944a974af195e21b8c72a9194ae7b397430b86a32eae5d44b9e582588ee560cc128ef789e65c243cd8d410e123bdc2af8acf1006037c25d84bd0ab240aac12c79b1cba185cb8497572b061a8ca6384e508ee1c2413680c9079260944e693cd13a960964f094c70da209344108a9f1e3a) (ReplayFast.packedGroup 6 0x11ec25b84bd010614a410c974f147508663968219073728ec38b92630226287a10cc1c5137248444e790432d7627d20e2c4f301423b2410c927d1d92086405082b509e60ea41cd86e10e1245ec5898431038a0924170874d14763c3476b8a28838b062c0e292b500810e6e15a84f31b2e43040c5805107360edcbac8040843313cc004821909025ad4c02917b031e10c4a994ec9804a11ec7648d40a4fb12f423f800aa42349f47a384f3242149f6034927ca5bf0284a32527d818241aa908c47b19a63d8a8e1c2711a8946c63ff881d112e239c0d68c89154a07da0d8c27103612bae13b8aeaa2ff46c466b4b4187922d02871c26f17c50b2e279870880d301a43c8806913c61c9cb3a40bb81764c5a034cc4509da01a45f590d1004a3b243ce82caa14b152c50f4ec9856a13b48bd85a51ae10b2e03491b90c2628ec5148a0514260ebc764852d143e0b2c4f14ec9947628a49e18b1fa2fe38ba034c3c3139e26e40349367134209c427682bb1642278c58f8319208628ec4e789a104e2009493182bb14260b2c50f852d0f56061c871838f01060b841164b1f89da01a415d8b4714522c849318a3b0786273c51e8c451bfe2ce2034c3c3139e26e451e80a5188a13b44b189f5252609bc76480691476498c59c8b531926570c509406989da31141e1870b13c63ebc0348b1f099e134c2af80af12022ada7d7d2110bee02ec2694ec98786273c4dc89f504de4a4c51e80a5188a13b44b18ec9242202ec2698be30bee36ec51d4ec9857a0f0c62284ed1d92258c0528a3d13720f0c4e789f5252609bc2768be31476311451e89e30e46524c00083d5143e133c269871b0abe02bc55b4be39f7e0b945f14ec98dfe3b2450f89e305961ca4b93949307aa4c7a764c9cf137227d41379293147a1c6c59c8b992386278c1728a3b0e464b7ca4983d524e9324e62d8d2f0a523eba58cc3d52f5523660f68004814b017451c8a3d0dd61bb451889cf014a0f0e62282a909da3d8c52c83d70d9e05ac1e186df2c351b3e3448b1e878713b452c83d71ec605acb0d8abd043a2362052ca3d0dda273c3758a3100ba28e41e180a5188a3b242dc8613075a0cf44f143adad264294b4c86ce814b0eb405246cf84c24a0a1d6c05d173628e2052c9f5147a1bac51886ed139e017451c96ad1342085414e80a5142628144c384dd0da21b3c2748b9f168e1e745148a3b17760b849f08a05075e0a3c00e84dd12c6236c70f87ed06ae0eb47d197848787017451c84e90786029451e86ed139e1bac518805d14722c646228ec9099e134c2dc8613253d2c668688bc3053a0854309978a878728f437689cf0dd628c402e8a3916320f0c5e185ff10a10f0e4c383c3147a1bac518805d14723b243098c929d9326e40528a130da2547a649c6ed139e1bac51885b92f4e3d7258cc05d09d228e21e1ca3d0dd628c41ea80a50dda273c02e8a3907520f0ca9b85b92f4e2c642648b6f2d5d2c660528a13140a137451e86ed139e1bac518805d14721b445a38bc304da26e40448b191925029651e86eb1462017451c80a525d64c347648b1e814b15bc052526d8512351469a40a5947a4c34764805d14721bac518847b09ca1bb44e78b1f09a6031c51e86ed139e029410d89e2814b017451c8a3d0dd628c498686131452186c4d086ed139e3b249368005034221444dc847b163e49f44c3828909ca02941d485c9112620641158083044e4e1415189f520120b9451d526da42211ec0b5800503d62362764c05d14721bac51886131452186c4d0847b09ca1bb44e78a05018a087426985ff24da3b2413389b926de09b41548d4513ea261c3ff97bea61b28f423d805d1472139437689cf0dd628c49b580c5159e134c22e930d0c063b240b580050676278a986ca3d08f61bac518805d1472139437689cf26d603142698acf08ba50cc2b9930ca86705acb49536b947a11ec02e8a3909ca1bac51892112e4e2c7c98f40c38186189a9a3cdff2e994aee3118ae2a3df1394bb240c38186152c32c91ef243b046485d512f94fa44bc2f9407380e601428f7c0c31fb314f427785670a462c4c7ec512f8abe41ee1e492ea9f6f3edc2e34fd5945e50cc5214e158dbe38549084e09a37a18321a5c61b069537b677b897713520a144e14c49935a0c744df4c19af1e42ec29e95788f6f1ca48f7448b89e60af48b140c381864d9c0df40c3837e030c30d891086970a9c83d8c3f03a60662061cded1832122c004854b278631240df861b02260b2c48084e90ace2e5c9a393f126d6008c06187b7298e0d2c00286d7033a57440f691630396198c1368199007e00ec2028f130a5238245168a1713a65de44a48b389c13531c5f493bd13b61bb446d89cf139616044e24ded8f562d840df4c19822606fc02892110c362c7c7f2921d0c16067c60c4c49837e310e27490d0982f1b7c3a7454b8a82152a55bca3d139e31244dc454b80722adc0df811305961c842a5879d09ea2bb43848beb0576310a3dcd71513b51a3615391628a971e7460b868d156e06fc39087b90c2616e42a587071faa2bc415f47b980721c843a8875503ba1ee46f64c178e421e7c3aa8a7b156237b2545c6d10dda60c44e5468d80722adc0df811305961c843469211225e2a2c60b8e6d1c1253a4371512f956e06fc897868d0c26484439080512d2a)))) (q (q (ReplayFast.packedGroup 6 0x121e243921e9a3b00e468e4faba0462922747c111264531b62b68e8e94cf3114a624843842a5f8a40dc4852af91bf610b976e89131224533468982264aaa10ec2151085042e23f8faa80a3042c0284105820a0142088c11100a102460488050812b025402840938126014208bc11700a101d603a805080ff01fc028407b80f60142055c21d00a1002600480aa8237002408d45ab933e26145018a3118ce27ca1ccca3b2a722692062c571264a08546228113018a0e642d582650d12031c86d91e11bf244743c187110dfa1e5c3c789e5103625e25a0c9a526ba282240dc05d10362664ba8899518da348240dd35d13b11bf69928c45042a099434490db1bf21c7c37e891913c91bf60898799211a1bcc4658b6b118a2d4ca798b41131516ae1a3888e873308540c7819b20264a1c13240c580b601649928215188a044c37e80af018a404c0289689031e0f446fc81a5099e1c7c39385ab09b23d34b9a839929d2020c12182e12a0e288450a89a313ee262451c8a07147e45e440d8c66aa0f1bcc46288cb16a62daca8394f3a9e6559651d89a513f254e66338a08a9e7567441f95371afa06b49ae94f2aa0f25fc4c09179131553a64f286f3118a232c5a98b6b29d2567441f8d7d2a6e06b4a8381f1130d54de4cd852d1331541e0d68b8f29e707c450254e9931626945c78a0896832d04ace4e838a5a276a41fd77513dd1bf6992802300b6016410a8c4504ca2ed426884d725060cfc1e484512252063ca38824124b220fc74196130dfa5a1241fc215031e090417094710106136408997e506265ee42d98795107e017437988c511962d4c54f85ef14623ba451a483f9442285451f883f22f14c9610a8c45108603048738347068a4c9465f9283034a5cac028525d8f164974117546582de16ba9bbd267148651dc9498762a6d711e429583ab196140962a990c50272409298bcb9916714c36b2e8a16a41b002c4c35201810645da8bfc08909ba45da887d3d124ce2a8c491910f1f1a26b44ca89c304e234e2887c92327a2443c4b1800b1372273c9b9917ea21f248c9e8910f135226444e6866b1e51443eb178be92c7226da5f4ce1905ca02bcb40855f159d248e9e8892292bf4f449339211241a2a8c4af89bf144a269c4ea89fb143209c4887495fa7a22a8c933930d12be27244d48991138e4804887495fa4ce4c34b178be91f4a19ac4af91fc97d3499c986962f17d22adcaf19638a61b3e344f7977517d148369069293ad36290a906d30527a2499c90692932a554c1662489a8a5275ddc93e91912eea480a93ec66b063a3ca44c8520da7a22894a46920d143148464b18a3b147a002c4dc8987139e4a4c4fa8dcf142546464f7847913d93cd679a84cea1a7434caf78018a14b05bc1b35077818e464272ec5530a0136866d0897b132a09f44e14d57afa226325a0d78313b52ade9bb8a1084270e54109838e8f0f1a24028410d821a01420dbc097048501c63c392ef0606098c5da838303c24c142c297fd268206dc3c197b70dae1b6470691e12b4a01c4122478784c60e340f08241036e4c4a249c6d30e6a124c2e1413d886a0e3c1c6813d03ae0102256c05d18d10e6e18380a70ea5086636f91288427078c98940df80aa07e2005c4ed01be5a3c06f879d01be002c5098069037e287c23c8a310e123c6c5f582bb1aad037e06f8213139e002c5098069037e287c23c8a310ae2311426783c91cb9084e06f82a91231037e06f81c58f563dfa06fc069001606fc50f8a13147611e406f8a3d248a28c206fc0df13720c64a9680c116dd037e4fa8a3d014a01a400581bf143e284c51d847912c6392c4e782a901be0c64c0589e281bf258c51d89f5147a002c5098069037e287c23c80a50a5a326472589cf11aa2c1c1cd87650abe31147b1400ba422273c0348a310dde07144dc904313ea002c50f81132a5a28f4137896301be45fc51d40dfa14a002e00581c5137248444e7904313ea09bc10c806920d63f7472880df0f3a32b451d839b0a52084cb23400ba08627d410c83a9038a26e42798ab7147a002c3108f1b14521e1c6fa8a3a80172adc51e821900d2189c2eb85db0b9e002a109ca310dde084a240c251015e41aa005c7910015084e8358d091be1002e10c83bb077a5acc821921109e601a400584ad24de084c5e38571099d084e2ba82130e4e278a109ccfd04261e02005c4f30e122d0407584bb0902002a72ec6ef247e57725a0c5b10b6e15d423a4ab7a08608640e2921109e601a44fa871b139e0c743ae89b904de28c4377896308f641ac59c80af16a62adc649855f1476133c5e384510f3a41da10ccb41147651342798b41147608643ce870884332d0451d8219038a26e490889cf09e601a45188e5d10422a7c78183c908f63ee406f84d29cbb27d44e78a310dde278c66b872325261e1c72e9678a4c72a6c25e4b41ad6a13cc5a0808324f92d06b5a84f324fa498c0e289b92422273c10c89a104e201a451886ef09e64c34681870913ea037c1728229102a203c54f8a7913c6335c39383190efe198c5a085f0a61b498c90889cf00d228c437781c51372258c51e8d2f1efe27d2931c1c5137201a45189211139e1bbc4b19263147a3ee40418d2f208627d2931d2630dfe2b62931c791043226840e289b92422273c4b18a3d2a723d4c4fa421989e6) (q (ReplayFast.packedGroup 6 0x27744ed803913ce14b44ef89d908f24a344bc84dd28a718f4627528d8f1e3dfa92ec9dd08f2277c4f486eb1e6e33ec4ec51ff8a96277287dc4f30e1538ce310852295b3278456c8e3313ce1e7487d4e33acb213d415e8e3295b30af456c4e339dae572a711c1bf13c2057c57889e91e6e27744c989ab13b600e44f1879d1e8a25e44ec81f10cd61bac23c8e230fae36fc54f869f07b6358a711c4dd01121bac618c479206d1c0e1aa879d0aa23d1427787090e0a095c36c84b72f8e175c1de875b027e1c0c229c47500b2114ca294ba793c617044f393e723f636b45354961830e0a841c9415f8e3e057c3c585f882bf1c7c1a4891d02be278c3c597fd0b0a2e9c61889e525d21df44ef8059157a11544e08e2309b213ac27189d912f2276c863828112c1388e91c928c98631c7c3c58c3109d23114ad1415f8f1600e40af89e4974f1c7c3c58ba713c216144778780974f16145d38e229b9309ec6a443498692279402e89d70f161c7c4ec92e90bf238cc61b97e513be37244e091ff04f62cd4b474dc993be1e2c2b88dc925d2279402e89d70e3e249494c834723d225e492e829309c65a3e9fa83af13b538ce3c585711b921c7c2fc92e913b2275c08989dd27d626ac14396952d1e249494c834723d249742718e32ad1f275c4d5828713b2044c4ee93eb2d1d5a564eb89ab050e1e2c38f85f925d2044c4ee93eb0a325a3e8ff8b351c673e7c4ed4925ad8216145d3892486930d2467ec5711c650d261a497dd13810d2638f878b0072092c67e83490bf21a2ab44d7e7048d5a1662290e72bba066c63d567d866a0a7c1c6567989c616c2b3acbb90c9629ec735875b031a2c92970cdfd23b9057e38f8c370a3227044d5811313ba057c4ed92e12e5e276228cc71f0a31597629b9647810e2fc2b22c6750ec1586e6928b5f192e1f447c58ac2ac3355645445613850e1bd45aa8a6aac1f3bfcacd4b238abe13345918760ac070ebc4a455e78c2a589468d53eba5c2044c9f555c38da600d2ab7c5850f0154262de94d4a80317dc78751d589c62e5c2b3853d2a1250027edc17f0b652106be3855110813ca62788c0d897621060858094829f053c2718fdb0496053c51c89e50e4628fc31c87271482199c3948a2112ce1b64503884114664fa4ad2869708ce303469b855f0ac6133c1e48bd92799303651c89e50e4e29043338723147e18e40a7884127d228ccad2869708ca4f7c7ed86d906aa1ebc60684bb0216549c2d685b70ade04e40c483d91a9d30363938a330e4628fc52085291819210651c89e50e4628fc7ed814f0c721c44ab788411b9628aa420ca390e4628fc31c87271482199c394871123aa570c4dd95e71e5221044fb55e78bd21c9c36b89a3239e1854bd3833b2abd570e36c95c2aadf3f6c0a789e50e461ca43938a390db214a425b84bb2ade47541de95e70f5e4094af78095213957be23a84510ade200aaf3c72923aa21061948840aadf1b6429484b7075212ec4f28723147e1ca451086390e4e29043338a2b0b8657bc4448a97172a2c1c46e88ad0ed23b2c34b831905c2119416d95270266046c0394fdb93ca1c9c52093c7029e28e43918a3f0c72199c3948a210db2579c519956f1456138c7ed855f099e0f54af7967106323ff463e55ef8db214a427d84b715820ea49eb88a49fb7199c36c90191fb6485aaf3c9e50e4e29042718d3713ca1c9c5208723147e18e43948a210db21c442af84cf079217cc44b8b530f8a578e78a84fb0e69569645788ab1a5a2c1c6b18ae70792157c401556f93ca1c9c52093c7029e28e433387112b4a1d8c4738b5314721c8c51f86390e4e290439486d909c64754ab789f71d8e26ecae1cc1d06d200fc0c8809b289155be39491d509c61b64ae184cf07ae55baae1c72923aa15bcab7d56f1081475627191d4ab4b2794393814f0e520c6463e84e3108247561ea810b1e96200c2a794d890831b642718ffd0ade15cc4419053096e12ec1de80731081414e2a7926f0b161634b3e4ffd89c61b6426894dd29aa12ec2a78841a5920b6a0a7ca392b4a27943948a210e4e29043918a3f23aa35cc46a8b07108223746df88db1a5a219c50a84790c72199c4b3871124fe281c23395c30be628cc7fe90530a062b9c6ba8769285a0c64bd3814eabbb13ac7b14ffd93ca1c9c52087291442158c2af8723147e47546b988db1a5a285423c88670cce1c4431c927f140e570c2f98a3308ce1b64aee83e32b763ff44c484eb14963d8c26880f12bc53ff64b380871ff9578e4b38ffd010e530c4c455dd8e4628fc39491d51ae6236c696872714822854510847910ce199c388863924fe281cae185f314661b6425084d9046a573e98d84ceab870f6c1ef84a0829f053c67f89a2ab4b279451c87290e4628fc8ea8d7311b6387c50a8a2b218e281aabed76709453a063898e80a3fb09c48fe52619dfe4982abcc6ef1c952fb63898bec80f3044c03c4a93810e2a4a997cc45265d033e13e80ceaa734f9cb55406f8eba01ba908c0a52421541e3ae95e6869300e41a454f38dd62a92697c6ed1a5d005e26f8016a9d34ec4a2054c5a762580a9b5d3b12c894c8e396960e9a731bb469c4d91988a3642280cdfd0a014aae377975ca50f0294baa50db82ca5ba2846d7e72b9d408e26d936a9e6b121479a4e5d9bfa3972061c0c300f9) (ReplayFast.packedGroup 6 0x278c785879d13d22bb4a5f4d6da65227626b4c70313b62db400189d7019e13bc8b989e327d64694be7861313ce43ac4ef4b6d8e06276c294894713822db43ce87910f56279c4f489d71ad226ac5df8d2e9ad32db43c8879d019e1c0c4ed84ef22e614a423d917b1ad2184c4b4967323aa1caa6b4c0cf0e06276c27790d122e627045b687ab13ae264c3c889e90dda531c4f1926b13bd2db6067870313b613bc8b985290e0a186c5b68ec918b313bc45f847b217a307484e8c2f885657ba5b6c0cf0e06276c277870904da2bb44ef917313c614a44d590c5010608ac40a8a971b3d2cfe1d485ca92bb25744ef4ad99ada224a381c7031736276406787032ee2278c4eb84e921a2264c56c89df0c265f7cbf98bc312f227a44e094c726521bb44758e1095b3033c38184e921a2264c4eb89d92ee2278c1d78ad913ce14b459f89dc95b3033c27490d11326275cbb88ad913c52cfe0898804927b47fc4f34703819e1c0c4ec861313be0ebc30b89e30c3626ac29484e9188a2cfc3d5893d13ce14b44ee856727e216b4916847508463c4a49ec48d18b251344ee847912792cfe4c989ab27d6275c87589e715b3560c402d0a713d11c0e4d580cf128e13a4bf98e47103627a44f3852d13ba2e5c0578b5113ae51bc4e094c70dda09bcb508fbe819f2db459f89d70e0606fc4ee89db019e201429689e71c461e7414e8bae900b2db438181bf13ba276c56c829d1ad2201417091791f42279a402cb6d15b2085414e8c2f13c62cfc4eb89d90e06276c0df89dd08f2033c121938b0106264c8948805018225e2402c4dd100a319a6b4cc2f13c62cfc4eb89d9019e236c4008da313d21e447d397eb1ad1368e46a8b0711b620045b693eb185e278c59f89d713b2033c4f086eb0cd61d8c18c84e9043a5e7c6b4c97918ce264a56cd3eb185e278c5b68b3f13ae1c0c4ed80cf1356388c4f390b918b6236c47088130f7a57c44bc8ad9132600940f882831ad130beb8480ce96db27045b684f527d61c0c4ed81bf13ba11e406789e11bc64eea5b6c9e113822cfc4eb89d9019e25e4011827909d2378c4f18b6d2bc2368c4c94b6d819e378c4f1897927d627844d591330f3a1e4470e90b913cd2cfe4ec870313b6033c3d58b9b1dea3dfc4d5899316da25e2381cc2f0006278406784ef1bc6278c381879113d219ac375879d13ce275c59f899303e256946ca470393c22cfc0678c2f09de378c4f18f47173e1c0c4f48f0b0cca54e2381c0cf185e13bc5cf89e1167e378c4f189d70cd61c0ca9c4de38c3a2b8a6b4c36702de35a268ec3bb1a0751bc8354c2f985e278c59f89931a3a275c4e082771a0627844ec8ec912f2368e00e8bdd2c0e1ff268ecb9b1a07278459f8993138226ac68189e9189a275c821897904e21bbc27789d9003a5d248358945815e2512681cda31a0630bc59f89e113c6033c3328d1d2a71368e59f8993138226ac1388c2f13c627843778aa189ca5d2483580af15420942617c0cf0c3a5e1c59f8993138230bc3d489d704ee531c4f4803927ce27843778e3f228130be067861d1ca12cfe0678621185e5d3c27289e71b46278c6f18b3f13d1368e6d182b313565d3c4f382b92172033c3108e5127ce30bc15e897913c21e4470ec9d713821bbc4f494c70cd62b343b14da39b46033a617c0cf09ca5e7a5f2d7b128e22c862dd809a962f1e3c8a740cf819e2c8492e8b170f1e2e9e3118e50962f2c843c88be513ae033c92e89df2e9e13945d38b170e112f960678b211c3a4972067cb2124ba277c4f0899309de3a144bc8f0b13ce2f944eb8003117e033a5f2c9df24ba2c847428f0b13ce23e43c893eb13c20d54617863d13c642244d5829d138215c497594a107922f1c5f290bd11aa14a4a4f4f0b8f221c7c12b4e85a4ba2c843c884ef27d627844ef89931a063e9c7a389d713562704377967721722bac8b28b110a5211dc8324bb7a0d612f2067c9c1135618f437780cf0b892c86590803927ce279c4f089e90dd649744ef894709ca2edc4ee8e852812275c3d38b9f1e8e453c4d5897926e641f484488db11d23efc3248c5b20e20c7c96a4e85964200e44f389e924ba2cfc7428992967f139401c9659167d3a164e0925d09ca11ec59089e113d21bac4ef8e850abe4bac56783c9015e1e9c2f78709112e227c13691c318aa26ac12988bf298d3a164f089c124ba139423d8b2100724f9c4f486eb13be3a1405784d3079217bc44b8a9f238623ac4d58d611e153a1659089e124ba27a401c93e71382276427286eb1d0a1ea47bf870912f209b400e89449d0b27844e089e90dd6275ca638f0b04ee36a271fc89f153e315447582531bba3c2a59fd7651dba37b459f4bb7a4ba13944ef8b210072279c4f089e90dd62edc31e90b1217a0ea42e18e3f11122c1c1e48e85242f157c53e50b18c7a1bac2948e2d242e236c2af8d2d17424baa590c9e12b96279c92e8b2113c649744f0974f185d2c863ce84ef13be22fc4d590431642095c13686d92161497694689e1037e49744ed4c2f8cca30ba946c1bf13ba276c94694532b4659de0af89e6ab47276c23c89df23f614b4c13545393b2136426e89792fe61e44b3b528d93b2276c4ef928d28a6136426e89790072279c3c7870904da0ad44d590b91a31514e0df89dd13b600e44f3852d13b211e4a29528d837e))) (q (ReplayFast.packedGroup 6 0x59241708c2aa7cf46f428482030d89132e3968f2d21863c1c31a83d707aa132c26693e713e2514c8de850904061eb4362545385024b0426d92d58dee231496a93bca89b0f54a3753e7a186138414986f7118a42144ef93bd0e5209729dec05d0e2a6094631470389b61c0a05dcc4509a6133c05f80bb17794b563db89dea3ab02fc8de8fe52985450631e96608ad31eb423894810ad2413c1ff80412896562a899d13323aa602496a96cb04fe3cb48a093bb804a34aa9c5c21d1576439a6f0c3a91bc14b568a091332e8e4f0a960c63d141d497631e8a00a3ab450489993c3134a47544de828b2e8e5b2a8eac9a5228244cc9e1925d1e5a09fc8ea96caa56b0cc41998004a51b0854a4b5261866a087292ec025226634ac8a051ff814224a28eac7a91a81450689993c3228226944fc829105065b2c4de87a71a81450689998090c7a27c414882832d9659246a087a7278544ce8ea980921860a3ca9191331e5a475486198090512592414a96cb04da45049e151d5a2663cb413693c3134a262c144828f052a26f44fc91412d95459639586e2a2835dc410a912900065e22899d133134a09f44c55133b01209f4861c63d130542c63d692ef071e0e340c2907d84120102832c5850f053e9e3cb8679065e33327d0c6790c221e5c7a3d2551d46068a785c2f112120a5c1948b7905b63a16a6e81610235317e3cc8c5e9c7f567492a949e9c47138c1eb84ce9c3b05fcc144ddda0da05da6e5c61500f936ee4d5806d13ca270413a8aa69b431bcc5aa886e9adb13ac52c4d5d84ea322233bc67715f12d8613a82e91aba5e6a5a7c6752991257618e8b1c927b158c18f8764924b061c3d68b7c9233198c75348f99c023bea47ac2e522f1201602e87038dee054446240cf9c021bd2036c80513820e1c4f18703019e276447a83c312f213a4346899300da184c5a88e471786275c4f3932911ba4ef2036c9d9070e278c4ef806d13b60ebc0678805138213a4346899311ea27a481f90a713ad23d640289c1019e1e4449286d90db61e442b889190ee209645994805870e278c06788f50c36264c47c89d700da276c4ec861313be0ebc40293eb00da276c06788f513b2184c4ef83af070e278c381815f18a6279a47cc8f512ba276403689db127a23e426e8f7f12f124f603689db019e276430989df075e0e1c4f187030da611e4629893c91f301b44ed80cf11ea276430989df075e0e1c4f1870311f212824aec06d13b6033c4ec861313be0ebc1c389e30e061e7c4f393e718a523e64348a972e2923d65a88e4711ea279cbf990f913d21bb412594c712f2276403689db13ae0e1c4f18703128e373c4d582b313264ca446e959c91eb23d48dc89aa91eb23d44f384f51b7523d67a9872d27ce088c38189d7217223d21c3c4e922e6033a036c0cf00da0d26277917280db25744c988f913ae278c06783870c265d041a4897900da26ac4f3870309de39a44f48c991ada23724aec38715e201b44d589e727ce033c1c3861311f2275c3818b4e870f23e44eb806d13561c0c06783870c3625744f393e7169f13bc734868d13d2270437692611bba386a4aed74f070f264c4ef895d112623841c380391b3e278a1c3c8f913ae01b44d58703019e279c1c38c9913c627a430b978692bb01b44d5834912f223e44eb8285103225744f390b9044d2576403834912f223e44eb803913c6319c4ec48f9869225e403689ab019e23e401c879f13c62d844ec8993003a0a244ae80cf11f21e7c3098e5091f3033c47c861315d713bc5a748f9819e23e44f186172f7523e64ef89e70c864f9c3818dca8693033c1e18348870f279c9f390ea8693410c4eb89c1019e122c4c984f300da26ac96e89e3070e279c3ce8aed13be0d244f494c7082b1bb49354387a7d61c0c575406d819e01b42458ec880db01b4067977113c613bc47c82af13ae0acc4c98f0b0f3a27a457694af13bd01b6067977113c613bc47c82af13ae0acc4c9826d070e27044f384150c2616e473489e9298e1bb42e6863500d936166c28cfe8b9b17847f181911cb910564c989d713c607c49f5897913821c0c4a389df23f6566c46e88e11b7e1ef42e68e2b214211046b48a890e0610546294d69863605c41b248f9819e2764bb889e312f20e1c4e08703128e13bc47c88bf21a22d1c38489e9298e275c6d089930f3a1bb40f889e723f659c4b07866f11ba23846df87bd1c560d941f3846925810e1e067829d1ad238742598b47173e5dc48688993070e25e44ec89e30e06000c47c879d13ae279c63387ff16a6583a70ec0cf09de0a74a0c8215048607648688b4703290e1e14e8215091613cc7a392df218600940ec92b51ae201041c3879d062535a62728dfd097a026c0679733173e0f542c592ea97571b8c5b6c5bd01351c0e294870313b613bcb998e1d019e1c0c4ed84ef22e6278c5b68d69173e1e744f38bc30c26277c32189d9042a1a344c9800313ae0ea41e08313218625e46338bab0b8d387638189db09de2db46b48b9f019e2f0c30989df22e6278c3c889e90d1a264c00189d70a5211fcc1084b69ad3033c38189db09de2db400189d722e6278c9f58529135635a44f390eb13be11ec85e86130b72042c1de97272ab602acaf7946f1e2e549cb498da3983609aa6b4c9ab1ad2033c38189db09de2db4346800322e6) (q (ReplayFast.packedGroup 6 0x5924bcd82e1024e04ac1c8838f0d820ab42da90c309b2304a6a9cf191f4e5542204cf070cf610e4396977d2036013430c913324ba21fc37a88c3160e231442d805d068e3cb432087ad20ca3c64204876506424504299979b0246141c1fa907e88133c1c23880590e5a5df41a3855f01e241fc20484270b5a13647e34b4f88f20ebc2968cb0809b3c1c30c872d226621fc37a88c3160e01741a38635063255447d3832d1e321c548de85090eca157c02687ad08e203c483f86c908120ddc21385b2809b3c1c30c872d226621fc37a95511f4e1c541a38f2d1e320cb428488c3160e0c6402e87650abe29e41eb8483009915a63968f070c6a158cbbe83d70ad121fe43f832b2aa121fe3968b4f10fe3c625a7cf070cfa4a2243fcf070406015c02d872d0c3244cc02e83471e5a18d43898efb11862c1c53c887f064235743b296490f5a52dc2af856308e603c4bbe92ef080a0e446a985a90b460614789487f8e5a3c1c30c91331df623345c688c517321c4c101805724ba60241a38f2d0c8218d43d694b708e621fc8a0812116c20104b24830321620e44156816f0b2e16a42d190c324f2138400e900701b6021c960487f9e0e18d4a5b84730f5a1cb430c91330406015c02d834710fe157c2b080f12efa101424195510e5237ac2d1851c90ff1c4c5a7412985d20214bcd812918290d1ea9c8f070e5a0d1c43f92891e3121fe9ff83d501560d1c43f80c704d6067cc0485ff188a0f24a9c925d2eda02ac0638c4504ca09b478386350e5a5b2c77d88c511962d4c5b58bf91c7e430c10e8c212c92548c172977f02223a3c0408729012a5df48bc92c09c7f138400e81b323060fc243fc34727fe0f540558c1b289a09aa1a3d3ff07ae1cb418c936f249614241a3833d1e321c5443f85ff1c7d21fe9ff872d07ae492c28483471e321c540b1816b018e0c641ea80ab24ba4ef40cf9809226631140408083018e134426c814704961cb4aee976d09c6430cb6592c100ba1bdc5c788c5118602d458a8b070fca45dc5c1876510fe15929ded3ff0e5a0f5c925850902c605ac06383d5015654e478382670c1209b436b86dd04ba1344a31977d09b2020c48884e3277a5b2a925d3ff26de0c64a9c8f070c6a1cb402b81a1068a0cec0f18f190e2a568c9258e3f9e0e1cb430c8e3f0c2e5b2a71fc72d2266548ca9c805d1df6231446188cf00662d4c58387bd1c7e2e0c399841f2cce4502925c3d70c12513492586c50dba169c26855a3a7fe1cb41a28f190e2a068418c83d501563c1c2af84cd04ce09b4bb896cb00ba37529ffc6351e0e54e462295a327fe0986a3782610b7a183a9ffce4d09ae134c2b793ff03c60012ad1d539188a568c26b95a50ade15cc28455a39e0e54e4b03980924ba1cb49448f1922665dc4b658efb119a2e344658b6b118a2d4c6228d6d21861384ad19523003a02bc063946f01b216f43078fc918f614240d9933920fe0d7c960840322f25df2b03c619033e1832ae5c6752281568ea9c925d1e0e1cb4ad180af018251bc86185bd1fca23943078617301244cc12d82612d96007427086f7119623345b58b8d036603640f7816f0f5a0e4aad1cc451e0e18d426b95a309a556960d096571f91568e2b9856f0b1e52dc0025539ab460f540559538ab473c1c8de8573018e560e62284d6aa731cb478386791e3254e4b6591bd018e198c302826704d609b418c8eb52f5e23a2a9ccf07237a031c622976ca97f05f407e53bda58211e42968bf0a49746f49258004a27f1b6c89f52db8de62314396977d1f8f138c960852d08f232c41d793bc91831e5c460457d8afa15e40024d078d8a3ae434844878c7a289a165cf070596185c26542cb8e2a1cb451382cb2186121c96081bf2efa60945cd96490112341c79686ef18d6218c52291769a0f3f1c243cb9b0e5a121c78c82cb1e0e13bc007913300063cb451386ef09de5d248358f1d015e341a243cf0709de000c16592db0ae2121cba49761205652062a78cac9f8f4b0439681bf2efa14b4c1282cb21863c1c151925d148a13a45cd800f2c9244ccc048089003a128c1c3886d16f21fcc7e353e7803a55f28aac2cb15af5dc478342cb8de21cb4b6580cb27ce2e6416582bb12560ad44f891552c910b2e9f3872d2d962b5c16581bf2efa609491f4ad7944e032c39686ef0dd624ac56b53e7944e032c39696cb290224ac37793e6a903225c513872d2d963c7456bcad71e314f9e44b881d144e032c78382bb12560ad44f885ed2c92198cade838719ae1e3cbed4ad79e0e1e3c56b42cb9e0e1e9c16552d5ad4a01b28b4c20924dd443615692ef013a44341c751658f5a46f48b493e68c070a8c5bc44cb9e0e1eb4396863528a652041eb93e7188a180c26484cb0e0a5b2a265cf070c6a1eb4a4083d727ce05fca29925d188a180c26485b508e651342d880bf099649bc104948b13bd180e3968f07292e05fc1ea83d709a25db426c84eb09c65b2c86192d526de02ac135816d0c0604449159164a92f0ce49a252d58e5a3cb414092d4a903311439686351e0e514c24396cb09ae133c92e84eb09c6132c06391bd1fca51baa29c7ad0ade15cc9f344cba1863c1c31a84cb29023114a2954818f5a05a42b793e6a8a73c1c31a87ad28a619ec8b454538e5a3cb49608f070c6a4f9c0ad8e4d28a6246c1058bd30722) (ReplayFast.packedGroup 6 0x121c41a8f2d18da5df423c92c104b21bd446588c3153e2c1caa88e3f0abe29742674e3f8e5a121c3448a7d1e31358614d90c084b31cb406896cb0252548c0268293050e430cb248f6304b21dea636c72d01a25b2c094952318da5e6c149828721864c04b244c6d8e5a044c78c80d12d9604a4a9184870c820b9c17296492602430c1498dd71196230c54f8b070c7a17cc5648a7d12b6426a41ac72d01a25b2c0949523090e511c4618b07106a5df40898ca51e3120d609495230e5a0344b6586d304f65e6c1729649288e23145a9949f042e11e49608c6d0252548c172964905c21cb406896cb288e232c5b5827b090e43041588835301131b6243872d01a25b2c0949523288e23145a9949f11862c1c1258f07194a3c643ca928e911b223439c40d1809a1cb40688129090e3c1c31e93bf1e320e1e1c38c0f8f1e4704393825f21a50f1e26e86ef1a2d034602684e9181e31140688f6304b341a452c40d18252548c2748d612c920b946078901090e01343208f070e5a430c14287a71b8e0f041e3906b18da1c248a780af018e09642af85710ade096cc048f19000a00743758fe11c7e04842a99141195a010c18f817101063efc3f680d09c7f01044a081fd195a07b429486631af5371e01e847308624272636d2eb072e4b0a607cf07181e0aa43d38708981f3584b24872d18da5df448081292a46013486197492582022429684dd181d35867838d538f4e2e7a636c04d1e0e18d463681be99e31394154829d2e9131b690e8910859713946b041298e5a04a416596ca90ff1bac8d88c6308ee470a358cd612e911426861811318da4b042738802825321fc783925d0ae204a4105887f0abe017492e85092186138439686f3118615c438a8b071e321d9418c87610cc63c1c3d68635275a165c358839090ff14248618f070f5a18d4396887f0226302c80d977d24ba138437988c516a633c42bb800502fe3874170873922f214a4b3c92c099e31cb428490c324ba138437988cb16d63c1c0f7820b301244cc6e3487f90fe04a492e4aa594fa592c5644129809a1cb489986f511962dacc04850921861bc4314812903de3c9a094c5092186138437a88cb153e1c54026872d1e32121c02e88c3160e2a944668b8d1e0e1eb432086350d9a1b1468384730cc607aca648ac31d4e055c79691410252592414b90b090ff21fc92e83190e5a3c6428490c3090e13845bece4f0de521fe783820b0a12430c3d6887f04da0a341c6964905e2554243fcf070e2a1cb478c850921860174243864110fe11cc35b925d2c92375c46288cb11862d4c54f8b07154a18f453e8ac90be6256c0ab909b0fb6238e29988e2890f0134243487f9e0e082c38a872d1e32142486187ad0de201343208635275a1b3437a866300fa2314a64977d24ba2d4c2b0856309c24b6c2d685290e720b841c682ab2c920ba48a046b19e0e11cc96495508a133c1c3d6872d030e1ac496084f110fe2b5c81a9351007e0824294853d08e2406c2848d5316fa55fc95a82e125de3cb4678979a9aa701343788f070c6a1cb489986292f361b1468382e103d60e42284c72d0d624b0478387ad10fe40d429e901b09e24d44238852915ae08240c38c0b0a120ce470e8b7d05c244ccbcd487f830e3c1c3d686f1009a18d46a9858504060cdc5be887e9aa718d4783804d0f5a061c2af86b1258213c4378872d1e321c546a991332992198c71f85b7209e49ba71fc4f10f5a11cc2388629004a1b141048203008214240b497ca9aa71c543968f190c6a3c1c3d681870abe01741058b7d1e1255fc18c92b502d61d94796800511d23a1c5c484731df64bbc678c2752c911ac6358856718d91ac60c38f070f5a1bc4026863518da044c03e8cf1007e08243588d0699e331b4a2584eb0b6131b692e84db0e5a406cbbe8b6988f231ba56bd26f206929be23c8d2690ff1a0431486c48d6337acaa8457788e223022b4c2ab04160cd4c0b840f042a317c832826302fe3e0a165c63d0595141e3778b691c2512260448d14809b1cb40268ad72d9501363968f07009a3c6433c9551068f1e543938e650b0a1df2026c04d2a461cb41a38f2d04f61c4ca9284890066141a244c48911d22e24283c04d2a461cb41a394471e5907d60fa83648913122402683472a4a548c3968f2d0e262f7c02e8b8304f619048a0856320da0554bbe824f2c92497426d84e12582392486144cb9c925df2244c72d068e3cb402695231de6230c53c871300ba54945c1827b0c8232248a0440982fe1eb4358847329150136026863d0995048e2bb9496809b10242af83471e0e1864091804d0de218f424489df0f5a05fc6368cf10a0e0e3c05f82c48a0f1ca408a8a6e8913102439683471e5a3c1c30c913310fe1bd409181130e2a3c6431a8119009a23145cc8641237a142424484390ad245045b096492aa20bc410b8729022e0b62204c72d068e3cb4783861922661bd44618b070246044c38a8f19009a23145cc805d0c8253243b283212aa21ca431e86752cc22d84885964882473c1c3968d531c7e21fc2048005028e1cb4bbe901b1e0e186489986f5118a216c32094c92b9614ccbcd81230c5e141a71fc87f081200140a3872d2efa406c0268f070c326024899925d0dea23345c688c517320d1c79686410abe4d1478c85610f5a05fc8a08b610a66))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x24ac2e1418389d21e4438892670ace060a411c1c5001220d4491861b297a1e44622806d0a36598c18e922527a2002c2748b3309a202bc411962a966752f43c8966304de157c2b392671a75146e27482592bba15bc28d492b87523ee2491c791106a002431383c3188a13a400588fb16661c4c5f4892b13e227ac4ca89ad0c8609c4491492b8dda13a4b17831d2786038449589b497d3272c4e190eb13512cce3c88009106a189c1e18b3311f524ae935898e92471bb4389894b135a3e1c491483580121e445a88e470a46469441a88fb9486274c94986ed2ca920d63c884e9019631140048b511c8e1c2c8d2800b0a464f0c47d826d16661c4c495883513852cce4fd89bf05ca3f52495d3c30e261bb4284892b135a263c982926a92571bb438993c301c2252ca1b8923ab8e31c41748889172a2c1c4568b3922a2551247dc26d145e24ac4da89f1145a0386389831d2c9a29a2004cc45001613a466d80090e0a4694070881b11f6248c2c58aa3a9861342491c4e91036025465648fb801213a40058cdb234a03842dc881b2d5d03862748e4716a21e4403680e10ace1ca40c1d6230a7a06fa070c8fb27a22a8c933895f2bf6060c887952b2eee49f43ee89c32c4e433c44b84f90f6900262748cdb004a311400580090f3a1eac37f80e1015e0304454c613188a1e4449195fb0f22184cb6c926712be4f442e08b331f1a3dac4ca89c304e222a2599d3d115462ccc4c892a713992cce9e88aa3063a060c5f4495f935a26dc4d4962f2c71248e3c88613037e23ee0c1895e9153094445488210abe2a7c5d0921e83074f446c540e197e61342004c61309d2336c0128c4500161e443848f7f1e8a4f440708b9709a25db426993150ade2f1c1ec89230012060c075858d1f722ccc2f288fb03b21d6c4af8d8b8c725a32599c63516c6257a004cf450c26002c3c880f70b6e050408d80090aa201b459986352c42443c18c82da9667184c2f282d127a20b6cb4683190c72443a491c475085e00fc47d40e189d21c2462280e11246157c94885b508a2487a491c4e90e1209b47a28f7f0c261e440369757124626dc4d489bd137e1c4cb1c49238f223dfc00584e919b6184c7a280af0e1201b4bab826d01962ccc4548a4313f628dc4b78a0b134e5d0c172892303e220744108d0906362e6454f883b19064aac1b38e37024a39ba454d3d11b1622a2599c613138626444e692a713a51e463c884e91cd2378c3848373188a2ccc0708e5a86e741a41b94e5b8ae2133c72d9290a1871f1427e8f1486e7430c2b8879109d239a43848aed1bc61df43c091e906e622f2861ce6909d21e445768de30ae2430c94791df1c1a4fea947c5711cd213a43c88de3188a096490f92c508a25e8a861c4e90f22430c94752c1aeae01b2953c63929054a8e020926f0b5a10ac25b525d8236087a925c9c90a5a271a916c1eb291139a63c884e9245a5fcc92585711cd21a14341981f28360012734c79109d248b4bf9924b0ae2311490f845f1c1a39a2925c5710d0219fc35680050b6a05740ad8ea5174948b63c891c500d9477e3c1940d27b5471639391c1999a1df41a08584a3631df4ac78584a3071c7c61c982b254d434e0bf8004a1871e44393833f174943060759504a0d31c9c0364fe1a87625d413e89a89f8f0e5c7ae420f82fe0e3c1c98303041d3e0e4c08089141939a63c887091cd2189cb3d922d25220ae40c44f19a17a0ea449f90a721c93c4e274903e9de726d45e19604870f272c48080d1070d39264978de791ce225c8974d9ba38a1e021c3c349139a24bc44b88e7225e0e1c4ea492f972a2d4c2e1873507525d4a41ac0cb056a42244974509940227ac84489ae89971ca46cd4487a0da07d2068c0d124b909662b991de81a304a4a91872d01a25b2c2848f19090e136426d92c108f6132c77d944704b23cb2265c72d01a25b2c24384db2582138486185090e2a3c64094952300ba230c5c48835160e010c18f8b1d0eca59242b184ca890f14243968f1901a25b2c0949523090e1bcc4618b07106a0c7c5644835890e04a4a91872d01a25b2c28487151e32230c583804d00ba232c54f8677118a2d4c3209141004e0b9c6928739258214cc23d87db09c64dac12c8de68a131cb4089901b106a0344b65850909c231ba284c5711e0e1e54026872d01a25b2c861850909d65af426891f70e4e554271fc431232920d639688351c7e3c64089977d08f2138c9604e3f890e1cb406896cb00ba04a4a91883509b21bcc4658a9f11862c1c4628b530da6190433b8e3f0e720b9c8a08043154938fe39680d12d96121c02e81292a4620d426c86f311962a7c33b88c3160e38fcbbe87330da6392446787bd18fe430c1498de7294e1f6c636c31f2ccd20d63968f07106a14a46368e491e32044cbbe847925824a8c8034e498252548c39680d12d963cb4a2388c3160e32942434c6d8e5a0344b6581292a46392496084792efa31fc2b390c3052631b4aa84e49aaa2013439680d12d9611dc12c86f511862c1c4658a9f106a14a4369805d090e1a2478c86771c7e5df439496230abe379a71fc6d30252548c02e86410a6613e43b2831f2281379e39680d12d961bd4243805d1bcd31b639680d12d961bd44658a9f08ee017424384cf079217ac331911d0be63c6241ac4770da61cb406896cb00ba) (ReplayFast.packedGroup 6 0x2d4c39396a7131e316454e80050346334a62cc6630cf23162669c68307ae183c36e85b9136a38bc2968e23136131664dc8bdd83e236525c5c5851b3517e65c5871f0f164ba45d485f924092e2e4d6898f104a26a4555d2bd137d20961b989bb18aa233c5fe47bf93660dcc4dd898f135226b4b178113137e2fcc9828975135e26cc08989bf00ba24fc00e8dd709c2230c4668b07171a29c433a8765029a1f6a1b9c3730f2226fc5c587bf1366483c15f8ff309ca4b523dfc2bf06e61e444df89750f7e5dc44dc47bf8d261efc2728b4707111efe38d84f7135e26c455584dd09d22d1c38489b50f3a26f42968e2486e71efc27483731bc626fc7d28b8a8f7f1efc4d8898f135225d44d6962f136a20944d747bf9352263c4d6962f057e1efc272870b0e121e9c31347bf936e1bbc4ba89af003a1394ba48b4d20d6187405789b917ba1efc3fe4bf38eba4c145f98ac311d22e245fec9ad288e26a25f9c75d14e12e2e3ae930513521bb44808b8b07922fcc4db91970be52fce48089750eba4c144d6898f13521bb4bb889b9135e1d8c99488ea97171d7498289a90dda24045c589b717df46843b1495f8eba257a5c5c75d260a26b44c789a90dda5dc44dc926b136a184cbd54a5394a614b49538a1e94a74a9c50945fb8b7651ba168c3c924ce008c917946f1bda245c9e882d1148627ec4df8a3d146e47c462d42d19d0a02bc93385fb015e0b4248bc6130b722d1c9a195d1057e067444ac18d03950b469e88bc700b62fbc0d48895298e54b440f862105b60b44be04895a92a59a4b3888e91c2e52122fdca3b2526274c3768916871311ec0e284e9038e0e242fd858b0a9e154c56792eb20a240ac25e45fb838e0e243ce87ab08f6071401190bd218a3f145c58397078200fc93888c729aa41acbb69343112a186c0ce81cb1f6a17ea44ad0bd17160e5c86281c5038e0f04a6a906b08f65db49a183890f3a1e442748b9724ce01d420687ab112a2fa44df48958f564dcc567855f08f65db42748b970f3a22543c89267218a020c85e83a914a5225660d8894971707140e390c5217a0ea41c4879d0f5611ec2748791243e134c99e8b330ade15cc933803d027e001493b919517161c2c98f82a7244a2fa4a5e8bf3280628b25f9d4bd1bea4c8a5f4ca4313f628bc8758a3c97171bfc5c591eb00d92e2e7e286271f925a442fdc2db00d90e2623d81c509d20e2490f84d30ae617ec2d29277290117ee23d8389243e15cc2b78005267a13a42698e510e12071c0e287911e260a9c12d86270bf614a42a7926f0aa615449338b33097a0ea48ca8fc9032e198c0f29635278619649d38cf503be2c8c17080a524424f2c73f4b339282299a2fdc1c509d242f486292590b6e423caf7438989d21c24728847b038a17ec1c48f13054e0964313925907ae0f542ff9291000a02ac266889584d60cec03645fb88f613a4816438989d21c24728847b038a2254881902b2ec200f401f908f08560f5c2fd85ff254642742b993e307122362529d3c31716294c5168a3b1666274a5c5c99d13422644599c6ed2031294e3c88a53136a272c68586ed0ec244ec4744a538b86224c54b881911ba1cd49f0812f04563c644dc489589d21c2472881c708f60714ba484b70c360f5c1ea82bf29aa5454567800520a601b20e3c47b038a13a40e38e510e1231645cf82b30a9e189c2d2902b07aa294a2d2c47b09d2487c269857324ee57141e084bc838f13a423d8c1d038a008c2d2921f09a615bc2b9858b19a600148629277053a08545e181c70c4e06849c29509245a183a0e3c19b264e078c0e3818b00820edca3745a58f3a22542d281830f2213a45e1879d2cc64f4458988bf04464f0c77988fb2bf62ade5f6892f11cd1696274889510361694274881b08f6153ca99489589d211ec44a84bd096e49bc55b8627171601b255bc3d50135225681583970a9e169604d90c4882b1e445058d57134d0716274851b17d60ad40e2847b22f61dec05085a50b16153c9b89560838b146c0e2841500da5f7c2748cdb17d61e7415a800b0f22085c8c78894925727ec4d39519146d22560df93d12d1a20d69e895fb292a207ca9b883f156e07c46ca88951e39207e40f89c313222734a42919916b1207e40f952b063a38a43ee481fa92a18e4b3844158a3646e42748beb0f3a07143c8806d2d4a207c30d83c311f6105450c8a9528d2289220ac81f0786146c8dc861b09d22fac3ce879100da5a9493381c5001620d420a89ed138e1bb418e960c882b5a944959537107e14b44e49777082924ae3218e2d11b6387c599892b26c62712599cc8513d524ae3768e2d11aa2c1c491c31d1c2120d6b5280cb12b627c49e5899d1396283c50d82770a5a3f2c8aa8734903f01b4b52851b237213a45f5879d056a071400580cb0f22189c359968527a2598c41a94bd2dba0c7440f8923144e286ca02852d22aa59c2491d6a524ce002c42683af156e314a41ad267148628bc54a8a25104714b4629481f8f3a13a45168bfd1445146e2748c45001220d428d879d0e1259ec7d7881f00da1e7427496d50a961c8cb0f949307aa133c79e94d9074d207e3ce84e92012154407585b7185e42f228dc835001231140e2800b0f22248c30d922500da146cb318823148627ec51782e504de190c0c18a69103e236c0418e1f1ef6)) (q (ReplayFast.packedGroup 6 0x3ed4608ca3d19fe27ea260ca19098237f45b184ef0f3a1544be391f50e11120624084e92001120620a88db1c3e28f45178faf1415105620a8c111ed510568168c11143213bc51e8a43082a26fca5d89fb00061eac4ea870515da188451b93d1134e56b4138889f00125d2462a8480882b28f452186391822286427785f9141622fc4fd9001134e105467f8b472fbe22bc136898d1002343a800c2b31dad10566088a1909de28f452188bf13f618e42fc89a72bf633fc5cf88af1002071420a4ef396325aba608c48d18223bcc521948d200240b6bab89e8a00328f451786372e0e26fc5058be9038a26325f4c4dd17d13dce5a8879d1ee628bc51e84e917363dfc38489bf131a0ae49b289a69ee7184c51b89011e264eba78ccea71e262752608ca3d0c7212344808c110e693bce089854b148538fe2dc90aa9bb70aec87d4d158dbe16f404d89288bf304645a885f8999f13a45a345f9823243e43c885f8994311ec2728cad1c7e12f25c0d459097917e65c085f91e3204643318fe51942290c2748ccf1ca211ec1c485b91e9a182468a8acf29aa40a4168807b22ce173268ac58b0ae64b9c8628c1b033a026c15f4ccf920204646508f19170234542fc898d09d24cac4d38a1914864ea44fd86631fca282c66785b91e9a4ca430488dd2f22311439a93370a5a2caa667cca1170228645218d0b182248525f4c089199d17e608c8e47056a3c6465089010f2226fc2fc8be89a2b32847794cfd8e4e5f32650c6670a2628ec5c0c1191c8d144e2898ecf0cce48343ae8b81241e0224052890100da5a9468b84791f12137468a4b818a263b3c3ae8667014a483400594950232198c4808ca119fa16e46ed8f732a5a01b4b5282171a2e57dc23c852d21f22e047c482370346137462281e717ea0b6c3b290850abe5daa7b9c1192fad33f6a4a8c430eba342c2898ecf0cce52547c483af241a137439693c31942029408c86631202268400e85c311122244583885507de0f243038b510dba55142af921e9943046447ec4e9178522a60418cce8a2704642898aeb1f0d144ea4a875d0232198c289920f09ca3f9423d97e7071216e42e5cca10b99144e272866706aa1d74052896302321c2c28982a7139e54b4871451386aa199c08c870b00da22a4172822300160afc16885ca819b0334289411999fa23f408c825700d93306a3784d284af13bc3ce87090aa21c8c660914d04ae12e486092c699fb33f408c854b1a2e11e47678477292a3e243ae86131a16186c333920d134200742728f7324da483a68bc667143d23f647e8cfd0eba199c05248fd99fa3b3c3ae94950c26342c30d81190a9624043338963241a287c4d08a0518c6426426e801d075e213c31f8d1711fa14bc8004f739f3a046267ec1190cc633f47b94ff3812a03da7eaca270cca28a27b9ca3d29e2184c08c854b1ee652340e295bf1f3b234c0364f73947a53c4309838882333c643098f7302323c643098f730226342ca988c71112221547b9866709063c6430d89a1140a483400e86130226342c32c921d0ace487c76783c91f393f2e1d784dd09413ed627788be9ee71e44a988f190c261e4468593c31ee6287c9098791147a494c1c48a129ee73c6430987911a16199c5128f730f22282c46d8e1f1f5f431c7b54f738f2238bc2968f6b8712286278ccf19292a19943c88a369e335254779c791147939be2e784bc9bb328d43328a3a982314b4ba241199bb2044c2a5865902324b5423e8c11096d37660898d0b0a52044c51e854b148624046ec4a6194c238b2734d477146938a64e793b11ac6273270bc4e9090a487c26985732b892c663098b189beb020c17089309b37025c0404d8b8e32199c8a44d57918a2d4c9f04d3b85c22a9a67ac0c104b23d9412a856f0009316e18382130481306614a86f6922f24f471b8f8b20b9172e48b85cb1475245e005879d04ae1c8c03645cb9452240490684ef207e27d4142879101a232f446d8e1f1026172c1d489171d7a12f248bc0a508ee1b52454c22300165a943948c1885a3139423d88a905a2042ca6a84ba9153139423d84d109a6117445483bb077a41ac01193150c2650cc62d84bb013201d4020976d000a52d448b4c5b8c264ff2454c47b09ca134425b93fd0fbb1394309974885a311ecb1f80af0a520eeca3782d1115227d471487dc915318841b989010e5a316c46d8d0911521e4494342d18e5a0b423eec5c10fba3daa168c3bb0a521e44937855327fa0b449754b7197fa06445b884bd0486336e1dd97e697fb09145fe824899a71c6c33785612991316610f8d50926308544984b5796ae1bca5fec6df2f325f9a5f9cbf312332ca4186891897e737f45f98b6301460c3c25f85dd07765a225f9c82913ad24662ad8b2916c6064448c82470dbe5f9c555c3bb0bc9246659481910ab62d8c25a8825964217923dfc03f0caa3dca2fcc4ed22e600221b9c373137617e441287bf137a0dcc4dd85f9136e26a44d6962f0e3e433433189ab23821e248f94825937e50445f947bf86e626ec2fc89b7135226b4b1793c111962a7c3df89b302263c744df47bf8e2e230c58389ad0f7e157c2b88bdf137d1efe4dd88cb153e230c53c89ab00ba093418c8c490e4e24643c245f9935226b44c78825155626ac4d6837313761efc2fc89bd17fa15c44658dbf118a) (q (ReplayFast.packedGroup 6 0xa40218045004e06bcb30806500c249f463846078052010c0228027035e5984303806500ce3e443ff8801172a22bc638896b0072258c2fc86370d35181e0228029004e010c0d7966100ca019c303861712c617e431b8ed30d35181e136873f0e0d06be03280610c0e259c34e89630bf206ba39fd2ab0f56252a34ec6072ee2259a303caf50c0e25bc145827f05220a5449f89431296498449b460780ca018430389630cce06ba303caf50c22034c2dc826d051609fc1488295127e250c4a58937032230843bb91bd187a1934303980f0bbe090c1cb809286df56e40c941af835e091645a901481a709144b380d3127e0a2cb76824512ce034c49f828b00ca01849a44245848a25ac01c896306de22bc70f83571b3e256c2dc8613183e178432a86130b720ea48df86e320be1cfc26c8704848b034c49f8245228224047b4894b00ca019c81d89630bf21a744578e1f1b3e256c962c61316a14506138828912860f0c49b503b8c2e01840318f53069224dc4a789530112137406d87eb162a45dc4a396a512ad3da6172828314ff29fca534245808a010c01480270c6a45042dc86130bc1034e7b4896701a60914123826d055e0b844a594a7107a36fc96240d39ed2259c81d893701a6136445f977112c60dbc457880100ca01848da894a81a73da44b380d3258b0dbcbb8896286df1a4c2fc901481a740ec49b80831ed2259c0228029004e010c0308063115e22b43f68b5301b6034c136827d051e02bc120894312962cdc170830706de25ac6db8cbd2cc140ee7b4896700ca019c15a80a12ee2253c4a989630bf21a7c4578e1f218e256c30990d69ed300a40218045004e4b14b30903b12d63da496dce010de54b1681d896b1ed24b1486b826d15e94b1603280670c22258c961c6391f6940ee9618f6900ca018481d86f2a58709b41488241060e252a7b4d2c304fe0a4414a8943129624dc9628f68a5874b0c962c94f24eb136c2709274a5874b0c4b5824705c20c1c4a594a72f5e20ea961c7150dea23145a9824705c232f439b8ee912b618d47358962a5831c5cbcb52ab84da0a3c38584f5126d1ec63d88e84a51f0a2c37a528780ca01840d74af58dea2bd47c8527d9126201c0d7527592a6028449b527189b611ec4a94fc79f8e49d2936ca4327f25b9a8b0c21522c149ae156981c979b0aac5e64dc3840a01021e3c4df1b850b463ce870683630f1c0d882d09cbb177c2f083bd031a397402041b189de4aec0d852218cb6193ca7e521589c2504c60c40f5804a03d2902c1871d7660728fac0232cb53aee2388eb90d963aec01786a4a3e3088c14592ff04ea270c49294e6a3d3082c8efc7ad12c1470e0a184550b6546663ca919909c61a9cbb151c188e25a4a8d0ca0f0a5a286a8ccc7950ae21df494484e3166a11ec36b9763099e12dc0b384710d6a5a4c5e34a4b89d6292a257c7950d0216148c7867f000a178425785e4a32f1e543c188ef0aee11c4104837724de16ca3bfc77f0efa0cdc2c2518f8dae1e02257c79502fe5edc08986af0d5a38742d985b5095e5ee28bfc61f22b537de1508335181637dc3c186db0cfe4e828b3d699286539be36e8e6ea2ab0ae476b51518c32456a5dfc529177d44ee299979aa21f080c3d68187303a0e4c0178e86a19f00fc01d855ca1835f0c39a4e6794aa399cbd350698ce63a9a82ec4db141540fe10f82dca05b275413f89a68e5f3d7c4628b990516017467195c318c61cbc1134fd9842a4e5a7dac6f31f5f2bfc3504f938bbe599432f4f7b8b76024a7b9cdfd1232028425f4f6b8eb63e4c0518b629e33030413581a11e0a001237cd3850df20992782c4eb188a096277fc1270256036a6fac09509792a963208aa49be7076409f804094c31924530953a9a1f21345114c55a4ce5a949da4be785ca08b25d1cbe724a52c4604c84ba8903120477f46b181422dc22a5d1791bea45da165c4e51be61ac20d8cc55147a00e43d38a43078e0d2427781b1173e3b24165847b0306378c60e8a2f07ba16941e48f05112e034449743dd88e6152a0d8c9a7137e315451e83c72fa61874517834909de1e9c505870904da06c44c69749003a5eb20d8c3c708f6315451e83492fa6187451789a7141613bc01c8a430f4e3d0c7a289fb13aa0b948e18b110ffe225c0d883dd1e090f1e62a8a3d0f4e13a45d183c7037e523462a8a3d0072499c27487a71bc628bc54a95bf0b9222247a293d118d50f1e50c8c55147a00e452181bf144a14b4a469267146e13a43d38a0b173e27546a08de3131a2a541e34c558d260b42608c3bb013524ae0bf948a8a97153c84e44c185ae0cf419d800489035a9493344158dda0c74a5d8be71c1d0b4620a88db1c3e28f46cf8a2f258228f452186390902105446e8dbf11b634b42fc84c10712146c2a5892b05a230444d342d18c260b42495c4810982240420a88db0a3626fc2fc8d2d0712152c4fd8a4305ca28f4495862105a33f64168454b89d21eac5768f19146d13065218481082a236c50592d5144a28644df88671ef600248bf898c8903105446d8e1f090228bc7ce8c7114851206260848d0bf2105446d8d2d11ba36fc24089a7141631542a5948d100228f43ce8f731a8227ec633898c98ab28f4521863918225f5c78c8613146d130651e8481134e105446e8dbf0bf228642608a430c72) (ReplayFast.packedGroup 6 0x1c6c4ab47d3811e250c34e806500c60c741b241cf8d3a1bec4658bf920be0ea44a7806700c20fc41e488cd171a023c4a180d31276018c492820b0f5a24dc01180db039e020c155893f0fa6022417089530722138c401858d0971246e0218045004e00a47b38f9112c6253c03380610d3a1bec4658bf907e20f244668b8d11862c1c047894300ba1bc4069893b00c601f44ab8c450c3e59841f9891b12a6157c2b884e312de134c38d80af17be1d9406c894b0632249449b4f918d3a1bec4658dbf0cca4052420c4f110813da648c84bf077a0eec65a96889237253c34e806100c6019c1f983f112a60f24401847b09ce246c26b4aff8d3a1bd457f90149eab18dc8564f0592de251c732c72717171e541a3c3471cca19fc5c54ed386320c744a3896f0e4e1e54732956e9c2f2c8425f4d598d3a01940338a57119636fc6ac4dab9642178a69fc4db129d2e1e04789430d3a2e1a63fc69d00ca019c5804b87a88e2e1cab34b018cd62c0452b4c3fa58e380a60fc78b2da922d615b904c811f1a740328063116a252c60f86f7119a233c5c687bd06ca0c644a3821b011e034c49d806100c6098c13582a51235023e0478c3f12c5023e0218045004e00a4069893b033e3d9c45a894b011e24fc34e8c1f0dee233c3de860712d6232c54f87a10a3245744b74c3f80860114013802901a624ec0cf8f670d3a307c72986f6983f307c45a894b0d3a0174069893b018231fc4ab8c451e0a57742af85710ade25bc002871b2baa0c647aa95669843464c371491b815e5be245ac0d312760a7c48d88b5187e034c49d808f127e1a74030806304ca4aa4057893701b22e3446694d7129d22d6069893b053e246c61088b4987f086c4a34c218dc2307c26c80d31276253c26d8cf512a522d6069893b255209941318937018e066c63d84df2672254a3efc05d0cd62c2c52b408f916a1a7449b806300c23084069893b011e256ca38808301b62e344668dd7129d023e49b8c210446092c34e80610086018c013894f07e61bdc4668b8d01b2023c3ef80b487e71a740308067075e0fcc37b4c21916a307e49b84e1129d1ff66fe87fc9263447c46586f290a3008c61f469d84da0174069893b0d3a24c44a18275050209ec49f89371296061c428820b0f5a2494935831905c24bbc18382f108e625ac57a896f182a16cc2af816b2d02451c1a94c158a5210d46d5893895eb11cc3d698130672161400285b3086a2302428c96315ea25bc032806710a2256c3a492c312d52146032806710a12bd64b1866700ca019c60f49318d3a09b40328067126224dc1468293127e252c57a8c1512c6307e34f9703115d305657a805d01a624ec3d68569182a25bc4b586f302531c4c3d6820b118a230c5a98b070ec60c64858838d05c23b2c0948b778c3e2ee257ac0d312762ddc4b18663129e085457a896f00c201140218029004e019c37988cb17f20fc41e496070ce23d9a60ac7ad04161cfc183818b1986303e5928185157260025bbc0d3127608543318af516df199c4b74af58f320cd44a6906492631a74069893b116a24fc143894b030e24c44b186f3119636fc80a86630cce25bc3cc8335208e4192498c8b5127e0a1c4a580d31276249448dc329128d22d606996851275214631b8fb48ffb02848f3469d81a624ec34e894b052609ec143893712865a1449f469d89b209b4069893b129e49c427084db126e254c67a894304ea24fc93a917b183a153ca8e4197a592251a069c0d312ce1a7414a893704fe250c1458197127d1dde10d92be8e7f085418393968d3b034c57a89668d370a5cc0c4245842a4722069c0d302671e444b740d380860114013802901a63d9c099896b0072258c3358d3f202904ce34d893f02660194030824510022e6c4a581c5236a24da122c13312c6019403382448d3704cc4b1806500ce09140218045004e00a40698f670266258c34e88010d364a9c82047078112137460a469d8fda018403184d909da139449b89530512590a303c2e5294d091645785f90d3d04ce099894b0f52034c0318245127e181c4a7869d20be0ea47bf82cb126e254c0df808912ae30548e691768d3b215c40392868d37019403082710365181e0218045004e00a40698f6709b250244a186ef127e09c4032806103661ff456e8a7904a202bc6228a5d09a509160998b9b129504ce122893f026609dc4a1828f126e065e13680d3035646a2099c245127e010c02280270052034c7b381ab032e529cab382e10632251c0998943063a303c4b74133842e24c44288b6f034a56d4a6a805b09820b6c3948133023509161728283294e065e41d88011f21034e0cb8607127e09144a5869b12ce034c01c869c81a71a6c4b385f912c609144a5860701a61b6c37086df035606ec4ad8613128e38847e3821e8d3b25ac17290f1294d091612289670d37065c57a4245832e1a6c4b185f904891a6e06981ab0c2e5a8c48d821f128d09160328061048a06ca303c0d3042e251a0d7c3d51c2d065e06981af127e08544a1819704fa24da0cbc0d3035e24fc10a894304ee252c0cb8b7712cd06be06981972282259a0cbc28b04fe24fc10a894281a7011401480270086019403381af2cc2034c4b186370b8a2e5445686a081a706bc06981ab032e1a6c4b581af0c0e259c57a8291052a252c47f89368d37)))) (q (q (ReplayFast.packedGroup 6 0x8c0748884839f0aac30f818f0416074418289030b76449c0498022832f16ec6fc4133956a17c2070c4e92f3d034e2dd8df4811f211431e83b280cf13ac91c406580ae0164260835080c7287c01c8a2080c3017c41f8a6b2341017eb418e2c808b178c1cb892c8087161497d40299512009e0218045004e00a402f8f6700c2259c069893b00ca0a9c4a186ef00c625ac578974f2cc2254c0df8957128e5c2c31a8be1129d018e069893b00c2259c03282b3127e0af449b826d00c6252c1728607107620e44098b530452315c0418953195a14a439c8c9925810196032806112ce010c02280270052017c7b380d312761e443ce87a709d225bc4b589631dae2134b30406580c22ebc4b3406380c2259c099806112ce010c02280270052017c7b380d31276018c4b584e91726003cb30884d12c5018e069893b00c2259c15c87f080bf019c02f896b01a624ec03089670c3613a43468b13128624fc031895309160d24575847b1bda258c4a5863901c1018e033806112ce034c49d84e90d1a250c376861b162624fc02f896b0eba018c24680650a5a255c5cb96a5015e2d44a63894b04de093a032c06112ce034c49d861b09d22c4c49f868d1286019c02f896b0e262d449b3894b126e0224b5d405f80c2259c02f80d31276186c168405f80ce034c49d806112ce0194031826d05660ae4153893f1296250c18e86ed00be0d92033c0610266259a030c0290086011401381cf2cc21a74069893b00c2018c37a88c5119a233c5ca8b53171a1ef40338963128e065c3e9894b0416023c36c87290e46255c4b580d1197a38bc2e1925305c214a43d6957f0752254c25f8937096e020c26c80da811f1a7437a88c314f2023c4a1805d1abe034c49d806712c61a7437a8197119e1ef43e9894b0416251c226896b0f460bdc5428390889b1a740148043008a009c0e780cf2cc106a63d683910d9605fc63f41978d3a1bd40338963128e233c3de896f0e4e20dc4a58b870632065c33c844c832f1c9c0cb869d294e0b8404781a905ae085c479850e906f25bc393802900860114013869d0f2e3e9c1978f671aaa4332287c93f0c0e25aa033c69d0052010c0228027039e598437a88cb1b7e01940338d5a889b065c069893b033a1a740328063089a0c641b2894b065e251a226c197197e1e120e7c1cf12c6010c0228027005211346ac8f66889b065c04789430d3a0174069893b033a253c37a88c314f20944057844d09b249c463d84d0889b1a74069893b0b72143c37a88cb17f21854226905e8a1f18d40e789630d3a01940338faf0de90fae33290ac839f1a74069893b039e254c287894b07d618d4325864d0cb625ac38a8a7f05ca251c49f818f014651221f5cf050a1e252c069893b0c3e023c4a18045008600a401383eb0fa624fc41b8e3f160e32947b3450f81a624ec30f8197011e1eb4287896f12b6456c75186790351256e287896f039e254c327926f2331143e0e7895301a624ec30f87ad04162ee41f9896b011e250c34e805d0e26143c31a865b030a253c4ad86f7198a230c1708a792319256e0e7895309c249c49108936923723144618b53160e3b2c63a8eb48a1f1eb4069893b0416065c8ad8eb90d9a4784204894687e7192c53d94a4839f1a740e78d3f0ded0fae047894300ba1f4c18e805f80be20ea0e7c0d31276187c34e806100c623345c681cf1296082c3d68bb9128e3a54964893f2afe24dc04484df01b5073e46787bd0fa63c120cbc0d31276065c0e783eb126e13ac0c383f308f6143c30c89631f222dbc57f450f87e611ec1f5893709d6073c0cb805d01a624ec40d850f11862c1c48d895b1eb616e4420866312d6251c62c949312de1c543b1876106322a362af8ffc9237143c4658bf9032e0fac49b84eb01760f241f9847b129e018403383ed07523804587896a8a1f1a7437a43f3832e253c34e80d312760184033891a87d7065c4a7869d01a624ec030806300ce13841f5895307e61bda1f5c94f09c2073c0cb869d00c2018c033847b09c6143c46588cd17f22e3406d80d9010602bc26984d107920f5c2b983eb000a251c1d490530971143e34e8dd6839f253c34e894b039e24dc270850f1bae1a740308063119a233c5c687bd01b21f4c0578b3512dd143e4a7894b039e24dc2708197011e1a74069893b00c2018c03389532dc20fce1f988cb119a256c5fc8b8d0a1e036c1e4808907d64d7c49f41cf832e253c34e80d31276018403381cf1237254c26d83f30dee256c465850f17f20f241f841cf89d6023c4a1847b039e0c744b789470ae21c9cb5392fa839f13ac04789430d3a0174032806306ca20ec41b8d09160e2a3459a84d11f8e25ba0cbc91b032e2e1c4a54197929e073c270893709b6254c93884d90086011401380291ece061c0cb8571166a3e4491c8c0b017e31fe2388004832f034c49d82b7030e25bc63f8963041660740cb8b018a9e415a48dc94f039e138449b927109b2010c022802700523d9c04789430d3a0194033891b12c63b4c4a581871f222c044b74f918f32396a769c08f1286246c4b183190d3a019c18e896f128e15c497487270f0a25ac33196d292370c64069893b124a3b4c4a541cf8086011401380291ece3e444b1891b1e0a3e444b1869d0df6233c3de88c3160e1f4c4a5924d039d3f1e2af85670eca) (ReplayFast.packedGroup 6 0x2a845e44ef38de2000c5e44b458de22d125e4ca211efe2e6c5108ef51e262f225a2ca210c26394477a8613168a2bcc2dc8ef29b6f1bac3768a1d13920a8c6db50679202288282fc71f0f1a417c78f8ba9253a56bc3c0505f8f1a1c7c3aa875320be0cbc4f2505f886a155c0af904d8e3e044ca8182d721b6497205bc17d016e03da109c5a70b52084a3dfc3bd0f7d382e84e81891c161eba820ca7b2ffd40eebd994a4a04f5d2c835501d90961f5280ac45d24f131eeb93819d18f600149178ace9fcf55944c54fcd8db62ccc8288da307b13f1e14e819121da09026a9c4ef1aa53efe45788ab1f5f34b4583912e9f4f37f42728cf12f3e3e2c2dd83bb1bf25d227c5c0ab28de44a27a0c4312056169279cc4f3056a1ac2681c63713e133c668183bb19e1340e6818cf08e9b0284594874d1c953cce13c96869e0b10ccb994ed389c6254a761c47b1fcd3afe3328ec29d330c649e64e8b842a3582725c2b126611ac66fe86b09c7f0c1c5c24e3786a2527416b4dcf8ca62ae405193d89b970c1c053839b0eb61b6c2ac82329b330f547a54bfd81420ac40c78bfc8f6f0ef43db4d8f89de378a6adc4d125f24142699caa31a7122560eb8894991f02ac12d808083a700ec92f81d31205308e0c790d1056637142598bfc96e311ec050829b09ce2dc25f2c61f05322f925f7d73f2731047e271811e979f028c59095a900812f064b5901c9663282c51e898d18ce269a577ccc70bc92b4e5fb91bd24360012424caef0ea6156453d48378e46464c71045f5afce2b4a235c9b3229627721e6c4430cd61bac1e6846b15ce212445287c51a5a2e2445690e888d723a42fa88ea88871c6433586eb28161d8447488e71a5a1f142f584431e290f3638c866b0dd60f342358ae71092229c3e288dd115a1cd441b8696909321240ab896f0e323c546c78ecb0e6a04bc208896688d7239c4758b530f8a36fc39a8f150d2e104423543cd90ba0f3469b48498e3219ac3758bee879b21244b58157079a4f32551c5f928e921c602d829f256a2f3a3dbc64d0bcd15f60978538874b04bc55a4317a0ce289a03ec729022a01f410b82df02d653345e0407d822a01f42a3856729fd01f608a80570e5201f412ec47d0afa0974975407d8f6e01f418b811500ae11f4394857d29fe149c12e8529074a388402b857d02264ecc5988803015e02fc26c88712dc223144618b5314f20d344de92932e6d21c6a1689d1147e27dc4dd8c7d18451ede1968317022a11f439487b72d3a3f323dbc729065a04542a295028c7f18fc438434d81a21cd218bc21f022a016423e87b702d63a2a03ec729069a01f474783bb0b760d3403e81150e520b7c10b8aa3062e2f02551c7292cca372c551431788fa1ca495c8fcd097e444c20092c7027e4b2418b434d822a11f4394834d25722f047e6816b099612fc7478401008204fc889434d822a11f4394834d0776087ca2a82de869b1ca408a834d05be1b7c10b96650c422a8ea2785e503ba0b6a03ec729022a05ac5e0847d1a662a8c03e847d02ce323a699c72908fa5152647c72916623c5c1ea821e95470164b3285bb0f6d29b63758c8f04c91de63cb83350f05145e320896285a73ce44d195b313a104161ea809b07ae0f5436d86d90dae29b4b4986130c2a0414a3794c309922dc425e82c7077a176ca17410587aa29b436d86d901020b4c08284bf026e145c08e410587ae0f541de81050ef129b636d86d9245e058c0404779808206441ea86db0db21b5c5fe824728923da4a1781dd03f23f8caf986130bfe1cac5368779058e139c55141058db61b6436b8081026a041412385db2d25323e18c8d3285771eac15d81872afe1bba41fc01d04fa323a093c27d11b61ce441f8127010e55f263ac87311b6141463a85029ab328a401c8a2c9aab225c54f8b5311d634944aec93d0051009e013895c9a7f009c9bc4aa5804e2a92593c027164d245e01389168d47009c3514bd9804e2f62697c0272c3132fe01390e297c7009c5f14c97804e586a649c02719252c760138b1c98ff009c6974c75804e542a438c02710e11ece01387b298b7009c75f4b87804e373a5b7c0271c952c4e01395788a77009c29d47db804e1f6a3e8c0270fa12c3e0138fbe95ff009c7c54ab5804e4392177c02705dd2a260138f32950f009c8414381804e0e0253fc027213514e6013853894cb009c7a0496f804e29923eac0270fa925ae0138e368f9f009c3e74049804e01223e5c0270f951f3601387cc805b009c01647c9804e1f224b3c027150d258e0138c969063009c418495b933e267442689a092af187432d8fe292a7042c04d494f804e26d44e589f1133a47f4516404d809a43024a5cc71145a285cbbc85c8928f1a0494449438d923a1c106493b927612da49fd26f218924ee6e383c0926f11e425648f38eea0b6a2f8c7973025097e3cb825f0be1221604985bb03290bb61838c5b2faa1bbc36d82ec90eb0bc410b832f1b3120fe0138739213e439241bc41708d51fc650f852d14251f4e38997948ddf0e540eb97d48d3b1e642b885b08c7b15bc74c460781a2338a2f8cc0b000906debf381b68b070bf4701450f853e43f2226c20b0c3259d21d9c61b27490b462c18874857b1c9c1788217222a505c2c2424f8ade5772074c18f0556082c30f81d10392073c81394f52b92)) (q (ReplayFast.packedGroup 6 0x1fda3d8ca410f3f282c4c6935d134d1c3e79b89e88de30c1c05387588c63154409f81dd1e0a01022c0ca2f1c7628f2069c6dd01a504c67ff8a8e81ef03dc098808088771f34406425388761cb49338a250546288414886f7118629e4583805d063e1d940aa82530546288414886f7144a0c7c462872d24ce01744618b070b0241b43b281550abe23345c689c90c62318a300c4eb0182087487384d50c022aea318c477092a577406a89808b030a8c51082910dee0c7c4628b5311862c1c56186311c5910ee3ed82a314420a4437b88c516a61cb49338a2511862c1c02e876516be28941518a210dee23145a987d088231d543a98b2503b60af646489dc85731e4c15e42a38f22018e031806c83af4eb42388473125600120e3c2a316f20ca43d88d1080c7075c4d98063173627ba031c1e11436018cbbe8a230362071c4cd8581143a5dc450f85f92c21075e03181e12efa288c0d88a1b18e22a5c46e81d71d8e27ba0ebc1e11436018c51181d7143e31c4449881911122b740d882b905773c7450e42b9838e266c1a48617141a3d4c623898083af078450d8063144606c43338d9f11122a5c5ca8abf11ba22b46c58d731dd240f420882e9087622e44b1406383c2286c378806300721e7446982572daa26cc5068d9f1126206415c89ef2bd20bdcb0b8b250652075c4e482bb2b6e26022c0c1e129ca286a240c66f12dd0ae634981c71336078450d82b38bf206ea0e3c1c70c36391c15941c7943a13a44ff81c705661bc4031883d141a078450d87910f3a24040d887090dd619ac15397770ec6160447441c78566071c294879f239601b2159c2b3143a186c24082b9230912061598a1d0902310c4d9448193de20f43c8870f056628740d88a23141a0784172848109ea1a344e497770bf21bb474044818e1e287c0f08a1b144620f43c8848114d6236c4098a0d2be22602387c2b32ee22872159c83d0f2206c45118a0d03c2286c4268a1f0c461e9cb2c8ce7130226cc04484e9001e1c3c4f782a7056520f60f08a1b055e2604b59848b0a4628743118a1f0f221e7468781b0876742f48138cac856731fc4e442af83c2286c3c884ef03620abc3d3879d0f56287c511926713de190c4268a1d21a21a344d989c92eee0b943768e19159a02c459342af89de078438286230711071e0f082b3141a0e241598a0d174e1e9c1598a0d038e5d3c51141c7943e07840e389b30566283450d864307662874245861b13020abc47087bd0f222bac27781b113de1a3414289c92eee31fc0668e188767287c0f08a1b0c86071c4d9884d03621e4c75089ee838f0acc50681e123de071a159c2b3130213d41d9879d1e350ece15989812cb2287c3c881b109ea078450d8a23109a190c50e83b30d1a1eac4e497770bf21bb4b3842b3856626cc41e8f9d144520f64ff84e9056626cc41e81e114365d94b368a1e907b13744ff470189020d32159c08903c2286c37889ff1f0a21a454b870113de0acc51190c700c50ace43388db03c2286c15982e50c4644ac50f470183c2286c04489ff1f0a21a454b8edd218e287a159c86d10ce206446d82af1dba27bc64c82e50362384c58b89c8855f078450d8a1f0c8638b444581b1226e27ba0f0c2af0e021eac4f740ef8c420acc0c7900103c2008c0778d81224e0924bf395e50bc607741dc865e8e031c043c881b08e03226450f97711132287c30e883d0e02288c50e91b91fba26cc1548aa091fb1bb465f48998d26071441ec95f13361c04511875d24ce0abc4c0828f0f4e287c0f888fd143a1bac33588990ec61d8454c8b6b100220f445790a119fe1a7c323896712092a664c0895f13360abc4ff87a718ce287a44cc2af0f4e287c47e8899143923f64af899b055e1e9c50f81f113020a3c3808a230eba499c1aa8a99141a27fc00e84dd26521fbc41e88dd11d63e8c84f88fd13925ddc3768d69170600a247ec2af0e021e9c50f8a99141a288c309895f133626044ff9329102a57c447e89b29533184c2dc82af0f4e287c4af870114460d542778b471532173415f863915a12a664af899b055e1e9c50f81f10e02288c1aa863515a22724bbb86ed143e17e454c8e1095a313bc5a3895f13360abc3d38a1f03e21c04511829d13663b1c46e8dbf143e17e46ca4aa18dd60d544e49777197d257e1aa82af12be26cc71980230f4e07860c78621056607340e881e1193e2b1466595de92bf1884291895f0c421c045118f8318fe272415390f892bf18844af82a71699257e6b580230e02288c3ae926712be26cc61195e092bf26044e482790dda0d54bbb8c4509ca593464947019f3a0abc4d98af113363114036872312be287462689c91c4216ec7c5946f0e01257e2dc8af1188a1b8c03687c71632087a157c2af0f2206c45a28bc9143a2a84578895e95432a845688a1e95431e440d882af13de499c5e48a1d168a2a847998980979313a45764aa197922a8450e4bc9aa7e0abc4f7879103622d1418e86ed12be288c65f8d411365257e2f489ef1336092c378803920ce313403688d312bd2d160368b452eae288a5a2c9c92c6e266c15789ef2e12287c2748aed173e287495389b2954313b457642af8f220abc50f861d0de239445e442af8de22f2455082af16952a863788bc91e8626cc77a899b13020a245a28a1d1de627240d88db70de2) (q (ReplayFast.packedGroup 6 0x31540d8851314da25cc4bd8db3241929b6296808917ce23f64f589f50c721374add483d8f562bca0dcc5b90c263d6c7a681b90089208637689c312ee0b9471a479d863a09bc59c478fa47e225a3a0c78f068f1c9c1a3468d8e821612276c9af011225f2229c86707f3236c1a643f7a1b20d32007d507001e4daa1a5c48d25a9095e18e88fc84234b5415141c7863a11e492241bb92822482031cdcd0856114a000c06d038e0d54027834b0f2206c43ce803911a61c8cb8580012eae095c48085f90c6a018c0dd85a51bda1bb418e821107ee28a49068a0514260ebc04484dd18610fde18e86ed0ec61bb418e88e91a12239c730897f2b222b348ac83f907ee0b8c0144211a2362ecc70741bb8f22013c3ce975711a6071c1aa81b1007206ec410868d13720844276898e90431e7401c85f904ae5d5c1aa8a1309da53ea0ddc0390bf2281450081bb09da265a346c04f0f3a5d5cb858635007217e40e3834b0d1a260c6ac84ed133a1bbe67f97f5115d1a363c887230f3a000403184792e1618d40d88039075e2fa44c390a712e613b61538bae838f013c1a5879d0f2201b446987232e160004bab82570c6a018c27681c713d625ec4d689f1078627b20e3c72300020bdc0e344ed8f221c8c3ce800100c65c2c31a975704ae234c1a584ed0b4b26a44e58977138a0f0c4e344edae16234c1a5879d007213b41368ef70e120bdc8e5859f164a0e5410286ee89db1e44391879d0002018c12b84ed08f2464438685a489db5d5c12b890109da1e440d886ed0e461e7400080632e1618d401c88210d1a428c50248218f3a5d5c4f884e91a861692346c901213113b650784ed13d916963c881b10dda00e42fc89012eae234c1a5879d1c8e13a462286270e120afcb0b951506320cac9a184e90f2206c490f84d30abe02bc6d4876a89db13b401c90a3142513b63c881b10dda3c4c4e344218a560eac23483f708410f0e23c8be8869700e40e242118cce26d40dd89ac82672afc63584ff1b15039623c86d4809f013c50b87910b4a018c23c88210266282451689e704360394108834b13164b5c26e829d17763b6c17c81948697039410888212c3a279a108c04f142e1e442d2806308f22084099821107864b5a108c0e5134a279c2d288210266013c50b9779145a1e445218f0b2ee24f12072c82113ce086c09982a7042213b434692f501ca0d2a276c821054e279c10d8791009e31545218a3527f2311441e84ed01823d8c2af8a6c907b28240998a350f22290c9fc9421042226f40278a170b4a018c23c9779131613740448a750949084641089e7096204cc0278a170f221694bbc8a2d14863c2c1089421146a4fe478090b2842320841539771033e186c41e8023042120f641084f50d1920863c88a4313a61bb4099804f18aa20845168ceb1295208602796df142d169602792d4830720f40ba404f9532139457186230266060c5688a99155a0ecc165804f13490b2e7a082ca809f2b444e98aad146a060c4c5827d076604cc3c88a4313f2013c2a788210b4a2a7c1e48f0295a32a643d38133145a2ab40018d5309de060c3c88a43146a5d241d48dc70b9240ac4448803160e485a55dd42124d92ab61a48a98954300b44304a9982660e220c1c1830a46188c0e241838306279c10d8183055213cc23d8f6314b203047ac88fb88ba099c45fc16b111d1fa693784b88307410c0c18ec913f226944e98a350f22290c3768133145a26f468f936d1411060e82181830c2e04cc3c888fa8307274c27987911bb643ec949826d056a26f423d87911486060c4808b38830711ec0998d45145904ceb848791030628ec5048a43038a13a44c581330c262d444fc87e9134a4ca441088bf17864af44e948bf89d2184c5a885b910365abc3f4cb4704da1e4462a8a432f3e40044e99293261a311498b413389d21e440c18c55142e508451a81bf00c611e4099979f22aa3cfc9bb41338f2228d47349421038a262c27487e9117e27e45508a99079204cc1cc4aa191d220047f34a9989d21e447348183284231545218761128b157c5ae47e9838a262c50489a5003a1e4473494210306285c26e8c55148626f4622828901122a6405780d70fd22c1c4a283c91d36487a4a2c183142e07144c589bd011226941448a0909ba007454c80af01ae25143f74a99830613a43c88c451cd2508462a8a4309a2134c2af83c928c2251651a87911cd250846d747dd89ba2ab4252418394121e44272818322aa26945cd8aeb000607143ee861313a63f844c5906b284200744a2418da62a535473741838f22060c30994212d1a060c3108613038a3e9c36b86db031a34743ee418d88f6139460e829d06d23e2c1dd93088307071454c8e51169a008c27281830b1615bc2b98cad0216140400280750136299c04c83d92ba246ec8b38fcd057e063463d81ca8307071454c8b4d159e060c153829d2d6251ba0c1cacf015e28ec0e28a99169a09b44fc84e50f22290c4e992930dda060c40d94d500f6431449f8e1111d23424b1589bd254217320c1c79114861bb473481831b521d8a54ccb4d0f22290c2dc8cf1146a0ecc94993fd20f64f324afd471225124ae1e9934a890b16ec242923c917319349dc414180824bbc0a088f08e2f18e438b88a511b6578a44cc1351d0921a64b585168af71c9c2bd483d92d6) (ReplayFast.packedGroup 6 0x3c50881bf13da0b94389872d00de170435987a709d202940099355133102963c881b1193223843de88db1a121bac0078713138e57ac5898e1b2d760c741379659019a5cf2037c00f141e01bc2748de30c72284a037c7910362326446e8dbf001e28446d68a0f00de5c24509406f801e1e440d886eb0cd659c467f831d1332017e07089c680630c744e3400f80de071424682110f2206c4037803100be034492988db1002003c0528983023213a486881c6814b1e440d8805f01a2494c46d886711c21ef446e8dbf001e13a45cd80a480631e440d8806f00be1cb4b6e966f09ba12340df82a3024e0fdc473852d08f231541d788db10ce5dec1fc8031010e046451389f10dd641c44ae43af891a06fc151852d0f221cb43804127891a06fc151852d00be1cb43c88c55069a1e449e8872d091a06fc151847918aa436202fc72d001e01bc1d7805f0b7216ec093829d1f150ebe5c980ee824f017c2dc800f1736049a02fc00f1736017a08ccb9b001d017e2468211001e01bc0e284e900be1cb4246879118aa06c423c811911b6237446a88e110ce20046df8b070f7a029450089f1148a260cbbd8031010e071c8688a270dd641c449e9660838f28a44f88a0118ce2672052c52d08f201bc396848d0f22315405289eb13ea071c71240a580de003c3c881b108f214b41fc90d10e5a123462a80a512fa28144cb864303e20a3c67f8e2b214219bc41183b120050296296847900de0ebc05284a109ba261a1fcc72d2cde3f2cb6e41198a5a017c08c40a5875e14b4396848d0f223154629405f80de003c3c8872d01de0fe4093805f2a5a01bc00797df130e281426e8791014a184c24697ab008a06443968c550362114c15187f108f22fd42fc876280bf003c1fc81270c261234396806f01de5eac02281912fbe1e4462a84e921f21d3c58c8c4500be08ec11b86e308a60a8c23c852d188a1cb439584f51d4a02042af81010a0a1f6446f8d7289eb4214917969305b5114e2748613172e159cbfb412780de071409343f980de0714007829d199e003c246872d00de03bc0df82a307f226844c38a0513ea0a3c00e84dd07ee34d21fcc48d037e0a8c29687b5001e1cb403780ef0f2206c43ff88971e3a16aa1fbc00f162a2d4c2a5412780de049c1fb898709ba28120e3c97b09ba27aa093c48d037e0a8c29684790e5a003c03780ef04461e4462a81c7132a25ec4f589c313ea007441f8126838f1e440d8806f091a06fc15183f7139e071c51843f78f224f4424681bf054614b4396800f00de03bc40f81b080df5c24037434b8dba4bda037c00f173613a400787a716925dc43c881b1173e0d2c70f80d1277e3214037434baee21e4424681bf054614b43968c5507f105f60be80bd01f9018600284710ade521a02fc56f27e1003e3c881b1091a1cb4007805f07ee01843d3914f06960a8c23c852d08a613d45008983148a267400e808905125dec036886d10ce1fcc46d80d7193202bc30189f089eb114c1a582a30a5a017c1fb800f09ea236c70f886710262b6c4be95f11e26153227ac2a30a5a0462229c34b054614b423c83f7001e1cb4246879118aa26d44d78975075e137422984a080c3123496a800f07ee017c396848d0f2231540d882a300c228142768a010c861424add87ab09b23ec2030c2a30a5a0fdc0078791036212340308a4509ba54bc9064061854614b423c83f700be003c396848d0f2231540d884f51e26018227ac52d08f226d471289b880c31234396951f00c2389446d898310ce321a1fbc05f1e8a1e9c0e2405f80be1eac7bf800f0e5a12343c88c5503622a2c03696a5054611e40dcc52d07ed0466396848d0f221c0202fc05f038a017c27a800f01a21cb4246879118aa06c43d392dd2ba606fc9e8806f129e4264151405f801e1234274811900be14b4108405f8e5a1e44246921118aa06c402f88db1c3e446c3968791091a48440d88c5500be235458388db1026387c5a98513188a13a406888212eb65a94b8b82a30f3a169208cc7a71919003e396848d0f2231540d8834b054614b408c84e9188a378c3848b93242206e49e88d7311aa2c1c00796690abe54ac90f83c91b2506e639684e91bc61e4408c848d0e122e4c9088ed7038a0d2c1518c55036206e43318ded0a5a12346b98835135229b44bb483591aa2c1c46d88131bda1bb43b1831d276d1c262748de3038a046438492c5057e2d1a384c4e91bc604641a582a30a5a1cb4246879118aa06c441e85630ac21c2446d91791c5a51ec17488688e133114274879103621cb42468c5506960a8c08c8de3038a01b4289883d0abe134490f83c90ac2158c9e8852d1a5a38a447e88d5160e59a418c8a99106a1eac55687092a2a49fcae284650b5a16d48678c2d06fe597c0c98eb10bc92ab631c8a99930e281441f89a091fb14b4716947b10de21a241ed3d10a5a53846709388823320f4310861d06960a8c3c881b11e2607149b98a99023225ec04488fc82331874296847911ea236c4338119130e281404484dd0945046647a88dd1b7e188430e872d091a1e4462a81b102322f745368972953320f430e8f130c420d2c151852d155920f61a582a30a5a20f427489112f3e2a64556c98f135a26e40f889b90f2206c4289947b1cf6365254cc911107a1cb43c890f904da13a4bcf91a5091a))))) (q (q (q (ReplayFast.packedGroup 6 0x1b4c20e8c5c8fb30a8c51089dd081a085c3f8826d052209ec149899b13922604afa92a914360cfc3ec47f18546288437b88c5162a14d43f886d30c821cd23f8c535094210746b347d98c920ec429a979314491f4e1518a2109b627fa3dac2a314421bd4a238287052627244d9874fad0a26023a6c1130e631d7459589dd0e170cbc8434709942e2854b8289ec8e0b46f492a470186620e42289c2ab0a251bc601e84e320491ae60b494f88b9737f488443b39bfa3da42598824870f082c1c68b2f22b605748de42cb88ce00a2070c3a91f9d0046008879113a9004600080110d7203844e6872d070e533a034c2cb0765004627989d3002218744e780e10d7201a43c883b30a5227344ea87b51bcd004635c806900222d342e5861795d60afa2e5c6b901c201a428083b322060ef42e58191289227022e5d26f0d7114065a6847b09ca5d2425e823b1b5513ce3968000856b5dc41c440e18d725dc41c492c52ee200440348001001e271c27781af08f60e2430985b9168e0afc3a785ca8023038430d8001001e271c277834915d643444e189a9056a00040348977139e1f4c4e5801114d50ad60708001001e271c30d80690b72008c72e81af18f62254159d26f0a01038635c80010f2213bc95d872d2cc6455480080a5135101a635c80691352038482189c280d31ae476486b91e72272c0508069056a13cc31189cf1bfa45ec25e85290e9a0ea44e987d318a503861aa8069056a1bfc35c84f30566458c07042b386aa01a415a86ff0d7213cc1598b4701c10ace4e582b313a61f4c7969088856b1ae427982b50e150ace4c8803913960acc4e740698d7213cc5f589a91e86270c382800101c21f4c30b80690c2643ac4e546b9938e146e0078000856b0ad428d803913a6003c4e384f315c51a761de8f728d3736e450a46698c2219e47a346039afa43522f1c5e30a62259a2f1ca0d0b5714d44b345a5918a15a65a98e768a9b0a8c5108a0d051a450a291d00d171d052e23884730f5a1adc9778b2f02ba06144479594808f0a4402e86f503e2232c46188cf1b7e2c1c3de85ab0296011c1b083650ad20b843998731249633fc71586630a9a41b48f685231b3a276a291c52d13ba0d9e2b8911c808f0a440f886f5119e1ef44658dbf0296011c6ca414b85ce544a023c31905221bd44658dbf0b5607c446787bd118a2d4c2d2804702960c6c1b3924b0e661cc417290730bc6007429186030a5a08744d94603843a26c22f1c2910dea3d3c46545ab8c8e45b22d2c669005115a614886f5119636fc46787bd03e20d843998cff1c56105c1b283e7118629e402e8def0a9b1104014454b89d6061c34e40b9830e0a6c1788329071e1eb405c452392fe14b44c04513831e42acbd892970bc610cc36d97e728d60eec87b80232206517c0e886f104165802284cf7b224d132e0688a6881c3038400044538ad21a6a1fcc32f13c10ce619b8339000a0dac01788c087ef1b6c3bf43af8412522a157c0491019027604e8f7b12050a0e15b8ee084e30a5c2398471256a42c2108d3ed16490786105957e8263061c2a884f116024b2c9768130837f0e2c35c838e823329f44cf40a584461cb43c881b1002613bc0708119037e52f4bcf89eb038a4dcc23d80e10f2206c44f981bf002613bc08c872d297a5e7c03680a513ea26540f0826f0be60f2431c8f8d038a3efc269897b0d2e02bc00e821084df1bac3968a9f1a5a23ac38b9506842306c489785f311d2239c1ef87ed16a6035cb5c8d72837f03844f980130f2206c41088671037d08466c780d0837f363c4f8879103621bac74641198f2206c407089f3002613bc38989c3037e265413881190d26363c43f89f0823303844e187910362004c277872d297a01b4052811903c106fe07089c3002613bc3c881b10e26088c39692bb13ea52f46b58ded0c7204640f09029014a020ca6541199f1a27d44f981190c721bac38994e11ea235d486188e682331bac2af81190e2d049e95d838881c303843c881b10016034476388d5160e236c696912f002503863c881b10016034476388db1a46289a005c7910362004c2778d8f00165e7c28980e1146210544e640e18f22004c277800b2f3e4f446b58d8f05ca06c43898127130e273ca9680e0824f1e440d887130026363c0058d6b09de5e7c9e885130c7252ec20a88dd11aa25dc03688a7160e029478a94c5055e13fc27d920281c32b34b34400b80261e440d880e1001652ec46d8faf11a9002e00980e10f2206c46c7806d0446029409381e105ca002c9b981bf038f0b9438988db11d2326439b806f0a66145a0dfc8131d7a32b2093c7910362363c28986eb05ca13bc2948c991af6236c2af81199a5a2e8440140e18f2206c40098d8f133e28c438985131b650296277853d2176132c085811680bf31fc589808308ee12ea009c00f037e284400980a5001e27b402f899901c2187452940e1801e27b407089111425038600792a71331017e00787910362188407087f10cd6017c375800f0e26088c396831d0ec6148cb2040e18c422442052c0130f2206c40078a110dd606fc50689ed05ca1c4c39686b3014a59644bf80cd138e2dbc18e84f91bf503363d3914e814b003c3c881bf141a004c2988533036228444f682e50e262664141896322de01be375893d20e225aa009c7910362) (ReplayFast.packedGroup 6 0x1a4c23288690546288409489b3139209d41bc48698f4a0a8c5108129136621a44c0828d2306289477d89dd159723143918b95123a2ace6cf8a1a95431e9453d9171071a06146e148698f4a078c1508187071e20f617b89dc83c704a441e81e28fcf1e942ab8b250aaa0c2455946a1854628840c385b30b6e21a426c91ac86e30a8c77d8a2083c70a8c5108add144a078c933831900ba3bec4618b0714f2277419489c919122c9a0f1cadd144a078c18c82a3144201743d286a10fce287c9d686cb0422192c3288ab92fd2286c53d81852b1616dc2af84d906e21bdc4cd88c30c322c1ca0f8a1c8fcf2b74512831915951a8656e8a2506321a8406e89dc8e5f1554217875a81bb0cac06e46a18546288402e84711542287a15ec2a30dea28820f1cadd144a0af423281e306f211c43f3800486f307bc1518a21143e3bec4658dbf1a2e1a7a15ec36b06f207bc18c82a3144204a44d982bd143e1cbc50d8ae31446190c37a88c51196230c5cc8dbf160e29e44ee86990d420ca4197901b088227245128d8d1aba2d8420b802895c72b8c9588755302a1d4a571ca1f15970a8c510805d154322c477d472f8e5e288c48e872313b91cbe56e82bd06321cbc51247e7865a2772397c2a314421bd44618b071a2e3ad21b8c2a3144204a44d98371144608443ad85b70c6a136466f42bd857a078c31e437180ba1c545bf928e857b082c4cd820906ee0dc41bc82a3144204a44d985b50b6613646bf852924de288c5068add144a3d7c4628b531c5a277431a872f06521b0c50d89c90c221f9a094cacb143e1eb415e874f054628840948a251542287437a88cb153e2b742b882a31442017464d4add865e2772550caa11596287c3d68129144a114c15e87150e9e0a8c510867902462b4456e82030b0a41941bb85b3034614a492a804c95bb2b2c50f8129144a048c56886790f5a0af4365861113212b463d6847108e600149778c0b066e080ca804aa1825228945658a1f0f5a082c5508a1d0cf2048c52986191dca1b5c36591c10d6d2a865658a1f057a17a40748991854628843a786f5118a2e545504129825226444e44aa198e2286a2d4caa1047d04a615e874f05462884094903911d10e9610582ab071904a61d2866313ba0bc41518a21057a2b2c50f871515860c643d6874f00ba3bec4658a9f0252266c56e85a902fe2604156838e82530aac09445a98546288415e874f1df6232c5fc8b6b15961c541d2866300ba1d8456885a913fd2b768de82ba8b530a8c510805d09c200747fc835503ee2bc21d2cacb143e1eb415e87150e9e0a8c510822306aa3bec46288cb119a2d4c5fc8b8d15ba2b8c935898113ba2bcc23289ff004613840a5899b003a48541f883c9074a18d40eb947302de16a42cb955701b10e9677d88c516a64304765841b07492bce1518a21057a1d3c77d8acb143e1c544628b5311962a7c3d683550d964eb431a90c11d962bcc50d861105752bce5ca8223025e171c20d8ab495c70b84977873708e618d49d64add95ba2b8a578c2a31e4e288256ecacb143e082c01289ff1336080c10481ef0546288415e874f1df6232c5b587ad08e211cc002804102fe443456e4ae39596287c101863d13fe082c4cd81ef0546288415e874f1df6232c5b5948715bb3c9c4c04ad18546288415e87150e9e3bec4618a7919112b2e15e822306aa1d3451282a314421d3c77d88c516a61a4c68b86391dd235cc856812f082e2ad2556c43f0fb52a666f7817694a71e6475690cb14a61dfa545c7990db60fdc75690cb14a71a0c00247439d3e1bd215eca23057a288c5298a1b0f4a0c1c1518a210e861d6c8258a0d0fa63914535ca6d143d1d0e5298a8b0db2286c1518a210e86076c5358a1f0cba391421984d90fa612dc5064a6b94a629ac4854a8b8f4a2b8471f81db159529b681989dc94d70c1cac0818b181d294e3d288bb13b9264678589dc8e9f0a8c510826d107a1d3c50688c113de26444cd829504fe26044e480a109e21ac496f892722c1264641e874f141a23044f782a3144226444e482811302291605087fd0dc24c441818e4a9323291441e874f141a23044c889ee948b1d3c2718a0c93230854119854f12bb37f45b285ca929f08f480348fd830e13c45808d7125de560401248c185462884148827b0526266c4e48981042a1ff2445caf525dd04a633181288e9f277441e82a31442222c4608a1b1d2a27bc13d82930e9e2722460c83d111609b41518a2111822604149828109be27bc4e482f10652126c50e88fd143e1eb460148fd9d3e3322460c83d11160a8c51088c1139209ec4f789ff030e0bc43e995810de6287c46fc8c50c86580a460c83d2d0a222e1518a2113360a54148827f130227bc05c89c890ff14a421b483d907a26ca434c2a3144201742af8585144a1d843b28319124a345a41fc4f108f633d241ec2a314420a344c0827513920a1c4f7826d1cc6277241ac20b303920965128b2b1715208e18d896e90430a8c5108e01288d207eaae857c9027105c2be47f382562ad23f8c72305ae0b7c1808e848fcf28743e982a314422894396926711862c1c53c8d5d118a2d4c43788cb153e2c5402e825129e612344b5896f0f9e258c2f187e71c5a107470380b28da70a8c51086d30fb35c0c46d46d38546288429a87d913660a1cb82888b0dee)) (q (ReplayFast.packedGroup 6 0x86c4ff82a31442170417e8d6113021384151934f14410aee1518a21057600548cd89ee8577287c350801513de0a8c5108a0d04f6287c387871513ba0dc418e88cb17122c744d982170df20b8454f8379143e092c00a82a30e5e028c020906105751cbe1238243031e37f4a7746f98546288400a89ef063a09ec3a686f88e1f1cbc38789dc8e5f1cbc29487150546288400a89ef063a09ec4ff8a0d0e62286c3a686f709b21384862810b012a26023a6c8c500662d4caa585388e631bd4462803316a614e432487368e1f1c54151801513de092c3878a0c8e5f1c54151801513de092c50689dd0df21c3e17082e513660de410b803b007e196c0c88d4728922c845eb46f98546288413d979a8b8f3b1452b459593660a1c39743798e9e0a8c51086f5118a2e545a98a1b01a20d341bc8cbc88d74ac43c591d686f315f420d85c6808f011c6b94341918226ca0f2c6c50b2a1b1a094c1e514461d3c1518a210ae2289493280150ade18f4094855f0dea53241bc88c32eee2774583834108d61a3e10d84c111320b7a235c571144a0794511874f002a04a431e855f06f25ddc4ee821b04d6068469b8a1c8683086c1518a2100ba1b5c3388a1d03422c8c13541e594da277450f80150ae2289431e812903ca272410d83410fe209aa1a0c9ef0546288402e81a1143a11ac335972483cb00544f782a3144215c4512855f04f62f42094c63d02520d044ee41298c7a157c00a89ef144a07944e4812911862c1c2c7c71917bd0de61518a2100ba49946ea41e5867627720f1c05d1af104a61518a21002a511c4f74015854628840f18663002a157c3988a2503ca04a43d28a2324ca1d3ca6441e588c207ac0b58882825304a41518a210e62289400a855f03c6198c31e81e507260e4413694c90e1e0bdc9334129854628843988a2503c600542af8663025226cc0c3858d13020a34a64870f2396499a00ac0150e9a289200ac379143e005451186390b1d15ae150821b0df10c266fe803d077a12fc4a08fc500ea0b6200ac56b0f4a20f41518a21025226cc00a818713020a340b787a50ad61544592859f141a3e0c18492f309be23345c680d5015e3a943a9401586f2287c1518a21002a277456586f4802b1e942b5875d06f2078c09489b30546288413a828b051a27244cd8981208e1f9c82085b308de005495a868f033e3e5a2b5c2a3144204a44d986350b1e288c3d2856b06e20a2c146899b13021f9c81a8a0d252a27fa2b5c6350b1e288c1bc8a1f118a15ac5ca818516c62aca2b5c6350b1e288c3d28379143e078c33188cb118636fc583856b16ea16ca2b5c7a506f2287c1518a2100ba2c94451856a8b1f0de450f81e30cc604a44d987130e9e0a8c51090c10dea231446588c316a636fc583873705d2163a1bcc1e3054628843d683790c6a1a9c3288a23132214a4578958b0b5a196c26c8ce314352bc60f1855f15e22894340858495e3078c1bc865114461c543a786630546532451046518d4e1aa43d68651157229ec2ab8185072216cc56ec1eb02d6118400249918e2a1d3c1bc863505464304510437993fe0a8c5108379143626445118add15e215445068adb155245d2578c3791322288c3d6883c95bb1eb409489b30546288413a828b051a27244cd898123d2061c3f392b5300e1dfa41ec83d0eb5226e37b8869806a23123bfc7ad113641021bcc3790d4329b4511438384162dda1bcc7ad03c6198c1518a21025226cc1aa874f0e2a0de450e86790c224594512814702fe532477d855f118a23345a98b8d13ba10242d985b50d9a14a41058209218232ec4cd926f0c820ba450689670ff205dc38384eb13010de63a787ad03c604a44d982a314420de477d94d7144a26042b886810cfe00144778a4b0f010de60f1866305463a7451041e383c60de450f86a1144621a43bf8add143a078c1bc8a1f07061eb44658a9f13ba3c74512878320ca528c2cb947295c7055c5ec4add83c60de450f838315ba1a8451187ad0c22459436186c508e6082402089dd020e0b6a3bfc2a314421a8451181e306f2287c3d6838315ba196c0c283910d76080c31a87150e9e1dfc8604add8d4226445114935a9ba09aa1c1c379143e0e0c23992c913b921a63a782a314423bec9448a2487070b841bc8a1f070618d44348a1b0cb60bd44ee48698d4224d4511438385c20de450f86a114461c543a787ad05462884364838304065e6c3bfc5290c7a16ca350c37914d50fde3d682110eb6562c55c4379854628841fb8a230f4a2774391891d0efe286cbf486371a920fdc51187a506f204a44d982a3144209d4145828d1392266c4c09183030e1f9c51290470d411cbe1518a211a26286a2c7c72d24ca0a8c510874f23b2163c75a43f7854628843a78693025226cc02e863907ee2b7468b88c51196230c5a98dbf160e3ba46b98e1115ce0ba42c7ced112ce241485643f783c628943cc83f70b1e23145a98ee913ba2cac759454d8a9a26021bcc37914461cbc512886915bb1d3c1b8486986f21cbc5128a2308ca1a4c4658dbf1a2e369a397c1e30f3233344ee458f8e9e0af21bcc69303c61e941bc87490e3e1e0c2c4858f0b2e23dc5c2950518650de609489b310d227241518a2104ea078c5128379107a0a8c51087a508ca1a4c3978391030a168c020875b0cae345c7aa8a1a86f3) (q (ReplayFast.packedGroup 6 0xb2c4e482bb130213ac11794bb144508be974822f1c1a0c6455e95572c550aee02389b30546288400a89ef04a6277403b872705760a1c37a88c517322e5471a8d3d05c2288c3c597e1226a286a165c2a3144200544f782bb008e26cc14386f5118a123409483610a9901de51280770546288400a89ef04a6011c4d982870dea2a044624225850e1bd44628b991ef901de51182bb054628844ff911114360a8c510801513de094c02389b313ba1c8c03b89c90436289414386f511962a7c349805d1a2e17b4be68a1c80ef0b2c512404793ba08944e482a314420aec00a89ef00ee266c14882530dea23145a9848d05962894023872305fa1e2c20842cb8546288400a89ef04a61a4c68b8eaa844b0a8c51082bb002a27bc03b899b0522094c37a88c516a612341128047808e288a112c2a3144200544f7807713360a4412986f511962a7c6df8129044a28944ee82fd0c020b2c50d88bb08d628743358cff0c6a20a42ab8b250b3a06442f18c6088d70b2c50d89dd0e460854be642cb80ee266c1128a250546288400a89ef0522094c37a88cb1b7e1a4c68b9630844b0a8c510801513de01dc4cd829104a61bd44658dbf02521d74bf2846b1436287431b8b5880ef0aec2468129002a0b2c2ca866d031e5f943508215053251c41b094f5202601dc09f82fd04ca43dc1a782248d43094c1658a1d0b2a19b4bf28a250cd60a8c510801513de3aac4e4466d943627742ca801513de1ed44628b951192062c2e28b250c6a20a22cac2cb143a0a8c510801513de094c0948a230e9e165450d8821109a27244ee8a25223a198c86645958b2a27fa2f1c25302520a8c510805d0dba1f9a2cac253144618e400a89ef05760a8c510825314461d3c37a88c516a6178c1658a1d119636fc2ca89dd042e136c369818f119a2e34014901b0e6e0b84a7a8241048e2724158808306f226022f1c53705ce1cf22cac4670cda1a5a1bcc17101620352165c2a3144200544f7825305761234094805d13fe136c94a88c511962d4c6df837914461b4c2ca8a1b031e16e46e2861503f210cc1df863525ca206c7f280f109d6198c0a389810d2e25b4165459584a60a8c51082bb11be4a521bcc2530546288415d89ff252a23145ca8379218e286a243d353099d0de612982a31442005415d89ff252a230c583869300ba063c2dc8dc50c2a5f942f08433144a5fa468b92e511925d6a1a0c5e507524c1a180d5171649094e50f859504a627fa15ec31f0fb5094e180899b057a27241518a2106821d3c77d89dd0436230c58388cb153e2fe43ae8715002a0aec4f7805d09b6094c21c8b83173a19d418c94c9089217cc1f88a1d003a3c644c04301857a27241518a2106821d3c77d88c516a6277410d8a1f0e2a00544f782bb1a4a233c3de88c3160e2e641bc8a1b091a04a402e861f06c22604af889b30532063ca7a97b120260b847a4831906010de61518a2113fe444415d4361988a57721a0ca6b14450af650f86a1002a27bc1518a2100ba0aec13d8a1f057a1bdc4628b5311862c1c46787bd0b2a0c7438a8d2517062f7c3ae82530da6258c4b3887b1016121c2b2430186c60d8439c85e31cad0af63e982bb941a0d0415d8a2513ba0af47328a1e857b0af44d9801513de0a8c1808a23144228341a0837195ee1bd2180ca0d06820aec5128129002a154496992b11c061e2c4ee8c3f060210bc2d685b309e2432215ec9dd0e62286c506834106f2287c15e88c516a62e541518a2106e20aec51285831446190c6c687f1903e1cda398ca0d06820de450f82bd11962a7c1518a21025201743988a1d08f6138c3f3d1b3099d1cc65068341057628944ee82170df337f46a84595904a27721bcc9dd141a0d0415d882486e328341a082bb144a0dc438a8a2286e3380c17e93ea868300544f782a314420a1c1a042bb8e320dc446585950d26345c00a89ef13fe0aec2ca873103e22dac46787bd13ba36fc1bc8a1b1392283409490a919fe119431a81b5003a26042788b7113661be4511904b0e461d642d782e121491cc6506837914360aec4e4899b0e6226cca38829901462774648874d88f6138c1b44731854628842ca837914360aec4e4801513de28341118efb13ba230c58386f914461c8c3a68a1d0fbe0c7c398474d8b7237f471047318546288434982bb13922834094866b23b211ec3ed84e31eca402421c8d5a8df30a8c51085951df623145a98015297627ba2caca0d0576272409485951eca26022cac01513de287c506837914360aec4e4859513362f944d982a3144227748198a2305ca27fc27086f72e0a3314462841f17323bbc29c4595943e0de450d82bb139200544f782a3144227fc506859513662dc44c08dd7118a23345a98b8d14da288c37c82e70e7205cc096870f89c2304a37cc2a3144227fc77d88c3160e232c5fc88c516a60aec4e48a1f0b2a26cc10a8379141a017437c87391c5a0b846b0898109c2007438787c9005a211c43091311dd91c3e20c841d24291be61518a2113fe3bec4628b530576272410a8a0d0df21cdc170857d1ac234fc20d921513011be620f85388b2b0a8c510801513de1bd44ee88c520662d4c5118c991d8e107c29c82a3144204b4b6443798b82165438983788b2b27741518a210b8200544f78a232066287c2ca89dd141a288c81982bb1392) (ReplayFast.packedGroup 6 0x47841b341c5867e086c39382df0226071212ed01b02264eca0d8c3a9129106be0a98830830716143c241338f2a16ca093c2931319033694482d10d020012061c571053e082c19a8c5f18160b4486940a58ef610c43008d9724f643b4945406d800227ec7c689f313ea270c4fb89f9297a1c4c75a87df11d24b8c524937b17122ff4ac48a5e80d3275c4d589e72e0a1f9a027ca43009e40cc51e404f931a290c23d87d300d24774a07804f145e11ec42040698e4611ec6a78e2107460254804404f9a261f4a01cc0010f5e018a00dc6d909c62cd486284b724ee30bc35c401992323daa009c71f109100462ad82ca80030004036400f80362812004c1130029000e41d88e907ce0d945c1893d030500060618003001200043a081b100324efc00980010e8206c406180692a36000c0088019014a27cc13b952b00720024027800f09ca11ec0688901125e2ce2052c0010e8206c43388069801e00240008039009e03443a081b1120239240008039009e0064007800901a2030c001874127a206c4480952b2ce21d8c29488e9217a387c59f4019801e00043d48018801f00240008039009e003c06180030e8200447608a11268e283a00cc0010012030c0018f7f00d10006052801901860024480800300221e4400081b127a258140688ab6814b006400980c300061e4400081b1001e482a00cc4f30026002406180030022013c007801914261acc5088999141e0ae41c089b08033002432c804f0bf2030c480800300221e44575921d03624f4400a80a50032033451340a580124f0c02780c3120228c47248a288027002400984e5024d004e00480c30a361c343c8800109d2004c39689b12eca1aca004c0092d4a0054061800300221e4400084e90362003c6f18a1114263b0400cc26f1d4d002ea6193148013002c2dd83bb00323ce46b58f5d0c3a002200cc4e50016042c294847b077612f461485bb000600444a088d3206212144ab804f0e5206c42fc80a51ba249e42af8f21003249bc17c819105b6527431a8d74814b002c1dd80c30b7611ec2728c29097a2504280810b2eda01646148957042e056c0b4926f25221bfc984400b89ca11ec0d794d50976154c23d81af29aa002c020941508f606bca6a800b09ca12f4a618133043e030c001825d053a18742ed93950bae1c8c02795ef054e02941b942a789ca1eac964919d169618f41ba82da853b185c5a6425d88f6139425d85290186000c008974f0c42455402780a50f222444ae08c4903624f4492b9670835f139423d80c3287d04ce272847b018601cca6e8bb68187000c061834909de06bc099825d258a2d1c00482be835f030c469804f035e18d406885b90c2617320d7c00300221e440d880c311a60d242fc804f035e35d4294825d018613bc08585ca84bb0ad406141af8abe000c061834909de04cc764847b035e2b3c7118c1d07120da42dc861305f213d2099c1330186139423d861b0916000c0118349071206bc2dc8c7b1cba01f444a865e82675d3c061c51b00021e440d884e92ee2000c00880c313da0c7437685f91426383c31c841511d626c46df90d119fe2662061d7710006004406181b10dda5a9400a8901142600043d584e915da283c066cd9f019a04cc44440c38e4e0cbc3c9876680fb10d465b400b89ca5ef2001c00304361ca4005847d0dc6030c03e82a9053a09748578ca084bb01f414e800301860aa410d8729001611f4371833b04ba3f1465040c380fa000c10d8729001611f437185b919e101f6061821b00061ca4005847d0dc62d3471890bd00fa0e8c2fb8f8a80fb002c001807d28564bac19d850c8187000c00582a7169a1884311861b0185071674281351b39000e3c880010016000c1a48389001613bc3098dfd0b72086c12c881b2ab60eb460d80efa8de09aa001c00b000613bc0d880a501de5e7c6f181c5135a26dc7d289b9131e07c492b8fbf0d31071600582b3043600fc7e340ef8016000c05280ef136a354c1c440ef801613bc2e081270b82002c00a80ef0006029406881b10e3607146a98e49136d0716005800301de02942e084ef0e5a48943138bc281df170415a40cda02e31c2005c791001613cc027800f133206c4066835509d203bc00787a722e62e7c05289b081df003c4fe8a131d9e071431c86ef12fd0336279804f001e3c4c4f6400b89e60334005804f001e1c3425882a70f221acc30d9585234a008a005c4b1009e003c3869637009e003c4f687a7001603bc4d8400b8c4258dc15391a50f4e5b4400547e780da27923e9c1b114811ed605a8ca68e9f086c71085bd1d1e51bc39ed28304d51cc602e8a648e2b0a6c10a8cb510865f62369cb210baa5482350c6dd12320ef470b466d8b723deca21829b12bd180605093ee8bc716ec555459d8b7216563088ad28ab73c7c2c2454d8652086c655446b84365f32208c8c314f2231402e8b0918c602bc5ea42cb8e3e1e3478f958c85771c8c54782f70f1a0cbc8e585590ab64132151c7270251097e7298a5684a704ac5f8422fa10a0b6a094c797025216143408e9682531e5c792825e80ef0f5c7044047852e0854131404381ce001200ac9dd00ee1c9c00a8c7713ba01dc3938129002a5a9c15d898109d6311402140158546288400a89ef04a6011c4d98077050e1bd44618a79118a2d4c349812900ba)))) (q (q (ReplayFast.packedGroup 6 0x243c6a48374907715c42ae8a9d10760012487c5c1121d28fe7228374947337c426a4a2b94560022519c01b0e4a0dd2511ca23135519ce3398af8944739944db801b06ea47cc4d5872500fe295c76289a88af71e2cbfd41138e3e04a200dc01b0f3215ec2c28113135515ee00d87990af626aa45ec1a5227d0cde923892505a5006e19b879906ea006c923854b09d62e940c3884120ca22f4002433786ea0cdc923801a866f0cdc2c292350f32061c51184710b660ce40f082d30035288e91a83370b0a061c3cc84eb117a44947c8401b803626a451188cb11862a7c53c8a33063215c494493450cc63a9c4db4a33a4760dd2515c479166a26c200dc9b90036288a512c47b1f21288e37a83748a970b4c3cc833703fe288200dd20925d223145a986930f3200244de8ba528f614a4296854b003626c2510c26d2232491a50fc585018e51bc26783d100092876111883084ef293c1f382770869286e15b8395027e03e2382c88f0e0923ee36d86d90182296447d8f62941b1a6420c869e80ef18640cf80768f2301749c341e7a1ce079c10e476b80ba26b43c8862b051a27cc4bd8a0d06c2030450a855f0ae2159c7d5871d13f60c643388d890ed5285631e8360941b0f243c940c988f60322038c29700e11bb63768bec870f18641c346318c624b4a08fd299023d281e23c977a93371eac641492b8076266a48cc03f2dc90f3631c83cc91771a0c49546eb8b7a1baa395d6c71231004e3c680128cdb16ec336455d8ade22ea27bc4f70e55149627b855c823713dc08d440789ee101a205c4f70815047627b811c802b149400a451d8a3a0052290c521002927fe9158014822f045c00a410d821a0052285c50b0029100e20180148a8b151400a45498a920052084c1090029043e0878014822b045400a45118a2200522a3c5470029100620080148adb15b400a45678ace00522a1c543002915062a080148a7f14fc00a453d8a7a00522bcc57900290ffe1ff80148907120c00a447d88fa0052390c72100291ca6394801493ef1cb412e8d8c885b16f41ea927287c310b460a43df87be0f824a5c5c1129501c610a8070870f0aac1c34063a206018a318c6311c0512be3a484ae841f015c10749178e32245a4f7c479152501e6393807893cb4facaa349dd8afe5512034c25d00d101be38d806e8c5b097431649d18f5a48121eec03d07b927265a083a29377137cb2e496988f625a24d9c4e72639268e3d08e3c93370774abb4991872e5afa4c4c57f2eb526066de83a292db5c641c0495fadae0e8a4abd4ad074525263768b6e927b54a41c447718d1a1dc2387c61f2e21108631d842086f30a54387427984f20de2495c05b12551bae36e8df4811f107404740ed850e47c2032c0ed00c919de3758676925f1c6c49e4919ae424d2a488c7a52465240631e933891fb01744b648df8662488a336d7e70cd915ae95a856a91a70ab447e40df8b72037a464c7971bed23062de8e4088a71e5422944c18436130245fc7991c3922ee23d8e229133138460c4895852e4a32441c5b91a2904f6017813c8f3707a43cd487b8f2e605a426c71d2f392126155951c88ff11fcbda48478c2a5892397c32b2d9d0a96152872e908719e492a48418ae6292a3c4c78b230514663c48518907b2ae4c0d41f98b7207e241dc7272d4d20c6ab987e6904b4a941c44821a9320ae240fd2370701202e6ef87e68f6346bc3f347afa81e1f4a3d5d4f70fa51ea61cb93808097012c20a415d82ba565a3d3d2ff08691e4e6228d6c8f2309b43158f3b135a0a34397897a8e8346f4384472f8182311439746aba55222fc355451f8a3e0052397c19f25ea09a436f80ab07aa390456e84d68a4f149c00a4725935a0a4c4ba8f3b0c5609b462295dd0c7a47ac4d547139372495c1e647098c322eb436f8e708dff26f41d1828713f11bbe26b845107b11aae06082a504cd03be36f81a10b7a03ba000c0011f651a6e000872e8d1f000434d462d80021c22315c0012dd50b4e00082d28c53000482f46278002382a312c0010f61053e000814e8c4700046544621800244f211ac001046905ee000817a8c3b0004541461b80021c9230bc0012e35184e00091528c030004b6545f9800255b22fbc0012b5d175e00086aa8a2b000428a45cd800231f2054c001015115fe00093c68ab70004a16451b80022932286c00127d1140600093de89eb0004a7544f380024fd2277c0011a8d13a6000939c89cb00049c144b18002473a245c0011fe90b1e00082c685930004164448580021eba21ac0011345105600089f68587000416142c180020b02162c00105890f9e00089d0875b000451c43a3800228fa1c4c001140d0e060008a1486eb00044dd4367800226221a4c0010c550b2e0008a32857f000431242b9800228aa15ac0010c590ace0008628855337f404d8b810b950a9e2c28c4520161e12052c0a5256d0a7600092e313a215fc4fb426f800201fc4f241c5800228fc5168a3b142e5de471d4135800234b45c486f51505044e02b805b067e086c39381130d1e4a6a073c001147e28ac0548f0c80ff3674732821b067e1c9c16f8135038a09ac08980e7269a067c86d818302360014230845f00fe135a073ce65038a086c19f872705be09ac073826f00b6422c0d240e784361c9c86d80e7153909be10d833f04d6) (q (ReplayFast.packedGroup 6 0x18448b2817f0f5a36c4a2997b684ef182c3d680d10c6a198c000861122ca1b143618147041211cc57f80410242145a092c1b70baa156c3e980b7070214b430580d108f21c7431a84150b9a09dc34080010c5e36c41d487e90a2e349417388db111a219c09284a68fd31c7457f89170ac623b2340c5cd0ab61f4c23c8680836f17543e9860b01a202dc1c084790fce0f9c31a861f036e00042dc81f90c1a2fdc1ba800512921b7420a41b78c16034430f85d50ab61f4c05b83810a5a1f9c31a81b70b7207e43068bf7000a1b742e680a912711b7630f87ad041605fc5dc948a836f182c068861f0baa02dc1c084790fce18d436e87ad04162ee468392c928e606dc0c2970e8dbb156c3e985cd0d030b5470745d5896a182a2e7d2ef08e6521a2bbc1090a3d0e7e139836684570e7c7eb418d8226156a05bc635167202dc0c6822b0aee16e4830861115ba57fcbf3809b0d3643b43f345cb9bfa385a2bbc22b0c6a2ce405b818d0fce105438a82771cca0b2c1f387d30b9a00045a1422b816e063459583a3082a0dd411587d3096b39943f344af875236c2115c25707cd063659c860b07461544271810b0b9618d405b860b07464b4c3e983ad0ab6173470888e907ce105468495ed06e902de59c8635016e182c1d18551123a410436c83bd212902de59c86350f5a02dc271818d007a00fc239854f06d216b421b810b08fa1164205418d89c618d459c80b7045612bc2f185e5031a179a257c1d91be61fa2115cdb105961eb41f384af06ce034c46981e10bca0dd41698187156e3ee493780832b7208ac18c8efd101d12be6d882cb019611ec25e8c2901062f3c8288375166a09cc3e9822b15be3c7205bc4e3016d06b606e87e6816f2ce41de87ad0c6a2d1405b87d3095e15dc45f81ad000a176c34086c4895f1eb4104820324de01042c281850b6106b63d68577117e17dc00284af07221e0c2cb94a2816f0ef41f983a3016e0b2c12e87ad0eba15fc00081ad1e3a2a7c47584b50b9e175436e942496230c641c8838d030e0b1236ec1850aa60e442d88319192917563d682090d8249bc5bd81850b6d12d61de83bb0bc21b7425a820924de2c4402044b58f5a1b1468381eb0722077c9e441b78f5a078430f820b22fe008c68381e9039506b63ae83bd0f5a176c2ea81ad041645fc3878d0703d63b320d6c5d50bb61d7416583bd07761eb421a8f1d113e201c0d686c51a0e07ac1c8838d030a061c7f182c4835b07bc10481ad008209b40db82d2816f0ef41dd87ad0b7218448b2817f168e154c93784b50e1e3f8c1048025072a02dc1624b47a2ca05fc3d694530b612d1659c83bd16834b243f34b3f87ba32d259cc6010ee62cae81987e69633175c347974c8f371e3438f8c09066a46c43cd8964962f0bdc3f3407980f21f9a584c2a30fcd2bf61218247031e0b1a57cc21b0fcd010e4e4804295ef49cc8d380c711292bd62938521084e5a2a384c21f0e521c22579c42d123e15b45694af189061472423c19f2abd05960b0816509ad125e30a85b90ab6211c0cf8ad3018e125a576c3e70b9a18ac69c460d8c2a16e433e819d0402183436387a90bbd2bae30f87290d9a341c36281eb05b60b5c08786df187a1c3a288c7290436144416e4add8b760eec2ef4acf8bf609aa565c96b15252af62ad82a11a9e4dbc3674ab788f63d8238ac61f0e292ace23e8e2095571f445644715831e2f5c36985e68d3b1a7438a4a9d89063c5a549c63b12c52a0e2f1809a9503184453541979c0a065c7c54a6d87ea1472288c1170a2216ec3714a6b9e3a0b2a532c7a32965297e2b685790009293e36d8750949b0a241b34a4b8e461f9a524c51d29720052520c5bd01291c2608b82de8a370dd4136851b09161c2421a47718ee2290438f93c294831dc42bd93c30c6a2b92519cd0313e91dc628c8a32854f15ec10a82a70db21c7c4e487710eda272494489c9043a4d04520860b12a929064aa8639134228149ae8986939340bc341868d07ae0984ac142a7854e2724817868318711dce1d6863705711cce3c58766854f15ec10a82a700862ea481742a793921dcc52082a6868b14b43998ee914250a9e1a2902f07ae0a9c3074a418b7228ca51fc26109ad28ce0688a2b80fe279a4e4c57b042a010e346908b0f0a496c02149559392262a487c8c516a61a16741959c8c1718e41d6457b8306006c37c83750442509c4628b53137a182c79d8a2300121c7492b90c10a5a26c49ab883b217108863058183144615ec2de871f0f161e248e287670eea0884487460b8306006c37c89b90af6288c33186850d0616141ea860b0e3e1e2c3c0922d12a9182e4d6898f03e20dd44de9335284d060e2bd8a2307aa006c511857b0b7a28cc305819f0c560dd40c189a914561a1437b84d91e6928ae004871d06ea017446288c314f209440578a2b18c528ce51181830d0a1a0c00286f913720dd430a85fd136a26bc5198e8912ea138451f4a3394461be430a962d136a006c57e83748307288c2bd85bd00360dd402e8a330c1e537c0cf862b13521bd44618a7913561c9c6af8182946715ec1ea8a22921f1b8c1d0860e8af715ec4dc86f99cca26aa2bdca33118a2d4c349801b121e26d42bd89bd14460024a3d86f926ad28ce1ba8a330de915ee487857b13691be629690b91362087c37c490f9466) (ReplayFast.packedGroup 6 0x5e9c2d98b37123e11cc1b7906e84b7131c0db87ad016e18d42ea85e104b60d8414f820b0046596c68345e186620dac683425b898e02dc3d6863504b61b0c362847104060df483b800484b702dc2f081e904b61f9a2f0c0b71f1e165a2eac7ad10f60cd40668c0b018622f2263c461016e187c0128d2b0b2d128e3d6837504e2011c1a881a488c32c5c300442588e21eb431a867b04221b0c308860083af050c3088e6b117233520dbc0b70c6a06dc3008b170f5a1d6c592858d0b1208441048461256a0e420dbc0b70c6a06dc48e86db0a321eb431e833104061094820875b08e6075c1a884c704c60dfc82b44258b1a1d1c1c841b7816e09bc05b84250c7a0cc410191df0f5a18d42b384a309b208d423d81b70b120d442f041b7816e06dc08584b709ee02ac9ca44a38c7a02dc198820323be1eb431a84a30baa0d42251c0b7084a187c21a863d0ace0e24198820323be0d9c00e87ad0c6a011c1ba82890b2e14a42c68391028617841c08525011211e4251937510da086c9b445e18b1a0cc493795b90bc643ba212c0b70c6a1eb421292b50ae6001410191df0d9a17562c48597836e1f9a212c47108c21b0a0dbc0b70c6a086c19481b70e520b5c394832904361eb4964847305be04542b3848304b614741a883ff0009075e23987ad04ca09ac1be837f06a2075c2d943838f5a0e0a0dbc63514ca02dc30081b700fe086c3d684252bce187c10588df1a0d1096964847314ca04941ba83a30f5a0d9c21a828904b60d4431e85b30b5a05bc26c84e307120e0400e80892ed10d4610181e90d91096e96484730652086c3d6877704d60dfc82b84c70b6507b6308916483af11cc5dc86c91e12468a0dbc0b70652086c16b80b70c6a2994300812506ea0d9c36c81b706521eb41c6829f04da0e440bf818502de075c1a893ad05b607b408d825b0b2e1b1430886ee86a3016c10d91e104d609de16d811b29b9075e21a8a6507460ca410d87ad03ae001433d845508c206942d6826b09b20e24057801d01b2138c3f58381162a3e020dbc6d7016e18d45328601024a082c1048203036e064c2f086c10c7a562a0dbc1250416080c104832900821b5c10d81931cd6179416d81a5077224d2092c32904361eb414b82f112120e3c121817f22160b6c3948073823601ca05bc63507ce02dc3f3812500121ca43e9855b036e0d4448e83a30c1609dc21282f10baa141c34886808a0f14fc2a1907d0a0d1a061b385d50e5224741d180091056459474a843505961eb41c485ed113a227c5c68807036607bc5dc86808bab3a5421a80090fa618445408389113e201c2ea869117220d9a348c2f10f5a061c156878f01ba0e3a0d9c01d04fa06ca340c3891d2a10d4178821724d61a041b3823502de061400e827d0082036c0c8954e8bab0bc410b87ad0e52002429f8543008208240c8926b285e467448990f703ae404424186911e12149a212c1b70fce04943948351123a0e8c30587ad00121f4c13b83e70c6a0ebc212853f0a864b2402082090a0e184430f82cb16222d0a283c7ad1d721b3406e915e884b0f9c1ba812500121f4c0db87e70e520d4448e83a30c161c6405b83810c6a109418c85d50fd20d9c7098815153e20ac54091650596141c23b85670a424214a6085f290571ca408a856d090614823f4c7ad030e1e3c3f480050ada18342d9847325911fa60c387ad040637ac27590568f1f11c42bc85b28c1b1ca430645d5824a00243e983e7084a0c8418c8375036e1f9c3948351123a0e8c30587ad016e18d417082e90a2e25ac21c85d5030e51cc002860d822a15b416cc2d90dc214822eac7ad0baa001436e817f058a0e3a2eac00904060e34162860d15d5109631a87e7036e0d440928729123a0e8c30583af07ce00243e9827711650ebe1ba87ad07ce0b4c139861f04160d9c75c80dd12490d460db81250fce18d430087730a8229920dbc3e7036e18ac09280090b9a1f4c38c87e706a20e8c8198d3286a30dd412b8414836f04943f383510a7e150c87681b700810d4631a87e7024a05dc3008009042e17343e9872907ce0d4423b8f1705960004a878ac886a30d4431a87e7024a05dc1d1860b0c0200242e687d321da0ebc6d8924505950ebe21283b9022e1ca4241801486a318d43f3812502ee0e8c3058601042e1ca40db82dd021e045c020840108e60ee421b42d5afde045a0dbc6350fce04940bb83a30c16002430082170e5206dc0c881de82ef150441441258fce02dc1c08635024a0e8c0bb8351075a307c3e9855b0b9a384423c82d486a31f9c0929033074506de0fe835082ef1f9c09283a30e4618d417b9106824b02dc1c084790c6a034430585d50fa6156c092878f02ee05fc8b287e882ef02dc1c084790baa156c38e8c63075e04941aa864112ce1fe430583e7016e1f9c1c0847901a217543e9855b036e10d43c78635111a45940a38177065a1cb43f58389085a514c4158367046a09f400e80d9015e22fe088816c90570cb43d6948709d6210423985b110561492446c4790fa6156c3f4c2cb247e42423c7c78f15010ebe2ea87d3024a09dc05b838107ce0ebc16584790e3a2cea356c36707020e2411a93e68d031eb46f5948b1a0e075c00286ad1e1216ca1d7c1210c1604943d680d10fce18d4308916502fe1a041d780408d03049430580d10c6a))) (q (ReplayFast.packedGroup 6 0x42c5e38a668403187c10086c486271ca428e43118e520b5a11bc729022e14820fec781236219fc81741658ade1e843ad84e316e62f1c0b1d009027e138c3d084d31ada2cfc82841098db21e54ad89563205e55ba071cc45024a038c3008237021216e4308803f0c6a02dc17f810102c636c44c8825882c718d405b812501c6180430882370b720bfc0fe81630fcd05864ff811109ed04266228635016e049407186010b72184411b82ff00b207f418886791b6233cc080816114aa064c702816309ee15b428f81092fde27fa0b1c33d02ca0b6a0b0c05919e618141cb80ab0dc6058c19e816105b5058e27b856d0a3e04248fc816304d50c462dc861105fe015c472820d0d8a1b1c23985a71b6246fc12c42ffa37a239490d800508e25434363416182c209aa11bc0e30c6a39ac30041fd81c6180431a8e6b01c6180405b8101024a18d411b81fd0c2216e45fb859d0ae636c406382ff077e46fc5ad42ff86260ee42fc8e8e846f18442dc86d90db636c45fb859d018e15cc12c84d713220c4c46385f9046e09920fed0611cd607646f9893e83ab00148de8fc881e7138c25b8259000a46f42ce81a11f92230449d902b03ce3952071c1010c6a1e843ad80e305fe1f9a071c63502021e843ad80e308e64b1c3f340e38c6a04043d08a4f016e038c36486cd237a17f4be285b302d64742071c635024a1e84080875b03aa02dc0718201000a067c31e80c70b664cec0bc97c504360c42071c635024a1e84080875b016e594c10686af00ae3a1c0d080e301de23047e480ab2615038e2d985ad267e03cc07141d580b611c433d86c90d86075430c820c82032cac0808471024a02dc31a860103fa016c33d85b90c225c8436381d3041907f6080805b00b202dc4808125020207f4165850d0fa60e8c3208719087210541c0825b01ca0494080843903fa1f4c294850d00021f9c30080b703ae128c1d187d3082a02a431082bd1271128e17c851085bf0a6cafa425b91b623a455541fd820211c402d8125016e18d400487950a3219fc30090650d86187c4a1811f0945040605b825b0b0e040429e85510a9e1804203855f0ae215cc23d87d30b3a0b2c286800114fa23a469685eb07923d2c660410184b616242c5855f0a5202dc31a83810ace15c431e857308f21f4c16f8b2503fa1b248de850d02010b7e31a8e870fa602dc30083a30b3a0b2c53e82df0fcd128e01f803b0a490b7ec0888e682031c7436a88730a0a140c080862f24320c643f3821b0e460b7a12dc25b08c32cac30044318b7a0f5462283a684b72cac12d43a189aa0e841ec437d9f521f9a12dc0b704b60e042948125082a09741d1837d03ae10c4002859d02860b2c3e9850d00021f9c2fc86410bda11e444b8d550ac26042218c635016e049412d837d03ae14a402b80c708c2128c292843109861e54817918f0f02177c89f93dd0349130e16583a30fa61f9c10d85f904d609942618cbb11b634b42f983c92b05130e05482990349118605b80c704b6049423084a382f204dc0b684898bf21f9a230c6110b720df40eb88b90a490df6294803f007630ec29295dd06ce00fc1d18381082a1f9c10d85f90e520b5c17090ed19760dd464588da84b702dc31a85510aa6153c93786011eca30ec27184d106d609642fd8595036f0f645e385e3097a06444a04143a05e251a092c0b70c6a06dc09283810286154493786010746082412d91df06fa10962a9854f17de154461d84e309a20dac12c905103da3f7a1bec1250702050c93781b70f5a18d4238904f06df117c1b5c54f0aa6154461d90e084b7096c05b4143824a0e040db87ad206a165a092c1b70f5a02dc0a1812506d616cc23892b5071e0a842cb436b824a061c2cb4125828606dc3d680b7024a14642a08b250e3a11e4104836b02fe061c2d1836707ee46f4286825b071a09b414b912d06e90dae0928b25041202dc0a187ad04b60e42092c143091a06dc3d680b70c6a18041d18125084a18448b292b502fe50a41c7829702fe18443d6891f185a0dbc2f341258c02050c0db87ad016e18d42ea836b024a1b3468385a30e010496286848d0416082401281d71a560d9c11a812486d714343e9848d0c3e00946958367046a0dac10481d7024b0df41ba8297024a13dc622819686fb11e41d1825d09110dae30f8435071200946958367003a123411a82cb0a521eb41b5808905121f9c194839102de167c35680db08ee53443f7436b86ea330c8b0859f265d096e19487e683af14fc2a18040828706dc05b863504b6112c30081d702860bcc3f34143891a131c0a18461004a34ac11a8367059617543e980010a1a112c1d1852905c2010429f836b06fa3b6c1ba808914ea45da1bec47904da0a5c1ba80891b810dae2468461004a34ac11a836707460b842e8836b06fa09b414b837501122f2c8bb437d88f2010423984610baa1eb41be832906da0c5427b85b52bb2130c6fc437d886a0e240128d2b06ce007424682350f5a128c1c98089051205bcabe436b84060df41b581a5008e1ddc18a44c7828611842ea87ad0bc2128c11184c7008210c40c985e6898f112c0a187ad007e08240ec8c3b0d9a3ae42f3859b0edd11861b0829f0c3e0e0c0118a5b0081075e22586010c6a16e40eb425b816e12340db87ad0c6a1184263825b0b722b4c199817f018e) (q (ReplayFast.packedGroup 6 0x18ac105826d13a2491a192c31916820e2a0e4c32f0fcd03b61f382d301da07244e7862b0416491c136981d0706161a0e4c3e7248e18ac0c388250d2603b4136832513aa152c3a4825d13a60724379929509b228944e341c98b0a1e6446288cb16a636fc4e0832f071e0e4c83281ef0392198c9144325864a0f9c02e8e110a22274c1f392470c56061c41280ed04da23a45c486f3252a270426c89c708f6140c3978505079a2732288c3e7248e18ac0c38325104a1a4c076805d0f4a38444748b890de64a5426c89c70aa22adc81a85b7077a4082192c69301da0b4c315826d06320c943a4891d15421ebc388803f0aaa1442192c3e713a60c64923805d0c5609b40c383250b2a1bcc4628b530b360e3c1c5879903de59fc3d7459f8af214722cdc9d304ba1a4ca69459587ce491c315818701da2094169826d09b2136c2ca432587ce491c31581870632209407682d304da0c94379929509b216564e3847b0a0600fc2c395988a070da4244c09f127d0e1617982f506d10c960ab83e7248e18ac0c389d304ba0c644d4835504da23145a989c1070a275419280090f3220bc471838f12ce1034964438582ae0b4c0d5862b06aa0e140f98323105a20221c2c75f13a6232c6df8693290a1a620e4c2e1070a33dc39c413389d6206a076c82507ce491c169862b04da208407681332e5a07243d7818709120c641c7838b0f4a07fcb3185030a0b0f9c26c84db0b35140e4e9864319ca0f9a244c3e7248e18ac0c381332e5a07243d780ed05a609b424487a52afe07bc10281ff164a140c3ad86351f6a119491885b3000a157c2bc871b0f21122641089d3279e0f9c099972d03921d5c3d741c987ce03b4923862b04da061c3cc838f065e2702099c3e7248e09b4076862b106a0b4a076c3e71352491c02e82d30c560b840e48489139e082c30c89cd01da061c3d6831902661ebc19c825d13a614141f08587a5922702282c7ad030e14142af84eb0d7914161f383190f22140c19589c086731eb453d830b05ee2ae4225847328b63a1cbd0877e8267491c31581870a9616144778471067204ca244c62b09121412288c62b0f4a0f9c9238187104a0b4c27584392a2a423c2d8846f000a2adc2af81ff103e288426d83190f211416315869307ce491c0c382e1104a20844e9851111b6237470f8b891b7e1bcc94a84d9138e11ec7c887af2962199c1f1903c83930b8441283e7104207244e685872e5a14144e98643193a14422c3c2d30c56082c1f389a9248e03b40c387ad0b2907261f392470c56061c169862b04da161c0ff819d255e07222c3c2e1104a0f9c41092470c56161c3d287ad04ba274cb9686430e6e236c5c486f3252a13642cdc9c70b2f18f42ae8dfd28b9161e1f382d30c56161c19b820b0b2b3aec06e89c08b17082ca4384eb08e613442d88a1b14f630ea2c3c3e7248e18ac2c384d9017654549a1458787ce5cb417088210de623145a985050a2309746c189d28a0b1224315450389b2137631e85b089130bdc4e044398f4a2c942db428b821e0052134ca310c7228d20e1c22305161e9a072d4f11479038e12e83a30dfe532205bc635016e038c3b9860b074603941c085511496070c23d84e320120964085890114ce016c1ec41fda58e14742908401022d070e96985510eb2157423d81c10b721b9c7028f750bc50706b9096912f4d06262a0872115e1039605b80e30ee6182c1d180e5031215bc6a68488837b14a44998540831312341e483d708be0f4416587890fa63a641c482cb0fa617cc44e8855015610e402d8635031210d41a481bd06ce08d47e783a90bbe069456741bd988a093a0c4c3ad0fa617cc44e8b8d049628541b382350f0e0a7c14c841506ea4f3418f896b0faa2a4c3f287b481cb038c1d687730c160e8c05b863501ca06240fe84dd2802140c3438bc7069217940e181c1037a09a406388d88a070f542ff90ee89bb0e241e4848d2e6216e4bd383d50bbe10d405583a91e325f341b382350e423f3c23c820d10ae1f74403808918ce0dd414b8414841b4e141064489b0061f9a0fec0e3016e182c1d180e50fa62a8c3b9838903fa10d4230841515f2122426e879306cd137605b80e30c160e8c072850d05960eb40f887d3154618ec26e828f003a140c18f8505115e23a434f8a7d08ce24143ed89ef12cd141626e87ed1a5a3e8c3398aca8a070a3c56484c3826a23a2244c0e30ee6182c1d18a4b2f9911863d2837c83fb03943e98a550a1a07f2106d65104c907f652a82cb0e32467c47487610fce157c6a698028313122405b4143831e0a649c641018b72183c1308fc91b21039681792e881c702dc31a81250202038c622846109865774260838101ca1e540fe86d70db6062481780cd018e050c26b41898f2a016402d84710cfe04cc36486c30312187c01d820c828740bc5e3814304d617942ef81bd0349131e3ca82592ec60334238902e8983577427190c504b2042c267925907b211c42d740e581c61f4c00080b7024a04046228461165614341d184c32bba0d9c12e82cb082a03942608d2d0bd9130632088db11d2096c69287630ec210e43f38a7f0e52148426085f305c2225c08b8b990b76315c818837481cb1f4c1d1864104ba105407288e920e2096a261c2cb0abe15c42b387d30a1a29f4473868f094715bc27190c5096e) (ReplayFast.packedGroup 6 0x236c696861d0c2a0cda0d6c181074609740d683ac84eb13ac31e8274866f157c2758275988a0c4a0d6c0b724fd060e05b8696830303b413a89ab035a060417082d3037e18ac1368187106a060c40f84f1066e0e2c0ff8596866f157406e4183837e18ac0c3882501da09d44d582d3030626fc19b89bd04ba06b494a88c516a613ac92b839fa4a61cd439484830ace14a4267851d0b5e0f5caeb43378c560b4c0df805b03020b84195c7a52afe1d6c1028b24835b209416980ed04ea060c4df832b2e5a3e944db805d079a29dc4de9295035a207a195c2d303020b8413681bf106a18aa0c0c2d301da09d40c1862b00b60604331832b2486483a195c18101da09d41698183137e0cac30c94108657060407682750871080631e945c839314847bb8014830318ac0c088c3160e23145a982d301da09d40c189bf00b626ac0e4825d15860c6419b935683931e94b6a418184da18ac16980ed00ba09d40c081ad137a060c4df81bf030e08040e4972d0de6136412e839f0abe1d8419588e68403060c4df926f040a08021cfc1bf0c56061c2d7846524ae39f2100c52924de24e44d5831905e60e2a0e4c181035a0b4c0768275030626fc4de86f309b2097402e805b037e18ac19b87ad030e0c6449c8eb50a52239c2d88b530c7a1cdc0f5820101a106b602d81bf0c56139c0c387a50aa22dcc84790408303207c0e488c3160e03b413a81ad137a0b4c0c189bf00b606fc315826d030e1e940c0839f13561c6c17b8338830303b413a818108730b4c0c1920e873f2b0c18c89ab05ee0e3a19cc7a50a821d6a0d6c0ed04ea1cb40c081ad118a0cae5a99356835b072440f418185a606fc315826d0416607440f80ed04ea0b4c0c181bf0c560cdc3d68187104a0ce426d825d137a1f648bc87390a521e3c0c0405b8c560b4c0df81ad04da016c275820b303a00bc3d68511030e09cc82b866086274c6c05d428389ce18643758bf72d2509ce1058ab90f460a0a0dfc0ed248e0e7c1ba41ad8c560b4c02d84eb01f104f603e8a7a81f3061c32c87a50a221974217843880b718ac16980ed00b604f413a818301f2483c0c083370c55060606e89aa81f3060440f813d248e03e4244865a81f30b4c076813d04ea060440f924700b618ac136972d030e13c407c86570caa11d421c40f989e2061c0c189bf137a58041e689b70c2a16e46fe8369040a077422b966507160eec4478167012a03e20c0c1ad104a04f4076827504da18ac9238319135609cc32d818105ea06fa139c2d301da04f413a818314e226fc92386350c565cb494a88cb1186061c2758dbf160e0c4c34b91d908ca157c21c965f0b5d06b616980ed027a09d40c18a71137e491c02e862b04da06b4b968e1111d22e240e4d295104906b60c189bf0c6a082c32589bd1d6a239c5a9873705c2607209ec13d06ea016c31582d301da09cc32d826d06ce06b40c0820b07160bd43f3413d83920e8c09e825d075a156c3d780ed06ea09cc1b3805b0c6a0b4c315826d030e115400281ff0656239c23788a3071511be3f3813d03921ebc31a83a3005e09b4315837504ba03b41398367030e016c22a800505a607fc19588e7075a156c23792c886572d4c39b87e705c20cac1c54455827a07243d78635074611541708ecb11aa2c1c0ee802f01da0dd413983670c56061c1d6855b0cbe11be573842f08dd115631582d301da016c1ba827306ce04f43d7855b075a07241d181ad030e18d4136959908aa0104b2f842f086614144738b530fce18349298ab707011416573846f8abe166a22ad6010393016c0e481ad0c550726315865505a609b4550413d8c5604f4325846e827b18ac02d85f705a609b409e820b0c9a1e5c09d413d8c56016c2fb80ed06ea09cc1b382d304da061c3cc8393027a07fc2c285b3085e11d202dc0ed05a618ac282805b0af609d4139836708de15d40c387990a2211540e4878288ab15d422a965f0b65144610281dd2afd11be5b1830b0c5104ce34788ac80b71ebc28280ed05a618ac136805b04ea5cb409989bd08de0f342ae89b6891300ec244446f903e03b402d827504da18ac1698133137a491c0c387af0a0a5cb42ad81ab06aa199cb00859506260104b2f840d08de16bc41284d9252a36d446585371b7e0c9662d8d9486271ebc33387190ab60b4c315826d040a0774412838b252a0c6458541338caa152a02dc55b0f5e141407682d30c5609b41d6837504e60d9c0c3858716c60e8c55181330596144440f859500b60104b2f846f0b35016e2ad805b00b218d401f820503ba0c941c59671248a31941a985290a5a11dc1fa83128a232d8c1d1825d075a18d42788dfd06d20b2c0c3803f040a0c94b19851082671ebc2828aa316c60e8c31580ed06ea09cc1b38187075a156c02d80590c6a0b4c13685a7007e08140ee8325071659c41a985290266175627885d19bfa3032099c52905a61854076837504e60d9c2ad87af103e16542968483026608da2d3cb630746141431580ed06ea09cc1b38187075a156c3d780412cbe11bc2198ab7103e16542cdc4eb0b5d16562af85790a5a3b622c3c62b0a0a0b4c136803d0076152c32f45558c2a0f5c05d454b80b6016448e890d15410a0e18582828a23061c165866b0ec639d4b38450581da0b4c315826d0416187c282837504e627441b3450585a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x152e4da962d0b8514160878b62802b12fc7f7801489cb0a1c3b5404f809e1c7c3c581cd88f6138c2b88594809f013c81987e7009e073400c90330aa23b0c4d5801900b6020c04f8ab91a765292027c01900b6013c1f385cd0fa62a8c459404f839a13c42a8804f00322adc1d4847b0ab6303402d84f2809f15440e68ab707523b0c23d84f10196156c00c805b0e5a1c8c606804f0dea23144618b95160e0f7438d89dd0abe1394b3485052a5a0c7471d89ca89cb11ec52084cf072e524a1eec56708fa3fc428e41cd839a1e842a8801908f6402427183dd13461394325875b027e37cc84e8b331fa611c493444e588f6138c2a884b70f42169c49d41cd8ab6154400c84e50b9a1f4c80484e3039a3f1438d85830a960dd41b383e7082a2b342ac454b85c2152c3f3458388f612dc1d482b90e360eb405b966b203213fc67644e58ab6006402d855109ca11ec80484e3010612dc1de858305c24b1c9f594c727822a9c46189bf160e15622c1c4e5003240247e2855b0a964faca6393c111862c1c4f4855989c611ecb3489dd0aba157c6ad454b8aa2138c0858723207d13962ad801900b6154423d900909c6020c25b81bb0752139469d801900b645ac27941bb9cda06ea186c1c9097d073623e87210aa240242b38fc50a41006600c8cb50ab24adc00c8cb5061a07322a3d4a9147911660b8854a839b006417e8cb50ab2166c2c181cd08f6138c25b83a90b0d10c64f88a29133a3f5467f40198aa20062215c43107aa101c22c880287d710c4203805908b2245200cce0300310f6e1ed83ea8033151c39186d90856160c0e680192012138c25b83a912a6161e02e84f28a8f10ac10a875908f6308484b44f58806167a215c5870b06073495b847b2012138c81d80a3096e0ea42a385810bc21c8c0648397078210aca9392790abe13d431194468bc34adc2a3847b09c612dc3ac89210b4f0e5c06445878b0607345f9804b13e21d6431a8d488b0715442c385828b3732d417e8dfd0caa0ef43508aef097d161e23d84e3096e161c3f3459792ba01022c3c8371051006661b87a1042a529400c8ab90146091caaa890a8b07161c3e9858302bd165626891f7099d161e59583ad07ce105418e857f1c2223a468481cd0499151e7699008876725f414989ea823b37f401e821502390c3e4bc829313ad0afe4fd8291134d08661368928839b4b842cd85470aa2086430181cd031e253c2d384d90526165a0e6c595007a00fc13685870432180c6fe80230b36151c10a9101039a19541d98368839b008c15f830f039a066c56245a78432180c6fe859b05fa1544663818f129e12fc4c184d91bc1166e2a385510b2a08642c3821504da3a2c1208603031e257426c85970526261c72289828b2f5b144fa45958432161c10a826d196a3a2c1218241014601040c586028a8f15442c3821504da1e842a38cb504861d6c0518ab88a8f154461b86d923c60c363d084e307b908662c38415061a0862187c023057e0742186c69d06ce0a3c21a9471031e4fdc59080a31e4632d210cc5870432151c21a830d1652002418780a30082138c4ae4547882a161c0d5828f06ce4b7c4938e8a843310542c3821504da11ec2ca87210dc6151c21a888304320a3c06083668a8f151c390847b0b0e0854136859705fa32d42cd84bf1fde0edca37851d04ce066c52f459b9492100404d459788f6161c10a86e304da090c04d839d212916562c38215061e028c3f3872305fa026c255cd4b00ca046a186c30d2b4d0c3e23d821504da506412181d905fa32d41878b29023b12ec25f83b70f0e51bc255811d0101161e14e826d0b0e162c136829d0b0e1f9a2c5d71d13ad161e17e90b68aeb061c2788b008a9705cc01445118e3e2b92282c9f11466170a244c059202911be2f58a2688ab5a44a3c44398fce2c9432987a12da90fc612785f91e310fb62f29103048d0ebe39087510eaa077428e8521156256aa169ca5f0a3a100c11b41f38c3e5ca20dfcc111b8906b62968bb1140d060629691d280b718ac0d68181161206b402d81bf05a618ac13681f3064b18641058187106a1eb4492924313a246f491685730b1507ce0c087e70f5e060400082cb035a18ac092855b00b63a341d782b8835b060402d81bf05a618ac00f8b170655060e393870a803f007c0c187270e1618aa0c1c1810fcd007e0c087af1546007a076c4eb0401007e0d6818107120eb421c855b0f5e060400f88eb1b7e060c0c083a306ea1ebc2ad801f11d636fc315825d01da0b4c233846903e606041d182d3035618ac1aa832483e706ac1aa82e9016e07ca00fc529037e18ac0c38181074609741ba80ed05a61d843b1855f06421f9c1f8801f08ca0abc2d7896709e214dc40f401f8abe0fc406581ab06aa0fb400f43f18a5214d4298838108fe11f411b43ed85d202dc73e401f98b629fc4b3869f0f8625bc457801f0ac20d5c1f883ed093214e221cc62b0ab61ebc0c083a3075a03b41ba82d303560d5441086431daa0e8c321825d0712119c23481f305d2259c67782af8ec224143b141f38e6e39fc46a8b070ec607cc19082ae835b156c3d78181074609741c483ad01da0b4c0d5862b06aa06b423384391042190c39a967111ba0c846df80490d3220340f9443983020eb43d7855b07463b642ad818107460eb40df82d31ae6) (ReplayFast.packedGroup 6 0xe7610d92a9067628521aec4830ace38842fd84d08603536c4eb42d9880a147a166c2cd04810b3e2418567099d0b360c58b24850f00644ed423788f24622112d4af086907f617e82170e462c942a092a10956024cafe41db8dc2121a00bc479002d072e2b68004812b11e41d88ffa801f0174a648b9d08924942003c00713d2001c007805d0fcd003e003800f13c602543f341a78b721854b9097a703d6211a04ac9d9003202544eb41898a5e591a04ac66727d6276c94a84db1196230c6df8b071fa238443b089890632055c04a8993052242a423389050fb608dc4b38479135614bc10e8bf1010e25e204ad29511862c1c708831911962a7c33397a729d9003e0038019001e02543f341338e4205da04ac0950266286494a8a0a82671bcc11a86f50cce04cc94a89eb1d560a4414389c5132e5a144d741338dea27b41188eab050e26644e39685136102564628b950f71003e4f1800780321c8c00380b70fa60eb4551800f012a06243e981330afe11ac286413386ea1f4c5518415034e04cc10d8aa3075a0e2405b8fd10d2e1a6467f84352f9a072c136828523d628541b341cb87120eb423387191546130c1c084790ec624bc18c835900524aa4297808b046a37020d3c7d30e322bb20c4c2170e460624be6850c8313085c17e87d30e320e2420a801903124fdc21a8cff115e22ac4008b070ec60c6410e8c6706cd06261c084790fa60e2420a85cd1c2223a44758b0710ce1fb46df84210d2e33fc23384352e4608d414e836715fa116404180db07ca1292007c0070fa600641c083ad071202dc20a87230c2e0ae485385c3086a222455f8d8b07ea003c1ba817708f20f0c1b381890afe0a9428641898e32424a0bbc5670a822bc2007c007075a0ae43e98aa3016e00641c086170b86222455f8d8b11221eec5838415214e10d40bb914b08f20c6470887690afe13ecb4282350941001e02e8019000e003c50c8a0b252a23146dc80958e46159c2a0848303121484166810f259d003e1678667000e003c02e8723003202540d389af13d6139475586f5138a232c54f846b0bda280a0d3c05d252a230c5838ae71c22157c18c8189252a231402e8c2683133ea4391854109060b640fe916a812b199c38c805d13da26c475584e5138e1bd458188c51196157c54f846b1422358c63183c908ee0252003c00f0032001c3d581ca800f003c16780190e32199c003818908f2069c4d789eb09ca3aac58189c518de157c1b084c4834f017494a9023118a230c5ca8b0722365c5c5738561046d062600c82cf001e001c33387190e46159c2a084830a3a0fd40c489af140213948a488110de9062624185670cce1c6402e84db252a231446588c3119a2e546df8b07171a446c86397171fa22b9c70884e5044a0594755823712c6055caee8b9d0fc2260c34f80b501120d7406a4007800e283c4d884e51a91003e167805d0e46006410b8177001e062450c8a0b252a232c54f97cd20f1062617e8667031227ac75589c527ee265c14886f503e2334c58188cb0ac636fc5068bc1215106260d3866705fa0174391801913da3aac4e393f713320a4437a81f11196230c6df8b070d32384431a8319060220a2007c1770e3a017400c800f145e2864505847919f5003e16786670312069c4f58a01001e3aac4e28d4905220eccb428996834f017494a88c3160e069c70841898cce00640038a0f13da3aac4e38d4905220a4c4cc968512fd05de10b82fd0e4600642b38541090605dc28e852108520e7432e891903b6244c12084eb03110b3e00c8a3d14260b3c23c8a051426136c38c8c6e859f281400c8a1309b61c6402e87230ace15042418521021e10bc4dc84e50dee232c4618a9f160e113c5b1916b059e3c5c518966929c219dc22ac1570fb5113e5028a1309b61bdc462871900ba00d4514442f940a05dc1ce86351452341494a423795ce38440ab823685b31c8c5b1874b021e0b621cec50502ed098e0878d4a846f089401441cb952a16020e0c4831c41062639190df05fa45ac00c81c101d616bc2178475089e06220e0d0f70333120c11b416593e228bc51489231395058e9688683238903ce55c85512f8e12dc09c89210b6e0e5c3538ee2815727844c9939b138102566a68e20808711ec021868d139202ac3c283d515f6135a027ce210e9e16f419d833d28de4d0c26b40198032154402780950a32380c99997c911ee3954020865d027e37f425f83bb0ba602ac5744095809e154404a87a108f64024271825901e6058c92c864b0b3a05942d84163809e025481980f302c61f9a079c4e308f6268c36b8551096e402481987a114b2093c04f839707b22ae407994a482c7017400c855109c611ec25b83a9012a268c36b804f04b2402481987a1127649640118397128216dc2d8890102c600ec238855f294a06640ea86350d6a1aec0e09427118a230c5ca8b070b86279451741c18336072a04ac04f0aa211ec80484e3096e070452c839701290706804855109c611ec25b804f04b2006492c839d021630bc05585af0c7a15bc0e083d914cd07062dc81a103820b241338263099a11521cec019009e4024271847b04b249641ce8551096e1f9c00c83a90b0e15663b582930dd10e76804855109c611ec25b825904361f1c617839d232a16bc01e863d20a22ccc19d8da30b7d)) (q (ReplayFast.packedGroup 6 0x1a195c97f051a26c217bc54d000d08de0418848837b11ec5d5413d89061474290806b291d03e607c81bd027a08ae82e8a18827b03e400387a50aa2472c4f440f9837a136407c813d000e1e947d487b0827b001c48e86d90f4a15442f640f981f2001c09e822b277608da176d0f71f1508de0de813d046908ae0de81fd06c208d20fec007053e1e9431e833111be103c12a878715421b7c37084cd1e79057e77387a6827b174c07cc15f037a136400387a500ba525409e80f903fa016c1158efb1196230c6df8b07046e061c58184f30abe112c2d8423780b63bec4628b950956137c4c289731dbe25da115ca29139e28c44d08a131bca26e20fec0f9027a057c0fe859081f304f40de84d900ba001c11b805b1df623145ca822b01f20b8417b911b27d611244ed422b846e016c0de813d04561c8c1954237827a057c0de84d9000e1e9402e830703fa0aac07c8237164a062c49582410db62b8211bc6010e36001c18394951c7e600436c88f10c6a39b487b94d514ce13441e4855f29d223a470f8d2d0b8a11ba115c9db09be25e209ec15f000e1e942a891cb0b2206f426c847b0aa240240af80070f4a178409e86db0aa2001cc00807d0465057e24781bd02be0bb402d85950672016c77d88c5172a136402e8723045608dc25544f38cce2b9c708855f063216d41c884651ee112ae6cf8a0e893b31ac444880f09390bb600387a5046a0ab40c382ec82bf06f426c80070f4a154423d91cb096e0ea42c38551256e057a247c1bd0956016c2fe848f0e460ce2247c1bd0bfa12ac02d832b0673017427989db0dea123c8c4422b800e1e942a081770ace0b3c2d6842304550cae26c805d000e0bdc386833908f2462437a40f9800e03e41954339800e05dc1678339085208aa2fec1bd0956016c26c80070f4a15448e5847b201212dc1d48efb0c46157c81a85ae827b154400387a5229a04f43a845959426136c50244ab800e1e941838dcb0c1a08d20dec007037a247439087110f4a3ea42ca8b6913b506f60de85ff0c0906f60de8a290c0a001c02e86f311862c1c57385fd0ac201745738e1102ae092c1aa8bd8837b39143028595000e1e9402e8a130e3212ac51881bd1372187414681c3130e18860c39047142912ae38c8a1300ba1cb40de89b90c4212ac23b84790ace57744c38a0501121bdc4628b95162a2e6465c8f850a765ea2310c28d03860a944c341bd800e18049f98479010631ac44488630b8a06f431a98008a7704bc29d46058c0a28bc51e86370b2a188402d8cde8c4307f44f4461d90d2328a302c59500ba187402d86f7118a181450789df0e32398400382f70f4a150477c46059c8a181230ec59503fa180479588c513b611e4300871b1d251836053832a8c0b165402e8a1314521c64302805b113626e2302c59513c607f600387a503fa472a300c0070e42150471f45ff800e15344f445fd9452150400387a52dfe472c00345f795ce362c2af8a6c89571c6425641fd8aae001c3d281fd0955165600387a50aa2165448e86d909c617b6378836916c63ef22cac5950ba7001c3d28551201206ec2e985e189c611ec25b86f1185e16b42db856f030e2f1c59945d389c6402423d8551000e600439f80a300fa4bc20ddc0070aba4ad4271847b04b200140d08965008e154425b90090f4a1bc40dd9051149e09aa2cac551000e1e9423d84e3096e16541de86f116c641022cac55108f6138c25b83a9000e1e948e585950b0f016c2c345af8aba138c23d8d5a8b2b154423d84e3096e0ea400387a523964adc71f98010db601f41198f2f0b0d057e271847b0aa2001cc00807d096e0f041ea80c8803340cc0af4007800e1e2c00c8fa902bd117e05b8c788033001c22f85af000e1e2c38f8019068713642ca4019800e002422f871d016e0d0c2bd83e700b600641c08479057210542e982cb0bae1a3c63587d7103a218c4538505012a21344b388230499117e003845f2666057a22fc45f09b2001c3c5871f0b2b15c4622859488bf174c1a180070af6139402e878b0e3e002400c857125d2396418c866308be4fac2f085e788f231a22f0c05d138e284498188cb2ad2104222fc00725d20c643c5871f1cb215c41a1857b09ca0174004801925a2117c37b88c51b7210464e3871d0821174e003816382be1c7c3c581630e6516be99987e68b4f57e4165459f95b217122cdca11133235dc76f40c58532063c06290e72719144610a829915a90d0e00397e506850bf696c82fd0956205c55c4343800e01ce38f8c370f165adc0af85110f161c7c00482fd042e1d5459292a12296352c1a180728a5f1bdc29788c485df0bbc3e691c68b0732944e545818ab61734707452f80ba00d2255c72305fa1d4a003c00709550fc610d83f0898b55d41144449973258ec6314007800e11244f442878e3a24da003c0070f42131432585812066006414387b10a5d160639085410ea10a1e0039033050d15fe10e829b11f514be23c871b18dd141623c852f26b51316003801920665c044ed424f849e3c62261c26d0ab23cec97a80bd0e810b8e1718226895711243f344878de611d626d89c488d71e8422cc5410906159c1d7444f8dea23149f58e6113b511268198006885f1c649b54421822a15b4290440584f627521f2c56706c10f0e50889b7185626121d8c91712c5) (q (ReplayFast.packedGroup 6 0x279c58a84a5140e11dc2b381318e52013a092c2351362044e4d786f3118a2e54079c007136a26f40688c8480f30bd42084073963a275a00cc007001a27c42658a2c802f1eb4105829f05761d02009c007137a26fcadd89b08023086c1948310801b0974003c01300ba006400380170ab6085419c87e6800f004c02e800d08c2001a006c01300ba01cc1b3800d0032004c003850d0f36175a006c0070022004c2ad805d00e60d9c00693bb000d01ce009805d05720dd40068435051203cc286801300ba01cc03c838081e7004c02e8019075a001c31482e11c86367a03cc0190026001c00881bb0ab501ce009805d06ea003421a82b9016e312a00cc013000e1e8c0c6801900e60c1c39f829700f25e9432585b90c2206443ad88b9028101e60098007031a01cc00c80f3066646f40924019802600642864073802601741ba8007031a003436885190a1a044c21c8381004a0e249658d2b06ce552415c81931fa5004e00980070f4a01e4039837c80f3001c03c83070026247436d86d70c9660045928209032249ac1f64079800e004c3d28fa900f204c41f981fc8263004c03c8007123a1b5c00687be80f3001c00987a51f5207f45958013000e247439087a51f5201e402d80a793b61ec41434079801a001c0128d2b0026001c325891d0e421e947d4800d02be26ac4ed897913b211e404491751a4e23142948b990989004e00387a5014e08a40538079002607ac053c01300e6029c61b86db000e0c1c0068dcf2949029e003801300e623fc00680a71e5e04c2053c007014e049432898008263004c039800702ee4fac47f860113b625e423c84df18d10496003830701e609c4198863d07ed029e2ab8c370db6001c47f800d01e64fcc14b8271256a43dc84682110cf644a2009c0070f4a029c2a891cb0fce001c3d280a70aa2472c4ef800d014e001c009813102be2a3c36c8551024a43142718fba8227001c54785510f4a138c0898ab90e8a061461a85b70c7a1aec3804125814e001c3d28551239626aa089c551000e2a3c36c84e3096e431496581310f4a1d6c820830b16024a8c599837f02ba15bc3678bc6814f044c039807985720e0400387a5024a1f4c0088079014d049603983ad1b3e222455f87191b160fd485184790265044e595846b02260b3400c8a2e82270b34110800d0386001c38e812502262862110c221137d0b361668b6685ef0374002817f071d0b3616690330496016c38d89ab024a276a166c2cd13960bdc4ef42cda0660b32192c475138d0b36166871b001a0c940e189aa864b001c0c387a504e613641928125138e0a847f4891109b90c964d882fd89b626ba166d03312f240cc006815f17fe09ce14389da83fb01cc3f341eb8fce05de00387a30e460bf20b1c71b0bcd049623c849d050d03ce00382970e7e0c1c3d1800d071a08240ca40c9973218fa053c07307ce00241d682cb0cca2c6200bc073000e0c1c314400d802e003406480a7002e001c00881a70ab5032600b80070416063400c850d0c320d0a053c01700ba0ae43688007001a00442ad81bb054a029c05b838907020d9c5f48374801b001c28685d70e3e003200bc1770032032400b80070f46187c325917f089a07aa064c0070f460c1c15583a5165e0dec5428ab90db60b343ad40958572186c09282cb17b6170a00bc0f3000e05dc3d18095002e1544271900908f64b2c25b80c903fa30d495140c981920e5c5e383c1007a122204ac007030e09cc15b84eb1222415c820401782ee001c07980190f4608d404a8163137e28bc50c898d146e005c1468089194615044628b951732416c262416382c61f4a04ac177000e1e8c19281fd012a15041d74095800e05dca9a8b2b08f21c6c11a8c6318d6213c462888910c61bdc04a8983136a535c50040958d2606ac04a8adb135d025611a80950a0a0a344b3897d12b2561a192c177000e2cac11a846b00b61c6c37b88c51cc254d20f5c00704161e8c3288d071cbe07ac2398a7b22be410200bc9bf1416286454a801713190aee0bf8333072503ce0bb8619000e1e8c15d855109c611ec07992fd08e6410215dc0072a6a05dc5b38177000e0c9411a82bb041618641a1805b00221cb41cd89bf14162a544ea898d22ea02244628b95162a2e6465c84a51f0a384c23c853a87370aec0bb8325000e082c30c83430f460e6c22c43af89060eba192c00704e60adc192441181ba0e421cdc05b0e3611e41cd89af09da41621cdc47900b63e521a1c29f054a214215dc00702ee10e43d190050fcd029e00387a505560c1c053839b30021b6c166417780e6001c3d2837d00e6001c3d28177070208a62a891cb0fcd05de03981630fa61c6405b82b9075a0e24863909911121c840bb8abf07ea362a0b1c0070f4a002438f8749039a0ae405b838117c20e2207ccf6d0fcd01ce00380f900261d240394013800e03e438f800d000e03e43c6871f00260d0c07c805b0dee2314003857b0e3e002402e90870ae20c64197864508224fac730401380b603e4003857b0f1a1c7c02e801302c60aec9f5914d0aa20b8453d84330452231437b84d90c6212e2114cb9918c608a423b8fea82c7058c07c44cda0f228f2255c4bf07760432254d5b71431123e146904488df4ad4106444b8dee23145cc95b71425103e29484a886c3166c4e34339a1e6) (ReplayFast.packedGroup 6 0x7c1438a2d145e0c2c19c89f12f863b1a19cc007001a26745148a2d0dea231446589df16a62dac39b82e1140211ec2ae80ed10a6260a076c7ad030e51cc076430b800e03445164287850e0bf600382e3819e290a143c0cf050d0b5e02e8916850f001c4ab80d1000e0a1c04589f90dea23145ca90490dea230c58388c517320b8c166c05d07610a1e04580d101931bd44628355019109760c2807883fb14cc55a40e7801a27dc32186f5118a2d4c39b812f11862c1c02e8cd30a622ad44b1892f12d5022e37a88c5172a26d404585c4806b080c002401f83fa016c00f826f01ce001c006801f05720e8c01a83ad0c8602a430d8fb681cf007c3e9805b057200d41d680e7070107f6003800d003e0ae41d18035075a190c1c081fd26c200220fec007003e1f4c15c83a3006a0eb432181fd0152571a114c00d18d907f600f82b9070200d41d681fd103a22b44738007001a1f4c1d1864306ea039c2ad83e7191205dc1148dad001a427c4b34229801a25bc2408b9d2079039e00383a30c8608a412e88db1c3e039a12ec007001a0e8c32187370fce0b8400842299b5a494a0fec01f08be0ae2073c00718e20e8a00fc007001a00d400f89b1141e285c50996130c8627b48ed95351331007e00f80e7136a139437a82fd1189039e01a801f01ce07f42bd84e5061507f6003800d03fa4892073c00d003e039c0fec4e50451039e00f80e701e7016c2ac82a51e75039e00389bd006a26e44fb86f5118a2e5407389b8803f001c006805d006a007c00480f3145a4f0c0c040f3800e007c3cc857b006a03cc0fe826d00b6070c146807f066a25e40c38961208e0e3c102858520ca0c548e1868a83fb00d400f80090f3215ec0fe852d13ee15c488a89e2845b01fc4f141fd801a001c00481fd13a65cbc50441fd800e28aa079c01f0af62a2c079813384da016c89181c281e70c2c00fc007001a0d5401a80f30266007c5168a01145228bc51384db230250145238da1118a232c4618b53153e2c1c84f8eb50f9a055c4198ea70645007e003813301e600d4143801f03860a3412a93d2838b00340fe4133800e03cc01a813313be071400f849b03850716003800d00ba0d5401a8133145e28b40798a0109b63684514918111862c1c4628b53213e259c3fc81bb13be23345c68a79038a272c6ae96610902119c06890ac838b126c7b6899d0e0e260a0ddc00d1bb904ce00380f3006a06ec00f81c3054a08d409941bb801a00d407986f5118a2d4c08981bb09b2165426d82350f62190c5058187073d044e00381c481e700d44df89af09b646044628b952235039e72284990a95022e0039649137900d60038113006a022c136805b0c3608d407380b38f5a0b32045c113096a00d408982b901e6143430d838101160dd204ac2d72a063104680408b801a17248318889092231aa01ac113057203cc1c083750712022c28687d3006a016c12e847708f2159caee8367050a025420a408b800e0e8c00484790a5a02dc62740358a1a337400383a304ba11e42b38477011212541b384eb1ec60f9c628800d0112022c32489670fc600d440e8251049a054c05941b98a6a29820bbc00d05d214dc045822c822703cc08989b1141e0ce450c8795068606e40bb43439362139402d81c306560cd4492433993620d0c11a833909ca016c0e182558182095450a4343800e285c5488a108673001c47c8a16825b0034174979b025a2a9a0dcc3470f61044e0068113001211e402e81b9000e044c188c795068e279a185c00d001211e4882411380ba03cc0898a0109b61bcc4658a9f062d0c1e17082f685fb2d4c00c411382260bf418386f30dea08d4272805b03861eb43104307918a2e5406885c485fb001c8888a08859b061c7f48a14850f0034114c05d10d21bd20fed4f31a5d06ee006852e81e706ec25a81bb07020dd4079861b03fa156c02d8229057207f42ad8389050e124466e4287857209741c4422984520e2212ec00d19f508a6003800d05720dd427583a3016e2f8468c80350ace0b3c054884f290e0f247ab41fd800e003427583a3054a030421a8025042234ac2969359082906ee0dd8e6503fa276a110c00d18c506ee00381fd1362283c50c8a17037623e20fec007001a0174079811303fa136426d8a09140203448ed89970c3202ec9668181042107f608981bb03fa03ca108c567090613420fec4eb050e07ae2b384832b9d06ee272805b002e070a089c2fd022503ce0798e650fce03cc73289db001239942bd812512f204c62968a6e824b001c4f340f3846a03cc1c0837506ce022405b812507ce016c2ad82b90712186c9968435026211dc23c85670fce06ec2948b1b1f0906ee3948619031b1474290882b028360b408b4131801a40da092c0f306ce0e0411a83750112003400383a3035a1f9c2b38483026103ce092805b01e6050411a8177800e285c0688a0f23b6266430982e513b61c344f6414181e6049402d81411306272c26f815d8dee5854462414181e6049411a800d00b614ba079c12500b626c44ba84df0dee23145ca80f3135d04960038235024a0504507897f142e38046404141801a001c0998a2d130603441468089198a06b49ea89df0ace120c19487290e9d04ce09980d1028225f46428aa90de5050614691448267001c4c5977914120a340449175118a)))) (q (q (ReplayFast.packedGroup 6 0x3422441ad801a0aba0c0c00d0301001e003800d0359038e00380e2801f00340074161800e0582134c00704d11a0e00688e289ef001c27b4525800e1492340c0070dfd1986006879080db001c0364069800e01a201cc0070071000e00680028cbf003459d462d800e18b232ec00d18e90d36006834c8c4f001c3134659801a430232bc0071575195600687de8ca7001c7c94651800e252a026c00d0099192e0068da08c9300346ae4645800e44ca31fc00d164d18ee00395308c6f001c7344633800e3762318c00d16ad18be0068b608c530034a204623801a4222310c00727a518760068b22895b00342564399800e0e62309c0072619183600392928c0b003464b4601800e52f22ffc0072db917f600694f28bdb0034bcd45e7800e5dd22f0c007140d174e003899a8b93001cbbc45b5800e554a2cdc007130104ee003813a8b0f003484f4559800e4d5a2abc00d2e09154600388c68a9b001c4af454b800e5b6a2a0c0072cc514ee00396008a5f001c3594519801a566a28ac00d2a8100ce00680328a03001c28a44ff801a21ba279c0071bd113b600694e089d3001c9fc44dd800e1402265c0072745131600384e88207003408144b9801a3492252c00d1f3d12760068c52893300345fa4491801a3222244c00d20d91216006910488eb001c85f446b801a2e0a230c00d0da9117e0068b9c88b3001c242444d800e274a1d1c007074510ee00389f88873001c4de4421800e262a20cc007142d105e0038a3a8823001c51a4409800e290a1fbc00714110c56003831487e7001c51643ed801a18ca0e2c0071349006606481c5144e295c00c89df118629e402e801f166a1a2405796ee8033001c0e28a2d0192289c00c8a29075f0f345174019800e00340e289b5145a034400c89f127aa361c53440198032071415189de8033001c00681c5145a0ebc9ea89f1145e032451389b500ba56f4068801911ba235447088a7160e1ef43198a7d045211143ed84ff18d50ebe00383af038a28b451780c92b7a03441f14095812a0b6c8428ea487c7003477d94c92182231427d8e7287633a9c3af824c875f032400f839f8a7a1eb427183970ace16c42d69035030a11c45e383d9128212e21bfcf6d13190b8e00393e4838b0dfc2bd82e3073e1bd44628b99038a1d0c85a89f4873f0b8c1bf8799038a15c488a874313c507161bf82e3003e03240e280070af628ec02e839f08ee138c2b888030792351444b9552873f003402e90a285c70b8c0688d48873740bc238811e85c70b8c1bf41c5800e033c51a4049801a1bd44618b0700ba232c54f88c52ab2233c3de804920da0c7c019843b03e9012600694f3038a0124173880d12e25e6a0f0c7ad03c10a1e271821b11be0a1a0f0c1e10aea4b221bfc0cf06fd0e5e27182ce86ff03241bdc007146a3adc5214339801a3bec4618b0700de258c173913a81930ce4064857b06f6231437a437b93be2d4c3938a5300310ce61bd833886fb001c9e14339819e001c06482e314750c4633c879722a10b8e0038310819303241718a2f000e1d0c52142e385c60ce40648693003e12341bd8d0b000e003434993c30dea430485688c5082e2d4c2be93e086f7001c3498c0086730b8c064874301920b8c04586f5067228021a1c00d0c8e14c48604339800e00344618b07119636fc4628b530d2601749e18d0b27c20d0c5738e111fa20c2e2b18a8885c7001c06486f505062822143c63d10050a0e0038a2d118a2e5434993a30cce3d541f18e448333158c5ec40c9800e03241718a2e81930664003800d1476022c06489f505ca355c37a419981920a0c143819880e71bdc5c48072850f007c143853d0e52138c1ee4287a172003406897c30e6d06661418287024a186400f856709c6206c0cc42d98e521082143c007001a03240458287145a27c418597c314d10a1e1418286833314f40cc4287803e123414380d1001a1bd486088c5172a2d4c3f842878116007c29e86f5118a2e545cc801f0b920ea40e584f1153612e20e5c00712a9032614180c903960a1c51441cb81920a0c06781ca850f007c29e847d0c32005c3d685670aba138c40d8211062616b4842847305b1072e003801f0a7a11f451d86190672159c271881b0626134485f8921050d032600f8283011603245148007001a2674516848d0a7a1eb45008efb118a277c5a980d121821cdc17082e90afa34fc20d92151306061c81a878f28e6072a064c0cf000e022c064895685fb16b481a85b107aa11cc0c283c1050f414425c428381160a1c17e8a2f0506001c0068a2d27aa27c400f847b09c628040688019198a2d4c270879d13060a944e54283850e0bf45148a2f0116001c00b89cb0c3228b400f80d108f6138c40d8a0106861bdc27089830aea249418983c102d60a0a1a1c007001a28b402e88c511862d4c5838a7911c61cd46ae85312cc21584b2242fd85fa0d0c37a41a98f5a082c56086631dca437496481a88687380437a88c5172a1714143808b003e0d0c00389f91476186437a88cb118623345fc8b07171a11ec2718a0906f6157c267831309a20f244c580af09c2329c166841d08320fa21bdc00d000e1bd44618b0700ba53245ef87650cc6274c18c960711ca096407793428687001c51d86350673001c10586190f5a490c36691bd0812279a143c0070116) (ReplayFast.packedGroup 6 0x4c44c641e186de02540068623141626fc20487ad03c22864296847922ea349c462898d1732061c0308cf928e5078651b8a0b137e1eb423d84e303c209741c2855324de196c10483c5131a0e44a6b858d0b46232c8278a9f0cc617ac1e4836a86df188c00683cb08720d544d78efb118a2d4c1b7832d0d2204dc292436f887226bc77d88c516a60d541b784250a4b26c44ba847922f2408c4dd8ab48797188c00680950cee1b741968691026e149421083f7038a10641e594d68a4b08d437b88c502a20f0209bc57302fe1eb427580bf290e16c40b68473026e1492348c57302fe1eb42718b010b6245a4a4546778c46003404a867707ee1a4420c8479248245d2348c3f708f6138c1c2825d24de08241e2842105d2535a33bc623001a0dbc21282350dee231458a8eb7130a3e0450844258f5a13ac0c38061040651cc6f582e120ae0f6629485ec86df1eb404a847b09c60e140f0825d0aa649bc32d82091df6230c58383c5072216342d193ad0cc63ad418c838d058a0dbc2124391872a0e4419482c4878b1eb40c3981d28e60e44002863d0789097623d84e3070a1eb4602810b200e001406e83d904065bdc12e8b3283c3138c3d6861f03c2082c2fb8c050216401c12e83d916650e8602c857304b2031c1d0462381de1f9a2fbd26f0412154c32d8add0d9a3ae42c483d906d5149e2a98902894711ec222c4a3098101ce4ed870313b101a609289db12f214b426f8068801b025400682110fce0254006821100e50e7e0ce964e84231ca430885b90ace120c5fb821115e60e7c08a8af4873f1c1438442118c2208442dc8bf70906159c3948f6f000a045416c85270a86075ca22865b2c51084624187290a7a138cb6684b680e727a44d58125001a02542dc861107d2159c1cf8445298e01cc26c823510360844830853d210a5a2c28f44458b7218441f484830b3a096426c84e30dee276c4628b9913ae57c44bc43e9890613ac222439f824a02542dc8611073e141c1f48cd08a0f120c26c8235088b556c966821087d302542b38611073e276c2dc848306aa2d4c5cc8b5f09fe1ec44ec87cb12c6259c37b87fb1196230c4668bf9160e29e45c681bb088a2704324896b15fe18fc22f911706322a1c28383e907523d72283c7ad0706082c3878925030a31cc89c4445802e57744c9870712f10e7e29e84e3218a206ca6a8210801b00341d1839f015210543e983750bee1ca42b38483016e0004539807911ba20e447388a70452445c22283ec873f0e7c00682cb0fa60dd42fb83810c460d9c8a19090892b424403ccb530f8a359c1f6852914d900362fb839f012a003450c89bf00f2125446291751415125620489bf13f62d4c6b78b990812174c24a917c80f301e44d38a190c46282c4c69175079702244628b99230d0036006839f136226dc4d7912122e90036283839f0ace120c006841113e628441728a031f322e2401389cd2bba0f0a15ec25713990036283839f001a10ec20c84e907ee3e6426d8b03160a230c1e58b07057a2b22006c4830ace141c1cf8677224245d437b89eb046a0b94aee893d001a239a345c1170a4d19de4f68ec105ca27f477d8b031196230c4678a9f160e1ef433b82290fb5141e2fb839f012a01e4345899f082228441aa8623140608d44c28efb118a230c466864b16a62c1c5c68b5f0a0d1a2e2fb839f0c4608d489086f68a0f1c1c4b387f9037501e61c1861f00f24b242a1865b0a0d188e2b387ad030e521c27585b108e611c40eb92c901ba41522fbc9e90bee1f9a222c4450fb517de1cf94ab0f621bda29cc12d0a7104f62b3813c873f0e7c29e809508fa159c260853d09c6042c2b390c508fa3ca4a6a8ea5027901e610583830f5a4b24575865b030a1e3c03c459f8f5a1e3c95a83928ac31ca43f345018c922bfc4b58561222d131e28b89630a62359a228c15114310fc6306850087833adc508432782a60c9a17ecf1d14050ba64658a9f05c5002e005870e844f15242a2804081a711ec27380d3185258f2077d4390de9025600c84b5044e006400f855b0a1a025407787e6812b089c28687ad0129047e0848795039a138c2b8811f098e0dac7b2845124d1089e00c84b50109030e3ca80c281df086c23d84e30aba0fc412c85f9041a00140778f6f0591021600c83a305720dd40428623082903b6271847b0a7a1ca42b382cf00d6147204ac01906ea0ae41d1801f08f6138c2ae87e701ba025421a838905d202dc63888931032089c17080ed06ce0b1400e838d03de167a174c0dd04b246f400282032de9025600f855d01ba138c23d8619002e078440d82e9012a13442a785530782414425e42e98c32082c31e8c2508e65a7a04ac5b10b5a06140bf847325920252143c287065211241e89456855f0b6c7e290c483532afc2fb408580321f4c1ba82b9074602dc6ff88ad11ce02141d68aa315ce384481e890507123f444b382e92b8d021600f801905720e8c6ff87ff016e11ec345855d0fce021421a83892b8e0b8407682ae810b007c2ae80190fce037417e837505720e8c6ff88e7103a078400b836707ce12440d482e9010a5bc20d4c6190d46348c45281a885fb1eb400f84e30a7a159c16782fd04211a2e1d18dff112e29aa344c0a9082a0dd405b8d8714e5188e05b86228893086cbaf88df2ca10abe4298366801b)) (q (ReplayFast.packedGroup 6 0x25400581290f2e15c406984e31816200c05692690cfe0b4460283f90aa6196c8cb40ad90820182048c8c90542061c2f8858480eb033427183a080170254005805d0ab614341d183750b3a0244054809900ea0e0412e852d06ce0224b79409984221f9a048c00b0a1a02542ad859d0ae6184402e849702fe0ccc48f834b0fcd019628084c6802714b41e3400d802e1eb40c382a11fd2003402c8333017a0aec1c780f5041204fc2b58314801b18448de80052e6a11c41e986c32886196c04880f4801702540058611001a04dc03a80990ae6097409d8013123e0b2410f803706e602b42e68065074502b604a800b001a04dc03a809904ba004c09d82c90ae6184448f821f006e0dcc11a80570b721bdc46288c317122c1c0838cd90159041e2288408815b4df4306815103c100de19e8036802704ec04a800b001a04dc03a809904ba074c00985cd07460dd4032c7d3082a0d9c5c3838080270254005800d026e01d404c825d0c2215cc011813b03a60b0c11a86f7118a230c5c48b5317322c1c09c86350cb619340bc80130cc61aa405681d10bba0faa009c1070dee230c53c88c517322e246228fe5043e48bc040816d010604fc18c85d3002601940258cd7161e113209cc1d3188a064c33180ad07aa393426b908505b6184c17091791362078450c40ad988a087c91781110102020c05681390ba64dfc0b641d3867a5e9a0c9c6111fca087c0888c45245e0204056803d077e36c209dc0950016003409b80750132097403487e68133025430888d70b7246f400291a71fca3dbcae880950c2216e404c864d077e3d7204cc09500f7184436387a91b6101d6308847b09c6206c03a8573245e134203ac61109c6206c46b85b9237a0014b4980752f9a13dc03d813b0cb6193c04c893e827716e430895d11ede18247518e6b0d8e064c0ec85a1055d01ee30888d700ea5f342dc80052ba246f423d922103ca26ca03ac611237a138c40d847b0b7201d403d893f218a13442c481d2826f0254005861111ae00343d680d30276015c0bf857304ba04dc1c08367046a0e8c1ba852d01121f9c8bb80dd0dba219c48f88db069602dc16283070e7504de006800b012a034c09b8439135e1c0c4d84137812a04ec2b9817f00ae034c3d6861111ae0b0406e86dd026e247c205834b058a0bdc17082f5259211ccbdb836f0cb621fa1b7c23506de1064537842086df2abc65d434b818e22fa160c09501a6113a12ec0570c2209d209dc0d30f5a184446b85b9000a469cbb98f6f0f523d72069c7ad0c22235c2dc906108f6034c8de80050b3a5a4c30482031ede3a8c91082c50275034e271847b0f5a18442dc817f0ae616c4268926f0a4e059cadc400b801a002c1d183750fa6034c20a80a9038f0b2c1d180b7000229cc46e88d5114e2c1c1f68a7d09f62282098cba3222d034e00582cb0fa60034069813083670e8c435917682631a3c84840d3812a188c3d6800b0fa60dd423d84e3070a034c2a9926f0bee196c1048131112e2a02098cb9903be176c93140d389c611ec1c286910f5a4314602800501ba080cb7b82ae80df23144618b530f8a2c1c71683ed09f629f2005c131001a0dbc098800d001601bc21c89b7135a0e444d7406f801604c4006806f082227cc50894670a5a155a037c00b02620034069843b07ee106426d90231f3223144618b15160e1414037896281a73bec1a588c48017034c098847b09c60964005805f936e4c147278efa8017034c271847b04b204c4005841113e654ac5f1400b81a6138c23d825902620034349800b07e20b0477d88c317122c1c83881c71df6230c53c88cb16d600940a389eb138626540fb8251036602bca5f897a8017034c271847b04b215cc02c8131012a002c02f83f70842535c46588c3153e2c1c53c825c80bf025430f83c505ca017c1ec84e10aae4c8429486350216401cb9894d509a9034e098800d01a60dbe20489bf13f60b9437a85ed118a14a42968b991432138c80380830ba5034e098800d01a610e44db89ad135e0dbc1c8c9b120460ce21b7c4391df6230c58388cb153e26dc04a847b2b822c0c75a85f30abe4c141e4836b0981034e098800d012a034c20889f305ca3bec2f68b890a5214b45878a11094654aa069c0d302624484a13434b82a20dba0bac4db11a1034e098800d012a034c20889f3140605d41c8898506961384a9586f717122c3a0bac411012a002c50894671009034e0988623001a0254069843b07ee1bd446288cb118623344678b99153e2c1c53c8b8d0f7a41c4497806f0faa1fdc40487e502ea1084270825d04960d2c3da84192046258a12ec60d089a0ec49274175887606ac34980cb073a002c306841903ea3df40ba40d381a60f2c11a86f7118a05444f6825d0c590f2e069809509c60d2c1e282e507950f6612b89c4879711ec2f685290216401c25b927701320ef498a870e80bf0b944bb83d900bd0f164bd89eb1386535c46588c3153e2c1c53c83b114f90d2e27184a30a9e154c38785fb0695034e04a839d0016034c23c880509b627ac58989c481a740e40f0400b89d6187c23d8f2901a6153c2a983bb0015040e19c896f08261fd40814391882228444f989850a5a137c2ab436f93da0b942f6825d8a620ce20f0c9ed004e271a098c36f137e1024311800d03c20cb434881371432) (q (ReplayFast.packedGroup 6 0x79411a81f7040a0224325816d0ff2087c4d3815302be384210fc0890a461c1a0a9c7f90dea23345c688c3160e01740dd8b030cc203540a98480840b002c05880c90dea074c0f288c516a6038450c8ecf0c7235cc7748813215907de4cb8bc513f907962b3800b0a7a16bc86241e183a6092c1aa898d12f206b44bf8c0702da3ad40af887883a7143c9dd40e18162032428785b9001601744dc89e3147a26847b683290436261c0e680131426138c2ae847b140a096437a84e1000a232c46181a117f22c1c135861d0b5e133c25e83c901c107362dc80f48383120c2dc84e7024a1ca4a4995cf0ba2142c6cc41ad8e5216e4559413b90ee2f62072c481035a5b4a014ccd3068600a2058c0e5030602c409d8421082210e414681c714ad04ee00580b1082e104421c805d06aa07040e181c50dea230c53c80e5039a01fc09d844c839b02c421c81c103860dea0e3c8cb153e104478e8408838303940c180b1001618dc208825500b6171c226416789d611ec1c281ae81cb0494058c0b101ca016c4db81c3051a09544c240b18162059c51181c082cf039402d828d038e059c0c1837e838f039402d81c304aa2872072c0b101ca288c4db81c1879a26fa0b3c3cd016104de335815f222d039605880e50382059c4e68137030628dc77d834319a604b44618b0714f219247b341c1826e060c0728167016201741aa8a57068623144618b5314f21a0c0e0974313aa259c126882f064d070652b88c516a61a0c4618b07068601743358cd3222e158c01441af89c611ec0c382b72b32140a072c16701620174005800901ca273451b86f51196230c6df8b0714f219240048a3715ce09a455641938b0e05b4240809e827319543358b0302ae295c4618b0711962a7c09c40e58162295c4628567090604dc39483cd0012002c07293a900f105e60b6815e82cf04dc00c80b100ba0d54005824b00fe05e451b81670dea52544618b03160e334c2b18bd92c11004e23c801282cf3db44c2807f146e01741aa813d14224bcc26f8089118a230c4668b1516a62c1c5c6816709fe05b44cf87f903761c1c501417984be02c20b6c58709fe259a0afc157105e0c8a0aec45f1fed04eea288e9d035e094209cc5fd0fb504de058825f13c102c6005813b130e26e409b81c30dea23145cc89a101622f1450940b1801604ec4c38a31137204dc0e186f5118629e458388cb153e2dac4d0801913c601741aa813d0272273c12880af01622cd451e90710faa07dc4258f272a8504f6271872906ba04f209dc00b146226e409b81c30dea230c53c88cb153e23144f1805d09d63db44e78251015e04ec50981510ace297426a413b966a151a09bc137001628c409d805b0de6232c54f89e3027301fc09c413b826e002c4dc805d00321bdc4628b1513c6057c4c3813b0e1a02240a88167001626e44c3815d139d059e2418729053e0ca43c384490b76100c27a83d1081e0e9a09dc00b13c604ec51e87990e4e073209ec4e30a7a1ca409e415f801604dc37b88c513c601740c382b7027628f40048799065e05441c7839314260bcc0ff858515ad04fe55280788277002c09b86f711962a7ca5441399e3a28f209bc00b13c604dc0c18a3c826f002c51889b9026e070c75b4137801604e402d89b9051a04dc4c3413989b2002c09c8187027604fc23d8f91147904fe005801902720adc0c384d900ba04ec23d8503007e081477d89e325920e2c46183192c1504ee00585948273261c2708a04826f20fc2ca411f801608b2083c713136d03d639481c081a70f242da40c38c72196204fc96718b606b434f40918822003632a84168017002c02d80910bd2003404f8375082a146c2458285237a10d425883671f2e0cf43f3409f8016003402d809109ca5fe4261400d8122002c02d80170f4e0034017cee7149a0dd2006c00b00b6024400b87ad04da00340c3801f1fd213c42ba802501fe05f404f91bd000a01042388209209e16dc017981c817b0a1421a82a506cd029e0e1956b02bd0246005805b014e1be403f809109ca1f9a048c0a70df2002c02d80c301221e9c0e18a4c814f1434005805b017a0e8c1ba87d3014e10540548285038e0f941b340a786ea002c02d826d0f5a02cc1b38289086a082c15d80a70c3e0e0c07a8023046a0e04b2d8a5b011218f40028041036611c40eb958a814f0dd4005826d00b602cc1b38289014e10d205ec00b00b609b403487ad0166057c10580d3137e10e405e861f0706570401192492cb6296c68380410de618d40c2891a817b02f400540d3801609b403487ad00b602cc0af820b05760a3421080d30c3e0e0c07a832b004608d4b2d8a5b0c7a001402088d108e2150cac540f58c3e47d448040d3801601a405ec05b04da02cc0af80a7803e0a1c418406989ca1c92005c00b00d2017425a4069801601a425a40958ece459c3be407396a645e44ed406980161e541a3812500161e541a38571014e002404a80730cf216e4308884317ee4a243be888f02ce210459a806880e7002c3ca83470ae2029c0048073017a5284034800b0ae21e5427181cd24d2200a05ec00b0f2a0d1c0048069023e002a039c00b0f2a0d1c053800900e6002c2b88795068e4a64a5084eb2172200c5e38fb9010636ea053c00b0f2e0d1c3f3800b00121e5c1a380bd014d03368ba83f6817b) (ReplayFast.packedGroup 6 0x134406e822e8267002c0098aa3075a0e8c76c81310a520e042ea84e308f615741c2817881b702d4042801300161f4c55180a70e520e8c30583ad06ea120c2b38133086a036c0af813d1c220c843ed843f00f222b20afcae7027b01e4473413b8a7a138c2e881e481b70e241d1835507ce074c0d68367046a0e04044801d027604f447488e70fda2d4c06d814d09fe05b480f413d9c22055c0af816d11b60d5c0ae8bd882772b9c76c88e90a6e14d43f68967201e036a099c56709061ca42dc8615093604cc02c918b01e21a2a099c61509061ca42dc949b07aa045c57a40b58016004c1d682cb014e02d41c087d30cd60e8c1aa81330a5a04ec30581312ce2110c0cc413b88f21f4c335865e8267002c00983ad0cd60e8c24185670e52182c24a40e18ace125206ac55f00f102d6009800b09ba0b2c3e983ad0746029c06a813d016a04d473c40d58016004c1d682cb014e1f4c33583a31eda0f9c45983210c1604d42218d370e2e1f6a064c0b508c635ca05acd3709f2118438b40b1850e0f9c23d84e3070a06bc18c88b2814f004c3f340658026002c55187d2803706cc39440138162019400d8a8b026602c40328a530e4e049405380650162294c39386d90f32006c004800b0026061c2758e5a8027276c0098978814f02c4032800b013f294c36c87990ae2138c2ae84cf2a2a0014563959280cb019421c80a704da016c04f81c2814f002c03284170dea230c583840901aa113421c8a790c9202d4669896f014e10644628b1507ee136c811850512cd02d603280a70dea03544628b99016a02c2053c00b00ca105c05381c50dea230c583840901aa113421c8a790c92232c5fc8125016203242e085e9091a0fdc07081f719a610844b787d509c20074422884b1f8211a41e783b507dd03860e081e481ab02c403280a7038a1bd44668b8d11862c1c21c812501920d540e9821b065210841fb84e1003a035420c8707091e05bc057826b0342364431e83d50696306a06ac24b01921024005841700ba06b4669863b160638440a68bd8814f01941fb80a70832129403280b10192029c28786f5118a2e6405ac0c30c25029e00580650162032420486150b72138c2ae847b1036049406e94930c762a34581406580ca09b402d80a7013f02c42878255033e007c271855d08f6096495a80050f0e07fc1ea92ad10064abc4388599071901961aa8065013e02d437a88c506862d4c09d40b5816a0194070809f01aa26340098a1909c602c4064847b141627a41c284e1032614a46da40d5825a03520c9c0b10aba05e606e82ae81ab017400586f5068623144618b53160e521473b8ae70616384204fc0e100ca02d4058805d03ca08d437b88c5118623345a98b07171a03544df89a9135e25d44d88587013e263c00e815302f2259c29b8eff0bd9054e2448950813f002c05880e103ca08d437b88c300ba2c1c06a89bf00ca23145a989b10b0e232c6df83550356054c04f853728f5054e005920e81ab02c407081e5046a1bdc4628b99016a019406a898d0952275206ac2350dee23145a988c314f22c1c4658dbf17320d540a980d50c9218bc0c9816d090225bc5818639087d064e11a897f133227f400e817912ce191c2348659083648520bcc6f711862c1c4658bf900ba12044b7816782ba2c0a06ac6f7118a2d4c4e3816d01a9054e11a81ab0dee23144618a79160e232c6df8b9916a601741aa81670e1a05b427f80d50c92064a06ac05d0dee230c58388c516a613fc3fc81bb10fa23345c68977011203540a9817902aa11ac2b2416780ba27044ed86490c5e064a070c065016203241aa80e1033a26bc37a8343118a2d4c4d58167136211e4296917909b6094c55a419d816203240708065016a067437a88c516a627a40b391ab1431059e2ae81f701ba059a0cec19d0dea23144618b53160e29e434181e30c9200a20f1cb532356271a0f0c1770dea0d0c66988c3160e29e44b3864912dd067627580b10192157423d8503040206740fb89c1025b1bd409688c300522c1c53c8490833b07ec15b8615033a115a070c4eb03d602c2032c0b5001626e44e78a3d01c207844c38a0509c21bdc46288c316a62c1c53c868300ba01920f0c00b016a273c07080b1019207844f181f703c507f62ca880483ef13ac0c3855d08f6140c1c2802501ba080401d805705b6046ca6e8ff283c313ac00589cf01c202c406482b70aaa07840f1c595100a284a0f0c4eb030e11ec28182010e5e278a070c00b137202c450280c3130e0794270844a8187159c24184eb2b9d02d605880c906aa092c28780e103a602d44df898f0dea23145a980c3068604ee005947b03fa1562061c6f5119a2e344618b0711962fe44ba805d249226bc00e80c3029a05743ed40c396061984337813a816b02c406481d301c2143c125805d06aa07840f180c3002628644cc86f5118a230c4668343046a27f45a98b07171a007434187c90f961f943fd81bb01b202d42b188770cc1030e4bf852d0185078e0f080b10192074c070850f09c6157423d8259256a1bd400288c503422d4c34181f7040a087c014856303c5087e4f489a7043609ac0578d73177e2e3a102c00b141600a42b18f89160507de4c680290ac6301c58141e1816203240e980e10a1e092c02e83550dea231446188cd16a62e645838b8d03c2))))) (q (q (q (ReplayFast.packedGroup 6 0x3d9412c97a2803f004c272801f005e004c272800b1426009c51e81fd0011007e1b8801e805f007c00984e505ca17b45df8aa6804f009c00f800b04ae273a013c027003e0b9400984e5005e012c00d86f50bda2314296807314321c9c63b404b80be012c01340659cce5c8202fc02f004e007c0058a130a5a16542ab402f803e004c2728371005e002c08f8a3c805f009c017804b803e0b9400984e500ba1bd42f688c3119e14cc58387bd045200a2017c00b00261d7422c847b09ca006c00f82e500ba1bd42f68b890a522c3c4f1831909c6431410d824f00c612da013c01f0026139437a88c516a652ec00984e5003e002c37a8b89005e002400c805d147a284c4f18b0f0436009c1f2831913422814164898704ca02240578b8e805f006c00984e5003206b400f82e500161bd446294230ad1007e005801313ea139437a88c516a6007c0258013005e270c272800b0dea23145a989f5003e27b40b688c314f22c1c02e800913f61924072402f8026139400589f50dea23145a9801f005e012e2f38d72805f004c27289d70e52086c00c8a9d0035009e004801b0016069a00fc01309ca002c37a88c513ae27d45a98019004e007c4e1812d13f6006c009804b001627d423d8c59117636646b98ee925a2101c29482e108fe0c2200fc01309ca007c4eb40278026139400c813b0035007e0098019003601fc0d689fb0016004c4fa8f870c720f8a00dc01b1446007c013800b0746004c20a85d70c56182c539813511b5009e02f802f0822006c0138a2280bf006c511801f00ca017c4e640658036288c0178bfb0036288c005801f139e017eb86802f802627cc00589f5003e270c3158a571d7e232a00fc01f04de006a013d2b311962a7c208800b0c66166a00fc01b00fe049400d807f13c2009c00d8a2317f6007a013c11f0035007e00d801300fe275a00dc01b0fa60b2c286801f11b634b40058e390759007e1d180130152002c3058e768037004c00d801f081226fc4fd970d13a9007e009801b0c56017c0328027005e01a4017801b002618ac032805f0a1a0af417280130c5619ac9598655003e2c0c2f688cb0a6a14dc54f8a7f0bd501a6009862b13e6270c4f681e10271009e017848d0036004c315806500be01a400f89cd2f5e009a00fc2e5002618ac95985ed118a2d4c00f864714e500be00d80130c56019402f850d2f5e00ba034c01b002618ac032800b0121006e0058013003610244df8a3713f64acc4628b53275229ca00dc50d0016004c00d8069082218dc20c80e3002610ec21c92b311962a7c2af80a7084203042758ba109a9029e009843b0872002c20b92b311962a7c6df88c517321a0432a8f7d014e28341ac8c2a814f29fc6b14069802601a400d80a70016004c4db89ad137226c437a8655118a232c4618b53153e2c1c2c380b4814f006c2868013014e034c37a88c51196230c4678b8916a636fc58387bd016227cc508899f161e0b94114858702da07c43e8848108be1a7a069c01b01a61bdc52b946681a7029c00d850d002602c44f989e105ca0e741e140b1918a2d4c4618b0711962a7c1258655016235bc539841f003e02d62fe87d08163195400988c516a6230c58389ed02da04da053c01b0016029c2ca86f6814f002c00989f50036284c4628b53173223d41f295f1130d006e286800b0026006c34084110c6e295c07188cb0abe2a7c27180d31005006e005801b020d02464f983cd13e9007e19c85388037004c27280190016116423d84e304b2006c00f86f10dea0da4462803f16a657bc048401b88f6138c12c801309ca006400584590a1a1bc437a8369118a230c01f8b53160e57bc00d8091a13a5e8c294855f1ade3e3458140658026002c306809080bf004c02f402f8026002ca968b0f13e9007e00c8f651a9e117427380c1262a2f1c058401b80163d946a7855f08ba18a410d86aa8027006c032805b0026007c0e9850f0169007e009806500b6006c136801f0aba4ad457c820c8037019402d801304de004c03280db005e10d41b3800b0a1a016c1368375014e0ca422482870f0e15bc1e88381046a31142678089003606cc1e8856f09ea100c343943481f309bc26e40db80ca016c00980f8816b00bc21a40b180160d247ae4085866a346a032c0650026060c3f3406580260dd41d1800b0fa601942ad850d010a143c0e9843506ce029c05883810112182c55196f105c202d411a95ba816b0ca410d83670746120c2b38729071208d403c8d11003a1fac08a80d7015e1cf2058c3290436074c271847b0aba04ec12c8385000a068413582af0a9e101c16d8d9929b90216032850d0ab6002c00987d3075a0e8c00f82b9157a157432192b50fce1714ae38a9705c223747168529055d019600980b1014e036c04280b500161f4c1d6837507460e24032813d070214b40af860b02624a04b38890502ee259a0afc64708d24a0209ec00b00260e242dc83a309c611ec2ae81f7070a0374305813d04960b140af855f10060f547fe949282bf002c00983ad07463b64757852903de43141c5838d0b3216ba09ec55d01ba138c23d83850016004c1d683a306aa0abc29492812ce23b642338ae28163004c06d800b0746182c058813383020e02058c0130fa6002c05a808501b6029c1d1860b0266157c551849b09c611ec2ae80b1070a) (ReplayFast.packedGroup 6 0x178c0858bcf047608f420082130bb1015e01d801901de002c0d386110b721e5c42180ab00ad03be077816d027600ec00c816d09ee18d40f680590016069c30885b9188a5fc457b416d803200ec0da86590a5205b40d386110b72159c2168177035e147c086865a836b03bc01d80190c2216e431a85df288a06be30885b90bbe04dc3d681ed0ada05fc09897b70081069e00586110b7207e4289818f039e50c432d40578346015c568977281df002c00c803b20c24bbc30881370082028c6fe916101be06bc07788430cb21dd429481a7097506be005803b003206bc83092ef0c2204dc02080a31bfa458406f85b909ee06d431a86590a5212fc1dd8ea924e506d600581af09ee18440d9cadd2fce5f320d7c00b20c2184409b8041014637f406f85b90a9212fc25d83bb2fce04340408bf709922bda091c00b14a61b5c09184530cf215c49448c0b000a0f5c3ba860e835b0a5c19a8245041e3bc20d3c7970cf24d1483285932101067625d84b701060ea42e18a01133a0de44c1419980160a5c10a8267166e135c1998c1a83270b5c263418ba72245d20bcca951e2105de3d6842d2d1611cc21485b302fe45920b6c00b0ace1eb42418215052e09c42d9817f237a05b410690b107fe41fa0b6d36f147d05a657f937c82bf002c23d84e3096e0aa42a7842a8073002c23d84e3256e431401c84b6828f1ec44ec89db169e277a0a2d1fb13b2276c64289de827b002c10e90e7111e024ca31413b9d06196209cce831acd04de00585b92bfd04d637b88c5162a12844ed413183ae15b42bb40ef8c6a03441888fa08157002c10a8679195e0a5c5da87790dae4c3c0b491e5177901d600585b911ae2bda01dc12500ea03bc004803b022a1bd44628b53235602aa08ec00b2d0a4e2a08ac595022902ae01d89da80cf061c3cc857109d63e44033953d252100ee03a80ef0076006437a88c516a602ac07fc00b09c62cd423d8c1d06d200fcaf7959d0a521ae431340ab801600645fe80750b2201d401d86f5118a2d4c00c80ef00162dc4acf800b09c62cd423d80c7096e307461786268077047403a80ef007603bc03a89e3001603fc3cc84e3166a43fca8a80ab24ee221a01dc00b0f32017414b8335007601c45f7838d077a153c170813511b639dc31a85cb016903fe00584f101420ab40c390ff01fe1ff4012411d86aa047403a80ef00120d0c37a88c516a6277c8fd89f71cee04b629980bc823f1bd45aa973a81c70d54071411d80ea278a08ac8d11425038e4f189db0b0e016a03ac075024902b602e8d29083101d600580e3015a006407787950ae2045423d84e3100601d460e94a10cb606dc1b4411581c608d40778273001101d63ca839b00e9038e05680ef0012038c07241098dca002a083d325001502b600580ad003203a4079c97913b24d744c940ad815a03ba072c9db0f622342071c00b01c613c43ca85710ef6200ca508bc681c7002c050810925be3a2c0ec9310815b002c15681870be202b409440db8016082c1558187124a222c41a40d396a639dc05ec01315690276005818f28e2027411a40b580163f8c2f2818f069100d600587ad042a0a5c1388f310cb62fbc1de854f1bfa12fc21b8b2101360ff42f292b5047a0e3c1c6817f0069019600583bd0776176c03240b1801614f423e8185060a028c25581448153002c3d68297007a06142a190b10f1e4ad2053c2552775022e00580e9042a0a5caec8c450bf613dc3714089801603a42b3829707ca09c4aec8edb1f1606440eb958b17de47e4200851e8077002c14b821500760c1435f93f72fa901ce005847b09c630741b483030322196ca4840699bf2002a032d7e7013650ba02fc00b055a139c358405b802645e43f9917680971eb423d84e304b2012c95a83310ade4e7a025c00b04e20a5c23d84e3183a011c858803f00fa4a8c1a8863c8067002c0c5926f0b2d00be005820b11a60aac271847b0d6e0e945e984730a9e01f44a7817f180a4eb48f092ac804f002c14c84e308f6096410a88df046618f4002854f023a200c1e8809a803f14a41a6401ba716002a00cce910de9004e111800b8026006c0058375082a006402d848b0179006600583a300261a22005c01b002603cc00c86f5119636fc00f898f001600644dc8013135a15ec21c9257241e33fa00fc01b0032002c009857b011601744dc89bf135a1bd44618b070872007c9828eb5006611ac92786632d8e1cac9a1814700521f6a00fc019003601944d54019803e009c20c80190812002423c801309ca121200cc01f005e007c01384190026139402e86f500321024010c8b70011006600f80270832002c20b80130876139400c805d00361bd446288cb11862c545b58b07024a01940e281f10096334c497847912d625bc3e081b500be14144b390230a56349c010405f89b6137c010404b8026007c00d84e50032073409240438b72120c39486e2804f012c013801309ca006400f801b08f6010c20480090e4e316445d83bb1b324b442038551084e2adc184404b803e0492021c01f004e00be226801309ca1bd44618a792bda10ea013c01309ca007c00c86f511862c1c4658dbf00ba006c00980270812010c34689c90db63d94bd382c90aba0832013c47b0036002c20b801308761d7422c812500ca071431d8ae703e21a7c2af84e308ca)) (q (ReplayFast.packedGroup 6 0x534053d6850015014e02980a701e5067e4cc829512fd066e4cb827f13890516aa68998814f014c00c80a7101502ee045966f052a256a029c05302020494005819f033613ac0a285b90c2a02ea0a2c02f033e05143d8819f80a605de0bb810080a7002c0cd802f0a22014c05382350de623145ca819f08321724265419f8016029c0cd802f00a608d428881458de623145ca814480a7002c0cd855d00a5066e09289e9005e278c1e689e0833317fc5054177948a002a05ac5a50de501f62a082810c41016600594711bfa2c841de807d016900be00c8059005e162a0b6cd9b001500be00c8059005e202a06fc1c504fe1132017c00b005e00641368619034e082c06f87ad0046052c1cf81d10d961b3431e91bd08ea20f47ed413d889a0a0421040df80b2006413680de80b3002c02c8215005e006413680b30c063d640f3834f1c4e31140608b5b027902ce005803ba6824cec01d834f24590166017801904da005e00582150166012c00b816d00b215bc2ce8c452f1206620b6c00b042a11ba045c1c5052a1082017c02f011605320b5d58904f60c920abc43b04f611320a6c58b0031051e20289fa811700bc045814386020062052c2911331022e005802f0032022c21d82932d0a1082045c00b01160854017801904da5a140528109028616ec2fd819b0f0e36441a78f0e814b022c052413993da137c4bd40a5814a002cb428234826b260c14989f0824f049c4fd4131930a0a4c4f940e988760a440e240a98142085410c40a5a8fe5c7a045c02f0016085400c830f008f0294005402f824a002c3d6801904da017401780471e5e40b42758187004a03f405f806104060e541c982e125de0c641f09056808f00bc00c804b014e0224023808b046a1bcc32281388113269c14a898c808f002c025808901a2029c11a82b30ace09c43d6801904da1bcc46288c316a62c1c7168e770a520b842d980a904060ddc0d2804681531b2c223838c805f002c00c826d01d202a409881470016037c10587ad08f6138c60e8033005e572495640df801613ac0c38925106a037c0b5835325de11cc88790568263002c05480e9003209b42b380df026a0344a88800b046a03a43d68130826b120c3d684e30a7a0e5c6028bc7096d037e00585cf106902a600580e9003209b402580a701a208d409a8a2f14322a544c68a0b0b8622443dd80a908f214b462740a98016085446f80df0c7a029c02580a9029a14a429f82371f09053600580a90416167c0a683ff0a3e244c8fc916106da2cda0a6c00b25de569c0204139918a2d4c92989da826b002c02580e901a2029c3d6823502631bcc46288c3172a2d4c5838e7705c20e9418c8eb5161a56f46428cb2820300644bc82811381037e00596511129006600c8124813f37bc04f40b180160aac56a40859516021406f40958016136c270841911a61082032c00b03f20154058405780161444204805726de01944748b890df6074c0bd406586324df4331810080af002c10e81ca8077002c0cf933b118251ba016c01d029a18fa00cc02d001200ec00c890f0de90066be18065007600b402b80191ace14a400592b701fd0196a11803b801600ec0168009003216e4308867910865cd40328131008a1e5404a818f0272236c5c486f709b208d42bf8775251104c6005803b0032184409b90610082028c49f40658026002c31a82a703f21e54334402d80ca00b437a88c516a61a1401686f511862c1c4658dbf00ba04c44f189e91c222b9c0ab8aac8263508c016c065003200ec308802d09ee04c437b88c516a604e4005803b00320194308802d09ee04c431a81f91b620ea4741813508ee305c78b4131801616e426c8c452fe2556a016c01900ca00ec30885b902da141c09883e926421bdc4628b531ace23345c688cb17f22dac02b812f0d26275c4ec89db132625e429a802d10c208fc24f837906be46da055cdb1288a02aa098c00b0c2204dc2dc81f91b8a063c32d9445125a04c48de8fe482db0064032803b0c22015c2dc86351b62511428386f711862c1c05594c713d2002c6d881f90c2216e49be866324e649543d49075034502ae308813703ae39ac6d884830b7201a417f856d0262147c02083b902c1019602b80650156043632c80398a5200e2058c00b0a2207e46e28bfd0a7610cc1dd80412fce06fc0ee8afc8157508c032c00b00ca015c00c803b0c2204dc830804109ee028c05580b111b62e2437b817b08f64c42058c00b1cee49bc1708dfd1c0a12fc66d869a8157002c01d80190c22019427b863503650196be180b100ca123405540b1a8460196005847d007600642dc8611026e418402080a30a9212fc1dd800b2fce0434040968b253e147a02bc06500ae1bd44628b5301621a14004406780ce08d205dc0bb031e011209dc00b09065fc427582ce81631bd44628b5300ca0d540588e771ace04bc00989e913b62d7cad0410b8c721652077c00b09c625a204fc7cf0ff62a62032c0570076027c03240df80161e640d64065803200ec05880650cb214a4862800b09ee017c84b84b312d102c602b942280cb015c24680090dea23145a980650c6a02ae32c8e77025e03ba032c00b08fa14f400c803b00ae037c05885b91fc6019405540ef9a7e27a44f18667215902ae00584bf0976176c1dd85f480cb002c29e809b00ca) (q (ReplayFast.packedGroup 6 0xae37a88c516a612e44618b0700ba24bc92984790a5a216ca9590710205007e00988c516a6494c8bc84790a5a2c544618b07171227cc047865d20e200ac2b1896f104e0baa00dc013005e032c02e803d003610ec07484090dea23144618b15160e021420c802507ee172426d806b0c1a11ac00f892f08f21784a03896b0119007e02e802f01d21bd44618b07249e157c4658a9f090613ac00f406b88320fdc26d83e50bc2020c275806a809f002c394848303ce297c0274085801600bc00d83f3007a03a437a88c5172a34343bd406b80160a6c7d6401fab9e0b8a00dc03d005e006c52886f5118a2e5400f8179003e00f400d802f14a21bd44628b53069a00bc52886f5118629e458388c516a62e5402e80d11cee04bc030853500d627c44e58515063a3aac4b18f9b15fd01ae0178a51019d007e005802f007a006c52886f5118a2d4c00f404d801614f423e91e2803700f41f2806b010a00bc035802501be006c07188d1014a0132071c00b053613640be90e70182079c06d40df805e01ac29685330bce14c405286f511862c1c16640db98363642047c01313da27cc55a847920e219740958563094e023c4b740c58a5a179c29880a50672284205fca2f16a62e540688493044102a6005801f8142007c761406b80160a6c00c821723fd016e19e8b2c807b002c01780cb0032085c02e803d00b610ec20487fd08320fdc26d86f311862c1c53c892f014e01aa02dc00b007a006410b87fd00b6021650581751431016e0058019042e1ff40d58693014e016c37988c3160e0214468800b0c32006410b87fd005e27b44e383370b1d021637988c5005e01740a889ed141e271c508827b0091016e00580a70032085c3fe802f02d6562477d88c511862d4c583834d0a66064a01ec00b005e006410b803d08121ff420c83f709b61bcc4618b0707ca1834564805b082101ae0ab860d089a11ac398403d801600bc00c82170ffa0f9401e8a951432051c0c58a0a807b016c01e40618b8a283a02dc6190ace120c2758312807b002c00c80d1042e1ff4394802f0ace120c275803d0de623145a9834d0a5200ec03582ce807b0064394816b28ce3bec3388079118900ee2b38af0805f002c00c887500160ab400c821705e200ec12197230126017401e8409005e105c05c80df1df6230c58384c515ce157c62284eb1ba500f600582ad0032085c178803b0486020cb91809327260174017805b017200f437988c511862c54583917714320d8476783d5222e13ac4a2403d80160064178821700765c8c01780b9004a061c02d82ad048657d401f8241110a024c01e939309b203f405f811b11e6042c030852d09b6066c32c406180ba28640a28efb11862c1c1b0861d01e1016e005803b00320bc410b9723055a57d41218093077200fc12088850e52120c20083a707a20374885405391962a7c17e8a0a8023002c17880108077002c00c9393005e014c0c1803b0172037c089403b801600bc029801927260d5405c803b022a0184296805b09b6066c4fb8a0080c3004c50c8a0f028a039a01dc00b00a6006405c802f2726018401d86f3118a2d4c1a6800b0026014c00c80b9005e4e4c1aa806100761bcc4628b53010a28a42c38537156a5cea042c00b005e014c00c80b92726018401d92da80c3283c0a287431425014e005801927261c3402983f70b9200bc94a88c5172a132a029c00b00320bc4029832f0f3222d2029c00b00324e4c386805d00a603440c0405b8a5a11e43798a631962231450083ab162a2d4c02d40538016004c017801927261c341aa80530de623145a9834d2e7614dc29a8ab480a7002c00c93930e1a00ee01784d909b6159c24195cf0331009e01388c4805f002c00c82ad05e2061c3d69473071e0cb40304027972a194200cc00b003200bc013803b0c060a74029818f28e213cc0628a830015014e0138053003200ec09a86070032009c01d83b309c225e2029c03b004e006421d8293084100ee00c802700a600bc01d810714a1014e005803b004e00bc004801904da063c5fe850900a6055c20c83f728e213cc23c84db01060d02029c00b00762ff40c7808500a602a4005802f001214b400c826d0c621bcc17088c504922c5490040a980a6009c00c84db2b1209ec4e24085801600ec5fe80c5005d01c631c811480a7009c9d580188077009c01780090032014c074807100760294296851911b62e2437992952b120a444cb40718032009c0298a51005e1e5494c403b8016006402980270075019e24389c680a70064053802702ae00bc00480e50016029c00c802702ae03440508dfd09e24c4425d84bd1c9614a41d482e10e76236c70f94b10b865c4a013c00b005e006401380531e5e0cd4122879908a602140d281e92509014e00c802700a6202a013c02702020494054802f00e2019c00486f3118a2c545a980e28153036c017407182ee009e005802f003209b410a8bb500a6009caed81250026002c0178215129a2ed419a8c45143e13643b884530f3201c4b3e82e10169009e01780270011014e0059261005f00bc0298142814b02944f6403b81522942017c00b00a60064079829d024e00ec0178511026208d4498403b8016006402980f3053a00bc0c7947109e62a0a017c00b0032014c079829d005e00ec0a6c1270c020a4c31040f380a6) (ReplayFast.packedGroup 6 0x5394098402b8cb21bd429488c5036212da014c58313e1006e0768018801b0344001801901c6072c143800d287a338c2e284d9152e083446e85291acd003632c85290017138c106400785260122001c00d007a001c017802902ae006c20b843b01960064071805d0dea2e240058231038a07c467e80028017006401e80850052001c00d8411098a00bc00d80070052055c37a88cb153e003420c8479001600f420b801901c60174046819b07ee020c26d85b507b64c1a005c0070c6a002c006802f003600f401481570032038c37a802b0e4e5f34262400d800e00f4014801901c60024394800d153a1042006c007005e1834204815700360032005c00b0079000e21d84090c1a000a01ec227005e001c01481570dea231463c83f28057230c5838b89000e00bc0ab801b082e10ec065805d081218349be8695000500a60038019005e006c03f8409007a105c07181451eb203040f380370632029c074865501b61042012ca11079a2862005c01901c600ac04681f9041e066c2f283b90125001e00c80e309d6001c014800b014201b4042802f0036019c52886590dea14a429685310a66179c46288cb1186233c50989c713322d4c6df8b070f7a07c467f8e2b1cee11942208967004a208c2b8946506c900a600c801b000e04740368085005e019c52886590dea14a44628b531cee0b84014852d06c100a627580e300121ca42b38483005200ec29084590b6210a408781f9008203ac04780f080cf01b400c8007010a00bc071821105c202d473b958911b62e24a23806680db00640038085003601b403880a0804b00bc02e89ed004a2862005c00b2f990286394813a80db0064017801b000e18d408e8029010a01c2014c0e300121ca422c80290a7e075c095808f1c6d00a624185670e5213ac071803b0a4216c42d6810f084604ac0fc804101d6023c0db81de800f089c003806d014200bc0148d6711b62e244b686f3252a5624a2389c4805300bc29685e7138e37245074025925e0b9c014400780da0284275801b0032038c01e80a7028a3d6406081e7006e009419f888f01f618f404184d507ae14bc0cc8f0709b6001a036c4eb0ace120cae7802f00360df41f280090a8201b432c827b0c02051a036c01b07ca00242a080a10a5e00bc22c856700321ca427580e300ba14a401d85ad084604acbc0806d288e231446588c3153e2c1c18b86ed017d028600d801901c602840fb8ec3127e14a406f81e506fa08ba118c02b040508be0178a510cb1089e00d837c802b1ca40d9822708fa0052116c0e30e5211f437140e78c6a02d200dc0191cca006a009c01301cd088e00982ee801715fc00541bd837a002a110c5110015087eafe800a843b1c5400541f383e6002a0edc1db0015086e5e7800a84334fdc0054197832e002a10bcafd0015079e0f3800a842b0aa400542138da6002a108d7230015083e284800a841b25740054207874a002a0a5c14b001508161c3800a84072b5400540b98172002a100cbfd001507fe5b6800a820b041400541fda216002a0fdd161001507e6afa800a83ef1ff400541ef979a002a0f5cfd9001507a6590800a83cb3a2c00541e3a162002a0f0d23d0015077659e800a83b3305c0054097812e002a04dc09b0015024e049800a83a75f9c00541d19c2a002a0e7cc1d001507367f1800a80ab0154005417b82f6002a0e5c2330015070e478800a8383212400541bf8dfa002a0ddd471001506deae6800a836b4cdc00541b3a99a002a0d7c207001506b6648800a834b5604005419b9b02002a0c8d42f0015063ea24800a831713bc005417da676002a0bbd2ef001505d63bd800a82d74d040054145a1ce002a0a1cedb001504ae876800a824b404c00541139212002a085d0f50015041e798800a82073a5400541019c0a002a07ec2970015028e051800a8143028400540f7842a002a079c239001503c6123800a81cb090c00540e3842e002a06fc2f90015033e17d800a814b0bc4005408f8322002a046c18f0015016e155800a809b0a64005403d8536002a015c2b10015007e156800a8037002c0178019042e006c015801f007a0134012805a803f002c00f84090032085c00d802b038a00bc21d82e90461007e00c801b003e282c0468175010a2862046c01f003600640468211146d0236005802f0032085c00d802b003e0afc37a88c314f2232c54f805d07ca275427585670bde0f2451c401f8016006410b801b00560094017801f007a013402dc00b0c2216e410b802b17ee13ac2168275188a475498f80930cfa574407b865b00f50136005803d0b721844aff821701424184876869a807b002c30885b9042e0a6c16f90d70c9a016c17f401f801600f400c8217003600ac0268085005e294437a88c314f2007c98c89ec803f05d400f4085801613ac050877b08f6140c1de9414809b002c00c8217003600ac9c5403d8016006400d8729007a16e430895ff010a36c402681d7090651140e4828b05a9021600587290cb60bec131403d801600643948217003600ac0178483007a294437a88c3160e29e4042937d283a546c56492bd1399021652886f511862c1c4658a9f00ba54ac217893d00d719cc22a4031806227b201ec00b0cda01a2015c00b0562063c2848108803f1bd44618b07118a2d4c017805d003e24bc015846b0c09)))) (q (q (ReplayFast.packedGroup 6 0xfdc2af84e1099e0f243d940958aba138c23d801904b202848de800524de068419d946c80ab102430c804b26fa138c3318fe50429012e18c816b0c19003601480070006108400681c501160fdc44c8095119a2e3400e87ad0032029423d84e30d221574002947302de03641bc80af0106134482990c48067012c014c019005239940018007084210ec149840909d21bd458188cb0abe2a7c27188650cad00a600c82a3000e002e00184210812002c0e282e3153e232c44c83f680170064071805b03de041c2718032800f0344001800700aa08d4014800b00321c9c0048a5300fe0a7432c852d2df901560058019000e034403f800300aa0a7432c85290e4e038c044c1bd2189015600c8183001500a6024800a80270064052800301c61864102805b041611d410f941705ee070433d8ee48017000c014800b046a1bcc4628b5300aa0d34044852d002502260018007001608d437988c516a60d34014805500321ca429484830ace00ec16c82b50282148203ecda50031004e0cf8a19141e004c50940558006002c11a86f311862c1c014805d00aa01f40b28003001608d4303407d8052000c00582350de623145a9801906aa1c3403e973a80ab001c001800b046a1bcc4618b07118a2e5400c80e3009a05f40b591eb006e0c6400283d704c2198c9be81788017002c02a80d10052000c00c808906aa019c79786590126047a044c00b01a200a400186030219019e07180a5022603f41948b79006e09da005c0d10052001c001801900ba11ec033800b053a4f0432c88c5118614a45ca8b0702ca170c1d49094801711ec07180a500b6072c0e880e501360edc1ea83a7084e002a033c00700320186071804d23d600dc2ae80048053000c01480d100ce08d437980b5118a230c5a98b07069a04bc03085310bce14b41668a1880c303440018067046a1bcc4628b9516a60d3405a80610a6a04bc04480bd12c6259c42f88cd171a230c58388cb17f21a4c0bc8c7113062674500823f093e2e3c1bc814906b605a2044c003000e019c11a86f3118a2d4c1a68529003201b630c87290906159c0c6406781a200a400180670c061bd432c88c511862e545a98e77025e022429880bd12c601b46388a2e814343140ff84e308f6157412c81d507aa0852044c0d10052000c03386030dea23145a98e7705c2196429480070032038c3948069058e06f4072406988fa1ca403481ff0b7a045c186406780ce001a036cb0705ad019e30c84e31036085202ac0070097005400c403d8a660b9c2f64029800600a411a80d1016a1bcc4628b53069a04bc5ca835500da018200bc0fd002d00a600387ad001a034400c80a5000611ec271804b0d22157479780050dea1964a3988c5119a14a40b78b95171a067200dc0190e5207f200ac0e30e5208b40de85bd022e0052006c019014a01543d68204800f00340038003003200a4068807f1e5e1bd446288cb172a36fc00d85c50861006e1aa801a80530124006401b81a2001c0018019001a01fc79786f5118a2d4c73b800901261962006c00700ba0344006801b0052047c32c86f5025e231446588c3172a1f146df8b070b86557405e896310b200aca4a84ed05ae0fec560402b934e28dc5ac8a3c8053000c05d8088801b0344003800300ce00ac00683551afa00a432c400d801a0284033400d8056019c06880070456029c0068b5524a500ae03380d1005602fc671803c817f00ac03383550143034437980b5118a2d4c1a680938a6204b2015c06701a2001c00184d90126180c01e847b0055024e26c80d1000e000c23d8093145e0224015409388f6136403380d1000e000c0258f2f00564e3c1f1406780321ca400380d100ce028400180930c061bdc4618b07118a120c05f8b950ace01846428cb300f1024e003806701420d5404980a78006067c1e08a1880cf006439480d1000e000c23e8067014e180c37b88c511862e5458385c5017f03445138a2f271e035453e40a780ce00643948007000601741aa802f1e5e1bdc4658a9f062e1bdc4628b9501a2196405a955d00e304bc05e406780321ca426c853d07b900a606294e2801b000c0384007800600640068007001200a4068807f053a019c9e08659119614b454f8a13142256b44e34067800e012673280188053060c00c40078006019c06880070d2605346a4801a800f001c0688067001a06ac001829d2782230c58380290092338a003c067001a06ac00c80e3009a00dc05091eb000a1bcc4628b53069a001c294852d0e52120c1694049800e000c09c84df131a260c0248984800f000c4bf89ed1432283c0038a108143000c11a409381a21bcc05a88c516a601f61a6853700db14d405e406781a20064006870d0006019c296809280cf0d5400c800d0e1a019c052800301c61ca40368d6500f901b6068800d000601b4049cd6711b62e24038c2350de501b624180190e52029400180e30a5206942b3803b1056505c0c28521000a244c1ff81c080cf034437a8659118a14dc29a80d2805f02946d24029944e00a4517400d81a20064006802f0006006403f829d08f61964294857109c6073c73290c52af649e2017c0e30e4e46ec004805b0252041c0ee85bf21b6046a00dca29075e289a006c0d1001a006c01e847b005d00f60018a2f271e04d41f1402f8006338c26c802b024e) (q (ReplayFast.packedGroup 6 0x3c0bd88c3160e23145a98b1500d600f40c98a190a5a19647f68635095d01ae03589ec80eb01bc01280030dea001c00788cb16d623145a988c3012e019403a8b31013700f437a88c3160e23145a9819280eb1bd44628b5300ea27d204bc003003200cc3cf8611026e41840208121003200cc5838193000625ec4ca935d13d501be012835500de025c038c11506861bd44628b5300e1025e037800f0032038c00380b1014a184403e842d11ae0374be682db02c2014404ac65b03d901f600c80a500060ca40fd891305b501d61a180719dd201c46b9406f800e003c012802b80320294071855d00a600fc047840701e2366404d402981c602c405280fd0652044c0fd81eb16f24e1498994d507160b6c0ac811a804f0064308813720c2010408980e301625f3403a842d020a01440df4025800e003c00dc01901c6010a009c0030032038c308803320c204dc163812b0082028c072400f801e004c37a88cb153e0174266400f804e004c37a88c3160e23145a9805d2c120c6401483550036003c015802522f2494c0068641017900ae00380190026009c37a88c3160e0174b04802902060c6400d8355118a2d4c071847b09c6014c0e7803f011e06441a481e9039a18d432c80931ced00a6a9583cd2a59009e00986f5119636fc4628b53000e01bc2468095004e27ec9d4802b005239da013c007091a025437a88c3160e0174b0494950122009c03e409580060064052810301fa044c040c2ed03f501be00986f511962a7c02e84cd0026001c012803100dd00960128a1280df1bd400988c3160e0174b049495012201f4276855f09c601ba03ec8cb1b7e23145a98a311dd20d646ca406f8dea232c54f804ba8fa200a018c019020603f408980a700961d32014c2e10431009e37a88c3160e23145a984b911962a7c56485fd063e01f2009c027091a004c37a88cf0f7a23345c688cb153e23145a98007000600a451b898d045627ec47e803113aa01bc834807d92d625bc28b85ab0cb101be001801901c605c418d827901020d8a018c0270dea2314003848d003201740a880308053123437a88cf0f7a23345c688c3160e23145a9800700060064071805d00521ca42418031085e157c03784b900fa137c04b952b012a273204bc8c3160e232c54f88c50ce204fa04ac63f045209e4040c2e10106085a03ec003130a32944bb406f91962a7c78e89f280531bd44618b07118a2d4c58a852d24a601ac25c802909be3fb420e82cc8053000c014898480d71234001813911a100c60718729090603d42dd85fb022e020404b865b0062065c07982dc80631ca40f98c2d039100a63388028804f004c37a88c3160e001c0018019004e00c401982c700ab012c029c47b09c6073c3a6404b807e023c0854031943200c45864033811a187c10e87b70cb6028c0c7402780261bd44658a9f000e006402e8027142228644f68ec1160617ac2af83c91a9a03d401e8028804f004c0038003003211ec27180268053230c58388cb153e2a940374027839e128c32d874d0a9e023c0c791030435008617085ec8027006434980130dea001c081800f09be2344394800309060084029862509be234437a88cd171a230c58388cb17f223145a9805d004e267c4e6801d16be054c014867502cd00a64658bf912d62174236901d1f85009e37a88cb16d6017442988c3160e232c54f811900d62b22010c0fd032d004e0038019020601cc053400f91962a7c001898d1e3a2612006c47909be0622003c003000e1084006841909be0064007807f027a1bdc02e8020801f000c0038421001a106426f854d000e0fcc006841900061084009843b1a4223145ca8cb9001e009c4b1400f8d2600a40038409002610ec00684190006108469088c3160e232c5fc829307e62bfc4b5800f07ed009e0018693004e001c0e2800d08321084009843b1a4223345c6829309be3e8c00e83f68053001c01381c5001a10640018421002610ec69088cd171a230c58382930812137c02e892f063e493c01683f6804f009c0038409002610ec00684190006108469088c3160e0fcc4628b951972233c3de88cd171a0a4c26f805d0356012c235924f005225ac404896302e607d2014c17102aa55c41114027800e004c21d80030842003420c81c71a41004e00380030842003420c84df0a9a001c01980030842003420c84df004e11e4009808b0959004e003800d0832009c23c87ad00320294001842109be0fcc02d8013040a070c1fb86351151009e00380030842003420c84df07e600643948029027a009c37b403380320294006800300661eb402a80fd0652078c103803f032a050a02ac00708221024274800d0832000c02e813d14ee0332019c007082210240018421001a106426f8417120e1bca014c019014a01f2006c00700061084006802908760a4c37a88c5172a00cc02a84cb0752057c00440558066001c006841700061084014843b05261bd44618b07119636fc02e840906fa18ec708804b0a9500ce003800d0052104420b8003084210ec149825e805300640c18007001a105c00184090052022c37a828307ed00a61f9801900521364722402981c6072c2a7820c801b00647328007006600342048003084210ec14986f50052230c5838055038a017449788cb17f21a4c23d84e3012a1134306858f08d6) (ReplayFast.packedGroup 6 0x34b4271804a803f000c00780290fcd0076003800500060034165866b1c1e161c20a84430fa1006e0018007000a0ae41c0861b0a5a1272007c001000603e2006c00f00190046001826e801b000c0028007059614343e9866b001a004406483e68023000c00084dd01fa00340088c45032e13dc02a80208023000c00e400d80060004003800505960e243e9866b0a1a182c00883e7001a3c7444b8a9f1a5a2d4c47588af2c123f4434b8d731dd2241400d857c8023000c00887e6803b040c3f340178002001c001860a800b000400183ac8003000c25a8003000e005c3e98001003a18442dc80050702311400f855b0b9a008c23c852d004a05ec24c8e0f0cc64954b9a8fe5008a06d40e9808d0346574405b84f72b7601ec041865b019e085a012c007000600141c08017003e008c29683e70002007430887d3082a0cdc05b92268047000c00080990039007e0028001003a1844622801701ee0884012859d018e04042b984f7123e02ac4ff816d0cb5005e0038001003a069c30888d7002e048c0ec842d2f9a007c27b80a501ba0b6c02881110129007e0018001003a069c30881d90ac22a7200ec007000600141c0801d0a5a0ae430d8b1f00062ce200ec003000a008c11a83670012007c20a87d305720e041c4801d07ce156c2e6829d004e10d405b8c85111222445838b8d005a163a013c003000e007c011801d053a00242e6855b07ce00041b387d30fce01b4294834d11b623546848b0722ae18fa00ec003000e001430d8389004608d41b38009003e10543e982b907021a4c05b8027086a0a3c00e8c85037222445c688551f4616a2013c003000205f40b580b3018e01dc2fc40238186000200fc0030012009c2ad83e706aa0ae400283810ace120c1c4861b003e0d9c11a8023086a09f400e80b7190a22244488a79171a21547e78f79079210f41ef84d7015e035c043809e8047000400f80230ace1eb430c805b0416052c0d786cd0d96075c8de817f0d49007e2b387ad003e061c27594870b6211cc0eb817704126072013c017000100160028031000100166fe8005004e0004271821507aa00d42b98802800b00042ae847b09c609648de80050342230410a403587aa5714269403388f6057c04486e30a9e4652017c729045a01a42de85450a92045c0d98040805700bc0338728804f001c00182b902ea02a41d488db016e4f5a000c003096a0002007c1830015000600180070002003c1c0850d016e0602010c0a501fa044c05c8080801f003c010800b0066038c042847b00a600fc06f864f011e063c0c5821b22061112010c073001d0006003800309061f4c165800b0e5202dc00080e08037001c29a853712cd006647484fd08c1003e00187d30006001c16594e505710036a8791168017000c3f340078746000e001800f0842001c20c84df0032002c03f813d015a0022003c01900161c9c003800301c6003403f91bb003607a410b401b800e006406f8052801f006400587270012003c00d800d00fe000c9e088c516a60084170800701c6087c10b402199760d1473b401b8092002a009cc4503c1003e00c800b00fe0034001829d0032002c393800701c646ec23d821303d212fc10b85290041003600c81830017003c005800d000e004c001813d0842106426f840900ba058c00d400d8026000c00784210016106426f8409000e0064071805d044201f40e2808b08761bdc46588c31b7e2c1c013841703e218ec7088ae7215228344828967001a010a013c019004b184411080e30b3a0cf406380370ae65f34135891f188a058464780f305b5004e001800f0842002c20c84df002604f40e386f68027003c2088409001601f421d8419000610848908d208017003c2048003000e0174005817b004a04f401380130c1a1bec4588416804f003c0018025027a1134003800b07ee05ec20484210032017408181c5003a009c20b86fb1196230c4668bf9160e2e340a98ae702ba1f3c440802b0ac9009600780070016000c0bd84210442022c012843b0df6232c5b583990016001c018c611026e014a012c00f0006002c00382210116015a005c00f0812000c2108411001610ec1498025082e00c430686548063002c0128459000e006401480030032038c02984e3007e037c04780f103d20d240318652805301340d68052804b002c007843b082210240128003001e1084005843b05261044204800700ba13a41fb8dd71196230c54f8b070bd6445c25183c90abe0daa012c44d05c634c4652400b8016003e00380030032038c007826d004a00a41018f2f00fa180a014c025001e001c0018029024e04c4018800704da006407180030c060234092829d0212187c7a4809d06322df2018c091079a0a4c4c3402984da000c00c80e3014a040c0728f2f02260bb2012c00f04da001c001801901c6009401a803104063cbc014860280630094007826d000e000c00c80310c060a7404681bb0432042c05181e905c20ef402c85e509b2039a018c00f091a001c0018019020600c47974035800e00d4136800700060064301829d011a06ec10c810b03d20b841de85452e723bac05a403580321ca400180a5020636947974025801e001c001801900663cbc01a8602801f1bd44628b53004a01d4007803d143246ac51e403d813601c2007c07500de009400186f5000e))) (q (ReplayFast.packedGroup 4 0x2a00fc003000a0ae411287d2803b0184006400f8002005c0068003000a001c005802f07021ca4008841505721f4c551804f090608d400e843502fa05ac00783190af20f5c03c826111ce116c707851d07121b442949206803b001400182b90fa6185c85340118056002a007c00d000617e40b5400d8002000c00380110702003c2eb860b001a0604004400d8002001400380030596199430580110702003c2eb800d0fa61734b388c650fce14a429683f50e5200ea008c003000a0004003801f0596004400e84350402003c2eb800d08f6138c2b88b35099e42141e48d63112e2d4c77480ff05c2038cbc6401f800a001c001800105961994305800f0bae00343e985cd007259c200ec0070002000c002860b001e0f9c00685a7082900460008003000e001400785d70572137432180090266001c002800300020ae4321800d082a003c1f382cb0cca33a421a84dd00161c9c071847b2af6011c2718571166a073c93c9085036624fa007c011000a000400180070596003c00684150fa6007c1c0800b0c16110c00e8435009a0234085840d233e096a00ec0070002000c002860b003e0e0416587d30cd61434006841519fe22b44558b53160e007200fc001000e001400182cb0fa619ac286800d082a182c00f843503e233fcb3f88af0abe) (q (ReplayFast.packedGroup 3 0x40028003001a0054007855b0fa62a8c02f800b1c1e2b9c18c855f08f6138c07784cf07aa3ff200cc007000a00441aa8ee9012635ca00ac0010006005c00280070022003c2ad87d315460ae400a85cd0b0259c400c966a802b000c00382b906aa484c0018001000e0ae40088e2f01265cea008c00d00161ca400880e3153900460008003002e001c00287e70fa6003c2ad8729154600441c082b90906159c1c4861b00f2431c24e88e7111214a40d44011801a000c00a87e6801f0004001800d01ee003c0a797cc801f005c003800500061f4c15c800f00220e0492988db1c3e431c1c440118006004420a801f003a) (ReplayFast.packedGroup 2 0x1a0014000800b0b72004a000c007001a0014000801b08f6138c2b88b3503b6200c01980030eda2b1c0ad8e5a8007000c002800d10761f9a003c009000b000c00b80070022003c2ad8133001a00040018017000a003c3e98aa3002a019421a8019082a36142c04019803a239c5a98018803b))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477710 : (runProg 6 (evenMask 217) (s2477710,get4 s2477710 0) p2477710).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1470 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1557 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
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
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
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
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h17 h21 h52 h53 h58 h64 h100 h107 h112 h122 h123
  have u17 := posOk (f:=f) (i:=17) ((cell (p:=z) (x:=16) (s:=0) (by decide) (by decide)).mpr h17)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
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
  have u43 := (R u107 Z2170 107)
  have u48 := (R u112 Z2435 112)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2477710 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z3510,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1196,(R Z4106 u100 100),Z1196,Z1196⟩,Z1883,Z2633⟩,⟨⟨Z417,Z3754,Z417,Z417⟩,Z1385,(R u121 Z2100 121),Z2841⟩,⟨⟨Z580,Z3914,Z580,Z580⟩,Z1517,Z2291,Z3097⟩,⟨⟨Z777,Z4023,Z777,Z777⟩,Z1626,Z2424,(R Z3260 u123 123)⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3577,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R Z1263 u81 81),Z4137,(R Z1263 u81 81),(R Z1263 u81 81)⟩,Z1926,Z2688⟩,⟨⟨Z463,Z3801,Z463,Z463⟩,Z1407,(R Z2138 u58 58),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z633,(R Z3952 u29 29),Z633,Z633⟩,Z1553,Z2325,(R u121 Z3137 121)⟩,⟨⟨Z942,Z4044,Z942,Z942⟩,(R u65 Z1681 65),(R u112 Z2475 112),(R u112 Z3304 112)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3620,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1317 u122 122),Z4166,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u7 Z1968 7),(R u53 Z2761 53)⟩,⟨⟨(R u107 Z510 107),Z3854,(R u107 Z510 107),(R u107 Z510 107)⟩,Z1423,(R Z2169 u122 122),Z2904⟩,⟨⟨(R u70 Z677 70),Z3984,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1575,(R u112 Z2358 112),Z3187⟩,⟨⟨Z990,(R Z4063 u29 29),Z990,Z990⟩,(R Z1742 u100 100),Z2541,Z3351⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3696,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1365,(R u71 Z2004 71),(R Z2804 u117 117)⟩,⟨⟨Z559,Z3879,Z559,Z559⟩,Z1481,Z2243,(R u121 Z2944 121)⟩,⟨⟨(R u71 Z723 71),Z4004,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1609 u64 64),Z2396,(R Z3232 u64 64)⟩,⟨⟨(R u71 Z1142 71),(R Z4084 u29 29),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1806,(R Z2589 u122 122),Z3422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3545,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1204,(R Z4111 u100 100),Z1204,Z1204⟩,(R (R Z1903 u69 69) u117 117),(R Z2642 u123 123)⟩,⟨⟨Z437,Z3775,Z437,Z437⟩,Z1389,(R u121 Z2107 121),(R Z2854 u117 117)⟩,⟨⟨Z610,Z3926,Z610,Z610⟩,Z1522,Z2301,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z786,Z4029,Z786,Z786⟩,Z1630,(R u112 Z2463 112),Z3292⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3602,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R (R Z1292 u25 25) u58 58),Z4149,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,(R u70 Z1941 70),(R Z2697 u100 100)⟩,⟨⟨Z471,Z3823,Z471,Z471⟩,Z1411,(R Z2143 u58 58),Z2889⟩,⟨⟨(R u6 Z648 6),Z3962,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1561,Z2329,(R u121 Z3150 121)⟩,⟨⟨(R Z950 u81 81),Z4048,(R Z950 u81 81),(R Z950 u81 81)⟩,Z1693,(R u112 Z2479 112),Z3308⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23),Z3642,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23)⟩,(R Z1321 u122 122),(R u7 Z1976 7),Z2770⟩,⟨⟨Z521,Z3861,Z521,Z521⟩,Z1427,(R u107 Z2205 107),Z2909⟩,⟨⟨(R u7 Z691 7),(R Z3988 u29 29),(R u7 Z691 7),(R u7 Z691 7)⟩,Z1581,Z2362,Z3198⟩,⟨⟨Z999,Z4068,Z999,Z999⟩,Z1746,(R (R (R (R Z2565 u18 18) u49 49) u52 52) u58 58),Z3375⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3712,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1373 u123 123),Z2023,(R u53 Z2809 53)⟩,⟨⟨Z564,Z3883,Z564,Z564⟩,Z1500,(R u112 (R u107 Z2255 107) 112),(R u57 Z3003 57)⟩,⟨⟨(R u71 Z730 71),Z4010,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1614,(R u112 Z2410 112),(R Z3236 u64 64)⟩,⟨⟨(R u71 Z1155 71),(R Z4089 u29 29),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1820 u52 52),Z2594,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3564,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1213,Z4117,Z1213,Z1213⟩,(R u6 Z1914 6),Z2674⟩,⟨⟨Z448,Z3782,Z448,Z448⟩,Z1393,Z2121,(R Z2858 u117 117)⟩,⟨⟨Z618,Z3936,Z618,Z618⟩,Z1528,Z2309,Z3105⟩,⟨⟨Z889,Z4033,Z889,Z889⟩,Z1637,(R u112 Z2467 112),(R u112 Z3296 112)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3610,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1300,Z4154,Z1300,Z1300⟩,(R u70 Z1949 70),(R u53 (R u21 Z2704 21) 53)⟩,⟨⟨Z480,Z3829,Z480,Z480⟩,Z1415,Z2156,Z2895⟩,⟨⟨(R u70 Z661 70),Z3974,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1565,Z2337,Z3168⟩,⟨⟨(R (R (R Z975 u18 18) u19 19) u52 52),Z4052,(R (R (R Z975 u18 18) u19 19) u52 52),(R (R (R Z975 u18 18) u19 19) u52 52)⟩,Z1710,(R u112 Z2484 112),Z3320⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3654,(R u71 Z308 71),(R u71 Z308 71)⟩,(R (R Z1346 u19 19) u25 25),(R u71 Z1991 71),Z2793⟩,⟨⟨Z548,Z3866,Z548,Z548⟩,Z1466,(R (R u107 Z2219 107) u123 123),(R u57 Z2921 57)⟩,⟨⟨(R u7 Z701 7),(R Z3992 u100 100),(R u7 Z701 7),(R u7 Z701 7)⟩,Z1585,(R u112 Z2367 112),(R Z3205 u122 122)⟩,⟨⟨Z1003,Z4074,Z1003,Z1003⟩,(R u107 Z1783 107),Z2571,Z3382⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3735,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1377,(R u112 Z2045 112),(R u53 Z2817 53)⟩,⟨⟨Z569,Z3898,Z569,Z569⟩,Z1508,(R u112 Z2262 112),Z3052⟩,⟨⟨Z745,Z4014,Z745,Z745⟩,Z1618,(R u112 (R u107 Z2414 107) 112),Z3241⟩,⟨⟨Z1181,Z4095,Z1181,Z1181⟩,(R Z1824 u52 52),(R (R Z2619 u19 19) u52 52),Z3437⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3570,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u121 Z1252 121),Z4122,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u6 Z1921 6),Z2680⟩,⟨⟨Z454,Z3787,Z454,Z454⟩,Z1403,Z2128,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R Z627 u69 69),Z3944,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1534,Z2315,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R Z896 u81 81),Z4037,(R Z896 u81 81),(R Z896 u81 81)⟩,(R u65 Z1673 65),(R u112 Z2471 112),(R u112 Z3300 112)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3615,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1307,Z4162,Z1307,Z1307⟩,Z1958,(R u53 Z2755 53)⟩,⟨⟨Z503,Z3835,Z503,Z503⟩,Z1419,Z2165,Z2900⟩,⟨⟨(R u70 Z670 70),Z3980,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1570,(R Z2351 u48 48),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z979,Z4059,Z979,Z979⟩,Z1725,(R u121 Z2516 121),Z3335⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3661,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1354,(R u71 Z1999 71),(R Z2800 u117 117)⟩,⟨⟨Z552,Z3875,Z552,Z552⟩,Z1477,Z2223,(R u121 Z2940 121)⟩,⟨⟨(R u71 Z714 71),Z3998,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1589,Z2372,(R Z3209 u122 122)⟩,⟨⟨(R u70 Z1100 70),(R (R Z4078 u29 29) u100 100),(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1795 u100 100),Z2580,Z3388⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3749,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1381,(R u57 Z2070 57),Z2837⟩,⟨⟨Z576,Z3906,Z576,Z576⟩,Z1512,Z2277,(R (R Z3076 u52 52) u58 58)⟩,⟨⟨(R u112 Z769 112),(R Z4018 u29 29),(R u112 Z769 112),(R u112 Z769 112)⟩,Z1622,(R u107 Z2419 107),Z3253⟩,⟨⟨Z1190,Z4100,Z1190,Z1190⟩,(R u53 Z1866 53),Z2624,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3512,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1198,(R Z4107 u100 100),Z1198,Z1198⟩,Z1889,Z2636⟩,⟨⟨Z421,Z3756,Z421,Z421⟩,Z1386,(R u121 (R u107 Z2102 107) 121),Z2849⟩,⟨⟨(R (R (R Z601 u5 5) u9 9) u29 29),(R Z3916 u100 100),(R (R (R Z601 u5 5) u9 9) u29 29),(R (R (R Z601 u5 5) u9 9) u29 29)⟩,Z1518,Z2297,Z3098⟩,⟨⟨(R u112 Z778 112),Z4025,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1627,(R u107 Z2425 107),(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3579,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1269,Z4138,Z1269,Z1269⟩,(R u70 Z1935 70),Z2691⟩,⟨⟨Z466,Z3803,Z466,Z466⟩,Z1408,(R Z2140 u58 58),Z2886⟩,⟨⟨(R u6 Z641 6),Z3954,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1555 u23 23) u29 29),Z2326,(R u121 Z3138 121)⟩,⟨⟨(R Z945 u81 81),Z4045,(R Z945 u81 81),(R Z945 u81 81)⟩,(R u65 Z1682 65),(R u112 Z2476 112),Z3305⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3632,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1318 u122 122),Z4167,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u7 Z1971 7),Z2764⟩,⟨⟨(R u107 Z513 107),Z3858,(R u107 Z513 107),(R u107 Z513 107)⟩,Z1424,(R u107 Z2200 107),Z2906⟩,⟨⟨(R u70 Z679 70),Z3985,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1576,(R u112 Z2359 112),Z3192⟩,⟨⟨Z992,Z4064,Z992,Z992⟩,(R Z1743 u100 100),(R (R (R Z2562 u49 49) u52 52) u58 58),Z3352⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3707,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R Z1370 u123 123),Z2005,Z2806⟩,⟨⟨Z560,Z3880,Z560,Z560⟩,Z1493,(R u112 (R u107 Z2250 107) 112),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u71 Z726 71),Z4007,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1610 u64 64),Z2398,(R Z3233 u64 64)⟩,⟨⟨(R u71 Z1144 71),(R Z4086 u29 29),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1810,(R Z2591 u122 122),Z3424⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3546,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z1207,(R Z4112 u100 100),Z1207,Z1207⟩,(R (R Z1904 u69 69) u117 117),(R Z2644 u123 123)⟩,⟨⟨Z440,Z3776,Z440,Z440⟩,Z1390,(R u121 Z2109 121),(R Z2855 u117 117)⟩,⟨⟨Z612,Z3928,Z612,Z612⟩,Z1523,Z2304,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z882,Z4030,Z882,Z882⟩,Z1634,(R u112 Z2464 112),(R u112 Z3293 112)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3603,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R (R (R Z1293 u18 18) u25 25) u58 58),Z4150,(R (R (R Z1293 u18 18) u25 25) u58 58),(R (R (R Z1293 u18 18) u25 25) u58 58)⟩,(R u70 Z1944 70),(R Z2698 u100 100)⟩,⟨⟨Z472,Z3826,Z472,Z472⟩,Z1412,Z2145,Z2890⟩,⟨⟨(R u6 Z650 6),Z3966,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1562,Z2334,(R Z3155 u117 117)⟩,⟨⟨Z951,(R Z4049 u29 29),Z951,Z951⟩,Z1704,(R u112 Z2480 112),(R u112 Z3309 112)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3645,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1322,(R u7 Z1977 7),Z2790⟩,⟨⟨Z527,Z3862,Z527,Z527⟩,Z1455,(R u107 Z2211 107),Z2910⟩,⟨⟨(R u7 Z694 7),Z3989,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1582,Z2363,Z3199⟩,⟨⟨Z1000,Z4070,Z1000,Z1000⟩,Z1752,(R (R (R Z2566 u18 18) u49 49) u58 58),Z3376⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3713,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1374 u123 123),(R Z2033 u48 48),Z2811⟩,⟨⟨Z565,Z3884,Z565,Z565⟩,(R (R Z1502 u22 22) u29 29),(R u112 (R u107 Z2256 107) 112),(R u57 Z3010 57)⟩,⟨⟨(R u71 Z732 71),Z4011,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1615,(R u112 Z2411 112),Z3237⟩,⟨⟨(R u71 Z1156 71),(R Z4090 u100 100),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1821,(R (R Z2615 u49 49) u52 52),Z3433⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3566,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1214,Z4119,Z1214,Z1214⟩,(R u6 Z1915 6),Z2675⟩,⟨⟨Z450,Z3783,Z450,Z450⟩,Z1394,Z2122,Z2859⟩,⟨⟨Z619,Z3938,Z619,Z619⟩,Z1531,Z2310,(R u57 Z3106 57)⟩,⟨⟨(R Z892 u81 81),(R Z4034 u29 29),(R Z892 u81 81),(R Z892 u81 81)⟩,Z1638,(R u112 Z2468 112),Z3297⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3611,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1301,Z4155,Z1301,Z1301⟩,(R u70 Z1950 70),(R u53 (R Z2721 u49 49) 53)⟩,⟨⟨(R (R (R Z496 u3 3) u9 9) u43 43),Z3830,(R (R (R Z496 u3 3) u9 9) u43 43),(R (R (R Z496 u3 3) u9 9) u43 43)⟩,Z1416,Z2158,Z2896⟩,⟨⟨(R u70 Z664 70),Z3976,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1566,Z2339,Z3178⟩,⟨⟨(R (R Z976 u19 19) u52 52),Z4054,(R (R Z976 u19 19) u52 52),(R (R Z976 u19 19) u52 52)⟩,(R (R Z1716 u2 2) u33 33),(R u112 Z2485 112),Z3328⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3656,(R u71 Z309 71),(R u71 Z309 71)⟩,(R Z1347 u19 19),(R u71 Z1993 71),Z2794⟩,⟨⟨Z549,Z3868,Z549,Z549⟩,Z1470,(R (R u107 Z2220 107) u123 123),(R u57 Z2924 57)⟩,⟨⟨(R u7 Z703 7),Z3993,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1586,(R u112 Z2368 112),(R Z3206 u122 122)⟩,⟨⟨(R u70 Z1095 70),Z4075,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1784,Z2573,Z3384⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3737,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1378,(R u112 Z2051 112),(R u53 Z2818 53)⟩,⟨⟨Z572,Z3901,Z572,Z572⟩,Z1509,Z2265,(R (R (R Z3073 u52 52) u58 58) u64 64)⟩,⟨⟨Z751,Z4015,Z751,Z751⟩,Z1619,(R u112 (R u107 Z2415 107) 112),Z3246⟩,⟨⟨(R (R Z1184 u22 22) u23 23),Z4096,(R (R Z1184 u22 22) u23 23),(R (R Z1184 u22 22) u23 23)⟩,(R Z1825 u52 52),(R (R Z2620 u19 19) u49 49),Z3439⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3572,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u121 Z1255 121),Z4133,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u6 Z1923 6),Z2682⟩,⟨⟨Z457,Z3789,Z457,Z457⟩,Z1404,Z2130,(R Z2882 u52 52)⟩,⟨⟨(R Z628 u69 69),Z3946,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1540,Z2316,(R u57 Z3117 57)⟩,⟨⟨Z929,Z4039,Z929,Z929⟩,(R u65 Z1675 65),(R u112 Z2472 112),Z3301⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3616,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1309,Z4163,Z1309,Z1309⟩,(R u7 Z1962 7),(R u53 Z2756 53)⟩,⟨⟨(R u107 Z504 107),Z3837,(R u107 Z504 107),(R u107 Z504 107)⟩,Z1420,(R Z2166 u122 122),Z2901⟩,⟨⟨(R u70 Z673 70),Z3981,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1571,(R Z2353 u48 48),(R Z3183 u58 58)⟩,⟨⟨Z980,Z4060,Z980,Z980⟩,Z1727,(R u121 Z2522 121),Z3337⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3671,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1356,(R u71 Z2000 71),(R Z2801 u117 117)⟩,⟨⟨Z553,Z3876,Z553,Z553⟩,(R Z1478 u85 85),Z2237,(R u121 Z2941 121)⟩,⟨⟨(R u71 Z717 71),Z4001,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1590,Z2374,(R Z3210 u122 122)⟩,⟨⟨(R u70 Z1102 70),(R Z4079 u29 29),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1800,Z2583,Z3390⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3750,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1382,(R u121 (R u107 Z2093 107) 121),Z2838⟩,⟨⟨Z577,Z3908,Z577,Z577⟩,Z1513,Z2278,(R (R (R Z3078 u52 52) u58 58) u64 64)⟩,⟨⟨Z771,Z4019,Z771,Z771⟩,Z1623,(R u107 Z2420 107),Z3257⟩,⟨⟨Z1191,Z4101,Z1191,Z1191⟩,(R (R Z1874 u5 5) u33 33),Z2626,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3514,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1200,(R Z4109 u100 100),Z1200,Z1200⟩,(R (R Z1901 u69 69) u117 117),Z2639⟩,⟨⟨Z433,Z3757,Z433,Z433⟩,Z1387,(R u121 (R u107 Z2104 107) 121),Z2850⟩,⟨⟨Z607,Z3918,Z607,Z607⟩,Z1519,Z2299,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u112 Z781 112),Z4026,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1628,(R u107 Z2427 107),(R Z3263 u123 123)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3598,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R (R Z1290 u18 18) u25 25),Z4139,(R (R Z1290 u18 18) u25 25),(R (R Z1290 u18 18) u25 25)⟩,(R u70 Z1938 70),(R Z2694 u100 100)⟩,⟨⟨Z468,Z3805,Z468,Z468⟩,Z1409,(R Z2141 u58 58),Z2887⟩,⟨⟨(R u6 Z644 6),(R Z3956 u100 100),(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1557 u29 29),Z2327,(R u121 Z3143 121)⟩,⟨⟨(R Z947 u81 81),Z4046,(R Z947 u81 81),(R Z947 u81 81)⟩,(R u65 Z1685 65),(R u112 Z2477 112),(R u112 Z3306 112)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3633,(R u7 Z287 7),(R u7 Z287 7)⟩,(R Z1319 u122 122),(R u7 Z1973 7),Z2765⟩,⟨⟨(R u107 Z516 107),Z3859,(R u107 Z516 107),(R u107 Z516 107)⟩,Z1425,(R u107 Z2201 107),Z2907⟩,⟨⟨Z682,Z3986,Z682,Z682⟩,Z1578,Z2360,Z3193⟩,⟨⟨Z993,(R Z4065 u100 100),Z993,Z993⟩,Z1744,(R (R (R (R Z2563 u18 18) u49 49) u52 52) u58 58),Z3372⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3708,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R Z1371 u123 123),Z2011,(R u53 Z2807 53)⟩,⟨⟨Z562,Z3881,Z562,Z562⟩,Z1494,(R u107 Z2252 107),(R u57 Z3000 57)⟩,⟨⟨(R u71 Z727 71),Z4008,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1612 u64 64),(R (R Z2404 u43 43) u48 48),(R Z3234 u64 64)⟩,⟨⟨(R u71 Z1146 71),(R Z4087 u29 29),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1812,(R Z2592 u122 122),Z3425⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3550,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1210,Z4114,Z1210,Z1210⟩,Z1905,(R Z2645 u123 123)⟩,⟨⟨(R (R Z442 u2 2) u9 9),Z3778,(R (R Z442 u2 2) u9 9),(R (R Z442 u2 2) u9 9)⟩,Z1391,Z2117,(R Z2856 u117 117)⟩,⟨⟨Z613,Z3932,Z613,Z613⟩,Z1525,Z2305,(R Z3103 u123 123)⟩,⟨⟨Z884,Z4031,Z884,Z884⟩,Z1635,(R u112 Z2465 112),Z3294⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22),Z3606,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22)⟩,⟨(R (R Z1295 u18 18) u58 58),Z4151,(R (R Z1295 u18 18) u58 58),(R (R Z1295 u18 18) u58 58)⟩,(R u70 Z1946 70),(R Z2699 u100 100)⟩,⟨⟨Z473,Z3827,Z473,Z473⟩,Z1413,Z2148,Z2891⟩,⟨⟨(R u6 Z651 6),Z3968,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1563,Z2335,Z3158⟩,⟨⟨(R (R (R Z973 u18 18) u19 19) u52 52),Z4050,(R (R (R Z973 u18 18) u19 19) u52 52),(R (R (R Z973 u18 18) u19 19) u52 52)⟩,Z1705,(R u112 Z2482 112),(R u112 Z3310 112)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3651,(R u71 Z302 71),(R u71 Z302 71)⟩,(R (R Z1344 u19 19) u25 25),(R u7 Z1978 7),Z2791⟩,⟨⟨Z528,Z3863,Z528,Z528⟩,Z1457,(R u107 Z2214 107),Z2911⟩,⟨⟨(R u7 Z695 7),Z3990,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1583,Z2365,Z3200⟩,⟨⟨Z1001,Z4071,Z1001,Z1001⟩,(R (R (R Z1768 u3 3) u33 33) u43 43),Z2568,Z3378⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3715,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1375,(R Z2035 u48 48),Z2812⟩,⟨⟨Z566,Z3885,Z566,Z566⟩,(R (R Z1505 u22 22) u29 29),(R u107 Z2259 107),(R u57 Z3012 57)⟩,⟨⟨Z735,Z4012,Z735,Z735⟩,Z1616,(R u112 Z2412 112),Z3239⟩,⟨⟨(R Z1158 u85 85),Z4091,(R Z1158 u85 85),(R Z1158 u85 85)⟩,(R Z1822 u52 52),(R (R (R Z2616 u19 19) u49 49) u52 52),Z3434⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3568,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u121 Z1246 121),Z4120,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u6 Z1918 6),Z2677⟩,⟨⟨Z451,Z3784,Z451,Z451⟩,Z1395,Z2124,Z2863⟩,⟨⟨Z622,Z3941,Z622,Z622⟩,Z1532,Z2311,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R Z894 u81 81),Z4035,(R Z894 u81 81),(R Z894 u81 81)⟩,Z1639,(R u112 Z2469 112),(R u112 Z3298 112)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3613,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1303,Z4156,Z1303,Z1303⟩,(R u70 Z1951 70),Z2753⟩,⟨⟨(R (R (R Z500 u3 3) u9 9) u43 43),Z3832,(R (R (R Z500 u3 3) u9 9) u43 43),(R (R (R Z500 u3 3) u9 9) u43 43)⟩,Z1417,Z2161,Z2897⟩,⟨⟨(R u70 Z667 70),Z3978,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1567,Z2346,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R (R Z977 u18 18) u52 52),Z4056,(R (R Z977 u18 18) u52 52),(R (R Z977 u18 18) u52 52)⟩,(R (R Z1718 u2 2) u33 33),(R u112 Z2486 112),Z3331⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3658,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1349,(R u71 Z1994 71),Z2796⟩,⟨⟨Z550,Z3873,Z550,Z550⟩,(R Z1475 u85 85),(R (R u107 Z2221 107) u123 123),(R (R u57 (R (R Z2929 u25 25) u49 49) 57) u58 58)⟩,⟨⟨(R u7 Z704 7),Z3994,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1587,(R u112 Z2369 112),(R Z3207 u122 122)⟩,⟨⟨(R u70 Z1097 70),Z4076,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u107 Z1786 107),Z2577,Z3385⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3739,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1379,(R Z2060 u100 100),(R u53 Z2820 53)⟩,⟨⟨Z574,Z3902,Z574,Z574⟩,Z1510,(R u112 Z2268 112),(R (R (R Z3074 u52 52) u58 58) u64 64)⟩,⟨⟨(R Z761 u48 48),Z4016,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1620,(R u112 Z2416 112),Z3251⟩,⟨⟨(R (R Z1186 u22 22) u23 23),Z4098,(R (R Z1186 u22 22) u23 23),(R (R Z1186 u22 22) u23 23)⟩,Z1852,Z2621,Z3443⟩⟩⟩,⟨⟨⟨⟨Z161,Z3574,Z161,Z161⟩,⟨(R u121 Z1258 121),Z4134,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u6 Z1924 6),Z2684⟩,⟨⟨Z459,Z3791,Z459,Z459⟩,Z1405,Z2132,(R Z2883 u64 64)⟩,⟨⟨(R Z630 u69 69),Z3948,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1541,Z2323,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z931,Z4041,Z931,Z931⟩,(R u65 Z1676 65),(R u112 Z2473 112),(R u112 Z3302 112)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3617,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1312,Z4164,Z1312,Z1312⟩,(R u7 Z1965 7),(R u53 Z2758 53)⟩,⟨⟨Z506,Z3839,Z506,Z506⟩,Z1421,(R Z2167 u122 122),Z2902⟩,⟨⟨(R u70 Z674 70),Z3982,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1572,(R u112 Z2356 112),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z981,Z4061,Z981,Z981⟩,Z1736,(R u121 Z2528 121),Z3339⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3689,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1360,(R u71 Z2002 71),(R Z2802 u117 117)⟩,⟨⟨Z554,Z3877,Z554,Z554⟩,(R Z1479 u85 85),Z2238,(R u121 Z2942 121)⟩,⟨⟨(R u71 Z720 71),Z4002,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1595,Z2380,Z3211⟩,⟨⟨(R u70 Z1103 70),(R Z4081 u29 29),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1803,Z2586,Z3412⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3752,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1383,(R u121 Z2096 121),Z2839⟩,⟨⟨Z578,Z3910,Z578,Z578⟩,Z1514,Z2281,Z3095⟩,⟨⟨(R u112 Z772 112),(R Z4020 u100 100),(R u112 Z772 112),(R u112 Z772 112)⟩,Z1624,(R u107 Z2421 107),(R Z3258 u123 123)⟩,⟨⟨Z1193,(R Z4102 u100 100),Z1193,Z1193⟩,Z1879,Z2627,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z3515,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1202,(R Z4110 u100 100),Z1202,Z1202⟩,(R (R Z1902 u69 69) u117 117),(R Z2641 u123 123)⟩,⟨⟨Z434,Z3763,Z434,Z434⟩,Z1388,(R u121 (R u107 Z2106 107) 121),(R Z2853 u117 117)⟩,⟨⟨Z609,Z3922,Z609,Z609⟩,Z1520,Z2300,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u112 Z784 112),Z4028,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1629,(R u112 Z2462 112),Z3291⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3599,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R (R (R Z1291 u18 18) u25 25) u58 58),Z4147,(R (R (R Z1291 u18 18) u25 25) u58 58),(R (R (R Z1291 u18 18) u25 25) u58 58)⟩,(R u70 Z1940 70),(R Z2696 u100 100)⟩,⟨⟨Z469,Z3806,Z469,Z469⟩,Z1410,(R Z2142 u58 58),Z2888⟩,⟨⟨(R u6 Z647 6),Z3958,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1558 u23 23) u29 29),Z2328,(R u121 Z3144 121)⟩,⟨⟨(R Z948 u81 81),Z4047,(R Z948 u81 81),(R Z948 u81 81)⟩,Z1687,(R u112 Z2478 112),(R u112 Z3307 112)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3635,(R u7 Z296 7),(R u7 Z296 7)⟩,(R Z1320 u122 122),(R u7 Z1974 7),Z2767⟩,⟨⟨(R u107 Z519 107),Z3860,(R u107 Z519 107),(R u107 Z519 107)⟩,Z1426,(R u107 Z2203 107),Z2908⟩,⟨⟨Z686,(R Z3987 u29 29),Z686,Z686⟩,Z1579,Z2361,Z3194⟩,⟨⟨Z998,Z4066,Z998,Z998⟩,(R Z1745 u100 100),(R (R (R Z2564 u18 18) u49 49) u52 52),Z3373⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3710,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1372 u123 123),Z2017,(R u53 Z2808 53)⟩,⟨⟨Z563,Z3882,Z563,Z563⟩,Z1497,(R u107 Z2253 107),(R u57 Z3001 57)⟩,⟨⟨(R u71 Z729 71),Z4009,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1613 u64 64),(R u112 (R u107 Z2409 107) 112),(R Z3235 u64 64)⟩,⟨⟨(R u71 Z1153 71),(R Z4088 u29 29),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1817,(R Z2593 u122 122),Z3427⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3563,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1212,Z4116,Z1212,Z1212⟩,(R u6 Z1912 6),(R Z2646 u123 123)⟩,⟨⟨(R (R Z446 u2 2) u9 9),Z3780,(R (R Z446 u2 2) u9 9),(R (R Z446 u2 2) u9 9)⟩,Z1392,Z2119,Z2857⟩,⟨⟨Z616,Z3934,Z616,Z616⟩,Z1526,Z2306,(R Z3104 u122 122)⟩,⟨⟨Z886,Z4032,Z886,Z886⟩,Z1636,(R u112 Z2466 112),Z3295⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3608,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1296,Z4152,Z1296,Z1296⟩,(R u70 Z1947 70),(R u53 Z2703 53)⟩,⟨⟨Z474,Z3828,Z474,Z474⟩,Z1414,Z2154,Z2892⟩,⟨⟨(R u6 Z653 6),Z3972,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1564,Z2336,Z3167⟩,⟨⟨(R (R (R Z974 u18 18) u19 19) u52 52),(R Z4051 u100 100),(R (R (R Z974 u18 18) u19 19) u52 52),(R (R (R Z974 u18 18) u19 19) u52 52)⟩,Z1707,(R u112 Z2483 112),Z3312⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3653,(R u71 Z303 71),(R u71 Z303 71)⟩,(R Z1345 u25 25),(R u71 Z1988 71),Z2792⟩,⟨⟨Z529,Z3864,Z529,Z529⟩,Z1460,(R (R u107 Z2217 107) u123 123),(R u57 Z2919 57)⟩,⟨⟨(R u7 Z700 7),(R Z3991 u100 100),(R u7 Z700 7),(R u7 Z700 7)⟩,Z1584,(R u112 Z2366 112),Z3204⟩,⟨⟨Z1002,Z4073,Z1002,Z1002⟩,(R (R (R Z1772 u3 3) u33 33) u43 43),Z2570,Z3380⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3733,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1376,(R u112 Z2039 112),Z2814⟩,⟨⟨Z568,Z3886,Z568,Z568⟩,(R (R Z1506 u22 22) u29 29),(R u112 Z2261 112),(R u57 Z3014 57)⟩,⟨⟨Z739,Z4013,Z739,Z739⟩,Z1617,(R u112 (R u107 Z2413 107) 112),Z3240⟩,⟨⟨Z1163,Z4093,Z1163,Z1163⟩,(R Z1823 u52 52),(R (R (R Z2618 u19 19) u49 49) u52 52),Z3436⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3569,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u121 Z1249 121),Z4121,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u6 Z1920 6),Z2678⟩,⟨⟨Z453,Z3786,Z453,Z453⟩,Z1402,Z2126,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z625,Z3942,Z625,Z625⟩,Z1533,Z2312,(R u57 Z3111 57)⟩,⟨⟨(R Z895 u81 81),(R Z4036 u100 100),(R Z895 u81 81),(R Z895 u81 81)⟩,(R u65 Z1670 65),(R u112 Z2470 112),Z3299⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3614,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1306,Z4157,Z1306,Z1306⟩,Z1952,(R u53 Z2754 53)⟩,⟨⟨Z501,Z3833,Z501,Z501⟩,Z1418,(R Z2164 u122 122),Z2898⟩,⟨⟨(R u70 Z668 70),Z3979,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1569,Z2348,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z978,Z4057,Z978,Z978⟩,Z1724,(R u112 Z2487 112),Z3333⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3660,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1351,(R u71 Z1997 71),Z2797⟩,⟨⟨Z551,Z3874,Z551,Z551⟩,(R Z1476 u85 85),(R (R u107 Z2222 107) u123 123),(R u121 Z2939 121)⟩,⟨⟨(R u7 Z706 7),Z3997,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1588,(R u112 Z2371 112),Z3208⟩,⟨⟨(R u70 Z1099 70),(R Z4077 u29 29),(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u107 Z1789 107),Z2579,Z3386⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3746,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1380,Z2064,Z2823⟩,⟨⟨Z575,Z3904,Z575,Z575⟩,Z1511,Z2276,(R (R Z3075 u58 58) u64 64)⟩,⟨⟨(R Z763 u48 48),Z4017,(R Z763 u48 48),(R Z763 u48 48)⟩,Z1621,(R u112 Z2418 112),Z3252⟩,⟨⟨(R (R Z1187 u22 22) u23 23),Z4099,(R (R Z1187 u22 22) u23 23),(R (R Z1187 u22 22) u23 23)⟩,(R u53 Z1860 53),Z2623,Z3469⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3575,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R u121 Z1261 121),Z4136,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u6 Z1925 6),Z2686⟩,⟨⟨Z460,Z3792,Z460,Z460⟩,Z1406,Z2135,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R Z631 u69 69),Z3950,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1544,Z2324,(R u121 Z3132 121)⟩,⟨⟨Z933,Z4042,Z933,Z933⟩,(R u65 Z1679 65),(R u112 Z2474 112),Z3303⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3619,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1316,Z4165,Z1316,Z1316⟩,(R u7 Z1967 7),(R u53 Z2759 53)⟩,⟨⟨(R u107 Z507 107),Z3840,(R u107 Z507 107),(R u107 Z507 107)⟩,Z1422,(R Z2168 u122 122),Z2903⟩,⟨⟨(R u70 Z676 70),Z3983,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1573,(R u112 Z2357 112),Z3186⟩,⟨⟨Z986,Z4062,Z986,Z986⟩,(R Z1741 u100 100),(R (R Z2537 u81 81) u117 117),Z3341⟩⟩,⟨⟨⟨Z315,Z3690,Z315,Z315⟩,Z1362,(R u71 Z2003 71),(R Z2803 u117 117)⟩,⟨⟨Z556,Z3878,Z556,Z556⟩,(R Z1480 u85 85),Z2239,(R u121 Z2943 121)⟩,⟨⟨(R u71 Z721 71),Z4003,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1601,Z2382,Z3231⟩,⟨⟨(R Z1105 u85 85),(R Z4083 u29 29),(R Z1105 u85 85),(R Z1105 u85 85)⟩,Z1804,(R Z2588 u122 122),Z3413⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3753,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1384,(R u121 Z2098 121),Z2840⟩,⟨⟨Z579,(R Z3912 u29 29),Z579,Z579⟩,Z1516,Z2287,Z3096⟩,⟨⟨(R u112 Z775 112),Z4021,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1625,Z2422,(R Z3259 u123 123)⟩,⟨⟨Z1194,(R Z4104 u100 100),Z1194,Z1194⟩,Z1880,Z2630,Z3509⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477710 ok2477710)
