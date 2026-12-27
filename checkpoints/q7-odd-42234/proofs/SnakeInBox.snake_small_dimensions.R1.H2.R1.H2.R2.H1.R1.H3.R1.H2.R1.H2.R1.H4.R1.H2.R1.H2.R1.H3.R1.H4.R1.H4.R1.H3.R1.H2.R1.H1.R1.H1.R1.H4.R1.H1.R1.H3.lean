import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2475526 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3293453) (lf 548869) (lf 548869)) (node (lf 88858040197222780681601030) (lf 14362001425) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 105015911309487) (lf 140202699579551)) (node (node (lf 1302663) (lf 3162431) (lf 1302663) (lf 1302663)) (node (lf 3020251173) (lf 12886392886) (lf 3020251173) (lf 3020251173)) (lf 127008023109831) (lf 62129454227529)) (node (node (lf 7895918115861830975622) (lf 3342703) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 33538661834789) (lf 128657491050586) (lf 33538661834789) (lf 33538661834789)) (lf 15906480325) (lf 110016382146554406048989228)) (node (node (lf 10805829787) (lf 15435874309) (lf 10805829787) (lf 10805829787)) (lf 136902151184537) (lf 12617996332616565440534) (lf 679987))) (node (node (node (lf 73733) (lf 3424537) (lf 73733) (lf 73733)) (node (lf 8486322024707295297670) (lf 17046683665) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 12953526433) (lf 106993846205060452603936802)) (node (node (lf 1204243) (lf 3244363) (lf 1204243) (lf 1204243)) (node (lf 1433647) (lf 119859250413626) (lf 1433647) (lf 1433647)) (lf 110514274869385) (lf 132506789404841)) (node (node (lf 828750302635278472) (lf 3449251) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1499191) (lf 131957099724906) (lf 1499191) (lf 1499191)) (lf 14966989007) (lf 9298240007367613317292)) (node (node (lf 10805813401) (lf 10201653272) (lf 10805813401) (lf 10805813401)) (lf 11584825526706189451290) (lf 1549304248285069336) (lf 1144052859522465978))) (node (node (node (lf 40134926082057) (lf 3408169) (lf 40134926082057) (lf 40134926082057)) (node (lf 89464347826477860678565896) (lf 138548666662936) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 55531042021443) (lf 1062977070777794724)) (node (node (lf 46731190509587) (lf 3293529) (lf 46731190509587) (lf 46731190509587)) (node (lf 11745452199) (lf 16644571256) (lf 11745452199) (lf 11745452199)) (lf 58829979607107) (lf 9150634525732254580904)) (node (node (lf 120407194820755) (lf 3473791) (lf 120407194820755) (lf 120407194820755)) (lf 855785096552431766) (lf 132505178595529) (lf 132507192090855)) (node (node (lf 1351717) (lf 14630469639) (lf 1351717) (lf 1351717)) (lf 106115557187741) (lf 1810525) (lf 2089213))) (node (node (node (lf 1679505) (lf 3375413) (lf 1679505) (lf 1679505)) (node (lf 58827831894059) (lf 139649252048936) (lf 58827831894059) (lf 58827831894059)) (lf 56629748359235) (lf 130857454854310)) (node (node (lf 47832447000599) (lf 3424613) (lf 47832447000599) (lf 47832447000599)) (node (lf 132504104607917) (lf 15435874388) (lf 132504104607917) (lf 132504104607917)) (lf 5167996997) (lf 1941613)) (node (node (lf 10805813397) (lf 12214255621) (lf 10805813397) (lf 10805813397)) (lf 101717107974297) (lf 5704933445) (lf 62129722695761)) (node (node (lf 125906229469349) (lf 10200743953) (lf 125906229469349) (lf 125906229469349)) (lf 69823216705591) (lf 52232909938719) (lf 3227907)))) (node (node (node (node (lf 9518817198302440767492) (lf 3244303) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 100616656707747) (lf 15301640209) (lf 100616656707747) (lf 100616656707747)) (lf 140200551833759) (lf 1826977)) (node (node (lf 1695903) (lf 3350935) (lf 1695903) (lf 1695903)) (node (lf 7315267629) (lf 119858981978166) (lf 7315267629) (lf 7315267629)) (lf 8486466157489704943750) (lf 57731139051561)) (node (node (lf 1253401) (lf 3457393) (lf 1253401) (lf 1253401)) (node (lf 11363464596172608782356) (lf 139652607492186) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 5436465227) (lf 139104127639781)) (node (node (lf 12819095707) (lf 16107044869) (lf 12819095707) (lf 12819095707)) (lf 9150449853405433495704) (lf 14430027926) (lf 206716307046456))) (node (node (node (lf 1122437) (lf 3277083) (lf 1122437) (lf 1122437)) (node (lf 57727112241189) (lf 100065759117336) (lf 57727112241189) (lf 57727112241189)) (lf 4765294659) (lf 59930162520101)) (node (node (lf 5570207763) (lf 3178833) (lf 5570207763) (lf 5570207763)) (node (lf 7449485359) (lf 131953878499386) (lf 7449485359) (lf 7449485359)) (lf 1044949476249747652) (lf 136905372803301)) (node (node (lf 50029725442067) (lf 3219847) (lf 50029725442067) (lf 50029725442067)) (node (lf 34638441930775) (lf 136355548954736) (lf 34638441930775) (lf 34638441930775)) (lf 16040714443) (lf 69826572574823)) (node (node (lf 1335331) (lf 12080701492) (lf 1335331) (lf 1335331)) (lf 1548349) (lf 52233044189259) (lf 208915598770236))) (node (node (node (lf 110512261243017) (lf 3162411) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318121824393) (lf 102265856147496) (lf 97318121824393) (lf 97318121824393)) (lf 97926090784102505085681668) (lf 61029942616163)) (node (node (lf 46732801187861) (lf 3490139) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040452263) (lf 117661166649416) (lf 16040452263) (lf 16040452263)) (lf 120410416455883) (lf 61030211084387)) (node (node (lf 2214830107) (lf 1105925) (lf 2214830107) (lf 2214830107)) (lf 31339772813337) (lf 16174948553) (lf 131407411994831)) (node (node (lf 55528357437477) (lf 15435874311) (lf 55528357437477) (lf 55528357437477)) (lf 106115557138605) (lf 68725718556749) (lf 2072825))) (node (node (node (lf 918828892453732484) (lf 3522869) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 10994736881380184383522) (lf 109963242962996) (lf 10994736881380184383522) (lf 10994736881380184383522)) (lf 56630687948871) (lf 130857387475110)) (node (node (lf 84023517438318590189256710) (lf 3408231) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 8855301943827363070096) (lf 16912449620) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 6241787981) (lf 68726792478821)) (node (node (lf 14832607389) (lf 1572869) (lf 14832607389) (lf 14832607389)) (lf 136902151184567) (lf 6241820741) (lf 111225344864161882050265136)) (node (node (lf 8412526037914533249156) (lf 12080021521) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 69823216672799) (lf 69825364418591) (lf 3416479)))) (node (node (node (node (lf 1204359) (lf 3358995) (lf 1204359) (lf 1204359)) (node (lf 127005875314855) (lf 15704342545) (lf 127005875314855) (lf 127005875314855)) (lf 9371806279240076607646) (lf 7181475939)) (node (node (lf 139273) (lf 3227973) (lf 139273) (lf 139273)) (node (lf 11879686315) (lf 131953610063926) (lf 11879686315) (lf 11879686315)) (lf 5436416071) (lf 66527500509225)) (node (node (lf 88520954929301) (lf 3391859) (lf 88520954929301) (lf 88520954929301)) (node (lf 101716973625493) (lf 136354743648356) (lf 101716973625493) (lf 101716973625493)) (lf 5302214727) (lf 132507057823949)) (node (node (lf 14966841503) (lf 16912449541) (lf 14966841503) (lf 14966841503)) (lf 34638710399019) (lf 8120885333) (lf 2072795))) (node (node (node (lf 73735) (lf 3277089) (lf 73735) (lf 73735)) (node (lf 57727649128485) (lf 10201235480) (lf 57727649128485) (lf 57727649128485)) (lf 5570617411) (lf 13134550210374361710628)) (node (node (lf 82814444134824463330082835) (lf 3375445) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4228243495) (lf 13423345736) (lf 4228243495) (lf 4228243495)) (lf 1044949476249747592) (lf 136904835899561)) (node (node (lf 50031738707987) (lf 3441021) (lf 50031738707987) (lf 50031738707987)) (node (lf 11437233557518980268054) (lf 139654620758136) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 8781650092566125297862) (lf 69826572574767)) (node (node (lf 6644080675) (lf 12483354682) (lf 6644080675) (lf 6644080675)) (lf 68723570860077) (lf 52232909905947) (lf 69826438225983))) (node (node (node (lf 237585) (lf 3309867) (lf 237585) (lf 237585)) (node (lf 128104984289417) (lf 117659019165736) (lf 128104984289417) (lf 128104984289417)) (lf 125907840311491) (lf 13208364209916567371814)) (node (node (lf 99516339626131) (lf 3277151) (lf 99516339626131) (lf 99516339626131)) (node (lf 62125695688745) (lf 128656283091016) (lf 62125695688745) (lf 62125695688745)) (lf 129207314784459) (lf 58830516477995)) (node (node (lf 2214830101) (lf 1089553) (lf 2214830101) (lf 2214830101)) (lf 66524279136281) (lf 5704933443) (lf 9372026984762366017742)) (node (node (lf 88255274378863047984037892) (lf 16107044871) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 139100905971869) (lf 16980353243) (lf 2040049))) (node (node (node (lf 647175) (lf 3522871) (lf 647175) (lf 647175)) (node (lf 129205167022243) (lf 125356405981236) (lf 129205167022243) (lf 129205167022243)) (lf 118210990497987) (lf 57731273498665)) (node (node (lf 100615985504407) (lf 3178857) (lf 100615985504407) (lf 100615985504407)) (node (lf 3557187603) (lf 126458199326806) (lf 3557187603) (lf 3557187603)) (lf 7315628109) (lf 68726792478765)) (node (node (lf 6375612447) (lf 688133) (lf 6375612447) (lf 6375612447)) (lf 106115288703145) (lf 1761367) (lf 16175194345)) (node (node (lf 30239321546787) (lf 12482723857) (lf 30239321546787) (lf 30239321546787)) (lf 106115691405495) (lf 17114587355) (lf 3383707)))) (node (node (node (node (lf 1597587) (lf 3277077) (lf 1597587) (lf 1597587)) (node (lf 127005875364007) (lf 16643981329) (lf 127005875364007) (lf 127005875364007)) (lf 12953575585) (lf 6913024067)) (node (node (lf 1187977) (lf 3342663) (lf 1187977) (lf 1187977)) (node (lf 12684992677) (lf 12886425658) (lf 12684992677) (lf 12684992677)) (lf 5436416009) (lf 128108608659657)) (node (node (lf 6789122479188201341064) (lf 3252619) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 103366442524820) (lf 131956831289446) (lf 103366442524820) (lf 103366442524820)) (lf 7449731143) (lf 9298240007368016167116)) (node (node (lf 106113677910169) (lf 139271) (lf 106113677910169) (lf 106113677910169)) (lf 34638576115755) (lf 8120868937) (lf 2089147))) (node (node (node (lf 1122439) (lf 3162407) (lf 1122439) (lf 1122439)) (node (lf 89464347826477860678582308) (lf 126454038577176) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 13624729795) (lf 128108474179749)) (node (node (lf 84672462880915) (lf 3424599) (lf 84672462880915) (lf 84672462880915)) (node (lf 11879702699) (lf 15302393956) (lf 11879702699) (lf 11879702699)) (lf 50032947060803) (lf 136904835670185)) (node (node (lf 87421711769747) (lf 3359103) (lf 87421711769747) (lf 87421711769747)) (lf 105015642742935) (lf 12396576851988690042896) (lf 69826438324271)) (node (node (lf 11208532131) (lf 688135) (lf 11208532131) (lf 11208532131)) (lf 11658617006051033448476) (lf 12765570287405265141786) (lf 1720444884026638398))) (node (node (node (lf 630813) (lf 3244337) (lf 630813) (lf 630813)) (node (lf 8560118009301034123400) (lf 128654135607336) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1026930679425286276) (lf 131407277777063)) (node (node (lf 810733705035423876) (lf 3162467) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 11216124826914660876304) (lf 139651399532616) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 981897982156300482) (lf 13355938164155175485482)) (node (node (lf 85837127663781805736280084) (lf 11274616837) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 66524279021593) (lf 5839151123) (lf 1974385)) (node (node (lf 125905692565667) (lf 16912449543) (lf 125905692565667) (lf 125905692565667)) (lf 9298010295745849426076) (lf 1135028616763637916) (lf 3162371))) (node (node (node (lf 9961593105864873607174) (lf 3440955) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1053944578930204834) (lf 136351522422836) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 127008023060679) (lf 66527500755017)) (node (node (lf 118208171532435) (lf 3457387) (lf 118208171532435) (lf 118208171532435)) (node (lf 3959840803) (lf 138552827412566) (lf 3959840803) (lf 3959840803)) (lf 15906480331) (lf 68727060930637)) (node (node (lf 4228112407) (lf 14630469637) (lf 4228112407) (lf 4228112407)) (lf 136901614280873) (lf 6376054807) (lf 16175145137)) (node (node (lf 56628540153895) (lf 13422362641) (lf 56628540153895) (lf 56628540153895)) (lf 106115691372719) (lf 14967038111) (lf 3178765))))) (node (node (node (node (node (lf 286727) (lf 3326221) (lf 286727) (lf 286727)) (node (lf 88859811084653856798556166) (lf 14362484822) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 105015911309471) (lf 9371950412022486253726)) (node (node (lf 1433735) (lf 3211583) (lf 1433735) (lf 1433735)) (node (lf 4094009387) (lf 109963377180726) (lf 4094009387) (lf 4094009387)) (lf 7896134315035445444742) (lf 62129454227497)) (node (node (lf 7896026202252887867526) (lf 3375473) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 33538930286629) (lf 131956025983066) (lf 33538930286629) (lf 33538930286629)) (lf 15906611405) (lf 132507057873125)) (node (node (lf 10805829783) (lf 15436128358) (lf 10805829783) (lf 10805829783)) (lf 136901614182553) (lf 122609976533143) (lf 203416228479026))) (node (node (node (lf 172037) (lf 3162395) (lf 172037) (lf 172037)) (node (lf 1384489) (lf 17046839422) (lf 1384489) (lf 1384489)) (lf 12953460897) (lf 1876069)) (node (node (lf 1543675923) (lf 3293515) (lf 1543675923) (lf 1543675923)) (node (lf 3288719403) (lf 125356808634426) (lf 3288719403) (lf 3288719403)) (lf 128107132035271) (lf 136904835915977)) (node (node (lf 828750302635262088) (lf 3473785) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 34638441930803) (lf 136355146301546) (lf 34638441930803) (lf 34638441930803)) (lf 16040730831) (lf 1957999)) (node (node (lf 12953329821) (lf 11274616839) (lf 12953329821) (lf 12953329821)) (lf 11584834533905444192282) (lf 1549304248150851608) (lf 2072701))) (node (node (node (lf 79790579942186610048679940) (lf 3424553) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 97318121824421) (lf 139648178307096) (lf 97318121824421) (lf 97318121824421)) (lf 55530505183301) (lf 127558718357668)) (node (node (lf 46732801122323) (lf 3359067) (lf 46732801122323) (lf 46732801122323)) (node (lf 12819226795) (lf 16913006716) (lf 12819226795) (lf 12819226795)) (lf 12175256455500821782594) (lf 9150666052579047833768)) (node (node (lf 837756402579759250) (lf 3506559) (lf 837756402579759250) (lf 837756402579759250)) (lf 104465886920854) (lf 16174948559) (lf 132507192090799)) (node (node (lf 29139809902627) (lf 14630838362) (lf 29139809902627) (lf 29139809902627)) (lf 139101174472891) (lf 68725718605909) (lf 2089209))) (node (node (node (lf 1417373) (lf 3391797) (lf 1417373) (lf 1417373)) (node (lf 58827831861283) (lf 100067638165556) (lf 58827831861283) (lf 58827831861283)) (lf 56630151028807) (lf 1071984270166769830)) (node (node (lf 30238650327059) (lf 3457381) (lf 30238650327059) (lf 30238650327059)) (node (lf 132504104607913) (lf 15704342612) (lf 132504104607913) (lf 132504104607913)) (lf 6241755211) (lf 62129722712165)) (node (node (lf 12684894365) (lf 12214902838) (lf 12684894365) (lf 12684894365)) (lf 136901614297269) (lf 51132995625029) (lf 62129722499121)) (node (node (lf 125906229502117) (lf 10201735192) (lf 125906229502117) (lf 125906229502117)) (lf 69823216705583) (lf 69825364451407) (lf 3293443)))) (node (node (node (node (lf 1204357) (lf 3260687) (lf 1204357) (lf 1204357)) (node (lf 127004935774371) (lf 15302008932) (lf 127004935774371) (lf 127004935774371)) (lf 9371810785588751548590) (lf 1810641)) (node (node (lf 1695919) (lf 3547567) (lf 1695919) (lf 1695919)) (node (lf 4094009381) (lf 125356540198966) (lf 4094009381) (lf 4094009381)) (lf 1646665) (lf 66528037642313)) (node (node (lf 1677910037) (lf 3482023) (lf 1677910037) (lf 1677910037)) (node (lf 11363446580124630417428) (lf 126459138850916) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 5436465223) (lf 130307900350669)) (node (node (lf 14966579355) (lf 16107217008) (lf 14966579355) (lf 14966579355)) (lf 9150449853405299277976) (lf 122060220711062) (lf 16712016057))) (node (node (node (lf 1220741) (lf 3490077) (lf 1220741) (lf 1220741)) (node (lf 31339370061863) (lf 102264782405656) (lf 31339370061863) (lf 31339370061863)) (lf 5033730115) (lf 55531981545509)) (node (node (lf 1812127763) (lf 3211601) (lf 1812127763) (lf 1812127763)) (node (lf 3154468903) (lf 136351925076026) (lf 3154468903) (lf 3154468903)) (lf 936859236700815496) (lf 132506789388489)) (node (node (lf 50031738724379) (lf 3375485) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638307680295) (lf 138554572243056) (lf 34638307680295) (lf 34638307680295)) (lf 14966972615) (lf 62129856897103)) (node (node (lf 2617548835) (lf 12214255623) (lf 2617548835) (lf 2617548835)) (lf 33539064504365) (lf 52233044189211) (lf 208915598639164))) (node (node (node (lf 6198790635083801870468) (lf 3195179) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128104984289447) (lf 12886278184) (lf 128104984289447) (lf 128104984289447)) (lf 97926681079912863791333380) (lf 61029942616103)) (node (node (lf 83418980732527781374738436) (lf 3277149) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16040583343) (lf 119860189937736) (lf 16040583343) (lf 16040583343)) (lf 129206509478091) (lf 61030211084331)) (node (node (lf 1946378261) (lf 1089543) (lf 1946378261) (lf 1946378261)) (lf 66524279136309) (lf 8855378520966094717072) (lf 131407411994799)) (node (node (lf 55528894308389) (lf 15436144742) (lf 55528894308389) (lf 55528894308389)) (lf 106115557138589) (lf 68725718556701) (lf 2072817))) (node (node (node (lf 253969) (lf 3359031) (lf 253969) (lf 253969)) (node (lf 102816082649251) (lf 12080283700) (lf 102816082649251) (lf 102816082649251)) (lf 98530627489893313900199942) (lf 1908841)) (node (node (lf 87421443301523) (lf 3424615) (lf 87421443301523) (lf 87421443301523)) (node (lf 3691421747) (lf 17046683732) (lf 3691421747) (lf 3691421747)) (lf 7315529805) (lf 59930565189709)) (node (node (lf 8117414157133615939732) (lf 1572997) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 101717107875993) (lf 6241820693) (lf 13577312605488510795824)) (node (node (lf 8412526040113556504708) (lf 12080783412) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 11732412989545260630046) (lf 12913148743045081579550) (lf 3449251)))) (node (node (node (node (lf 1335431) (lf 3490067) (lf 1335431) (lf 1335431)) (node (lf 100617059360931) (lf 15704662122) (lf 100617059360931) (lf 100617059360931)) (lf 106115691421881) (lf 6778806339)) (node (node (lf 270353) (lf 3162439) (lf 270353) (lf 270353)) (node (lf 11611234469) (lf 136351656640566) (lf 11611234469) (lf 11611234469)) (lf 44535120453641) (lf 108807751456828358694338600)) (node (node (lf 84122774184073) (lf 3424627) (lf 84122774184073) (lf 84122774184073)) (node (lf 103915996881045) (lf 138553766936676) (lf 103915996881045) (lf 103915996881045)) (lf 6375989323) (lf 132507057823917)) (node (node (lf 8191210140627843104918) (lf 16912523388) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 34638710399003) (lf 5839167513) (lf 2072763))) (node (node (node (lf 188423) (lf 3195173) (lf 188423) (lf 188423)) (node (lf 57728185999397) (lf 117657945423896) (lf 57728185999397) (lf 57728185999397)) (lf 6644359235) (lf 13134568226422339960868)) (node (node (lf 10134659219) (lf 3391829) (lf 10134659219) (lf 10134659219)) (node (lf 7449468967) (lf 1572948) (lf 7449468967) (lf 7449468967)) (lf 1044949476249731208) (lf 128108474212521)) (node (node (lf 10404224882845128286226) (lf 3473789) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11437260579666835849238) (lf 139654889193596) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 1712209) (lf 69826438324327)) (node (node (lf 2886000675) (lf 1572871) (lf 2886000675) (lf 2886000675)) (lf 68723570860061) (lf 12765570287955625001034) (lf 210015244632158))) (node (node (node (lf 368657) (lf 3457327) (lf 368657) (lf 368657)) (node (lf 6789194545579406164104) (lf 119858042454056) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 125907840344261) (lf 13208337187768711561254)) (node (node (lf 99516339658901) (lf 3318163) (lf 99516339658901) (lf 99516339658901)) (node (lf 62125695672361) (lf 131954818023496) (lf 62125695672361) (lf 62125695672361)) (lf 120410416439491) (lf 13355938164705535475786)) (node (node (lf 4093878293) (lf 1187973) (lf 4093878293) (lf 4093878293)) (lf 31339638497305) (lf 5704933395) (lf 9372026984762366017710)) (node (node (lf 99517145063587) (lf 16107233392) (lf 99517145063587) (lf 99517145063587)) (lf 9298023808194401697964) (lf 14832853149) (lf 2040001))) (node (node (node (lf 385055) (lf 3178809) (lf 385055) (lf 385055)) (node (lf 837765199746654370) (lf 126455917625396) (lf 837765199746654370) (lf 837765199746654370)) (lf 127007083520195) (lf 66528037642343)) (node (node (lf 118208171548823) (lf 3359083) (lf 118208171548823) (lf 118208171548823)) (node (lf 3959873587) (lf 128657222615126) (lf 3959873587) (lf 3959873587)) (lf 14027432139) (lf 68727060930661)) (node (node (lf 2080595991) (lf 1089620) (lf 2080595991) (lf 2080595991)) (lf 106115288703129) (lf 6376054867) (lf 16175194321)) (node (node (lf 56627600613411) (lf 12483436602) (lf 56627600613411) (lf 56627600613411)) (lf 106115691405487) (lf 14967070879) (lf 3178761)))) (node (node (node (node (lf 1597603) (lf 3211543) (lf 1597603) (lf 1597603)) (node (lf 6715398561535624495238) (lf 16644186232) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 12953559225) (lf 6913024035)) (node (node (lf 1319057) (lf 3424585) (lf 1319057) (lf 1319057)) (node (lf 15906218149) (lf 109963645616186) (lf 15906218149) (lf 15906218149)) (lf 99135754491495030974873608) (lf 128108608659625)) (node (node (lf 720660063086346376) (lf 3375481) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 101167217803412) (lf 136354877866086) (lf 101167217803412) (lf 101167217803412)) (lf 7449862223) (lf 9298240007368016167084)) (node (node (lf 10805829785) (lf 1187847) (lf 10805829785) (lf 10805829785)) (lf 34638576115739) (lf 5704851481) (lf 1925339))) (node (node (node (lf 1237127) (lf 3211559) (lf 1237127) (lf 1237127)) (node (lf 89464347790445215167578120) (lf 128653061865496) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 111063963566275) (lf 130307497435301)) (node (node (lf 1220629) (lf 3473751) (lf 1220629) (lf 1220629)) (node (lf 11879702695) (lf 15436611686) (lf 11879702695) (lf 11879702695)) (lf 58829979623499) (lf 9150666052579048063176)) (node (node (lf 102814874558611) (lf 3383707) (lf 102814874558611) (lf 102814874558611)) (lf 104465954168998) (lf 114912858317001) (lf 69826438291535)) (node (node (lf 11476967587) (lf 1106004) (lf 11476967587) (lf 11476967587)) (lf 11658900734477227884572) (lf 14832853195) (lf 1720444884026638398))) (node (node (node (lf 630829) (lf 3309873) (lf 630829) (lf 630829)) (node (lf 8560118009301034107016) (lf 131952670539816) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1026932878448541828) (lf 128108608413863)) (node (node (lf 1237015) (lf 3195235) (lf 1237015) (lf 1237015)) (node (lf 106114751783081) (lf 14362001492) (lf 106114751783081) (lf 106114751783081)) (lf 1053955576194228418) (lf 16040960235)) (node (node (lf 10805813403) (lf 11275378728) (lf 10805813403) (lf 10805813403)) (lf 11511025036863824265240) (lf 6107586627) (lf 62129856946281)) (node (node (lf 125906229436579) (lf 16912539772) (lf 125906229436579) (lf 125906229436579)) (lf 1564735) (lf 1826911) (lf 3187075))) (node (node (node (lf 1302673) (lf 3522875) (lf 1302673) (lf 1302673)) (node (lf 1053944579064422562) (lf 138550545711156) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 118211393151171) (lf 66527500754985)) (node (node (lf 118209782145171) (lf 3342701) (lf 118209782145171) (lf 118209782145171)) (node (lf 3959840787) (lf 139652339056726) (lf 3959840787) (lf 3959840787)) (lf 14027432133) (lf 68727060930605)) (node (node (lf 6375596055) (lf 14630821978) (lf 6375596055) (lf 6375596055)) (lf 136901614280857) (lf 52232641470535) (lf 8892402629997261095088)) (node (node (lf 56628003266595) (lf 13422960712) (lf 56628003266595) (lf 56628003266595)) (lf 106115691372703) (lf 122610245099727) (lf 3195149))))) (node (node (node (node (node (lf 286739) (lf 3162383) (lf 286739) (lf 286739)) (node (lf 88859811120685952352403462) (lf 14630469649) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 140200551866551) (lf 1827037)) (node (node (lf 1695879) (lf 3277119) (lf 1695879) (lf 1695879)) (node (lf 7315234859) (lf 12214501430) (lf 7315234859) (lf 7315234859)) (lf 8486430125394151096454) (lf 66527500738633)) (node (node (lf 7896026205551489900678) (lf 3408241) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 31339638464533) (lf 136354072559706) (lf 31339638464533) (lf 31339638464533)) (lf 8707854109071898132676) (lf 132507057873101)) (node (node (lf 12819112095) (lf 15704342533) (lf 12819112095) (lf 12819112095)) (lf 7084382990303170461848) (lf 14899929286) (lf 2039929))) (node (node (node (lf 303109) (lf 3195163) (lf 303109) (lf 303109)) (node (lf 26940786663461) (lf 92369177608216) (lf 26940786663461) (lf 26940786663461)) (lf 7121298999747529801888) (lf 59930430972003)) (node (node (lf 1812111379) (lf 3342667) (lf 1812111379) (lf 1812111379)) (node (lf 3288719399) (lf 126456320278586) (lf 3288719399) (lf 3288719399)) (lf 128107132035269) (lf 136904835915945)) (node (node (lf 1269787) (lf 3539321) (lf 1269787) (lf 1269787)) (node (lf 31339772796967) (lf 138554169589866) (lf 31339772796967) (lf 31339772796967)) (lf 13893198023) (lf 62129856929895)) (node (node (lf 12953329817) (lf 11275395112) (lf 12953329817) (lf 12953329817)) (lf 12819341499) (lf 1794139) (lf 68726792364093))) (node (node (node (lf 79791760533807327459983364) (lf 3457321) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 101716168335525) (lf 98967321215016) (lf 101716168335525) (lf 101716168335525)) (lf 55531042054213) (lf 129757741613220)) (node (node (lf 29139004497941) (lf 3391835) (lf 29139004497941) (lf 29139004497941)) (node (lf 16040452267) (lf 17047224446) (lf 16040452267) (lf 16040452267)) (lf 12175328513094859710530) (lf 9150666052578913616040)) (node (node (lf 981871590655615122) (lf 3539327) (lf 981871590655615122) (lf 981871590655615122)) (lf 1515577) (lf 14027432137) (lf 132507192058063)) (node (node (lf 55528894275619) (lf 15301640199) (lf 55528894275619) (lf 55528894275619)) (lf 103916399665325) (lf 68725718605901) (lf 2089201))) (node (node (node (lf 1679517) (lf 3424565) (lf 1679517) (lf 1679517)) (node (lf 10994520702001000833058) (lf 102266661453876) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 56630687899719) (lf 127558852591782)) (node (node (lf 47832446984211) (lf 3539301) (lf 47832446984211) (lf 47832446984211)) (node (lf 7084346957107568115856) (lf 16107044948) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 7315497035) (lf 68727060930667)) (node (node (lf 12684861589) (lf 12482723845) (lf 12684861589) (lf 12684861589)) (lf 106115288719529) (lf 51132995624981) (lf 13577312605488510992464)) (node (node (lf 6641602578041397330052) (lf 11274616849) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 69823216705567) (lf 69825364451359) (lf 3326211)))) (node (node (node (node (lf 1335429) (lf 3293455) (lf 1335429) (lf 1335429)) (node (lf 100617059377319) (lf 15435874321) (lf 100617059377319) (lf 100617059377319)) (lf 9371810785588751548574) (lf 122060556337312)) (node (node (lf 927837191354318982) (lf 3178821) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7315234853) (lf 126456051843126) (lf 7315234853) (lf 7315234853)) (lf 44535120453701) (lf 66528037642281)) (node (node (lf 1677893641) (lf 3539313) (lf 1677893641) (lf 1677893641)) (node (lf 11363464594523139899412) (lf 128658162139236) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 6376005711) (lf 130307900350637)) (node (node (lf 12819095703) (lf 16643981317) (lf 12819095703) (lf 12819095703)) (lf 1531963) (lf 122060220711062) (lf 16712007864))) (node (node (node (lf 1351813) (lf 3408159) (lf 1351813) (lf 1351813)) (node (lf 57728185999399) (lf 12886147096) (lf 57728185999399) (lf 57728185999399)) (lf 6644342851) (lf 13134568226422340206660)) (node (node (lf 5570224147) (lf 3244369) (lf 5570224147) (lf 5570224147)) (node (lf 4228243499) (lf 138550948364346) (lf 4228243499) (lf 4228243499)) (lf 8560226109437932765320) (lf 132506789388457)) (node (node (lf 50029859659795) (lf 3391869) (lf 50029859659795) (lf 50029859659795)) (node (lf 11437260579666835947558) (lf 139654083887216) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 16040714439) (lf 62129856897071)) (node (node (lf 2885984291) (lf 12214919222) (lf 2885984291) (lf 2885984291)) (lf 33539064504349) (lf 51133398278219) (lf 16980484285))) (node (node (node (lf 7379382255801213173892) (lf 3244331) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128105521160359) (lf 109962437656616) (lf 128105521160359) (lf 128105521160359)) (lf 112713432342723) (lf 56631493189671)) (node (node (lf 86321931657363) (lf 3342685) (lf 86321931657363) (lf 86321931657363)) (node (lf 8781505959783715651750) (lf 125357748158536) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 120410282221763) (lf 59930565173291)) (node (node (lf 4093878299) (lf 139269) (lf 4093878299) (lf 4093878299)) (lf 31339772715033) (lf 5839167571) (lf 140203773452495)) (node (node (lf 55528894341157) (lf 15704342535) (lf 55528894341157) (lf 55528894341157)) (lf 139101174472885) (lf 12839352759550854397980) (lf 16980517057))) (node (node (node (lf 385041) (lf 3408183) (lf 385041) (lf 385041)) (node (lf 129204361715875) (lf 117659824472116) (lf 129204361715875) (lf 129204361715875)) (lf 98531217785703672605851654) (lf 62129454243941)) (node (node (lf 100615582834835) (lf 3457383) (lf 100615582834835) (lf 100615582834835)) (node (lf 3959857203) (lf 119861129461846) (lf 3959857203) (lf 3959857203)) (lf 6241755205) (lf 59930565189677)) (node (node (lf 1302559) (lf 13422362629) (lf 1302559) (lf 1302559)) (lf 136901614297257) (lf 5704818709) (lf 13577312605488242360368)) (node (node (lf 8412526040113757855876) (lf 12214255633) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 11732696719070832541726) (lf 14967070935) (lf 3482023)))) (node (node (node (node (lf 1597575) (lf 3522835) (lf 1597575) (lf 1597575)) (node (lf 127005338427555) (lf 16107044881) (lf 127005338427555) (lf 127005338427555)) (lf 12953575613) (lf 6778806307)) (node (node (lf 401425) (lf 3211591) (lf 401425) (lf 401425)) (node (lf 12684992683) (lf 138550679928886) (lf 12684992683) (lf 12684992683)) (lf 5436416069) (lf 132506789404901)) (node (node (lf 101715631349911) (lf 3473779) (lf 101715631349911) (lf 101715631349911)) (node (lf 846777897163456660) (lf 139653278580836) (lf 846777897163456660) (lf 846777897163456660)) (lf 7449731147) (lf 139104127590605)) (node (node (lf 1297054836638056464) (lf 17046683653) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 33539064487979) (lf 8120885321) (lf 2089195))) (node (node (node (lf 319495) (lf 3227941) (lf 319495) (lf 319495)) (node (lf 57728186064937) (lf 119856968712216) (lf 57728186064937) (lf 57728186064937)) (lf 13356277955) (lf 130307766132933)) (node (node (lf 10403094675) (lf 3424597) (lf 10403094675) (lf 10403094675)) (node (lf 7449600047) (lf 14362869846) (lf 7449600047) (lf 7449600047)) (lf 1663051) (lf 136905372803273)) (node (node (lf 10404368998033204142098) (lf 3506557) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11437260579116744491030) (lf 62127843434569) (lf 61030076833839)) (node (node (lf 6644097059) (lf 1572999) (lf 6644097059) (lf 6644097059)) (lf 68723570810925) (lf 12765570287955625000986) (lf 210015244632126))) (node (node (node (lf 630801) (lf 3178801) (lf 630801) (lf 630801)) (node (lf 8560118009301034123428) (lf 125355600674856) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 918844288368394372) (lf 13208364209916567142438)) (node (node (lf 702645114753925252) (lf 3342687) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 11215841098488869093392) (lf 136352864600136) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 129206509461699) (lf 13355938164705535475754)) (node (node (lf 6241361941) (lf 10200743941) (lf 6241361941) (lf 6241361941)) (lf 66524279119913) (lf 6107619411) (lf 9372026984762365821102)) (node (node (lf 125905424130211) (lf 16643981319) (lf 125905424130211) (lf 125905424130211)) (lf 9298023808194401697948) (lf 16980353229) (lf 1974465))) (node (node (node (lf 647199) (lf 3359035) (lf 647199) (lf 647199)) (node (lf 1053937981860438178) (lf 128654940913716) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 118211393167559) (lf 62129454243913)) (node (node (lf 118209782161559) (lf 3391851) (lf 118209782161559) (lf 118209782161559)) (node (lf 3691405347) (lf 131955757547606) (lf 3691405347) (lf 3691405347)) (lf 13758980293) (lf 62129722662989)) (node (node (lf 4228112411) (lf 14362001413) (lf 4228112411) (lf 4228112411)) (lf 136902151184565) (lf 5839151175) (lf 16175177937)) (node (node (lf 30239724216359) (lf 1572881) (lf 30239724216359) (lf 30239724216359)) (lf 106115691405471) (lf 14967038159) (lf 3211529)))) (node (node (node (node (lf 873787397950718084) (lf 3227927) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8486285992611741450374) (lf 16912449553) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 12953559217) (lf 7181459523)) (node (node (lf 1450129) (lf 3162443) (lf 1450129) (lf 1450129)) (node (lf 15906349229) (lf 12482936890) (lf 15906349229) (lf 15906349229)) (lf 114912455614661) (lf 136905372803303)) (node (node (lf 828750302635278484) (lf 3408249) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 103366241058964) (lf 138553901154406) (lf 103366241058964) (lf 103366241058964)) (lf 100949364644900102929465414) (lf 8855504637150434525356)) (node (node (lf 12953329823) (lf 1187975) (lf 12953329823) (lf 12953329823)) (lf 11584834534455804051498) (lf 8120868889) (lf 1925307))) (node (node (node (lf 1368199) (lf 3227943) (lf 1368199) (lf 1368199)) (node (lf 89464347826474012186542088) (lf 131951596797976) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 1613893) (lf 129757943210180)) (node (node (lf 29138736029715) (lf 3178841) (lf 29138736029715) (lf 29138736029715)) (node (lf 12819243183) (lf 15705047146) (lf 12819243183) (lf 12819243183)) (lf 50033081278531) (lf 9150666052579048063144)) (node (node (lf 120407060603027) (lf 3408255) (lf 120407060603027) (lf 120407060603027)) (lf 104465954168982) (lf 14027448525) (lf 69826438291503)) (node (node (lf 11476983971) (lf 14362001415) (lf 11476983971) (lf 11476983971)) (lf 106115557187765) (lf 14967070875) (lf 2089199))) (node (node (node (lf 9887797121271134814212) (lf 3326257) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1400875) (lf 136350717116456) (lf 1400875) (lf 1400875)) (lf 1026932878649892996) (lf 131407143297191)) (node (node (lf 30238247673875) (lf 3375461) (lf 30238247673875) (lf 30238247673875)) (node (lf 132503030849705) (lf 14630469716) (lf 132503030849705) (lf 132503030849705)) (lf 1053962173398221003) (lf 15906726059)) (node (node (lf 10537361557) (lf 12080021509) (lf 10537361557) (lf 10537361557)) (lf 106115288719541) (lf 6107586579) (lf 62129856946257)) (node (node (lf 99517413531813) (lf 17046683655) (lf 99517413531813) (lf 99517413531813)) (lf 34638576148527) (lf 52232909938767) (lf 3195139))) (node (node (node (lf 1433745) (lf 3195197) (lf 1433745) (lf 1433745)) (node (lf 1417261) (lf 139650057355316) (lf 1417261) (lf 1417261)) (lf 127007486173379) (lf 57731273269289)) (node (node (lf 118209782210711) (lf 3285391) (lf 118209782210711) (lf 118209782210711)) (node (lf 92484965266054652776169490) (lf 125358956118106) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 15906513101) (lf 68726792429645)) (node (node (lf 6375858207) (lf 15301640197) (lf 6375858207) (lf 6375858207)) (lf 106115288604825) (lf 52232641470487) (lf 811091)) (node (node (lf 56628540137507) (lf 688145) (lf 56628540137507) (lf 56628540137507)) (lf 140200686117047) (lf 122610245099679) (lf 3244301))))) (node (node (node (node (node (lf 548883) (lf 3211535) (lf 548883) (lf 548883)) (node (lf 96218610196643) (lf 14630920282) (lf 96218610196643) (lf 96218610196643)) (lf 140200551833775) (lf 1827025)) (node (node (lf 1433759) (lf 3309887) (lf 1433759) (lf 1433759)) (node (lf 4094042157) (lf 117659958689846) (lf 4094042157) (lf 4094042157)) (lf 8486466154191170060422) (lf 66527500738601)) (node (node (lf 7896026205551422750854) (lf 3441009) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11363464596172608782372) (lf 138553095848026) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 1695823) (lf 132507057873069)) (node (node (lf 10671579287) (lf 15704563818) (lf 10671579287) (lf 10671579287)) (lf 9150449853405433594024) (lf 14899929238) (lf 8121032761))) (node (node (node (lf 565253) (lf 3244315) (lf 565253) (lf 565253)) (node (lf 31338833174565) (lf 98966247473176) (lf 31338833174565) (lf 31338833174565)) (lf 1597507) (lf 57731139264549)) (node (node (lf 3422724115) (lf 3457359) (lf 3422724115) (lf 3422724115)) (node (lf 4228259887) (lf 128655343566906) (lf 4228259887) (lf 4228259887)) (lf 128106595131529) (lf 128108608430249)) (node (node (lf 32437539397651) (lf 3187075) (lf 32437539397651) (lf 32437539397651)) (node (lf 34638441930791) (lf 139653681234026) (lf 34638441930791) (lf 34638441930791)) (lf 14966972619) (lf 69826572574827)) (node (node (lf 7084274890716363292816) (lf 12080021511) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 855787295844155546) (lf 52233044189267) (lf 208915598770268))) (node (node (node (lf 79791760605864921497911300) (lf 3522857) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 128104447402149) (lf 100066832859176) (lf 128104447402149) (lf 128104447402149)) (lf 55531042086981) (lf 1892455)) (node (node (lf 46732801155093) (lf 3440987) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819226791) (lf 13422461000) (lf 12819226791) (lf 12819226791)) (lf 113813212455107) (lf 1925227)) (node (node (lf 1286173) (lf 57349) (lf 1286173) (lf 1286173)) (lf 31339772813353) (lf 132505178579145) (lf 132507192058031)) (node (node (lf 29140078370853) (lf 15301927012) (lf 29140078370853) (lf 29140078370853)) (lf 103916399665309) (lf 68725718605853) (lf 2089153))) (node (node (node (lf 1679533) (lf 3473717) (lf 1679533) (lf 1679533)) (node (lf 10994736874783114616866) (lf 12886376500) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 56630687883331) (lf 1071984270166769830)) (node (node (lf 84022336846697872777953286) (lf 3359079) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 8855234388183685070992) (lf 16643981396) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 5436448837) (lf 62129722712141)) (node (node (lf 14832345237) (lf 12483338298) (lf 14832345237) (lf 14832345237)) (lf 106115288719513) (lf 46734814781461) (lf 13577312605488510992432)) (node (node (lf 8412490009117514285188) (lf 11275477032) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 69823216672815) (lf 69825364418639) (lf 3350935)))) (node (node (node (node (lf 1597573) (lf 3326223) (lf 1597573) (lf 1597573)) (node (lf 127005338443943) (lf 15436226662) (lf 127005338443943) (lf 127005338443943)) (lf 9371810785588751483038) (lf 6913040483)) (node (node (lf 1187857) (lf 3195205) (lf 1187857) (lf 1187857)) (node (lf 7315365933) (lf 128655075131446) (lf 7315365933) (lf 7315365933)) (lf 4899528773) (lf 62129453998121)) (node (node (lf 84626873552489231146975240) (lf 3359091) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 103916265447589) (lf 131956697071716) (lf 103916265447589) (lf 103916265447589)) (lf 7449747535) (lf 139104396091621)) (node (node (lf 14966579351) (lf 16644087928) (lf 14966579351) (lf 14966579351)) (lf 34638710399027) (lf 5839167561) (lf 2072811))) (node (node (node (lf 1613957) (lf 3211553) (lf 1613957) (lf 1613957)) (node (lf 31339370061861) (lf 109961363914776) (lf 31339370061861) (lf 31339370061861)) (lf 5033746499) (lf 13134568226422340206628)) (node (node (lf 5570256915) (lf 3342673) (lf 5570256915) (lf 5570256915)) (node (lf 7449468971) (lf 139650460008506) (lf 7449468971) (lf 7449468971)) (lf 1044945627757707400) (lf 136904835899593)) (node (node (lf 50031738740763) (lf 3416479) (lf 50031738740763) (lf 50031738740763)) (node (lf 11437260579666835947542) (lf 138555109113976) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 16040845519) (lf 69826572574799)) (node (node (lf 3422855203) (lf 12482723847) (lf 3422855203) (lf 3422855203)) (lf 68723570860085) (lf 51133398278171) (lf 2089087))) (node (node (node (lf 7379454313395251101828) (lf 3260715) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128104984289445) (lf 11274977320) (lf 128104984289445) (lf 128104984289445)) (lf 125907571876035) (lf 13208364209916567371846)) (node (node (lf 99516071190675) (lf 3211615) (lf 99516071190675) (lf 99516071190675)) (node (lf 1450033) (lf 126457259802696) (lf 1450033) (lf 1450033)) (lf 129206375243971) (lf 61030076801067)) (node (node (lf 6241361947) (lf 1187845) (lf 6241361947) (lf 6241361947)) (lf 66524279136297) (lf 6107603027) (lf 140203773452463)) (node (node (lf 88253503491431971867082756) (lf 15704580202) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 139100905971885) (lf 14832853197) (lf 2072769))) (node (node (node (lf 647185) (lf 3424567) (lf 647185) (lf 647185)) (node (lf 129205167055019) (lf 119858847760436) (lf 129205167055019) (lf 129205167055019)) (lf 113812943986883) (lf 66527500755045)) (node (node (lf 118207768879251) (lf 3539303) (lf 118207768879251) (lf 118207768879251)) (node (lf 3557187619) (lf 125358687682646) (lf 3557187619) (lf 3557187619)) (lf 7315497029) (lf 68726792478797)) (node (node (lf 4228128799) (lf 13422862408) (lf 4228128799) (lf 4228128799)) (lf 136901614297241) (lf 12544200348022960848916) (lf 13577312604388730732592)) (node (node (lf 1368103) (lf 12215001142) (lf 1368103) (lf 1368103)) (lf 11732696719070832476190) (lf 14967070927) (lf 3547567)))) (node (node (node (node (lf 1335443) (lf 3195157) (lf 1335443) (lf 1335443)) (node (lf 127005875298467) (lf 16107315312) (lf 127005875298467) (lf 127005875298467)) (lf 12953575609) (lf 7181492323)) (node (node (lf 663569) (lf 3227975) (lf 663569) (lf 663569)) (node (lf 11879686309) (lf 139650191573046) (lf 11879686309) (lf 11879686309)) (lf 44535120437257) (lf 136904835916005)) (node (node (lf 101715094462601) (lf 3539315) (lf 101715094462601) (lf 101715094462601)) (node (lf 103366442524836) (lf 128658296356966) (lf 103366442524836) (lf 103366442524836)) (lf 6375989319) (lf 139104127590573)) (node (node (lf 10805829789) (lf 17046741118) (lf 10805829789) (lf 10805829789)) (lf 33539064487963) (lf 8120885273) (lf 2089179))) (node (node (node (lf 581639) (lf 3309861) (lf 581639) (lf 581639)) (node (lf 89462576903014139050622984) (lf 125354526933016) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 13624713411) (lf 130307766132901)) (node (node (lf 10403111059) (lf 3359063) (lf 10403111059) (lf 10403111059)) (node (lf 91277957943850287122169894) (lf 14631305306) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 50033081294923) (lf 132506789159081)) (node (node (lf 10404369013426501156891) (lf 3539325) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 105015777091735) (lf 62127843418185) (lf 69826438324303)) (node (node (lf 6644129827) (lf 13422362631) (lf 6644129827) (lf 6644129827)) (lf 68723570810909) (lf 12765561280206010400794) (lf 210015244501054))) (node (node (node (lf 368669) (lf 3211569) (lf 368669) (lf 368669)) (node (lf 8560118005452542083208) (lf 126455112319016) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 8412634141899923931268) (lf 13208364209366475784230)) (node (node (lf 810733704834072708) (lf 3514795) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 11216124826914795126800) (lf 138551887888456) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 129207314768067) (lf 13355938164705535279146)) (node (node (lf 6241624093) (lf 10201636888) (lf 6241624093) (lf 6241624093)) (lf 66524279119897) (lf 5839151171) (lf 9372026984762097385646)) (node (node (lf 99517413499043) (lf 16644104312) (lf 99517413499043) (lf 99517413499043)) (lf 9298023808194401632412) (lf 16980353181) (lf 1144052860462170304))) (node (node (node (lf 647215) (lf 3391803) (lf 647215) (lf 647215)) (node (lf 1053944579064430763) (lf 131953475846196) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 127007486189767) (lf 62129454243881)) (node (node (lf 100615985488019) (lf 3441003) (lf 100615985488019) (lf 100615985488019)) (node (lf 3691405331) (lf 136353804124246) (lf 3691405331) (lf 3691405331)) (lf 14832738507) (lf 62129722662957)) (node (node (lf 6375596059) (lf 14362386518) (lf 6375596059) (lf 6375596059)) (lf 101716973658265) (lf 6376054855) (lf 16175145169)) (node (node (lf 56628003282983) (lf 1573009) (lf 56628003282983) (lf 56628003282983)) (lf 140200686117051) (lf 17114587351) (lf 3227913)))) (node (node (node (node (lf 1089541) (lf 3277079) (lf 1089541) (lf 1089541)) (node (lf 8486322021408760414342) (lf 16912621692) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 12953559201) (lf 7181459491)) (node (node (lf 1712273) (lf 3195211) (lf 1712273) (lf 1712273)) (node (lf 8707709976289488486564) (lf 117660227125306) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 128106595147973) (lf 132506789404873)) (node (node (lf 828746454143238280) (lf 3424633) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 846777897163456660) (lf 139653412798566) (lf 846777897163456660) (lf 846777897163456660)) (lf 14027448523) (lf 9298240007368015970476)) (node (node (lf 106113677893785) (lf 10200743943) (lf 106113677893785) (lf 106113677893785)) (lf 11584834534455804051482) (lf 8120770585) (lf 1794235))) (node (node (node (lf 1630343) (lf 3309863) (lf 1630343) (lf 1630343)) (node (lf 89464347826477860678582280) (lf 136349643374616) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 55530505150531) (lf 129757943210148)) (node (node (lf 29139004465171) (lf 3277145) (lf 29139004465171) (lf 29139004465171)) (node (lf 16040468655) (lf 16107700336) (lf 16040468655) (lf 16040468655)) (lf 58829979639883) (lf 8855486620552901755048)) (node (node (lf 102815008776339) (lf 3441023) (lf 102815008776339) (lf 102815008776339)) (lf 101167352037526) (lf 14027448521) (lf 110620845065368920025317422)) (node (node (lf 93469629776035) (lf 14362402902) (lf 93469629776035) (lf 93469629776035)) (lf 106115557187757) (lf 999920078253801626) (lf 17114587327))) (node (node (node (lf 1286289) (lf 3195187) (lf 1286289) (lf 1286289)) (node (lf 58827831877675) (lf 138549740404776) (lf 58827831877675) (lf 58827831877675)) (lf 1630279) (lf 130857454854342)) (node (node (lf 30238650343447) (lf 3391845) (lf 30238650343447) (lf 30238650343447)) (node (lf 106114751766697) (lf 15301640276) (lf 106114751766697) (lf 106114751766697)) (lf 1679437) (lf 1071986469458493610)) (node (node (lf 12684861595) (lf 12080685108) (lf 12684861595) (lf 12684861595)) (lf 101717107974313) (lf 6241820755) (lf 62129856946225)) (node (node (lf 125905692598437) (lf 17046757502) (lf 125905692598437) (lf 125905692598437)) (lf 34638576148511) (lf 69825364451415) (lf 3219847))) (node (node (node (lf 1695889) (lf 3277117) (lf 1695889) (lf 1695889)) (node (lf 3288703019) (lf 102266795671606) (lf 3288703019) (lf 3288703019)) (lf 127008023044291) (lf 66528037642341)) (node (node (lf 6715326495144419672198) (lf 3309935) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1482805) (lf 126458467762266) (lf 1482805) (lf 1482805)) (lf 14832738501) (lf 68726792429613)) (node (node (lf 86441664369572614550798358) (lf 15301910628) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 136902151184553) (lf 47834326425623) (lf 811059)) (node (node (lf 56628540203047) (lf 1187924) (lf 56628540203047) (lf 56628540203047)) (lf 140200686117039) (lf 140202699579599) (lf 3260685))))))
set_option maxRecDepth 524288 in
private def p2475526 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f3c4fb4c7f813e0264335867318fe12c2660c59913fd32fe23f8584997b02dc2c34cbb92821db465cc90b121132de0f0869b0c8532d63718cb38c2218ba404c80900f132c634a863c995f1b943d34b7796ee1b52656c91d168532ae5018ca98b2227fa653c6f30c5932961d487aa99470ebc3d54b49967e1bcc5a44ca198e2195262ac60f18a9327e5c4892a993b1dfc3284c9b926e2ee41834c998eca325e49c8c959276240a649cc270f55324661387b2991f2d243c44c8d81ea0dbc0904c8b8e4a322630b864e990f036c2c44c8585e215743c14c83887a12aa112c2250ecd3206370862c98ff11e45074b93972601e263ec4790d4612c263dc0c7061531e60fc8650978307e43c186511782244263bc32d18eb24fc639c92110dd31c649f8c6f924223aa636c0f518d70d9c0904c69817615ba633c0f50241319639387b298c72dc43174c61842e19a262fc2170cc93176399864e968f2d1c4704c5b88ca194a62cc7330ca1315e37487a898ab07e432946eb8c221bac223862c98a702ec18d4c518c221b8c33f862c8fbb24a43ee4b6796ce01e2627c6d90daa13942614c4d818a0c22625c1ef0ca11fe63fc805c96932d2448f4c498d0a311e222862c8fb71f1c4fb47d98fb61f62622c0c7061123fe03c873f101a234c47f4b6f8d3e2dbc32f489d924e22721eac43709ea116a1e9c3d500c60f4a3f8c7ab12561fc449c8b5298870d941088258988313f427d863c987f1d1c10a8660987b0d9419d47ed89021fb261cc4ff08a930b627f845a8d131a246168a4d0d062b32616c68f0d022952344cb0f15a61a2452d4bc386fa2e5e0d2812096f711dc32f4b6f8e8e2dea3f7c8690fde1e224a4c20704ad2116104833e8fd31fa45f980db129e25244b885910b3225d44b6884512b20d3c1aa896112ba25a45de83fb07f202344aac5f5116711d42c5484597e625c42cc896d0fd20d145f1895501b6012409081a512d11fb63a2865e8fd32fcc6188bf3116625745f1895501b625c42cc896d16de30dc0248959185a2fcc06d8025004600843c4891d12461fa43f68863108a0c2c11e82eb03de0cfc4b04b6f9166257461c8b9717e630f45b78788972f25645f9878501b619ec3468b971302262423c87d50b162f0c1c34c3d97c62554012802310c60c2c175896106ce25a261ccbe312aa0df44b44c3583de19a2459cbf3186230d45f980db187225644b8859912da2f9c4bc88b3187726443e7896898732fcc5f1895501b625c42cc896d009230de09086090b0d30d65f1895506e625a2619c1ef0cc130c64ba8c2f8b2225c2459c54f17e6036c01380230b8615bc45987e9123a1e24616c67b130230ae23c858898531e9c613cbab125522e649088b8916f24ec45b4c2597122372611c981174225f2610c07907d6307e40588fd110921f6494887c983b11943274c1b83c21ab4381863e8a1f14342874bc38bea2f0a3f7c7ef1249306616d8424982f0ef418b480f91aa1f9e03c87e7101d30561d7839e9827301c3d94c11886a1212607c73b0f653036175830a98170d8c3c64c098e2201a25f1cbef17c62632423c7ef108d2f0e4a7894904322f0a421c9211085301e5d588dc97872f0c0464ba1804e00945d04c0587fa2ef2601cb4710c930065a388b497ff1ca45fec60f0c9d2fee307865297f3183c394866d0ca12fde1f8833c97eb08443304bf397de26325f8cbe510812fbe3e9896897db11e432f4beb858e0232287c50f0f652fa6497886297cf17b42c34be5925e237a5d7cb430e522eba32bc7330cad1fae3f5891e9047249c4114bb18d722ec25f1c59d12e12f863db851b0f692f7e03c8135100e2096494882497bb1bcc3368b8697b71cbc3d94bd983c21acc31f4bd792462db43284bd586c60cf25e9c7ed10892f4638b8068979f06ec13a4bcd8bb61eca5e5c7ab179324745e3c92f12592f1620a8316978717e42c34bc18fd223a25dfc5db0b0d2ef61ae833c973f2e7c4224bbb8e4619825dcc7ef10d12ede48e892f10c60c2a5dac35f067d2ece49788b297630de43c64baf8f6a2eb648d8bab927624e25d4c44f00392e9e379897c974b2e2448d4ba3923e24844834ba18c1e18c25cfc90b124520f648c883c972f19ec5cb8980973b0e7443ac7f110e92e6e1768b99804a008c1854b978cd61a444b68b9588f219925c9c809112f246444b4b918c2e1e0a5c7cb6f10c52e361b1833e909f23f44274b8b85da0ebc1834b899276239a5c3c60f0c5d2e1637c86fb00b92e0e15182649703190c31f85010e2601a25bfc6430c7e140422a4b758a5a2dd25bec6110dc61b525bdc74501192de630886e90da52dde49588f3927623ca5bac2cb01192dce30886d896e3237c5b7c92f12392db648588ec96d702ec18548e38fda238a5b4c1f906591f7e3ef80c30fba00225b3c80716cb01745b1c7df0ff52d8639286508fb31f640044b5f801201743ec89270ff12d761968b5b92362d6649d886a96af19fc3174b55900a249c4544b5387c21ed25a8c4790b092d3e0fe81ff169b002403c87dd1252201a5a5c80700f12d263d38b478fd624c25a2c0f50b112d0e3398788968308443324b3f8cfe1e2259eca730ce629da59dcae10ce62b9259cca830b2a2a1a59bca810696299a59acb3516222c6c3368b28966b2cd45858673161d2cd6337867f1631) (ReplayFast.packedGroup 6 0x2dbc51883510f12248c48589090f262b9416786a708f22ba437987670ede1c8c2998667049212c25b7c9bb13fe012407984b1011a14842c248df95be2b6c3ba8ae10d4e11e46888a85137627fc46f8a3116de1e3457383510f9e1e2448e892f125a347457486f30f52162c1d4860908492dbe4ff89bb15b61dd457088df1462344454286a708f2345c57383510f261e24574891d125e24b469f8ae516de342c21287410752315c5714b6f83062dba69fcae90de61ea41d484250c12161268bc6a70f19237e353847900920964258820f0b121614079852101191dd656d87751a2e237a403c34b0f12248c48588ed0e5234f448f8921127e242448e892f10c60bac3da83e907ce201a69ec1fd0c361942694c6e10c812d5657589fd13721ecc3da850f0a7205f41f38b549a2f1acc69b8a6b1a222a143c68ae706961e2448f8921127e1f1c68e8aeb0e52307e5df87b2972f1cac3968079183e0fba46fcb9715b634a45738d170f8e2bac46f8d1c9a771ccc3d94b5596aa01e246fcd11150a28c41a887891246242c4768909123a24bc46f8adf0c1e1ca467f81ef1a7a0b3c69d87669a7b2b7c12a81c10c5e34ee3798d2e9a2f2b9c6888a8514620d443c48923121623b456f86b715ca1f1c575872917fe117c5758ae71462344454283510f12247c490893f1a2d34a635c878c972f1dd45cb4c8589fa12aa42cc7290c1e122c111891d124634a4497890b0dea1bdc46f890911da33fc5ff81ef03fe117c12981c10c6210f421484490956224429989190eda216416a4775990a1dd2403c7290ece1db437d850f00f2201c4948b858ff620cc5c281d1018a0c2a642c6b30f1a2b9c3e38aeb1a222a1469b8a6b05d6036c69d8a3106921e2448e8923123e246c497890b124224ec48888ed127e21ac197833107d2347454282eb13fa25c44dc87290f3e1e7456e8ae30c2e193c5c88c65190a145c2188b4e9a7734dc53586b31a7301245b5c78d15ce0d2c3c482eb123a246c497893b10c621ac19881ef04b2095c21181c116d6048a69ac3a9083a34d269bc1e1182d34ce16781ef04b11dd656f87d30f8e2b6c3ba8d331a3934d618381c104a934ce5738aeb1a222a1451883510f12247c490893f1246242c4768d318e522ffc22f8d178f66239e2ed85848eeb2b7c3e38aeb1a22183c3238adb137625cc02480ef1a2e2b9417186b704b609640e081ef03720074110847105820b2425784b1087a0f543ba86310dbe2374571893b0e66239c3284d2f8f9e2ba268bcadf0f8e345c3c98ae89a5b11c42c24d2b833e048a68bcaeb15b626ec4ff89730de6345a694c60f123a248c497890b11be2424476862f0ece19440e08d27859e07bc1294d19869629aa68bc7290c1e03cc02480ef1a321ecc2ed858508be11d42388bff011a00741038d169a331ca4307893f1282248448588e111d624243168bff0eca10f422f8d189a4b1ca4307893f1282248448588e111d624243168bff0eca139c2148448972f01245cb4d2395ce2b6c2cb8a311a4301245e14d1f8b2e28c268ec7d515c92ea60ea8ba89a37183c3948ae715b616542cb87cf158e28c457480490de6345c5ff845f0aee1ecc49f89411242242c47089090c5a1d9421e8d198a6612aa68bc8e911ce24bc49d88df120618bc3b381c1059e094a688cd111a2b1f4c5734c95992a239a688c365067608241068bf7137627fc4b98d1115b616542cb8ac7146203b40248ced034a0074091808d08de14fc258824b084a344e1de83c101ad34464dd89ff12e603f407d808d003a11ec2fa85849a1f135421d4d0d8aaa2b72685c9ff12e610943e683a907820efc57487a900d21b842a3877a9a131d9c683c7a91a0b2f1c4824d0388a618f2604c345069629ac1de84248e371b843b747138e26302238cc71900ce1c6a449c9271125340631786330c26112267fc60f0e52194267ec211067533ee17983e1073d33e65a98a8099ef085c1a1440d88ee1992205c40d010e102a67ac3e90bd21eda64ccc9916a5254e3bf89530f6933ce1d3879d058a09d22ebcb8f060d17562ea85d700d133c63378789174a194a677c31b062e059406a4ced87f603c419e4ceb8f2e1e7c5574ce996121e645504b7f96fe00bc3214ce792221e0a672c1d50c7d2fae01e8bea99c70bb41758a7e99c306342c64cdf8c1e184458b4805924e201266ec43709b5336e3278c250c593366654805e903f01e4073880b11fa207a66bc2ed060d335637487a699a719b431648b5924222d2668c92111c12086490882092a7254c4a0405f80be331650d87d313ed33063798bff193e1e9a44dc9211135017e02f8a0293cf185c3998c78933b1f5450b405f80be285c3ea89f690e3222c438495396da193a3edc60f0de6311a02fc60500be161c07a899c80bf181402f8a0f0b0a11e466089fa80bf33546698a1f19a2017c30285c10b0a254c3ed8a22933b278c2ce89fe92a727bc4a9891d125e24b4657879b1425254e394845f013a02644a9899d0f120d141a78351069627fc4f389e313d6166407789fb08e200740e9825304b607bc3598655141623a4379892f19893356302858699a7174402f4cd18d1631fc4fd4ccf83960c2a5d6cbad0f65333663887b280c3082c330405f80be018466185d899972f243c44cc987b60cea663c6970cc1331649687a69987)) (q (ReplayFast.packedGroup 6 0x2b6c2fa860c8ff7040c1fb8b848f7b1bcc33f822313fa25c424584770d4e2dbc3da893f127a2504490892f12162384437892d12121e9c3de84e90ec91ef637987a70f52055c3b3828700ba1ffc3fd87fd11fa24a448c887f10ae22441dc8d131a020bac18188de8b4f040c20b83f1150a0fdc57587d315ce1ef456f8d3711da29ac17587d515c22b9459d87290f12247448f892f124224b4488893f0b4d1ef63ea87bc90d3012425847bd95c2183c3e98ae70cde040c20b83f1150a0fdc57583db15ca1ca43de8ac70f9e2ba437987b511d624fc44787648f7b2b843e9848b1a5e040c1fb8aeb15ca1ca43078ae70cde105c1f88a85137627fc1f983f5011a141c1ed89fd12e21bcc3da88eb0eca349449f893d11222484497891911c224b4456862d0f4e13b429c42438d621e32081c243158e040c3de8d0b15cd1ef6081837f078719ac3c64249921623e2121c249078227fc4b983bf00d2040c67f82431a360ea420d841d07862ba43e98d11150a2b9c20f8c090f7a2b7c22983bd14d60bac33587c70a8a2bac68a888b10d234d432e84a89a2b24dc4a287ab0f6617045d4c5db0c191ef6573867f1a3909263ea87d315ce346c12181030cd634444dd89ff12e62b9433f8adf0f3a1ef43c98d151a460b6c16f87550a7e11dc206820b049233cc2568453175134561be8d390eaa022423b852f0b0a345269cc37d010e0b245ca8d149a471f4c6888d1b084a18240ce81a516a234564dd81051a45326e02481228487040c64d82e315ca090c563868b1a29090e69c8c9b05c62b9416f81030cd61f4c573867f15be1e743c986610486190c31f84530e3d34e664d82e302062cec68a4c9b82061f4c5738c9b158e342e3458d1c91db0d141a588ec9937344454287d315ce040c33589ff12e6342c1d483bd07860f0420f83bf14d62ba4604806905d61f54572867f0f3a2b7c57184530dca190c3d481c11935219649088649a17346c3e98ae7020619ac69c837d1a1628c25d4c0690e3e04ec31e8ba90c7d34e668d81030cd626ec4ff84250cc2197c1078477033a0232698c5df15b9346e3e98ae702061f5459d48f5925e23d2685c65f08f2165c56d4cff99fe3472683c47909511906229864099ff1e645c2cb8515d51c1e2aa8ada8e0b1c143838068900b201403c4c8988ca3222081c1031a39332e1db87aa92730ad4159832c82071f4c5738103158e24e41be8d06818b03141db830892731f4c5738103158e24e468b4b6b82aa0c2249ccb6b1a5d23ae4838903124224ec475891f12721e243da834b064e29ac67f8d3715bd2dae66586e516d5332e68587c715d61f4c68d8ae71a222a140818ac7137627fc66582cf05b61d9c4838903124224ec475891f12721e243da87b306960d4419385db14d628c469b8adf19fe2b842c28587090203cc0464d1b937627fc4b987230e522b8432f8661090211fc107820b011a00742fc819d027e03e40c94d0b9a1634ba400c05d11a6200268bc59515b5344e3d48767050e0b52685c7d30f8e2bac5738d11150a040c5638b850f3a2b8c3728ccb059e093c3b38c17120e29ac490834b123e1e22665c79d15c61b945428d0b0752107c3d48c091995342e21281a51a0f167c5184b9182ce18325c2c72716d71e745714b558dca1ea2476cd3714d5223e49088e111d618b42468bfe90c7341c3b2480798ca309c65745a78f3e1e743c987b315ba2b8c5748caf0b4e2e423eec7dd0011040e081837f15ce0df4518859702060dfc573837d14623444542837114d60d144478adf0d662b6c5b582eb0446342c57087c71a3a122c3e78aeb15ce1e24491890b11da34f448f8921127e242448e892f10c624b417589fd12e226e457488070f6a0a9c5aa86fb170a0b54494885696ab2ba43b28b550f4d342e35984790cca07bc6854b858df62e125b5c7c715d62dac68e488f82060dfc573837d1462165c4474b6385aa01745b18856911f223c68e4c9792322242447cadb111e040c1a2837f15ce34445428789123e248449f89231216242424587c715d62dac3e78ae715d21bcc3b28b4916ab13a45aa4b6b8e461ca45f68ae091bf0a9c152832c911f040c1bf8ae706fa28c42cb86b70d4e2b84081834506fe2b9c3c4891f124224fc491890b11da2b6c57287c71a622baa435c929111d216605a815d01ad046602481188eeb325c3b3427580920482081c1030eea15c43e98d228207344454288591a6e29ac35980db0eea15c44dd886b05b60b7c20e82751a72040a435cd11150a216469b8a6b05d61acc06d87750ae226ec3c68ae706961e2448e891b125e24ec431886b066207bc12c8d35009210940c1810490b3237c16d82df083a26ec3ba85711a2209d408381871a2629ac081804915be216406d8b6b1509344e1d3879d179e305a13ac017016e0e9c3ce827491bf2b7c42c878d15ce1dd44b98d1f0092069409184250166344a42cc7750d4e1ae435b8ae115ca216412588df0ae2346a42cc85911bf1f1c57548598d722b9c3ba8d1f0d722b9c35b8ae50d4e2b846888a8513fa25c402481a5181221643c447759a222a1456d877515c211e435388df1a6e1e343328a6b15ce07bc175834b1a171e2448d893b10d6321c1984b6f8e46197a46fcadb0eea2b8423c858911be0b6c1718adf15b61dd457086a708f234445428d1715ce) (q (ReplayFast.packedGroup 6 0x2afa6b4cb0f0e4e2c326b3cabd0e4e2afa6b2c61115e5358e0f78b6e84631d94118876a9ac3154430e88149abf153440a4d5d85da0eb406483089ab70054008803c9ab31b5427286d89aaf209442582670742355605281349aa71c0c6a74d518e1a19126a7c6950c7d1fbe0e586870fde335a6a6c1cb0c652f7e1578bde9a8b35141cf4d4b8c32186c5a64d498e82197a6a3c72716a5351641689449a870b3c3b64d4186aa342e1768d0a8acf0c2c3be85670c6134fe3948b529a7315442a987d89a6f2ae434b8aba9a6b03d408e455d8aba1f82697c51516cd349650689c916cd348e07a85869a3b156c43d4d1b83ee07cc5a64d17975a1e2268ac6430c7a0a6c0f24d1386ce344607a833c9a170eac0e3830699ff090411f81ab040933c62ae855b025e2d32676c89d0ff133ae63a8c1099d30f841974ce790f624f43d94cdd8a5a120a5c9c6970cbd281e1f283e316cd14660988b5e88db00dc1f187b30a322e4c236408d940e005400880130119336e176887a903f0f8c40f481d903a2022660c9b518b321ec49e4c558c2618545a64c3994960d545334c2d985a0d3c1aa8a62985b29141a58a4698230bcc19645218a4214ac2584c099812291c1ac8a2898130d441a78a2497ff2a3c3748a8a972f0b1416481be970b08543344b838d3e197a5bac03f007616225b7c61718b1277e4eb8a9893b70f8454049d7936a2a024e3c9c713a72c9c3748b14939f26d45488c65151d272e39286d2938f2c9c4dd8b149387337c4dfc6e90c5926ee308862c934b269459086e9161d26d61f087b693632c545308b1f18aa2a5a4d6c6830d1a2c424d4c099009d269637286f3161926864c78a1b00d1264e52e8aab14f225dc5884987951624a4531497b81f60cf24bbc3af0de624a460187a892b701940a1493b807e00f4334457f8afe0cc248cc1bb123124be34687889253072c5c5492786360c6414c81e692431a8c3c649198526079248bc1c9170d24563368bfe803b262c00e491392ee2452487c9731225242e4b5890e91fb258c48548db932623f246cc98f11b5235e4cb88d891a7261c46b48c992be234a462c9571191230e4c188c4918325fc46148a792b62302444c967114d02364bd8888807300a401c404f8052013a025c02900950136014804c8043024401040438122010a023c091008d00860188020808700c402140478062011a00ac0150119004e009808c80230044046401d93a6007248ac9bf0039244e4dd801c921f26d400e490b935a007247ec9db0039236e4eb801c91b3277c00e48d7939e0072469c9a9003923264d0801c918b272c00e48c3938e0072460c9a50039229e4d8801c9113270c00e408381060072040c081003900fe01f801c807b00f400e403980720072042c085003900ee01d801c80bb222402e40099112002242ec88910b901e646980788fc7234c3f148a391a6230244fc8d311451ffe47e87fe8fcb23f43f247e192321f8241ac9191069207648c881c8fef24643fb46219252188217ec92905f9222e494889e909724a44254833925220ca40bc929102d2036493880c9103249c4404849924e212241cc92710712056490881490f724bc6734877925e231242fc92f10ed204e49d8812900724ec40148539276230a058c88b016120b6445887a82b3235c0ac480b91ae202a415c8d711911476485851c856f242c15b4783922e1e0a40ac9130f05204e4878782902324543c1462191b61882406c8d90c411476453851c85fb217c17e42b790a60ada0bfc82d02fd0566415815881632054058480b902602c2401c811016101e640680788fff202c03c405d900601723fec7fd00b91f963ff805c80131f9400447e38fc600223f0c7e100112d3e3368cc0925b1ca45cb491f8c1e336a488c035169d1f6e33a87da8caf183c67845398c2e195a206c69908190b661b38cec81d300cc07442d7812a0b5a0cac09505b1024e04981948197008c06542d5812a0b520e7c025039d074601281d081cf00cc0734203806a080a100c0350401081601a820488d700dc235446d806e11b2225c027089511260138448808b025c29c402180420112021c0210085011e010804692131abc3c648f986e234da476c03f182123ae0178c388a9700bc6164489807e1222241c03f0905121e01f8486890b00fc2424459805e1162027c039009d0b9e04f854a81ab00ac06a40d78056035a04ec09d05cd0b9604e82e485d3027417441a78136069a025c0390095013601c804c84ff09fc5c148e1807e2dd207fc03b01fd040601d8100820b00ec082421b807a086a083c03b020d1156017845481b300ac06c41ed805a07b210fc03d043d088601e8220843b00f410e445b805e116a22bc02f08ad1176017845c83d700b40f541e7805a079a0f4c02d03d1079601681e490b300ac42c48ad89ea3372447cceb19d10f5601783d48f7b14ec25545a7890219a21fbc48d0ec9040e3ea8103082e1f4c57385a707ee2bac4dd89ff07e60fd404683f1150a0f6c3de869b1a6e23b453582eb11c222b444748e196de22b623b84811123345c563488f8cca21be0f787fb865a31d43da47bd95ca040c3e98ae70b4e10641f88a8507ee2bac4dd89ff07e60fd404683db071a2b7c33f87cf15d21bcc3de8ac70ff61ed449e8941125e242c49689090f4e1d942ca85c10a66) (ReplayFast.packedGroup 6 0x8a649f8c730fd6304411487889a6b0d9c69a4e2d8fa638b2718c49f086a115a717cb4b18aa32ea715c58f15ad32d63418cb4901f203c2f542b3856638ac716c7c9158538ae3e982b2996b072c65a42b38566292c15987cf14bd38a645480449c4f17e42fa8d5a9c4b3144711cc0718c938861c887b49c3f238c4084e1d806200d44e281cb0479386e04b80950ed938661f18e178e621ed25e8c71517a138566b981cb14111b461d186d10b7131b60d28c6c9017153c17680c30262202a702c7f30041366630b887a875b0bb41d68d989b7f111c37a8d4c989b1b8c31642b3989a0acc5608da79562333e2cc8ab298cf348c54042b393520bb43e789d9143a2cbc5958e0515ae0d5448e891b17d2217c5ac8bab1a16319c2cf8a41034a333c57c8c6d152a0f841978c1116a607c45f0817b05661c9c03c881d10a202ac6df4ccf8b2a2b5a633ce0512362eac56b8b2f135226d454a859f148206941b38ccf18ce2be2667cad70b2a2cba626cc4d199e369c706c3551581369e55f8e0d1c2a176c70b8e1b0e461ca470c891b16b228b455d8ab508f219a42c581ef01ea369a70dc7b5127e1fac70cc92f1581385e7078ac09c2b176c4ed8ac1145a384e7078e119a462ad2707c59115653836560859d1565382e2c88ae4999f176c3e78b2f165638141aa891d12362fa45ac8bab1c161ed43918729163a333c5208e0915f211e4334858b03de03d46088a94999f0d54176859715f2371c5748b13018e333a705c5db07c22a547038a411c12348c57c4e098b222ba2703c59d15d1313662687b7127e1fac70287cf15820d547034c4d989a24fc3f58e050f9e2b0461c8e07925e2afa702cb2f16560d544974c4d989a2b0c55f8c650f1e2af2626c7b30e460f8c1f083e507b6122c17687cf13b228745978b2b152a0d5434687290e5e1e2458e8c551012247449187f7107a2fa45e98c4d148200840d2836719fe0b3c21283a90fde0c2458980bb0d320474330865f01da085c23988da989b2fa45f2868d06aa264450e89d905da31347028b130b2e371c57c4e0583961bd4185862f017a361265dc73105a232ea701c3b11c031bec3d4422597f21bcc1128b869bff0f8c1f287e7140e24041d8873f0de21ea265dccbb0f6937f60fc8c109bf7186c0f986509bf310dc27a84569bef21ac5b281c91a0137d63078b1e9be70a9c11f4da5836e36926f8c3e507c6201445485c90b96281c6f286fb05a61a3c022876a9b3f072c6cf8d849bdf17242e58a070ad60eaa6d7c80110a20ebc1768dae9bdb0ebc4308bb9175624dc3d98ca30f521cbc2e485cb0df6281a6e0cb4b0e4e37026d0c2ed125621d41ce82af073e24c44328de300f21ffc5a58851105236842a98d81026a070c6cc4deb8c7e19143578454988b0d4c6224c0398060c226f0c72f0e762a4451e8ad315ea35e458c4daf971636bc6f04de9800a02941d582669bcf08bc3b64de585a61bec3b34de380460094186446d8f6e0f944da846d103e16020a8c73104ce2144400879b1421052602b82ed02a205241868de18742070c1334ddf8d2e1e326eec6a317d9376e07b833c9bb322542354da798222a02626c353189a342c5b243ab85da0eac6d34dd78e0618f26eacbc919451c3e34a870f0c7d374e5b287f916961f6439784bd0a393746591861116211b9e29b86e70ec9373e2da84e30b71373626285b89b9708643344dc984260cea5adc67b03f21e245ad8c109b8b0bb46e24dc78d322fb25efc2ed06120e7c1ce80c302ee2f7a6e2c3ad16d5370e5a58dc19096099a6dfc2670745313617683ad189936f64918b6d0ca936ee6918a3e99d30ec43d48285073931561f283e31695245e37f891693d70bcc6744515926224ac42985b50b6604c41cd851518aa2052464c9eb0022005400988c89b7312e42d94db7923a246c42f8bab073e16ac3db40a990be02a26daca3715162bbc5668d79161536ce570872915c936c60b980ab026936be0ba8da28153029405483a110f60ab46d24b9d85da0ebc65187a909e22e746d6814f02aa0e7c184886510f136b62e687e5119536ae00988d8973b0bb45ce4da9968e1ea2367c7ff0d9e206400280ca9b4f071c1864da58d9a099a367c7ff169620646ab80cb0152029440a86cf0741368e1768d0b06121f9405288290269368617689311256219440a8875073e0e740db86cf04ce015c0e381351b3f030c1864d9785da0ebc6ce8be1127e24f44328bc710be35746858ca3073e17246cb88230ff1367617683af0ffe20144148d9d19461ea42e485cb0ff22e766858285173a21826cec2ed126224ac43288751b2e0e7a6cdc6cf04cd3666064830c9b2f0bb46ae83091b2b030c09a4d9396da20426c8c35505da0ebc48e891b178e2fa442f8ca30f52350466b8d5d061213c40e180c30aca1fe43fe87e11026208c424861d026a363e13383a09b1b348c57b4d8b94ee1ca45394d8994ea1c9c53b4d878d3e2fb26c2c6150c261f726c1c81d02f60cba6c0c5510aa61f726bfc43d0c8533ae0fc8ceb0f6935f60de8272903f0f9440f4bbf90da24f419787b701b62efa6bdc54d15f535e607a8c2a9aef35d410b858d0bf6356a6bac2170902356a6b9c091012a09026b8c32f15250aa615482b3047120761978939103a03a26b7c4450c6535b63948aba9ad72ae469b86a90e52)))) (q (q (ReplayFast.packedGroup 6 0x17942d589311256219443a8bab1716342c1ce8e190f6a070c6e045ab8bca178c1d782ed1946380c2d585c50b8e0e7c5b2882d1696251470c47df8452054450c89d5131a1f7c49586cb15cd1f7e1148151143227544c683af05da328c3d48b9d0df2172c365886115820c2462280bb147e06943ef81770bd205ec1cf8af710f234d46398d708fbf0ebc1768d971b46351470c46cb875e0bb443a8bab073e38645f081771b390eae11481510bb60f8454983ab06a628fc36589311a46219457b85df045205441a98a3f0d9624ac43a8933197224c456081a507c22a4c3d88a1913aa26342ed83af05da348c57b85e7126e2b9c2a688130fbe08d437c86fb1343281c1d682331bcd1f7e2a689d51432315458288b507c60f944c682ed0a6618342e985cf134209f44c984e712ee15bc6b0861f0fbd264e1f183e5100a22a42c7804492ef2094176805909ce15bc0618d57026a06dc1d042358eca08d43b54937943227544c68df115cd232e37987648d97328c70183e1152628644ea898d0bb62b9c6f785e71b190eae1148151143227544c683af07562ee449b8ca30f52380c37284b9160a178c6ea44b98f362c8a1d5c15115820f8454983af05da2e2c18481c301760eac49586cb0bbe2bdc5738c4509711b2e43a82ed061202ec6858ac107c22a4c1f183e5143227544c68ae7188a35740618a3f034a34d457b85e70a9a31544098d570c3a1f721d5cd0b07c22a4c50c89d5131a176c1d782ed19461ea46e286f90fca281c46585e30bce173457b8c451b7505461d782ed06aa1a34497891d1246246c5e38be910be32e45d58ca30f52380c6f183071c32371437c86e503860eac1ce839f0f6a36dc0bb8da302a228121d5cdc505da0ebc6f187b11c361fe46d788490b56363a157c39d0d961ed2114cb2906aa28544c489d1075e0bb41d5822910c22ee443a8bab126e0e741cf87b519460abc0bb85ab1b2e2e72114cb2907560d541d78a1513a20bb418480bb15ca311451e859115ea08a4548846d157d08a61aa83af05da0c1c11483af0b220d541768309018631143da8be112ee328c4988c731b0525de1aa881f85da0ebc3aec56b06110eae1aa85db07562ee449287890d2219ec5698b191c162d4457a43ab957e0f845488355075e0bb418480bb15ca311451e81a51a6a164457a404f8566013c7068abf1c722b044fa892f12362eac3db83ab0f6512e651f846d834a34d2027c2b3075e0bb46f0804f08da1edc49f893d108621943f58bc710be328c3d48e03073a0e7c37086f90dca12e41aa8353068e2bdc51f8a9301ea2f9c310c977160912e60a782ed075e378c1c68b8b061224bc0e081c31432264c5b287f90fca22ac42488190c7e099c335807300ee0b4465d82ab1b46011411f85c3008237fa236c3db07c211b41a2835506a62bdc5498d11147d11b61f183af05da38e45cc8d0b08da24fc49e87eb178e217c4978ca30f5228646e286f90dca25dc6d7446d9c720f8c1f083e50f663194394846d0eba38d2236c7290e460bb41d7830907c20e341d5899315ee2a4c58d8dc7135231b451f80c715cd0eae39787291a160bb45cc83e307c20ebc346892f123a248c5e38bd319461ea46e286f90ebe1ff450380e7907a00c467f404f856637841d782ed09720d541a98347131a275450c8a3f034a013c3db893f127a2f1c42f8ca30f52380c1ce839f0df21b940a78b650ff22c8c40d8e37117215540978131102a039c0db858108661f62027c4b906aa28644ea898d009e37b4573404f87c612e41aa8353147e28644ea8a1b131a0d1c1a283af05da2b9c2a6804f127e24f44a088b9178e217c65c8ca30f52380c21685cb0b921b9439787e5100220a4428856b0b860c341768233038608bc133876d0742142c6d88580809f153417687b318ca1ca439783ab0176030c091881f009e122c2168931117220542c0843308d910b66518e031bdd0eae62a83af05da0eac18681c3039637bc6518931116a20542b7842d0c4137be2e585c9140d37562e285c7140d12e61d782ed1c720c2425c87b7127e24f43f58bc7125e328c2b58ae6897338fc6f785550eba12e449f893d0fd62f1c4978ca312ef170c573475d943227f449785c31ba912e63d9872f1716070c68582ed075e0c245cc897718aa1d744978ae71aba030c2e18a070fba328c25c8dd39256214c2d9475d8f661cbc62a884b0e5231941f183e505da0ebc1848b99123a248c5e3887b19461ea431084331b8a17143ae80a91ba537be1f18d0b05da2e641d78def127e24f43f58bc710be24bc65187a914322b9c2e585c90dca36ba6f7c3e307c20f9471f87b318ca37bc3948e349c7f275471dc591137138d65c581c31a16286471a892f040a247471d883a9bdf1ecc3978c6507c60f945c581c31a160bb41d783091732315471d891d125e2b9c6ae8def1aae328c71ec82d126d38ee17683af06122f1c42f8ca31b8a355a71cc3af10c22ee45d58937124a1edc3d98c6519461ea4701892f0e5e2c8c37c898d13aa286450385c71c6f1e6c5824e358122025450c8e338d1a24bc5cf823e9bff04c409580ca9bc32ca44e88989142a0d547058af515ca38cc4308bb9175624dc49287b7136a1ecc65187890b961724348867b0b3a37846ff4e3386aa0ebc1768b8b0612311405d8a3d034a34d454883e1136a) (ReplayFast.packedGroup 6 0x31b42ca8a508083292c1f08a47134625644f283af05da293c6f683090176031c51281a51a6a164452840038566013c020815102922fbc0738003068a01c41d782ed021a072c34186f30f5224c466888650c6615b4186410d80060d141a9834700e21e141d782ed0452043449889331256210c65c887517560e741cf8e190f6a2f840bb87270e5236845a588051012177c2a7884b117a20f440a81b704ce08140e386fb05a61684347823b09321dba086c003068e08a41a2835300e2176c1d782ed19461ea470185ab0b92172c37287e500ba2d943fc8829115e04342f485e70a9a2d2c39882d11c3224fc49e894118de205442f8cb9073a0e7c0a582ab026a001c40686770eda19542328044821b04343e98c67156901c65f780e704520ebc1768159127a38643da8be100e2072c34186f30f5224c44958cd110ca21d4317830d073a0e7c0db861302ee02945a64159875e0bb45e3885f19461ea470185ab073e1be40a78dac80e31f4c6b5878c8007039c0ac8bef075e0bb403881c302b22fbc00188610461000e65185cb1c0617244008851075e1ea437285c305da21d45d586cb073a386400182668463056440f8ca280e301d403880770bc6365a0accbef01ce0ebc17681590462070e498892b10ca21d45d58b8b1a160e741cf8e190f6a070c0bb872704ce2144114807884632e744dc85aa82b3178c5f08c2717390526020815101520bb41d783c3126221946f1892b175621d44998cb9126a08c41f187850452039c11a86f90df61b9415784330bc63154503884b01920524095815888671e1411883c3126224cc65c892b10ea2eac11480e7046a1bec37c82ed075e21946f183530f62176c25e85e70866268225ec10d0fa638444ed42af8b860aba11ac2ed075e21946f183530f620f8c1f282350a1e315440288a9117a10cc2ef84bd008a1a3c6848de5045e0eb45b244bd8a6e1682219c3e507c61f9c46a880905da0ebc4328de30f6237c462a88b50bd6153440a899309ce10cc2b78d610c3e030c3f0443380b625da118c7b107c61e141d782ed17de08a407383c3126224cc4958865197221d45d58c451aba2e2c1848d0b0386030c21982310df21b9450385e31b5d10ce1f183e50a1e31544028a070fba22f429b8d610b42177c6ab43c3875e328c3d485c30dca0abe3e98abd0f362ada119c7d3156d04363e98a2c817f21e449f82ae81531f4c5594041875e0bb40a880a90f6e24fc49e894110ca31bc5e3885f1972378c65187a91c060e741cf86e10df21bcc372814f01ce1f944008b650ff201044148851115608a405f85c3021a052c1338d3900e61cc41558815026a001c40686770caa38bc2488044829721940e181b7061a159440a410d80ea01dc6f48134817f08a40a780e70ff231bc176810d1b5a19dc3948dfb0465010643282ed075e0c245c581c30382053c6f188430fca20045b2881910a222ac133807300ee1cc416882ab1b46170c6ff80bf0cd61db411f8041008902fe31f83aa8153039c0a88229029602fc4958bab0f661cbc17683af126221946f18cd107c60f945a580a903961a0c3798d9f0c5d02a60a5892b17561ecc394810d015102fe4958bab0f661cbc3948c65126632e4054835307c60f841f283af021a1a0c3798229017e025c04a876e817f24c46688683039618bc309877d1a9a2194176830d1bc624ac4298875126632e45a580bf102e222c28a8dff09da373205fccd10d06072c31786130c2a353443282ed061a378c4218b4b101221ac6c2883d017e0814367805b05a611243b784970475052e054834507c60ebc1768ca30f52380c37c86f30dca08a45f780e70296171c6ea88010ff21cbc42887b30786043449f893d18de217c6fd8267074208ce09885af0fb2186440a414b875e1ea437980e717de08a437286f91c06328c05483e307ca052c2e58def1bda1f94400882910a208ca1d5c7d3157108ce39787b3128232e449e885f127e31bc1a282ed078604346fd8267074204d4061830d044e08bc32a850b0ed9052e0738bef04520d141768dad02aa053c1e1810d0e521ecc49f893d10ca31bc42f830d1bf60e840a58dc2821b0d14086414b845e070c11983530f0a0bb439787b3127a250442f8cb907421db4133853510a2228c2d1410d8f1a1f4c69b40a987c60f941d782ed04522fbc07380a9126224ac432887510a62eac5c583091a161ecc63281c30e5e2d2c42582670742052c0528b651aae1f742e28cf11b71039e3e989f481530ebc3d486e50df2328c70183e117de08a41f182ed01ce281c3f287fd10021cbc40c883d10a21ecc49f893d1282210c432885f17160c246d781c30152170c3f080cb0ab612f440a84330c32147410287610ec6043411f42298fa626ca073c3e307c20f941768dc5029e219c4308bd310ea2eac1d087b30e521cbc3af875b0452099c428884d01ce01e2114c1c3036608e20a8c7d3157d013e159804f045205442ed83ab0fbe0d4c1a38a3f152620b42ef8d8c905b08a40a8834715260d4c51f8a1913aa176c1d78d2315ee17a42f3882d12562eac3da8da115cd20b67068353147e069450c89d5131a0ebc1768ca30f52380c2e086f90c1a14cc57385cb0fca2d944148b4b1c5e3864119893f127a219442f830d1b2a0e7a3efc3ab0452054450c89d5131a0ebc17687df0bc6)) (q (ReplayFast.packedGroup 6 0x1c0c3d387a9003a0edc1da872913261ecc32a84e90fdd21fe017802d0cd6190a2bcc87f0af135161f4832f02f61eda694c6fd1a9a262e27687a690ff21fc4c54133814a04ca4c5c34b16921f544c5487f8696072c17586870f1224745f48daf061512663e389970af2258c43f896f001e003400584990b3e2312685c3b51c01319e1f480df065d259e34589511296007c3d987b50eca05f41f385350a6e2d9a43fc00f001a002c43f801d093223144b386a70d66319a4b3c34b005e00a4007800d001600b425984af0a66165c489847911860894394867312fe34a44c9449986fa126243fc6b7005e00a468543bb87761f9443f410b821615e6007800d00161f3c46d410b92ce1f1c4b1810b12be15e46c8898e8af3258c3e3810b0af2257a430c5c90f4d15e6015800f001a002c016831b02e70dcc6ca89728217265c1f082f312a2252c00f83af1a8a042c184886110ca2eac5ac887512621ed44da8be1065e24e41cf8ce919461ea40bd880509e2053c3fc410b875e0f841798951129636bc65187f1126224ac6398bab10ea0cbc4da8be1073e028c08581730af220726d7c00f001a002c2b5890e97bf2f7c6d64499805600a424c4d45805600a41a283491a89104e18d84130639368e21584c29b431f9443f83b89b3f16444874d91805600b46c84d9d8f12365e409891a9b2b16744624bd783f20d3c5eb892e9b230dd418d4d8f8eca12443274d8d8e4a185c5e04d83857e02726b8c2db0599355e10683f90681351624c89569a6f0f9c49c87b49a6b1d046c34d0b8a9212ca67fc6870396318e631878899e3184c30a87d899771ca46844cb3868a1e32633c97f044a230a622c00b001a003c3e9890a982f11946454b5f888e11045af4bef902624aa5dcc1cd19652e76386870b00d12e3e0fc8619066203943f04b8b88ce11a45a643cf879e0f440344b61886a12225a7c8e90ca126860e58a6093271d945d1878892ef060430642ab855606cc132494583c218fa49bc0451bee22aa46accd110ca18bc45ec77f060d228e222854f10f3387c316486783c21c34385831706360594034482d8c2a0bbc40a47df8f6a07bc66447db876a1bfc3d443f78c2a0bbc43d42258de6183c3368729044a1ed43d9817d0fbe0fdc327891f169e23a4637802709da2f945e38907170e1ea470d87650ece055c14588010ff2143c42d880505aa00d41178657045227521fbc729044a1ecc336860f0de60fdc28b87db120e24146688bc70c5a1e9c214882d112a15dc235482d89da21ac2b48448903f0d8c19d47ef806e1fba3edc729044a1ecc28b83f7006e1ed43ef817d0cda183c3798e1b0eca201445487db0c5a238c49987a7101b13a402247db8a2e139c02242258e5219b430786f3127e24f44a08cd118de2f1c65c8b870c5a2e845fc82250f4e1ea470d8767051613b4152815716c50fde394866d0c1e1bcc3ed87b3127e25046688cb907ee18b23edc7290fb61ca433686f3101a205e2488764901b00dc394866d0c1e1bcc4838905120633445e38bab170e18b45d087a70f521ed4145844302ae1f7c3f7cb650d9d1f6e3368e1b120e33443ed89fc8fbf1ca433686f305620a9c5fc8c950ecd1d8e5ac8813065e0cb430c80dd01be24423afc373182d1d760c380fe8d9f145c365c17d169516ae19782b10661168e3598049095d15b630b8b608a3b18dc31c85048a2b1a1c3c444bd8026005401d4499834a048a1d6c5e3181d0ace3ea8ab8821b0eb402084990866010408685990faa2ac2086c355021a0f8c1f282b313b628b428a85c3194624c43f584bc8a2b25a44d989f506aa364425ec7890cf6164455d8d79156912661d680410b3a10ce3ea8ac0885b0d543f743c38e8219821d6cab305671f5402042af8d221e2211ac5e30f6508160d28367024505662a785b4821b01043e587d515850106159800314b601044d1895913ca0ebc1768a4f021a29740ac87b71c321ed45f087270e52296452b8205126224ac4328875073a0e7c0bb87ff00f22d2c414885103862e2c18683ad068a030c09a854f102a36146ef8a54840b268c4ac89e50b561e6c5294159875e24f45e38ca30f52170c3728a530f362962086ca4f134627941d782ed040a0564498892b10ca1fac43a8bab073a0e7c70c87b517c205dc3938b4b104a20cc425810d038630e46168357061a0eb451280bb0186069469a81350bbe29420acc5db134625644f283af05da328c70185c90b962d9411a88650eba30b41ab8158846b21e449f839f1c322f840bb8b4a84632e3c1844205949e25644f283af05da1edc49f893d10ca1fac5e3885f1946380c1ce85c30b92172c5298801106e04346168357144a16440a541c3835a0a04133410d967e0c1c0d6828103a1010652587d314ba01042ed83e1148e296c0868357144a348c0dbca510b22293a0d8c67f14a904362ed83e1148e0ebc1768a4f021a24c44328309018e05662c88a251a462942086c5db07c2291c4d1895913ca10b42f38a51009f348c2ce8a248083297452583e1148e296c0208357144a293c086892b1756013c3d9872914ae16446bc8a50821b268c4f289591bda28941f08a47075e0bb465187a91c0610b42e185c90b961bcc3978a5310021ecc41b893f021a052e52881498bda348a086c54d0ad62054186807183620742027c9a9149a) (q (ReplayFast.packedGroup 6 0x397655486f31545396e06389fe9cb302dc0a14e5780be004425e4cd38c1e334a723c0ef01ae048a6ffc0f30b0d364e6c98c8a9bc3083419d48db80be004c00a801111b537062448dbf895e12c427d845a9b4b06344704d918092096a6c6c2c9144535f607e85869447017c51143cf85e60f3a086c2ff02192ee633b8d8c8007088c00149c38d8e270a3a9c6ed17711d463a8808b0ea524de04b89369ab70edc6e0410d844604325ebc67b17ad2e2e01b8b8a80830bfc0204d1b806a346a67fc35519fd34964c08d249aaf18446ff4d2f8d0636fa62ec61718b9245e338891699b319d460b4c478c22311a661c7471bc11b2e04b86ca8d9f00dc3674cab86ca355a142c2851b4932a61608d7c80ff149403f41bb837636423aec0b70eb9230e02f8013002200544614c9580be004c008801512152dee5bd8c7e990702dc64a4c7f80be004400a801312752fae52e821116352eee02f8bea9447004c6ad4a1f86de242250dc72b1bb1285e1f08c109427005c0ed8cee817b02f4185407d9a0e01f2507c0f506c20cfa505ccef1c72005c6f84a0396ca1b2a4ffc3af005527ee0638349061127de1d787a893e707844f7c371062d278e0f78bba933b082419d499b802e035a4a7c017037233ba458c2eb066106ae30a81ab0c5d121639e87b50562026a04fcc930f69026e307865081331ba43088c570c5e0ea40e08316811f06e40f3408d8dee1fe203fc439090901f6398876c80bf017c4ff407b8b8e17145b2405f933a27dc6618a1f00be288c4f1809f0136026403e807b00fe1f4c3ea8a1b142e32a466c85991406183465589fb18da176c0468c7f13de170c2a7808f13e622c445a8bab12621ecc72387230e52282c6e38a0e811f266c047807d00f6253c03f834506e61e24464891d12360bac5e3887717562d646a287ab1a1616cc3d987b9076e34ba4f9c09f0136026409181210176160c641856e933b27dc6618a1f00be288c4f1809f013602642e4899d0f4e24ac5d587d30faa286c50b8ca919b2280c3068c6d0bb627bc63289b514261e744f9499d9986287c4fb86f9133939562e587aa9ca710f42b74e5186de1e3202fc7c31436164404f809b1406017c2fb860c9c9f1cc4726c3e70f69392e1b28cfc9c93076c18e4cc58e7a1ed24f1ccc50b3a278a723ccc3143e017c03e807b00fe1f546558a17011a39163798e2e9c87143428d876496831a6c5a04cab813e026c30685ed1955390634587889c730c6c0598cee9c6f0d0c126833c9c6b1ba43174e278de6389c3164e2f8b861e9a623c681188d389e47189330f4d387e1798d929c2f155462c80288f730f9c39887b89c23048c09080b3020d38362588b6109652f3e1f8835d00c638040ae8161074e10943ce82b9179e0c5a700c35d063136ee34d8dba9bff1b8c369457f8f0215fa6fbca7f155e279c5534df1867e25fc19e4def803203526f1c31b062e05946f14de9862e0f161e283c700d1379e18d83170c7e190c0b285011bc70a740344d07854e385a4a1c7a70f561be41d987f8905720ac4a14c478dc6311a2aec50302d201a22adc55b0ab923f62df879f0302056c0a146678a921a7c4f784791a0e379c6f48de308b60f5428086671bde23f42fc860d0306162a6f7c7451bdb17d429846678e8e199c15d877a9bd3379c4f7869f08f215246838de30a95379e4f7869f08f215246f184b11b8e1fb4332874711fa17e42c580f301f2012c10580389bc7006c32f85850cca1d1c6dc4de18d42370e10786609b830ebc1da83eb11021fe247ec9ef0026004400a88fc9b771a8439048fb804e0094319470180ba23ec3804b71967e2dc462843cf87c22d4c19687231869002e00583ce9b73002c71344bd801612f25e8c00b17a12e760058b9c90cf002c4334d75801635d26adc00b1ab535de0058d768107002c04140818016020201dc00b007502160058084807b002c01e4b7580162dd201fc00b007d24ee005893a8e27002c38945d580161752382c00b0e0933be0058cee9703002c5c04069801601a26dbc5df0f6536be27a84d89b2b057c0a1427b84f60a7a6c8c29304e5175e1a582eb0bae1e22365c50d0d9531160d98202803f0d941f88cfc801f0d941a0400d81fa0cf2005c00f001a002c622801e992b061c0804b4f8bbe31924cbc6a117e925ce2f287b692d703f41a149578bce303a00ec2250039236639987b48053177c3db401f91b225cc00f80290b3a16444ab891318da25aa0b8c6190c361f820b7c16f02e21eda4c7c367130703d45fb497f858e08724b7cc950ed9259e164821c92c71e2c19d495f86ce25460d2842492970674306401f803e25aa469c5c30f55229e41a81d08af3145c32743158e4e1ed20b9c6a50f19042e3db8be1101d007e00f87d3131d00b60fc8b4e8057300c3d4401f821600ac007800d001600b400f895f077a05cc18a44998e4e2df200fc9630f8e265c007800d00161264453857912fe1f3c00f88da90ff1cdc402402f8a1e011200fc34b05d625444a5802f001e003400f800b005a21fc3c4891d1246246c5e38cb917562d646a288d31306190c34c86950c8a25bc00e86e11a161e9c3d483b712ce1cbc49c8b4b16ca172448748d3869621fc3c4891b16b22eac4918b6d123a2f1c1758951005e003c006801f001600b40fc832d16de0f9c46986450dc2) (ReplayFast.packedGroup 6 0x2c7c62d8ad8982b0bb460a45278f3e022c044801b1ebe18e47ae84c90a4a147c2938deb1f02103c20cc4190c193e062c28f7f8f8e3df65598ac10b222ad27bdc6170ca13de6572854d15e93dde571861715c13dd65978b2b164a297c54a8b1d1ee71c947b4c61717ad3d763cf8f5f0112022c3cb84111eba17bc7b44f719d9a3dbe1ae83169ecf2a7c2a68a9c9d6b006c22a8eb51ecd3da67b480890036005c3cd85bf0ea2050c0328455093e12942984f6d8036005c2df814300ca11547b5c49f0b093da631c808b00361e6c34c821708aa3d9e0df806704ed3d763cf8f5f00361aac22a8089002e3d727b2cb33164a3af458e4f6388aa3d86252860c9ebf1e7c04483d5002e006c22d8f5d80ca050c2f785be9eb3337c7ac4f5b961a2bbc5858acd08ca31727acc631138629d40e58a589eaf30b43c44f5596462c444df8b2e9ea72c8c5888b1b165e236460389c29ea31ed47a7cb0d0e662c2a7a6cb331662298458a89d319fe29f27a5cb1908ca2b4a66fccdf161a185c5854f499642296c5878b2914ee184467f4f47862e0c741bb80d49e8b2cac5998b2f164a38945894f4395be2bac5718ae51c4a2b9a628caf715de2bd46288af29e832acc79fc59d14593cf627d84549e770a1c6d64d4b8f4e1d94460c4e91b591d8e3b1881307ce352a00ec01d11813ce60c380b7020d3cde58e85c315fd0f66032806707b13cd6091824313512e96337809b174a1e221efc5910bda2bea1eec3dd07be2d2a799c6e50e4a185c339864f0daa23d44744f3183ee1cd432848d78026235a6c9c6171b253cbe17186a104b13cb60348ecd1db13cae0e98e6c9e5313ec1734f278d5a3a72792ca870b222a12791c2fb10253c8632f86690d36086a78fc69b1e3b07545bf4f1b83ba0c7a78cc0f31cad3c5e34d86608a3304ac28c4f15858e086a4b5c219068625ac2c18b849e270ebc4fb8e3d073d3c461b383409e1f0ebc5aa404d809a094a786c2db04a53c2e07883409e0b11fc01f496b92d60d0c74a8ee11e0a00ea784c59d0b3228ba4b5c40912d50e2e1c5833e9e0f36343324eff89020fec1fc8efe9e0b11fc3344f038c7238e246bc011002a235a780c3fb17760d741fc8e57067d3bfe0098ef49dfb1d2c3a48e569df71d143a38e569df320d43fe4ef786be33f277ac47f0902004401f4ef387520c62489c0150022004c4894ef1843235d42c64eef8d1a295a776c35f1bc13bae775816701a93bae06a806502c23b9a774c3d700ca058c0b48ee785ce1832772ccef01aa018c0f34ee38cc208645bd4ee18e9a1d3c72b451d86360c64493851d1d993b7e0f18de30c891d0e3a182dd0ef53b761be81a5023921fe15d809c8e731ce443f4edb86ce2fda76cc0d306313b5e108833e848f1e242c883450b322bbc566824714aa0d3c5458ab91dab283c07a8d1105b23b4e4aa8bba848f0d1455c8049178606940798c9b01a6091c16d82df1cae01a423a85f50a7e12ac27f860c848f01245e180ef034a326c0698ed318da2a2c06d87af04a607bc1238425077a39dc5514ed383ba074c03488c10a8a11c422684aa848f01245e180f318da2eec16384750a7e104425882470ebd3b460a48a369d9f170c2db4ecd87960f240344ecb83de07e45078a8a9d931ae4763c36d0f193b161af8de29d8728b41a88a809d831a344c94ebf83aa190a75ec733199a2dba66ec66119ba199275dc93f127a23d440a8dd5872a1b5203dc91d12362f1c5d58e1900f6375439782349bab0f947018dd5100a250a03dc91b1756386448e8bc71c061edc5f085e5100a2d2c03d89429d7309b40094eb7923a1e226cbc6171b2d3ad610b82090d851dde3bb860c9d671ccc57843bf87820efc0344eb18d322dea757ca510d0e2bba756c3f1067523fe3da8be111fd15762ae8a550cf62c2a2aec66f0d0e295a02fc05f0ab9378e02f8de29bd3017c6f44de780be379a005c05f001536e602f8db8897b017c25e4bd180be2f425cec05f1739219e02f88669aeb017c6ba4d7780be35da009c05f0025004602f8010802b017c00a471380be1c4a2eac05f0ba91c1602f87049703017c5c0404b80be012a026c05f0099238602f88e080d3017c0344eab851e3682754c5510aa624425aec67b03f22d743c44ea78d3e1d1423b86629d4b183c337862c9b2f365c5a14e358c2238d2751c29903d53a861b58d109b57017c00a8daa9d3f14ac2978c609d3b017c0f089450c8614046f14e9b8b222bea1e2c05f07893a6606983730631369602f833f0cca36943304d059a0a1d9274bc2c90435318e33f8c629113017c0098011002a222226cc2c304e5049e292843909b102c65b287dd0182049c0584b958d4e2e5274ac0fb06853a4e0ea8b969cb3061c72c4e918b3229a2747c6990cc13a2e7458a269d1b11d42c24e8b8b3a29aa744c73314e93a1e534859914d53a163ea8a669d070d445314e678322399a740ca6d0b2229aa73fc7c714cd39f62c88a6c826716dc2d98177026503e607c80809cf70d146084e79927a2d4a73bc3e105e60cd273ac0eb0101324664887a69ce7089453b4e7185220b92737c20d187939b610582569cd7086433047bb90f624f43dd4e699922335248fc4650e66247a733c5ef119139963e98a66937f18444df4e6394ca0bcc5314e6197de1e9a72fcaa3039629224c3c987148d))))) (q (q (q (ReplayFast.packedGroup 6 0x2ed444844198d86129420c4fe58d2a1a6434d8ffb0b7e04947ea8ff91fca2ab27fccff91e963fde2ca8591158d3f567ea8aea9b13362453e4ff3871602dc29383f91fe63dac7e38ff69ff713d421b84549f8f161c7e385849ff32aac5918b2914f20bb43728f129fef395c476858c9feb3dc41ae84f506363a7c2df4ff387163bd42c24ff195563fbe598804114f13fb648e891b178e2eac3da8aaf1fd72c9c5968f0f14f93fa6766831c816f1e4405b4f8f98721e225c6caab14f20bb41cf40b7816e176c1c58797081e0b1c20581890c720f6c7c786a90d2e1ac435785ed171a3f8a7f3caad16663f960208a7a9fc72acc7ea8f4b0b1e2ac27a5ca9f008229b25c6cb8d06c6036c18b83a91e9638ae5748e2b15f13d2e5598fd50f6e24fc49e88b9178e1eac3d4855f1e961b947f0cad10b1e2bca7a5caf51e9616027eacad90b1e2bea7c7c0b70bb60e2c3cb840f058e0b2c045818907b619ac7c78fe1090619a47ea8fd70f6e24fc3f5878918721acc7aa4fe18bda02da7c7c797016e149c1c5840f058e0b2c045840b031218e41ed866b0bda120c3348f8f06c20c6c0678083089e3d547ed4fdf9d362baa7c7c38b081e0b2c163808b090619a4205863907b619ac7ee83451f1e1aac3eb4f8f8bb63f6c3c48f8f12353f7671c833e816f0e2c3c880b69fb72cc45918ad515ee2c6c46c846518e231727eccaa70dca2aa27b1cb270dca2cb27afcabd156a2ac455d8cd9157d0e2e04488ad1ebd02de3cb840b0312149c1ed840f01160b2c16388ad0b7e3a7c1c58019016e04f419f8587090619a43c583450c7219ac7ec831d06c23e940d38f629fb33f547eb878912363f4e5d58fd08717103c04588ad0b7e3a7c31c808311fa050c21a844f08a2057c18e858507161aa4773438b8fae3a7c20782c708161ab44d48fd307153f5e5738aab16462bdc58d8a7905da153462cc61718b223627eacfbd15d53f4e08d833702450e2e7e0838a97372e6c4b24fd1957a236455d4fcf8b3a2cc27e6cafb15b216545984e5f9cbe29927adc93f19a231bc3168f5a9d133a24539491f96222c8c5978ad515ee2c6c374891e9f972a5c1a58a7c9f9317ec00a801116e93f1e07d847b007d120e24f84829f8b2af43998aba9f871a7c3348483886a120a7e0c0b702013e463998b1c9f0707e42b641898f3e062259bcb3715813d565598bb58b22256e2cc8ac88b7b3e0c4e387b7127e1fac3c48f5483132ed47048fa307aa149c7e081890b7a3eb4253895b0a6216f42c287970312103c2088fc30ea2196420b833f016e23f47c8495b802a00444ad845a9f871e5c20784110d3e1adc4bf8fbf0ee214c27e0cbb507aa16fc3cb8191081e10442f78bbb1f7f395c20b833e989b3ef43db893f19a231442c88b11164631345944fbd95f63ede2c88b309f3b2cc47ce8a7c9d3f02d474f4fa185e63e262a68bb88ebb02dc7c4875c9f2302dc0808f899d3e048a5dacbb51f221f4c3cb840b1f460b1c165866919be1e4470483d507b610f43358fb70bb63e247d08fbb96262c946268b2a9f7326943d44fb78b7e18343c588fd016e0cfa7d9c79715893e463e88bb58f223e8c16382cb0cd21e5c15e8e09087a19ac5da86bb0d7a129c7d98f910382105c1294fb5844a2ca27c8c3db1f2210627d9c7910f2e1f5a5dacfa3058e0b2c334808707b62ed43ea8f4d8cd610f43cb87911ea60f547a686b71f5a16fc2ed85ed1f12271c3db893f18de3d6c7ac89c31f632ba47d7c59115f13d66568859915c5271e4e38b329e9b3d4c66f8c391e9a1e2448e891b17ca2eac3da8f4f1eb22b0a7d6c45908ba00644ad4e09894a13ec22e4bb58f2e2ed43ea840a976b3e8c16382cb0cd21e4404383d50a4e0f6c21e83f91f5a01940338fa5176a38242df4bb58286396405a8bb503ce0c727d6cfa30cd20f5421e845b08ba00642528e091f1723f43064e098cd61e5c3c88f53158a176c7c48f8b03821edc2f6893f127a31cc3f58bc70f120d1419f8e391f562ad47d48e089f57091c56f4fa981322ad47d3c59115c53e96032806707ad3e8e24f843508b13e864d28ac50f6e24fc668862d15713e7e49f87eb1ead3e7658a8b27165a2a5c1a58b709f3706947084f9995b2165457d4f978bda120a7c9c9a51f262c4a293c79f0a4d3e562ed8cdf1eba2c343db893f19a218b44d28f93964a1b8c5954f878b2628fa586ca5516162c3454588d91f0b31c44f34f5d94c22ccc58f8b27165a2a5c4e381f911ba2e242b647bf99be3e1c31888dd17562e2456287b7156a3e142bb8ae318ba2b82293c5270f7e18e47ae879b11593e362ce8a2a9f0329845988a7d06aa298458f8b3116ba2a5a3dfc5271f02127c00d843d08b60f547af80651eba005c0a185bf0f361efc00982cb07b61e447c6840b0fa6004c5c281c10cd63e462f68cdf1ea63e1c2ed863111ba3e3e5d587b707bf0f7c5754f8d85962e141ed83f91f193d4e7a98b309f1b337c2ed81c10cd63e243188ab89f17337c2ed866b0bda3e1c3188f8991ba2eac3db8ac49f0f2b7c5778b151f0b16447a94f8391ba238c5d589230f6e1e2459847bf802e050c3df85be9f03006c22c84550c7213d47aecf5d1ebf06440c485be9ebb004c5dd82c3037d3a7e0ae814284ef022c04480170f36085c0df8e9f04ee018c0a185bf0a4a14a46304c5b95f6) (ReplayFast.packedGroup 6 0x9e65478bff1375050605b854b0282116424f84a50d3e1adc30687710ef2087e22d83d500ce16fc47e85310302005c008821f04f20b32126caa3154e397c308863082830504252860d1582050435b869f0cd63ecc22d83d500ca16fc72c818106860cf40d381ef068a0d843c48f4d12462af45b68b6f14ae2a940868a72828337e422b85bf00ca13ec72c8343067a09343608cf70cb6196410c803d0a6205040084f5395562a4c1f08f529fff072c53d41438022050a05bc79f016d3fd67fa87290e4e2c5a7fecb1915a62bd46448b209feb2c643998b209fe717bc29842bd85860af414f4feb8dca2afa586cb11164618445864fc98b222c427dfca8b069629c2612cc2513cd329e58a8b2d194e2cca6b2cd6515dd3eee5918ad516362ca457b8b2f195e327c66c4fb5831a395a5e2cb311646297458d8b29178a2a4a759ca8f0dca2a4205bc79b016d1efe3df8e6791923fc44a9c5911e962bea3dfcf710fad104e5558ca314f1102e1a78b5c81b33dac47540b781b2181405b43378ba601a213dcfc907f217ec00940d98f7e18e405b84ff087a19ac06c8019086a113c3cb879104f60cdc34b86b1081616144648fd51e96163c54d804114d1102e2e083db1f3e104c205836316b6282c18d83a91a4602ec73387ab164a2ba456b8af9163a2cac599873308ca15344a98d929ccf24c449588b51756399c2b78fd50a9a1ed47598af29ccf2b8c7da8aea866f1e443cb863909fe17041ed866b066e399c2c28fdb1f763efc7158ca314ee32bc53a4e678d361614677cff11f323efc7a5804114d6163c5344ca58e4619a219bc5c11f3e0cdc209840a866f0f6c5ad8ca50292163419b8cee994b38ac652892b1756399c7f2cae71faf2bdc2c78ad49ccf3f547ac8bb50f6a1c9c5724b5b863a0c5c1b080d484f7036405b80190f221e5c3df844f086a18e427f85c107b619ac35686950d52174c13d840b082616147ed8e67185a3eec7df8dfd16b6328c49f8a631d122d4a209c4131d9a3e8606a82e186e60c5a13dc5d300d2006c4bf80190b823e8400d858507b63f6c7dd8fbf1c561eac1d48f8105c20fe413d4fbf953a2a6c2c78a9e9f430f6c7d081490b1a0cdc7ee4fa19fb63e8406a8361062e3eec6528e2a9f7724ac5d58fd51eb22ed47dac8d915c13e8618d831d068a1e2448e891b178e2eac6528b25163a23645994f9f82ce05a418e45bb86be0c6a20bcb2515ae2be458e8cd9165503663df8639016e13fc4758deb094e127c25286990d661aac3cb85d109fe0f6c06c840b0b0a105c2dd8c6b9d9a0c5a2ddcbb91ccd036627f85bb02ce1f5c7b880d701b202cc0d28c6a8b771d443eb83f907f616ea7cbcff11112232654e8aeb008229aa444c59d0b2228ca2ddc5bb082614c444488c90082235a3dfc79b0f7d3e061d78a6696b72ab454a8b1d165e2d6c52f4dfd98e61fac3c48aab14ba2c6c6fe8a929e1f3e4c7874b0d96222cbc7138b288f7f02dc2e880b70c0a10f405b84ff07aa3e8c704854b08ba1e5c2e0866b0f7e2c3435a86a31f023d3e3e98ac2961b16143cb85c11ea2006c1ed866b161a3e4c3d38f13126224ac3538cd11756271c3da87230a6219a400a821b07f61f5a586c66b0d3e1adc3b8801b0a6200540c683db1ea63c4c4e98f4f07f62c343748f8995c616445794f4f93a60f6c2058df1068a1e2448d8bab0f6a2af43748f4e8f7f02dc27f845d1f4610f43cb85c10cd60b2c163866919be1efc35a86b91f022ccc7dd88dd17122b0c1fc8d189f033e4c1ed8f1399be3c4a3dfcfa30b0a1efc7a8cae915f2164459747bf816e0b2c7d182c70cd2337c21e87970b820f6c33587bf1f263c4e3d38931125633445d589c70c5a3d423dfc0b709fe0b2c7d182c70cd20af41618585087a1e5c1ed866b0faa17047d987bf0382174c034829f194a3f4c4954f0f97ca2f1c3d38fba816f1e6c05b4d9f96222cc45978fb516352f167c1841998e2236205bc79f0f2202da1c5caab16462cbc5948f0f14f106265988fcb0f1102fe46c8aa505da0ebc05f89f6816f1e5c05b81890c72367c20c86a90d2e1ac4357838b178a17b45dc8f12978b0dd45e24d19964a2a5458e89e714bd23b65aa8ae487170e2c208808b11da22b41ed85bf024a3a7c20985851a313c4e5578b2715d62cb45308a7d163e2bec54b82ed1f11346668c8bb997723c4c5364bb999c601045538f6714fe2a945248bb915513c4e53b8a6514c629d45358a451f4229ca68ccaaf166629f47b18cbd85da3c4a293caaf1fd62cca20cc7971b3e0e2c20882c70596022c05b81890a4e0f6c33584190bb632f47cb85ed1f021acc7ed8fd50f6e24fc3f5878916722ed468c4f978d3219a421a8f969f03399c7eb8f9f0f6d32f605b81890c72105420b831688330e2c208808b115a0b1c165863907b619ac2df8e9f082632f43ea84191f021acc47685849f033dac3614df7954a37dc5244e67955e2a5c1798f80997b3f943348cbd1e09367e05b87d3016e0fe43cb838b031218e429383db0cd63fcc7e48ff51f7e3ff473386b31fb617bc00a80111b3e244a733c5ef1cce235c02088889ffb17bc7fcc75518fd3efe0c480b71fe6149c1fc86ad0d2a08741c583f90bde3efa7fac35d17893f261fc8fc89fe702dc3cb838b031218e41ed866b1fea3fcc7f287d5083310643598fdb1123)) (q (ReplayFast.packedGroup 6 0x396408e400f8f22003a7e4cce315313dce5d58f6d99f22a6279dca9b0b2a2a7a75acd6d0f6537262c88a9e99c701045334bc59a3231c432d497781c227aa007c141001e1aac5e2897698b7279c6388b5296bb2a9c52c8b5d151d23465578b27163e298454b8d7b05e607e430b8c5b10212216399861718ba2dbc3d980370562145c0be87ff11a222142f583eb183a29340868a6892ef050400786ab08431f5412843419446395c1a042519eaa2b02007c9770f361e5c0a080b7001e09442108bc59ff6115403288ec938f2d5454848ed8bda16fc72c8586882f1b943b342518fae1084335845509f6271c34d8fcd1fb63d64444837d034a384430682510bb610944e783a9127e24f46378bc7082e2ed447649c788423f94210866b0b4a3f544e385db139e24f44a08bc719722ed47ac89fd12e22ba479d8ae4939f273c8078aa6938f18e421084551ff616fc74f8ce319dd108621086990d6609dc22986390fae2ee476689c705c204124dfcaab137e2f124e3c6990d6609dc5dc84a71a3e24ee0d289c684ef2cb45988b27163e29847b98a96801f25dc3cd8797028218e405b800f084209dc36187d706ca25ec8048dc91d6909de31c80b71f9203ec01d8277115a3fe45cb893b0b063db27e4cfc91aee0d0a7f9cb310f7f2bac243c59915b110862f68f6a801f1e5c4bb879b028218e405b87bf08421a6c0074143954e2dbc552404d915a395c0a1820d0b7e0cec2ed83451a2d003e24387511ff6115427d8f7d001e3fcc1b2804d1cae3724804400f89f63fec655800f1fe6288a707ce0f156910863cd8797016e25dc3df84209f332aa40208a769e771b945aa8caf0e4e1d9c3b2815709d23cea241caa7008229d2210c7d708aa13ec0328ffb0d8619ac2108e590b7e176c2f784831ff20864334872306760d141ae8ff11a2e3e62210cfc91ff217bc19e84210c193f2610c83428f7f1e5c0a086390d66114c3df497782823f243cd86ab12ed316e5b68c5a92ef0224456845509f617cc4bb85bea01b063c8064fc98f2e3f227edcaab137e3f6a806c1870b7d3f267e4900d08a935ee6bd8aea9f9312947e448db91b61eca807cc651551403627d8fc99f921f5a805c3af16a6298a5aec2f3069e2d72804c03b007a003a6b6cd6d157d401e1af8316a00b00d432a404d86ca00441068cab05b603b40264fc98be6252a7c8c39d02ea04d2144c76d05121d9268fcf911113222468f8ada9f830e841cf82ad04cd3e7623286548497092c2124f979df2073a0a0c791028131fe1798a92927731fc5c2893a846308c43c44f9195ee3e1c5734e25816600ea626cfbd189a3e2c1f08aab15462a9c7128aa89f172a2c5478a931c4a2a420a0c79b028137d61a583571451329e5518b531515236e46b8729152226d455448d7954a26d4546401d80220072461cb151bea329a00ec8db1186004c00e88d69ea7081c0df451d952229dc1a58308897b1bcc4fb4143897a083419d834306d63f020a0c1410a3a152c0a14f458b2a2b62731cf91158137e654582251521304e55d8c0795722b0c2fec225157d17ee603845682871e5c22c86a719be116c0328f93087a19ac0a185db0bda3d0c7de8ff50f6624fc6688c510c5a3f220a1c6a70ea2337c7d183d51c123e4c21e866b0c1a161429885bf1f161f5c0ce8421083e050c72c80b5034a32ac18c8f9d13a63d4c2fd8b1315f22ba42a688788bf73e744448adf15ca0894570451d828202dc3cb845b00ce304c28e81ed1cce1af432c86c5093e10f43358f6b0b1217f42fd85db1ff22e5c01d8e9501de3e747e18c090b791476609872307aa152c3628f93087a14742ed85ed1e8a3d0c7de87b3127e24f46688bc718a23ee42a6859115562c4459186111d75147625285bf0c1a3e2c3eb8421002e02d428e4c138a961b1424f86bd087a19ac3348c131bf2176c2f985ef0bda3d0c63f8fbd04323fc461685bc9bf31b14252860d1ed61f5c0d28f969827116c03386bd0d8a127c334808f07aa152c252843d0cd6338c6fc8017016a033c60985bf0bb617cc2f78f431ff23ef410c88891f8537e649d8b851f1617cc2f7801299c70c6c18e841b1f4905063cd8140984b0ebc1d04c138b1202cc5ba4b5d87c22d725ffc1f917492e2674f831c93a7338c7314213867a0cec01d82131cad271e1b9812082831f2c0a0457f87c22a120a0c7c5016e10f433581410bb617cc2f68459094e1a7c35b8c130afe09e45888b2314ba2cbc5498b1b184a270a13cc57f17fe16f46fc8f57068a38440d289df158624fc6688c7304f23eaa2bfccdf162a2abc5988afb1666271c4e98b1f14c22a5c17988dd03f20d3c43c8b8916b215fc3294c13887a400c2ed900516222c8c5978b1b13861ccc6095005887a400c2ed845b0faa019c7d28f91068a30e419d808f062d3e463c48abd1572247448d8be51756270c7c887b2a0071f5456250018b2a28ba7e1caab16222c8c5978a930dd226d460389ba8b7b16f43c48779123a2f9422b4f4d9e9a12f600884bd14460d0a7a6c74704323f0a13cc27913860d3c52c4df99ea62ffc604878897ff247448d8be51756196c22b87b6937f0f845494779955a0f8454a445784f20f8422b4771962a2c9c59989c7168e33520a0c7d50281196e5568b1d164a2a543998b5288af115c551427984f22a2a22bc9bf154d) (q (ReplayFast.packedGroup 6 0x2c6c56a8b29164633642f68af68ee3117c64546a9978e2d5220fc41f0c1912961b98f2c893f00446d543378b9e0cda22ec7d51459115e1f88f1086871f5455d42d7900a215416b40d9910a236205bcfb715d5013658d8c5d1645003e02684ff011e12943cb804d0ba2023c06c804d09fe17043cd879f001e10d405b8585087a19ac22e869f0d4e3e4c58687711ea21aa43d389531a3e24c46688c730fd626ec7d540b7803213fc31c86950d321a6c6ca8cef1fca3e7c7078ecd1f423fa2047c04d0ba202dc3e1804d09fe023c05b834305c31f4c10fcc13158902de047804d09fe117470483d51c6203642e080b7087a19ac3cb879b0f3e3dac66f821f1b3e1af43a88f931e1e3ec43b885310f4e3c4c48e8d1f12621e246688c13068a398c22b421f811e013427f80d908ba3dac61e408f809a174404787c3011e1ac402684ff06861e7c24f844f086a006c31c80d9016e16143cd85d30fa619ac2e088fd00d2087c40f81ef158a3fd45618abb157a3fac64f8f7a843f19ac1e982e112c6087c10e48fd958a23f45e2408f809a1744047460b93b62b12047c79f093e113c21a843701b2013427f85c1016e1e5c3cd8e230d861d442c28fcd1f763d447fa85d31b9201a470782df1a3e06941be84250c160ea429887f1011e398e73782d90681388e3cf849f01b230f46cac4350b09312e5288af115e62a1c0fc8f7a987b1f547be46a98d522bca4adcaf3123f163c57148fd9fd624c46378f5e8eef293c0fc8a848d6b256c56d46a99f4e2c8a2fdc03f0076162a252c6970d4611721a1c6a90d6a117213ccad304971664572421f858240ba080cacf0b322b8206cc605009b02dc7f18019003610dc21a804d0f361e4406c87d10f2e1e7c2df88fd0cd618342c284a509f60b9c7048089011618e434b86b104f20874170834306760dbc08040d9809a1f0c3cf824b1fc61e6c02680b7187a176c00d8019087a17b46ca80d90d721a8c66f85db0cd61f4c7d985fb15763fd4812893f0eee31bc625881e81b33e4c21e866b08ba0364352891e81b3019c35f81e700ca1f4c7d280d9043d365622785ed0bb61a5c7ea9025127e31bc3e98f5e989b14bc3aa4c3d8bde17cc00a491f99be3f547ad90248eef3e4c49f8cd11572094612889bb14e917ee6098f5c8b7b1b9455e42519376353452c424b8fa201367f180b7009a094400c843711fa3d8421b85bf0f3e006447e824b1f5a0224794860c849710dc3cf85bf003223f421a8451049616f431c82790b0a1a6c3cb8cee84971e443cb85bf11fa092c2dec0891dcd092e6ca8e9f0b0a1f5c361824b1e723b7468f424b86ca092c61e42799b2a2e22128cfe3003210dc02688fd0eed01363c8879f1fc602dc13c82510f361e5c2ed8437003210f433585ef0bda17cc00a85fb1e8601343538e671cc63d0c7de8e231f1616f41a781b6809b19ac21e879b0f2e3ef47118cdf0d7a3fd4626804d1c6d17ee3cb85ed04a21e6c2ed843d0cd63d0c7de8bb51c450946228844f0c721e5c2ed85ef0bda17cc00a85fb0d36247c1284e6384320d0c7ca833a923f399c7669015062d17ee3cb879b0cd61b0c7e68ff5204a24fc63784a71c6e39bc0268ac0894f3f6c7ac8bb50bf62b945638cd915b510861a78a8484f33f8c3cf87970f3610842ed80b7087a19ac2f685f3123e129c34f86b70faa3ecc55c8ac11cc63f1480f8279068a24fc49e833b19a22f1c0f78fa91ec9247e2f685f30bde3f8c3cf879b0842176c05b843d0cd61f547d9891f1e9a3d547e14421889e17b42104fc59f8a1eca818ca6b0396293a711cb2316222ca43718e22a05f0aec14f4e2396462c445948e23137540b655e8c65157d247e707891ea0571664541502995020d3c5255027927e185c6378c1c992b1f4c64a501f9f1e24745f28cdf203e2ae474486310396295c3998a58a04b3fd43d9502395d640862ce8a42a03f30e468b501d98ca1c9c3ba4b778dca2ddc5aa4fff9ffe297a80dc8f50da9406655c86e915793f8e3cf800e9f2b0d840804dfd95c22ce62c88af093bf2b7c34ec59115dd17ee567859515e111662cc8ad6811f2ce4549400f801e1f240474101a01a040200ec083010a020400e424d844a2a8a10fc69d0f363e4c352866b1f66087c4ef8483127e334412689bb008229c210fc78b0283086419d408f801e1f4c047800f093e116435c86b5028223b2047c00f093e116435186b90d6a3e8c7048141016e19ac3e9843d08b6023c6fe806705d21e6c3a88bc5043e176c7ca85fb139d087e2a5821f0c1937f63cd8f5c811f019c1b1881f0fa6023c7d28316893f127c3e4800e9bd7327c6574c7787c231dc5a94bb98e521952476cfc91589127e00786af0c7205046f588eb1ff6019424f87d311da1aa435786b11fc5127e31c87d31f4a1e2c18b42e1977223420a0c7c3001d036618e831706f60352007c00f0282036434c88ea81b3003c0a080d90d5623aa06cc0d9001e13fc0a082e111d62c6c5988b290e522aac31c866b0d663fc45608ecd1ee22a4c1f08b53127e37f41a2831685c30364007814111d613fc31c849f0d660b8480bc5ed0b0922267bf87aa85c3254c7078ecd05c2222280ac3731a3d37266e48a9c92a7254c4644f7f9f022a6206cc00f0be203647bf50138f8e2b02808c0f11cad3fae3d38feb1579403e3e78ac09ff3) (ReplayFast.packedGroup 6 0xbc5938b1f009a2cb43c88b310f3e149c5998f630b4a223c3358a6104ee1b0c56281430e4a185c6bd8b0d178e23d443d8dd516a90136485802f8f221e7c3cd866b01622aac06c804d0d6629744df804114f22cbc5608ae7028600ba253c733126224ac6378bab0fbe3dea017cb2316521b9458d87330c2e2bdc017854d029724f475d86a882870d7476a85ed17ce161450980fb08e200fa026c79101622cbc3cd8b2301b22ca4372879f029619ac2d286c30c6a22140f08645009a0d7c80385bb11fa3b141c883cb00be13e42df8e591d3e0fec71b404d95aa2c6c59187330c2e2aac4ea898d1fb62a4c5a98c99127e24f429a853718de23d40268f7b1a7a1b54369845f08c207bc12e84b5098616340df843b114a00ec050800881b310cc058c7910f3e1e6c0a5866b01b2352c05886b309d20dc40f083910c8a0c5c38f805f09fa050c7fa89c719122d4c20f893f0bda31bc25344e981621acc6a587910f3e1e6c335865b028702fc0a48890817f3c24518859f158d02c606c87910f3e352c3cd80bf0cd6157c1ae86c3091602c43c4827b09d223140a185ed1bf923162f68f8884f70d7452f8fb106b23b5452041438cd6352c3cd879f0f2202fc2af80d90d86122c058878902860d7437284e90bb6407475e81ef04560cec0db83fb04f513a63cd879f0f22157c27481b7149e16142c38d230b3a2312274c7890f3e1e6c1ac84e91b2616142c38d23118b11c407d8a13118913a654e8a2b0b22052454f414394b6251c1ac8149147902c61ae8ff51246246c5b68bab187a40941ed817d177a0cec06d81ef02860f8c76f80b1163a2c5c37284e88163248c65c8e1b07c605f45b6891d178e24942b686510caa27344c28b2515c61df43bf86190c361b3c70184e90df202c276fcb1916de2c826a5c7d501b1327e780833c8723019c76f40d98f221e7c3cd814b0cd6169406c8f3907221acc0f086450dc223f47fa8f6d128232e449e8bc7157e271c56189f512d22af45588e0316aa16641d98d4a91fb3b147d29006872319ac3cf87910f36157c3cf87910f362afc54c8a4b15862aec55e8ab30dca185c1c887890b220d6447e8ab487233fd448e891b193e23d45d586d5072230f279cc6ab1b4d036606c86b31b4d3cce2cc8ab081b31e443cf879b0cd602fc35580d915853ca65548b5315213c4e1248940961b1c944748f7b120a247420b822b125d205e498893318de32e440b8c8a8a4f2c9c30b8b2d0e4a2ccc7b18a7d0a4e2f1c5864f0f8b9617243fc463595aa2c8c58d8b290e522aac50c89d5071624c44958c6f1756013466c90250f6a386431a402f95ee122c5948b230dca2c6c30b8729143227544c690250f6a38644ab85e90fce2b9c457854d1b2a23a44828dfb009a1d945c5802f05f617247304d95978e23d46ca8b5490cf078443386449c1703b401d4d939bfa251c39487891b263e2449f89410dca31bc65c876704562dba6c9cdfd187a40944a383e507c616947c486e51e2237cc2bb85731e660e646c94df3940226f440749479c162bd2274c91d178e380c4918cb91c36246c5d587a90f4e1d9472183b309d200bc45488ab100a251c5b24de38c6e1c2c6f14bc58c32193a2afc5a51fea2f146f98f0f0f123c4c49e8bc71e521ea43d38f39151e2a3454286170abe3aea79cc2f3069e295c52c8a4f0abe3662794ceb3069e296c3728a589e273fd48128c3d16a60f8c1f28a8f135627b45488a8d1d662a147888591101d3c467218517120e31bc62e4f0f9fea2474491891b178e23d465c8bab204a30f45a98a8f135625844f68a91151a3acc30b8b551c8636526f9caa5155229245538f6914fd356e2c888c8938f37cc54d465b8b4a356c7878ff5123a246c5e38bab0cb6402c5a989c7151d3c3e3c48ee79cce16647314e6794d20d2c5414e6394d60d2c5424d5b9fea26bc4f88aad15362a945548aa714ca29fc2ca86e506962d0c4c98d171fda14d41f483e7101d02fe3358fe7017e0c846ad80411192399c0a4859d144d356e2418f990dca3fd44b289f1154a2924532861706aa2d0c4c98d17123a248c7f68bc716da05f45aa8caf1e6213a46ad490b8d563fca1a0c0811216020c1ae83409c630ebc176839c971f186c5c74e2386aa0d645134df78b3e289a6f9c599153936ae0fb8df29b2b0ec41d983911ab2281a6a0cc89069e36aa644ca8317bf16645424b5d94920d3c53f463588c60f94407414b8c6a023a06cc5a5017e0c840a589e914ea29cc5348a4501b21e241ac8595144e052453640d99246246c5b68bab01b1052e05f8b5d0f120d541ab8a4d144a16540a54b5d817e0c842d2891d1246246c3f58bc717d2217c5b68bab1912328c4fb84f116ba2f7c4f280d914b12f7e1d782ed021a35041aa88d90f6a1edc5f08b991b8a28444e68bde9913248c5b68a9b154a292455383550e66317468b8c8908be176c2c28a9e817f3d5c48e892312361fac5e38b6d175637dc05f8a7514e6298c4f38a44817f02fc5aeca571b2a2c5a05fcb5d0e6602fc5a9810d148d36ae5268599149d365608680be99df0ebc3f84c9f923a2f1c3d48ac2987b3fd43da48858bb62ca45988b2318ca24fc6378884985316445754b0d8cd623a4482891d0c9e1d943c4849106aa2b643598a60937730a43da496388e210ea4a9c1a50c1923f60a48a2c910b)))) (q (q (ReplayFast.packedGroup 6 0x6943d383410b82077430685451e59223e017801d162a2474599804d165a2f1c37985a50dda29f44fb888e8ddb00bc026801d16662c5458f8b2d17ca2f74307866b11861bcc4ee899514420bfc57581a7178e1ea43d3828b0b96368437687f886831ea4047c3a9062d0076047802f009a1af435d8d9f118a277c5858b0f0e5219ac00e87b31a2e24fc63987eb068229c47df83571da10d063358fab048f09ec56f401d8bda15c45898b0b161e1ca44e28a0912fa088c33585a5048e29c41a08a3706ae1e2448e892312362f1c5f48cb916da2eac68587b507b6007454582eb018a239c56f401d8b0a11c41b2897b133a0072473c7290f6a05f41ab82eb1a7a393c63d880f03a2390c41b86f910010d065388571138a28242d2837d034a01240a4812302422a2c7df80bb01e60bac3c4823112360ea45d58b590f6a393c6a283db101e109428382db1cad091e3358adf068224fc63987eb048e09ea1a0c3710bda2c2c58787290f6a0f6c3cf8ca70b0a25ec23a8471133a0d02047c02f009a23140478d9f163a2c6437988e7121637f2492ca390b2e2bc2485c5ed163a2c643358ae10b3a28e40d2890b19221ecc48bc5c11282183465c85330ec9239e6fe8b1d16321bcc2ed8b1d163219ac570859d147206940a48a8d1216239c49e8941178e32e43d387650b8223f6299860c91cf2d4c3cf8aa48287167451c408f918a01340178d9f0d761af4335814311ce23f43c48fb1011e381c520408f96561ca4307866b011d23f659587291759239e026814316561ca430788c5005e367c35d86bd0cd6221447387891f621674520808f82922a541a58a7b11fa24fc4a08cd118de32e4047891517f2117c0f7891691e7081c78648e7809a22140a18b2b005e367c4918b6d122a117c47388f2922f0dc40d28049024612ac06985330a8a1db403482cf0db123f65a9879f1559050e112804d005e367c33588850286245c3c489470b3a0d1451e814915220d2c53b890b11fa1eca48bc91b17561e6c8124143809a2214112802f1b3e19ac0a18789128e16741a28a3d02922a441a58a771216245c47ec93d013223f248bc79f1e51242e3cd8ff4828701341128989142a19ac0a188fd8f362c82479c591102d238e2ce8a3c84e309c40df48c5809a1f5a0b0c16102c60c62442cae5044a2ba240bcaf5044a2be2408c4b50a091f7e69c8f230fb101363ea804c8ddb11042b1887b05f60be43ec404d809a2b122b3cbe517d2159c43d46d986e2077412946c18b3227f2354c5991599196e1b2899d12f64022219c753168e1f6a026c04d086518d637f83b10f51013602686b70af71f546d3455f82ce01a2026c04d0865149e2018401093d135e26b89628a17142c32742a993fa0a9e2c88a00809b1e6c026423985521ed415382b10471084e1ae847508e23c044bd8212813707dc39e809a89d313c431644498b3a2902218c7d513e910b65e38be50dfa262c75242fd8faa2aca13dc59d146d07ce1db8e54811f19ac21e8c81011d013602681f284ef117c06d858a83e71f5455e41a7888e1bf4316404d809a0d0a06cc5131b450136026802f0d8219ac2d28733034e03644ac89e503e61ecc49f8c6f18ba09dc52f87cd149509de3d9893d11ea2f1c49f8cd11cd238d44e18c5716f213b414581570a2233b46d141f38f96176c4f2895914be050c3c48345013223a462e845f0aee16145284143923a248c48d8be5178e2db45d58e351386335462b8c5d090a236414584ed02ae1fba06cccdf0916050c1a7835901b21f345408a2d03e63af40f78a0f1c1d07ce2ed8e1281b30d3c1a2827703e627b406c8a1c84ef1ccc3d98ebd127e089c6688c6f1c6a346413d8ac283e70d3c1a2873319be122c2d281f3085a23a449e8c5d11b20bf446e88e311e609da216c345069e07cc2d28be5178e2e84216827b152910b64e1891719aa315c276856902ae36b213bc5170aee09dc1568b731ab210bc23584c31116225213bc517006e05f403c8809110e225c1f5827708d6204421783990db10bf65b782271c6a09ec68c41f395862a0406cc0d901332f945e3809882871f2c3c4891b1756248c5b68c5d123a1ccc5d281f71a2e07cc0a142778a2e15ec218846a83e723640be83db0a2e2f945d081f303f207dc0f787330dd609dc17e89ed071f0d7419d42fd82fa145c47a81f303f207dc01a86cf00f23604443887b07d60bec1cc8d1b085e2dca13bc03505fe169413b89f5169509de47a8bc7006a360443d8277071e315c56142779116212c13b41438f1224745e38be50e662ba44fe89c319aa13b40a141a7805e295402686c10cd616942458adf034e0d6451b82fd16de3b2c34e42fd91de2db44388923048d069e4e28a0912fa1ccc66f87891a2e248c48d8b6d175631747988dfb11b2145c0be8809112e069c5c5880e834f2b7c003859108d501363e5804c830306040ad81a684ef0bf400384c30da61b6437682aa809b1f5402641438f12246c5d5892316da345c32787b50d9e10a4435844881b323a448e893d16de1e2446c81ef068a3322058c1cb1c690136561802f009a3e0455c8a4b085a299a026c02f0cd63e3c48e8be5157a1e7c55c8e5f1c6900be335879b0f3e1e440178b1f16622ccc593804d165a3d8c29380b10d66078456c80d916aa2b141d489ee81b31c9440b40b18f36) (ReplayFast.packedGroup 6 0x95c15d8220827b0c5c0f184a481ab292c5e78a80807312e406a8d190fa61f2455d8ab30c2e00e43cd8fe08073176c2f882ff07a61dfc2f787d1158a3ad4020893f127a1ae44328bc70c121814303824d15860bfc1d788e30dc218f431f845316c2113c0e081df03aa12c41868069007202ec09e816a849b183c55c40d5875612e42f885db01aa2a7c7b38aaf153a1f2412649db8e523072126cd59155a0bfc3e88aa9049a1ca435787b3127e20544e98e5113b5307633a8c1c81ab12e42f885db0fa62acc55a854d0fa203545624ec7984e26d206ac0d51d693a663928ae2897300b458d8e990c2e12e274cce990f9e00b455582ed15ee2b9c2a6881312563b1c3cd8eca9d9f0b7c0ef8d909d970bfc1c54ec78faa3a62762c51b0a1a1daa434c54910d13a660168ac0970f1bdc0e68b8682971b940a549439c06250a3a7c4070e9d34061e58e98979f19dc7c149ef8a9e3b3a485c75912150f1e1e38bce926f23ec49b496b91f634023aec96513dd0b5e04a82d6830f061c3ae474f8e9e25aa338c66f0909000e17f800283f7186c0fd409b8ce2026a75dc01b1e3d39a630b8f309b5f0d8476a49ff85da27fa6bbc2191aed1b6616f86d89217191c4854c2585da30926bac2191ae9036627080d89b4713846d14437886e36ba02fc29d00bd36461be8d9083f71cb40fd865099f31cac5a547358e6a07fc7bd4a0b814a3f02016c7c9005919063d686410015276e2c98a2a805b00b450587c30fa61e342c387d1068a036c4ed83630f362b147fa8a9919f2396e49f8c7313d62a024edca0b005a1e341a287d10fa61f0c4ed8d2306da1e6c7f38fc914fa2abc1768e5a93b7282c2c380db005a1e343e987c30f360d1456289db1531396e5758a7d155e290c7b18e5a93b7276c5408fd118ea27aa33ece690cfa19d452d4e6995a619dc5264e5f9c6e078412d825705b60882505c7d3141539560f090069c6f076c6f34e078e520f843da893d10be2f1c49f83af0fe2172c2e48e0694172b0c0168a0b18162a643e187d115762acc55a8a81158a35b42a682f316a624f46cc8e2b8f362af2505c02d1c56394455a8a0b1456164c54e4a0b8f8600b47158e51156a1f445058a6b0b26289a505ce511c6e282c5754e379d8e0102715c7d10f862a642d28f8115762afc559896913ea2ad45408a67158a35b42a689db19f21fc449f893d0b9617245e3885f1c0f342c4fb87f910462124703490d908e2432710c1db16fd387e1bd89089aff07046bf4e1387062422703cc7305e633ec40a839d1b620a140ff8e769be70d245164885956a164c516415d910a2b7a06accdb127902d605a815d01a937561c1878c9b272ac42cd8a2c805b00743e4802c9af729c40208b149ac72b3c2c78ae097bb163c578402d805a00741d5c7d3157500b600e87c3005a00741d586b117ba23b63e988ec9abf338c5624d598b1e2a6a6a5cf99165934ae59587291665329e587872916292e8628187209417164c521491f994e2c52485cff50e4a2c9a016c90b005923462cd8a40805b00b43cd801d07561ac45ee866b11a2256c7fa87d30b0a117c48f8abd19162db44a08f6c923f2c8452d8a911f0a3ca2468c01d005a0eac35886af17ba0d8c6918a0b1426078c6f880fb1a460d8c3e98fc71dd23bac18c402d803a0eac3578e2b0f3600741d586b10d5e2f7433585a5123e23440168ac915a2185c5d0402d805a34663e98a989897147c27982e6805b3fd40168d4b1a322bcc6258c711a55346668c8cc89a971b94664c7d3157900b65548b210c2e00b248fc91f12b71f4c562491f9fea332448f896d136e27e45638a9b15922b442a686170dca052c3da895707b6365440f88e91ac5247e6648ff512b6247c54f8975137a2b6c5288af30c2e34ac49f893d1282052c63788f51972154c2a88c5d1bf6272c37387e108c622842614d2b8f661ed470c8f1107ca37ca48fc91f0b1e2a7248fc91f1a33185c66c88e916da2f1c47a894116aa388436a495b8dca256a682c37b01a6068479a4a0b86c6282a676ce25124d337e2228ad887570eac7a7801c92171f0c00e43ab92160eac00e4cc995ea2b942c78ad2921700743e1890a990334143d3490b803a2f744854bfb849a2aba485c7d3157e0894562402d94b62a44485802c849b09345544bf9837200f25eec7d10039282e6918a0a975b24c43d4457f8afe2a725d0ca4d15a22b1c54d8a830a9a387c4f34b47868e29e258bcc6f0ca92c366af8af68b772acc5338c7b145913b60f085ba89d313b42744a1b8c32112a4e5c617139527be4f88da0830b06140c6812093870bcc54049bf95721e9c3798abe93173c642c3431f86e2074c18f490b9ef2242c548495985be109200ec797003924a6574859315f1242e179887a91cf0d5449448e39f021ea2462c0ef0075230e2fd80ef0b0d223e2a284aa8ddb011435dc8af10ba0b522b0ca390b3a2b820d7c607095506265328357145501360698d2a803b1e4400e402f91c62b9200ec01d009a00bc6cf866b111e1e240d78a7d03120d5c1a0ca4302923f7a0d7c04d005e367c00e9023009a00bc35d8d9f003a223c33587d70f121af457583df0b221bb4474834515f63b5454b8b2d162a2ccc3798b1f0c1e27744ca848b0cd60d044988cd111862f742b08441102a06bc19282f70ca22fec3ee8a1a8683)) (q (ReplayFast.packedGroup 6 0x3e8c079837d0092326c0699053089a38940e988f31cae17d4244424f80920df408384a301da17540698111049e1ae435b86b301d6397a127c3cd08462d6c71281dd049e01a4212844d1e0211bc3de45d586fa069464d44a386fa01247cd81070d721acc35b80eb06fa01240c681991936034c82980670bf6128c44785d51cbf1f1c0ae8d9f1b83164440b488f831e18322fdc18d20a617ec712844d111d17ee0c69053031e1acc00d8488895f153c2a68aec89131514255854b0c19108e0e983cd1e8d041e075837d0092041c04480f301e2397c211801b1b81108e1be81070332326c06980f301d603c402480891c1a05ac0ee854500d1041e075837d0092041c64d90490912395c23a846f208e005c076822108460962244d04901d60df402482db1b2209640e9820d091203bc23885830bf5041e075837d0092033c0698111209a389479584af08de11c472b810705b63ba2826c01b03a638dc4a48013208e11d46df4f2b9c4a1134766806905be4132075c37d00921a9c82880eb1cae11dc82484b1019e148c5fa8bed020d03ae353837d00923cac075818d0332020464d847301a612c425784fb20a73b344ac8068a0a3083c16d8258a09f11dc29d84aca09b412c12c842506720882825c08b010e0b6c12c8bbb084941261be8049193612c4257819f09f63c6e7668f1b00d11226110808b010e122240bc81715f5411e01d81070413074c10482568913122400c8106823303ac0cc81188ea733f41088da4817b0d5c17880bc86032f9471a81c50ea62f1c3088cd518ae13a418083b710f61ff42ad8daca08b1a6431e50438a9e2c22820c0ef1e0a19a21bfc37f158927fe55589ff14f140fe3cb83de99bf2bac66f8b149fcb3f94573503d83c618fa4a2c69b128940ee482876ea07316445a18af0a06f292c1ac8a2ca06b01143b248618df22182819c7c70f822b0a619cc33065940be34a865e874304d40d683a09e1f380c7878942837b06f410d501f9b2206e41105015950e0d2c536500b95220d2c53b5007826a0e82320c1e10c82401a804c1e106ee0c5a7f9c2111e2d3eee0788fba9fdb16444de4fd58d161a3452649ad83622ca47ea8b0e836326b40d88a5c9f433e645948b0f0d0a2b4a7cccfa11f322b527f2cad5088a2c427d0c67f1f410936024824c9fc72e040ef80689f5b3eb4567868516153e163538f849f6f3edc567868b1631305e56d8ae5158e305c5704fe18aba1e2216ec36b00920b727edc9e91c2a27927eac68714b53f4652f86f314b53afe5898bfd16393a0e3598ebe9beb37d47418a269f9b1a6478c427586fa09d27e4c1db0c892ede5db87889f8f2c943088b129f8711cc21d4fbd809612b27ddc36106793ede339867915a53eb6337867915993ea63398fa89f570ddc74e4fa98d162b3a7d3cb1314f633fc52f4fa58a4a22b431e8cc109f13e863458acc9f331a04588429f965619fc589424585be1094122829e9f2b083c78b4f8b88e612a27c2c20f0cc5376e6ed80809b871a0c71344558e96370a0f2cb7f1a2a079403384548873149421c85289dcb3b944934f8395523044548492186f6248261fcc3f0025324e64987b29f0314ac297865e9efb1bcc55c4f6b857e0aec33042c585820b143304d8d9b1a2b927b4cd6715893d9e569872715a135a66b48b148cbb19743bd43818702248223ec47d08753d962948bbb11c219827b0c2cb0ea93c4e39386e30c221b4e3698f130f6900f601e803f0cc93d7e53882eb15153d76332865f05921d526c6c72715c514a63328d8d0cbd149629485250cbd00e6330852d0cc900b601c85ed0f3e00b27adcf3114813d5630b86d49e9b114c2544885910a2aca7a1c7290ff53ce63db8c270f51234657488d115ad00e63c2879f007117c65518aa5155e2aa41128aac807300e42f84f358dca407227ccf190c7a13e40344817902e2bc24fdc2eb13f53cc651c8a3d044a28da2fec5fd15753c8e08a860c9e3f19d420c4f198c860a6c31e4f0d952e193454643838b2628a2121c38304853c2659686f3162939ce5398a7d14f639cc53849cd86ea1e324c2c985139a28445b34eeb92fa27145048b668a07140c38f4c7b869231ea75ac0f506de3ad468842dd85ba3ba610682589dbf07e45254ed581fa395a768c37b0f1919f633e8b1914ae1a3c5674de18802378220cc41918b93b2e0ef863e908b03d44224eb597760cfa601cc030f5537e61c089089ab30bdc3f0415d82ba2b82674c7111a05330603280630e3d301e03181e317010de635883791d392f161e28de90632078c0698068801f1914007863e88cf119c5e247f38fe61fe401081c704812f3e1b6824296c31ae46ea49db88be12a240bc81715dd19366fc8a9482bb057457545f18fa62a645338bcf0f922aec4ed86170be20d8c484864d1562163c3cd8af28c9b1e6c7bb45f193b61f440168b6115662ad42f88ac30c16176c75a893d10be2f1c49f88b918e61dfc674861b0c3225a44d989f515022afc32680e50fb21f844a185c90b961ff2326c77d0b02193473b49db96c200b42ed87d11d6a24fc6378c0706c624244ed8c1d9562163c55a49db95b62b944ed8ac6980f00b42ed8b6115662ad42a684b915012f3e55d87c90fa2301c5b045fd8bfa2ae25b0c02d0be22b1225cc2f319810f4e3598e9c849b078471b816b84b6) (q (ReplayFast.packedGroup 6 0x144c1328851113e01e42f280d882c303f407a80fb0672086410b8d750026020478d865f205e3c0c1c8843b10fe131c766806902c2109278dc0130a5e16126bbca0f01ea0b646bb4ce98d5633a2092cbc710ee1eac2da83a9024a0e9a785c41d0ef53b6e2e18a4e8523291461c8345185a0d5c3ea8f0b144a34440db40ed884a3c6c0318291074e1e7c16c8edb01da051278dc87f06753c2e1fe83f114c201045244c798e4e32622fdc5fb0cbd31c66388c789c43006c710482b905616ca77dc63d08a201a2774c29705c93b9606983610631034606880808e2f1c5c81e449d893a3cf275cc37b1bbd395e15e83169ba7097436f4d1d83761b7a5fcc36b1e15005e00d801717f2196431f472b9ba61e9a285c66d0e56142c3b24ced8c1e1854101443f8fba10fc5b245a78e92169a642c36517ed103e044808b081d31ee5698ad7159a08945674b978e5236da4a5c2eb18f51cf639e83e30f691c763cd81270dbd1b6630c8d1c859b004c10a8eb90e960b32279c5f91295116e10a8b970cc10f2623f8e988713162436c858483cf17e42c381838306183207fc6e3157102ce05f8d1f1cae16242c285db031e17b42fa85f70166004c07f8e971b9619ac34f87230e963d840a0834506ba2b043c4891b1756079c2ce87b315d5079e68b8a42816702fc77286a71cae347c2c28589031e006464280fb002e1eb42ed80db01662c4451f8ae7160a2a4c52e834d03ce2cc45948b2f0de6170c7178c9112621c9c6398b2313d61e7455541e799da1f3c1c440b3817e3b943538d1f1cae162407d8c090cd616140c780190166321438e80170f12247448d8bc717560f242c4804b0b0a063c00c80b3002e1eb418e81e700ce116c0d743c9809616142c4818f0f5a176c1d48ced07120c3c7f483cd077a0f247748efd0cd2086c654808b0dbe13cc21b84aa9dd3273c7dc8b329dcb395c68f8e998d72161274aca431e722902642c69f1d2d1c7668f8e570b1202fc2c2818f0e3a1eb634c8e968e3b005c05f8e570f5a0a6c74c8e5f0d4e1c7428084fd09511eb66428d1f1cae162405980171d2a397c38c87ad06393a5607d8017071212b2642c0171a3e395c2c48585031e02fc74a804b1d2e1a6474c8ee50a023212772c0b31fd13a6614d81e69d2f3e042944e95802e0dc43e78e5f0e323a4e34d8e9c9cbf347c72b85890b0a063c77e8669041e36e272bcd1f08f202fe05f8a3f15ce166c56a4d879e522cb257ecd8715f9382647d897c980330042b74e058e9237b63a5801287eb0fd40094ddd830a2eea6c8c66100721d526c3c67f160533860c88ce09ad31c9c5944d0d8f9e1c62681c9bd140225d457c8afb153e2bd403d8aec992b1e9c2ef8ec698fb2bac2e18b088e8b1d1c3a2801298d736e42c64c4383f2195a1b6cb2f19262cc20b9c36d02e5304656f867f15c92ffe148809c97972c645488bff14b52eb654f82f3150d2e2e1b08d1096eb2aec5adc67b1495288e2fc80128afb2eac5ac89b50afa27aa00ac0490029249e0dc821a9227153c730403f88e200fa470c6b31f5506367f9803d04222d04470818d067d180630085ff00250ad63d982b50f6d102654b8db7150d0216204801281073a645724081810a020c040801281631a1c058490f8b921bbc3d3488f981e1cec28b865481c3246c5ac81f9069e248c5b6867b0ca21dfc198832d02f2186432a8dfb17a6165407080e517161f647028daa8f7b16dc27287a6893f33ec1418266802b152435b84b080273254008c49f00260054008890f0b222dd4489477388f2162a0b4c1690bb103be23c8dbf0036197c3328b51059236e201fc04906ee03cc077904d007d1d4629184b08deb03cc0778c3f00751b662c1818f0a511ae67c08529031e162232ec47918fa37742918f5c8c172e4c2fdce970cc917566158d8701e63bea01ecb4108fe084434d80391fe63a5401e8cf71d263b522a3cbcb0f1114ee50287971441001e00380a513de056426ec513098912be46a8bac895b249c0598ee488df11bc2578ada8947182c54c446f895e3432231cac308c3170c55944298c163042211c1f908c61cac32a43ff8f4e1eac272814d1d55023637a808c87ab2a5c58f81f911610af60f18068853308445ca429383961a0c37988d484a711842318b4c849f10a423542459ad2247a0f5cbf516820fec470411980d22f44681411180920df482882e31e5e3644511819902220a6c1498299030a0912088c04901d60b8c1be8f2f1b22082c0888c4320a201a40f5811917f211cc22784ad0ee63c8208cc37d019a0462088c06500ce151c0f584530e261974256410786fa012480f825881d734843e7811101d6093c07980ef094603d41be8049020e0af416d82c704a61b640e98069007611342678962857b1e74208410787fe395c23a842281d7044408380eb049e1acc07980ef0d6e0df40248719057a00ec23781d31c123e8c1ea88f31cae1f1c3a88dec884717fc2c242bd8946093c07a80eb020e1ae400e86b30092006c238842309561134766806903ba1b6415e822089470df4069819f1935108e704843b09e6147c26e4111849e03cc077837d0092108c237847109561514088448996522c6c2b68b2282230df40888c9b033e3c6a088c37d01a60444829446f8076074c4798e5708ea12ac29d8c6a8847069412781070d66) (ReplayFast.packedGroup 6 0x88c3118ae70f5e19ac06c838d131a275432380a10cca197c5a081ef041e1c8c5498b5305e60f8449f893d0ff631cc5e383451cee3a7406d813f164631341c58d610b1a1e4457b8b051c2e039430f87d911e2163c349413f8f1e1e6c597862108250286573866b01b20e34050878f0f3611540df8b2f160a188409f8a9307c2085474e8a7908260ebc498892b10ca2eac4fd8029136a28fc57b85db1bfe3bd210ac66b042a28fc1be8ac0842b06fc0848e5e827f1d4c1b58e5e8143191c111862315ce19ac06c898d13aa2ca45918727027e122c23c869315ee23c42a680a115261d4c1b58f86814320e4239847704460bcc1f08b53127e31cc6b088150c3e1f6413580a1068a3a0c0ea820b0942095a09fcb2916461c9c323822315ce1ebc33580d9071a26344ea813f1fae15c423f821516fe028454981c103c20bcc1f08b5314f224fc49e886518e635845e3885f10ee252c1c58791160a153c66d861f0fba206c41d827f01d239dc0f782030542364213fc5e5025e1b42135c6470f5e30cc3fd87550542080a10acb2915aa1a3c52e867516363e843358bf5042a00f42968f60837f0754105863f0dba06fa12ec3650ea5085658d866b0d1e2fac3324129939616a43d340d995561e7c582879d16461e645988793165e26344ea8b2914322b9c3108caf0a9e24c4499892b18de09245d58b4f15ee0364094866b18ca0c542ed85e30bca0f6c10a8a9315820f9c5a5825d15aa19d43478b1b14ba3aec47c8a7905d620546b0861f0fba0f24050425d8f3a2c8c3cc8b3116a22c6c2c2861708be204c1958538842b1e4c597879d16461b943cc8b310e4e085456a8b511636161c2c28f550cee03f423a847104ba29740098f5b01ad085633a868f163600f452e412995561e74591879f0f322cc43c98b2f0c4232bc4958bab18ca2aac3cc8b310f3e176c3c98b2f0c421e745918caf0e4e1b94640812915aa24ac5d58315092a1e4c597879f0c421e745918caf126231bc3cc8b3115ce2c142a788b50e4e1b946408ad50922317458d892b17562d3c57b898d13aa28642b780bf0b0a161c07a8dff090211fc5498013118a09ac75d82150eee297453c80c91f4504a6555879d16461e7c582879916621e4c5978621195e24ac5d58b4f15ee24c463781290bb62d442c28771163504a6555879d16461e7c3cc8b310f262cbc310880681b32aac3ce8b2316521e7c582879916621e4c5978621195e24ac5d58b4f15ee214c4998249197224c46688ae70dca1c9c4c689d514322c4424c8c470c222de456a84bb09822e3c317862d0ece06b4140827f0546214406c88010fc604a40ac4b8f8f321e4c6cf84790f3a19ac7ae8f8116a12e1e3938d94962f1dfc5c7450b8c1e142a4cec785021910a61908428827f006c78e413b8cda2e1a040c13b010104e609c808081f704fc04040d781f60202066c0cd0101033e06780808143028404040198032035a0a2c0190289232676d8a528e13118c55b46b196861e2433d8a5a8cfb14fc23a84a887571f4c442437f8e121f4c56186e10e061e6c1b186b10f861f4c3848bcf0f1a0dfc3ce84a3162d0da6537804115410d8e38487c306c61c0c1b4879d1fcd0da61b18e65203e3dcc381867d11920eac4ce890906d22afa4cec79b0e061b840208e5312120da44ce8bdc9aff35fc2b74bdd943e012c5ee4e538a9e32363ce8aa097bb1ca43578a1f12120da45168ab7018e170c7178c81126214cc45a8e53096523263e183630e061e74464467d81521c0c33e89a9203e3dcc3cd8b9d0dc240bc11985c31c5e24c4499892b18de32e45d58bdd00820544646879d14913236394900497bb2b3c51c81a1191a2f72802c3211c361d9c16883ab110f0eb402089bb0f6605f41f5888700f200dc802502f8b361f4c558501f8f86256a7b9c7d31ee53e8e1f387a71902324449985370d9632e46f28b64994336dc2328ca0891b19f455f848d158a2b0c58bcd6d156e118c4dd448d9f462b0c5628abb156e1ca45598a4b15022ac42318e2f03f23204498848d162d3e8e5618a67158a2aec3948ab7156626cc4b48a4b15023d0c2318e2f0cee0f9c17581f9068e32447308c811262186c30c86cb116a31cc3ee856f014622c27b9c7030e120d8c3e186e10f361e746a58ac515863dfc25188c90f523e8c79b892b0e523dca7a1cab70a9e2aca1b1c7c306c5378e5168a4b069a2a023bbc1db037d0d8e3ce836286f3177c55a43759c5e2aca1b1c7090f361c0c370837906c6378c3c64363868a0dd41b184a3158a2b0c7d18fe90eee170c55b47778eee3d0a7f4cf3715c13e8e6b689ba933b19dc52544d7889e135a4bdc97b133a02023bace1905a21dd27cdc59113f93e2e3b2876b0cee0b527a1ca9d15ca2bac2bf8a8515c20bcc7a14f5b83aa3d4a75ac44f1f1533de009874916f5158e3be87a70ac618b21b7c36f1a462d1475a897b19ed3ad65a284811a46064475a4ef19dfe0fec3328e9706723bc2782c3cb084933de782858319ed3d1e0c88f649b5336a43194df39be62a02263c4c717d93cf63e98d669e5f1e5c4ad4f2b88fe197a794c7c315893c867ad8a429147183c4514df39be6299a78dca530a9e293a2bfc57f15d53c0e52482ed148902e605c808081ef2abc1768a7c807703dc01d489fa0862baa263c6a308f22d44297838881b3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x128c5628ac3044e0dfc04f837b062d027e1d483d703c6354414a8ffb0dbe1c8c04f42e986f603d45ea8a0f081e3772166ceb904861f241bd8151059a03d461b409f8e12027a166c02d0f3a2b0c113c70901ab2aec55e8deb01a907663e487d31586045476887c903b219ac1bd87d302a22ae4559879f0e121bcc3cf87a71262334445a8ab11e8611146b7852f0add079e2e18e2683b30454768866b0f920dec0a887c31a32076435f802d02ba079478682f303ce2ccc58a8ad9163e2c2437988a283cf07643e487d31825079642284ba83b31f4c3e18ac5022a3b4435289a906de1f2468c866b06f61f4c0a88ab91562292c5408ac315661bcc22281e719a222d463981e50c5a27ac3be81d883cf2b0c498893f0f4e2d4c384879b1acd0796559844519a222d46398d6f0c5a089c3be8e7703b3036c5f3811f0e1231a208ac7c9022a1f0c0ec87d303ca1a9410f41e5822a1f0c0f28d191fce2b14020886883cb076408a86bf06de19ac0a88ac31e522a0455c8ab11496299c37983470f3a27d44b489b31496299c6b38abd03960bac2198cb503ce12ba0ecc7d30f922b0c3e181150fa61f243c68e5102a237540ec8ab9068a2b1454086891562299c0f282eb13ea25a44d98a4b0f3a072c6b38abd095e38d421981e7876e23745f28bab120a2efc81687650dce0f9c50141e59efa2b0a0ecc34502a234644e984a31fce076447186f31af507664988bc710ca261c5df8ac4822b16f43c681510486394424683c91d3212044d281150f921f4c4d487c303ca2dfc48c81d903720ba4663878b03ce3d9416687a116ee18242c1811b133621640b283a696ef3c8c2c3478b96fe076430288eb0b0e37fc31e89fb059a140a08ac5ed17ce0454306833711d63c62246c7c90fa61f0c24645bd848626a40a887c90fa61e2c61b80f50f861a5c246c02d091a2dac3ce85bd15852dae6af8d1896cf171c3fe472d8e5a33e2511ca890b862a124fdc2cb1f69269662082e692932b845718ac70cea305a434ca7114ee1bcc43488e30fa621a453c8a7714e21bcc3d78e7314d638bc53785391d2121a649887eb14e229dc52286830f5e39cc7328a790f123d5c7c78e230fc703d46368c2b135100fe3f19018802311c423a8049007e047c09080cf0336074c4a4801084130124104854910d212cc21a80cf1c16047a4a5c5f91af90cae195887a926b1bc469d88d90fde3172478c5c719950ce619c8668907717d4511480b98c23cac06b880a9073035c2c4480b8cc6086463545418a8212c23f1c7d513491dde2c4858501e63a5a37ac47f09021bd23b8c3f907f6004a3aacf0117151cee5428e2f15111b763fc808d039a18ca2bccc0f0e7615e2368cda5067505be0b780928d270d2c1758d448d030bac1a583b716d6151a312ca9906423464555834b06a22d7453280eb1455159e2f38bda8a7311e480b452f8382314a116c1c5045a0fda289c6810dee07246b744bb941e348c1068db881df2ec402586a301dd10fe2fc80f30ee5104e3b3876b0d160112206c42d0ce22d9a1e8c5db0b0632943d942818d3607ac725427f85e2030c185422d8efa1e042b341b19b0a18bc31681c5087d05860bb817d171904fe4fb8e3d1c61028656080a10f8e2cc206cc44f1f85028633580d916522b9c0508b111f422cd40d8813f15ee0584549825d158105862a682f307c20584582879b0f222c8c59787270c22052c3da41619c2e00a43088625127a2c8c5e3878f1c5e2cba09fc47917da0a645ca8723152607bc5a9893f18e6321c73b40a195ce1ebc33580d91652028452e86770d1e2c6c56a813f02c21e3c38b8b2302321c9c032822d15260f845a9893f18e609fc57b84790bf6199471b81ef1cf509fe2c98a3f094a2b02116cad50e2e04641e88ee50165062e23c8e9882c319ac3d780a11652297433b8b1b0d1e2b5409f8ae701b22cbc0b0879b160a18841168a9303162bdc560835d1c6e09fc391865f1cd611dc2398b7b1e02376a13fcde703c638dc2ef854f1b6e324c49e83a910ee02cc18c85b3094a033c25a84531f8508b6597866b04fe08b4560427f8e461d6c6e38c9515ed08b61f089bb0dc202cc31f863d042b078c22984a482c32cbc33587af01422ca452e867716361a3c56a813f15ce03641c6898d13aa286459187a11f4a1c9c372816115260bcc1f08b53137624fc49e85c118e635845e38b551e1e0ea410a8f5d08f22bdc2a6814b0c3e1f640728e77045a27aa10ac089011610347c08927171216fa0b0c0d916522c8c39386e515820e341ae8161067e2ef410c83db1e020fec5bd87b5137614bc49e85c10b7e2f1c74f8ef316a905861ae8de703c61ebc0b08337201a085423b80131e02050210ad00d0cbe3d743d685230b7e254c641416186ba11e40b08664831711e43328bed0592317c67b86db01fa338431f863d0b1a0cf4188844f031602e209fcfef01b1028657380d9071a26344ea8b291432028458d87290cea2b5410a878f0f362cbc58286210a9e2b041358a79027e0bb41d78931126a1fc4649809f102a2a4c2f183db0c32186c1b28c55067a1f7406d880a84d70dc41e94215842a0f4c1b88ac0842b2c6c591861716521ca406c838d131a275450c8a7905da403c597838b0dca0ebc498893312562ddc40a82491756098c6c089cb204a30f42898c548143) (ReplayFast.packedGroup 6 0x13c46858b550756217c17687e5100201c4414883710a221ec0e88603015e0f8a270c171004a2f1c4fb86f3075e1eac2788d0b16aa0eac42f8be905da07cc78788011046212441b8603068e0c241aa81d1000a0f8e0d68f90868f2f1c0f983af0f5627dc42f82ed0aca030c43d813502ea13820b8cbc7075e18a43d589f709e2342c5aa83ab10be2fa417682ff19ae0c341a2835506ae008c0aa82910fca20043fe8829103221441a38565018621ec27083db050a27747e58cfd02e22c7a142c3e307ca0a1480344e19c62305427082848ba32f1c1d784d90c521d643d589f709e2342c5aa83ab10be2fa417685a511a6171c3108aeb12e226e43f288010ffa206442880030a76335c1868357068d14ee5e383af0f56171c4fb84f10756217c176853b0ba118a65e383af0f461e5c3e387090f55182e0e18e308c132c0c4698ae48c070ebc176839f184a0ab40e145d180e221ea2dec9d5131a2d3229dc5af0ab606b46124071851a3be403844e59f023d1a270c073026913663e984d9178e0ebc3e88abf16aa38aa26cc23301522f1c1d788d287570eac4fe44bb8fa2286225bc7d3143112be37987d5142910a62ca8a0087572f1c65183ab07ef039c50c43ab8b8628145f483af05da16744f083ab0a9a1594500830902920d2c4f643ab87560bb41d785c30b3a27845028be907ee030c184834b13da0a9e0a482a687ef0bb443d8bc713ee01b4035805110be0fdc413884d026a0a1461243f785da21ec4f28999129a014c5f483af106a01c466b834b13ea27b425787e10c360fdc21444af8c261864214ca0905022832038c62900e10eae5e385c30a7627dc3c2806d00d6014442f8be9075e0bb41aa810d061238c460a80c30aca04d443d8829109e0a12188c5c70a8d077e03380630bb107765b284e509de04cc2b7416b941e25fc68840b78f2e02dc57d8b2d001e2c547978b31003a170419b85d116662bac2ce859914862b640a4816b1f962d220b5c04903ba0ddc008816b003636fa05bc7971e5e02da007c797001e1744599400f895e1e5c2148b1f096e00b43cb8b2d062217045988b43066e24740ef8bc70756003a25bc797165a0c442e0895b14c22cc4497891d178e32bc3cd8b26895f1f547d944298f2e2bac7978b310b22166457d853915b10eee7e78aea87571b843d343839f960e12188c797070a1e5c1c1831114f90e164ad8b3087070e0c0f1833687070d1418b805f001d0de654b8341869e2982188c79705fe0d5c1a08fca861f2e8c3b742f98c7a3c6438f42c988d6144428b85b2858b185415ac2f910250a560e5868d06aa0eec14a828719e21fca113c14120220cf210dc77112bd065e377893482d3184c09885191b0a12dc5a540ef82d2005c49080ef0755058e0b187b282d31f4c00b8c1312b504e611286f31e6e1e9a08bc5b50de61e9c4958bab126222d43d987b7056a1cbc0ba8b4b1116045c27084410989045e6e1856f014a361200bc7d312b6005c25d87c90272005c08b8909070a012c4ad8f3d02d200b45338ac306422afc55e8ab71566170c3728caf126224ac6378bab13ea292c55d86771cd2221a06acc271c5d005e08b804b002e035401681691109035600b86af0f92302c08b804b027205a40cb80d5158612bc58141979586089c57240d59586170c06a8abe82d31abc32e416386f22ada09cc1171109041658085c315c5005e35787c918160b2408b8de312b61e7408281db0c7e116c5ce8cf71f3e065c00b86af03b618fc3cd86e10c86006c68c849d0c1a1b6c2ed8cc713ae07bc49f893d18e62f1c56184290e75041635787c918161e742518d19022e012c21b82c91212256c3cd860b08e611e423b816302d20c7408281e300d204e4009874b058a331c38e81ef0dc22ad456187091bc62acc3d3893118e610a41c14169862203445ce863e820b378c05c80db020a021c10d8e8f0e46396c7b6416392b60ea418781690c8618fc24e86e1173a058c30685db1e7224a474a44378a8a114c25943639a622b6a164c79d022e0d8c357863f0c7a078c0ed82c908a6012c26c84370dbe1c7428f84b0886f14b43a842c9805a256c21b879d1a3216f426c86df05920b2c30144d99a32256c65484d90c07207c6f184a314962a0455d8d6d19d516f63ab8d1c822f387c08b44bb8f3a12ea00bc60b0cca2e4c36d80168b0710fc3a48f06822f1f2408b879d16d50b9617280670e390aee15d84248a5f170c2ef8c928703022c0438602822f02a408b83810fa6256c0a880a9022e287c70984af12422adc3cf84bb99c63462257c02d044d0e06583802d0f3e24845b08fe6822f256c0a88cc91e9e170c657892b17562d3c08b8a1f02a22d846fc80d4822f1abc1c08ddf156a11e432e8f5d022e3e0445944998c8606e468a448d96061c9c58044338fa61f0c7b4440f92162c7a1ebcd2b16390dfe34b863c86f71c9c6ab436f95a6165459443478196001450542e98e5e178c68b42cd858a39c43bd42958dee2d5a121c47916a21a6435c41d9985603cc3d68584822b2cac24c8b24813f0454768866b0f920dec3e981510f86076431182431d7234144d4802d059a0ba45628ac3044e30dc04f81db03c618e44628069099e10ec22f8d6b1eda24fc6378abb0caa3b7c540409f82a21f4c08a87c903b2090c75c8d05005a26a416687c305d2)) (q (ReplayFast.packedGroup 6 0x27b44fa89e1180a03d42144237835a27e434881190382014c037805500da01440358127130a02540488237142a1c9c70d89071206210c5d58d7304760c541a2834f03de0f6c19d89ec846f06b44fc8691023207041a0869502320d141aa834f06b227a44f689f513c2078c0ed82d9094a1d1462087110cbe3c2c31e8319086a033a0d6c1ad0446046411b87d10d3219945c187450e8e06e4493828d01fa31aa11bc1c104460a9c11b8a18854f285434c868d012a0244332865f03de1c8c11d829b921a386a0d6c22308f228040d689fd046e164450c42378f86005a0f4c095012235cc11d8345069e07bc4f6829b13e906b625d84790551046608c89e901ce28640f48a1d13fa014c037805500da01440358127130a02c45048355046e285415381ac81630d540e5868701622fc46b942a78b3a16444f08a01050b10fc3a28dc6846f025404b868d0dca08da0f4c0e7143204644f4835503d219ac1878a1500a601bc02a806d00a201ac0938985050a0a9a0f4c1e9142a0c3e1aa805300de0154036805100d61c3c77581cb0d0e0d02153c06f00da01ac02a805100a63bac70a8bf1196904661fb8119069e0d644f689f513c205d67cd86c1140236bc4fc41198f0a014c037805500da01440358127130a0254048830f0d8227e40ba8a1d02323bac34386110a2a24744918bd3047e02cc0f786c113f23e6c5008a0f13fa27b429c8a050a9e21ec17989f10ebe27d208cc0b30d32034c38b811882eb1b044fc8f9b1402049c18e89fd0a7210fc50285c302ea371c34c8745054e28520bac05300de0154036805100d605d4775431d8f0a02ca187c785061e19ac3438a090166379c1b989f4861f049c1878a1d063a0f344fa430f80a601bc02a806d00a201ac4c28789123a2f1c18e83a918ae1ea45aa8a090dc2353c50a4175807e1a1c647412782ea049c4fa89cd1432086450c89fd0166164450084790b062fb2153c095012e1a34153892f0382248c31f8cb90e350a6e3b8833a846f0c3c4974127824e28544f4817501ce28640f4c3550d1a24bc0f4892303de32e41a3866083d3025404883551c65049e09381e91aa628220f6c3550a2907a64f48205143a07a40f781ed10820eac1bf41ed83960254048823706aa12ea0f4c1750785049e4f48175044601bc036806b00aa014402981c11232049c77581e903da06e4033829b06de28543a0871d0cc50dbe1028a1d02ea025404b86f30d060dbc50c86610e461da448284d906ff1e744f84127844624644f48175024e0dfc6eb8a1486ff27a41118919024e07040ba836f14320dfc24c86db0cc1049e0e0863b02ea049c50a836f1432088c3ca879d12b601044f8436f86aa0a9a093c7410f361b7c27a81271a910a9e34682a7125d0d063c482a7973e35ca102c7cf13e906b62cc89f882eb1e3c50e834100a60154035806d00de01440ba8eeb0446039c50c8359069e0d544fa89e113da27a468084af05b219ac04a8097054e24cc65c876f142a1a7c1b78705135206b410242a78f4e27f42e182a714090d061a083f6868f1c8c70d4341868e248c5e98340873f03f477e436f8d3e27e42ca859f1402283c4f0434780a60154035806d00de01440ba85151dd50d063358095012208fc0f7817504463f6c3c28f9b1402169c4fe80b30b3227e423c843f1bda19a2146c2a914310a1634c82198d8227e20d6c659042e0864067801309aa1b7c3ce8ca90376019c7b841758d3227e434b86c1143105c64e08db71379052668382d4826b290c4ad83ba816f03141aa8eb6801f003c58a85c112b62cc45968b4915d640fc2c885990b3a2bec56c8a431a4614e454b80b70681043637987d516590316314814f015e400c59640af978e0314111813503e602ba062c0c5178e0ebc00187ab17d20bfc61c810d06dd04d60018ab2815f2f1c00189f7075e1eac2788171051a00941d5885f05da1f94038882910f604d41f289b3068e02bc00283a0826b2f1c1d787ab02e2217c7188c15035a16bc05740c589b22b04001c00309b2053c3ea8b28815f05c45e389f7051a0ebc3d584f10756009440088510ffa20d43f2882910be0bb40e88c571f8202bc09a807302ea182a001c7d5178e27dc1d787ab09e203140b88025029e0eac5f482ed05fe2744001834716060e7c0f9828500e20c1443d851d02923de21cfc14f15c903160a784d90faa2ca44e88a3d00060d1c2ce8bc713ee0ebc3d584f102e20a3401283ab17d20bb41ab80c51b590dbe6e2828585da0eac0b88025178e0ebc3d589f709e201c443d828d17d20c242b28dad13720d1a086c171178e27dc14683af0f5613c4012814f0756217c5f482ed11ce26741aa8c1506123714380810d0aca0a121a3c171178e27dc14683af0f5613c401283ab0a762d9a142c5af1b5904365e389f709b2217c176887b021a1b34718417197d20bb41d7830d178e1eac2b582fd029e0ebc5f48cd709b22ca41ab8a3d06962a4455f82ed061a18a41c682ff1a9602ec1a281a508da2bd464d84d906de053e5e383ab09b2053c4c686290eb22b9c7878849104607cc59885d1075e1eac4fb885f17d20bb400183e3061a1594061834710f60a141cf414f8ba22f1c314875913ee1bcc68583af16aa1eac42f817109c22bac00183e3029e309430181ad114e21321f1c025178e27dc37983af0f56) (q (ReplayFast.packedGroup 6 0x2a3208cc373062e0c640f181db094a033c2298471087612d42678eb30e55045e02880030b86153c379872b0f4e24ac5d5885318ca045a047c0eb06e6293c2c88a51034a1f3c52f81190faa296c3e38a61011e14e42f68a570c1a08942a28a55027b3b3409e408f81d6293c2c88a51034a04643e38a610faa1f3c1b9808f0c1a15147668171027a29520b8ca5b14be08940b8408f81d6294c5238a4f0f8e29843e78a5f0bb6023c0758a4f0f9e297c0d287d514b6164452887c714c2294c78d88c90bb617e42fa8013031a1e1c1b98425059e0afc15c81c11e6a29620e0ca4703821b84717892b175626d43ce8b5c83831e7436f8a49096a20ac4da418d87b60b2c16187b7127a2f1c43b8caf0f4e16cc52c86e1096a1b7a08cc0eb02321f1c530411981d60dcc527859114a21f5452d87cf14be046429c85cf066e295c766822514aa078c18b411981d6291c52787cf14be0dcc2c88a510faa296c2e08a5303be04640c6892b0f4e3f4452a8317063212940ed84ff09ee258c067418d81d6291c52787cf14be164452887d514b6294c08c86050b821e1c5d5818d16ba07744828bc7195e07020eec0eb0f9e297c1b987d514b606940ee87b507b6109416784170381077607587d514b61c9c0e0c79d14b106365d58a4716a61ca40b8cb5114ad04662e083a91d9a0ef402f88d309ee292449582f307c21fc45d58875062a0e743918dd314b1023e1d483bd11a63b1c5244033988212a2001c22913aa26e40018032806f0d940c640358bf21d12001c9b9045227540b880371392000c4d189b9045227540f28fec800726e411489d5006e272400186910d0e1a344db89c513a200d42c88285137900d6114820513a900ce2ce899e806333a460384a4800726e411489d51fda08a44ea80371392000c1a7835906aa26ac4cf89a7136603d43aa8a0f0116120410b8c6a800708a44ea8789044626e401a8031123a248c5e9823d038200cc4d5808f134e387408c899f1366263c4d781dd13ba00dc4e4800300821c3c4ec4119845216744ea408f806626ac018803512462f4c11e81c1123a2f1c1148037139226cc1ae811913b2023c4e08d770165023e4dc808f11a500ce018803512462f4c11f82cf12362d640ee89dd045200dc4e480331cee22c419989af134e0f6c4d983bd01660dcc4a841e98bee2d420f2c6a708f21dda0b8c599136d03be5d880ee806f05c44de8035006608a44ea8237134e26cc10c825b138a1f1c4ee8729006e07a44778b6d068a21c44a087b507b607944d181e111f226bc73b89ab171638e45de41e586b20d3c0f2425b843226cc3e787c713b208944ee423b86e206b435681e107962e0211bc9b3046e1f1c4ee4219843226ca11bc22913aa05c44de89b3046e0d141ab834b133e26ac4c189af0f9e276406288e9043200de01a80370ce62ee211bc9b303d208663ea89d0840b267c2ce89b883d308a44ea8035006e19cc3948dbd168507964cf8b8b135505c60b889dd0f8605c44ee81e513aa19cc10241719c7e00dc0f489c10aaa00cc2ef8581117224fc2b8821902e107960f489c10aaa00d401980371c7627540f2858111762db432a87c313ba086639487d113a108163e289d083d338fc323802c83cb177c80f41dd8f8e26ca0ccc69908f22fb425485230711058e17a8d58824f10ac435888b08961ba426240b180a2178c2f28789123a2f1c71788d3051e170c2a78877176620245a58c97111602c402c8153029a15bc2db85990856131466a844a81630144412854f10ee2ecc0ee409787261eda04ac733083210bc3694091953a2ab44698aa080df066473a827480db107412c825b04163a8a035cf7d0f4d01560b1879f1ed9014e321843516fd01464fa84b700a60154035806d00de01440488eeb012a19fc04b4095812a025e2188a14812b049c029805500d601b4037805101223bac3c489231972025404b876f0de6081450e4091824e01bc036806b00aa01440298431142a02c46928673012228445a189231972386c3948795144102462188a1500d601b4029806f00a201540588d250ce602440f78095012e1c944b7856c8163086405889e10552076623c81d88123086404889e503ca28345ca82a883cb27d40938095012e1f5450a86731686248c65c876d0e521f1c51041ad83c20c5a078c1a506ca1acc690804919363b3c078843700d205940b3904b002614fc290895282eb0d7c0f2412793ea086404889e5024e27b41a5835113d203ac4f041279f36280404889e501622784073c04918d902460738a1901220d644f089f5069e27b41aa817513d102c62ce89fc812310c4058806b00da014c037805100aa024469280e7143219ec1118a150e52386c48387eb0d6104661e68f6e816328843e389f48123014c037805500da01440358127130a025404b8119038206b4775861101ce28643438091142a1b8c5ab8be5207502460488a1d0f9a27d2048c05300aa01ac036806f00a206b477580e714321a1c08c81c1024e261404a8091016238d44f488dd11ca2eac4238d7304760d141a7835903de27b44fa89e10676283c0f483db07fa280451083150b2a285475389f8835b04640e08127035a27e411b8a190d2e0a3450a84330d1e0a6c6598d72851b12ec11bc1ad13f21a4408c81c1068208dc51081ad13f20d541a7835913d2) (ReplayFast.packedGroup 6 0x96e0018051169508a600180511011081602880031009077e00180510fcd077600180510ffd01e6001805100f1066602887e4831b0144400405d80a2017209ec0510ff904e60288b64824b01443fc411d80a2346a058c00300a224b2056c0511221026e52b8a55044a296a04bcc7f1555024646b8b1e811f37bc712401d8f8e003e007801d0a7211e421f87d50f9e025c047809b07523b341de854501221dcc20f80db0b8213fc0cc84a9040a19ac3c4854712362ab45ac89ea812314e423c85f50f5a08141c4866b0f12247448d8bc717562d641e780908137003c00e85390f9e11e421f87d5011e2d442ed85f50f5a004c102801d001e11e41b980eb011e06940c5866b1a2e1c8c3348b851e2a0aea00ec00f034a026c2f6801d0b09026e00787d50f9e023c07580ad077a026c2e08605027a1e742ae87850451026e3e7800f06e61f5405683bd0f8e069404780eb0136151415384f30c1a1e242ed85f5123a246c0098bab07e606342128b091666227c63e809d0249026e3e783730faa02b41de87c7071a069404780eb178a1574102815d0f122474491891b178e32e45b68bab031a254c299811d03ba1ed41eb809b175e04e4585409b800615744c48a5b16062c64587809b016107762ae81dd0f622f2c587418d8bb604763ce9024815b003c3e78571012e023c075810905363b340c6811d0f12246c5ac8607027a1f1c10285f1015a09dc4f5411d9d9a069407583730cd6157471b8119089e3c6408e418d834a003c075837303be19ac2ae818d04b5077e04780970f9e1f1c146829b1d9a03ac1b9878905520a842ed895303be0472154c789123a2f1c14685470c12024463e82851fd10a6e3e7800f034a025c04780eb06e615143e3828d053618342ed82a70f12246c1508bab0a8e236c63e42a78aba114c12d42a1923a246c43b8bab11b629845848aaf163e227c63e85b505e60e4c205429b811e025c00787cf034a15143e3828d0f0a15c407583730212170427f825b0a8e0ea4302813d0d7a276c056428d96562ab458e8b33050b0f845d7425b8cd6157471b84a908e2046211ec67b163108a67ba8f93191d063671b844f0231047676c8068803b1e5c0078571012e023c075837302121e1422f847908e2007408c8e370f3e02b208cc0cf118a0472056c051000615743c4891d1246246c5b68bab16b226c405682f316a626d41f080ab1a8a146c002881c815b2a945518c43149102ae028800310be0bcc5a989b507c227ac69b8d450a36207403c80ad0156214443d8cfb07460a0c6cd400f8f8e003a082c0cf0631027615c8bfe801f025c04780eb034a003c3e7810500ce137c2a287d50452254c2ed8381013a0dcc17f8171123606345d5838d077a3ec4212811907b61edc63e411982e2246c5d5891d10ee2f1c08c42298faa1f3c08284df001e025c04780eb05fe1e142e08171123a246c0c68bc710ee2eac1c68f51023308a411b8591023108de528868d15e908a67ef805108de151c3d3822912e20d8c56e8eab029a16d2114c0510006151c2c8897515da2bd47558e4f029a02c40ac4105801e023c07587d506e605c448e8bc7031a2f14102810515b62bb457a8af904333914577420596122ccc5758b2d162a07062e18b48820b16440b8891b17562ba45728add15be2d3c5a4879d0209063648d8bab1a0630a42c8857f00522b72007c1a5038206343e787d5012e023c075817112362eac5ac82190452004c29f860d0f3e08140078cf5175a3512114c16d0f3e08160b8891b123a3724028800316b22eac42f85a506e60bcc7ef89eb1a6e0f8450b820516a5003e0078b328433070404b808f034a06343ea80eb1fbe014400183730f3e0a840b8891b16b22eac48e885f0b4a372417989eb142e0f845a98d45040b036c5f0810b023a1ffc03c857d01a620a4428881300d206d413e8d9b073a0e8c0a68db083bb0f6c3d88d43084907063ea85db012e023c07583df02e2246c5d589b50f3e37220b8c17114a224bc57a41718b221e2408cca4f0d1a2b9204bc1711512077402887cf152a046404781c10a8e2a142a7878912362eac48e8877178e258417f85db0f8e16cc2da8a97012e0ffa0eec7cf152a046404781c10a8e0ea43ea8a9116922a2c09e8f2483831f3c54a8a2302e31f543cb8f250bda070208cc0eb148e19ac343868d151600c4548408f82e2023c1a787d50f8e04645448f25038306940c68ecd0f9e14e409e8f0c831b15142e7860c82330464047834f150a05c43ea87cf152a1f1c54b85c30bc6177c2f28a87031a2d44786418d800601440b8808f069e1f54548868d0f9e2a543e38a9712c203ac245813d07523b341de87ab09be114c5ae8931126624ac0cc8c6f19722eac43a8a8d0e7a1ca43f38079169637ec6f288af10a2216c5b280451f1604ac3b686e5045632747e0413d834a0dcc18b831903c6076c06784a5089a11c42a2843b09ee183208cc08f069e2a143ea87cf152a1f1c54b8f25027a2a242a78118827b05c4047834f0faa2a443e78a950f8e2a5c1b987850a722a34786801d0e5238dc3d9893d178e06342e089530a8a04f20c6cc930f4e0ea4759831909ae033a08cca9112c204620b8c08f069e1f5454887cf152a1f1c54b89610bb62a1479285ed1512153c08cc5c3022e2a2c08c83a91d9a324c22987290332)))) (q (q (ReplayFast.packedGroup 6 0x2c24246866d0d49104e1198b050cc225e43d987b50c5204e426c88ab00ee341c209448d9602182c321891d178e32bc2e0848c89b305f40928139040a215c19b8ec51d820522246cb01091a190c48d8bab18ca176c30681a509b112363ac8233160a19b453785330f9e2c1c33087c71612190c48e892312362f1c65c8bab1a161abc580848d0dca2d54657876b1d820edc0a4858310ad1abe33687cf160e1f1c58486a58c8625e41708c8c89b3136451a464384662c14330875916862bfc5818233160a1e243458afd1596371c32143f587e60fd2351c6fd027106b61b881ac8d2f1f3c583466d8cda2b72330cadd0cc219b455b4689935231b2341ce19040a0f7a336c233160a16442cc859d15da2b2c3108a348cc7183c2bc83fe8cc329bc1198b0506ae28d41a58a8906aa294c55b86430cbb03d465586599076348a321c2330a2a2c12314c5c915b906ae0d58202849b0ddc359824c8c4336bc00e460b8f8e2c22304c61b053518163ea8b028c0708cc58287890b322b2c0f28aff0ce62c0c3ea8ab68a2b145456e4601950a167451444398d3211e407e80d7089e10e421d45d786e23a722e8c1d50d3639b22dec7410ef5060e0c781828b5317142d445bb8f4638b22d7cae70a9e36622d4c8c712621ef22c1c5830b8a170c4b881388b0725e456e85c9027113661198b050b3a2b72263c1a506c20ef41f887d501d90cbe23c869f18be0f2441c42e1923a053c03d8a6e83e30bac2d540ef80f2216a051c91b16b22eac48e8a1703e202aa04fc29b1141005e3e9801680d7177c08b405581aa00a2015c0a3065d005e00b87d10056027c60e402d80322312015cd93002f1e8c3e1895b00561f4400b87d31d9203bc03582330f3e00b468c82e100aa24f426c8a6685c31e6c79e406b8f461f0c3e987d101de2afc2e1806b111205ce65781518f3a2af2035c7c30f4600ac35787d1002e1f4c07785c316c2299c2a78909068a24c445a886500d60bac51685bb018e35fa035c7c300561f4400b87d31d922a02015c7d10f461f0c07787d314ce1e8c3e180ef00d61f4c7bf8d1911da2d845168abf05da031c3e1895b0f46304c55c81730de637cc015406b8fa60b840358b61110901ae3e1895b05c21f443cf823302a2170c2a7806b126222d42b28ab51572177c08b8a4a85c31f4417086a3098d0b863d187c305c115ae63781288acb009c011856e8ab71d3c30040038982000a0d6c1ad196e114c76641f58e6207d43fd453986fe18c2295c04500ba22ba160c52b067e06445dd402d8a7200b210ec66d11d224145fe8d3d0a160a846ec41bd858206f20dcc1b904391506425825a82531b9447b8931025110fe06180c9087d14ee23d8d0e8a472c545938b711659146e1aa851a82b7046c0ad80b88a3b11dc2a0451b8d0e072c5db429784ae0a5c12c451986d6326a28ac59115d9082635b82088a231cc43ba45018e5e096a27bc229107a080227ac34d16d113ce65486df0cb2259a254c34d12ee31d46a3440781ae37c215ec2bd1ee1021620380848833081471442a58fda1d1473580128367140431d8f70800319cc14186170e5206cc1528c65000223dc47a8c6f120a363a152c673127e25046378cb91b1d0a0e30b87291e221ecc49f893d18de23d43278511139506ce3398729095213cc6328001049223d449989050f4e20343b240018ce60a9420c817d045220f40ef88a504b61ca44e58f55000224c44998c6f0fd632e45b787890ece0c9c0d9822b040100063d487a702ae0a0c27185a90272000426144f38ce624f44a08bc711ea32e43d389cb0eca138c02244a98ce60a9439488a9115e12a442e87b31a2e3af480e893d04562f1c47a82d50f520a0c7aa44198ce60a9430b87290f6a26ec20c8baf0da624fc49e894109c614446378bc711ea32e45b787a91eaa1d9c3b282830456124437644a98c2e224c102817d0bd2106404a846a854b185c39482a512820c5468382ad0952105a152c72919722db43b382a516dd12de3948923123632e45d58d070ecd10ce21984b686cb022c1b287711831071e0e383b50bad13c60ab82a889c32c8c53a834b151d135e2ae8c8e897700fc3d344b79ad22c8a257c6f10dde0492254d01b1209126645283b300b911be6168a5d168e2a4a226c1db0ebd112e14d822887ef231c498893f0b6a16cc4da83f6887f0a340924431840a04920b1cd6315e1000e001816280a301442de407180a201c2217c0510e010a560288003052905a6001805102d110ae02888c0832f01440cb442980a21b72085c00300a2042a20ec00300a21cb20d8c051000606c2206c00300a230821ffc05100061032046c0510119094e001805104a50386001805101c10ff6001805116bd0fde02883fe86030144001830087c701447cb43df80a23c3a1eec05116c50f3e0288e06879b000c3ef43c380a2368216bc00305ad0eee0288003101d0eae0288003170d0e86028800311fd0e76028800307b90e0600180510a310dfe0018cf086df000c028873886c7000c028876280f70144001807a868f014475443418006156a19dc05112850cde00186ca8667000c58b431d80a21b3a187c0510fdd0b0e0018d80857f000c69c42bb8006361215cc0510006281a154c0511b590a9e00180511039002600180088543000c3ee429b80061f82146c0030fb1) (ReplayFast.packedGroup 6 0x81a12bc1a5020e1b0436e86750e521ed448b89ba84430f6c1f08425077e0a9a103c69b1e563c5c10588c283071254465406f8f9e1d4200cc0190f5a2f7c37740198dde00646fa402d933600b200cc75100321f1c54b40198dde006429f885d08de01243a88bc3068a1ebc03787d303ca03cc546801305b60962037c46f00921d445e186ef003214fc1a281a510ba1f3c037801301e61f4a037c049010e083c1038e111e1a01bc46240199bea217423780490ea22f0c0d2834509560e0c0c18019010e083c1038e11151a23143e7864d00df11c42d1401980922f0c0d28019031e20ec708401980920694091801912a6059c037899b044101be0d2804903ca082c239806f1c21060e02481a502462f0c12b8a8d0d4e079414b84b31c221f3c0c1816709fe134c40744ab8f8e1d4212bc049034a048c12c82df0f9e193435984370962095c259806903aa10d4066425984b21acc42f40198092254c25884ab02ce1acc00c854a90bf1f3c326485d8faa1d4233bc6770ce61bda427c2ff06aa0a420a7cb21029e2a9a426c6cf06ae28ca207c40f1659211e6db8675204d21162c786ce9013202436748418bea162a0a0c1411081210e37187cf0cc1210676a833c907307841af8fdc906b1b74415c58f0d99150e3a289971cd6004c2a18ee90ef5164e2c986c4904f0d845e242b5856a0f3240fc06700c6134a40ec47f08750a9634a82a4901f173c2e980688b37166c362480d8faa1982404c58f0db920166ff80be90030d2436247ff8cc21f543f287cf0dc51ff66748c071e591fe61b08e3702d51fce115876c855b08446c84265855a09923f7c69b1d95123624685868fcf0d4c36240ff957e03fc55e455b8ab62bd23a6cfd514b61a44569455b95e61b9457c4085810a1d342ad848106730ce42c647e58de21b9437647a181b603cc1988ee118691e7e0f28e7c873b0e74205418985fe0d5c0c480c514811e6e2a78bef11a50b0607a8b450582348a368c2170da113ae3b384eb0ed9176641d8e8d00250b1e50782c7171506860d085d30c19065649589f6829305240ca4169825e05a2076c3f101d900c634c803080031b9400045a58b4a1e82269c5a50bb105162d281448467134c11944cd899a08ca2f9c5f3046517be2f782328bdb17b411945d38ba608ca2e7c5cf04651326264823289a3134411947918f2208ca302c79f046517ee3cd82328837006c23f85fa80230ddc0084367869618120fac3e703e901b620d806c836323ec0d840ed86ce03b2003c5c3000d1f864a48ae48fbf3e9c37144ef98622fca21fc6ad1fc5108e011843e824f13bc093416b86c205aa104c36104110446353811087fb19dc2114027804e0ff21f1c02507c50fe61fc8e6e8a3b1a7c28e425d8d4e09721e9c35f07a501c601280708fbb0d7464f47d98d323ad20dfc69b037d1d5e1af8e9c8ccf1acc76741eb8d3607aa16ec6b705b90cbe197866686d70dac3ab47d7924a1b0211bc2370d9d1f4e79286ee8e1b1c3481e47d18bf237fa3e6c02f0dd91f2660886cc8f87405436747bd9c1e198214fc29f0dc506260c482a68f5b399c36e4797985e2fca3c6cfbf0d7d1e2e73186cc8f0f271c15347859eb21bc23bacb3b0d991da659e86ca893b10d424e429185221bda3b1c59117e5168e22785a28ebf1d4461c8a6706ae28b41068e0e8eaf03d476b45bf8b7e08ca3aac6b70d6639ca106cd231076083407a836b067d16be3398650815f26d4057893c802f005c2d744e1802e13823a8c017166d11be00b846e8e9f005c4d64097802e025a028c01700a11cee00b8dd08023005c0084161802e0582050c01701410db600b836c8e73005c7d040bf802e02fa059c0170165122600b84888e5b005c4ff472b802e3f9238ec0171f311c6e00b8f488a4f005c2934717802e2c32387c0171b3d0e2e00b838a8e13005c7f84705802e3dd2380c01718a11bde00b8a5c8de3005c5914387802e0e1a377c01715251bb600b8b288dc7005c59746dd802e2b52367c01715ed1b3600b8ae68d97005c53c46c5802e28fa361c0170d851b0600b8b1a8d7f005c58846bd802e1b1235cc01716691abe0e98f528d4b005c7618ac08d2f005c809466d802e347a330c0171581190e0ef89008c53005c7a845bb802e1f5a0b4c61502d10e9e3cb823284cb150413241bd837a3c541d340a98922160200bc5bb1e9e005c05442a79a322aaa053c33f129e37c2015c0a70055002e1b0800b1dca395a055cbe105e602ac00282a68c17382c6f845ff9716021407a85ff1165090634682408c0f0bc414d46038422169c3b88e4a88d7194432a861908d51456158840c891b34b4462441387ce33120a7c14f195908ce1198ab685c3181c3bd423384662c1424687230faa2c0c17085db0f8e2c2433087b31a2e24fc34687eb14a62b742ce8591146a180c57643698df2390a170c60b0f9e2c1c209848d0e461f54581866d0dca2c043308b0304662c1453789790f3a2a841b480c505c224f43c48b4316a619ac57f825d1511104e3ea8b0304662c1424687230cda29bc209868b0ce62b2c57f8b510a29104e3308233160a323c3c4891d1246246c5e38cb91756342c3d483b7082502b64f58c6701ba02b2302c2eb1a6d160e0be82b107751236246860489b319ec73486170af2279c46c8d3b02fa1032246c6970f8e)) (q (ReplayFast.packedGroup 6 0x262a09fc863125614cc5d58bcd0c1900b600c834b005a01bc53d402d80da1d4400c834b034a11bc73f87a310ba1e2c1a285990f5a348464d85910f8607940168e730eaa041e326815e815318b4319861505160f8a02fc75100da1f5402f406d803237d440086ca80bf041c3a88d0d00be041c036872b020e01b43c681850efa183c36086c7015212ac1c1810700be01b437686cb0f1a1b8400c846f0ea20d140d287cf0dc61e2c0c882e7027e063c5d0893d0c1a2f1c71785ec832317d42408584831f1f3c37181a50d8e1bb4173813f174218342ed89b504b10616083805f0e7201b400c86cb05d61e3437088790f16153c2fd413f8dc209f403382df053a109411083f5054e03141d784bd197a04fc49e8f391262393c5f08177105a150413340a98ea201b4255838308de088c00c81070f1a1b2c02f86cf0f9e1ce436e82eb0dda2fcc37086e30e3208940c1818517562d6445b8cf50ace393c102822904b6215441e818f060607140e687a90406052449889331a1232e43b780a9102a155c2ac805081531df415d80e5066a1ec4054418f8dda159c102885504b61b8c39c86dd17e61b843958da90c660ed41db8be5029204e448285370edd061646e892b0fb61e9c3d483030c6635bc22184f083071b8c3768bf302ca17142e3818511ba24ac48187db0f520c0c31981830e620f7424a876e830b177c2aa8bab116e00a467a85670f720ca41028581024a123c1da81cd1b5105963718c9504b1017e3a887c708de01b40838751068a1f3c02f870e813f122c5f9854d0aa6154436781e50d820a0c10e8be511ea334c317837b038a027c6d141478c1e1ca4673406d820e00643a8846f068a0d2c73f8ee700de39cc02fc1e5009206946908e11030a063c036805f12b22e82036c6a70c1a01b42a289590e41041e00c8147069639fc53e810702ca1c0c6c58b9d0f1611bc3a88df5033e0d14208816d8092326c13a85d11c4a11cc2d14165820e11bc00c8147069639fc53e8df504ae1d446c48e8902223b9a083c78b0032051c1a5846f1bea095c3a88345020e2e740cf85990f5a1acc0af8e7c820f00640a3834b08de39fc53e8df50ea2138408387d502ca402c3bf8325062a24fc63785af0b3229cc3cf87ac820f11bc0b687ad0d66041a0b6c599028d041e00c8147069611bc73f8a7d07c229946fa82570ea20d140b6804905c61c4c0888107033e0f04825416d828e1d442378df50cce012421b87cf0e3d05962378019028e0d2c73f84e114fa37d437087510faa402c18a893f128232e42cc87ad02ca185c3cf8a7282cb11bc8058019069616643d686b31bea01246378345102a15343e181d914e61da42d78d330ecd057e02482750962048c009802d02ca412a0a3c7510faa01bc37184ab0dda0e0c00c86cb06921b1412b86e108de1d441a281a5028e004c16d816d127a064421283db02bd06461a287510dc21b2c03784ab0dc600641a486c5034a095c0a3801308de0b6c0b6893d0dda0e0c0c882a707c2057a0c8c4ab00de0e0c37086e300be0d143a886cb00320d2436281a504ae051c009846f05b605b449e86ed07820efc5ce84fd052e13820b6cbc7018a1ea415383a907e610920afc7b50e461ca47ca86c0828f006436583490d8a1d440d2806f0dc612ac376838305d6095c370846f044605b40a3819107521ea4498892b18e62eac281870b173a0efc0af82a707c204fc3db8e191a7e2f842ed8229032620f406d8c450669140e255806f07061b84371819107521ea44958bab053a017c00c86cb06921b143a881a50dda138438f8c6509fa2ea20c8c75108de006412b86cb06921b1425583830dda01bc3718147034a1b841a2895903222e7403484e10a0613f414b893d178e0e2c3028e2f0d990a5e5d48c6483231d441a280190d960d2436281a508de095c25583830dda01bc3718147084a0b3c14b8cc0828f05b417586e107b60fd40c882a7018a0ebc4fb8cbd027e24f479c8931062a1ed45f08e191a7e2194378872303ba096c3608b9d1052212c103814703861b3c18685df1aa912c6079827485cf13f417342578ea21f1c12b40178092022c0f284750d82041c64d84b10a420b3c42c85330a3e1dac2df80171209095e1a2875108de095c6fa81a50f16152c2708b9d0822193602486b30a7e326c2908b908a971e2c00c825706961d443e78a7b1bea06941c1885d20161b1c660854b0c9a37d423787510cce10462cc87ac84af0e0c42e801908de1d441a286ed0d960d2436281a504ae2f445ce86e309c210cc3c5854b0822193603485030a7a1832208c08b01121b8403382df053a088421289bb0822170c30244d38bbe134a2a5c5db0bde134e2e1880684af1d4400c86cb06921b1442e838308de01940318257059e1f3c38f82970dc512ce34d84810eed0a5e37686e10f3a17ec36d80a1054e0f8406283af127a3ce465d80290bb61b0410386ce84af1d443e783450ea2006403286cb06921b140d283830442018c0a382eb10ba1bb45f986e108de088c38f86e304ae19ac3598dbb0dba1b0439487b5127e24f44a08c7318de2f1c65c8d0b0ece1d9429b83dd03fe195419a845f08ca036c42086ce84af0d143a8801900ca1b2c1a486c5034a0e0c110846f04ae1b3c14b893d005217ea14bc6cb018a09663ce82a684af022c2fa82570e92) (q (ReplayFast.packedGroup 6 0x352c5628c391fea120c55d86730d62345c16f8922801700f43de806f044203f41218abf001640dc8118ff505ce2aea005c00b02d61c542298fc885cf19cc3588d1712462af416fc5db16da322c22f8584807b01bc3c987bd01fa088416f878f0ebe00f455f82e715d62c9c58f80f71b2e16742a78a4305df17b469142e78ebe2aec55f86731fea345c2ed8d231e8101be3c7879309461ef407e8221048601bc1738ac5002e2afc5d78aba80df128c562806f1fea1ed449f87eb0d622aea173c22101fa1ef4121879309462384352879105ce2bac5968a97164e2c7c557854f05e6365a173cff50f6a24fc3f587890eea16743e68baf14710b8e75084010cb1047608e85ae85bf1acc32041c58a8a114c0e240fd8f1e03f216aca49041a28aa167c17d0a290b2e13f82ba854717b42c2426184c20a8c3a5883a855b11e433442a384c20e7c3b9426188f2372c130429d8cd6062c35c4297955226245488f8305e635141a3887a84bf1a9c3a9425989d60962046c25b040a04e4046844719a50716268850481fb08843c987bd0cc203f456240ff88f20a5a07ec0fd1572097c24589691566359c55e8abf01fe1d7c5338a990c22318c4c987891a2e2dc40e2850d1236139c2208045079a22a214bcf8504c320ec5a840fd957203f412fc6b90e9e19fc0f287cc81fb122c5598d67157a2afc07f8a9901fa24fc49e894119a21fac47a8cb90dd609f459f837b16fa1d943b3850904c2097c022822f0d7503f62458f6d062a38641ed83e517160a5c1a29037067a3bb407e85d8852f264c5b8850f088e106213ec61116ad09d62f9801284e7166456742598a561db2129c6430e7d00f634d8ff3007a0b2c15642219b4e1982105c17d077507265418a91151e311c54241bf99be148a0b3c82b0d9d057e5718ae5169e2b6a09fc849024904de177860681df37dc5344089811200a45d78af0819707244b5409f85f60e645b984c1097e112a044cb2d00522bd2037d0290cc100ae01580ca80db1e041cd85b480bf165454d402d8b86244a00bc7510faa005a00cc0c51cf1005e016801709560e1200bc02d0d9a00b4036846f00be01bc3d780170e1e079436780890e761e3421987ff09c21b8c37680190d960bac04f84d3102a24c4302838a802f00b404484330ffe138403786e30dda01b4237805f00321d441a2878b0d661b2c5f980170d9e134c2a6816d0d820f3c12b40178d960bac0d28c9b002e059c0504017802e057a044c02d00de1b8c0778089005a01bc37186ed0f5e017c3658bf300da006423782230ea20d1409f878d0e1e1bcc0f287a70d9e24ac2ef85e70bd206946908bab1936036c72780bb04b608a441e86cd104a1e9c4988c7310ca22d449582eb0a9a39842b782bb19da18ac4018e77061a053409b413f80de017c016806d003211bc3a8834502da1b8c37686cb0d821ca41104089805a01bc37186ed00be122c3658bf300da11bc044857103ca1b04394878b0f6624f45e38d0b03e621840cc88bf027d060e45a8815143615ba09fc1090b410226016806f0dc60224077c78b0b8617ea044c05f00da11bc02483450ea206947088089005a01bc37186ed0d96006407786f30d7e1acc0b686c11c1a1ca4299820a81df00b4367806f003205942fd409f8dda153c2a6809f0d9e079435c40a18092391c13a405f8ea21f3c02140579a7a015c30c829a80af34f4328864f03fe094a021c4ab005a1b8c37680190d960bac5f9805f08de0e0c021872308661ca4398872f0d82028402b878d0de603bc2b8879d054e0f8406283af097a32f449e8f3902ee24c2077c2230dba1b8c37686f30d9e060c2fd40578d36015c36f879d037e1fbc22a827280af3fec31e4043805a028402b85c100da1d440d28383005a1b8c36e86ed0d96010c1da8d0b0df604fa021c383005a1b8c3658043127a25040628cb9054e03bc12c876481df00b437186cb0706010c49e80c5054e250465c88f5127e006423785350a6e03bc13e85c30d9909f60168bf300ba229437180190d960bac23782230f3a0aa427087ff1ac2105c26183dd05461b5a077c223076e096407740438b8201b43a881a5005a1b8c365801908de393c3d987b516a6176c1f482a711fa0a5c5f98109044609f402142978b921b3213ec3b704b2218a021c3dd061e04e43b687f504b6241c02185e31136126c2b482a884ab393c3d983370f6903be3d48d0912562eac72787b502920fa40774057870600b437186dd0dda00643658bf308de088c12a85350a6e09f43c6871d0de61e9c4dd893112660f9c1f48cd1197201e4102876710b60b5402b872b085109f601686e307061bb402f806d08de0a7414b866b0cea1d843608c9119ca09f214bc02d0dda0e0c37180190d960b3c40382970de10b3e0168383053a00643658297005a1b8c376806d003211bc1a284e10ffe32bc4dd893112660c9c6378cb909121d9c34d827d059e075214ec02d00321b2c3718cef04af18141534255805a006436586e307061bb4105c0a104ad07560ea820b04a90a5e11086e284e30754105827084ef20ec13b427d8bb6177c36782778792230a12cc79d0ffd095e64087ff044333bc12c407390ae233c16a8073043b01dc2f5420384ee19520cfc7310a01063e717860482db06940b6417782ee096c08581310b620aec40a41859076) (ReplayFast.packedGroup 6 0x334445a81cd004e1bbc1758d451c9e05540f68139036217242238553018615ba013c00b00861afc36586cd006a1bb40b5818f125621d449883850dc61bcc01386050e5a1c2405d80c70d8a069423685191011032614c872a804f002c2a780c90dc61b2c37981cd10ca334441680268193002c37186f30d960edc06482930e5a007c37b4027801624f448286e30de61b2c01386f7003e0a9c39683af1c3202ec06380c30d8a06c476e882f03da036c0b7816107ca04bc0bf40278396353413f8026831f002c37186f31c5e063a0e6c3b5039a235210fc7db10c204e20f6c25b033e143c465418f80161b8c25e825682d7002c02186bf0dc600d437686f30d9a1b2c5e380c51c5e095a039c54f05b9010e005803500862acc03987c702b901ce0218adf14d600d45728ab30f9201cc00b8329109e0dac56d8595052a2b1a039c00b15d229ac55986f312e22d2459f891d1246246c5f28bc710ee03141808bd317561f6c3d48a9d076e040c3e38a4f20622bac6948cff04720aa409c81250efa1dfc309837f05d2096c44e851b098a02942f285b88087010c55c8035008601cc04683a70ebe039c2e18b49157d039e0058ac2811b002c10f4073806a010c039800b0ebe166455f8b4915621ef4231837a80e7002c56180438f8e01cc354800b00e6063c139803511220234021884f06ae19747904073801600d40c786b904e6122c0738789011a2474491891b12fa2c4c5878b1516162f1c65c8b6d175603140f98d0b10c2329c5d781390f6605f4441813b07d60c7419b8eeb0b2219543b683ad03f201ca09dc0771a0e0962073c00b006a063c1398017109e0d5c79080e71b81023600586b90f1224745f28c23011a03142ce85910be23c8440b898f1e1a08b41758789123a2f1c0f987db12362d645d5892316da32e40f686931a6e198c58c86f310c204e41ee819f0ecd023600586b90f1224745f28c2312362eac4918b6d17d20f5c5958b33163a2e943da8ebf0f66183c09d848502fa145c046816b1aba10320c7c2510d52002c1288273006a063c021884f176a0dac05f418f806a094439c82730f1224745e380e9018a09e43c386f3031d09460058273006a122c14a825116262c3c58a829f15163d7c0aa82b30f1216742c8874f061e2bba159c00b162625f448e891b178e2eac5ac8d0b10c2393c34981390b223bac0cf8aef0f66178c1bd429f8916191c190859d0b2236d214ac01704ba213a128c273006a1674159837b0a9e094414a85c31692262418181ed14b50a56005848b13220a7c5958b33152a29043c482eb03ca2474491891b1026297c7ff804117ca2fa45e988bd1a5e146c13f80c905290946005826105323e4c3a7871b0f1224745f282510ad22d247e387de8567002c2c880350c52251c59f8b49123a170c2b48be50bf61c02139c00b006a39cc53e8e91001600d453d8273002e16742c88a2714da263c073886914c909ce0058a7114f600d453b8b490b860dec73e423180163eba100c2ed05d60a9c4c786ee806b00d44064155876e172c0648c02806b00d417e403d876e151c0aa8230806b1f1415980351d0a00f47d680e904e6080413d87888403224448e8923123603145b68bab16b202fc2cc878715b22f1c0f987db1f5a2f94611860f0af20ffc3498a83131e2ac2074c00b08b100f601a803d0cde0d0a01ec0351d0a00f41cf80e904f60804116cb1f0c1e26543c4891d17ca2f1c062822d034e1f6c0f98aaf024a0afc43d82eb05e22a5c01382e3134218c2100c27b006a1e2448e892312362f945e3822d16da2eac5ac8c230fb607cc0f683430c1e10b43388579031a04941ff883f057e1a4c100887b0cae117c00a8f031496263c52340e980162ccc58e800b0c1e19bc4c8857104f604243c4891d1246246c1168b6d17562d642bc839b10f6153c2a982c30bda348c54a869301d10e6e00582ed05d62ab454a898f158504460058628807b167422e4035901a0bf40058035022200f413d8599073e17541cd8ad7159a25b40f68a4c873f1f543de41ed8d0e072c0f6891d17ca2f1c5f4822d0fb607cc694827f024a009c29c439b8e821a8422a806104ed04460058035007a166408885d515ae2b343c2803f0c2233fc52686a106d61ddc54186f505d600b41c54111801616444488f890c522bbc6b286e919fe2944024851d02221ef21c5c5ed0b0d09ee3ea875e807b00d42c8859914da17545344035901a19b4745827b0716002c5748adf007a00fc67f8a4f006a02fa13dc66d04f60e2e69a80be84f709ec745866d070600fc05f859d08f20cbc51d82a305d618440164383801611221bdc5ed16a1002e3e7800a86971f1c57d404d86e601321a4cdef080d0d1e3b881408107020c54241b9858e06e450742278ee2089a195c0db03de115a194ca3106ae29aa193c62514fd0c6e15d862c8523388c148430f946e0794566430d928e0c0e57287cd0b320794569416d86fa05b214ec29d0e710bee571857f06290b9e2a7870683e30a84074c81b04b603a40f842df88f21e842c442dd8db2182443d408395c2293c5728f7701062f5a160c35f1d25002e3e0800a8443033c18d416b868e0caa07fc76312e9002e3e5800a81fb0b7432c406f97160d84160403596a200d407f403d95c6184456f400b8cc21e3c11080fd0f7a090c01e87930016))))) (q (q (q (ReplayFast.packedGroup 6 0xb5432d8337084e07ec05e4107844615c401083a7020e053c58f8a8d03422a920a7c9d3074e002c3398b43007a2474491891b178e2fa40628cb917562d646858b9b14fe2abc72788db0d261ca41dd836904a9041e2f68d230ac20e9c010800b168624740628aaf000217ec0a740b78e461ed2050c37d034a0282010c00b0f9a002c0fe810900162c6453b8107109e1ac448d8b591756248c5b68bd3016e296c33d8331152207e40e384130d26223c11482d70fee08fc12580208663263c4a342e18bd20f943db41078016041c4a341fd8f8e2cb2083c02700161f341be81a504f202863598107014102f60c6813d106e074405e829a81bf07f469e833101be1072152c4930ed90a1644b846a816f2c645548a5b0cf602da12ac13907ba09543b6427b876a07420cdc017001629cc5318a77050a299208fce230fce1b2a005c80d04f6002a08dc3b30b8e1eaa07ec7330c2e358462782630535033623884750ee2196a005c7c50faa002c3de4087878229aa005c02700161f5406685f9010e2d4405f400d88060032043c0870d2a1fb40c240cd804e1a543f6874500260a942948c3f1b8e330c7b589a9070e033405f40d58d2a1dec24e8cb0819b1a5479586f5023e161c066871305c1002e005880c809f03543d9400b873e15ec07e800b0fa21582005c7d501ce009c355854901fa1f5402785f906062acc2ce8a2d033603cc306858b0016046c02484a1149618f433d86e1191d046e21b855f023503f63ea80fd15890e6e0e68599048103f607e857a846b167c12840fd8faa299c3ea80fd1e8105461c1824081fb1f5455d8027009e1f5407e839b02a22d6c3c44151871a248c48d8b6d1756292c26c815081fb1aac2a480fd002a11d400983f31576039c55989690a9e2af4540861705d6055440a8783005a24fc4388235095d0fce381874287370e6c40641978f12323c2a3892312360ecc5b68bab0e7a065a1f1c59503990e6e3ea87bd0faa299c3ea8f410faa2b143ea80e7009e1f5454c82ed1efe031448e893d0f120e6c2ed87b315762acc324879a87371f5469183f2809f0e7c02780270d2a0e6a1ecc37b017d0e6e1bd80bf1d321bd41c5404f8c0a013a118c7890b2219ec528404fa006013c40641a1818a24f443682ed07c200646a289390215013e027839e830308c4120404f8faa039c0278e870faa039c02785ed0ae217ec3c380c5123a24f43c48fc5017e348c1cd404f8faa299c3ea85ed0bf606041eb804f0f1106062fd87d50a9217b42b8802707b21e240d080c5127a3f141cd80fd054611d42388ce9087e136c2e985bf030218321cdc0c5127a21b417684a307c62a345f08d370d260eea0d0c5ed0341013e54c8abb073619ec523804f149d0fce55d83e387362a020d0c549153a16746748a2b034210fa1ecc91d018a2a621ebc91d1246246c0628b6d17562a9452484d9154d0dbe33d867914990d9e2ca81ca846b0d9c349836f046a08121e7c5c50f4d0f3626c8a24878309040628a9c859f236469d82cf16dd09be6db8cf5033d083e107874b07e609bc6b843b786de3934102439b818a21b400c864b142d0dfe64283f91da9002e005881e86db002c2d24189801606221a9c00b0ab50d0e00585f085f3002c17c411580160452194c00b10d10c7600583d68623002c790430f80160db2182c00b18f50c0e00584628603002c40b42fd80163f1a171c00b1f490b4e0058f0c859b002c660415d80160572165c00b0e1d0b0e0058f928567002c3bc42a980163f9a14fc00b07b10a7600587048533002c2dd429380162c92145c00b152909ce0058a7a84a3002c520424180162ba211cc00b165508b60058b1c843f002c59941cd80162b5a0e5c00b15f106c60058b128327002c38c418f8016297a0bfc00b155905be69d8ebd127a0aac80d416b8dfe1a8a0b2c6ff0f520a2c31741618cde1e2448d8bab12462db448e816107660c420b0cbc70c6a19bc3078579085a0ffc15c8972825f1be42e28c8e81f3002c46840c981f2064a021cb490de62cfc48e8bc70f52055c33f82e900f617141e18b3f12462f4c65c891d17ca19fc14582d30c661dbc1208497126d00d62a4869f0599009e00580350086009c34b870e804f009c00b8043006a03243a7873904ba1982064c027025e1f1c064812f80861982064c00b0086005c35f86e3006a1bb437986cd0d96063c498892b19a204bc0b081650efa153431680c90d9d059600f82a705da1b3412e88130dba1cec301884482c31814384412f8016010c35f86cb0d9a00d43768017031e24c445a8cd10dc61bcc2a785c3025e097436e872b1ade0c142b7412f80160e1400b83450dda1b2c3718bf30dee1c2408b835317ee177c36280f50d9d009e0218697006a010c01383850d9a1b2c33086bf0dda1d3c39c812f127a0584498886510da2fcc0b2837b0d9e15342b3825d0dde0bac6a28e4f102a096c31382ca82cb002c39c874f0d7e1b8c37686f30b86097437782eb005a1cec14e81650d9d058600586e30de62fcc0f984bd1c5e087c33082a706f6007c36786ef19ea159c727825a825f002c37186f317e62f1c5f480c503e61f6c4308e2f054e1984092837b003e1b3c377854d05d621ec1bf862704fd009e0218661001605ac49e890510da010c1c286bf0dc600d437686f30d9a1b2c5f9818f1262) (ReplayFast.packedGroup 6 0x860108005002e017c03a802b001601dc2aa87c7155e03dc58a860f0de6204c0ca40778f8e0c0203ac84f0cba0d5c3e38a4280bf00ac002835706aa213c0108673002e0c84394802700be01d44748905127a1ecc5cb83ad0bca213454f80f10e7a2b24102885500fa124403b407d851205243b64075909e03140c480f11e75017e394867306420b5406288e9127a1ecc39e83ad0bb617942c2845f00ed00ae30283a7000a0d5c00b802b14860bbc7ef402b874e00141aa80210ce6005c190800b0e5200ac03e80b1010e17a42f3857700be23a449e86550c9e1ed4158807480bf213c00b80c5031203c402f40878e521ecc2c88087127902c64278017109a03c435a407d8e5219cc5fd8301018a23a449e87b30e7a0b842b3857700ef19543278075836a13da015c84f002e17b469182a3019a02fa012c6fb0ece0a1c3d44005800a29cc0108e7f14fa041c000879d14e9001600280771bf9001603b8107071a009c31180210ce62d0c48e892312362f1c5f4887716da2eac5ac8d0b016204bc478807d023a008c092813d01be2274015855508ce04dc16e8d9710f601d4096800506661f1c2044005800a008c09e8137033220640c688370272220c52381d10b2202f40728025181904b62c8810280570e3403e834a804b00ac2d583ee8047008c0128c0d12c1037e01081070f8e037a08ec0270c460e3403e8b43123a2f1c4788673025e342c48d88b712462db465c887706421f1c57d89950aaa04e4092813d1106212444e811d14c2037c2338dfb026e0a6c6cb826900ea0fb409685dd04b60b440fb82b6825b15544ca86730b2a04b423485970caa16041958a42825b096c168825880eb155403a85e1025a373208ecb43123a2f1c4788d0b0ce604bc01387c7132a04f42aa892316da2fa4311822301be119c09b82dd000a02f452180ff81e23d1206fc79d121501f65a1891d178e23c4339812f1a16246c5d5892316da2f4c65c887717d200043948baf172e0ba43d9817d12ea04e4092818d027a220c12d8823113a20dc72784b703f60ac403e83410b5e07443bf8619060e0c2c26287a5026502c61d380b100ee3f7a058c0b100422d0c48e8be900ee041c1c68729175e037c19082eb173206dc07081c715b5037e1c681b709de246c5d587290f6605f44918b6d123a2f1c33980df03e600f456d877f05e2255c233811c81bf246c5d587290f6605f448e8bc71a16248c5b68cb901be068409c8adb0df2255c25b840c81bf1ca43d9817d1106066c1f582b11f3a04ea058c3a70042041c03b8fdf04462d0c48e8bc71a16246c5d5892319722fa43398729175e02c417584130d022e6412a86f910c2323c21587648163246c5d587290f6624745e3838d020603fc0d08591033501de010824b043a1f1c03b8a8d163e02c47778021043a01dc1258a8d0f8e2c7c0588fa9047e009a058c2eb0f1204bc174803d123a246c5e38bab16b2342c72786931a4901de08387c7043a092c2b8838d004219cc5a1812f123a248c48d8bc719722f4c5b68b591a1623c406f82d714c20f544ca8a9703f204e4175832d110622540bc83ef016201dc46f8dab0caa0a9423542d7968624745e388f11a16246c5d58be90ce604bc39482e90f66179416b82eb08262e6421842d79686246c5d5892316da2f4c65c8961148e04e4441807c81bf2d0c48e8bc711e2342c48d8b5912462db45f48673025e1f1c013862304460b5c4ca8a9705d61b6406f8a4301421efa06fc2eb027219cc06f80bc85af088c5a1891d178e23c4685891b1756248c65c8673025e0e343948baf05d21ecc2f282d712c2103409d859902050b5e5a1891d178e342c48d8bab124632e45f48330838f2ebc33987291a2e05f45a1891d178e342c48d8bab12462db465c8be910c207cc16b82eb07ce2e641dd81c703f2223a198c2eb1732071a16bc9610342066a125c1070496263c2b0424b820e263c01387c706420e3431180210ce62d0c48e8bc71a16058c10e88f1025e408c5a1891b1756248c5b68bd3197224745f486730e522ebc1d68d170bca10340fd82b10b5e1dfc30c8b99024a220403e80bd1449087630281068343342c43081f30271066e0be8883119e08741f5416387e2196c1fc837f107611ec2c241078042002c083895d1cfe1da45398a7d14ca1e246c58baf123a246c68b83e5178e2eac0b18a6d0bce1a0c5354163820e39fc53e800b0ed2362c68b85db0336348c7454107820e00846fe8b43123a031454f8591010d053e0b180f10fad041e010810703fa2474491891b178e2fa40628cb917a62db45d58b591a162e6c5528a490ce6053c478812f027206844e98a7f03f2102c3e388b1155e05e41d681f504b50686339812f0272220c19081a100fb19cc3948baf1a2e17941f5807d03ee04ec6d584930ca9053e0a781fd925e2d0c52b414f874e24740628aaf0bf60f5a083c0270042088c083814f03fa2a94062891d0f123ea411fc0a10ac107f64e98673168604bc01e891d1246246c5e38be9018a32e45d58d0b173629fc0d081c78ce61ca47278254829f041c0138021029e2a94062891d0f123ea40788560829f19cc5a1812f123a2f1c06288f1029e06863e38aae829f2d0c48e8be917362f1c685813910ae246c5d5892316da32e406286730446009c3118729175e052468b83db0eda)) (q (ReplayFast.packedGroup 6 0x1c24153801905021bba010c00b000a0e1437686cb10861b3401086cf005e0a9c02b807d89a61e743784057800a1b2c00586ed070a1b34010802f04ad011e2e7870b038900be36786c117e6210c17680c5075e24f41708e190ace1a0c49888650e2e0c2430c861b01860142010c0050d9a002c37686c10d96008402386f70cee00bc36e860500ae210c2e1854f070a1ca45f982eb03f207d40aa8bc10ff6186430d83e900fa178c12d80510342030c49888b518de15bc247865480fb210c2e183850e522fcc3d9830f009e24fc1da86f918de04941fe820480af1bbc4c780be805f002c00286ed0d82011c33b86f700420e342b886cd070a1ca416586230d96210c24586050b8600bc3ce87e50de2013c4dd8283025217942068c6f1cd100be2a783850e522fcc42182eb03f207d40aa8bc10ff6186430d83e900ae178c0ef825b113200bc0d040579086170c2a783850e522fcc3d9830f009e24fc1da86f9084604f464b8182808f008400286cd00161bb436082cb0d96015c36280bf0c0a153c0638223070a1ca45f98843091601c437782eb02aa021c2f185e500fa0774114825b10621fdc0d08093008e24c4495882106c60374087407d83fe0f9c3fd40718d660dfc1f8867d089e196a02bc223004215c400286cd00161bb436082cb0d96042432e80a104021bbc36e86050cea210c0aa83850e522fcc2a785c3010e178c2f28057127e24f44328c7318de20545e386d91a7a218471781f100e209fa02bc6750e52393c03c822904b6216c0d08931126622d46378cb900ae01f406180a3892a15ba043c8430b86153c0aa83850e522fcc3d9830f009e24fc49e83b50df2219440a813d00e209fc0394021800a1b341c2800b0dda1b0439486cb10861c2415380190dde197436280c700421cb42e1806d8bf61f92017c93118de11aa010c2ed075e300a002c7c7004204440108241070600841208005004e07640744021805e0084740403d807a171c09585b48083016c065403d827217146e7806d1cc205a42d940398bde14fc4a940218042005c0178005052a213c04381a50072009a011c3e512e50086017866d008200bc00580cd0042257453b8a7d14da29142ef892f0d1a345c03d8d890f3a2992010c02f1fbe0334020802f001600f40588171123a246c5e38be91756342c47880230fa6008405182368163002c02080cd034a00bc0b8891d12362f1c5d580b101da0ea4469879d02bd0336066802f1fbd02c600580b0807b00bc01e40cd80160104017860501633d2c0058d5a80830104017866c808300bc02040a39b6e09bc3ad83cf02710106002802702da224201cc69b0016007c1088ff303d62d045fc8cdd007210d4702801305f20a7c1b2403d8016251a017c00b000a00bc00b803d109e0a4453e898f017a0ca4532403d800a00dc013402f808200bc0028027048603ba017c0a3008200bc0588135000a009c300824300421a2c517859d158d00861758789007a247448d8bc717d22eac5ac8d0b00460082051c04107b20012020c005004e07647438005004e0764020802f01621efc0058005004e0764051874d0f12247448d8bc717d22eac5ac8d0b11e2008c64480219c9e1a4c01040a383ca1a6c1e480a301ee037c08180e10d1603944958bab01fe3e540668723118a307a07fc4b3030903962e181e5195e1e7456840e18b86153c3c482e9123a246c5d98bc717562d642b281a101c1037e17580df1536170c0aa868b01c903de00c80af0e46176c10340e58f1204bc174854712360ebc1da8bab16b2259409c80e19c9e1a4c12d40df92e22a74563807b1c81028e0f28c88808304240588005004e15c4005837b05460e2c23f8481118a0614066874d0f12010453e8a4514c6028c3028a648083002c002837b004e0a8c23f838b118a12040c280cd0e9a1e2448e8041018a181455740418016001401382a308fe0e2c4628481030a0334020837b0c0a1e1a066c37d0d360b6c0ea402f801600bc0058005004e076413c40b1800a009c05e80b1006e037c2ce8aeb019a293a06fc037144a290c066c68d00ee02fa05ec0370fc502c60028027006e002c6a5898f005d01de6e380770e46176c68b408786ae4004426407788f21a6462f84390b190086174812f08610016002802102a1017e066858480431f1c02f838d0016001411c82730042213c0fe891b16b22eac4918b6d031e08b43398c3b063a087c68b85db010e072c2b380e1059e01da043c98f051607e410188b080bf002c00280210f8e0aa2010c7c70042002c0028239045a19cc18e821f00be072c04380171a2e177c3024087800a017c0e58087004d01de3ce829280bf001401380a1073500860028021000a05fc03b805f0396002c11c822d010e005c1598bae810f03c41f14077800a017c0e587c7045a06c4307827305da002c11c831d043e01dc0a38cdb0aee23a448a4077836208b42ba8573199a245202fc00b000a08e4116865d002e0a2c5a1891b175634fc010c7c7043d00160108005002e29cc4278357147219740a780268043008402f8e8080eb0cec2da81310519017e0108005002e017c1488c6d01ea26a44aa87711a25017e1068e8a805703341514021800a005c010884f0056009c33680f1112100ae0028163002d00860028357109e005c02f807500421f1c52180ff15f5) (q (ReplayFast.packedGroup 6 0x3eda044c91b01622eac1f08088819703143ea8071004e005c065878902e2053c3398946819713bc03d8946818b01c40628891000a0326007866c818b00143ea8071002e03140d183cb1caa05c448d8bab018f17ec002806306ba30f41ed8f0510fe0e3a062c005002e009c03887d5057a137c0628fb70f122474491891b178e32e45b684ef0bf62eac7db8ff51ffa1f848128c3d1c06008415c859106a6390a062c5cf008e15147fa80c50bb61ecc68b893f0eea1fac2c8903915e903164a9866c818700141ae86ab0ff901c6002801700e219ac3ea8fb70c42030c002835d1c6e02aa061c07d0ce61f32057c23d14b502461b78acf0d22295a038c571004e1e2448e891b178e2eac5ac807100461f5405788db0bc602c417983e116a634dc4f58091187a36cc102822917c60374363854f07be0b7412940b192c201ec54840af802e00141ae80a1142602b605f80ab800a02841ae83d31296012c2038213089e06bc2c240a1800a36bc32e868880e31e2448d8bab0ae2009c00b80370faa024c0388a91000217ec5474093800a17b41ae82ef005e284c04980650796174c7008e55016a034436185bf0bf60be411988ac81270014177835d142617b415e85cf0bf630f41ed833d01ae396426685be8123246c5ac8bab123a0f840558b52804f005c04880271b9102460028aa50cf619cc524823b1551009e00b8789123a2f1c54e802711a60ea402f800506ba395418b81b91f19009e3c3802f00bd005e00b8111002e3f7c00b89df002e37f401380170c1e19bc3c4891d1246246c5f28bc716da2eac61181651b922ad4170866300422aca02bc2f30f12247448d857d10f5009e01380170221009e00b89df002e37f400b8fdf002e08943ea89468043172c1d987aa802f015c0108ab900ae0084562805700422aec013805700422a642b8866f0f12247448d8be517562d646118017006e2a0202bc0270ae208b40bf821f03620904145860f0cde0bcc3c4891d123621ec2a780368043009c2b8802116162c54551897d15162b7c02b891d12362eac5ac8017006d015e00287890b3a3eb40078a36806f0f841798bab16b200dc4da402180422c7c575899500ad0086013802100fb001457081010b3a003c51c4071954a2a341f082f317562d6404880379a6e2f8401b4021804e15c4307866f044a1e2448e892312362f945b68bab16b2308c33885790042058403087d5052e0f841694061950a15fc1798d450215017e0028a9d0f0e16740078a2a806f35141dd4027804e039c00281b1045a19bc3c4891b1756087c3ea831d174a1ed40f783db071d009e01b8ab9006e2b1401b8abb0cde1e2448e8be5085a308c02f8161004e00fc0b085fa80bf2a6401bc0050ae2018401b8b0b162a2a8c4be87891246246c5b68bab0e7a1f545878ca700f62ebc3d983db07ca0e3c1dd81ef111d00de0308037154a017c58f40618faa1ae202fc9810f121f5458c807b005e040201bc66f0f1224745f28c23006e2bac02bcaaf021a183c3378789123a2f940d38c8f0b86009a01bc66f0f1224745f28c23044a00840b082ef0faa1f32017c0051296084c151402b8b320c12013c66f0f1224745f2860f178e059448d8c8f0f523a941d984f1088204942b182b480431f541a14017804605841d68a8b123e0bcc1f08a1701561b64056400b85fe001600580050cc1002e0028a6700160014073400b800a1ef4002801700162afc010868b15622acc3468a4b03ca3cfa010c0050ebe002c55f8789123a2f1c0628a9900420c0c0b94021800a1d7c3c4891d018a181454c4019874e0a6200bc0050cc2005c00580051cfe039c3af8abf15762d0c48e80c50f322a6200bc00500160a62002c7c7004e001401086cf001600ac00c801705021c2430280570d9900860158019002e001401380bd006e0082015c7c7005e19b400280610d82002c37683850e520064017811f0dee02fc00c8017000a1b2c421807100560a9c36685c3075e0c3c2ed805e805f001403e86dd02ce002c00c8017000a1974017407d834a0014360800b0dda0e1439480610032005c42180f10dee19dc384898f01da1b3c1d483bf0d9a14bc2a280050d82002c37683850e52018400c88430b9e011c30687e50de2176c684822b1d790186002800b0f8e0b2a017c98f0e11008608f86f680331f1c0058005070a1bb4421802f00320084367807d0d99015e00283850016210c03e86ec8043001402b86f700320e3401780270042002c1c286ed0d962fcc42182430dba1a3c03086cd0b86021c3ce87e50de2013c7178c811376178c2f289331972379420b82d1066e103409c82eb02a9021e37c8537190101860028385001600643ce843280af009c010800500ae1b3c41a816d0b261b3202bc0050d96008400c801f0dde0bac111802f004e188c00583851086015c03087e50de2021c2f185e50d9a170c717802d137624c430e861f07ce2194028825b018609fc419827b1805021e00280571086013c366406184861a6c107827104ee02fa02bc69b0e463cac32f80611f2a120477a883b07ea067407d80c8803300bc0138021001600141c286cb10861c2415380c5127a006436785df1b6e02bc3918ff30ddd006642180c510da1a6c01b86ef0032278c50b402f8042009c002800b070a17ec2198605001600141c286cb1086) (ReplayFast.packedGroup 6 0x273c5a982f3006e33d402b85e71b1a24e43cb86c90d06094a030cb5917563fdc01b902b00c10266002801d0faa009c00b89450e9a1e2448e8bc7013217ec08387a90f4e0ea42e080b3020300141ae831703b6078c1138101094a041431c84c908f9042e0058aaf15522a74553890f0e4e00943ae4107803a1f54066c2790dca1e1204cc91d176603dc2e1854f0aca033413c807b0f0d009e083801d0e72009c04c801d0f12042c48e40278f8e026400e81070e721e2448e810b013200fc083801d0e72323c3c48027016f170c07b4027820e026400e87390f1224745e3891b17ca009c05b8890820300141ae822705b214942f785bf1d3e0c6205bc005037e2eac00b85710bda00dc080835d014202dc35e86d1095a0436002835d067e2ef42c683fb1ae904060e48244816f001477b83db016e0402083c099003a1f54085891d020e1e22085c03f17ca2af45588ab915661844624410795621a1455c41019dfe0ce2013c03f1c1212ec3d48157154e2a8c30884e9004d03de4b880f681330264076c01d1b4d026604c801d112103765d38e0881331f1c00b87d5003a037435e80f90e721e2448e8bc70bf6026407640f9800a0d743688ef1177a050406b87491e55037600b801d0faa1ce43c4891d178e2f94111860301ba1f1c04cc01d0e721e2448d8b59175617ec3638033013203e458a409992362d6404c4033802e191c5968033155103fe26786de81bb397400587a70f52055c39c8aa915362a745518861088a02a2019c0331521012e0028373034a061c038403385e60f8469b8d450741007606e801d00660e9c3ca80ff009605c448e8bc706063faa025c005002e012c47080b281ff001400b804b01b3076405940b1965a27ac548404b81ba007400b8033074e03643a787c90162170c0258bc9137d036606c803f00660e9c00e80c481b31e54019404b8f12251c3e48b3f0d3900e6002835f04bd00ce06e8299003b1f1c0028017003a001400b804b007206cc05980051f9a0d7434c8227094a11dc019404b800a005c00e801701ba00e402586e104ba1d3c3c48c8f123a170c5f28e0901ed012e002803901ba005c2fd801d000a064c0d68699059a1b841ae81b30da20af417180d9188203fc0b8891d178e1ea41d48e01020a3894025904f0fb903fe23c8d791f79007600e80b28073001400b8039016503de57580f7153903ee3a78c8e81f3070457540ed953a397471740b18d4e062a04cc0b100f61fa44f54039800a037400b800f06e603ac16c822701da03c43a7803f00721e24647891d0b8602644b88aeb01ef01ec57240f1800a1a6482282150c7d00e6002800f002e0dcc11380dd01d61d3c01f8c8f0b8200e2076c08b002e03746bc8e0519ee05c4758866b09de17ec4a380ed191e170c575807b153903b672e86f300f62c5206ec005002e037405940e5980e001206ec0170baa0e7a01ac5490d3e1d042de8d49006a3dac1724099800a2a9c5248aa30d0e026200bc0172066039406e8f3301d903be00281750d861fe206ec0dd01ca3cfc076c0e51565037600280ed11c203740728017074e2afc0fe891d178e2acc2e187951fd503b606e8017074e1ae40728789123a2f1c18189be81cb1f1c00b40e197b2001206fc5ff000903763e2801681a33c9c00240c3800a030c00e40c58606323a013c00b154605941e14017802e009c07340738d5a037200bc0270532009c562802715760314013801700e6034206ec757000903460028a9912d22af45598303032e19e433d8ab11496238479f4073800a1d640628027002e188c3638c1b153225a45598a4b0606153c33d8547191e1e241d883b3123a246c3f5842f175616a41d680230e7a04c41cb807304510326002866b0cf619cc3ab8a5a818b009c14c8005004e005c0628b1f155e2bac0648a9709460bcc2058a610b32167456c824d148503265758e9b05de4082062c0271576001401380c90946005c06285fb1fa6246c448866d11c208c455940c5804e03242b885fb018a19e433d8ab1004e005c0028ab3149616741268a2c819303245708b3905de050a064c0c91122034433d80c9036e0014104866c81a317ec3c4891b1756248c5b68027018a2af47e2857718b9032601380170ae20bbc2fd80c50cf602fc00283d31495031601387891246246c5b68bab1f8a2af430b8b6f11b215e42c14027800a005c013822d043e03143ea831d047219cc5d78d170566177c1ae81cb0142284c05580f8818b009c10f822d002e1f5411c86730f122ebc48d82b31756024c0884027804e2c7c4ca8aaf018a1f545968b430ce624740978bc710ee380c06486c715d6170c2a783df0042227409e80cd152e0bcc36c8d9d00e6186c098807509ba27ba066c5910b3a2bec0508a4281932c7c5968b43123a23d45e386731ec62c9c20787a70f523d544e58617072a16b46ce40c5804e2bac74d87d5004e2abc58f8b2d168624745e380c515d600844ca8e0310c204e454b82f312462db465c867301922b640668a6107fa0e72066cb2d132a2c7c11185fb1ec62c9c20787670e6a0f72065c0051d9a27ca064c0050c424082062c02715d63a6c044c02f05de02fa03fc00506ba0bbc50985ed005e078427683f910723dc471c80b518d6173c03f85be80e324ec0024027800a009c03887d5018a032c04487890192)))) (q (q (ReplayFast.packedGroup 6 0x4645ce8efa8047008c05081108047004c0148017068a008c11380bd112214f434c84771e9900ae2e785ef099216fa013ce9f1ff1008e0508fdf000a005402980130056009c01480a111221514229848b09be019c00b83451b9237f40008f890bf61c2c3228fc9006e00f42c88a5112ea008c49e8bc711a60ea410d8105013a360c07f40238e521cf41d680230d0608a40ef89311266225c4578c6f197211ac02287f2807b0b9c39484df12e2293c56d8db70bbe24fc49e8c6f178e21dc2338dfb1c060e0403a85b90b82204201bc08b099606ec36f852d0876182a015c0a1002a251a014c005057a018c252402781923bba009c00500a6005400b8013004e02cc01b4013800a00a40078891000a00540298029001e1af44d48017068a00ac0d283c900e2048c08c80f3032200140098f651ed6116c18984248067001402582a3101e12040eb845b030900a60508fdf01420444005802b002e0d14113850701420c8402981a5021200543a78891128e3724245853f08ee017c49889331256334465c82491756214c06e8e1900660b9c011820504b621cc446835b0052164457786f3022e0b142ed803d1f12359418a8727013e00b201ec005044e1d24630853109aa132c766810480530b9c70c80dd15be2b6c37980410bbe00f40144033912214fc4a38507011600cc30685c10bf601f47c48591100e082c18a407d8e9e293c56f86f315c6363420b822f04f9017e0158017068a089c05088910a7e122c6e48015128e141c04581a500a61d3c701805f0236026c4b8807d127e25046688cb90131026e2c88218813303745278adf0de61e9c2e2813d126e325c3b7822f12d501f608d8e1900461a0c12d8adf02d602c202fc0330c1a17042fd84ba805700140298015002e057402f830101421884015837880bf16440ae4037806e3cc41ac809a80a7001403e80b3000a03ac448800501d60e6c00280eb00fa017c34d805280bf001407587bf000a0054075873900fa02641118017068a017c18680b7127e24f44a08cd1178e32e405485ed05460e2c2fd880508fe12047dc8013118a0ea40e988f302260c7a054c0a91c5e16643798acc8153002c70180dd158e2b7c37987a70f520ecc2e280a9092a1d943b7873107b902de002807d002a0c3404c805f01d602dc17d87850b32351c54140b7800a005403e830d0132017c70c80eb0d8e02dc2cc896d159a2a0c37982f307c22d4c2fd8023005a38bc0cf8615057624ac425813110ea127c1d140b7800a01f400a830d0132017c70c80eb0e72191c11189710afe2a1456f87b70f6a2f8417986f30bb617ec011819f00f220fc058893119a231cc0d5833501b6161a058c6350f4e046c2e281388133001403e80b1016501f604c80f7073602fc04c80f71122005c05b809901ee0d1406587bf002a01f413c80010f09032e00281e1034a032c385864509f613fc228860d044220ec13686ae81ef09ac0024099800a02dc00a80170132057407580ed8b3203661828ad8816f001405b889101d619b205bc005016e39541e584ed002e0d140ba8def082a25ea05bc015016202d6188859d02b902c600280eb0142224204cc2d306a20c42042c18f069e0a2a03dc0f30dea1d1432f4037831e0d6412840158faa00dc3de80170d4a40a46d38011800a005435b8010806f1f5400b8037206e1ef4037c06f000900de01b866d000a00dc1048890806f00143ea81751e8100ce2f78274804f29841ac8a42803b001476a87dc802f0074088801d0736001400b80d9003a0e6c00e8111003a06c401b8239167e246c5ac817f002e009c019828b05e60b7c03bc0b3000900de3e28026806700cc0e68367000a07340428b8b046900ce0f48110806303e430186bc804f00741cd801d043e05fc00b80270d3200c414582b305e6060423c8dc70cca1c8c4374031800a005c013801d006208e410f82c1031e1a3403b8110804f00740188239043e05fc00b81b1167e246c5d58b59004e00cc14582b316a6285c014872303de0ab40e54033804e0074018823903622cfc48d8bab123a087c0bf80170482153c0198261022100ce47a81b104720a4c17e8115062a0e6443d4031803a0e6c00e80e7000a00740198017048200c41c14033803a0e6c00e821f02fe005c01382410a9e16440e58d35065e0bf45a885db0971009e00e801706f6044200ec0ed0f8e005c00e80270faa01ec48e8bc700661b843d380b7006d01ee00287890cd61d3405f889100a71ddc0f08052806f00743ea8033006e1b843d385c1004e1ea41d48061135202fc448804b834a17b4025860d189616fa030c9f30009015e002869b0bad00de00286e10faa005c013801d06ba0b040d9874d07221e24407891d178e1ea41d48e0102020c5c05a8a130c6e17ec16682e31bde16fc71284e5177900ce00287d5004e007400b89450e9a1e2404c803701ee170c647878700661b1c0664033800a00740138017128a1d343c4891d0b862ecc2a7856512362d645d5803300f6121a01bc01d0f7e00143ea801d004e005c4a2874d0f12246c5d58b59013224745e380370f4e1ea40ab85fb124632e408583b100ae38640304057965a26245908ae51b0e02c454889cf0b921cdc0bd83b7024900de0028099003a1f540138017128a1d343c4891b16b22eac48e8bc70c8e17ec7b18fd91d66) (ReplayFast.packedGroup 6 0x15b47aa89cb004a055c15584e3027d000602080350f1200340098001013a00fc2ce800e809303940598348801f003c572400195762af40008abe8087019c04080d2807f246c5d5892316da0024009838d148628e41e68a3a801b00240a8800900ee010c01f83a7001a00243e3903700920c0c26b404980121f34379801680871f1401fc009016a00d63ea8018804700242b040178012091a006c0170f8e0e9c00487c50046170c3368009001a1f342ce86a5169228da011c0170f8e2aca00bc017003300247a0400d8026018c6f0800d0012176405f40178026040c004859d0faa3cc452140118bca0fa43db40098012005a007cae115d60004571400980be00440048019001e19ac06381d90e99003e009806f0c0a00d4007803f2052031200cc009002200647db80eb0089006600980110012008c01a800f007e40a46478461003100fe004800f01d6369a01ac03f001207640098011006900fe008803f0086011602980ae8087004c3cc800f199e004c00780110012008c00c803f20521e24559800f00b22b1201fc0130022002407580358f3a0332011c03f01dd002600780fb008a03b40118009001e07946d34009808a03ec00780b10012008e181804c8013003c6d380fb001e004402280b1006a1e9c4988ab30a9e166435c8cd1004624cc65c8c6f191e2afc04685f70ae2012424681a900862ae455d860f1d4a142c730844105ee0c9400486531132093a021c07500221ae400787a7126224cc65c8c6f157e010c0098a8d0f3a2af43928f7b1a4e105a046c011001e0232058c011002602c43cc8f0881db004402082c28163004400785fc808b00440098045007e02c468880f501f200342028bbb1076162c24080ed02b903ee00883a7001e0a62026c00f002240a407d40118f8a0042002c04d0009041e1608004820b3f2400241018ff2001207fce55000903e61638004814f029c00240eb91c20012074ce930009039e263800481cb380400240df87a6001206ec1050009036e08c800481b31c3400240d58fba0012069cde9000903464a28004819f03ac00240c989da0012063cfab0009002e00583c28187219c00240bd9d9a001205ccef7000902de25280048167284c00240b1941e0012056ce39000902a61e38004813f38dc002409d91f2001204dc35d0009026618b80048123002c0e7408586320012041c3bd000902060f1800480fb076c002407b83c2001203ac1d3000901a61b8800480c70d7c002404586c20012021c377000900561b980048023005c02187bf000a010c009801100d226a400780150cd601140484015800a010c009801100d226a400780150d2a01160228e211122001434a80690fda106c13b807b0712033c3a38f6b02b61c4c06a4045800a1a541b088271bce1c440228542802b0054008806900ea003c8148ab30b32018a03ac0050086004c008806906c222440dc8d11074a0c5a034c00506ee0342021c00f158a001400980110a92010c470807d00e9010e00280430d56238407287d919d20f1403480d31c9202040de8ea701063a3c4fd80b8810700141e28cf31d1d01f60078b7480eb003c3de8005001e00444708013008640a400a848b0baa2acc031c789001e0166005891d178e38bc469828f0a9e170c5d9856512362eac43b87eb00260e345408abb00fa0fdc20983ad00b2179412d887d0771010e0028ce9104d004600b8011008500d6007830280230044007801500ea2b1400790290916020c2ea8303006a018c6474083801e40a42ae8fe10606247448d87eb09ae2f945d58c231572003c814854710ee2ecc37e807d80160a3c009838d15662aec54083c30a9e104c1d683f702a605342f2856f0b6e049c12d40758026017c01fc00506c2283c68880f5001a3b4a01ac6e1006a00fa031c0630b223aba031ca4f0d0e2b7a02fc00f0f7901162018fba80230044021c00f1b4d005e00780e68023003c00887bc801f004c3cc800506e6004c1de80170632402422680cf001e063c10f8043002a08e434684c7010a1e2448d8bab00820a4c14e8b4f18ca072c2ed8cbe8087005c061800f073501063ce8012801f001400983bd002e40243ea84c7001e1d344d481a5002a0dcc18c8bc5089a033c0328891024203cc0a281bd0f3a033402085c30b3201146474041949e2bac5638041055e246c5d5808307a232fa00bc0050026005c3cc80430482131c00780e8808700143ea80170026131c007801504f2010c2e18599008a2d245664043801625c45278aeb15be0104021402381ba262200bc0050026040c07580e90f8e00143ea80eb0026040c00a85c304f222442cc8017131e2b645418acd1ece2b4401f8b4913761844191802c802f0014009810301d61f54448859901b2083c0c88184802b1814009c0231e82008c009801700be001400a88e10046369a00ac0230026005c00a805fa0521ef406f8da6802b008c6d380170046017c0738013074e005455f8ab90de60dd449587bd03ca2acc2a783271576183c4e1881280bf00140ba87bd00471f1c009c013002a0a62009c005004602cc00940538ce63bba009c023002619b2025c005057a068c0634013800a005c1a280130046284c02980ad1811008e0028053002e008c0078d40808b29341a78a8280831084527403d800a3b3472b4037800a06943868e37009a)) (q (ReplayFast.packedGroup 6 0x11cc01d80d48023000434b879d003200040068009004a0e1435f86f3000e1d3c37b86c7054e1b3400886dd0e5600742a785c31c5e004c498892b0efe184c30a81170a22334445a88750bc617942898d6f0ade081403c8051014a03040928851010e070c3d883a2803b000436680110dba211400086610032002c00386bd135200c420d80bf001600640d280150066036a008c001004a003400486cd070a1afc00386f70bf6004403586ce80230094000800900160e1436686bf0de617ec717892b17560a9c00886ef136a176c5a8401184c2002a003c7950002002c00380570cc1001e00c8001004a00340048385003a088c36386bf0bf600dc01786ef0d9a153c2e18e2f126224cc4958cd1116a32e45d588531c9e004401086dd0e721cac6b7801303da15bc30a883311160c6c048805b000d00be00580090002007405c8211005e0f6c36685a700aa1b3a01bc001004a003400485fb0d7e0e1400e86c7054e1b342a785c31c5e24c44958bab10ea00dc377809707c232547278b53136a0b140088be1033e05dc4258cfb07460ec413340378002002c36680390dba163c367836b00ed00be00580010a4e02e2010c0010cc2002c0678076803b0094004800b00021b8437980d10d7d004e0008009004a1afc366872b03cd002e00086610f8e002a007c0d70a760072005c0190002009400486c1070a0b2c394800b0dba19d400780130dde00843f286f10c2e00bc04e80410ded00be00080250012185c3778729054e025c1f08c59137616b436940218032009400080130dde003c360800b0dba19d41c287290596008437b81f9005e3284367402f80320004165800b0dba008436189a9017e008e00a80368043000403486cd0b1e1b3c065859a80270004012800f00161b7436083850e5200843788013108e1b3a009c00100320b2c00586c1001e0084009802306d9004e00086dd070a027415380130d9e197405f402180320004007800b0dba0b2c01086cd108a00643618101017d008600080090136032407f80c30d9a02ec1d4843d0a9e170c60088d2801f000400c8009004a0034360800b0dba19d41c287290bf61f943788617005e1bdc01086ef001e279c4748b6d18de2f1c4a08907187a393c6f286e70eca32bc5aa8337002e13c2010c0010bf6002c36e86c1070a0084367801304ad008600c80010012009400682cb001600bc04d86c10dba17ec37883850fca19d414186170e52008c3668093054e129c0a5855300420f7c49f893d10c2380c3c0889d11ea03f409e402f803200040128009001a1b0400586dd0bf61bc41c287e50cea0a0c30b87290596027415380130d9e01fc3778c791a7e0f8429b893d012a1b4c5e384c316aa380c24c4013803200040048025001a1f9433a86f10506185c2328cd91e3e0eac474400b8032000401280090d820e1439482cb002600bc377800b0de2185c01f86f70cee01064f3856b001d00fe00c800100121f9404e8097005a1b32005c01900020024012802f0dde004c36083850e520b2c36685c301ee1bdc33b803f0d9e177c6db804f001e324c49e86fb0df2186c43b800a807f009400c800100121b0401786ef059603dc37b81f90cee004c36685c309160e143948571007e38bc02789bb1262178c2f283e718de0a14114403f8012009400080190ae21b0416580f70cee1bdc00986cd0b86153c017848b070a1e7400080250012003437c86fb0dde07e439482a7012e34fc3f88bc1127e24f41d9861918de21dc09c8655112a0b22017c0190002002401280130d820e1439482cb01be1b3437b86770b8600bc36785df1b6e013c649893f127a1bec37c8c6f10ee37ec005402f8136028405980aa80270064000802500121b041c2872905961b3401786cf0a9a00fc2fd86f10c2e01043778045054e027437b867713ce23a45b68c6f178e250448388610f4e393c6f28012808b002401286170e52052c69f40418c0a000400c8009001a00941658385007e17ec37886c101be19dc14186f70c2e1b3401786cf0a9a122c39482a70296144461e804b05c2077c1d584df115e241481a403f80320024000806c805f000401786ef007e1bc4020807b01d601a4056838a8083009400083850e521bdc33b8c5b04ad00fe0048025000200fc01786ef0bda0e14394879d008e0a9c04b80bd1a7e0f84030893f128226ec37b867718e632e42e0876509ea14cc4a986c4807f009400c8009000200bc37783850e521b843f2879d008e038405e86f703f200fc1a2834d01321b1404080b68017009400687290a9e05640a6800b07260e041cb86190f7500fe00086ef054e025c63b403581b218f422980b6804b006400086ec8047020c04d80a901ce012200cc0011019004e004800d0b96005c0c68851002605ba00bc009001a17242e58138802717a42f3825a801f31c43d9400d80022fca004c84300030004004807680030064000800d002602743ea8044801b000400b866f00450006009879900120544006800900020d1401280e91812003c81b4025800200340128299001a002481b80730d4900961a280090166004c041809d010a30240548def1c4a029a000c00900ee0002007c0130106002404d80a901ca02cc0478bf68003000402080350f12248c5b68cb9123a23d45e38013071a265458f8f63164e2cb42078c8f0f52) (q (ReplayFast.packedGroup 5 0x1c00483850866004437780130d9a153c2e18e2f009e134c4dd8931126624ac2f185e50d9e0f9c1f08661116a32e45d583b704b60a9c0018243013a1b7437b868f1bca32043738125002a187430f82a10182028a00ac00b000a006400080250012003c003838500221bbc21980130d9a170c4dd83e1054e198426986cf0006090c36e809d0dee1a3c717893319723794124804f0bca178c01686d505ea0992001c019000a000401280070012003c00683850026004421986cd009e178c37785c313760f9c2f282291c5e24cc12486bf0e76355c001802c8027006414c8605003200140008009004a001c007800d00260044377838508660a9c04b8d4707c224fc49e8941137631cc5e38cb91c062d541d986cd002e35842e483df027a227400d86f7002a1b743478c990a22105c29a84c304b61b4c30f829b01c639dc11589ea802b002400780250002001400c800b002600441c286ef054e351c49e8bc716aa0ea400d86f70d320dec36784a90d8a00540788099013e0b3431d80dd09f23f0a00dc0570015004e0008257000a00240068007004a000400780190e761afc00886ef070a10cc6a383e1127a052c4dd8f13178e23d42718fb90c6a2df41d9805d024a098c46682bf0b99004600c82990032002c00981070022020c04d80a907e2006c072804317ee085c43f8e25084a06946f7401b81363ab2009c0010cc20064002800700120094007800100161cec35f8011070a10cc00f809b1d5a1bdc5fb821700261b342e18e2f1b8624cc495843d04922eac6ab8b4f096a1b3c40e80d680271814008c00506da00043308011011219b4005809b00520b6411381a500ca009c0154011800a0004153873b0d9a00440448660802300640028001004a0024006800f000e0e1421986cf0a9a052c2b382e1062a1a0c4988933102a09241cc86d4801f001400086f0800f0014004801900021f92002c79d000219843e380010cc200041c282a7001e1bbc1f085fb0d9a004c36e884500020a9c1c2800f0dde17ec1f08013003a001c4d48011000a2e7400d401d80ee002a00dc0010016003c2fd82a7070a1bbc1f08013003a001c4d48011034a0054038800501e6381401e8021003601f4082809911d63fec27d841f0dbe09b441d40218016019c0798e05000e036c82084cf09e50076005800713520044011807680270004004800b0d9a004434c80130d9e0154370803500ed004e00582430021003e00c82990002004c36e86cd108a002c04d801101420d1c059808b0e9217d4240810d1016003c31c80ac8027000400580110d32198404d809f00261d2411380768027002c32f8ee308ee) (ReplayFast.packedGroup 0 0x10cc21f1c002801900160004012800f001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2475526 : (runProg 6 (evenMask 217) (s2475526,get4 s2475526 0) p2475526).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1029 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1323 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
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
  intro h32 h44 h58 h59 h106 h112 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2475526 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3378,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z919,Z3995,Z919,Z919⟩,Z1571,Z2427⟩,⟨⟨(R u71 Z308 71),Z3606,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1063 6),(R Z4064 u32 32),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1789,Z2659⟩,⟨⟨Z522,Z3825,Z522,Z522⟩,⟨Z1274,Z4135,Z1274,Z1274⟩,(R u70 Z1950 70),Z2776⟩,⟨⟨(R u71 Z714 71),Z3927,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1420,(R Z2196 u59 59),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3434,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z950,Z4013,Z950,Z950⟩,(R u128 Z1632 128),Z2511⟩,⟨⟨Z368,Z3665,Z368,Z368⟩,⟨Z1110,Z4081,Z1110,Z1110⟩,Z1829,Z2680⟩,⟨⟨(R Z578 u108 108),Z3861,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨Z1322,Z4158,Z1322,Z1322⟩,(R u71 Z1993 71),Z2805⟩,⟨⟨(R u112 Z778 112),Z3944,(R u112 Z778 112),(R u112 Z778 112)⟩,(R Z1453 u61 61),(R (R u44 Z2248 44) u48 48),(R u125 Z3155 125)⟩⟩,⟨⟨⟨Z161,Z3509,Z161,Z161⟩,⟨Z977,Z4030,Z977,Z977⟩,Z1701,(R Z2590 u113 113)⟩,⟨⟨Z428,Z3730,Z428,Z428⟩,⟨(R u71 Z1148 71),(R Z4099 u32 32),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1869,Z2697⟩,⟨⟨Z619,Z3884,Z619,Z619⟩,(R Z1373 u123 123),Z2043,Z2833⟩,⟨⟨Z845,Z3961,Z845,Z845⟩,Z1510,Z2329,(R u128 (R u112 Z3293 112) 128)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3563,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1019,Z4047,Z1019,Z1019⟩,Z1749,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z484,Z3778,Z484,Z484⟩,⟨Z1204,(R Z4117 u106 106),Z1204,Z1204⟩,(R u6 Z1912 6),Z2753⟩,⟨⟨(R u70 Z670 70),Z3909,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1404,(R u44 Z2119 44),Z2871⟩,⟨⟨Z886,Z3979,Z886,Z886⟩,Z1547,Z2395,Z3321⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3385,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z926,Z4001,Z926,Z926⟩,Z1579,(R u128 (R u112 Z2471 112) 128)⟩,⟨⟨(R u71 Z312 71),Z3613,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1073 6),Z4068,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1798,Z2663⟩,⟨⟨Z527,Z3829,Z527,Z527⟩,⟨(R Z1292 u58 58),Z4139,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u7 Z1962 7),Z2784⟩,⟨⟨(R u71 Z726 71),Z3931,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1426,(R (R (R Z2220 u105 105) u108 108) u123 123),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3446,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z955,Z4017,Z955,Z955⟩,(R u1 Z1644 1),Z2548⟩,⟨⟨(R u1 Z377 1),Z3689,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1120 7),Z4086,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1846 u108 108),Z2684⟩,⟨⟨Z587,Z3868,Z587,Z587⟩,⟨Z1328,Z4162,Z1328,Z1328⟩,(R u71 Z2000 71),Z2811⟩,⟨⟨Z792,Z3948,Z792,Z792⟩,Z1481,Z2278,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨Z187,Z3517,Z187,Z187⟩,⟨Z983,Z4034,Z983,Z983⟩,Z1715,Z2595⟩,⟨⟨Z440,Z3739,Z440,Z440⟩,⟨(R u71 Z1155 71),Z4103,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1880,Z2701⟩,⟨⟨(R u6 Z635 6),Z3896,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1378,(R u112 Z2054 112),Z2844⟩,⟨⟨Z858,Z3967,Z858,Z858⟩,Z1518,Z2346,(R u128 (R u112 Z3302 112) 128)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3570,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1029 u5 5),Z4051,(R Z1029 u5 5),(R Z1029 u5 5)⟩,Z1763,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z496,Z3786,Z496,Z496⟩,⟨Z1215,(R Z4121 u106 106),Z1215,Z1215⟩,(R u6 Z1920 6),Z2758⟩,⟨⟨(R u70 Z679 70),(R Z3913 u32 32),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1408,(R u44 Z2128 44),Z2882⟩,⟨⟨Z895,Z3983,Z895,Z895⟩,Z1553,Z2401,Z3331⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3401,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z933,Z4005,Z933,Z933⟩,Z1586,(R u57 Z2493 57)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3635,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1086 70),Z4073,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u44 Z1804 44),Z2667⟩,⟨⟨Z554,Z3835,Z554,Z554⟩,⟨Z1309,Z4150,Z1309,Z1309⟩,(R u7 Z1971 7),Z2791⟩,⟨⟨(R u71 Z732 71),Z3935,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1430,(R u44 Z2226 44),(R u125 (R u121 Z3137 121) 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3472,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z964,(R Z4021 u106 106),Z964,Z964⟩,(R u1 Z1655 1),(R Z2565 u58 58)⟩,⟨⟨Z391,Z3707,Z391,Z391⟩,⟨(R u7 Z1127 7),(R Z4090 u32 32),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1850 u108 108),Z2688⟩,⟨⟨Z599,Z3876,Z599,Z599⟩,⟨(R Z1346 u59 59),Z4166,(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z2005,Z2815⟩,⟨⟨(R u1 Z802 1),Z3952,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1490,Z2289,Z3231⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3524,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z996,Z4038,Z996,Z996⟩,Z1725,(R Z2616 u59 59)⟩,⟨⟨Z453,Z3754,Z453,Z453⟩,⟨Z1170,Z4108,Z1170,Z1170⟩,Z1886,Z2719⟩,⟨⟨(R u6 Z644 6),Z3901,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1385,(R u57 Z2072 57),Z2853⟩,⟨⟨Z868,Z3971,Z868,Z868⟩,Z1526,(R u112 Z2358 112),(R u128 (R u112 Z3307 112) 128)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3579,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1048,Z4056,Z1048,Z1048⟩,Z1774,Z2651⟩,⟨⟨Z506,Z3793,Z506,Z506⟩,⟨(R u57 Z1226 57),Z4126,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u6 Z1925 6),Z2762⟩,⟨⟨(R u7 Z695 7),(R Z3917 u106 106),(R u7 Z695 7),(R u7 Z695 7)⟩,Z1412,Z2170,(R u128 Z2890 128)⟩,⟨⟨Z900,Z3987,Z900,Z900⟩,Z1561,(R u112 Z2411 112),Z3341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3417,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z942,Z4009,Z942,Z942⟩,(R u128 Z1623 128),(R u57 Z2502 57)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3651,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1100 70),(R Z4077 u32 32),(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u44 Z1817 44),Z2676⟩,⟨⟨Z574,Z3854,Z574,Z574⟩,⟨(R (R Z1318 u89 89) u122 122),Z4154,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u7 Z1977 7),Z2800⟩,⟨⟨Z771,Z3939,Z771,Z771⟩,Z1439,(R u44 Z2237 44),(R u125 (R u121 Z3144 121) 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3498,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z973,Z4026,Z973,Z973⟩,(R u65 Z1679 65),Z2583⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3719,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u71 Z1139 71),(R Z4095 u32 32),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1857,Z2693⟩,⟨⟨Z607,Z3880,Z607,Z607⟩,Z1365,(R Z2033 u48 48),Z2821⟩,⟨⟨(R u65 Z821 65),(R Z3957 u106 106),(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1502 u32 32),(R Z2302 u61 61),(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3547,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1002,Z4043,Z1002,Z1002⟩,(R Z1743 u106 106),Z2627⟩,⟨⟨(R Z473 u106 106),Z3765,(R Z473 u106 106),(R Z473 u106 106)⟩,⟨(R Z1189 u32 32),Z4112,(R Z1189 u32 32),(R Z1189 u32 32)⟩,(R Z1900 u69 69),(R Z2726 u61 61)⟩,⟨⟨Z656,Z3905,Z656,Z656⟩,Z1395,(R u57 Z2080 57),Z2859⟩,⟨⟨Z878,Z3975,Z878,Z878⟩,Z1532,(R Z2380 u106 106),Z3317⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3593,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1055 u69 69),Z4060,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1780,Z2655⟩,⟨⟨Z513,Z3806,Z513,Z513⟩,⟨(R u57 Z1234 57),Z4130,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u70 Z1941 70),Z2767⟩,⟨⟨(R u7 Z703 7),Z3921,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1416,(R u44 Z2177 44),(R u128 Z2903 128)⟩,⟨⟨Z907,Z3991,Z907,Z907⟩,Z1565,(R u112 Z2415 112),Z3372⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3380,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z921,Z3996,Z921,Z921⟩,Z1572,Z2434⟩,⟨⟨(R u71 Z309 71),Z3608,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1065 6),Z4065,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1794,Z2660⟩,⟨⟨Z524,Z3826,Z524,Z524⟩,⟨Z1280,Z4136,Z1280,Z1280⟩,(R u70 Z1951 70),Z2780⟩,⟨⟨(R u71 Z717 71),Z3928,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1421,Z2214,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3441,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z951,Z4014,Z951,Z951⟩,(R u128 Z1633 128),Z2541⟩,⟨⟨(R u1 Z370 1),Z3668,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1113 7),Z4083,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1831,Z2681⟩,⟨⟨(R Z579 u108 108),Z3862,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨Z1323,Z4159,Z1323,Z1323⟩,(R u71 Z1994 71),Z2806⟩,⟨⟨(R u112 Z781 112),Z3945,(R u112 Z781 112),(R u112 Z781 112)⟩,(R Z1454 u61 61),(R (R u44 Z2249 44) u48 48),Z3158⟩⟩,⟨⟨⟨Z162,Z3510,Z162,Z162⟩,⟨Z978,Z4031,Z978,Z978⟩,Z1705,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z431,Z3733,Z431,Z431⟩,⟨(R u71 Z1150 71),(R Z4100 u32 32),(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1874 u5 5),Z2698⟩,⟨⟨(R Z627 u69 69),Z3885,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1374 u89 89) u123 123),(R u112 Z2045 112),Z2836⟩,⟨⟨Z847,Z3962,Z847,Z847⟩,Z1511,Z2335,(R u128 (R u112 Z3296 112) 128)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3564,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1022,Z4048,Z1022,Z1022⟩,Z1752,(R Z2643 u113 113)⟩,⟨⟨Z486,Z3780,Z486,Z486⟩,⟨Z1207,(R Z4118 u106 106),Z1207,Z1207⟩,(R u6 Z1914 6),Z2754⟩,⟨⟨(R u70 Z673 70),Z3910,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1405,Z2122,Z2875⟩,⟨⟨Z889,Z3980,Z889,Z889⟩,Z1549,Z2396,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3386,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z928,Z4002,Z928,Z928⟩,Z1582,(R u128 (R u112 Z2475 112) 128)⟩,⟨⟨(R u71 Z313 71),Z3620,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1074 6),Z4070,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1799,Z2664⟩,⟨⟨(R u44 Z531 44),Z3830,(R u44 Z531 44),(R u44 Z531 44)⟩,⟨(R Z1293 u58 58),Z4147,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u7 Z1965 7),Z2785⟩,⟨⟨(R u71 Z727 71),Z3932,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1427,(R (R Z2221 u108 108) u123 123),(R u128 Z3096 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3456,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z956,Z4018,Z956,Z956⟩,(R u1 Z1647 1),Z2551⟩,⟨⟨(R u1 Z379 1),Z3690,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1122 7),Z4087,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1847 u108 108),Z2685⟩,⟨⟨Z590,Z3873,Z590,Z590⟩,⟨Z1333,Z4163,Z1333,Z1333⟩,(R u71 Z2002 71),Z2812⟩,⟨⟨(R u1 Z795 1),Z3949,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1486,Z2280,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨Z188,Z3519,Z188,Z188⟩,⟨Z984,(R Z4035 u32 32),Z984,Z984⟩,Z1716,Z2601⟩,⟨⟨Z443,Z3746,Z443,Z443⟩,⟨(R u71 Z1156 71),Z4104,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1881,Z2704⟩,⟨⟨(R u6 Z638 6),Z3897,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1379,Z2060,Z2845⟩,⟨⟨Z860,Z3968,Z860,Z860⟩,Z1519,Z2348,(R u128 (R u112 Z3304 112) 128)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3572,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1041,(R Z4052 u106 106),Z1041,Z1041⟩,Z1768,Z2647⟩,⟨⟨Z501,Z3787,Z501,Z501⟩,⟨(R u57 Z1220 57),(R Z4122 u106 106),(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u6 Z1921 6),Z2759⟩,⟨⟨Z682,(R Z3914 u32 32),Z682,Z682⟩,Z1409,(R u44 Z2130 44),(R Z2883 u64 64)⟩,⟨⟨Z896,Z3984,Z896,Z896⟩,(R Z1555 u32 32),(R Z2404 u48 48),Z3333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3408,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z935,Z4006,Z935,Z935⟩,Z1614,(R u57 Z2496 57)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3642,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1089 70),Z4074,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1806,Z2671⟩,⟨⟨Z555,Z3837,Z555,Z555⟩,⟨Z1312,Z4151,Z1312,Z1312⟩,(R u7 Z1973 7),Z2792⟩,⟨⟨Z735,Z3936,Z735,Z735⟩,Z1431,(R u44 Z2227 44),(R u125 (R u121 Z3138 121) 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3489,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z966,Z4022,Z966,Z966⟩,(R u1 Z1656 1),(R Z2567 u58 58)⟩,⟨⟨(R u65 Z396 65),Z3708,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1129 7),(R (R Z4091 u32 32) u106 106),(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1851 u108 108),Z2689⟩,⟨⟨(R Z601 u5 5),Z3877,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1347 u59 59),Z4167,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z2011,Z2817⟩,⟨⟨(R u1 Z804 1),(R Z3953 u32 32),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1491,(R Z2297 u61 61),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3540,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z998,Z4039,Z998,Z998⟩,Z1731,(R Z2618 u59 59)⟩,⟨⟨Z459,Z3756,Z459,Z459⟩,⟨Z1176,Z4109,Z1176,Z1176⟩,Z1889,(R Z2721 u61 61)⟩,⟨⟨(R u6 Z650 6),Z3902,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1389,(R u57 Z2074 57),Z2854⟩,⟨⟨Z873,Z3972,Z873,Z873⟩,Z1529,(R u112 Z2359 112),(R u128 (R u112 Z3309 112) 128)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3581,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1051 u69 69),Z4057,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1775,Z2652⟩,⟨⟨Z507,Z3801,Z507,Z507⟩,⟨(R u57 Z1229 57),Z4127,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u70 Z1935 70),Z2764⟩,⟨⟨(R u7 Z697 7),(R Z3918 u106 106),(R u7 Z697 7),(R u7 Z697 7)⟩,Z1413,(R u44 Z2171 44),(R u128 Z2893 128)⟩,⟨⟨Z902,Z3988,Z902,Z902⟩,Z1562,(R u112 Z2412 112),Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3424,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z945,Z4010,Z945,Z945⟩,(R u128 Z1626 128),(R u57 Z2503 57)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3654,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1102 70),Z4078,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1822,Z2677⟩,⟨⟨(R Z575 u108 108),Z3858,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨(R (R Z1319 u89 89) u122 122),Z4155,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u7 Z1978 7),Z2801⟩,⟨⟨(R u112 Z772 112),Z3940,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1440,(R u44 Z2238 44),(R u125 (R u121 Z3148 121) 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3500,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z974,Z4027,Z974,Z974⟩,(R (R Z1687 u105 105) u113 113),Z2586⟩,⟨⟨Z421,Z3721,Z421,Z421⟩,⟨(R u71 Z1142 71),(R Z4096 u32 32),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1860,Z2694⟩,⟨⟨Z612,Z3881,Z612,Z612⟩,(R (R Z1370 u89 89) u123 123),Z2038,Z2823⟩,⟨⟨(R u65 Z824 65),(R Z3958 u106 106),(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1505 u32 32),(R u125 Z2310 125),(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3550,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1003,Z4044,Z1003,Z1003⟩,(R Z1744 u106 106),Z2630⟩,⟨⟨Z474,Z3767,Z474,Z474⟩,⟨Z1194,(R Z4113 u106 106),Z1194,Z1194⟩,(R Z1901 u69 69),(R u125 Z2728 125)⟩,⟨⟨(R u70 Z661 70),Z3906,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1396 u32 32),(R u57 Z2081 57),Z2860⟩,⟨⟨Z880,Z3976,Z880,Z880⟩,Z1534,Z2382,Z3318⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3596,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1056 u69 69),Z4061,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1783,Z2656⟩,⟨⟨Z516,Z3817,Z516,Z516⟩,⟨(R u57 Z1235 57),Z4131,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u70 Z1944 70),Z2768⟩,⟨⟨(R u7 Z704 7),Z3922,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1417,Z2181,Z2908⟩,⟨⟨Z911,Z3992,Z911,Z911⟩,Z1566,Z2419,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3382,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z924,Z3997,Z924,Z924⟩,Z1573,(R u128 (R u112 Z2464 112) 128)⟩,⟨⟨(R u71 Z310 71),Z3610,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1067 6),(R Z4066 u106 106),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1795,Z2661⟩,⟨⟨Z525,Z3827,Z525,Z525⟩,⟨Z1283,Z4137,Z1283,Z1283⟩,Z1952,Z2782⟩,⟨⟨(R u71 Z720 71),Z3929,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1422,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3052⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3443,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z952,Z4015,Z952,Z952⟩,Z1634,Z2542⟩,⟨⟨(R u1 Z373 1),Z3670,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1116 7),Z4084,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1837,Z2682⟩,⟨⟨Z580,Z3864,Z580,Z580⟩,⟨Z1324,Z4160,Z1324,Z1324⟩,(R u71 Z1997 71),Z2807⟩,⟨⟨(R u112 Z784 112),Z3946,(R u112 Z784 112),(R u112 Z784 112)⟩,(R u125 Z1458 125),Z2276,Z3178⟩⟩,⟨⟨⟨Z163,Z3512,Z163,Z163⟩,⟨Z979,Z4032,Z979,Z979⟩,Z1707,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z433,Z3735,Z433,Z433⟩,⟨(R u71 Z1152 71),(R Z4101 u32 32),(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1875 u5 5),Z2699⟩,⟨⟨(R Z628 u69 69),Z3886,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1375,(R u112 Z2048 112),Z2838⟩,⟨⟨Z854,Z3965,Z854,Z854⟩,Z1512,Z2337,(R u128 (R u112 Z3298 112) 128)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3566,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1025 u5 5),Z4049,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1754,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z490,Z3783,Z490,Z490⟩,⟨Z1210,(R Z4119 u106 106),Z1210,Z1210⟩,(R u6 Z1915 6),Z2755⟩,⟨⟨(R u70 Z676 70),Z3911,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1406,Z2124,(R Z2880 u64 64)⟩,⟨⟨Z892,Z3981,Z892,Z892⟩,Z1550,Z2398,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3388,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z929,Z4003,Z929,Z929⟩,Z1583,(R u112 (R Z2483 u108 108) 112)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3632,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1076 6),Z4071,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1800,Z2665⟩,⟨⟨(R u44 Z542 44),Z3832,(R u44 Z542 44),(R u44 Z542 44)⟩,⟨(R Z1294 u58 58),Z4148,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u7 Z1967 7),Z2786⟩,⟨⟨(R u71 Z729 71),Z3933,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1428,(R (R Z2222 u105 105) u123 123),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3462,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z960,(R Z4019 u32 32),Z960,Z960⟩,(R u1 Z1650 1),(R Z2562 u58 58)⟩,⟨⟨(R u1 Z383 1),Z3691,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u7 Z1124 7),Z4088,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1848,Z2686⟩,⟨⟨Z593,Z3874,Z593,Z593⟩,⟨(R Z1344 u59 59),Z4164,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u71 Z2003 71),Z2813⟩,⟨⟨(R u1 Z798 1),Z3950,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1487,Z2281,(R u128 Z3199 128)⟩⟩,⟨⟨⟨Z189,Z3521,Z189,Z189⟩,⟨Z986,Z4036,Z986,Z986⟩,Z1720,Z2610⟩,⟨⟨Z448,Z3749,Z448,Z448⟩,⟨Z1158,Z4106,Z1158,Z1158⟩,Z1883,Z2707⟩,⟨⟨(R u6 Z641 6),Z3899,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1383,(R u57 Z2067 57),Z2849⟩,⟨⟨Z863,Z3969,Z863,Z863⟩,Z1520,(R Z2351 u48 48),(R u128 Z3305 128)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3574,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1043,Z4053,Z1043,Z1043⟩,Z1769,Z2648⟩,⟨⟨Z503,Z3789,Z503,Z503⟩,⟨(R u57 Z1223 57),Z4123,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u6 Z1923 6),Z2760⟩,⟨⟨Z686,Z3915,Z686,Z686⟩,Z1410,(R u44 Z2132 44),(R Z2884 u64 64)⟩,⟨⟨Z897,Z3985,Z897,Z897⟩,(R Z1557 u32 32),(R u112 Z2409 112),Z3335⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3410,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z937,Z4007,Z937,Z937⟩,(R u128 Z1617 128),(R u57 Z2497 57)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3644,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1091 70),Z4075,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u44 Z1810 44),Z2674⟩,⟨⟨Z559,Z3839,Z559,Z559⟩,⟨(R Z1316 u89 89),Z4152,(R Z1316 u89 89),(R Z1316 u89 89)⟩,(R u7 Z1974 7),Z2796⟩,⟨⟨(R (R Z763 u32 32) u48 48),Z3937,(R (R Z763 u32 32) u48 48),(R (R Z763 u32 32) u48 48)⟩,Z1433,(R u44 Z2231 44),(R u125 (R u121 Z3142 121) 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3491,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z969,Z4023,Z969,Z969⟩,(R u65 Z1670 65),Z2579⟩,⟨⟨(R u65 Z399 65),Z3710,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1130 7),(R Z4092 u32 32),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1852,Z2690⟩,⟨⟨(R Z602 u5 5),Z3878,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1348 u59 59),Z2017,Z2819⟩,⟨⟨(R u1 Z808 1),(R Z3954 u32 32),(R u1 Z808 1),(R u1 Z808 1)⟩,Z1499,(R Z2299 u61 61),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3545,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z999,Z4041,Z999,Z999⟩,(R Z1741 u106 106),(R Z2619 u59 59)⟩,⟨⟨(R Z469 u106 106),Z3757,(R Z469 u106 106),(R Z469 u106 106)⟩,⟨(R Z1184 u32 32),Z4110,(R Z1184 u32 32),(R Z1184 u32 32)⟩,Z1890,(R Z2722 u61 61)⟩,⟨⟨(R u6 Z651 6),Z3903,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1390,(R u57 Z2076 57),Z2856⟩,⟨⟨Z875,Z3973,Z875,Z875⟩,Z1530,(R u112 Z2369 112),(R u128 (R u112 Z3310 112) 128)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3589,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1053 u69 69),Z4058,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1777,Z2653⟩,⟨⟨Z510,Z3803,Z510,Z510⟩,⟨(R u57 Z1231 57),Z4128,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u70 Z1938 70),Z2765⟩,⟨⟨(R u7 Z700 7),Z3919,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1414,(R u44 Z2172 44),(R u128 Z2899 128)⟩,⟨⟨Z903,(R Z3989 u32 32),Z903,Z903⟩,Z1563,(R u112 Z2413 112),Z3352⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3425,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z947,Z4011,Z947,Z947⟩,(R u128 Z1628 128),(R u57 Z2505 57)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3661,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1103 70),(R Z4079 u106 106),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1826,Z2678⟩,⟨⟨(R Z576 u108 108),Z3859,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨(R (R Z1320 u89 89) u122 122),Z4156,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,Z1979,Z2802⟩,⟨⟨(R u112 Z775 112),Z3942,(R u112 Z775 112),(R u112 Z775 112)⟩,(R Z1450 u61 61),(R u44 Z2239 44),(R u125 (R u121 Z3149 121) 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3501,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z975,Z4028,Z975,Z975⟩,Z1693,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z424,Z3725,Z424,Z424⟩,⟨(R u71 Z1144 71),(R Z4097 u32 32),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1863,Z2695⟩,⟨⟨Z613,Z3882,Z613,Z613⟩,(R (R Z1371 u89 89) u123 123),(R u112 Z2039 112),Z2824⟩,⟨⟨(R u65 Z830 65),Z3959,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1508,(R u125 Z2318 125),(R u128 (R u125 Z3239 125) 128)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3551,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1004,Z4045,Z1004,Z1004⟩,(R Z1745 u106 106),Z2639⟩,⟨⟨Z477,Z3775,Z477,Z477⟩,⟨Z1196,(R Z4114 u106 106),Z1196,Z1196⟩,(R Z1902 u69 69),(R u125 Z2735 125)⟩,⟨⟨(R u70 Z664 70),Z3907,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1402,(R u57 Z2083 57),Z2862⟩,⟨⟨Z882,Z3977,Z882,Z882⟩,Z1545,Z2393,Z3319⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3599,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1057,Z4062,Z1057,Z1057⟩,Z1784,Z2657⟩,⟨⟨Z519,Z3823,Z519,Z519⟩,⟨Z1237,Z4133,Z1237,Z1237⟩,(R u70 Z1947 70),Z2770⟩,⟨⟨(R u7 Z706 7),Z3925,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1418,Z2183,(R u57 Z2926 57)⟩,⟨⟨Z913,(R Z3993 u106 106),Z913,Z913⟩,Z1567,Z2421,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3384,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z925,Z3998,Z925,Z925⟩,Z1578,(R u128 (R u112 Z2469 112) 128)⟩,⟨⟨(R u71 Z311 71),Z3611,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1071 6),Z4067,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1796,Z2662⟩,⟨⟨Z526,Z3828,Z526,Z526⟩,⟨(R Z1291 u58 58),Z4138,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1958,Z2783⟩,⟨⟨(R u71 Z723 71),Z3930,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1423,(R (R (R Z2219 u105 105) u108 108) u123 123),(R u44 Z3072 44)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3445,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z953,Z4016,Z953,Z953⟩,Z1640,Z2545⟩,⟨⟨(R u1 Z376 1),Z3684,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1118 7),Z4085,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1841,Z2683⟩,⟨⟨Z586,Z3866,Z586,Z586⟩,⟨Z1327,Z4161,Z1327,Z1327⟩,(R u71 Z1999 71),Z2808⟩,⟨⟨Z786,Z3947,Z786,Z786⟩,(R Z1475 u89 89),Z2277,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨Z164,Z3515,Z164,Z164⟩,⟨Z981,Z4033,Z981,Z981⟩,Z1710,Z2594⟩,⟨⟨Z437,Z3737,Z437,Z437⟩,⟨(R u71 Z1153 71),(R Z4102 u106 106),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1879,Z2700⟩,⟨⟨Z633,Z3895,Z633,Z633⟩,Z1377,Z2049,Z2839⟩,⟨⟨Z856,Z3966,Z856,Z856⟩,Z1513,Z2339,(R u128 (R u112 Z3300 112) 128)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3568,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1027 u5 5),(R Z4050 u32 32),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1760,(R Z2645 u123 123)⟩,⟨⟨Z495,Z3784,Z495,Z495⟩,⟨Z1212,(R Z4120 u106 106),Z1212,Z1212⟩,(R u6 Z1918 6),Z2756⟩,⟨⟨(R u70 Z677 70),Z3912,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1407,Z2126,(R Z2881 u64 64)⟩,⟨⟨Z894,Z3982,Z894,Z894⟩,Z1552,Z2399,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3390,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z931,Z4004,Z931,Z931⟩,Z1584,(R u57 Z2490 57)⟩,⟨⟨Z315,Z3633,Z315,Z315⟩,⟨(R u6 Z1077 6),Z4072,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u44 Z1801 44),Z2666⟩,⟨⟨Z548,Z3833,Z548,Z548⟩,⟨Z1306,Z4149,Z1306,Z1306⟩,(R u7 Z1968 7),Z2790⟩,⟨⟨(R u71 Z730 71),Z3934,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1429,(R u44 Z2225 44),(R u125 (R u121 Z3136 121) 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3470,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z962,Z4020,Z962,Z962⟩,(R u1 Z1653 1),(R Z2563 u58 58)⟩,⟨⟨(R u1 Z386 1),Z3696,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u7 Z1126 7),Z4089,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1849 u108 108),Z2687⟩,⟨⟨Z596,Z3875,Z596,Z596⟩,⟨(R Z1345 u59 59),Z4165,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u71 Z2004 71),Z2814⟩,⟨⟨(R u1 Z800 1),Z3951,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1488,Z2283,Z3211⟩⟩,⟨⟨⟨Z190,Z3522,Z190,Z190⟩,⟨Z990,(R Z4037 u106 106),Z990,Z990⟩,Z1722,(R Z2615 u59 59)⟩,⟨⟨Z450,Z3752,Z450,Z450⟩,⟨Z1163,Z4107,Z1163,Z1163⟩,Z1884,Z2713⟩,⟨⟨(R u6 Z642 6),Z3900,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1384,(R u57 Z2070 57),Z2850⟩,⟨⟨Z866,Z3970,Z866,Z866⟩,Z1525,(R u112 Z2357 112),(R u128 (R u112 Z3306 112) 128)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3575,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1045,Z4054,Z1045,Z1045⟩,Z1773,Z2649⟩,⟨⟨Z504,Z3792,Z504,Z504⟩,⟨(R u57 Z1225 57),Z4125,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u6 Z1924 6),Z2761⟩,⟨⟨(R u7 Z694 7),Z3916,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1411,(R Z2142 u58 58),(R Z2885 u64 64)⟩,⟨⟨Z898,Z3986,Z898,Z898⟩,(R Z1558 u32 32),(R u112 Z2410 112),Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3413,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z939,Z4008,Z939,Z939⟩,(R u128 Z1620 128),(R u57 Z2499 57)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3645,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1095 70),Z4076,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1812,Z2675⟩,⟨⟨Z561,Z3841,Z561,Z561⟩,⟨(R (R Z1317 u89 89) u122 122),Z4153,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u7 Z1976 7),Z2797⟩,⟨⟨(R u112 Z769 112),Z3938,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1434,(R u44 Z2233 44),(R u125 (R u121 Z3143 121) 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3495,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z972,Z4025,Z972,Z972⟩,(R u65 Z1673 65),Z2580⟩,⟨⟨(R u65 Z405 65),Z3716,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1132,(R Z4093 u32 32),Z1132,Z1132⟩,Z1854,Z2692⟩,⟨⟨(R Z604 u5 5),Z3879,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1354,Z2023,Z2820⟩,⟨⟨(R u1 Z811 1),Z3955,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1500,(R Z2301 u61 61),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3546,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1001,Z4042,Z1001,Z1001⟩,Z1742,(R Z2620 u59 59)⟩,⟨⟨(R Z472 u106 106),Z3763,(R Z472 u106 106),(R Z472 u106 106)⟩,⟨(R Z1187 u32 32),Z4111,(R Z1187 u32 32),(R Z1187 u32 32)⟩,Z1895,(R Z2724 u61 61)⟩,⟨⟨(R u6 Z653 6),Z3904,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1391,(R u57 Z2078 57),Z2857⟩,⟨⟨Z876,Z3974,Z876,Z876⟩,Z1531,(R u112 Z2371 112),(R u128 Z3312 128)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3591,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1054 u69 69),Z4059,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1778,Z2654⟩,⟨⟨Z512,Z3805,Z512,Z512⟩,⟨(R u57 Z1232 57),Z4129,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u70 Z1940 70),Z2766⟩,⟨⟨(R u7 Z701 7),Z3920,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1415,(R u44 Z2175 44),(R u128 Z2902 128)⟩,⟨⟨Z905,(R Z3990 u32 32),Z905,Z905⟩,Z1564,(R u112 Z2414 112),Z3353⟩⟩⟩,⟨⟨⟨⟨Z35,Z3427,Z35,Z35⟩,⟨Z948,Z4012,Z948,Z948⟩,(R u128 Z1629 128),(R u57 Z2506 57)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3663,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1105,Z4080,Z1105,Z1105⟩,Z1828,Z2679⟩,⟨⟨(R Z577 u108 108),Z3860,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨(R Z1321 u122 122),Z4157,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u71 Z1988 71),Z2803⟩,⟨⟨Z777,Z3943,Z777,Z777⟩,(R Z1451 u61 61),(R u44 Z2243 44),(R u125 (R u121 Z3150 121) 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3505,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z976,Z4029,Z976,Z976⟩,Z1699,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z427,Z3729,Z427,Z427⟩,⟨(R u71 Z1146 71),(R Z4098 u32 32),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1866,Z2696⟩,⟨⟨Z618,Z3883,Z618,Z618⟩,(R (R Z1372 u89 89) u123 123),(R u112 Z2042 112),Z2829⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3960,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1509,(R Z2324 u105 105),(R u128 Z3247 128)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3555,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1013,Z4046,Z1013,Z1013⟩,Z1746,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z480,Z3776,Z480,Z480⟩,⟨Z1200,(R Z4116 u106 106),Z1200,Z1200⟩,Z1905,(R Z2749 u113 113)⟩,⟨⟨(R u70 Z667 70),Z3908,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1403,(R u44 Z2118 44),Z2863⟩,⟨⟨Z884,Z3978,Z884,Z884⟩,Z1546,Z2394,Z3320⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3602,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1060 6),Z4063,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1786,Z2658⟩,⟨⟨Z521,Z3824,Z521,Z521⟩,⟨Z1269,Z4134,Z1269,Z1269⟩,(R u70 Z1949 70),Z2771⟩,⟨⟨Z709,Z3926,Z709,Z709⟩,Z1419,Z2185,(R u57 Z2927 57)⟩,⟨⟨Z916,(R Z3994 u106 106),Z916,Z916⟩,Z1569,Z2425,Z3376⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2475526 ok2475526)
