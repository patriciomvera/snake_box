import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2223612 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3252619) (lf 286739) (lf 286739)) (lf 6789194545579406164104) (lf 12175256455500821782594) (lf 1957999)) (node (node (lf 1302673) (lf 14362001415) (lf 1302673) (lf 1302673)) (lf 132504104607919) (lf 5839151123) (lf 8389615723)) (node (node (lf 14429708439) (lf 109963242962996) (lf 14429708439) (lf 14429708439)) (lf 9150449853405299277976) (lf 122610245066907) (lf 3277077)) (node (lf 864779649745649808) (lf 14161600707) (lf 130307497435301) (lf 3227975))) (node (node (node (lf 172037) (lf 3383707) (lf 172037) (lf 172037)) (lf 4094009381) (lf 893005) (lf 1657386792662171728)) (node (node (lf 1319057) (lf 11274616849) (lf 1319057) (lf 1319057)) (lf 11363464596172608782356) (lf 5704933397) (lf 17181819102)) (node (node (lf 101715094446217) (lf 136352327729216) (lf 101715094446217) (lf 101715094446217)) (lf 11658900734476825231388) (lf 1024077) (lf 3227941)) (node (lf 1351717) (lf 117111478853827) (lf 136904835899593) (lf 3162451))) (node (node (node (lf 40134926082057) (lf 13422862408) (lf 40134926082057) (lf 40134926082057)) (lf 3288719403) (lf 7449731143) (lf 9445818463007429755056)) (node (node (lf 29138736029715) (lf 868369) (lf 29138736029715) (lf 29138736029715)) (lf 1360022) (lf 12618104422856248672278) (lf 3195139)) (node (node (lf 1286173) (lf 138552693194836) (lf 1286173) (lf 1286173)) (lf 139100905971869) (lf 778321) (lf 3178801)) (node (lf 125906229469349) (lf 5839052867) (lf 109412288176133265261412394) (lf 3490145))) (node (node (node (lf 1417361) (lf 16912523388) (lf 1417361) (lf 1417361)) (lf 1450033) (lf 7583965261) (lf 974935)) (node (node (lf 117110136316053) (lf 10201415704) (lf 117110136316053) (lf 117110136316053)) (lf 12953526441) (lf 119311441764505) (lf 3178765)) (node (node (lf 6375858207) (lf 16107044970) (lf 6375858207) (lf 6375858207)) (lf 1153027620096901280) (lf 125359560868002) (lf 3375425)) (node (lf 26940786663461) (lf 1477220814650114056) (lf 68727060930605) (lf 3441003)))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 1204357) (lf 1204357)) (lf 8560118009301034107016) (lf 120410416439491) (lf 7584211023)) (node (node (lf 1433735) (lf 15301640199) (lf 1433735) (lf 1433735)) (lf 8855301943827497320592) (lf 14430150867) (lf 2072701)) (node (node (lf 10330320810210796666888) (lf 125356405981236) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12617859226) (lf 122060489244826) (lf 3277079)) (node (lf 2885984291) (lf 8338874188302428700867) (lf 1062975421309026468) (lf 3408201))) (node (node (node (lf 1220741) (lf 1187845) (lf 1220741) (lf 1220741)) (lf 11879686315) (lf 14027432133) (lf 132507192107241)) (node (node (lf 1543675923) (lf 12885426193) (lf 1543675923) (lf 1543675923)) (lf 103916265447589) (lf 119311307530389) (lf 17249050865)) (node (node (lf 7969714099905612644488) (lf 119860189937736) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 16980123837) (lf 6376087631) (lf 3227943)) (node (lf 29140078370853) (lf 117111747322053) (lf 136905372803241) (lf 3490133))) (node (node (node (lf 110512261243017) (lf 14362386518) (lf 110512261243017) (lf 110512261243017)) (lf 3154468903) (lf 14966989007) (lf 974899)) (node (node (lf 29139004497941) (lf 16643981329) (lf 29139004497941) (lf 29139004497941)) (lf 66524816023605) (lf 122610110882003) (lf 3326211)) (node (node (lf 499741) (lf 131955757547606) (lf 499741) (lf 499741)) (lf 35738356260913) (lf 193520355377184) (lf 3391797)) (node (lf 8412526040113757855876) (lf 118210990497987) (lf 62129722712165) (lf 3424613))) (node (node (node (lf 1679493) (lf 10200743943) (lf 1679493) (lf 1679493)) (lf 35737416605737) (lf 132505178595529) (lf 206716307161144)) (node (node (lf 7822230220957683957892) (lf 98967321215016) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 16711622825) (lf 136903762026697) (lf 3293453)) (node (node (lf 14966595743) (lf 138554572243056) (lf 14966595743) (lf 14966595743)) (lf 1597507) (lf 1603340847750594596) (lf 3506497)) (node (lf 26940786647049) (lf 119310502125765) (lf 139104396091621) (lf 3162479)))) (node (node (node (node (lf 1335431) (lf 3162491) (lf 1335431) (lf 1335431)) (lf 11745468587) (lf 1679437) (lf 13503521126143666798638)) (node (node (lf 1695919) (lf 16107044871) (lf 1695919) (lf 1695919)) (lf 1378130076700524562) (lf 14698602707) (lf 17181941996)) (node (node (lf 10330428900450345582600) (lf 138550545711156) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 35738221977629) (lf 745557) (lf 3490073)) (node (lf 87650737709102135901454371) (lf 55531042021443) (lf 1612353545167454246) (lf 3539273))) (node (node (node (lf 188423) (lf 10201636888) (lf 188423) (lf 188423)) (lf 11879686309) (lf 1695823) (lf 141303419363537)) (node (node (lf 10134659219) (lf 14227767313) (lf 10134659219) (lf 10134659219)) (lf 103366442524820) (lf 972894631594852500) (lf 17248952513)) (node (node (lf 1269787) (lf 136352864600136) (lf 1269787) (lf 1269787)) (lf 16980091053) (lf 52232909938767) (lf 3506473)) (node (lf 88253503491431971867082756) (lf 7822338331541218279556) (lf 1117024664621449384) (lf 3473751))) (node (node (node (lf 237585) (lf 15301910628) (lf 237585) (lf 237585)) (lf 7449600047) (lf 16040714443) (lf 811091)) (node (node (lf 83418980732527781374738436) (lf 92369177608216) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 35737953443865) (lf 122609976631447) (lf 3482023)) (node (node (lf 10805813397) (lf 14630600794) (lf 10805813397) (lf 10805813397)) (lf 11806208975238779568176) (lf 6778806339) (lf 3522869)) (node (lf 3154436131) (lf 963883583378350214) (lf 68726792478821) (lf 3359079))) (node (node (node (lf 918828892453732484) (lf 12080021511) (lf 918828892453732484) (lf 918828892453732484)) (lf 91880723694654925561987088) (lf 1080978823360086160) (lf 141303956185273)) (node (node (lf 47830836371475) (lf 117659019165736) (lf 47830836371475) (lf 47830836371475)) (lf 136902151184565) (lf 1117012018962530504) (lf 3244303)) (node (lf 2214846489) (lf 6644342851) (lf 130307766132963) (lf 3178821)) (node (lf 10920724719606218129416) (lf 128107668906181) (lf 139104396091565) (lf 3441009)))) (node (node (node (node (lf 1597603) (lf 3391869) (lf 1597603) (lf 1597603)) (lf 3288703019) (lf 5436448837) (lf 1974385)) (node (node (lf 270353) (lf 16912449543) (lf 270353) (lf 270353)) (lf 33538661834773) (lf 14698569875) (lf 17248936159)) (node (node (lf 119307817394327) (lf 119859653066816) (lf 119307817394327) (lf 119307817394327)) (lf 68723570810925) (lf 8389353557) (lf 3490079)) (node (lf 11476983971) (lf 55531042086981) (lf 13208400242011785445414) (lf 3342667))) (node (node (node (lf 1237127) (lf 12080685108) (lf 1237127) (lf 1237127)) (lf 15906218149) (lf 5302214727) (lf 9445818464107210014928)) (node (node (lf 14161207443) (lf 14630469649) (lf 14161207443) (lf 14161207443)) (lf 1507494) (lf 118761551593620) (lf 141303956250817)) (node (node (lf 10671579283) (lf 125358553464916) (lf 10671579283) (lf 10671579283)) (lf 139101174472885) (lf 14967070879) (lf 3244331)) (node (lf 125905692565667) (lf 1630279) (lf 61030211084363) (lf 3375457))) (node (node (node (lf 368669) (lf 16107217008) (lf 368669) (lf 368669)) (lf 11745452199) (lf 8781650092566125297862) (lf 1859795)) (node (node (lf 117108525670547) (lf 116558433779736) (lf 117108525670547) (lf 117108525670547)) (lf 12953526453) (lf 972895731106496662) (lf 3178761)) (node (node (lf 4228128799) (lf 15301689444) (lf 4228128799) (lf 4228128799)) (lf 11806208974138999439392) (lf 811043) (lf 3162431)) (node (lf 11745435815) (lf 40136939708425) (lf 68726792478765) (lf 3506535))) (node (node (node (lf 385031) (lf 13422362631) (lf 385031) (lf 385031)) (lf 106114751783085) (lf 5704933443) (lf 140754200363192)) (node (node (lf 10671562903) (lf 131952670539816) (lf 10671562903) (lf 10671562903)) (lf 106115288604825) (lf 1117012018828214424) (lf 3522835)) (node (lf 4362346521) (lf 13624713411) (lf 130307497681061) (lf 3293509)) (node (lf 128104984289447) (lf 8560262138234951729288) (lf 1135039063399366828) (lf 3539313))))) (node (node (node (node (node (lf 548883) (lf 3375481) (lf 548883) (lf 548883)) (lf 8560081976655523119240) (lf 12175328519692063703115) (lf 7584211051)) (node (node (lf 1433745) (lf 14362402902) (lf 1433745) (lf 1433745)) (lf 106114751766697) (lf 6107586627) (lf 8389615707)) (node (node (lf 7895918115861830975622) (lf 116560312827956) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12684976283) (lf 122610245001371) (lf 3162391)) (node (lf 864779649745617040) (lf 15235342531) (lf 1062977070778040516) (lf 3260743))) (node (node (node (lf 303109) (lf 1089543) (lf 303109) (lf 303109)) (lf 7315234853) (lf 14027432139) (lf 1657386792662171696)) (node (node (lf 1450129) (lf 11275477032) (lf 1450129) (lf 1450129)) (lf 11363446580124630417428) (lf 5704818709) (lf 17181819102)) (node (node (lf 119307280490633) (lf 138551351017536) (lf 119307280490633) (lf 119307280490633)) (lf 12953559221) (lf 1024029) (lf 3326245)) (node (lf 29139809902627) (lf 125907571876035) (lf 136904835899561) (lf 3391829))) (node (node (node (lf 79790579942186610048679940) (lf 14227767301) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 3288719399) (lf 7449862223) (lf 1007735)) (node (node (lf 46730922074131) (lf 1187946) (lf 46730922074131) (lf 46730922074131)) (lf 1515577) (lf 12618104419007622332438) (lf 3219847)) (node (node (lf 4093911069) (lf 119861129461846) (lf 4093911069) (lf 4093911069)) (lf 9298023808193998979228) (lf 778273) (lf 3211569)) (node (lf 125906229502117) (lf 5839118407) (lf 109412288167125515646877738) (lf 3514795))) (node (node (node (lf 1679505) (lf 139271) (lf 1679505) (lf 1679505)) (lf 35737416622121) (lf 7583965257) (lf 2039929)) (node (node (lf 117110136348821) (lf 131951596797976) (lf 117110136348821) (lf 117110136348821)) (lf 12953526425) (lf 136903762043081) (lf 3195149)) (node (node (lf 86441664369572614550798358) (lf 16643981418) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1153027620096835744) (lf 1876069) (lf 3408193)) (node (lf 31338833174565) (lf 1477224663142154248) (lf 68726792429645) (lf 3457387)))) (node (node (node (node (lf 1335429) (lf 3473785) (lf 1335429) (lf 1335429)) (lf 1400875) (lf 113263389532354) (lf 7584210991)) (node (node (lf 1695879) (lf 15301927012) (lf 1695879) (lf 1695879)) (lf 8855301943827363070096) (lf 14698586323) (lf 8389500989)) (node (node (lf 10330428900450345598996) (lf 12080463924) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 1392794) (lf 122060489179290) (lf 3408153)) (node (lf 3422855203) (lf 1613893) (lf 1062977070777794724) (lf 3424585))) (node (node (node (lf 1351813) (lf 1089553) (lf 1351813) (lf 1351813)) (lf 11611234469) (lf 15906513101) (lf 141303419363565)) (node (node (lf 5570207763) (lf 12886089792) (lf 5570207763) (lf 5570207763)) (lf 103916265447573) (lf 117112149942421) (lf 17249050817)) (node (node (lf 7969822186296669536392) (lf 125357748158536) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12685058221) (lf 6376087583) (lf 3408169)) (node (lf 55528357437477) (lf 125907840344261) (lf 132506789159081) (lf 3359063))) (node (node (node (lf 6198790635083801870468) (lf 14630469637) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 4228243499) (lf 16040730831) (lf 1007715)) (node (node (lf 46731190542357) (lf 16644186232) (lf 46731190542357) (lf 46731190542357)) (lf 31339638497305) (lf 119311441748119) (lf 3350935)) (node (node (lf 10805813403) (lf 136353804124246) (lf 10805813403) (lf 10805813403)) (lf 35738222010417) (lf 1859683) (lf 3424565)) (node (lf 1368103) (lf 118211393167559) (lf 68727060930667) (lf 3457381))) (node (node (node (lf 1417373) (lf 10201653272) (lf 1417373) (lf 1417373)) (lf 62125695672361) (lf 132505178579145) (lf 206716307161144)) (node (node (lf 1237015) (lf 105564391079976) (lf 1237015) (lf 1237015)) (lf 16711622809) (lf 119311307448473) (lf 3326221)) (node (node (lf 10671579287) (lf 138555109113976) (lf 10671579287) (lf 10671579287)) (lf 4765294659) (lf 1603336999258325028) (lf 3522881)) (node (lf 10920724719606218145828) (lf 128106595147973) (lf 132507057823949) (lf 3285391)))) (node (node (node (node (lf 1597575) (lf 3187075) (lf 1597575) (lf 1597575)) (lf 11611234467) (lf 5167996997) (lf 16175194319)) (node (node (lf 927837191354318982) (lf 16107233392) (lf 927837191354318982) (lf 927837191354318982)) (lf 1482805) (lf 14430134467) (lf 140754468831420)) (node (node (lf 88520954929301) (lf 109964048269376) (lf 88520954929301) (lf 88520954929301)) (lf 68723839311925) (lf 745549) (lf 3522841)) (node (lf 11208532131) (lf 46734412161093) (lf 1612349146315407398) (lf 3162443))) (node (node (node (lf 319495) (lf 11274616837) (lf 319495) (lf 319495)) (lf 12685025453) (lf 5436465227) (lf 141303419347177)) (node (node (lf 10403094675) (lf 14228267092) (lf 10403094675) (lf 10403094675)) (lf 101167217803412) (lf 118761551708308) (lf 141304224751857)) (node (node (lf 1270064574955225115) (lf 138551887888456) (lf 1270064574955225115) (lf 1270064574955225115)) (lf 16980091037) (lf 52232909938719) (lf 3522857)) (node (lf 88255274378863047984037892) (lf 8412634141899923931268) (lf 1080992018976014504) (lf 3490135))) (node (node (node (lf 368657) (lf 868357) (lf 368657) (lf 368657)) (lf 11879702699) (lf 14966972615) (lf 811059)) (node (node (lf 83418980840616371454885892) (lf 98966247473176) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 66524816023593) (lf 122609976533143) (lf 3514795)) (node (node (lf 12684894365) (lf 131956025983066) (lf 12684894365) (lf 12684894365)) (lf 11806208975238779568160) (lf 6778806307) (lf 3178813)) (node (lf 10846892702916925472774) (lf 963883583311200390) (lf 59930565189709) (lf 3408231))) (node (node (node (lf 253969) (lf 12080701492) (lf 253969) (lf 253969)) (lf 91882494582086001678942224) (lf 1728595) (lf 141303956054201)) (node (node (lf 10256524826167014998022) (lf 119858042454056) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 101716973658265) (lf 977398781112287384) (lf 3260687)) (node (lf 4362346527) (lf 5033746499) (lf 128108474425541) (lf 3195205)) (node (lf 97318121824421) (lf 8560262142083443769540) (lf 139104127590605) (lf 3457393)))) (node (node (node (node (lf 873787397950718084) (lf 3416479) (lf 873787397950718084) (lf 873787397950718084)) (lf 3288703013) (lf 663629) (lf 62129856946257)) (node (node (lf 401425) (lf 16912539772) (lf 401425) (lf 401425)) (lf 29140480991253) (lf 8043744303020015894674) (lf 17181819102)) (node (node (lf 101715094462601) (lf 125357211287616) (lf 101715094462601) (lf 101715094462601)) (lf 68723570810909) (lf 696397) (lf 3359011)) (node (lf 15235080355) (lf 97926090784102505085681668) (lf 136905372803301) (lf 3178833))) (node (node (node (lf 1368199) (lf 12885426181) (lf 1368199) (lf 1368199)) (lf 15906349229) (lf 6375989323) (lf 8892402629997261095088)) (node (node (lf 14161240211) (lf 14630920282) (lf 14161240211) (lf 14161240211)) (lf 1507478) (lf 1761367) (lf 1157563659344281792)) (node (node (lf 14698143899) (lf 14227947604) (lf 14698143899) (lf 14698143899)) (lf 139101174472877) (lf 14967038159) (lf 3309867)) (node (lf 125906229436579) (lf 4899528771) (lf 109412288176133265261609034) (lf 3408225))) (node (node (node (lf 630829) (lf 16643981317) (lf 630829) (lf 630829)) (lf 16040452267) (lf 1712209) (lf 1851602)) (node (node (lf 117110136283283) (lf 117657945423896) (lf 117110136283283) (lf 117110136283283)) (lf 12416622761) (lf 999917328870719638) (lf 3211529)) (node (node (lf 6375612447) (lf 131956697071716) (lf 6375612447) (lf 6375612447)) (lf 141300197728441) (lf 7181459523) (lf 3309887)) (node (lf 11745419427) (lf 44535120453641) (lf 68727060930661) (lf 3539303))) (node (node (node (lf 647175) (lf 13422878792) (lf 647175) (lf 647175)) (lf 132503030849709) (lf 5704933395) (lf 140754200232120)) (node (node (lf 118208171548823) (lf 136350717116456) (lf 118208171548823) (lf 118208171548823)) (lf 136902151184553) (lf 1794139) (lf 3178773)) (node (lf 106113677910169) (lf 14161584323) (lf 125909316706469) (lf 3342661)) (node (lf 128105521160359) (lf 8560262142083443769480) (lf 1080994217999302828) (lf 3359091))))) (node (node (node (node (node (lf 548899) (lf 3408249) (lf 548899) (lf 548899)) (lf 8560118005452542083208) (lf 120410416455883) (lf 62129856929871)) (node (node (lf 1695889) (lf 14630469639) (lf 1695889) (lf 1695889)) (lf 132504104607913) (lf 6107586579) (lf 8255266907)) (node (node (lf 1253401) (lf 117659824472116) (lf 1253401) (lf 1253401)) (lf 1540266) (lf 120410684874907) (lf 3211543)) (node (lf 1335331) (lf 14161633475) (lf 1062977070778040484) (lf 3342663))) (node (node (node (lf 565253) (lf 1106053) (lf 565253) (lf 565253)) (lf 7315365933) (lf 13758980293) (lf 1657386792661942320)) (node (node (lf 1712273) (lf 12080021521) (lf 1712273) (lf 1712273)) (lf 11363464594523139899412) (lf 1531270608053633044) (lf 1949918)) (node (node (lf 119309428007061) (lf 116561655005256) (lf 119309428007061) (lf 119309428007061)) (lf 12953559213) (lf 1826911) (lf 3162407)) (node (lf 55528088969251) (lf 117111747289283) (lf 128108474212521) (lf 3424597))) (node (node (node (lf 79791760533807327459983364) (lf 14228168788) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 4228259887) (lf 14027448523) (lf 974947)) (node (node (lf 46731190509587) (lf 16107044881) (lf 46731190509587) (lf 46731190509587)) (lf 35737953542185) (lf 12618104422856248573974) (lf 3227907)) (node (node (lf 4093878293) (lf 125358687682646) (lf 4093878293) (lf 4093878293)) (lf 174826577051678) (lf 6376005665) (lf 3309873)) (node (lf 6641602578041397330052) (lf 98530627489893313900199942) (lf 109412288176132714901618730) (lf 3375461))) (node (node (node (lf 1286277) (lf 1187847) (lf 1286277) (lf 1286277)) (lf 62125695688745) (lf 101553901283135817486237712) (lf 25233924214)) (node (node (lf 6641530511650192507012) (lf 136349643374616) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 16711688377) (lf 119311441666201) (lf 3244301)) (node (node (lf 10805829787) (lf 16912449642) (lf 10805829787) (lf 10805829787)) (lf 1153027619828400288) (lf 55531981545509) (lf 3440961)) (node (lf 22542605918217) (lf 1477224663142137864) (lf 68726792429613) (lf 3506539)))) (node (node (node (node (lf 1597573) (lf 3506553) (lf 1597573) (lf 1597573)) (lf 25841543503907) (lf 119860593524939) (lf 7449960527)) (node (node (lf 1433759) (lf 868359) (lf 1433759) (lf 1433759)) (lf 3557187619) (lf 14295916739) (lf 1711436586065690684)) (node (node (lf 10330428896601853558792) (lf 131953475846196) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 1548349) (lf 120410617757850) (lf 3424537)) (node (lf 2886000675) (lf 46734143692867) (lf 7449665575) (lf 3457353))) (node (node (node (lf 1613957) (lf 1187973) (lf 1613957) (lf 1613957)) (lf 12684992683) (lf 15906480325) (lf 141303419363561)) (node (node (lf 3422740499) (lf 13422362641) (lf 3422740499) (lf 3422740499)) (lf 846777897163456660) (lf 119311307415701) (lf 17249018097)) (node (node (lf 7969822190145161576584) (lf 13422641224) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12685058205) (lf 6376054863) (lf 3424553)) (node (lf 55528894308389) (lf 125908377215173) (lf 136904835670185) (lf 3408215))) (node (node (node (lf 7379382255801213173892) (lf 14630821978) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 4228243495) (lf 13893198023) (lf 1007699)) (node (node (lf 46732801155093) (lf 16912449553) (lf 46732801155093) (lf 46732801155093)) (lf 66524279119913) (lf 122610110881991) (lf 3416479)) (node (node (lf 10537361557) (lf 138552827412566) (lf 10537361557) (lf 10537361557)) (lf 35738221944865) (lf 827491) (lf 3473717)) (node (lf 2751782947) (lf 7896134315035445444742) (lf 62129722712141) (lf 3506533))) (node (node (node (lf 1679517) (lf 11274616839) (lf 1679517) (lf 1679517)) (lf 62126769446957) (lf 941365585509941392) (lf 25233924152)) (node (node (lf 47830433718291) (lf 109962437656616) (lf 47830433718291) (lf 47830433718291)) (lf 106115288703145) (lf 136903762026649) (lf 3162383)) (node (lf 14966579355) (lf 5033730115) (lf 13134568224772871192612) (lf 3547567)) (node (lf 10920724715757726105608) (lf 119311039013061) (lf 132507057823917) (lf 3375473)))) (node (node (node (node (lf 1335443) (lf 3219847) (lf 1335443) (lf 1335443)) (lf 11745452195) (lf 630859) (lf 16175194287)) (node (node (lf 1187857) (lf 16643981319) (lf 1187857) (lf 1187857)) (lf 31339638579237) (lf 14430134419) (lf 17181941948)) (node (node (lf 101715094462613) (lf 116561118134336) (lf 101715094462613) (lf 101715094462613)) (lf 68723839311917) (lf 1024091) (lf 3162395)) (node (lf 11476967587) (lf 55530505183301) (lf 1612353544361918502) (lf 3195211))) (node (node (node (lf 581639) (lf 11275378728) (lf 581639) (lf 581639)) (lf 15906250925) (lf 5436465223) (lf 141303419314385)) (node (node (lf 14161191059) (lf 14362001425) (lf 14161191059) (lf 14161191059)) (lf 103366241058964) (lf 972894631594852500) (lf 141304224751809)) (node (node (lf 10671595675) (lf 117661971955796) (lf 10671595675) (lf 10671595675)) (lf 106115557138605) (lf 14967070935) (lf 3162411)) (node (lf 99517145063587) (lf 8412670170696942895236) (lf 1117020815994978472) (lf 3539287))) (node (node (node (lf 630801) (lf 1089642) (lf 630801) (lf 630801)) (lf 11879702695) (lf 16040714439) (lf 679987)) (node (node (lf 99516071190675) (lf 105563317338136) (lf 99516071190675) (lf 99516071190675)) (lf 66524816023577) (lf 999917878962176198) (lf 3547567)) (node (node (lf 12684861589) (lf 136354072559706) (lf 12684861589) (lf 12684861589)) (lf 11806208975238779502624) (lf 876643) (lf 3277117)) (node (lf 96218610196643) (lf 1646665) (lf 59930565189677) (lf 3424615))) (node (node (node (lf 385041) (lf 12885426183) (lf 385041) (lf 385041)) (lf 91882494649641645491191824) (lf 5839167571) (lf 136904835801273)) (node (node (lf 10256777031044682629126) (lf 125355600674856) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 136901614280873) (lf 1117012018962530456) (lf 3293455)) (node (lf 35736342732825) (lf 97322144410151951708749891) (lf 128108474425509) (lf 3227973)) (node (lf 101716168335525) (lf 7969930299079227113608) (lf 139104127590573) (lf 3482023)))) (node (node (node (node (lf 1089541) (lf 3441021) (lf 1089541) (lf 1089541)) (lf 4094042157) (lf 630853) (lf 62129856946225)) (node (node (lf 663569) (lf 10200743953) (lf 663569) (lf 663569)) (lf 33538661720085) (lf 1744981) (lf 2097390)) (node (node (lf 119309428007063) (lf 12885770304) (lf 119309428007063) (lf 119309428007063)) (lf 11658630518499183001628) (lf 1024085) (lf 3178789)) (node (lf 15235113123) (lf 97926681079912863791333380) (lf 132506789388489) (lf 3211601))) (node (node (node (lf 1630343) (lf 12885991488) (lf 1630343) (lf 1630343)) (lf 8707709976289488486564) (lf 7449731147) (lf 9445818464107209818288)) (node (node (lf 945840594210685075) (lf 15301640209) (lf 945840594210685075) (lf 945840594210685075)) (lf 12349390998) (lf 52232641372183) (lf 3162371)) (node (node (lf 14698111123) (lf 131955623329876) (lf 14698111123) (lf 14698111123)) (lf 139101174472861) (lf 14967038111) (lf 3326251)) (node (lf 99517413531813) (lf 5302198343) (lf 109412288176133265261609002) (lf 3440993))) (node (node (node (lf 9887797121271134814212) (lf 16644087928) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 16040452263) (lf 5436465225) (lf 991351)) (node (node (lf 99516339658901) (lf 119856968712216) (lf 99516339658901) (lf 99516339658901)) (lf 12416622745) (lf 119311441764553) (lf 3227913)) (node (node (lf 4228112407) (lf 136354743648356) (lf 4228112407) (lf 4228112407)) (lf 869298094524989600) (lf 15369789635) (lf 3326271)) (node (lf 783718705347707014) (lf 44535120437257) (lf 62129722662989) (lf 3359083))) (node (node (node (lf 647199) (lf 14227767303) (lf 647199) (lf 647199)) (lf 106114751783081) (lf 6107619411) (lf 136904768684216)) (node (node (lf 14429659287) (lf 138549740404776) (lf 14429659287) (lf 14429659287)) (lf 136902151184537) (lf 6376087627) (lf 3195157)) (node (lf 106113677893785) (lf 15235326147) (lf 130307766132933) (lf 3162439)) (node (lf 128104984289445) (lf 8560262142083443753096) (lf 1135039063399170220) (lf 3391859))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3424633) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8560118009301034123400) (lf 120410282221763) (lf 62129856929839)) (node (node (lf 1302663) (lf 14630838362) (lf 1302663) (lf 1302663)) (lf 7084346957107568115856) (lf 102157552558725185994768402) (lf 1702428837122228314)) (node (node (lf 18143619768329) (lf 119858847760436) (lf 18143619768329) (lf 18143619768329)) (lf 1540250) (lf 122060489244874) (lf 3227927)) (node (lf 2617548835) (lf 15235375299) (lf 1044961022799544484) (lf 3375433))) (node (node (node (lf 1122437) (lf 139269) (lf 1122437) (lf 1122437)) (lf 90673421238059478307651620) (lf 15906480331) (lf 1657386792527724592)) (node (node (lf 1204243) (lf 12080783412) (lf 1204243) (lf 1204243)) (lf 11363464596172608667668) (lf 119311307530437) (lf 17249050873)) (node (node (lf 6789122479188201341064) (lf 117661166649416) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12953559197) (lf 6376087639) (lf 3211559)) (node (lf 55528894275619) (lf 125908377182403) (lf 136905372803273) (lf 3473749))) (node (node (node (lf 79791760605864921497911300) (lf 14362001413) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 7449485359) (lf 14027448519) (lf 974931)) (node (node (lf 46732801122323) (lf 16107315312) (lf 46732801122323) (lf 46732801122323)) (lf 35737953542169) (lf 103367511432038389123694614) (lf 3285391)) (node (node (lf 237589) (lf 14362165334) (lf 237589) (lf 237589)) (lf 1581121) (lf 663585) (lf 3162419)) (node (lf 8412490009117514285188) (lf 113812943986883) (lf 1941613) (lf 3391845))) (node (node (node (lf 1417349) (lf 1187975) (lf 1417349) (lf 1417349)) (lf 62126769446959) (lf 114912858317001) (lf 206716307161144)) (node (node (lf 7822122132367603810436) (lf 138548666662936) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12416524441) (lf 136903762043033) (lf 3260685)) (node (node (lf 10805829783) (lf 136355548954736) (lf 10805829783) (lf 10805829783)) (lf 9445602263833815416992) (lf 1603340847750594628) (lf 3473729)) (node (lf 26940786663433) (lf 114912455614661) (lf 110016824868412175078228012) (lf 3342701)))) (node (node (node (node (lf 1204359) (lf 3539321) (lf 1204359) (lf 1204359)) (lf 1342097980676988962) (lf 119860593516738) (lf 7449960495)) (node (node (lf 1695903) (lf 1106026) (lf 1695903) (lf 1695903)) (lf 3557187603) (lf 14295916691) (lf 141304224653501)) (node (node (lf 10330428900450345598984) (lf 136351522422836) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 35738221977645) (lf 999919527894007962) (lf 3473689)) (node (lf 3422871587) (lf 55530236715075) (lf 1612353545167454278) (lf 3490121))) (node (node (node (lf 73735) (lf 10200743941) (lf 73735) (lf 73735)) (lf 15906218155) (lf 1062963875027697860) (lf 132507192074449)) (node (node (lf 82814444134824463330082835) (lf 13422960712) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 103366442524836) (lf 118761551708356) (lf 17249018049)) (node (node (lf 7969822190145161560200) (lf 131954818023496) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 16980091061) (lf 6376054815) (lf 3457321)) (node (lf 55528894341157) (lf 125908377247941) (lf 1117024664621449416) (lf 3424599))) (node (node (node (lf 7379454313395251101828) (lf 15301640197) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 7449468967) (lf 14966972619) (lf 1007667)) (node (node (lf 46732801187861) (lf 16912621692) (lf 46732801187861) (lf 46732801187861)) (lf 66524279119897) (lf 122610110881943) (lf 3449251)) (node (node (lf 12684861595) (lf 125358956118106) (lf 12684861595) (lf 12684861595)) (lf 96716463925156082222497824) (lf 7181475939) (lf 3506485)) (node (lf 3154452519) (lf 927851487757353094) (lf 62129722712109) (lf 3539301))) (node (node (node (lf 1679533) (lf 11275395112) (lf 1679533) (lf 1679533)) (lf 62126769446953) (lf 1080978823360118928) (lf 141303956185305)) (node (node (lf 47830836387863) (lf 116559507521576) (lf 47830836387863) (lf 47830836387863)) (lf 106115288703129) (lf 136903761928345) (lf 3211535)) (node (lf 14966579351) (lf 5570601027) (lf 1603340847750348836) (lf 3490115)) (node (lf 10920724719606218145800) (lf 128107132035269) (lf 139104396091597) (lf 3408241)))) (node (node (node (node (lf 1597587) (lf 3375485) (lf 1597587) (lf 1597587)) (lf 95669055742114) (lf 7315497035) (lf 131957436039342)) (node (node (lf 139273) (lf 16644104312) (lf 139273) (lf 139273)) (lf 33538661834789) (lf 14698569923) (lf 16980476092)) (node (node (lf 119307280507029) (lf 117660629778496) (lf 119307280507029) (lf 119307280507029)) (lf 68723839311901) (lf 745501) (lf 3277083)) (node (lf 15235063971) (lf 55531042054213) (lf 1612353545167224870) (lf 3244363))) (node (node (node (lf 1122439) (lf 12080021509) (lf 1122439) (lf 1122439)) (lf 12684992677) (lf 7449747535) (lf 141303419314353)) (node (node (lf 10403111059) (lf 14362484822) (lf 10403111059) (lf 10403111059)) (lf 12416508055) (lf 117112082825364) (lf 141304224686273)) (node (node (lf 14698127515) (lf 119860995244116) (lf 14698127515) (lf 14698127515)) (lf 106115557138589) (lf 14967070927) (lf 3195179)) (node (lf 125905424130211) (lf 8412670172895966150788) (lf 1117024664621220008) (lf 3318163))) (node (node (node (lf 368645) (lf 16107044869) (lf 368645) (lf 368645)) (lf 16040468655) (lf 16040845519) (lf 13651140118577370775602)) (node (node (lf 117108257235091) (lf 109961363914776) (lf 117108257235091) (lf 117108257235091)) (lf 66524279021593) (lf 999917878962176150) (lf 3383707)) (node (node (lf 1302559) (lf 138553095848026) (lf 1302559) (lf 1302559)) (lf 11806208975238511067168) (lf 811075) (lf 3309885)) (node (lf 11342766243) (lf 44535120453701) (lf 68726792478797) (lf 3457383))) (node (node (node (lf 647185) (lf 12886007872) (lf 647185) (lf 647185)) (lf 97318524526761) (lf 6107603027) (lf 140754200363224)) (node (node (lf 10268893331) (lf 11275157544) (lf 10268893331) (lf 10268893331)) (lf 136901614280857) (lf 1117012018962432152) (lf 3326223)) (node (lf 4362346525) (lf 13356277955) (lf 130307497681093) (lf 3260741)) (node (lf 101716705222823) (lf 8560226109437932765320) (lf 1135039063399366860) (lf 3506545)))) (node (node (node (node (lf 73733) (lf 3473789) (lf 73733) (lf 73733)) (lf 7315267629) (lf 7315497029) (lf 62129722499121)) (node (node (lf 1187977) (lf 10201735192) (lf 1187977) (lf 1187977)) (lf 11363464596172608782372) (lf 5704933445) (lf 2097374)) (node (node (lf 119307817394325) (lf 131954281152576) (lf 119307817394325) (lf 119307817394325)) (lf 11658900736126696652828) (lf 696349) (lf 3195173)) (node (lf 1017906985415508131) (lf 112713432342723) (lf 132506789388457) (lf 3342673))) (node (node (node (lf 1122313) (lf 13422362629) (lf 1122313) (lf 1122313)) (lf 1433647) (lf 6375989319) (lf 9445818464106941382832)) (node (node (lf 1220629) (lf 15302008932) (lf 1220629) (lf 1220629)) (lf 12349390998) (lf 12618104422856248672326) (lf 3187075)) (node (node (lf 981871590655615122) (lf 136353669906516) (lf 981871590655615122) (lf 981871590655615122)) (lf 139100905971885) (lf 1004422578034032798) (lf 3391789)) (node (lf 125905692598437) (lf 5839069255) (lf 109411845445267746617638954) (lf 3473761))) (node (node (node (lf 1286289) (lf 16912449541) (lf 1286289) (lf 1286289)) (lf 1071953480082866342) (lf 7583965263) (lf 8121147479)) (node (node (lf 117108525703317) (lf 125354526933016) (lf 117108525703317) (lf 117108525703317)) (lf 16711622837) (lf 136903762043093) (lf 3326217)) (node (node (lf 6375596055) (lf 138553766936676) (lf 6375596055) (lf 6375596055)) (lf 1153027620096901296) (lf 15369789603) (lf 3350935)) (node (lf 1384489) (lf 1477224663142154308) (lf 62129722662957) (lf 3391851))) (node (node (node (lf 9961593105864873607174) (lf 14228185172) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 132503030849705) (lf 5839151171) (lf 1153058409375531192)) (node (node (lf 14429642899) (lf 105565196386356) (lf 14429642899) (lf 14429642899)) (lf 136901614182553) (lf 122610245066955) (lf 3227925)) (node (lf 725166411895472272) (lf 13624729795) (lf 128108474179749) (lf 3211591)) (node (lf 128105521160357) (lf 1663051) (lf 1135037413527748780) (lf 3473779))))))
set_option maxRecDepth 524288 in
private def p2223612 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x230c16d854f0146027c1008209039619bc2d5862d119622bc32e866510061b5c3e88595077e22dc35488cf0a2a22ec551c5350d492a3e0d088c30a9e0294051809f151e171c31e86410c0216a42d588cb0cba2a8c10081cb15571644554c7d10dae200c3324a91814602845484aa391961974457854f058607ec4b788030dae1f442c783bf153a22da550c2db114d2a7616084cf0d3d28660668a18951f1f1c0d088c30a9e028c050856707162a74457839711662a844658aa305862a3c54888a6951f0b0c05180a10566038444f82d5151d2a8e461854f03422a84465865d0146027c4b788030dae1f44551820103962a942c84aa782f21522551c8c30a9e06841c58a9d115e0e5c4598aa1119625bc40686d30e22201c36787bd10061b5c3e88aa3154b180434e4aa38cba163c1dc83bf07ae0f6445b848909c2227c17088ab02f21524087852501d6136a550c0a3013e16a454fc2e904112a7605280a3013e16ac31f820307ee082430081cb07720b0c2c987d10dae200c4b782e911952a6e354864095331b8402e4a97872e159a4c9c6bf13252a561df84be952719044634a9185922a3e1b288aa951b27cc2b4479390261e4a545c379084a0eda15bc193056e0aca19ec48b0a110cee35b8695067617bc348433b867a0cea544c2e1057117d634885f30bea01c419e8694950f0b2c02081108d4718543514a8586720ac2541c0eb140528162708a049503197c3358a6f143929fe0e082b294fb0a141af4a7b8592288253cca29054d29de4d2866494eb149434f4a7383ae0af2538ca2f0cc91e363fa878c94df1e8c4024a6d85d619ea535c2f70cf129a652e859494cf15cc32d4a5d83960af252dc0eb05751ebe40487ae949b20843d54a4585ee19ea521c26f03e129064e387c4947f292c4274a258cbe286e2aa8a01877e163a397c72f10b603ac51282cf143620ec0118021140219241518a3d8e921b34402866c94030aec17082c11066072c5004a1b859e28f40118021003e192450d4a3d859e008400f8a3d14c128960758837149a1cbc42d82d50042007c5228a6085db0bb45124a3d8e221b4c40686688def0c8c15746cb80fe1b2c37b4a1b85461d24366870b14c11cbe0758a430e5d2826231854893fb1f4441087868e5f27f40758a3f141205e4010801f02221c3c368872f0f1a286c41b8a3d14820c3434a885e94830c4c51e4a3f947e05e45204a3f9482285c41b8a3d062629724fec0eb1486211c52d8a3f09be27f2532c6550949298e1948694947f03ac5048a5b108e03ac51f89fd908614444fe884a947f008400f8a3f0da21c3c530c179022128fe24484d90772009400f878d07c228fa52fc377079d2976353885e94b7211c07586a710be296c4e0851d1085296e29a851510952966292854894af0b7c33e4a55827a0c2a529c5eb00e1294619c8694949f203c0f687338daa1cca396c8090e5928fe51f883e93ef27dc4e24a4d940620ea525c025004627a2524c3ad0b0517c62f785f0948f0444522c7110da620343364a4385860aea50fc54d0b29286e012801f13960b7c0e58679143e286c41f4a418d5e20ea51fc0250046007c33d867705d20b942d385a1106620ec42b884f04de15340f8856b146e1caa51ec0230042007c08882a714721c2a51dc2df0cf5287e011801f0b5a287a51cc81b0e9128de40d87c68be317c40384a35901a28ce3e1871094630eb42c3476190421d82517c6cf100d1c564098714945b201c4048764945716b44fa4a29861a0c1a513c329060d2896142836494470cbc1834a218cbe19a250fc1ed1065287601280211431286e1df83e0943311d42524a1785be0aea50ac6d10e5d284e2fa807094230b8415d4a0f900a283640d88189417137c33d4a0990760b9415d4a0785d20aea502c48909b1280e16c82ba9403008c00f81ed0cd627964f2872e93ff0ba415e47518daa1d424fec5350d3d0cee19d807093f70b6c15e47a98da61ea24fcc6b50cf527de25287cb0fea1e9a3d1c81b0f4527d617a867c93e726743a649f1938e200a4f7c80710121fc24f6c53509b527ae1de858e93d315342b549e78f1a27963fa880a8e53200439449e385ca19e24f0c1cb13bf03ac16049dd83960b024edc6ab0d212766172867a93af0eb41fe478f8da61e3a4eac4e90ced274e1e184bf0886163a3c0c8010f0114c6330847d0a6227461e184be939f0b641b349cd8912137426c49a393461d221b3c33906cd272e16f82bc93931aac19c8692938f20843e849c5872e15aa4e1c54d0ad1270624484df09ad0906120820e937f1e4c4098770937b161c2c2842d0bda01c24ddc54f0b9216f24dcc54f0ba216ea4dbc8170fbb20843ee49b58d5a1a6a4d9c427045e01c24d8c215061526be2138690935b084418449ab8abe196a4d4c613134f1aa434d49a58f8e268e40d88048faf1fd43eb497992f2001a4d0c53d0d49267e09e8508933b1b443e5498f800e06bc4c746ef8dde266e02e89998d861b8a4cbc6030b21265635f80c713271af40034991800e263e02e86bd131b204c370498b84260c124c4c6a70d39261e1178304930b1f442c7498386460c1a4c0c5db12ff0c4c346497d8cc2163a4bdc3c708120e224bcc07f0d82205437749778dde01fa4bac0bf017925ce367881c92e30b9c096496f8cba199a4b6c0e10969) (q (ReplayFast.packedGroup 6 0x874302805d0dc21abc35f88ab0dda05e41a5807f0216057c2a44aed91862194414809515da231c23187110c42091c10e86010c0a017437086bf0d361bb4292807f15df05c42a44aed80c601842b185ff1186153c05280a30c7a19843008a0095d729dc2b44ae980ba10043c986e095c7230c2a780a3014215a43e386cd100a19b416182d506ba22aa56fcad70e060314461854f15be232c57186ab11560b54573c66d15cb26942b44ae38e061a5256fc6a70d292b5e38188c30b8e17442e488cf118e2a3635486928e07230c54685d1119e0cbc3814ac58d521a42381c70311960c3405f80c5114e0b3c55dca3d054d2a3638188cb061a02fc06288c30a9e2aec45382cf151a0a9a55dc30d1186153c2b487c70f921b343678805103a2b5c19c88ab155f0b544b74703820a017c4168703116e137c0738015002e02d42b1876a8e070c344618703155e171c2e48ac48ed7158432d46d58daa1daa557c30d0e060414353830d017e0314461854f155e15a43e287cb0dae1b443d587d10e9a2aec56f88ae95c317ec3484adf8cc20efc2ca858f0396180434d8525097e131432a80eb054a272c4534abb8cea020c433805f105a13a42d680e7002a02c40ee82bc955f0314461854f0ad21f2c368874d0cf22a7e18680bf05860aac15388a68e070314461854f119e174456a881d0d9e1f242b440c59186153c0d080c50d9a1c2c3e986c711961c0c55788ab15762a7c45181ad114e0acc15780bf065e233c56e889f05a2296c5614add89da2b6e28e88b295771b1c4658abb158f0b7c4534ac382f2042a55dc1ad156b0ba44514aaf8d8e232c55782fb05e2228c0d688a6955f1c0c36388cb018a1b343e981a11186153c54f88a3035a1bdc4534a9f8146027c1008209039616a44cb88c68e071b1c46581a10146028404f870311562a7c45381ad11460bec104866f06c92a7e178875292e725cc3e447538146028435783648e071b1c46580c50d9a1fbc4618703118e17243a988af0c06201e23186208ea7138c33088b68e23118c31347038d8e232c06286cd0e16068433088b709c6139c457889f02f21c0c2d48675114606b402082d1114e2b0c08847038d8e232c33088b709ce227c0bc84e3115e0314366870b03421b4c45181ad00820b44453811105be2b0a369c0a3013e2a7a363c0c50d9a1af640281078cba1992062c8c3103203144518107035a229c1868ad50e05041e06288a3156a06b4453810705ba227a083c0c5114606b445381a1056a2abc46586bd0cbe03144518ab5058619ac40686d30e2206b445380bf05b222ac0838a6085230e542b34107818a228c0d688a7156a1af44618aaf1196197c161866b101a1b4c38880bf15760b6445580ed100e1b3c3de81a503561ff43e3854f0ac621944148095020e2b1c14886c7119e1a0456d86570dc21d1e23f89928d8f20a404a86890e8e15240a4841b0643017437386c70eaa0c823a3c06300c2149434f86970d5217ea148c8c31052025414887470d7e1b843a98adb02920c8256dc54f0ba20c5c2b3841d00b92aee161810b02f22aea56cc32f114d2b5e46188cf15ab1a045684703865e233a35ec0c5114606b44538ab505ba2ad455780c5114606b40d0870311661af4567c51d119d1af60d087c7018a228c0d681ab034a2abc55a87031166229c461805f105a2b3c15580e7014e2b244328829012a2b541c880070d7a1afc370851f00b92b562a785670b8e1a5a567c0c5114606b445381a115991c0e44f88b71146232c24e84dd115e2b3c403880d0d9e1b4c3b287110e052b4e1c584b695a31744346470380820b0c453886510520b6445581790222043c05f80a9056a0c341a9815d01ea1c0c35f86fb028e034a567c2c30cd92b3619782b495770b644554ab5818a228c0d688a7103206844618abb119e1a042e88ab50d192b2e23c847b13212aee06288a3035a229c0d08aba9593153c2e983990acd2b1e16b81790cda201c40686cf0da61d94388835903d20442557c7c71186153c55785670b8e17442e488cf158b2ae44634ac3817e0aca549c0a50146171c2e48a92955f031445181ad114e06940d581a110ca20a404a805f105a2abc45784e909de22cc1cc83910a3e017437086bf0d7a001c05380e715830b7c1594abf90ca20a404a80c30196264255ec32f0d292aee19782ae95731acc3484aaf818a228c1cb88b3155a06b445381a1155d2ade0bc88aa956b0c341574aaf89da020443382df155d2ace353869095631a444674aaf8566036c0818a16955b138c26f88af072e22ca550c0a50146171c2e886410d6e233a547c54f131b17242b340c982ea03240854985800e1c9c360c8150d811bbe377807e8e9301744c687248dc7088410d8358818b230c2a78a8f118e172430180c4883327f41ef40c58f8e0684051809f0ace1064465865d0cca200c40386d70d9e1f443f885910c46072c0c3821b040203145504419883222bc1cb88b309be22dc361c3bf08c618843f688210cc2261220cc0a3013e16b454f40c583be1d2443288290146027c04a865d0cca200c40386d70d9e1f443f885910b1e188431181cb06d610641eb820105862ab436186c10dc61dcc003805d07360a3c062814905412ab612188650e4e074a547c8190342230c5478aad114e1aa435888cf11561a042e8897e955b) (ReplayFast.packedGroup 6 0xa1e05182868483028c14541838142060a025c0370095013601b804c84330864120417f814205fa081c03902050ec601683b08513028c14441c9805607220c0c0a10301077601d81dc876f00b41db43b3805a0eca0e3c02b038d071601581c4829702840a54b67884a2d9a545c02d15152f0e2d1867c978305e416383528feb01bc1a147e38fea1f8a40cc8190cd12026024812e8e9720243a54bbf900a1f7e40d87de903320644024bbd82da0c1a376c6ed00fd2eee11782169773116c2a446e980ba1edc3744bb78d022ed62e5868c972b145449b4999972a1882360c6c1000d1de63db87788e8709c402e89990e852ece02e839b0dca1dd6400877497630c341824773902a1dca5d7c5c912752eb62d684ef0cfd2eae0cc83049753157c58c4819903620643464ba784560c125d2c5ad09c619fa5d1c59104c2072c100416587722e8a0a5c165029605fa51aca35021d2e6e5cd858e9747116c1fa4ba18b4619e23f6c6210fa31fb43e84b9f8aaa24ea5cec47d126d2e6e32884c297330b840e086f6972f188c5cac68d141a1fba5c9c3ab0b052e46191835c94a701fc37686d88bf317b452945f78bee01bc2fc4b8f81762bd25c6c68113752e2e340893a8efb204c3be49af80da01ac2fd47ab8a0e08ec0a789af00e11d863b087aa97130efc33286d109892e1e12d8216970b190c327866913460a7a5c1c52d0a9210d425f4b8186b60ae25bfc6ad0ced2df623186030b9618825bdc65d0cce27c42ca4b7985660abc0aa80e696ef03e415d47fd8ffa195a5bac1b70b092dc62d48b6f85d219e22b6cb710d5a15b45b78b738c2a1a725b8c53b13512d86014802d09692ab62cd858a953b122426f84b28adb1ab434a830d158a171c59988bf1186153c19788a716c218a433c86770586137c27384e3155a0314459889f115e15b40668a9d0f9e1d441504b618d5a1a7254ec6490ca61804309861516de2ae45998a9d0b8e22fc0e5839716c216425b7cb6f007200ec1604b6f81262db629e869e96d306b45b48af296d7225c04943858a12142c1c2840a8ddb204c3764b6993e60a7a5b3c37908152d964aa84e912512d8e2c78b619482159a5afc02902aa17c24e7c657139e12fa5aec029005a12da3f4c8130fd12d6e09483b901d6130a5a1c66116852d660e5859496af09bc3134b21814a027c1dc83bf16412c361df866116191f26404838b0f92159a4ebc4e913ad1e9640487a496ab20243e44b53865e0ac2386c8090e191e2e404878a96a31aa434f4b4f8aba196a5a6c4910cb52d2e4ee8594969302dc1834b47960a163a5a2c58f0c021a925a1c4bf0b1e2d063eb87b0967f029404f8867010a0fec1fe83a107a52cf63f987669677174446149d78b42029404f89d696731a9c34d47f38fea1fca59bc3bf08c60f7a59ac4890cb52cce2f480a501461acc2cd86409663122426a4b2f8b922cb21b3c0a301420bc41b3449b802a006424d46c7918617243638b2d8a9e15a2378c6f100fd2cae1df84c28f8f0b5416788ab0f8e229a594c26f11452c9e1678668964b2c044558b238d561a7a3e0c7c30f812c861fa88ae963f122c32d4b1d936e16f258dc0611633085c1824b158142027c17b84ed16291ee652687b8962f1a044614817938e205a3f6c8210fd92c56070812e9627028404f80fd16230bac0964b0f8cba232a571c2c305aa2b8c4554b0d91862c2e30185550b1d2c2604280830c2d2bde05f8af6960f17244614b058c06230a581c32f06092c06050809f05860b5444f80fd09c204b257fc0fd14092bf6070889e95f705e444f4af98c521a7257bc38b09692bd6568865a95e706b44e14a4589ce2912578c0cd05451f5640487d495db03f40964ae38d562b8605180a106c92b4600a80170ac1273e3d6881b0ff91f1e05180a1139d1b5e13781ee8da3293440146cd8102017c05d813e816b017c41680b501d1191e461854f018a1b3432385690f8a1b5c3e88563014a028c04f8063105a1984356863f0c02163c1dc83bf115e13a41fb83b706f61f2a323c5c90c8e231a367c26f0c451b3636888cf0d9a22bc2748ada8d9b1b444678adb0cde230c2a780c5119e17442b487c50dae1f443e486cf103a1f1c36687ef0f761a04276889f0a462b442908aec8da319bc06288c30a9e1b442b489f78b8e1a42368c7c50dae2b842d388af0da211cc23a89f695c319bc56fc0610ac62b5e0318ae095271ab434f49f791660d2c2b18063105a12dc1d987cb86fa196a3d3c8ab0ea70b943a946e1958a233a368c3bf0d5a1984461854f0f561f4425f858f0a4a180434d46478ba22a4c35988ce86970314461854f017e0d2c44f8adf1166191c27384ef116e22bc23a839713ed191e46588c3018a0d2c44f8adf116602fc2a786e1116e13944578397138a1f1c3e586cd0da220143d384a50c8e1992370c8cb118603141a5889f0dc2233c32f854f15ad2b7e37088cf0a9e13b427088cb116e197c56bc665100a1b343e385690b8e172456288c68e070c3434b46e18a9e174428e88b309da138446588b70cbe2baa1a5c0bf018a1c0c56b8adf15c60d2c46546bf85ea19e21a5c8c30a9e031446786810ad21f143e387c90dae1b3436787d10e161eec3f7881d15a2052428e8521116613a426f88af116e2bb41a586ad118d0d2e4328829012a118c3888621048e))) (q (q (ReplayFast.packedGroup 6 0x266c64d4c9d8fa2188a64dc43f02c225da64cc0c1051e0a82397c6b90e5d325e02483f8932f15544cb4c958022004c01c4c93805200b425c4c9189b2114c2384c8f813a025c1f288ac991b02c407249a3819a2c9c4d182a099171bd43da40f388ea031c0794b2f835a2cba644c38b017e1292643c99d0dd532163f98620990700bc0198889035a07b2640c09d01361892509c5f3142531fe60f81ad117931f601a8031098531ee2aa86f8932b265454c4c79883a264263bc2cd058a248263ac3bf18e7163c32884be98e3178434640f381e61302637c2d102f20d5a636c559039a1642635c379084a0eca634cc4b096d1b7636e86e498bb31741ef4c6788c2107c3104c6589121374257481389de204a631c5850b1216841d84c61875a12d223fc47f097d317e04e889698bb29343c34c5b88ea12fa588c0fd09ce2c4262cc4e91869315e54e8c4b0679313e627850698ab152c2c84c538932196a628c04107c1313e0b6850c989b106c2a44c4b829a02cc0724bd3806a00bc5e988789893154c2a884211321311e0d182a2988b17943ff4c43914e003c00980110f052e5628e8b9498830b8c5f24c3f80221eca61ec0a909021302397c59b13c5117622e85488043008400f872f021930ee43a887d179a21a261cc3ad0b1530de07e812a986b0eb42574c33874e12ba618c9a30cd130be24884e717dd110622084be985b0e643774c2b81960442614c3b907bd309e1cb83e0984b154c2a886c09847033c0638a990dca264c36e81cd008a07b2610c4e714d9307e04b809b03e13076123824f03d5306e5fe89769833227c52f88b6982f153c4a34c158b4219da609c4e307f93046311862104ca225a607c475098130360b983529817033c1504c098026003c01d4c078b7a105c2e24c0580820f92601c5dd08c21882600c1ad0add1eae34a86910f5614225ffc44f16cd2ff628f851b13352b2e0d181a915952fee23c847b13252fe65f686f917ef12143624bf589be19da5f9c179021d2bde51b8a390ad62bdc1514bf1891213845f7c0fd09ad2fb62ad84830df12fae0e781cd12f12fa627084ae97cf09bc1a84be581fa0aea5f1c26f10212f864b0846312592f7e010802305452f762aa8bdb877e2d0a5ecc5cf15312f5e24683a707112f562768a6c979b13b45e64bd388c60f8a5e8c09d0132152245dc8bb0026003c008875e979f001c3bd4bcd85fa19ea5e5c2eb0cf12f26483852712092f1e23e84c0978b2f1416982c911d12f1647582cd11fd2eb628a8954971314ec29e80129137112422983fa912f118422f86ee87db0fb41f8863a912705b409f488f82d205fa445c3af0b11221e12d825d033d11be224846e91071a0c340895090ff14544a8487b8c0616ea43bc34b117d21ce2a685d10acd21be3d0876f10d7153c2b3482d905a25842e8895a90cf118c02083e290c300ac01482b2909b05bc081404f813e013a416c5cb0bb62562412c48f0cb5208607f82ba903714543af4801832a200240ac4e91027168433e481182f20b441ac4801845607123ffc1ab13851ff632e8b888037216400d47fb90921fea3f5c8450fd51f0e41e87c28f6f21843db47b390ba1eca3d0c8550f411e5642087948f0720e43c1477790621dda3b7c8510edd1db641a876c8ebf21343af4093905a024a3aec82d0eb900de0138036809f009c027404b804e012a026c0270099011604b80448087025c0214047812e011a022c02f0089010e0178042808f00bc0234093904a024a009c013012500460088092801f003c049401b9126006a3fdc88300351fae43f801a8f8721dc00d47b79136006a3d9c89700351e86447801a8f2b21ec00d478390e6006a3bbc86b00351dbe445801a8edb21bc00d475f910e006a3aec86700350226044801a810f021c00d403d807a006a01dc03b003500de01b801a8117022c00d40398072006a02ec75f00b9001e3af80068eb31d7c3ae473d8ebe1cf2391c75f0e451b7e3af86de80ff1edc03f46e78fd61b9a364c7eb0d911cfe3f587828e6f1fac3bb46c590021b12390c8010e411c1e40087068dff200437f46dd90021b7239ac8150f291c9640a87368e3f205438f46fd902a1bf2343c8130d0d121e40984868e37204c3ac471990261cd2389c8130e491be640d87fc844f206c11346579042195a0c8c821032102be3b680ae8deb1db438943758f860dd20b1c7c302c51bce3e187b28d0f204434346578ff6195a375c7ff0cad121e3d0848686eb1dbc1ba42278e7e089a0c8c71b0321058e38c8162815f1be4057407f8dea01fa373c6f300fd0176375805c8dcb1b9402e46c98dce0172003c6c9000d1b163628006973719845cd4b638a9a2d8a4e9c66113a52dee2a68b7a81930b1c0644a258c0628925bbc2ff17592c4e1718b768d471ac43514a9185862a4213ac09b04e909ce04d827281a3008406840d38042034a138c09b04e106c601181b08367008c0d940f5806203d2079c03101e5074e01981d2878b00d41e2439d804a0e721cdc0250735011600f80448087007c0214465813a1192023c01f008d26e634089b886cf1ad41b34a5f89ce2c4a238c03d14bd11be052847087a700f41e943cd807a0f321e8c03d07a10f3e01e83ce876b00b41da404f806e013a236c0a508d90a2e052846e81cb00a407240e78052039a074c02901d1) (ReplayFast.packedGroup 6 0x1ce463681e710b220143ef802d005616242c385c70bd2167442a87b71082155434088190b1e16442dd831906360eec1de8bf9882a2fe239cc1e710b21804132c6b10d39079e32e800d001600240c7876d07ae199c40587d703ce192c694859103960ae416082e310aa1a0434287b70ebe2c8c29a884c83cf003400580091a4e32d422d800d001600240c7876d0cba0f5c5d187830cce202c3eb8c6d101a28cc3f988050fbe1864331802d005633ac311826b04ca079c2c3865b0b6e1ce42aa87a08e7311cc4158823005a009c00e80090b1e164437c83b903960a3c1fa82b905820b8c26588490206055c4bc41e798da208c006800b003a00242a5858f0b2221540e581e70b7a16ec15c82c104920dcc17180eb0e721b143bb80c1021933ae006800b001233aa65ac65d001a002c004818f0eda0f5c65a8ceb8b8e345c4ed87b6974700a401582d905650f5e16182cd19e5063e006800b001219740c787c305c2349400d866510161fcc3eb8d230b4a21041eb8d050fe6348c2d288410912118c5d1865a87af002c0068009031e1f0c1708d2500361974332880b0fe6348c2d28663108a0f5c2788be50cc60034004800b0cba063c3e182e11a4a006c332880b0fe6348c2d2884509f20f5e0058009001a19740c787c31a4a006c3328803149a202c3f982e10052009c1eb8831186e04ac42480eb19d611d467d84c29a0b212451287a087af002c0068009031e1f0c1708d050f061974593880b0fe6349400d8ceb1082348c3eb88050f460b3c066802d0056118c5d185890b8e349c1eb4ba38fae1fcc013802b0a9621543018ba30c493496170859f19c50f5e170865d004e00ac69282010396164465a85970ca20f5c2524d29801a002c0048d278c061e82692c1f91511348e01680270056162c10485c704c22154301862299d700b4013802b0b4a162c10483fd0b8e33aa0c7c00b0012003468287830cba0b240c74d05805200ac394c2db0565063e0068009001600a40158669100a202c51c87df0fae1ca418682b50f060c4c18783110f6e21542aa8d050036180c0c785909a0b17a4682418f8396002442a85550ac620ac4118065003a163c6938d25000a063c0c681870546348c60385c5153210e43c986ed0802055c27d813f060d348e006800b00121a146914d2583be349439381d29a4f019c005823f163134960e58009001a002c0ef882b003a1c7c392899b03660924603864f0d0a0a8c691c75f1a060ae442282e7019a1dda394c669101e1b5440587d7100a28e400680090016077c2b18823005a007401587290b8e16242c58d050a96169400d88551082345c2e786030f6e163c2c883bb1a361e0c6908d1f03a61c9c38f86c103660a3c14f4d1f849a347a5fcc7df1056208c00e86e515321c643c982490b8a1004362828f17f134860c78187053d1d263a481d29a3f090c1a847298cd2202c3eb87f3100a1f7c1a3800d0012002c0ef8d1f003634843db88551a46180c2aa86230b7a1644133826d031a074c39487390491348e006800b0012006c32786850ebe346c6818783108a268c41882e70576337407e85a5109228944204d21801a002c00488190d021e8268fc00d0016002468285e910aa1edc34088189a3b0e5c54b86510949345e006800b0012345a30fc61f06b1346e014802b15993466186800d0016002456a87a09a2f172c3d04d158d0231ea689c26f1a23118c3124cc7908a11d434e869f0c0214946634d0f861e06a414f40af818e02ba686c6dd0085342e39081b298170c446054cfd944228b41a94c499056208c00e856f189215aa40dc00d0016002467e881a88bb14b422e475784b60c2a349c4df19fd0c7e3b886d9008a03341cd4145828a0024005800d0f6e0d1c415801d0b8e089418f87570dd2177442c86b70d25342612c821698e30c646384d07872a106c1ef4d05805a00ac2cf858a9a0700b40148d01891612da53ec6b714f933fe2448b6099fb003400580090a3a339c24587ea887b10f43aac36d08010c763648755063933ee1df884099f3195c4014cf786520c1267ac02900560ce415a4cf390c220e2678c2c3040133be4158823003a05dc0b9889699c303ac07e8ce082870d5c0a1835099db153c3d04ceb84c2116c3134ce983b20afa0afc99b02be25da673c00d0016002428e8ce596ba1faa671c0270056338a572c1ad15ca199a671c28504113386607884899bf1854309809299bb019c013802b040a082412a828888f311ec23c898e99b714945914cd985fe19ea66bc26f03d530de0148027186d33561df8cd38aaa25f2668c12f0256059c0c04ccf8d5e1f0a666c6af0d3d332e2ed801a999316b433e4cc797ba2152227c44f0a193316014802702f603e40934a958cc22a524bec60312f92cb60d78b2c983b01b403585fe869f098c1288c1d069e068418682b4998719842618b4196821652660c9fd07c532fe1c0844707a525e61e083c312f132f619f834100e132ee198833300e210b43484cb986ee0f4a65bc307045a0c2a65ac62113de199a124c249031a083a659c1c10b0932c6137862499570c4c16281ad195532be3678cad946e1fba655cb550e9632a62b48653053d329e209839a990f321c2b3498f834e263a652c6610b2a328e0e582b88bcb0c642f2868c9943154c14686f8993f0b7c15c4c9b806a)) (q (ReplayFast.packedGroup 6 0x10846058a988aa30304428882b104600740d6855115e627a41cc8391132a0a3c14689930d8a0c7c153830f06221b9218fc0c110a20e441cc81ad1056208c00e80cd063e308c10f81f0932b030442881ad1056208c00e82a31a1e03346114551818221440d6882b104600741cb89c51802194432985530aa210842528c0b1a1e2652662c295001a002c00488610f6619b440587d70572197406088510a9a0034005800903962fce693859090c3002c004800d10362114662883117e6218427788491082331c28e87b6998f1a9c6634cc580160024006881b108a041415d851d0f6e1a9c662867b0d3e133c2794cc58cf6138c57cc84d0d3d206e00680090016345466287770d26212441e817910361edc3538d030cf619e43af84e908fa149c4208d170f7a1524231869115f2216268bc7af15293456006800900161ecc15d8009001a002c67d87fb16bb12245ae4cfb81d6002c004800d052a197c5108803149a33cc681875e99e711f429384c096b3046415d486180ca00a40138cd0852b0034005800905860a543f58cf30f6621843c18b59059220f25acc00d0016002414a87eb19e61ecc16188610f060b3c41882cd106a0304428802700561534083865d10161f5c68a84eb09c233ec4208849050a0efc5ac82009a2b0024006800b052a324c3f54cfb801a002c00487b30cba0304428854d004e00ac27584e1108216bc42483bf16b20812679c2c3194b03044288693109219842a6800b0012003464984e910820efc681875f08fa149c25f87b10fae3292662c4ed19252fce2738c36852b2fcc3d6800b00120034161829510ba21843c18cc5107a0b141638835106233cc67585ad0f2933ae06088510a9a0aec15c80eb01fa072c4248475077e330a662cbf30f5a0b0c14a885d0d5e0aec0758cc501fa33ac4244cc585860ae415d86af0016002400688610f0601943bb82cb106a33cc0fc836502ce05fa5f9c00b00120034161829510ba21843c18bf30f861abc15d8cc50eee0b2c41a8cfb02de1a7a662c2c3001600340048bf30f860ae43578cc519f6341634e8bf980162fe267dc2c3001600340048bf30f860ae435781d90d3e1a7422b809297e7002c004800d058621843c182c5106a2fcc0f3867899e70b0c15d80eb19e6212467581e78d5a079a679c2c30572076415d800b00120034430878301fa04043bb8093058e14ec66687c299d729d43308c0e97e70304428800d0012002c2a68a370b5216b400d8841072e159c5b0c5c90f410a560838805058600a40158b6117e620c44018a4d058633cc14a864f0c9a1974006800b001233ac3db8d150f4133ae32e82bb14fb336c67042958586002c004800d005600a41568783059a20d432e8a37018221444158823003a33ac329828f051a0a544e1856b08420e4428e851f0d8a1edc3728a7d0bbe006a679c00d0016002428e83290f6d33ae0608851057603f42a6884908ea1be25f9c2c300520034005800900560b541678aad0f852d8641e82c915830acc41c4aad90720c8c156497d88a2102a42ac6a50c5a1a7a39cc2b905820b8c08143d7857607740468102818300b401580c110ba0f5c39c88590bd22ab239cc739107a18641eb885501822174016802b0c0625f42c585870b8e19645608b6105d233725b0c00b19d60772560c00b00120034560878305720b0416182eb05d203ac3bb876d04de188c3f8870d17e62d846794bf3801a002c0048bf300821e542748cf3908a33be0bc80cd021525f61eb8855001a002400586030aaa1ce441e80c110ba2b043c185a30b421db4420826f058a33cc0ee82b905820bac3bb804119de040442483bf08c633044be4cef801a0024005877701d633bc0814cf3907a002c004800d15821e0c162826f1082180c0468ceb05720b0417580eb0eee040c0208cef8d262114066810d0e1e1fcc6884ceb84ba262239cc3d701822174032800b05ca1ad415c82bb174219ec0ee808d04aa0d9408c817e87af030442e83d710b21ab42cd867905d21ce21ebc00d0012002c060885d0c320f5c3b687b71a2e2b043c188550c061a045d187c305ca339e3578cb585721a745fcc25d03b92e8e1378313172d2b06014802b15810f5e1748ba10b46079e3578cdc831f202c3f98806818300340058009031e1db41eb8663005a00a4013802b0cba030441e81e7003609bc333880b101e1fcc3eb86d51746171c2c4858b0a9616dc42a86030b9e18942c7859108b60ee40e581cf07ea2fe418682b505720b0408e830097f333bc1ac4ba3801a002c004818f0eda0f5c32e866710161fcc060883d03ce006c1378d270c45079e060883d0cba00340058009031e1db41eb802d005200ac0f385890b8e17a442a87b70d02199c4028a0d0d1a25fc18682b51071079e0c7865903ce1ce6005869d0d3e337c30a816f0633077416041e7801a002c00486a919ce1eda0b8c2b9058203f418040c18cba00340058009031e1db41eb802d00562e8c3c181e70cce2164402880b101a1f5c519873918da32d42a5858f0b22215418c858b0b3a21041dd83bd0396002c004800d17461e0c4158823003a0ae416082e301d61ddc020810d021e03040b88bea86331f7c006800b0012171c2f487b70d0220642dd8319063610e41b98bf8996b00340058009031e1db432e83d717461e0c333880b0fae) (ReplayFast.packedGroup 6 0x41c405878d04d2201451b81e70eee0c7c3ca849d09ea00b401385250a4e0dd41dc83f507f216c431a862f0d3511e60328849082e11d4330800d001600243b68093107a01a414a82df05d61e0c3bb80cd02f2019c38587ad0f762a1c3ca841f0a3a1edc3538a74883f01a40168027097e15241dc845b07ea19d41fb4417801200340058ce484d3024c41e8069052a003400580090e562854405866d10ba0b7c17587830eee033403341e78182214403288490cc2003400580090eda024c41e854d00d20a5417582dd0f661e0c0838ae5035a20144f489c51472079a131c269035607aa0f4c0c110a220ac411801d04d2098c0f48c2d1891100e29286a486eb0194424847501822144006800b00121db42a6810710161f5c4018a4d13a6201451b880d0cc20a544158823003a130c5bd858f01de03b40e78beb12ee0e441ba87350ace105c2dc8402863f0efc1cb8c5083cf019c20f8391063e15444ca417193ba1642033c0c110a206b451b8a3915e627a415382a3044a0c440b8406580ca003400580090eda024c41e80670a6a11e434f86a50c02337c5fc801b058203f43bb84f903ce0c34341cb87060913e614a80c110a2003400580090eca1d9c51787f30cda1b3c42e85db0d4e1eda0f3c00d001600243b6881104de216423c8cdf0d4905160208c2280cb0024006800b0ebe01a414a806508f204fc0f3814510720b7c68d87b30f6e19743418a2910310516006800b00121db40608851028a27cc57941e78012019423c813f001a002c3af829503ce1e0c0a28a39100a19b442e86930a2221120f3c009001a002c06088511a36079a0a2c00d001600243b68069052a03044288293035a051417586930eee21140668a7882e30304428882b003a107c1c8855115310516049800b02e2077412c830a81270304428854d00d20a54006800b00120b9416c82e10f661e0c3b6865d15ca024c0a287fa88f3002c0468101063107e626e8cfe828b0304428800d001600240a2853503f105160608851001a002c004814503cf2ab43db414580ca00245918893144d024e0608851001a002c004806905ca1ecc32e854d05b21e0c14a82e10eda2b940d68107100a200c526880b0fae285451c82e30eee12ec0f3875f0126193c5c2868305460c340a241e781822144006800b0012079c29c81f996461a7c3db86b11995079e006800b00121db406088510a9a040c16081cb17f216440f5869d0c3a1ac442c4093818221442a6847d19421be41478527098203bc41588230016007426084bf01d625e4160823f03b901a6049800d001600240fc82b903ce11e43d984f91a0a072c14a80c110a200b4013800b00d21ac40ee8b7b01220ee414583f689f3024c0f38479018213e435885b09037197c67944f98016079c65a44798016339a0f3c2bb03f2002423c885d0b5a079c5bb8ba515f111e60608851001a0024005809303f211e400d854d0572072c32e810710161f5c694859088f316ac67141f981260a540148027001a002c0048841106a1ecc3368803149a218442281f91092197c27884790a3a20c43db8a7d025507e643088451036024c27c8c3703f111e60608851072e0a5433688050f4628dc049882b10460034005801d001214743db8cf50f06033468e84a50842147c3288479138907e600680090016019415d82b9020205fc28e87b70d561a741b281f917f113e64308835057603f427c4861903620d40498a5d19fe0aec26780c110c12ab62e887a094bb296c04988351092206c006800b00121ecc42080c110c214943fe48618d3e1ac42d74835812600340058009106a32943f5483580160024006851d0f6e1ad635a8a629037206c42e80930d5e19e240dc093052a03044288027001a002c004802b0cda202c3eb881b106a19741028ce30396006c2a68bf29037024c014802b155a0a54336880b142a201451b881b018221440d68841018221446518b7b07b207b240dc0c110a206b4006800b001233b42b5455190460074147828d1325024e014802b0126210452e8ac0812720f4006800b001221843d98551012633743b682950cda202c3f9800d0016002400d826f01822144016802710360fdc22d8b610c4d206e060885107720ae40e58b7a812700a4006800b001200ac66282ad0f06024c3fd800d0016002443087b31036211441e8295020e0aec4068a33198d2976006800b001221843d9881b108a20f414a80c110a20e5c3368805146e153454b89c5034e06bc60080cd19d620c2049c00b0012003443087b31036211414a84751442200c526809310820efc52e409390362114006800b001221843d982951442200c52684750cbe154404983b908d3296c2614093801a002c00487b30cbe12ec422802d0052009c1fb83f908d213d45ac812701f2338404985251a2b18543524a5d8cbe0a54060885109862dec0758a5c998b331435482bb0d3a1a7c0b78cde998f0034005800901d603f46778776998b0024005800d0f6e21843d980c110a2041c4028a0d1a311546014802b15820a54006800b001221843d9866d10161e3450a880514721e8c51b80c110a2206c422883d198a21642a888350b5621041cb854d0ace271411181a71802031c06680cf084220ac411801d13362a6436d89930086308e1dd83e0980328e43d1882b10460074252865517f6)))) (q (q (q (ReplayFast.packedGroup 6 0x18a42b18a5d14f222cc28e88cf0c32158c03080630bf626cc3484a798cb213a450984b694bb158c43b862994fa22fc53c88c700c6196452e88b3095e0df41d9838b0c52230c2e486030d5e1a9c45588cf0d0221cc4ce8a37103e1fbc4c086cf114e28ac4514a7d94f2231c32c8a5d116612bc1be84b30a96020c040808500c6157c62c83cf1186102c3ae88af0c0602cc058850d09b222ec45b847d0a4e2f6a53cc6ad0c5129d61be83b694df141c45d4a61827a143252ecacf0d4e18a24d9c51d0d4e233a4cac463072e188465685668c5319dc32c854b00c62654463859b0b4e22fc4578a13095e22cc1cb851d119e1a442b685c70c5222dc2b3869b08ea1f142928a4d1529265633b8659132a233c4d98573144f12bc56d49b38cf626cc56349f3817e04424d9c8bf13662654467867b058627cc55a4a1386fa0eca4f9c5db0a9606b42b487cf133a1d4440f89bd11560c4c4bf864f053d26f605180a106c526ce4ca867b00c2017c16f87530685265630c867700c2018c34885710bf526462b688b71666191c45f40cb86fa032a4c7c0a1013e0b740964861851a311a42ec0e10965216605180a117212146428814d1305214616c82b0909317242dd483985660abc0aa8838908b0abc420c32b065a01c241ec55f05660abc2c2858702aa10b441cc23b00e120d64e38a4d18e520c62e48a969057122426f84ae8907120c5fb48238d2a1a4419982688f57150c1a98a2d0cd11d9e07082b08adf0094011856e8ebf199c4d28a8e8e6b036c071813e889f122c227833c817302e4426469387fa32fc1fc462f82aa039230ec603121517e634f884d058117d62d185a900c2018c2fd45f184da1bba2dcc38b069712dc1a584ae88ff0dac23f4551810602040428473091612fc29388ba87b3197c1c5866d101e1b540bc86e31006293424e8865012a020c0408829010a0dac1ec80bf096e123c246848b0eba22ec0c28527187a051c63c43d986d619b44068a3302f22194414810b022203b41ec841d07361dc43bd89930dbe069402344f98716122425b80bf022231941ec88ae88f3171c30e841f8d2e0c341ac4009801232ea20bc00919790dd60048c9486df0024509434f80121eaa19dc009181102260048088810f00240434039801200e2045c009011500ee004803a807b002401e431f801217e214ac00916f109a600485f083f3002419d41e9801217d20f3c0091365059600489bc80e30024038402d819a05e4016811117fa1b6c023415b8df2148c1b785210a3a2eca065c42d0765030e642880a818313ac072409387320e444c7406981de13040ad810a80cf06ac0d28990805311d425281ad00520e4415182a70ca60a3c0a485690d8a08943724065801200ec01c82c08053069c14682a2804f29bc252401d8d521a72006c68d0c9615a2005c16b02050026034829501822144006800b0012024c41e802903be0ba417382db0f661ddc3c18107100a20343d18a391466009c42280cd005a01941518009001a002c034802905b61e0c049883d05d21ecc1738777004e21140608851052a077c08388050f4620345198a39019a00b40328c0b146e15340d3801d1802159a00ec0c110a220ac00e8399072e266c36d804714c1019606680c110a220ac00e8655094a0e641cb83910aa21b6454c804702ea0442016c30f035e0a9a013c00d00160024034802905d21ecc0838803149a1974681875f004e21045ae8849077e00ae23e8527097d009e006800b0012009c0fc87fa804f0024006800b1a061d7c034802905ce1ddc049883d02f20ba43d98107101a1f044018a4d0cba00b40138cfb08fa149c25f85490772116c1fb81fb058100a6004800d0016059401587eb09161d7c06088510eda01a401482df0f0606b4175877708e601944248661012620f414a882b104600b4013801d02f2149c033853119e612fc54a80ed01de0ee41e0879517d6107c27487bd07f21cb42d381eb04de006a033c009001a002c0b2802b0fd6122c3af806900520b7c3c1876d018221443d68a3715e6171c28a8c930f6e19cc348402b801a0024005806900520bac3bb82df0f06059423980651092198406088510eda024c41e854d052a0334033870b0f121eb43dd87d3063e05e43ca810b083e12f42928b448053059423980c110a2003400580090eda153403288490f66041c40587d7100629344e9880f0daa20345198a15100a28dc049883d00d20a54014802b04d2149c297875f091621140f38777060205e41ba82b5097a0c34085810f1022032c06181e884d3059423980c110a2003400580090a9a019442487b3020e202c3eb8803149a274c40786d5142a19840498069052a12fc54a84c107821e5413487eb09161d7c1a7883109d6324a1a7c0c110a2003400580090cc21db441e854d1056208c014801d020a05e407780ed0602145c2898beb0b22098c1a786ee84d30034004800b0f66041c4018a4d00ca21240b28473152a1e5433084bf077220343e0880b142a201451b8093107a00b4013849d03ce1ddc27a817917720fd20b2c06510921984006800b00121db4049883d018221440168027082e127423a826908f21ecc08388051016200c4068a370f1a29343e081e70eee13d40bc831f0f2a13e425f81650a9113e6006800900160304428876d00ca212420b84790f66) (ReplayFast.packedGroup 6 0x13642e3869701fa0c3431488cb0cba0d2c4598665100a1e8c2ff88cf113e268c56c4a65856602c414a49a3859e268c0668a6494eb18a4465865d069615e4332880b0fae2ad40af806314ea152c052809f07ea0ee42698b4a956b057c32c84d507060d2c459865901060204042806308162ad2554c383079d2a86300840282bf15e445f8629119619741a588b30a96219404a8829116e11d433288051016200c51b87a30f1a1f5c52689d3154222bc4e28a97072e0efc54a8223094a163c2ca84c31a0e051c127815e954302145508579117e18a4465865d069619944028a3700c629d4052809f07ea18fe31f86c7118d18fe2bc88bf0c52232c32e8665100a28dc2ff88cf0d521a442e3863e95430e0c1e9463f818a270a1a5c63f0695273616081fb057518fe3148b0e8697230c55480630af20d2c509838b117e029404f8ac7116e27341fd83b90c7e231c30185c916c518fe2bc88bf0c52232c031834b14262aa4052809f07f60ee41c5854b0c7e1f4c3eb8a371016159c3338aa1160222aa31fc5ff119e152c05280a30b1e1804354863e939b2b1c45b88c30cb215e455484b300c60d2c509837d071618a446583eb139a02c43ae819703362bec2d588a3164a26744058667059a0b5c57e88a6964b0d2c1c58579117e17fc467854b0ace2c262e38ac4958f230c1a5837d071618a44658579117e17fc467854b158e15840cb819b15f62b142e38ac095f715e445f86291196028c04f88c70b6233c43af4ac7955212ec031857906962cfc5094aa980c615e41a58a13071618a446588bf0a96137445b865f018a2a7e33289a50ad50d2e2bc88bf0cb20d2a513cc6507a521de052809f075a0fda2bcc063010a157420588c30bfe233c31488cb0cb2029404f8083010215e428388bb10ee2e144638a27116e0f4c50288af07ee0eb428888b2944f230c2ff88cf10ee2e1446386031612020404180850cb2018c2ae840b0af2141c45d8b590fe218a4465865d0a96029404f851111661a6c59286ab0cce22ac4058a9f0fae1a5c2c785c70aee0ee431083f708c622ba43bc5790c52232c32e855f0aba1d7446186590a9615c45638665118e202c3018a270fae228c2c785a5077222bc51288b701fe136a2bcc55d010a15e40318876940b19745548a248af32e444558b590fe218a4465865d118617fc467854b0146027c0418081010a28145c288c70c0614d445d851111662c04333880b0fae16440e58a9f0d2e171c2bc862304062ca254fc54b0c52232c32e88c30bfe233c5c288c70c06199c40587d70b22072c4028a3916b21fc43b2830d153e228c658826f0a8e0d6254fc6590146027c1038203034215ec54f84b6940b14945c888ab16b21ef431488cb0cba157c2ae875d1186152c0418081010a15c45638665118e202c3018a270fae228c2c785350b4a0ee445d88af0a22118c459854901fe281457d4b918abe020c03082170bfe33dc4674b85814a028c2f48a9a958f17fc3704a278bfe233c2b88697061a1a442a58629119619745ac866510161f5c46186030b22072c2c787650abe15743ae80a710ca02544148c6d039e2e04455826f05a60d641a8815912f20b0407f88b68c83041c46545ff8c52232c2ff899d1016041a2ffc659144e147445984af0bfe190445f838b0a962b1a320c659095e0df431488cb010a30d41e7865d1662199445b880b0fae19025bdc5d10ad12de61cb88ae96c327c433446418c52232c32e88c30a960eb445783bf144a163c46386010c81289e0408083010a19642ff8063144e1574205850714d52b3e2ed88c6863728e418d8a69828e0a9a513c8bf0c52232c2a588c3018a17444d9c65d15d5190605280a300c6284c2b985770c7517fe32085c70c52232c04180610cba19944028a0d0bfe230c340868d061a2ea22ffc6410d12018403185fe8c8319044d98659159e147445984af096e18a446588b70cbe199440587d707aa152c27b8125022e0efc53446419366289c46386410cb222bc2ce851d116629f653e84ae95f31e742324a278cb2289c57c88af16b21fc45aecb7d11852b3e0418081010a2b3a5acc62911962d16517810695f302140318af9168a22fc2ae88778abe102c43b4b458c52232c57c88b70cbe19944028a370d8d2be66328ada9367020c040808513662b3e29a8a6a93670e2c31488cb0a9626cc45f8107100a28dc563cb3b0acd2b0653b856693670df4042855f16ce21de3ae8659010202145634641814a028c31d86990c8118a632c8081010a018c3148877117e15742af840b0eba26cc45784e315822b1e530853e958321dc45f89b3115e1574042865918b222cc031840b0106020455ac50714f3144445d4a6f8a4a149c5374a6b8a2a22ea4d9c9b3118e230c584862914d626244674a6b96fa1fc43ea8cd514d526ce43b88bf1666233c31489b314d722dc26f8ada936721dc45f859b014a028c4d986ad0c7d26ce43b88bf077e198425d859b136615dc2e388c31666233c34083d50abe15743ae86290a96020c04080850c0218ac3a988ab14d6310c4bf881d0faa163a535c65914d613cc06d84b69367029405186ad0c8121de31480630ac626cc43b8a78936722cc4d988c70c52191c45b8ab515722b3a55ac9b3118e158c03080630ada17fa556c47517b529f643b84b694bb05e43d349b380c6)) (q (ReplayFast.packedGroup 6 0x310c321881d0c8e190c40f87f3016a12a435388cf0d5a231c2b681a5113e0bfc33e85ad16ba22ba321c085010602040d2889f016a1b1c58a8c4309521abc45586a70c86233a363c0b509521a9c53746479956228a254c0b5034a227c5ea84a914dd15b605a81a515ba227a254c0b515be15b445b81a5113e191c53640c58b8e031459d8ab0818b02d435386ad159e233a05ac1a5113e232c05a865f116e03f406285f50d5622ac35488c70106020404284a905860b74173866d1886228c40581ad04de28544ee81ea8953069444f88cb0f8e02d63a988cb018a17d43328805146e1aa446381a5113e028404f80b50d8e04ba05ac8cb010a020c04089910ea619944018a4d034a227c0af80a1013e196c05a84a90916122409688bb116e03ac67944a9895202d24c8c5f5065e17d406286a90ac6018403185fb0d2d263e0ca81c68ea7232c06285f50cca201451b86a9118e069444f80830102021416e82e718861d4c451404394a6010a3e3c65f17ca22da321c31315aa230a062c8cb018a233c4c787c71156190c45182d30cda069444f82dd132126f624889ec93232cec4028a0d162e26f2321cb3b034a227c1798107100a202c50687d7137a190c3258bf7132126f60d2889f0d1a0c3428e87671165264604f80a30402072c34e860116b1263e4678b3b034a227c04a8083010220a40428c431522263c45583130cda20144018a37141a28e4526800d12fe06bc321864b0c9a193c28e85210a46264402e86c90ace0a84459877b0e020e2c05f80d10962000c05484e107362cac45b4667862606b4655881d001a25fc4ce86431016199a4c7c1a5113e0b8c5704753965e230a320c1d7057115463688cf2818b158c4658061018a2b5a23cc2d30cd9031632e88c30a9e069444f80a5013e041c4028803146e293423c88af0ea622cc34885c70ace15a41c580c507ea0ff41bf85ab11462bcc45380fd131d11e60838803149a201451b865d1186153c2b186910b8e159c54b838b116629f42a88489077e22da1ecc4890bfd06962fa86410d2a0cbc32081a5133a202c08388cb0f9e1a4434a83d9061a1d440418081010a310c4de81ad08f2228a4dec15f054e033432d88b309122cfa23cc4790c8306944ce880b0bea1a9c320499181060204042851d0a2a2ca445947c7864626f2139c35306b20914139438187a60fd20d2c381119e230c2e88563034a15340418081010a159c1c58a7d091629aa1c0c1a50702231c2a685630106020404286a90d22171c3a988af0ace0e2c53e84730912122c45b88bb0a7e149c34d860117b51d4e2b18c370d521a442e3854d014a027c04289c30ace03141c58a2707e906964598381118e29bc354854d0ea6232c3e3865d0cd62034519880b0fae230c56480a5013e26444578b091386159c062838b07220ff41fa85ab0772228c2ca8af30ffe06940f288a7157e044427c8ab6932322cc1c088c714de15345848a968ea72ae44c885c70ea62dfa537cadb119d1d4e2d38b790acd17d646785b981060204042851d0a2a22cc45d848b0bfd0e061c088cf0a9a176c2b380830102021428e8515116622ec24585b887030e0446586a70d2210fc2e38083010202146218af3114611e617485f50cf110fe3538abc87b31a9c16186790ea622ac16885f511450e065718107101a28cc40587d70cba15341c0843f09f222ac23c858f07b229462e3883087b315344e183d90acd13e63558a5088f30e04083880f0daa20345198803149a19742a6817908f2270c2b383d90aa216e221fc107101e1b540418081010a310c21f84f90b8e1a4435588ab02f211e227cc08501060204621843f0702041c4068a331006293440587d70cba15344e1856714de165458388ab07b305e41ec84f9116d2c1e3558a6294df19740af858d181110fe1c0849d020e202c3eb87f30cba15345ac858f180610fc57985670c42188c2a9836b08c6090c1cd87078ee21bc638981d2887f041c40587f318061f5c32e854d0b1e2d6440786d5101a1f0451988051472219404a88290b8e177c34b8691061a1aac64c8d21115605e41a58d1f178210fc0b08c9b0de225e4064870701e920c61978696870322cc2a680a5013e0e044188b070ace0e2c62348318a9a22bc41888c28703041c40587d70cba15341dc8b4686ff22dc23a83b90106020404288b707a612fc1c0837f14dd311e36383f4987b1254249875c986f12341d08a7c985b202c3364c2390062934604c65b0aa312242a888b68aa7154c0c38568930b26140e94c018b92188a5fcc54f0b922baa42cc2d910b12fde0d08aea8ef31de43a24bf3802e03925cdc2cb1831089610f822506b12e464cd86db00892e1607580fd19de227a5acc54d0b212cfe040848b091e1234366875d0616066415c82c105d6040a594c48b11752c962e8854f15aa15a418681a1055d2c3e2ef8a989603196c57ec499092e1d7257dc37f079d2b661df8b9a958f277c2604ab590ca025441485f184ce17c253ac26d0c45290e17382ba933f066418544418886110231fc499133d18a60dd82b48c3f01041688a428bff057c32d457984de0d621bdc37b0cb5057e0af8629119615e445f865d0cca201451b863e8697187c2a4415f82be15e445f8629119619741a588b30bfe233c32c854b010a19944028a3714ea22bc5548a97072e) (ReplayFast.packedGroup 6 0xc1410b81990406264445140cf810a020c0408367188617d44b7880f0daa20343e08803149a20143d180b5117e057c2c385850d9a231c1c586550c92129406680cf0532144428d88bb169a22dc32d8afd01e633f43c5852f02ba303a04ac085010602041b38c4300c622bc05a88bf02be06842c285870d9a0e2c1d688c71166128404a864905360a5c36988cb0a3e0a72369c5f50eba1b4c44f88a304de0e04323c76310211286042808301020d9c62180b5117e018c457815f0b0e0eb4459838b0e9e28e43d4880512de232c3ae889f019a191c2524095816a22fc03188af02be06842c383ad1166161446186cd118e0e2c2e385f5010a020c04083671886302c04a88cb0cba0a7204ac085010602041b38c430bea302c0d08865012a20a43ae86d3113e228c0bc80cd1a1e09bc1c0870b0ec61fbc0858c6f02ba30445ab8607112d0a76042808301020d9c62180b5117e018c457815f0342161c1d688b30cd220143d1838b0a2222ec5a688b708ea129414e815f016a22fc0d0858707160214041808106ce310c03188af075a22cc2fa85850d9a231c33488050f46268c28888bb0a36200c40786d5149a0254414865b15fa061407986e306b21b941378d0a81e706142508085010602041b38c43018e17d4432882902e6150c25f80f30e0a0f04360478b8bea2e0c55a83588ebb018c45780b5117e17fe17588128beb27b42fa441f875a12da1c0ca390f460214041808106ce310c43280951052129432a851b0a3e2b2c151437b80c622bc05a88bf014a027c04283ad07b213ac1c0436786ce0dec465841f1146216416988aa883f0d9c1618063115e02d445f80a3013e07042d2820886cf1e2c1bd83670bea02d445f8063115e0eb4465815f0bfe160c2c485a50b3a297433688a3118e227c407826f02f21b5420f45ff816a22fc03188af075a057c36688c70cb62094246875d0376161c2d2866d1146202c13787f3114d0d9e1bd88cb116602d445f8063115e057c1b385a50b3a19b445188c7100a202c407826f0f461fcc36a88a714be17fc3f687c719121622453c5c7160a188a3f6c37b119619b44018a4d016a22fc03188af0b4a020c2bf81bb03ba1fb416e82b88fdb22dc465865d09ea2c844ef84c28f8f0acc15a82dd061a204444f43679166057c0418081010a0d9c45b8b4d14f10d9e1bd84bb00c622bc052809f010a0d9c16e84f507fa32e41fd43679166232c51088050f46200c52684750cbe018c45780b5117e0294050809f06ce1fb40dd87c7097e303c1dc80eb07ee322409347ed816a22fc0af858719120aca1b3c8b3016a0d9c45f437b816a22fc03188af13ae0b7c459881306cf0d9c00a81bb05290d9e0af8083010202142888b011175018e2fa80630d9a2b12031c8c3118e018c2dc88cf1566232c23183670716057c37088b7166a0dea031c8c700c61fb2370ca25077e1062253c4630dc1018e03080630bfa1a9c05a88bf06ce15f40af8677094e0dee1b383d502be018c1bd83b0899318844f7866c86cf057c05a88bf06ce160c36688c709921fb646584631186171c370c65d0c06289c31044c982be02d445f83670b061b3403080630bfa1b8445b8083010a185c0af86a7167219dc264865a8dc30d9c05a88bf02be160c2e386cd118e230c1c6c4630c061fb466a4367816a22fc0af838d116e1b84465859b0b46231c4518661077e229c1b3858903761f1c5358647097d29ae3d887d716191f1e0418081010a1f1a1b3c8c708c6018403185c7118617f466a83670faa22ac3f88b56914f1b84465838d116e02d445f859b02be020c030808500c6229c2c485fd0c2e2622453c0b5117e166c46388a7016a22fc1df859b118e168c45180850106020452f8061038a0054330846302be028404f805f0f0e0f8c020889f161a1f6437984bf0986149c07588bb0cb6122c07481270cea04a252fc15f0c8d297605a88bf0376038425b848f091a1d723e3c5270f8e22ea513ca710fe127b658388aa914f271c58646e1871a22dc37088c7140a230a370c6cd0b721b823e3c15f16011e2e42c88aa871b0e34463878b114e02d445f815f0d9a1f1c2c4478b871a231c36680b5117e167c149878b116617fe0418081010a17fc2488a788f4f03f4160478b816a22fc0af806100be12242c484af096e07142708753802a0392366c0b5117e17a42fa438d816a22fc36688cb0b4620ac459838d0fe21d4c25d88a3010a020c0408c431736118c60c89ed00821c3c50a878d07c61e9c13786250b1a07ba3a9c82b016a22fc04182df14be1d4c52943938c16306a1c6c6cd119602d445f85a3071a228c25d8c1905a21e9a1c6c6cd119602d445f85a3097620ac513878b0e5a1c3445988a308c6306416f8a5f008230141c9838d14a606840f881ed057609ac0e680eb157e0432529ca650575289e38688b3097627b64518085010602046218c19019a297454346cd968a27b42e380b5117e057c2c485ff092230f43668195061527b63f88463160a18824c8c80b142a0254414826f16ae1c440f8841b17211f1e0af81bb187a196a3a9c1bb03ba0ae2363c34317560ae2323c4730cb5190e07082f3056515b616d82ae894f129c32d44a989da0bfc33e41a5844208740f540c58d5e2f3205ac083010202140d2889f016a031425486a70d5e233c45586c7162a))) (q (q (ReplayFast.packedGroup 6 0x75c01d4a5f836e161a45bc26f18dd17be34a86910bde105a445c65d0aaa22da1a0ca5f067e0d044454a5f95220dbc53e415782ae1224245894314ba297a548c0e30569055e245848902ae289e4a685151285275e193832500e1055e244894902ae25144eb880f0daa202c3f9848f091a1fec2458a2719ee245c5488193036e23c41378a9b0d2e0c34199881111b60c2c16080f9027d2a6e2e386230c06251a548ca2714fa0dbc199830494fb19642c48a79875e29c634b8a6f86660cc40384a6b8d2a28c6348833306dd289e244848f091a1fec0ca8213128e222c19986970d2a171c35589170c06122432c86210c46118c137892711e21694518488b8cb201c41b7888a82af1224535894d14ba12244a48157112717244a34157891225245138a6b129a33dc48b89d710161fcc24589431102211c247830506160ccc449813f0d4a055c30086210c4609b4133851718bd29ae51389d7100a2834244894717622b52513c4890916250c5138a5f8a2a2532513c4890916250c4a386850416275c40287df14ba252451389ba94bb1aa44114a3d85721a9416082e71099289e24489470c021a743548a258c0625224f6c54f15aa174458e49d78cda0b0c244848f091a1fec4eb8905059a190447849d785861224247848d0ff60ae4161819303ae1bdc47882d3122d268e34e869f04b6115c00748458a22255202fc05f1089208e02f8822907b017c41e400980be002220bc05f082d0dd602f837486df017c1b7434f80be0d3a008c05f0021003e02f800e8027017c009499180be2e2218fc05f063d25e602f8b5e84d3017c13441f980be07e20f4c05f03d1079e02f81e682cb017c0b2404b80be012a026c05f009901c602f8070919f11d467c8a2091970b9c57648c788fa149c54a48c3891a123c15981b5007122fe0a9876691770b244b748b799f225ba459c54f16f522be1738be491570b1c64c48a78aba157c3d948a380be004c61f489f80be14dc29c8b6a8a7b017c44f853d0a76003a44fc05f0a7a14ec0088b890f6520e602f81c11966161c21688389083017c420489780be125c03884070a0d21de35d88658d3a0d9c16048598d761a7a424c30504b61a9241acc5d098520a637e8704904b06dc44347ed802e040a3e3c3cb09a91ea622f86208d37184c34d478b82e6317a3b1c23706091d7617282b88e9f0e5c1df8b628da72c2c48546cd80be003c1ba46698a9a159a30ec61d1219197e10a8304888b141c22284230515191e54585068beb076415c45b9819a0b1c56141838302060c0a88049025512860aa8342889b0ba4185819903b9100e0b7836687b311d41df839708c6317454a438180be0044009800f0f6d0dfe1fc83fb08520eda1bdc2b906cf0974030c05f00c10cee02f853d171200440078064853b1754596429b80be053403840678046019a049c02301250a663308c74840700d44bc415f80662faa093c60317b903ce3308834819f0b3457240cb8a9e212205ac2c51a1d02963428bec8147197c60740a186da329a04fc55d17ad02562268afa810b15dc065408387f2111c1fe400b816e002a040c307058205ac5a4810280c7082c5d8406180220cea02fc5f5016a22fc03188af012a1684465859d118e1694451826f010a020c040836718860d1c5e2896f10161fcc453880f0daa017c44f8811061a0c4c34b88ce80bf17d405a88bf00c622bc04a85a11196167446385a5114609bc1b38347178a25bc40587f3114e057c030805f11660eb41bd85890032071202fc0b5117e018c45780950b42232c02f88b70bea167446385a5114609bc1b38347178a25bc40587f3114e200c526865d02be018404f83f10b1207140c9829d0581027e02f88b7016a22fc03188af012a168446585f506ce167446383470b4a2f144b78803149a202c3f9865d1146028404f80a3017e04a40758c0f080618042a08cb0814722dc23a80b5117e018c45785a1119617d41b383470b4a2f144b78803149a20143d1865d014a027c252838b06fe0fd202fc5f5016a22fc03188af012a1684465859d118e1694451826f06ce0d1c5e2896f10161fcc453880502be028404f806100be0f6407e84e5116604a405f80e9070200541c581c50b1102562fa8085010602041b38c43012a0b2416388cb0eba227a04ac0a3119616e446786a70bea02d445f85b9119e028c4658b33118e0214041808106ce310c03188af13ae22cc3ae889f019a025433c869505d20c3445182a704de28e432340a38bea0214041808106ce310c03188af016a22fc0af80a3116621dc1ec83b9116e197c6118a7a814717d4042808301020d9c621809500c6028404f80cf040619543248669100a202c401880d101e28e450a8a4d14661b5405188c701e60a9c05f80cd113e0a6445b829b053a049c17388a304de07c40f5835906a2011468f81730db21c6c1a2429d82be020c040808501d6047467988bb0572196c0c98afc8537018c45780a50142027c5ad83fa853317d4042808301020d9c6218063115e028404f8b8509ca04a2051c5b9119e029405186cd1535080e042808301020d9c621809501e628f414f40f3861a033c0798083061a2c6a079c1950609033e2fa8085010602041b38c43012a02d445f815f0146027c0308585094225bc2e386cd1016231c3f980cf18160a7c578830d061e) (ReplayFast.packedGroup 6 0x31ac65f848b0966036c29b8d0699c3038c53383a9108201c4182865b0426158253bcb7b071629dc1f884ad19c231ac5308cec85df0c8c1774ced8b6a2e2467681a1036a1ecc3b78a9f8cba2a7a676c7290b6933862bf8c6f875e327253bcb7b091612cc06d8831071631bc6768b7b09160e2c418885d0966038c06d8c6f1a5610941d4804d0b6a313c53b845919c134ae4208071060a084c676c7b30ede1edc3d08c51020d29de245838b14ce16bc1d48a771082262c0384ce1836a004410a81d504fe0c14155820098df122c5334b7b96f60fc41da8573169a15fc27884f30cea0acc08b8a16987b00440ea8c2a96f731bc530883107162dec1db83b500da30f42d385ad18f233b418683231712308c67a8567133a28dc40f87ef19c223f44b489651246347e30186ce99db0c140ca8d1e99c32b546704c7390e625cc56a4c3d96f631bc1c5883114c231cc63c8b89187a11646768be717da34bc0d086371a5534be67a8a9f188534ae00881db185533d65ee895e98e72dec4188c7294ef1ecc044808b010e197453b4c85998e0b0416e8d2a96f715cc5bd859b0b4220c41c58d1d0cb611cc6974bdb8606085467a8bdb190934be6988a1701d634ba698cd310cc22532698c66116c134be6978969129a34b44994d2f96c2147449e89251a5b118c1df88349a0f285c16f8d07198d30ae6158010990b14e40084b7b98de20c45bd8c7599da15cc530865b190a215429b8501136231d25bdcc6f14c220c469685b70afe0ec40368b7b061a0e2c68e8bed18861994402880b141a1e3468c8b370d02324a696c57f075621041838137196531be2128a8b108215fc1828307193a04f414d821318dd34ae68381029a53339415d4d2797222522692cb611299348e28e89689a3f0ad415782f701cd34765f38aa308aa0f3a59bc94d12d22cdc4994d1b82ba25da08ac2b9022a0b0268ccce112c9345e03086cd057d343e22983ce9a1b172c3114cf9893233e2685c0b70071341e0b7816b0a1534161868c929a07245467fc51d124533f61b382be973724b45f08b9b07bd33ee284850d0a6e2d9a67cc2c100c233ac01d4cf58d4a337c285421f8c4a087c3104cf191b223bc5f1891499df23c44a48579122d1066498894b12ce118c1df84190b2d33b629c885497bf2f7c41b4c75802231d41c04ceb83b60b0256fcadf0361339e0a38026986330c447a4ce5816200e253bca77001e0e04008876f0036176c3344a19929a25044888a1911cd317666281d905720b041738c5c99c71a9466f850698e7308c1c58c4318e619944028a3718322f744358ce18a3a24ea66fc45116cd2c1616082b9160a00e21bac00f06ea0b0266ec94d152a24ca665c2c105720b7405c4cc785760ae401c81db0d993316007837500c20b0265fcc6b0a0d32f60d689108c7b0a0431e4cbb8a6e14e465246378ac20674008819b0c2a1a7431b825e997306b45bc4c17982e251240bc81719a92f9e29a8be6996b1a042e58603174532ce15a82af05ba039a605cc0b121932be4b28933129a33544b441e98d5607a255cc2d51571329e54f895e994b0e0444f80130cba004400787a10ede174453b886a993b210415a4c9b87e212ca64cc26f0c06172c64e4c958c7e31bc2834a6189322982649c51d12762ed449e482f8a3a25aa1bcc42506f20ec2010c021105d322648b891319aa247a642c497093231e63db8c758a3a1faa639c65d188531be5b383790115317605b810298a326944394c498a6e141c623c4970932022a621cb8512d530fe24b8499011126364af8965131a25a2416c82d0d1930f61f583770769133648d831312110f3626683cc986f24cc4b2894d140a25a2618c26f1235308e4168c2312bd30ae10a819e984725942e489689833257c4b48a8f12c91b8623186e0982333543e8c7d116f9302e482890b19aa2402013c0270cc93026095812d02a203a25fbc5550b212fb632e866112952fae49e847512912f9e24884d497bb147449c4bdb8a6e142a5ebc56b10e6242c0d688f685df0bbc3b34bcd978a19b222cc5370c2611625cdc3bf128d2e461df892e971315342aa8958970b147449f4b7b855e0ad417980e696f3153c54f4b6b928a2524547894696c3147449a4b5f922214744814b5d92fe147448a44598a0e122c1db83b508520fac22c4b5b82ae30d25a3c2c305792cfe0b5830a967706b416281ec966719745b08b58965b16745244b298cb2136426b84531551183e0e7860f0b212bae32e85db15d5113e245844f16ce1432590c65d096e02fc31ccc3105410a1e31e863904a608a42cf82869637138442e4b17837a0ab258ac17702f23432586c75b06891e2e3c5835696130b4c5f345ef8d5217ba449c89312892c1607b830096032cbc2e48cae93df249c231866d13de32c257ec16d06162ef4116c22d042d2bee01d82c095e31ac434f4aed84b20b0200ec61500391f1e26e87c695cb01341004ae3896e045c257488f83b20b023c0c7810dc90d8e447836282eb05d46154ae181fe125426d4adf8e421b9256ec013001e00443fd4337866e05fa55ccab9116d2b6e3528ad78c2a184c1ba4acf86ce1a92565c2db0be92afe0dd82b29323264424984da957328b43364ab796e61a7430986cc866b0cdc19a8070956b0bac174804a9563137c5984a9b91c20b5448e4a918572)) (q (ReplayFast.packedGroup 6 0xa744b985e49a57257c4998941072e19a2577c05d13361e7c4bb846515dd326e2458bdb01c6326a21ac4350b1d349e20b86969a0f25041cc8ced8842159a671c03500661652606c99b064230344bb498f8456263a670c43b0ea9333e1b98400997f34042758c4a997b1dec1cd4cb9835a22ca644c7df174626e2642c0eb021d31e616982d511a131d606d8d0098d3201440587df0fe6318c2aa85ba98c725845f0862092db13ac4b64c5181ee00e2627c589056615742af8d288aaf155c2c7496d891625b219ecc6906792f6e24580e3096d2d1e2be8086821b0b2c0864ab393ae0c1a4f8c7d7132d0ec642a859d0a6a14e429b8525076215d42af855d0cb22b9433589f10616085c12c82c101d6310c69287fd084527c609e850300763212335c06b196e0cac09e8cb28847108c49943b18abe15742ce859f10aa14dc29c853517da0ec43588b730d3a2adc0ee889f001e2b743008b470cd61e843ca89f114350ec62ae83b1027a1d8e65b8307068601b42058a608a0b04dc1a144238a3a2492143c0870b121d8c0dd81c31566210419182a9050e18d4217842317b60c2a211c5050cb50a1e627830b042e0a1c61f84230a19313e09e813b08122dcc68b4ab397b60c123b1c0870b12167c4008763060a313c3588ab3026e0c2a627c1c51002064c185813702762acc6278c3d0021313e30a828104bd10262048c48987b14dc34d4bdb842e30fc32d47638b3e20043b14bb5961223da5d4c30b04be04ec0084ba7892e14242838137080e01c25d1c3ff0a0d030624584b7018212ba4bdc97b011513fe1928bab09fd228e00788a2965711d45954b9b8ec60712572c4af096e038427b4ae195c22b92204c40901152dee2048012963b15742af808917510a1e5c3828695cb2a2c26d43b18aba157c1d841c997560722559c23706852a2e2ae855f007126b64908313121d07260e481dc9317022430b486f88c624923e5cbf70b2e0efc49647c38a9a28023c1c5550b291dde477893b127224545808902839309640e4476d866226b2109c2130615197e644891c87e30c14129835e87df240c0d688ee832f065c49643b7921624ec48e85b911c1021e04384970f9508f63328c51038d072612a823c838f24b40cb86d10cc9065e49d8947029711d454a4087810e071c0a581970c7e141c64a8a67197e2a2c1f884b30cb618bc0cd8114832f0724559819685f7172469341978296021c5ff850d026e313c530830d0392071c1f785370022299c32d81970336116417d83b7076a01bc1f8834307671abc4ec42fb85f60fc425981150c5d0bee1d985b300de0d0c062827d05f62b9222cc6ad16e50fbe5ff8a6107161e843c1808b0f6e1a0429a87fb07de006c22c882d0b9625cc437414b8392021c0e38697029632544c58a7682970e2c5ff8a610a1a313c09b85370a6a052c1b0c65f0021052e3d087830f6e1fec34083ef0036172c22c886f133a147440f87eb12fe1f0c35780c501ca052c259867506c111663d0801b0b961a0404485a30c2e1db4301869d1746333a1f7c59b0b4e1ab43b787950d3a17441df86610c022d8a1f5ca4d0b2a194454a41d583aa097a0e4c7770392021c67d813b07d60fbc2d58c6b08b2004430a821503aa09fc12f43ef87d6021c67d813b0eee07240e385b507de2c7429b8b7b003a00425bdccfb026e0e2c65d8615042a0c1431e834304f62d860ed825e8c7b1854358863c963b021c67143eb810e07242d885af07e20fac5f38cfb0276338c29b8c5c9583258c4b58c7312b91dde04381c9192a2ffc53087771582022c0448039189e0e2c65d86a910c92b0664a8bff14c21ecc32e87a10ede0e2c3af801a94ef141c2848425026e01c23bbc03900762d1a363cb7910d6174454044ff8426067a0e4ca67010f021c24584ff076a16b42d383b700de01b40e38ab30392122c24c86590d8e31e227fc08715661964043848b0afe318c037806d038e13fc2cd857f0cb21b1e3bb86710d5e1b1a4fec6810b962c745da4887966e27f465747778d3e1a7429b88870c2d021e3bb8ac5010d07fe3d987830ede1db465c87a0810f0e2c24c808709222fb43bb8a770b621a5c2458a8b0cb22f6c560819f03fe0ae2560c1d70b6129de3d9803b00721dbc00d87a1168e1d7a3bbc08714ee1dda540ccbd11f929de24584990716215463c8501136232ea3bbc08707162e242488bed0916310c6118ac119e913fe24c806489e32a044214087810e0fc4245849109e11066691893c876300ec58243798fbe16f2094c3131769021e248848b010e13fc1c58129010e122c27f837918e904a65f68c430cca202c3c68d19166e2d8428e893d140a2492074c6591879021e34b83290916071c24c84ff076201b4074849117da11cc1c584190f6600dc3f587830072021c01380cd030204a43bb441989fe15fc562848b06f2124434b8bed0cb20e2c5ed830b033e14040e586a50c021064332880b0f1a1f5c5fb8b9a89ff122c1d58a710756167424c8c7914ee13fc280830717b60c2a53bc69f0d4a1aec66f850b026e01c4192898a8af3258448e857911ed19be4208ba71939071e5bd848b071620c453b8a6719c20fc425684df0cde19d463583b30566196c530806f032e071c3ca876f0f6e1fec2d486610d3a006c1df86010bb62d8a670cb7b091612cc53b8a6719c2) (ReplayFast.packedGroup 6 0x33124e5c6b115e22dcc44f406188b21b3403089ca97970b9c674439d873a03b45e747eb801e004c3f549959a42031a1ecc6031329052e0a587af0f7a1ec43c687f3077e0f6423188bd0a361a441f185490b8e2f2c3884c47801e004c00887948857256c4978397029610ac3d647eb80221faa5b7c603127527de2d68b6e885728dc4fb8566854b10ac14540c795321b944c98721018e0a8415282c503652b3e5fe815b8bbe06bc4e140238046056a3d5c101159d15ce32e87aa8ae315cc2b84b1581322c52057c28f015d21461968850805b0b1c0164029943a00a2577cbd115dd2f2e00f8bca864f0c9c69949ef85a627ba3e5c6610f9504a634081288c73197431c4b798cba2de258ac01f1629009e32e802695fb023457e433b8a760cea467c65d119d206632e88188bcb1a042f24a1b8cc2286a3e1c6610f8525ee623897a96571984595466f80de19ba660c49719f1183e2aa860e9403198450049ed8d0227b258dc48916352fe632e8bf88ebf19743af40af88f602ba067c65d019d32fe16e8be495c31964570402b8cba00aa593c4890f8d20962af8824950b1974593441388263382229c2d915090f3622983cc8eab104c3aa40b989a202e264dc99b153225dc64d89928a8b086c11186e30a8a189a653c09901360d6264dc60b03a21642622c60912ed30364b388c9112a25742e48a909803109c2fd49958b9226525ebc4270b051d1e2408746907b06ec41e4bcb96ae2f5a5bfcb7f0d5a2f2c2794bd784da2c52409c2f710252d7617f8812966f0b7c33c43f38772116c1f94b2589ce13bc1c942958932125c15c887305292b16059814d01cd2a064a28905122e23c4580894694db24242e4890a94d323a436788fe931713bc536498585be15c432d47d1921a240460587d112151d3e330874e8ae315d42b88c4e92e724ec4928c1112691e26660858e87272534330854d12d2233444c885f12660e5c1ec8b370a5a14bc3c48787146e271c4e285670f86088c1c9487b85be285c64f8cc7032603e452941c7801e071a439c1930075218651b8a0d16490d3e245834e8d430e3c350476f88c6180c2aa88c9112a216c5f6894b14360efc23a87d516861fc4297852d0c4a087c1338c1a8e471c8c0d846c782f22382333c1c10e51199624c8497188e262a31bc93d123e24342dc88e28c67242430e8c011219178e65f8d2e8b6b1074676447f8a9a242221ec2dd02050ec622a84510712022a1c7c08f011a185a1b1c55510f50a1e30b86a485070a0c1ae41498292215429b8539047a093c5a3863307620a1a127c5e9158905260a4824f10aa007444f424f8292215444f861504ca093a18dc32305de0d8a127c14910aa227c11f85350a7214dc292896b049e2e1418d823c849f24844b5895d12c617443408bed121e26b44bf8ac1103a2d543d787d51956093c47d4025946e28343ef8024849f252c44a885b03be16ac49883bf071e2a5450f84810aa626120a4c1490d62093c34f44358d622dca1bac973115905260a48855049f14dc29c823d956e21920e3c01100261dba0a4cb890cba13ec3548d3b0a4a14dc29c8535047a0a4c18d8665100a202c401880d101e28dc50687df0fae29343e086d517a2071c2d58d190292217c44c895f124625044a68d0711fa147c23a8c0f05a6183c4e9824f1336346c606424f8baa1ffa0a4ccf5004b1a044398ad50ba222cc012841d061a052411083051532082c3c985bd087a170a0e3c65d0cca200c526880b0fae20145068a37171216d40e383ef06ea093c69243ef9a5624aa1bacad5061a3174183431b8a6a14e429b8633010e18d4245865b0c6e0e1c0098ae5085e326c4208978847b34ec29a85250d522e2432e831b0cca20144068a370f4628e43e08bd1047a16ac5e28d1906ea217c44c895f128224444a68d0711fa1b1c251802886eb19743328805146e0fbc5ee423d8cba19944018a4d100a28340e384231a4a34ac69c823d0d0217441cb8b5d12050c6e69d85350a7214dc29286a90c66021c31686351712186424e8107100a202c401880d146e283451c87d7149a1f0469e83d50b560c6c5e283d50916127429a85250cba0dd442788bd111223d44af891b128a2424340831312fe148c2ec85d70dca10d446f84eb096202fc08a88610542072c147859507821b121bacbc50a6a149432e837510be23344918911129a23f4540829d019e329c2e9847f07361dec02e831114d10dd629c853715aa22cc18681a1060e0c142818137085e01c40e4821106e90c6e5e28a37171219744ac896512162304429891d11ee251c5eb8c450cce06b423f85e3063534f62da848b18ba273465b830706161b341a182590a1a01b451e8017081534ee31686a487df22cc28e83ee9a5724e40a5894499cf180430a8011001e004c56e87950f861dba127c94108ea274c4af8ac9119a226442f865d126634ac66e83bf14020e5c2ea852f0b2a093c67386ee9a73052c4a04c9b993601c2350c5390d4134de3eb87f30c162d641218622976722ac28f8092952315344e180930acd056e506868d052e056a21bc49709322a4218dc31b176510d60bc85210a4615244cd879d08ca10dc21a4d3589d62172699c137060d34c6043842e92f3084418242698d2a1a441348979029e113c6804d2f891612ba4b9c09d012e22d41df83e28bcb))))) (q (q (q (ReplayFast.packedGroup 6 0x104c4e8405f83922e240a584fb087e308c204805f1162245449c893d1276250447786030d9e00943f744c3923a1b1c2bc42b7923623d44af895904de1a043018b9680bf07240a5843f0bee0b7c15c8a170986005400c8193056e21ec02f8a530a6e101408b86a50cfa112c69844c38296285c07582df0572072c204843f03ba097435285250832198423a84c10f6227c468c440982960bd4320814b0392102224bc63f174e1e82204cacb0812085c115866a8813285c1858b3f171e102462e41c9829607242cd86ad166d0a662f58b92852b25a4499838d12c907260a582df0572285c0e4855d0abe2a2c672813d0cde342418541c98296285c07582df0572072c0e4865b18a60a642398497052a21cc43d883d0bfe14dc5a386a5189e18042e384c28e1b24f44b989408987130c48f891d0db70e3448944c38cc21f2c3ec87d50de61fc42618b91077e1b6636788ec89e701ac0e1816488572104699807085330b7c32d8c530576125c01c41c98b460bd441c414b829607243a78d248393052c0e4874f05321474300842312d2116435689b5187a14e41c044238c0625920e4c299029607243a78cfe86e332dc10b41c982961d3c21183710fe20a640e4851d07aa23f4689842b12d107260a5842306e21fc43b282990a3a0722215c59b16fd07263a788fd12661b642d088e7085609bc36788110b8e0c341838305027a002c40082c10b0a072458e443786262f8a1a5c5c70f7a1d942a38697061a0d2a211c42305321b6c0a5442382960a6421183d5086e13cc234c2e9178510de17f8475077e198421b87d90de611a22abc4630aad10de1df86610fd5108e14c814b084610da36cc5ff1265155e2f8862488471d3c5ae8422886f1d3c21b87d9146614743bb437182960dc43a78d02835319841e08556808b1b6454c8045035207c21b8c29902960dc436dc74f13190e761df886686e3052c3a782990db6158c3ff88fd06e21f543d782eb0bfe0aec49980eb15b10dc63ea866118da226442f870d0f4a239c50c80cd02f216e428d8371150e0e723ffc7d50e1a19843bb82ff16ba24cc1df87eb9946165a3bbc8e70b7203ac50346db8a3a0a621b8c66107820dc42c744378cc20ba415c843703963152215c96908b21ab461e839307010b164998a1b12c90a660a58299103a10ac48a89030e9e1ddc4a0429988562dbc0a589150856240c3a789410db60b1414c45e18a4614842f842c58a5e14b4189887d1162210c3f588d90ffe23bc162826f0a8617823ffcb5d12e51fae2908313058e05e42f085230be117863118b3d06b110de32d82e9086d0a663a786db122a250418987d50f5e0a6449285e111de1b3c3fc86d50bfe33c236dc9410b9624ea2f0c7d50f5e0a643a789410626178429186da8eef04a449d45e18faa1ebc330826d0bc22e5c325864d0b2213040e580eb13fd1d3e3538a6a8db714840ef89250e1a22c4421899b0db6011c2ff82e911b20aec1638179190910ae49e84590d5a30f43f583938a721a7a0f2c1730a91078e51b8ace82eb16e46458c0e82970e4c54986a70d22171c5c4814b12b2251448d895b0c0619841c6892b106623d436787f10faa22ac2c8414b87261a9c3488b890b8e1a24549814b121618744528837120a240c47f890d0e9e1984480842b11d229a413787f10ff22d5438687d50daa262c2b48ac90ffe2d6446981e503c620440ba8320885718743a789f71201052e1c986a70d22171c54984fb0eee052c48b891f123a1984301874f122610ac4758b2f0f8a271c5ac88ab8396262c2fc874b95a2314a215c91f123a180c3a788331225052e3bb8b890d4e052c4a4894707b2289449389f71501052e3bb8b890e961d943f087f1029610aa419c6a713ed052e353814b11a2290422f8461013a11d445586610a8e150428f8695061a2ce43018b010c462d0c419826d0782017437487990e7610042df82490b221f4c51b8267041e00045484b3991ee0b142bc4a4196ae188430188f691a31a9c4fb883f125a234446bc60310df099c311414b8d4e21bc0a548d18a3e146c23a88ab0cc222b449686030c461884136845f0a822902455c035006200cc661442b97121a9c34a830d085627dc47c82c5035a2bcc3e78751054e262c06688e288571a9c215892f10df14943a7860116711d2e5c486a716aa1e94386874b0faa21bc50e86a70cc22bcc2b38397115622b449688ed005a265c46b81cb05fe0ae2455c39715e627dc450802d13162342437c51f0e962d5434a830d15e623e446288910ace2a441cb88ab125e2ddc47147778d4e24f449d860316be1ddc3f8862113ee21ba5afc7d5126a24ec66a8603124a27dc3bb439387262d7a4c6c51d12210e4e54984fb171625344a0892310be2264466895f12d211d4330854d07262594611898d0c061f843f88c030c461884136826708be2c94297851f14832d0c374805d07821cec3cc84010b7e083c12480010b2229045484b258a3e317a4c6c7d50e961c345aa83d512be25a42a688cd10be25944c68b2f19a60e2c47e802d077216b44738b25192d2e2e549851d122a24e449e8b8b19c11c1e2a686610b221c1c674c54d0cc228042c78c0307820e6a670c5db126a19844c0881d0faa32ac47782e90572072c4cb893a889b0aec22682c0979f04ec2844a9388b21ab461e8a930a72) (q (ReplayFast.packedGroup 6 0x9f413c8ba704ee20940ea433d8012039413d86a30916141c1ff8c23020e202c3f987d7195e1a943008c630d0231a213dc6ab069d039607280091a29039601d80e50d76002434f40e58122122c004850716ce14246808d2f029a02cc1e58b0301ca0494046809106f61a92062c107134a19a2004c00904d214d4292803b09f6031413d8539007614dc06288a30012052429a848b13560cf45ff83a714c2022219ec48b1a0212bc27b80df01ae0c7c453858284f725ac4b1895d1262252c1df855511922fb401287ad0fa613144f08594818b002429a85390a6e149406286b116e61a7456e8c470c0208f61df81ff81e6200c08340c58a7214dc24585bf17fe113c53081ff074e26ac06241ff8a6a14e429b848b03fe196c1be85610336331c16082dd109907fe09b800900760524134853517da14e429b823d18ba331434c81ff08da09ec03841ff87160e943f5836103fd09ee13d833c871304dc0aa8306867b18ec20489868247279c1f24009801214e429b8535067a048c5a38bff074e0ebc2278a61026e01c413b81b9002208542af84ff0b0a0c144c6840884ef1e8400d87fb0f2a30443db420192c6259c4b585cb07ad048e0048d010a6a00ec24584af09ee035c19e89ab0246191c44f4123891626ac6808535007612bc27b80d70246037c092853707a214e404488d107260e2420382390d7601c42db869d037e09dc1b382008c8f14e429b853500262b7462385f58f42281400d43939a02122c25784f701ae02244688392867b002423785350076122c4d5833d07162ffc1d38a610f42006c3fd87b30dc21e5219ec48b1a0212bc27b80df01ae0dbc19e866b0112140c1b8400980762e2429a8b1f0af216fc1c5837d0ac20854182830d0012308c4438ac1020e201451b8a0d0ace20b4340895880132c7c2bc85bf06fa158410a83050336284c0378085089e14d429c85370012276c34c8ba918ba09022dfc03b0a6a122c68084af09ee2b8c09282ba8af314e429b801300221582266c96312ce25742e483d79262252c4b1838d12cd0e4e24583890a06101c55943258c9616fa134c6a904d1030e2e480c3020d09e6192827906b90cf61b786970af219aa14ac1c711460e044dc8bbf020d0a064b1895d0ba225aa0c0c1ad121d052e0bb8352818b0224662403b891600ec29a8c2f138203143e387ab193e315a062c03b0a6a2ac426f848b0cb60e0c68e403b807628ac01d848b02960bac06283a10cb615840ce819b0c8d05fe00582c08297052c35686a70bee00ec274848b0301031601d84e91a5d00ee0a586a700761ab44b4893308c625341df8661018a248c4b28caf052a221c30185550faa308c1c587890fe20e4c01f8d131a2223f413085a305d20adc10481c1050100ee0bf803a8503122c19e417f82961a9c062848b050204f431f83070a6e05fc2278c748727122c27682eb0cfa2d1c25a80d7050100ee0a586ad0d4e122c2fb803b09da0bac0c0c67d010e12ba01dc0c502961ab41c986a7091600ec3e8818105d20adc3528af5071e040c15d42b78a6e14e42fa8d1683030c4c6118181056e2b544bf88e111ee193c1638b68856f207440f8cab0fe623e44768b7d11ed00ee24582df0cb62b4464f819b00760e1c1eb81d90a0e004e29b85390025060626682b6806f003c009803682a306040a884b28bc3118c3dd87ef08ba1524388852f0bc10e4e48f891d0b960e4a515c48b18b128662748a2a8db71ee42a4414b829614dc34f45f989da33621c9c91f072624720a5c14b0d3a2f542fc43098c5e0c222fcc08d06ce096c52a869f0a6a17e233bc4e90b5a19da1c9c6db122d031606283930d5e268c52a49d58b422752062c0c50a6e3332062c0c507261abc66682e50a6a1a744268cfc87271abc1c94a07827627424ffc537198927de678893c93e3096452a49d1811a0dc23fac50307110dc61b8830a870b0e143f5c06d0fe9141600980110fd51096212813706de160c34b83ab14dd10962858385084a2f5a1d8c4511356143c09e808b076108ce5d48305061608cc28249a188120c124c6c841130e17f24bdc5550b7925ce203842e81d302340488c3f036e03a2468c55d0abe0222045c55d0abe022a455cb7510f725ec1d1808a8ebb082c12f46478582002c185444592f201c21e5c63f042a08445d3808882ff196c140855d027a29842058cb702fd08e611c8583084e01c2140c9ab0cb615745458afa8473161c11c858282ff01b41a1405f80be124429a828109c62f9c1e583c90d3e1ab4222887b154618fc1b387eb1356191c0bf42b798460adc4ad417f89c605fc3ae82b9009619c4609487b871e2682140c05f0a6a1244352865b179e0a04433c4510a0d0a0629a869f0d4a0d9c55482b90ce62f9a0a9c28102a5213e429888d11821bba3ffc84f111222f437747eb807a00e426d427f84fe1e960ec82068eef0fec1fc842905151a86350891c8ebb0ba4664474f85d22e8236cc5c907b21b62350c6c717c21522337c19b058119ae34b842f14dd17ae536890c8af3101c53744138922135404a8506881308ec1a1436581fa29ca0bfc2eb17c9054e1b2835f02a605fa030c98f0609017e02f80610d72116461e814b87263312030c05f0d5e1a8434f869d0a6e0d9c3ae405f8296017c21f8d2480bf052c02f86ad187a0e4c03041c98802) (ReplayFast.packedGroup 6 0x14dc29c8011001e005c00d8269001204f45308307081611ac213863d0fd5004629c8537003609a4004803b00220e2c1d68ca5001200441d483a1026214e429b831a802304c429c85370036002401d8bdb0466004c008803d006e05241fb846b00e2070c24585790cb508ce0988d01001225b429a884d05760b041558259060904c629c8537003609a4004803b02620e2c1d68ca500361854132813100120e84044801b0c2a14dc134821503b608ca13fcc4b060d05fe173804904fd058e4528c7f114104c619e8008823f256c46f88f51862204448d40e58b4a297a060c38f0d49006e060832501820cac01d801b12c625744b385c91192225442d848b02fe0af414980c10012047c4b586810c0632243e987ef0c46188460185230a82151c283850918ca0ffc098894b17da0d8c07281a9132e1f843f2821d04862d543728c5f063a154c36280f10692058a00dc0c100360cae00483a90742122c1c0850680370dec060817f0916141c284813b020e20143ef801b00de0cac14d8b7b070325f4352429b87960c1200dc48b0a1204ec28383ff1a0231d4611803b0536101400d83610646216200dcba70f6e125c00d868106c50dee060817f023f00244b6811e864f180c69b820f038d0c9600483ad09161a9432d83b10c2e18fc46843098416071a0bfc0c10012122c283850902761a942288cdf06ce0c2462584b109ba05fa184c48b0182142409d86a50a0e11441b38cdf001213ac1bd40e58d0216ec4db882c8183030424580e50a7200241d68c750a6e331413bc8d10cb5095e12d869c81cb030400483ad1a02122c61a84eb189626ac1b8800901820eb407282591a02095c05882c084af030400483ad0679071e19285c081cb295418440c1838e0304072803b12c6259c3018535001225b463a884d17b625742e4854f113e232427d825712d617dc01287ef0c42116c13b830b060a140c14ac42f108109de108821500e225cc3d942578076227c5768b02818303040e3cbff00120ea41d0838b007603944b1895d0a7214dc53087b306c20c345378c7312d5030601d80e5121e258c4ae89670a9e14d44a5889f119200241ea849d09f6071c4b580c10c02096c5f685e5004a0c143e987ef061a06a45ac8c0318e627b41cd82490e7a1dea060c03b12ce25ac13b803b12ba172412b80c1001109de01d827a81830c9c06042578d02153c52a8a61027a082c1ff83070b860c343f1881f15a9071e01d889f0012122c6978d010bc613ac286876d18021a5c3178a5501622bb2072c5390a6e00241ea803b093a13ec07286010d3209dc12b8013001e00440e3801b0f42030c14a8cbb08be0c0e05089bf0ea9095e00485390a6e122c181825707420ea45ff850d171e0c6e044884106c1095e181853500760024072869904ee14e45ed896d04ae14dc63a884d063621da181c0e504b629540728b8900121a6413b85390a6e14d41c0838b07420ea4227808906c20c344eb8303100a31745e64303984628dc506856718320c0c4ac895b0252246a1c4c4390ea90e06072825b061200221bdc11509610c2624584af1a0213ac625830884ef2af4348869504ee08ec2fd42c592ca153c4af42bd8a96196a072c5390a6e331415e80e510820c14108842a81cb00ec29a848b001234d407285390a6e0ea463a884d140621da15ec2bd058a275c1a7cd3308890cf6680838901810b1616280088607242c4868bb712210b161d4806d09162bd406042bd8076039413dc6bb0d39039613d800910621a5c5378333075203040728d01002a29546728aec84f714d4004848b0bee26bc13d8d351606288c0058aec84f714e429b800901ca09dc2058a6f14c20d84044427789160ea421385e30a19039600b83a10181025616e82ba808724ac50089448013002401d848b01ca24c44b1804312d61a0404a89cb12ce172c5be87ef0fbe2e8c1b141c3838617b42c5409584f6010c00482770916141c284863f012a04ec56d84da84f7039401d80430402002424585090276345445186130d49010e07280090076122c1a786a90a1209ec49080430826138408fc48b0a0e142409b811f0d4a2c0c66f8c4b1a01010e498896712c6180c2318555119222542458bed12960f5c1df8cd50b9e17343c487d90faa1e3c3e087f107be3444689838b04ce2c545728d010a921174625852f020a010a13bc03b10b108e630a8613027633120f3c947125a1f0c4ac41b9858a2532072c0090916141c284809503ce039426d80b702d62b5c55140e58076079c0a4848b00121424283813701ca122c6358c9514ee0c7c2af81b90b09039624580090a0e0394284813b16f604dc31f803b03ce05245728277063e340425782390b16312c0928a8b10e60af213bc1e704d2122c004850701ca142409d8b7b0c7e1a9432e86010c26339c00881c707021f4c64487a083cf039424580090a0e025428481e709b605ac18186cc83cf079c072848b0012141c284863f02762dec13b801106071144352423786de01c434b82370b09079e00480e509161424283863f026e04ec08f8b7b060a29bc2028add188e00442fa411f8606079c34b40e58012024404680e5023e2a8c34f827986ce096c0eacb810609047e24580090a0e02445b3803b15ca039413d86a30a1218fc09b83cb067a234468084af0472312c2db8125023e))) (q (q (ReplayFast.packedGroup 6 0x223c2a588d105860b740e588f7014e130c47086c7034a03bc6268c9a81e714d45f6800f001214e429b852502622fac0838803149a130407580f2826314d45f685250262065e23a81071006293426080eb10161f5c1194175827a295451186bb134504c6090853517da003c00485370a4a180c0ff83b9077e249408381259016200c40787d7149a1b544cb81cb158e072c239865b05720b045658a8b05ba02c427a804b13ee1ddc18685750569048629a8bed001214945c48107100a202c4068a370fe61f5c3e08bd10242211c49a89471292289448b894516d60f6428f8b0b0186300c2e4839108be188c1e2826d0f01048600485250a6a041c4018a4d17da003c149823f0a6e024c0748c5b01460ee407582bb15960b742d884f500961dda079c86505821aec12c8b0281cf068401b853700120cbc5118acd15ea0abc34b813701ce049409082a507e903a6083880b0fae1fcc4028a371276245449e89390b922fe45478603132e33a436786230aa61dec13687228127041c40687c117a2200c526880b0fae1fcc4028a370cbe0fbc0cb8a4b0026316c28f8ac91722172430189970d9e188c2a9808784da1d22007c00f12c6243c490803712ce180c2aa8009127e149429a894b0a3e11d45f6823f09f62d0c00d8001026205d447280bd0cb603dc468401b8f5a1f4c01e8c0e8003259c4ae85c90c06232442d8a370fbe303414e8ac90002017437487990e76083c00d400f8a6a003c1ea80090a4a13ec0438093127a252448f890d14f6200c52681c88127002429a8bed0a4a041c40588030fae29340498903121618744828bf713c2028a049c0090a4a14d40838803149a13ec00783d5010e024c49d81c9128d02f632d88d113e20b02049c0090a4a14d4083880d0f822f44519880b0fae1fcc40287df14722834517803709f6003c1ea80870ac62fb411f80e903ce211c4408a25122e15544cb8b0b0592147c09481cb129a29ac34c89ab012602f42dc88db01e6080411c845f03861522079c107100a1e8c1b480f301ee022211cc3c50efe1e1436581730a922ff41a58a74817b041c4028a390fbe202c3f985550592147c049803713561e8c07580bd01e70da41b580f2817b03ac0e585550179024e0e5864d0126171c2e685cf0d2e2a641868d2117f5079e004853517da13ec292800f07aa079c043423393ba265a0f3c1e701d102f605e82018c9e0a3c1468093132617345ec40bd806e196c468813d060e02f418680bf0c71079e0838803149a14940e4c0a3006e04c609889de8387189410f834d0a362652098c25914aa09da079c089094a04f44ba40e980121494083880d0f822f444018a4d10161f5c4028a0d0a6a13ec421887d126a2454094899716160f0c4a080c783962b1c083880b0fae180c0d482c90fe620143ef8a390caa031c18881470c71031e32686030592031c31184c906c609b42308ae8818f171c2e685cf0d2e2a641868d210e8d024e31185bd04c21d72043cbed0023041c40687c117a2200c526880b0fae201451c87a3146e2e2411f8087127a224442b8beb1292258448f890d12b6147c28d84c113a60b2414e8aef01d600444718bcb11f1021e083880d0f822f444018a4d10161f5c3f98805146e2e2401d8903121621c441b861d14da23fc48489050c66164460181a901e6147c1e180a304da17c42a98a9901e2264a01dc107101a1f045e88803149a201451b803b1276214c446894712b2147428f847518b6028c0ad83c30a360f0454c884f0d0e03c465089928077041c40687c117a2200c526880b0fae1fcc4028a37005200ec4a280a3007b27844cb403b820e202c3eb8805146e1724547829d159215bc1c8803b144a2c2c061851f08be2a643be83c480772fe40d38107100a28dc2e4856f15920a745478803149a1f7c23a8c7d18b6028c28f8093153203c438c87931836083c302801a805324d448a8939059217245798bf90ebe180c0d38706802306b401484a316f1003e11f85350012003c300869904b6004438682010a3a30da008cbed09f60c14008830d14de13345c48107082220144058a3714721f7c3c687d706ea197c60581e70b22010c2c782c900263484525829d0a3e2a6438c8793041e0bec00dc1c7071221aa008ca310609003e01b80090a6a14dc292800f17da004400b813d14aa29842058cfb060e082c1ff8411084e0c3432d8af50a96158c2c5801b1001004601b80110cb500de28089b1187d004629a8bed0a6e1a7435d846f001214e429284fb0a9623442668107100a202c4018a370fbe1e343eb8a4d06ea302c0cb83ef0026147c0088a6f0d1e00dc33589730a0626c4044403786fa0ed2008ca4b053a2b2454c87930e321f5c671869706c2171c04485670ad22a5c5488369034e249c497847b03920c9a007c27b001e16bc2db80e91355003e23780090a6a149461f800f010e0044208842f07fe140c185820b060e0c3432d854b0b5e2fb42db85630037006c498896312ce24843b7893e8037041c402880b100628e43ef87f30f1a1f5c52683750cbe302c0cb82c90026147c44780eb181e211c4408927129228944cb8b0b08c6171469083bb043e193c0634013926a24f466a8924802329bc1a7400f8d3a1a3c699836f0b5d002624580090a12006c11c86a5001300440078009075a1d2a007c01118ea) (ReplayFast.packedGroup 6 0x180c40588030fe61f5c52689d3007a010c0514025820e20143d18a1d10161f5c3018997004a2c8c48d4025820e202c3f98c81100a28dc5fc85c91592188c0f0821b0a3e1d0a00dc2b9087a0b02008c01d047e0234048800f09f600444b3896301d2243c00086a506ce096c52a88d101d2258c464889509762fb411f8091003614bc296807f0dda1d6c012890f068e23ec63b826f0c06232442d851f068a0ae41828301061a29bc082835108221d9439687d514360112012c963018e1dbc498401b94aa2344074890f12c6155430188c9112a0d1c23a823f01222d0c55683c31262031c47d826f18ee009403f875b068a0c14160830d01d6006c1a84025868e31dc1378173060a0b0418680eb06b2006e3b08c0e8003259c30188c9112a216c4ae85c9000214bc296897703c61fbc310862304da2c92000c55512ce180c23a84bb17da2d0c00d851f00010046008800f0d4a096c52a88d11606180400e847509762fb411f809109f6041c402880b1006203c3d187d7149a287463e80250352024c4628961121a14bc296855517ee286c28f86e70b1e24bc38b84bd018e04cc057815f11f1024e23a81071006293463e880f0daa202c3f984bb047e02340488c81012614bc296807f0eb60c141a2830b061a31745da4093820e202c3f98c810fae11d44018a4d18fa20143d18a1d047e15544e980438a5e25dc2a0821f17f900ee3678cb10b9e317a012c4bb17da007423a81071006293400884c101d602340488cc10179004600e834708ea12ec5f68009047e023404884fb1712041c402880b100628dc3d187f30fae293450e8c7d004a18041b3825b1606295400889d30b1e0ee401d82b905820c2c0818c5d023a046c2d8877717221b64021403b918225844ac890b0a5e2b3c4bb4037820e203c36a880b0fe6201451b8bf9159e15140d84025801e1a92008c4bb047e024c1ea8010803b12ec5f68009047e24fc0128915003a07a449d80371279009611f800910fa22c4012852d0a5e01fc3ad893f001e04c4073803a81d30cbc14d40e7801224ec098893d047e02440838a05101e249436a86a504b6295446880c711de0c141a28120818f1694212403b927624f4301893f068e12ec5f68939020e03a45fc85c910162c040d380c50fe61f5c3834025801224fc25d8bed047e003c098802501ce2452012c009097624fc0078131127a24ec30181ff004a2fb411f84fb068e00ec1a383c3077204c449e887d1162210c49f84bb0122041c4058803024a1f5c5268903018e265a01dc93f09762fb401d41318c2a269a01dc4bb012624f407483d50075003e007853913fd04861868b08801f002402f800f001204c40908c428263002429a8131001e04846924131801e10d429a8bed0012003c11f852501ce04c420c81971a3104c600781218d560ca412b830481cf0d1c00484fb108622c449d8b9f127a180c0ff83c3078200dc0f48941020e1a042e58805101628343ef87f30a462edc2dd8d0d0a42087457440378c0624e408385c917f220144058a370fe61f5c5478623132e33a410d81e10ef209c2012c93b127a2494301823c801f003c22c800f001200746218009001e007429a8d250012003c00e812107aa14d45f681490c32149427d803701ce041c0798475171220144058803101a28dc3d18a15149a1f0450e8c5b014631f40988d1917a200945ee413181d608fc4b2892312be147c1e18ac9111e0aec16088fd05860b740e5826315de239a079c8b112762e7c4a08939020e009440240e781e6234414c84f3085500de01b8bcd14420b0c15b40378012149400786190a6a2fb400e81310a3a14d45f6800f003a00242928619026220143d18a1d1006293462d847518fa20343e08bd1014603ac1dc8a3702420f5411f89651222248c28f83c302ea257c29b81c9006e33ac07382c1011209641d187f5061505d6564829d00ba266c3cf897708ca0792098c843116221f449d8b9f122a240c4a08313059229ec3408819100a200c40785d90bae28e452686d50a461b243748a990e021d140988657097e0a3c14683c1132504c632a84810e8e0a7c15081a301a205e41394121801e04842f78131105e002400781210bde14d469281310242003c2f785350a4a11d40838803149a05d2098c0370242002400785ef0a6a149427d893f116224d449d8b9f124a25043fe810701d6201401280bd1271048600785350a4a0024090801d105e0024007801d0a6a14dc69280e7001e14d430a81c302622f320e1c00f0012007429285350242200c52681c28393039c46841c38a6a149423a81758a3a3372098c1d9147904865f6893f126a2e7c48a892512061ff41df8a7b01d6202c3eb8b4a81e7185409e8a55060e094c420846b0c76109c53040e7802e04f400e8762801f002402f800e814f32b4388400f814e00dc007853901ce196c0ba88a681cf14940048535129624fc23a896712c6180c2aa8b4307722fb400d8a37155a24c44ae85c90a3a19a42b4896b0716039a053c53517da003c0048525014e251c4a48a25122e041c4058a2f0fe61f5c4cb81cb1a4a2b2c15c88f105861b3c1a58cb0814f003c090853517da002429c85370a4a03cc49d810710a622344608961123a11d44058803101a203c50a87d7149a1f0436a84c118b6147c07583c30782330432d82bb0582)) (q (ReplayFast.packedGroup 6 0x22c04980dd0226010c19c8cb303fa0d72021c08b003616b45f6800101d6010a049c08b003616b45f6800101d6114c021408b85f203844618d3481132e544ab40878da2028a021c043020e200c5268087126a33cc49b4043908a24fa01cc47708ea250a00dc0f900360be402480890086022c36683c701ee00e2045c2f90092024a044c01b05f2012406a80dd0226022c672808907f20f1c366809384fa1e92045c01900710226672839f066a0a0c038401b8232139408b82f906460ab4183835d169205ac0f9801a810f2e54288895680870be4024880907f60fe40be8429066a2c5c0384039807200de0da81d7040900a607182f709da22fc09740138e76083a008c7190431003e2eb85d90dc9002647582d711a90006004805f001e0044000849110ce1a92008c00109220044007863f179e1412000c013000200a2009c00900023494009800f0d3e1ac4352838f000218fc39c81cb0c0200dc083800f0c7e004435286170116072c300865d001220144058a0d0fae00f43e5859110f6192c6828baa807b19745fb8964806f19745c48aaa805b202c3eb859080270004009802992d600245c2401380120004008800f09f61a94300869f0d7618b43098cc5140e04ec009801906160e1419683d3032a06640ce808702ca0ae427a80f305860b6c4b7804b10160dfc3eb851d0371004e09d83068003003c59180130012004400786a516a20e3c073890f050e112c228860112ce24fc4a5847512422fb427d8001017a1964332850b026e0dbc335869707162d1c53785850756064c49882c1077e118c07588348003259c4b1894b1192216c5f684cd12ba00041ea85c91602099c69b88fb0c461c3c3a687f1005a1f54472899705ce328a009c00f002600dc01e802916a2252201ecb51123d00de5a889608053004c0078bed005226a4047800900221a9430084550896039c4868a7b101620343eb8a330012286c5fb892f03960ae416080eb0c6e0b9c08d811d07f60fd45a385b08053003c00886a516a2185a012c1430f15004e30c8bed0022003c00486a50c020e3c30b84550896039c0098905126a245c4a388bb101620343eb8a3317ee072c15c82c101d616e446d82e70236047454088f101d227ba009c0090022186400786a50c2e10c43008bed020e202c40187f30fae29346408013122a21d441d891d0cbe00f405180250112010c30788ea804b041c4058025024a246a009c00917da004430c800f0d4a0e3c0738601020e202c3eb81a90fe6320440287a30c2e10c422584510d1213ec009893b10a6223448582c90a3e031c04985c700521a5c3358a6f08220eac2ab892c8053041c402851f111a214c40587d7146e2e244ac815b0a36326c54c828f0d0e233a009c00917da004430c800f0d4a0e3c0738601020e202c3eb87f31902200c52686170862112c22a845109f615544cb8ce303960ae416082c301d613c400980c7014600a460580370112010c30788e8806f041c40587d70aaa338c4cb87f31902201451b8a6d12121b3c69b8553006e25da014c10710161f5c2aa8ce30fe602540d48c81100a1e8c407851f0126173464d8a990e2a02ba009c009020e202c3eb8805146e18640078013120600a405e84990242040a05ec65b017a143a014c7d70fe600a449c81258b9234da090c11b023a03a61fd8b4707e9039e1978b03144604dc09e801b19660664064c22b042d02262d28088818f288440786d5100629342978173014603ac0ae8c4905820d4c1868baa817b04f404540af8a3e04cc057409584da173c31140378e3e00da044c6a508a218fc285808b0111024e6408a1d0c46188420d85f0811322ac09b836e810f03e404a403b8b9e09ac311401d8df21af2008c00900be0234048800f00221a7c13c86a480230044007869f0d4a185435d4011803a003c09889670022252c004893f1192225404680910c7e03a459189630d4a243c490855506ce096c18282c1061a03ac07e8b4d11ca229c2dc895d0e16172451b8a3910d62ecc2b4401d801e345400e8011011a024400780091a4a2a8c34f836704b6075435d401d801e1974008823f011a024400480e9164604c400e86a50c020d9c12d829b06160ae41608a55061a0ccc19882c301d6225c044818512de2014405880d101e28dc3ef87f30fae28cc36a803b09222d3407e85071356152c01083b70c6e0c041ff85911902077c0e98727010e246c0f188fe810f1c9404385b9159e237a043c7f3121229b4319826d064d00ee11f808d0122211c4408947122e252462e8cef11e205dc0b9803a803b002400780e902622c8c32e8011047e02340488843116224d449d8b9f1206245449e8aa3059222ec301836704b62014405880d101e28e43eb8a330daa163c5fb83b9137a03ac07e82b9060a2364180830d14de05e406481df1a4210440438358802300240088c43001e34540048011003a12ec5f6823f1a32348c23a81071006293440587d70aaa274c3018475020e200c5268c7d100a1e8c50e880b0fae1fcc6408043007a130200ec011001e002427d89411a2a0072022c165037e01c200ec93b0d0222c4421893d020e172c3018805101628343ef87f30fae324c1b186230c4206a42908523043a10cc5744011801e04c4008801d08ea12ec5f6823f164622a443a883b1242247c48e81070aaa) (ReplayFast.packedGroup 6 0x75445482c9114a0b5465f889c83ab101c4668cdb02c7026404e83d10a91054619d826082872c4c55b405f8b4a20e2014c0291192050c45482d30cda054401488c9028622a4169805f118a101c46681df1016203c50a86d502c617a4546830d194d054602f88c5080e17bc4664143880e233402f81f9118904ee45880f78a22052202fc05f0137101c466405f8052232404d809d00be22a435584f9114a0b344b7880b0fe62a94312405f8d12017c07b802911920b4c08cca15185903de452802911920b4c60f81a1005223241698097013225bc1e9880d061a28cc15a82af017e0fba02fc02911920b4c039807500a6015404d8099013a22ec405880f07ae1fcc36a81ad0c4a2d5c1ab86030bce0d143ac87e6805300a4458805f0a2222e2014c14905fa22b420388cd026623140ef809b013a03dc014889d028622d426f848903aa22a41cf87f707fd00a602784ed03aa00a207bc8a501ee22741658118823712242768bf1162205a40a840f785fa22b408d88b501ee0dd208dc2fd115a025c04e811b07c60ee457f411b813202743c687bf0a9214945f8411985fa22b420388cd0266231404b8099113a050c45a84df02320a1408d879101d604ea17ec407119a04cc1958407119a1a9c0a48133118a077c64087f10e5a10244c5889d0a2222c42748a3b07660bf40b1440993aa144445844078a2a0522142cc8f050a0dd2202c313194d0ffe195862481630b7c0588a5687f70e8425743f98a4e2f421f7c11105ba22721ecc3a909710f5e4b789e5183d0f4e4b78a2d194d0f465a287bc8797153457543c78b460d2a1dbc9530a3224f20a2c0bf093a11cc59080ab07160eb425980d11252041454284f7101612ec3c68487000a05140d943b58e5e2462073c51701da039a1b6c83d0aba0352061c45f0c0a030a065c54f0dd21b9439d86c506da032c2e18607041d0ec606b84b48757254428c893a874705e4168810e873f0b44020817908c628cc3c78111180a02fc569432b8c022624195439d92b2180c4ad402985ee00a21afc60312590cae1af832b07390d7e1ce860306bd0e76211896884ef09dc54a4393989604ba1c4c52703c907161d685a109d20ff41fc844703890cde2af833684a70d04418836f0be6038c64e82530cb50e1664c8cd48703182c622437f81761daa1bdc8dd019a24da077c47d0a6603bc26042bd85ba1d9a141c2bd050602f40b6844c86bf000443f435d81ae04aa1a9c6890002145409b42bd88b20af45b68cc4869f0004063434d80be031a014c0e109da00a466842d990a20b6415d8983054b0a940b58014854b342c0b58016851708cc61a417d89ce05f20e2c3ad054a0a2c524858b00de0712074c3fd07f2111c15280e914910d2e41c8667107a0cde2ae806485db1ee446342858716046211ec4ef0479091e22182470dd9059e14286b114060d2c1768167066d0d2e170835e8693041c4d2886a86830d040dd80da861f177c18781af1951060e17384e503050cfe06d865a81cf338c64d405b80b6039a05bc001016d0a6e330829a818305b4060433d8a9e0f6209cc13913a104fe2468c3281b7123409f406581b6019209cc13900c903fe07f806481af035c03240d581aa019205dc0bb00c904fe2478064816702cc0324017802e04fa00ac015027d040e00a810286730b4466b4335809225c2198c9570a4e2532196c92302f2239a079c6970b160c3407943278a4e0c9a0bec0fd05d6013c410817d18110cae28a83278002254a008c0110ee10c960bb85488263137c098431d80da26bc693431b80020c6c15b40a784de17240538b2e856f220c15b8964863704cc35380b78d3e1a7422b838f0c2e219412d830506160ccc05b813e85fb0bf416582c711d50bf647f82d111d10bee3428960857b14ec34d42b78d0a255a156c6a7018d0a764bd893a85370efc5a08a94853323b454a88f0850733140498615136909e6357869c82a702340a942778de62034083427180022f22136c5a30d7d07162af81c481bb037416e82b084d70c1c56282b084d3138c60a42638d3e1a741c7826188ae024a12bc17909fa1522129c57b096d034e08781110152034a11fc4950926019211ec2fd13f1039e0ad85df01cd045e3de87af14b633ca06cc0d900c902c641e82b30576045c0588ce514ca2a2c1d385868473139c33a84df14a60aec2bf84cb1309007632e801c8467123c24680650cb203961d680e48457253c10ec95117f2254a100c4b9096e122427b41ff85fa139c33f41fd927e14644aa41f3949e25ba0f3c6af13c507960008918830701245f780fd119605a40c141e396de24f20eac2f113f1072644d8776838724ac2e4892c83732ebc49c41a38d0a31ea0cbc1bd067e15b2043c087144105f617b8be482eb055c2594149800222e20a1c0f7073904f6363891c82771bd408741338d66208a01cc001026600e449a4137929e255c2e88950826700e45ce41318b5227d2097ccb709420c1a090c6a7024104966148ab08237137c244811a8243137c174867a823732444e04119891212ba089c5dd161d03de3c38a4d118d03ce0d082a681d3196462c40e79386188c2a9821b03c22b7a063cb9512ae14444a040bd82de024a057c54d1365006e00d8a028127000429f401b81fa006a045c17d1011010e4b3899712c5006e00d82f901ee)))) (q (q (q (ReplayFast.packedGroup 6 0x172c49b838d09be250a0f3c5a103cd0fe635a895487e31b6c54a43ef8122023404943e197ee1f2c4a343d7861609641b843b3875a1a4c61a42f789da0bdc1d943d38f2602621e8c5c91235090e077800483f3090c0fc425788c6095a1e3c53b164d06d60da8728878b019425943b381c2217455f80da864f0c9c4a4412b81c20bcc27580491a6a230c09543b181c20bcc53f438985ea0f1a1a5c59f05b60d2a0e0c1c10b4a30e21c0cc790cd90dd61d68c6486db167461c43658fe21ef450482fd0e210c86182830700160b045d5825917750bf60b981f281e30434078811685df0ea463242ed9606241a06ac55d0abe035202fc2db0b4a0db402f42e18466107a165c96b15aa2572159c9ab02710a161b4806484eb03f45e5853c84db182c43742698bb2175c04c42479296149c0008954847b2a54494414b8622052a073c90508fa241a065c10d0131001600280e6805f001401780ca847300bc002838084370014017824680b7001402d4113800a044a101c00515bd00960178024801f001400741ff800a00bc2f041f9800a1d0a0f9c02f000a17c2011c005004507b60178aee83ab00141904167805e120a033c02f000a019a0b1c0050405057e0028bfc82a700bc62f4007805e001a09dc02f0d81048e01786c4822f00bc4c9410f805e00144bb410d800a00bc376407f805e001403f4105800a1b22066c0050dd10176002805c81530014372409d800a266a04cc0051531025e002815e80f70e2448b407992ba22cc4b1403582da0982019c2e7057100c61cf8730805f00cc01a809d110202a403c807b0c8a025c134802f0cf2166c4488bd30f0e271c087402f80f202a404e8881012e09a443c874f10da30844348001110a00bc018803505ca21d41d1870f0f1a14441f0887d071620aa04bc079013a220403d8001110a19243228889013221b404b82c305be21c40d68c830a221cac43e84df09122bda04bc0790002221404e88810152025a04cc07900022214054809d11020ba404bca0b0a2221f203dc09700f202a404e8881006600bc67187d30fb628dc399807b11120334082886d0132320c59d82cb10ea07fc434410599c601ec44487d90f1e01e4054809d11020ba45d28879013a220403c80a9005e00d45058c2710f9033603c887119c601ec44487d3146e02a404e888105be28ec0828a0b09c6068443e89c510f101ee3ed8733013a220403c80a9006600bc03d887104da21b406681ed0342041652282df1416294a066c0a9013a220403c82c30cf208e433d407b8fb61f64519807b10fa01e4054809d110200bc0188c210e9e21a443680cd021901ee3998079015202744408033005e2fd4505859b0b460b0c448886d0dae0b9443a4079813a220403c8869188201e44348895013a220443a8117059232fc4384079912a048c09d807910ea00bc0188179146a25ba03cc123068e04ec03c810510d901e609186190cba01ec03c8033005e00d40f9896f101628543eb81ef0b2a165c10d82750aaa18443f48740820b02a40918105013a2204170815302930cec34f413b820a0b3c16a82d710e221d40b3886c824719744488107006a048a08cc3230d3e0fc419d40f585ce0d92054c0f50152225432e80350232048e40587d71616223208cc0a9020e225207ac0f50d62224207bc1190dad03d643a80f710e202a444a809d110203d40548117912a197408b40f585aa03d207bc0a9112a197407b88750592045e4b7880b0fae025c67140f78002221435580f6821f0cac2c940f78a2a2262054c0a90d4e226207accbf10d102a6000851511090276000888508fa19840198031006a149c26387b10fae025c2ca409b8fae166204cc09911222224019802f10da16cc59d8c8315e60b2c43a85db10d208f444c409991121534019802f0b4e16a443c886d1676320c16581ad10ea271435c8c3a812f155444640778abe15741d8407592a604cc4aa401f800a007c36e80468053001400f802f0ddd001604d8149027601d445a8005119200a445086a70cee22b417683f880eb00144648029114204ec090809a80e7180c26440558cb208fc0c9858480a712dc1d78417056901462e484c88037190406d400583aa22a400288a5022e00a44508097013225bc0b1880d101e14941428a330daa22d46538405061a233418388af18962274087811101d603344588489096e12cc34b865b09b60fa404240058052228403b807500e601540288053000a02a4454801b115a03d43ff809d05de22c207ac029114202a45cc88a88153001408b866d101e1b54653830d057a04ea002c117113a026404b80291142001445e8667017e291a002c89d0526045c04b80730132014400288ad03f2027425d896f101a28cc088810f01a602a441480f4800b227401488a105b6045c32e809701320f5407b896f000a2014405880d116a28dc3eb8a330222043c0548122800b0a4c08b865d0052025c03a8055013201444b7854d100a202c4068a370fae28cc08880d3017e1bec38082b30e261cdc0d0856b073600141e081d3143d0a162938148824701cc029807700522284075829310c6209c25d80f513f61c1438481cb0e3e309439f8a1f078a00141b581b10ad5027608b8097013a0e5c091896e83f3045c1ba878d1859045e161865d013202740a481f9116a149c08b854883f3) (ReplayFast.packedGroup 6 0x344b78803149a202c3eb815708e6254432e84c1097e03ac5418907058201740e5899712a5067e0cf8b071231067e52e8953006225541268805146e055c32c8951093a19740cf824d14ba0b1c53e8195032608da163c9530062255440587d70fe6055c4a882c70b8e335468f892901ca23ca163c03112aa254c4028a3702ae19644a8849d0cba067e4a7822b0b92030c54781a110161f5c40287df0c062fdc66a81cb06060c240cf42ad829e0052141c6a9045508de04d82c0837f072c599417d865e00c44aa856d034208aa0bdc0db07f60a0a0a1c5a5037d035e06b8065060104c606d83fb046d045616e8a23158a2b32074c305016305f4185408b89021be2044c24b010716f40e3855b082a10ec011c3d3080100360188955001a23cc169891900460c8c011803112aa003447982d711ba1a2415e8088801b02c401889550116254c0838805146e2834006808311b9003601182c307621d9c321894f061a06842ed800c8117008c018895505860d2c4a78107100a21844a8408380460b0c018895505aa24645cc86f7129e06841e54023858600c44aa890705920b3416788f311ba2e5444180311232241c4aa814307aa13ac04580e90106254c08a85a5129e04c42ed865d020e03145758805035e008a08ac4eb011603a408a408389d616ac04140e982f603a20a1c919055a254c358814305750ab65f28943006225544948a0512a10936018810712a904c62a6828b129d026e182830b06660a9202ec94301361a94292805c8137250c0188955052602f434f8b51077e1ac43158957056e24a448c8313059220645ca8353075a2cb40988659072612da02ec265123200c44aa8a7b101a1f044028a0d0c322544425869d0d52255c15b852312fe2e5429085c706a6176402e879f077e0f0c4948465026215240bc88dc80c700c44aa89510cba212c292852f0a5a1a9434f8b510c021ac44ab82b712320c4c0318555059229ec2b9810f1016093404d429b97622062072c55f01c907fe4d681fe8507036c25784b307520364038423781b60f1206fc13f096612bc06b80df075e157c11b413189d604c205ec61304c202f40b68afd133e0b02004cc79001105661a8815906b109f65db83aa848b09141ac4279997e250a03fc07f161903ce25b80bf01e505fe1b780df0971020e041817f1989060e0c180f581ea08fa118c4dd16b508961c984b2837f06fc61c412382461e5a0a4cb730291081e13c86af05ca1a7c15c82bb08ae100a020c0410745081600082b683ff25ac4b189670aaa180c4fe41e787de1a920e2c55d0926196a0bec14f054903c6083880b018a34dc20e839b01e21dc20b4c3af1641022e06f808a829712e405f86590b121a5c0d0830d1575001e329828d051e15ac0038cbc82630eb459680778cb201da096c2a50575049632c84b281170be40454121800e1dea08cc6850c060d8c4bd86230022028208ac04905ce020c66281d9040e09f408a8cd081d303e419a408380920b9c074807101060e8408c81d718a20d7208cc2050462081a074c3a908ce0ff203ac89b017a024c0b4812c80c70b244b7880f0a42148c2a186d5013a00d618a8225103100c601a895712a2046c4a98031129e01d4479806312320cac580843f120d018e01a80e912ad00d608d89530062253c2ed807511e625441958063120e00d448c86cf0fde0b7c430403580c6241c17886af13061a7c08c803504f1018e08d832b12a2254c018894f00ea23cc59787c5133a1f7440f8b8d00c62eda08dc6ad05061a7a074c66307f101d608d8075106624a203ac11b0cc600c44a780e9126e01d419e89508237031c074c0e911ba12a42d489530062253c2a682ff029617e435389570bb6046c361880712861fc43e4882a823703a446e84a90b520caa074c031129e1534074867712520ba45b88a0b12a6250c19586c30062253c2e385db0d22255a074c6ad01d2241c17a814b0242250c353811b12ad0486018894f05ea052c09081311056255c4a9838b08c6176c3348acb0f9a0cec3c7812481d303a44a18031129e212c2a686ad12a61a9c35789571232176c0bc82e9029607fc3618a0d0c020ae44c086a503961934292829a81d304844158a9d12ae0e2c05f80e90062253c2ed86690f9e26743578751103e24644c082c70626193c150414b8cc624a45b28cc8823700c44a789530a9a176c19586c281d31ab44a9404f8296054a018c1e700621abc48c403183ce198c356804f120e00c449485a1102605f4025811b16ca0eb4074417d809e241c018892903ce1a9c4ab8a190163147449b4031809e241c08d838903ce1ab44a9804f120e046c353895711e600c43388571166a250c1c289508063013c483811b05ee237447981e70d5a254c16f80b1107a068406d80310c3d046e15681e6809f0c6c0f386a70766250c0638347009e237414981e70d5a254c35389570912137c23488f3009610dc0e28769073e24a2027c5ff09ce11a4027811b02f90ece1da89370976079c356866306560ffc4948b650b42205455a83b287ff079c356895308c61a9c4ab83131332172c4a843b583ce1a9c28e895686cf20045cd41e78d3e25440f389190e9e23cc34e84570506254c05b838f12ae0d9c65a8c9f120d0a0e34e845708b20a0a0f3c1e712520d1c4a883b513b2298c4a989570a3a)) (q (ReplayFast.packedGroup 6 0x212c65f894313a60aec07580a30a86048c1ac894f061a026a013c0270cb603d40688957000600c44aa8013123201f449b85ef12a6041c4018a4d10161f5c3f982dd0c9a192c425894313a60aec0758b2b014624a4091805f129d009e018895500262464001807d126e03444ab85ef12a6041c4018a4d10161f5c3f980bf0c9a009c16e864b0cba212c06a894f072e24a40c1894313a6048c52d84c08247147c28d85410a5e07cc31386250bbe057c11c407d81a2255c129807c80a712dc02983af0b02349a06ec09d15f103464418002811718243d4406782c60a3c045400d8062255400988bb1231000e03380c70006241c006894f00d2196c0578337096d02be19b857b18dd02b626e8c60813703741b7869680cf000c483800d129e00c44aa801312320cbc55e82530d52254c18380ab158a237408386670c522b3440588f30342285419c803583960b040408023838a342a006c00d0046031a006c003120e0cbc00685c7151a254c2e48950801b008c49b803112aa004c48c800d11ba2abc40786d5101a28cc4028a3702f20b540018907109617bc01a81a10dc60ad405f810b0136159c1cc8391093e197437c818b015a147c0338202813719442b28026806b00c410e8954801b00c44aa8023126e000c4838035001a041c28e88051016203c4ab87f30daa0cbc04d80af05e623cc06885ef12a50346018895500262464425826f0d9e2d5c584835902b209440bb82ed02a6082c0d58226815f00c44aa8563055e0684141869481570b7406e812d060d026e018895505860abc0d080ae801b0034011803112aa24dc0838803149a000c483808385ba09e4018895505760ae407581cb01462a84599400d8006241c0068a5112ad00d60118b9512ae0c3401889550ac61a543548035044208aa01ac003004624dc28d851f10960752011c03112aa000c48380690136255c006896f100a28dc01180e1006a0c3415a81a115a627a201ac03112aa026c4ab800d12de20145068563026e1a32011c03112aa026c4ab800d0ac6237401181371031008e00989190136255c0188955001a25bc40786d502f200d440687c11466201451b80830006241c24e884b061a0c5c2a685210d1602a405785670eea068401182b5050a0e6a011c03107aa01a40098919071612dc57280bf01c2008c0328b3511ba03ac1c181790222136c1ee8a588107158c034809b026e2544001890712ae00340418805101a28dc519886b071612dc01180eb0cde196a034c06901b5026e2b18003120e01f62f7832f060a0c1c0be898f159a030439a40238026246405f80e115862372007c41d0735000e0078957002624640188955059219744a88555000629744a9896f0c0617242e688051016253c3ef87d71616265c0e58023111611cc16089ab0cb6026c2ae8d0b01fe010665b8371170e079a011c84b051a0a3c160809b0416171421c837302461002001c013123200c44aa82c91096000c147804114ba254a001c013123200c44aa82c9109629744a9896f1116180c0398041100a202c230845f000602ac3ef87f30c720d8c04a8311004501062aa865d12de180c03988051016118422f87df0fae0d8c2de8b0b132e0dcc200818d0245003e4a88083002624640188955100a2834290884b0a4625fc2ec80cd0e8a003c37f82690e362e541898129101e1b5440687c11466202c3eb8a39093a0b2432e8145053e0a9c14780d102f22f04139860f068a01f40b0815d008207b20a2c84b006225540098919100a2834291897f001e1c8437f85210bb20274094895304d2171c40786d510161f5c40183130376253c2aa8b95059219740d08145051a0a3c0d981170c1e0db449483bb0b1e1e0c30681e102b2043a0a2c94f172a004c48c831300622554164865d0cae051431c41bb95aa283c04140138026255c0dd86ab0d3a1a7c19d825b19ed06ee009895703761adc1948b510d3a2ef413041bb8026255c35582628027004c0dd417b89d605ea0ddc953033e1ac413280bd0d3d004e00981df0062255416c8907001a25bc40587d70fe6201450683470cba212c4a88883132e180c2908d0d18e2148c0fc401380622554006896f10161fcc40287df109623cc0dd81cd039e254444186030a42172c01d897b0a46033400941bb80622554006896f10161f5c32e899712a1067e3588af1030b2dcc19d4089895e031a041c03112aa00344b7406992a2061401889550cba212c2398157033e255c15b800d12de2014401880d141a1f7c5268a33046e246429185210106130425f80890d1a25fc1868315120e026438c8219129e18a40dd80bf01c2083c46e821b00d2043210dc4390882071a10cca370062255432e884b0a9e1be4056811706d621aa0ddc237123200c44aa819f12ae00344b78805141a0adc044897f120e1a34186880b0fe6196431481bb0956038c2c4831f04da254a044c84b006225540c2895102ae067c4ab82b7001a08dc48c808312de200c52684730cb2171c09b85cb12a62cb411e40838a5a14bc4b7880f0daa20143ef85230a42150c01a80990e320434122868b01120d5c10d8219010502261288088848b09142b9423792a2067c4ab82b7046e0b64292803112aa00344b788050fbe283442589070a461a7c35286b10c02254c2e58c710536082c041423780622554244819f12ae) (ReplayFast.packedGroup 6 0xf4000831f0136030c06881dd067600640c980c910aa162c047805509b6135c1f483ce81a305240cf803d010e026c0a7831f05760b040008091011a33ac12e8255002e08fc20780d501a2167431a8a67079e0a54005800106022bfc5ca40d18c76162c21480d108da0f9c26c40d585520d9a068c42907da11b2061c2c10186031e0ee825d03cd030e18582c10002157c0c980c902da21542c2409b8016053c18f82bb0582223c16d89cd05ce28440eb81f50b160d0c061809b01b6050c27b822481870cec11f84d70d4a136c1f4861308e1021e00080e9010e0004061825b0d4a0fbc07f84d1169d030e1b8821700d60a92058cb3f019102be1838ac50c51027e000896f100a0eac3ef8001000614641db85cb0539021e2af803d010e2cd404dc0011729021e005803d17da000401882b90586021c4b78803149a289c075800119e6000a043c00b00022eb201ec00b0002000c4b5865d016200f43528087019208540cc833b05820ae44a6810301d60b8c16e82e719e61b445e64087810e0b041eb808705820aec01e869d0d4a02c4000809b04b20c140a7835b002e02ec059888f01220fbc04f83cf015a0d3a04fc00b05760d3c57f865b060202bc25b409b810e0aec01e869d0d4a02c46628449013e0c140a7835b01160c7c04d409f807a1a940588cc50892021c34e8bbb0135021e0008027001603ac01e86a50a4a02c44b5800101d2096415c82c3013e0c1c68581c5129a1fb4043811d027e250204fc00101d2096415c8211007a1a743528b81013e0d0c16e80b90cb6157407f83ee813f00f400080910d4a01b4206800107de03fc269809f018d00f6061803d01a21d5c1b840d180020a94035814f0d0500f6005860112d60b0415d81cb058600f43eb8c2c818702c400080c90332030c16040c9860a0ab418540c38016000401882b90162096c662861308ae1a7c061810305c61aea061c0010abe000c2888b35128102c60058001011a02c40b7816b01d21a9434f8371060e014c0ce803117021aec315862d0b0902c616080b10d4a2bf40b6899e81630b04046808f016204e40cd81930332185c185816d026a21540b240b586b61aea058c08f00322bf434f82bb0582023430b81dd0c561ac442a82e703ea011c2c583771321028e005860112d60aec16082c3037d026e00582bb0582077450889cd03ee18ec35d408b801609ea023c00b12d6077c30c88e712460b544a6865d10be0004001847d065a0cc44b78803101a203c28b85130a22293451987c10daa03bc2608b83005615240768a950782037423286e30f361e743cf810d022e1bf436f855903a208340c88047051a034a041c00b0cb60cdc057820080fb0efc23e89ce80d3070c49740638002000a030c17705f9017648b807b123a247c489847d024d014e0ca80c88083144448a400b8002002a013c371054a004e035814f1631002e0138053067e004c00580ff06fa20aa005c0db0082342c005837d15c50106020830a8027009c19f80db0026081c50b82bb05d60e4c1128a9d096e19cc1be869f0d3a04e413040538236014c1608ceb175611340a780c10029014e009811b040e009c01882b9193e0bac1c98033153a040a019c38f02de1a92018c19901622eaa013c34d002704cc35380b6801b0cdc0294003806600c44aa8027120e004c4a9800301a2255c3548149128600344018a4d0c9a197403184be8067009c483801312a603444ab86a902920172009c033129e009c483800d10161fcc40287df147228dc01889550026246416480030c96212c18789510ebe17242b481a711ae01a403e80990186180c030407d804e241c018895500262464164841d0ebd01a60138907001a201451c803112aa004c48c82c90006193c18881470541018638c8793041e1d540e34035864a16d404c403381a2255c4a8803500c200cc4798069049e254a034c03112aa19740138907001a202c3eb860f100a28e400989190006193c05a880f0daa1fcc164884b0c06265c1378cb10396009422f807f058205641528a28806703444ab8a5d12a6077c4a8803501a2255c0138907001a202c3eb87f3100a28e401889550026246416480030c9e19744258603132e02540348937006601f42e6846100e501f628f8563059202a439081b30e060a7a019c1cb004e241c00688051472004c48c803112aa0b24001864f030e0a8c019837a80d300d40688957002624640188955004e241c16480030c9e01a434b830d02d229ba030c0d112ae0ccc34b403581a2255c0138907001a202c3eb87f3100a1f7c018895500262464164865d1096171c1b785e90282254c5858603011601cc4cb809508c2026438c87930492333c0e34027813623cc009891900fa254c137803112aa0b4c336880b142a009c068895700c2253c1978acd01560c1c31481a1006a07aa03ec0d10bde255a030c07d11ba158c00989190062255404d88f305a619b440786d5004e03444ab8be3061a0184566407d8062255404d88f30026246403e893705a619b44018a4d0105026e01380d112ae0b6c5a9405f88c601ca013c0bf002624640188955004e237416a817900fa2abc4068a33021603ac56282bb05560c1a013c02700fa03444ab80030bde254c009891911e609bc018895505a624dc083880f0daa200c526880b0fae1fcc16e864d0c96))) (q (q (ReplayFast.packedGroup 6 0x118c3128267043e32c41f183df18ce2c54504852b0a52145c014403f88c615242898060804b016403680d711fe243432e883700c603b401f8097009223a4137809f120a19b44058803101e1fcc50a8a4d0daa07bc0f8802b19e6073c2c68cb10d9e088c012851702ba054a04fc0ed00da016447f890d012e012402588e9007e035c07b81cb0f4d012601f80630206016403680d711fe01242d288d302f219b4401880d149a28cc3e08111017e027c05680a0813f01b4482827100560fcc2a4409781da00fc036805911fe035c04b866d009220344698a3302f2044405f811d05c2027a076c06300da016447f810301ae042c33680970b4a046c40687c110062934036890504e200ac28883b912060fdc275845b154e234a04bc06d00b223fc48680d70cda203c36a880d0f82200c526880b142a197441b806311d209bc08e890504e200ac67985310782028427588d302f22044077851701da313404b8515034a075208ec06302371374050410b80c601b402c810301ae042c4b7806d121a197440587f30fae046c22d83f507721b4a08dc8e900b223fc486861d1961042e031828b0141040e1d680a18a22240a008c68516162d8c3e987d5146e1f7c3f885690b7626ec31180a10312004202ccb070025015e02c805680b703d4261401589f6005200bc4fb002d015e02b805a81570b241874001800202aa080c4bb046100de16d8036815b122405640f59536026a06bc0750592035c48b807505920b3c46a88af1789035e03a82c901ae244c08380e990062934073c8c700c5035e5e2807505920b3c46a818301ae03ac48b865d020e200c5268cf303c9035e5e2807505920b3c52188d480eb03a400080e7120a01d4138865d0586041c4018a4d01ad03a65e288ff05aa22bc46940d7898203ac15f4075897609c432e81cb00ea24041df81071016200c3eb83ea80eb23fc16a88d300ea24340e5865d020e202c3eb8997121501d61618bc50026035c2d580490d52060c03a869e81af13ac48180038002144400140d58aba157c07f400b8016035a068c00b048d033e00582748087002c02140c980160a02061c00b15c902f60058b048177002c5f640b580160c02059c00b11f502c6005885a8147002c490409f801613d204dc00b12c5024e0058966811f002c4b5408b801624c2044c00b09ed021e005894a80f3002c49f406d8016243a02ac00b11c9011e00585b6808b002c2d7403180162572016c00b0b61009e28a8910802700f40008013011a009c1608ceb04b20c14185837f029e005a013c013000203a412d82150d4a009c07f823f0cb6133c1be8088804f004c00080e904b6079a009c013004e1a7434f816f02a1009e0058047060e0c340098001004e02c40ce865b005a082c018803d040a01144b5895d050223ec045868d0c0220743528b55067601e46658180808b0004009802700620ae4023830706b60c3416180b1033a196c016820b01d600f400182050cba011416e80b90d4a015466281010936055c04788fd1246154423c40558c02184c0434045801619740008013004e00c415c8047060e0d6c16180b1033a196c016847304160654075812f060203e407e811d1856126c0ba896f008a200c3528a4d0a4a1302023c00b0002004c013803105720b0c058819d0cb600b4105819501d600f4001816b054a30ac036814d193a01143528525067602e424d8bed05c6047425c838b008e25bc0ab8803149a2f1a023c00b12d6258c4ae89ad18e5011601e8001000608143008613184601145c4896f100a1f7c2de88f712b2033c485402d805a0154183402d8c820b9c05c869f0d4a1804161800100622a24058819d0416065401e8205061a00b4080808b011e011c043cc23010d023e1a988188117002c4b5896313da2572043c20512de20644028965058a0de2016c00b00590156005864105ce02e434f86a5000200c454480b1033a06540b5802d9856184c35d4013807a0004160802d03ae0dc402a80c106fe004c00b4055807a0aec16d8a110582075c04381f7139a015457e833b017a026c0494087983a2eec4d04055807a000400186a50a2a028c4af402d858200f4000802d0bee0c640cc80c9061605b4352862b0d3d0116005851512d500b600582bb05860b040e5803d0002077400c819917560324185830d011e03040b6840f0d4a1a7c3008631005a25ac4b1895d11f60b2c40e8c7316aa0e2c65c8295121d00b65c4865d005a25ba01ec087058201545d5830504b207740058087058201545d5830504b22eec10b806f00d608a4022805304160c1c15d82c3039600f410282db139a2844060858b0b0a022c0ff8cc50cb2180422b845509b6027c1d6896f0186202c3eb865f0626302a022c2c103ba273402286590aba0acc66286130d4a026e224863a80ab021c16080550332096411640558002015418580c10192053c00b80b30176026c11d85fd085a00f425b8b9481370154185814f061a021c15d82c30582072c01e80010136223c16d8a1103ae03041a1808b002e3314300845708aa02ec26d80b50286030e00580c312c6252c4b38931102e2eda061c96f10161f5c0058bed07c102d600080b512de2014506827d076d02d600581fc81370154043830b0582000406080c9013602440ee409b80160aec05a886480ab0c2c0a780870582) (ReplayFast.packedGroup 6 0x1d4004801b0cb600342a585ef00de0a4c01682ef15960a2407a80a9034203344d982d511bd022606280890965033648f8bf9123501c600f82c3082e0af415882af01c601c40de8008803f0b0c52d801e815301340228208803f028c054801f01660b4402a80e1057a13ac1ec8416803f02a405182c3032e006c06280e300e20bbc00d80c5017e17bc0498063025601540ef83d5010e02ec0688cf302f21ec43da87af0fe61bd43de8517189a042400f809b0c060252062c2b1096e0ea420b40a98586022c03185ef012602a4059801b017a038458d84b7010e02ec1c5847d1a5902f62f7806301361a1404740a981460b4402a80e105862d4a014c54d0c1227aa013c58903422aea010c52b021d00165c480630cda201451b8027004225844ad88e306922de4031866d100625844ad85d502f219742e98685101e1b5442b8005035a069c28b80a9019a059c3a28657052e09ca013c92b00d219a2010c66d10161e3423183df07ca20345198021101e1b543e087f3171201241de839d0c16009c54f86690a56108428b85450051023e0518093013600f402a808b0c06201c3f787f70fbe1f0412b8362810317ec0404011971200c404d803d0c060042035c4dd0912135c26a83c919ca0bbc0358b35082e0674182406b89ba122426b84d5079233940358063191a03ec00a8212810301c425981550d2d01f60c7810680ef045c0894057820e2fe406288051016069c3ef87f30231012e02582330cb5012e00980e505c2157406c836f00f900f62e3804b006200f402b808f017a01dc045807d875a00642d281c10286039417080ed0b1605ec6258ce5111e014c1854019875a0dd4064807d0032157419f407d83d201f41a080ca80fb07a44d584b70017002c6944077807a015c047804b006202f40f480a30136024c301855500c601dc2e383d500fa1fc43f787f70ff21ebc3ef87c10daa231c043808101f2033c02380ec8103118c2e685cf0d0a02c42e3805502f2095c2a485170b8a14ac294869701320184186810d04960d5203ec06301361a142aa810301020f5403e408183d2028c04d80930c06344c05983d509122cd44d5855d01aa2ca407f83cd010103fe07f888f0676136a081c1e90146026c04986031a2602cc05d8103010202ea081c4890676196c06a888e819f033c5f840b78d5602da03ec0d1011601f4043403d809600f401840f995fe343c5f840f78abe2dd2076c55d074e160a069c0d50581031e2448be88173138432d80fd1651028620880b9180d020e129832f04d50206244865b0d4a0dd45708455155101de04080770142012c01885c7017a122404180130cb6035415d82c1016a07d40fd8a790b15020e04080bd00ee012c018848906ea020a05ec07900c5020603180770142012c01885c7010201e628880788103021c06880130caa026c1298a5d0126032c32d89ab0aba049c0458081018e0b840ec8c4b06e1020604082c1017a0ccc64682e08197036c53e8193036e02d415c4077809600c42e3800300f201dc00980c980c6032432d80db14fa064c0ca869705820c2c19980f9002903262ae855f18a20aec16082e7018d01de24484e117e203f419d82c104b2004c182865b14de0ebc03b40b9841629bc18240a18026171c4ed409f865e2c0c5118ac505620ad416d898e80eb0cbc15e405b82ee05cc065404b8ac6028452e80c8800b2e2401680bb0b8e00940318c2301422724056804b112611f403a809f1016200c406805b0fae293451987c105860b6c40d802b004202e42e485df0bba034c07688e102ba2e0c1e0800481730284015881b17120e744ac88df0352173c2e683c30485027e05680a10cda2abc07b88de80eb028416e810700b70284031805b1005012e01285c71846272405680a1005a018c4a481070096200c16e805b949a296c40d404b91c602841a382d5155e200c4068511149a28cc3e08074805b027c012805b184600b412d8b02805b308c65f8acb009600b403186a50d3a1aac08182c1099e02e426981c90cb60414257837d14261584037819d04822d82081c525197e076c11f865b0ac20e1c1be80a1015a31e42e3866d101a203c3e086d50d2e02b42e3830d082e047c21780ed1771016e04f802518460cec2e3806316462e2405680a10cba040c300861708aa112c2288cbf020a2cd45988d270d2e10bc186838b074a12b42b081b518f20e04405880f0fae1b5402d811f0b922de407688f90b2207841ac41058a220162081c33b0d4903de07a82d50b92238a076c13d0b9203760bc88e281a717244708ab911ed02b648f83d11239027e04f80128143026c04985c9006101d6010865d12c225244ad891f064e238c23e802b0baa174c0bc8517020a15245c1870101ba0f6c0694059837224f202bc09b0b96024a01fc463064a0d943028806804f118c504803f064a05cc01340358c16182411c810d0ee6003c33485df0c3600d2013c10d02261c42012c063004e009403a805911fe2974036890908fe1974486861d0bd625bc5998ae7100a202c0c38a370fe634dc02b86cf03621bc438e409f8d5206145a8407580b201d40364025804a00f6127803c812f11f413b402580da016447f890d106e018c06b8025120219b4405880d0fe61e343e0861d0093118c310862500920ef401f852b00c3108428b81f28093)) (q (ReplayFast.packedGroup 6 0x24002832f00020c1418380af01060454029884904b20fbc01182c0801300141978001013d001600480050016028c036824f001a024c03180b1007a026c02586850aaa180c0598d1f0fe21fbc3fc87af0faa1f7c36a85bd0032007402a8375116e021c05d824b01de334c6368066801b018c005809b0d0a00f40458005049e024c1c6808f010e1224270801a8017002406b800b000a0034127891f12de202c3f9891d0c06012c475803b0fae197458583b9132e072c2aa80630d0a20143ef883b0572028405a800f15fe0322006c00b123a002c004802501ae244c4b78063100629344638157100a28e40028a5d123e118c03985c70029002e0028011075a002401280d7001a002c0a584eb0195002e00680050022012c00283ad00121a5c61a84b7066613ac3a98bf3001500360028a5d002229ac004806301ae1974347810112de200c526801701b600340ab401d875a13ac0bf4017986a13ac190401194ba002406b80050022005c32c80db14fa06dc34b804714de0ebc2c14017800a002406b8025002225bc4028a39002b297434b830d14de0ebc25b80f3017e011c013855d0abe33944e6401194ba00940318015002225bc0748156802b171c32e883f125e24b445d835f0d0a15540398805101611843ef87f30fae02540078996802329ac34785c714ba25bc4018a4d01ce004400a84b7018e09fa00ac577166900464a4805f128d003e2e3836f0b7a050412487190131001e2a6865d0092182c231804d00520042002c00707aa00142448a5d0012009424e80150146003c0434015800a197400480d712de200c526815700c6297406d800d99e603ac03182c103322eac185833301820052003c00509122974004802500c601445c4800509122974004802500c6035c0ab896f100a200c51b8a4d147e005c293802b008a1a144964005800e0034002401180b6152428b8010800b00140458a5d012600c4051800700120094031809b0d0a029c05980cf011d004604e8020800b001c002800d85de29bc26e8a5d001a0202002c00514ba002406b896f100a28dc51f880d0f82202c3c687f300c6246c495895b073a0122002ca5d003e001c05c8a5d00120094031849d005e297400480d7000a00b41ca896f100a28dc51f880d0f82202c3f98a2f00c6118c00e85250a5614a400886a4805b297447180dd0012035c4b7880d0f8228cc0038005071600b4292854907ba27cc25b402d8cb600b425b402f925e24b40348056803b1a842e4803e8023180403e80610c49001e0038a5d010e028c01b83d50012009424e800f817600c42a6806308fa024c01e809b00221a141e0800f03461bac64387d30fde26743f180430aa60462007c09b0126180c58080630d0a00f42a680b1051a0a3c08b813b0ee21c9c00787d30fde010c46b81d2801f28dc3ef886b01420e6a003c03707aa2974004802500c6127406b896f100a001c48b8949128a28e451b80ab108e1f7c4a38b6b11261a145fc841d001e069c1478517005d003e4a48945108e28dc32e8c17128e2dac37c8bf9014a003c24281a70241001e031801d0d0a256400480d712de201451c801d0c9e2f7c03186850c96001c01b80331006293440d80eb0cba11f425f880d0f8228dc1ea849d123a0f0432d82c10576072c0cd8b330c0200d435280ef07de238417381dc803b002406b806312de200c526881b01d6197440587d714ba00745c4839d02e10076003803707aa018c23e865d0012009406b896f100a328451b8a3f1006293440d80eb093a2e2437c828f0cb60b040cd856106d2045c3b8800f0ace145c08940078012035c4b78803149a018c0198025006e201452e851705f629744ad885700c6197423e84bf146e0f5424e8ca10a9a0f0400e828f022e144c04c81af000d00ce00480d714ba0094031852500f60c9c293852b0a5225144b78805147228dc0558847101e1b5440587f3128e224c46b807f009e00ca01bca5d00120094031803700a302c4051808b0062021c04980d108fa118c46383bf0a9a0fc43d68b430a2628dc305860902b6016a01bc051006e018c3428947008a24b2028c03700c61a142938946809b1774148403780c600dc48b891300f6025a01bc037009a24ac0228944809b002452e80d712de201401b880d0f82202c3eb878d0fe628e451b865d004a018c51f865b0a9600ac49389490a26282405580290092182c02d402b92de200c52688050cba018c24e847d0056206c28b8ca10df22e4414780450a620f0403b80f0808b025c03140378012035c52e832700c6149c4938463128a1494019c6a5128e1804028402d989600b4185819d06e100b66258091060e2aa41998c8d09b5006e25780df075e15f45384009865e0af412985ef0036002200fc913123a247c05684a6802f24ac4638944801317bc1298697063a0af40048b3500c60c1c1828017018200545dd4009803e00242f782530cda20343e08803149a202c3f9804d0b8e018c016847301b6055c022805d006e149c01586a10532347c5c8402d8cb60214061401780c60244046830706c2005c2b0401f80ea0cbc05e85ef04a6006e34a869706420bbc59a84dd0bf60494098822f046a01ac0cd869904be0cea006c3c712f20cec14340098586007c03a8009003617bc00680890c82019415d80330fd9003603882c3003e) (ReplayFast.packedGroup 3 0x98a5d016e018c0038a5d00c6001402080630a22000406b896f100a002440587d7000a197403181e312762e7c2c881a3039611cc01c800301a6196a004c00101ae25bc40687c11006293440587d70f1a1fcc40287df00c61444002893d1276000400288430ca6193c32e800300c6180c04a8997014201240e5800f124a0ae416080eb103624d406a80fd0cb602d411f85a501ed000e0018063000f001403c4003800629740028001004a035c4b7880510161fcc3eb880d0f82245449e893900c628dc3c68843147202ac003893d127224ec02c80568003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2223612 : (runProg 6 (evenMask 217) (s2223612,get4 s2223612 0) p2223612).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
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
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h44 h46 h48 h51 h52 h58 h64 h91 h93 h115 h117 h122 h127
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u29 := (R u93 Z1428 93)
  have u95 := (R u127 (R u93 (R u91 Z1573 91) 93) 127)
  have u110 := (R u46 Z2329 46)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u127 (R u121 (R u91 Z3038 91) 121) 127)
  have u125 := (R u127 (R u121 (R u93 Z3144 93) 121) 127)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u93 (R u91 Z1255 91) 93) 121)
  have good : Claims4 f s2223612 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3854,(R u1 Z15 1),(R u1 Z15 1)⟩,Z998,(R Z1874 u5 5),Z2806⟩,⟨⟨(R u71 Z301 71),Z3959,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1198,(R u57 Z2080 57),(R u57 Z3110 57)⟩,⟨⟨(R u91 Z519 91),Z4051,(R u91 Z519 91),(R u91 Z519 91)⟩,Z1427,Z2315,Z3417⟩,⟨(R Z789 u112 112),(R u65 Z1681 65),Z2586,Z3645⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3881,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u6 Z1074 6),(R u46 (R u6 Z1925 6) 46),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3981,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1292 u58 58),(R u46 Z2124 46),(R u127 (R (R Z3261 u95 95) u125 125) 127)⟩,⟨⟨Z567,Z4099,Z567,Z567⟩,(R Z1506 u29 29),(R u48 (R u46 Z2343 46) 48),Z3491⟩,⟨Z845,Z1721,Z2687,Z3697⟩⟩,⟨⟨⟨Z161,Z3916,Z161,Z161⟩,(R u7 Z1113 7),(R u7 Z1977 7),Z2911⟩,⟨⟨Z424,(R Z4005 u117 117),Z424,Z424⟩,(R (R (R u91 (R Z1374 u89 89) 91) u95 95) u123 123),(R Z2193 u44 44),Z3319⟩,⟨⟨Z633,Z4121,Z633,Z633⟩,Z1526,(R u48 (R u46 Z2437 46) 48),Z3545⟩,⟨Z886,(R u51 Z1760 51),Z2724,Z3762⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3936,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1163,(R u48 Z2025 48),(R u57 (R u51 Z3013 51) 57)⟩,⟨⟨Z463,(R Z4027 u117 117),Z463,Z463⟩,(R u91 Z1406 91),Z2253,Z3372⟩,⟨⟨(R u7 Z706 7),(R Z4158 u117 117),(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1636 u95 95),(R (R Z2537 u115 115) u117 117),Z3614⟩,⟨Z952,(R (R Z1823 u44 44) u52 52),Z2768,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3861,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1003,Z1889,(R u51 Z2812 51)⟩,⟨⟨(R u71 Z309 71),Z3965,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1213,(R u121 Z2093 121),Z3158⟩,⟨⟨(R Z549 u44 44),Z4056,(R Z549 u44 44),(R Z549 u44 44)⟩,(R (R (R u93 Z1478 93) u95 95) u125 125),(R (R Z2325 u110 110) u125 125),Z3427⟩,⟨(R u1 Z798 1),Z1687,(R Z2592 u122 122),Z3653⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3900,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u70 Z1086 70),(R u70 Z1944 70),Z2886⟩,⟨⟨(R u1 Z370 1),Z3989,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1306,Z2147,(R u127 Z3292 127)⟩,⟨⟨Z575,Z4104,Z575,Z575⟩,(R u93 Z1511 93),(R u48 Z2384 48),Z3501⟩,⟨Z856,Z1730,Z2691,Z3713⟩⟩,⟨⟨⟨Z187,Z3920,Z187,Z187⟩,(R u7 Z1122 7),(R u71 Z1993 71),(R u57 Z2922 57)⟩,⟨⟨Z433,Z4009,Z433,Z433⟩,Z1388,Z2197,Z3327⟩,⟨⟨(R u46 (R u6 Z653 6) 46),Z4128,(R u46 (R u6 Z653 6) 46),(R u46 (R u6 Z653 6) 46)⟩,Z1589,(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3564⟩,⟨Z897,Z1774,Z2754,Z3778⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3943,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1174,Z2043,(R (R (R Z3075 u44 44) u58 58) u64 64)⟩,⟨⟨Z472,Z4032,Z472,Z472⟩,(R u91 Z1410 91),Z2263,Z3378⟩,⟨⟨(R u71 Z721 71),Z4163,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1640,(R (R Z2563 u52 52) u58 58),Z3618⟩,⟨Z963,Z1827,Z2790,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3865,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u93 Z1032 93),Z1905,(R Z2830 u63 63)⟩,⟨⟨(R u71 Z313 71),Z3971,(R u71 Z313 71),(R u71 Z313 71)⟩,(R (R Z1237 u27 27) u29 29),(R u121 Z2102 121),(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨⟨(R Z553 u44 44),Z4061,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1493,(R u48 (R u46 Z2330 46) 48),Z3437⟩,⟨Z814,Z1701,(R (R u51 Z2616 51) u52 52),Z3660⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3904,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1095 70),Z1958,Z2893⟩,⟨⟨(R u65 Z396 65),Z3993,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R Z1318 u89 89) u122 122),(R Z2165 u110 110),(R u127 Z3299 127)⟩,⟨⟨Z580,Z4110,Z580,Z580⟩,(R u93 Z1516 93),Z2393,Z3514⟩,⟨Z866,Z1741,(R Z2695 u115 115),Z3721⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3926,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u7 Z1130 7),(R u71 Z2000 71),(R u57 Z2926 57)⟩,⟨⟨Z443,Z4015,Z443,Z443⟩,Z1392,Z2209,Z3335⟩,⟨⟨(R u70 Z670 70),(R Z4135 u117 117),(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1609 u64 64),(R u57 Z2496 57),Z3570⟩,⟨(R u51 Z911 51),(R Z1797 u115 115),Z2758,Z3784⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3947,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1184,(R Z2062 u112 112),Z3096⟩,⟨⟨Z487,Z4038,Z487,Z487⟩,Z1414,(R Z2270 u112 112),Z3385⟩,⟨(R u48 Z746 48),(R u1 Z1650 1),Z2568,Z3632⟩,⟨(R Z977 u52 52),Z1839,Z2794,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3874,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1060 6),(R u6 Z1918 6),Z2859⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3975,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1275,(R u121 Z2109 121),(R u127 Z3245 127)⟩,⟨⟨Z560,Z4093,Z560,Z560⟩,Z1499,(R u46 Z2335 46),Z3465⟩,⟨(R u65 Z830 65),Z1710,(R u51 Z2620 51),Z3670⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3908,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1102 70),(R u7 Z1971 7),Z2906⟩,⟨⟨(R u65 Z409 65),Z3997,(R u65 Z409 65),(R u65 Z409 65)⟩,(R (R (R u91 (R Z1370 u89 89) 91) u95 95) u123 123),(R (R Z2169 u110 110) u122 122),Z3308⟩,⟨⟨(R u93 Z618 93),Z4116,(R u93 Z618 93),(R u93 Z618 93)⟩,Z1520,(R u127 Z2424 127),Z3521⟩,⟨Z878,Z1746,Z2703,Z3758⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3932,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u71 Z1148 71),Z2005,(R u121 Z2942 121)⟩,⟨⟨Z454,Z4021,Z454,Z454⟩,(R u91 Z1402 91),(R Z2220 u123 123),Z3351⟩,⟨⟨(R u7 Z694 7),(R Z4148 u117 117),(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1613 u64 64),(R u57 (R u51 Z2503 51) 57),Z3606⟩,⟨(R u91 Z929 91),Z1803,Z2762,Z3791⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3955,(R u7 Z293 7),(R u7 Z293 7)⟩,Z1191,(R u57 Z2072 57),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u91 Z506 91),Z4044,(R u91 Z506 91),(R u91 Z506 91)⟩,Z1418,(R Z2275 u112 112),Z3410⟩,⟨(R u48 Z758 48),(R u65 Z1673 65),Z2574,Z3639⟩,⟨Z984,Z1849,(R Z2801 u117 117),Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3858,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1000,(R Z1876 u5 5),(R u51 Z2807 51)⟩,⟨⟨(R u71 Z302 71),Z3960,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1200,(R u57 Z2081 57),(R u57 Z3111 57)⟩,⟨⟨Z522,Z4052,Z522,Z522⟩,(R u93 Z1462 93),Z2317,Z3422⟩,⟨(R Z790 u112 112),(R u65 Z1682 65),(R Z2588 u122 122),Z3647⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3897,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u6 Z1076 6),(R u70 Z1935 70),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3982,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1293 u58 58),(R u46 Z2135 46),(R u127 (R (R Z3262 u95 95) u123 123) 127)⟩,⟨⟨Z568,Z4100,Z568,Z568⟩,(R u93 Z1508 93),(R u48 (R u46 Z2345 46) 48),Z3496⟩,⟨Z847,Z1722,Z2688,Z3708⟩⟩,⟨⟨⟨Z162,Z3917,Z162,Z162⟩,(R u7 Z1116 7),(R u7 Z1978 7),(R u57 Z2919 57)⟩,⟨⟨Z425,(R Z4006 u117 117),Z425,Z425⟩,Z1375,(R Z2194 u44 44),Z3320⟩,⟨⟨(R u6 Z647 6),Z4123,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1533,(R u48 (R u46 Z2439 46) 48),Z3546⟩,⟨Z889,(R u51 Z1763 51),Z2725,Z3763⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3939,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1168,(R u48 Z2028 48),Z3052⟩,⟨⟨Z466,Z4028,Z466,Z466⟩,(R u91 Z1407 91),Z2257,Z3373⟩,⟨⟨Z709,(R Z4159 u117 117),Z709,Z709⟩,(R Z1637 u95 95),Z2541,Z3615⟩,⟨Z953,(R (R Z1824 u44 44) u52 52),Z2770,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3862,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1004,(R (R Z1901 u69 69) u117 117),(R u51 Z2813 51)⟩,⟨⟨(R u71 Z310 71),Z3966,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1215,(R u121 Z2096 121),(R u46 Z3178 46)⟩,⟨⟨(R Z550 u44 44),(R Z4058 u117 117),(R Z550 u44 44),(R Z550 u44 44)⟩,(R (R (R u93 (R Z1480 u89 89) 93) u95 95) u125 125),(R (R Z2326 u110 110) u125 125),Z3433⟩,⟨(R u1 Z800 1),Z1693,(R Z2593 u122 122),Z3654⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3901,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1089 70),(R u70 Z1947 70),Z2887⟩,⟨⟨(R u1 Z377 1),Z3990,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1307,Z2152,(R u127 Z3294 127)⟩,⟨⟨Z577,Z4106,Z577,Z577⟩,(R u93 Z1512 93),(R u48 Z2386 48),Z3509⟩,⟨Z858,Z1731,Z2692,Z3716⟩⟩,⟨⟨⟨Z188,Z3921,Z188,Z188⟩,(R u7 Z1124 7),(R u71 Z1994 71),(R u57 Z2923 57)⟩,⟨⟨Z434,Z4010,Z434,Z434⟩,Z1389,Z2200,Z3328⟩,⟨⟨(R u70 Z661 70),Z4129,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1598,Z2488,Z3566⟩,⟨Z898,Z1777,Z2755,Z3780⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3944,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1176,Z2049,(R (R (R Z3076 u44 44) u52 52) u58 58)⟩,⟨⟨Z474,Z4035,Z474,Z474⟩,(R u91 Z1411 91),Z2264,Z3380⟩,⟨⟨(R u71 Z723 71),Z4165,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u1 Z1644 1),(R (R Z2565 u52 52) u58 58),Z3619⟩,⟨(R Z973 u52 52),Z1828,Z2791,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3866,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u93 Z1035 93),(R u6 Z1912 6),(R u127 Z2840 127)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3972,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1269,(R u121 Z2104 121),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z554,Z4090,Z554,Z554⟩,Z1494,(R u48 (R u46 Z2331 46) 48),Z3439⟩,⟨(R u65 Z821 65),Z1704,(R (R u51 Z2617 51) u52 52),Z3661⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3905,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1097 70),(R u7 Z1962 7),Z2896⟩,⟨⟨(R u65 Z399 65),Z3994,(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R Z1319 u89 89) u122 122),(R (R Z2166 u110 110) u122 122),Z3301⟩,⟨⟨(R (R Z604 u5 5) u29 29),Z4111,(R (R Z604 u5 5) u29 29),(R (R Z604 u5 5) u29 29)⟩,(R u93 Z1517 93),Z2395,Z3515⟩,⟨Z868,Z1742,(R Z2696 u115 115),Z3722⟩⟩,⟨⟨⟨(R u6 Z256 6),(R Z3929 u117 117),(R u6 Z256 6),(R u6 Z256 6)⟩,(R u71 Z1139 71),(R u71 Z2002 71),(R u57 Z2927 57)⟩,⟨⟨Z446,Z4016,Z446,Z446⟩,Z1393,Z2214,Z3337⟩,⟨⟨(R u70 Z673 70),Z4136,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1610 u64 64),(R u57 Z2497 57),Z3598⟩,⟨(R Z919 u27 27),(R Z1798 u115 115),Z2759,Z3786⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3948,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1186,Z2064,Z3097⟩,⟨⟨(R Z495 u27 27),Z4039,(R Z495 u27 27),(R Z495 u27 27)⟩,Z1415,(R Z2271 u112 112),Z3386⟩,⟨(R u48 Z749 48),(R u1 Z1653 1),Z2570,Z3633⟩,⟨Z978,Z1846,Z2796,Z3829⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3875,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u6 Z1069 6),(R u46 (R u6 Z1920 6) 46),Z2862⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3976,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1277,Z2112,(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩,⟨⟨Z561,Z4095,Z561,Z561⟩,Z1500,(R u48 (R u46 Z2340 46) 48),Z3477⟩,⟨(R u65 Z834 65),Z1715,Z2684,Z3689⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3913,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1103 70),(R u7 Z1973 7),Z2908⟩,⟨⟨(R u65 Z412 65),Z3998,(R u65 Z412 65),(R u65 Z412 65)⟩,(R (R (R u91 (R Z1371 u89 89) 91) u95 95) u123 123),Z2170,(R Z3316 u112 112)⟩,⟨⟨(R u93 Z622 93),(R Z4118 u117 117),(R u93 Z622 93),(R u93 Z622 93)⟩,Z1522,(R u127 Z2425 127),Z3524⟩,⟨Z880,(R u51 Z1749 51),Z2721,Z3759⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3933,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u71 Z1152 71),Z2011,(R (R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z457,Z4022,Z457,Z457⟩,(R u91 Z1403 91),(R Z2222 u123 123),Z3352⟩,⟨⟨(R u7 Z695 7),Z4149,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1626,(R u57 Z2505 57),Z3611⟩,⟨(R u91 Z935 91),Z1806,Z2764,Z3792⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3956,(R u7 Z294 7),(R u7 Z294 7)⟩,Z1193,(R u57 Z2074 57),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z507,Z4045,Z507,Z507⟩,Z1419,Z2276,Z3412⟩,⟨Z771,(R u65 Z1675 65),Z2577,Z3641⟩,⟨Z986,Z1850,(R Z2802 u117 117),Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3859,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1001,Z1880,Z2809⟩,⟨⟨(R u71 Z303 71),Z3961,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1207,(R u57 Z2083 57),(R u57 Z3122 57)⟩,⟨⟨Z527,Z4053,Z527,Z527⟩,(R (R (R u93 (R Z1476 u89 89) 93) u95 95) u125 125),Z2320,Z3424⟩,⟨Z792,(R u65 Z1684 65),(R Z2589 u122 122),Z3651⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3898,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u6 Z1077 6),(R u70 Z1938 70),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3983,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1294 u58 58),(R (R Z2141 u44 44) u58 58),(R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127)⟩,⟨⟨Z569,Z4102,Z569,Z569⟩,(R u93 Z1509 93),Z2382,Z3498⟩,⟨Z849,Z1724,Z2689,Z3710⟩⟩,⟨⟨⟨Z163,Z3918,Z163,Z163⟩,(R u7 Z1118 7),(R u71 Z1988 71),(R u57 Z2920 57)⟩,⟨⟨Z428,Z4007,Z428,Z428⟩,Z1386,(R Z2195 u44 44),Z3321⟩,⟨⟨(R u6 Z650 6),Z4125,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R (R Z1560 u27 27) u29 29) u63 63),(R u48 Z2444 48),Z3550⟩,⟨Z892,Z1768,Z2726,Z3775⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3940,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1170,Z2034,(R (R (R (R Z3073 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z468,Z4029,Z468,Z468⟩,(R u91 Z1408 91),Z2258,Z3375⟩,⟨⟨(R u71 Z714 71),(R Z4160 u117 117),(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1638 u95 95),Z2551,Z3616⟩,⟨Z954,(R (R Z1825 u44 44) u52 52),Z2771,Z3808⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3863,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1005,(R (R Z1902 u69 69) u117 117),(R u51 Z2818 51)⟩,⟨⟨(R u71 Z311 71),(R Z3969 u117 117),(R u71 Z311 71),(R u71 Z311 71)⟩,(R u57 Z1225 57),(R u121 Z2098 121),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R Z551 u44 44),Z4059,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1481,(R (R Z2327 u110 110) u125 125),Z3434⟩,⟨(R u1 Z804 1),Z1695,(R u51 Z2613 51),Z3656⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3902,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u70 Z1091 70),(R u70 Z1950 70),Z2890⟩,⟨⟨(R u1 Z382 1),Z3991,(R u1 Z382 1),(R u1 Z382 1)⟩,(R Z1316 u89 89),Z2158,(R u127 Z3295 127)⟩,⟨⟨Z578,(R Z4108 u117 117),Z578,Z578⟩,(R u93 Z1513 93),(R u48 Z2387 48),Z3510⟩,⟨Z860,Z1733,Z2693,Z3718⟩⟩,⟨⟨⟨Z189,Z3922,Z189,Z189⟩,(R u7 Z1127 7),(R u71 Z1997 71),(R u57 Z2924 57)⟩,⟨⟨Z437,Z4011,Z437,Z437⟩,Z1390,Z2201,Z3331⟩,⟨⟨(R u70 Z664 70),Z4130,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1601,(R u57 (R u51 Z2490 51) 57),Z3568⟩,⟨(R u51 Z902 51),Z1794,Z2756,Z3782⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3945,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1178,(R Z2059 u112 112),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z478,Z4036,Z478,Z478⟩,Z1412,Z2265,Z3382⟩,⟨(R u71 Z727 71),(R u1 Z1647 1),(R Z2566 u58 58),Z3620⟩,⟨(R Z975 u52 52),Z1836,Z2792,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3868,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u93 Z1041 93),(R u46 (R u6 Z1914 6) 46),(R u127 Z2841 127)⟩,⟨⟨Z315,Z3973,Z315,Z315⟩,Z1271,(R u121 Z2106 121),(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨⟨Z556,Z4091,Z556,Z556⟩,Z1496,(R u48 (R u46 Z2332 46) 48),Z3441⟩,⟨(R u65 Z824 65),Z1705,(R (R u51 Z2618 51) u52 52),Z3663⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3906,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1099 70),(R u7 Z1965 7),Z2902⟩,⟨⟨(R u65 Z403 65),Z3995,(R u65 Z403 65),(R u65 Z403 65)⟩,(R (R Z1320 u89 89) u122 122),(R Z2167 u122 122),Z3303⟩,⟨⟨(R u93 Z609 93),Z4113,(R u93 Z609 93),(R u93 Z609 93)⟩,Z1518,(R u127 Z2420 127),Z3517⟩,⟨Z873,Z1743,(R Z2697 u115 115),Z3724⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z3930 u117 117),(R u6 Z257 6),(R u6 Z257 6)⟩,(R u71 Z1142 71),(R u71 Z2003 71),(R u57 Z2928 57)⟩,⟨⟨Z450,Z4019,Z450,Z450⟩,Z1394,(R Z2217 u123 123),Z3339⟩,⟨⟨(R u70 Z676 70),Z4137,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1611 u64 64),(R u57 (R u51 Z2499 51) 57),Z3602⟩,⟨Z925,Z1799,Z2760,Z3787⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3953,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1187,(R u57 Z2067 57),Z3098⟩,⟨⟨(R Z500 u27 27),Z4041,(R Z500 u27 27),(R Z500 u27 27)⟩,Z1416,(R Z2272 u112 112),Z3388⟩,⟨Z751,Z1661,Z2571,Z3635⟩,⟨Z979,Z1847,Z2797,Z3830⟩⟩⟩,⟨⟨⟨⟨Z35,Z3876,Z35,Z35⟩,(R u6 Z1071 6),(R u46 (R u6 Z1923 6) 46),Z2863⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3979,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1286,Z2117,(R u127 (R (R (R Z3259 u95 95) u123 123) u125 125) 127)⟩,⟨⟨Z563,(R Z4097 u117 117),Z563,Z563⟩,(R Z1502 u29 29),(R u48 (R u46 Z2341 46) 48),Z3488⟩,⟨(R u65 Z837 65),Z1716,Z2685,Z3690⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3914,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1105,(R u7 Z1974 7),Z2909⟩,⟨⟨(R Z417 u89 89),Z4001,(R Z417 u89 89),(R Z417 u89 89)⟩,(R (R u91 (R Z1372 u89 89) 91) u123 123),Z2188,Z3317⟩,⟨⟨(R u93 Z625 93),Z4119,(R u93 Z625 93),(R u93 Z625 93)⟩,Z1523,(R u127 Z2427 127),Z3525⟩,⟨Z882,(R u51 Z1752 51),Z2722,Z3760⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3934,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1155 71),(R u48 Z2016 48),(R u57 (R u51 Z3001 51) 57)⟩,⟨⟨Z459,Z4023,Z459,Z459⟩,(R u91 Z1404 91),Z2251,Z3353⟩,⟨⟨(R u7 Z703 7),Z4150,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1634 u95 95),(R u121 Z2522 121),Z3612⟩,⟨(R Z947 u115 115),Z1812,Z2765,Z3801⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3957,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1194,(R u57 Z2076 57),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u91 Z510 91),Z4046,(R u91 Z510 91),(R u91 Z510 91)⟩,Z1420,(R u46 Z2278 46),Z3413⟩,⟨Z777,(R u65 Z1676 65),Z2579,Z3642⟩,⟨Z990,Z1851,(R Z2803 u117 117),Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3860,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1002,Z1883,Z2810⟩,⟨⟨(R u71 Z308 71),Z3962,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1210,Z2086,(R (R Z3129 u29 29) u63 63)⟩,⟨⟨Z532,Z4054,Z532,Z532⟩,(R (R (R u93 (R Z1477 u89 89) 93) u95 95) u125 125),(R (R Z2323 u110 110) u125 125),Z3425⟩,⟨(R u1 Z795 1),(R u65 Z1685 65),(R Z2591 u122 122),Z3652⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3899,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1079,(R u70 Z1941 70),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z368,Z3984,Z368,Z368⟩,(R Z1295 u58 58),Z2145,(R u127 Z3291 127)⟩,⟨⟨Z574,Z4103,Z574,Z574⟩,(R u93 Z1510 93),(R u48 Z2383 48),Z3500⟩,⟨Z854,Z1727,Z2690,Z3712⟩⟩,⟨⟨⟨Z164,Z3919,Z164,Z164⟩,(R u7 Z1120 7),(R u71 Z1991 71),(R u57 Z2921 57)⟩,⟨⟨Z431,Z4008,Z431,Z431⟩,Z1387,Z2196,Z3324⟩,⟨⟨(R u46 (R u6 Z651 6) 46),(R Z4127 u117 117),(R u46 (R u6 Z651 6) 46),(R u46 (R u6 Z651 6) 46)⟩,Z1587,(R u48 (R u46 Z2450 46) 48),Z3553⟩,⟨Z894,Z1773,Z2753,Z3776⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3942,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1172,Z2038,(R (R (R Z3074 u52 52) u58 58) u64 64)⟩,⟨⟨Z469,Z4030,Z469,Z469⟩,(R u91 Z1409 91),Z2259,Z3376⟩,⟨⟨(R u71 Z717 71),Z4162,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1639,(R (R Z2562 u52 52) u58 58),Z3617⟩,⟨Z957,Z1826,Z2778,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3864,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1025 u5 5) u29 29),(R (R Z1904 u69 69) u117 117),(R u51 Z2819 51)⟩,⟨⟨(R u71 Z312 71),(R Z3970 u117 117),(R u71 Z312 71),(R u71 Z312 71)⟩,(R u57 Z1226 57),(R u121 Z2100 121),Z3199⟩,⟨⟨(R Z552 u44 44),Z4060,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1492,(R Z2328 u125 125),Z3436⟩,⟨(R u1 Z806 1),Z1696,(R (R u51 Z2615 51) u52 52),Z3658⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3903,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u70 Z1093 70),(R Z1952 u110 110),Z2891⟩,⟨⟨Z391,Z3992,Z391,Z391⟩,(R (R Z1317 u89 89) u122 122),(R (R Z2164 u110 110) u122 122),(R u127 Z3297 127)⟩,⟨⟨Z579,Z4109,Z579,Z579⟩,(R u93 Z1514 93),(R u48 Z2389 48),Z3512⟩,⟨Z863,Z1736,(R Z2694 u115 115),Z3719⟩⟩,⟨⟨⟨Z190,Z3925,Z190,Z190⟩,(R u7 Z1129 7),(R u71 Z1999 71),(R u57 Z2925 57)⟩,⟨⟨Z440,Z4012,Z440,Z440⟩,Z1391,Z2203,Z3333⟩,⟨⟨(R u70 Z667 70),Z4133,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1608,(R u57 Z2493 57),Z3569⟩,⟨(R u51 Z905 51),(R Z1795 u115 115),Z2757,Z3783⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3946,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1181,(R Z2061 u112 112),Z3095⟩,⟨⟨Z481,Z4037,Z481,Z481⟩,Z1413,Z2269,Z3384⟩,⟨(R u71 Z730 71),(R u1 Z1649 1),(R (R Z2567 u52 52) u58 58),Z3629⟩,⟨(R Z976 u52 52),Z1837,Z2793,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3873,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1053 u69 69) u117 117),(R u6 Z1915 6),(R (R Z2855 u115 115) u117 117)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3974,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1274,(R u121 Z2107 121),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨⟨Z557,Z4092,Z557,Z557⟩,Z1497,(R u48 (R u46 Z2333 46) 48),Z3446⟩,⟨(R u65 Z828 65),Z1707,(R (R u51 Z2619 51) u52 52),Z3665⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3907,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u70 Z1100 70),(R u7 Z1968 7),Z2903⟩,⟨⟨(R u65 Z405 65),Z3996,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u91 Z1356 91),(R (R Z2168 u110 110) u122 122),Z3305⟩,⟨⟨(R u93 Z616 93),Z4114,(R u93 Z616 93),(R u93 Z616 93)⟩,Z1519,(R u127 Z2422 127),Z3519⟩,⟨Z875,Z1744,(R Z2698 u115 115),Z3756⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3931,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u71 Z1146 71),(R u71 Z2004 71),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z451,Z4020,Z451,Z451⟩,Z1395,(R Z2219 u123 123),Z3341⟩,⟨⟨Z686,Z4138,Z686,Z686⟩,(R Z1612 u64 64),(R u57 (R u51 Z2502 51) 57),Z3603⟩,⟨(R u91 Z926 91),Z1800,Z2761,Z3789⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3954,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1190,(R u57 Z2070 57),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u91 Z503 91),(R Z4043 u117 117),(R u91 Z503 91),(R u91 Z503 91)⟩,Z1417,(R Z2274 u112 112),Z3390⟩,⟨(R u48 Z755 48),(R u65 Z1670 65),Z2573,Z3637⟩,⟨Z982,Z1848,(R Z2800 u117 117),Z3831⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3877,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u6 Z1073 6),(R u6 Z1924 6),Z2875⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3980,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1291 u58 58),(R u46 Z2122 46),(R u127 (R (R (R Z3260 u95 95) u123 123) u125 125) 127)⟩,⟨⟨Z566,Z4098,Z566,Z566⟩,(R Z1505 u29 29),(R u48 (R u46 Z2342 46) 48),Z3489⟩,⟨(R Z840 u89 89),Z1720,Z2686,Z3696⟩⟩,⟨⟨⟨Z141,Z3915,Z141,Z141⟩,Z1110,(R u7 Z1976 7),Z2910⟩,⟨⟨Z421,Z4002,Z421,Z421⟩,(R (R (R u91 Z1373 91) u95 95) u123 123),(R Z2191 u44 44),Z3318⟩,⟨⟨(R Z628 u69 69),Z4120,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1525,(R Z2430 u112 112),Z3528⟩,⟨Z884,(R u51 Z1754 51),Z2723,Z3761⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3935,(R u70 Z271 70),(R u70 Z271 70)⟩,(R Z1158 u95 95),(R u48 Z2019 48),(R u57 Z3002 57)⟩,⟨⟨Z460,Z4025,Z460,Z460⟩,(R u91 Z1405 91),Z2252,Z3359⟩,⟨⟨(R u7 Z704 7),Z4151,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1635 u95 95),(R u121 Z2523 121),Z3613⟩,⟨Z951,(R (R Z1820 u44 44) u52 52),Z2766,Z3803⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3958,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1196,(R u57 Z2078 57),(R Z3103 u123 123)⟩,⟨⟨(R u91 Z516 91),Z4050,(R u91 Z516 91),(R u91 Z516 91)⟩,Z1421,Z2313,Z3415⟩,⟨(R Z787 u112 112),(R u65 Z1679 65),Z2583,Z3644⟩,⟨Z992,Z1852,(R Z2804 u117 117),Z3839⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223612 ok2223612)
